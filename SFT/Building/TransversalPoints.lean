import SFT.Building.VisiblePoints
import SFT.Building.SliceChart

/-!
# Submanifolds of `Q` transversal to the map of a building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 8.4: a building is made stable by points at which its map is
transversal to submanifolds of `Q`, of codimension `2`, or of codimension `1` in combination with a condition on the `ℝ`-component.

* `exists_smooth_coord`, `exists_smooth_ne_zero`: smooth functions on `Q` with given behaviour of the derivative at a point.
* `Transversal.ofSurj`: the submanifold `{h = h(q)}` for a smooth `h` with `dh(q)` surjective. `Transversal.exists_of_comp`: for a map `g` on a
  surface it is enough that `d(h ∘ g)(z)` is surjective.
* **`exists_transversal_two`**: if `Tu(z)` is injective there is a submanifold `H` of codimension `2` through `u(z)` with `T_qQ = Tu(T_zS) ⊕ T_qH`.
* **`end_hasFDerivAt`**: the derivatives of a function of class `H^{3,δ}` on a half-cylinder are `O(e^{-δs})`.
* **`exists_transversal_one`**: near a puncture with a periodic orbit, `ũ = (a, u)` is `C¹`-close to the trivial cylinder over the orbit. So there are points
  `z` arbitrarily near to the puncture with a submanifold `H` of codimension `1` through `u(z)` for which `T_zS → ℝ × T_qQ/T_qH` is an isomorphism.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

local notation "S¹" => AddCircle (1 : ℝ)
local notation "β" => Real.smoothTransition

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. Smooth functions on `Q` -/

/-- There is a smooth map `Q → E` which is a local coordinate system near `q`. -/
theorem exists_smooth_coord [T2Space Q] (q : Q) : ∃ f : Q → E, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f ∧ Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f q) := by
  obtain ⟨b⟩ : Nonempty (SmoothBumpFunction 𝓘(ℝ, E) q) := inferInstance
  refine ⟨fun x => b x • extChartAt 𝓘(ℝ, E) q x, b.contMDiff_smul contMDiffOn_extChartAt, ?_⟩
  have h1 : (fun x => b x • extChartAt 𝓘(ℝ, E) q x) =ᶠ[𝓝 q] extChartAt 𝓘(ℝ, E) q := by
    filter_upwards [b.eventuallyEq_one] with x hx
    rw [hx]; exact one_smul _ _
  rw [h1.mfderiv_eq]
  exact (isInvertible_mfderiv_extChartAt (mem_extChartAt_source (I := 𝓘(ℝ, E)) q)).injective

/-- There is a smooth function with `df(q)v ≠ 0`, for a given vector `v ≠ 0`. -/
theorem exists_smooth_ne_zero [T2Space Q] (q : Q) {v : E} (hv : v ≠ 0) :
    ∃ f : Q → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f ∧ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f q : E →L[ℝ] ℝ) v ≠ 0 := by
  obtain ⟨f, hf, hi⟩ := exists_smooth_coord (E := E) q
  have h1 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f q : E →L[ℝ] E) v ≠ 0 := fun h => hv (hi (h.trans (map_zero _).symm))
  have key : ∀ w : E, w ≠ 0 → ∃ ℓ : E →L[ℝ] ℝ, ℓ w ≠ 0 := fun w hw => by
    obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector ℝ w (norm_ne_zero_iff.2 hw)
    exact ⟨ℓ, by rw [hℓ]; exact_mod_cast norm_ne_zero_iff.2 hw⟩
  obtain ⟨ℓ, hℓ⟩ := key _ h1
  refine ⟨fun x => ℓ (f x), ℓ.contDiff.contMDiff.comp hf, ?_⟩
  have h2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun x => ℓ (f x)) q = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ℓ (f q)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f q) :=
    mfderiv_comp q (ℓ.contDiff.contMDiff (f q) |>.mdifferentiableAt (n := ∞) (by simp)) ((hf q).mdifferentiableAt (by simp))
  rw [h2, mfderiv_eq_fderiv, ℓ.fderiv]
  exact hℓ

theorem mfderiv_sub_const' {S V : Type} [TopologicalSpace S] [ChartedSpace E S] [NormedAddCommGroup V] [NormedSpace ℝ V] {g : S → V} {x : S}
    (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) g x) (c : V) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, V) (fun y => g y - c) x (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) g x) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, V) (fun y : V => y - c) (g x) (ContinuousLinearMap.id ℝ V) :=
    ((hasFDerivAt_id (g x)).sub_const c).hasMFDerivAt
  exact (h1.comp x hg.hasMFDerivAt).congr_mfderiv (ContinuousLinearMap.id_comp _)

/-- **The submanifold `{h = h(q)}`** near `q`, for a smooth `h` with `dh(q)` surjective. -/
def Transversal.ofSurj {d : ℕ} (h : Q → RN d) (hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, RN d) ∞ h) (q : Q)
    (hs : Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN d) h q)) : Transversal E Q d where
  q₀ := q
  dom := univ
  isOpen_dom := isOpen_univ
  mem := mem_univ _
  h x := h x - h q
  smooth := (contDiff_id.sub contDiff_const).contMDiff.comp hh
  h_center := sub_self _
  surj := by
    rw [(mfderiv_sub_const' ((hh q).mdifferentiableAt (by simp)) (h q)).mfderiv]; exact hs

section Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]

/-- If `d(h ∘ u)(z)` is surjective then `dh(u(z))` is surjective. -/
theorem surjective_of_comp {d : ℕ} {h : Q → RN d} (hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, RN d) ∞ h) {u : S → Q} {z : S}
    (hu : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) u z) (hs : Surjective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, RN d) (fun x => h (u x)) z)) :
    Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN d) h (u z)) := by
  have h1 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, RN d) (fun x => h (u x)) z = _ := mfderiv_comp (g := h) z ((hh _).mdifferentiableAt (by simp)) hu
  rw [h1] at hs
  exact Surjective.of_comp hs

theorem mdiff_comp_u {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {h : Q → V} (hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ h) {u : S → Q} {z : S}
    (hu : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) u z) : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, V) (fun x => h (u x)) z :=
  MDifferentiableAt.comp (g := h) z ((hh _).mdifferentiableAt (by simp)) hu

/-- **A submanifold of codimension `2` transversal to `u` at a point where `Tu` is injective.** -/
theorem exists_transversal_two [T2Space Q] {u : S → Q} {z : S} (hu : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) u z)
    (hi : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u z)) :
    ∃ T : Transversal E Q 2, T.q₀ = u z ∧ Bijective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, RN 2) (fun x => T.h (u x)) z) := by
  obtain ⟨f, hf, hfi⟩ := exists_smooth_coord (E := E) (u z)
  have h1 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun x => f (u x)) z = _ := mfderiv_comp (g := f) z ((hf _).mdifferentiableAt (by simp)) hu
  let D : E2 →L[ℝ] E := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun x => f (u x)) z
  have hD : Injective D := by
    change Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun x => f (u x)) z)
    rw [h1]; exact hfi.comp hi
  obtain ⟨A₀, hA₀⟩ := (D : E2 →ₗ[ℝ] E).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hD)
  let A : E →L[ℝ] RN 2 := LinearMap.toContinuousLinearMap A₀
  let h : Q → RN 2 := fun q => A (f q)
  have hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, RN 2) ∞ h := A.contDiff.contMDiff.comp hf
  have h2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, RN 2) (fun x => h (u x)) z (A.comp D) :=
    A.hasFDerivAt.hasMFDerivAt.comp z (mdiff_comp_u hf hu).hasMFDerivAt
  have h3 : ∀ v, (A.comp D) v = v := fun v => LinearMap.congr_fun hA₀ v
  have hb : Bijective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, RN 2) (fun x => h (u x)) z) := by
    rw [h2.mfderiv]
    exact ⟨fun v w hvw => (h3 v).symm.trans (hvw.trans (h3 w)), fun v => ⟨v, h3 v⟩⟩
  refine ⟨.ofSurj h hh (u z) (surjective_of_comp hh hu hb.2), rfl, ?_⟩
  change Bijective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, RN 2) (fun x => h (u x) - h (u z)) z)
  rw [(mfderiv_sub_const' (mdiff_comp_u hh hu) _).mfderiv]
  exact hb

/-- **A submanifold of codimension `1`** from a function `f` for which `d(a, f ∘ u)(z)` is surjective. -/
theorem exists_transversal_one_of {a : S → ℝ} {u : S → Q} {z : S} (ha : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) a z)
    (hu : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) u z) {f : Q → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (hs : Surjective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × ℝ) (fun x => (a x, f (u x))) z)) :
    ∃ T : Transversal E Q 1, T.q₀ = u z ∧ Bijective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × RN 1) (fun x => (a x, T.h (u x))) z) := by
  let e : ℝ ≃L[ℝ] RN 1 := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let h : Q → RN 1 := fun q => e (f q)
  have hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, RN 1) ∞ h := e.contDiff.contMDiff.comp hf
  let Da : E2 →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) a z
  let Df : E2 →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (fun x => f (u x)) z
  have hfu := mdiff_comp_u hf hu
  have h1 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × ℝ) (fun x => (a x, f (u x))) z = Da.prod Df :=
    (show HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × ℝ) (fun x => (a x, f (u x))) z (Da.prod Df) from
      ⟨ha.hasMFDerivAt.1.prodMk hfu.hasMFDerivAt.1, ha.hasMFDerivAt.2.prodMk hfu.hasMFDerivAt.2⟩).mfderiv
  rw [h1] at hs
  have h2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, RN 1) (fun x => h (u x)) z ((e : ℝ →L[ℝ] RN 1).comp Df) :=
    (e : ℝ →L[ℝ] RN 1).hasFDerivAt.hasMFDerivAt.comp z hfu.hasMFDerivAt
  have hs2 : Surjective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, RN 1) (fun x => h (u x)) z) := by
    rw [h2.mfderiv]
    intro w
    obtain ⟨v, hv⟩ := hs (0, e.symm w)
    exact ⟨v, (congrArg e (congrArg Prod.snd hv)).trans (e.apply_symm_apply w)⟩
  refine ⟨.ofSurj h hh (u z) (surjective_of_comp hh hu hs2), rfl, ?_⟩
  have h3 := mfderiv_sub_const' h2.mdifferentiableAt (h (u z))
  rw [h2.mfderiv] at h3
  have h4 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × RN 1) (fun x => (a x, h (u x) - h (u z))) z (Da.prod ((e : ℝ →L[ℝ] RN 1).comp Df)) :=
    ⟨ha.hasMFDerivAt.1.prodMk h3.1, ha.hasMFDerivAt.2.prodMk h3.2⟩
  change Bijective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × RN 1) (fun x => (a x, h (u x) - h (u z))) z)
  rw [h4.mfderiv]
  have hs3 : Surjective (Da.prod ((e : ℝ →L[ℝ] RN 1).comp Df)) := by
    rintro ⟨r, w⟩
    obtain ⟨v, hv⟩ := hs (r, e.symm w)
    exact ⟨v, Prod.ext (show Da v = r from congrArg Prod.fst hv) ((congrArg e (congrArg Prod.snd hv)).trans (e.apply_symm_apply w))⟩
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (Da.prod ((e : ℝ →L[ℝ] RN 1).comp Df) : E2 →ₗ[ℝ] ℝ × RN 1))
    (by simp)).2 hs3, hs3⟩

end Surface

/-! ## 2. Derivatives at the end of a half-cylinder -/

/-- **The derivatives of a function of class `H^{k,δ}`, `k ≥ 3`, at the end of a half-cylinder are `O(e^{-δs})`**, on the open strip `0 < t < 1`. -/
theorem end_hasFDerivAt {k : ℕ} {δ : ℝ} (hk : 3 ≤ k) {F : ℝ × ℝ → ℝ} (h : P1WiEnd k δ F) :
    ∃ K s₁ : ℝ, ∀ p : ℝ × ℝ, p ∈ openStrip → s₁ < p.1 → ∃ x y : ℝ,
      HasFDerivAt F (x • ContinuousLinearMap.fst ℝ ℝ ℝ + y • ContinuousLinearMap.snd ℝ ℝ ℝ) p ∧
        |x| ≤ K * Real.exp (-(δ * |p.1|)) ∧ |y| ≤ K * Real.exp (-(δ * |p.1|)) := by
  obtain ⟨s₁, hs₁⟩ := eventually_lt_of_end hk h one_pos
  obtain ⟨s₂, hc, -, -⟩ := id h
  obtain ⟨s₃, hs₃⟩ := exists_memH_of_end h
  set s := max s₁ (max s₂ s₃) with hs
  have e1 : s₁ ≤ s := le_max_left _ _
  have e2 : s₂ ≤ s := (le_max_left _ _).trans (le_max_right _ _)
  have e3 : s₃ ≤ s := (le_max_right _ _).trans (le_max_right _ _)
  have hGc : Continuous fun p : ℝ × ℝ => β (p.1 - s) * F p := p1wi_rd_cont hc e2
  have hGb : ∀ p : ℝ × ℝ, |β (p.1 - s) * F p| ≤ 1 := fun p => by
    by_cases hp : p.1 ≤ s
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, abs_zero]; exact zero_le_one
    · push Not at hp
      rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_one₀ (Real.smoothTransition.le_one _) (abs_nonneg _) (hs₁ p (e1.trans hp.le)).le
  obtain ⟨K, g₁₀, g₀₁, hK⟩ := areaP_sobolev_rep h.nonneg hGc hGb fun a b hab => hs₃ s e3 a b (hab.trans hk)
  refine ⟨K, s + 1, fun p hp hps => ?_⟩
  obtain ⟨d1, -, d2, d3⟩ := hK p hp
  refine ⟨g₁₀ p, g₀₁ p, d1.congr_of_eventuallyEq ?_, d2, d3⟩
  filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hps)] with q hq
  rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]

/-- A small perturbation of an invertible diagonal matrix is invertible. -/
theorem surjective_near_diag {A L η x₁ y₁ x₂ y₂ : ℝ} (h1 : 4 * η ≤ |A|) (h2 : 4 * η ≤ |L|)
    (a1 : |x₁| < η) (a2 : |y₁| < η) (a3 : |x₂| < η) (a4 : |y₂| < η) :
    Surjective fun v : ℝ × ℝ => ((A + x₁) * v.1 + y₁ * v.2, x₂ * v.1 + (L + y₂) * v.2) := by
  have hη : 0 < η := (abs_nonneg _).trans_lt a1
  have b1 : 3 * η < |A + x₁| := by
    have := abs_sub_abs_le_abs_sub A (-x₁)
    rw [abs_neg, sub_neg_eq_add] at this; linarith
  have b2 : 3 * η < |L + y₂| := by
    have := abs_sub_abs_le_abs_sub L (-y₂)
    rw [abs_neg, sub_neg_eq_add] at this; linarith
  have hd : (A + x₁) * (L + y₂) - y₁ * x₂ ≠ 0 := fun h0 => by
    have h3 : |A + x₁| * |L + y₂| = |y₁| * |x₂| := by rw [← abs_mul, ← abs_mul, sub_eq_zero.1 h0]
    have h4 : |y₁| * |x₂| ≤ η * η := mul_le_mul a2.le a3.le (abs_nonneg _) hη.le
    have h5 : (3 * η) * (3 * η) ≤ |A + x₁| * |L + y₂| := mul_le_mul b1.le b2.le (by positivity) (abs_nonneg _)
    nlinarith
  rintro ⟨r, w⟩
  refine ⟨(((L + y₂) * r - y₁ * w) / ((A + x₁) * (L + y₂) - y₁ * x₂), ((A + x₁) * w - x₂ * r) / ((A + x₁) * (L + y₂) - y₁ * x₂)), ?_⟩
  refine Prod.ext ?_ ?_
  · change (A + x₁) * (_ / _) + y₁ * (_ / _) = r
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hd]; ring
  · change x₂ * (_ / _) + (L + y₂) * (_ / _) = w
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hd]; ring

/-! ## 3. Points near a puncture -/

/-- **Near a puncture with a periodic orbit there are points of the second kind**: the map is `C¹`-close to the trivial cylinder over the orbit, so
there are points `z`, arbitrarily near to the puncture, and a submanifold of codimension `1` of `Q` through `u(z)`, given by a function `h`, such that
`d(a, h ∘ u)(z)` is bijective. -/
theorem NodedSurface.HasEnd.exists_transversal_one [T2Space Q] {X : NodedSurface} {k : ℕ} {δ ε : ℝ} {P : PeriodicOrbit E Q} {a : X.S → ℝ}
    {u : X.S → Q} {x : X.S} (hε : IsEndSign ε) (hk : 3 ≤ k) (hδ : 0 < δ) (h : X.HasEnd k δ ε P a u x)
    (ha : ∀ᶠ y in 𝓝[≠] x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) 1 a y) (hu : ∀ᶠ y in 𝓝[≠] x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u y)
    {U : Set X.S} (hU : U ∈ 𝓝[≠] x) : ∃ z ∈ U, ∃ T : Transversal E Q 1, T.q₀ = u z ∧
      Bijective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × RN 1) (fun y => (a y, T.h (u y))) z) := by
  have : Nonempty X.S := ⟨x⟩
  obtain ⟨φ, hφ, c, γ, -, hr⟩ := h.exists_rep hε hδ.le (ha.mono fun y hy => hy.continuousAt) (hu.mono fun y hy => hy.continuousAt)
  -- a function whose derivative along the orbit does not vanish at `t = 1/2`
  set m : ℝ := ε * P.k with hm
  have hm0 : m ≠ 0 := by
    have : (P.k : ℝ) ≠ 0 := P.k_pos.ne'
    rcases hε with h1 | h1 <;> simp [hm, h1, this]
  obtain ⟨f, hf, hf0⟩ := exists_smooth_ne_zero (E := E) (γ.1 ((m * (1 / 2) : ℝ) : S¹))
    (v := (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => γ.1 (t : S¹)) (m * (1 / 2)) : ℝ →L[ℝ] E) 1)
    fun h0 => γ.2.immersion (m * (1 / 2)) (ContinuousLinearMap.ext_ring h0)
  set g : ℝ → ℝ := fun t => f (γ.1 ((m * t : ℝ) : S¹)) with hg
  obtain ⟨L, hL0, hL⟩ : ∃ L, L ≠ 0 ∧ HasDerivAt g L (1 / 2) := by
    let D : ℝ →L[ℝ] ℝ := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (γ.1 ((m * (1 / 2) : ℝ) : S¹)) : E →L[ℝ] ℝ).comp
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => γ.1 (t : S¹)) (m * (1 / 2)) : ℝ →L[ℝ] E)
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => f (γ.1 (t : S¹))) (m * (1 / 2)) D :=
      ((hf _).mdifferentiableAt (by simp)).hasMFDerivAt.comp (m * (1 / 2)) ((γ.2.smooth _).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => f (γ.1 (t : S¹))) (D 1) (m * (1 / 2)) :=
      HasFDerivAt.hasDerivAt (f' := D) (hasMFDerivAt_iff_hasFDerivAt.1 h1)
    have h3 : HasDerivAt (fun t : ℝ => m * t) m (1 / 2) := by simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_mul m
    refine ⟨_, ?_, HasDerivAt.comp (1 / 2 : ℝ) (h₂ := fun t : ℝ => f (γ.1 (t : S¹))) h2 h3⟩
    exact mul_ne_zero hf0 hm0
  have hA0 : ε * P.T ≠ 0 := by
    have := P.T_pos.ne'
    rcases hε with h1 | h1 <;> simp [h1, this]
  obtain ⟨K₁, s₁, d₁⟩ := end_hasFDerivAt hk hr.a_cls
  obtain ⟨K₂, s₂, d₂⟩ := end_hasFDerivAt hk (hr.u_cls f hf)
  obtain ⟨s₃, hs₃⟩ := hφ.exists_polar_mem (inter_mem hU (ha.and hu))
  -- a point far out in the end
  set η : ℝ := min |ε * P.T| |L| / 4 with hη
  have hη0 : 0 < η := by have := abs_pos.2 hA0; have := abs_pos.2 hL0; positivity
  have hlim : ∀ K : ℝ, ∀ᶠ s : ℝ in atTop, K * Real.exp (-(δ * |s|)) < η := fun K => by
    have h1 : Tendsto (fun s : ℝ => K * Real.exp (-(δ * |s|))) atTop (𝓝 (K * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_abs_atTop_atTop).const_mul_atTop hδ)).const_mul K
    rw [mul_zero] at h1
    exact h1.eventually (gt_mem_nhds hη0)
  obtain ⟨s, t1, t2, t3, t4, t5⟩ := ((hlim K₁).and ((hlim K₂).and ((eventually_gt_atTop s₁).and
    ((eventually_gt_atTop s₂).and (eventually_ge_atTop s₃))))).exists
  set p : ℝ × ℝ := (s, 1 / 2) with hp
  have hps : p ∈ openStrip := ⟨mem_univ _, by norm_num, by norm_num⟩
  obtain ⟨x₁, y₁, e1, e2, e3⟩ := d₁ p hps t3
  obtain ⟨x₂, y₂, e4, e5, e6⟩ := d₂ p hps t4
  obtain ⟨hpt, hzU, hza, hzu⟩ := hs₃ p t5
  -- the derivative of `(a, f ∘ u) ∘ σ`
  have k1 : HasFDerivAt (fun q => a (X.polar φ q)) ((ε * P.T + x₁) • ContinuousLinearMap.fst ℝ ℝ ℝ + y₁ • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => ε * P.T * q.1 + c) ((ε * P.T) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      (hasFDerivAt_fst.const_mul (ε * P.T)).add_const c
    refine ((e1.add h1).congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)).congr_fderiv ?_
    · simp
    · rw [add_smul]; abel
  have k2 : HasFDerivAt (fun q => f (u (X.polar φ q))) (x₂ • ContinuousLinearMap.fst ℝ ℝ ℝ + (L + y₂) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => g q.2) (L • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      HasDerivAt.comp_hasFDerivAt (h₂ := g) (f := Prod.snd) p (show HasDerivAt g L p.2 from hL) hasFDerivAt_snd
    refine ((e4.add h1).congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)).congr_fderiv ?_
    · change _ = f (u (X.polar φ q)) - f (γ.1 ((ε * P.k * q.2 : ℝ) : S¹)) + f (γ.1 ((m * q.2 : ℝ) : S¹))
      rw [hm]; ring
    · rw [add_smul]; abel
  have h4η : 4 * η = min |ε * P.T| |L| := by rw [hη]; ring
  have hsurj := surjective_near_diag (h4η.le.trans (min_le_left _ _)) (h4η.le.trans (min_le_right _ _))
    (e2.trans_lt t1) (e3.trans_lt t1) (e5.trans_lt t2) (e6.trans_lt t2)
  refine ⟨X.polar φ p, hzU, exists_transversal_one_of (hza.mdifferentiableAt one_ne_zero) (hzu.mdifferentiableAt one_ne_zero) hf ?_⟩
  have hσ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) ∞ (X.polar φ) p :=
    ContMDiffAt.comp p (hφ.holChart.smooth_symm _ hpt) p1wi_contDiff_expPolar.contMDiff.contMDiffAt
  have hG : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × ℝ) (fun y => (a y, f (u y))) (X.polar φ p) :=
    (hza.mdifferentiableAt one_ne_zero).prodMk_space (mdiff_comp_u hf (hzu.mdifferentiableAt one_ne_zero))
  have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q => (a (X.polar φ q), f (u (X.polar φ q)))) p = _ :=
    mfderiv_comp (g := fun y => (a y, f (u y))) p hG (hσ.mdifferentiableAt (by simp))
  have h2 := (k1.prodMk k2).hasMFDerivAt.mfderiv
  have h3 : Surjective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q => (a (X.polar φ q), f (u (X.polar φ q)))) p) := by
    rw [h2]; exact hsurj
  rw [h1] at h3
  exact Surjective.of_comp h3

end SFT
