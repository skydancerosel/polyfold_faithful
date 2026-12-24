import SFT.Building.OpenHomotopy
import SFT.Building.AreaLocal

/-!
# Homotopy invariance of integrals over punctured surfaces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §3.1 and Definition 3.1: the homotopies of maps on a punctured
surface which stay asymptotic to the periodic orbits. Let `A` be the union of the orbits, in a vector space `V`, and `τ` a closed
`2`-form on an open set which vanishes near `A`. The map `c(y) = (f(y), f(y) y)` of `V` to `ℝ × V`, `f = 0` near `A` and `f = 1`
where `τ` need not vanish, contracts a neighbourhood of `A` to a point; `τ` comes from a closed form near `c(V)`, and `c ∘ v`
extends over the punctures.

* `linPull`, `fderiv_linPull`, `linPull_closed`: the pull-back of a closed form by a smooth map of open sets is closed.
* `integral_eq_of_homotopy_normed`: `integral_eq_of_homotopy` for a normed space.
* `exists_collapse`: the map `c` and the form near its image.
* **`integral_eq_of_ends`**: `∫ v₀*τ = ∫ v₁*τ` if `v₀`, `v₁` are homotopic off a finite set `P` by a continuous homotopy which
  tends to `A` at the points of `P`, uniformly in the parameter. At finitely many points `v₀`, `v₁` need only be continuous,
  with values in `A` (`C1Or`).
* **`integral_eq_zero_of_ends`**: `∫ v₀*τ = 0` if the homotopy ends at a map with values in `A`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

variable {m : ℕ} {X : NodalSurface m}

/-! ## 1. The pull-back of forms between vector spaces -/

section LinPull

variable {V F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The pull-back `p*τ` for a map `p : F → V`. -/
def linPull (τ : V → V →L[ℝ] V →L[ℝ] ℝ) (p : F → V) (z : F) : F →L[ℝ] F →L[ℝ] ℝ :=
  (τ (p z)).bilinearComp (fderiv ℝ p z) (fderiv ℝ p z)

variable {τ : V → V →L[ℝ] V →L[ℝ] ℝ} {p : F → V} {z : F}

theorem linPull_apply (a b : F) : linPull τ p z a b = τ (p z) (fderiv ℝ p z a) (fderiv ℝ p z b) := rfl

theorem linPull_eq (τ : V → V →L[ℝ] V →L[ℝ] ℝ) (p : F → V) : linPull τ p = fun z =>
    ((ContinuousLinearMap.compL ℝ F V ℝ).flip (fderiv ℝ p z)).comp ((τ (p z)).comp (fderiv ℝ p z)) := by
  funext z; ext a b; rfl

theorem contDiffAt_linPull (hτ : ContDiffAt ℝ ∞ τ (p z)) (hp : ContDiffAt ℝ ∞ p z) : ContDiffAt ℝ ∞ (linPull τ p) z := by
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ p) z := hp.fderiv_right (m := ∞) (by simp)
  have h2 : ContDiffAt ℝ ∞ (fun z => τ (p z)) z := ContDiffAt.comp z hτ hp
  rw [linPull_eq]
  exact ((ContinuousLinearMap.compL ℝ F V ℝ).flip.contDiff.contDiffAt.comp z h1).clm_comp (h2.clm_comp h1)

theorem fderiv_linPull (hτ : ContDiffAt ℝ ∞ τ (p z)) (hp : ContDiffAt ℝ ∞ p z) (a b c : F) :
    fderiv ℝ (linPull τ p) z a b c = fderiv ℝ τ (p z) (fderiv ℝ p z a) (fderiv ℝ p z b) (fderiv ℝ p z c) +
      τ (p z) (fderiv ℝ (fderiv ℝ p) z a b) (fderiv ℝ p z c) + τ (p z) (fderiv ℝ p z b) (fderiv ℝ (fderiv ℝ p) z a c) := by
  have h0 := (contDiffAt_linPull hτ hp).differentiableAt (by simp)
  have h1 : HasFDerivAt (fderiv ℝ p) (fderiv ℝ (fderiv ℝ p) z) z :=
    ((hp.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fun z => τ (p z)) ((fderiv ℝ τ (p z)).comp (fderiv ℝ p z)) z :=
    (hτ.differentiableAt (by simp)).hasFDerivAt.comp z (hp.differentiableAt (by simp)).hasFDerivAt
  have h3 : HasFDerivAt (fun z => linPull τ p z b c) _ z :=
    (h2.clm_apply (h1.clm_apply (hasFDerivAt_const b z))).clm_apply (h1.clm_apply (hasFDerivAt_const c z))
  have h4 : HasFDerivAt (fun z => linPull τ p z b c) _ z :=
    (h0.hasFDerivAt.clm_apply (hasFDerivAt_const b z)).clm_apply (hasFDerivAt_const c z)
  have h5 := congrArg (fun L : F →L[ℝ] ℝ => L a) (h4.unique h3)
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, zero_apply, map_zero, zero_add] at h5
  have h6 : fderiv ℝ (linPull τ p) z a b c = τ (p z) (fderiv ℝ p z b) (fderiv ℝ (fderiv ℝ p) z a c) +
      (τ (p z) (fderiv ℝ (fderiv ℝ p) z a b) (fderiv ℝ p z c) +
        fderiv ℝ τ (p z) (fderiv ℝ p z a) (fderiv ℝ p z b) (fderiv ℝ p z c)) := h5
  rw [h6]
  ring

/-- **The pull-back of a closed form is closed.** -/
theorem linPull_closed (hτ : ContDiffAt ℝ ∞ τ (p z)) (hp : ContDiffAt ℝ ∞ p z) (h2 : ∀ a b, τ (p z) a b = -τ (p z) b a)
    (h3 : ∀ a b c, fderiv ℝ τ (p z) a b c + fderiv ℝ τ (p z) b c a + fderiv ℝ τ (p z) c a b = 0) (a b c : F) :
    fderiv ℝ (linPull τ p) z a b c + fderiv ℝ (linPull τ p) z b c a + fderiv ℝ (linPull τ p) z c a b = 0 := by
  have hs : ∀ a b, fderiv ℝ (fderiv ℝ p) z a b = fderiv ℝ (fderiv ℝ p) z b a := fun a b =>
    (hp.isSymmSndFDerivAt (by simpa using two_le_infty)).eq a b
  rw [fderiv_linPull hτ hp, fderiv_linPull hτ hp, fderiv_linPull hτ hp, hs b a, hs c b, hs c a]
  linear_combination h3 (fderiv ℝ p z a) (fderiv ℝ p z b) (fderiv ℝ p z c) +
    h2 (fderiv ℝ (fderiv ℝ p) z a b) (fderiv ℝ p z c) + h2 (fderiv ℝ (fderiv ℝ p) z b c) (fderiv ℝ p z a) +
    h2 (fderiv ℝ (fderiv ℝ p) z a c) (fderiv ℝ p z b)

/-- `(p ∘ v)*τ = v*(p*τ)`. -/
theorem formPull_comp {v : X.S → F} {y : X.S} (hv : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) v y) (hp : DifferentiableAt ℝ p (v y)) :
    formPull τ (fun y => p (v y)) y = formPull (linPull τ p) v y := by
  have h1 : X.areaMD (fun y => p (v y)) y = (fderiv ℝ p (v y)).comp (X.areaMD v y) :=
    (hp.hasFDerivAt.hasMFDerivAt.comp y hv.hasMFDerivAt).mfderiv
  ext a b
  simp only [formPull, h1]
  rfl

theorem formPull_congr {v w : X.S → V} {y : X.S} (h : v =ᶠ[𝓝 y] w) : formPull τ v y = formPull τ w y := by
  simp only [formPull, NodalSurface.areaMD, h.mfderiv_eq, h.eq_of_nhds]

/-- `integral_eq_of_homotopy` for a normed space. -/
theorem integral_eq_of_homotopy_normed [FiniteDimensional ℝ V] {W : Set V} (hW : IsOpen W) (h1 : ContDiffOn ℝ ∞ τ W)
    (h2 : ∀ p ∈ W, ∀ a b, τ p a b = -τ p b a)
    (h3 : ∀ p ∈ W, ∀ a b c, fderiv ℝ τ p a b c + fderiv ℝ τ p b c a + fderiv ℝ τ p c a b = 0) {v₀ v₁ : X.S → V}
    (hv₀ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, V) 1 v₀) (hv₁ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, V) 1 v₁) {H : unitInterval × X.S → V}
    (hH : Continuous H) (hHW : ∀ p, H p ∈ W) (h0 : ∀ y, H (0, y) = v₀ y) (h1' : ∀ y, H (1, y) = v₁ y) :
    X.surfaceIntegral (formPull τ v₀) = X.surfaceIntegral (formPull τ v₁) := by
  let T := toEuclidean (E := V)
  have hs : ContDiff ℝ ∞ T.symm := T.symm.contDiff
  have hm : ∀ {v : X.S → V}, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, V) 1 v →
      ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ V))) 1 fun y => T (v y) := fun hv =>
    (T.contDiff (n := 1)).contMDiff.comp hv
  have e : ∀ {v : X.S → V}, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, V) 1 v → formPull (linPull τ T.symm) (fun y => T (v y)) = formPull τ v := by
    intro v hv
    funext y
    rw [← formPull_comp ((hm hv y).mdifferentiableAt one_ne_zero) (hs.differentiable (by simp) _)]
    simp
  rw [← e hv₀, ← e hv₁]
  have hW' : IsOpen (T.symm ⁻¹' W) := hW.preimage T.symm.continuous
  refine integral_eq_of_homotopy hW' (fun z hz => ?_) (fun z hz a b => h2 _ hz _ _) (fun z hz => ?_) (hm hv₀) (hm hv₁)
    (H := fun p => T (H p)) (T.continuous.comp hH) (fun p => ?_) (fun y => by rw [h0]) fun y => by rw [h1']
  · exact (contDiffAt_linPull (h1.contDiffAt (hW.mem_nhds hz)) hs.contDiffAt).contDiffWithinAt
  · exact linPull_closed (h1.contDiffAt (hW.mem_nhds hz)) hs.contDiffAt (h2 _ hz) (h3 _ hz)
  · change T.symm (T (H p)) ∈ W
    rw [T.symm_apply_apply]; exact hHW p

end LinPull

/-! ## 2. The collapse -/

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {τ : V → V →L[ℝ] V →L[ℝ] ℝ}

/-- **The collapse of a neighbourhood of `A`.** `τ` is closed on `O` and vanishes on `U ⊃ A`. There are a smooth map
`c : V → ℝ × V`, zero near `A`, and a closed form `τ'` on an open set `W ⊃ c(O) ∪ {0}` with `c*τ' = τ` on `O`. -/
theorem exists_collapse {O U A : Set V} (hO : IsOpen O) (h1 : ContDiffOn ℝ ∞ τ O) (h2 : ∀ p ∈ O, ∀ a b, τ p a b = -τ p b a)
    (h3 : ∀ p ∈ O, ∀ a b c, fderiv ℝ τ p a b c + fderiv ℝ τ p b c a + fderiv ℝ τ p c a b = 0) (hU : IsOpen U)
    (h0 : ∀ p ∈ U, τ p = 0) (hA : IsCompact A) (hAU : A ⊆ U) :
    ∃ (c : V → ℝ × V) (U₁ : Set V) (W : Set (ℝ × V)) (τ' : ℝ × V → ℝ × V →L[ℝ] ℝ × V →L[ℝ] ℝ), ContDiff ℝ ∞ c ∧ IsOpen U₁ ∧
      A ⊆ U₁ ∧ (∀ y ∈ U₁, c y = 0) ∧ IsOpen W ∧ 0 ∈ W ∧ (∀ y ∈ O, c y ∈ W) ∧ ContDiffOn ℝ ∞ τ' W ∧
      (∀ p ∈ W, ∀ a b, τ' p a b = -τ' p b a) ∧
      (∀ p ∈ W, ∀ a b c, fderiv ℝ τ' p a b c + fderiv ℝ τ' p b c a + fderiv ℝ τ' p c a b = 0) ∧
      ∀ (v : X.S → V) (z : X.S), MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, V) v z → v z ∈ O →
        formPull τ' (fun y => c (v y)) z = formPull τ v z := by
  classical
  obtain ⟨K, hK, hAK, hKU⟩ := exists_compact_between hA hU hAU
  obtain ⟨f, f1, f2, f3⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed (modelWithCornersSelf ℝ V) (n := ⊤) hK.isClosed
    hU.isClosed_compl (disjoint_compl_right_iff_subset.2 hKU)
  have hf : ContDiff ℝ ∞ f := f1.contDiff
  have hf01 : ∀ y, f y ∈ Icc (0 : ℝ) 1 := fun y => f2 ⟨y, rfl⟩
  set p : ℝ × V → V := fun z => z.1⁻¹ • z.2 with hp
  have hps : ∀ z : ℝ × V, z.1 ≠ 0 → ContDiffAt ℝ ∞ p z := fun z hz =>
    (contDiffAt_fst.inv hz).smul contDiffAt_snd
  have hpc : ContinuousOn p {z | z.1 ≠ 0} := fun z hz => (hps z hz).continuousAt.continuousWithinAt
  have hop : ∀ N : Set V, IsOpen N → IsOpen {z : ℝ × V | 0 < z.1 ∧ p z ∈ N} := fun N hN => by
    have ho : IsOpen {z : ℝ × V | 0 < z.1} := isOpen_lt continuous_const continuous_fst
    exact (hpc.mono fun z hz => ne_of_gt hz).isOpen_inter_preimage ho hN
  set W₁ : Set (ℝ × V) := {z | z.1 < 1 / 2} with hW₁
  set W₂ : Set (ℝ × V) := {z | 0 < z.1 ∧ p z ∈ U} with hW₂
  set W₃ : Set (ℝ × V) := {z | 1 / 2 < z.1} ∩ {z | 0 < z.1 ∧ p z ∈ O} with hW₃
  have o1 : IsOpen W₁ := isOpen_lt continuous_fst continuous_const
  have o2 : IsOpen W₂ := hop U hU
  have o3 : IsOpen W₃ := (isOpen_lt continuous_const continuous_fst).inter (hop O hO)
  set τ' : ℝ × V → ℝ × V →L[ℝ] ℝ × V →L[ℝ] ℝ := fun z => if 1 / 2 < z.1 then linPull τ p z else 0 with hτ'
  -- the local form of `τ'`
  have l1 : ∀ z ∈ W₁ ∪ W₂, τ' =ᶠ[𝓝 z] fun _ => 0 := by
    have key : ∀ z ∈ W₁ ∪ W₂, τ' z = 0 := by
      rintro z (hz | hz)
      · simp only [hτ', if_neg (not_lt.2 (le_of_lt (show z.1 < 1 / 2 from hz)))]
      · by_cases h : 1 / 2 < z.1
        · simp only [hτ', if_pos h]
          ext a b <;> simp [linPull, h0 _ hz.2]
        · simp only [hτ', if_neg h]
    intro z hz
    filter_upwards [(o1.union o2).mem_nhds hz] with z' hz' using key z' hz'
  have l2 : ∀ z ∈ W₃, τ' =ᶠ[𝓝 z] linPull τ p := fun z hz => by
    filter_upwards [o3.mem_nhds hz] with z' hz'
    simp only [hτ', if_pos (show 1 / 2 < z'.1 from hz'.1)]
  have hcU : ∀ y, y ∉ U → f y = 1 := fun y hy => (f3.2 y).1 hy
  set c : V → ℝ × V := fun y => (f y, f y • y) with hc
  have hpc' : ∀ y, f y ≠ 0 → p (c y) = y := fun y hy => by simp only [hp, hc, smul_smul, inv_mul_cancel₀ hy, one_smul]
  refine ⟨c, interior K, (W₁ ∪ W₂) ∪ W₃, τ', hf.prodMk (hf.smul contDiff_id), isOpen_interior, hAK, fun y hy => ?_,
    (o1.union o2).union o3, Or.inl (Or.inl (by simp [hW₁])), fun y hy => ?_, fun z hz => ?_, fun z hz a b => ?_, fun z hz a b d => ?_,
    fun v z hv hvz => ?_⟩
  · have : f y = 0 := (f3.1 y).1 (interior_subset hy)
    simp [hc, this]
  · by_cases hyf : f y < 1 / 2
    · exact Or.inl (Or.inl hyf)
    · have hf0 : 0 < f y := by linarith [not_lt.1 hyf]
      by_cases hyU : y ∈ U
      · exact Or.inl (Or.inr ⟨hf0, by rw [hpc' y hf0.ne']; exact hyU⟩)
      · exact Or.inr ⟨by change 1 / 2 < f y; rw [hcU y hyU]; norm_num, hf0, by rw [hpc' y hf0.ne']; exact hy⟩
  · rcases hz with hz | hz
    · exact ((contDiffAt_const (c := 0)).congr_of_eventuallyEq (l1 z hz)).contDiffWithinAt
    · exact ((contDiffAt_linPull (h1.contDiffAt (hO.mem_nhds hz.2.2)) (hps z hz.2.1.ne')).congr_of_eventuallyEq
        (l2 z hz)).contDiffWithinAt
  · rcases hz with hz | hz
    · rw [(l1 z hz).self_of_nhds]; simp
    · rw [(l2 z hz).self_of_nhds]; exact h2 _ hz.2.2 _ _
  · rcases hz with hz | hz
    · rw [(l1 z hz).fderiv_eq]; simp
    · rw [(l2 z hz).fderiv_eq]
      exact linPull_closed (h1.contDiffAt (hO.mem_nhds hz.2.2)) (hps z hz.2.1.ne') (h2 _ hz.2.2) (h3 _ hz.2.2) a b d
  · by_cases hvU : v z ∈ U
    · have e1 : formPull τ v z = 0 := by ext a b; simp [formPull, h0 _ hvU]
      have e2 : τ' (c (v z)) = 0 := by
        by_cases hyf : f (v z) < 1 / 2
        · exact (l1 _ (Or.inl hyf)).self_of_nhds
        · have hf0 : 0 < f (v z) := by linarith [not_lt.1 hyf]
          exact (l1 _ (Or.inr ⟨hf0, by rw [hpc' _ hf0.ne']; exact hvU⟩)).self_of_nhds
      rw [e1]
      ext a b
      simp [formPull, e2]
    · have hf1 := hcU _ hvU
      have hne : f (v z) ≠ 0 := by rw [hf1]; exact one_ne_zero
      have hW : c (v z) ∈ W₃ := ⟨by change 1 / 2 < f (v z); rw [hf1]; norm_num, by change 0 < f (v z); rw [hf1]; norm_num, by
        rw [hpc' _ hne]; exact hvz⟩
      have hcd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × V) (fun y => c (v y)) z :=
        ((hf.prodMk (hf.smul contDiff_id)).differentiable (by simp) (v z)).mdifferentiableAt.comp z hv
      have e1 : formPull τ' (fun y => c (v y)) z = formPull (linPull τ p) (fun y => c (v y)) z := by
        simp only [formPull, (l2 _ hW).self_of_nhds]
      rw [e1, ← formPull_comp hcd ((hps _ hW.2.1.ne').differentiableAt (by simp))]
      refine formPull_congr ?_
      have : ∀ᶠ y in 𝓝 z, f (v y) ≠ 0 := (hf.continuous.continuousAt.comp hv.continuousAt).eventually_ne hne
      filter_upwards [this] with y hy using hpc' _ hy

/-! ## 3. Homotopies on punctured surfaces -/

/-- `v` is `C¹` at `z`; at the points of the finite set `N` it is continuous only, with values in `A`. -/
def C1Or (A : Set V) (N : Set X.S) (v : X.S → V) (z : X.S) : Prop :=
  (z ∉ N → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V) 1 v z) ∧ (z ∈ N → v z ∈ A ∧ ContinuousAt v z)

section Ends

variable {O U A : Set V} (hO : IsOpen O) (h1 : ContDiffOn ℝ ∞ τ O) (h2 : ∀ p ∈ O, ∀ a b, τ p a b = -τ p b a)
  (h3 : ∀ p ∈ O, ∀ a b c, fderiv ℝ τ p a b c + fderiv ℝ τ p b c a + fderiv ℝ τ p c a b = 0) (hU : IsOpen U)
  (h0 : ∀ p ∈ U, τ p = 0) (hA : IsCompact A) (hAU : A ⊆ U) {P N : Set X.S} (hP : P.Finite) (hN : N.Finite)
  {v₀ : X.S → V} (hv₀ : ∀ z ∉ P, C1Or A N v₀ z) {H : unitInterval → X.S → V}
  (hH : ContinuousOn (uncurry H) (univ ×ˢ Pᶜ)) (hHO : ∀ t, ∀ z ∉ P, H t z ∈ O)
  (hend : ∀ z ∈ P, ∀ N, IsOpen N → A ⊆ N → ∀ᶠ y in 𝓝[≠] z, ∀ t, H t y ∈ N) (hH0 : ∀ z ∉ P, H 0 z = v₀ z)

open Classical in
/-- A map extended by `0` at the punctures. -/
def extZero {G : Type} [Zero G] (P : Set X.S) (v : X.S → G) (z : X.S) : G := if z ∈ P then 0 else v z

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem extZero_eventuallyEq [Zero V] (hP : P.Finite) (v : X.S → V) {z : X.S} (hz : z ∉ P) : extZero P v =ᶠ[𝓝 z] v := by
  filter_upwards [hP.isClosed.isOpen_compl.mem_nhds hz] with y hy using if_neg hy

omit [FiniteDimensional ℝ V] in
include hP in
/-- `c ∘ v`, extended by `0`, is `C¹`. -/
theorem contMDiff_extZero {c : V → ℝ × V} (hc : ContDiff ℝ ∞ c) {U₁ : Set V} (hU₁ : IsOpen U₁) (hAU₁ : A ⊆ U₁)
    (hcU : ∀ y ∈ U₁, c y = 0) {v : X.S → V} (hv : ∀ z ∉ P, C1Or A N v z) (he : ∀ z ∈ P, ∀ᶠ y in 𝓝[≠] z, v y ∈ U₁) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × V) 1 (extZero P fun y => c (v y)) := fun z => by
  by_cases hz : z ∈ P
  · refine (contMDiffAt_const (c := (0 : ℝ × V))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_nhdsWithin_iff.1 (he z hz)] with y hy
    by_cases hyP : y ∈ P
    · exact if_pos hyP
    · exact (if_neg hyP).trans (hcU _ (hy fun h => hyP (h ▸ hz)))
  · refine ContMDiffAt.congr_of_eventuallyEq ?_ (extZero_eventuallyEq hP _ hz)
    by_cases hzN : z ∈ N
    · obtain ⟨a1, a2⟩ := (hv z hz).2 hzN
      refine (contMDiffAt_const (c := (0 : ℝ × V))).congr_of_eventuallyEq ?_
      filter_upwards [a2.preimage_mem_nhds (hU₁.mem_nhds (hAU₁ a1))] with y hy using hcU _ hy
    · exact ((hc.of_le (by simp)).contMDiff _).comp z ((hv z hz).1 hzN)

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
include hP hH hend in
/-- `c ∘ H`, extended by `0`, is continuous. -/
theorem continuous_extZero {c : V → ℝ × V} (hc : Continuous c) {U₁ : Set V} (hU₁ : IsOpen U₁) (hAU₁ : A ⊆ U₁)
    (hcU : ∀ y ∈ U₁, c y = 0) : Continuous fun p : unitInterval × X.S => extZero P (fun y => c (H p.1 y)) p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨t, z⟩ => ?_
  by_cases hz : z ∈ P
  · refine (continuousAt_const (y := (0 : ℝ × V))).congr ?_
    have h4 := (continuous_snd.tendsto (t, z)).eventually (eventually_nhdsWithin_iff.1 (hend z hz U₁ hU₁ hAU₁))
    filter_upwards [h4] with p hp
    by_cases hyP : p.2 ∈ P
    · exact (if_pos hyP).symm
    · exact ((if_neg hyP).trans (hcU _ (hp (fun h => hyP (h ▸ hz)) p.1))).symm
  · have ho : IsOpen (univ ×ˢ Pᶜ : Set (unitInterval × X.S)) := isOpen_univ.prod hP.isClosed.isOpen_compl
    refine (hc.continuousAt.comp (hH.continuousAt (ho.mem_nhds (show (t, z) ∈ (univ ×ˢ Pᶜ : Set (unitInterval × X.S)) from ⟨mem_univ _, hz⟩)))).congr ?_
    filter_upwards [ho.mem_nhds (⟨mem_univ _, hz⟩ : (t, z) ∈ (univ ×ˢ Pᶜ : Set (unitInterval × X.S)))] with p hp
    exact (if_neg hp.2).symm

include hO h1 h2 h3 hU h0 hA hAU hP hN hv₀ hH hHO hend hH0

/-- **Homotopy invariance with ends.** -/
theorem integral_eq_of_ends {v₁ : X.S → V} (hv₁ : ∀ z ∉ P, C1Or A N v₁ z) (hH1 : ∀ z ∉ P, H 1 z = v₁ z) :
    X.surfaceIntegral (formPull τ v₀) = X.surfaceIntegral (formPull τ v₁) := by
  obtain ⟨c, U₁, W, τ', c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := exists_collapse (X := X) hO h1 h2 h3 hU h0 hA hAU
  have hne : ∀ z ∈ P, ∀ᶠ y in 𝓝[≠] z, y ∉ P := fun z hz => by
    have := (hP.subset (sdiff_subset (t := {z}))).isClosed.isOpen_compl.mem_nhds (show z ∈ (P \ {z})ᶜ from fun h => h.2 rfl)
    filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with y a1 a2 a3 using a1 ⟨a3, a2⟩
  have key : ∀ {v : X.S → V}, (∀ z ∉ P, C1Or A N v z) → (∀ z ∉ P, v z ∈ O) →
      X.surfaceIntegral (formPull τ v) = X.surfaceIntegral (formPull τ' (extZero P fun y => c (v y))) := fun {v} hv hvO =>
    surfaceIntegral_congr_finite (hP.union hN) fun z hz' => by
      have hz : z ∉ P := fun h => hz' (Or.inl h)
      rw [formPull_congr (extZero_eventuallyEq hP _ hz), c11 v z (((hv z hz).1 fun h => hz' (Or.inr h)).mdifferentiableAt one_ne_zero) (hvO z hz)]
  rw [key hv₀ fun z hz => hH0 z hz ▸ hHO 0 z hz, key hv₁ fun z hz => hH1 z hz ▸ hHO 1 z hz]
  refine integral_eq_of_homotopy_normed c5 c8 c9 c10 (contMDiff_extZero hP c1 c2 c3 c4 hv₀ fun z hz => ?_)
    (contMDiff_extZero hP c1 c2 c3 c4 hv₁ fun z hz => ?_) (continuous_extZero hP hH hend c1.continuous c2 c3 c4)
    (fun p => ?_) (fun z => ?_) fun z => ?_
  · filter_upwards [hend z hz U₁ c2 c3, hne z hz] with y hy hyP using hH0 y hyP ▸ hy 0
  · filter_upwards [hend z hz U₁ c2 c3, hne z hz] with y hy hyP using hH1 y hyP ▸ hy 1
  · by_cases hz : p.2 ∈ P
    · simp only [extZero, if_pos hz]; exact c6
    · simp only [extZero, if_neg hz]; exact c7 _ (hHO _ _ hz)
  · by_cases hz : z ∈ P
    · simp only [extZero, if_pos hz]
    · simp only [extZero, if_neg hz, hH0 z hz]
  · by_cases hz : z ∈ P
    · simp only [extZero, if_pos hz]
    · simp only [extZero, if_neg hz, hH1 z hz]

/-- **The integral vanishes** if the homotopy ends at a map with values in `A`. -/
theorem integral_eq_zero_of_ends (hH1 : ∀ z ∉ P, H 1 z ∈ A) : X.surfaceIntegral (formPull τ v₀) = 0 := by
  obtain ⟨c, U₁, W, τ', c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := exists_collapse (X := X) hO h1 h2 h3 hU h0 hA hAU
  have hne : ∀ z ∈ P, ∀ᶠ y in 𝓝[≠] z, y ∉ P := fun z hz => by
    have := (hP.subset (sdiff_subset (t := {z}))).isClosed.isOpen_compl.mem_nhds (show z ∈ (P \ {z})ᶜ from fun h => h.2 rfl)
    filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with y a1 a2 a3 using a1 ⟨a3, a2⟩
  have e0 : X.surfaceIntegral (formPull τ v₀) = X.surfaceIntegral (formPull τ' (extZero P fun y => c (v₀ y))) :=
    surfaceIntegral_congr_finite (hP.union hN) fun z hz' => by
      have hz : z ∉ P := fun h => hz' (Or.inl h)
      rw [formPull_congr (extZero_eventuallyEq hP _ hz),
        c11 v₀ z (((hv₀ z hz).1 fun h => hz' (Or.inr h)).mdifferentiableAt one_ne_zero) (hH0 z hz ▸ hHO 0 z hz)]
  have e1 : X.surfaceIntegral (formPull τ' (fun _ : X.S => (0 : ℝ × V))) = 0 := by
    have : formPull τ' (fun _ : X.S => (0 : ℝ × V)) = fun _ => 0 := by
      funext y
      have h4 : X.areaMD (fun _ : X.S => (0 : ℝ × V)) y = 0 := mfderiv_const
      ext a b; simp [formPull, h4]
    rw [this]; exact surfaceIntegral_zero
  rw [e0, ← e1]
  refine integral_eq_of_homotopy_normed c5 c8 c9 c10 (contMDiff_extZero hP c1 c2 c3 c4 hv₀ fun z hz => ?_)
    contMDiff_const (continuous_extZero hP hH hend c1.continuous c2 c3 c4)
    (fun p => ?_) (fun z => ?_) fun z => ?_
  · filter_upwards [hend z hz U₁ c2 c3, hne z hz] with y hy hyP using hH0 y hyP ▸ hy 0
  · by_cases hz : p.2 ∈ P
    · simp only [extZero, if_pos hz]; exact c6
    · simp only [extZero, if_neg hz]; exact c7 _ (hHO _ _ hz)
  · by_cases hz : z ∈ P
    · simp only [extZero, if_pos hz]
    · simp only [extZero, if_neg hz, hH0 z hz]
  · by_cases hz : z ∈ P
    · simp only [extZero, if_pos hz]
    · simp only [extZero, if_neg hz]; exact c4 _ (c3 (hH1 z hz))

end Ends

end SFT
