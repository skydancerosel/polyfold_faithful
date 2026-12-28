import SFT.Perturbation.InductionCylOrbit

/-!
# The derivatives of a holomorphic building at a point in polar coordinates

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 3.

Let `(a, u)` be a holomorphic building, `x` a point of its domain and `φ = e^{-2π(s+it)}` a holomorphic coordinate at `x`.

* `exists_polar_change`, `polar_change`: the derivatives `∂_s`, `∂_t` of a function in the polar coordinates of two holomorphic charts at `x` have the same limits for `s → ∞`.
* `end_derivs`: the derivatives of a function which converges to `s B + q(t)`.
* `Building.IsHolomorphic.contMDiffAt`: a holomorphic building is smooth off the punctures and the nodal points.
* **`Building.IsHolomorphic.end_derivs`**: in every holomorphic coordinate at `x` the derivatives of `a` and `ε ∘ u` are bounded for `s → ∞`, and `∂_t a → 0`, `∂_s ε(u) → 0`. The point `x` can be a puncture, a nodal point or another point.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff MatrixGroups
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open NodedSurface

/-! ## 1. Derivatives in polar coordinates -/

section Polar

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : NodedSurface} {x : X.S} {φ φ' : OpenPartialHomeomorph X.S ℂ}

/-- The ends `s → ∞`. -/
local notation "𝓔" => comap (Prod.fst : ℝ × ℝ → ℝ) atTop

/-- `e^{-2π(s+it)} → 0` for `s → ∞`. -/
theorem tendsto_expPolar_atTop : Tendsto expPolar 𝓔 (𝓝 0) := fun U hU => by
  obtain ⟨s, hs⟩ := AreaR.areaR_exists_s_mem hU
  exact mem_comap.2 ⟨Ici s, Ici_mem_atTop s, fun p hp => hs p hp⟩

/-- The norm of a linear map on `ℝ × ℝ`. -/
theorem norm_le_unit_vectors (L : ℝ × ℝ →L[ℝ] V) : ‖L‖ ≤ ‖L (1, 0)‖ + ‖L (0, 1)‖ := by
  refine L.opNorm_le_bound (by positivity) fun v => ?_
  have h1 : L v = v.1 • L (1, 0) + v.2 • L (0, 1) := by rw [← map_smul, ← map_smul, ← map_add]; simp
  rw [h1, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, mul_comm]
  · exact mul_le_mul_of_nonneg_left (norm_fst_le v) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_left (norm_snd_le v) (norm_nonneg _)

/-- **Smooth functions of `e^{-2π(s+it)}`** have derivatives which tend to `0` for `s → ∞`. -/
theorem tendsto_fderiv_expPolar {G : ℂ → V} (h : ContDiffAt ℝ 1 G 0) : Tendsto (fun p => fderiv ℝ (fun p => G (expPolar p)) p) 𝓔 (𝓝 0) := by
  have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), DifferentiableAt ℝ G w := (h.eventually (by simp)).mono fun w hw => hw.differentiableAt (by simp)
  have h2 : Tendsto (fun p => (fderiv ℝ G (expPolar p)).comp (expPolar p • areaPLin)) 𝓔 (𝓝 ((fderiv ℝ G 0).comp ((0 : ℂ) • areaPLin))) :=
    (isBoundedBilinearMap_comp (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℂ) (G := V)).continuous.continuousAt.tendsto.comp
      (((h.fderiv_right (m := 0) (by simp)).continuousAt.tendsto.comp tendsto_expPolar_atTop).prodMk_nhds (tendsto_expPolar_atTop.smul_const areaPLin))
  rw [zero_smul, ContinuousLinearMap.comp_zero] at h2
  refine h2.congr' ((tendsto_expPolar_atTop.eventually h1).mono fun p hp => ?_)
  exact (hp.hasFDerivAt.comp p (areaP_hasFDerivAt_expPolar p)).fderiv.symm

/-- **The change of the holomorphic coordinate.** -/
theorem exists_polar_change [FiniteDimensional ℝ V] (hφ : X.IsHolChart φ x) (hφ' : X.IsHolChart φ' x) {h : X.S → V} (hh : ∀ᶠ y in 𝓝[≠] x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V) ∞ h y)
    (hb : ∃ C, ∀ᶠ p in 𝓔, ‖fderiv ℝ (fun p => h (X.polar φ p)) p‖ ≤ C) :
    ∃ θ : ℝ × ℝ → ℝ × ℝ, Tendsto θ 𝓔 𝓔 ∧ Tendsto (fun p => fderiv ℝ (fun p => h (X.polar φ' p)) p - fderiv ℝ (fun p => h (X.polar φ p)) (θ p)) 𝓔 (𝓝 0) := by
  obtain ⟨hψ, hψ0, hd⟩ := hφ.analytic_change hφ'
  obtain ⟨g, hg, hgψ, hg0⟩ := exists_log hψ hψ0 hd
  obtain ⟨s₁, hs₁⟩ := hφ'.exists_polar_mem (mem_nhdsWithin_of_mem_nhds (φ.open_source.mem_nhds hφ.1))
  obtain ⟨s₂, hs₂⟩ := AreaR.areaR_exists_s_mem hgψ
  let G : ℂ → ℝ × ℝ := fun w => ((g w).re, (g w).im)
  have hG : ContDiff ℝ ∞ G := (Complex.reCLM.contDiff.comp hg).prodMk (Complex.imCLM.contDiff.comp hg)
  let θ : ℝ × ℝ → ℝ × ℝ := fun p => p + G (expPolar p)
  have hpt : ∀ p : ℝ × ℝ, max s₁ s₂ ≤ p.1 → X.polar φ (θ p) = X.polar φ' p := fun p hp => by
    have e1 := hs₂ p ((le_max_right _ _).trans hp)
    have e2 := (hs₁ p ((le_max_left _ _).trans hp)).2
    change X.polar φ (p.1 + (g (expPolar p)).re, p.2 + (g (expPolar p)).im) = _
    rw [polar, ← expPolar_mul_exp, ← e1]
    exact φ.left_inv e2
  have hθ : Tendsto θ 𝓔 𝓔 := by
    refine tendsto_comap_iff.2 ?_
    have h1 : Tendsto (fun p : ℝ × ℝ => (G (expPolar p)).1) 𝓔 (𝓝 (G 0).1) := ((continuous_fst.comp hG.continuous).tendsto 0).comp tendsto_expPolar_atTop
    exact tendsto_comap.atTop_add h1
  refine ⟨θ, hθ, ?_⟩
  obtain ⟨C, hC⟩ := hb
  obtain ⟨s₃, hs₃⟩ := hφ.exists_smooth_polar hh
  have ev : ∀ s : ℝ, ∀ᶠ p : ℝ × ℝ in 𝓔, s ≤ p.1 := fun s => mem_comap.2 ⟨Ici s, Ici_mem_atTop s, fun p hp => hp⟩
  have h2 := (tendsto_fderiv_expPolar (hG.contDiffAt.of_le (by simp)) : Tendsto (fun p => fderiv ℝ (fun p => G (expPolar p)) p) 𝓔 (𝓝 0)).norm.const_mul C
  rw [norm_zero, mul_zero] at h2
  refine squeeze_zero_norm' ?_ h2
  filter_upwards [hθ.eventually hC, hθ.eventually (ev s₃), ev (max s₁ s₂ + 1)] with p k1 k2 k3
  have k4 : (fun p => h (X.polar φ' p)) =ᶠ[𝓝 p] fun p => h (X.polar φ (θ p)) := by
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds (show max s₁ s₂ < p.1 by linarith))] with q hq
    rw [hpt q (le_of_lt hq)]
  have k5 : DifferentiableAt ℝ (fun p => G (expPolar p)) p := (hG.differentiable (by simp) _).comp p (areaP_hasFDerivAt_expPolar p).differentiableAt
  have k6 : HasFDerivAt θ (ContinuousLinearMap.id ℝ (ℝ × ℝ) + fderiv ℝ (fun p => G (expPolar p)) p) p := (hasFDerivAt_id p).add k5.hasFDerivAt
  have k7 := (((hs₃ (θ p) k2).2.2.differentiableAt (by simp)).hasFDerivAt.comp p k6).congr_of_eventuallyEq k4
  rw [k7.fderiv, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_id, add_sub_cancel_left]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right k1 (norm_nonneg _))

/-- The form in which the change of the coordinate is used. -/
theorem polar_change [FiniteDimensional ℝ V] (hφ : X.IsHolChart φ x) (hφ' : X.IsHolChart φ' x) {h : X.S → V} (hh : ∀ᶠ y in 𝓝[≠] x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V) ∞ h y)
    (hb : ∃ C, ∀ᶠ p in 𝓔, ‖fderiv ℝ (fun p => h (X.polar φ p)) p‖ ≤ C) :
    (∃ C, ∀ᶠ p in 𝓔, ‖fderiv ℝ (fun p => h (X.polar φ' p)) p‖ ≤ C) ∧
      ∀ v, Tendsto (fun p => fderiv ℝ (fun p => h (X.polar φ p)) p v) 𝓔 (𝓝 0) → Tendsto (fun p => fderiv ℝ (fun p => h (X.polar φ' p)) p v) 𝓔 (𝓝 0) := by
  obtain ⟨θ, h1, h2⟩ := exists_polar_change hφ hφ' hh hb
  constructor
  · obtain ⟨C, hC⟩ := hb
    refine ⟨1 + C, ?_⟩
    filter_upwards [h1.eventually hC, h2.norm.eventually (ge_mem_nhds (by rw [norm_zero]; exact one_pos))] with p k1 k2
    exact (norm_le_norm_sub_add _ _).trans (add_le_add k2 k1)
  · intro v hv
    have h3 := (((ContinuousLinearMap.apply ℝ V v).continuous.tendsto _).comp h2).add (hv.comp h1)
    rw [map_zero, add_zero] at h3
    exact h3.congr fun p => by simp

/-- **Derivatives at a cylindrical end.** -/
theorem end_derivs [FiniteDimensional ℝ V] {δ : ℝ} (hδ : 0 < δ) (hφ : X.IsHolChart φ x) {h : X.S → V} (hh : ∀ᶠ y in 𝓝[≠] x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V) ∞ h y) {B : V} {q : ℝ → V} (hq : ContDiff ℝ ∞ q) (hp : ∀ t, q (t + 1) = q t)
    (he : P1WiEnd 3 δ fun p => h (X.polar φ p) - (p.1 • B + q p.2)) :
    (∃ C, ∀ᶠ p in 𝓔, ‖fderiv ℝ (fun p => h (X.polar φ p)) p‖ ≤ C) ∧ Tendsto (fun p => fderiv ℝ (fun p => h (X.polar φ p)) p (1, 0)) 𝓔 (𝓝 B) ∧
      Tendsto (fun p => fderiv ℝ (fun p => h (X.polar φ p)) p (0, 1) - deriv q p.2) 𝓔 (𝓝 0) := by
  obtain ⟨h1, h2⟩ := end_fderiv (k := 2) le_rfl he
  have h1 := tendsto_of_end le_rfl hδ h1
  have h2 := tendsto_of_end le_rfl hδ h2
  obtain ⟨s, hs⟩ := hφ.exists_smooth_polar hh
  have ev : ∀ᶠ p : ℝ × ℝ in 𝓔, s ≤ p.1 := mem_comap.2 ⟨Ici s, Ici_mem_atTop s, fun p hp => hp⟩
  have hd : ∀ᶠ p in 𝓔, ∀ v, fderiv ℝ (fun p => h (X.polar φ p) - (p.1 • B + q p.2)) p v = fderiv ℝ (fun p => h (X.polar φ p)) p v - (v.1 • B + v.2 • deriv q p.2) := ev.mono fun p hp v => by
    have k1 := ((hs p hp).2.2.differentiableAt (by simp)).hasFDerivAt
    have k2 : HasFDerivAt (fun p : ℝ × ℝ => p.1 • B + q p.2) _ p := (hasFDerivAt_fst.smul_const B).add (((hq.differentiable (by simp) p.2).hasDerivAt.hasFDerivAt).comp p hasFDerivAt_snd)
    have k3 : HasFDerivAt (fun p => h (X.polar φ p) - (p.1 • B + q p.2)) _ p := k1.sub k2
    rw [k3.fderiv]; simp
  have h3 : Tendsto (fun p => fderiv ℝ (fun p => h (X.polar φ p)) p (1, 0)) 𝓔 (𝓝 B) := by
    have := (h1.congr' (hd.mono fun p hp => hp (1, 0))).add_const B
    rw [zero_add] at this
    exact this.congr fun p => by simp
  have h4 : Tendsto (fun p => fderiv ℝ (fun p => h (X.polar φ p)) p (0, 1) - deriv q p.2) 𝓔 (𝓝 0) := (h2.congr' (hd.mono fun p hp => hp (0, 1))).congr fun p => by simp
  refine ⟨?_, h3, h4⟩
  have hper : Function.Periodic (deriv q) 1 := fun t => by rw [← deriv_comp_add_const]; exact congrArg (deriv · t) (funext hp)
  obtain ⟨C, hC⟩ := (hper.compact_of_continuous one_ne_zero (hq.continuous_deriv (by simp))).isBounded.exists_norm_le
  refine ⟨(‖B‖ + 1) + (1 + C), ?_⟩
  filter_upwards [h3.norm.eventually (ge_mem_nhds (lt_add_one _)), h4.norm.eventually (ge_mem_nhds (by rw [norm_zero]; exact one_pos))] with p k1 k2
  exact (norm_le_unit_vectors _).trans (add_le_add k1 ((norm_le_norm_sub_add _ _).trans (add_le_add k2 (hC _ (mem_range_self _)))))

end Polar

/-! ## 2. Holomorphic buildings at the ends of a sphere -/

namespace Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} {α : Building H 3 (δ.δ 0).δ}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ε : Q → V}

/-- A holomorphic building is smooth off the punctures and the nodal points. -/
theorem IsHolomorphic.contMDiffAt (hα : α.IsHolomorphic) {y : α.dom.S} (hy : y ∉ (α.ends δ).pts) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ α.data.a y ∧ ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ α.data.u y :=
  contMDiffAt_of_holomorphicAt hy (Eventually.of_forall fun z => congrFun (crSection_eq_zero_iff.2 hα) z)

/-- **The derivatives of a holomorphic building at a point `x` in polar coordinates**: for `s → ∞` the derivatives of `a` and `ε ∘ u` are bounded, and `∂_t a → 0`, `∂_s ε(u) → 0`. The point `x` can be a puncture, a nodal point or another point. -/
theorem IsHolomorphic.end_derivs (hα : α.IsHolomorphic) (hε : IsProperEmbedding E ε) {x : α.dom.S} {φ : OpenPartialHomeomorph α.dom.S ℂ} (hφ : α.dom.IsHolChart φ x) :
    (∃ C, ∀ᶠ p in comap (Prod.fst : ℝ × ℝ → ℝ) atTop, ‖fderiv ℝ (fun p => α.data.a (α.dom.polar φ p)) p‖ ≤ C) ∧
      Tendsto (fun p => fderiv ℝ (fun p => α.data.a (α.dom.polar φ p)) p (0, 1)) (comap (Prod.fst : ℝ × ℝ → ℝ) atTop) (𝓝 0) ∧
      Tendsto (fun p => fderiv ℝ (fun p => ε (α.data.u (α.dom.polar φ p))) p (1, 0)) (comap (Prod.fst : ℝ × ℝ → ℝ) atTop) (𝓝 0) := by
  have hs : ∀ y ∉ (α.ends δ).pts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V) ∞ (fun y => ε (α.data.u y)) y := fun y hy => (hε.contMDiff _).comp y (hα.contMDiffAt hy).2
  by_cases hx : x ∈ (α.ends δ).pts
  · have ev : ∀ᶠ y in 𝓝[≠] x, y ∉ (α.ends δ).pts := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (((α.ends δ).finite_pts.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (show x ∈ ((α.ends δ).pts \ {x})ᶜ from fun h => h.2 rfl)), self_mem_nhdsWithin] with y h1 h2 h3
      exact h1 ⟨h3, h2⟩
    have ea := ev.mono fun y hy => (hα.contMDiffAt hy).1
    have eu := ev.mono fun y hy => hs y hy
    obtain ⟨φ₀, h0, A, c, q, q1, q2, -, q4, q5⟩ := α.isLevel_zero.isCylMap.end_ x hx
    have hw := (α.ends δ).w_pos 0 x
    obtain ⟨a1, a2, a3⟩ := SFT.end_derivs (h := α.data.a) hw h0 ea (B := A) (q := fun _ => c) contDiff_const (fun _ => rfl) (by
      refine q4.congr (s₁ := 0) fun p _ => ?_
      rw [smul_eq_mul, mul_comm])
    obtain ⟨u1, u2, -⟩ := SFT.end_derivs (h := fun y => ε (α.data.u y)) hw h0 eu (B := 0) (q := fun t => ε (q t)) (contMDiff_iff_contDiff.1 (hε.contMDiff.comp q1)) (fun t => by rw [q2]) (by
      refine end_of_scalar hw.le fun ℓ => ?_
      refine (q5 (fun q => ℓ (ε q)) (ℓ.contDiff.contMDiff.comp hε.contMDiff)).congr (s₁ := 0) fun p _ => ?_
      rw [smul_zero, zero_add, map_sub])
    have a3 : Tendsto (fun p => fderiv ℝ (fun p => α.data.a (α.dom.polar φ₀ p)) p (0, 1)) (comap (Prod.fst : ℝ × ℝ → ℝ) atTop) (𝓝 0) := a3.congr fun p => by simp
    obtain ⟨b1, b2⟩ := polar_change h0 hφ ea a1
    exact ⟨b1, b2 _ a3, (polar_change h0 hφ eu u1).2 _ u2⟩
  · have h1 : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {h : α.dom.S → W}, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, W) ∞ h x → Tendsto (fun p => fderiv ℝ (fun p => h (α.dom.polar φ p)) p) (comap (Prod.fst : ℝ × ℝ → ℝ) atTop) (𝓝 0) := fun {W _ _ h} hh => by
      have ht : (0 : ℂ) ∈ φ.target := hφ.2.1 ▸ φ.map_source hφ.1
      have h0 : φ.symm 0 = x := by rw [← hφ.2.1, φ.left_inv hφ.1]
      have h2 : ContDiffAt ℝ ∞ (fun z => h (φ.symm z)) 0 := contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := h) 0 (h0.symm ▸ hh) (hφ.smooth_symm _ ht))
      exact tendsto_fderiv_expPolar (contDiffAt_infty.1 h2 1)
    have a1 := h1 (hα.contMDiffAt hx).1
    have a2 := h1 (hs x hx)
    refine ⟨⟨1, (a1.norm.eventually (ge_mem_nhds (by rw [norm_zero]; exact one_pos)))⟩, ?_, ?_⟩
    · have := ((ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).continuous.tendsto _).comp a1
      rwa [map_zero] at this
    · have := ((ContinuousLinearMap.apply ℝ V ((1, 0) : ℝ × ℝ)).continuous.tendsto _).comp a2
      rwa [map_zero] at this

end Building

end SFT
