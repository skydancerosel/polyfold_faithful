import SFT.Perturbation.ProductPositionCylVarDeriv

/-!
# Tools for the variations which are constant to first order

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 9.

* `clm_eq_of_smooth`: two bounded linear maps which agree on the smooth vectors are equal;
* `hasDerivAt_scDeriv_comp`, **`clm_scDeriv_eq_zero`**: if a function `Ψ` is constant along an sc-smooth map `g`, its differential vanishes on the image of `Dg(0)`;
* `hasFDerivAt_d_param`: the derivative of `d_y F(m, y)` in the parameter `m` is the differential of the derivative of `F` in `m`;
* **`exists_ne_zero_of_count`**: the count of dimensions for a family of variations.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open Perturbation.Change

/-! ## 1. Derivatives along sc-smooth maps -/

section Sc

variable {V G : ScBanach} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Two bounded linear maps which agree on the smooth vectors are equal. -/
theorem clm_eq_of_smooth {S T : V 0 →L[ℝ] P} (h : ∀ w ∈ V.smooth, S w = T w) : S = T :=
  ContinuousLinearMap.ext fun w => congrFun (Continuous.ext_on (V.dense_smooth 0) S.continuous T.continuous fun w hw => h w hw) w

/-- The derivative of `Ψ ∘ g` along a line. -/
theorem hasDerivAt_scDeriv_comp {U : Set (V 0)} (hU : IsOpen U) (h0 : (0 : V 0) ∈ U) {g : V 0 → G 0} (hg : IsScSmooth (E := V) (F := G) U g) {Ψ : G 0 → P} {Ψ' : G 0 →L[ℝ] P} (hΨ : HasFDerivAt Ψ Ψ' (g 0)) {w : V 0} (hw : w ∈ V.smooth) :
    HasDerivAt (fun t : ℝ => Ψ (g (t • w))) (Ψ' (scDeriv (E := V) (F := G) U g 0 w)) 0 :=
  hΨ.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_sc_line hU h0 hg hw) (by rw [zero_smul])

theorem tendsto_line (w : V 0) : Tendsto (fun t : ℝ => t • w) (𝓝 0) (𝓝 0) := by
  have h : Continuous fun t : ℝ => t • w := continuous_id.smul continuous_const
  simpa using h.tendsto 0

/-- **A function which is constant along `g` has a differential which vanishes on the image of `Dg(0)`.** -/
theorem clm_scDeriv_eq_zero {U : Set (V 0)} (hU : IsOpen U) (h0 : (0 : V 0) ∈ U) {g : V 0 → G 0} (hg : IsScSmooth (E := V) (F := G) U g) {Ψ : G 0 → P} {Ψ' : G 0 →L[ℝ] P} (hΨ : HasFDerivAt Ψ Ψ' (g 0)) {c : P} (hc : ∀ᶠ u in 𝓝 (0 : V 0), Ψ (g u) = c)
    (w : V 0) : Ψ' (scDeriv (E := V) (F := G) U g 0 w) = 0 := by
  have h1 : Ψ'.comp (scDeriv (E := V) (F := G) U g 0) = 0 := clm_eq_of_smooth fun w hw =>
    (hasDerivAt_scDeriv_comp hU h0 hg hΨ hw).unique ((hasDerivAt_const (0 : ℝ) c).congr_of_eventuallyEq ((tendsto_line w).eventually hc))
  exact congrArg (fun T : V 0 →L[ℝ] P => T w) h1

/-- Two functions along two sc-smooth maps. -/
theorem clm_scDeriv_eq {G' : ScBanach} {U U' : Set (V 0)} (hU : IsOpen U) (h0 : (0 : V 0) ∈ U) (hU' : IsOpen U') (h0' : (0 : V 0) ∈ U') {g : V 0 → G 0} (hg : IsScSmooth (E := V) (F := G) U g) {g' : V 0 → G' 0} (hg' : IsScSmooth (E := V) (F := G') U' g')
    {Ψ : G 0 → P} {Ψ' : G 0 →L[ℝ] P} (hΨ : HasFDerivAt Ψ Ψ' (g 0)) {Θ : G' 0 → P} {Θ' : G' 0 →L[ℝ] P} (hΘ : HasFDerivAt Θ Θ' (g' 0)) (hc : ∀ᶠ u in 𝓝 (0 : V 0), Ψ (g u) = Θ (g' u)) (w : V 0) :
    Ψ' (scDeriv (E := V) (F := G) U g 0 w) = Θ' (scDeriv (E := V) (F := G') U' g' 0 w) := by
  have h1 : Ψ'.comp (scDeriv (E := V) (F := G) U g 0) = Θ'.comp (scDeriv (E := V) (F := G') U' g' 0) := clm_eq_of_smooth fun w hw =>
    (hasDerivAt_scDeriv_comp hU h0 hg hΨ hw).unique ((hasDerivAt_scDeriv_comp hU' h0' hg' hΘ hw).congr_of_eventuallyEq ((tendsto_line w).eventually hc))
  exact congrArg (fun T : V 0 →L[ℝ] P => T w) h1

end Sc

/-! ## 2. Mixed derivatives -/

/-- **The differential in the point and the derivative in the parameter commute.** -/
theorem hasFDerivAt_d_param {Y : NodedSurface} {M V : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup V] [NormedSpace ℝ V] {F : M × Y.S → V} {m₀ : M} {y : Y.S} (hF : ContMDiffAt (𝓘(ℝ, M).prod 𝓘(ℝ, E2)) 𝓘(ℝ, V) ∞ F (m₀, y)) (v : E2) :
    ∃ T : M →L[ℝ] V, HasFDerivAt (fun m => Y.d (fun x => F (m, x)) y v) T m₀ ∧ ∀ m, T m = Y.d (fun x => fderiv ℝ (fun a => F (a, x)) m₀ m) y v := by
  obtain ⟨φ, hφ⟩ := Y.exists_isHolChart y
  have hl : φ.symm (φ y) = y := φ.left_inv hφ.1
  have hsym : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ φ.symm (φ y) := hφ.smooth_symm _ (φ.map_source hφ.1)
  let f : M × ℂ → V := fun p => F (p.1, φ.symm p.2)
  have h1 : ContDiffAt ℝ ∞ f (m₀, φ y) := by
    refine contMDiffAt_iff_contDiffAt.1 ?_
    have h1 : ContMDiffAt 𝓘(ℝ, M × ℂ) (𝓘(ℝ, M).prod 𝓘(ℝ, E2)) ∞ (fun p : M × ℂ => (p.1, φ.symm p.2)) (m₀, φ y) :=
      (contDiff_fst.contMDiff.contMDiffAt).prodMk (ContMDiffAt.comp (g := φ.symm) (m₀, φ y) hsym contDiff_snd.contMDiff.contMDiffAt)
    refine ContMDiffAt.comp (g := F) (f := fun p : M × ℂ => (p.1, φ.symm p.2)) (m₀, φ y) ?_ h1
    change ContMDiffAt _ _ _ F (m₀, φ.symm (φ y)); rwa [hl]
  have h2 : ContDiffAt ℝ 2 f (m₀, φ y) := contDiffAt_infty.1 h1 2
  have hD1 : ContDiffAt ℝ 1 (fderiv ℝ f) (m₀, φ y) := h2.fderiv_right (m := 1) (by norm_num [one_add_one_eq_two])
  have hD2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (m₀, φ y)) (m₀, φ y) := (hD1.differentiableAt one_ne_zero).hasFDerivAt
  have hS := (h2.isSymmSndFDerivAt (by simp)).eq
  have hd : ∀ᶠ p in 𝓝 (m₀, φ y), DifferentiableAt ℝ f p := (h2.eventually (by simp)).mono fun p hp => hp.differentiableAt (by simp)
  have hs1 : ∀ᶠ p in 𝓝 (m₀, y), ContMDiffAt (𝓘(ℝ, M).prod 𝓘(ℝ, E2)) 𝓘(ℝ, V) 1 F p := by
    have hI : IsManifold 𝓘(ℝ, E2) 1 Y.S := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
    exact (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hF.of_le (by exact_mod_cast le_top))
  let c : ℂ := Y.dφ φ y v
  -- the derivative in the parameter
  have tm : Tendsto (fun m : M => (m, φ y)) (𝓝 m₀) (𝓝 (m₀, φ y)) := (Continuous.prodMk_left (φ y)).tendsto m₀
  have tz : Tendsto (fun z : ℂ => (m₀, z)) (𝓝 (φ y)) (𝓝 (m₀, φ y)) := (Continuous.prodMk_right m₀).tendsto (φ y)
  have k1 : ∀ᶠ m in 𝓝 m₀, Y.d (fun x => F (m, x)) y v = fderiv ℝ f (m, φ y) (0, c) := by
    filter_upwards [tm.eventually hd, ((Continuous.prodMk_left y).tendsto m₀).eventually hs1] with m a1 a2
    have a3 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, V) (fun x => F (m, x)) y := (ContMDiffAt.comp (g := F) (f := fun x : Y.S => (m, x)) y a2 (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt one_ne_zero
    rw [d_cylChart hφ hφ.1 a3]
    have a4 := (HasFDerivAt.comp (g := f) (φ y) a1.hasFDerivAt (hasFDerivAt_prodMk_right m (φ y))).fderiv
    exact congrArg (fun T : ℂ →L[ℝ] V => T c) a4
  have h3 := (HasFDerivAt.comp (g := fderiv ℝ f) m₀ hD2 (hasFDerivAt_prodMk_left m₀ (φ y))).clm_apply (hasFDerivAt_const ((0 : M), c) m₀)
  refine ⟨_, h3.congr_of_eventuallyEq k1, fun m => ?_⟩
  -- the differential of the derivative
  have k2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, V) (fun x => fderiv ℝ (fun a => F (a, x)) m₀ m) y := (contMDiffAt_fderiv_param hF m).mdifferentiableAt (by simp)
  have k3 : (fun z => fderiv ℝ (fun a => F (a, φ.symm z)) m₀ m) =ᶠ[𝓝 (φ y)] fun z => fderiv ℝ f (m₀, z) (m, 0) := by
    filter_upwards [tz.eventually hd] with z a1
    have a4 := (HasFDerivAt.comp (g := f) (f := fun a : M => (a, z)) m₀ a1.hasFDerivAt (hasFDerivAt_prodMk_left m₀ z)).fderiv
    exact congrArg (fun T : M →L[ℝ] V => T m) a4
  have h4 := (HasFDerivAt.comp (g := fderiv ℝ f) (φ y) hD2 (hasFDerivAt_prodMk_right m₀ (φ y))).clm_apply (hasFDerivAt_const (m, (0 : ℂ)) (φ y))
  have h5 : fderiv ℝ (fun z => fderiv ℝ f (m₀, z) (m, 0)) (φ y) = _ := h4.fderiv
  rw [d_cylChart hφ hφ.1 k2, k3.fderiv_eq, h5]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, _root_.zero_apply, map_zero, zero_add, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
  exact hS _ _

/-! ## 3. A count of dimensions -/

/-- **The count.** Let `η` be a linear map on `P × ℝ` with values in a space of dimension at most `a`, and `κ` a linear map from the kernel of `η` to a space of dimension at most `b`, where `a + b ≤ dim P`. Then there is `(y, s) ≠ 0` with `η(y, s) = 0` and `κ(y, s) = 0`. -/
theorem exists_ne_zero_of_count {P D K : Type*} [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P] [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D] [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K] (η : P × ℝ →ₗ[ℝ] D) (κ : LinearMap.ker η →ₗ[ℝ] K)
    (h : Module.finrank ℝ D + Module.finrank ℝ K ≤ Module.finrank ℝ P) : ∃ x : LinearMap.ker η, x ≠ 0 ∧ κ x = 0 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker η
  have h2 := Submodule.finrank_le (LinearMap.range η)
  rw [Module.finrank_prod, Module.finrank_self] at h1
  have h3 : LinearMap.ker κ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by omega)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h3
  exact ⟨x, hx0, hx⟩

end SFT
