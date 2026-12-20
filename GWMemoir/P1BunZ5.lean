import GWMemoir.NTBundleG4

/-!
# Elliptic regularity of the Cauchy–Riemann equation in dimension two

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9: the
zeros of `∂̄_J` are the holomorphic objects, which are smooth), for maps from an open set of the
plane to a real plane `E` with a linear complex structure `J` (`J² = -1`).

* `p1bz5T`: the real isomorphism `ℂ → E`, `z ↦ re z • v + im z • J v` (`v ≠ 0`), with
  `T(i z) = J T(z)` (`p1bz5T_I`);
* **`p1bz5_contDiffOn_of_cr`**: a map `g : ℂ → E`, real differentiable on an open set `U` with
  `dg(i v) = J dg(v)` there, is `C^∞` on `U` (it is `T` of a complex differentiable map,
  `DifferentiableOn.contDiffOn`);
* **`p1bz5_contDiffOn_of_cyl`**: the same on the cylinder: `F : ℝ × ℝ → E` real differentiable
  on an open set `V` with `∂_s F + J ∂_t F = 0` there is `C^∞` on `V`.
-/

set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

section CR

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {J : E →L[ℝ] E}

/-- The real linear map `z ↦ re z • v + im z • J v`. -/
def p1bz5T (J : E →L[ℝ] E) (v : E) : ℂ →L[ℝ] E :=
  Complex.reCLM.smulRight v + Complex.imCLM.smulRight (J v)

lemma p1bz5T_apply (v : E) (z : ℂ) : p1bz5T J v z = z.re • v + z.im • J v := rfl

/-- **`T(i z) = J T(z)`.** -/
lemma p1bz5T_I (hJ : ∀ e, J (J e) = -e) (v : E) (z : ℂ) :
    p1bz5T J v (Complex.I * z) = J (p1bz5T J v z) := by
  simp only [p1bz5T_apply, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub, Complex.mul_im, map_add, map_smul, hJ, neg_smul, smul_neg]
  module

lemma p1bz5T_eq_zero (hJ : ∀ e, J (J e) = -e) {v : E} (hv : v ≠ 0) {z : ℂ}
    (hz : p1bz5T J v z = 0) : z = 0 := by
  change z.re • v + z.im • J v = 0 at hz
  have h2 : z.re • J v - z.im • v = 0 := by
    have := congrArg J hz
    rw [map_add, map_smul, map_smul, hJ, map_zero, smul_neg] at this
    rw [sub_eq_add_neg]; exact this
  have h3 : (z.re ^ 2 + z.im ^ 2) • v = 0 := by
    have e : (z.re ^ 2 + z.im ^ 2) • v = z.re • (z.re • v + z.im • J v) -
        z.im • (z.re • J v - z.im • v) := by
      simp only [smul_add, smul_sub, smul_smul]
      rw [mul_comm z.im z.re]
      module
    rw [e, hz, h2, smul_zero, smul_zero, sub_zero]
  have h4 : z.re ^ 2 + z.im ^ 2 = 0 := by
    rcases smul_eq_zero.1 h3 with h | h
    · exact h
    · exact absurd h hv
  have hr : z.re = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  have hi : z.im = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  exact Complex.ext hr hi

lemma p1bz5T_injective (hJ : ∀ e, J (J e) = -e) {v : E} (hv : v ≠ 0) :
    Injective (p1bz5T J v) := fun z₁ z₂ h =>
  sub_eq_zero.1 (p1bz5T_eq_zero hJ hv (by rw [map_sub, h, sub_self]))

/-- **`T` as a real isomorphism** `ℂ ≃ E`, for `dim E = 2`. -/
def p1bz5Te (hdim : Module.finrank ℝ E = 2) (hJ : ∀ e, J (J e) = -e) {v : E} (hv : v ≠ 0) :
    ℂ ≃L[ℝ] E :=
  LinearEquiv.toContinuousLinearEquiv (LinearEquiv.ofBijective (p1bz5T J v : ℂ →ₗ[ℝ] E)
    ⟨p1bz5T_injective hJ hv, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Complex.finrank_real_complex, hdim])).1 (p1bz5T_injective hJ hv)⟩)

lemma p1bz5Te_apply (hdim : Module.finrank ℝ E = 2) (hJ : ∀ e, J (J e) = -e) {v : E}
    (hv : v ≠ 0) (z : ℂ) : p1bz5Te hdim hJ hv z = p1bz5T J v z := rfl

/-- A real linear map `ℂ → ℂ` commuting with `i` is complex linear. -/
lemma p1bz5_clm_of_I {L : ℂ →L[ℝ] ℂ} (hL : ∀ v, L (Complex.I * v) = Complex.I * L v) :
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (L 1)).restrictScalars ℝ = L := by
  ext1 z
  change z * L 1 = L z
  have hz : z = (z.re : ℝ) • (1 : ℂ) + (z.im : ℝ) • (Complex.I * 1) := by
    apply Complex.ext <;> simp
  conv_rhs => rw [hz]
  rw [map_add, map_smul, map_smul, hL, Complex.real_smul, Complex.real_smul]
  conv_lhs => rw [← Complex.re_add_im z]
  ring

/-- **Elliptic regularity of `∂̄` in dimension two**: a map `g : ℂ → E`, `dim E = 2`, real
differentiable on an open set `U` with `dg(i v) = J dg(v)` there (`J² = -1`), is `C^∞` on
`U`. -/
theorem p1bz5_contDiffOn_of_cr (hdim : Module.finrank ℝ E = 2) (hJ : ∀ e, J (J e) = -e)
    {g : ℂ → E} {U : Set ℂ} (hU : IsOpen U) (hd : ∀ w ∈ U, DifferentiableAt ℝ g w)
    (hcr : ∀ w ∈ U, ∀ v, fderiv ℝ g w (Complex.I * v) = J (fderiv ℝ g w v)) :
    ContDiffOn ℝ ∞ g U := by
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hdim
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  set T := p1bz5Te hdim hJ hv
  have hTI : ∀ e, T.symm (J e) = Complex.I * T.symm e := fun e => by
    apply T.injective
    rw [T.apply_symm_apply, p1bz5Te_apply, p1bz5T_I hJ, ← p1bz5Te_apply hdim hJ hv,
      T.apply_symm_apply]
  set f : ℂ → ℂ := T.symm ∘ g
  have hf : DifferentiableOn ℂ f U := by
    intro w hw
    have hfd : HasFDerivAt f ((T.symm : E →L[ℝ] ℂ).comp (fderiv ℝ g w)) w :=
      (T.symm : E →L[ℝ] ℂ).hasFDerivAt.comp w (hd w hw).hasFDerivAt
    have hI : ∀ u, ((T.symm : E →L[ℝ] ℂ).comp (fderiv ℝ g w)) (Complex.I * u) =
        Complex.I * ((T.symm : E →L[ℝ] ℂ).comp (fderiv ℝ g w)) u := fun u => by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      rw [hcr w hw u, hTI]
    exact (hasFDerivAt_of_restrictScalars ℝ hfd (p1bz5_clm_of_I hI)).differentiableAt
      |>.differentiableWithinAt
  have hc : ContDiffOn ℝ ∞ f U := (hf.contDiffOn hU).restrict_scalars ℝ
  have e : g = T ∘ f := funext fun w => by simp [f]
  rw [e]
  exact T.contDiff.comp_contDiffOn hc

/-- **Elliptic regularity on the cylinder**: `F : ℝ × ℝ → E`, `dim E = 2`, real differentiable
on an open set `V` with `∂_s F + J ∂_t F = 0` there, is `C^∞` on `V`. -/
theorem p1bz5_contDiffOn_of_cyl (hdim : Module.finrank ℝ E = 2) (hJ : ∀ e, J (J e) = -e)
    {F : ℝ × ℝ → E} {V : Set (ℝ × ℝ)} (hV : IsOpen V) (hd : ∀ x ∈ V, DifferentiableAt ℝ F x)
    (hcr : ∀ x ∈ V, fderiv ℝ F x (1, 0) + J (fderiv ℝ F x (0, 1)) = 0) :
    ContDiffOn ℝ ∞ F V := by
  set P : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
  set U : Set ℂ := P ⁻¹' V
  have hU : IsOpen U := hV.preimage P.continuous
  set g : ℂ → E := F ∘ P
  have hdg : ∀ w ∈ U, HasFDerivAt g ((fderiv ℝ F (P w)).comp (P : ℂ →L[ℝ] ℝ × ℝ)) w :=
    fun w hw => (hd _ hw).hasFDerivAt.comp w P.hasFDerivAt
  have hP : ∀ u : ℂ, P u = u.re • ((1 : ℝ), (0 : ℝ)) + u.im • ((0 : ℝ), (1 : ℝ)) := fun u => by
    ext <;> simp [P]
  have hg : ContDiffOn ℝ ∞ g U := by
    refine p1bz5_contDiffOn_of_cr hdim hJ hU (fun w hw => (hdg w hw).differentiableAt)
      fun w hw u => ?_
    rw [(hdg w hw).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    have hA : fderiv ℝ F (P w) (1, 0) = -J (fderiv ℝ F (P w) (0, 1)) :=
      eq_neg_of_add_eq_zero_left (hcr (P w) hw)
    rw [hP (Complex.I * u), hP u]
    simp only [map_add, map_smul, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      zero_sub, Complex.mul_im, hA, map_neg, hJ]
    module
  have e : F = g ∘ P.symm := funext fun x => by simp [g]
  rw [e]
  refine hg.comp P.symm.contDiff.contDiffOn ?_
  intro x hx
  change P (P.symm x) ∈ V
  rwa [P.apply_symm_apply]

end CR

/-! ## 2. The glued map under the `C¹` regularity off the nodal points -/

open Neck (IsCutoff glLength glTwist isCutoff_stdCutoff)

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-- **The `C¹` regularity of `η` off the nodal points**: `exp_{u₀}(η)` is differentiable on the
main sphere off `e₂`, and `η` is differentiable on the ghost sphere off `e₂`.  It holds for every
point of small norm of a chart (`H³_loc ⊂ C¹`, `GWMemoir.p1bz6_regD`), smooth or not. -/
structure P1NGlRegD (η : Section E2 twoSpheres) : Prop where
  main : ∀ y : S2, y ≠ pt 2 →
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => p1NPre p1NLoc η (Sum.inl y)) y
  ghost : ∀ y : S2, y ≠ pt 2 → MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => η (Sum.inr y)) y

/-- `P1NGlRegO` gives `P1NGlRegD`. -/
theorem p1bz5_regD_of_regO {η : Section E2 twoSpheres} (h : P1NGlRegO η) : P1NGlRegD η where
  main := h.main
  ghost y hy := (h.ghost y hy).mdifferentiableAt (by simp)

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {η : Section E2 twoSpheres}

/-- **`ζ` read in the chart `χ` is differentiable on `0 < |w| < 1/2`** under `P1NGlRegD`. -/
theorem p1bz5_zeta_differentiableAt (hη : P1NGlRegD η) {w : ℂ} (hw0 : w ≠ 0)
    (hw : ‖w‖ < 1 / 2) :
    DifferentiableAt ℝ (fun u => p1ncZeta η (nodeU_chart.symm u)) w := by
  have hτ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (nodeU_chart.symm : ℂ → S2) :=
    contMDiff_holChart_symm (-1) (by norm_num)
  have hev : (fun u => p1ncZeta η (nodeU_chart.symm u)) =ᶠ[𝓝 w]
      fun u => φp (p1NPre p1NLoc η (Sum.inl (nodeU_chart.symm u))) - φp (nodeU_chart.symm u) := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
      (show w ∈ {u : ℂ | ‖u‖ < 1 / 2} from hw)] with u hu
    have h1 : ‖φp (nodeU_chart.symm u)‖ < 1 := by
      rw [g3_norm_phi_symm]; change ‖u‖ < 1 / 2 at hu; linarith
    rw [g3_phi_pre_inl (nodeSa_chi_symm_ne u) h1, add_sub_cancel_left]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  have hs : nodeU_chart.symm w ∈ (φp).source := p1ng_mem_source (nodeSa_chi_symm_ne w)
  have hφ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (fun u => φp (nodeU_chart.symm u)) w := by
    have : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (φp : S2 → E2) (nodeU_chart.symm w) :=
      contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hs)
    exact (this.comp w (hτ w)).mdifferentiableAt (by simp)
  have hW : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2)
      (fun u => p1NPre p1NLoc η (Sum.inl (nodeU_chart.symm u))) w :=
    (hη.main _ (g4_chi_symm_ne_pt2 hw0)).comp w ((hτ w).mdifferentiableAt (by simp))
  have hsW : p1NPre p1NLoc η (Sum.inl (nodeU_chart.symm w)) ∈ (φp).source := by
    have h1 : ‖φp (nodeU_chart.symm w)‖ < 1 := by rw [g3_norm_phi_symm]; linarith
    rw [p1nc_main_chart η hs h1]
    exact p1ng_mem_source (p1ng_symm_ne _)
  have hφW : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2)
      (fun u => φp (p1NPre p1NLoc η (Sum.inl (nodeU_chart.symm u)))) w := by
    have : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (φp : S2 → E2)
        (p1NPre p1NLoc η (Sum.inl (nodeU_chart.symm w))) :=
      contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hsW)
    exact (this.mdifferentiableAt (by simp)).comp w hW
  exact (mdifferentiableAt_iff_differentiableAt.1 hφW).sub
    (mdifferentiableAt_iff_differentiableAt.1 hφ)

include hβ in
/-- **`g = H ∘ χ⁻¹` is differentiable on `0 < |w| < e^{-2π}`** under `P1NGlRegD`. -/
theorem p1bz5_differentiableAt_g (hη : P1NGlRegD η) (a : ℂ) {w : ℂ} (hw0 : w ≠ 0)
    (hw : ‖w‖ < Real.exp (-2 * Real.pi)) :
    DifferentiableAt ℝ (fun u => nodeSec_G β a (fun x => φp (p1NPre p1NLoc η x))
      (nodeU_chart.symm u)) w := by
  have hw2 : ‖w‖ < 1 / 2 := hw.trans ntg4_exp_lt_half
  set c := nodeSa_c a
  set b : ℂ → ℝ := nodeSec_b β (glLength a)
  have hev : (fun u => nodeSec_G β a (fun x => φp (p1NPre p1NLoc η x)) (nodeU_chart.symm u))
      =ᶠ[𝓝 w] fun u => b u • (φp (nodeU_chart.symm u) + p1ncZeta η (nodeU_chart.symm u)) +
        (1 - b u) • η (Sum.inr (nodeU_chart.symm (c / u))) := by
    filter_upwards [isOpen_ne.mem_nhds hw0, (isOpen_lt continuous_norm continuous_const).mem_nhds
      (show w ∈ {u : ℂ | ‖u‖ < 1 / 2} from hw2)] with u hu0 hu
    rw [nodeSec_G_chi, if_neg hu0]
    have h1 : ‖φp (nodeU_chart.symm u)‖ < 1 := by
      rw [g3_norm_phi_symm]; change ‖u‖ < 1 / 2 at hu; linarith
    rw [g3_phi_pre_inl (nodeSa_chi_symm_ne u) h1, g3_phi_pre_inr]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  have hb : DifferentiableAt ℝ b w := (nodeSec_contDiffAt_b hβ hw0).differentiableAt (by simp)
  have hτ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (nodeU_chart.symm : ℂ → S2) :=
    contMDiff_holChart_symm (-1) (by norm_num)
  have hs : nodeU_chart.symm w ∈ (φp).source := p1ng_mem_source (nodeSa_chi_symm_ne w)
  have hφ : DifferentiableAt ℝ (fun u => φp (nodeU_chart.symm u)) w := by
    have : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (φp : S2 → E2) (nodeU_chart.symm w) :=
      contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hs)
    exact (contMDiffAt_iff_contDiffAt.1 (this.comp w (hτ w))).differentiableAt (by simp)
  have hζ := p1bz5_zeta_differentiableAt hη hw0 hw2
  have hdiv : DifferentiableAt ℝ (fun u : ℂ => c / u) w := by
    have : DifferentiableAt ℝ (fun u : ℂ => c * u⁻¹) w :=
      (differentiableAt_const _).mul (differentiableAt_inv hw0)
    simpa [div_eq_mul_inv] using this
  have hcw : c / w ≠ 0 := div_ne_zero (nodeSa_c_ne_zero a) hw0
  have hg : DifferentiableAt ℝ (fun u => η (Sum.inr (nodeU_chart.symm (c / u)))) w := by
    have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2)
        (fun u => η (Sum.inr (nodeU_chart.symm u))) (c / w) :=
      (hη.ghost _ (g4_chi_symm_ne_pt2 hcw)).comp (c / w) ((hτ (c / w)).mdifferentiableAt
        (by simp))
    exact (mdifferentiableAt_iff_differentiableAt.1 h1).comp w hdiv
  exact (hb.smul (hφ.add hζ)).add (((differentiableAt_const _).sub hb).smul hg)

include hβ in
/-- `H = g ∘ χ` is differentiable on `0 < |χ| < e^{-2π}` (under `P1NGlRegD`). -/
theorem p1bz5_mdiff_H (hη : P1NGlRegD η) (a : ℂ) {y : S2} (hy : y ≠ -pt 2)
    (hw0 : nodeU_chart y ≠ 0) (hw : ‖nodeU_chart y‖ < Real.exp (-2 * Real.pi)) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (nodeSec_G β a (fun x => φp (p1NPre p1NLoc η x))) y := by
  have hg := p1bz5_differentiableAt_g hβ hη a hw0 hw
  have hχ : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ nodeU_chart y :=
    contMDiffAt_holChart (-1) (by norm_num) ((nodeSa_mem_chi_source_iff y).2 hy)
  have hc := hg.mdifferentiableAt.comp y (hχ.mdifferentiableAt (by simp))
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_ne : IsOpen {z : S2 | z ≠ -pt 2}).mem_nhds hy] with z hz
  simp only [Function.comp_apply, nodeSa_chi_symm_chi hz]

lemma p1bz5_mdiff_pre_inr (hη : P1NGlRegD η) {y : S2} (hy : y ≠ pt 2) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1NPre p1NLoc η ∘ Sum.inr) y := by
  have e : p1NPre p1NLoc η ∘ Sum.inr = (φp).symm ∘ fun y => η (Sum.inr y) :=
    funext fun y => p1nc_pre_inr η y
  rw [e]
  exact (((contMDiff_s2_symm (pt 2 : S2)) _).mdifferentiableAt (by simp)).comp y (hη.ghost y hy)

include hβ in
/-- **The glued map is differentiable at every point** under `P1NGlRegD`, for `R(a) > 2`. -/
theorem p1bz5_gl_mdifferentiableAt (hη : P1NGlRegD η) {a : ℂ} (hR : 2 < glLength a) (y : S2) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1NGl β a (p1NPre p1NLoc η)) y := by
  have hpi := Real.pi_pos
  by_cases hy : y = -pt 2
  · exact ((hη.main y (by rw [hy]; exact fun h => pt_ne_neg 2 h.symm)).congr_of_eventuallyEq
      (g3_gl_far_ev hβ a _ (Or.inl hy)))
  by_cases h0 : nodeU_chart y = 0
  · have hr : ‖φp y‖ < 2 * Real.exp (-2 * Real.pi * (glLength a / 2 + 2)) := by
      rw [p1ng_norm_phi hy, h0, norm_zero, mul_zero]; positivity
    have hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2)
        ((p1NPre p1NLoc η ∘ Sum.inr) ∘ g3Inv (nodeSa_c_ne_zero a)) y :=
      (p1bz5_mdiff_pre_inr hη (g4_inv_ne_pt2 a hy)).comp y
        ((g3Inv (nodeSa_c_ne_zero a)).contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    exact hd.congr_of_eventuallyEq (g3_gl_ghost_ev hβ a η hy hr)
  by_cases h1 : ‖φp y‖ < 2 * Real.exp (-2 * Real.pi)
  · have hw : ‖nodeU_chart y‖ < Real.exp (-2 * Real.pi) := by rw [g3_norm_chi hy]; linarith
    have h1' : ‖φp y‖ < 1 := by linarith [ntg4_exp_lt_half]
    have hd := ((contMDiff_s2_symm (pt 2 : S2)) _).mdifferentiableAt (by simp) |>.comp y
      (p1bz5_mdiff_H hβ hη a hy h0 hw)
    exact hd.congr_of_eventuallyEq (g3_gl_mid_ev a η hy h1')
  · have hfar : 2 * Real.exp (-Real.pi * glLength a) < ‖φp y‖ := by
      have : Real.exp (-Real.pi * glLength a) < Real.exp (-2 * Real.pi) :=
        Real.exp_lt_exp.2 (by nlinarith)
      linarith [not_lt.1 h1]
    have hy2 : y ≠ pt 2 := fun h => by
      rw [h, p1ng_phi_pt2, norm_zero] at hfar
      linarith [Real.exp_pos (-Real.pi * glLength a)]
    exact ((hη.main y hy2).congr_of_eventuallyEq (g3_gl_far_ev hβ a _ (Or.inr hfar)))

include hβ in
/-- **On the neck, a holomorphic glued map gives the Cauchy–Riemann equation of its reading**
(under `P1NGlRegD`). -/
theorem p1bz5_cr_of_dbar_neck (hη : P1NGlRegD η) (a : ℂ) {x : ℝ × ℝ} (hx : 1 < x.1)
    (h : sphere3.dbar jStd (p1NGl β a (p1NPre p1NLoc η))
      (nodeU_chart.symm (expPolar (x.1 + 1, x.2))) = 0) :
    fderiv ℝ (g3F β a η) x (1, 0) + p1ncJ0 (fderiv ℝ (g3F β a η) x (0, 1)) = 0 := by
  set w := expPolar (x.1 + 1, x.2)
  have hw0 : w ≠ 0 := expPolar_ne_zero _
  have hwn : ‖w‖ < Real.exp (-2 * Real.pi) := by rw [norm_expPolar]; exact g4_exp_lt x.1 hx
  have hy : nodeU_chart.symm w ≠ -pt 2 := nodeSa_chi_symm_ne w
  have h1 : ‖φp (nodeU_chart.symm w)‖ < 1 := by
    rw [g3_norm_phi_symm]; linarith [ntg4_exp_lt_half]
  have hH := p1bz5_mdiff_H hβ hη a hy (by rwa [nodeSa_chi_chi_symm])
    (by rwa [nodeSa_chi_chi_symm])
  have hg := p1bz5_differentiableAt_g hβ hη a hw0 hwn
  rw [g3_dbar_mid_iff a η hy h1 hH, g3_holo_chart_iff hH] at h
  exact (g3_cyl_iff (g := fun u => g3H β a η (nodeU_chart.symm u)) p1ncJ0_sq hg).2 h

include hβ in
/-- **The pieces of a holomorphic glued map are holomorphic** (under `P1NGlRegD`). -/
theorem p1bz5_pieces_of_dbar_gl (hη : P1NGlRegD η) {a : ℂ}
    (h0 : sphere3.dbar jStd (p1NGl β a (p1NPre p1NLoc η)) = 0) :
    (∀ y : S2, (y = -pt 2 ∨ 2 * Real.exp (-Real.pi * glLength a) < ‖φp y‖) →
      twoSpheres.dbar jStd (p1NPre p1NLoc η) (Sum.inl y) = 0) ∧
    (∀ y : S2, (y = -pt 2 ∨ 2 * Real.exp (-Real.pi * glLength a) < ‖φp y‖) →
      twoSpheres.dbar jStd (p1NPre p1NLoc η) (Sum.inr y) = 0) ∧
    (∀ x : ℝ × ℝ, 1 < x.1 →
      fderiv ℝ (g3F β a η) x (1, 0) + p1ncJ0 (fderiv ℝ (g3F β a η) x (0, 1)) = 0) := by
  set R := glLength a with hRdef
  have hpi := Real.pi_pos
  set m := g3Inv (nodeSa_c_ne_zero a)
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun x hx => p1bz5_cr_of_dbar_neck hβ hη a hx
    (congrFun h0 _)⟩
  · exact (p1nc_dbar_inl _ y).trans
      ((g3_dbar_congr (g3_gl_far_ev hβ a _ hy)).symm.trans (congrFun h0 y))
  · have key : m.symm y ≠ -pt 2 ∧
        ‖φp (m.symm y)‖ < 2 * Real.exp (-2 * Real.pi * (R / 2 + 2)) := by
      by_cases hyn : y = -pt 2
      · have e : m.symm y = pt 2 := by
          rw [hyn, ← g3Inv_pt2 (nodeSa_c_ne_zero a)]; exact m.symm_apply_apply _
        rw [e, p1ng_phi_pt2, norm_zero]
        exact ⟨pt_ne_neg 2, by positivity⟩
      · have hy' : 2 * Real.exp (-Real.pi * R) < ‖φp y‖ := hy.resolve_left hyn
        have hχ : Real.exp (-Real.pi * R) < ‖nodeU_chart y‖ := by
          rw [g3_norm_chi hyn]; linarith
        have h0 : nodeU_chart y ≠ 0 := by
          intro h; rw [h, norm_zero] at hχ; linarith [Real.exp_pos (-Real.pi * R)]
        set z := nodeU_chart.symm (nodeSa_c a / nodeU_chart y)
        have hz : z ≠ -pt 2 := nodeSa_chi_symm_ne _
        have hcz : nodeU_chart z = nodeSa_c a / nodeU_chart y := nodeSa_chi_chi_symm _
        have hz0 : nodeU_chart z ≠ 0 := by
          rw [hcz]; exact div_ne_zero (nodeSa_c_ne_zero a) h0
        have hmz : m z = y := by
          rw [g3Inv_of _ hz hz0, hcz, div_div_cancel₀ (nodeSa_c_ne_zero a),
            nodeSa_chi_symm_chi hyn]
        have e : m.symm y = z := by rw [← hmz]; exact m.symm_apply_apply _
        rw [e]
        refine ⟨hz, ?_⟩
        rw [p1ng_norm_phi hz, hcz, norm_div, nodeSa_norm_c]
        have hpos := Real.exp_pos (-Real.pi * R)
        have e2 : Real.exp (-2 * Real.pi * (R + 2)) =
            Real.exp (-2 * Real.pi * (R / 2 + 2)) * Real.exp (-Real.pi * R) := by
          rw [← Real.exp_add]; ring_nf
        have hq : 0 < ‖nodeU_chart y‖ := by linarith
        rw [e2, mul_div_assoc]
        have := Real.exp_pos (-2 * Real.pi * (R / 2 + 2))
        have h3 : Real.exp (-Real.pi * R) / ‖nodeU_chart y‖ < 1 := (div_lt_one hq).2 hχ
        nlinarith
    set y₀ := m.symm y
    have hmy : m y₀ = y := m.apply_symm_apply y
    have hz := congrFun h0 y₀
    have e := nb_dbar_comp_holo m (g3Inv_holo _) (u := p1NPre p1NLoc η ∘ Sum.inr)
      (w := (p1NPre p1NLoc η ∘ Sum.inr) ∘ m) rfl (y := y₀)
      (p1bz5_mdiff_pre_inr hη (g4_inv_ne_pt2 a key.1))
    rw [g3_dbar_congr (g3_gl_ghost_ev hβ a η key.1 key.2), e, hmy] at hz
    refine (p1nc_dbar_inr _ y).trans ?_
    ext1 v
    obtain ⟨u, hu⟩ := g3_mfderiv_surj m y v
    have := congrArg (fun T : E2 →L[ℝ] E2 => T u) hz
    rw [← hu]
    exact this

/-- The reading `F` of `H` in the neck is differentiable on `s > 1` (under `P1NGlRegD`). -/
lemma p1bz5_differentiableAt_F (hη : P1NGlRegD η) (a : ℂ) {y : ℝ × ℝ} (hy : 1 < y.1) :
    DifferentiableAt ℝ (g3F Neck.stdCutoff a η) y := by
  have hg := p1bz5_differentiableAt_g isCutoff_stdCutoff hη a (expPolar_ne_zero (y.1 + 1, y.2))
    (by rw [norm_expPolar]; exact g4_exp_lt y.1 hy)
  have hT : ContDiff ℝ ∞ (fun y : ℝ × ℝ => expPolar (y.1 + 1, y.2)) :=
    contDiff_expPolar.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)
  exact hg.comp y (hT.contDiffAt.differentiableAt (by simp))

/-- **Elliptic regularity of the reading of a holomorphic glued map in the neck**: under
`P1NGlRegD`, if the glued map is holomorphic, its reading `F` is `C^∞` on `s > 1`. -/
theorem p1bz5_contDiffOn_F (hη : P1NGlRegD η) {a : ℂ}
    (h0 : sphere3.dbar jStd (p1NGl Neck.stdCutoff a (p1NPre p1NLoc η)) = 0) :
    ContDiffOn ℝ ∞ (g3F Neck.stdCutoff a η) {x | 1 < x.1} :=
  p1bz5_contDiffOn_of_cyl (finrank_euclideanSpace_fin) p1ncJ0_sq
    (isOpen_lt continuous_const continuous_fst) (fun _ hx => p1bz5_differentiableAt_F hη a hx)
    (p1bz5_pieces_of_dbar_gl isCutoff_stdCutoff hη h0).2.2

end GWMemoir
