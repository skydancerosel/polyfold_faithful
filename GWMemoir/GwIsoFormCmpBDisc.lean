import GWMemoir.GwIsoFormCmpBNeck

/-!
# The disc blocks of the form of a reading in `ker ⊖̂_a`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (the fibre of `W`,
pp. 6–7: the disc representatives `β · e_k*(ξ(∂_d))` of a form in a chart of `S`) and §3.1 (the
fibre `H^{2,δ₀}(S, Λ^{0,1} ⊗ u*TQ)` of p. 66), at the self-node of `sphereNode` along `u ≡ 0`.

The form `ξ = gwIsoCmp_form J f` of a reading `f` (`ξ(∂_s) = f`, `ξ(∂_t) = -J(0) f`) is read in
the chart `κ_c` of `S²` at the centre `c` of a disc through the holomorphic chart `χ` at `e₂`:

* `gwIsoCmpB_g c = χ ∘ κ_c⁻¹`, and **`gwIsoCmpB_mfderiv_chi`**: `dχ` of the coordinate vector
  `∂_d` of `κ_c` is `∂_d (χ ∘ κ_c⁻¹)`;
* **`gwIsoCmpB_mfderiv_chi_ds`**: `dχ(∂_s) = -2π χ`;
* **`gwIsoCmpB_form_apply`**: since `χ` is holomorphic (`dχ ∘ j = i dχ`), at `y ≠ ±e₂`
  `ξ(y)(w) = Re(c) f(y) - Im(c) J(0) f(y)` with `c = dχ(w) / dχ(∂_s)`;
* **`gwIsoCmpB_formDiscRep`**: the disc representative is
  `β(p) e_k*(Re(c(p)) f(z_p) - Im(c(p)) J(0) f(z_p))` with the coefficient `gwIsoCmpB_coef`,
  smooth wherever `z_p ≠ ±e₂`;
* **`gwIsoCmpB_disc`**: for `f ∈ gwIsoFHG_dom β a 2`, the disc representatives lie in
  `H^{2,δ}(ℝ × S¹)` for every `δ ≥ 0`: near a point with `z_p = ±e₂` they vanish, since `f`
  vanishes near the nodal points (`gwIsoCmpB_near_nd`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-! ## 1. `χ` in the charts of `S²` -/

section Chart

/-- **`χ` read in the chart of `S²` at `c`**: `v ↦ χ(κ_c⁻¹(v))`. -/
def gwIsoCmpB_g (c : S2) (v : E2) : ℂ := nodeU_chart ((extChartAt 𝓘(ℝ, E2) c).symm v)

lemma gwIsoCmpB_mem_target (c : S2) (v : E2) : v ∈ (extChartAt 𝓘(ℝ, E2) c).target := by
  rw [S2_target]; trivial

lemma gwIsoCmpB_contMDiffAt_symm (c : S2) (v : E2) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) c).symm v :=
  (contMDiffOn_extChartAt_symm c v (gwIsoCmpB_mem_target c v)).contMDiffAt
    ((isOpen_extChartAt_target c).mem_nhds (gwIsoCmpB_mem_target c v))

lemma gwIsoCmpB_contDiffAt_g {c : S2} {v : E2}
    (hv : (extChartAt 𝓘(ℝ, E2) c).symm v ≠ -pt 2) : ContDiffAt ℝ ∞ (gwIsoCmpB_g c) v := by
  have h := (contMDiffAt_holChart (-1) (by norm_num)
    ((nodeSa_mem_chi_source_iff _).2 hv)).comp v (gwIsoCmpB_contMDiffAt_symm c v)
  exact contMDiffAt_iff_contDiffAt.1 h

/-- **`dχ` at `y`**, a real-linear map `ℝ² → ℂ` in the tangent coordinates of `S²` at `y`. -/
def gwIsoCmpB_dchi (y : S2) : E2 →L[ℝ] ℂ := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeU_chart y

/-- **`dχ` of the coordinate vectors of the chart at `c`**: `dχ(T_{c→y} w) = ∂_w (χ ∘ κ_c⁻¹)`. -/
theorem gwIsoCmpB_mfderiv_chi {c y : S2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) c).source)
    (hn : y ≠ -pt 2) (w : E2) :
    gwIsoCmpB_dchi y (tangentCoordChange 𝓘(ℝ, E2) c y y w) =
      fderiv ℝ (gwIsoCmpB_g c) (extChartAt 𝓘(ℝ, E2) c y) w := by
  unfold gwIsoCmpB_dchi
  have hyc : y ∈ (chartAt E2 c).source := by rwa [← extChartAt_source 𝓘(ℝ, E2)]
  have hleft : (extChartAt 𝓘(ℝ, E2) c).symm (extChartAt 𝓘(ℝ, E2) c y) = y :=
    (extChartAt 𝓘(ℝ, E2) c).left_inv hy
  have heq : (nodeU_chart : S2 → ℂ) =ᶠ[𝓝 y] gwIsoCmpB_g c ∘ (chartAt E2 c) := by
    filter_upwards [(chartAt E2 c).open_source.mem_nhds hyc] with z hz
    have hz' : z ∈ (extChartAt 𝓘(ℝ, E2) c).source := by rwa [extChartAt_source]
    simp only [Function.comp_apply, gwIsoCmpB_g, gwIsoU_chart_coe,
      (extChartAt 𝓘(ℝ, E2) c).left_inv hz']
  have hgd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (gwIsoCmpB_g c) (chartAt E2 c y) := by
    rw [gwIsoU_chart_coe]
    have hv : (extChartAt 𝓘(ℝ, E2) c).symm (extChartAt 𝓘(ℝ, E2) c y) ≠ -pt 2 := by
      rw [hleft]; exact hn
    exact ((gwIsoCmpB_contDiffAt_g hv).differentiableAt (by simp)).mdifferentiableAt
  have hcc : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (chartAt E2 c) y :=
    mdifferentiableAt_atlas (chart_mem_atlas _ _) hyc
  have h := mfderiv_comp y hgd hcc
  rw [heq.mfderiv_eq, h, mfderiv_eq_fderiv, mfderiv_chartAt_eq_tangentCoordChange hyc,
    gwIsoU_chart_coe]
  have hw : tangentCoordChange 𝓘(ℝ, E2) y c y (tangentCoordChange 𝓘(ℝ, E2) c y y w) = w := by
    rw [tangentCoordChange_comp ⟨⟨hy, mem_extChartAt_source _⟩, hy⟩, tangentCoordChange_self hy]
  exact congrArg (fderiv ℝ (gwIsoCmpB_g c) (extChartAt 𝓘(ℝ, E2) c y)) hw

lemma gwIsoCmpB_expPolar_d (p : ℝ × ℝ) :
    (Complex.exp ((-2 * Real.pi : ℂ) *
      (Complex.ofRealCLM p.1 + Complex.ofRealCLM p.2 * Complex.I)) •
      ((-2 * Real.pi : ℂ) • ((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
        Complex.I • (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)))))
        ((1 : ℝ), (0 : ℝ)) = -(2 * Real.pi : ℂ) * expPolar p := by
  simp only [expPolar, Complex.ofRealCLM_apply, smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Complex.ofReal_one, Complex.ofReal_zero, smul_eq_mul, mul_one, mul_zero, add_zero]
  ring

/-- **`dχ(∂_s) = -2π χ`** off the nodal points. -/
theorem gwIsoCmpB_mfderiv_chi_ds {y : S2} (hy : ¬ gwIsoCmp_nd y) :
    gwIsoCmpB_dchi y (gwIsoCmp_ds y) = -(2 * Real.pi : ℂ) * nodeU_chart y := by
  unfold gwIsoCmpB_dchi
  have hy' := gwIsoCmp_not_nd.1 hy
  obtain ⟨p, rfl⟩ : ∃ p, gwIsoCmp_P p = y := ⟨_, gwIsoCmp_P_lg hy'.1 hy'.2⟩
  rw [gwIsoCmp_ds_P]
  have hσ := gwIsoCmp_mdiff_P p
  have hφ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeU_chart (gwIsoCmp_P p) :=
    (contMDiffAt_holChart (-1) (by norm_num) (nodeSa_chi_symm_mem _)).mdifferentiableAt
      (by simp)
  have hc := mfderiv_comp p hφ hσ
  have he : (nodeU_chart : S2 → ℂ) ∘ gwIsoCmp_P = expPolar := funext gwIsoCmp_chi_P
  rw [he, mfderiv_eq_fderiv, (nodeFib_hasFDerivAt_expPolar p).fderiv] at hc
  have h1 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℂ => L (1, 0)) hc
  change _ = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeU_chart (gwIsoCmp_P p) (gwIsoCmp_D p) at h1
  refine h1.symm.trans ?_
  rw [gwIsoCmp_chi_P]
  exact gwIsoCmpB_expPolar_d p

end Chart

/-! ## 2. The value of the form of a reading on a tangent vector -/

section Apply

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E)

/-- **The form of a reading on a tangent vector**: at `y ≠ ±e₂`,
`ξ(y)(w) = Re(c) f(y) - Im(c) J(0) f(y)` with `c = dχ(w) / dχ(∂_s)`, `dχ(∂_s) = -2π χ(y)`. -/
theorem gwIsoCmpB_form_apply (f : S2 → E) {y : S2} (hy : ¬ gwIsoCmp_nd y) (w : E2) :
    gwIsoCmp_form J f y w =
      ((-(2 * Real.pi : ℂ) * nodeU_chart y)⁻¹ * gwIsoCmpB_dchi y w).re • f y -
        ((-(2 * Real.pi : ℂ) * nodeU_chart y)⁻¹ * gwIsoCmpB_dchi y w).im • J.J 0 (f y) := by
  have hy' := gwIsoCmp_not_nd.1 hy
  have hsrc : y ∈ nodeU_chart.source := (nodeSa_mem_chi_source_iff y).2 hy'.2
  set κ : ℂ := -(2 * Real.pi : ℂ) * nodeU_chart y with hκ_def
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hκ : κ ≠ 0 := mul_ne_zero (neg_ne_zero.2 (mul_ne_zero two_ne_zero hπ))
    fun e => hy'.1 ((nodeSa_chi_eq_zero_iff hy'.2).1 e)
  set D : E2 →L[ℝ] ℂ := gwIsoCmpB_dchi y with hD_def
  have hD1 : D (gwIsoCmp_ds y) = κ := gwIsoCmpB_mfderiv_chi_ds hy
  have hDj : ∀ v, D (sphereNode.j.J y v) = Complex.I * D v := fun v =>
    (holChart_holo (-1) (by norm_num) y hsrc).2 v
  set M : E2 →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ κ⁻¹).comp D with hM
  set L' : E2 →L[ℝ] E := (Complex.reCLM.comp M).smulRight (f y) -
    (Complex.imCLM.comp M).smulRight (J.J 0 (f y)) with hL'
  have hL'v : ∀ v, L' v = (κ⁻¹ * D v).re • f y - (κ⁻¹ * D v).im • J.J 0 (f y) := fun v => by
    simp [hL', hM]
  have key : gwIsoCmp_form J f y = L' := by
    refine gwIsoCmp_ext (gwIsoCmp_jsq y) (gwIsoCmp_ds_ne y) ?_ ?_
    · rw [gwIsoCmp_form_ds J f hy, hL'v, hD1, inv_mul_cancel₀ hκ]
      simp
    · rw [gwIsoCmp_form_jds J f hy, hL'v, hDj, hD1,
        show κ⁻¹ * (Complex.I * κ) = Complex.I by field_simp]
      simp
  rw [key, hL'v]

end Apply

/-! ## 3. The disc representatives -/

section Disc

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}

/-- **The coefficient of the disc representatives**: `c(p) = ∂_d(χ ∘ κ_c⁻¹) / (-2π χ)` at the
point `κ_c⁻¹(place p)` of the disc. -/
def gwIsoCmpB_coef (c : S2) (ε : ℝ) (d : Fin 2) (p : ℝ × ℝ) : ℂ :=
  (-(2 * Real.pi : ℂ) * gwIsoCmpB_g c (sphereNode.place c ε p))⁻¹ *
    fderiv ℝ (gwIsoCmpB_g c) (sphereNode.place c ε p) (EuclideanSpace.single d 1)

/-- **The disc representative of the form of a reading**:
`β(p) e_k*(Re(c(p)) f(z_p) - Im(c(p)) J(0) f(z_p))`, for a reading vanishing at `±e₂`. -/
theorem gwIsoCmpB_formDiscRep {f : S2 → E} (h2 : f (pt 2) = 0) (hn : f (-pt 2) = 0)
    (i : Fin A.nd) (d : Fin 2) (k : Fin (Module.finrank ℝ E)) (p : ℝ × ℝ) :
    formDiscRep A i d k (gwIsoCmp_form J f) p = discCut p * crd k
      ((gwIsoCmpB_coef (A.center i) (A.ε i) d p).re •
          f (sphereNode.discPt (A.center i) (A.ε i) p) -
        (gwIsoCmpB_coef (A.center i) (A.ε i) d p).im •
          J.J 0 (f (sphereNode.discPt (A.center i) (A.ε i) p))) := by
  simp only [formDiscRep, formAt, ContinuousLinearMap.comp_apply, gwIso_tcc]
  set c := A.center i
  set y := sphereNode.discPt c (A.ε i) p with hy_def
  by_cases hy : gwIsoCmp_nd y
  · have hf0 : f y = 0 := by rcases hy with h | h <;> rw [h] <;> assumption
    have hξ : gwIsoCmp_form J f y = 0 := if_pos hy
    simp [hξ, hf0]
  have hys : y ∈ (extChartAt 𝓘(ℝ, E2) c).source :=
    (extChartAt 𝓘(ℝ, E2) c).map_target (gwIsoCmpB_mem_target c _)
  have hyn : y ≠ -pt 2 := (gwIsoCmp_not_nd.1 hy).2
  have hpl : extChartAt 𝓘(ℝ, E2) c y = sphereNode.place c (A.ε i) p :=
    (extChartAt 𝓘(ℝ, E2) c).right_inv (gwIsoCmpB_mem_target c _)
  have hA := gwIsoCmpB_mfderiv_chi hys hyn (EuclideanSpace.single d 1)
  erw [hpl] at hA
  rw [gwIsoCmpB_form_apply J f hy]
  erw [hA]
  rfl

/-- The point `z_p` of the disc depends continuously on `p`. -/
lemma gwIsoCmpB_continuous_discPt (c : S2) (ε : ℝ) :
    Continuous (sphereNode.discPt c ε) := by
  have hpl : Continuous (sphereNode.place c ε) := by
    have e : sphereNode.place c ε = sobInv_pl sobInv_LE2 (extChartAt 𝓘(ℝ, E2) c c) ε :=
      funext fun p => sobInv_place_eq sphereNode c ε p
    rw [e]; exact (sobInv_contDiff_pl sobInv_LE2 _ ε).continuous
  exact (continuousOn_extChartAt_symm c).comp_continuous hpl
    fun p => gwIsoCmpB_mem_target c _

/-- **The coefficient is smooth wherever `z_p ≠ ±e₂`.** -/
lemma gwIsoCmpB_contDiffAt_coef (c : S2) (ε : ℝ) (d : Fin 2) {p : ℝ × ℝ}
    (hp : ¬ gwIsoCmp_nd (sphereNode.discPt c ε p)) :
    ContDiffAt ℝ ∞ (gwIsoCmpB_coef c ε d) p := by
  have hp' := gwIsoCmp_not_nd.1 hp
  have e : sphereNode.place c ε = sobInv_pl sobInv_LE2 (extChartAt 𝓘(ℝ, E2) c c) ε :=
    funext fun p => sobInv_place_eq sphereNode c ε p
  have hpl : ContDiffAt ℝ ∞ (sphereNode.place c ε) p := by
    rw [e]; exact (sobInv_contDiff_pl sobInv_LE2 _ ε).contDiffAt
  have hg : ContDiffAt ℝ ∞ (gwIsoCmpB_g c) (sphereNode.place c ε p) :=
    gwIsoCmpB_contDiffAt_g hp'.2
  have hfd : ContDiffAt ℝ ∞ (fderiv ℝ (gwIsoCmpB_g c)) (sphereNode.place c ε p) :=
    hg.fderiv_right (m := ∞) (by simp)
  have hne : -(2 * Real.pi : ℂ) * gwIsoCmpB_g c (sphereNode.place c ε p) ≠ 0 := by
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    exact mul_ne_zero (neg_ne_zero.2 (mul_ne_zero two_ne_zero hπ))
      fun h => hp'.1 ((nodeSa_chi_eq_zero_iff hp'.2).1 h)
  have h1 : ContDiffAt ℝ ∞
      (fun q => -(2 * Real.pi : ℂ) * gwIsoCmpB_g c (sphereNode.place c ε q)) p :=
    contDiffAt_const.mul (hg.comp p hpl)
  have h2 : ContDiffAt ℝ ∞
      (fun q => fderiv ℝ (gwIsoCmpB_g c) (sphereNode.place c ε q) (EuclideanSpace.single d 1)) p :=
    (hfd.comp p hpl).clm_apply contDiffAt_const
  exact (h1.inv hne).mul h2

variable {β : ℝ → ℝ} {a : ℂ} (hβ : IsCutoff β) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)

include hβ ha0 ha in
/-- **The disc representatives of the form of a reading in `ker ⊖̂_a` lie in `H^{2,δ}`.** -/
theorem gwIsoCmpB_disc {f : S2 → E} (hf : f ∈ gwIsoFHG_dom β a 2) (i : Fin A.nd) (d : Fin 2)
    (k : Fin (Module.finrank ℝ E)) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ u : H 2 hδ, (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] formDiscRep A i d k (gwIsoCmp_form J f) := by
  have hη : ∀ y, SobInvHloc 2 f y := gwIsoCmpB_hloc hβ ha0 ha hf
  set c : S2 := A.center i
  set ε := A.ε i
  set e := extChartAt 𝓘(ℝ, E2) c
  set z := e c
  have hε : ε ≠ 0 := (A.ε_pos i).ne'
  have hφ : ∀ x ∈ (chartAt E2 c).source,
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt E2 c) x := fun x hx =>
    (contMDiffOn_chart (I := 𝓘(ℝ, E2)) (x := c)).contMDiffAt
      ((chartAt E2 c).open_source.mem_nhds hx)
  have hφs : ∀ w ∈ (chartAt E2 c).target,
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt E2 c).symm w := fun w hw =>
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, E2)) (x := c)).contMDiffAt
      ((chartAt E2 c).open_target.mem_nhds hw)
  have hG : ∀ p, SobInvAt saGL 2 (fun p => f (sphereNode.discPt c ε p)) p := by
    intro p
    set v := sobInv_pl sobInv_LE2 z ε p
    have hv : v ∈ e.target := gwIsoCmpB_mem_target c v
    have hy : e.symm v ∈ (chartAt E2 c).source := by
      rw [← extChartAt_source (I := 𝓘(ℝ, E2))]; exact e.map_target hv
    have h1 := (sobInvHloc_iff_chart sobInv_LE2 (chartAt E2 c) hφ hφs hy f).1 (hη _)
    rw [gwIsoU_chart_coe, gwIsoU_chart_symm_coe, e.right_inv hv] at h1
    exact h1.comp (ψ := sobInv_pl sobInv_LE2 z ε) (φ := sobInv_plInv sobInv_LE2 z ε) rfl
      (Eventually.of_forall fun q => ⟨(sobInv_contDiff_pl sobInv_LE2 z ε).contDiffAt,
        sobInv_plInv_pl sobInv_LE2 z hε q,
        (sobInv_contDiff_plInv sobInv_LE2 z ε).differentiable (by simp) _⟩)
  set C := gwIsoCmpB_coef c ε d
  set Φ : ℝ × ℝ → ℝ := fun p => discCut p * crd k
    ((C p).re • f (sphereNode.discPt c ε p) - (C p).im • J.J 0 (f (sphereNode.discPt c ε p)))
    with hΦ_def
  have hcont := gwIsoCmpB_continuous_discPt c ε
  have hΦ : ∀ p, SobInvAt saGL 2 Φ p := by
    intro p
    by_cases hp : gwIsoCmp_nd (sphereNode.discPt c ε p)
    · have h0 : ∀ᶠ q in 𝓝 p, f (sphereNode.discPt c ε q) = 0 :=
        hcont.continuousAt.eventually (gwIsoCmpB_near_nd hβ ha0 ha hf hp)
      refine (sobInvAt_const saGL (0 : ℝ) p).congr ?_
      filter_upwards [h0] with q hq
      simp [hΦ_def, hq]
    · have hU : ∀ᶠ q in 𝓝 p, ¬ gwIsoCmp_nd (sphereNode.discPt c ε q) := by
        have ho : IsOpen {y : S2 | ¬ gwIsoCmp_nd y} := by
          have : {y : S2 | ¬ gwIsoCmp_nd y} = {y | y ≠ pt 2} ∩ {y | y ≠ -pt 2} := by
            ext y; simp [gwIsoCmp_not_nd]
          rw [this]; exact isOpen_ne.inter isOpen_ne
        exact hcont.continuousAt.eventually (ho.mem_nhds hp)
      have hev : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ C q :=
        hU.mono fun q hq => gwIsoCmpB_contDiffAt_coef c ε d hq
      have h1 := (hG p).smul (h := fun q => (C q).re)
        (hev.mono fun q hq => Complex.reCLM.contDiff.contDiffAt.comp q hq)
      have h2 := (gwIsoIR_sobInvAt_clm (hG p) (J.J 0)).smul (h := fun q => -(C q).im)
        (hev.mono fun q hq => (Complex.imCLM.contDiff.contDiffAt.comp q hq).neg)
      have h3 := (gwIsoIR_sobInvAt_clm (h1.add h2) (crdL k)).smul (h := discCut)
        (Eventually.of_forall fun _ => contDiff_discCut.contDiffAt)
      refine h3.congr (Eventually.of_forall fun q => ?_)
      simp only [hΦ_def, Pi.add_apply, crdL_apply, smul_eq_mul, sub_eq_add_neg, neg_smul]
  obtain ⟨u, hu⟩ := gwIsoIL_good (k := 2) isCompact_closedDisc closedDisc_sub
    (fun x hx => by simp [hΦ_def, discCut_eq_zero hx]) (fun z _ => hΦ z) hδ
  refine ⟨u, hu.trans (Eventually.of_forall fun p => ?_)⟩
  exact (gwIsoCmpB_formDiscRep J hf.1 hf.2.1 i d k p).symm

end Disc

end GWMemoir
