import GWMemoir.G2A5
import GWMemoir.GwIsoFormSaThm

/-!
# `∂̄` of a section and of its glued map, read on the cylinder

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (p. 13), §4.1 (p. 101) and
(4.18) (p. 116), at the self-node of `sphereNode` along `u ≡ 0` into `E`.

`σ(s, t) = χ⁻¹(e^{-2π(s + it)})` (`gwIsoCmp_P`) are the coordinates of `S² \ {±e₂}`, and
`F_f(x) = f(σ(x))` (`gwIsoCmp_Fp`) the reading of a map `f` on `S²`.

* `g2aDb J F = ½ (∂_s F + J(0) ∂_t F)` for `F : ℝ × ℝ → E`.
* `g2a_Fp_contDiff`: `F_η` is `C¹` for a continuous section `η` of class `H³_loc` off `±e₂`.
* **`g2a_Fp_read_dbar`**: the reading of `∂̄η = ½ (dη + J(0) ∘ dη ∘ j)` on `∂_s` is `g2aDb J F_η`.
* **`g2a_dbar_u`**: on the glued torus `S_a`, `∂̄(⊕_a η)(∂_s)` at the point with coordinate
  `ζ = s + it` is `g2aDb J` of `(s, t) ↦ b(s) F_η(s, t) + (1 - b(s)) F_η((s, t) - λ_a)`;
  **`g2aDb_glue`**: the rule of Leibniz for it.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength glTwist)

/-! ## 1. `∂_t σ = j ∂_s σ` -/

/-- **`∂_t σ = j ∂_s σ`**: `σ` is holomorphic. -/
theorem g2a_P_holo (p : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) gwIsoCmp_P p : ℝ × ℝ →L[ℝ] E2) (0, 1) =
      sphereNode.j.J (gwIsoCmp_P p) (gwIsoCmp_D p) := by
  set y := gwIsoCmp_P p with hy
  have hsrc : y ∈ nodeU_chart.source := nodeSa_chi_symm_mem _
  have hφ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeU_chart y :=
    (contMDiffAt_holChart (-1) (by norm_num) hsrc).mdifferentiableAt (by simp)
  have hc := mfderiv_comp p hφ (gwIsoCmp_mdiff_P p)
  have he : (nodeU_chart : S2 → ℂ) ∘ gwIsoCmp_P = expPolar := funext gwIsoCmp_chi_P
  rw [he, mfderiv_eq_fderiv, (nodeFib_hasFDerivAt_expPolar p).fderiv] at hc
  have hψ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (nodeU_chart.symm : ℂ → S2) (nodeU_chart y) :=
    mdifferentiable_holChart_symm (-1) (by norm_num) _
  have hinv : ∀ v : E2, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (nodeU_chart.symm : ℂ → S2) (nodeU_chart y) :
      ℂ →L[ℝ] E2) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeU_chart y : E2 →L[ℝ] ℂ) v) = v := by
    intro v
    have h1 := mfderiv_comp y hψ hφ
    have h2 : ((nodeU_chart.symm : ℂ → S2) ∘ nodeU_chart) =ᶠ[𝓝 y] id := by
      filter_upwards [nodeU_chart.open_source.mem_nhds hsrc] with z hz
      exact nodeU_chart.left_inv hz
    rw [h2.mfderiv_eq, mfderiv_id] at h1
    exact (congrArg (fun L : E2 →L[ℝ] E2 => L v) h1).symm
  have hinj : ∀ v w : E2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeU_chart y : E2 →L[ℝ] ℂ) v =
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeU_chart y : E2 →L[ℝ] ℂ) w → v = w := fun v w h => by
    rw [← hinv v, h, hinv w]
  apply hinj
  refine Eq.trans ?_ ((holChart_holo (-1) (by norm_num) y hsrc).2 (gwIsoCmp_D p)).symm
  have h1 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℂ => L (0, 1)) hc
  have h2 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℂ => L (1, 0)) hc
  refine h1.symm.trans (Eq.trans ?_ (congrArg (fun z : ℂ => Complex.I * z) h2))
  simp only [Complex.ofRealCLM_apply, smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Complex.ofReal_one, Complex.ofReal_zero, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  ring

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : AlmostComplexStructure E E)

/-! ## 2. `∂̄` on the cylinder and the reading of `∂̄η` -/

/-- **`½ (∂_s F + J(0) ∂_t F)`** for a map `F` of `(s, t)`. -/
def g2aDb (F : ℝ × ℝ → E) (x : ℝ × ℝ) : E :=
  (1 / 2 : ℝ) • (fderiv ℝ F x (1, 0) + J.J 0 (fderiv ℝ F x (0, 1)))

/-- A continuous section of class `H³_loc` off `±e₂` is `C¹` there. -/
lemma g2a_contMDiffAt {η : S2 → E} (hη : GwIsoGSec η) {y : S2} (hy : ¬ gwIsoCmp_nd y) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 η y :=
  gwIsoG_contMDiffAt hη.1 (gwIsoG_hloc hη (gwIsoCmp_not_nd.1 hy).1 (gwIsoCmp_not_nd.1 hy).2)

/-- **`F_η` is `C¹`** on `ℝ × ℝ`. -/
theorem g2a_Fp_contDiff {η : S2 → E} (hη : GwIsoGSec η) : ContDiff ℝ 1 (gwIsoCmp_Fp η) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have h := (g2a_contMDiffAt hη (gwIsoCmp_P_not_nd x)).comp x
    ((gwIsoCmp_contMDiff_P x).of_le (by simp))
  exact contMDiffAt_iff_contDiffAt.1 h

lemma g2aDb_continuous {F : ℝ × ℝ → E} (hF : ContDiff ℝ 1 F) : Continuous (g2aDb J F) := by
  have h := hF.continuous_fderiv one_ne_zero
  exact ((h.clm_apply continuous_const).add
    ((J.J 0).continuous.comp (h.clm_apply continuous_const))).const_smul _

/-- **The reading of `∂̄η`** on `∂_s`: `F_{∂̄η} = ½ (∂_s F_η + J(0) ∂_t F_η)`. -/
theorem g2a_Fp_read_dbar {η : S2 → E} (hη : GwIsoGSec η) (x : ℝ × ℝ) :
    gwIsoCmp_Fp (gwIsoCmp_read (projF (X := sphereNode) (J.J 0) (dForm (X := sphereNode) η))) x =
      g2aDb J (gwIsoCmp_Fp η) x := by
  have hd := (g2a_contMDiffAt hη (gwIsoCmp_P_not_nd x)).mdifferentiableAt one_ne_zero
  have hc := mfderiv_comp x hd (gwIsoCmp_mdiff_P x)
  have hc' : (fderiv ℝ (gwIsoCmp_Fp η) x : ℝ × ℝ →L[ℝ] E) =
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) η (gwIsoCmp_P x) : E2 →L[ℝ] E).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) gwIsoCmp_P x : ℝ × ℝ →L[ℝ] E2) := by
    rw [← hc, mfderiv_eq_fderiv]; rfl
  have e1 : fderiv ℝ (gwIsoCmp_Fp η) x (1, 0) =
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) η (gwIsoCmp_P x) : E2 →L[ℝ] E) (gwIsoCmp_D x) := by
    rw [hc']; rfl
  have e2 : fderiv ℝ (gwIsoCmp_Fp η) x (0, 1) =
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) η (gwIsoCmp_P x) : E2 →L[ℝ] E)
        (sphereNode.j.J (gwIsoCmp_P x) (gwIsoCmp_D x)) := by
    rw [hc', ← g2a_P_holo]; rfl
  rw [gwIsoCmp_Fp, gwIsoCmp_read_P, g2aDb, e1, e2]
  rfl

/-! ## 3. The glued map -/

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ}

/-- The translate `(s, t) - λ_a`. -/
def g2aTr (a : ℂ) (x : ℝ × ℝ) : ℝ × ℝ := (x.1 - (gwIsoG_lam a).re, x.2 - (gwIsoG_lam a).im)

/-- The gluing of maps of `(s, t)`: `b(s) F(s, t) + (1 - b(s)) F((s, t) - λ_a)`. -/
def g2aGm (β : ℝ → ℝ) (a : ℂ) (F : ℝ × ℝ → E) (x : ℝ × ℝ) : E :=
  gwIsoIS_b β (glLength a) x.1 • F x + (1 - gwIsoIS_b β (glLength a) x.1) • F (g2aTr a x)

/-- The glued map read on `ℂ` is the gluing of the reading. -/
lemma g2a_Gl_eq (f : S2 → E) (x : ℝ × ℝ) :
    gwIsoG_Gl β a f ⟨x.1, x.2⟩ = g2aGm β a (gwIsoCmp_Fp f) x := by
  rw [gwIsoFHG_Gl_eq, gwIsoCmp_F_Fp, gwIsoCmp_F_Fp]
  simp only [Complex.sub_re, Complex.sub_im]
  rfl

lemma g2aTr_hasFDerivAt (x : ℝ × ℝ) :
    HasFDerivAt (g2aTr a) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) x := by
  have : g2aTr a = fun x => x - ((gwIsoG_lam a).re, (gwIsoG_lam a).im) := by
    funext x; rfl
  rw [this]
  exact (hasFDerivAt_id x).sub_const _

include hβ in
lemma g2a_b_hasDerivAt (R s : ℝ) :
    HasDerivAt (gwIsoIS_b β R) (deriv β (s - 1 - R / 2)) s := by
  have h1 := ((hβ.smooth.differentiable (by simp)) (s - 1 - R / 2)).hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ => s - 1 - R / 2) 1 s :=
    ((hasDerivAt_id s).sub_const 1).sub_const _
  have := h1.comp s h2
  rwa [mul_one] at this

include hβ in
/-- **The rule of Leibniz**: `∂̄(⊕F) = ⊕(∂̄F) + ½ b' (F - F(· - λ_a))`. -/
theorem g2aDb_glue {F : ℝ × ℝ → E} (hF : Differentiable ℝ F) (x : ℝ × ℝ) :
    g2aDb J (g2aGm β a F) x = g2aGm β a (g2aDb J F) x +
      ((1 / 2 : ℝ) * deriv β (x.1 - 1 - glLength a / 2)) • (F x - F (g2aTr a x)) := by
  set b := gwIsoIS_b β (glLength a)
  set b' := deriv β (x.1 - 1 - glLength a / 2)
  have hb : HasFDerivAt (fun y : ℝ × ℝ => b y.1) (b' • ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
    (g2a_b_hasDerivAt hβ (glLength a) x.1).comp_hasFDerivAt x hasFDerivAt_fst
  have hF1 := (hF x).hasFDerivAt
  have hF2 : HasFDerivAt (fun y => F (g2aTr a y)) (fderiv ℝ F (g2aTr a x)) x := by
    have := (hF (g2aTr a x)).hasFDerivAt.comp x (g2aTr_hasFDerivAt x)
    rwa [ContinuousLinearMap.comp_id] at this
  have h := (hb.smul hF1).add ((hb.const_sub 1).smul hF2)
  have hf : fderiv ℝ (g2aGm β a F) x = _ := h.fderiv
  rw [g2aDb, hf]
  simp only [g2aGm, g2aDb, add_apply, smul_apply, neg_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst', smul_eq_mul, mul_one, mul_zero, zero_smul, neg_zero, add_zero,
    neg_smul, map_add, map_smul]
  module

variable (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)

/-- **The derivative of a map on `S_a`** is that of its lift to `ℂ`. -/
lemma g2a_mfderiv_lift {f : (gwIsoT_surf ha0 ha).S → E} {x : (gwIsoT_surf ha0 ha).S}
    (hf : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) f x) (v : E2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) f x : E2 →L[ℝ] E) v =
      fderiv ℝ (fun ζ : ℂ => f ((gwIsoT_e ha0 ha).symm (gwIsoT_pi (gwIsoT_P a) ζ)))
        (gwIsoT_E.symm (extChartAt 𝓘(ℝ, E2) x x)) (gwIsoT_E.symm v) := by
  set g : ℂ → E := fun ζ => f ((gwIsoT_e ha0 ha).symm (gwIsoT_pi (gwIsoT_P a) ζ))
  have hw : writtenInExtChartAt 𝓘(ℝ, E2) 𝓘(ℝ, E) x f = fun w : E2 => g (gwIsoT_E.symm w) := rfl
  have h1 : DifferentiableAt ℝ (fun w : E2 => g (gwIsoT_E.symm w)) (extChartAt 𝓘(ℝ, E2) x x) := by
    have := hf.differentiableWithinAt_writtenInExtChartAt
    rw [hw] at this
    simpa [differentiableWithinAt_univ] using this
  have h2 : DifferentiableAt ℝ g (gwIsoT_E.symm (extChartAt 𝓘(ℝ, E2) x x)) := by
    have h3 : g = (fun w : E2 => g (gwIsoT_E.symm w)) ∘ gwIsoT_E := by
      funext ζ
      simp only [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply]
    rw [h3]
    refine DifferentiableAt.comp _ ?_ gwIsoT_E.toContinuousLinearEquiv.differentiableAt
    simpa using h1
  rw [hf.mfderiv, hw]
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  have h4 := h2.hasFDerivAt.comp (extChartAt 𝓘(ℝ, E2) x x)
    gwIsoT_E.symm.toContinuousLinearEquiv.hasFDerivAt
  exact congrArg (fun L : E2 →L[ℝ] E => L v) h4.fderiv

variable (hJc : ∀ x, J.J x = J.J 0)

/-- The lift of a chart point: `π(E⁻¹(x)) = Φ_a(x)`. -/
lemma g2a_pi_chart (x : (gwIsoT_surf ha0 ha).S) :
    (gwIsoT_e ha0 ha).symm (gwIsoT_pi (gwIsoT_P a)
      (gwIsoT_E.symm (extChartAt 𝓘(ℝ, E2) x x))) = x :=
  (extChartAt 𝓘(ℝ, E2) x).left_inv (mem_extChartAt_source x)

include hβ hJc in
/-- **`∂̄` of the glued map** on `∂_s` at a point of `S_a`, for a constant `J`: there is a
representative `x = (s, t)` of the point, `-1 < s < L_a`, with
`∂̄(⊕_a η)(∂_s) = ½ (∂_s + J(0) ∂_t)(b F_η + (1 - b) F_η(· - λ_a))(x)`, and at `x` the glued maps
`⊕_a f` are read as `g2aGm`. -/
theorem g2a_dbar_u {η : S2 → E} (hη : GwIsoGSec η) (y : (gwIsoT_surf ha0 ha).S) :
    ∃ x : ℝ × ℝ, -1 < x.1 ∧ x.1 < (gwIsoG_lam a).re ∧
      (∀ f : S2 → E, gwIsoG_u β a f y = g2aGm β a (gwIsoCmp_Fp f) x) ∧
      (gwIsoT_surf ha0 ha).dbar J (gwIsoG_u β a η) y gwIsoFHS_e0 =
        g2aDb J (g2aGm β a (gwIsoCmp_Fp η)) x := by
  set ζ₀ := gwIsoT_E.symm (extChartAt 𝓘(ℝ, E2) y y) with hζ₀
  set L := (gwIsoT_P a).L with hL
  have hLp : 0 < L := gwIsoT_L_pos _
  have hLe : (gwIsoG_lam a).re = L := rfl
  set n : ℤ := ⌊(ζ₀.re + 1 / 2) / L⌋ with hn
  have h1 : (n : ℝ) * L ≤ ζ₀.re + 1 / 2 := by
    have := Int.floor_le ((ζ₀.re + 1 / 2) / L)
    rwa [le_div_iff₀ hLp] at this
  have h2 : ζ₀.re + 1 / 2 < ((n : ℝ) + 1) * L := by
    have := Int.lt_floor_add_one ((ζ₀.re + 1 / 2) / L)
    rwa [div_lt_iff₀ hLp] at this
  set ζ₁ := ζ₀ - n * gwIsoG_lam a with hζ₁
  have hre : ζ₁.re = ζ₀.re - n * L := by
    simp [hζ₁, hLe]
  have h3 : -1 < ζ₁.re := by rw [hre]; linarith
  have h4 : ζ₁.re < L := by rw [hre]; linarith
  have hlift : ∀ f : S2 → E, gwIsoG_u β a f y = gwIsoG_Gl β a f ζ₁ := fun f => by
    rw [← gwIsoG_lift_eq hβ ha0 ha h3 h4, hζ₁, gwIsoG_lift_sub, gwIsoG_lift]
    exact congrArg (gwIsoG_u β a f) (g2a_pi_chart ha0 ha y).symm
  refine ⟨(ζ₁.re, ζ₁.im), h3, h4, fun f => (hlift f).trans (g2a_Gl_eq f (ζ₁.re, ζ₁.im)), ?_⟩
  -- the derivative of the lift
  have hud : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E)
      (fun z : (gwIsoT_surf ha0 ha).S => gwIsoG_u β a η z) y :=
    (gwIsoG_contMDiffAt (gwIsoG_continuous ha0 ha hβ hη)
      (gwIsoG_sobInvHloc ha0 ha hβ hη y)).mdifferentiableAt one_ne_zero
  set G := g2aGm β a (gwIsoCmp_Fp η) with hG
  have hGd : Differentiable ℝ G := by
    have hF := (g2a_Fp_contDiff hη).differentiable one_ne_zero
    intro x
    have hb := (g2a_b_hasDerivAt hβ (glLength a) x.1).differentiableAt.comp x
      (differentiableAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := x))
    exact (hb.smul (hF x)).add (((differentiableAt_const _).sub hb).smul
      ((hF _).comp x (g2aTr_hasFDerivAt x).differentiableAt))
  let T : ℂ →L[ℝ] ℝ × ℝ := Complex.reCLM.prod Complex.imCLM
  have hev : (fun ζ : ℂ => gwIsoG_u β a η
      ((gwIsoT_e ha0 ha).symm (gwIsoT_pi (gwIsoT_P a) ζ))) =ᶠ[𝓝 ζ₀]
      fun ζ => G (T (ζ - n * gwIsoG_lam a)) := by
    have hc : ContinuousAt (fun ζ : ℂ => (ζ - n * gwIsoG_lam a).re) ζ₀ := by fun_prop
    filter_upwards [hc.eventually (lt_mem_nhds h3), hc.eventually (gt_mem_nhds h4)] with ζ e1 e2
    have := gwIsoG_lift_eq (η := η) hβ ha0 ha e1 e2
    rw [gwIsoG_lift_sub] at this
    exact this.trans (g2a_Gl_eq η (T (ζ - n * gwIsoG_lam a)))
  have hD : HasFDerivAt (fun ζ : ℂ => G (T (ζ - n * gwIsoG_lam a)))
      ((fderiv ℝ G (ζ₁.re, ζ₁.im)).comp T) ζ₀ := by
    have h5 : HasFDerivAt (fun ζ : ℂ => T (ζ - n * gwIsoG_lam a)) T ζ₀ := by
      have := T.hasFDerivAt.comp ζ₀ ((hasFDerivAt_id (𝕜 := ℝ) ζ₀).sub_const (n * gwIsoG_lam a))
      rwa [ContinuousLinearMap.comp_id] at this
    exact (hGd (ζ₁.re, ζ₁.im)).hasFDerivAt.comp ζ₀ h5
  let Du : E2 →L[ℝ] E := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E)
    (fun z : (gwIsoT_surf ha0 ha).S => gwIsoG_u β a η z) y
  have hv : ∀ v : E2, Du v = fderiv ℝ G (ζ₁.re, ζ₁.im) (v 0, v 1) := fun v => by
    refine (g2a_mfderiv_lift ha0 ha hud v).trans ?_
    refine (congrArg (fun L : ℂ →L[ℝ] E => L (gwIsoT_E.symm v))
      (hev.fderiv_eq.trans hD.fderiv)).trans ?_
    rw [gwIsoFHS_E_symm]
    simp [T]
  change (1 / 2 : ℝ) • (Du gwIsoFHS_e0 +
    J.J (gwIsoG_u β a η y) (Du (gwIsoT_Jc gwIsoFHS_e0))) = _
  rw [hJc, gwIsoFHS_Jc_e0, hv, hv, g2aDb]
  simp

end GWMemoir
