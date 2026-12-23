import GWMemoir.P1WId9
import GWMemoir.P1Sol3
import GWMemoir.NeckTestForms
import GWMemoir.NTDom

/-!
# Holomorphic polar coordinates on a component `S²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.1–1.2 (pp. 3–8): polar
coordinates `σ(s, t) = φ⁻¹(e^{-2π(s + it)})` at a nodal point, and forms read in them.

* `p1wi_holChart`: holomorphic charts are smooth;
* `P1WiHol ψ`: a smooth holomorphic chart of `S²`, read in `ℝ³`; `p1wiCc hc φ`: a holomorphic
  chart of a surface at a point of the component `c`, as a chart of `S²`; `P1WiCmp.formPolar`:
  the reading of a form in polar coordinates is the one of its restriction to the component;
* `p1wiSg ψ`: the polar coordinates; `p1wi_par_sg`: they are local parametrizations of `S²`;
* `p1wiVe ψ`, the vector `∂_s σ` in `ℝ³`; `p1wiRd ψ u ξ = ξ(∂_s σ)`; `p1wi_rd_eq`,
  `p1wi_polar_eq`: comparison with the reading in the chart of the target;
* `p1wi_frame`: the frame `V`, `y × V` of `y^⊥`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Holomorphic charts are smooth -/

section Hol

variable {m : ℕ} {X : NodalSurface m}

/-- **A holomorphic chart is smooth with smooth inverse.** -/
theorem p1wi_holChart {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S} (hφ : X.IsHolChart φ x) :
    P1soHolChart X φ := by
  have key : ∀ y ∈ φ.source, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ φ y ∧
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ φ.symm (φ y) := by
    intro y hy
    obtain ⟨ψ, hψ, hyψ, -⟩ := p1so_exists_holChart X y
    set e : OpenPartialHomeomorph ℂ ℂ := ψ.symm.trans φ with he
    have hes : ∀ z, z ∈ e.source ↔ z ∈ ψ.target ∧ ψ.symm z ∈ φ.source := fun z => by
      rw [he, OpenPartialHomeomorph.trans_source]; rfl
    have hea : ∀ z, e z = φ (ψ.symm z) := fun z => rfl
    have hz0 : ψ y ∈ e.source := (hes _).2 ⟨ψ.map_source hyψ, by rw [ψ.left_inv hyψ]; exact hy⟩
    have hd : DifferentiableOn ℂ e e.source := by
      intro z hz
      obtain ⟨hz1, hz2⟩ := (hes z).1 hz
      refine DifferentiableAt.differentiableWithinAt ?_
      have h1 := (hφ.2.2 _ hz2).1
      have h2 := hψ.mdiff_symm hz1
      have h3 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e z := h1.comp z h2
      have h4 : DifferentiableAt ℝ e z := mdifferentiableAt_iff_differentiableAt.1 h3
      have h5 : ∀ v : ℂ, fderiv ℝ e z v =
          X.areaMD φ (ψ.symm z) (P1soHolChart.Dsymm ψ z v) := fun v => by
        rw [← mfderiv_eq_fderiv]
        exact congrArg (fun T : ℂ →L[ℝ] ℂ => T v) (mfderiv_comp z h1 h2)
      refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨h4, ?_⟩
      rw [h5, h5, smul_eq_mul]
      have h6 := hψ.Dsymm_I hz1 1
      rw [mul_one] at h6
      rw [h6]
      exact (hφ.2.2 _ hz2).2 _
    have han : AnalyticAt ℂ e (ψ y) := hd.analyticAt (e.open_source.mem_nhds hz0)
    have hne : deriv e (ψ y) ≠ 0 := areaQ_deriv_ne_zero han (e.open_source.mem_nhds hz0) e.injOn
    have heC : ContDiffAt ℂ ∞ e (ψ y) := han.contDiffAt
    have hey : e (ψ y) = φ y := by rw [hea, ψ.left_inv hyψ]
    have hsymC : ContDiffAt ℂ ∞ e.symm (φ y) := by
      have ht : φ y ∈ e.target := by rw [← hey]; exact e.map_source hz0
      have hs : e.symm (φ y) = ψ y := by rw [← hey, e.left_inv hz0]
      refine e.contDiffAt_symm_deriv (f₀' := deriv e (ψ y)) hne ht ?_ ?_
      · rw [hs]; exact han.differentiableAt.hasDerivAt
      · rw [hs]; exact heC
    constructor
    · have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (fun z => e (ψ z)) y :=
        (heC.restrict_scalars ℝ).contMDiffAt.comp y (hψ.smooth y hyψ)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [ψ.open_source.mem_nhds hyψ] with z hz
      rw [hea, ψ.left_inv hz]
    · have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (fun z => ψ.symm (e.symm z)) (φ y) := by
        refine ContMDiffAt.comp (φ y) ?_ (hsymC.restrict_scalars ℝ).contMDiffAt
        have hs : e.symm (φ y) = ψ y := by rw [← hey, e.left_inv hz0]
        rw [hs]
        exact hψ.smooth_symm _ (ψ.map_source hyψ)
      refine h1.congr_of_eventuallyEq ?_
      have ht : φ y ∈ e.target := by rw [← hey]; exact e.map_source hz0
      filter_upwards [e.open_target.mem_nhds ht] with z hz
      have h2 : e (e.symm z) = z := e.right_inv hz
      have h3 := ((hes _).1 (e.map_target hz)).2
      rw [hea] at h2
      calc φ.symm z = φ.symm (φ (ψ.symm (e.symm z))) := by rw [h2]
        _ = _ := φ.left_inv h3
  refine ⟨fun y hy => (key y hy).1, fun z hz => ?_, fun y hy => (hφ.2.2 y hy).2⟩
  have := (key _ (φ.map_target hz)).2
  rwa [φ.right_inv hz] at this

end Hol

/-! ## 2. The inclusion of a component -/

section Cmp

variable {m : ℕ} {X : NodalSurface m} {c : S2 → X.S} (hc : P1WiCmp c)

include hc in
lemma P1WiCmp.smooth (y : S2) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ c y := by
  refine contMDiffAt_iff.2 ⟨hc.oe.continuous.continuousAt, ?_⟩
  refine contDiffWithinAt_id.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_) ?_
  · change extChartAt 𝓘(ℝ, E2) (c y) (c ((extChartAt 𝓘(ℝ, E2) y).symm v)) = v
    rw [hc.val, (extChartAt 𝓘(ℝ, E2) y).right_inv (s2_mem_target y v)]
  · change extChartAt 𝓘(ℝ, E2) (c y) (c ((extChartAt 𝓘(ℝ, E2) y).symm _)) = _
    rw [hc.val, (extChartAt 𝓘(ℝ, E2) y).right_inv (s2_mem_target y _)]; rfl

include hc in
/-- The derivative of the inclusion of a component is the identity in the charts. -/
lemma P1WiCmp.deriv (y : S2) (v : E2) : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) c y v = v := by
  have h3 : writtenInExtChartAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) y c = id := funext fun v => by
    change extChartAt 𝓘(ℝ, E2) (c y) (c ((extChartAt 𝓘(ℝ, E2) y).symm v)) = v
    rw [hc.val, (extChartAt 𝓘(ℝ, E2) y).right_inv (s2_mem_target y v)]
  have h4 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) c y (ContinuousLinearMap.id ℝ E2) := by
    refine ⟨hc.oe.continuous.continuousAt, ?_⟩
    rw [h3]
    exact hasFDerivWithinAt_id _ _
  exact congrArg (fun T : E2 →L[ℝ] E2 => T v) h4.mfderiv

/-- A chart of the surface as a chart of the component. -/
def p1wiCc (φ : OpenPartialHomeomorph X.S ℂ) : OpenPartialHomeomorph S2 ℂ :=
  (hc.oe.toOpenPartialHomeomorph c).trans φ

variable {φ : OpenPartialHomeomorph X.S ℂ}

lemma p1wiCc_apply (y : S2) : p1wiCc hc φ y = φ (c y) := rfl

lemma p1wiCc_source (y : S2) : y ∈ (p1wiCc hc φ).source ↔ c y ∈ φ.source := by
  rw [p1wiCc, OpenPartialHomeomorph.trans_source]
  simp

lemma p1wiCc_target (w : ℂ) : w ∈ (p1wiCc hc φ).target ↔ w ∈ φ.target ∧ φ.symm w ∈ range c := by
  rw [p1wiCc, OpenPartialHomeomorph.trans_target]
  simp

lemma p1wiCc_symm {w : ℂ} (hw : w ∈ (p1wiCc hc φ).target) :
    c ((p1wiCc hc φ).symm w) = φ.symm w := by
  have h1 := (p1wiCc hc φ).map_target hw
  have h2 := (p1wiCc hc φ).right_inv hw
  rw [p1wiCc_apply] at h2
  rw [← h2, φ.left_inv ((p1wiCc_source hc _).1 h1), h2]

end Cmp

/-! ## 3. Holomorphic charts of `S²` -/

/-- The derivative of `ψ⁻¹`, in `ℝ³`. -/
def p1wiDh (ψ : OpenPartialHomeomorph S2 ℂ) (w : ℂ) : ℂ →L[ℝ] E3 :=
  fderiv ℝ (fun w => (ψ.symm w : E3)) w

/-- **A smooth holomorphic chart of `S²`.** -/
structure P1WiHol (ψ : OpenPartialHomeomorph S2 ℂ) : Prop where
  smooth : ∀ y ∈ ψ.source, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ ψ y
  smooth_symm : ∀ w ∈ ψ.target, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ ψ.symm w
  holo : ∀ w ∈ ψ.target, ∀ v, p1wiDh ψ w (Complex.I * v) = crossL (ψ.symm w : E3) (p1wiDh ψ w v)

/-- The derivative of `ψ⁻¹` through the tangent map. -/
lemma p1wi_dh_eq {ψ : OpenPartialHomeomorph S2 ℂ} {w : ℂ}
    (h : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ ψ.symm w) (v : ℂ) :
    p1wiDh ψ w v = incD (ψ.symm w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ψ.symm w v) := by
  have h1 := mfderiv_comp w ((contMDiff_coe_sphere (m := ∞) (n := 2) (ψ.symm w)).mdifferentiableAt
    (by simp)) (h.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h1
  exact congrArg (fun T : ℂ →L[ℝ] E3 => T v) h1

section HolCmp

variable {m : ℕ} {X : NodalSurface m} {c : S2 → X.S} (hc : P1WiCmp c)
  {φ : OpenPartialHomeomorph X.S ℂ}

/-- **A holomorphic chart of the surface is one of the component.** -/
theorem p1wi_hol_ch (hJ : ∀ z, X.j.J (c z) = jStdMap z) (hφ : P1soHolChart X φ) :
    P1WiHol (p1wiCc hc φ) := by
  have hsym : ∀ w ∈ (p1wiCc hc φ).target,
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (p1wiCc hc φ).symm w := by
    intro w hw
    set z := (p1wiCc hc φ).symm w with hz
    have h1 := hφ.smooth_symm w ((p1wiCc_target hc w).1 hw).1
    have hcz : φ.symm w = c z := (p1wiCc_symm hc hw).symm
    have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) (c z)) (φ.symm w) := by
      rw [hcz]; exact contMDiffAt_extChartAt
    have h3 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞
        (fun w => (extChartAt 𝓘(ℝ, E2) z).symm (extChartAt 𝓘(ℝ, E2) (c z) (φ.symm w))) w :=
      (contMDiff_s2_symm z).contMDiffAt.comp w (h2.comp w h1)
    refine h3.congr_of_eventuallyEq ?_
    have h4 : ContinuousAt (p1wiCc hc φ).symm w := (p1wiCc hc φ).continuousAt_symm hw
    filter_upwards [(p1wiCc hc φ).open_target.mem_nhds hw,
      h4.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) z)] with w' h5 h6
    rw [← p1wiCc_symm hc h5, hc.val, (extChartAt 𝓘(ℝ, E2) z).left_inv h6]
  refine ⟨fun y hy => ?_, hsym, fun w hw v => ?_⟩
  · exact (hφ.smooth _ ((p1wiCc_source hc y).1 hy)).comp y (hc.smooth y)
  · have hw' := ((p1wiCc_target hc w).1 hw).1
    have hd : ∀ v, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (p1wiCc hc φ).symm w v = P1soHolChart.Dsymm φ w v := by
      intro v
      have h1 := mfderiv_comp w ((hc.smooth ((p1wiCc hc φ).symm w)).mdifferentiableAt (by simp))
        ((hsym w hw).mdifferentiableAt (by simp))
      have h2 : c ∘ (p1wiCc hc φ).symm =ᶠ[𝓝 w] φ.symm := by
        filter_upwards [(p1wiCc hc φ).open_target.mem_nhds hw] with w' h5
        exact p1wiCc_symm hc h5
      rw [h2.mfderiv_eq] at h1
      refine ((congrArg (fun T : ℂ →L[ℝ] E2 => T v) h1).trans ?_).symm
      exact hc.deriv _ _
    rw [p1wi_dh_eq (hsym w hw), p1wi_dh_eq (hsym w hw)]
    refine (congrArg (incD _) ((hd (Complex.I * v)).trans (hφ.Dsymm_I hw' v))).trans ?_
    refine Eq.trans ?_ (congrArg (fun a => crossL _ (incD ((p1wiCc hc φ).symm w) a)) (hd v)).symm
    rw [← p1wiCc_symm hc hw, hJ]
    exact incD_retrD_of_perp _ (inner_crossL_self _ _)

end HolCmp

/-! ## 4. Polar coordinates -/

lemma p1wi_contDiff_expPolar : ContDiff ℝ ∞ expPolar := by
  have := contDiff_expPolar_sh 0 0
  simpa using this

lemma p1wi_expPolar_ne (p : ℝ × ℝ) : expPolar p ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_expPolar]; exact (Real.exp_pos _).ne'

/-- **`e^{-2π(s+it)}` has a smooth local inverse at every point.** -/
theorem p1wi_exp_inv (p : ℝ × ℝ) : ∃ ℓ : ℂ → ℝ × ℝ,
    (∀ᶠ w in 𝓝 (expPolar p), ContDiffAt ℝ ∞ ℓ w ∧ expPolar (ℓ w) = w) ∧
      ∀ᶠ q in 𝓝 p, ℓ (expPolar q) = q := by
  set w₀ := expPolar p with hw₀
  have h0 : w₀ ≠ 0 := p1wi_expPolar_ne p
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hadd : ∀ a b : ℝ × ℝ, expPolar (a + b) = expPolar a * expPolar b := fun a b => by
    simp only [expPolar_def, Prod.fst_add, Prod.snd_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  refine ⟨fun w => p + (-(Complex.log (w / w₀)).re / (2 * Real.pi),
    -(Complex.log (w / w₀)).im / (2 * Real.pi)), ?_, ?_⟩
  · have hc : ContinuousAt (fun w : ℂ => w / w₀) w₀ := continuousAt_id.div_const _
    have h1 : ∀ᶠ w in 𝓝 w₀, w / w₀ ∈ Complex.slitPlane := by
      refine hc.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds ?_)
      rw [div_self h0]; exact Complex.one_mem_slitPlane
    filter_upwards [h1, isOpen_ne.mem_nhds h0] with w hw hw0
    have hw0 : w ≠ 0 := hw0
    constructor
    · have h2 : ContDiffAt ℝ ∞ (fun w : ℂ => Complex.log (w / w₀)) w :=
        ((Complex.contDiffAt_log (n := ∞) hw).restrict_scalars ℝ).comp w
          (contDiffAt_id.mul contDiffAt_const)
      exact contDiffAt_const.add
        (((Complex.reCLM.contDiff.contDiffAt.comp w h2).neg.div_const _).prodMk
          ((Complex.imCLM.contDiff.contDiffAt.comp w h2).neg.div_const _))
    · rw [hadd, ← hw₀, expPolar_def]
      have h3 : (-2 * Real.pi : ℂ) * (((-(Complex.log (w / w₀)).re / (2 * Real.pi) : ℝ) : ℂ) +
          ((-(Complex.log (w / w₀)).im / (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
          Complex.log (w / w₀) := by
        have hπ' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        conv_rhs => rw [← Complex.re_add_im (Complex.log (w / w₀))]
        push_cast
        field_simp
        ring
      simp only at h3 ⊢
      rw [h3, Complex.exp_log (div_ne_zero hw0 h0), mul_div_cancel₀ _ h0]
  · have hI : ∀ᶠ q in 𝓝 p, |q.2 - p.2| < 1 / 2 := by
      have : ContinuousAt (fun q : ℝ × ℝ => |q.2 - p.2|) p := by fun_prop
      refine this.eventually (gt_mem_nhds ?_)
      simp
    filter_upwards [hI] with q hq
    rw [abs_lt] at hq
    have h2 : expPolar q / w₀ = Complex.exp ((-2 * Real.pi : ℂ) * (((q.1 - p.1 : ℝ) : ℂ) +
        ((q.2 - p.2 : ℝ) : ℂ) * Complex.I)) := by
      rw [div_eq_iff h0, hw₀, expPolar_def, expPolar_def, ← Complex.exp_add]
      congr 1; push_cast; ring
    have him : ((-2 * Real.pi : ℂ) * (((q.1 - p.1 : ℝ) : ℂ) +
        ((q.2 - p.2 : ℝ) : ℂ) * Complex.I)).im = -2 * Real.pi * (q.2 - p.2) := by
      simp
    have hre : ((-2 * Real.pi : ℂ) * (((q.1 - p.1 : ℝ) : ℂ) +
        ((q.2 - p.2 : ℝ) : ℂ) * Complex.I)).re = -2 * Real.pi * (q.1 - p.1) := by
      simp
    have h3 := Complex.log_exp (x := (-2 * Real.pi : ℂ) * (((q.1 - p.1 : ℝ) : ℂ) +
      ((q.2 - p.2 : ℝ) : ℂ) * Complex.I)) (by rw [him]; nlinarith [Real.pi_pos])
      (by rw [him]; nlinarith [Real.pi_pos])
    rw [h2, h3, hre, him]
    ext
    · simp only [Prod.fst_add]; field_simp; ring
    · simp only [Prod.snd_add]; field_simp; ring

section Polar

variable {ψ : OpenPartialHomeomorph S2 ℂ}

/-- The polar coordinates `σ(s, t) = ψ⁻¹(e^{-2π(s + it)})`. -/
def p1wiSg (ψ : OpenPartialHomeomorph S2 ℂ) (p : ℝ × ℝ) : S2 := ψ.symm (expPolar p)

/-- **The polar coordinates are local parametrizations.** -/
theorem p1wi_par_sg (hψ : P1WiHol ψ) {p : ℝ × ℝ} (hp : expPolar p ∈ ψ.target) :
    ∃ ρ, P1WiPar (p1wiSg ψ) ρ p := by
  obtain ⟨ℓ, h1, h2⟩ := p1wi_exp_inv p
  have hec : Tendsto expPolar (𝓝 p) (𝓝 (expPolar p)) :=
    p1wi_contDiff_expPolar.continuous.tendsto p
  have hs : p1wiSg ψ p ∈ ψ.source := ψ.map_target hp
  have hψp : ψ (p1wiSg ψ p) = expPolar p := ψ.right_inv hp
  have hψc : Tendsto ψ (𝓝 (p1wiSg ψ p)) (𝓝 (expPolar p)) := by
    have := (ψ.continuousAt hs).tendsto; rwa [hψp] at this
  refine ⟨fun y => ℓ (ψ y), ?_, ?_, ?_, ?_⟩
  · filter_upwards [hec.eventually (ψ.open_target.mem_nhds hp)] with q hq
    exact (hψ.smooth_symm _ hq).comp q p1wi_contDiff_expPolar.contMDiff.contMDiffAt
  · filter_upwards [hψc.eventually h1, ψ.open_source.mem_nhds hs] with y hy hys
    exact hy.1.contMDiffAt.comp y (hψ.smooth y hys)
  · filter_upwards [h2, hec.eventually (ψ.open_target.mem_nhds hp)] with q hq hq'
    simp only [p1wiSg]
    rw [ψ.right_inv hq', hq]
  · filter_upwards [hψc.eventually h1, ψ.open_source.mem_nhds hs] with y hy hys
    simp only [p1wiSg]
    rw [hy.2, ψ.left_inv hys]

/-- The vector `∂_s σ`, in `ℝ³`. -/
def p1wiVe (ψ : OpenPartialHomeomorph S2 ℂ) (p : ℝ × ℝ) : E3 :=
  p1wiDh ψ (expPolar p) (-2 * Real.pi * expPolar p)

/-- The derivative `∂_s σ` through the tangent map. -/
lemma p1wi_sg_deriv (hψ : P1WiHol ψ) {p : ℝ × ℝ} (hp : expPolar p ∈ ψ.target) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (p1wiSg ψ) p ∧
      incD (p1wiSg ψ p) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (p1wiSg ψ) p (1, 0)) = p1wiVe ψ p := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) expPolar p :=
    p1wi_contDiff_expPolar.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have h2 := (hψ.smooth_symm _ hp).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  refine ⟨h2.comp p h1, ?_⟩
  have h3 := mfderiv_comp p h2 h1
  rw [mfderiv_eq_fderiv] at h3
  rw [p1wiVe, p1wi_dh_eq (hψ.smooth_symm _ hp), ← fderiv_expPolar_one_zero]
  exact congrArg (fun T : ℝ × ℝ →L[ℝ] E2 => incD (p1wiSg ψ p) (T (1, 0))) h3

/-- **The form `ξ` along `u` read in polar coordinates**: `ξ(∂_s σ)` in `ℝ³`. -/
def p1wiRd (ψ : OpenPartialHomeomorph S2 ℂ) (u : S2 → S2) (ξ : S2 → E2 →L[ℝ] E2) (p : ℝ × ℝ) :
    E3 := p1wiHF u ξ (p1wiSg ψ p) (p1wiVe ψ p)

lemma p1wi_rd_incD (hψ : P1WiHol ψ) {u : S2 → S2} {ξ : S2 → E2 →L[ℝ] E2} {p : ℝ × ℝ}
    (hp : expPolar p ∈ ψ.target) : p1wiRd ψ u ξ p = incD (u (p1wiSg ψ p)) (ξ (p1wiSg ψ p)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (p1wiSg ψ) p (1, 0))) := by
  rw [p1wiRd, ← (p1wi_sg_deriv hψ hp).2, p1wiHF, p1wiHat_apply]
  exact congrArg (fun a => incD (u (p1wiSg ψ p)) (ξ (p1wiSg ψ p) a)) (retrD_incD _ _)

section Red

variable {m : ℕ} {X : NodalSurface m} {c : S2 → X.S} (hc : P1WiCmp c)
  {φ : OpenPartialHomeomorph X.S ℂ} {u : X.S → S2} {ξ : X.S → E2 →L[ℝ] E2}

/-- **The reading of the library in polar coordinates on a component.** -/
theorem p1wi_polar_eq (hψ : P1WiHol (p1wiCc hc φ)) (x : X.S) {p : ℝ × ℝ}
    (hp : expPolar p ∈ (p1wiCc hc φ).target) :
    X.formInPolar u ξ φ x p = tangentCoordChange 𝓘(ℝ, E2) (u (c (p1wiSg (p1wiCc hc φ) p))) (u x)
      (u (c (p1wiSg (p1wiCc hc φ) p))) (retrD (u (c (p1wiSg (p1wiCc hc φ) p)))
        (p1wiRd (p1wiCc hc φ) (u ∘ c) (fun y => ξ (c y)) p)) := by
  have h1 : c (p1wiSg (p1wiCc hc φ) p) = X.polar φ p := p1wiCc_symm hc hp
  have h2 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (X.polar φ) p (1, 0) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (p1wiSg (p1wiCc hc φ)) p (1, 0) := by
    have h3 := mfderiv_comp p ((hc.smooth (p1wiSg (p1wiCc hc φ) p)).mdifferentiableAt (by simp))
      (p1wi_sg_deriv hψ hp).1
    have h4 : c ∘ p1wiSg (p1wiCc hc φ) =ᶠ[𝓝 p] X.polar φ := by
      filter_upwards [p1wi_contDiff_expPolar.continuous.continuousAt.preimage_mem_nhds
        ((p1wiCc hc φ).open_target.mem_nhds hp)] with q hq
      exact p1wiCc_symm hc hq
    rw [h4.mfderiv_eq] at h3
    refine (congrArg (fun T : ℝ × ℝ →L[ℝ] E2 => T (1, 0)) h3).trans ?_
    exact hc.deriv _ _
  rw [p1wi_rd_incD hψ hp]
  change tangentCoordChange 𝓘(ℝ, E2) (u (X.polar φ p)) (u x) (u (X.polar φ p))
    (ξ (X.polar φ p) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (X.polar φ) p (1, 0))) = _
  rw [h2, ← h1]
  exact congrArg _ (retrD_incD _ _).symm

/-- The reading in the chart of the target, from the reading in `ℝ³`. -/
theorem p1wi_polar_T1 (hψ : P1WiHol (p1wiCc hc φ)) (x : X.S) {p : ℝ × ℝ}
    (hp : expPolar p ∈ (p1wiCc hc φ).target)
    (hs : u (c (p1wiSg (p1wiCc hc φ) p)) ∈ (extChartAt 𝓘(ℝ, E2) (u x)).source) :
    X.formInPolar u ξ φ x p = p1wiT1 (u x) (u (c (p1wiSg (p1wiCc hc φ) p)))
      (p1wiRd (p1wiCc hc φ) (u ∘ c) (fun y => ξ (c y)) p) := by
  rw [p1wi_polar_eq hc hψ x hp, p1wiT1_eq hs]; rfl

/-- The reading in `ℝ³`, from the reading in the chart of the target. -/
theorem p1wi_polar_T2 (hψ : P1WiHol (p1wiCc hc φ)) (x : X.S) {p : ℝ × ℝ}
    (hp : expPolar p ∈ (p1wiCc hc φ).target)
    (hs : u (c (p1wiSg (p1wiCc hc φ) p)) ∈ (extChartAt 𝓘(ℝ, E2) (u x)).source) :
    p1wiRd (p1wiCc hc φ) (u ∘ c) (fun y => ξ (c y)) p =
      p1wiT2 (u x) (extChartAt 𝓘(ℝ, E2) (u x) (u (c (p1wiSg (p1wiCc hc φ) p))))
        (X.formInPolar u ξ φ x p) := by
  rw [p1wi_polar_eq hc hψ x hp, p1wiT2_chart hs]
  set q := u (c (p1wiSg (p1wiCc hc φ) p))
  have h1 : tangentCoordChange 𝓘(ℝ, E2) (u x) q q (tangentCoordChange 𝓘(ℝ, E2) q (u x) q
      (retrD q (p1wiRd (p1wiCc hc φ) (u ∘ c) (fun y => ξ (c y)) p))) =
      retrD q (p1wiRd (p1wiCc hc φ) (u ∘ c) (fun y => ξ (c y)) p) := by
    rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hs⟩, mem_extChartAt_source _⟩,
      tangentCoordChange_self (mem_extChartAt_source _)]
  change _ = incD q (tangentCoordChange 𝓘(ℝ, E2) (u x) q q _)
  rw [h1, p1wi_rd_incD hψ hp]
  exact congrArg (incD q) (retrD_incD _ _).symm

end Red

end Polar

/-! ## 5. An anti-linear form from one of its values -/

/-- The frame `V`, `y × V` of the plane `y^⊥`. -/
lemma p1wi_frame (y V e : E3) (hy : inner ℝ y y = 1) (hV : inner ℝ y V = 0) :
    inner ℝ V V • p1wiP y e = inner ℝ V e • V + inner ℝ (crossL y V) e • crossL y V := by
  rw [p1wiP_apply]
  simp only [crossL_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_three, cross_apply] at hy hV ⊢
  ext i
  fin_cases i
  · simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.isValue]
    linear_combination (-((V 0 ^ 2 + V 1 ^ 2 + V 2 ^ 2) * e 0 -
      (V 0 * e 0 + V 1 * e 1 + V 2 * e 2) * V 0)) * hy -
      (-(y 0 * V 0 + y 1 * V 1 + y 2 * V 2) * e 0 + (y 0 * e 0 + y 1 * e 1 + y 2 * e 2) * V 0 +
        (V 0 * e 0 + V 1 * e 1 + V 2 * e 2) * y 0) * hV
  · simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.mk_one, Fin.isValue]
    linear_combination (-((V 0 ^ 2 + V 1 ^ 2 + V 2 ^ 2) * e 1 -
      (V 0 * e 0 + V 1 * e 1 + V 2 * e 2) * V 1)) * hy -
      (-(y 0 * V 0 + y 1 * V 1 + y 2 * V 2) * e 1 + (y 0 * e 0 + y 1 * e 1 + y 2 * e 2) * V 1 +
        (V 0 * e 0 + V 1 * e 1 + V 2 * e 2) * y 1) * hV
  · simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.reduceFinMk, Fin.isValue]
    linear_combination (-((V 0 ^ 2 + V 1 ^ 2 + V 2 ^ 2) * e 2 -
      (V 0 * e 0 + V 1 * e 1 + V 2 * e 2) * V 2)) * hy -
      (-(y 0 * V 0 + y 1 * V 1 + y 2 * V 2) * e 2 + (y 0 * e 0 + y 1 * e 1 + y 2 * e 2) * V 2 +
        (V 0 * e 0 + V 1 * e 1 + V 2 * e 2) * y 2) * hV

end GWMemoir
