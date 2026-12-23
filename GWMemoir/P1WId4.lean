import GWMemoir.P1WId3
import GWMemoir.P1BunV1
import GWMemoir.P1BunT21

/-!
# Forms along maps into `S²` read in `ℝ³`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (pp. 7–8) and §4
(pp. 92–101): the class `H²_loc` of a form `ξ` along a map `u : S² → S²` and the transports `Γ` of
the charts.

A linear map `L : T_p S² → T_q S²` is read as `L̂ = ι_q L (dr)_p : ℝ³ → ℝ³`, `ι` the inclusion and
`r` the radial retraction (`p1wiHat`).  The reading is multiplicative, and

* `p1wi_hat_form`: `(L ∘ ξ)^ = L̂ ∘ ξ̂`; `p1wiHat_inj`: `L̂` determines `L`;
* `p1wiT1`, `p1wiT2`: the changes of charts read in `ℝ³`, smooth in the point;
* **`p1wi_trN`**, **`p1wi_trM`**: the transports of the two local additions of `S²` are smooth
  functions of the two points `y`, `ex(y, v)`;
* `p1wi_inv`: the reading of the inverse;
* **`p1wi_form_chart`**: `ξ̂` is of class `2` at `y₀` if and only if the form read in charts of the
  domain and of the target is.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

/-! ## 1. The reading in `ℝ³` -/

/-- The projection `w ↦ w - ⟪e, w⟫ e`. -/
def p1wiP (e : E3) : E3 →L[ℝ] E3 := ContinuousLinearMap.id ℝ E3 - (innerSL ℝ e).smulRight e

lemma p1wiP_apply (e w : E3) : p1wiP e w = w - inner ℝ e w • e := rfl

lemma p1wi_smulRight {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : F → E3}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ fun x => (innerSL ℝ (a x)).smulRight (b x) := by
  have h := (((ContinuousLinearMap.smulRightL ℝ E3 E3).comp (innerSL ℝ (E := E3))).contDiff.comp
    ha).clm_apply hb
  exact h

lemma contDiff_p1wiP : ContDiff ℝ ∞ p1wiP := by
  unfold p1wiP
  exact contDiff_const.sub (p1wi_smulRight contDiff_id contDiff_id)

lemma p1wi_n (y : S2) : inner ℝ (y : E3) (y : E3) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]

lemma p1wi_incD_retrD (y : S2) (w : E3) : incD y (retrD y w) = p1wiP y w := by
  have h : inner ℝ (y : E3) (w - inner ℝ (y : E3) w • (y : E3)) = 0 := by
    rw [inner_sub_right, inner_smul_right, p1wi_n]; ring
  have h1 := incD_retrD_of_perp y h
  rwa [map_sub, map_smul, p1bta_retrD_self, smul_zero, sub_zero] at h1

/-- **`L : T_p S² → T_q S²` read in `ℝ³`.** -/
def p1wiHat (p q : S2) (L : E2 →L[ℝ] E2) : E3 →L[ℝ] E3 := (incD q).comp (L.comp (retrD p))

lemma p1wiHat_apply (p q : S2) (L : E2 →L[ℝ] E2) (w : E3) :
    p1wiHat p q L w = incD q (L (retrD p w)) := rfl

lemma p1wiHat_comp (p q r : S2) (L K : E2 →L[ℝ] E2) :
    p1wiHat p r (K.comp L) = (p1wiHat q r K).comp (p1wiHat p q L) :=
  ContinuousLinearMap.ext fun w => by
    simp only [p1wiHat_apply, ContinuousLinearMap.comp_apply, retrD_incD]

lemma p1wiHat_back (p q : S2) (L : E2 →L[ℝ] E2) :
    (retrD q).comp ((p1wiHat p q L).comp (incD p)) = L :=
  ContinuousLinearMap.ext fun w => by
    simp only [p1wiHat_apply, ContinuousLinearMap.comp_apply, retrD_incD]

lemma p1wiHat_inj {p q : S2} {L K : E2 →L[ℝ] E2} (h : p1wiHat p q L = p1wiHat p q K) : L = K := by
  rw [← p1wiHat_back p q L, h, p1wiHat_back]

lemma p1wiHat_id (p : S2) : p1wiHat p p (ContinuousLinearMap.id ℝ E2) = p1wiP p :=
  ContinuousLinearMap.ext fun w => p1wi_incD_retrD p w

lemma p1wiHat_add (p q : S2) (L K : E2 →L[ℝ] E2) :
    p1wiHat p q (L + K) = p1wiHat p q L + p1wiHat p q K :=
  ContinuousLinearMap.ext fun w => by simp [p1wiHat_apply]

lemma p1wiHat_smul (p q : S2) (c : ℝ) (L : E2 →L[ℝ] E2) :
    p1wiHat p q (c • L) = c • p1wiHat p q L :=
  ContinuousLinearMap.ext fun w => by simp [p1wiHat_apply]

/-! ## 2. Changes of charts -/

/-- The derivative of the chart at `c`, on `ℝ³`. -/
def p1wiT1 (c : S2) (e : E3) : E3 →L[ℝ] E2 :=
  fderiv ℝ (fun e : E3 => extChartAt 𝓘(ℝ, E2) c (retr e)) e

/-- The derivative of the inverse of the chart at `c`. -/
def p1wiT2 (c : S2) (x : E2) : E2 →L[ℝ] E3 := fderiv ℝ (s2Inc c) x

lemma contDiff_p1wiT2 (c : S2) : ContDiff ℝ ∞ (p1wiT2 c) :=
  (contDiff_s2Inc c).fderiv_right (by simp)

lemma p1wi_chart_retr {c q : S2} (hq : q ∈ (extChartAt 𝓘(ℝ, E2) c).source) :
    ∀ᶠ e in 𝓝 (q : E3), ContDiffAt ℝ ∞ (fun e : E3 => extChartAt 𝓘(ℝ, E2) c (retr e)) e := by
  have h0 : ∀ᶠ e in 𝓝 (q : E3), e ≠ 0 := isOpen_ne.mem_nhds (ne_zero_of_mem_unit_sphere q)
  have h1 : ∀ᶠ e in 𝓝 (q : E3), retr e ∈ (extChartAt 𝓘(ℝ, E2) c).source := by
    refine (contMDiffAt_retr q).continuousAt.preimage_mem_nhds ?_
    rw [retr_coe]; exact (isOpen_extChartAt_source c).mem_nhds hq
  filter_upwards [h0, h1] with e he hs
  have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) c) (retr e) :=
    contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hs)
  exact contMDiffAt_iff_contDiffAt.1 (h2.comp e (ncM_contMDiffAt_retr he))

lemma p1wiT1_smooth {c q : S2} (hq : q ∈ (extChartAt 𝓘(ℝ, E2) c).source) :
    ∀ᶠ e in 𝓝 (q : E3), ContDiffAt ℝ ∞ (p1wiT1 c) e :=
  (p1wi_chart_retr hq).mono fun _ h => h.fderiv_right (by simp)

lemma p1wiT1_eq {c q : S2} (hq : q ∈ (extChartAt 𝓘(ℝ, E2) c).source) :
    p1wiT1 c q = (tangentCoordChange 𝓘(ℝ, E2) q c q).comp (retrD q) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E2) retr (q : E3) :=
    (contMDiffAt_retr q).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) c) (retr (q : E3)) := by
    rw [retr_coe]; exact s2_mdifferentiableAt_chart c q hq
  rw [p1wiT1, ← mfderiv_eq_fderiv]
  change mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) c ∘ retr) (q : E3) = _
  rw [mfderiv_comp _ h2 h1, retr_coe, s2_mfderiv_chart c q hq]
  rfl

lemma p1wiT1_incD {c q : S2} (hq : q ∈ (extChartAt 𝓘(ℝ, E2) c).source) (v : E2) :
    p1wiT1 c q (incD q v) = tangentCoordChange 𝓘(ℝ, E2) q c q v := by
  rw [p1wiT1_eq hq]
  exact congrArg (tangentCoordChange 𝓘(ℝ, E2) q c q) (retrD_incD q v)

lemma p1wiT2_eq (c : S2) (x : E2) : p1wiT2 c x = (incD ((extChartAt 𝓘(ℝ, E2) c).symm x)).comp
    (tangentCoordChange 𝓘(ℝ, E2) c ((extChartAt 𝓘(ℝ, E2) c).symm x)
      ((extChartAt 𝓘(ℝ, E2) c).symm x)) := fderiv_s2Inc c x

lemma p1wiT2_chart {c q : S2} (hq : q ∈ (extChartAt 𝓘(ℝ, E2) c).source) :
    p1wiT2 c (extChartAt 𝓘(ℝ, E2) c q) = (incD q).comp (tangentCoordChange 𝓘(ℝ, E2) c q q) := by
  rw [p1wiT2_eq, p1g6_symm_chart hq]

/-! ## 3. The transports -/

/-- The transport of the local addition of the charts `σ_{c(x)}`, from `y` to `e`. -/
def p1wiTrN (p : E3 × E3) : E3 →L[ℝ] E3 :=
  (fderiv ℝ (p1lSinv (p1lCen p.1)) (p1lS (p1lCen p.1) p.2)).comp
    ((fderiv ℝ (p1lS (p1lCen p.1)) p.1).comp (p1wiP p.1))

/-- The transport of the radial local addition, from `y` to `e`. -/
def p1wiTrM (p : E3 × E3) : E3 →L[ℝ] E3 :=
  (inner ℝ p.1 p.2 * (1 / 2 : ℝ)) •
    ((p1wiP p.2 - (crossL p.2).comp (crossL p.1)).comp (p1wiP p.1))

lemma contDiff_p1wiTrM : ContDiff ℝ ∞ p1wiTrM := by
  have h1 : ContDiff ℝ ∞ fun p : E3 × E3 => p1wiP p.1 := contDiff_p1wiP.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : E3 × E3 => p1wiP p.2 := contDiff_p1wiP.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ fun p : E3 × E3 => crossL p.1 := crossL.contDiff.comp contDiff_fst
  have h4 : ContDiff ℝ ∞ fun p : E3 × E3 => crossL p.2 := crossL.contDiff.comp contDiff_snd
  exact ((contDiff_fst.inner ℝ contDiff_snd).mul contDiff_const).smul
    ((h2.sub (h4.clm_comp h3)).clm_comp h1)

/-- **The reading of the transport of `ncM_localAddition`.** -/
theorem p1wi_trM (y : S2) (v : E2) :
    p1wiHat y (ncM_localAddition.ex ⟨y, v⟩) (ncM_localAddition.transport jStd y v) =
      p1wiTrM ((y : E3), (ncM_localAddition.ex ⟨y, v⟩ : S2)) := by
  refine ContinuousLinearMap.ext fun w₀ => ?_
  set w : E2 := retrD y w₀
  set e : S2 := ncM_localAddition.ex ⟨y, v⟩ with he
  have hw : p1wiP (y : E3) w₀ = incD y w := (p1wi_incD_retrD y w₀).symm
  have hj : ∀ (z : S2) (a : E2), incD z (jStdMap z a) = crossL z (incD z a) := fun z a =>
    incD_retrD_of_perp z (inner_crossL_self _ _)
  have hq := ncM_lift_ne_zero y v
  have hq' := norm_ne_zero_iff.2 hq
  have h1 := p1bvg_dex y v w
  have h2 := p1bvg_dex y v (jStdMap y w)
  rw [hj] at h2
  change ‖(y : E3) + incD y v‖ • incD e _ = incD y w - inner ℝ (e : E3) (incD y w) • (e : E3) at h1
  change ‖(y : E3) + incD y v‖ • incD e _ = crossL y (incD y w) -
    inner ℝ (e : E3) (crossL y (incD y w)) • (e : E3) at h2
  have h4 : ‖(y : E3) + incD y v‖ •
      crossL (e : E3) (incD e (ncM_localAddition.dex y v (jStdMap y w))) =
      crossL e (crossL y (incD y w)) := by
    rw [← map_smul, h2, map_sub, map_smul]
    have : crossL (e : E3) (e : E3) = 0 := by
      have h5 : crossL (e : E3) (e : E3) = WithLp.toLp 2
          (crossProduct (WithLp.ofLp (e : E3)) (WithLp.ofLp (e : E3))) := crossL_apply _ _
      rw [h5, cross_self]; rfl
    rw [this, smul_zero, sub_zero]
  have hG : ‖(y : E3) + incD y v‖ • incD e (ncM_localAddition.transport jStd y v w) =
      (1 / 2 : ℝ) • ((incD y w - inner ℝ (e : E3) (incD y w) • (e : E3)) -
        crossL e (crossL y (incD y w))) := by
    have h3 : ncM_localAddition.transport jStd y v w = (1 / 2 : ℝ) •
        (ncM_localAddition.dex y v w - jStdMap e (ncM_localAddition.dex y v (jStdMap y w))) := rfl
    rw [h3, map_smul, map_sub, hj, smul_comm, smul_sub, h1, h4]
  have hin : inner ℝ (y : E3) (e : E3) = ‖(y : E3) + incD y v‖⁻¹ := by
    rw [he, ncM_localAddition_ex_coe, inner_smul_right, inner_add_right, p1wi_n, inner_incD]; ring
  have hL : incD e (ncM_localAddition.transport jStd y v w) = ‖(y : E3) + incD y v‖⁻¹ •
      ‖(y : E3) + incD y v‖ • incD e (ncM_localAddition.transport jStd y v w) := by
    rw [smul_smul, inv_mul_cancel₀ hq', one_smul]
  change incD e (ncM_localAddition.transport jStd y v w) = (inner ℝ (y : E3) (e : E3) *
    (1 / 2 : ℝ)) • ((p1wiP e - (crossL e).comp (crossL y)) (p1wiP (y : E3) w₀))
  rw [hL, hG, hin, hw, smul_smul]
  rfl

/-- The points where the transport `p1wiTrN` is smooth. -/
lemma contDiffAt_p1wiTrN {y e : S2} (h : 1 + inner ℝ (p1lCen y) (e : E3) ≠ 0) :
    ∀ᶠ p in 𝓝 ((y : E3), (e : E3)), ContDiffAt ℝ ∞ p1wiTrN p := by
  have hM : ∀ᶠ p in 𝓝 ((y : E3), (e : E3)), ContDiffAt ℝ ∞ p1lCen p.1 := by
    have h1 : ∀ᶠ x in 𝓝 (y : E3), p1lM x ≠ 0 :=
      contDiff_p1lM.continuous.continuousAt.eventually_ne (p1lM_ne_zero y)
    have h2 : ∀ᶠ x in 𝓝 (y : E3), ContDiffAt ℝ ∞ p1lCen x := h1.mono fun x hx =>
      ((contDiff_p1lM.contDiffAt.norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).smul
        contDiff_p1lM.contDiffAt
    exact (continuous_fst.tendsto ((y : E3), (e : E3))).eventually h2
  have hc := hM.self_of_nhds.continuousAt.comp (f := (Prod.fst : E3 × E3 → E3))
    continuousAt_fst
  have hy : 1 + inner ℝ (p1lCen y) (y : E3) ≠ 0 := by
    have := inner_p1lCen_pos y; positivity
  have h2 : ∀ᶠ p in 𝓝 ((y : E3), (e : E3)), 1 + inner ℝ (p1lCen p.1) p.2 ≠ 0 :=
    (continuousAt_const.add (hc.inner continuousAt_snd)).eventually_ne h
  have h3 : ∀ᶠ p in 𝓝 ((y : E3), (e : E3)), 1 + inner ℝ (p1lCen p.1) p.1 ≠ 0 :=
    (continuousAt_const.add (hc.inner continuousAt_fst)).eventually_ne hy
  filter_upwards [hM, h2, h3] with p hp hp2 hp3
  have hcp : ContDiffAt ℝ ∞ (fun p : E3 × E3 => p1lCen p.1) p := hp.comp p contDiffAt_fst
  have hS : ContDiffAt ℝ ∞ (fun p : E3 × E3 => p1lS (p1lCen p.1) p.2) p :=
    ContDiffAt.comp (g := fun q : E3 × E3 => p1lS q.1 q.2)
      (f := fun p : E3 × E3 => (p1lCen p.1, p.2)) p (contDiffAt_p1lS hp2)
      (hcp.prodMk contDiffAt_snd)
  have hA : ContDiffAt ℝ ∞ (fun p : E3 × E3 =>
      fderiv ℝ (p1lSinv (p1lCen p.1)) (p1lS (p1lCen p.1) p.2)) p := by
    refine ContDiffAt.fderiv (f := fun p : E3 × E3 => p1lSinv (p1lCen p.1))
      (g := fun p => p1lS (p1lCen p.1) p.2) (n := ∞) ?_ hS (by simp)
    exact ContDiffAt.comp (g := fun q : E3 × E3 => p1lSinv q.1 q.2)
      (f := fun r : (E3 × E3) × E3 => (p1lCen r.1.1, r.2)) _ contDiff_p1lSinv.contDiffAt
      ((ContDiffAt.comp (g := fun p : E3 × E3 => p1lCen p.1) _ hcp contDiffAt_fst).prodMk
        contDiffAt_snd)
  have hB : ContDiffAt ℝ ∞ (fun p : E3 × E3 => fderiv ℝ (p1lS (p1lCen p.1)) p.1) p := by
    refine ContDiffAt.fderiv (f := fun p : E3 × E3 => p1lS (p1lCen p.1))
      (g := fun p => p.1) (n := ∞) ?_ contDiffAt_fst (by simp)
    exact ContDiffAt.comp (g := fun q : E3 × E3 => p1lS q.1 q.2)
      (f := fun r : (E3 × E3) × E3 => (p1lCen r.1.1, r.2)) _ (contDiffAt_p1lS hp3)
      ((ContDiffAt.comp (g := fun p : E3 × E3 => p1lCen p.1) _ hcp contDiffAt_fst).prodMk
        contDiffAt_snd)
  exact hA.clm_comp (hB.clm_comp (contDiff_p1wiP.contDiffAt.comp p contDiffAt_fst))

/-- **The reading of the transport of `p1NLoc`.** -/
theorem p1wi_trN (y : S2) (v : E2) :
    p1wiHat y (p1NLoc.ex ⟨y, v⟩) (p1NLoc.transport jStd y v) =
      p1wiTrN ((y : E3), (p1NLoc.ex ⟨y, v⟩ : S2)) ∧
    1 + inner ℝ (p1lCen y) ((p1NLoc.ex ⟨y, v⟩ : S2) : E3) ≠ 0 := by
  set e : S2 := p1NLoc.ex ⟨y, v⟩ with he
  set c : S2 := p1bu1Cen y with hc
  have hy := p1bu1_mem_source y
  have hes : e ∈ (extChartAt 𝓘(ℝ, E2) c).source := by
    rw [he, p1bu1_ex_chart]; exact s2_symm_mem_source _ _
  have hSe : p1lS (c : E3) (e : E3) = chartV c (extChartAt 𝓘(ℝ, E2) c e) :=
    (chartV_extChartAt c hes).symm
  refine ⟨ContinuousLinearMap.ext fun w₀ => ?_, ?_⟩
  · set w : E2 := retrD y w₀
    have hw : p1wiP (y : E3) w₀ = incD y w := (p1wi_incD_retrD y w₀).symm
    have h1 : fderiv ℝ (p1lS (c : E3)) (y : E3) (incD y w) =
        chartV c (tangentCoordChange 𝓘(ℝ, E2) y c y w) := p1lT_eq_chartV c hy w
    have h2 : s2Inc c = p1lSinv (c : E3) ∘ chartV c := funext (p1lSinv_chartV c)
    have h3 : ∀ a : E2, fderiv ℝ (p1lSinv (c : E3)) (chartV c (extChartAt 𝓘(ℝ, E2) c e))
        (chartV c a) = p1wiT2 c (extChartAt 𝓘(ℝ, E2) c e) a := fun a => by
      rw [p1wiT2, h2, fderiv_comp _ (differentiable_p1lSinv _ _) (chartV c).differentiableAt,
        (chartV c).fderiv]
      rfl
    change incD e (p1NLoc.transport jStd y v w) = fderiv ℝ (p1lSinv (c : E3)) (p1lS (c : E3) e)
      (fderiv ℝ (p1lS (c : E3)) (y : E3) (p1wiP (y : E3) w₀))
    rw [hw, h1, hSe, h3, p1wiT2_chart hes, p1bu1_transport_chart]
    rfl
  · have h := p1NLoc_ex_coe y v
    rw [← he] at h
    rw [h]
    exact p1lG_ne (norm_p1lCen y) (p1lCen_ne y) _

/-! ## 4. The inverse -/

/-- `L̂` completed by the normal directions. -/
def p1wiFl (p q : E3) (A : E3 →L[ℝ] E3) : E3 →L[ℝ] E3 := A + (innerSL ℝ p).smulRight q

lemma p1wi_fl_mul {p q : S2} {L K : E2 →L[ℝ] E2} (h : K.comp L = ContinuousLinearMap.id ℝ E2) :
    p1wiFl q p (p1wiHat q p K) * p1wiFl p q (p1wiHat p q L) = 1 := by
  refine ContinuousLinearMap.ext fun w => ?_
  change p1wiHat q p K (p1wiHat p q L w + inner ℝ (p : E3) w • (q : E3)) +
    inner ℝ (q : E3) (p1wiHat p q L w + inner ℝ (p : E3) w • (q : E3)) • (p : E3) = w
  have h1 : p1wiHat q p K (p1wiHat p q L w) = p1wiP p w := by
    have := congrArg (fun T : E3 →L[ℝ] E3 => T w) (p1wiHat_comp p q p L K)
    rw [h, p1wiHat_id] at this
    exact this.symm
  have h2 : p1wiHat q p K (q : E3) = 0 := by
    rw [p1wiHat_apply, p1bta_retrD_self, map_zero, map_zero]
  have h3 : inner ℝ (q : E3) (p1wiHat p q L w) = 0 := inner_incD _ _
  rw [map_add, map_smul, h1, h2, inner_add_right, h3, inner_smul_right, p1wi_n, p1wiP_apply]
  simp

/-- **The reading of the inverse** of `L` from the one of `L`. -/
theorem p1wi_inv {p q : S2} {L K : E2 →L[ℝ] E2} (h : K.comp L = ContinuousLinearMap.id ℝ E2)
    (h' : L.comp K = ContinuousLinearMap.id ℝ E2) :
    IsUnit (p1wiFl p q (p1wiHat p q L)) ∧
      p1wiHat q p K = Ring.inverse (p1wiFl p q (p1wiHat p q L)) - (innerSL ℝ (q : E3)).smulRight
        (p : E3) := by
  have h1 := p1wi_fl_mul (p := p) (q := q) h
  have h2 := p1wi_fl_mul (p := q) (q := p) h'
  have hu : IsUnit (p1wiFl p q (p1wiHat p q L)) := ⟨⟨_, _, h2, h1⟩, rfl⟩
  refine ⟨hu, ?_⟩
  have h3 : Ring.inverse (p1wiFl p q (p1wiHat p q L)) = p1wiFl q p (p1wiHat q p K) :=
    Ring.inverse_unit (⟨_, _, h2, h1⟩ : (E3 →L[ℝ] E3)ˣ)
  rw [h3, p1wiFl, add_sub_cancel_right]

/-! ## 5. The classes along a map -/

/-- The map `u` is of class `3` at `y`. -/
abbrev P1WiU (u : S2 → S2) (y : S2) : Prop := SobInvHloc 3 (fun y => (u y : E3)) y

/-- **The form `ξ` along `u` is of class `2` at `y`.** -/
abbrev P1WiF (u : S2 → S2) (ξ : S2 → E2 →L[ℝ] E2) (y : S2) : Prop :=
  SobInvHloc 2 (fun y => p1wiHat y (u y) (ξ y)) y

/-- A family of maps `L(y) : T_{u(y)} → T_{v(y)}` of class `3` at `y`. -/
abbrev P1WiL (u v : S2 → S2) (L : S2 → E2 →L[ℝ] E2) (y : S2) : Prop :=
  SobInvHloc 3 (fun y => p1wiHat (u y) (v y) (L y)) y

section Cls

variable {u v w : S2 → S2} {y : S2} {ξ ζ : S2 → E2 →L[ℝ] E2} {L K : S2 → E2 →L[ℝ] E2}

theorem p1wi_hloc_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    {f g : S2 → E} (hf : SobInvHloc k f y) (h : f =ᶠ[𝓝 y] g) : SobInvHloc k g y := by
  refine SobInvAt.congr hf ?_
  have hc : ContinuousAt (extChartAt 𝓘(ℝ, E2) y).symm (extChartAt 𝓘(ℝ, E2) y y) :=
    continuousAt_extChartAt_symm y
  have h2 : Tendsto (extChartAt 𝓘(ℝ, E2) y).symm (𝓝 (extChartAt 𝓘(ℝ, E2) y y)) (𝓝 y) := by
    have := hc.tendsto; rwa [extChartAt_to_inv] at this
  exact h2.eventually h

theorem p1wi_hloc_id (k : ℕ) : SobInvHloc k (fun y : S2 => (y : E3)) y :=
  p1wi_smooth (Eventually.of_forall fun _ => (contDiff_s2Inc y).contDiffAt)

theorem p1wi_hloc_contMDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} {f : S2 → E} (hf : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ f) :
    SobInvHloc k f y :=
  p1wi_smooth (Eventually.of_forall fun _ =>
    contMDiffAt_iff_contDiffAt.1 (hf.comp (contMDiff_s2_symm y) _))

theorem P1WiF.comp (hL : P1WiL u v L y) (hξ : P1WiF u ξ y) :
    P1WiF v (fun y => (L y).comp (ξ y)) y := by
  refine SobInvAt.congr (p1wi_clm32 hL hξ) (Eventually.of_forall fun a => ?_)
  exact (p1wiHat_comp _ _ _ _ _).symm

theorem P1WiL.comp (hK : P1WiL v w K y) (hL : P1WiL u v L y) :
    P1WiL u w (fun y => (K y).comp (L y)) y := by
  refine SobInvAt.congr (p1wi_clm33 hK hL) (Eventually.of_forall fun a => ?_)
  exact (p1wiHat_comp _ _ _ _ _).symm

theorem P1WiF.add (hξ : P1WiF u ξ y) (hζ : P1WiF u ζ y) : P1WiF u (fun y => ξ y + ζ y) y := by
  refine SobInvAt.congr (SobInvAt.add hξ hζ) (Eventually.of_forall fun a => ?_)
  exact (p1wiHat_add _ _ _ _).symm

theorem P1WiF.smul {f : S2 → ℝ} (hf : SobInvHloc 3 f y) (hξ : P1WiF u ξ y) :
    P1WiF u (fun y => f y • ξ y) y := by
  refine SobInvAt.congr (p1wi_bilin (ContinuousLinearMap.lsmul ℝ ℝ) hf hξ)
    (Eventually.of_forall fun a => ?_)
  exact (p1wiHat_smul _ _ _ _).symm

theorem P1WiF.zero (u : S2 → S2) (y : S2) : P1WiF u (fun _ => 0) y := by
  refine SobInvAt.congr (sobInvAt_const _ 0 _) (Eventually.of_forall fun a => ?_)
  simp [p1wiHat]

theorem P1WiF.congr (hξ : P1WiF u ξ y) (h : ∀ᶠ x in 𝓝 y, ξ x = ζ x) : P1WiF u ζ y :=
  p1wi_hloc_congr hξ (h.mono fun _ hx => by simp only [hx])

theorem P1WiF.congr_map (hξ : P1WiF u ξ y) (h : u =ᶠ[𝓝 y] v) : P1WiF v ξ y :=
  p1wi_hloc_congr hξ (h.mono fun _ hx => by simp only [hx])

theorem P1WiL.congr (hL : P1WiL u v L y) (h : ∀ᶠ x in 𝓝 y, L x = K x) : P1WiL u v K y :=
  p1wi_hloc_congr hL (h.mono fun _ hx => by simp only [hx])

/-- A smooth function of the two maps is of class `3`. -/
theorem p1wi_hloc_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hu : P1WiU u y) (hv : P1WiU v y) {T : E3 × E3 → E}
    (hT : ∀ᶠ p in 𝓝 ((u y : E3), (v y : E3)), ContDiffAt ℝ ∞ T p) :
    SobInvHloc 3 (fun x => T (u x, v x)) y := by
  refine p1wi_comp (p1wi_pair hu hv) (T := T) ?_
  simp only [Function.comp_apply, extChartAt_to_inv]
  exact hT

/-- **The transports of the radial local addition are of class `3`.** -/
theorem p1wi_L_trM {η : S2 → E2} (hu : P1WiU u y)
    (hv : P1WiU (fun x => ncM_localAddition.ex ⟨u x, η x⟩) y) :
    P1WiL u (fun x => ncM_localAddition.ex ⟨u x, η x⟩)
      (fun x => ncM_localAddition.transport jStd (u x) (η x)) y :=
  p1wi_hloc_congr (p1wi_hloc_two hu hv (Eventually.of_forall fun _ => contDiff_p1wiTrM.contDiffAt))
    (Eventually.of_forall fun x => (p1wi_trM (u x) (η x)).symm)

/-- **The transports of `p1NLoc` are of class `3`.** -/
theorem p1wi_L_trN {η : S2 → E2} (hu : P1WiU u y)
    (hv : P1WiU (fun x => p1NLoc.ex ⟨u x, η x⟩) y) :
    P1WiL u (fun x => p1NLoc.ex ⟨u x, η x⟩)
      (fun x => p1NLoc.transport jStd (u x) (η x)) y :=
  p1wi_hloc_congr (p1wi_hloc_two hu hv (contDiffAt_p1wiTrN (p1wi_trN (u y) (η y)).2))
    (Eventually.of_forall fun x => ((p1wi_trN (u x) (η x)).1).symm)

/-- **The inverse of a family of class `3` is of class `3`.** -/
theorem P1WiL.inv (hu : P1WiU u y) (hv : P1WiU v y) (hL : P1WiL u v L y)
    (h : ∀ x, (K x).comp (L x) = ContinuousLinearMap.id ℝ E2)
    (h' : ∀ x, (L x).comp (K x) = ContinuousLinearMap.id ℝ E2) : P1WiL v u K y := by
  have h1 := p1wi_comp (p1wi_pair hL (p1wi_pair hu hv))
    (T := fun p : (E3 →L[ℝ] E3) × E3 × E3 => Ring.inverse (p1wiFl p.2.1 p.2.2 p.1) -
      (innerSL ℝ p.2.2).smulRight p.2.1) ?_
  · refine SobInvAt.congr h1 (Eventually.of_forall fun a => ?_)
    exact (p1wi_inv (h _) (h' _)).2.symm
  · have hF : ContDiff ℝ ∞ fun p : (E3 →L[ℝ] E3) × E3 × E3 => p1wiFl p.2.1 p.2.2 p.1 :=
      contDiff_fst.add (p1wi_smulRight (contDiff_fst.comp contDiff_snd)
        (contDiff_snd.comp contDiff_snd))
    have hG : ContDiff ℝ ∞ fun p : (E3 →L[ℝ] E3) × E3 × E3 => (innerSL ℝ p.2.2).smulRight p.2.1 :=
      p1wi_smulRight (contDiff_snd.comp contDiff_snd) (contDiff_fst.comp contDiff_snd)
    refine (hF.continuous.continuousAt.eventually (Units.isOpen.mem_nhds ?_)).mono fun p hp => ?_
    · exact (p1wi_inv (h _) (h' _)).1
    · obtain ⟨U, hU⟩ := hp
      refine ContDiffAt.sub ?_ hG.contDiffAt
      refine ContDiffAt.comp p (g := Ring.inverse) ?_ hF.contDiffAt
      rw [← hU]
      exact contDiffAt_ringInverse ℝ U

/-- **The form read in charts**: `Γ_{u(y) → q₀} ξ(y) Γ_{c → y}` at `y = φ_c⁻¹(x)`. -/
def p1wiCh (u : S2 → S2) (ξ : S2 → E2 →L[ℝ] E2) (c q₀ : S2) (x : E2) : E2 →L[ℝ] E2 :=
  (tangentCoordChange 𝓘(ℝ, E2) (u ((extChartAt 𝓘(ℝ, E2) c).symm x)) q₀
      (u ((extChartAt 𝓘(ℝ, E2) c).symm x))).comp
    ((ξ ((extChartAt 𝓘(ℝ, E2) c).symm x)).comp
      (tangentCoordChange 𝓘(ℝ, E2) c ((extChartAt 𝓘(ℝ, E2) c).symm x)
        ((extChartAt 𝓘(ℝ, E2) c).symm x)))

/-- The class of a function on `S²` read in the chart at `c`. -/
theorem p1wi_hloc_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} {c y₀ : S2}
    (hy : y₀ ∈ (extChartAt 𝓘(ℝ, E2) c).source) (f : S2 → E) : SobInvHloc k f y₀ ↔
      SobInvAt sobInv_LE2 k (f ∘ (extChartAt 𝓘(ℝ, E2) c).symm) (extChartAt 𝓘(ℝ, E2) c y₀) := by
  have h := sobInvHloc_iff_chart (k := k) sobInv_LE2 (chartAt E2 c)
    (fun y hy => contMDiffOn_chart.contMDiffAt ((chartAt E2 c).open_source.mem_nhds hy))
    (fun v hv => contMDiffOn_chart_symm.contMDiffAt ((chartAt E2 c).open_target.mem_nhds hv))
    (y := y₀) (by rwa [extChartAt_source] at hy) f
  simpa [extChartAt, OpenPartialHomeomorph.extend, Function.comp_def] using h

/-- **`ξ̂` is of class `2` at `y₀` exactly when the form read in charts is.** -/
theorem p1wi_form_chart {c q₀ y₀ : S2} (hu : P1WiU u y₀)
    (hy : y₀ ∈ (extChartAt 𝓘(ℝ, E2) c).source) (hq : u y₀ ∈ (extChartAt 𝓘(ℝ, E2) q₀).source)
    (ξ : S2 → E2 →L[ℝ] E2) : P1WiF u ξ y₀ ↔
      SobInvAt sobInv_LE2 2 (p1wiCh u ξ c q₀) (extChartAt 𝓘(ℝ, E2) c y₀) := by
  set ψ := extChartAt 𝓘(ℝ, E2) c
  have hsy : ψ.symm (ψ y₀) = y₀ := ψ.left_inv hy
  have hu' := (p1wi_hloc_chart hy _).1 hu
  have hcs : Tendsto ψ.symm (𝓝 (ψ y₀)) (𝓝 y₀) := by
    have := (contMDiff_s2_symm c).continuous.tendsto (ψ y₀)
    rwa [hsy] at this
  have huc : ContinuousAt u y₀ := by
    have h1 := SobInvHloc.continuousAt hu
    exact Topology.IsInducing.subtypeVal.continuousAt_iff.2 h1
  have hev : ∀ᶠ x in 𝓝 (ψ y₀), u (ψ.symm x) ∈ (extChartAt 𝓘(ℝ, E2) q₀).source :=
    hcs.eventually (huc.preimage_mem_nhds ((isOpen_extChartAt_source q₀).mem_nhds hq))
  rw [P1WiF, p1wi_hloc_chart hy]
  constructor
  · intro h
    have hA : SobInvAt sobInv_LE2 3 (fun x => p1wiT1 q₀ (u (ψ.symm x))) (ψ y₀) := by
      refine p1wi_comp hu' (T := p1wiT1 q₀) ?_
      change ∀ᶠ e in 𝓝 (u (ψ.symm (ψ y₀)) : E3), _
      rw [hsy]
      exact p1wiT1_smooth hq
    have hB : SobInvAt sobInv_LE2 3 (p1wiT2 c) (ψ y₀) :=
      p1wi_smooth (Eventually.of_forall fun _ => (contDiff_p1wiT2 c).contDiffAt)
    refine (p1wi_clm32 hA (p1wi_clm23 h hB)).congr (hev.mono fun x hx => ?_)
    refine ContinuousLinearMap.ext fun w => ?_
    change p1wiT1 q₀ (u (ψ.symm x)) (incD (u (ψ.symm x)) (ξ (ψ.symm x)
      (retrD (ψ.symm x) (p1wiT2 c x w)))) = _
    rw [p1wiT1_incD hx, p1wiT2_eq]
    change tangentCoordChange 𝓘(ℝ, E2) _ q₀ _ (ξ (ψ.symm x) (retrD (ψ.symm x)
      (incD (ψ.symm x) (tangentCoordChange 𝓘(ℝ, E2) c (ψ.symm x) (ψ.symm x) w)))) = _
    rw [retrD_incD]
    rfl
  · intro h
    have hA : SobInvAt sobInv_LE2 3 (fun x => p1wiT2 q₀ (extChartAt 𝓘(ℝ, E2) q₀
        (retr (u (ψ.symm x) : E3)))) (ψ y₀) := by
      refine p1wi_comp hu' (T := fun e => p1wiT2 q₀ (extChartAt 𝓘(ℝ, E2) q₀ (retr e))) ?_
      change ∀ᶠ e in 𝓝 (u (ψ.symm (ψ y₀)) : E3), _
      rw [hsy]
      exact (p1wi_chart_retr hq).mono fun e he => (contDiff_p1wiT2 q₀).contDiffAt.comp e he
    have hB : SobInvAt sobInv_LE2 3 (fun x => p1wiT1 c (ψ.symm x)) (ψ y₀) := by
      refine p1wi_comp ((p1wi_hloc_chart hy _).1 (p1wi_hloc_id 3)) (T := p1wiT1 c) ?_
      change ∀ᶠ e in 𝓝 (ψ.symm (ψ y₀) : E3), _
      rw [hsy]
      exact p1wiT1_smooth hy
    refine (p1wi_clm32 hA (p1wi_clm23 h hB)).congr (hev.mono fun x hx => ?_)
    refine ContinuousLinearMap.ext fun w => ?_
    change p1wiT2 q₀ (extChartAt 𝓘(ℝ, E2) q₀ (retr (u (ψ.symm x) : E3)))
      (tangentCoordChange 𝓘(ℝ, E2) (u (ψ.symm x)) q₀ (u (ψ.symm x)) (ξ (ψ.symm x)
        (tangentCoordChange 𝓘(ℝ, E2) c (ψ.symm x) (ψ.symm x) (p1wiT1 c (ψ.symm x) w)))) = _
    rw [retr_coe, p1wiT2_chart hx, p1wiT1_eq (s2_symm_mem_source c x)]
    change incD (u (ψ.symm x)) (tangentCoordChange 𝓘(ℝ, E2) q₀ (u (ψ.symm x)) (u (ψ.symm x))
      (tangentCoordChange 𝓘(ℝ, E2) (u (ψ.symm x)) q₀ (u (ψ.symm x)) (ξ (ψ.symm x)
        (tangentCoordChange 𝓘(ℝ, E2) c (ψ.symm x) (ψ.symm x)
          (tangentCoordChange 𝓘(ℝ, E2) (ψ.symm x) c (ψ.symm x) (retrD (ψ.symm x) w)))))) = _
    rw [s2_tcc_inv _ _ hx, s2_tcc_inv _ _ (s2_symm_mem_source c x)]
    rfl

end Cls

end GWMemoir
