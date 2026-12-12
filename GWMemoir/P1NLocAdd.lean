import GWMemoir.P1NLocStereo

/-!
# A local addition of `S²` which is the addition of the chart at `e₂` near `e₂`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.6 (2)–(3)
(p. 65) and p. 52, for `Q = S²` and the node value `e₂` of the centres of the strata `D_{ij}` of
`Z_{0,3}(ℙ¹)` (`GWMemoir.P1NodeGlue`).

Definition 3.6 (3) asks for an exponential map which near the image of the nodal points is the
addition of a chart.  On `S²` such a map is given by the stereographic projections `σ_c` from
`-c` (`GWMemoir.P1NLocStereo`) with a centre `c = c(x)` depending on the base point:

  `ex(x, v) = σ_{c(x)}⁻¹(σ_{c(x)}(x) + dσ_{c(x)}(x) v)`  (**`p1NLoc`**),

where `c : S² → S²` is smooth, `c(x) = e₂` for `⟪x, e₂⟫ ≥ 1/2`, `c(x) = x` for `⟪x, e₂⟫ ≤ 1/4`,
and `⟪c(x), x⟫ > 0` throughout (`p1lCen`: the normalization of `(1 - h) x + h e₂`, `h` a cut-off
in `⟪x, e₂⟫`).  For each `x` the fibre map `ex_x` is the inverse of a chart, composed with an
injective affine map, so it is an embedding of all of `T_x S²`, onto `S² ∖ {-c(x)}`; the domain
is `O = TS²`.

* `p1NLoc : LocalAddition E2 S2`, with `p1NLoc_O`, `p1NLoc_ex_coe`;
* **`p1NLoc_chart`**: where `c(x) = e₂`, `ex(x, v) = φ⁻¹(φ(x) + Γ_{x → e₂} v)` for all `v`, `φ`
  the chart of `S²` at `e₂`;
* **`p1NLoc_affine : P1NAffine p1NLoc 1`**: the disc `|φ| < 1` lies in `⟪x, e₂⟫ > 1/2`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

/-! ## 1. The centre map -/

/-- The cut-off `h`: `0` for `⟪x, e₂⟫ ≤ 1/4`, `1` for `⟪x, e₂⟫ ≥ 1/2`. -/
def p1lH (x : E3) : ℝ := Real.smoothTransition (4 * inner ℝ x ((pt 2 : S2) : E3) - 1)

/-- `(1 - h) x + h e₂`. -/
def p1lM (x : E3) : E3 := (1 - p1lH x) • x + p1lH x • ((pt 2 : S2) : E3)

/-- **The centre** `c(x)`, the normalization of `(1 - h) x + h e₂`. -/
def p1lCen (x : E3) : E3 := ‖p1lM x‖⁻¹ • p1lM x

theorem contDiff_p1lH : ContDiff ℝ ∞ p1lH :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)).sub contDiff_const)

theorem contDiff_p1lM : ContDiff ℝ ∞ p1lM :=
  ((contDiff_const.sub contDiff_p1lH).smul contDiff_id).add (contDiff_p1lH.smul contDiff_const)

lemma p1lH_nonneg (x : E3) : 0 ≤ p1lH x := Real.smoothTransition.nonneg _

lemma p1lH_le_one (x : E3) : p1lH x ≤ 1 := Real.smoothTransition.le_one _

lemma p1l_inner_le_one (x : S2) : inner ℝ (x : E3) ((pt 2 : S2) : E3) ≤ 1 := by
  have h := real_inner_le_norm (x : E3) ((pt 2 : S2) : E3)
  rwa [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere (pt 2 : S2), mul_one] at h

/-- `⟪(1 - h) x + h e₂, x⟫ > 0`. -/
theorem inner_p1lM_pos (x : S2) : 0 < inner ℝ (p1lM x) (x : E3) := by
  have e : inner ℝ (p1lM x) (x : E3) =
      (1 - p1lH x) + p1lH x * inner ℝ (x : E3) ((pt 2 : S2) : E3) := by
    rw [p1lM, inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere x, real_inner_comm]
    simp
  rw [e]
  rcases le_or_gt (inner ℝ (x : E3) ((pt 2 : S2) : E3)) (1 / 4) with ht | ht
  · have h0 : p1lH x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [h0]; norm_num
  · nlinarith [p1lH_nonneg x, p1lH_le_one x,
      mul_nonneg (p1lH_nonneg x) (sub_nonneg.2 ht.le)]

lemma p1lM_ne_zero (x : S2) : p1lM x ≠ 0 := by
  intro h
  have := inner_p1lM_pos x
  rw [h, inner_zero_left] at this
  exact lt_irrefl _ this

theorem norm_p1lCen (x : S2) : ‖p1lCen x‖ = 1 := by
  rw [p1lCen, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (p1lM_ne_zero x))]

/-- `⟪c(x), x⟫ > 0`. -/
theorem inner_p1lCen_pos (x : S2) : 0 < inner ℝ (p1lCen x) (x : E3) := by
  rw [p1lCen, inner_smul_left]
  exact mul_pos (by simpa using norm_pos_iff.2 (p1lM_ne_zero x)) (inner_p1lM_pos x)

/-- `x ≠ -c(x)`. -/
theorem p1lCen_ne (x : S2) : 1 + inner ℝ (p1lCen x) (x : E3) ≠ 0 :=
  (add_pos zero_lt_one (inner_p1lCen_pos x)).ne'

/-- **`c(x) = e₂`** for `⟪x, e₂⟫ ≥ 1/2`. -/
theorem p1lCen_eq_pt {x : E3} (hx : 1 / 2 ≤ inner ℝ x ((pt 2 : S2) : E3)) :
    p1lCen x = ((pt 2 : S2) : E3) := by
  have h1 : p1lH x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hm : p1lM x = ((pt 2 : S2) : E3) := by rw [p1lM, h1]; simp
  rw [p1lCen, hm, norm_eq_of_mem_sphere (pt 2 : S2), inv_one, one_smul]

/-- **`c(x) = x`** for `⟪x, e₂⟫ ≤ 1/4`. -/
theorem p1lCen_eq_self {x : S2} (hx : inner ℝ (x : E3) ((pt 2 : S2) : E3) ≤ 1 / 4) :
    p1lCen x = (x : E3) := by
  have h0 : p1lH x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have hm : p1lM x = (x : E3) := by rw [p1lM, h0]; simp
  rw [p1lCen, hm, norm_eq_of_mem_sphere x, inv_one, one_smul]

theorem contDiffAt_p1lCen (x : S2) : ContDiffAt ℝ ∞ p1lCen (x : E3) :=
  ((contDiff_p1lM.contDiffAt.norm ℝ (p1lM_ne_zero x)).inv
    (norm_ne_zero_iff.2 (p1lM_ne_zero x))).smul contDiff_p1lM.contDiffAt

/-! ## 2. The map `ex` -/

/-- `ex`, read in `ℝ³`: `σ_c⁻¹(σ_c(x) + dσ_c(x) T ι(v))`, `c = c(x)`. -/
def p1NLocE (p : TangentBundle 𝓘(ℝ, E2) S2) : E3 :=
  p1lG (p1lCen p.proj) p.proj (incD p.proj p.2)

/-- **`ex`.** -/
def p1NLocEx (p : TangentBundle 𝓘(ℝ, E2) S2) : S2 := retr (p1NLocE p)

theorem norm_p1NLocE (p : TangentBundle 𝓘(ℝ, E2) S2) : ‖p1NLocE p‖ = 1 :=
  norm_p1lG (norm_p1lCen p.proj) (p1lCen_ne p.proj) _

lemma p1NLocE_ne_zero (p : TangentBundle 𝓘(ℝ, E2) S2) : p1NLocE p ≠ 0 := by
  intro h
  have := norm_p1NLocE p
  rw [h, norm_zero] at this
  exact zero_ne_one this

theorem p1NLocEx_coe (p : TangentBundle 𝓘(ℝ, E2) S2) : ((p1NLocEx p : S2) : E3) = p1NLocE p := by
  rw [p1NLocEx, ncM_retr_coe (p1NLocE_ne_zero p), norm_p1NLocE, inv_one, one_smul]

theorem contMDiff_p1l_proj :
    ContMDiff 𝓘(ℝ, E2).tangent 𝓘(ℝ, E3) ∞
      (fun p : TangentBundle 𝓘(ℝ, E2) S2 => ((p.proj : S2) : E3)) :=
  (contMDiff_coe_sphere (m := ∞) (n := 2) (E := E3)).comp (Bundle.contMDiff_proj _)

theorem contMDiff_p1l_incD :
    ContMDiff 𝓘(ℝ, E2).tangent 𝓘(ℝ, E3) ∞
      (fun p : TangentBundle 𝓘(ℝ, E2) S2 => incD p.proj p.2) := by
  refine (contMDiff_ncM_lift.sub contMDiff_p1l_proj).congr fun p => ?_
  simp [ncM_lift]

theorem contMDiff_p1NLocE : ContMDiff 𝓘(ℝ, E2).tangent 𝓘(ℝ, E3) ∞ p1NLocE := by
  intro p
  have hc : ContMDiffAt 𝓘(ℝ, E2).tangent 𝓘(ℝ, E3) ∞
      (fun p : TangentBundle 𝓘(ℝ, E2) S2 => p1lCen p.proj) p :=
    ContMDiffAt.comp (g := p1lCen) (f := fun p : TangentBundle 𝓘(ℝ, E2) S2 => ((p.proj : S2) : E3))
      p (contDiffAt_p1lCen p.proj).contMDiffAt (contMDiff_p1l_proj p)
  have ht : ContMDiffAt 𝓘(ℝ, E2).tangent 𝓘(ℝ, E3 × E3 × E3) ∞
      (fun p : TangentBundle 𝓘(ℝ, E2) S2 =>
        (p1lCen p.proj, ((p.proj : S2) : E3), incD p.proj p.2)) p :=
    hc.prodMk_space ((contMDiff_p1l_proj p).prodMk_space (contMDiff_p1l_incD p))
  have hG : ContMDiffAt 𝓘(ℝ, E3 × E3 × E3) 𝓘(ℝ, E3) ∞
      (fun q : E3 × E3 × E3 => p1lG q.1 q.2.1 q.2.2)
      (p1lCen p.proj, ((p.proj : S2) : E3), incD p.proj p.2) :=
    (contDiffAt_p1lG (q := (p1lCen p.proj, ((p.proj : S2) : E3), incD p.proj p.2))
      (p1lCen_ne p.proj)).contMDiffAt
  exact ContMDiffAt.comp (g := fun q : E3 × E3 × E3 => p1lG q.1 q.2.1 q.2.2)
    (f := fun p : TangentBundle 𝓘(ℝ, E2) S2 =>
      (p1lCen p.proj, ((p.proj : S2) : E3), incD p.proj p.2)) p hG ht

theorem contMDiff_p1NLocEx : ContMDiff 𝓘(ℝ, E2).tangent 𝓘(ℝ, E2) ∞ p1NLocEx := fun p =>
  (ncM_contMDiffAt_retr (p1NLocE_ne_zero p)).comp p (contMDiff_p1NLocE p)

theorem p1NLocEx_zero (q : S2) : p1NLocEx ⟨q, 0⟩ = q := by
  apply Subtype.ext
  rw [p1NLocEx_coe]
  change p1lG (p1lCen q) q (incD q 0) = q
  rw [map_zero, p1lG_zero, p1lSinv_p1lS (norm_p1lCen q) (norm_eq_of_mem_sphere q) (p1lCen_ne q)]

theorem p1NLoc_deriv_zero (q : S2) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun v : E2 => p1NLocEx ⟨q, v⟩) 0 =
      ContinuousLinearMap.id ℝ E2 := by
  have hG := hasFDerivAt_p1lG (norm_p1lCen q) q (p1lCen_ne q)
  have hl : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) (fun v : E2 => p1lG (p1lCen q) q (incD q v)) 0 :=
    hG.differentiableAt.mdifferentiableAt
  have hl' : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) (fun v : E2 => p1lG (p1lCen q) q (incD q v)) 0 =
      incD q := by
    rw [mfderiv_eq_fderiv, hG.fderiv]
  have h0 : p1lG (p1lCen q) q (incD q 0) = q := by
    rw [map_zero, p1lG_zero,
      p1lSinv_p1lS (norm_p1lCen q) (norm_eq_of_mem_sphere q) (p1lCen_ne q)]
  have hr : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E2) retr (p1lG (p1lCen q) q (incD q 0)) := by
    rw [h0]
    exact (contMDiffAt_retr q).mdifferentiableAt (by simp)
  change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (retr ∘ fun v : E2 => p1lG (p1lCen q) q (incD q v)) 0 = _
  rw [mfderiv_comp 0 hr hl, hl']
  refine ContinuousLinearMap.ext fun e => ?_
  change mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E2) retr (p1lG (p1lCen q) q (incD q 0)) (incD q e) = e
  rw [h0]
  exact retrD_incD q e

/-- The image of `ex_q`: `S² ∖ {-c(q)}`. -/
def p1NLocImg (q : S2) : Set S2 := {y | 1 + inner ℝ (p1lCen q) (y : E3) ≠ 0}

theorem p1NLocEx_mem_img (q : S2) (v : E2) : p1NLocEx ⟨q, v⟩ ∈ p1NLocImg q := by
  change 1 + inner ℝ (p1lCen q) ((p1NLocEx ⟨q, v⟩ : S2) : E3) ≠ 0
  rw [p1NLocEx_coe]
  exact p1lG_ne (norm_p1lCen q) (p1lCen_ne q) _

/-- The inverse of `ex_q`: `y ↦ (dσ_c(q) T ι)⁻¹ (σ_c(y) - σ_c(q))`, `c = c(q)`. -/
def p1NLocInv (q y : S2) : E2 :=
  retrD q (fderiv ℝ (p1lSinv (p1lCen q)) (p1lS (p1lCen q) q)
    (p1lS (p1lCen q) y - p1lS (p1lCen q) q))

theorem p1NLocInv_ex (q : S2) (v : E2) : p1NLocInv q (p1NLocEx ⟨q, v⟩) = v := by
  unfold p1NLocInv
  rw [p1NLocEx_coe]
  change retrD q (fderiv ℝ (p1lSinv (p1lCen q)) (p1lS (p1lCen q) q)
    (p1lS (p1lCen q) (p1lG (p1lCen q) q (incD q v)) - p1lS (p1lCen q) q)) = v
  rw [p1lS_p1lG (norm_p1lCen q) (p1lCen_ne q), add_sub_cancel_left,
    fderiv_p1lSinv_p1lT (norm_p1lCen q) q (p1lCen_ne q), retrD_incD]

theorem continuousOn_p1NLocInv (q : S2) : ContinuousOn (p1NLocInv q) (p1NLocImg q) := by
  have hS : ContinuousOn (fun y : S2 => p1lS (p1lCen q) y) (p1NLocImg q) := by
    intro y hy
    have h1 : ContinuousAt (fun z : E3 => p1lS (p1lCen q) z) (y : E3) :=
      (differentiableAt_p1lS hy).continuousAt
    exact (ContinuousAt.comp (g := fun z : E3 => p1lS (p1lCen q) z) h1
      continuous_subtype_val.continuousAt).continuousWithinAt
  exact (retrD q).continuous.comp_continuousOn
    ((fderiv ℝ (p1lSinv (p1lCen q)) (p1lS (p1lCen q) q)).continuous.comp_continuousOn
      (hS.sub continuousOn_const))

theorem p1NLoc_embedding (q : S2) :
    Topology.IsEmbedding (fun v : {v : TangentSpace 𝓘(ℝ, E2) q //
      (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E2) S2) ∈ (univ : Set (TangentBundle 𝓘(ℝ, E2) S2))} =>
        p1NLocEx ⟨q, v.1⟩) := by
  set T := {v : TangentSpace 𝓘(ℝ, E2) q //
    (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E2) S2) ∈ (univ : Set (TangentBundle 𝓘(ℝ, E2) S2))}
  have hg : Continuous fun v : T => p1NLocEx ⟨q, v.1⟩ := by
    have hi : Continuous fun v : E2 => (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E2) S2) :=
      FiberBundle.continuous_totalSpaceMk E2 (TangentSpace 𝓘(ℝ, E2)) q
    exact (contMDiff_p1NLocEx.continuous.comp hi).comp continuous_subtype_val
  let g' : T → p1NLocImg q := fun v => ⟨p1NLocEx ⟨q, v.1⟩, p1NLocEx_mem_img q v.1⟩
  let h' : p1NLocImg q → T := fun y => ⟨p1NLocInv q y, trivial⟩
  have hli : LeftInverse h' g' := fun v => Subtype.ext (p1NLocInv_ex q v.1)
  have hh' : Continuous h' :=
    ((continuousOn_p1NLocInv q).domRestrict).subtype_mk _
  have hg' : Continuous g' := hg.subtype_mk _
  exact Topology.IsEmbedding.subtypeVal.comp (hli.isEmbedding hh' hg')

/-- **The local addition of `S²` of the charts `σ_{c(x)}`**, on all of `TS²`. -/
def p1NLoc : LocalAddition E2 S2 where
  O := univ
  isOpen := isOpen_univ
  zero_mem _ := trivial
  convex _ := fun _ _ _ _ _ _ _ _ _ => trivial
  ex := p1NLocEx
  smooth := contMDiff_p1NLocEx.contMDiffOn
  ex_zero := p1NLocEx_zero
  deriv_zero := p1NLoc_deriv_zero
  embedding := p1NLoc_embedding

@[simp] theorem p1NLoc_O : p1NLoc.O = univ := rfl

theorem p1NLoc_ex_coe (q : S2) (v : E2) :
    ((p1NLoc.ex ⟨q, v⟩ : S2) : E3) = p1lG (p1lCen q) q (incD q v) :=
  p1NLocEx_coe ⟨q, v⟩

/-! ## 3. The addition of the chart at `e₂` -/

/-- The tangent map of the chart at `z` is the coordinate change of the tangent bundle. -/
lemma mfderiv_extChartAt_eq_tcc (z : S2) {x : S2} (hx : x ∈ (extChartAt 𝓘(ℝ, E2) z).source) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) z) x = tangentCoordChange 𝓘(ℝ, E2) x z x := by
  have hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) z) x :=
    (contMDiffAt_extChartAt' (n := ∞) (by rwa [extChartAt_source] at hx)).mdifferentiableAt
      (by simp)
  rw [hd.mfderiv, tangentCoordChange_def]
  rfl

/-- `dσ_z(x) T ι(v) = Γ_{x → z} v`, read through the inclusion `ℝ² → z^⊥`. -/
theorem p1lT_eq_chartV (z : S2) {x : S2} (hx : x ∈ (extChartAt 𝓘(ℝ, E2) z).source) (v : E2) :
    p1lT z x (incD x v) = chartV z (tangentCoordChange 𝓘(ℝ, E2) x z x v) := by
  have hx' : x ∈ (chartAt E2 z).source := by rwa [extChartAt_source] at hx
  have hne : 1 + inner ℝ (z : E3) (x : E3) ≠ 0 := by
    have h := p1lSinv_chartV z (extChartAt 𝓘(ℝ, E2) z x)
    rw [(extChartAt 𝓘(ℝ, E2) z).left_inv hx] at h
    rw [h]
    exact p1lSinv_ne (norm_eq_of_mem_sphere z) (inner_chartV_centre z _)
  have hι : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) x :=
    (contMDiff_coe_sphere (m := ∞) (n := 2) x).mdifferentiableAt (by simp)
  have hφ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) z) x :=
    (contMDiffAt_extChartAt' (n := ∞) hx').mdifferentiableAt (by simp)
  have heq : (p1lS z ∘ (Subtype.val : S2 → E3)) =ᶠ[𝓝 x]
      ((chartV z : E2 → E3) ∘ extChartAt 𝓘(ℝ, E2) z) := by
    filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) z).mem_nhds hx] with y hy
    exact (chartV_extChartAt z hy).symm
  have h1 := mfderiv_comp x (differentiableAt_p1lS hne).mdifferentiableAt hι
  have h2 := mfderiv_comp x
    ((chartV z).differentiableAt (x := extChartAt 𝓘(ℝ, E2) z x)).mdifferentiableAt hφ
  rw [heq.mfderiv_eq, h2, mfderiv_eq_fderiv, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv,
    mfderiv_extChartAt_eq_tcc z hx] at h1
  have h3 := congrArg (fun T : E2 →L[ℝ] E3 => T v) h1
  exact h3.symm

/-- **Where `c(x) = e₂`, `ex` is the addition of the chart `φ` at `e₂`**:
`ex(x, v) = φ⁻¹(φ(x) + Γ_{x → e₂} v)` for all `v`. -/
theorem p1NLoc_chart {x : S2} (hx : x ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source)
    (hc : p1lCen x = ((pt 2 : S2) : E3)) (v : E2) :
    p1NLoc.ex ⟨x, v⟩ = (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).symm
      (extChartAt 𝓘(ℝ, E2) (pt 2 : S2) x + tangentCoordChange 𝓘(ℝ, E2) x (pt 2 : S2) x v) := by
  apply Subtype.ext
  rw [p1NLoc_ex_coe, hc, p1lSinv_chartV, map_add, chartV_extChartAt _ hx,
    ← p1lT_eq_chartV _ hx]
  rfl

/-- On the disc `|φ| < 1` the centre is `e₂`. -/
theorem p1lCen_of_chart_lt {x : S2} (hx : x ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source)
    (h : ‖extChartAt 𝓘(ℝ, E2) (pt 2 : S2) x‖ < 1) : p1lCen x = ((pt 2 : S2) : E3) := by
  apply p1lCen_eq_pt
  have h1 := p1lSinv_chartV (pt 2 : S2) (extChartAt 𝓘(ℝ, E2) (pt 2 : S2) x)
  rw [(extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).left_inv hx] at h1
  set w := chartV (pt 2 : S2) (extChartAt 𝓘(ℝ, E2) (pt 2 : S2) x) with hw
  have hn : ‖w‖ ^ 2 = ‖extChartAt 𝓘(ℝ, E2) (pt 2 : S2) x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hw, inner_chartV]
  have h2 : inner ℝ (x : E3) ((pt 2 : S2) : E3) = (4 - ‖w‖ ^ 2) / (‖w‖ ^ 2 + 4) := by
    rw [real_inner_comm, h1]
    exact inner_p1lSinv (norm_eq_of_mem_sphere _) (inner_chartV_centre _ _)
  rw [h2, hn, le_div_iff₀ (by positivity)]
  nlinarith [norm_nonneg (extChartAt 𝓘(ℝ, E2) (pt 2 : S2) x)]

/-- **`p1NLoc` is the addition of the chart at `e₂` on the disc `|φ| < 1`.** -/
theorem p1NLoc_affine : P1NAffine p1NLoc 1 := by
  refine ⟨one_pos, fun x v hx hφ _ => ⟨trivial, ?_, ?_⟩⟩
  · rw [p1NLoc_chart hx (p1lCen_of_chart_lt hx hφ)]
    exact (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).map_target (by rw [S2_target]; trivial)
  · rw [p1NLoc_chart hx (p1lCen_of_chart_lt hx hφ)]
    exact (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).right_inv (by rw [S2_target]; trivial)

end GWMemoir
