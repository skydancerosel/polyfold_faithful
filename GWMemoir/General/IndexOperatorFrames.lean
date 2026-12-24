import GWMemoir.General.IndexComplexLinear
import GWMemoir.General.OrientationComplexChange

/-!
# Local holomorphic frames of an operator of Cauchy–Riemann type

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (Theorem 1.11).
`D` is an operator of Cauchy–Riemann type along `(u, J)` which commutes with `J`, and `W` a complex
vector space with `dim_ℝ W = dim Q`.

* `DiffSec.of_read`: differentiability of a section is seen in one pair of charts.
* `IsComplexCR D`: `D(J η) = J (D η)`; `isComplexCR_complexLinearPart`.
* **`exists_operator_frame`**: near every point, nodal points included, there is a smooth frame
  `P : W → u^*TQ`, complex linear and invertible, with `D (P f) = P (∂̄f)` off the nodal points.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module Polyfold

noncomputable section

namespace GWMemoir.General

open HolAtlas P1soHolChart
open CROperator (DiffSec mulJ secRead_mulJ)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {JJ : ComplexAlong (E := E) u}

/-- **Differentiability of a section is seen in one pair of charts.** -/
theorem CROperator.DiffSec.of_read (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {η : Section E X} {y : X.S}
    {κ : OpenPartialHomeomorph X.S ℂ} (hκ : P1soHolChart X κ) (hy : y ∈ κ.source)
    {ψ : OpenPartialHomeomorph Q E} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (huy : u y ∈ ψ.source)
    (h : DifferentiableAt ℝ (fun z => secRead u ψ η (κ.symm z)) (κ y)) : DiffSec u η y := by
  intro κ' hκ' hy' ψ' hψ' huy'
  -- the coordinate of `S`
  have h1 : DifferentiableAt ℝ (fun z => secRead u ψ η (κ'.symm z)) (κ' y) := by
    have h2 := ((analyticAt_trans hκ hκ' hy hy').differentiableAt).restrictScalars ℝ
    have h3 : DifferentiableAt ℝ (fun z => secRead u ψ η (κ.symm z)) (κ (κ'.symm (κ' y))) := by
      rwa [κ'.left_inv hy']
    refine (DifferentiableAt.comp (κ' y) h3 h2).congr_of_eventuallyEq ?_
    filter_upwards [(tendsto_symm hy').eventually (κ.open_source.mem_nhds hy)] with z hz
    rw [Function.comp_apply, κ.left_inv hz]
  have h4 := (smoothNear_chg hu hψ hψ' huy huy').differentiableAt hκ' hy'
  refine (h4.clm_apply h1).congr_of_eventuallyEq ?_
  filter_upwards [(tendsto_symm hy').eventually (eventually_source hu.continuous huy),
    (tendsto_symm hy').eventually (eventually_source hu.continuous huy')] with z hz hz'
  exact secRead_change hψ hψ' hz hz' η

/-- **`D` commutes with `J`.** -/
def IsComplexCR (D : CROperator JJ) : Prop :=
  ∀ η, ∀ y ∉ nodalPts X, DiffSec u η y → ∀ v, D.toFun (mulJ JJ η) y v = JJ.J y (D.toFun η y v)

theorem isComplexCR_complexLinearPart (D : CROperator JJ) (hu : Continuous u) :
    IsComplexCR (D.complexLinearPart hu) := fun _ _ hy hη v => D.complexLinearPart_J hu hy hη v

/-! ## 1. Linear algebra and calculus -/

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

/-- Multiplication by `i`. -/
def mulIR (W : Type) [NormedAddCommGroup W] [NormedSpace ℂ W] : W →L[ℝ] W :=
  (Complex.I • ContinuousLinearMap.id ℂ W).restrictScalars ℝ

@[simp] lemma mulIR_apply (w : W) : mulIR W w = Complex.I • w := rfl

/-- A complex linear isomorphism `W → (E, K)`. -/
lemma exists_complex_frame {K : E →L[ℝ] E} (hK : ∀ v, K (K v) = -v)
    (hd : finrank ℝ E = 2 * finrank ℂ W) :
    ∃ A : W ≃L[ℝ] E, ∀ w, A (Complex.I • w) = K (A w) := by
  have : FiniteDimensional ℝ W := FiniteDimensional.complexToReal W
  have h1 : finrank ℝ W = finrank ℝ E := by rw [finrank_real_of_complex, hd]
  obtain ⟨g, hg⟩ := exists_complexEquiv (V := W) (V' := E) (J := (mulIR W : W →ₗ[ℝ] W))
    (J' := (K : E →ₗ[ℝ] E))
    (LinearMap.ext fun w => by
      change Complex.I • Complex.I • w = -w
      rw [smul_smul, Complex.I_mul_I, neg_one_smul])
    (LinearMap.ext fun v => hK v) h1
  exact ⟨g.toContinuousLinearEquiv, hg⟩

/-- The complex linear part `½ (C - i C i)` of a real linear map. -/
def cxPartFun (C : W →L[ℝ] W) : W →L[ℂ] W :=
  haveI := FiniteDimensional.complexToReal W
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (1 / 2 : ℝ) • (C w - Complex.I • C (Complex.I • w))
      map_add' := fun w w' => by simp only [smul_add, map_add]; module
      map_smul' := fun c w => by
        have h1 : ∀ w, C (c • w) = c.re • C w + c.im • C (Complex.I • w) := fun w => by
          rw [← map_smul, ← map_smul, ← map_add]
          congr 1
          conv_lhs => rw [← Complex.re_add_im c, add_smul, mul_smul]
          rfl
        have h2 : Complex.I • c • w = c • Complex.I • w := smul_comm _ _ _
        have h3 : C (Complex.I • Complex.I • w) = -C w := by
          rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
        have h4 : ∀ v : W, c • v = c.re • v + c.im • Complex.I • v := fun v => by
          conv_lhs => rw [← Complex.re_add_im c, add_smul, mul_smul]
          rfl
        have h5 : ∀ v : W, Complex.I • Complex.I • v = -v := fun v => by
          rw [smul_smul, Complex.I_mul_I, neg_one_smul]
        rw [h2, h1, h1, h3, RingHom.id_apply, h4]
        simp only [smul_sub, smul_add, smul_neg, smul_comm Complex.I (_ : ℝ), h5]
        module }

lemma cxPartFun_apply (C : W →L[ℝ] W) (w : W) :
    cxPartFun C w = (1 / 2 : ℝ) • (C w - Complex.I • C (Complex.I • w)) := rfl

lemma cxPartFun_of_comm {C : W →L[ℝ] W} (h : ∀ w, C (Complex.I • w) = Complex.I • C w) (w : W) :
    cxPartFun C w = C w := by
  rw [cxPartFun_apply, h, smul_smul, Complex.I_mul_I, neg_one_smul]; module

/-- The complex linear part, as a continuous linear map. -/
def cxPart (W : Type) [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] :
    (W →L[ℝ] W) →L[ℝ] (W →L[ℂ] W) :=
  haveI := FiniteDimensional.complexToReal W
  LinearMap.toContinuousLinearMap
    { toFun := cxPartFun
      map_add' := fun C C' => by
        ext w
        simp only [cxPartFun_apply, add_apply, smul_add]; module
      map_smul' := fun c C => by
        ext w
        simp only [cxPartFun_apply, smul_apply, RingHom.id_apply, smul_comm Complex.I c]; module }

lemma cxPart_apply (C : W →L[ℝ] W) : cxPart W C = cxPartFun C := rfl

/-- The product rule for `∂̄` with a family of complex linear maps. -/
lemma dbarW_mul_apply {h : ℂ → W →L[ℂ] W} {f : ℂ → W} {z : ℂ} (hh : DifferentiableAt ℝ h z)
    (hf : DifferentiableAt ℝ f z) :
    dbarW (fun w => h w (f w)) z = h z (dbarW f z) + dbarW h z (f z) := by
  let Λ : (W →L[ℂ] W) →L[ℝ] (W →L[ℝ] W) := ContinuousLinearMap.restrictScalarsL ℂ W W ℝ ℝ
  have h1 := (Λ.hasFDerivAt.comp z hh.hasFDerivAt).clm_apply hf.hasFDerivAt
  have h2 : HasFDerivAt (fun w => h w (f w)) _ z := h1
  have h5 : ∀ v : W, h z ((1 / 2 : ℝ) • v) = (1 / 2 : ℝ) • h z v := fun v =>
    ((h z).restrictScalars ℝ).map_smul _ v
  rw [dbarW_eq, dbarW_eq, dbarW_eq, h2.fderiv]
  have h3 : ∀ v, ((Λ ((h ∘ id) z)).comp (fderiv ℝ f z) +
      (Λ.comp (fderiv ℝ h z)).flip (f z)) v =
      h z (fderiv ℝ f z v) + fderiv ℝ h z v (f z) := fun v => rfl
  change (1 / 2 : ℝ) • ((h z (fderiv ℝ f z 1) + fderiv ℝ h z 1 (f z)) +
    Complex.I • (h z (fderiv ℝ f z Complex.I) + fderiv ℝ h z Complex.I (f z))) = _
  rw [h5, map_add, map_smul]
  change _ = _ + (1 / 2 : ℝ) • (fderiv ℝ h z 1 (f z) + Complex.I • fderiv ℝ h z Complex.I (f z))
  rw [smul_add Complex.I]
  module

section Calculus

variable {F F' F'' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [NormedAddCommGroup F''] [NormedSpace ℝ F''] {y : X.S}

/-- The derivatives of a smooth function in a chart are smooth functions. -/
lemma smoothNear_fderiv {κ : OpenPartialHomeomorph X.S ℂ} (hκ : P1soHolChart X κ) {f : X.S → F}
    (hy : y ∈ κ.source) (h : SmoothNear f y) (v : ℂ) :
    SmoothNear (fun z => fderiv ℝ (fun w => f (κ.symm w)) (κ z) v) y := by
  refine (smoothNear_iff_read hκ hy).2 ?_
  filter_upwards [(smoothNear_iff_read hκ hy).1 h, eventually_eventually_nhds.2
    (κ.open_target.mem_nhds (κ.map_source hy))] with w h2 h3
  have h4 : ContDiffAt ℝ ∞ (fun x => fderiv ℝ (fun z => f (κ.symm z)) x v) w :=
    (h2.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  refine h4.congr_of_eventuallyEq ?_
  filter_upwards [h3] with x hx
  rw [κ.right_inv hx]

lemma SmoothNear.clm_applyR {M : X.S → F →L[ℝ] F'} {f : X.S → F} (hM : SmoothNear M y)
    (h : SmoothNear f y) : SmoothNear (fun z => M z (f z)) y := by
  filter_upwards [hM, h] with z h1 h2 using ContMDiffAt.clm_apply h1 h2

lemma SmoothNear.clmR (T : F →L[ℝ] F') {f : X.S → F} (h : SmoothNear f y) :
    SmoothNear (fun z => T (f z)) y := h.comp_contDiff T.contDiff

/-- The inverse of a smooth family of isomorphisms. -/
lemma SmoothNear.clm_inverse [CompleteSpace F] {M : X.S → F →L[ℝ] F'} (hM : SmoothNear M y)
    {e : F ≃L[ℝ] F'} (he : M y = e) : SmoothNear (fun z => ContinuousLinearMap.inverse (M z)) y ∧
      ∀ᶠ z in 𝓝 y, ∃ e : F ≃L[ℝ] F', M z = e := by
  have h1 : ∀ᶠ z in 𝓝 y, ∃ e : F ≃L[ℝ] F', M z = e := by
    have h2 : range ((↑) : (F ≃L[ℝ] F') → F →L[ℝ] F') ∈ 𝓝 (M y) := by
      rw [he]; exact ContinuousLinearEquiv.nhds e
    filter_upwards [hM.continuousAt_near.preimage_mem_nhds h2] with z ⟨e', he'⟩
    exact ⟨e', he'.symm⟩
  refine ⟨?_, h1⟩
  filter_upwards [hM, h1] with z h3 ⟨e', he'⟩
  have h4 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (M z) := by
    rw [he']; exact contDiffAt_map_inverse e'
  exact h4.contMDiffAt.comp z h3

end Calculus

/-! ## 2. The frame -/

variable (D : CROperator JJ)

variable (W) in
/-- **Local holomorphic frames.**  Near `y` there is a smooth family of complex linear isomorphisms
`P z : W → T_{u(z)}Q`, read in the chart of `Q` at `u(y)`, with `D (P f) = P (∂̄f)`. -/
theorem exists_operator_frame (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hD : IsComplexCR D)
    (hd : finrank ℝ E = 2 * finrank ℂ W) (y : X.S) :
    ∃ P : X.S → W →L[ℝ] E, SmoothNear P y ∧ (∀ᶠ z in 𝓝 y, ∃ e : W ≃L[ℝ] E, P z = e) ∧
      (∀ᶠ z in 𝓝 y, ∀ w, P z (Complex.I • w) = JJ.mat (chartAt E (u y)) z (P z w)) ∧
      ∀ᶠ z in 𝓝 y, z ∉ nodalPts X → ∀ (f : X.S → W) (η : Section E X),
        DifferentiableAt ℝ (fun w => f ((ctr y).symm w)) (ctr y z) →
        (∀ᶠ x in 𝓝 z, secRead u (chartAt E (u y)) η x = P x (f x)) →
          formRead u (ctr y) (chartAt E (u y)) (D.toFun η) z = P z (surfaceDbar (ctr y) f z) := by
  have hψ : chartAt E (u y) ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q := chartAt_mem (u y)
  set ψ := chartAt E (u y)
  have hO : IsOpen (u ⁻¹' ψ.source) := ψ.open_source.preimage hu.continuous
  set κ₀ := (ctr y).restrOpen _ hO with hκ₀
  have hκ' : P1soHolChart X κ₀ := SmallDiskStructure.P1soHolChart_restrOpen (ctr_hol y) hO
  have hyO : u y ∈ ψ.source := mem_chart_source E (u y)
  have hs : ∀ z ∈ κ₀.source, z ∈ (ctr y).source ∧ u z ∈ ψ.source := fun z hz => by
    rwa [hκ₀, OpenPartialHomeomorph.restrOpen_source] at hz
  obtain ⟨B, hB, hDB⟩ := D.formula κ₀ hκ' ψ hψ fun z hz => (hs z hz).2
  have hB' := hB y (by rw [hκ₀, OpenPartialHomeomorph.restrOpen_source]; exact ⟨mem_ctr y, hyO⟩)
  -- the formula in the chart `ctr y`
  have hform : ∀ z ∈ (ctr y).source, u z ∈ ψ.source → z ∉ nodalPts X → ∀ η : Section E X,
      DifferentiableAt ℝ (fun w => secRead u ψ η ((ctr y).symm w)) (ctr y z) →
      formRead u (ctr y) ψ (D.toFun η) z =
        (1 / 2 : ℝ) • (fderiv ℝ (fun w => secRead u ψ η ((ctr y).symm w)) (ctr y z) 1 +
          JJ.mat ψ z (fderiv ℝ (fun w => secRead u ψ η ((ctr y).symm w)) (ctr y z) Complex.I)) +
          B z (secRead u ψ η z) := fun z hz hz' hzn η hη =>
    hDB η z (by rw [hκ₀, OpenPartialHomeomorph.restrOpen_source]; exact ⟨hz, hz'⟩) hzn hη
  clear hDB hB hs hκ' hκ₀
  clear κ₀
  have hκ := ctr_hol y
  have hyκ := mem_ctr y
  set κ := ctr y
  set K : X.S → E →L[ℝ] E := JJ.mat ψ with hK
  have hKs : SmoothNear K y := JJ.smoothNear_mat hu.continuous hψ hyO
  have hKsq : ∀ᶠ z in 𝓝 y, u z ∈ ψ.source := eventually_source hu.continuous hyO
  -- a frame of `J`
  obtain ⟨A, hA⟩ := exists_complex_frame (W := W) (K := K y) (JJ.mat_sq hψ hyO) hd
  let T : (E →L[ℝ] E) →L[ℝ] (W →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ W E E).flip ((A : W →L[ℝ] E).comp (mulIR W))
  let H : X.S → W →L[ℝ] E := fun z => (1 / 2 : ℝ) • ((A : W →L[ℝ] E) - T (K z))
  have hHa : ∀ z w, H z w = (1 / 2 : ℝ) • (A w - K z (A (Complex.I • w))) := fun z w => rfl
  have hHs : SmoothNear H y :=
    ((SmoothNear.const (A : W →L[ℝ] E)).sub (hKs.clmR T)).clmR
      ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (W →L[ℝ] E))
  have hII : ∀ w : W, Complex.I • Complex.I • w = -w := fun w => by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have hHy : H y = A := by
    ext w
    rw [hHa, hA, JJ.mat_sq hψ hyO]
    change _ = A w
    module
  have hHI : ∀ᶠ z in 𝓝 y, ∀ w, H z (Complex.I • w) = K z (H z w) := by
    filter_upwards [hKsq] with z hz w
    rw [hHa, hHa, hII, map_neg, map_neg, (K z).map_smul, map_sub, JJ.mat_sq hψ hz]
    module
  obtain ⟨hHi, hHe⟩ := hHs.clm_inverse hHy
  -- the terms of order zero
  let dH : ℂ → X.S → W →L[ℝ] E := fun v z => fderiv ℝ (fun w => H (κ.symm w)) (κ z) v
  let N : X.S → W →L[ℝ] E := fun z =>
    (1 / 2 : ℝ) • (dH 1 z + (K z).comp (dH Complex.I z)) + (B z).comp (H z)
  have hNs : SmoothNear N y :=
    (((smoothNear_fderiv hκ hyκ hHs 1).add (hKs.clm_comp (smoothNear_fderiv hκ hyκ hHs _))).clmR
      ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (W →L[ℝ] E))).add (hB'.clm_comp hHs)
  let C : X.S → W →L[ℝ] W := fun z => (ContinuousLinearMap.inverse (H z)).comp (N z)
  have hCs : SmoothNear C y := hHi.clm_comp hNs
  -- the operator in the frame `H`
  have key : ∀ᶠ z in 𝓝 y, z ∉ nodalPts X → ∀ (F : X.S → W) (η : Section E X),
      DifferentiableAt ℝ (fun w => F (κ.symm w)) (κ z) →
      (∀ᶠ x in 𝓝 z, secRead u ψ η x = H x (F x)) →
        DifferentiableAt ℝ (fun w => secRead u ψ η (κ.symm w)) (κ z) ∧
        formRead u κ ψ (D.toFun η) z = H z (dbarW (fun w => F (κ.symm w)) (κ z)) + N z (F z) := by
    filter_upwards [κ.open_source.mem_nhds hyκ, hKsq, hHs.eventually_near, hHI]
      with z hz hz' hHz hHIz hzn F η hF hη
    have h1 := (hHz.differentiableAt hκ hz).hasFDerivAt.clm_apply hF.hasFDerivAt
    have h2 : (fun w => secRead u ψ η (κ.symm w)) =ᶠ[𝓝 (κ z)]
        fun w => H (κ.symm w) (F (κ.symm w)) := (tendsto_symm hz).eventually hη
    have h3 : DifferentiableAt ℝ (fun w => secRead u ψ η (κ.symm w)) (κ z) :=
      h1.differentiableAt.congr_of_eventuallyEq h2
    have h4 : ∀ v, fderiv ℝ (fun w => secRead u ψ η (κ.symm w)) (κ z) v =
        H z (fderiv ℝ (fun w => F (κ.symm w)) (κ z) v) + dH v z (F z) := fun v => by
      rw [h2.fderiv_eq, h1.fderiv]
      simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        κ.left_inv hz, dH]
    refine ⟨h3, ?_⟩
    rw [hform z hz hz' hzn η h3, h4, h4, hη.self_of_nhds, dbarW_eq, _root_.map_smul,
      _root_.map_add (H z), hHIz, _root_.map_add (K z)]
    change _ = _ + ((1 / 2 : ℝ) • (dH 1 z (F z) + K z (dH Complex.I z (F z))) + B z (H z (F z)))
    module
  -- the terms of order zero are complex linear
  have hNI : ∀ᶠ z in 𝓝 y, z ∉ nodalPts X → ∀ w, N z (Complex.I • w) = K z (N z w) := by
    filter_upwards [κ.open_source.mem_nhds hyκ, hKsq.eventually_nhds, hHI.eventually_nhds, key]
      with z hz hz' hHIz hkey hzn w
    let η : Section E X := fun x => rdInv ψ (u x) (H x w)
    have h1 : ∀ᶠ x in 𝓝 z, secRead u ψ η x = H x ((fun _ => w) x) := by
      filter_upwards [hz'] with x hx using rd_rdInv hψ hx _
    have h2 : ∀ᶠ x in 𝓝 z, secRead u ψ (mulJ JJ η) x = H x ((fun _ => Complex.I • w) x) := by
      filter_upwards [hz', h1, hHIz] with x hx h3 h4
      rw [secRead_mulJ hψ hx, h3]
      exact (h4 w).symm
    obtain ⟨h5, h6⟩ := hkey hzn (fun _ => w) η (differentiableAt_const _) h1
    obtain ⟨-, h7⟩ := hkey hzn (fun _ => Complex.I • w) (mulJ JJ η) (differentiableAt_const _) h2
    have h0 : ∀ c : W, dbarW (fun _ : ℂ => c) (κ z) = 0 := fun c => by
      rw [dbarW_eq, fderiv_fun_const]; simp
    rw [h0, map_zero, zero_add] at h6 h7
    rw [← h6, ← h7, formRead, formRead,
      hD η z hzn (DiffSec.of_read hu hκ hz hψ hz'.self_of_nhds h5), ← JJ.mat_rd hψ hz'.self_of_nhds]
  -- a holomorphic frame of `∂̄ + C`
  have hC'r := (smoothNear_iff_read hκ hyκ).1 (hCs.clmR (cxPart W))
  obtain ⟨G, hG, hG'⟩ := exists_frame_near hC'r
  let R : (W →L[ℂ] W) →L[ℝ] (W →L[ℝ] W) := ContinuousLinearMap.restrictScalarsL ℂ W W ℝ ℝ
  have hGs : SmoothNear (fun z => R (G (κ z))) y := by
    have h1 : SmoothNear (fun z => G (κ z)) y :=
      (holAtW_chart hκ hyκ).smoothNear.comp_contDiff hG
    exact h1.clmR R
  refine ⟨fun z => (H z).comp (R (G (κ z))), hHs.clm_comp hGs, ?_, ?_, ?_⟩
  · filter_upwards [hHe, (κ.continuousAt hyκ).eventually hG'] with z ⟨e, he⟩ hU
    obtain ⟨U, hU⟩ := hU.1
    refine ⟨((ContinuousLinearEquiv.unitsEquiv ℂ W U).restrictScalars ℝ).trans e, ?_⟩
    ext w
    change H z (G (κ z) w) = e (U.1 w)
    rw [he, hU]; rfl
  · filter_upwards [hHI] with z hz w
    change H z (G (κ z) (Complex.I • w)) = K z (H z (G (κ z) w))
    rw [_root_.map_smul, hz]
  · filter_upwards [key, hNI, hHe, hHI, (κ.continuousAt hyκ).eventually hG',
      κ.open_source.mem_nhds hyκ] with z h1 h2 ⟨e, he⟩ hHIz h3 hz hzn f η hf hη
    have hGd : DifferentiableAt ℝ G (κ z) := hG.differentiable (by simp) _
    have hF : DifferentiableAt ℝ (fun w => G (κ (κ.symm w)) (f (κ.symm w))) (κ z) ∧
        dbarW (fun w => G (κ (κ.symm w)) (f (κ.symm w))) (κ z) =
          G (κ z) (surfaceDbar κ f z) + dbarW G (κ z) (f z) := by
      have e1 : (fun w => G (κ (κ.symm w)) (f (κ.symm w))) =ᶠ[𝓝 (κ z)]
          fun w => G w (f (κ.symm w)) := by
        filter_upwards [κ.open_target.mem_nhds (κ.map_source hz)] with w hw
        rw [κ.right_inv hw]
      have e2 : DifferentiableAt ℝ (fun w => G w (f (κ.symm w))) (κ z) :=
        ((R.differentiableAt.comp (κ z) hGd).clm_apply hf)
      refine ⟨e2.congr_of_eventuallyEq e1, ?_⟩
      rw [dbarW_congr e1, dbarW_mul_apply hGd hf, κ.left_inv hz]; rfl
    obtain ⟨-, h4⟩ := h1 hzn (fun x => G (κ x) (f x)) η hF.1 hη
    have h5 : ∀ w, H z (C z w) = N z w := fun w => by
      change H z (ContinuousLinearMap.inverse (H z) (N z w)) = _
      rw [he, ContinuousLinearMap.inverse_equiv]
      exact e.apply_symm_apply _
    have h6 : ∀ w, C z (Complex.I • w) = Complex.I • C z w := fun w => by
      have : Injective (H z) := by rw [he]; exact e.injective
      apply this
      rw [h5, h2 hzn, hHIz, h5]
    have h7 : dbarW G (κ z) (f z) = -(C z (G (κ z) (f z))) := by
      have h8 := congrArg (fun L : W →L[ℂ] W => L (f z)) h3.2
      have h9 : cxPart W (C (κ.symm (κ z))) (G (κ z) (f z)) = C z (G (κ z) (f z)) := by
        rw [κ.left_inv hz, cxPart_apply]; exact cxPartFun_of_comm h6 _
      refine eq_neg_of_add_eq_zero_left ?_
      rw [← h9]; exact h8
    rw [h4, hF.2, h7, _root_.map_add, map_neg, h5]
    change _ = H z (G (κ z) _)
    abel

end GWMemoir.General
