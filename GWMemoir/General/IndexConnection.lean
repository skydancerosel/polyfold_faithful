import GWMemoir.General.IndexIntegral
import GWMemoir.General.ChernClass
import GWMemoir.General.IndexOperatorFrames
import GWMemoir.General.IndexGermOrder

/-!
# Connection forms of frames on a surface

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (Theorem 1.11): the
number `c₁(A)` in the index formula.  Let `V` be a real vector space with a complex structure `I`, and
`a z : W → V`, `b z : V → W` smooth families over a surface with `b a = 1`, complex linear: a frame of
the bundle `im (a b)` in the trivial bundle with fibre `V`.

* `primAt_bilinear`: `d (τ(f, dg)) = τ(df ∧ dg)` for a bilinear function `τ`.
* `connForm a b`: the `1`-form `(1/4π) tr_ℝ(i b da)`; `connCurv a b`: its differential;
  **`primAt_connForm`**.
* **`connCurv_eq`**: it is the Chern form `(1/4π) tr_ℝ(I P [dP, dP])` of the projection `P = a b`.
* **`connForm_change`**: for `a Q`, `Q⁻¹ b`, `Q` holomorphic, the connection form changes by the form
  `(1/4π) tr_ℝ(i Q⁻¹ dQ)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module Polyfold

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m}

section Bilinear

variable {F G H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The differential of a linear function of a function. -/
lemma areaMD_clm {f : X.S → F} {z : X.S} (h : SmoothNear f z) (T : F →L[ℝ] G) :
    X.areaMD (fun x => T (f x)) z = T.comp (X.areaMD f z) := by
  have h1 := ((h.self_of_nhds).mdifferentiableAt (by simp)).hasMFDerivAt
  exact ((T.hasMFDerivAt (x := f z)).comp z h1).mfderiv

lemma SmoothNear.prodMk {f : X.S → F} {g : X.S → G} {z : X.S} (hf : SmoothNear f z)
    (hg : SmoothNear g z) : SmoothNear (fun x => (f x, g x)) z :=
  (hf.and hg).mono fun _ h => h.1.prodMk_space h.2

/-- The differential of a bilinear function of two functions. -/
lemma areaMD_bilin {f : X.S → F} {g : X.S → G} {z : X.S} (hf : SmoothNear f z) (hg : SmoothNear g z)
    (B : F →L[ℝ] G →L[ℝ] H) (v : E2) : X.areaMD (fun x => B (f x) (g x)) z v =
      B (X.areaMD f z v) (g z) + B (f z) (X.areaMD g z v) := by
  have h1 := hf.differentiableAt (ctr_hol z) (mem_ctr z)
  have h2 := hg.differentiableAt (ctr_hol z) (mem_ctr z)
  have h3 : SmoothNear (fun x => B (f x) (g x)) z := (hf.prodMk hg).comp_contDiff
    B.isBoundedBilinearMap.contDiff
  rw [areaMD_comp_chart (ctr_hol z) (mem_ctr z) h1, areaMD_comp_chart (ctr_hol z) (mem_ctr z) h2,
    areaMD_comp_chart (ctr_hol z) (mem_ctr z) (h3.differentiableAt (ctr_hol z) (mem_ctr z))]
  have h4 := (B.hasFDerivAt_of_bilinear h1.hasFDerivAt h2.hasFDerivAt).fderiv
  have h5 : fderiv ℝ (fun w => B (f ((ctr z).symm w)) (g ((ctr z).symm w))) (ctr z z) = _ := h4
  rw [h5, (ctr z).left_inv (mem_ctr z)]
  simp only [ContinuousLinearMap.comp_apply]
  exact add_comm _ _

/-- The `2`-form `τ(df ∧ dg)`. -/
def bilinCurv (τ : F →L[ℝ] G →L[ℝ] ℝ) (f : X.S → F) (g : X.S → G) (z : X.S) :
    E2 →L[ℝ] E2 →L[ℝ] ℝ :=
  τ.bilinearComp (X.areaMD f z) (X.areaMD g z) - (τ.bilinearComp (X.areaMD f z) (X.areaMD g z)).flip

lemma bilinCurv_apply (τ : F →L[ℝ] G →L[ℝ] ℝ) (f : X.S → F) (g : X.S → G) (z : X.S) (v w : E2) :
    bilinCurv τ f g z v w = τ (X.areaMD f z v) (X.areaMD g z w) -
      τ (X.areaMD f z w) (X.areaMD g z v) := rfl

/-- **`d (τ(f, dg)) = τ(df ∧ dg)`.** -/
theorem primAt_bilinear [FiniteDimensional ℝ G] (τ : F →L[ℝ] G →L[ℝ] ℝ) {f : X.S → F} {g : X.S → G}
    {y : X.S} (hf : SmoothNear f y) (hg : SmoothNear g y) :
    PrimAt (fun z => (τ (f z)).comp (X.areaMD g z)) (bilinCurv τ f g) y := by
  let e := finBasis ℝ G
  let c : Fin (finrank ℝ G) → G →L[ℝ] ℝ := fun k => LinearMap.toContinuousLinearMap (e.coord k)
  have hc : ∀ x : G, ∑ k, c k x • e k = x := fun x => e.sum_repr x
  have h1 : ∀ k, SmoothNear (fun z => τ.flip (e k) (f z)) y := fun k =>
    hf.comp_contDiff (τ.flip (e k)).contDiff
  have h2 : ∀ k, SmoothNear (fun z => c k (g z)) y := fun k => hg.comp_contDiff (c k).contDiff
  have h3 := PrimAt.sum Finset.univ fun k _ =>
    (primAt_differential (h2 k).self_of_nhds).smul_fun (h1 k).self_of_nhds
  refine h3.congr ?_ ?_
  · filter_upwards [hg.eventually_near] with z hz
    ext v
    rw [ContinuousLinearMap.comp_apply]
    conv_lhs => rw [← hc (X.areaMD g z v)]
    rw [map_sum, sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, _root_.smul_apply, differential, areaMD_clm hz (c k), smul_eq_mul, smul_eq_mul,
      mul_comm]
    rfl
  · ext v w
    rw [bilinCurv_apply, sum_apply, sum_apply]
    conv_lhs => rw [← hc (X.areaMD g y v), ← hc (X.areaMD g y w)]
    rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_zero, add_zero, wedge_apply, differential, differential, areaMD_clm hf (τ.flip (e k)),
      areaMD_clm hg (c k), map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    change _ = τ (X.areaMD f y v) (e k) * c k (X.areaMD g y w) -
      τ (X.areaMD f y w) (e k) * c k (X.areaMD g y v)
    ring

end Bilinear

/-! ## 2. Connection forms -/

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {I : V →L[ℝ] V}

variable (V W) in
/-- The bilinear function `(b, a) ↦ (1/4π) tr_ℝ(i b a)`. -/
def frameTr : (V →L[ℝ] W) →L[ℝ] (W →L[ℝ] V) →L[ℝ] ℝ :=
  (1 / (4 * π)) • (ContinuousLinearMap.compL ℝ (W →L[ℝ] V) (W →L[ℝ] W) ℝ (traceI (mulIR W))).comp
    (ContinuousLinearMap.compL ℝ W V W)

lemma frameTr_apply (b : V →L[ℝ] W) (a : W →L[ℝ] V) :
    frameTr V W b a = 1 / (4 * π) * traceI (mulIR W) (b.comp a) := rfl

/-- **The connection form** `(1/4π) tr_ℝ(i b da)` of a frame `a` with the left inverse `b`. -/
def connForm (a : X.S → W →L[ℝ] V) (b : X.S → V →L[ℝ] W) (z : X.S) : E2 →L[ℝ] ℝ :=
  (frameTr V W (b z)).comp (X.areaMD a z)

/-- Its curvature `(1/4π) tr_ℝ(i db ∧ da)`. -/
def connCurv (a : X.S → W →L[ℝ] V) (b : X.S → V →L[ℝ] W) : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ :=
  bilinCurv (frameTr V W) b a

theorem primAt_connForm {a : X.S → W →L[ℝ] V} {b : X.S → V →L[ℝ] W} {y : X.S} (ha : SmoothNear a y)
    (hb : SmoothNear b y) : PrimAt (connForm a b) (connCurv a b) y := primAt_bilinear _ hb ha

lemma areaMD_congr {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : X.S → F} {z : X.S}
    (h : f =ᶠ[𝓝 z] g) : X.areaMD f z = X.areaMD g z := h.mfderiv_eq

lemma areaMD_const {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (c : F) (z : X.S) :
    X.areaMD (fun _ => c) z = 0 := mfderiv_const

/-- `tr_ℝ(I a s) = tr_ℝ(i s a)` for a complex linear `a`. -/
lemma traceI_comp_comm {a : W →L[ℝ] V} (hI : I.comp a = a.comp (mulIR W)) (s : V →L[ℝ] W) :
    traceI I (a.comp s) = traceI (mulIR W) (s.comp a) := by
  have h1 : ((I.comp (a.comp s) : V →L[ℝ] V) : V →ₗ[ℝ] V) =
      (a : W →ₗ[ℝ] V).comp ((mulIR W).comp s : V →ₗ[ℝ] W) :=
    congrArg (fun T : W →L[ℝ] V => ((T.comp s : V →L[ℝ] V) : V →ₗ[ℝ] V)) hI
  rw [traceI_apply, traceI_apply, h1, LinearMap.trace_comp_comm']
  rfl

/-- **The curvature of a frame is the Chern form of the projection `P = a b`.** -/
theorem connCurv_eq {a : X.S → W →L[ℝ] V} {b : X.S → V →L[ℝ] W} {y : X.S} (ha : SmoothNear a y)
    (hb : SmoothNear b y) (h1 : ∀ᶠ z in 𝓝 y, (b z).comp (a z) = ContinuousLinearMap.id ℝ W)
    (hI : ∀ᶠ z in 𝓝 y, I.comp (a z) = (a z).comp (mulIR W))
    (hJ : (b y).comp I = (mulIR W).comp (b y)) (v w : E2) :
    connCurv a b y v w = curvForm I ((a y).comp (b y))
      (X.areaMD (fun z => (a z).comp (b z)) y) v w := by
  set a₀ := a y with ha₀
  set b₀ := b y with hb₀
  have h0 : b₀.comp a₀ = ContinuousLinearMap.id ℝ W := h1.self_of_nhds
  have hI0 : I.comp a₀ = a₀.comp (mulIR W) := hI.self_of_nhds
  -- the derivatives of the relations
  have h2 : ∀ v, (X.areaMD b y v).comp a₀ + b₀.comp (X.areaMD a y v) = 0 := fun v => by
    have h3 := areaMD_bilin hb ha (ContinuousLinearMap.compL ℝ W V W) v
    have h4 : X.areaMD (fun x => (ContinuousLinearMap.compL ℝ W V W) (b x) (a x)) y = 0 :=
      (areaMD_congr h1).trans (areaMD_const _ _)
    rw [h4] at h3
    exact h3.symm
  have h5 : ∀ v, I.comp (X.areaMD a y v) = (X.areaMD a y v).comp (mulIR W) := fun v => by
    have h6 := areaMD_clm ha (ContinuousLinearMap.compL ℝ W V V I)
    have h7 := areaMD_clm ha ((ContinuousLinearMap.compL ℝ W W V).flip (mulIR W))
    have h8 := (areaMD_congr hI).symm.trans h6
    exact congrArg (fun T : E2 →L[ℝ] (W →L[ℝ] V) => T v) (h8.symm.trans h7)
  have h9 : ∀ v, X.areaMD (fun z => (a z).comp (b z)) y v =
      (X.areaMD a y v).comp b₀ + a₀.comp (X.areaMD b y v) := fun v =>
    areaMD_bilin ha hb (ContinuousLinearMap.compL ℝ V W V) v
  have e2 : ∀ v x, X.areaMD b y v (a₀ x) = -b₀ (X.areaMD a y v x) := fun v x =>
    eq_neg_of_add_eq_zero_left (congrArg (fun T : W →L[ℝ] W => T x) (h2 v))
  have e0 : ∀ x, b₀ (a₀ x) = x := fun x => congrArg (fun T : W →L[ℝ] W => T x) h0
  have key : ∀ v w, (b₀.comp (X.areaMD (fun z => (a z).comp (b z)) y v *
      X.areaMD (fun z => (a z).comp (b z)) y w)).comp a₀ = (X.areaMD b y v).comp (X.areaMD a y w) +
        (b₀.comp (X.areaMD a y v)) * (b₀.comp (X.areaMD a y w)) := fun v w => by
    rw [h9, h9]
    ext x
    change b₀ (X.areaMD a y v (b₀ (X.areaMD a y w (b₀ (a₀ x)) + a₀ (X.areaMD b y w (a₀ x)))) +
      a₀ (X.areaMD b y v (X.areaMD a y w (b₀ (a₀ x)) + a₀ (X.areaMD b y w (a₀ x))))) =
      X.areaMD b y v (X.areaMD a y w x) + b₀ (X.areaMD a y v (b₀ (X.areaMD a y w x)))
    simp only [e2, e0, map_add, map_neg, neg_neg]
    abel
  have hcomm : ∀ v, mulIR W * b₀.comp (X.areaMD a y v) = b₀.comp (X.areaMD a y v) * mulIR W :=
    fun v => by
      change ((mulIR W).comp b₀).comp (X.areaMD a y v) = b₀.comp ((X.areaMD a y v).comp (mulIR W))
      rw [← hJ, ← h5]; rfl
  have h10 : ((a₀.comp b₀) * (X.areaMD (fun z => (a z).comp (b z)) y v *
      X.areaMD (fun z => (a z).comp (b z)) y w - X.areaMD (fun z => (a z).comp (b z)) y w *
        X.areaMD (fun z => (a z).comp (b z)) y v) : V →L[ℝ] V) =
      a₀.comp (b₀.comp (X.areaMD (fun z => (a z).comp (b z)) y v *
      X.areaMD (fun z => (a z).comp (b z)) y w)) - a₀.comp (b₀.comp
        (X.areaMD (fun z => (a z).comp (b z)) y w * X.areaMD (fun z => (a z).comp (b z)) y v)) := by
    rw [mul_sub]; rfl
  rw [curvForm_apply, h10, map_sub, traceI_comp_comm hI0, traceI_comp_comm hI0, key, key, map_add,
    map_add, traceI_comm _ (hcomm w), connCurv, bilinCurv_apply, frameTr_apply, frameTr_apply]
  ring

/-! ## 3. Change of the frame -/

/-- The real trace of a complex linear map is twice the real part of its trace. -/
lemma trace_restrictScalars_complex {U : Type} [AddCommGroup U] [Module ℂ U] [Module ℝ U]
    [IsScalarTower ℝ ℂ U] [FiniteDimensional ℂ U] (f : U →ₗ[ℂ] U) :
    LinearMap.trace ℝ U (f.restrictScalars ℝ) = 2 * (LinearMap.trace ℂ U f).re := by
  classical
  let b := finBasis ℂ U
  let c := Complex.basisOneI.smulTower b
  have h1 : ∀ i, c.repr (f (c i)) i = Complex.basisOneI.repr
      (Complex.basisOneI i.1 * b.repr (f (b i.2)) i.2) i.1 := fun i => by
    rw [Basis.smulTower_repr, Basis.smulTower_apply, map_smul, map_smul]; rfl
  rw [LinearMap.trace_eq_matrix_trace ℝ c, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace,
    Matrix.trace, Complex.re_sum, Finset.mul_sum, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply, LinearMap.toMatrix_apply,
    LinearMap.toMatrix_apply, Matrix.diag_apply, LinearMap.toMatrix_apply]
  change c.repr (f (c (0, i))) (0, i) + c.repr (f (c (1, i))) (1, i) = _
  rw [h1, h1]
  simp [Complex.coe_basisOneI_repr]
  ring

/-- `tr_ℝ(i A) = -2 Im (tr_ℂ A)`. -/
lemma traceI_restrictScalars (A : W →L[ℂ] W) :
    traceI (mulIR W) (A.restrictScalars ℝ) = -2 * (trC A).im := by
  have h1 : (((mulIR W).comp (A.restrictScalars ℝ) : W →L[ℝ] W) : W →ₗ[ℝ] W) =
      ((Complex.I • A : W →L[ℂ] W) : W →ₗ[ℂ] W).restrictScalars ℝ := rfl
  rw [traceI_apply, h1, trace_restrictScalars_complex]
  change 2 * (trC (Complex.I • A)).re = _
  rw [trC_smul, Complex.I_mul_re]; ring

/-- **Change of the frame by a holomorphic function `Q` of a coordinate `κ`**: the connection form of
`a Q`, `Q⁻¹ b` is that of `a`, `b` plus `-(1/2π) Im (tr (Q⁻¹ Q') dκ)`. -/
theorem connForm_change {a₀ a : X.S → W →L[ℝ] V} {b₀ b : X.S → V →L[ℝ] W} {z : X.S}
    {κ : OpenPartialHomeomorph X.S ℂ} (hκ : P1soHolChart X κ) (hz : z ∈ κ.source)
    {Q : ℂ → W →L[ℂ] W} (hQ : AnalyticAt ℂ Q (κ z)) (hu : IsUnit (Q (κ z)))
    (ha₀ : SmoothNear a₀ z) (h1 : (b₀ z).comp (a₀ z) = ContinuousLinearMap.id ℝ W)
    (ha : ∀ᶠ x in 𝓝 z, a x = (a₀ x).comp ((Q (κ x)).restrictScalars ℝ))
    (hb : b z = ((Ring.inverse (Q (κ z))).restrictScalars ℝ).comp (b₀ z)) (v : E2) :
    connForm a b z v = connForm a₀ b₀ z v -
      1 / (2 * π) * (trLog Q (κ z) * X.areaMD κ z v).im := by
  have : CompleteSpace W := FiniteDimensional.complete ℂ W
  let R : (W →L[ℂ] W) →L[ℝ] (W →L[ℝ] W) := ContinuousLinearMap.restrictScalarsL ℂ W W ℝ ℝ
  have hQs : SmoothNear (fun x => Q (κ x)) z := by
    rw [smoothNear_iff_read hκ hz]
    filter_upwards [hQ.eventually_analyticAt, κ.open_target.mem_nhds (κ.map_source hz)] with w h2 h3
    refine ((h2.contDiffAt (n := ∞)).restrict_scalars ℝ).congr_of_eventuallyEq ?_
    filter_upwards [κ.open_target.mem_nhds h3] with w' h4
    rw [κ.right_inv h4]
  have hRs : SmoothNear (fun x => R (Q (κ x))) z := hQs.comp_contDiff R.contDiff
  -- the derivative of `Q ∘ κ`
  have h5 : X.areaMD (fun x => Q (κ x)) z v = (X.areaMD κ z v) • deriv Q (κ z) := by
    have h6 : (fun w => Q (κ (κ.symm w))) =ᶠ[𝓝 (κ z)] Q := by
      filter_upwards [κ.open_target.mem_nhds (κ.map_source hz)] with w hw
      rw [κ.right_inv hw]
    have h7 : HasFDerivAt Q ((ContinuousLinearMap.toSpanSingleton ℂ (deriv Q (κ z))).restrictScalars ℝ)
        (κ z) := hQ.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    rw [areaMD_comp_chart hκ hz (hQs.differentiableAt hκ hz), h6.fderiv_eq, h7.fderiv]
    rfl
  have h8 : X.areaMD a z v = (X.areaMD a₀ z v).comp (R (Q (κ z))) +
      (a₀ z).comp (R ((X.areaMD κ z v) • deriv Q (κ z))) := by
    rw [areaMD_congr ha]
    have h9 := areaMD_bilin ha₀ hRs (ContinuousLinearMap.compL ℝ W W V) v
    rw [areaMD_clm hQs R, ContinuousLinearMap.comp_apply, h5] at h9
    exact h9
  have hi : R (Q (κ z)) * R (Ring.inverse (Q (κ z))) = 1 :=
    congrArg R (Ring.mul_inverse_cancel _ hu)
  have hI : mulIR W * R (Ring.inverse (Q (κ z))) = R (Ring.inverse (Q (κ z))) * mulIR W := by
    ext x; exact ((Ring.inverse (Q (κ z))).map_smul Complex.I x).symm
  have h10 : (b z).comp (X.areaMD a z v) = R (Ring.inverse (Q (κ z))) *
      ((b₀ z).comp (X.areaMD a₀ z v) * R (Q (κ z))) +
        R ((X.areaMD κ z v) • (Ring.inverse (Q (κ z)) * deriv Q (κ z))) := by
    rw [hb, h8]
    ext x
    have h11 : ∀ x, b₀ z (a₀ z x) = x := fun x => congrArg (fun T : W →L[ℝ] W => T x) h1
    change Ring.inverse (Q (κ z)) (b₀ z (X.areaMD a₀ z v (Q (κ z) x) +
      a₀ z (X.areaMD κ z v • deriv Q (κ z) x))) = Ring.inverse (Q (κ z)) (b₀ z (X.areaMD a₀ z v
        (Q (κ z) x))) + X.areaMD κ z v • Ring.inverse (Q (κ z)) (deriv Q (κ z) x)
    rw [_root_.map_add, h11, _root_.map_add, _root_.map_smul]
  change frameTr V W (b z) (X.areaMD a z v) = frameTr V W (b₀ z) (X.areaMD a₀ z v) - _
  rw [frameTr_apply, frameTr_apply, h10, _root_.map_add, ← traceI_comm _ hI, mul_assoc, hi, mul_one]
  have h12 := traceI_restrictScalars ((X.areaMD κ z v) • (Ring.inverse (Q (κ z)) * deriv Q (κ z)))
  rw [trC_smul] at h12
  change 1 / (4 * π) * (_ + traceI (mulIR W) (((X.areaMD κ z v) • (Ring.inverse (Q (κ z)) *
    deriv Q (κ z)) : W →L[ℂ] W).restrictScalars ℝ)) = _
  rw [h12, trLog, mul_comm (trC _)]
  ring

/-! ## 4. Holomorphic forms -/

/-- The form `Im (h dκ)`. -/
def imForm (h : X.S → ℂ) (κ : X.S → ℂ) (z : X.S) : E2 →L[ℝ] ℝ :=
  (((Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ (h z)))).comp (X.areaMD κ z))

lemma imForm_apply (h κ : X.S → ℂ) (z : X.S) (v : E2) :
    imForm h κ z v = (h z * X.areaMD κ z v).im := rfl

/-- **`Im (h dκ)` is closed for a holomorphic `h`.** -/
theorem primAt_imForm {κ : OpenPartialHomeomorph X.S ℂ} (hκ : P1soHolChart X κ) {y : X.S}
    (hy : y ∈ κ.source) {H : ℂ → ℂ} (hH : AnalyticAt ℂ H (κ y)) :
    PrimAt (imForm (fun z => H (κ z)) κ) (fun _ => 0) y := by
  let τ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.imCLM).comp (ContinuousLinearMap.mul ℝ ℂ)
  have hHs : SmoothNear (fun x => H (κ x)) y := by
    rw [smoothNear_iff_read hκ hy]
    filter_upwards [hH.eventually_analyticAt, κ.open_target.mem_nhds (κ.map_source hy)] with w h2 h3
    refine ((h2.contDiffAt (n := ∞)).restrict_scalars ℝ).congr_of_eventuallyEq ?_
    filter_upwards [κ.open_target.mem_nhds h3] with w' h4
    rw [κ.right_inv h4]
  have h5 : ∀ v, X.areaMD (fun x => H (κ x)) y v = (X.areaMD κ y v) * deriv H (κ y) := fun v => by
    have h6 : (fun w => H (κ (κ.symm w))) =ᶠ[𝓝 (κ y)] H := by
      filter_upwards [κ.open_target.mem_nhds (κ.map_source hy)] with w hw
      rw [κ.right_inv hw]
    have h7 : HasFDerivAt H ((ContinuousLinearMap.toSpanSingleton ℂ (deriv H (κ y))).restrictScalars ℝ)
        (κ y) := hH.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    rw [areaMD_comp_chart hκ hy (hHs.differentiableAt hκ hy), h6.fderiv_eq, h7.fderiv]
    rfl
  refine (primAt_bilinear τ hHs (smoothNear_chart hκ hy)).congr (EventuallyEq.refl _ _) ?_
  ext v w
  rw [bilinCurv_apply, h5, h5]
  change (0 : ℝ) = (X.areaMD κ y v * deriv H (κ y) * X.areaMD κ y w).im -
    (X.areaMD κ y w * deriv H (κ y) * X.areaMD κ y v).im
  rw [← Complex.sub_im]
  ring_nf; rfl

end GWMemoir.General
