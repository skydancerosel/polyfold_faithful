import GWMemoir.General.IndexResidue
import GWMemoir.General.IndexOperatorSystem
import GWMemoir.General.IndexMeromorphic

/-!
# The Chern number and the zeros and poles of a frame

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (Theorem 1.11): the
number `c₁(A)` in the index formula.  For an operator of Cauchy–Riemann type along a smooth map `u` with
its holomorphic bundle, a global meromorphic frame has at each of its singular points `σ` an order
`d(σ)`, the order of the determinant.

* `PrimAt.const_smul`, `twoSmoothAt_of_primAt`.
* `OperatorSystem.frameA`, `frameB`: the frames as families of maps into the trivial bundle of a
  presentation of `(TQ, J)`, and their smoothness.
* **`OperatorSystem.chernNumber_eq`**: `c₁([u]) = Σ d(σ)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module Polyfold

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

/-! ## 1. Primitives at a point -/

lemma PrimAt.const_smul {lam : X.S → E2 →L[ℝ] ℝ} {θ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ} {x : X.S}
    (h : PrimAt lam θ x) (c : ℝ) : PrimAt (fun z => c • lam z) (fun z => c • θ z) x := by
  refine (h.smul_fun (f := fun _ => c) contMDiffAt_const).congr (EventuallyEq.refl _ _) ?_
  have h1 : differential (fun _ : X.S => c) x = 0 := mfderiv_const
  ext v w
  rw [h1, _root_.add_apply, _root_.add_apply, wedge_apply]
  simp

/-- A form with smooth primitives near `x` is smooth at `x`. -/
lemma twoSmoothAt_of_primAt {lam : X.S → E2 →L[ℝ] ℝ} {θ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ} {x : X.S}
    (h : ∀ᶠ z in 𝓝 x, PrimAt lam θ z) : TwoSmoothAt θ x := fun q hx => by
  set e := extChartAt 𝓘(ℝ, E2) q
  have h1 : inChart θ q =ᶠ[𝓝 (e x)] fun y => fderiv ℝ (formChart lam q) y -
      (fderiv ℝ (formChart lam q) y).flip := by
    filter_upwards [(tendsto_areaPt_of_mem hx).eventually h,
      (isOpen_extChartAt_target (I := 𝓘(ℝ, E2)) q).mem_nhds (e.map_source hx)] with y h2 h3
    ext a b
    have h4 := h2.eq q (NodalSurface.areaPt_mem h3) a b
    rw [NodalSurface.extChartAt_areaPt h3] at h4
    exact h4
  have h2 := (h.self_of_nhds.smooth q hx).fderiv_right (m := ∞) (by simp)
  exact (h2.sub ((ContinuousLinearMap.flipₗᵢ ℝ E2 E2 ℝ).toContinuousLinearEquiv.contDiff.contDiffAt.comp
    _ h2)).congr_of_eventuallyEq h1

lemma smoothNear_analytic_comp {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {κ : OpenPartialHomeomorph X.S ℂ} (hκ : P1soHolChart X κ) {z : X.S} (hz : z ∈ κ.source)
    {R : ℂ → F} (hR : AnalyticAt ℂ R (κ z)) [CompleteSpace F] : SmoothNear (fun x => R (κ x)) z := by
  rw [smoothNear_iff_read hκ hz]
  filter_upwards [hR.eventually_analyticAt, κ.open_target.mem_nhds (κ.map_source hz)] with w h2 h3
  refine ((h2.contDiffAt (n := ∞)).restrict_scalars ℝ).congr_of_eventuallyEq ?_
  filter_upwards [κ.open_target.mem_nhds h3] with w' h4
  rw [κ.right_inv h4]

/-! ## 2. The frames in the trivial bundle -/

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  [CompleteSpace W] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {I : V →L[ℝ] V} {J : AlmostComplexStructure E Q}

lemma tcc_smooth_A (p : TangentPresentation V I J) (q : Q) {x : Q}
    (hx : x ∈ (extChartAt 𝓘(ℝ, E) q).source) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] V) ∞
      (fun x => (p.A x).comp (tangentCoordChange 𝓘(ℝ, E) q x x)) x := by
  refine ((p.smooth_A x).clm_comp (contMDiffAt_tcc hx (mem_extChartAt_source x))).congr_of_eventuallyEq
    ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) x,
    (isOpen_extChartAt_source (I := 𝓘(ℝ, E)) q).mem_nhds hx] with z h1 h2
  rw [ContinuousLinearMap.comp_assoc, tcc_comp h2 h1 (mem_extChartAt_source z)]

lemma tcc_smooth_B (p : TangentPresentation V I J) (q : Q) {x : Q}
    (hx : x ∈ (extChartAt 𝓘(ℝ, E) q).source) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] E) ∞
      (fun x => (tangentCoordChange 𝓘(ℝ, E) x q x).comp (p.B x)) x := by
  refine ((contMDiffAt_tcc (mem_extChartAt_source x) hx).clm_comp (p.smooth_B x)).congr_of_eventuallyEq
    ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) x,
    (isOpen_extChartAt_source (I := 𝓘(ℝ, E)) q).mem_nhds hx] with z h1 h2
  rw [← ContinuousLinearMap.comp_assoc, tcc_comp (mem_extChartAt_source z) h1 h2]

namespace OperatorSystem

variable {hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u} {D : CROperator (ComplexAlong.of J hu)}
  (O : OperatorSystem W D) (p : TangentPresentation V I J) (N : X.S → W →L[ℂ] W)

/-- The frame `N` of the holomorphic bundle, as maps into the trivial bundle with fibre `V`. -/
def frameA (z : X.S) : W →L[ℝ] V :=
  (p.A (u z)).comp ((O.φ z : W →L[ℝ] E).comp ((N z).restrictScalars ℝ))

/-- The left inverse of `frameA`. -/
def frameB (z : X.S) : V →L[ℝ] W :=
  ((Ring.inverse (N z)).restrictScalars ℝ).comp (((O.φ z).symm : E →L[ℝ] W).comp (p.B (u z)))

lemma frameA_apply (z : X.S) (w : W) : O.frameA p N z w = p.A (u z) (O.φ z (N z w)) := rfl

lemma frameB_apply (z : X.S) (v : V) :
    O.frameB p N z v = Ring.inverse (N z) ((O.φ z).symm (p.B (u z) v)) := rfl

variable {N}

lemma frame_BA {z : X.S} (h : IsUnit (N z)) :
    (O.frameB p N z).comp (O.frameA p N z) = ContinuousLinearMap.id ℝ W := by
  ext w
  rw [ContinuousLinearMap.comp_apply, frameB_apply, frameA_apply, p.B_A_apply,
    ContinuousLinearEquiv.symm_apply_apply]
  exact congrArg (fun T : W →L[ℂ] W => T w) (Ring.inverse_mul_cancel _ h)

lemma frame_AB {z : X.S} (h : IsUnit (N z)) :
    (O.frameA p N z).comp (O.frameB p N z) = p.proj (u z) := by
  ext v
  have h1 : ∀ w, N z (Ring.inverse (N z) w) = w := fun w =>
    congrArg (fun T : W →L[ℂ] W => T w) (Ring.mul_inverse_cancel _ h)
  rw [ContinuousLinearMap.comp_apply, frameA_apply, frameB_apply, h1,
    ContinuousLinearEquiv.apply_symm_apply]
  rfl

lemma frame_IA (z : X.S) : I.comp (O.frameA p N z) = (O.frameA p N z).comp (mulIR W) := by
  ext w
  have h1 : O.φ z (Complex.I • N z w) = J.J (u z) (O.φ z (N z w)) := O.φ_I z _
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, frameA_apply, frameA_apply,
    mulIR_apply, _root_.map_smul, h1, p.A_J_apply]

lemma frame_BI (z : X.S) : (O.frameB p N z).comp I = (mulIR W).comp (O.frameB p N z) := by
  ext v
  have h1 : ∀ e, (O.φ z).symm (J.J (u z) e) = Complex.I • (O.φ z).symm e := fun e => by
    apply (O.φ z).injective
    have h2 : O.φ z (Complex.I • (O.φ z).symm e) = J.J (u z) (O.φ z ((O.φ z).symm e)) := O.φ_I z _
    rw [h2, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, frameB_apply, frameB_apply,
    mulIR_apply, p.B_I_apply, h1, _root_.map_smul]

/-- The change of the frame. -/
lemma frameA_mul {N' : X.S → W →L[ℂ] W} {z : X.S} {L : W →L[ℂ] W} (h : N' z = N z * L) :
    O.frameA p N' z = (O.frameA p N z).comp (L.restrictScalars ℝ) := by
  ext w; rw [frameA_apply, h]; rfl

lemma frameB_mul {N' : X.S → W →L[ℂ] W} {z : X.S} {L : W →L[ℂ] W} (h : N' z = N z * L)
    (h1 : IsUnit (N z)) (h2 : IsUnit L) :
    O.frameB p N' z = ((Ring.inverse L).restrictScalars ℝ).comp (O.frameB p N z) := by
  ext w
  have h3 : Ring.inverse (N z * L) = Ring.inverse L * Ring.inverse (N z) := by
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    rw [← ha, ← hb, ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit,
      mul_inv_rev, Units.val_mul]
  rw [frameB_apply, h, h3]; rfl

lemma eventually_isUnit_g (y : X.S) : ∀ᶠ z in 𝓝 y, IsUnit (O.𝔤.g y z) := by
  filter_upwards [O.𝔤.unit y] with z hz
  exact hz (by rw [O.T_eq]; exact Finset.notMem_empty z)

/-- The frames of the system are smooth. -/
lemma smooth_frame (y : X.S) : SmoothNear (O.frameA p (O.𝔤.g y)) y ∧
    SmoothNear (O.frameB p (O.𝔤.g y)) y := by
  have hs : ∀ᶠ z in 𝓝 y, u z ∈ (extChartAt 𝓘(ℝ, E) (u y)).source :=
    hu.continuous.continuousAt.eventually (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (u y))
  have hA : SmoothNear (fun z => (p.A (u z)).comp
      (tangentCoordChange 𝓘(ℝ, E) (u y) (u z) (u z))) y := by
    filter_upwards [hs] with z hz using (tcc_smooth_A p (u y) hz).comp z (hu z)
  have hB : SmoothNear (fun z => (tangentCoordChange 𝓘(ℝ, E) (u z) (u y) (u z)).comp
      (p.B (u z))) y := by
    filter_upwards [hs] with z hz using (tcc_smooth_B p (u y) hz).comp z (hu z)
  obtain ⟨e₀, he₀⟩ := (O.inv y).self_of_nhds
  obtain ⟨hPi, hPe⟩ := (O.smooth y).clm_inverse he₀
  have hread : ∀ᶠ z in 𝓝 y, ∀ w, tangentCoordChange 𝓘(ℝ, E) (u z) (u y) (u z)
      (O.φ z (O.𝔤.g y z w)) = O.P y z w := by
    filter_upwards [O.read y, hs] with z h1 h2 w
    rw [HolAtlas.tcc_eq_rd (by rwa [extChartAt_source] at h2), h1]
  refine ⟨(hA.clm_comp (O.smooth y)).congr_near ?_, (hPi.clm_comp hB).congr_near ?_⟩
  · filter_upwards [hread, hs] with z h1 h2
    ext w
    rw [frameA_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← h1,
      tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, h2⟩, mem_extChartAt_source _⟩,
      tangentCoordChange_self (mem_extChartAt_source _)]
  · filter_upwards [hread, hs, hPe, O.eventually_isUnit_g y] with z h1 ⟨h2, _⟩ ⟨e, he⟩ h3
    ext v
    have h4 : ∀ w, O.𝔤.g y z (Ring.inverse (O.𝔤.g y z) w) = w := fun w =>
      congrArg (fun T : W →L[ℂ] W => T w) (Ring.mul_inverse_cancel _ h3)
    rw [frameB_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    have h5 := h1 (Ring.inverse (O.𝔤.g y z) ((O.φ z).symm (p.B (u z) v)))
    rw [h4, ContinuousLinearEquiv.apply_symm_apply, he] at h5
    rw [h5, he, ContinuousLinearMap.inverse_equiv]
    exact e.symm_apply_apply _

/-- **The curvature of a frame is the pull-back of the Chern form.** -/
lemma connCurv_frame {z : X.S} (hA : SmoothNear (O.frameA p N) z) (hB : SmoothNear (O.frameB p N) z)
    (hN : ∀ᶠ x in 𝓝 z, IsUnit (N x)) :
    connCurv (O.frameA p N) (O.frameB p N) z = pullTwo X p.chernForm.1 u z := by
  ext v w
  rw [connCurv_eq hA hB (hN.mono fun x h => O.frame_BA p h)
    (Eventually.of_forall fun x => O.frame_IA p x) (O.frame_BI p z), O.frame_AB p hN.self_of_nhds,
    areaMD_congr (hN.mono fun x h => O.frame_AB p h)]
  have h1 := ((p.contMDiff_comp p) (u z)).mdifferentiableAt (by simp)
  have h2 := (hu z).mdifferentiableAt (by simp)
  have h3 : X.areaMD (fun x => p.proj (u x)) z =
      (dEnd E p.proj (u z)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u z) :=
    (h1.hasMFDerivAt.comp z h2.hasMFDerivAt).mfderiv
  rw [h3]; rfl

/-! ## 3. The sum of the orders -/

/-- **The Chern number is the sum of the orders of a meromorphic frame.** -/
theorem chernNumber_eq [CompactSpace Q] [T2Space Q] {P₀ : Finset X.S} (hP : PunctAdm E X P₀ u)
    {T' : Finset X.S} {M : X.S → W →L[ℂ] W} {R : X.S → ℂ → W →L[ℂ] W} {d : X.S → ℤ}
    (F : MeroFrame O.𝔤 T' M R d) : chernNumber J hP.homologyClass = ∑ σ ∈ T', (d σ : ℝ) := by
  classical
  obtain ⟨ι, _, ⟨p⟩⟩ := exists_tangentPresentation J
  rw [hP.chernNumber_eq J p]
  set c : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ := pullTwo X p.chernForm.1 u with hc
  have hT : ∀ y, ∀ᶠ z in 𝓝 y, z ≠ y → z ∉ T' := fun y => by
    have h := (T'.erase y).finite_toSet.isClosed.isOpen_compl.mem_nhds
      (by simp : y ∈ ((T'.erase y : Finset X.S) : Set X.S)ᶜ)
    filter_upwards [h] with z hz h1 h2
    exact hz (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨h1, h2⟩))
  -- the frames of the system
  have hlocal : ∀ y, ∀ᶠ z in 𝓝 y, PrimAt (connForm (O.frameA p (O.𝔤.g y))
      (O.frameB p (O.𝔤.g y))) c z := fun y => by
    obtain ⟨h1, h2⟩ := O.smooth_frame p y
    filter_upwards [h1.eventually_near, h2.eventually_near,
      eventually_eventually_nhds.2 (O.eventually_isUnit_g y)] with z h3 h4 h5
    exact (primAt_connForm h3 h4).congr (EventuallyEq.refl _ _) (O.connCurv_frame p h3 h4 h5).symm
  -- the meromorphic frame at its regular points
  have hreg : ∀ y ∉ T', PrimAt (connForm (O.frameA p M) (O.frameB p M)) c y := fun y hy => by
    obtain ⟨k1, k2⟩ := F.reg y hy
    have k0 : ctr y y = 0 := ctr_self y
    rw [← k0] at k1 k2
    have k3 : ∀ᶠ z in 𝓝 y, IsUnit (R y (ctr y z)) := by
      have h := k1.continuousAt.eventually (Units.isOpen.mem_nhds k2)
      exact ((ctr y).continuousAt (mem_ctr y)).eventually h
    have k4 : ∀ᶠ z in 𝓝 y, M z = O.𝔤.g y z * R y (ctr y z) := by
      filter_upwards [F.near y, hT y] with z hz hz'
      refine hz ?_
      by_cases h : z = y
      · rwa [h]
      · exact hz' h
    have k5 : AnalyticAt ℂ (fun w => Ring.inverse (R y w)) (ctr y y) := by
      obtain ⟨U, hU⟩ := k2
      exact AnalyticAt.fun_comp (g := Ring.inverse) (hU ▸ analyticAt_inverse U) k1
    let r : (W →L[ℂ] W) →L[ℝ] (W →L[ℝ] W) := ContinuousLinearMap.restrictScalarsL ℂ W W ℝ ℝ
    have k6 := (smoothNear_analytic_comp (ctr_hol y) (mem_ctr y) k1).comp_contDiff r.contDiff
    have k7 := (smoothNear_analytic_comp (ctr_hol y) (mem_ctr y) k5).comp_contDiff r.contDiff
    obtain ⟨k8, k9⟩ := O.smooth_frame p y
    have hA : SmoothNear (O.frameA p M) y := by
      refine (k8.clm_comp k6).congr_near ?_
      filter_upwards [k4] with z hz using (O.frameA_mul p hz).symm
    have hB : SmoothNear (O.frameB p M) y := by
      refine (k7.clm_comp k9).congr_near ?_
      filter_upwards [k4, k3, O.eventually_isUnit_g y] with z hz hz' hz''
        using (O.frameB_mul p hz hz'' hz').symm
    have hU : ∀ᶠ z in 𝓝 y, IsUnit (M z) := by
      filter_upwards [k4, k3, O.eventually_isUnit_g y] with z hz hz' hz''
      rw [hz]; exact hz''.mul hz'
    exact (primAt_connForm hA hB).congr (EventuallyEq.refl _ _) (O.connCurv_frame p hA hB hU).symm
  -- the meromorphic frame near its singular points
  have hsing : ∀ σ, ∃ H : ℂ → ℂ, σ ∈ T' → AnalyticAt ℂ H 0 ∧ ∀ᶠ z in 𝓝 σ, z ≠ σ →
      connForm (O.frameA p M) (O.frameB p M) z = connForm (O.frameA p (O.𝔤.g σ))
        (O.frameB p (O.𝔤.g σ)) z - ((d σ : ℝ) / (2 * π)) • imForm (fun x => (ctr σ x)⁻¹) (ctr σ) z +
          (-(1 / (2 * π))) • imForm (fun x => H (ctr σ x)) (ctr σ) z := fun σ => by
    by_cases hσ : σ ∈ T'
    · obtain ⟨H, hH, hH'⟩ := (F.ord σ hσ).trace_logDeriv
      refine ⟨H, fun _ => ⟨hH, ?_⟩⟩
      have k1 : ∀ {P : ℂ → Prop}, (∀ᶠ w in 𝓝[≠] (0 : ℂ), P w) → ∀ᶠ z in 𝓝 σ, z ≠ σ → P (ctr σ z) := by
        intro P hP'
        rw [eventually_nhdsWithin_iff] at hP'
        have h := (ctr σ).continuousAt (mem_ctr σ)
        rw [ContinuousAt, ctr_self] at h
        filter_upwards [h.eventually hP', eventually_mem_ctr σ] with z h1 h2 h3
        exact h1 (ctr_ne_zero h2 h3)
      obtain ⟨k8, -⟩ := O.smooth_frame p σ
      filter_upwards [k1 hH', k1 (F.ord σ hσ).regularOff, eventually_mem_ctr σ, k8.eventually_near,
        eventually_eventually_nhds.2 (F.near σ), O.eventually_isUnit_g σ, hT σ]
        with z j1 j2 j3 j4 j5 j6 j7 hz
      have j8 : ∀ᶠ x in 𝓝 z, M x = O.𝔤.g σ x * R σ (ctr σ x) := by
        filter_upwards [j5, T'.finite_toSet.isClosed.isOpen_compl.mem_nhds
          (fun h => j7 hz (Finset.mem_coe.1 h))] with x hx hx'
        exact hx fun h => hx' (Finset.mem_coe.2 h)
      obtain ⟨j9, j10⟩ := j2 hz
      ext v
      rw [connForm_change (ctr_hol σ) j3 j9 j10 j4 (O.frame_BA p j6)
        (j8.mono fun x hx => O.frameA_mul p hx) (O.frameB_mul p j8.self_of_nhds j6 j10), j1 hz]
      rw [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, _root_.smul_apply, imForm_apply,
        imForm_apply, smul_eq_mul, smul_eq_mul, add_mul, Complex.add_im,
        div_eq_mul_inv ((d σ : ℤ) : ℂ), mul_assoc ((d σ : ℤ) : ℂ)]
      have e : (((d σ : ℤ) : ℂ) * ((ctr σ z)⁻¹ * X.areaMD (ctr σ) z v)).im =
          (d σ : ℝ) * ((ctr σ z)⁻¹ * X.areaMD (ctr σ) z v).im := by
        rw [← Complex.ofReal_intCast, Complex.im_ofReal_mul]
      rw [e]
      ring
    · exact ⟨0, fun h => absurd h hσ⟩
  choose H hH using hsing
  have hcut := fun σ => exists_residue_cut (X := X) σ (P := fun z => z ≠ σ → z ∉ T') (hT σ)
  choose χ Θ h1 h2 h3 h4 h5 using hcut
  have hn : ∀ σ ∈ T', ∀ z ∈ T', z ≠ σ → (∀ᶠ x in 𝓝 z, χ σ x = 0) ∧ (Θ σ).1 z = 0 :=
    fun σ _ z hz hzσ => h2 σ z fun h => h hzσ hz
  -- the global form
  let loc : X.S → X.S → E2 →L[ℝ] ℝ := fun σ z => connForm (O.frameA p (O.𝔤.g σ))
    (O.frameB p (O.𝔤.g σ)) z + (-(1 / (2 * π))) • imForm (fun x => H σ (ctr σ x)) (ctr σ) z
  let glob : X.S → E2 →L[ℝ] ℝ := fun z => connForm (O.frameA p M) (O.frameB p M) z +
    ∑ σ ∈ T', ((d σ : ℝ) / (2 * π)) • χ σ z • imForm (fun x => (ctr σ x)⁻¹) (ctr σ) z
  let μ : X.S → E2 →L[ℝ] ℝ := fun z => if z ∈ T' then loc z z else glob z
  let θ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ := fun z => c z + ∑ σ ∈ T', ((d σ : ℝ) / (2 * π)) • (Θ σ).1 z
  have hμ : ∀ y, PrimAt μ θ y := fun y => by
    by_cases hy : y ∈ T'
    · have h6 : PrimAt (loc y) (fun z => c z + (-(1 / (2 * π))) • (0 : E2 →L[ℝ] E2 →L[ℝ] ℝ)) y :=
        (hlocal y).self_of_nhds.add ((primAt_imForm (ctr_hol y) (mem_ctr y)
          (by rw [ctr_self]; exact (hH y hy).1)).const_smul _)
      refine h6.congr ?_ ?_
      · have h7 : ∀ᶠ z in 𝓝 y, ∀ σ ∈ T', σ ≠ y → χ σ z = 0 := by
          rw [Finset.eventually_all]
          intro σ hσ
          by_cases h : σ = y
          · exact Eventually.of_forall fun z h' => absurd h h'
          · filter_upwards [(hn σ hσ y hy (Ne.symm h)).1] with z hz _ using hz
        filter_upwards [hT y, (hH y hy).2, h1 y, h7] with z k1 k2 k3 k4
        by_cases hz : z = y
        · subst hz; exact if_pos hy
        · change (if z ∈ T' then loc z z else glob z) = _
          rw [if_neg (k1 hz)]
          change _ + ∑ σ ∈ T', _ = _
          rw [Finset.sum_eq_single_of_mem y hy fun σ hσ h => by
            rw [k4 σ hσ h, zero_smul, smul_zero], k2 hz, k3, one_smul]
          change _ = _ + _
          abel
      · change c y + ∑ σ ∈ T', _ = _
        rw [Finset.sum_eq_zero fun σ hσ => ?_, smul_zero]
        by_cases h : y = σ
        · subst h; rw [h3, smul_zero]
        · rw [(hn σ hσ y hy h).2, smul_zero]
    · have h6 := (hreg y hy).add (PrimAt.sum T' fun σ hσ => (h4 σ y fun h =>
        hy (h ▸ hσ)).const_smul ((d σ : ℝ) / (2 * π)))
      refine h6.congr ?_ rfl
      filter_upwards [hT y] with z hz
      refine if_neg ?_
      by_cases h : z = y
      · rwa [h]
      · exact hz h
  -- the two forms
  have hcs : ∀ y, TwoSmoothAt c y := fun y => twoSmoothAt_of_primAt (hlocal y)
  let C : closedTwoForms E2 X.S := twoForm c
    (fun x v w => closedTwoForms.antisymm p.chernForm (u x) _ _) hcs
  have h6 : (C + ∑ σ ∈ T', ((d σ : ℝ) / (2 * π)) • Θ σ).1 = θ := by
    funext z
    change c z + (∑ σ ∈ T', ((d σ : ℝ) / (2 * π)) • Θ σ : closedTwoForms E2 X.S).1 z = _
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    rfl
  have h7 := integral₂_eq_zero (θ := C + ∑ σ ∈ T', ((d σ : ℝ) / (2 * π)) • Θ σ)
    (lam := μ) (by rw [h6]; exact isPrimitive_iff.2 hμ)
  rw [_root_.map_add, map_sum] at h7
  have h8 : ∀ σ ∈ T', integral₂ (((d σ : ℝ) / (2 * π)) • Θ σ) = -(d σ : ℝ) := fun σ _ => by
    rw [_root_.map_smul, h5, smul_eq_mul]
    field_simp
  rw [Finset.sum_congr rfl h8, Finset.sum_neg_distrib] at h7
  change integral₂ C = _
  linarith

end OperatorSystem

end GWMemoir.General
