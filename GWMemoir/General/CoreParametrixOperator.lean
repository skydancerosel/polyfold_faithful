import GWMemoir.General.CoreParametrixDerivative
import GWMemoir.General.CoreParametrixStructure
import GWMemoir.General.LinearCRFredholm
import GWMemoir.General.SectionSpaceDense

/-!
# The derivative of the Cauchy–Riemann section is sc-Fredholm

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.3–§4.4: the derivative of
`η ↦ Γ(exp_u η, u)⁻¹ ∘ ½ [T(exp_u η) + J(exp_u η) ∘ T(exp_u η) ∘ j'] ∘ δ⁻¹` over the nodal surface
`S`, at a smooth section `k` which vanishes at the nodal points and for a structure `j'` which agrees
with `j` near these points.  Its part of first order is `½ (M ∂_x + J M ∂_y)`,
`M = Γ(exp_u k, u)⁻¹ ∘ T exp`, and `M⁻¹ ∘ D` is of Cauchy–Riemann type for the complex structure
`M⁻¹ J M`.  The invertibility of `Γ` and of the derivative of `exp` in the direction of the fibres is
what makes the operator elliptic.

* `CROperator.formClass_comm`: the commutator with the multiplication by a smooth function.
* `ComplexAlong.conj`, `ComplexAlong.conjIso`: the structure `M⁻¹ J M`.
* `gaugeMat J L u k`: the maps `M`; `frozenCR`: the operator `M⁻¹ ∘ D` for `j' = j`.
* `shiftForm_crDer`: `D ∘ δ` is the operator over the surface with the structure `j'`.
* **`exists_opDer`**: `D` is sc-Fredholm, and its commutator with a cut-off function raises the
  level.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open HolAtlas _root_.GWMemoir.P1soHolChart LocalAddition

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {JJ : ComplexAlong (E := E) u}

/-! ## 1. The commutator with a function -/

section Commutator

variable (D : CROperator JJ) {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ} (h : IsCentre A δ)

include h in
/-- **The commutator of an operator of Cauchy–Riemann type with a smooth function** maps the class
`(3 + n, δ_n)` to the class `(3 + n, δ_{n+1})`. -/
theorem CROperator.formClass_comm {χ : X.S → ℝ} (hχ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ) {n : ℕ}
    {η : Section E X} (hη : SecClass (3 + n) (δ n) u η) :
    FormClass u (3 + n) (δ (n + 1)) (fun y => D.toFun (fun z => χ z • η z) y - χ y • D.toFun η y) := by
  have hu := h.smooth.continuous
  set ξ : Form E X := fun y => D.toFun (fun z => χ z • η z) y - χ y • D.toFun η y with hξ
  have key : ∀ (a : Patch E u), ∀ y ∈ a.κ.source,
      a.PtAt (3 + n) (δ (n + 1)) (a.formFun ξ) y := fun a y hy => by
    obtain ⟨N, hN, hN0, hD⟩ := D.formFun_eq hu a
    obtain ⟨c, -, hc⟩ := Patch.exists_ptAt_sub (a := a) (Nat.le_add_right 3 n)
      (MapClass.of_contMDiff h.smooth (Nat.le_add_right 3 n) (h.nonneg n) (h.lt n)) hη
    let M : X.S → E →L[ℝ] E := fun z => χ z • ContinuousLinearMap.id ℝ E
    have hM : ∀ z, SmoothNear M z := fun z => Eventually.of_forall fun w =>
      (hχ w).smul contMDiffAt_const
    have hs : SmoothNear (a.gaugeErr (JJ.mat a.ψ) M) y :=
      Patch.smoothNear_gaugeErr hy (Patch.smoothNear_mat (JJ := JJ) hu hy) (hM y)
    have h0 : y ∈ nodalPts X → a.gaugeErr (JJ.mat a.ψ) M y = 0 := Patch.gaugeErr_node hy
    have h1 := ((hc y hy).mul_zero hy hs h0).mono le_rfl (h.nonneg (n + 1))
      (by linarith [h.lt (n + 1), h.nonneg n] : δ (n + 1) ≤ δ n + 2 * Real.pi)
    have h2 : a.PtAt (3 + n) (δ (n + 1)) (fun z => a.gaugeErr (JJ.mat a.ψ) M z c) y :=
      Patch.PtAt.of_smooth hy (hs.mono fun _ hz => hz.clm_apply contMDiffAt_const)
        (fun hyn => by rw [h0 hyn, zero_apply]) (h.nonneg _) (h.lt _)
    refine (h1.add h2).congr hy ?_
    filter_upwards [a.κ.open_source.mem_nhds hy] with z hz hzn
    have hd := diffAt_secRead h.smooth (h.nonneg 0) (h.lt 0) (hη.mono (Nat.le_add_right 3 n)
      (h.nonneg 0) (h.mono.monotone (Nat.zero_le n))) (a := a) hz hzn
    have hMd := (hM z).diffAt (a := a) hz
    have e1 : secRead u a.ψ (fun z => χ z • η z : Section E X) =
        fun z => M z (secRead u a.ψ η z) := funext fun w => _root_.map_smul (rd a.ψ (u w)) (χ w) (η w)
    have hd' : a.DiffAt (secRead u a.ψ (fun z => χ z • η z : Section E X)) z := by
      rw [e1]; exact hMd.clm hd
    have e : a.formFun ξ z = a.formFun (D.toFun (fun z => χ z • η z)) z -
        χ z • a.formFun (D.toFun η) z := by
      simp only [Patch.formFun, hξ, sub_apply, smul_apply, _root_.map_sub, _root_.map_smul]
    rw [e, hD η z hz hzn hd, hD _ z hz hzn hd', e1,
      Patch.dbar_comp (K := JJ.mat a.ψ) hz hMd hd fun v => by
        simp only [M, smul_apply, ContinuousLinearMap.id_apply, _root_.map_smul]]
    simp only [_root_.map_sub, M, smul_apply, ContinuousLinearMap.id_apply, _root_.map_smul,
      smul_add]
    abel
  have hanti : ∀ y ∉ nodalPts X, JJ.IsAnti ξ y := fun y hy v => by
    simp only [hξ, sub_apply, smul_apply, D.anti η y hy v, D.anti _ y hy v, _root_.map_sub,
      _root_.map_smul, smul_neg]
    abel
  refine ⟨fun y hyn => ?_, fun y hyn => ?_⟩ <;>
    obtain ⟨a, hy, -⟩ := exists_patch (E := E) hu y univ_mem
  · exact Patch.formReg_of_ptAt hu hanti hy hyn (key a y hy)
  · exact Patch.formEnd_of_ptAt hy hyn (key a y hy)

end Commutator

/-! ## 2. The conjugate complex structure -/

section Conj

private lemma inv_mul_apply' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {M : F →L[ℝ] F}
    (h : IsUnit M) (v : F) : Ring.inverse M (M v) = v :=
  congrArg (fun T : F →L[ℝ] F => T v) (Ring.inverse_mul_cancel _ h)

private lemma mul_inv_apply' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {M : F →L[ℝ] F}
    (h : IsUnit M) (v : F) : M (Ring.inverse M v) = v :=
  congrArg (fun T : F →L[ℝ] F => T v) (Ring.mul_inverse_cancel _ h)

private lemma inv_mul_apply {M : E →L[ℝ] E} (h : IsUnit M) (v : E) : Ring.inverse M (M v) = v :=
  congrArg (fun T : E →L[ℝ] E => T v) (Ring.inverse_mul_cancel _ h)

private lemma mul_inv_apply {M : E →L[ℝ] E} (h : IsUnit M) (v : E) : M (Ring.inverse M v) = v :=
  congrArg (fun T : E →L[ℝ] E => T v) (Ring.mul_inverse_cancel _ h)

variable (u) in
/-- A smooth family of automorphisms of the spaces `T_{u(y)}Q`. -/
structure IsAutField (M : X.S → E →L[ℝ] E) : Prop where
  unit : ∀ y, IsUnit (M y)
  smooth : ∀ y, ∀ ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q, u y ∈ ψ.source →
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E →L[ℝ] E) ∞ (homRead u u M ψ ψ) y

variable {M : X.S → E →L[ℝ] E} (hM : IsAutField u M) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)

include hM

lemma IsAutField.smooth_inv (hu : Continuous u) (y : X.S) (ψ : OpenPartialHomeomorph Q E)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (hy : u y ∈ ψ.source) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E →L[ℝ] E) ∞
      (homRead u u (fun y => Ring.inverse (M y)) ψ ψ) y := by
  have hun : ∀ z, u z ∈ ψ.source → ∃ w : (E →L[ℝ] E)ˣ, (w : E →L[ℝ] E) = homRead u u M ψ ψ z ∧
      ((w⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) = homRead u u (fun y => Ring.inverse (M y)) ψ ψ z :=
    fun z hz => by
    have h : ∀ (T T' : X.S → E →L[ℝ] E), (∀ v, T z (T' z v) = v) →
        homRead u u T ψ ψ z * homRead u u T' ψ ψ z = 1 := fun T T' h => by
      ext v
      obtain ⟨w, rfl⟩ : ∃ w, rd ψ (u z) w = v := ⟨rdInv ψ (u z) v, rd_rdInv hψ hz v⟩
      change homRead u u T ψ ψ z (homRead u u T' ψ ψ z (rd ψ (u z) w)) = _
      rw [homRead_apply hψ hz, homRead_apply hψ hz, h]; rfl
    let w : (E →L[ℝ] E)ˣ := ⟨homRead u u M ψ ψ z, homRead u u (fun y => Ring.inverse (M y)) ψ ψ z,
      h M _ (mul_inv_apply (hM.unit z)), h _ M (inv_mul_apply (hM.unit z))⟩
    exact ⟨w, rfl, rfl⟩
  obtain ⟨w, hw, -⟩ := hun y hy
  have h1 : ContDiffAt ℝ ∞ Ring.inverse (homRead u u M ψ ψ y) := by
    rw [← hw]; exact contDiffAt_ringInverse ℝ w
  refine (h1.contMDiffAt.comp y (hM.smooth y ψ hψ hy)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_source hu hy] with z hz
  obtain ⟨w, h2, h3⟩ := hun z hz
  change _ = Ring.inverse (homRead u u M ψ ψ z)
  rw [← h2, Ring.inverse_unit, h3]

variable (JJ)

/-- **The complex structure `M⁻¹ J M`.** -/
def ComplexAlong.conj : ComplexAlong (E := E) u where
  J y := (Ring.inverse (M y)).comp ((JJ.J y).comp (M y))
  sq y v := by
    change Ring.inverse (M y) (JJ.J y (M y (Ring.inverse (M y) (JJ.J y (M y v))))) = -v
    rw [mul_inv_apply (hM.unit y), JJ.sq, map_neg, inv_mul_apply (hM.unit y)]
  smooth y ψ hψ hy := by
    refine ((hM.smooth_inv hu.continuous y ψ hψ hy).clm_comp ((JJ.smooth y ψ hψ hy).clm_comp
      (hM.smooth y ψ hψ hy))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_source hu.continuous hy] with z hz
    ext v
    obtain ⟨w, rfl⟩ : ∃ w, rd ψ (u z) w = v := ⟨rdInv ψ (u z) v, rd_rdInv hψ hz v⟩
    change rd ψ (u z) (Ring.inverse (M z) (JJ.J z (M z (rdInv ψ (u z) (rd ψ (u z) w))))) =
      homRead u u (fun y => Ring.inverse (M y)) ψ ψ z
        (JJ.mat ψ z (homRead u u M ψ ψ z (rd ψ (u z) w)))
    rw [rdInv_rd hψ hz, homRead_apply hψ hz, JJ.mat_rd hψ hz, homRead_apply hψ hz]

/-- The isomorphism `M` from `M⁻¹ J M` to `J`. -/
def ComplexAlong.conjIso (hm : ∀ x y, s(x, y) ∈ X.nodes → M x = M y) :
    BundleIso (JJ.conj hM hu) JJ where
  T := M
  Ti y := Ring.inverse (M y)
  left_inv y := inv_mul_apply (hM.unit y)
  right_inv y := mul_inv_apply (hM.unit y)
  comm y v := mul_inv_apply (hM.unit y) _
  smooth y ψ hψ hy ψ' hψ' hy' := by
    refine (((BundleIso.refl hu JJ).smooth y ψ hψ hy ψ' hψ' hy').clm_comp
      (hM.smooth y ψ hψ hy)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_source hu.continuous hy] with z hz
    exact homRead_comp (T := M) (T' := fun _ => ContinuousLinearMap.id ℝ E) hψ hz
  smooth_inv y ψ hψ hy ψ' hψ' hy' := by
    refine ((hM.smooth_inv hu.continuous y ψ hψ hy).clm_comp
      ((BundleIso.refl hu JJ).smooth y ψ' hψ' hy' ψ hψ hy)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_source hu.continuous hy] with z hz
    exact homRead_comp (T := fun _ => ContinuousLinearMap.id ℝ E)
      (T' := fun y => Ring.inverse (M y)) hψ hz
  matching := hm

end Conj

/-! ## 3. The part of first order -/

section FirstOrder

variable (J : AlmostComplexStructure E Q) (L : LocalAddition E Q)

variable (u) in
/-- **The maps `M = Γ(exp_u k, u)⁻¹ ∘ T exp`**, `T exp` the derivative along the fibre. -/
def gaugeMat (k : Section E X) (y : X.S) : E →L[ℝ] E :=
  (Ring.inverse (L.transport J (u y) (k y))).comp (L.dex (u y) (k y))

variable {J L} {ψ : OpenPartialHomeomorph Q E} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)

include hψ

/-- The derivative of `exp` along the fibre, in coordinates. -/
lemma dexAt_inr {q : Q} (hq : q ∈ ψ.source) {w : E}
    (hO : (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ L.O) (b : E) :
    dexAt L ψ (ψ q, rd ψ q w) (0, rd ψ q b) = L.dex q w b := by
  let G : E → Q := fun t => L.ex (tvec ψ (ψ q, t))
  let B : E →L[ℝ] E := rd ψ q
  have e1 : (fun v : E => L.ex ⟨q, v⟩) = fun v => G (B v) := funext fun v =>
    congrArg L.ex (tvec_read hψ hq v).symm
  have h0 : MDifferentiableAt 𝓘(ℝ, E × E) 𝓘(ℝ, E) (fun p => L.ex (tvec ψ p)) (ψ q, B w) :=
    (ContMDiffAt.comp (g := L.ex) (ψ q, B w)
      (contMDiffAt_ex_of_mem L (by
        change tvec ψ (ψ q, rd ψ q w) ∈ L.O; rw [tvec_read hψ hq]; exact hO))
      (contMDiffAt_tvec hψ (ψ.map_source hq))).mdifferentiableAt (by simp)
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E × E) (fun t : E => (ψ q, t)) (B w) :=
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) (ψ q) (B w)).differentiableAt.mdifferentiableAt
  have h2 := dAt_comp (g := fun p => L.ex (tvec ψ p)) (f := fun t : E => (ψ q, t)) h0 h1
  have h3 : (dAt (fun t : E => (ψ q, t)) (B w) : E →L[ℝ] E × E) = ContinuousLinearMap.inr ℝ E E := by
    rw [dAt_eq_fderiv]; exact (hasFDerivAt_prodMk_right (𝕜 := ℝ) (ψ q) (B w)).fderiv
  have h4 := dAt_comp (g := G) (f := fun v : E => B v) (x := w) (h0.comp (B w) h1)
    B.differentiableAt.mdifferentiableAt
  have h5 : (dAt (fun v : E => B v) w : E →L[ℝ] E) = B := by
    rw [dAt_eq_fderiv]; exact B.fderiv
  rw [h3] at h2
  rw [h5] at h4
  have h6 : L.dex q w = (dAt G (B w) : E →L[ℝ] E).comp B := by
    rw [← h4]; exact congrArg (fun f : E → Q => (dAt f w : E →L[ℝ] E)) e1
  rw [h6]
  exact (congrArg (fun T : E →L[ℝ] E => T (B b)) h2).symm

private lemma inv_transport_eq (t : TangentBundle 𝓘(ℝ, E) Q) {q : Q} {w : TangentSpace 𝓘(ℝ, E) q}
    (h : t = ⟨q, w⟩) (b : E) : Ring.inverse (L.transport J t.proj t.2) b =
      Ring.inverse (L.transport J q w) b := by subst h; rfl

lemma crFst_inr {y : X.S} (hy : u y ∈ ψ.source) {k : Section E X} (hO : vecAt u k y ∈ L.O) (b : E) :
    crFst J L ψ (ψ (u y), secRead u ψ k y) (0, rd ψ (u y) b) =
      (1 / 2 : ℝ) • rd ψ (u y) (gaugeMat u J L k y b) := by
  have h1 : crFst J L ψ (ψ (u y), secRead u ψ k y) (0, rd ψ (u y) b) = (1 / 2 : ℝ) •
      rd ψ (ψ.symm (ψ (u y))) (Ring.inverse (L.transport J
        (tvec ψ (ψ (u y), rd ψ (u y) (k y))).proj (tvec ψ (ψ (u y), rd ψ (u y) (k y))).2)
          (dexAt L ψ (ψ (u y), rd ψ (u y) (k y)) (0, rd ψ (u y) b))) := rfl
  rw [h1, inv_transport_eq hψ _ (tvec_read hψ hy (k y)), dexAt_inr hψ hy hO, ψ.left_inv hy]; rfl

lemma crSnd_inr {y : X.S} (hy : u y ∈ ψ.source) {k : Section E X} (hO : vecAt u k y ∈ L.O) (b : E) :
    crSnd J L ψ (ψ (u y), secRead u ψ k y) (0, rd ψ (u y) b) =
      (1 / 2 : ℝ) • rd ψ (u y) (J.J (u y) (gaugeMat u J L k y b)) := by
  have h1 : crSnd J L ψ (ψ (u y), secRead u ψ k y) (0, rd ψ (u y) b) = (1 / 2 : ℝ) •
      rd ψ (ψ.symm (ψ (u y))) (Ring.inverse (L.transport J
        (tvec ψ (ψ (u y), rd ψ (u y) (k y))).proj (tvec ψ (ψ (u y), rd ψ (u y) (k y))).2)
          (J.J (L.ex (tvec ψ (ψ (u y), rd ψ (u y) (k y))))
            (dexAt L ψ (ψ (u y), rd ψ (u y) (k y)) (0, rd ψ (u y) b)))) := rfl
  rw [h1, inv_transport_eq hψ _ (tvec_read hψ hy (k y)), dexAt_inr hψ hy hO, ψ.left_inv hy,
    tvec_read hψ hy]
  exact congrArg (fun b => (1 / 2 : ℝ) • rd ψ (u y) b)
    (transport_inverse_comp J L (u y) (k y) _).symm

end FirstOrder

/-! ## 4. The operator for the structure `j` -/

section Frozen

/-- **The sections at which the operator is considered**: smooth, zero at the nodal points, with
values at which `Γ` and the derivative of `exp` along the fibre are invertible. -/
structure IsCoreSection (J : AlmostComplexStructure E Q) (L : LocalAddition E Q) (u : X.S → Q)
    (k : Section E X) : Prop where
  smooth : IsSmoothSection u k
  units : ∀ y, vecAt u k y ∈ transportUnits L J
  dex : ∀ y, IsUnit (L.dex (u y) (k y))
  node : ∀ x ∈ nodalPts X, k x = 0

variable {J : AlmostComplexStructure E Q} {L : LocalAddition E Q} {k : Section E X}
  {j' : AlmostComplexStructure E2 X.S}

/-- The derivative of the section is complex anti-linear. -/
theorem crDer_anti (η : Section E X) (y : X.S) (v : E2) :
    crDer u J L j' k η y (X.j.J y v) = -(J.J (u y) (crDer u J L j' k η y v)) := by
  by_cases hd : DifferentiableAt ℝ (fun ε : ℝ => crSection u J L j' (k + ε • η) y) 0
  · have h1 := hd.hasDerivAt
    have h2 : ∀ w, HasDerivAt (fun ε : ℝ => crSection u J L j' (k + ε • η) y w)
        (crDer u J L j' k η y w) 0 := fun w =>
      (ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    have h3 := ((J.J (u y)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h2 v)).neg
    refine (h2 (X.j.J y v)).unique (h3.congr_of_eventuallyEq (Eventually.of_forall fun ε => ?_))
    exact crSection_anti j' _ y v
  · rw [crDer, deriv_zero_of_not_differentiableAt hd]
    simp

lemma gaugeMat_zero {y : X.S} (h : k y = 0) : gaugeMat u J L k y = ContinuousLinearMap.id ℝ E := by
  have h1 : L.dex (u y) (0 : E) = ContinuousLinearMap.id ℝ E := L.deriv_zero (u y)
  have h2 : L.transport J (u y) (0 : E) = 1 := L.transport_zero J (u y)
  rw [gaugeMat, h]
  change (Ring.inverse (L.transport J (u y) (0 : E))).comp (L.dex (u y) (0 : E)) = _
  rw [h1, h2, Ring.inverse_one]; rfl

variable (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hk : IsCoreSection J L u k)

include hk in
lemma IsCoreSection.matching (x y : X.S) (h : s(x, y) ∈ X.nodes) :
    gaugeMat u J L k x = gaugeMat u J L k y := by
  rw [gaugeMat_zero (hk.node x ⟨_, h, Sym2.mem_mk_left _ _⟩),
    gaugeMat_zero (hk.node y ⟨_, h, Sym2.mem_mk_right _ _⟩)]

include hu hk

lemma IsCoreSection.smoothNear_read {ψ : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {y : X.S} (hy : u y ∈ ψ.source) :
    SmoothNear (secRead u ψ k) y := by
  filter_upwards [eventually_source hu.continuous hy] with z hz using hk.smooth.read hu hψ hz

/-- The maps `M` form a smooth family of automorphisms. -/
theorem IsCoreSection.isAutField : IsAutField u (gaugeMat u J L k) where
  unit y := (hk.units y).2.ringInverse.mul (hk.dex y)
  smooth y ψ hψ hy := by
    have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E × E) ∞ (fun z => (ψ (u z), secRead u ψ k z)) y :=
      (((isSmoothChart_of_mem_maximalAtlas hψ).contMDiffAt hy).comp y (hu y)).prodMk_space
        (hk.smoothNear_read hu hψ hy).self_of_nhds
    have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E × E →L[ℝ] E) ∞
        (fun z => crFst J L ψ (ψ (u z), secRead u ψ k z)) y :=
      ContMDiffAt.comp (g := crFst J L ψ) y
        (contDiffAt_crFst hψ (mem_crDom_of hψ hy (hk.units y))).contMDiffAt h1
    have h3 : ContDiff ℝ ∞ fun T : E × E →L[ℝ] E =>
        (2 : ℝ) • T.comp (ContinuousLinearMap.inr ℝ E E) :=
      (contDiff_id.clm_comp contDiff_const).const_smul _
    refine (h3.contMDiff.contMDiffAt.comp y h2).congr_of_eventuallyEq ?_
    filter_upwards [eventually_source hu.continuous hy] with z hz
    ext v
    obtain ⟨w, rfl⟩ : ∃ w, rd ψ (u z) w = v := ⟨rdInv ψ (u z) v, rd_rdInv hψ hz v⟩
    rw [homRead_apply hψ hz]
    change _ = (2 : ℝ) • crFst J L ψ (ψ (u z), secRead u ψ k z) (0, rd ψ (u z) w)
    rw [crFst_inr hψ hz (hk.units z).1, smul_smul]
    norm_num

/-- The reading of `k` and of its derivative is smooth. -/
lemma IsCoreSection.smoothNear_jet {φ : OpenPartialHomeomorph X.S ℂ} (hφ : P1soHolChart X φ)
    {ψ : OpenPartialHomeomorph Q E} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {y : X.S}
    (hy : y ∈ φ.source) (huy : u y ∈ ψ.source) : SmoothNear (jetRead u φ ψ k) y := by
  have h1 := hk.smoothNear_read hu hψ huy
  have h2 := (h1.read hφ hy).mono fun z hz => hz.fderiv_right (m := ∞) (by simp)
  filter_upwards [h1, (φ.continuousAt hy).eventually h2, φ.open_source.mem_nhds hy] with z a b c
  exact a.prodMk_space (b.contMDiffAt.comp z (hφ.smooth z c))

/-- **The operator `M⁻¹ ∘ D`** for the structure `j` of the surface is of Cauchy–Riemann type for the
complex structure `M⁻¹ J M`. -/
def frozenCR : CROperator ((ComplexAlong.of J hu).conj (hk.isAutField hu) hu) :=
  CROperator.ofLocal
    (fun η y => (Ring.inverse (gaugeMat u J L k y)).comp (crDer u J L X.j k η y))
    (fun η y _ v => by
      change Ring.inverse (gaugeMat u J L k y) (crDer u J L X.j k η y (X.j.J y v)) =
        -(Ring.inverse (gaugeMat u J L k y) (J.J (u y) (gaugeMat u J L k y
          (Ring.inverse (gaugeMat u J L k y) (crDer u J L X.j k η y v)))))
      rw [crDer_anti, mul_inv_apply ((hk.isAutField hu).unit y), map_neg])
    (fun η y hy => by
      change (Ring.inverse (gaugeMat u J L k y)).comp (crDer u J L X.j k η y) = 0
      rw [crDer_node hy, ContinuousLinearMap.comp_zero])
    fun φ hφ ψ hψ y₀ hy₀ huy₀ => by
      have hM := hk.isAutField hu
      set Hi := homRead u u (fun y => Ring.inverse (gaugeMat u J L k y)) ψ ψ with hHi
      set c : X.S → (ℝ × ℂ) × ℂ × E × (ℂ →L[ℝ] E) := fun y => ((0, φ y), 1, jetRead u φ ψ k y) with hc
      have hj : ∀ v : ℝ, SmoothJ (fun _ : ℝ => X.j) v := fun v =>
        smoothFamilyAt_const (smoothField_J X.j) v
      have hun : ∀ y, IsUnit (deltaMap X X.j y) := fun y => by rw [deltaMap_eq_one rfl]; exact isUnit_one
      have hdom : ∀ y ∈ φ.source, u y ∈ ψ.source →
          c y ∈ crReadDom u J L φ ψ (fun _ : ℝ => X.j) := fun y hy huy =>
        mem_crReadDom hu hψ hy huy (hj 0) (hun y) (hk.units y) 1 _
      have hev : ∀ᶠ y in 𝓝 y₀, y ∈ φ.source ∧ u y ∈ ψ.source := by
        filter_upwards [φ.open_source.mem_nhds hy₀, eventually_source hu.continuous huy₀]
          with y a b using ⟨a, b⟩
      refine ⟨fun y => (Hi y).comp ((crReadD u J L φ ψ (fun _ : ℝ => X.j) (c y)).comp
        (ContinuousLinearMap.inl ℝ E (ℂ →L[ℝ] E))), ?_, ?_⟩
      · filter_upwards [hev, hk.smoothNear_jet hu hφ hψ hy₀ huy₀] with y hy h1
        have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, (ℝ × ℂ) × ℂ × E × (ℂ →L[ℝ] E)) ∞ c y :=
          (contMDiffAt_const.prodMk_space (hφ.smooth y hy.1)).prodMk_space
            (contMDiffAt_const.prodMk_space h1)
        exact (hM.smooth_inv hu.continuous y ψ hψ hy.2).clm_comp
          (((contDiffAt_crReadD hu hφ hψ (hdom y hy.1 hy.2)).contMDiffAt.comp y h2).clm_comp
            contMDiffAt_const)
      · filter_upwards [hev] with y hy η hyn hη
        have hkd : DifferentiableAt ℝ (fun z => secRead u ψ k (φ.symm z)) (φ y) :=
          ((hk.smoothNear_read hu hψ hy.2).read hφ hy.1).self_of_nhds.differentiableAt (by simp)
        have h1 := (hasDerivAt_crDer_and_read (J := J) (L := L) (j := fun _ : ℝ => X.j) (w := 0)
          hu hφ hψ hy.1 hyn hy.2 (hj 0) (hun y) (hk.units y) hkd hη).2 1
        set T := fderiv ℝ (fun z => secRead u ψ η (φ.symm z)) (φ y) with hT
        have hsplit : jetRead u φ ψ η y = (secRead u ψ η y, 0) + (0, T) := by
          rw [Prod.mk_add_mk, add_zero, zero_add]; rfl
        have hpt : mapAt u φ ψ (φ y) = ψ (u y) := by rw [mapAt, φ.left_inv hy.1]
        have hstr : ∀ b, strRead φ X.j (φ.symm (φ y)) b = b := fun b => by
          rw [φ.left_inv hy.1]; exact strRead_of_eq hφ hy.1 rfl b
        have h2 := crReadD_snd hu hφ hψ (t := (0, φ y)) (hdom y hy.1 hy.2) T
        simp only [hstr, hpt, mul_one] at h2
        obtain ⟨a, ha⟩ : ∃ a, rd ψ (u y) a = T 1 := ⟨rdInv ψ (u y) _, rd_rdInv hψ hy.2 _⟩
        obtain ⟨b, hb⟩ : ∃ b, rd ψ (u y) b = T Complex.I :=
          ⟨rdInv ψ (u y) _, rd_rdInv hψ hy.2 _⟩
        have h3 : crReadD u J L φ ψ (fun _ : ℝ => X.j) (c y) (0, T) =
            (1 / 2 : ℝ) • rd ψ (u y) (gaugeMat u J L k y a) +
              (1 / 2 : ℝ) • rd ψ (u y) (J.J (u y) (gaugeMat u J L k y b)) := by
          rw [← crFst_inr hψ hy.2 (hk.units y).1, ← crSnd_inr hψ hy.2 (hk.units y).1, ha, hb]
          exact h2
        have h4 : ∀ v, Hi y (rd ψ (u y) v) = rd ψ (u y) (Ring.inverse (gaugeMat u J L k y) v) :=
          fun v => homRead_apply hψ hy.2 v
        change rd ψ (u y) (Ring.inverse (gaugeMat u J L k y)
          (crDer u J L X.j k η y (Dsymm φ (φ y) 1))) = _
        rw [← h4, h1, hsplit, map_add, map_add]
        have h5 : Hi y (crReadD u J L φ ψ (fun _ : ℝ => X.j) (c y) (0, T)) =
            (1 / 2 : ℝ) • (T 1 + ((ComplexAlong.of J hu).conj hM hu).mat ψ y (T Complex.I)) := by
          rw [h3, map_add, map_smul, map_smul, h4, h4, inv_mul_apply (hM.unit y), ha, ← hb,
            ComplexAlong.mat_rd hψ hy.2, smul_add]
          rfl
        rw [add_comm]
        exact congrArg₂ (· + ·) h5 rfl

end Frozen

/-! ## 5. The operator for a structure which agrees with `j` near the nodal points -/

section Structure

variable {J : AlmostComplexStructure E Q} {L : LocalAddition E Q} {k : Section E X}
  {κ : AlmostComplexStructure E2 X.S}

private lemma crSection_shift (hi : ∀ y, IsUnit (deltaMap X κ y)) (η : Section E X) (y : X.S) :
    (crSection u J L κ η y).comp (deltaMap X κ y) =
      crSection (X := withJ X κ) u J L κ η y := by
  by_cases hy : y ∈ nodalPts X
  · rw [crSection_node hy, crSection_node (X := withJ X κ) hy, ContinuousLinearMap.zero_comp]
  · rw [crSection_off hy, crSection_off (X := withJ X κ) hy,
      deltaMap_eq_one (X := withJ X κ) (j' := κ) (y := y) rfl, Ring.inverse_one]
    ext v
    exact congrArg ((Ring.inverse (L.transport J (u y) (η y))).comp (dbarStr J κ (expMap L u η) y))
      (inv_mul_apply' (hi y) v)

/-- **`D ∘ δ` is the operator over the surface with the structure `j'`.** -/
theorem shiftForm_crDer (hi : ∀ y, IsUnit (deltaMap X κ y)) (η : Section E X) :
    shiftForm X.j κ (crDer u J L κ k η) = crDer (X := withJ X κ) u J L κ k η := by
  funext y
  set f : ℝ → E2 →L[ℝ] E := fun ε => crSection u J L κ (k + ε • η) y
  have e : (fun ε : ℝ => crSection (X := withJ X κ) u J L κ (k + ε • η) y) =
      fun ε => (f ε).comp (deltaMap X κ y) := funext fun ε => (crSection_shift hi _ y).symm
  have h1 : ∀ (T : E2 →L[ℝ] E2) (g : ℝ → E2 →L[ℝ] E), DifferentiableAt ℝ g 0 →
      HasDerivAt (fun ε => (g ε).comp T) ((deriv g 0).comp T) 0 := fun T g hg => by
    simpa using hg.hasDerivAt.clm_comp (hasDerivAt_const (0 : ℝ) T)
  change (deriv f 0).comp (deltaMap X κ y) = deriv _ 0
  rw [e]
  by_cases hd : DifferentiableAt ℝ f 0
  · exact (h1 _ f hd).deriv.symm
  · rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt,
      ContinuousLinearMap.zero_comp]
    intro h2
    refine hd ((h1 (Ring.inverse (deltaMap X κ y)) _ h2).differentiableAt.congr_of_eventuallyEq
      (Eventually.of_forall fun ε => ?_))
    ext v
    exact congrArg (f ε) (mul_inv_apply' (hi y) v).symm

variable {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ} (h : IsCentre A δ)

/-- **The derivative of the Cauchy–Riemann section at a smooth section `k` is sc-Fredholm**, and its
commutator with a smooth function raises the level. -/
theorem exists_opDer (hκ : ∀ x ∈ nodalPts X, ∀ᶠ z in 𝓝 x, κ.J z = X.j.J z)
    (hi : ∀ y, IsUnit (deltaMap X κ y)) (hk : IsCoreSection J L u k) :
    ∃ D : ScOperator h.sections (h.forms (ComplexAlong.of J h.smooth)), IsScFredholm D ∧
      (∀ v, h.form _ (D 0 v) = crDer u J L κ k (h.sec v)) ∧
        ∀ χ : X.S → ℝ, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ → ∀ (n : ℕ) (η : Section E X),
          SecClass (3 + n) (δ n) u η → FormClass u (3 + n) (δ (n + 1)) fun y =>
            crDer u J L κ k (fun z => χ z • η z) y - χ y • crDer u J L κ k η y := by
  obtain ⟨A', h'⟩ := h.exists_withJ κ
  have hu := h.smooth
  have hinj : ∀ y, Injective (shiftJ X.j κ y) := fun y v w hvw =>
    (inv_mul_apply' (hi y) v).symm.trans
      ((congrArg (fun b => Ring.inverse (deltaMap X κ y) b) hvw).trans (inv_mul_apply' (hi y) w))
  have hinjF : ∀ ξ ξ' : Form E X, shiftForm X.j κ ξ = shiftForm X.j κ ξ' → ξ = ξ' :=
    fun ξ ξ' e => funext fun y => ContinuousLinearMap.ext fun v => by
      have h1 := congrArg (fun T : E2 →L[ℝ] E => T (Ring.inverse (deltaMap X κ y) v)) (congrFun e y)
      have h2 := mul_inv_apply' (hi y) v
      exact ((congrArg (ξ y) h2).symm.trans h1).trans (congrArg (ξ' y) h2)
  -- the operator over the surface with the structure `κ`
  have hk' : IsCoreSection (X := withJ X κ) J L u k := ⟨hk.smooth, hk.units, hk.dex, hk.node⟩
  let C := frozenCR (X := withJ X κ) hu hk'
  have hM := IsCoreSection.isAutField (X := withJ X κ) hu hk'
  let Φ := ComplexAlong.conjIso (X := withJ X κ) (ComplexAlong.of (X := withJ X κ) J hu) hM hu
    (IsCoreSection.matching (X := withJ X κ) hk')
  have hC : ∀ η, Φ.mapForm (C.toFun η) = crDer (X := withJ X κ) u J L κ k η := fun η =>
    funext fun y => ContinuousLinearMap.ext fun v => mul_inv_apply' (hM.unit y) _
  obtain ⟨S, S', hS, hS', hSS, hSS'⟩ := h.exists_sectionsJ h' hκ
  obtain ⟨R, R', hR, hRR, hRR'⟩ :=
    h.exists_formsJ (JJ := ComplexAlong.of J hu) h' hκ hi
  obtain ⟨T, hT⟩ := Φ.exists_opForm h' h'
  obtain ⟨T', hT'⟩ := Φ.symm.exists_opForm h' h'
  have hTT : ∀ v, T' 0 (T 0 v) = v := fun v => h'.form_injective (by
    rw [hT', hT]; exact Φ.mapForm_symm _)
  have hTT' : ∀ v, T 0 (T' 0 v) = v := fun v => h'.form_injective (by
    rw [hT, hT']; exact Φ.symm.mapForm_symm _)
  let D : ScOperator h.sections (h.forms (ComplexAlong.of J h.smooth)) :=
    R'.comp (T.comp ((C.op h').comp S))
  have hD0 : ∀ v, D 0 v = R' 0 (T 0 (C.op h' 0 (S 0 v))) := fun v => rfl
  refine ⟨D, isScFredholm_of_conj (C.isScFredholm h') (S := S) (S' := S') (R := T'.comp R)
    (R' := R'.comp T) hSS hSS' (fun y => ?_) (fun y => ?_) (fun x => ?_), fun v => ?_,
    fun χ hχ n η hη => ?_⟩
  · exact (congrArg (R' 0) (hTT' (R 0 y))).trans (hRR y)
  · exact (congrArg (T' 0) (hRR' (T 0 y))).trans (hTT y)
  · exact (congrArg (T' 0) (hRR' (T 0 (C.op h' 0 (S 0 x))))).trans (hTT _)
  · refine hinjF _ _ ?_
    rw [shiftForm_crDer hi, ← hC, ← hR, hD0]
    refine (congrArg (h'.form ((ComplexAlong.of J hu).overJ κ)) (hRR' _)).trans ?_
    refine (hT _).trans (congrArg Φ.mapForm ((C.op_spec h' _).trans ?_))
    rw [hS]
  · have h1 := Φ.formClass_mapForm hu.continuous hu.continuous
      (C.formClass_comm h' hχ ((secClass_withJ hκ).2 hη))
    refine (formClass_shiftForm_iff (JJ := ComplexAlong.of J hu) hu hinj hκ fun y _ v => ?_).1 ?_
    · change crDer u J L κ k _ y (X.j.J y v) - χ y • crDer u J L κ k η y (X.j.J y v) =
        -(J.J (u y) (crDer u J L κ k _ y v - χ y • crDer u J L κ k η y v))
      rw [crDer_anti, crDer_anti, map_sub, map_smul]
      module
    · convert h1 using 1
      funext y; ext v
      have e1 := fun η => congrArg (fun T : E2 →L[ℝ] E => T v) (congrFun (shiftForm_crDer
        (u := u) (J := J) (L := L) (k := k) hi η) y)
      have e2 := fun η => congrArg (fun T : E2 →L[ℝ] E => T v) (congrFun (hC η) y)
      change crDer u J L κ k _ y (shiftJ X.j κ y v) - χ y • crDer u J L κ k η y (shiftJ X.j κ y v) =
        Φ.T y (C.toFun _ y v - χ y • C.toFun η y v)
      rw [map_sub, map_smul]
      exact congrArg₂ (· - ·) ((e1 _).trans (e2 _).symm)
        (congrArg (χ y • ·) ((e1 _).trans (e2 _).symm))

end Structure

end GWMemoir.General
