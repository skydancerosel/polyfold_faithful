import GWMemoir.General.LinearCRIndex
import GWMemoir.General.LinearCRLinearization
import GWMemoir.General.OrientationComplexChange

/-!
# The linearized Cauchy–Riemann operator is complex linear up to an sc⁺-operator

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 and Appendix 5.11
(the orientation of the determinant of the linearized Cauchy–Riemann operators), §4.3.

Let `u` be a smooth map on an arbitrary nodal surface and `𝒥` a complex structure on `u^*TQ` which agrees
at the nodal pairs.  It acts on the sections with matching values at the nodal pairs and on the
`(0, 1)`-forms along `u`, on every level.  For an operator `D` of Cauchy–Riemann type, in particular for
the linearization of `∂̄_J`, the operator `D' = ½ (D - 𝒥 D 𝒥)` is of the same type and complex linear, and
`D - D'` is an sc⁺-operator.  The operators `(1 - t) D + t D'` are of Cauchy–Riemann type, so they form a
path of sc-Fredholm operators; two complex linear operators are joined in the same way by complex linear
ones.  This defines the orientation of the determinant of `D`, independently of the choices.

* `ComplexAlong.IsMatched`, `ComplexAlong.rotation`: the multiplication by `𝒥` as an automorphism of the
  complex bundle;
* `CROperator.combine`: `(1 - t) D + t D'`; `CROperator.conj`: `-𝒥 D 𝒥`; **`CROperator.complexPart`**;
* `IsCentre.jSec`, `IsCentre.jForm`: the complex structures as sc-operators, `jSec_sq`, `jForm_sq`;
* **`CROperator.complexPart_op`**: `D' ∘ 𝒥 = 𝒥 ∘ D'` on the sc-Banach spaces of sections and forms;
* **`CROperator.exists_scPlus_sub`**: two operators for the same `𝒥` differ by an sc⁺-operator;
* **`CROperator.exists_scPlus_conj`**: `D + 𝒥 D 𝒥` is an sc⁺-operator;
* `isScPlusOp_of_eqOn`, **`isScPlusOp_conj_of_subspace`**: the same property for a member of `Lin(f, x)`
  follows from the property on an invariant subspace with a finite-dimensional smooth complement.  This
  accounts for the parameters `(a, v)` and the linear constraints at the points of the stabilization.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module
open Polyfold

noncomputable section

namespace GWMemoir.General

/-! ## 1. Operators which raise the level -/

/-- **An sc-operator which raises the level by one is an sc⁺-operator.** -/
theorem exists_scPlus_of_raise {E F : ScBanach} (K : ScOperator E F)
    (hK : ∀ n (x : E n), K 0 (E.toBase n x) ∈ range (F.toBase (n + 1))) :
    ∃ S : ScPlus E F, ∀ v, S.toScOperator 0 v = K 0 v := by
  have key : ∀ n, ∃ T : E n →L[ℝ] F (n + 1), ∀ x, F.toBase (n + 1) (T x) = K 0 (E.toBase n x) :=
    fun n => exists_clm_of_relation (E := E n) (F := F (n + 1))
      (fun x y => F.toBase (n + 1) y = K 0 (E.toBase n x)) (fun x => hK n x)
      (fun x y y' h1 h2 => F.toBase_injective (n + 1) (h1.trans h2.symm))
      (fun x x' y y' h1 h2 => by rw [map_add, map_add, map_add, h1, h2])
      (fun c x y h1 => by rw [map_smul, map_smul, map_smul, h1])
      fun x y a b h1 h2 h3 => tendsto_nhds_unique
        (((F.toBase (n + 1)).continuous.tendsto b).comp h3)
        (((((K 0).continuous.comp (E.toBase n).continuous).tendsto a).comp h2).congr
          fun i => (h1 i).symm)
  choose T hT using key
  refine ⟨⟨T, fun n x => F.toBase_injective (n + 1) ?_⟩, fun v => hT 0 v⟩
  refine (hT (n + 1) x).trans (Eq.trans ?_ (hT n _).symm)
  rfl

/-! ## 2. Convex combinations and the complex linear part -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {JJ : ComplexAlong (E := E) u}

/-- `𝒥` agrees at the two points of every nodal pair. -/
def ComplexAlong.IsMatched (JJ : ComplexAlong (E := E) u) : Prop :=
  ∀ x y, s(x, y) ∈ X.nodes → JJ.J x = JJ.J y

/-- The complex structure `J ∘ u` agrees at the nodal pairs when `u` does. -/
lemma ComplexAlong.isMatched_of (J : AlmostComplexStructure E Q)
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (h : ∀ x y, s(x, y) ∈ X.nodes → u x = u y) :
    (ComplexAlong.of J hu).IsMatched := fun x y hxy => congrArg J.J (h x y hxy)

/-- **The multiplication by `𝒥`** as an automorphism of the complex bundle `u^*TQ`. -/
def ComplexAlong.rotation (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hm : JJ.IsMatched) :
    BundleIso JJ JJ where
  T := JJ.J
  Ti y := -JJ.J y
  left_inv y v := by rw [neg_apply, JJ.sq, neg_neg]
  right_inv y v := by rw [neg_apply, map_neg, JJ.sq, neg_neg]
  comm _ _ := rfl
  smooth y ψ hψ hy ψ' hψ' hy' := by
    refine (((BundleIso.refl hu JJ).smooth y ψ hψ hy ψ' hψ' hy').clm_comp
      (JJ.smooth y ψ hψ hy)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_source hu.continuous hy] with z hz using
      homRead_comp (u := u) (u' := u) (u'' := u) (T := JJ.J) (ψ := ψ) (ψ'' := ψ')
        (T' := fun _ => ContinuousLinearMap.id ℝ E) hψ hz
  smooth_inv y ψ hψ hy ψ' hψ' hy' := by
    refine (((BundleIso.refl hu JJ).smooth y ψ' hψ' hy' ψ hψ hy).clm_comp
      (JJ.smooth y ψ' hψ' hy')).neg.congr_of_eventuallyEq ?_
    filter_upwards [eventually_source hu.continuous hy'] with z hz
    have h := homRead_comp (u := u) (u' := u) (u'' := u) (T := JJ.J) (ψ := ψ') (ψ'' := ψ)
      (T' := fun _ => ContinuousLinearMap.id ℝ E) hψ' hz
    refine Eq.trans ?_ (congrArg Neg.neg h)
    ext v
    simp only [homRead, ContinuousLinearMap.comp_apply, neg_apply, map_neg,
      ContinuousLinearMap.id_apply]
  matching x y h := hm x y h

namespace CROperator

/-- **The convex combination `(1 - t) D + t D'`** of two operators of Cauchy–Riemann type. -/
def combine (D D' : CROperator JJ) (t : ℝ) : CROperator JJ where
  toFun η := (1 - t) • D.toFun η + t • D'.toFun η
  anti η y hy v := by
    simp only [Pi.add_apply, Pi.smul_apply, add_apply, smul_apply, D.anti η y hy v,
      D'.anti η y hy v, _root_.map_add, _root_.map_smul]
    module
  node η y hy := by
    simp only [Pi.add_apply, Pi.smul_apply, D.node η y hy, D'.node η y hy, smul_zero, add_zero]
  formula κ hκ ψ hψ himg := by
    obtain ⟨B, hB, hD⟩ := D.formula κ hκ ψ hψ himg
    obtain ⟨B', hB', hD'⟩ := D'.formula κ hκ ψ hψ himg
    refine ⟨fun y => (1 - t) • B y + t • B' y, fun y hy => ?_, fun η y hy hyn hη => ?_⟩
    · filter_upwards [hB y hy, hB' y hy] with z h1 h2
      have h7 : ∀ c : ℝ, ContDiff ℝ ∞ fun L : E →L[ℝ] E => c • L := fun c => contDiff_const_smul _
      exact ((h7 (1 - t)).contMDiff.contMDiffAt.comp z h1).add ((h7 t).contMDiff.contMDiffAt.comp z h2)
    · have e : formRead u κ ψ ((1 - t) • D.toFun η + t • D'.toFun η) y =
          (1 - t) • formRead u κ ψ (D.toFun η) y + t • formRead u κ ψ (D'.toFun η) y := by
        simp only [formRead, Pi.add_apply, Pi.smul_apply, add_apply, smul_apply, _root_.map_add,
          _root_.map_smul]
      rw [e, hD η y hy hyn hη, hD' η y hy hyn hη]
      simp only [add_apply, smul_apply]
      module

/-- **The conjugate operator** `-𝒥 D 𝒥`. -/
def conj (D : CROperator JJ) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hm : JJ.IsMatched) :
    CROperator JJ := (ComplexAlong.rotation hu hm).transport hu.continuous hu.continuous D

lemma conj_apply (D : CROperator JJ) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hm : JJ.IsMatched)
    (η : Section E X) (y : X.S) :
    (D.conj hu hm).toFun η y = -(JJ.J y).comp (D.toFun (fun z => JJ.J z (η z)) y) :=
  ContinuousLinearMap.neg_comp _ _

/-- **The complex linear part** `½ (D - 𝒥 D 𝒥)`. -/
def complexPart (D : CROperator JJ) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hm : JJ.IsMatched) :
    CROperator JJ := D.combine (D.conj hu hm) (1 / 2)

end CROperator

/-! ## 3. The complex structures of the spaces of sections and forms -/

section Centre

variable {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ} (h : IsCentre A δ) (hm : JJ.IsMatched)

/-- **The complex structure `η ↦ 𝒥 η` of the space of sections**, on every level. -/
def IsCentre.jSec : ScOperator h.sections h.sections :=
  ((ComplexAlong.rotation h.smooth hm).exists_opSec h h).choose

/-- **The complex structure `ξ ↦ 𝒥 ∘ ξ` of the space of forms**, on every level. -/
def IsCentre.jForm : ScOperator (h.forms JJ) (h.forms JJ) :=
  ((ComplexAlong.rotation h.smooth hm).exists_opForm h h).choose

lemma IsCentre.sec_jSec (v : h.sections 0) (y : X.S) :
    h.sec (h.jSec hm 0 v) y = JJ.J y (h.sec v y) :=
  congrFun (((ComplexAlong.rotation h.smooth hm).exists_opSec h h).choose_spec v) y

lemma IsCentre.form_jForm (v : h.forms JJ 0) (y : X.S) :
    h.form JJ (h.jForm hm 0 v) y = (JJ.J y).comp (h.form JJ v y) :=
  congrFun (((ComplexAlong.rotation h.smooth hm).exists_opForm h h).choose_spec v) y

theorem IsCentre.jSec_sq (v : h.sections 0) : h.jSec hm 0 (h.jSec hm 0 v) = -v := by
  refine h.sec_injective (funext fun y => ?_)
  rw [h.sec_jSec, h.sec_jSec, map_neg]
  exact JJ.sq y _

theorem IsCentre.jForm_sq (v : h.forms JJ 0) : h.jForm hm 0 (h.jForm hm 0 v) = -v := by
  refine h.form_injective (funext fun y => ContinuousLinearMap.ext fun w => ?_)
  rw [h.form_jForm, h.form_jForm, map_neg]
  exact JJ.sq y _

namespace CROperator

variable (D D' : CROperator JJ)

/-- **`(1 - t) D + t D'`** on the sc-Banach spaces. -/
theorem combine_op (t : ℝ) (v : h.sections 0) :
    (D.combine D' t).op h 0 v = (1 - t) • D.op h 0 v + t • D'.op h 0 v := by
  refine h.form_injective ?_
  rw [_root_.map_add, _root_.map_smul, _root_.map_smul, op_spec, op_spec, op_spec]
  rfl

/-- **`-𝒥 D 𝒥`** on the sc-Banach spaces. -/
theorem conj_op (v : h.sections 0) : (D.conj h.smooth hm).op h 0 v =
    -h.jForm hm 0 (D.op h 0 (h.jSec hm 0 v)) := by
  refine h.form_injective (funext fun y => ?_)
  rw [_root_.map_neg, op_spec, conj_apply, Pi.neg_apply, h.form_jForm, op_spec]
  have e : (fun z => JJ.J z (h.sec v z) : Section E X) = h.sec (h.jSec hm 0 v) :=
    funext fun z => (h.sec_jSec hm v z).symm
  rw [e]

/-- `D' v = ½ (D v - 𝒥 D 𝒥 v)`. -/
theorem complexPart_op_apply (v : h.sections 0) : (D.complexPart h.smooth hm).op h 0 v =
    (1 / 2 : ℝ) • (D.op h 0 v - h.jForm hm 0 (D.op h 0 (h.jSec hm 0 v))) := by
  rw [complexPart, combine_op, conj_op]; module

/-- **The complex linear part is complex linear.** -/
theorem complexPart_op (v : h.sections 0) : (D.complexPart h.smooth hm).op h 0 (h.jSec hm 0 v) =
    h.jForm hm 0 ((D.complexPart h.smooth hm).op h 0 v) := by
  rw [complexPart_op_apply, complexPart_op_apply, h.jSec_sq, _root_.map_neg, _root_.map_neg, _root_.map_smul, _root_.map_sub,
    h.jForm_sq]
  module

/-- A complex linear operator is its complex linear part. -/
theorem complexPart_op_eq (hD : ∀ v, D.op h 0 (h.jSec hm 0 v) = h.jForm hm 0 (D.op h 0 v))
    (v : h.sections 0) : (D.complexPart h.smooth hm).op h 0 v = D.op h 0 v := by
  rw [complexPart_op_apply, hD, h.jForm_sq]; module

/-- **Convexity**: the combinations of two complex linear operators are complex linear. -/
theorem combine_op_linear (hD : ∀ v, D.op h 0 (h.jSec hm 0 v) = h.jForm hm 0 (D.op h 0 v))
    (hD' : ∀ v, D'.op h 0 (h.jSec hm 0 v) = h.jForm hm 0 (D'.op h 0 v)) (t : ℝ) (v : h.sections 0) :
    (D.combine D' t).op h 0 (h.jSec hm 0 v) = h.jForm hm 0 ((D.combine D' t).op h 0 v) := by
  rw [combine_op, combine_op, hD, hD', _root_.map_add, _root_.map_smul, _root_.map_smul]

/-- **The path `t ↦ (1 - t) D + t D'` is continuous for the operator norm**, and consists of
Fredholm operators of one index. -/
theorem continuous_combine_op : Continuous fun t : ℝ => (D.combine D' t).op h 0 := by
  have e : (fun t : ℝ => (D.combine D' t).op h 0) = fun t => (1 - t) • D.op h 0 + t • D'.op h 0 :=
    funext fun t => ContinuousLinearMap.ext fun v => D.combine_op h D' t v
  rw [e]
  fun_prop

theorem combine_isFredholm (t : ℝ) : ((D.combine D' t).op h 0).IsFredholm ∧
    fredholmIndex ((D.combine D' t).op h 0) = D.index h :=
  ⟨isFredholm _ h 0, D.index_eq (D.combine D' t) h⟩

/-- **Two operators of Cauchy–Riemann type for the same complex structure differ by an
sc⁺-operator.** -/
theorem exists_scPlus_sub : ∃ S : ScPlus h.sections (h.forms JJ), ∀ v,
    S.toScOperator 0 v = D'.op h 0 v - D.op h 0 v := by
  obtain ⟨S, hS⟩ := exists_scPlus_of_raise (E := h.sections) (F := h.forms JJ)
      ⟨fun n => D'.op h n - D.op h n, fun n x => by
        rw [sub_apply, sub_apply, _root_.map_sub, (D'.op h).incl_comm, (D.op h).incl_comm]⟩ fun n x => by
    change D'.op h 0 (h.sections.toBase n x) - D.op h 0 (h.sections.toBase n x) ∈ _
    rw [h.mem_forms_level, _root_.map_sub, op_spec, op_spec]
    have h1 := D.formClass_sub D' h (h.secClass_toBase x)
    rwa [show 2 + (n + 1) = 3 + n by omega]
  exact ⟨S, hS⟩

/-- **`D + 𝒥 D 𝒥` is an sc⁺-operator**: the operator `D` is complex linear up to an sc⁺-operator. -/
theorem exists_scPlus_conj : ∃ S : ScPlus h.sections (h.forms JJ), ∀ v,
    S.toScOperator 0 v = D.op h 0 v + h.jForm hm 0 (D.op h 0 (h.jSec hm 0 v)) := by
  obtain ⟨S, hS⟩ := exists_scPlus_sub h (D.conj h.smooth hm) D
  exact ⟨S, fun v => (hS v).trans (by rw [conj_op, sub_neg_eq_add])⟩

end CROperator

end Centre

/-! ## 4. The parameters and the linear constraints -/

section Constraints

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y} {x : X} (p : ChartPoint B x)

/-- An operator `T_x → Y_x` which maps smooth vectors to smooth vectors is an sc⁺-operator if it agrees
with one on a subspace with a finite-dimensional complement of smooth vectors. -/
theorem isScPlusOp_of_eqOn (hx : x ∈ PX.smoothSet) {a a₁ : ↥p.T →L[ℝ] ↥p.K} (h₁ : p.IsScPlusOp a₁)
    {Z : Submodule ℝ ↥p.T} (hZ : ∀ v ∈ Z, a v = a₁ v) (R : Submodule ℝ ↥p.T)
    [FiniteDimensional ℝ R] (hR : R ⊔ Z = ⊤)
    (hs : ∀ v ∈ R, ((a v - a₁ v : ↥p.K) : p.c.F 0) ∈ p.c.F.smooth) : p.IsScPlusOp a := by
  have h2 : p.IsScPlusOp (a - a₁) := by
    refine isScPlusOp_of_finite_range p hx (R.map ((a - a₁ : ↥p.T →L[ℝ] ↥p.K) : ↥p.T →ₗ[ℝ] ↥p.K))
      ?_ fun v => ?_
    · rintro _ ⟨r, hr, rfl⟩
      exact hs r hr
    · obtain ⟨r, hr, z, hz, rfl⟩ := Submodule.mem_sup.1 (hR ▸ Submodule.mem_top (x := v))
      refine ⟨r, hr, ?_⟩
      change (a - a₁) r = (a - a₁) (r + z)
      rw [map_add, sub_apply a a₁ z, hZ z hz, sub_self, add_zero]
  have h3 := h₁.add h2
  rwa [add_sub_cancel] at h3

/-- **Complex linearity up to sc⁺-operators from a subspace.**  Let `L ∈ Lin(f, x)`, let `J_T`, `J_K`
preserve smooth vectors, and let `Z ⊆ T_x` have a finite-dimensional complement of smooth vectors.  If
`L + J_K L J_T` agrees on `Z` with an sc⁺-operator, it is an sc⁺-operator. -/
theorem isScPlusOp_conj_of_subspace (hx : x ∈ PX.smoothSet) (hf : B.IsScFredholmSection f)
    {L : ↥p.T →L[ℝ] ↥p.K} (hL : L ∈ p.linSet f) {JT : ↥p.T →L[ℝ] ↥p.T} {JK : ↥p.K →L[ℝ] ↥p.K}
    (hJT : ∀ v ∈ smoothT p, JT v ∈ smoothT p)
    (hJK : ∀ k : ↥p.K, (k : p.c.F 0) ∈ p.c.F.smooth → (JK k : p.c.F 0) ∈ p.c.F.smooth)
    {a₁ : ↥p.T →L[ℝ] ↥p.K} (h₁ : p.IsScPlusOp a₁) {Z : Submodule ℝ ↥p.T}
    (hZ : ∀ v ∈ Z, L v + JK (L (JT v)) = a₁ v) (R : Submodule ℝ ↥p.T) [FiniteDimensional ℝ R]
    (hRs : R ≤ smoothT p) (hR : R ⊔ Z = ⊤) : p.IsScPlusOp (L + JK ∘L L ∘L JT) := by
  refine isScPlusOp_of_eqOn p hx h₁ hZ R hR fun v hv => ?_
  have h2 := mem_smooth_of_mem_linSet p hf hL (hRs hv)
  have h3 := hJK _ (mem_smooth_of_mem_linSet p hf hL (hJT v (hRs hv)))
  have h4 := mem_smooth_of_mem_linSet p hf (p1oh_mem_linSet_add p hL h₁) (hRs hv)
  have h5 : (a₁ v : p.c.F 0) ∈ p.c.F.smooth := by
    have e : (a₁ v : p.c.F 0) = ((L + a₁) v : ↥p.K) - (L v : ↥p.K) := by
      change _ = ((L v + a₁ v : ↥p.K) : p.c.F 0) - _
      rw [Submodule.coe_add, add_sub_cancel_left]
    rw [e]; exact Submodule.sub_mem _ h4 h2
  exact Submodule.sub_mem _ (Submodule.add_mem _ h2 h3) h5

end Constraints

end GWMemoir.General
