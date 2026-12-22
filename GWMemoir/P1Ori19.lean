import GWMemoir.P1Ori15
import Polyfold.Chapter12.OrientationBundleEp

/-!
# The complex orientation of `DET(f, x)` at one smooth point, and its invariance under morphisms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(p. 101: the linearizations of `∂̄_J` are complex linear up to an sc⁺-operator, which gives the
natural orientation); read through the 2021 book, Definition 6.2.1 (`Lin(f, x)`), Definition
6.6.2 (`Or_x^f`), Lemma 12.5.1 and Definition 12.5.4.

Let `x` be a smooth point, `T = T_xX` and `K = Y_x` in a chart at `x`, with complex structures
`J_T`, `J_K`.  The set `Lin(f, x)` is an affine space over the sc⁺-operators `T → K`.  So if some
`L ∈ Lin(f, x)` is complex linear up to an sc⁺-operator, the operator
`D = ½ (L - J_K L J_T)` is a complex linear member of `Lin(f, x)` (`p1oh_exists_cx`), and no
homotopy is needed.  The complex linear members form a convex set, and the complex orientations
`p1ordDet D` of their determinants are the values of one orientation of `DET(f, x)`:

* **`p1ohOr`**: the orientation; **`p1ohOr_apply`**: its value at every complex linear member of
  `Lin(f, x)` is the complex orientation (no choice of `D` enters);
* `p1ohOr_eq_iff`: an orientation is `p1ohOr` when it has the complex value at one such member;
* **`p1ohOr_orMor`**: a morphism `σ : x → x'` whose tangent map `Tσ` and fibre map `μ(σ, ·)` are
  complex linear carries the one orientation to the other;
* `P1ohCxStr E f R`: complex structures on `T_xX` and `Y_x` over a set `R` of points, with the
  linearizations complex linear up to sc⁺-operators and the morphisms complex linear;
  **`p1oh_exists_family`**: they give a family `o_x ∈ Or_x^f` with the complex values over `R`,
  invariant under the morphisms between points of `R`; `p1oh_family_unique`.

What these statements do not contain is the continuity of `x ↦ p1ohOr` in `x`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open Polyfold Polyfold.ChartPoint

noncomputable section

namespace GWMemoir

universe u v

/-- `p1orcDet_conj` for bounded operators: conjugation by complex linear isomorphisms preserves
the complex orientation of the determinant. -/
theorem p1oh_ordDet_conj {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {JE : E →L[ℝ] E} {JF : F →L[ℝ] F}
    {JE' : E' →L[ℝ] E'} {JF' : F' →L[ℝ] F'} (hJE : ∀ v, JE (JE v) = -v)
    (hJF : ∀ v, JF (JF v) = -v) (hJE' : ∀ v, JE' (JE' v) = -v) (hJF' : ∀ v, JF' (JF' v) = -v)
    {A : E ≃L[ℝ] E'} {Γ : F ≃L[ℝ] F'} {S : E →L[ℝ] F} {S' : E' →L[ℝ] F'} (h1 : S.IsFredholm)
    (h2 : S'.IsFredholm) (hS : ∀ v, S (JE v) = JF (S v)) (hS' : ∀ v, S' (JE' v) = JF' (S' v))
    (hA : ∀ v, A (JE v) = JE' (A v)) (hΓ : ∀ y, Γ (JF y) = JF' (Γ y))
    (h : ∀ v, S' (A v) = Γ (S v)) :
    haveI := h1.finite_ker
    haveI : FiniteDimensional ℝ (F ⧸ LinearMap.range (S : E →ₗ[ℝ] F)) := h1.finite_coker
    haveI := h2.finite_ker
    haveI : FiniteDimensional ℝ (F' ⧸ LinearMap.range (S' : E' →ₗ[ℝ] F')) := h2.finite_coker
    Module.Ray.map (conjDet A Γ h) (p1ordDet hJE hJF S hS) = p1ordDet hJE' hJF' S' hS' := by
  have := h1.finite_ker
  have : FiniteDimensional ℝ (F ⧸ LinearMap.range (S : E →ₗ[ℝ] F)) := h1.finite_coker
  have := h2.finite_ker
  have : FiniteDimensional ℝ (F' ⧸ LinearMap.range (S' : E' →ₗ[ℝ] F')) := h2.finite_coker
  exact p1orcDet_conj (JE := (JE : E →ₗ[ℝ] E)) (JF := (JF : F →ₗ[ℝ] F))
    (JE' := (JE' : E' →ₗ[ℝ] E')) (JF' := (JF' : F' →ₗ[ℝ] F')) A Γ hA hΓ hS hS' h (p1ord_sq hJE)
    (p1ord_sq hJF) (p1ord_sq hJE') (p1ord_sq hJF')

/-- The complex orientation `p1ordDet` of the determinant of a Fredholm operator. -/
def p1ohDet {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {JE : E →L[ℝ] E} {JF : F →L[ℝ] F} (hJE : ∀ v, JE (JE v) = -v)
    (hJF : ∀ v, JF (JF v) = -v) {S : E →L[ℝ] F} (h1 : S.IsFredholm)
    (hS : ∀ v, S (JE v) = JF (S v)) : Module.Ray ℝ (fredholmDet S) :=
  haveI := h1.finite_ker
  haveI : FiniteDimensional ℝ (F ⧸ LinearMap.range (S : E →ₗ[ℝ] F)) := h1.finite_coker
  p1ordDet hJE hJF S hS

/-- **The conjugate `o.conj` of an orientation with the complex value at `S` has the complex value
at the conjugate operator `S'`.** -/
theorem p1oh_conj_value {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup F']
    [NormedSpace ℝ F'] [CompleteSpace F'] {JE : E →L[ℝ] E} {JF : F →L[ℝ] F}
    {JE' : E' →L[ℝ] E'} {JF' : F' →L[ℝ] F'} (hJE : ∀ v, JE (JE v) = -v)
    (hJF : ∀ v, JF (JF v) = -v) (hJE' : ∀ v, JE' (JE' v) = -v) (hJF' : ∀ v, JF' (JF' v) = -v)
    {A : E ≃L[ℝ] E'} {Γ : F ≃L[ℝ] F'} {C : Set (E →L[ℝ] F)} {C' : Set (E' →L[ℝ] F')}
    {hC : ∀ T ∈ C, T.IsFredholm} {hC' : ∀ T ∈ C', T.IsFredholm}
    (hmem : ∀ S' ∈ C', ((Γ.symm : F' →L[ℝ] F) ∘L S' ∘L (A : E →L[ℝ] E')) ∈ C)
    (o : LineOrientation (DetOn C hC)) {S : E →L[ℝ] F} {S' : E' →L[ℝ] F'} (hSC : S ∈ C)
    (hSC' : S' ∈ C') (hS : ∀ v, S (JE v) = JF (S v)) (hS' : ∀ v, S' (JE' v) = JF' (S' v))
    (hA : ∀ v, A (JE v) = JE' (A v)) (hΓ : ∀ y, Γ (JF y) = JF' (Γ y))
    (h : ∀ v, S' (A v) = Γ (S v)) (ho : o ⟨S, hSC⟩ = p1ohDet hJE hJF (hC S hSC) hS) :
    o.conj (hC' := hC') A Γ hmem ⟨S', hSC'⟩ = p1ohDet hJE' hJF' (hC' S' hSC') hS' := by
  have e := LineOrientation.conj_apply (hC := hC) (hC' := hC') A Γ hmem o hSC hSC' h
  have e' := p1oh_ordDet_conj hJE hJF hJE' hJF' (hC S hSC) (hC' S' hSC') hS hS' hA hΓ h
  have e'' := congrArg (Module.Ray.map (conjDet A Γ h)) ho
  exact e.trans (e''.trans e')

/-! ## 1. At one chart point -/

section Point

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y} {x : X} (p : ChartPoint B x)

/-- `Lin(f, x)` is closed under adding sc⁺-operators. -/
theorem p1oh_mem_linSet_add {L a : ↥p.T →L[ℝ] ↥p.K} (hL : L ∈ p.linSet f)
    (ha : p.IsScPlusOp a) : L + a ∈ p.linSet f := by
  obtain ⟨s, hs, hz, b, hb, hv⟩ := hL
  refine ⟨s, hs, hz, b + a, hb.add ha, fun v => ?_⟩
  simp only [add_apply, Submodule.coe_add, hv]
  abel

variable {JT : ↥p.T →L[ℝ] ↥p.T} {JK : ↥p.K →L[ℝ] ↥p.K}

/-- **A complex linear member of `Lin(f, x)`**: if `L ∈ Lin(f, x)` is complex linear up to an
sc⁺-operator, in the form that `L + J_K L J_T` is an sc⁺-operator (this is
`J_K (L J_T - J_K L)`), then `½ (L - J_K L J_T)` belongs to `Lin(f, x)` and commutes with the
complex structures. -/
theorem p1oh_exists_cx (hJT : ∀ v, JT (JT v) = -v) (hJK : ∀ k, JK (JK k) = -k)
    {L : ↥p.T →L[ℝ] ↥p.K} (hL : L ∈ p.linSet f) (ha : p.IsScPlusOp (L + JK ∘L L ∘L JT)) :
    ∃ D ∈ p.linSet f, ∀ v, D (JT v) = JK (D v) := by
  refine ⟨L + (-(1 / 2 : ℝ)) • (L + JK ∘L L ∘L JT), p1oh_mem_linSet_add p hL (ha.smul _),
    fun v => ?_⟩
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, map_add, map_smul, hJT, hJK,
    map_neg]
  module

/-- Conversely a complex linear member is one up to the sc⁺-operator `0`. -/
theorem p1oh_scPlus_of_cx (hx : x ∈ PX.smoothSet) (hJK : ∀ k, JK (JK k) = -k)
    {D : ↥p.T →L[ℝ] ↥p.K} (hDJ : ∀ v, D (JT v) = JK (D v)) :
    p.IsScPlusOp (D + JK ∘L D ∘L JT) := by
  have : D + JK ∘L D ∘L JT = 0 := ContinuousLinearMap.ext fun v => by
    simp [hDJ, hJK]
  rw [this]
  exact p.isScPlusOp_zero hx

variable (f JT JK) in
/-- **The complex linear members of `Lin(f, x)`**. -/
def p1ohCx : Set (↥p.T →L[ℝ] ↥p.K) := {D | D ∈ p.linSet f ∧ ∀ v, D (JT v) = JK (D v)}

theorem p1ohCx_convex (hf : B.IsScFredholmSection f) : Convex ℝ (p1ohCx f p JT JK) := by
  intro D₁ h₁ D₂ h₂ s t hs ht hst
  refine ⟨p.convex_linSet hf h₁.1 h₂.1 hs ht hst, fun v => ?_⟩
  simp only [add_apply, smul_apply, h₁.2, h₂.2, map_add, map_smul]

variable (hf : B.IsScFredholmSection f) (hJT : ∀ v, JT (JT v) = -v) (hJK : ∀ k, JK (JK k) = -k)

/-- The complex orientation of `det(D)`, for `D ∈ Lin(f, x)` complex linear. -/
def p1ohRay {D : ↥p.T →L[ℝ] ↥p.K} (hD : D ∈ p.linSet f) (hDJ : ∀ v, D (JT v) = JK (D v)) :
    Module.Ray ℝ (fredholmDet D) :=
  p1ohDet hJT hJK (p.isFredholm_of_mem_linSet hf D hD) hDJ

/-- **An orientation of `DET(f, x)` with the complex value at one complex linear member of
`Lin(f, x)` has the complex value at all of them** (these members form a convex set). -/
theorem p1oh_value_of_value (o : p.Or f hf) {D D' : ↥p.T →L[ℝ] ↥p.K} (hD : D ∈ p.linSet f)
    (hDJ : ∀ v, D (JT v) = JK (D v)) (hD' : D' ∈ p.linSet f) (hDJ' : ∀ v, D' (JT v) = JK (D' v))
    (h : o ⟨D, hD⟩ = p1ohRay p hf hJT hJK hD hDJ) :
    o ⟨D', hD'⟩ = p1ohRay p hf hJT hJK hD' hDJ' := by
  have hC : ∀ S ∈ p1ohCx f p JT JK, S.IsFredholm := fun S hS =>
    p.isFredholm_of_mem_linSet hf S hS.1
  have hmem : ∀ S' ∈ p1ohCx f p JT JK,
      (((ContinuousLinearEquiv.refl ℝ ↥p.K).symm : ↥p.K →L[ℝ] ↥p.K) ∘L S' ∘L
        ((ContinuousLinearEquiv.refl ℝ ↥p.T : ↥p.T ≃L[ℝ] ↥p.T) : ↥p.T →L[ℝ] ↥p.T)) ∈
          p.linSet f := fun S' hS' => hS'.1
  have hv : ∀ b : p1ohCx f p JT JK, o.conj (hC' := hC) (ContinuousLinearEquiv.refl ℝ ↥p.T)
      (ContinuousLinearEquiv.refl ℝ ↥p.K) hmem b = o ⟨b.1, b.2.1⟩ := by
    intro b
    have hb : ∀ v, (fredholmIncl hC b).1 (ContinuousLinearEquiv.refl ℝ ↥p.T v) =
        ContinuousLinearEquiv.refl ℝ ↥p.K
          ((fredholmIncl (p.isFredholm_of_mem_linSet hf) ⟨b.1, b.2.1⟩).1 v) := fun _ => rfl
    rw [o.conj_apply_of_conj _ _ hmem ⟨b.1, b.2.1⟩ b hb]
    exact ray_map_eq_self _ (fun x => (DFunLike.congr_fun (conjDet_refl hb) x).trans
      (DFunLike.congr_fun (linDetEquivOfEq_self _ _) x)) _
  have : PreconnectedSpace (p1ohCx f p JT JK) :=
    Subtype.preconnectedSpace (p1ohCx_convex p hf).isPreconnected
  have key := LineOrientation.eq_of_apply_eq
    (o' := p1ordLineOri hJT hJK (p1ohCx f p JT JK) hC fun S hS => hS.2) ⟨D, hD, hDJ⟩
    ((hv _).trans h)
  exact (hv ⟨D', hD', hDJ'⟩).symm.trans (congrArg (fun q => q ⟨D', hD', hDJ'⟩) key)

/-- **The complex orientation of `DET(f, x)`**, for complex structures `J_T`, `J_K` of `T_xX`,
`Y_x` for which `Lin(f, x)` has a complex linear member. -/
def p1ohOr (h : ∃ D ∈ p.linSet f, ∀ v, D (JT v) = JK (D v)) : p.Or f hf :=
  (p.orEquivRay hf h.choose_spec.1).symm (p1ohRay p hf hJT hJK h.choose_spec.1 h.choose_spec.2)

/-- **The value of `p1ohOr` at every complex linear `D ∈ Lin(f, x)` is the complex orientation
of `det(D)`.** -/
theorem p1ohOr_apply (h : ∃ D ∈ p.linSet f, ∀ v, D (JT v) = JK (D v)) {D : ↥p.T →L[ℝ] ↥p.K}
    (hD : D ∈ p.linSet f) (hDJ : ∀ v, D (JT v) = JK (D v)) :
    p1ohOr p hf hJT hJK h ⟨D, hD⟩ = p1ohRay p hf hJT hJK hD hDJ :=
  p1oh_value_of_value p hf hJT hJK _ h.choose_spec.1 h.choose_spec.2 hD hDJ
    ((p.orEquivRay hf h.choose_spec.1).apply_symm_apply _)

/-- **An orientation is `p1ohOr` exactly when it has the complex value at one complex linear
member of `Lin(f, x)`.** -/
theorem p1ohOr_eq_iff (h : ∃ D ∈ p.linSet f, ∀ v, D (JT v) = JK (D v)) {D : ↥p.T →L[ℝ] ↥p.K}
    (hD : D ∈ p.linSet f) (hDJ : ∀ v, D (JT v) = JK (D v)) (o : p.Or f hf) :
    o = p1ohOr p hf hJT hJK h ↔ o ⟨D, hD⟩ = p1ohRay p hf hJT hJK hD hDJ := by
  rw [← p1ohOr_apply p hf hJT hJK h hD hDJ]
  exact ⟨fun e => by rw [e], fun e => (p.orEquivRay hf hD).injective e⟩

/-- **Conjugation by complex linear isomorphisms carries `p1ohOr` to `p1ohOr`.** -/
theorem p1ohOr_conj {x' : X} (p' : ChartPoint B x') {JT' : ↥p'.T →L[ℝ] ↥p'.T}
    {JK' : ↥p'.K →L[ℝ] ↥p'.K} (hJT' : ∀ v, JT' (JT' v) = -v) (hJK' : ∀ k, JK' (JK' k) = -k)
    {A : ↥p.T ≃L[ℝ] ↥p'.T} {Γ : ↥p.K ≃L[ℝ] ↥p'.K}
    (hA : ∀ v, A (JT v) = JT' (A v)) (hΓ : ∀ k, Γ (JK k) = JK' (Γ k))
    (hmem : ∀ S' ∈ p'.linSet f, ((Γ.symm : ↥p'.K →L[ℝ] ↥p.K) ∘L S' ∘L (A : ↥p.T →L[ℝ] ↥p'.T)) ∈
      p.linSet f)
    (h : ∃ D ∈ p.linSet f, ∀ v, D (JT v) = JK (D v))
    (h' : ∃ D ∈ p'.linSet f, ∀ v, D (JT' v) = JK' (D v)) :
    (p1ohOr p hf hJT hJK h).conj (hC' := p'.isFredholm_of_mem_linSet hf) A Γ hmem =
      p1ohOr p' hf hJT' hJK' h' := by
  obtain ⟨D', hD', hDJ'⟩ := id h'
  have hD := hmem D' hD'
  have hc : ∀ v, D' (A v) = Γ (((Γ.symm : ↥p'.K →L[ℝ] ↥p.K) ∘L D' ∘L
      (A : ↥p.T →L[ℝ] ↥p'.T)) v) := fun v => (Γ.apply_symm_apply _).symm
  have hDJ : ∀ v, ((Γ.symm : ↥p'.K →L[ℝ] ↥p.K) ∘L D' ∘L (A : ↥p.T →L[ℝ] ↥p'.T)) (JT v) =
      JK (((Γ.symm : ↥p'.K →L[ℝ] ↥p.K) ∘L D' ∘L (A : ↥p.T →L[ℝ] ↥p'.T)) v) := fun v => by
    apply Γ.injective
    rw [← hc, hA, hDJ', hc v, hΓ]
  refine (p1ohOr_eq_iff p' hf hJT' hJK' h' hD' hDJ' _).2 ?_
  exact p1oh_conj_value hJT hJK hJT' hJK' hmem _ hD hD' hDJ hDJ' hA hΓ hc
    (p1ohOr_apply p hf hJT hJK h hD hDJ)

end Point

/-! ## 2. Under the morphisms of an ep-groupoid -/

section Mor

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {W : Type u} [TopologicalSpace W] [T2Space W] [ParacompactSpace W] {P : W → Obj}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle X.PObj P}
  [ParacompactSpace (pullbackSpace P X.src)] (E : EpStrongBundle X B) {f : Obj → W}
  (hF : E.IsScFredholmSectionFunctor f) (hsec : B.HasScPlusSectionsThrough)

/-- **A morphism with complex linear tangent map and fibre map carries complex linear members of
`Lin(f, x)` to such members of `Lin(f, x')`.** -/
theorem p1oh_linMor_cx (σ : Mor) {x x' : Obj} (hx : X.src σ = x) (hx' : X.tgt σ = x')
    (hs : x ∈ X.PObj.smoothSet) (hs' : x' ∈ X.PObj.smoothSet)
    {JT : ↥(orPt B x hs).T →L[ℝ] ↥(orPt B x hs).T} {JK : ↥(orPt B x hs).K →L[ℝ] ↥(orPt B x hs).K}
    {JT' : ↥(orPt B x' hs').T →L[ℝ] ↥(orPt B x' hs').T}
    {JK' : ↥(orPt B x' hs').K →L[ℝ] ↥(orPt B x' hs').K}
    (hT : ∀ v, E.morTx σ hx hx' hs hs' (JT v) = JT' (E.morTx σ hx hx' hs hs' v))
    (hK : ∀ k, E.morKx σ hx hx' hs hs' (JK k) = JK' (E.morKx σ hx hx' hs hs' k))
    {D : ↥(orPt B x hs).T →L[ℝ] ↥(orPt B x hs).K} (hDJ : ∀ v, D (JT v) = JK (D v)) :
    ∀ v, E.linMor σ hx hx' hs hs' D (JT' v) = JK' (E.linMor σ hx hx' hs hs' D v) := by
  intro v
  have h1 : (E.morTx σ hx hx' hs hs').symm (JT' v) = JT ((E.morTx σ hx hx' hs hs').symm v) := by
    rw [ContinuousLinearEquiv.symm_apply_eq, hT, ContinuousLinearEquiv.apply_symm_apply]
  rw [EpStrongBundle.linMor_apply, EpStrongBundle.linMor_apply, h1, hDJ, hK]

/-- **Invariance of the complex orientation** (Definition 12.5.4 at one morphism): if `Tσ` and
`μ(σ, ·)` are complex linear, `σ_*` carries the complex orientation of `DET(f, x)` to that of
`DET(f, x')`. -/
theorem p1ohOr_orMor (σ : Mor) {x x' : Obj} (hx : X.src σ = x) (hx' : X.tgt σ = x')
    (hs : x ∈ X.PObj.smoothSet) (hs' : x' ∈ X.PObj.smoothSet)
    {JT : ↥(orPt B x hs).T →L[ℝ] ↥(orPt B x hs).T} {JK : ↥(orPt B x hs).K →L[ℝ] ↥(orPt B x hs).K}
    {JT' : ↥(orPt B x' hs').T →L[ℝ] ↥(orPt B x' hs').T}
    {JK' : ↥(orPt B x' hs').K →L[ℝ] ↥(orPt B x' hs').K}
    (hJT : ∀ v, JT (JT v) = -v) (hJK : ∀ k, JK (JK k) = -k)
    (hJT' : ∀ v, JT' (JT' v) = -v) (hJK' : ∀ k, JK' (JK' k) = -k)
    (hT : ∀ v, E.morTx σ hx hx' hs hs' (JT v) = JT' (E.morTx σ hx hx' hs hs' v))
    (hK : ∀ k, E.morKx σ hx hx' hs hs' (JK k) = JK' (E.morKx σ hx hx' hs hs' k))
    (h : ∃ D ∈ (orPt B x hs).linSet f, ∀ v, D (JT v) = JK (D v))
    (h' : ∃ D ∈ (orPt B x' hs').linSet f, ∀ v, D (JT' v) = JK' (D v)) :
    E.orMor hF hsec σ hx hx' hs hs' (p1ohOr (orPt B x hs) hF.2 hJT hJK h) =
      p1ohOr (orPt B x' hs') hF.2 hJT' hJK' h' := by
  exact (E.orMor_apply hF hsec σ hx hx' hs hs' _).trans
    (p1ohOr_conj (orPt B x hs) hF.2 hJT hJK (orPt B x' hs') hJT' hJK' hT hK
      (E.morTx_mem hF hsec σ hx hx' hs hs') h h')

end Mor

/-! ## 3. Over a set of points -/

section Family

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {W : Type u} [TopologicalSpace W] [T2Space W] [ParacompactSpace W] {P : W → Obj}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle X.PObj P}
  [ParacompactSpace (pullbackSpace P X.src)] (E : EpStrongBundle X B) {f : Obj → W}
  (hF : E.IsScFredholmSectionFunctor f) (hsec : B.HasScPlusSectionsThrough)

/-- **Complex structures on `T_xX` and `Y_x` for the smooth points `x` of a set `R`**: `J_T(x)² =
-1`, `J_K(x)² = -1`; some linearization of `f` at `x` is complex linear up to an sc⁺-operator;
the morphisms between points of `R` have complex linear tangent maps and fibre maps. -/
structure P1ohCxStr (f : Obj → W) (R : Set Obj) where
  /-- The complex structure of `T_xX`. -/
  JT : ∀ x (hs : x ∈ X.PObj.smoothSet), ↥(orPt B x hs).T →L[ℝ] ↥(orPt B x hs).T
  /-- The complex structure of the fibre `Y_x`. -/
  JK : ∀ x (hs : x ∈ X.PObj.smoothSet), ↥(orPt B x hs).K →L[ℝ] ↥(orPt B x hs).K
  JT_sq : ∀ x hs, x ∈ R → ∀ v, JT x hs (JT x hs v) = -v
  JK_sq : ∀ x hs, x ∈ R → ∀ k, JK x hs (JK x hs k) = -k
  lin : ∀ x hs, x ∈ R → ∃ L ∈ (orPt B x hs).linSet f,
    (orPt B x hs).IsScPlusOp (L + JK x hs ∘L L ∘L JT x hs)
  morT : ∀ (σ : Mor) {x x' : Obj} (hx : X.src σ = x) (hx' : X.tgt σ = x') hs hs', x ∈ R → x' ∈ R →
    ∀ v, E.morTx σ hx hx' hs hs' (JT x hs v) = JT x' hs' (E.morTx σ hx hx' hs hs' v)
  morK : ∀ (σ : Mor) {x x' : Obj} (hx : X.src σ = x) (hx' : X.tgt σ = x') hs hs', x ∈ R → x' ∈ R →
    ∀ k, E.morKx σ hx hx' hs hs' (JK x hs k) = JK x' hs' (E.morKx σ hx hx' hs hs' k)

variable {E} {R : Set Obj} (J : P1ohCxStr E f R)

/-- **The complex orientations over `R`**: for complex structures `J` over `R` there is a family
`o_x ∈ Or_x^f`, whose value at every complex linear member of `Lin(f, x)`, `x ∈ R`, is the
complex orientation, and which is invariant under the morphisms between points of `R`.  Over `R`
it is the only family with these values (`p1oh_family_unique`). -/
theorem p1oh_exists_family :
    ∃ o : ∀ x (hs : x ∈ X.PObj.smoothSet), Orx f hF.2 x hs,
      (∀ x hs (hx : x ∈ R) (D : ↥(orPt B x hs).T →L[ℝ] ↥(orPt B x hs).K)
        (hD : D ∈ (orPt B x hs).linSet f) (hDJ : ∀ v, D (J.JT x hs v) = J.JK x hs (D v)),
        o x hs ⟨D, hD⟩ =
          p1ohRay (orPt B x hs) hF.2 (J.JT_sq x hs hx) (J.JK_sq x hs hx) hD hDJ) ∧
      ∀ (σ : Mor) {x x' : Obj} (hx : X.src σ = x) (hx' : X.tgt σ = x') hs hs', x ∈ R → x' ∈ R →
        E.orMor hF hsec σ hx hx' hs hs' (o x hs) = o x' hs' := by
  have hD : ∀ x hs, x ∈ R → ∃ D ∈ (orPt B x hs).linSet f, ∀ v,
      D (J.JT x hs v) = J.JK x hs (D v) := fun x hs hx => by
    obtain ⟨L, hL, ha⟩ := J.lin x hs hx
    exact p1oh_exists_cx (orPt B x hs) (J.JT_sq x hs hx) (J.JK_sq x hs hx) hL ha
  have hN : ∀ x (hs : x ∈ X.PObj.smoothSet), Nonempty (Orx f hF.2 x hs) := fun x hs =>
    ⟨(exists_two_orx hF.2 hs hsec).choose⟩
  have hO : ∀ x (hs : x ∈ X.PObj.smoothSet), ∃ q : Orx f hF.2 x hs, ∀ hx : x ∈ R,
      q = p1ohOr (orPt B x hs) hF.2 (J.JT_sq x hs hx) (J.JK_sq x hs hx) (hD x hs hx) := by
    intro x hs
    by_cases hx : x ∈ R
    · exact ⟨p1ohOr (orPt B x hs) hF.2 (J.JT_sq x hs hx) (J.JK_sq x hs hx) (hD x hs hx),
        fun _ => rfl⟩
    · exact ⟨(hN x hs).some, fun h => absurd h hx⟩
  choose o ho using hO
  refine ⟨o, fun x hs hx D hDm hDJ => ?_, fun σ x x' hx hx' hs hs' hxR hx'R => ?_⟩
  · exact (congrArg (fun q : Orx f hF.2 x hs => q ⟨D, hDm⟩) (ho x hs hx)).trans
      (p1ohOr_apply (orPt B x hs) hF.2 _ _ (hD x hs hx) hDm hDJ)
  · exact (congrArg (E.orMor hF hsec σ hx hx' hs hs') (ho x hs hxR)).trans
      ((p1ohOr_orMor E hF hsec σ hx hx' hs hs' _ _ _ _ (J.morT σ hx hx' hs hs' hxR hx'R)
        (J.morK σ hx hx' hs hs' hxR hx'R) (hD x hs hxR) (hD x' hs' hx'R)).trans
          (ho x' hs' hx'R).symm)

/-- **Uniqueness**: two families with the complex values over `R` agree over `R`. -/
theorem p1oh_family_unique {o o' : ∀ x (hs : x ∈ X.PObj.smoothSet), Orx f hF.2 x hs} {x : Obj}
    (hs : x ∈ X.PObj.smoothSet) (hx : x ∈ R)
    (h : ∀ (D : ↥(orPt B x hs).T →L[ℝ] ↥(orPt B x hs).K) (hD : D ∈ (orPt B x hs).linSet f)
      (hDJ : ∀ v, D (J.JT x hs v) = J.JK x hs (D v)), o x hs ⟨D, hD⟩ =
        p1ohRay (orPt B x hs) hF.2 (J.JT_sq x hs hx) (J.JK_sq x hs hx) hD hDJ)
    (h' : ∀ (D : ↥(orPt B x hs).T →L[ℝ] ↥(orPt B x hs).K) (hD : D ∈ (orPt B x hs).linSet f)
      (hDJ : ∀ v, D (J.JT x hs v) = J.JK x hs (D v)), o' x hs ⟨D, hD⟩ =
        p1ohRay (orPt B x hs) hF.2 (J.JT_sq x hs hx) (J.JK_sq x hs hx) hD hDJ) :
    o x hs = o' x hs := by
  obtain ⟨L, hL, ha⟩ := J.lin x hs hx
  have hD := p1oh_exists_cx (orPt B x hs) (J.JT_sq x hs hx) (J.JK_sq x hs hx) hL ha
  obtain ⟨D, hDm, hDJ⟩ := id hD
  exact ((p1ohOr_eq_iff (orPt B x hs) hF.2 _ _ hD hDm hDJ _).2 (h D hDm hDJ)).trans
    ((p1ohOr_eq_iff (orPt B x hs) hF.2 _ _ hD hDm hDJ _).2 (h' D hDm hDJ)).symm

end Family

end GWMemoir
