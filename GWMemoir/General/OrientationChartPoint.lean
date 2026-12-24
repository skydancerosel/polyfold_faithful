import GWMemoir.General.OrientationOperatorBall

/-!
# Complex structures at a smooth point, read in chart points

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179 (2017), Appendix 5.11; Hofer, Wysocki, Zehnder, *Polyfold and Fredholm Theory* (2021),
Definition 6.2.1, §12.5.

At a smooth point `x` of the base of a strong bundle, complex structures `J_T` of `T_x` and `J_K` of the fibre
`Y_x` are adapted to a section `f` if `J_T` maps smooth vectors to smooth vectors and some linearization `L` of
`f` satisfies `L + J_K L J_T = ` an sc⁺-operator.

* `IsPointComplex`: this property, for a chart point;
* `IsPointComplex.transfer`: it does not depend on the chart point;
* **`isPointComplex_of_full`**: it is a property of the operators `E₀ → F₀` in a chart with full fibres;
* `IsPointComplex.morT`, **`IsPointComplex.morTx`**: it is carried along local strong bundle isomorphisms, and along
  the morphisms of an ep-groupoid with a strong bundle.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Filter
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint

noncomputable section

namespace GWMemoir.General

open GWMemoir

universe u v

/-- An sc-operator maps smooth points to smooth points. -/
theorem mem_smooth_of_isScOperator {E F : ScBanach} {A : E 0 →L[ℝ] F 0} (hA : IsScOperator A) {v : E 0}
    (hv : v ∈ E.smooth) : A v ∈ F.smooth := by
  refine F.mem_smooth_iff.2 fun m => ?_
  obtain ⟨y, rfl⟩ := E.mem_smooth_iff.1 hv m
  obtain ⟨Am, h⟩ := hA m
  exact ⟨Am y, (h y)⟩

section Point

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y} {x : X}

/-- **Complex structures `J_T`, `J_K` of `T_x` and `Y_x` which are adapted to `f`**: `J_T` preserves the smooth
vectors, and `L + J_K L J_T` is an sc⁺-operator for some `L ∈ Lin(f, x)`. -/
structure IsPointComplex (f : X → Y) (p : ChartPoint B x) (JT : ↥p.T →L[ℝ] ↥p.T) (JK : ↥p.K →L[ℝ] ↥p.K) :
    Prop where
  T_sq : ∀ v, JT (JT v) = -v
  K_sq : ∀ k, JK (JK k) = -k
  smooth : ∀ v ∈ smoothT p, JT v ∈ smoothT p
  lin : ∃ L ∈ p.linSet f, p.IsScPlusOp (L + JK ∘L L ∘L JT)

/-- The change of the chart point preserves the smooth vectors. -/
theorem transferT_mem_smoothT (hx : x ∈ PX.smoothSet) (p p' : ChartPoint B x) {v : ↥p.T}
    (hv : v ∈ smoothT p) : p.transferT p' v ∈ smoothT p' :=
  mem_smooth_of_isScOperator (p.isScOperator_baseDeriv p' hx) hv

theorem transferT_mem_smoothT_iff (hx : x ∈ PX.smoothSet) (p p' : ChartPoint B x) (v : ↥p.T) :
    p.transferT p' v ∈ smoothT p' ↔ v ∈ smoothT p := by
  refine ⟨fun h => ?_, transferT_mem_smoothT hx p p'⟩
  have := transferT_mem_smoothT hx p' p h
  rwa [p.transferT_trans_apply, p.transferT_self_apply] at this

/-- **Another chart point at `x`.** -/
theorem IsPointComplex.transfer (hf : B.IsScFredholmSection f) (hx : x ∈ PX.smoothSet) {p : ChartPoint B x}
    {JT : ↥p.T →L[ℝ] ↥p.T} {JK : ↥p.K →L[ℝ] ↥p.K} (h : IsPointComplex f p JT JK) (p' : ChartPoint B x) :
    IsPointComplex f p' (p1ohCj (p.transferT p') JT) (p1ohCj (p.transferK p') JK) where
  T_sq := p1ohCj_sq _ h.T_sq
  K_sq := p1ohCj_sq _ h.K_sq
  smooth w hw := by
    obtain ⟨v, rfl⟩ := (p.transferT p').surjective w
    rw [p1ohCj_apply]
    exact transferT_mem_smoothT hx p p' (h.smooth v ((transferT_mem_smoothT_iff hx p p' v).1 hw))
  lin := by
    obtain ⟨L, hL, ha⟩ := h.lin
    refine ⟨_, (p.mem_linSet_transfer_iff p' hf hx L).1 hL, ?_⟩
    have h2 := ha.conj (p' := p') hx
    convert h2 using 1
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨v, rfl⟩ := (p.transferT p').surjective w
    have e : p'.transferT p (p.transferT p' v) = v := (p.transferT p').symm_apply_apply v
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, e, map_add, p1ohCj_apply]

/-- The property depends only on the values of the structures. -/
theorem IsPointComplex.congr {p : ChartPoint B x} {JT JT' : ↥p.T →L[ℝ] ↥p.T} {JK JK' : ↥p.K →L[ℝ] ↥p.K}
    (h : IsPointComplex f p JT JK) (hT : ∀ v, JT' v = JT v) (hK : ∀ v, JK' v = JK v) :
    IsPointComplex f p JT' JK' := by
  obtain rfl : JT' = JT := ContinuousLinearMap.ext hT
  obtain rfl : JK' = JK := ContinuousLinearMap.ext hK
  exact h

/-! ## Charts with full fibres -/

/-- **The structures in a chart with full fibres**: for sc-operators `J : E → E`, `I : F → F` with `J² = -1`,
`I² = -1` and `M + I M J` an sc⁺-operator, `M` the linearization of the principal part of `f`. -/
theorem isPointComplex_of_full (hf : B.IsScFredholmSection f) (hsec : B.HasScPlusSectionsThrough)
    (hx : x ∈ PX.smoothSet) (p : ChartPoint B x) (hp : P1olFull p.c)
    {J : p.c.φ.model.E 0 →L[ℝ] p.c.φ.model.E 0} {I : p.c.F 0 →L[ℝ] p.c.F 0} (hJ : IsScOperator J)
    (hJ2 : ∀ v, J (J v) = -v) (hI2 : ∀ v, I (I v) = -v) {M : p.c.φ.model.E 0 →L[ℝ] p.c.F 0}
    (hM : ∀ v, M v = scDeriv p.c.U (p.c.principal f ∘ r p.c.R) p.z v)
    (S : ScPlus p.c.φ.model.E p.c.F) (hS : ∀ v, S.toScOperator 0 v = M v + I (M (J v))) :
    IsPointComplex f p (p1okRT p (p1ol_full_pT p hp) J) (p1okRK p (p1ol_full_pK p hp) I) where
  T_sq := p1okRT_sq _ _ hJ2
  K_sq := p1okRK_sq _ _ hI2
  smooth v hv := mem_smooth_of_isScOperator hJ hv
  lin := by
    refine ⟨p1okRD p (p1ol_full_pK p hp) M, ?_, ?_⟩
    · refine p1ok_mem_linSet p hf hx hsec (D := 0) (fun m => ⟨0, fun x => by simp⟩) fun v => ?_
      rw [zero_apply, map_zero, add_zero]
      exact hM v
    · refine p.isScPlusOp_of_shift (p.isScSubspace_T hx) (p.isScSubspace_K hx) (D := S 0)
        (fun m => ⟨S m, fun v => ?_⟩) (fun _ _ => p1ol_full_pK p hp _) fun v => ?_
      · exact (S.toBase_comm m v)
      · exact (hS v).symm

/-! ## Local isomorphisms and morphisms -/

section Mor

variable {U U' : Set X} (Λ : LocalIso B B U U')

/-- **Along a local strong bundle isomorphism which carries `f` to itself.** -/
theorem IsPointComplex.morT (hf : B.IsScFredholmSection f) {x' : X} (hx : x ∈ PX.smoothSet)
    (hx's : x' ∈ PX.smoothSet) {q : ChartPoint B x} {JT : ↥q.T →L[ℝ] ↥q.T} {JK : ↥q.K →L[ℝ] ↥q.K}
    (h : IsPointComplex f q JT JK) (q' : ChartPoint B x') (a : ChartPoint B x) (ha : a.c.φ.source ⊆ U')
    (hx' : x' ∈ U) (hϕ : Λ.ϕ x' = x) (hlin : (Λ.pullPt a ha hx' hϕ).linSet f = a.linSet f) :
    IsPointComplex f q' (p1ohCj (Λ.morT q q' a ha hx' hϕ) JT) (p1ohCj (Λ.morK q q' a ha hx' hϕ) JK) := by
  have h1 := h.transfer hf hx a
  have h2 : IsPointComplex f (Λ.pullPt a ha hx' hϕ) (p1ohCj (q.transferT a) JT)
      (p1ohCj (q.transferK a) JK) := by
    refine ⟨h1.T_sq, h1.K_sq, h1.smooth, ?_⟩
    obtain ⟨L, hL, hp⟩ := h1.lin
    exact ⟨L, by rw [hlin]; exact hL, hp⟩
  exact (h2.transfer hf hx's q').congr (fun _ => rfl) fun _ => rfl

end Mor

end Point

section Ep

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {W : Type u} [TopologicalSpace W] [T2Space W] [ParacompactSpace W] {P : W → Obj}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle X.PObj P}
  [ParacompactSpace (pullbackSpace P X.src)] (E : EpStrongBundle X B) {f : Obj → W}

/-- **Along a morphism `σ : x → x'`.** -/
theorem IsPointComplex.morTx (hF : E.IsScFredholmSectionFunctor f) (hsec : B.HasScPlusSectionsThrough) (σ : Mor)
    {x x' : Obj} (hx : X.src σ = x) (hx' : X.tgt σ = x') (hs : x ∈ X.PObj.smoothSet)
    (hs' : x' ∈ X.PObj.smoothSet) {JT : ↥(orPt B x hs).T →L[ℝ] ↥(orPt B x hs).T}
    {JK : ↥(orPt B x hs).K →L[ℝ] ↥(orPt B x hs).K} (h : IsPointComplex f (orPt B x hs) JT JK) :
    IsPointComplex f (orPt B x' hs') (p1ohCj (E.morTx σ hx hx' hs hs') JT)
      (p1ohCj (E.morKx σ hx hx' hs hs') JK) :=
  h.morT (E.morIso σ) hF.2 hs hs' _ _ _ _ _ (E.linSet_pullPt_mor hF hsec σ hx hx' _ _ hs hs')

end Ep

end GWMemoir.General
