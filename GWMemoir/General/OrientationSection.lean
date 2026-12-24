import GWMemoir.General.OrientationComplexChange
import GWMemoir.General.OrientationThinLocus

/-!
# An orientation of a section from complex structures over a set with thin complement

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 and Appendix 5.11
(orientations of the Cauchy–Riemann section); J. Fish, H. Hofer, *Lectures on Polyfolds and Symplectic
Field Theory*, Definitions 12.5.4 and 16.6.5, Theorems 12.5.3 and 6.6.17.

Let `f` be an sc-Fredholm section functor over an ep-groupoid and `R` a set of objects.  For the
Cauchy–Riemann section `R` consists of the stable maps on surfaces without nodes.  There the tangent space
`T_x` and the fibre `Y_x` have complex structures for which the linearizations are complex linear up to
sc⁺-operators.  The tangent maps of the morphisms are in general complex linear only on the sections which
vanish at the points of the two stabilizations, but they preserve the orientations of the finite-dimensional
quotients.

* `PreservesComplexOrientation`: this property of an isomorphism `T → T'`; it holds for complex linear maps
  (`PreservesComplexOrientation.of_linear`);
* `ComplexData E f R`: complex structures of `T_x`, `Y_x` for the smooth points `x ∈ R`;
* **`ComplexData.exists_orientation`**: the complex orientations of `DET(f, x)`, `x ∈ R`, are preserved by
  the morphisms between points of `R`;
* **`ComplexData.exists_unique_invariant`**, **`ComplexData.exists_orientationRep`**: if the complement of `R` is thin and these orientations are
  continuous over `R`, they extend to an orientation of the section in the sense of Definition 16.6.5, and
  the extension is unique.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Module

noncomputable section

namespace GWMemoir.General

universe u

open Polyfold Polyfold.StrongBundle Polyfold.ChartPoint

/-! ## 1. Isomorphisms which preserve the orientation -/

section Iso

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y} {x x' : X}

/-- **An isomorphism `A : T → T'` is orientation preserving relative to a subspace**: it maps smooth
vectors to smooth vectors, it is complex linear on a complex subspace `Z` of finite codimension with
smooth complement, and the map `T / Z → T' / A(Z)` preserves the orientations defined by `J_T`, `J_T'`. -/
structure PreservesComplexOrientation (p : ChartPoint B x) (p' : ChartPoint B x') (JT : ↥p.T →L[ℝ] ↥p.T)
    (JT' : ↥p'.T →L[ℝ] ↥p'.T) (A : ↥p.T ≃L[ℝ] ↥p'.T) : Prop where
  smooth : ∀ v, A v ∈ smoothT p' ↔ v ∈ smoothT p
  ex : ∃ (Z : Submodule ℝ ↥p.T) (Z' : Submodule ℝ ↥p'.T)
    (hAZ : Z.map (A.toLinearEquiv : ↥p.T →ₗ[ℝ] ↥p'.T) = Z') (hZ : ∀ v ∈ Z, JT v ∈ Z)
    (hZ' : ∀ v ∈ Z', JT' v ∈ Z') (hJ : ∀ v, JT (JT v) = -v) (hJ' : ∀ v, JT' (JT' v) = -v)
    (_ : FiniteDimensional ℝ (↥p.T ⧸ Z)) (_ : FiniteDimensional ℝ (↥p'.T ⧸ Z')),
    (∀ v ∈ Z, A (JT v) = JT' (A v)) ∧
    (∃ R : Submodule ℝ ↥p'.T, FiniteDimensional ℝ R ∧ R ≤ smoothT p' ∧ R ⊔ Z' = ⊤) ∧
    Module.Ray.map (maxPowEquiv (quotMap A.toLinearEquiv hAZ))
        (p1orcRay (quotT p JT Z hZ) (quotJ_sq (p1ord_sq hJ) Z hZ)) =
      p1orcRay (quotT p' JT' Z' hZ') (quotJ_sq (p1ord_sq hJ') Z' hZ')

/-- A complex linear isomorphism preserves the orientation, with `Z = T`. -/
theorem PreservesComplexOrientation.of_linear {p : ChartPoint B x} {p' : ChartPoint B x'}
    {JT : ↥p.T →L[ℝ] ↥p.T} {JT' : ↥p'.T →L[ℝ] ↥p'.T} {A : ↥p.T ≃L[ℝ] ↥p'.T}
    (hJ : ∀ v, JT (JT v) = -v) (hJ' : ∀ v, JT' (JT' v) = -v)
    (hs : ∀ v, A v ∈ smoothT p' ↔ v ∈ smoothT p) (hA : ∀ v, A (JT v) = JT' (A v)) :
    PreservesComplexOrientation p p' JT JT' A where
  smooth := hs
  ex := by
    have h1 : FiniteDimensional ℝ (↥p.T ⧸ (⊤ : Submodule ℝ ↥p.T)) := inferInstance
    have h2 : FiniteDimensional ℝ (↥p'.T ⧸ (⊤ : Submodule ℝ ↥p'.T)) := inferInstance
    refine ⟨⊤, ⊤, by rw [Submodule.map_top]; exact LinearEquiv.range _, fun _ _ => trivial,
      fun _ _ => trivial, hJ, hJ', h1, h2, fun v _ => hA v,
      ⟨⊥, inferInstance, bot_le, by simp⟩, ?_⟩
    refine p1orcRay_map _ _ _ fun y => ?_
    induction y using Submodule.Quotient.induction_on with
    | H v => exact congrArg Submodule.Quotient.mk (hA v)

end Iso

/-! ## 2. Complex structures over a set of points -/

section Family

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {W : Type u} [TopologicalSpace W] [T2Space W] [ParacompactSpace W] {P : W → Obj}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle X.PObj P}
  [ParacompactSpace (pullbackSpace P X.src)] (E : EpStrongBundle X B) {f : Obj → W}
  (hF : E.IsScFredholmSectionFunctor f) (hsec : B.HasScPlusSectionsThrough)

/-- **Complex structures over `R`.**  For the smooth points `x ∈ R`: complex structures of `T_x` and
`Y_x`, a linearization of `f` which is complex linear up to an sc⁺-operator; the morphisms between points
of `R` act complex linearly on the fibres and preserve the orientation on the tangent spaces. -/
structure ComplexData (f : Obj → W) (R : Set Obj) where
  /-- The complex structure of `T_x`. -/
  JT : ∀ x (hs : x ∈ X.PObj.smoothSet), ↥(orPt B x hs).T →L[ℝ] ↥(orPt B x hs).T
  /-- The complex structure of the fibre `Y_x`. -/
  JK : ∀ x (hs : x ∈ X.PObj.smoothSet), ↥(orPt B x hs).K →L[ℝ] ↥(orPt B x hs).K
  JT_sq : ∀ x hs, x ∈ R → ∀ v, JT x hs (JT x hs v) = -v
  JK_sq : ∀ x hs, x ∈ R → ∀ k, JK x hs (JK x hs k) = -k
  JT_smooth : ∀ x hs, x ∈ R → ∀ v ∈ smoothT (orPt B x hs), JT x hs v ∈ smoothT (orPt B x hs)
  lin : ∀ x hs, x ∈ R → ∃ L ∈ (orPt B x hs).linSet f,
    (orPt B x hs).IsScPlusOp (L + JK x hs ∘L L ∘L JT x hs)
  morT : ∀ (σ : Mor) {x x' : Obj} (hx : X.src σ = x) (hx' : X.tgt σ = x') hs hs', x ∈ R → x' ∈ R →
    PreservesComplexOrientation (orPt B x hs) (orPt B x' hs') (JT x hs) (JT x' hs')
      (E.morTx σ hx hx' hs hs')
  morK : ∀ (σ : Mor) {x x' : Obj} (hx : X.src σ = x) (hx' : X.tgt σ = x') hs hs', x ∈ R → x' ∈ R →
    ∀ k, E.morKx σ hx hx' hs hs' (JK x hs k) = JK x' hs' (E.morKx σ hx hx' hs hs' k)

namespace ComplexData

variable {E} {R : Set Obj} (J : ComplexData E f R)
include J

theorem exists_linear (x : Obj) (hs : x ∈ X.PObj.smoothSet) (hx : x ∈ R) :
    ∃ D ∈ (orPt B x hs).linSet f, ∀ v, D (J.JT x hs v) = J.JK x hs (D v) := by
  obtain ⟨L, hL, ha⟩ := J.lin x hs hx
  exact p1oh_exists_cx (orPt B x hs) (J.JT_sq x hs hx) (J.JK_sq x hs hx) hL ha

/-- **`o_x` is the complex orientation of `DET(f, x)`** at the points `x ∈ R`. -/
def IsComplex (o : ∀ x (hs : x ∈ X.PObj.smoothSet), Orx f hF.2 x hs) : Prop :=
  ∀ x hs (hx : x ∈ R), o x hs = p1ohOr (orPt B x hs) hF.2 (J.JT_sq x hs hx) (J.JK_sq x hs hx)
    (J.exists_linear x hs hx)

/-- **The complex orientations over `R`** exist, and they are preserved by the morphisms between points
of `R`. -/
theorem exists_orientation :
    ∃ o : ∀ x (hs : x ∈ X.PObj.smoothSet), Orx f hF.2 x hs, J.IsComplex hF o ∧
      ∀ (σ : Mor) {x x' : Obj} (hx : X.src σ = x) (hx' : X.tgt σ = x') hs hs', x ∈ R → x' ∈ R →
        E.orMor hF hsec σ hx hx' hs hs' (o x hs) = o x' hs' := by
  classical
  refine ⟨fun x hs => if hx : x ∈ R then p1ohOr (orPt B x hs) hF.2 (J.JT_sq x hs hx)
    (J.JK_sq x hs hx) (J.exists_linear x hs hx) else (exists_two_orx hF.2 hs hsec).choose,
    fun x hs hx => dif_pos hx, fun σ x x' hx hx' hs hs' hR hR' => ?_⟩
  beta_reduce
  rw [dif_pos hR, dif_pos hR', E.orMor_apply hF hsec σ hx hx' hs hs']
  obtain ⟨hA, Z, Z', hAZ, hZ, hZ', hJ, hJ', h1, h2, hlin, ⟨R₀, hR₀, hRs, hRZ⟩, hq⟩ :=
    J.morT σ hx hx' hs hs' hR hR'
  exact p1ohOr_conj_of_quotient (orPt B x hs) hF.2 (J.JT_sq x hs hR) (J.JK_sq x hs hR) hs'
    (orPt B x' hs') (J.JT_sq x' hs' hR') (J.JK_sq x' hs' hR') (J.morK σ hx hx' hs hs' hR hR')
    (E.morTx_mem hF hsec σ hx hx' hs hs')
    (fun S hS => E.lemma_12_5_1_one hF hsec σ hx hx' hs hs' hS) hAZ hZ hZ' hlin (J.JT_smooth x hs hR)
    (J.JT_smooth x' hs' hR') hA R₀ hRs hRZ hq _ _

/-- Two families of complex orientations agree over `R`. -/
theorem IsComplex.eq {o o' : ∀ x (hs : x ∈ X.PObj.smoothSet), Orx f hF.2 x hs}
    (h : J.IsComplex hF o) (h' : J.IsComplex hF o') (x : Obj) (hx : x ∈ R)
    (hs : x ∈ X.PObj.smoothSet) : o x hs = o' x hs := (h x hs hx).trans (h' x hs hx).symm

end ComplexData

end Family

/-! ## 3. The orientation of the section -/

section Rep

open Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization

variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] {p : Y → Z}
  {c : StrongPolyfoldBundle p} {s : FredholmSection c}

/-- **The complex orientations over `R` are continuous**: there is a family of complex orientations
which is continuous over `R` for the transport along sc-smooth paths. -/
def ComplexData.IsContinuousOver (a : SectionRep c) (hX : a.S.A.X.PObj.IsTame)
    (hb : a.S.A.X.PObj.AdmitsBumpFunctions) (hft : a.S.A.B.IsScFredholmSectionTame a.F)
    (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) {R : Set a.S.A.Obj}
    (J : ComplexData a.S.A.E a.F R) : Prop :=
  haveI := paracompactSpace_rn_prod a.S.A.X.PObj
  haveI := paracompactSpace_rn_pullback a.S.A.B
  ∀ o : ∀ x (hs : x ∈ a.S.A.X.PObj.smoothSet), Orx a.F hF.2 x hs, J.IsComplex hF o →
    IsContOrOn (p1onL hX hb hft) R o

/-- **The orientation of `f` from complex structures over a set with thin complement.**  If the complex
orientations are continuous over `R` and the complement of `R` is thin, there is exactly one continuous
orientation over all objects which is the complex one over `R`; it is preserved by all morphisms. -/
theorem ComplexData.exists_unique_invariant (a : SectionRep c) (hX : a.S.A.X.PObj.IsTame)
    (hb : a.S.A.X.PObj.AdmitsBumpFunctions) (hft : a.S.A.B.IsScFredholmSectionTame a.F)
    (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) {R : Set a.S.A.Obj} (hR : P1ohThin R)
    (J : ComplexData a.S.A.E a.F R) (hc : J.IsContinuousOver a hX hb hft hF) :
    haveI := paracompactSpace_rn_prod a.S.A.X.PObj
    haveI := paracompactSpace_rn_pullback a.S.A.B
    ∃ o : ∀ x (hs : x ∈ a.S.A.X.PObj.smoothSet), Orx a.F hF.2 x hs,
      IsSectionOrientation a.F hft.toIsScFredholmSection o ∧ J.IsComplex hF o ∧
      a.S.A.E.IsOrInvariant hF hb.hasScPlusSectionsThrough o ∧
      ∀ o' : ∀ x (hs : x ∈ a.S.A.X.PObj.smoothSet), Orx a.F hF.2 x hs,
        IsSectionOrientation a.F hft.toIsScFredholmSection o' → J.IsComplex hF o' → o' = o := by
  have := paracompactSpace_rn_prod a.S.A.X.PObj
  have := paracompactSpace_rn_pullback a.S.A.B
  have := paracompactSpace_rn_rn_prod a.S.A.X.PObj
  have := paracompactSpace_rn_rn_pullback a.S.A.B
  obtain ⟨oR, h1, h2⟩ := J.exists_orientation hF hb.hasScPlusSectionsThrough
  obtain ⟨o, ⟨ho, hoR⟩, huniq⟩ := exists_unique_extension hX hb hft hR (hc oR h1)
  refine ⟨o, ho, fun x hs hx => (hoR x hx hs).trans (h1 x hs hx), ?_, fun o' ho' hJ' =>
    huniq o' ⟨ho', fun x hx hs => (hJ' x hs hx).trans (h1 x hs hx).symm⟩⟩
  refine p1oh_isOrInvariant a.S.A.E hF hb.hasScPlusSectionsThrough hX hb hft
    ((p1on_isSectionOr_iff hX hb hft o).1 ho) hR fun φ x x' hx hx' hs hs' hxR hxR' => ?_
  exact (congrArg _ (hoR x hxR hs)).trans
    ((h2 φ hx hx' hs hs' hxR hxR').trans (hoR x' hxR' hs').symm)

/-- **An orientation in the sense of Definition 16.6.5**, in the form used by `invariant_wellDefined` and
`g2cCR_theorem_1_12`. -/
theorem ComplexData.exists_orientationRep (a : SectionRep c) (ha : ⟦a⟧ = s.1)
    (hX : a.S.A.X.PObj.IsTame) (hb : a.S.A.X.PObj.AdmitsBumpFunctions)
    (hft : a.S.A.B.IsScFredholmSectionTame a.F) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F)
    {R : Set a.S.A.Obj} (hR : P1ohThin R) (J : ComplexData a.S.A.E a.F R)
    (hc : J.IsContinuousOver a hX hb hft hF) :
    ∃ O : OrientationRep s, O.a = a := by
  obtain ⟨o, ho, -, hi, -⟩ := J.exists_unique_invariant a hX hb hft hF hR hc
  exact ⟨orientationRepOfSectionOrientation a ha hF hX hb hft o ho hi, rfl⟩

end Rep

end GWMemoir.General
