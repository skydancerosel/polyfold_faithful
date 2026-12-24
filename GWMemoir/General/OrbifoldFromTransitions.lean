import GWMemoir.General.TopologyPolyfold
import GWMemoir.General.Theorem112Restriction

/-!
# Orbit spaces of uniformizer constructions with (ZHOU)

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (Theorem 2.2, Theorems 2.13–2.16);
J. Fish, H. Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Theorems 19.2.2, 19.5.3, Definition 19.5.6,
Proposition 19.5.7, Theorem 17.1.26.

`PolyfoldData` asks that an element of the group which fixes a point and its tangent space is the identity.  For the
stable noded surfaces of genus one with one marked point, and of genus two without marked points, there is an
automorphism, the elliptic or hyperelliptic involution, which extends to all nearby surfaces and acts trivially on the
parameters.  Here only the condition (ZHOU) of the book is asked: such an element acts trivially near the point.

* **`OrbifoldData U CS`**: the conditions on the uniformizer construction.
* `OrbifoldData.metrizable`, `OrbifoldData.secondCountable`: the natural topology of the orbit space.
* **`OrbifoldData.polyfoldClass`**: the polyfold class of the orbit space, given by the uniformizers;
  `OrbifoldData.isZhou`, `OrbifoldData.construction`.
* **`OrbifoldData.polyfoldClassOn`**: the polyfold class of an open part of the orbit space.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Topology Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir.General

open GroupoidStr (TransitionSet)
open BasicConstruction (toPolyfoldConstruction)

variable {C : GroupoidalCategory.{1}}

/-- **(ZHOU) for a basic construction** if it holds for every uniformizer of the family at every smooth point. -/
theorem isZhou_of_forall_isZhouAt (B : C.BasicConstruction) (hB : B.U.HasClassUniformizers)
    (h : ∀ (α : C.Obj), ∀ Ψ ∈ B.U.F α, ∀ y : Ψ.P.SmoothLevel, Ψ.IsZhouAt y) : B.IsZhou := by
  intro z hz
  obtain ⟨Ψ₀, q, hq, hz⟩ := hz
  obtain ⟨α, hα, Ψ, hΨ⟩ := hB z
  obtain ⟨o, ho⟩ := B.U.isAt α Ψ hΨ
  have hπ : C.π (Ψ₀.1.obj q) = C.π ((⟨Ψ, α, hΨ⟩ : B.U.Unif).1.obj o) := by
    rw [hz, ← hα]
    exact congrArg C.π ho.symm
  have hos : o ∈ Ψ.P.smoothSet := mem_iInter.2 fun m =>
    (B.mem_levelSet_iff_of_π_eq hπ m).1 (mem_iInter.1 hq m)
  exact ⟨α, Ψ, hΨ, ⟨o, hos⟩, hα, ho, h α Ψ hΨ _⟩

/-- **The conditions on a uniformizer construction** which give a polyfold structure with (ZHOU) on the orbit
space. -/
structure OrbifoldData (U : C.UniformizerConstruction) (CS : CSPred U) : Prop where
  /-- Every isomorphism class has a uniformizer. -/
  cover : U.HasClassUniformizers
  /-- The germs of transitions exist and are unique (Theorem 3.13). -/
  compatible : Thm313 U CS
  /-- They may be composed, inverted and translated by the groups. -/
  germs : CSClosed U CS
  /-- Every point of `O` has a neighbourhood `V` with `cl [Ψ(V)] ⊂ [Ψ(O)]`. -/
  imageClosed : ImageClosed U
  /-- Countably many second countable uniformizers cover the orbit space. -/
  countable : ∃ 𝒞 : Set U.Unif, 𝒞.Countable ∧ (∀ Ψ ∈ 𝒞, SecondCountableTopology Ψ.1.O) ∧
    ∀ z : C.OrbitSpace, ∃ Ψ ∈ 𝒞, ∃ q : Ψ.1.O, C.π (Ψ.1.obj q) = z
  /-- An element of the group which fixes a smooth point and its tangent space acts trivially near the point. -/
  zhou : ∀ (Ψ : U.Unif) (y : Ψ.1.P.SmoothLevel), Ψ.1.IsZhouAt y

/-- A uniformizer construction as in `PolyfoldData` satisfies these conditions. -/
theorem PolyfoldData.orbifoldData {U : C.UniformizerConstruction} {CS : CSPred U} (D : PolyfoldData U CS) :
    OrbifoldData U CS :=
  ⟨D.cover, D.compatible, D.germs, D.imageClosed, D.countable, fun Ψ y =>
    isZhouAt_of_isTangentFaithfulAt (D.faithful Ψ y)⟩

namespace OrbifoldData

variable {U : C.UniformizerConstruction} {CS : CSPred U} (D : OrbifoldData U CS)
include D

/-- **The natural topology is second countable.** -/
theorem secondCountable : @SecondCountableTopology _ (orbitTop D.compatible D.cover) := by
  obtain ⟨𝒞, h0, h1, h2⟩ := D.countable
  have := h0.to_subtype
  exact secondCountableTopology_orbitTop D.compatible D.cover (fun Ψ : 𝒞 => Ψ.1) (fun Ψ => h1 Ψ.1 Ψ.2)
    fun z => let ⟨Ψ, hΨ, q, h⟩ := h2 z; ⟨⟨Ψ, hΨ⟩, q, h⟩

/-- **The natural topology of the orbit space is metrizable.** -/
theorem metrizable : @TopologicalSpace.MetrizableSpace _ (orbitTop D.compatible D.cover) :=
  metrizableSpace_orbitTop D.compatible D.cover D.imageClosed D.secondCountable

/-- **The transition data** of the family of all uniformizers. -/
def T : U.TransitionData :=
  transitionDataOfMetrizable D.compatible D.germs D.cover D.metrizable

/-- The maps of the transition data are the germs of transitions. -/
theorem T_germ {Ψ Ψ' : U.Unif} (h : Ψ.1.Trans Ψ'.1) :
    ∃ V, D.T.dom Ψ Ψ' h ⊆ V ∧ TransGerm U CS Ψ Ψ' h V (D.T.map Ψ Ψ' h) :=
  transitionDataOfMetrizable_germ D.compatible D.germs D.cover D.metrizable h

/-- The natural topology defined by the transition data is metrizable. -/
theorem metrizable_natTop :
    @TopologicalSpace.MetrizableSpace C.OrbitSpace ((basicOf U D.T).natTop D.cover) := D.metrizable

/-- The category with the natural topology of its orbit space. -/
abbrev gct : GCT.{1} := (basicOf U D.T).toGCTOfMetrizable D.cover D.metrizable_natTop

/-- **The polyfold construction** given by all uniformizers of the family. -/
abbrev construction : D.gct.PolyfoldConstruction :=
  toPolyfoldConstruction (B := basicOf U D.T) D.metrizable_natTop

/-- **(ZHOU).** -/
theorem isZhou : D.construction.IsZhou :=
  BasicConstruction.proposition_19_5_7 D.metrizable_natTop
    (isZhou_of_forall_isZhouAt (basicOf U D.T) D.cover fun α Ψ hΨ y => D.zhou ⟨Ψ, α, hΨ⟩ y)

/-- **The polyfold class of the orbit space** (Theorem 17.1.26 of the book). -/
def polyfoldClass : PolyfoldClass D.gct.toGroupoidStr.OrbitSpace := D.construction.polyfoldClass D.isZhou

/-! ## Open parts of the orbit space -/

/-- `Ψ̂` is continuous. -/
theorem continuous_hat (Ψ : D.construction.Unif) : Continuous (D.construction.hat Ψ) :=
  BasicConstruction.continuous_hat D.metrizable_natTop Ψ

variable {A : Set C.Obj}

/-- The images of open sets of parameters are open in the orbit space. -/
theorem isOpen_π_image (hA : ∀ a ∈ A, ∃ (Ψ : U.Unif) (V : Set Ψ.1.O) (q : Ψ.1.O), IsOpen V ∧ q ∈ V ∧
    C.π (Ψ.1.obj q) = C.π a ∧ ∀ p ∈ V, Ψ.1.obj p ∈ A) :
    IsOpen (X := D.gct.toGroupoidStr.OrbitSpace) (D.gct.toGroupoidStr.π '' A) := by
  let _inst : TopologicalSpace C.OrbitSpace := orbitTop D.compatible D.cover
  change IsOpen (X := C.OrbitSpace) (C.π '' A)
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨Ψ, V, q, hV, hq, e, h⟩ := hA a ha
  refine mem_of_superset ((isOpen_image_orbitTop D.compatible D.cover Ψ hV).mem_nhds ⟨q, hq, e⟩) ?_
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨_, h p hp, rfl⟩

variable (A)

/-- The full subcategory on `A` with the topology of the orbit space. -/
abbrev gctOn : GCT.{1} := D.gct.sub A

variable {A} (hA : IsOpen (X := D.gct.toGroupoidStr.OrbitSpace) (D.gct.toGroupoidStr.π '' A))
  (hc : ∀ a ∈ A, ∃ Ψ : U.Unif, (∀ q, Ψ.1.obj q ∈ A) ∧ ∃ q, C.π (Ψ.1.obj q) = C.π a)

/-- **The polyfold construction of the open part `|A|` of the orbit space**: the uniformizers with values in `A`. -/
abbrev constructionOn : (D.gctOn A).PolyfoldConstruction := SubGCT.construction hA D.construction

include hc in
/-- The uniformizers with values in `A` cover `|A|`. -/
theorem covering_on : Nonempty (D.constructionOn hA).CoveringFamily :=
  SubGCT.exists_covering _ _ fun a ha => by
    obtain ⟨Ψ, h1, q, hq⟩ := hc a ha
    obtain ⟨Ψ, b, hΨ⟩ := Ψ
    exact ⟨⟨BasicConstruction.toLocalUniformizer D.metrizable_natTop hΨ, b, hΨ⟩, h1,
      (GCT.LocalUniformizer.mem_footprint_iff _).2 ⟨q, hq⟩⟩

open GCT.PolyfoldConstruction in
include hc in
/-- **(ZHOU)** for the open part. -/
theorem isZhou_on : (D.constructionOn hA).IsZhou := by
  obtain ⟨c⟩ := D.covering_on hA hc
  refine ⟨c, (EpGroupoid.isZhou_iff_forall_isZhouAt _).2 fun y => ?_⟩
  rcases hyv : ((D.constructionOn hA).modelEP c.Ψ).X.PObj.smoothVal y with ⟨j, q⟩
  have hyS : (⟨j, q⟩ : (D.constructionOn hA).ModelObj c.Ψ) ∈
      ((D.constructionOn hA).modelEP c.Ψ).X.PObj.smoothSet :=
    hyv ▸ ((D.constructionOn hA).modelEP c.Ψ).X.PObj.smoothVal_mem y
  have hq : q ∈ (c.Ψ j).1.P.smoothSet :=
    ((MPolyfold.isLocalScDiffeo_sigmaMk (fun i => (c.Ψ i).1.P) j).mem_smoothSet_iff q).1 hyS
  have hz : (c.Ψ j).1.toUniformizer.IsZhouAt ((c.Ψ j).1.P.smoothMk q hq) := by
    let Ψ' := SubGCT.unif hA D.construction (c.Ψ j)
    exact D.zhou ⟨Ψ'.1.toUniformizer, Ψ'.2⟩ ((c.Ψ j).1.P.smoothMk q hq)
  have hX : (c.Ψ j).1.toUniformizer.ep.IsZhouAt ((c.Ψ j).1.P.smoothMk q hq) :=
    ((c.Ψ j).1.toUniformizer.isZhouAt_iff _).1 hz
  have hh : Continuous ((D.constructionOn hA).hat (c.Ψ j)) := SubGCT.continuous_hat _ _ _ (D.continuous_hat _)
  refine (pieceFunctor c.Ψ j hh).isZhouAt_of_isZhouAt (isLocalScDiffeo_pieceFunctor_obj c.Ψ j hh)
    (full_pieceFunctor c.Ψ j hh) hq hX y (ψ := ((D.constructionOn hA).modelEP c.Ψ).X.unit ⟨j, q⟩)
    (((D.constructionOn hA).modelEP c.Ψ).X.src_unit _)
    ((((D.constructionOn hA).modelEP c.Ψ).X.tgt_unit _).trans hyv.symm)

/-- **The polyfold class of an open part of the orbit space.** -/
def polyfoldClassOn : PolyfoldClass (D.gctOn A).toGroupoidStr.OrbitSpace :=
  (D.constructionOn hA).polyfoldClass (D.isZhou_on hA hc)

end OrbifoldData

end GWMemoir.General
