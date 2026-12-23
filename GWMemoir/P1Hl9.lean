import GWMemoir.P1Hl2
import GWMemoir.P1Hl8
import GWMemoir.P1Hh8
import GWMemoir.P1Hm5

/-!
# The closure condition for families of charts of all types

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22 (p. 84), for
families of charts of the space of stable maps of genus `0` with three marked points and class
`[ℙ¹]`: every point of a chart has one neighbourhood for which the closure condition holds against
all charts of the family.

* `P1hlKind d o`: the object map `o : O → {stable maps}` is an open part of the object map of one of
  the charts at smooth centres (`p1hsMap`), at twisted centres with one node (`p1hfMap`), at twisted
  triple points (`p1hgMap`), at twisted chains of three spheres (`p1hhMap`);
* `P1hlKind.chart`, `P1hlKind.firstCountable`, `P1hlKind.comp`;
* **`p1hl_closed_kinds`**: a family of such charts over any index set with the local transition
  property satisfies `P1hmClosed`;
* **`p1hlZ_structure`**: the resulting structure on the space `Z` of all stable maps;
* `p1hl_kind_smooth`, `p1hl_kind_N`, `p1hl_kind_T`, `p1hl_kind_C`: the uniformizers;
* **`p1hl_witness`**: the hypotheses hold together.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)
open GroupoidalCategory.BasicConstruction

universe u

/-- **The types of charts**: `o` is the object map of one of the charts, composed with an open
embedding into its set `O`. -/
inductive P1hlKind {O : Type u} [TopologicalSpace O] :
    (d : ℝ) → (O → StableMap omS2 3 3 d) → Prop
  /-- Smooth domain. -/
  | smooth (K : P1hsCen) (hδ : 0 < K.C.δ 0) (R d : ℝ) (f : O → p1ggcO K.C.W R)
      (hf : Topology.IsOpenEmbedding f) : P1hlKind d (p1hsMap K R d ∘ f)
  /-- One node, two marked points on the ghost sphere. -/
  | node {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
      (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
      (hG : GlueCharts A) (hσ : P1NSigDisc A) (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β)
      {D : P1hfDat} (h : P1hfOK hA δ h0 hmono hD D) (h1 : ∀ j, A.s0 j = 1)
      (f : O → p1hfOU hA δ h0 hmono hD hG hσ hδ0 hβ D) (hf : Topology.IsOpenEmbedding f) :
      P1hlKind (δ 0) (p1hfMap hA δ h0 hmono hD hG hσ hδ0 hβ h ∘ f)
  /-- One node, three marked points on the ghost sphere. -/
  | triple (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C) (hE : P1TripObjE0 C)
      (h1 : ∀ j, (ntA2 C).s0 j = 1) {β : ℝ → ℝ} (hβ : IsCutoff β) {D : P1hgDat}
      (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D)
      (f : O → p1hgOU C hβ D) (hf : Topology.IsOpenEmbedding f) :
      P1hlKind (C.δ 0) (p1hgMap C hle hE hβ h ∘ f)
  /-- Two nodes. -/
  | corner (C : NTChart chain3 ntCentre3) {β : ℝ → ℝ} (hβ : IsCutoff β) {D : P1hhDat}
      (h : P1hhOK C D) (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc)
      (f : O → p1hhOU C hβ D) (hf : Topology.IsOpenEmbedding f) :
      P1hlKind (C.δ 0) (p1hhMap C hβ h ∘ f)

namespace P1hlKind

variable {O : Type u} [TopologicalSpace O] {d : ℝ} {o : O → StableMap omS2 3 3 d}

/-- **The charts of all types satisfy the condition of the closure theorem.** -/
theorem chart (h : P1hlKind d o) : P1hlChart o := by
  cases h with
  | smooth K hδ R d f hf => exact fun q => (p1hl_hs hδ R d (f q)).comp_openEmbedding hf
  | node hA δ h0 hmono hD hG hσ hδ0 hβ h h1 f hf =>
    exact fun q => (p1hl_hf_map h h1 (f q)).comp_openEmbedding hf
  | triple C hle hE h1 hβ h f hf =>
    exact fun q => (p1hl_hg_map hle hE h h1 (f q)).comp_openEmbedding hf
  | corner C hβ h h1 hL f hf =>
    exact fun q => (p1hl_hh_map h h1 hL (f q)).comp_openEmbedding hf

/-- **The domains are first countable.** -/
theorem firstCountable (h : P1hlKind d o) : FirstCountableTopology O := by
  have key : ∀ {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
      (f : O → ULift.{1} X), Topology.IsOpenEmbedding f → FirstCountableTopology O :=
    fun f hf => (Homeomorph.ulift.isOpenEmbedding.comp hf).isInducing.firstCountableTopology
  cases h with
  | smooth K hδ R d f hf => exact key f hf
  | node hA δ h0 hmono hD hG hσ hδ0 hβ h h1 f hf => exact key f hf
  | triple C hle hE h1 hβ h f hf => exact key f hf
  | corner C hβ h h1 hL f hf => exact key f hf

/-- An open part of a chart is of the same type. -/
theorem comp (h : P1hlKind d o) {O' : Type u} [TopologicalSpace O'] {g : O' → O}
    (hg : Topology.IsOpenEmbedding g) : P1hlKind d (o ∘ g) := by
  cases h with
  | smooth K hδ R d f hf => exact .smooth K hδ R d (f ∘ g) (hf.comp hg)
  | node hA δ h0 hmono hD hG hσ hδ0 hβ h h1 f hf =>
    exact .node hA δ h0 hmono hD hG hσ hδ0 hβ h h1 (f ∘ g) (hf.comp hg)
  | triple C hle hE h1 hβ h f hf => exact .triple C hle hE h1 hβ h (f ∘ g) (hf.comp hg)
  | corner C hβ h h1 hL f hf => exact .corner C hβ h h1 hL (f ∘ g) (hf.comp hg)

end P1hlKind

/-! ## 1. The closure condition -/

section Closed

variable {ι : Type} {d : ℝ} {Ob : ι → Set (StableMap omS2 3 3 d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}

/-- **The closure condition with one neighbourhood for all targets**, for a family of charts of all
types over any index set with the local transition property. -/
theorem p1hl_closed_kinds {κ : Type*} {Φ : κ → (t4gCat Ob haut).Uniformizer} (hL : P1hmLoc Φ)
    (h : ∀ i, P1hlKind d fun q : (Φ i).O => ((Φ i).obj q).1) : P1hmClosed Φ :=
  p1hl_closed (fun i => (h i).firstCountable) hL fun i => (h i).chart

end Closed

/-- **The structure on the space `Z` of all stable maps** of genus `0` with three marked points and
class `[ℙ¹]`, from a family of charts of all types with trivial groups and second countable domains,
of which countably many cover, with the local transition property: the topology is metrizable and
Theorems 3.13 and 3.22 hold. -/
theorem p1hlZ_structure {κ : Type*} {Φ : κ → p1hmZCat.Uniformizer}
    (hG : ∀ i, Subsingleton (Φ i).G) (hSC : ∀ i, SecondCountableTopology (Φ i).O)
    (hct : P1hmCount Φ) (hL : P1hmLoc Φ)
    (h : ∀ i, P1hlKind p1zfd fun q : (Φ i).O => ((Φ i).obj q).1) :
    P1hmClosed Φ ∧ Theorem_3_13 (p1hmUC Φ) (p1hmCS Φ) ∧ @T3Space _ (p1hmTop Φ) ∧
      @MetrizableSpace _ (p1hmTop Φ) ∧ ∀ T, Theorem_3_22 (p1hmUC Φ) T := by
  have hcl := p1hl_closed_kinds hL h
  obtain ⟨h1, -, h3, -, h5, -, -, h8, -⟩ := p1hmZ_structure hG hSC hct hL hcl
  exact ⟨hcl, h1, h3, h5, fun T => (h8 T).2.1⟩

/-! ## 2. The uniformizers -/

/-- The charts at smooth centres. -/
theorem p1hl_kind_smooth (K : P1hsCen) (hδ : 0 < K.C.δ 0) {R : ℝ} (hR : 0 < R) (d : ℝ) :
    P1hlKind d fun q : (p1hsUnif K hR d).O => ((p1hsUnif K hR d).obj q).1 :=
  .smooth K hδ R d id .id

/-- The charts at twisted centres with one node. -/
theorem p1hl_kind_N {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
    (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
    (hD : P1NDense hA δ h0 hmono) (hG : GlueCharts A) (hσ : P1NSigDisc A) (hδ0 : 0 < δ 0)
    {β : ℝ → ℝ} (hβ : IsCutoff β) {D : P1hfDat} (h : P1hfOK hA δ h0 hmono hD D)
    (h1 : ∀ j, A.s0 j = 1) :
    P1hlKind (δ 0) fun q : (p1hfUnif hA δ h0 hmono hD hG hσ hδ0 hβ h h1).O =>
      ((p1hfUnif hA δ h0 hmono hD hG hσ hδ0 hβ h h1).obj q).1 :=
  .node hA δ h0 hmono hD hG hσ hδ0 hβ h h1 id .id

/-- The charts at twisted triple points. -/
theorem p1hl_kind_T (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C) (hE : P1TripObjE0 C)
    (h1 : ∀ j, (ntA2 C).s0 j = 1) {β : ℝ → ℝ} (hβ : IsCutoff β) {D : P1hgDat}
    (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D) :
    P1hlKind (C.δ 0) fun q : (p1hgUnif C hle hE h1 hβ h).O =>
      ((p1hgUnif C hle hE h1 hβ h).obj q).1 :=
  .triple C hle hE h1 hβ h id .id

/-- The charts at twisted chains of three spheres. -/
theorem p1hl_kind_C (C : NTChart chain3 ntCentre3) {β : ℝ → ℝ} (hβ : IsCutoff β) {D : P1hhDat}
    (h : P1hhOK C D) (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc) :
    P1hlKind (C.δ 0) fun q : (p1hhUnif C hβ h h1 hL).O => ((p1hhUnif C hβ h h1 hL).obj q).1 :=
  .corner C hβ h h1 hL id .id

/-! ## 3. Witness -/

/-- **The hypotheses of `p1hl_closed_kinds` hold together**: for every labelling of the marked
points
there are a full subcategory of stable maps and a family of charts on it which consists of a chart
at a chain of three spheres, with trivial group, the local transition property and hence the closure
condition. -/
theorem p1hl_witness (lab : Equiv.Perm (Fin 3)) :
    ∃ (d : ℝ) (Ob : Unit → Set (StableMap omS2 3 3 d))
      (haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α)
      (Φ : Unit → (t4gCat Ob haut).Uniformizer), P1hmLoc Φ ∧
        (∀ i, P1hlKind d fun q : (Φ i).O => ((Φ i).obj q).1) ∧
        (∃ q : (Φ ()).O, ((Φ ()).obj q).1.dom = chain3Dom lab) ∧ P1hmClosed Φ := by
  obtain ⟨C, h1, hL, -, -, D, rfl, h⟩ := p1hh_exists_ok lab
  have hβ := Neck.isCutoff_stdCutoff
  have hm : ∀ {α}, α ∈ ⋃ _ : Unit, p1hhOb C hβ h ↔ α ∈ p1hhOb C hβ h := by simp
  let Φ : Unit → (t4gCat (fun _ : Unit => p1hhOb C hβ h)
      fun α hα => p1hh_haut C hβ h α (hm.1 hα)).Uniformizer :=
    fun _ => p1hmCo (p1hhUnif C hβ h h1 hL) fun x => hm.2 ((p1hhUnif C hβ h h1 hL).obj x).2
  have hG : ∀ i, Subsingleton (Φ i).G := fun _ => inferInstanceAs (Subsingleton PUnit)
  have hloc : P1hmLoc Φ := p1hmLoc_of_ne hG fun i j hij => absurd (Subsingleton.elim i j) hij
  have hk : ∀ i, P1hlKind (C.δ 0) fun q : (Φ i).O => ((Φ i).obj q).1 := fun _ =>
    p1hl_kind_C C hβ h h1 hL
  exact ⟨_, _, _, Φ, hloc, hk, ⟨ULift.up (p1hhO0 C hβ D), (p1hhObj_centre h).1⟩,
    p1hl_closed_kinds hloc hk⟩

end GWMemoir
