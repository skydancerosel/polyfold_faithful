import GWMemoir.GwIsoPairRedFaith
import GWMemoir.GwIsoLenRedStruct

/-!
# Second countability and the polyfold structure for `{Ψ, Ψ'}`, given Theorem 3.22

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.6 (p. 7),
Theorems 3.13 and 3.22, read against the 2021 book, Theorems 19.2.2, 19.4.6, 19.5.3,
Proposition 19.4.7 and Definition 19.4.1, for the family `F = {Ψ = gwIsoLF_unif,
Ψ' = gwIsoO_unif}` on `gwIsoPb_cat` (`GWMemoir.GwIsoPairLCat`).

Every object of `gwIsoPb_cat` is `Ψ(q)` or `Ψ'(q')`, so the orbit space `Z` is the union of the
two open sets `|Ψ(O)|` and `|Ψ'(O')|`.  Each is the image of a second countable space under a
continuous open map (Theorem 19.2.2 (3)), so `Z` is second countable for every transition data;
no surjectivity of `|Ψ|` alone is needed.  The union of two open metrizable sets need not be
Hausdorff, so metrizability of `Z` is not obtained this way: for these transition data it is
equivalent to Theorem 3.22 (properness (v1)) and to `Z` being `T₃`.

* `gwIsoPr_secondCountable_of_two`: a space covered by the images of two second countable
  spaces under continuous open maps is second countable.
* `gwIsoPr_PsiO_secondCountable`: `O' = {(b, v) : |b| < 1/4, π_{a₀} v = v}` is second
  countable.
* `gwIsoPr_cover`: every point of `Z` is `|Ψ(q)|` or `|Ψ'(q')|`.
* **`gwIsoPr_theorem_1_6_sc`**: Theorem 1.6, second countability, for every transition data.
* **`gwIsoPr_theorem_3_22_iff`**: Theorem 3.22 for a transition data holds iff `Z` is
  metrizable, iff `Z` is `T₃`.
* **`gwIsoPr_polyfold_of_theorem_3_22`**: for `E ≠ 0` and every transition data, Theorem 3.22
  gives the polyfold structure on `Z`, with (ZHOU), effective.
* **`gwIsoPair_redStruct_of_exists_thm322_partial`**: under the existence clause for the
  mixed pairs, Theorem 3.13, `CSClosed`, `PointFinite` and transition data, Theorem 1.6 second
  countability for every transition data, and the polyfold structure from Theorem 3.22 alone.
* `gwIsoPairRed_witness`: for `E ≠ 0`, `ω` and cut-off, an atlas, `R`-symmetry, neck, weights
  and `a₀ ≠ 0` with all standing hypotheses, for which `PointFinite` holds, `M(Ψ, Ψ')` is not
  empty, the members of `F` are tangent and locally faithful, and every transition data has a
  second countable `Z`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. A cover by two open images -/

section Cover

/-- **A space covered by the images of two second countable spaces under continuous open maps
is second countable**: the images of countable bases form a countable basis. -/
theorem gwIsoPr_secondCountable_of_two {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [SecondCountableTopology X] [SecondCountableTopology Y]
    {f : X → Z} {g : Y → Z} (hfc : Continuous f) (hfo : IsOpenMap f) (hgc : Continuous g)
    (hgo : IsOpenMap g) (hs : ∀ z, (∃ x, f x = z) ∨ ∃ y, g y = z) :
    SecondCountableTopology Z := by
  obtain ⟨bX, hbXc, -, hbX⟩ := exists_countable_basis X
  obtain ⟨bY, hbYc, -, hbY⟩ := exists_countable_basis Y
  have hB : IsTopologicalBasis ((image f '' bX) ∪ (image g '' bY)) := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro u (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact hfo _ (hbX.isOpen hb)
      · exact hgo _ (hbY.isOpen hb)
    · intro z u hzu hu
      rcases hs z with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · obtain ⟨b, hb, hxb, hbu⟩ :=
          hbX.exists_subset_of_mem_open (show x ∈ f ⁻¹' u from hzu) (hu.preimage hfc)
        exact ⟨f '' b, Or.inl ⟨b, hb, rfl⟩, ⟨x, hxb, rfl⟩, image_subset_iff.2 hbu⟩
      · obtain ⟨b, hb, hyb, hbu⟩ :=
          hbY.exists_subset_of_mem_open (show y ∈ g ⁻¹' u from hzu) (hu.preimage hgc)
        exact ⟨g '' b, Or.inr ⟨b, hb, rfl⟩, ⟨y, hyb, rfl⟩, image_subset_iff.2 hbu⟩
  exact hB.secondCountableTopology ((hbXc.image _).union (hbYc.image _))

end Cover

/-! ## 2. Second countability and Theorem 3.22 for `{Ψ, Ψ'}` -/

section Struct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "KO" => ScSplicing.core (gwIsoIU_splicing S j hD hF hδ0 hβ ha1)
local notation "CP" => gwIsoPb_cat om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "UP" => gwIsoPb_UC om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "CSP" => gwIsoPb_CS om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "ΨF" => gwIsoPb_PsiF om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "ΨO" => gwIsoPb_PsiO om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "UF" => gwIsoPb_unifF om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "UO" => gwIsoPb_unifO om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "HB" => gwIsoPb_UC_hasClassUniformizers om S j hD hS hF hδ0 hδ hβ ha0 ha1

/-- **`O' = {(b, v) : |b| < 1/4, π_{a₀} v = v}` is second countable**, and so is `ULift O'`. -/
theorem gwIsoPr_PsiO_secondCountable : SecondCountableTopology (ΨO).O := by
  have := scSC_prod (scSC_const ℂ) (scSC_sectionSc hD) 0
  have : SecondCountableTopology KO := inferInstanceAs (SecondCountableTopology KO)
  exact (Homeomorph.ulift.{1, 0}).isEmbedding.secondCountableTopology

/-- `O` of `Ψ` on `gwIsoPb_cat` is second countable. -/
theorem gwIsoPr_PsiF_secondCountable : SecondCountableTopology (ΨF).O :=
  gwIsoLRed_core_secondCountable om S j hD hS hF hδ0 hδ hβ

/-- **Every point of `Z` is `|Ψ(q)|` or `|Ψ'(q')|`**: the objects of `gwIsoPb_cat` are the
maps `Ψ(a, v)` and `Ψ'(b, w)`. -/
theorem gwIsoPr_cover (z : (CP).OrbitSpace) :
    (∃ q : (UF).1.O, (CP).π ((UF).1.obj q) = z) ∨ ∃ q : (UO).1.O, (CP).π ((UO).1.obj q) = z := by
  obtain ⟨⟨α, hα⟩, rfl⟩ := (CP).toGroupoidStr.surjective_π z
  rcases hα with ⟨q, rfl⟩ | ⟨q', rfl⟩
  · exact Or.inl ⟨ULift.up q, rfl⟩
  · exact Or.inr ⟨ULift.up q', rfl⟩

/-- **Memoir Theorem 1.6, second countability, for `{Ψ, Ψ'}`**, for every transition data:
`Z` is covered by the open images `|Ψ(O)|` and `|Ψ'(O')|` of second countable spaces. -/
theorem gwIsoPr_theorem_1_6_sc (T : (UP).TransitionData) : Theorem_1_6_sc (UP) T (HB) := by
  let _ := (basicOf (UP) T).natTop (HB)
  have hcF := (basicOf (UP) T).isOrbitChart_unif (HB) (UF)
  have hcO := (basicOf (UP) T).isOrbitChart_unif (HB) (UO)
  have : SecondCountableTopology (UF).1.O :=
    gwIsoPr_PsiF_secondCountable om S j hD hS hF hδ0 hδ hβ ha0 ha1
  have : SecondCountableTopology (UO).1.O :=
    gwIsoPr_PsiO_secondCountable om S j hD hS hF hδ0 hδ hβ ha0 ha1
  exact gwIsoPr_secondCountable_of_two hcF.continuous hcF.isOpenMap hcO.continuous
    hcO.isOpenMap (gwIsoPr_cover om S j hD hS hF hδ0 hδ hβ ha0 ha1)

/-- **Theorem 3.22 for `{Ψ, Ψ'}` is the metrizability of `Z`, and its being `T₃`**, for every
transition data: with second countability, Proposition 19.4.2, Theorem 19.4.6 (through
`metrizable_of_theorem_3_22`), Proposition 19.4.7 and Urysohn's metrization theorem. -/
theorem gwIsoPr_theorem_3_22_iff (T : (UP).TransitionData) :
    (Theorem_3_22 (UP) T ↔ @MetrizableSpace _ ((basicOf (UP) T).natTop (HB))) ∧
      (Theorem_3_22 (UP) T ↔ @T3Space _ ((basicOf (UP) T).natTop (HB))) := by
  let _ := (basicOf (UP) T).natTop (HB)
  have hsc := gwIsoPr_theorem_1_6_sc om S j hD hS hF hδ0 hδ hβ ha0 ha1 T
  have h1 : Theorem_3_22 (UP) T ↔ MetrizableSpace (CP).OrbitSpace :=
    ⟨fun h => metrizable_of_theorem_3_22 (UP) T (HB) h hsc, fun hm =>
      ((basicOf (UP) T).proposition_19_4_2_one_iff_two (HB)).2
        (((basicOf (UP) T).proposition_19_4_7 (HB)).1 hm).1⟩
  refine ⟨h1, h1.trans ⟨fun hm => inferInstance, fun h3 => ?_⟩⟩
  have : SecondCountableTopology (CP).OrbitSpace := hsc
  exact metrizableSpace_of_t3_secondCountable _

include hS hδ in
/-- **The polyfold structure on `Z` from Theorem 3.22**, for `E ≠ 0` and every transition data:
second countability and the faithfulness of the members of `F` hold, so Theorem 3.22 makes `Z`
metrizable, with (ZHOU), effective, with its polyfold class. -/
theorem gwIsoPr_polyfold_of_theorem_3_22 [Nontrivial E] (T : (UP).TransitionData)
    (h322 : Theorem_3_22 (UP) T) :
    ∃ (hm : @MetrizableSpace (CP).OrbitSpace ((basicOf (UP) T).natTop (HB))),
      (basicOf (UP) T).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
      Nonempty (PolyfoldClass ((basicOf (UP) T).toGCTOfMetrizable (HB)
        hm).toGroupoidStr.OrbitSpace) := by
  have hm := metrizable_of_theorem_3_22 (UP) T (HB) h322
    (gwIsoPr_theorem_1_6_sc om S j hD hS hF hδ0 hδ hβ ha0 ha1 T)
  obtain ⟨hz, h1, h2, h3⟩ := polyfold_isZhou_isEffective (basicOf (UP) T) (HB) hm
    (gwIsoPr_tangentFaithful om S j hD hS hF hδ0 hδ hβ ha0 ha1)
    (gwIsoPr_locallyFaithful om S j hD hS hF hδ0 hδ hβ ha0 ha1)
  exact ⟨hm, hz, h1, h2, h3⟩

include hS hδ in
/-- **The reassembly on `{Ψ, Ψ'}`, partial, with Theorem 3.22 as the one remaining
condition**, for `E ≠ 0`: under the existence clause of Theorem 3.13 for the mixed pairs,
Theorem 3.13 holds for `gwIsoPb_CS`, with `CSClosed` and `PointFinite`, so transition data exist;
for every transition data `Z` is second countable (Theorem 1.6), Theorem 3.22 holds iff `Z` is
metrizable, and Theorem 3.22 gives the polyfold structure on `Z`, with (ZHOU), effective. -/
theorem gwIsoPair_redStruct_of_exists_thm322_partial [Nontrivial E]
    (hex : gwIsoPairClosed_MixedExists om S j hD hS hF hδ0 hδ hβ ha0 ha1) :
    Theorem_3_13 (UP) CSP ∧ CSClosed (UP) CSP ∧ PointFinite (UP) ∧
      Nonempty (UP).TransitionData ∧
      ∀ T : (UP).TransitionData, Theorem_1_6_sc (UP) T (HB) ∧
        (Theorem_3_22 (UP) T ↔ @MetrizableSpace _ ((basicOf (UP) T).natTop (HB))) ∧
        (Theorem_3_22 (UP) T →
          ∃ (hm : @MetrizableSpace (CP).OrbitSpace ((basicOf (UP) T).natTop (HB))),
            (basicOf (UP) T).IsZhou ∧
            (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
            (BasicConstruction.toPolyfoldConstruction hm).IsEffective) := by
  obtain ⟨H, hCS, hPF, hT, -⟩ :=
    gwIsoPair_redStruct_of_exists_partial om S j hD hS hF hδ0 hδ hβ ha0 ha1 hex
  refine ⟨H, hCS, hPF, hT, fun T => ⟨gwIsoPr_theorem_1_6_sc om S j hD hS hF hδ0 hδ hβ ha0 ha1 T,
    (gwIsoPr_theorem_3_22_iff om S j hD hS hF hδ0 hδ hβ ha0 ha1 T).1, fun h322 => ?_⟩⟩
  obtain ⟨hm, hz, h1, h2, -⟩ :=
    gwIsoPr_polyfold_of_theorem_3_22 om S j hD hS hF hδ0 hδ hβ ha0 ha1 T h322
  exact ⟨hm, hz, h1, h2⟩

end Struct

/-! ## 3. Witness -/

section Witness

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Witness**: for every `E ≠ 0`, every symplectic form and every cut-off there are an atlas,
an `R`-symmetry, a neck, weights and `a₀ ≠ 0` with all standing hypotheses; for them
`PointFinite` holds, `M(Ψ, Ψ')` is not empty (so the existence clause for the mixed pairs is not
vacuous), the members of `F` are tangent and locally faithful, and `Z` is second countable for
every transition data. -/
theorem gwIsoPairRed_witness [Nontrivial E] (om : SymplecticForm E E) {β : ℝ → ℝ}
    (hβ : IsCutoff β) :
    ∃ (A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))) (S : gwIso_Sym A)
      (j : Fin A.nn) (hD : SectionsDense A nodeWeights nodeWeights_spec.1.le
        nodeWeights_spec.2.1) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A) (a₀ : ℂ)
      (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF),
      PointFinite (gwIsoPb_UC om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ
        ha0 ha1) ∧
      Nonempty ((gwIsoPb_PsiF om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ
        ha0 ha1).Trans (gwIsoPb_PsiO om S j hD hS hF nodeWeights_spec.1
          (nodeWeights_spec.2.2 0) hβ ha0 ha1)) ∧
      (∀ (α : (gwIsoPb_cat om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ ha0
          ha1).Obj),
        ∀ Ψ ∈ (gwIsoPb_UC om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ ha0
          ha1).F α, IsLocallyFaithful Ψ ∧ ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y) ∧
      ∀ T : (gwIsoPb_UC om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ ha0
          ha1).TransitionData,
        Theorem_1_6_sc _ T (gwIsoPb_UC_hasClassUniformizers om S j hD hS hF nodeWeights_spec.1
          (nodeWeights_spec.2.2 0) hβ ha0 ha1) := by
  obtain ⟨A, S, j, hD, hS, hF, a₀, ha0, ha1, hPF, hne⟩ := gwIsoPairClosed_witness om hβ
  refine ⟨A, S, j, hD, hS, hF, a₀, ha0, ha1, hPF, hne, fun α Ψ hΨ => ⟨?_, ?_⟩, fun T => ?_⟩
  · exact gwIsoPr_locallyFaithful om S j hD hS hF _ _ hβ ha0 ha1 α Ψ hΨ
  · exact gwIsoPr_tangentFaithful om S j hD hS hF _ _ hβ ha0 ha1 α Ψ hΨ
  · exact gwIsoPr_theorem_1_6_sc om S j hD hS hF _ _ hβ ha0 ha1 T

end Witness

end GWMemoir
