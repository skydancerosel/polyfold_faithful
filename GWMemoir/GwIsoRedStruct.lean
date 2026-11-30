import GWMemoir.GwIsoRedCS
import GWMemoir.SaSepLevels

/-!
# The polyfold structure for the self-node family

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.6 (p. 7),
Theorems 3.13 and 3.22, read against the 2021 book, Theorems 19.2.2, 19.5.3 and Definition
19.4.1, for the uniformizer `Ψ = gwIsoF_unif` over the full core at the self-node
`sphereNode`, with isotropy `ℤ/2`, and the uniformizer construction `F(α) = {Ψ}` on the
groupoidal category `gwIsoF_cat` of the stable maps `Ψ(a, v)`.

* `gwIsoRed_surjective_π`: every point of `Z` is `|Ψ(q)|` for some `q ∈ O`.
* `gwIsoRed_metrizable`: for every transition data, `Z` with the natural topology is
  metrizable (it is homeomorphic to `O / (ℤ/2)`, 2021 Theorem 19.2.2 (3)).
* **`gwIsoRed_theorem_3_22`**: Theorem 3.22 (properness (v1)) for every transition data.
* `gwIsoRed_core_secondCountable`: the core `O ⊂ ℂ ⊕ H^{3,δ₀}_c` is second countable.
* **`gwIsoRed_theorem_1_6_sc`**: Theorem 1.6, second countability of `Z`, for every transition
  data.
* `gwIsoRed_tangentFaithful`, `gwIsoRed_locallyFaithful`: the faithfulness hypotheses, for
  `E ≠ 0` (`gwIsoF_isTangentFaithfulAt`, `gwIsoF_isLocallyFaithful`).
* **`memoir_polyfold_structure_gwIso`**: all hypotheses of `memoir_polyfold_structure` hold for
  this family (Proposition 3.10, Theorem 3.13 for `gwIsoTC_CS`, `CSClosed`, `PointFinite`,
  Theorems 3.22 and 1.6, faithfulness), for `E ≠ 0`; `Z` is metrizable, with (ZHOU),
  effective, with its polyfold class.
* `gwIsoRed_witness`: for every `E ≠ 0`, `ω` and cut-off there are an atlas, an `R`-symmetry,
  a neck and weights with all hypotheses; the conclusion of
  `memoir_polyfold_structure_gwIso` holds and `σ` moves a point of the core.

## Scope

* The category `gwIsoF_cat` has as objects the stable maps `Ψ(a, v)`, `(a, v) ∈ O`, only; the
  statements here concern that category with the one-member family `{Ψ}`, not the full
  category of stable maps.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck

section Struct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "CC" => gwIsoF_cat om S j hD hS hF hδ0 hδ hβ
local notation "PSI" => gwIsoF_unif om S j hD hS hF hδ0 hδ hβ
local notation "UC" => gwIsoF_UC om S j hD hS hF hδ0 hδ hβ
local notation "HB" => gwIsoF_UC_hasClassUniformizers om S j hD hS hF hδ0 hδ hβ
local notation "CEN" => gwIsoF_center om S j hD hS hF hδ0 hδ hβ

/-- Every point of the orbit space is `|Ψ(q)|`. -/
theorem gwIsoRed_surjective_π : Surjective fun x : (PSI).O => (CC).π ((PSI).obj x) := by
  intro z
  obtain ⟨a, rfl⟩ := (CC).toGroupoidStr.surjective_π z
  obtain ⟨x, hx⟩ := gwIsoF_unif_surjective om S j hD hS hF hδ0 hδ hβ a
  exact ⟨x, congrArg (CC).π hx⟩

/-- **`Z` is metrizable** for every transition data: it is the orbit space `O / (ℤ/2)`. -/
theorem gwIsoRed_metrizable (T : (UC).TransitionData) :
    @MetrizableSpace _ ((basicOf (UC) T).natTop (HB)) :=
  (basicOf (UC) T).metrizableSpace_natTop_of_surjective (HB) (α := CEN) (Ψ := PSI)
    (mem_singleton _) (gwIsoRed_surjective_π om S j hD hS hF hδ0 hδ hβ)

/-- **Memoir Theorem 3.22 for the self-node family** (properness (v1) of Definition 19.4.1),
for every transition data. -/
theorem gwIsoRed_theorem_3_22 (T : (UC).TransitionData) : Theorem_3_22 (UC) T :=
  ((basicOf (UC) T).proposition_19_4_2_one_iff_two (HB)).2
    (((basicOf (UC) T).proposition_19_4_7 (HB)).1
      (gwIsoRed_metrizable om S j hD hS hF hδ0 hδ hβ T)).1

/-- **The core `O ⊂ ℂ ⊕ H^{3,δ₀}_c` is second countable**, and so is `ULift O`. -/
theorem gwIsoRed_core_secondCountable : SecondCountableTopology (PSI).O := by
  have := scSC_prod (scSC_const ℂ) (scSC_sectionSc hD) 0
  have : SecondCountableTopology (ScSplicing.core (gwIsoKS_splicing S j hβ hF hD hδ0)) :=
    inferInstanceAs (SecondCountableTopology (ScSplicing.core (gwIsoKS_splicing S j hβ hF hD hδ0)))
  exact (Homeomorph.ulift.{1, 0}).isEmbedding.secondCountableTopology

/-- **Memoir Theorem 1.6, second countability, for the self-node family**, for every transition
data: `Z` is the continuous image of the second countable `O` and metrizable. -/
theorem gwIsoRed_theorem_1_6_sc (T : (UC).TransitionData) : Theorem_1_6_sc (UC) T (HB) := by
  let _ := (basicOf (UC) T).natTop (HB)
  have := gwIsoRed_metrizable om S j hD hS hF hδ0 hδ hβ T
  have := gwIsoRed_core_secondCountable om S j hD hS hF hδ0 hδ hβ
  have hc : Continuous fun x : (PSI).O => (CC).π ((PSI).obj x) :=
    (basicOf (UC) T).continuous_π_obj (HB) (α := CEN) (mem_singleton _)
  have : SeparableSpace (CC).OrbitSpace :=
    (gwIsoRed_surjective_π om S j hD hS hF hδ0 hδ hβ).denseRange.separableSpace hc
  let _ := TopologicalSpace.pseudoMetrizableSpaceUniformity (CC).OrbitSpace
  have := TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated (CC).OrbitSpace
  exact UniformSpace.secondCountable_of_separable _

include hS hδ in
/-- The tangent-faithfulness hypothesis of `memoir_polyfold_structure`, for `E ≠ 0`. -/
theorem gwIsoRed_tangentFaithful [Nontrivial E] :
    ∀ (α : (CC).Obj), ∀ Ψ ∈ (UC).F α, ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y := by
  intro α Ψ hΨ y
  obtain rfl := mem_singleton_iff.1 hΨ
  exact gwIsoF_isTangentFaithfulAt om S j hD hS hF hδ0 hδ hβ y

include hS hδ in
/-- The local-faithfulness hypothesis of `memoir_polyfold_structure`, for `E ≠ 0`. -/
theorem gwIsoRed_locallyFaithful [Nontrivial E] :
    ∀ (α : (CC).Obj), ∀ Ψ ∈ (UC).F α, IsLocallyFaithful Ψ := by
  intro α Ψ hΨ
  obtain rfl := mem_singleton_iff.1 hΨ
  exact gwIsoF_isLocallyFaithful om S j hD hS hF hδ0 hδ hβ

local notation "TT" => gwIsoRed_T om S j hD hS hF hδ0 hδ hβ

/-- **The polyfold structure for the self-node family** (memoir Theorem 1.6 through
`memoir_polyfold_structure`), for `E ≠ 0`: Proposition 3.10, Theorem 3.13 for `gwIsoTC_CS`,
`CSClosed`, `PointFinite`, Theorems 3.22 and 1.6 (second countability) and the faithfulness of
the actions hold; `Z` is metrizable, with (ZHOU), effective, with its polyfold class. -/
theorem memoir_polyfold_structure_gwIso [Nontrivial E] :
    ∃ (hm : @MetrizableSpace (CC).OrbitSpace ((basicOf (UC) TT).natTop (HB))),
      (basicOf (UC) TT).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
        Nonempty (PolyfoldClass ((basicOf (UC) TT).toGCTOfMetrizable (HB)
          hm).toGroupoidStr.OrbitSpace) :=
  memoir_polyfold_structure (HB) (gwIsoTC_theorem_3_13 om S j hD hS hF hδ0 hδ hβ)
    (gwIsoRed_csClosed om S j hD hS hF hδ0 hδ hβ) (gwIsoRed_pointFinite om S j hD hS hF hδ0 hδ hβ)
    (gwIsoRed_theorem_3_22 om S j hD hS hF hδ0 hδ hβ _)
    (gwIsoRed_theorem_1_6_sc om S j hD hS hF hδ0 hδ hβ _)
    (gwIsoRed_tangentFaithful om S j hD hS hF hδ0 hδ hβ)
    (gwIsoRed_locallyFaithful om S j hD hS hF hδ0 hδ hβ)

end Struct

/-! ## Witness -/

section Witness

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Witness**: for every `E ≠ 0`, every symplectic form and every cut-off there are an atlas,
an `R`-symmetry, a neck and weights with all hypotheses; the transition data of the self-node
family exist, `Z` is metrizable with (ZHOU), effective and with its polyfold class, and `σ`
moves a point of the core. -/
theorem gwIsoRed_witness [Nontrivial E] (om : SymplecticForm E E) {β : ℝ → ℝ}
    (hβ : IsCutoff β) :
    ∃ (A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))) (S : gwIso_Sym A)
      (j : Fin A.nn) (hD : SectionsDense A nodeWeights nodeWeights_spec.1.le
        nodeWeights_spec.2.1) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A),
      Nonempty (gwIsoF_UC om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0)
        hβ).TransitionData ∧
      (∃ (hm : @MetrizableSpace (gwIsoF_cat om S j hD hS hF nodeWeights_spec.1
          (nodeWeights_spec.2.2 0) hβ).OrbitSpace
          ((basicOf (gwIsoF_UC om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ)
            (gwIsoRed_T om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ)).natTop
            (gwIsoF_UC_hasClassUniformizers om S j hD hS hF nodeWeights_spec.1
              (nodeWeights_spec.2.2 0) hβ))),
        (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
        (BasicConstruction.toPolyfoldConstruction hm).IsEffective) ∧
      ∃ q : (gwIsoF_unif om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ).O,
        gwIsoTS_sig om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ • q ≠ q := by
  obtain ⟨A, S, j, hD, hS, hF, -, -, ⟨g, q, hg, hq, -⟩, -, -⟩ := gwIsoF_witness om hβ
  obtain ⟨hm, -, h1, h2, -⟩ := memoir_polyfold_structure_gwIso om S j hD hS hF
    nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ
  refine ⟨A, S, j, hD, hS, hF, gwIsoRed_transitionData om S j hD hS hF _ _ hβ, ⟨hm, h1, h2⟩,
    q, ?_⟩
  rcases gwIsoTS_G_cases g with rfl | rfl
  · exact absurd rfl hg
  · exact hq

end Witness

end GWMemoir
