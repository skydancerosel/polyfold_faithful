import GWMemoir.GwIsoQRevSeq
import GWMemoir.GwIsoQPreBound
import GWMemoir.GwIsoPairRedStruct

/-!
# Theorem 3.22 for the pair `{Ψ, Ψ'}` at the self-node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22
(pp. 81–83), for the pair `{Ψ, Ψ'} = {gwIsoLF_unif, gwIsoO_unif}` of
`GWMemoir.GwIsoPairPropMixed`.

Theorem 3.22 for these transition data is the conjunction of the two mixed sequence conditions
(`gwIsoPr_theorem_3_22_of_mixed`). The condition for `(Ψ, Ψ')` is `gwIsoQR_mixedV1`
(`GWMemoir.GwIsoQRevSeq`), and the condition for `(Ψ', Ψ)` is `gwIsoPr_MixedV1Inv_holds`
(`GWMemoir.GwIsoQPreBound`). Both hold with no further hypothesis.

* **`gwIsoPair_theorem_3_22`**: Theorem 3.22 for every transition data.
* **`gwIsoPair_polyfold`**: for `E ≠ 0`, the orbit space is metrizable, with (ZHOU), effective,
  with its polyfold class, for every transition data.
* **`gwIsoPair_redStruct_of_exists`**: given the existence clause of Theorem 3.13 for the mixed
  pairs, Theorem 3.13, the closure properties, transition data, and for every transition data
  second countability and the polyfold structure.
-/

set_option maxSynthPendingDepth 3
set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck

section Thm322

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "CP" => gwIsoPb_cat om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "UP" => gwIsoPb_UC om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "CSP" => gwIsoPb_CS om S j hD hS hF hδ0 hδ hβ ha0 ha1
local notation "HB" => gwIsoPb_UC_hasClassUniformizers om S j hD hS hF hδ0 hδ hβ ha0 ha1

/-- **Theorem 3.22 for `{Ψ, Ψ'}`**, for every transition data. -/
theorem gwIsoPair_theorem_3_22 (T : (UP).TransitionData) : Theorem_3_22 (UP) T :=
  gwIsoPr_theorem_3_22_of_mixed om S j hD hS hF hδ0 hδ hβ ha0 ha1
    (gwIsoQR_mixedV1 om S j hD hS hF hδ0 hδ hβ ha0 ha1)
    (gwIsoPr_MixedV1Inv_holds om S j hD hS hF hδ0 hδ hβ ha0 ha1) T

/-- **The polyfold structure on the orbit space of `{Ψ, Ψ'}`**, for `E ≠ 0` and every
transition data: metrizable, with (ZHOU), effective, with its polyfold class. -/
theorem gwIsoPair_polyfold [Nontrivial E] (T : (UP).TransitionData) :
    ∃ (hm : @MetrizableSpace (CP).OrbitSpace ((basicOf (UP) T).natTop (HB))),
      (basicOf (UP) T).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
      Nonempty (PolyfoldClass ((basicOf (UP) T).toGCTOfMetrizable (HB)
        hm).toGroupoidStr.OrbitSpace) :=
  gwIsoPr_polyfold_of_theorem_3_22 om S j hD hS hF hδ0 hδ hβ ha0 ha1 T
    (gwIsoPair_theorem_3_22 om S j hD hS hF hδ0 hδ hβ ha0 ha1 T)

/-- **The polyfold structure on `{Ψ, Ψ'}` from the existence clause of Theorem 3.13**: given
that every element of `M(Ψ, Ψ')` and of `M(Ψ', Ψ)` extends to a core-smooth transition germ,
Theorem 3.13, the closure properties, point finiteness and transition data hold, and for every
transition data second countability, Theorem 3.22 and the polyfold structure hold. -/
theorem gwIsoPair_redStruct_of_exists [Nontrivial E]
    (hex : gwIsoPairClosed_MixedExists om S j hD hS hF hδ0 hδ hβ ha0 ha1) :
    Theorem_3_13 (UP) CSP ∧ CSClosed (UP) CSP ∧ PointFinite (UP) ∧
      Nonempty (UP).TransitionData ∧
      ∀ T : (UP).TransitionData, Theorem_1_6_sc (UP) T (HB) ∧ Theorem_3_22 (UP) T ∧
        ∃ (hm : @MetrizableSpace (CP).OrbitSpace ((basicOf (UP) T).natTop (HB))),
          (basicOf (UP) T).IsZhou ∧
          (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
          (BasicConstruction.toPolyfoldConstruction hm).IsEffective := by
  obtain ⟨H, hCS, hPF, hT, hall⟩ :=
    gwIsoPair_redStruct_of_exists_thm322_partial om S j hD hS hF hδ0 hδ hβ ha0 ha1 hex
  refine ⟨H, hCS, hPF, hT, fun T => ?_⟩
  obtain ⟨h16, -, hpoly⟩ := hall T
  have h322 := gwIsoPair_theorem_3_22 om S j hD hS hF hδ0 hδ hβ ha0 ha1 T
  exact ⟨h16, h322, hpoly h322⟩

end Thm322

end GWMemoir
