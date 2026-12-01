import GWMemoir.GwIsoQGerm
import GWMemoir.GwIsoQThm322

/-!
# The polyfold structure on the pair `{Ψ, Ψ'}` at the self-node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorems 3.13 and 3.22
(pp. 69–70, 81–83), for the pair `{Ψ, Ψ'} = {gwIsoLF_unif, gwIsoO_unif}`.

The existence clause of Theorem 3.13 for the mixed pairs holds for every `a₀ ≠ 0` with
`|a₀| < a₁` (`gwIsoQG_mixedExists_all`); the form below keeps the slit hypothesis of
`gwIsoQG_mixedExists`, which is not used. `GWMemoir.GwIsoQPairAll` states the result without
it. The reassembly of `GWMemoir.GwIsoQThm322` has no further hypothesis.

* **`gwIsoPair_redStruct`**: Theorem 3.13, the closure properties, point finiteness, transition
  data, and for every transition data second countability, Theorem 3.22 and the polyfold
  structure on the orbit space, for `E ≠ 0`.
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

section Pair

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

/-- **The polyfold structure on `{Ψ, Ψ'}`**, for `E ≠ 0`, in the form with the slit hypothesis
(not used; `gwIsoPair_redStruct_all` in `GWMemoir.GwIsoQPairAll` has none): Theorem 3.13,
the closure properties, point finiteness, transition data, and for every transition data
second countability, Theorem 3.22 and the polyfold structure on the orbit space, with (ZHOU)
and effective. -/
theorem gwIsoPair_redStruct [Nontrivial E]
    (hslit : ∀ a ∈ gwIsoPa_W a₀, ‖a‖ < gwIsoKP_a1 A hF → a ∈ Complex.slitPlane) :
    Theorem_3_13 (UP) CSP ∧ CSClosed (UP) CSP ∧ PointFinite (UP) ∧
      Nonempty (UP).TransitionData ∧
      ∀ T : (UP).TransitionData, Theorem_1_6_sc (UP) T (HB) ∧ Theorem_3_22 (UP) T ∧
        ∃ (hm : @MetrizableSpace (CP).OrbitSpace ((basicOf (UP) T).natTop (HB))),
          (basicOf (UP) T).IsZhou ∧
          (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
          (BasicConstruction.toPolyfoldConstruction hm).IsEffective :=
  gwIsoPair_redStruct_of_exists om S j hD hS hF hδ0 hδ hβ ha0 ha1
    (gwIsoQG_mixedExists om S j hD hS hF hδ0 hδ hβ ha0 ha1 hslit)

end Pair

end GWMemoir
