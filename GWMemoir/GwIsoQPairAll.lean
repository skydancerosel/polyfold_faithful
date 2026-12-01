import GWMemoir.GwIsoQPair

/-!
# The polyfold structure on the pair `{Ψ, Ψ'}` for every `a₀`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorems 3.13 and 3.22
(pp. 69–70, 81–83), for the pair `{Ψ, Ψ'} = {gwIsoLF_unif, gwIsoO_unif}` at every gluing
parameter `a₀ ≠ 0` with `|a₀| < a₁`.

Core-smoothness for the pair `(Ψ', Ψ)` reads the targets `S_a` on `T` through
`sh_{m(a)} ∘ Φ_a` (`gwIsoPb_IsTorPtB`), the chart of `T` with the branch `θ` of the twist that
is smooth near `a₀`. With this reading every transition from `Ψ'` to `Ψ` reads as `t ↦ g t`
(`gwIsoQG_OF_read`), and the existence clause holds with no condition on `a₀`
(`gwIsoQG_mixedExists_all`).

* **`gwIsoPair_redStruct_all`**: Theorem 3.13, the closure properties, point finiteness,
  transition data, and for every transition data second countability, Theorem 3.22 and the
  polyfold structure on the orbit space, for `E ≠ 0`, every `a₀ ≠ 0` with `|a₀| < a₁`.
* `gwIsoPair_redStruct_all_witness`: there are an atlas, an `R`-symmetry, a neck and weights for
  which `a₁ > 0`, so that every `a₀ ≠ 0` in the disc `|a₀| < a₁` (negative real `a₀`
  included) carries this structure, and `M(Ψ, Ψ')` is not empty.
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

/-- **The polyfold structure on `{Ψ, Ψ'}`**, for `E ≠ 0` and every `a₀ ≠ 0` with
`|a₀| < a₁`: Theorem 3.13, the closure properties, point finiteness, transition data, and for
every transition data second countability, Theorem 3.22 and the polyfold structure on the
orbit space, with (ZHOU) and effective. -/
theorem gwIsoPair_redStruct_all [Nontrivial E] :
    Theorem_3_13 (UP) CSP ∧ CSClosed (UP) CSP ∧ PointFinite (UP) ∧
      Nonempty (UP).TransitionData ∧
      ∀ T : (UP).TransitionData, Theorem_1_6_sc (UP) T (HB) ∧ Theorem_3_22 (UP) T ∧
        ∃ (hm : @MetrizableSpace (CP).OrbitSpace ((basicOf (UP) T).natTop (HB))),
          (basicOf (UP) T).IsZhou ∧
          (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
          (BasicConstruction.toPolyfoldConstruction hm).IsEffective :=
  gwIsoPair_redStruct_of_exists om S j hD hS hF hδ0 hδ hβ ha0 ha1
    (gwIsoQG_mixedExists_all om S j hD hS hF hδ0 hδ hβ ha0 ha1)

end Pair

section Witness

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `-r/2` is a nonzero point of the disc `|a| < r`, for `r > 0`. -/
lemma gwIsoQPA_neg_half {r : ℝ} (hr : 0 < r) :
    (((-(r / 2) : ℝ) : ℂ)) ≠ 0 ∧ ‖(((-(r / 2) : ℝ) : ℂ))‖ < r := by
  have hna : ‖(((-(r / 2) : ℝ) : ℂ))‖ = r / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
  refine ⟨fun h => ?_, by rw [hna]; linarith⟩
  rw [h, norm_zero] at hna
  linarith

/-- **Witness**: for every symplectic form on `E ≠ 0` and every cut-off there are an atlas, an
`R`-symmetry, a neck and weights with `a₁ > 0`, such that for every `a₀ ≠ 0` with `|a₀| < a₁`
the set `M(Ψ, Ψ')` is not empty and `{Ψ, Ψ'}` carries the structure of
`gwIsoPair_redStruct_all`. The disc `|a₀| < a₁` contains negative real `a₀`, for instance
`a₀ = -a₁/2`. -/
theorem gwIsoPair_redStruct_all_witness [Nontrivial E] (om : SymplecticForm E E) {β : ℝ → ℝ}
    (hβ : IsCutoff β) :
    ∃ (A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))) (S : gwIso_Sym A)
      (j : Fin A.nn) (hD : SectionsDense A nodeWeights nodeWeights_spec.1.le
        nodeWeights_spec.2.1) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A),
      0 < gwIsoKP_a1 A hF ∧
      (((-(gwIsoKP_a1 A hF / 2) : ℝ) : ℂ) ≠ 0 ∧
        ‖(((-(gwIsoKP_a1 A hF / 2) : ℝ) : ℂ))‖ < gwIsoKP_a1 A hF) ∧
      ∀ (a₀ : ℂ) (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF),
        Nonempty ((gwIsoPb_PsiF om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ
          ha0 ha1).Trans (gwIsoPb_PsiO om S j hD hS hF nodeWeights_spec.1
            (nodeWeights_spec.2.2 0) hβ ha0 ha1)) ∧
        Theorem_3_13 (gwIsoPb_UC om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ
          ha0 ha1) (gwIsoPb_CS om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ
            ha0 ha1) ∧
        ∀ T : (gwIsoPb_UC om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ ha0
            ha1).TransitionData,
          Theorem_3_22 (gwIsoPb_UC om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0)
            hβ ha0 ha1) T ∧
          ∃ (hm : @MetrizableSpace (gwIsoPb_cat om S j hD hS hF nodeWeights_spec.1
              (nodeWeights_spec.2.2 0) hβ ha0 ha1).OrbitSpace
              ((basicOf (gwIsoPb_UC om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0)
                hβ ha0 ha1) T).natTop (gwIsoPb_UC_hasClassUniformizers om S j hD hS hF
                  nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ ha0 ha1))),
            (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
            (BasicConstruction.toPolyfoldConstruction hm).IsEffective := by
  obtain ⟨A, -, ⟨S⟩, hS, hF⟩ := gwIsoKW_exists_atlas (E := E) (fun _ => (0 : E))
  obtain ⟨j⟩ := gwIsoK_exists_neck A
  have hD := gwIsoKD_sectionsDense A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hF hS
  have ha1 := gwIsoKP_a1_pos (A := A) hF
  refine ⟨A, S, j, hD, hS, hF, ha1, gwIsoQPA_neg_half ha1, fun a₀ ha0 ha1' => ?_⟩
  obtain ⟨H, -, -, -, hT⟩ := gwIsoPair_redStruct_all om S j hD hS hF nodeWeights_spec.1
    (nodeWeights_spec.2.2 0) hβ ha0 ha1'
  refine ⟨gwIsoPb_FO_nonempty om S j hD hS hF nodeWeights_spec.1 (nodeWeights_spec.2.2 0) hβ
    ha0 ha1', H, fun T => ?_⟩
  obtain ⟨-, h322, hm, -, h1, h2⟩ := hT T
  exact ⟨h322, hm, h1, h2⟩

end Witness

end GWMemoir
