import GWMemoir.SaSepLevels
import GWMemoir.SaCoreTwo

/-!
# Theorem 1.6 (second countability) and the polyfold structure on the full set `O`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.6 (p. 7) and
Theorems 3.13, 3.22, read against the 2021 book, Theorems 19.2.2, 19.5.3 and Definition 19.4.1;
at the constant map `u ≡ q` from two spheres joined at a node, `Q = E`, for the good uniformizing
family `saUUnif` on the full set `O` (the core of the splicing `saSplicing` of `H^{3,δ₀}_c`,
`GWMemoir.SaUnifFam`) and for the construction `saCU h` with the second family of the shrunken
disks (`GWMemoir.SaCoreTwo`).

* `saSep_ambient`, **`saSep_core`**: `ℂ ⊕ H^{3,δ₀}_c` and the core `O ⊂ ℂ ⊕ H^{3,δ₀}_c` are
  second countable (`GWMemoir.SaSepLevels`); so is the base `ULift O` of `saUUnif`.
* **`saU_theorem_1_6_sc`**: Theorem 1.6 (second countability of `Z`) for `saUU` and every
  transition data: `Z` is the continuous image of the separable `O` under `|Ψ|`, and metrizable
  (`saU_metrizable`).
* **`saCU_theorem_1_6_sc_shrink`**: the same for the construction `saCU h` with the two
  families.
* **`memoir_polyfold_structure_saU`**, **`memoir_polyfold_structure_saCU_shrink`**: all the
  hypotheses of `memoir_polyfold_structure` hold (Proposition 3.10, Theorem 3.13 for `saCCS`,
  `CSClosed`, `PointFinite`, Theorems 3.22 and 1.6, the faithfulness of the actions); `Z` is
  metrizable, with (ZHOU), effective, with its polyfold class.
* `memoir_polyfold_structure_saU_uncond`, `memoir_polyfold_structure_saCU_shrink_uncond`: the
  witnesses, for every `ω`, `J`, `q` (and `h > 0`), with the weights `δ_m = π - 1/(m+2)`.

## Readings

* The family has `G = {1}`, so the actions are faithful and tangent-faithful as for the slices.
* The suffix `_shrink` follows `saCU_theorem_3_13_shrink`: the second family is the one of the
  shrunken disks, with its objects represented on `S_{A_h(a')}`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. The core is second countable -/

section Core

variable {J : AlmostComplexStructure E E} {q : E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} {hsm : NeckSmooth A} {G : GlueDataN A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hA : IsStdNeck A} {hδ : ∀ m, δ m < 2 * Real.pi} {hδ0 : 0 < δ 0} {hG : GlueCharts A}
  {β : ℝ → ℝ} {hβ : IsCutoff β}

variable (J hsm G δ h0 hmono hA hδ hδ0 hG) in
/-- **`ℂ ⊕ H^{3,δ₀}_c` is second countable.** -/
theorem saSep_ambient :
    SecondCountableTopology
      (((ScBanach.const ℂ).prod (secScN J hsm G δ h0 hmono hA hδ hδ0 hG)) 0) :=
  scSC_prod (scSC_const ℂ) (saSep_secScN J hsm G δ h0 hmono hA hδ hδ0 hG) 0

variable (J hsm G δ h0 hmono hA hδ hδ0 hG hβ) in
/-- **The core `O` of `saSplicing` is second countable.** -/
theorem saSep_core : SecondCountableTopology (saUCore J hsm G δ h0 hmono hA hδ hδ0 hG hβ) := by
  have := saSep_ambient J hsm G δ h0 hmono hA hδ hδ0 hG
  exact inferInstanceAs (SecondCountableTopology
    ((saSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hβ).core))

variable (J hsm G δ h0 hmono hA hδ hδ0 hG hβ) in
/-- The base `ULift O` of the family is second countable. -/
theorem saSep_coreU :
    SecondCountableTopology (ULift.{1} (saUCore J hsm G δ h0 hmono hA hδ hδ0 hG hβ)) := by
  have := saSep_core J hsm G δ h0 hmono hA hδ hδ0 hG hβ
  exact (Homeomorph.ulift.{1, 0}).isEmbedding.secondCountableTopology

end Core

/-! ## 2. Theorem 1.6 -/

section Thm16

variable {om : SymplecticForm E E} {J : AlmostComplexStructure E E} {q : E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} {hsm : NeckSmooth A} {G : GlueDataN A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hA : IsStdNeck A} {hδ : ∀ m, δ m < 2 * Real.pi} {hδ0 : 0 < δ 0} {hG : GlueCharts A}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {h1 : ∀ j, A.s0 j = 1}

local notation "CC" => saUCat om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1
local notation "Ψ₀" => saUUnif om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1

/-- **Second countability from the family `saUUnif`**: for a uniformizer construction `U` on
`saUCat` with class uniformizers, if `saUUnif ∈ F(α)` for some `α` and `Z` is metrizable, then
`Z` is second countable. -/
theorem saSep_secondCountable (U : (CC).UniformizerConstruction) (T : U.TransitionData)
    (hB : U.HasClassUniformizers) {α : (CC).Obj} (hα : Ψ₀ ∈ U.F α)
    (hm : @MetrizableSpace _ ((basicOf U T).natTop hB)) :
    @SecondCountableTopology _ ((basicOf U T).natTop hB) := by
  let _ := (basicOf U T).natTop hB
  have : SecondCountableTopology (Ψ₀).O := saSep_coreU J hsm G δ h0 hmono hA hδ hδ0 hG hβ
  have hc : Continuous fun x : (Ψ₀).O => (CC).π ((Ψ₀).obj x) :=
    (basicOf U T).continuous_π_obj hB hα
  have hs : Surjective fun x : (Ψ₀).O => (CC).π ((Ψ₀).obj x) := fun z => saU_surjective_π z
  have : SeparableSpace (CC).OrbitSpace := hs.denseRange.separableSpace hc
  let _ := TopologicalSpace.pseudoMetrizableSpaceUniformity (CC).OrbitSpace
  have := TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated (CC).OrbitSpace
  exact UniformSpace.secondCountable_of_separable _

local notation "UU" => saUU om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1

/-- **Memoir Theorem 1.6, second countability, on the full set `O`**, for every transition
data. -/
theorem saU_theorem_1_6_sc (T : (UU).TransitionData) :
    Theorem_1_6_sc (UU) T (saUU_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) :=
  saSep_secondCountable (UU) T _ (α := saUObjC h1 (saUCore0 J hsm G δ h0 hmono hA hδ hδ0 hG hβ))
    (mem_singleton _) (saU_metrizable T)

theorem saU_tangentFaithful : ∀ (α : (CC).Obj), ∀ Ψ ∈ (UU).F α,
    ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y := by
  intro α Ψ hΨ y g _ _
  obtain rfl := mem_singleton_iff.1 hΨ
  exact Subsingleton.elim (α := PUnit.{2}) _ _

theorem saU_locallyFaithful : ∀ (α : (CC).Obj), ∀ Ψ ∈ (UU).F α, IsLocallyFaithful Ψ := by
  intro α Ψ hΨ g _ _
  obtain rfl := mem_singleton_iff.1 hΨ
  exact Subsingleton.elim (α := PUnit.{2}) _ _

variable (om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- **The polyfold structure of `Z` on the full set `O`**, with no named proposition (memoir
Theorem 1.6 through `memoir_polyfold_structure`): Proposition 3.10, Theorem 3.13 for the
core-smoothness `saCCS`, `CSClosed`, `PointFinite`, Theorems 3.22 and 1.6 (second
countability), and the faithfulness of the actions hold; `Z` is metrizable, with (ZHOU),
effective, with its polyfold class. -/
theorem memoir_polyfold_structure_saU :
    ∃ (hm : @MetrizableSpace (CC).OrbitSpace
        ((basicOf (UU) (saUT om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1)).natTop
          (saUU_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1))),
      (basicOf (UU) (saUT om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1)).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
        Nonempty (PolyfoldClass ((basicOf (UU)
          (saUT om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1)).toGCTOfMetrizable
            (saUU_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1)
              hm).toGroupoidStr.OrbitSpace) :=
  memoir_polyfold_structure (saUU_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1)
    saU_theorem_3_13 (saC_csClosed _) saU_pointFinite (saU_theorem_3_22 _)
    (saU_theorem_1_6_sc _) saU_tangentFaithful saU_locallyFaithful

end Thm16

/-! ## 3. The construction with the two families -/

section Two

variable {om : SymplecticForm E E} {J : AlmostComplexStructure E E} {q : E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} {hsm : NeckSmooth A} {G : GlueDataN A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hA : IsStdNeck A} {hδ : ∀ m, δ m < 2 * Real.pi} {hδ0 : 0 < δ 0} {hG : GlueCharts A}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {h1 : ∀ j, A.s0 j = 1} {h : ℝ} (hh : 0 ≤ h)

local notation "CC" => saUCat om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1
local notation "UU" => saCU om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh

/-- **Memoir Theorem 1.6, second countability, for the construction with the two families**,
for every transition data. -/
theorem saCU_theorem_1_6_sc_shrink (T : (UU).TransitionData) :
    Theorem_1_6_sc (UU) T
      (saCU_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh) :=
  saSep_secondCountable (UU) T _ (α := saUObjC h1 (saUCore0 J hsm G δ h0 hmono hA hδ hδ0 hG hβ))
    (Or.inl rfl) (saCU_metrizable hh T)

theorem saCU_tangentFaithful : ∀ (α : (CC).Obj), ∀ Ψ ∈ (UU).F α,
    ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y := by
  intro α Ψ hΨ y g _ _
  rcases saCU_cases hh ⟨α, hΨ⟩ with rfl | rfl <;> exact Subsingleton.elim (α := PUnit.{2}) _ _

theorem saCU_locallyFaithful : ∀ (α : (CC).Obj), ∀ Ψ ∈ (UU).F α, IsLocallyFaithful Ψ := by
  intro α Ψ hΨ g _ _
  rcases saCU_cases hh ⟨α, hΨ⟩ with rfl | rfl <;> exact Subsingleton.elim (α := PUnit.{2}) _ _

variable (om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1) in
/-- **The polyfold structure of `Z` for the construction with the two families** (`O` and the
full set `O'` of the shrunken disks), with no named proposition: all the hypotheses of
`memoir_polyfold_structure` hold; `Z` is metrizable, with (ZHOU), effective, with its polyfold
class. -/
theorem memoir_polyfold_structure_saCU_shrink :
    ∃ (hm : @MetrizableSpace (CC).OrbitSpace
        ((basicOf (UU) (saCUT om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh)).natTop
          (saCU_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh))),
      (basicOf (UU) (saCUT om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh)).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
        Nonempty (PolyfoldClass ((basicOf (UU)
          (saCUT om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh)).toGCTOfMetrizable
            (saCU_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh)
              hm).toGroupoidStr.OrbitSpace) :=
  memoir_polyfold_structure
    (saCU_hasClassUniformizers om J hsm G δ h0 hmono hA hδ hδ0 hG hβ h1 hh)
    (saCU_theorem_3_13_shrink hh) (saC_csClosed _) (saCU_pointFinite hh) (saCU_theorem_3_22 hh _)
    (saCU_theorem_1_6_sc_shrink hh _) (saCU_tangentFaithful hh) (saCU_locallyFaithful hh)

end Two

/-! ## 4. Witnesses -/

section Witness

/-- The conclusion of `memoir_polyfold_structure`: `Z` is metrizable, with (ZHOU), effective,
with its polyfold class. -/
def SaSepPolyfold {C : GroupoidalCategory.{1}} (U : C.UniformizerConstruction)
    (T : U.TransitionData) (hB : U.HasClassUniformizers) : Prop :=
  ∃ (hm : @MetrizableSpace C.OrbitSpace ((basicOf U T).natTop hB)),
    (basicOf U T).IsZhou ∧ (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
        Nonempty (PolyfoldClass ((basicOf U T).toGCTOfMetrizable hB hm).toGroupoidStr.OrbitSpace)

/-- **Witness on the full set `O`**: for every `ω`, `J` and `q`, with the weights
`δ_m = π - 1/(m+2)` and the standard cut-off, there are an atlas with the standard neck charts
and all shifts `s₀ⱼ = 1` and gluing data such that Theorem 1.6 (second countability) holds for
`saUU` and every transition data, and `Z` has the polyfold structure. -/
theorem memoir_polyfold_structure_saU_uncond (om : SymplecticForm E E)
    (J : AlmostComplexStructure E E) (q : E) :
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => q)) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1),
      (∀ T, Theorem_1_6_sc
        (saUU om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1) T
        (saUU_hasClassUniformizers om J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1)) ∧
      SaSepPolyfold
        (saUU om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1)
        (saUT om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1)
        (saUU_hasClassUniformizers om J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1) := by
  obtain ⟨A, hA, hs, hG, hsm, ⟨G⟩, -⟩ := saU_exists_glueAtlas_one (E := E) q
  exact ⟨A, hsm, G, hA, hG, hs, fun T => saU_theorem_1_6_sc T,
    memoir_polyfold_structure_saU om J hsm G _ _ _ hA _ _ hG _ hs⟩

/-- **Witness for the construction with the two families**: for every `ω`, `J`, `q` and
`h > 0`, with the weights `δ_m = π - 1/(m+2)` and the standard cut-off, there are an atlas and
gluing data such that Theorem 1.6 (second countability) holds for `saCU h` and every
transition data, and `Z` has the polyfold structure. -/
theorem memoir_polyfold_structure_saCU_shrink_uncond (om : SymplecticForm E E)
    (J : AlmostComplexStructure E E) (q : E) {h : ℝ} (hh0 : 0 < h) :
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => q)) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1),
      (∀ T, Theorem_1_6_sc
        (saCU om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 hh0.le) T
        (saCU_hasClassUniformizers om J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 hh0.le)) ∧
      SaSepPolyfold
        (saCU om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 hh0.le)
        (saCUT om J hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG Neck.isCutoff_stdCutoff h1 hh0.le)
        (saCU_hasClassUniformizers om J hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG
          Neck.isCutoff_stdCutoff h1 hh0.le) := by
  obtain ⟨A, hA, hs, hG, hsm, ⟨G⟩, -⟩ := saU_exists_glueAtlas_one (E := E) q
  exact ⟨A, hsm, G, hA, hG, hs, fun T => saCU_theorem_1_6_sc_shrink hh0.le T,
    memoir_polyfold_structure_saCU_shrink om J hsm G _ _ _ hA _ _ hG _ hs hh0.le⟩

end Witness

end GWMemoir
