import SFT.Lift.CanonicalPart
import Polyfold.Chapter16.CanonicalOrientationWitness
import Polyfold.Chapter16.HalfSpaceLocalOrientation

/-!
# An example of an orientation over an open part

HWZ, *Polyfold and Fredholm Theory* (2021), Definition 12.5.4, Theorem 15.4.1.

The section is the graph section over the half plane whose solution set is the half circle, with its orientation, and `Λ` is the zero multisection. The open part `V` is the complement of the origin.

* **`exists_theorem_15_4_1_over`**: all conditions of `theorem_15_4_1_over` hold over `V`, and `V` contains a boundary point of the half plane at which `Θ > 0`; so the theorem gives data over `V` with a boundary.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter

noncomputable section

namespace Polyfold

open EpGroupoid SBLocalization StrongBundleEquivalenceExamples HalfSpaceBundle

/-- **Example**: the half circle in the half plane, over the complement of the origin. -/
theorem exists_theorem_15_4_1_over : ∃ (V : Set (halfSEP 1 1).Obj) (hX : (halfSEP 1 1).X.PObj.IsTame) (hF : (halfSEP 1 1).E.IsScFredholmSectionFunctor halfDiscSection)
    (hft : (halfSEP 1 1).B.IsScFredholmSectionTame halfDiscSection) (hsec : (halfSEP 1 1).B.HasScPlusSectionsThrough) (o : ∀ y (hy : y ∈ (halfSEP 1 1).X.PObj.smoothSet), Orx halfDiscSection hF.2 y hy),
    V ≠ univ ∧ IsOrientationOver hX hF hft hsec V o ∧
    (halfSEP 1 1).X.TameOrientedOver 1 V (fun z => (zeroMultisection (halfSEP 1 1) (halfDiscSection z) : ℚ)) (canonicalOrientation (zeroMultisection (halfSEP 1 1)) hF.2 hsec o) ∧
    ∃ x ∈ V, x ∈ (halfSEP 1 1).X.PObj.boundary ∧ 0 < zeroMultisection (halfSEP 1 1) (halfDiscSection x) := by
  obtain ⟨-, -, ⟨x, hxb, hx⟩, hX, hbump, hF, hft, hΛ, hsec, hinv, ho, hgp, hidx⟩ := theorem_15_4_1_hypotheses_halfSEP
  have hpos : 0 < zeroMultisection (halfSEP 1 1) (halfDiscSection x) := by exact_mod_cast hx
  have h1 : IsOrientationOver hX hF hft hsec univ (halfOrientation contDiff_halfDiscMap) := isOrientationOver_univ_iff.2 ⟨isSectionOrientationLoc_halfOrientationLoc contDiff_halfDiscMap, hinv⟩
  let x₀ : (halfSEP 1 1).Obj := (⟨0, fun _ => le_rfl⟩ : H 1)
  have hx0 : x ≠ x₀ := fun h => by
    have h2 := (zeroMultisection_graphSection_pos_iff (k := 1) (φ := halfDiscMap) x).1 hpos
    rw [h] at h2
    have h3 := congrFun h2 0
    simp [halfDiscMap, x₀] at h3
  have hs : (halfSEP 1 1).X.IsSaturated ({x₀}ᶜ : Set (halfSEP 1 1).Obj) := (halfSEP 1 1).X.isSaturated_iff.2 fun φ hφ => hφ
  have h2 := h1.mono isOpen_compl_singleton hs (subset_univ _)
  refine ⟨{x₀}ᶜ, hX, hF, hft, hsec, _, fun h => ?_, h2, ?_, x, hx0, hxb, hpos⟩
  · have : x₀ ∈ ({x₀}ᶜ : Set (halfSEP 1 1).Obj) := h ▸ mem_univ _
    exact this rfl
  · exact theorem_15_4_1_over h2 hΛ.1 (fun y _ => let ⟨O, k, s, σ, h3, h4, h5⟩ := hΛ.exists_isLocalRepOn y; ⟨O, k, s, σ, h3, h4, h5⟩) (fun y _ h => isInGeneralPositionAt_halfDisc h) fun y _ _ => isIndexAt_halfDisc y

end Polyfold
