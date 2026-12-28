import SFT.Marked.StokesOver
import Polyfold.Chapter9.HemisphereBoundaryMeasure

/-!
# An example for Stokes' theorem with faces: the closed hemisphere

HWZ, *Polyfold and Fredholm Theory* (2021), Definition 9.3.8, Theorems 9.5.15, 9.5.17; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 16.

* **`exists_stokes_faces`**: the hypotheses of `TameOrientedOver.stokes_faces` hold for the closed hemisphere in the half space `{x₀ ≥ 0} ⊆ ℝ³`, of dimension two, with a nonempty boundary, the equator.
-/

set_option autoImplicit false

open Set Function Topology TopologicalSpace

namespace Polyfold

open EpGroupoid MPolyfold Hemisphere EP

/-- **Example.** The closed hemisphere, with its orientation, is given by data over the whole half space in the sense of `TameOrientedOver`. Its support is compact, its boundary is nonempty, it is transversal to the boundary, and the constant function is a label of the faces; so the
integral of `dω` is the integral of `ω` over the only face, the equator. -/
theorem exists_stokes_faces : ∃ (V : Set AH.Obj) (Θ : AH.Obj → ℚ) (T : AH.Obj → AH.X.PObj.OrTangent →₀ ℚ) (h : AH.X.TameOrientedOver (1 + 1) V Θ T) (hc : IsCompact (AH.X.π '' (V ∩ supp Θ))),
    AH.IsTransversal V Θ T ∧ AH.IsFaceLabel V Θ (fun _ => ()) ∧ (AH.face V Θ (fun _ => ()) ()).Nonempty ∧ ∀ ω : AH.epFormsInfty 1,
      (AH.epFormsInftyEval (1 + 1)).tameBranchedIntegral (Nat.succ_pos 1) (h.isBranched hc) (h.isCompactBranched hc) h.isOrientation h.exists_represents (AH.epFormsInftyD 1 ω) = h.boundaryMeasure AH one_pos hc ω (AH.face V Θ (fun _ => ()) ()) := by
  have h : AH.X.TameOrientedOver (1 + 1) univ thetaH TH := tameOrientedOver_of_global isOpen_univ (GroupoidStr.isSaturated_trivial _) isBranchedEpSubgroupoid_thetaH isOrientation_thetaH hloc
  have hc : IsCompact (AH.X.π '' (univ ∩ supp thetaH)) := by rw [univ_inter]; exact isCompactBranched_thetaH
  have hdeg : ∀ y : Q3, y ∈ equator → Ph.degIndex y = 1 := fun y hy => le_antisymm (Ph_degIndex_le y) ((Ph_mem_boundary_iff y).2 hy.2)
  have ht : AH.IsTransversal univ thetaH TH := by
    rintro y ⟨-, hy⟩ - g hg hcod
    rw [supp_thetaH] at hy
    have h1 : TH y = Finsupp.single (hemiOrientation.tangent y) 1 := if_pos hy
    have h3 : g = hemiOrientation.tangent y := by
      have h4 : g ∈ (Finsupp.single (hemiOrientation.tangent y) (1 : ℚ)).support := h1 ▸ hg
      exact Finset.mem_singleton.1 (Finsupp.support_single_subset h4)
    subst h3
    have h2 := (hemiOrientation.hasReducedCodim_iff_mem_boundaryStratum hy).1 hcod
    rw [boundaryStratum_hemi] at h2
    exact hdeg y h2
  have hℓ : AH.IsFaceLabel univ thetaH (fun _ => ()) := ⟨fun _ => rfl, fun _ _ _ => Filter.Eventually.of_forall fun _ _ _ => rfl⟩
  refine ⟨univ, thetaH, TH, h, hc, ht, hℓ, ?_, fun ω => ?_⟩
  · obtain ⟨R, -⟩ := theorem_7_1_13 (trivial Ph) pt0 isOpen_univ (mem_univ _)
    have h1 : pt0 ∈ supp (AH.X.boundaryTheta thetaH) := (hemiTame pt0_mem_hemi R).boundarySheet_subset_supp_boundaryTheta () (by
      erw [hemiTame_boundarySheet]; exact ⟨pt0_mem_equator, R.mem_U⟩)
    exact ⟨⟨AH.X.π pt0, pt0, by rw [indicator_univ]; exact h1, rfl⟩, pt0, rfl, hdeg _ pt0_mem_equator, rfl⟩
  · rw [h.stokes_faces AH one_pos hc ht hℓ {()} (fun _ _ _ => Finset.mem_singleton_self _) ω, Finset.sum_singleton]

end Polyfold
