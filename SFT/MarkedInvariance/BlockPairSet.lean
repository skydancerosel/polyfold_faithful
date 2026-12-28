import SFT.MarkedInvariance.BlockLocalCount
import SFT.MarkedInvariance.FormCuts
import SFT.Marked.LocalProduct

/-!
# Joined buildings and buildings with given floors

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.4.

* **`inter_floorJoinSet_eq`**: among the buildings with a marked sphere those joined from `K` and `K'` are those with two floors, all of whose trivial cylinders are standard, with the lower floor in `K` and the upper floor in `K'`. For, no component of such a building consists of trivial cylinders only, so that it is joined from its two floors.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation

noncomputable section

namespace SFT

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-- **The buildings with a marked sphere joined from `K` and `K'`** are those with the lower floor in `K` and the upper floor in `K'`. -/
theorem inter_floorJoinSet_eq {W : Set (BldSpace δ)} (hW : W ⊆ hasSphereSet δ) {a a' : BClass H} {K K' : Set (BldSpace δ)} (hK : K ⊆ classSet δ a) (hK' : K' ⊆ classSet δ a') : W ∩ floorJoinSet a a' K K' = W ∩ floorPairSet K K' := by
  ext z
  refine and_congr_right fun hz => ⟨?_, ?_⟩
  · rintro ⟨v, u, hv, hu, M, rfl, nv, nu, -, -, k1, k2⟩
    exact ⟨_, rfl, stdCyl_join hv hu nv nu M, top_join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M, fun h0 => (buildingClass_eq.2 (floorBlock_join_low hv hu M nv)).symm ▸ k1, fun h1 => (buildingClass_eq.2 (floorBlock_join_upp hv hu M nu)).symm ▸ k2⟩
  · rintro ⟨α, rfl, k2, k3, k4, k5⟩
    obtain ⟨hv, hu, M, ⟨f⟩⟩ := (mem_hasSphereSet.1 (hW hz)).exists_join k3 k2
    exact ⟨_, _, hv, hu, M, buildingClass_eq.2 ⟨f.symm⟩, not_isTrivialCyl_floorBlock _, not_isTrivialCyl_floorBlock _, mem_classSet_iff.1 (hK (k4 _)), mem_classSet_iff.1 (hK' (k5 _)), k4 _, k5 _⟩

end SFT
