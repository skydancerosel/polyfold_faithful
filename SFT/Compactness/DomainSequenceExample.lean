import SFT.Compactness.DomainSequence
import SFT.Building.OrderedBreaking

/-!
# An example for the domains of a sequence

The sequence of planes of `Ellipsoid.exists_orderedBreaking`, which breaks into a building of height two, satisfies the hypotheses of `exists_domainSequence`.  So the structures `DomainSequence`, `DecayConstants.IsGood` and `PointsDecay` occur for a sequence of holomorphic curves which are not constant.
-/

set_option autoImplicit false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SFT.Orbit

noncomputable section

namespace SFT.Compactness

open Ellipsoid

/-- **An example**: a sequence of planes for the ellipsoid with weights `1` and `√2`, which breaks, has a `DomainSequence` with the bounds `PointsDecay`. -/
theorem exists_domainSequence_breaking : ∃ (b : ℝ) (hb : 1 ≤ b) (N : ℕ) (Φ : S3 → RN N) (δ : WeightSelector (ellCJ hb)) (F : ℕ → OrderedBuilding (ellSH hb) (ellCJ hb)) (c : DecayConstants (ellSH hb)) (S : DomainSequence F),
    c.IsGood δ ∧ (∀ i, (F i).HasSignature 0 0) ∧ ∀ i, PointsDecay Φ c (F (S.κ i)).B {x | x ∈ S.T i} := by
  obtain ⟨b, hb, Λ, F, -, hN, hF, -⟩ := exists_orderedBreaking
  obtain ⟨m, e, he, he', he''⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, E3)) (M := S3)
  obtain ⟨δ⟩ := exists_weightSequence (ellCJ hb) hN
  obtain ⟨c, -, hc, key⟩ := exists_domainSequence (ellCJ hb) le_rfl hN (IsProperEmbedding.of_compactSpace he he'.injective he'') (δ.δ 0) one_pos (by linarith [Real.pi_gt_three]) 0 0 Λ
  obtain ⟨S, hS⟩ := key F fun i => ⟨(hF i).1, (hF i).2.1⟩
  exact ⟨b, hb, m, e, δ.δ 0, F, c, S, hc, fun i => (hF i).1, hS⟩

end SFT.Compactness
