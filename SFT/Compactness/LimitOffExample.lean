import SFT.Compactness.LimitOffSequence
import SFT.Building.OrderedBreaking

/-!
# An example for the limit off the special points

The sequence of planes of `Ellipsoid.exists_orderedBreaking`, which breaks into a building of height two, satisfies the hypotheses of `exists_limitOff` and `exists_limitData`.  So the structures `LimitOff` and `LimitData` occur for a sequence of holomorphic curves which are not constant.
-/

set_option autoImplicit false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SFT.Orbit

noncomputable section

namespace SFT.Compactness

open Ellipsoid

/-- **An example**: a sequence of planes for the ellipsoid with weights `1` and `√2`, which breaks, has a subsequence with a limit off the special points. -/
theorem exists_limitOff_breaking : ∃ (b : ℝ) (hb : 1 ≤ b) (F : ℕ → OrderedBuilding (ellSH hb) (ellCJ hb)) (F₀ : OrderedBuilding (ellSH hb) (ellCJ hb)) (S : DomainSequence F) (σ : ℕ → S.D.X.S → ℝ) (a₀ : S.D.X.S → ℝ) (u₀ : S.D.X.S → S3) (fl : S.D.X.S → ℕ),
    (∀ i, (F i).HasSignature 0 0) ∧ F₀.B.top = 1 ∧ F₀.LimitOf F ∧ LimitOff (fun i => F (S.κ i)) S.added S.D σ a₀ u₀ fl S.orb := by
  obtain ⟨b, hb, Λ, F, F₀, hN, hF, -, h1, -, h2⟩ := exists_orderedBreaking
  obtain ⟨m, e, he, he', he''⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, E3)) (M := S3)
  obtain ⟨δ⟩ := exists_weightSequence (ellCJ hb) hN
  obtain ⟨c, -, -, key⟩ := exists_limitOff (ellCJ hb) le_rfl hN (IsProperEmbedding.of_compactSpace he he'.injective he'') (δ.δ 0) one_pos (by linarith [Real.pi_gt_three]) 0 0 Λ
  obtain ⟨S, σ, a₀, u₀, fl, -, h⟩ := key F fun i => ⟨(hF i).1, (hF i).2.1⟩
  exact ⟨b, hb, F, F₀, S, σ, a₀, u₀, fl, fun i => (hF i).1, h1, h2, h⟩

/-- **An example for the limit data**: the same sequence of planes, which breaks, has a subsequence with limit data. -/
theorem exists_limitData_breaking : ∃ (b : ℝ) (hb : 1 ≤ b) (F : ℕ → OrderedBuilding (ellSH hb) (ellCJ hb)) (F₀ : OrderedBuilding (ellSH hb) (ellCJ hb)) (S : DomainSequence F) (σ : ℕ → S.D.X.S → ℝ) (a₀ : S.D.X.S → ℝ) (u₀ : S.D.X.S → S3) (fl : S.D.X.S → ℕ),
    (∀ i, (F i).HasSignature 0 0) ∧ F₀.B.top = 1 ∧ F₀.LimitOf F ∧ LimitOff (fun i => F (S.κ i)) S.added S.D σ a₀ u₀ fl S.orb ∧
      LimitData (E := E3) S.D (fun i => (F (S.κ i)).B.a) (fun i => (F (S.κ i)).B.u) (fun i => (F (S.κ i)).areaOn (S.added i)) σ a₀ u₀ := by
  obtain ⟨b, hb, Λ, F, F₀, hN, hF, -, h1, -, h2⟩ := exists_orderedBreaking
  obtain ⟨m, e, he, he', he''⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, E3)) (M := S3)
  obtain ⟨δ⟩ := exists_weightSequence (ellCJ hb) hN
  obtain ⟨_, _, _, _, -, -, -, -, key⟩ := exists_limitData (ellCJ hb) le_rfl hN (IsProperEmbedding.of_compactSpace he he'.injective he'') (δ.δ 0) one_pos (by linarith [Real.pi_gt_three]) 0 0 Λ
  obtain ⟨S, σ, a₀, u₀, fl, -, -, h, h'⟩ := key F fun i => ⟨(hF i).1, (hF i).2.1⟩
  exact ⟨b, hb, F, F₀, S, σ, a₀, u₀, fl, fun i => (hF i).1, h1, h2, h, h'⟩

end SFT.Compactness
