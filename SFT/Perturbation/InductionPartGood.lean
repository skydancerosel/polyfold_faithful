import SFT.Perturbation.InductionOneFloorCollar
import SFT.Perturbation.InductionStepBasics

/-!
# The parts of a product of solutions have good decompositions

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.7, D1.11.

Let `y` be a connected building whose pieces are solutions for one parameter `t`, and let the data of its class and of the classes of its pieces satisfy the conditions of the step. **`nearGood_part`**: near `y` there are decompositions near the identity which depend continuously on the point, carry the fields of discs of the pieces to the field of the class of `y`, and satisfy the collar formula for the functor of the class of `y`.
If `y` has at least two floors, then it is a product of solutions, and these are the conditions (I3) and (I6). If `y` has one floor, then it is its only piece, and the statement is the end-blindness (I4).

*Hypotheses*: the uniqueness of the decompositions (`UniqueEndsNearId`), their existence (`NearDecompositionCont`), and for one floor the straightened members (`HasStraightMembers`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} [HasProperEmbedding E Q] [CompactSpace Q]
  {R : CRRep δ} {K : Type} [DataKeys δ K] {𝒟 : K → ClassData δ} {a : K}

/-- The fields of discs of the classes of the pieces are defined near the pieces, if the pieces are solutions. -/
theorem exists_pieceFields {y : Building H 3 (δ.δ 0).δ} (ha : DataKeys.Mem a y) {t : ℝ} (hp : letI := DataKeys.part a y; ∀ b : y.floorPieces, (buildingClass δ (y.piece b), t) ∈ (𝒟 (DataKeys.key a y b)).sols) (hg : ∀ b, IsGood R stdRho 𝒟 (DataKeys.key a y b)) :
    letI := DataKeys.part a y; ∃ V : y.floorPieces → Set (Building H 3 (δ.δ 0).δ), (∀ b, IsDiscField (V b) (𝒟 (DataKeys.key a y b)).d) ∧ ∀ b, y.piece b ∈ V b := by
  letI := DataKeys.part a y
  choose V h1 h2 using fun b => (hg b).disc (DataKeys.free_key a y ha b)
  exact ⟨V, h1, fun b => h2 b _ ⟨_, hp b, rfl⟩⟩

/-- **Good decompositions near a connected part.** -/
theorem nearGood_part {y : Building H 3 (δ.δ 0).δ} {t : ℝ} (hy : IsGood R stdRho 𝒟 a) (hc : DataKeys.free (δ := δ) a) (ha : DataKeys.Mem a y) (hcyl : y.CylHolomorphic) (hp : letI := DataKeys.part a y; ∀ b : y.floorPieces, (buildingClass δ (y.piece b), t) ∈ (𝒟 (DataKeys.key a y b)).sols) (hg : ∀ b, IsGood R stdRho 𝒟 (DataKeys.key a y b))
    (hU : letI := DataKeys.part a y; UniqueEndsNearId y fun b => (𝒟 (DataKeys.key a y b)).d) (hC : letI := DataKeys.part a y; NearDecompositionCont stdRho y fun b => (𝒟 (DataKeys.key a y b)).d) (hM : ∀ X : ChartData δ, X.IsFull → HasStraightMembers X (𝒟 a).d) :
    letI := DataKeys.part a y; NearGood y (fun b => (𝒟 (DataKeys.key a y b)).d) (fun b => (𝒟 (DataKeys.key a y b)).Λ) (𝒟 a).Λ (𝒟 a).d := by
  letI := DataKeys.part a y
  obtain ⟨V, hV, hVb⟩ := exists_pieceFields ha hp hg
  obtain ⟨W, hW, hW'⟩ := hy.disc hc
  by_cases ht : y.data.top = 0
  · have e1 : ∀ b, DataKeys.key a y b = a := fun b => (DataKeys.piece_iso a y ha hc ht b).1
    have hw : y.IsWhole := fun b => (DataKeys.piece_iso a y ha hc ht b).2
    have hpl : y.IsPlain := ⟨ht, DataKeys.not_isTrivialCyl a y ha hc ht⟩
    let b₀ : y.floorPieces := Classical.arbitrary _
    obtain ⟨f, -⟩ := hw b₀
    have h1 : (buildingClass δ y, t) ∈ (𝒟 a).sols := by
      have h := hp b₀
      rwa [e1 b₀, buildingClass_eq.2 ⟨f⟩] at h
    have h2 : y ∈ W := hW' _ ⟨_, h1, rfl⟩
    have e2 : (fun b : y.floorPieces => (𝒟 (DataKeys.key a y b)).d) = fun _ => (𝒟 a).d := funext fun b => by rw [e1 b]
    have e3 : (fun b : y.floorPieces => (𝒟 (DataKeys.key a y b)).Λ) = fun _ => (𝒟 a).Λ := funext fun b => by rw [e1 b]
    refine nearGood_of hV hVb hW h2 hU hC ?_ ?_
    · rw [e2, e3]; exact isCollarAt_oneFloor (hy.blind hc) hpl hw h1.1 hW h2 hM
    · rw [e2]; exact isCoherentAt_oneFloor (hy.blind hc) hpl hw h1.1 hW h2 hM
  · have h1 : (buildingClass δ y, t) ∈ prodSols 𝒟 a := mem_prodSols.2 ⟨ha, fun _ => Nat.one_le_iff_ne_zero.2 ht, hcyl, hp⟩
    have h2 := h1
    rw [← hy.sols_conn hc] at h2
    exact nearGood_of hV hVb hW (hW' _ ⟨_, h2.1, rfl⟩) hU hC (hy.collar y t h1) (hy.coherent hc y t h1)

end SFT
