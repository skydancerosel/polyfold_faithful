import SFT.Perturbation.InductionSolutionsVanish
import SFT.Perturbation.PiecesNearHolomorphic

/-!
# The pieces of the solutions of the collar formula, for targets of dimension at least five

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.8, D2.4.

**`piecesNear_of_collar'`**: `piecesNear_of_collar` with the theorem `piecesNearOfHolomorphic` in place of the hypothesis `PiecesNearOfHolomorphic p`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} [HasProperEmbedding E Q] [CompactSpace Q]

/-- **The pieces of the solutions of the collar formula near `p`** are near the parts of `p`, for `2 ≤ n`; from `CollarExists` and `CollarUnique`. -/
theorem piecesNear_of_collar' (hn : 2 ≤ n) {K : Type} [PartKeys δ K] {R : CRRep δ} (hE : CollarExists K R) (hU : CollarUnique K R) (hc : ModuliCompact δ) {𝒟 : K → ClassData δ} {a : K} (h𝒟 : EarlierGood R stdRho 𝒟 a) {p : Building H 3 (δ.δ 0).δ} {t : ℝ} (hp : (buildingClass δ p, t) ∈ prodSols 𝒟 a)
    {Λ : FormSpace δ → ℚ≥0} (hΛ : IsCollar stdRho 𝒟 a p Λ) :
    ∃ (X : ChartData δ) (Φ : Building.Iso p (X.glued X.center X.center_mem)), X.IsFull ∧ ∀ 𝒞 : PartCover Φ a, ∀ᶠ r in 𝓝 X.center, ∀ hr : r ∈ X.O,
      (∃ (s : ℝ) (e : (X.glued r hr).Forms), 0 < Λ (formClass (X.glued r hr) e) ∧ (X.glued r hr).cr = s • e) → letI := DataKeys.part a (X.glued r hr); 𝒞.AllNear hr fun i c => 𝒞.StronglyNear i hr c :=
  piecesNear_of_collar hE hU hc h𝒟 hp (piecesNearOfHolomorphic hn p a) hΛ

end SFT
