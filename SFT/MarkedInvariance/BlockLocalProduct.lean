import SFT.MarkedInvariance.BlockStokesFaces
import SFT.MarkedInvariance.BlockLocalCount
import SFT.MarkedInvariance.BlockSplit
import SFT.MarkedInvariance.BlockTypeSums
import SFT.Marked.InteriorMeasure

/-!
# The product formula at the faces of the blocks: the measures and the local statement

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8, 2.2 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1, 15.4 and 18.4; HWZ, *Polyfold and Fredholm Theory* (2021), Theorems 9.5.1 and 9.5.4.

* `blockMeasure`: the measure of `τ ∧ Ω_w(b)` on the solutions in the class `a` of buildings `b ⊔ c` with a marked sphere `c`; `0` if an end is bad or an odd orbit occurs twice at the ends of one sign. `exists_blockMeasure`: it is a signed measure which lives on the solutions with one floor. `blockIntegral_eq_blockMeasure`: its value on the whole space is the integral of the block.
* `blockFaceMeasure`: the boundary measure of `τ ∧ Ω_w(b)` for the class `B`.
* **`UpperLocalProduct`**, **`LowerLocalProduct`**: near each pair `(v, u)` of a connected curve and a block, with the block above or below, the boundary measures of the buildings `join v u M` with the invariant `i`, summed over their classes, are the products of the two measures, with the signs of `upperCoeff`, `lowerCoeff`. Here these statements are only defined.

The connected curve is not a constant sphere with three marked points: joined with a block such a curve gives a building with two spheres, and this is not a building `b ⊔ c`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

variable {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {hn : 2 ≤ n} {hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions}

/-! ## 1. The measures of the blocks -/

section Block

variable (h : PerturbationOver R 𝒰 Λ) {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {L : Multiset (OrbitsStar H) → List (Good H)} (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 L)
  {ρ : ℝ → ℝ} (hρ : IsRise ρ) {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1))
  (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)) (hβ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (β i)) {k : ℕ} (η : ManifoldForm 𝓘(ℝ, E) Q k) (hη : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ η) (hk : 0 < k)

/-- The ends of both signs are good, and no odd orbit occurs twice at the ends of one sign. -/
def BClass.EndsOK (par : orbits H → ZMod 2) (a : BClass H) : Prop := GoodEnds par a.1.2.2.1 ∧ GoodEnds par a.1.2.2.2

open Classical in
/-- **The measure of `τ ∧ Ω_w(b)` on the solutions in the class `a`**, for a set `K` of buildings; `0` if the ends of `a` are not good. -/
def blockMeasure (a : BClass H) (w : List τ) (K : Set (BldSpace δ)) : ℝ :=
  if ha : a.EndsOK 𝔉.orbPar then h.partMeasure (𝒪.isOr a (k + wordDeg d w) ha.1 ha.2) ⟨sphereBlockForm R hρ Θ β η w, sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη w⟩ K else 0

theorem blockMeasure_of_not {a : BClass H} (ha : ¬ a.EndsOK 𝔉.orbPar) (w : List τ) (K : Set (BldSpace δ)) : blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη a w K = 0 := dif_neg ha

/-- **The measure `blockMeasure`** is a signed measure on the Borel sets which lives on the solutions with one floor. -/
theorem exists_blockMeasure (a : BClass H) (w : List τ) :
    ∃ (f : @SignedMeasure (BldSpace δ) (borel _)) (I : Set (BldSpace δ)), MeasurableSet[borel (BldSpace δ)] I ∧ I ⊆ interiorSet 𝒰 Λ a ∧ (∀ D, MeasurableSet[borel (BldSpace δ)] D → Disjoint D I → f D = 0) ∧
      ∀ K, MeasurableSet[borel (BldSpace δ)] K → f K = blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη a w K := by
  by_cases ha : a.EndsOK 𝔉.orbPar
  · obtain ⟨f, I, h1, h2, h3, h4⟩ := h.exists_signedMeasure (𝒪.isOr a (k + wordDeg d w) ha.1 ha.2) ⟨sphereBlockForm R hρ Θ β η w, sphereBlockForm_mem_epForms R hρ Θ β hΘ hβ η hη w⟩
    refine ⟨f, I, h1, h2, h3, fun K hK => (h4 K hK).trans ?_⟩
    rw [blockMeasure, dif_pos ha]
  · refine ⟨0, ∅, @MeasurableSet.empty _ (borel _), empty_subset _, fun _ _ _ => rfl, fun K _ => ?_⟩
    rw [blockMeasure, dif_neg ha]; rfl

/-- **The integrals of the blocks are the total values of the measures.** -/
theorem blockIntegral_eq_blockMeasure (hL : ∀ s, AllGood s → (((L s).map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = s) (a : BClass H) (w : List τ) :
    h.blockIntegral hn hR 𝔉 hρ Θ β hΘ hβ η hη a ((L a.1.2.2.1).map fun g => some g.1) ((L a.1.2.2.2).map fun g => some g.1) w = blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη a w univ := by
  by_cases ha : a.EndsOK 𝔉.orbPar
  · rw [h.blockIntegral_eq hn hR 𝔉 hρ Θ β hΘ hβ η hη ⟨ha.1, ha.2, (hL _ ha.1.1).symm, (hL _ ha.2.1).symm⟩ w (𝒪.isOr a _ ha.1 ha.2) (𝒪.lists a _ ha.1 ha.2), blockMeasure, dif_pos ha]
    exact (h.partMeasure_univ _ _).symm
  · rw [blockMeasure, dif_neg ha, PerturbationOver.blockIntegral, PerturbationOver.endsValue, dif_neg fun h1 => ha ⟨h1.goodN, h1.goodP⟩]

open Classical in
/-- **The boundary measure of `τ ∧ Ω_w(b)`** on the solutions of the class `B` of index `k + deg w + 1`; `0` if the ends of `B` are not good. -/
def blockFaceMeasure (w : List τ) (B : BClass H) :
    @SignedMeasure (R.S.A.baseEP.bdOver (indexClassPart R 𝒰 B (k + wordDeg d w + 1 : ℕ)) (modelTheta R Λ)) (R.S.A.baseEP.bdSigma (k + wordDeg d w) (indexClassPart R 𝒰 B (k + wordDeg d w + 1 : ℕ)) (modelTheta R Λ)) :=
  if hB : B.EndsOK 𝔉.orbPar then h.boundaryMeasure (Nat.add_pos_left hk (wordDeg d w)) subset_rfl (𝒪.isOr B _ hB.1 hB.2) (h.isCompact_support_index hR (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 _) (sphereBlockClass R hρ Θ β hΘ hβ η hη w) else 0

end Block

/-! ## 2. The local product formula -/

section Local

variable {𝒰₀ 𝒰₁ : Set (BldSpace δ)} {Λ₀ Λ₁ : FormSpace δ → ℚ≥0} (h : SpherePerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (h₀ : ConsistentPerturbation R 𝒰₀ Λ₀) (h₁ : ConsistentPerturbation R 𝒰₁ Λ₁)
  {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {hN : H.IsNondegenerate} {τ : Type*} {odd : τ → Prop} (I : ClassIntegrals hN 𝔉.orbPar odd ℝ)
  (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 I.L) (𝒪₀ : ClassOrientations R 𝒰₀ hn hR 𝔉 I.L) (𝒪₁ : ClassOrientations R 𝒰₁ hn hR 𝔉 I.L)
  {ρ : ℝ → ℝ} (hρ : IsRise ρ) {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1))
  (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)) (hβ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (β i)) (hΘ₁ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i + primD (β i)))
  {k : ℕ} (η : ManifoldForm 𝓘(ℝ, E) Q k) (hη : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ η) (hk : 0 < k) (i : Invariants H) (w : List τ) (a a' : BClass H)

/-- The number for all faces with the invariant `i`: the sign of the word of the ends. -/
def invSign : ℝ := ((ClassIntegrals.endSign (vars hN 𝔉.orbPar) (I.L i.2.1) (I.L i.2.2) : ℚ) : ℝ)

/-- **The product formula with a connected curve for `Λ₀` below and a block above**, near each pair of solutions with one floor in the classes `a`, `a'`. All partial matchings with the invariant `i` occur, also the empty one; the classes `B` of the joined buildings are summed. The curve is not a constant sphere with three marked points. -/
def UpperLocalProduct : Prop := ∀ v₀ u₀ : Building H 3 (δ.δ 0).δ, v₀.data.top = 0 → u₀.data.top = 0 → IsSolutionFor 𝒰₀ Λ₀ v₀ → IsSolutionFor 𝒰 Λ u₀ → v₀.cls = a → u₀.cls = a' → a.IsConn → a.inv ≠ sphereInv →
  ∃ E ∈ @nhds (BldSpace δ) _ (buildingClass δ v₀), ∃ F ∈ @nhds (BldSpace δ) _ (buildingClass δ u₀), ∀ K ⊆ E, ∀ K' ⊆ F, MeasurableSet[borel (BldSpace δ)] K → MeasurableSet[borel (BldSpace δ)] K' →
    (∀ B ∈ (h.finite_cls i).toFinset, MeasurableSet[R.S.A.baseEP.bdSigma (k + wordDeg d w) (indexClassPart R 𝒰 B (k + wordDeg d w + 1 : ℕ)) (modelTheta R Λ)] (bdPart R 𝒰 Λ B (k + wordDeg d w) (floorJoinSet a a' K K'))) ∧
    ∑ B ∈ (h.finite_cls i).toFinset, blockFaceMeasure h.over 𝒪 hρ Θ β hΘ hβ η hη hk w B (bdPart R 𝒰 Λ B (k + wordDeg d w) (floorJoinSet a a' K K')) =
      invSign I i * (joinWeight I i a a' : ℝ) * splitSum w (upperCoeff d k w) (fun w' => classMeasure h₀ 𝒪₀ Θ hΘ a w' K) fun w' => blockMeasure h.over 𝒪 hρ Θ β hΘ hβ η hη a' w' K'

/-- **The product formula with a block below and a connected curve for `Λ₁` above.** The forms on the curve are `Θ_i + dβ_i`. -/
def LowerLocalProduct : Prop := ∀ v₀ u₀ : Building H 3 (δ.δ 0).δ, v₀.data.top = 0 → u₀.data.top = 0 → IsSolutionFor 𝒰 Λ v₀ → IsSolutionFor 𝒰₁ Λ₁ u₀ → v₀.cls = a → u₀.cls = a' → a'.IsConn → a'.inv ≠ sphereInv →
  ∃ E ∈ @nhds (BldSpace δ) _ (buildingClass δ v₀), ∃ F ∈ @nhds (BldSpace δ) _ (buildingClass δ u₀), ∀ K ⊆ E, ∀ K' ⊆ F, MeasurableSet[borel (BldSpace δ)] K → MeasurableSet[borel (BldSpace δ)] K' →
    (∀ B ∈ (h.finite_cls i).toFinset, MeasurableSet[R.S.A.baseEP.bdSigma (k + wordDeg d w) (indexClassPart R 𝒰 B (k + wordDeg d w + 1 : ℕ)) (modelTheta R Λ)] (bdPart R 𝒰 Λ B (k + wordDeg d w) (floorJoinSet a a' K K'))) ∧
    ∑ B ∈ (h.finite_cls i).toFinset, blockFaceMeasure h.over 𝒪 hρ Θ β hΘ hβ η hη hk w B (bdPart R 𝒰 Λ B (k + wordDeg d w) (floorJoinSet a a' K K')) =
      invSign I i * (joinWeight I i a a' : ℝ) * splitSum w (lowerCoeff d k w) (fun w' => blockMeasure h.over 𝒪 hρ Θ β hΘ hβ η hη a w' K) fun w' => classMeasure h₁ 𝒪₁ (fun i => Θ i + primD (β i)) hΘ₁ a' w' K'

end Local

end SFT
