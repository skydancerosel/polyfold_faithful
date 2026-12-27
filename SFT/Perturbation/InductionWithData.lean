import SFT.Perturbation.InductionStepProof

/-!
# The data of the induction as a result

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13, 14 and 18. The induction over the classes constructs more than a consistent perturbation: for each class open sets `U ⊆ U⁺`, the functor `Λ_a`, a field of discs, and the conditions (I1)–(I6) of `IsGood` (compact sets of solutions for all `t ∈ [0, 1]`, end-blindness, the collar formula, coherence of the discs, the product formula). A comparison of two perturbations needs these data on the faces, so they are kept here.

* **`PerturbationData R 𝒟`**: the classes without holomorphic buildings have the empty data, and the other classes satisfy (I1)–(I6).
* **`exists_perturbationData`**: such data exist, from the statements `StepStatements` of the induction step.
* **`PerturbationData.consistent`**: the union of the data is a consistent perturbation; `exists_consistentPerturbation_with_data`: both together.
* `PerturbationData.mem_sols_iff_pieces`: for every `t` the solutions are the products of solutions. **`PerturbationData.exists_isHolomorphic`**: for every `t`, if there is a solution with the invariant `ι`, then there is a holomorphic building with the invariant `ι`. `PerturbationData.prodSols_eq_empty`: a class without holomorphic buildings has no products of solutions.
* `perturbationData_empty`: the empty data, if there are no holomorphic buildings at all.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-- **The result of the induction with all its data**, for the straightening `stdRho`. -/
structure PerturbationData {K : Type} [DataKeys δ K] (R : CRRep δ) (𝒟 : K → ClassData δ) : Prop where
  /-- The empty keys have the empty data; for the classes as keys these are the classes without holomorphic buildings. -/
  empty : ∀ a, DataKeys.IsEmpty (δ := δ) a → 𝒟 a = ClassData.empty
  /-- The other keys satisfy (I1)–(I6). -/
  good : ∀ a, ¬ DataKeys.IsEmpty (δ := δ) a → IsGood R stdRho 𝒟 a

/-- **The data exist** for every type of keys, if the statements of the induction step hold. `Q` has the dimension `2 n - 1`, `n ≥ 2`. -/
theorem exists_perturbationData {K : Type} [DataKeys δ K] (hn : 2 ≤ n) (hc : ModuliCompact δ) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (I : StepStatements K R) :
    ∃ 𝒟 : K → ClassData δ, PerturbationData R 𝒟 := by
  obtain ⟨𝒟, h0, hg⟩ := exists_isGood hc fun _ ha => inductionStep I hn hc hR ha
  exact ⟨𝒟, h0, hg⟩

namespace PerturbationData

variable {R : CRRep δ} {𝒟 : BClass H → ClassData δ}

/-- **The data give a consistent perturbation**, with `𝒰 = ⋃ U_a` and `Λ = Λ_a` on the class `a`. -/
theorem consistent (h : PerturbationData R 𝒟) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) : ConsistentPerturbation R (unionU 𝒟) (unionΛ 𝒟) :=
  consistentPerturbation_union h.empty h.good (isTameFredholm_dbarJ hn δ R hR).1

/-- For every `t` the solutions are the products of solutions. -/
theorem mem_sols_iff_pieces (h : PerturbationData R 𝒟) {α : Building H 3 (δ.δ 0).δ} {t : ℝ} :
    (buildingClass δ α, t) ∈ (𝒟 α.cls).sols ↔ α.CylHolomorphic ∧ ∀ p, (buildingClass δ (α.piece p), t) ∈ (𝒟 (α.piece p).cls).sols :=
  SFT.mem_sols_iff_pieces h.empty h.good

/-- For every class the set of the solutions `(x, t)`, `t ∈ [0, 1]`, is compact. -/
theorem isCompact_sols (h : PerturbationData R 𝒟) (a : BClass H) : IsCompact (𝒟 a).sols := by
  by_cases ha : a ∈ emptyClasses δ
  · rw [h.empty a ha, ClassData.sols_empty]; exact isCompact_empty
  · exact (h.good a ha).compact

/-- **For every `t`, a solution has the invariant of a holomorphic building.** The same holds for each of its pieces, by `mem_sols_iff_pieces`. -/
theorem exists_isHolomorphic (h : PerturbationData R 𝒟) {α : Building H 3 (δ.δ 0).δ} {t : ℝ} (hα : (buildingClass δ α, t) ∈ (𝒟 α.cls).sols) :
    ∃ β : Building H 3 (δ.δ 0).δ, β.IsHolomorphic ∧ β.inv = α.inv := by
  have h1 := notMem_emptyClasses h.empty hα.1
  exact maxHeight_ne_zero_iff.1 fun h2 => h1 (by rw [← Building.height_cls] at h2; exact h2)

/-- A class without holomorphic buildings has no products of solutions. -/
theorem prodSols_eq_empty (h : PerturbationData R 𝒟) {a : BClass H} (ha : a ∈ emptyClasses δ) : prodSols 𝒟 a = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro ⟨z, t⟩ ⟨α, -, h2, -, -, h5⟩
  exact cls_notMem_of_pieces (α := α) (fun p => notMem_emptyClasses h.empty (h5 p).1) (h2 ▸ ha)

end PerturbationData

/-- **The data and the consistent perturbation** which is given by them, from the statements of the induction step. -/
theorem exists_consistentPerturbation_with_data (hn : 2 ≤ n) (hc : ModuliCompact δ) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (I : StepStatements (BClass H) R) :
    ∃ 𝒟 : BClass H → ClassData δ, PerturbationData R 𝒟 ∧ ConsistentPerturbation R (unionU 𝒟) (unionΛ 𝒟) := by
  obtain ⟨𝒟, h⟩ := exists_perturbationData hn hc R hR I
  exact ⟨𝒟, h, h.consistent hn hR⟩

/-- The empty data, if there are no holomorphic buildings. -/
theorem perturbationData_empty (R : CRRep δ) (h : ∀ α : Building H 3 (δ.δ 0).δ, ¬ α.IsHolomorphic) : PerturbationData R (fun _ : BClass H => ClassData.empty) where
  empty _ _ := rfl
  good a ha := absurd (by
    by_contra h1
    obtain ⟨β, h2, -⟩ := maxHeight_ne_zero_iff.1 (show maxHeight δ a.inv ≠ 0 from h1)
    exact h β h2) ha

end SFT
