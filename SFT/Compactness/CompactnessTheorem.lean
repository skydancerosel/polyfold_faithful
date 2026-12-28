import SFT.Building.InterleaveAssembly
import SFT.Building.PubFromOrdered
import SFT.Compactness.Assembly
import SFT.Compactness.HeightBound
import SFT.Compactness.InsertExists

/-!
# The compactness theorem of symplectic field theory

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), Theorem 10.1; announced in Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.6.

Let `Q` be a closed manifold of dimension `2n - 1` with a stable Hamiltonian structure `H = (λ, ω)` and a compatible complex structure `J` on `ξ = ker λ`. Let `J̃` be the `ℝ`-invariant almost complex structure on `ℝ × Q`. A sequence of stable connected `J̃`-holomorphic buildings of genus `g` with `μ` marked points and bounded energy has a subsequence which converges to a stable connected holomorphic building of genus `g` with `μ` marked points.

* **`orderedCompactness`**: the statement `OrderedCompactness J`, for buildings with ordered marked points and ordered free punctures.
* **`exists_subseq_limitOf`**: the same without a bound for the heights of the buildings of the sequence, which follows from the bound for the energy.
* `limitHasFloors`: the components of a limit surface lie on floors after trivial cylinders are inserted.
* **`sftCompactness`**: compactness for given periodic orbits at the free punctures and bounded `∫ u*ω`, for the buildings with weights `δ`.
* **`moduliCompact`**: the spaces of holomorphic buildings, connected or not, of given type and bounded `∫ u*ω` are compact subsets of the space of stable buildings.

**What is assumed.** `Q` is closed (compact, without boundary), `2 ≤ n`, and the periodic orbits are non-degenerate. For `sftCompactness` and `moduliCompact` the last condition follows from the existence of a weight sequence `δ`. There is no other hypothesis: the stable Hamiltonian structure and `J` are arbitrary, and all genera and all numbers of marked points and punctures are included. No perturbation occurs; the theorem is on holomorphic buildings.

**Where the form differs from the source.**
* The source treats non-degenerate and Morse–Bott periodic orbits. Here they are non-degenerate.
* `J` is fixed, and the target is the cylinder `ℝ × Q`. The theorems of the source on cobordisms and on the splitting of a manifold are not part of this file.
* The case `n = 1`, where `Q` is a union of circles, is excluded.
* The convergence is that of 7.3 in the form `PubLim`; the definitions are compared with the text at the beginning of `SFT.Building.OrderedCompactness`.

**The proof** follows Section 10.2 of the source in outline; the details are ours.
1. *Domains.* Finitely many points are added to the surfaces, so that they are stable and the gradients of the maps are bounded; the number of points is bounded by the energy (`DomainSequence`, `DomainWindows`, `HeightBound`). By the compactness of the spaces of stable surfaces, a subsequence of the surfaces is obtained from one nodal surface by plumbing.
2. *Limits off the special points.* After a translation on each component the maps converge there with all derivatives (`OffPoints`, `LimitOffSequence`), and no area is lost in the necks (`NeckLoss`).
3. *Forgetting points.* The added points are removed (`AddedPoints`, `PointLimit`), and new components without area are contracted (`ContractionBuildings`, `ContractedAdjusted`).
4. *Special points.* Near a node and near a puncture the maps are near a point or near a trivial cylinder, with exponential decay (`SpecialPoints`); so the limit has periodic orbits at its punctures.
5. *Floors.* The components are ordered by the floors of the buildings and by the growth of the translations (`LevelsProof`). A trivial cylinder is inserted where a level is jumped over (`InsertExists`, `FloorInduction`).
6. *The limit building.* The limit with its floors is a stable holomorphic building, and the sequence converges to it (`LimitGlue`, `Assembly`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General SFT.Orbit SFT.Filler SFT.Compactness

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n}

/-- **The components of a limit surface lie on floors**, after passing to a subsequence and inserting trivial cylinders, [BEHWZ], 10.2.4. -/
theorem limitHasFloors (J : H.CompatibleJ) : LimitHasFloors J := limitHasFloors_of_insertsExist fun hΦ hr hf => insertsExist J hΦ hr.pos hf

/-- **The compactness theorem of symplectic field theory**, [BEHWZ], Theorem 10.1, for non-degenerate periodic orbits. `Q` is closed of dimension `2n - 1` with `2 ≤ n`; the non-degeneracy is a premise in `OrderedCompactness J`. -/
theorem orderedCompactness (J : H.CompatibleJ) (hn : 2 ≤ n) : OrderedCompactness J := orderedCompactness_of_floorsExist hn (limitHasFloors J)

/-- **The compactness theorem for buildings of any height**, [BEHWZ], Theorem 10.1: a sequence of stable connected holomorphic buildings of genus `g` with `μ` marked points and energy at most `Λ` has a subsequence which converges to such a building. The heights are bounded by `exists_top_bound`. The bound for the energy of the limit is not part of the statement. -/
theorem exists_subseq_limitOf (J : H.CompatibleJ) (hn : 2 ≤ n) (hN : H.IsNondegenerate) (g : ℤ) (μ : ℕ) (Λ : ℝ) (F : ℕ → OrderedBuilding H J) (hF : ∀ i, (F i).HasSignature g μ ∧ (F i).B.EnergyLE Λ) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ F₀ : OrderedBuilding H J, F₀.HasSignature g μ ∧ F₀.LimitOf fun i => F (κ i) := by
  obtain ⟨T, hT⟩ := exists_top_bound hn hN J g μ Λ
  exact orderedCompactness J hn hN g μ Λ F hF ⟨T, fun i => hT _ (hF i).1 (hF i).2⟩

variable {J : H.CompatibleJ}

/-- **The compactness theorem with given periodic orbits**, for every weight sequence `δ`: connected holomorphic stable buildings of one type with `∫ u*ω ≤ A` have a convergent subsequence. -/
theorem sftCompactness (hn : 2 ≤ n) (δ : WeightSequence J) : SFTCompactness δ := sftCompactness_of_ordered hn (orderedCompactness J hn) δ

/-- **The spaces of holomorphic buildings are compact**, for every weight sequence `δ`, every type and every bound of `∫ u*ω`. -/
theorem moduliCompact (hn : 2 ≤ n) (δ : WeightSequence J) : ModuliCompact δ := moduliCompact_of_sftCompactness hn (sftCompactness hn δ)

end SFT
