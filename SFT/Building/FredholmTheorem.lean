import SFT.Building.EndRegularityOrbit
import SFT.Building.FilledFredholmGlobal

/-!
# The Fredholm theorem for stable buildings over a closed manifold

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Theorems 3.4 and 11.3; HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 3.1.16, 16.6.1.

Let `Q` be a closed manifold of dimension `2 n - 1`, `n ≥ 2`, with a stable Hamiltonian structure, `J` a compatible almost complex structure and `δ` a weight sequence for `J`.

* **`fredholm_theorem`**: the Cauchy–Riemann section `[α] ↦ [α, ½ (T ũ + J̃ T ũ j)]` of the strong bundle over the space of stable buildings is an sc-Fredholm section, and its zeros are the classes of the `J̃`-holomorphic buildings. All
  genera, all numbers of marked points and punctures, and all heights are included. There is no hypothesis besides those on `Q`, `J` and `δ`.
  *Conventions and range.* A weight sequence exists if and only if the structure is non-degenerate (`exists_weightSequence`, `IsAdmissibleWeight.isNondegenerate`). The conditions on stable buildings are those of `SFT/Building/Building`,
  in particular b1 (punctures count as special points), b2 (every component which is not a trivial cylinder has positive area or is stable) and b3 (no negative area). `IsFredholm` is Definition 16.6.1 of the book; the compactness of the
  space of holomorphic buildings is not part of the statement.
* `fredholm_theorem_ellipsoid`: it applies to the ellipsoid `S³` with an irrational parameter.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Filter Topology Polyfold
open scoped Manifold ContDiff

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-- **The Fredholm theorem.** Over a closed manifold `Q` of dimension `2 n - 1`, `n ≥ 2`, with a stable Hamiltonian structure, the Cauchy–Riemann section over the space of stable buildings is an sc-Fredholm section of its strong
polyfold bundle, and its zeros are the classes of the `J̃`-holomorphic buildings. -/
theorem fredholm_theorem [CompactSpace Q] (hn : 2 ≤ n) (δ : WeightSequence J) :
    let 𝒬 := buildingsData δ
    ∃ f : StrongPolyfoldBundle.ScSection (crBundle 𝒬 holdsForSmall_true fibreTransitions),
      (∀ a : (buildings δ).Obj, f.toFun (𝒬.gct.toGroupoidStr.π a) = (formsFunctor δ).groupoid.π ((formsFunctor δ).objMk a (crFamily δ a))) ∧
      f.IsFredholm ∧ ∀ a : (buildings δ).Obj, 𝒬.gct.toGroupoidStr.π a ∈ f.solutionSet ↔ a.1.IsHolomorphic :=
  ⟨dbarJ _ _ _, dbarJ_apply _ _ _, Filler.isFredholm_dbarJ_of_orbit hn (hasOrbitRegularity hn J), mem_solutionSet_dbarJ _ _ _⟩

open Ellipsoid in
/-- **The theorem applies to the ellipsoid `S³`** with an irrational parameter: there is a weight sequence, and for it the Cauchy–Riemann section is sc-Fredholm and has a zero. -/
theorem fredholm_theorem_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ δ : WeightSequence (ellCJ hb), (dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions).IsFredholm ∧
      (dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions).solutionSet.Nonempty := by
  obtain ⟨δ, -⟩ := buildings_theorem_ellipsoid hb hirr
  have : Nonempty S3 := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  exact ⟨δ, Filler.isFredholm_dbarJ_of_orbit le_rfl (hasOrbitRegularity le_rfl _), solutionSet_dbarJ_nonempty δ⟩

end SFT
