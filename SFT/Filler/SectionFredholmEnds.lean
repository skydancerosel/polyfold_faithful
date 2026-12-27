import SFT.Filler.SectionFredholmGlobal
import SFT.Building.NodeRegularity

/-!
# The Fredholm theorem from the filled sections and the regularity at the ends

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Theorem 11.3 and §18.3; HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definition 3.1.16.

* **`isFredholm_dbarJ_of_ends`**: the Cauchy–Riemann section is sc-Fredholm under `HasBasicGerms δ`, `HasOrbitRegularity J` and `HasNodeRegularity J`. The smooth points of the charts are buildings of all classes, and the interior regularity is proved.
* **`isFredholm_dbarJ_of_orbits`**: the same without `HasNodeRegularity J`, which is proved in `NodeRegularity.lean`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff

noncomputable section

namespace SFT.Filler

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-- **`∂̄_J̃` is an sc-Fredholm section over the space of stable buildings** in a closed manifold of dimension `2 n - 1`, `n ≥ 2`, if the filled sections are conjugate to basic germs and the Cauchy–Riemann equation has the regularity at the
periodic orbits and at the nodal points. -/
theorem isFredholm_dbarJ_of_ends [CompactSpace Q] (hn : 2 ≤ n) (hb : HasBasicGerms δ) (hO : HasOrbitRegularity J) (hN : HasNodeRegularity J) :
    (dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions).IsFredholm :=
  isFredholm_dbarJ_of_hasBasicGerms hn hb (isRegularizingInCharts_of_ends (buildingsData δ) holdsForSmall_true hO hN) smoothPointsAreSmooth

/-- **`∂̄_J̃` is an sc-Fredholm section over the space of stable buildings** in a closed manifold of dimension `2 n - 1`, `n ≥ 2`, if the filled sections are conjugate to basic germs and the Cauchy–Riemann equation has the regularity at the
periodic orbits. -/
theorem isFredholm_dbarJ_of_orbits [CompactSpace Q] (hn : 2 ≤ n) (hb : HasBasicGerms δ) (hO : HasOrbitRegularity J) :
    (dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions).IsFredholm := isFredholm_dbarJ_of_ends hn hb hO (hasNodeRegularity J)

end SFT.Filler
