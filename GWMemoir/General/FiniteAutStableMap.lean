import GWMemoir.General.FiniteAut
import GWMemoir.General.Stabilization

/-!
# Finite automorphism groups of stable maps, and stabilizations

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Definition 3.1 and Lemma 3.2 (pp. 61, 62).  The statements of
`GWMemoir.General.Stabilization` with the theorem `finiteAutOfStableComponents` in the place of its
hypothesis.

* `finite_markedAut_of_stable`: the group `G*` of a noded surface with stable components and
  unordered marked points is finite.
* **`finite_stableMap_automorphisms`**: the automorphism group of a stable map is finite.
* `finiteIsos_stableMap`: so are the sets of isomorphisms between stable maps.
* **`exists_isStabilization`**: Memoir Lemma 3.2, every stable map has a stabilization.
-/

set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {δ : ℝ}

/-- **`G*` is finite**, for unordered marked points `P` for which all components are stable. -/
theorem finite_markedAut_of_stable (X : NodalSurface m) {P : Set X.S} (hP : P.Finite)
    (hPD : Disjoint P X.nodalPts) (hst : HasStableComponents X P) : Finite (markedAut X P) :=
  finite_markedAut finiteAutOfStableComponents X hP hPD hst

/-- **The automorphism group of a stable map is finite** (Memoir, p. 61). -/
theorem finite_stableMap_automorphisms [T2Space Q] (hk : 3 ≤ k) (α : StableMap om m k δ) :
    Finite (StableMap.Iso α α) :=
  finite_automorphisms finiteAutOfStableComponents hk α

/-- The sets of isomorphisms between stable maps are finite. -/
theorem finiteIsos_stableMap [T2Space Q] (hk : 3 ≤ k) : FiniteIsos' (om := om) m k δ :=
  finiteIsos_of_classical finiteAutOfStableComponents hk

/-- **Memoir Lemma 3.2**: every stable map has a stabilization. -/
theorem exists_isStabilization [T2Space Q] (hk : 3 ≤ k) (α : StableMap om m k δ) :
    ∃ A, IsStabilization α A :=
  exists_stabilization_of_classical finiteAutOfStableComponents hk α

end GWMemoir.General
