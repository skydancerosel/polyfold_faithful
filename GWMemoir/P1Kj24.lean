import GWMemoir.P1Kt14
import GWMemoir.P1Kj23

/-!
# The space of all stable maps with all the memoir's charts, for every sequence of weights

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 (p. 68), for
genus `0`, three marked points, `Q = S²` and the class `[ℙ¹]`.  Let `δ` be strictly increasing with
`0 < δ₀` and all `δ_m < 2π`.  The statements of `GWMemoir.P1Kj10`–`GWMemoir.P1Kj23` hold for the
weights `δ`: `p1wtT.c δ hδ` is the constant `c` with the weights `δ` (`GWMemoir.P1Wt3`).

* **`p1kjZ_memoir_weights`**: all the memoir's charts can be added to the charts of the space `Z` of
  Theorem 1.12, without changing its topology or its sc-structure;
* `p1wtT.p1kjS_exists`, `p1wtT.p1kjN_all`, `p1wtT.p1kjT_all`, `p1wtT.p1kjC_all`: the memoir's charts
  exist for all small radii at every centre which is smooth on the components, for the four types of
  the domain; **`p1kjS_weights`**, **`p1kjC_weights`** state this for the types `S` and `C`.
-/

set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kjZ_memoirAll

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kdEx_all

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kjN_all

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kjT_all

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kjC_all

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kjS_exists

variable (δ : ℕ → ℝ) (hδ : 0 < δ 0 ∧ StrictMono δ ∧ ∀ m, δ m < 2 * Real.pi)

/-- **All the memoir's charts of Definition 3.9 added to the charts of `Z`, for every sequence of
weights** and every choice `B` of the tree charts.  The family `p1hiFam` is the one of
`p1kk_theorem_1_12_weights`; `p1kjFamA` is the family of the charts `(a, η) ↦ ⊕_a exp_u(Θη)` at all
centres `u` smooth on the components, for all local additions, all charts at the nodal values in
which `exp` is affine, all frames `Θ`, and all radii for which the chart is the composition of an
sc-diffeomorphism onto an open set with one chart of `p1hiFam` (this is part of `P1kjChartS`,
`P1kjChartN`, `P1kjChartT`, `P1kjChartC`).  That this holds for all small radii at every centre is
`p1kjS_exists`, `p1kjN_all`, `p1kjT_all`, `p1kjC_all`; larger radii are not treated.

1. the regularity of the objects is `(3, δ₀)`;
2. the topology of `Z` is the same for the enlarged family;
3. all charts of the enlarged family are sc-smoothly compatible with each other;
4. the graphs of the isomorphisms are closed;
5. each of the memoir's charts is an open embedding into `Z`.

The slice points and the modulus of the type `T` are as described in `GWMemoir.P1Kj23`. -/
theorem p1kjZ_memoir_weights (B : p1wtT.P1hiBase δ hδ) : p1wtT.p1zfd δ hδ = δ 0 ∧
    p1hmTop (Sum.elim (p1wtT.p1hiFam δ hδ (B := B) (Q := p1wtT.p1kdAll δ hδ B))
      (p1wtT.p1kjFamA δ hδ (B := B) (Q := p1wtT.p1kdAll δ hδ B))) =
        p1wtT.p1kcTop δ hδ B (p1wtT.p1kdAll δ hδ B) ∧
    P1hmLoc (Sum.elim (p1wtT.p1hiFam δ hδ (B := B) (Q := p1wtT.p1kdAll δ hδ B))
      (p1wtT.p1kjFamA δ hδ (B := B) (Q := p1wtT.p1kdAll δ hδ B))) ∧
    P1hmClosed (Sum.elim (p1wtT.p1hiFam δ hδ (B := B) (Q := p1wtT.p1kdAll δ hδ B))
      (p1wtT.p1kjFamA δ hδ (B := B) (Q := p1wtT.p1kdAll δ hδ B))) ∧
    ∀ j : p1wtT.P1kjIdxA δ hδ B (p1wtT.p1kdAll δ hδ B), @Topology.IsOpenEmbedding _ _ _
      (p1wtT.p1kcTop δ hδ B (p1wtT.p1kdAll δ hδ B))
      (p1hmπ (p1wtT.p1kjFamA δ hδ (B := B) (Q := p1wtT.p1kdAll δ hδ B)) j) := by
  obtain ⟨h1, -, -, h2, h3, h4⟩ :=
    p1wtT.p1kjZ_memoirAll δ hδ (p1wtT.P1kdEx.nk δ hδ (p1wtT.p1kdEx_all δ hδ B))
  exact ⟨p1kh_zfd δ hδ, h1, h2, h3, h4⟩

/-- **The memoir's charts at all smooth maps with domain `S²`**, for every sequence of weights,
every local addition and all small radii. -/
theorem p1kjS_weights {B : p1wtT.P1hiBase δ hδ} {Q : p1wtT.P1hiExt δ hδ B}
    (L : LocalAddition E2 S2) (u : P1hsSm) :
    ∃ ε > 0, ∀ r, 0 < r → r ≤ ε → ∃ Ψ, p1wtT.P1kjChartS δ hδ Q L u r Ψ :=
  p1wtT.p1kjS_exists δ hδ L u

/-- **The memoir's charts at all smooth centres with two nodes**, for every sequence of weights. -/
theorem p1kjC_weights (B : p1wtT.P1hiBase δ hδ) (Q : p1wtT.P1hiExt δ hδ B) :
    p1wtT.P1kjCAll δ hδ B Q :=
  p1wtT.p1kjC_all δ hδ B Q

end GWMemoir
