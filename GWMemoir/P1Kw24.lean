import GWMemoir.P1Kv21
import GWMemoir.P1Kw23

/-!
# The memoir's bundle charts for every sequence of weights

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9, formula (3.9)
and §4.4, for genus `0`, three marked points, `Q = S²` and the class `[ℙ¹]`, over the stable maps
with domain `S²` (type `S`) and with one node, two marked points on the ghost sphere and one on the
main sphere (type `N`).  The types with three marked points on the ghost sphere and with two nodes
are treated in `GWMemoir.P1Kx6` and `GWMemoir.P1Ky18`.  Let `δ` be strictly increasing with `0 < δ₀` and all `δ_m < 2π`; `p1wtT.c δ hδ` is the constant `c` with the weights `δ`
(`GWMemoir.P1Wt3`).

* **`p1kwZ_bundles_weights`**: the bundle family of `W` with the memoir's bundle charts of the types
  `S` and `N` added is strongly compatible, with the section `∂̄`;
* **`p1kwZ_bundles_J_weights`**: the same for every compatible `J`.

The charts at data in terms of `J` are described by `p1wtT.p1kwS_J`, `p1wtT.p1kwN_J`,
`p1wtT.p1kwS_push` and `p1wtT.p1kwN_push`.
-/

set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kwZ_bundles

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kwZ_bundles_J

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kwNIdx_exists

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kwεS_pos

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kwεN_pos

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kwS_J

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kwN_J

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kwS_push

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kwN_push

variable (δ : ℕ → ℝ) (hδ : 0 < δ 0 ∧ StrictMono δ ∧ ∀ m, δ m < 2 * Real.pi)

/-- **The memoir's bundle charts of the types `S` and `N` are strongly compatible with `W`, for
every sequence of weights** and every choice `B` of the tree charts.  The total family consists of
the bundle charts of `W` over all charts of Theorem 1.12 and of the bundle charts
`(a, η, ξ) ↦ Γ(⊕_a u, ⊕_a exp_u(Θη)) ⊕̂_a ξ` over the charts of Definition 3.9 at smooth centres `u`
on `S²` and at normalized smooth centres with one node, for all local additions `exp`, all complex
linear trivialisations `Γ`, and all radii up to a positive bound which depends on the other data.

* The charts of the bases define the topology of `Z`, countably many cover it, they are sc-smoothly
  compatible, and the graphs of the isomorphisms are closed.
* Any two bundle charts are related, near every pair of points with isomorphic objects, by a local
  strong bundle isomorphism which is the pull-back of `(0,1)`-forms.
* Every vector represents a form, which determines it.
* The section represents `∂̄`. -/
theorem p1kwZ_bundles_weights (B : p1wtT.P1hiBase δ hδ) :
    letI Q := p1wtT.p1kdAll δ hδ B
    letI Φ := Sum.elim (p1wtT.p1hiFam δ hδ (B := B) (Q := Q))
      (fun j : p1wtT.P1kwIdx δ hδ B Q => (p1wtT.p1kwFam δ hδ j).1)
    p1wtT.p1zfd δ hδ = δ 0 ∧
    (p1hmTop Φ = p1wtT.p1kcTop δ hδ B Q ∧ (∀ a, Subsingleton (Φ a).G) ∧ P1hmCount Φ ∧ P1hmLoc Φ ∧
      P1hmClosed Φ) ∧
    (∀ a b, P1zbLoc (p1wtT.p1kwTot δ hδ B Q a).toB (p1wtT.p1kwTot δ hδ B Q b).toB) ∧
    (∀ a, (p1wtT.p1kwTot δ hδ B Q a).toB.Good) ∧
    ∀ a x, (p1wtT.p1kwTot δ hδ B Q a).Rep ((p1wtT.p1kwTot δ hδ B Q a).sec x)
      (((Φ a).obj ((p1wtT.p1kwTot δ hδ B Q a).D.p ((p1wtT.p1kwTot δ hδ B Q a).sec x))).1.dbar
        jStd) :=
  ⟨p1kh_zfd δ hδ, p1wtT.p1kwZ_bundles δ hδ (p1wtT.p1kdEx_all δ hδ B)⟩

/-- **The same for every smooth `J` compatible with `ω`**: there is a biholomorphic
`ψ : (S², jStd) → (S², J)`, and for every such `ψ` the images of the charts of the total family
under `(α, ζ) ↦ (ψ ∘ α, dψ ∘ ζ)` are strongly compatible, every vector represents a form, which
determines it, and the section represents `∂̄_J`; the bijection `[α] ↦ [ψ ∘ α]` of `Z` is a
homeomorphism and an sc-diffeomorphism in the charts. -/
theorem p1kwZ_bundles_J_weights (B : p1wtT.P1hiBase δ hδ) (J : AlmostComplexStructure E2 S2)
    (hJ : IsCompatible omS2 J) :
    letI Q := p1wtT.p1kdAll δ hδ B
    Nonempty (P1jcUnif J) ∧ ∀ U : P1jcUnif J,
      letI A := fun a => p1wtT.P1zbB.push δ hδ U ((p1jc_tame_iff J).2 hJ)
        (p1wtT.p1kwTot δ hδ B Q a).toB
      (∀ a b, P1zbLoc (A a) (A b)) ∧ (∀ a, (A a).Good) ∧
      (∀ a x, (A a).Rep ((p1wtT.p1kwTot δ hδ B Q a).sec x)
        (((A a).ob ((p1wtT.p1kwTot δ hδ B Q a).toB.p ((p1wtT.p1kwTot δ hδ B Q a).sec x))).dbar
          J)) ∧
      p1wtT.P1ksDiff δ hδ U ((p1jc_tame_iff J).2 hJ) B Q :=
  p1wtT.p1kwZ_bundles_J δ hδ (p1wtT.p1kdEx_all δ hδ B) J hJ

end GWMemoir
