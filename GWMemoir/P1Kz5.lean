import GWMemoir.P1Kw24
import GWMemoir.P1Kz4

/-!
# The memoir's bundle charts of all four types, for every sequence of weights

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9, formula (3.9)
and §4.4, for genus `0`, three marked points, `Q = S²` and the class `[ℙ¹]`.  Let `δ` be strictly
increasing with `0 < δ₀` and all `δ_m < 2π`; `p1wtT.c δ hδ` is the constant `c` with the weights `δ`
(`GWMemoir.P1Wt3`).

* **`p1kzZ_bundles_weights`**: the bundle family of `W` with the memoir's bundle charts of the types
  `S`, `N`, `T`, `C` added is strongly compatible, with the section `∂̄`;
* **`p1kzZ_bundles_J_weights`**: the same for every compatible `J`;
* **`p1kz_exists_weights`**, **`p1kz_exists_J_weights`**: these charts exist at every stable map of
  `Z` which is `C^∞` on the spheres.

The charts at data in terms of `J` are described by `p1wtT.p1kzS_J`, `p1wtT.p1kzN_J`,
`p1wtT.p1kzT_J` and `p1wtT.p1kzC_J`.
-/

set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kzZ_bundles

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kzZ_bundles_J

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kz_exists

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kz_exists_J

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kzS_J

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kzN_J

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kzT_J

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kzC_J

variable (δ : ℕ → ℝ) (hδ : 0 < δ 0 ∧ StrictMono δ ∧ ∀ m, δ m < 2 * Real.pi)

/-- **The memoir's bundle charts of all four types are strongly compatible with `W`, for every
sequence of weights** and every choice `B` of the tree charts.  The total family consists of the
bundle charts of `W` over all charts of Theorem 1.12 and of the bundle charts
`(a, η, ξ) ↦ Γ(⊕_a u, ⊕_a exp_u(Θη)) ⊕̂_a ξ` over the charts of Definition 3.9 at smooth centres `u`
on `S²` and at normalized smooth centres with one or two nodes, for all local additions `exp`
which are affine in charts at the nodal values, all complex linear trivialisations `Γ`, and all
radii up to a positive bound which depends on the other data.  That the added charts have this form is `p1wtT.p1kzFam_memoir`.  That such charts exist at every
smooth stable map is `GWMemoir.p1kz_exists_weights`.

* The charts of the bases define the topology of `Z`, countably many cover it (those of Theorem 1.12
  belong to the family), they are sc-smoothly compatible, and the graphs of the isomorphisms are
  closed.
* Any two bundle charts are related, near every pair of points with isomorphic objects, by a local
  strong bundle isomorphism which is the pull-back of `(0,1)`-forms.
* Every vector represents a form, which determines it.
* The section represents `∂̄`. -/
theorem p1kzZ_bundles_weights (B : p1wtT.P1hiBase δ hδ) :
    letI Q := p1wtT.p1kdAll δ hδ B
    letI Φ := Sum.elim (p1wtT.p1hiFam δ hδ (B := B) (Q := Q))
      (fun j : p1wtT.P1kzIdx δ hδ B Q => (p1wtT.p1kzFam δ hδ j).1)
    p1wtT.p1zfd δ hδ = δ 0 ∧
    (p1hmTop Φ = p1wtT.p1kcTop δ hδ B Q ∧ (∀ a, Subsingleton (Φ a).G) ∧ P1hmCount Φ ∧ P1hmLoc Φ ∧
      P1hmClosed Φ) ∧
    (∀ a b, P1zbLoc (p1wtT.p1kzTot δ hδ B Q a).toB (p1wtT.p1kzTot δ hδ B Q b).toB) ∧
    (∀ a, (p1wtT.p1kzTot δ hδ B Q a).toB.Good) ∧
    ∀ a x, (p1wtT.p1kzTot δ hδ B Q a).Rep ((p1wtT.p1kzTot δ hδ B Q a).sec x)
      (((Φ a).obj ((p1wtT.p1kzTot δ hδ B Q a).D.p ((p1wtT.p1kzTot δ hδ B Q a).sec x))).1.dbar
        jStd) :=
  ⟨p1kh_zfd δ hδ, p1wtT.p1kzZ_bundles δ hδ (p1wtT.p1kdEx_all δ hδ B)⟩

/-- **The same for every smooth `J` compatible with `ω`**: there is a biholomorphic
`ψ : (S², jStd) → (S², J)`, and for every such `ψ` the images of the charts of the total family
under `(α, ζ) ↦ (ψ ∘ α, dψ ∘ ζ)` are strongly compatible, every vector represents a form, which
determines it, and the section represents `∂̄_J`; the bijection `[α] ↦ [ψ ∘ α]` of `Z` is a
homeomorphism and an sc-diffeomorphism in the charts. -/
theorem p1kzZ_bundles_J_weights (B : p1wtT.P1hiBase δ hδ) (J : AlmostComplexStructure E2 S2)
    (hJ : IsCompatible omS2 J) :
    letI Q := p1wtT.p1kdAll δ hδ B
    Nonempty (P1jcUnif J) ∧ ∀ U : P1jcUnif J,
      letI A := fun a => p1wtT.P1zbB.push δ hδ U ((p1jc_tame_iff J).2 hJ)
        (p1wtT.p1kzTot δ hδ B Q a).toB
      (∀ a b, P1zbLoc (A a) (A b)) ∧ (∀ a, (A a).Good) ∧
      (∀ a x, (A a).Rep ((p1wtT.p1kzTot δ hδ B Q a).sec x)
        (((A a).ob ((p1wtT.p1kzTot δ hδ B Q a).toB.p ((p1wtT.p1kzTot δ hδ B Q a).sec x))).dbar
          J)) ∧
      p1wtT.P1ksDiff δ hδ U ((p1jc_tame_iff J).2 hJ) B Q :=
  p1wtT.p1kzZ_bundles_J δ hδ (p1wtT.p1kdEx_all δ hδ B) J hJ

/-- **The memoir's bundle charts exist at every stable map of `Z` which is `C^∞` on the spheres, for
every sequence of weights**: for every such `α`, every trivialisation `Γ = X` and every `e > 0` the
family has an index with this trivialisation and with radii at most `e` whose centre, an object of
its chart, is isomorphic to `α`.  In particular there are, for all values of `α` at its nodes, local
additions which are affine in charts at these values. -/
theorem p1kz_exists_weights (B : p1wtT.P1hiBase δ hδ) (X : P1kwG)
    (α : (p1wtT.p1hmZCat δ hδ).Obj) (hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ α.1.u) {e : ℝ}
    (he : 0 < e) :
    ∃ j : p1wtT.P1kzIdx δ hδ B (p1wtT.p1kdAll δ hδ B), p1wtT.P1kzIdx.Gam δ hδ X j ∧
      p1wtT.P1kzIdx.Le δ hδ e j ∧ ∃ q : (p1wtT.p1kzFam δ hδ j).1.O,
        p1wtT.P1kzIdx.Cen δ hδ j ((p1wtT.p1kzFam δ hδ j).1.obj q).1 ∧
          Nonempty (α.1.Iso ((p1wtT.p1kzFam δ hδ j).1.obj q).1) :=
  p1wtT.p1kz_exists δ hδ (p1wtT.p1kdEx_all δ hδ B) X α hs he

/-- **The same for every smooth `J` compatible with `ω`**: at every stable map `β` of `Z` which is
`C^∞` on the spheres, for every trivialisation `Γ = X` which is complex linear for `J`, the family
has an index with small radii such that the image of its chart is a memoir's bundle chart for `J`
(`p1wtT.P1kzIdx.IsJ`) and the image of its centre is isomorphic to `β`. -/
theorem p1kz_exists_J_weights (B : p1wtT.P1hiBase δ hδ) {J : AlmostComplexStructure E2 S2}
    (hJ : IsCompatible omS2 J) (U : P1jcUnif J) (X : P1kwGJ J) (β : (p1wtT.p1hmZCat δ hδ).Obj)
    (hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ β.1.u) {e : ℝ} (he : 0 < e) :
    ∃ j : p1wtT.P1kzIdx δ hδ B (p1wtT.p1kdAll δ hδ B),
      p1wtT.P1kzIdx.IsJ δ hδ U ((p1jc_tame_iff J).2 hJ) X j ∧ p1wtT.P1kzIdx.Le δ hδ e j ∧
      ∃ q : (p1wtT.p1kzFam δ hδ j).1.O,
        p1wtT.P1kzIdx.Cen δ hδ j ((p1wtT.p1kzFam δ hδ j).1.obj q).1 ∧
          Nonempty (β.1.Iso (p1wtT.p1hqPush δ hδ U ((p1jc_tame_iff J).2 hJ)
            ((p1wtT.p1kzFam δ hδ j).1.obj q).1)) :=
  p1wtT.p1kz_exists_J δ hδ U ((p1jc_tame_iff J).2 hJ) (p1wtT.p1kdEx_all δ hδ B) X β hs he

end GWMemoir
