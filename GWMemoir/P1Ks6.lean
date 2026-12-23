import GWMemoir.P1Ks5
import GWMemoir.P1Kh6

/-!
# Theorem 1.12 for a compatible `J`, in terms of `J`, for every sequence of weights

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
genus `0`, three marked points, the target `(S², J)` and the class `[ℙ¹]`.

* **`p1ks_theorem_1_12_J_weights`**: `p1ks_theorem_1_12_J` for every strictly increasing sequence of
  weights `0 < δ₀ < δ₁ < … < 2π`.
-/

set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle

noncomputable section

namespace GWMemoir

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1ks_theorem_1_12_J

variable (δ : ℕ → ℝ) (hδ : 0 < δ 0 ∧ StrictMono δ ∧ ∀ m, δ m < 2 * Real.pi)

/-- **HWZ, Memoirs AMS 1179, Theorem 1.12, the case `g = 0`, `m = 3`, `Q = S²`, `A = [ℙ¹]`,
evaluated on `2`-forms, for every smooth `J` compatible with `ω`, in terms of `J`, and for every
sequence of weights: `∫ ev₁^*α₁ ∧ ev₂^*α₂ ∧ ev₃^*α₃ = ∫α₁ · ∫α₂ · ∫α₃`.**

Let `δ` be strictly increasing with `0 < δ₀` and all `δ_m < 2π`.  The regularity of the stable maps
is `(3, δ₀)`.  There are locally finite shrinkings `T` of the family of charts, and for each of them
there is an orientation `o`, not depending on `J`, such that for every smooth `J` compatible with
`ω` there are biholomorphic `ψ : (S², jStd) → (S², J)`, and for every such `ψ`:

1. (`P1ksSpace`) every stable map of class `(3, δ₀)`, arithmetic genus `0`, with three marked points
   and class `[ℙ¹]` (not only the `J`-holomorphic ones) is isomorphic to `ψ ∘ α` for an object `α`
   of `Z`, unique up to isomorphism, and `[α] ↦ [ψ ∘ α]` is a bijection of the points of `Z` with
   the isomorphism classes of all these maps;
2. (`P1ksBundle`) the points of `W` are the classes `[β, ζ]` of these maps `β` with a form `ζ` of
   class `(2, δ₀)` along `β`, anti-linear for `J`, with the value `0` at the nodal points; on the
   fibres this is linear and given by `ξ ↦ dψ ∘ ξ`, the transitions are the pull-backs of forms, and
   the section is `[β] ↦ [β, ∂̄_J β]`;
3. (`P1ksOr`) `o` is an orientation of the section, continuous over the sc-smooth points, which is
   the complex orientation at every sc-smooth `ψ ∘ α` with domain `S²`, for the structure on the
   tangent space with `d ev_z(𝒥 η) = J (d ev_z η)` for all `z ∈ S²` and the structure `ζ ↦ J ∘ ζ` on
   the forms, and it is the only one;
4. (`P1hqJ`) `∂Z = ∅`, the solution set is compact, the index is `6`, control pairs and admissible
   perturbations exist, and for all of them the integral of `ev₁^*α₁ ∧ ev₂^*α₂ ∧ ev₃^*α₃` over the
   perturbed solution set is the product of the `∫_{S²} α_i`, for the evaluations of `ψ ∘ α` and all
   smooth `2`-forms `α_i`; the section vanishes at `α` exactly when `ψ ∘ α` is `J`-holomorphic.

The topology of `Z`, the topologies and levels of the fibres and the polyfold structure are those
for `jStd`, carried by `ψ`: that `[α] ↦ [ψ ∘ α]` is a homeomorphism of the space of all stable maps
and an sc-diffeomorphism in the charts is not stated here; it is added in
`p1ks_theorem_1_12_J_Z_weights` (`GWMemoir.P1Ks14`). -/
theorem p1ks_theorem_1_12_J_weights : p1wtT.p1zfd δ hδ = δ 0 ∧
    Nonempty (P1hmShr (p1wtT.p1hiFam δ hδ (B := p1wtT.p1hiBase0 δ hδ)
      (Q := p1wtT.p1kdAll δ hδ (p1wtT.p1hiBase0 δ hδ)))) ∧
    ∀ (T : P1hmShr (p1wtT.p1hiFam δ hδ (B := p1wtT.p1hiBase0 δ hδ)
        (Q := p1wtT.p1kdAll δ hδ (p1wtT.p1hiBase0 δ hδ)))) (k' : ℕ) (δ' : ℝ),
      ∃ (o : P1hpZOr (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kr_input δ hδ)) T k' δ')
        (ho : P1hpZNat (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kr_input δ hδ)) T o),
        ∀ (J : AlmostComplexStructure E2 S2) (hJ : IsCompatible omS2 J),
          Nonempty (P1jcUnif J) ∧ ∀ U : P1jcUnif J,
            p1wtT.P1ksFull δ hδ U ((p1jc_tame_iff J).2 hJ)
              (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kr_input δ hδ)) T o
              (p1hpZ_rep _ T (p1wtT.P1khInput.or δ hδ (p1wtT.p1kr_input δ hδ)) o ho) :=
  ⟨p1kh_zfd δ hδ, p1wtT.p1ks_theorem_1_12_J δ hδ⟩

end GWMemoir
