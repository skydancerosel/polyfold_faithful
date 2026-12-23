import GWMemoir.P1Ks13
import GWMemoir.P1Ks6

/-!
# Theorem 1.12 for a compatible `J` on the space `Z` with its polyfold structure

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorems 1.6 and 1.12
(pp. 5–9), for genus `0`, three marked points, the target `(S², J)` and the class `[ℙ¹]`.

* `p1ks_diff_J`: for the family of charts of Theorem 1.12 and every `J` compatible with `ω` the
  bijection `[α] ↦ [ψ ∘ α]` of `Z` is a homeomorphism and an sc-diffeomorphism in the charts;
* **`p1ks_theorem_1_12_J_Z`**: this together with `p1ks_theorem_1_12_J`, for the fixed weights;
* **`p1ks_theorem_1_12_J_Z_weights`**: the same for every strictly increasing sequence of weights
  `0 < δ₀ < δ₁ < … < 2π`.
-/

set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle

noncomputable section

namespace GWMemoir

/-- **The polyfold structure of `Z` does not depend on `J`**, for the family of charts of
Theorem 1.12: for every smooth `J` compatible with `ω` and every biholomorphic
`ψ : (S², jStd) → (S², J)` the bijection `[α] ↦ [ψ ∘ α]` of `Z` is a homeomorphism, and in all pairs
of charts it is locally an sc-diffeomorphism onto an open set (`P1ksDiff`). -/
theorem p1ks_diff_J (J : AlmostComplexStructure E2 S2) (hJ : IsCompatible omS2 J) (U : P1jcUnif J) :
    P1ksDiff U ((p1jc_tame_iff J).2 hJ) p1hiBase0 (p1kdAll p1hiBase0) :=
  p1ks_diff U _ (p1kdEx_all p1hiBase0).nk

/-- **Theorem 1.12 for every compatible `J`, in terms of `J`, on `Z` with its polyfold structure**,
for the weights `p1mob8CT.δ`.  This is `p1ks_theorem_1_12_J` together with the statement that for
every such `J` and `ψ` the bijection `[α] ↦ [ψ ∘ α]` of the space of all stable maps is a
homeomorphism and an sc-diffeomorphism in the charts (`P1ksDiff`): the topology of `Z` and the
charts are, up to sc-diffeomorphisms, the same for `J` as for `jStd`. -/
theorem p1ks_theorem_1_12_J_Z :
    Nonempty (P1hmShr (p1hiFam (B := p1hiBase0) (Q := p1kdAll p1hiBase0))) ∧
    ∀ (T : P1hmShr (p1hiFam (B := p1hiBase0) (Q := p1kdAll p1hiBase0))) (k' : ℕ) (δ' : ℝ),
      ∃ (o : P1hpZOr p1kr_input.zh T k' δ') (ho : P1hpZNat p1kr_input.zh T o),
        ∀ (J : AlmostComplexStructure E2 S2) (hJ : IsCompatible omS2 J),
          Nonempty (P1jcUnif J) ∧ ∀ U : P1jcUnif J,
            P1ksFull U ((p1jc_tame_iff J).2 hJ) p1kr_input.zh T o
              (p1hpZ_rep p1kr_input.zh T p1kr_input.or o ho) ∧
            P1ksDiff U ((p1jc_tame_iff J).2 hJ) p1hiBase0 (p1kdAll p1hiBase0) := by
  obtain ⟨h1, h2⟩ := p1ks_theorem_1_12_J
  refine ⟨h1, fun T k' δ' => ?_⟩
  obtain ⟨o, ho, h3⟩ := h2 T k' δ'
  exact ⟨o, ho, fun J hJ => ⟨(h3 J hJ).1, fun U => ⟨(h3 J hJ).2 U, p1ks_diff_J J hJ U⟩⟩⟩

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1ks_theorem_1_12_J_Z

variable (δ : ℕ → ℝ) (hδ : 0 < δ 0 ∧ StrictMono δ ∧ ∀ m, δ m < 2 * Real.pi)

/-- **HWZ, Memoirs AMS 1179, Theorem 1.12, the case `g = 0`, `m = 3`, `Q = S²`, `A = [ℙ¹]`,
evaluated on `2`-forms, for every smooth `J` compatible with `ω`, in terms of `J`, on the space `Z`
of all stable maps with its polyfold structure, and for every sequence of weights.**

Let `δ` be strictly increasing with `0 < δ₀` and all `δ_m < 2π`.  The regularity of the stable maps
is `(3, δ₀)`.  There are locally finite shrinkings `T` of the family of charts, and for each of them
there is an orientation `o`, not depending on `J`, such that for every smooth `J` compatible with
`ω` there are biholomorphic `ψ : (S², jStd) → (S², J)`, and for every such `ψ`:

* (`P1ksFull`) the four statements of `p1ks_theorem_1_12_J_weights`: `[α] ↦ [ψ ∘ α]` is a bijection
  onto the classes of all stable maps, `W` is the bundle of the forms for `J` with the section
  `∂̄_J`, `o` is the complex orientation for `J`, and the integrals over the perturbed solution sets
  are `∫α₁ · ∫α₂ · ∫α₃`;
* (`P1ksDiff`) `[α] ↦ [ψ ∘ α]` is a homeomorphism of the space `Z` of all stable maps for the
  topology of the charts, and for all charts `i`, `j` of the family and points `q`, `q'` with
  `[ψ ∘ obj_i(q)] = [obj_j(q')]` it is given near `q` by an sc-diffeomorphism `τ` of a neighbourhood
  of `q` onto a neighbourhood of `q'`: `[ψ ∘ obj_i(x)] = [obj_j(τ x)]`.

So for every `J` the maps `q ↦ [ψ ∘ obj_i(q)]` are compatible with the charts `q ↦ [obj_j(q)]` of
`Z`, and they define the same topology and the same polyfold structure.  The corresponding
statement for the topology and the sc-smooth structure of the bundle `W` is not part of the theorem.
-/
theorem p1ks_theorem_1_12_J_Z_weights : p1wtT.p1zfd δ hδ = δ 0 ∧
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
              (p1hpZ_rep _ T (p1wtT.P1khInput.or δ hδ (p1wtT.p1kr_input δ hδ)) o ho) ∧
            p1wtT.P1ksDiff δ hδ U ((p1jc_tame_iff J).2 hJ) (p1wtT.p1hiBase0 δ hδ)
              (p1wtT.p1kdAll δ hδ (p1wtT.p1hiBase0 δ hδ)) :=
  ⟨p1kh_zfd δ hδ, p1wtT.p1ks_theorem_1_12_J_Z δ hδ⟩

end GWMemoir
