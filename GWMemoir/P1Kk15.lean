import GWMemoir.P1Kk14

/-!
# The independence of the choices for every sequence of weights

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorems 1.10–1.12 (p. 9).  Let
`δ` be strictly increasing with `0 < δ₀` and all `δ_m < 2π`.  The comparisons of
`GWMemoir.P1Kk13` and `GWMemoir.P1Kk14` hold for the weights `δ`: `p1wtT.c δ hδ` is the constant `c`
with the weights `δ` (`GWMemoir.P1Wt3`).

* **`p1kk_theorem_1_12_weights`**: Theorem 1.12 for every choice of the tree charts;
* **`p1kk_indep_weights`**: for two choices of the tree charts and of the shrinkings the polyfold
  `Z`, the strong bundle `W`, the section `∂̄_J` and the value of the invariant are the same.
-/

set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass

noncomputable section

namespace GWMemoir

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kk_input

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kk_W_iso_all

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kk_Z_iso_all

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kk_value_indep

variable (δ : ℕ → ℝ) (hδ : 0 < δ 0 ∧ StrictMono δ ∧ ∀ m, δ m < 2 * Real.pi)

/-- **Theorem 1.12 on the space of all stable maps, for every sequence of weights and every
choice of the tree charts**, with no hypotheses besides the conditions in `P1hiBase`.  The statement is described at
`p1kh_theorem_1_12_weights`. -/
theorem p1kk_theorem_1_12_weights (B : p1wtT.P1hiBase δ hδ) : p1wtT.p1zfd δ hδ = δ 0 ∧
    Nonempty (P1hmShr (p1wtT.p1hiFam δ hδ (B := B) (Q := p1wtT.p1kdAll δ hδ B))) ∧
    ∀ T : P1hmShr (p1wtT.p1hiFam δ hδ (B := B) (Q := p1wtT.p1kdAll δ hδ B)),
      p1wtT.P1khSpace δ hδ (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kk_input δ hδ B)) T ∧
      ∀ (k' : ℕ) (δ' : ℝ),
        P1khMemoir (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kk_input δ hδ B)) T k' δ' ∧
        P1khWhole (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kk_input δ hδ B)) T k' δ' ∧
        ∃ (o : P1hpZOr (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kk_input δ hδ B)) T k' δ')
          (ho : P1hpZNat (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kk_input δ hδ B)) T o),
          (∀ o', P1hpZNat (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kk_input δ hδ B)) T o' → o' = o) ∧
          p1wtT.P1hqStd δ hδ (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kk_input δ hδ B)) T
            (p1hpZ_rep _ T (p1wtT.P1khInput.or δ hδ (p1wtT.p1kk_input δ hδ B)) o ho) ∧
          ∀ (J : AlmostComplexStructure E2 S2) (hJ : IsCompatible omS2 J),
            Nonempty (P1jcUnif J) ∧ ∀ U : P1jcUnif J,
              p1wtT.P1hqJ δ hδ (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kk_input δ hδ B)) T
                (p1hpZ_rep _ T (p1wtT.P1khInput.or δ hδ (p1wtT.p1kk_input δ hδ B)) o ho) U
                ((p1jc_tame_iff J).2 hJ) :=
  p1kh_theorem_1_12_weights δ hδ (p1wtT.p1kk_input δ hδ B)

/-- **The independence of the choices, for every sequence of weights.**  Let `B`, `B'` be two
choices of the tree charts and `T`, `T'` locally finite shrinkings of the two families of charts.

1. the identity of the set of all classes of stable maps identifies the two polyfolds `Z`
   (`P1kkZIso`): it is a homeomorphism, and an sc-diffeomorphism in the charts;
2. there is a homeomorphism `Θ : W → W'` over it, which is the identity on the forms, carries `∂̄_J`
   to `∂̄_J` and is a local strong bundle isomorphism in the charts (`P1kkIso`);
3. for the orientations which are complex at every sc-smooth map with domain `S²` the values of the invariant
   are the same (`P1khSame`). -/
theorem p1kk_indep_weights (B B' : p1wtT.P1hiBase δ hδ)
    (T : P1hmShr (p1wtT.p1hiFam δ hδ (B := B) (Q := p1wtT.p1kdAll δ hδ B)))
    (T' : P1hmShr (p1wtT.p1hiFam δ hδ (B := B') (Q := p1wtT.p1kdAll δ hδ B'))) :
    p1wtT.P1kkZIso δ hδ (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kk_input δ hδ B)) T
      (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kk_input δ hδ B')) T' ∧
    (∃ Θ, P1kkIso (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kk_input δ hδ B)) T
      (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kk_input δ hδ B')) T' Θ) ∧
    ∀ {k₁ k₂ : ℕ} {δ₁ δ₂ : ℝ}
      {o : P1hpZOr (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kk_input δ hδ B)) T k₁ δ₁}
      (ho : P1hpZNat (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kk_input δ hδ B)) T o)
      {o' : P1hpZOr (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kk_input δ hδ B')) T' k₂ δ₂}
      (ho' : P1hpZNat (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kk_input δ hδ B')) T' o'),
      P1khSame (p1hmZDbar (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kk_input δ hδ B)) T k₁ δ₁)
        (p1hpZ_rep _ T (p1wtT.P1khInput.or δ hδ (p1wtT.p1kk_input δ hδ B)) o ho)
        (p1wtT.p1hqZev δ hδ (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kk_input δ hδ B)) T)
        (p1hmZDbar (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kk_input δ hδ B')) T' k₂ δ₂)
        (p1hpZ_rep _ T' (p1wtT.P1khInput.or δ hδ (p1wtT.p1kk_input δ hδ B')) o' ho')
        (p1wtT.p1hqZev δ hδ (p1wtT.P1khInput.zh δ hδ (p1wtT.p1kk_input δ hδ B')) T') :=
  ⟨p1wtT.p1kk_Z_iso_all δ hδ B B' T T', p1wtT.p1kk_W_iso_all δ hδ B B' T T',
    fun {_ _ _ _ _} ho {_} ho' => p1wtT.p1kk_value_indep δ hδ B B' T T' ho ho'⟩

end GWMemoir
