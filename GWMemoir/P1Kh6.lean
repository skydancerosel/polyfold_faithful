import GWMemoir.P1Kh5
import GWMemoir.P1Na3

/-!
# The space of all stable maps and Theorem 1.12 on it, for every sequence of weights

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorems 1.6 and 1.12
(pp. 5–9), for genus `0`, three marked points, `Q = ℙ¹ = S²` and the class `[ℙ¹]`.

The weights of the memoir are strictly increasing sequences `0 < δ₀ < δ₁ < … < 2π`.  In
`GWMemoir.P1Kc2` and `GWMemoir.P1Kh5` they are the fixed sequence `p1mob8CT.δ`.  The constructions use
of it only these inequalities, so the constants are transferred to every such sequence `δ`
(`GWMemoir.P1Wt3`): `p1wtT.c δ hδ` is the constant `c` with the weights `δ`.

* **`p1kh_Z_weights`**: the space of all stable maps of class `(3, δ₀)` with its topology and its
  polyfold structure, for every `δ`, without further hypotheses;
* **`p1kh_theorem_1_12_weights`**: Theorem 1.12 on this space, from the comparisons
  `P1khInput` of the bundle charts for `δ`.  A proof of `P1khInput B Q` for definite `B` and `Q` is
  transferred to every `δ` by the same command.
-/

set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass

noncomputable section

namespace GWMemoir

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kh_theorem_1_12

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kcZ0_structure

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kcZ0_polyfold

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kh_value_indep

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1kh_bundle_indep

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.P1khInput.of

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1hmZ_mem

variable (δ : ℕ → ℝ) (hδ : 0 < δ 0 ∧ StrictMono δ ∧ ∀ m, δ m < 2 * Real.pi)

/-- **The regularity of the stable maps is `(3, δ₀)`.** -/
theorem p1kh_zfd : p1wtT.p1zfd δ hδ = δ 0 := congrFun (p1wtCT_δ δ hδ) 0

/-- **The space `Z` of all stable maps of the class `[ℙ¹]`, for every sequence of weights.**  Let `δ`
be strictly increasing with `0 < δ₀` and all `δ_m < 2π`.

1. the regularity is `(3, δ₀)`, and the objects of the category `p1hmZCat` for `δ` are all stable maps
   of this class with arithmetic genus `0`, three marked points and class `[ℙ¹]`;
2. the space `Z` of their isomorphism classes, with the topology in which all charts are open, is
   metrizable, second countable and paracompact;
3. for all transition data this is the natural topology, and `Z` has a polyfold structure
   (memoir Theorem 1.6). -/
theorem p1kh_Z_weights : p1wtT.p1zfd δ hδ = δ 0 ∧
    (∀ α : StableMap omS2 3 3 (p1wtT.p1zfd δ hδ), α ∈ ⋃ i, p1wtT.p1hmZOb δ hδ i ↔
      α.dom.arithGenus = 0 ∧ P1soClass α.dom α.u) ∧
    @TopologicalSpace.MetrizableSpace _
      (p1wtT.p1kcTop δ hδ (p1wtT.p1hiBase0 δ hδ) (p1wtT.p1kcExt0 δ hδ)) ∧
    @SecondCountableTopology _
      (p1wtT.p1kcTop δ hδ (p1wtT.p1hiBase0 δ hδ) (p1wtT.p1kcExt0 δ hδ)) ∧
    @ParacompactSpace _
      (p1wtT.p1kcTop δ hδ (p1wtT.p1hiBase0 δ hδ) (p1wtT.p1kcExt0 δ hδ)) ∧
    Nonempty (p1hmUC (p1wtT.p1hiFam δ hδ (B := p1wtT.p1hiBase0 δ hδ)
      (Q := p1wtT.p1kcExt0 δ hδ))).TransitionData ∧
    ∀ T : (p1hmUC (p1wtT.p1hiFam δ hδ (B := p1wtT.p1hiBase0 δ hδ)
        (Q := p1wtT.p1kcExt0 δ hδ))).TransitionData,
      (basicOf _ T).natTop (p1hmHB (p1wtT.p1hi_cov δ hδ _ _)) =
        p1wtT.p1kcTop δ hδ (p1wtT.p1hiBase0 δ hδ) (p1wtT.p1kcExt0 δ hδ) ∧
      ∃ hm : @TopologicalSpace.MetrizableSpace (p1wtT.p1hmZCat δ hδ).OrbitSpace
          ((basicOf _ T).natTop (p1hmHB (p1wtT.p1hi_cov δ hδ _ _))),
        (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
        (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
        Nonempty (PolyfoldClass ((basicOf _ T).toGCTOfMetrizable
          (p1hmHB (p1wtT.p1hi_cov δ hδ _ _)) hm).toGroupoidStr.OrbitSpace) := by
  obtain ⟨-, -, -, -, h5, h6, h7, h8, -, -⟩ := p1wtT.p1kcZ0_structure δ hδ
  exact ⟨p1kh_zfd δ hδ, fun α => p1wtT.p1hmZ_mem δ hδ, h6, h5, h7, h8,
    p1wtT.p1kcZ0_polyfold δ hδ⟩

/-- **HWZ, Memoirs AMS 1179, Theorem 1.12, for `Z̄_{0,3}(ℙ¹, [ℙ¹])` on the space of all stable maps of
class `(3, δ₀)`: `Ψ(α₁, α₂, α₃) = ∫α₁ · ∫α₂ · ∫α₃`**, for every strictly increasing sequence of
weights `0 < δ₀ < δ₁ < … < 2π`.

The statement is `p1kh_theorem_1_12` with the weights `δ`, where the space `Z`, the bundle `W`, the
section, the orientation, the invariant and the choices are described: there are locally finite
shrinkings `T` of the family of charts, and for each of them

1. the space on which the structure is built is the space of all stable maps of the class
   (`P1khSpace`);
2. `W → Z` is the bundle of the `(0,1)`-forms of class `(2, δ₀)` with the section
   `[α] ↦ [α, ∂̄_J α]` (`P1khMemoir`, `P1khWhole`);
3. there is exactly one orientation `o` of `∂̄_J` which is complex at every map with domain `S²`;
4. for it the conclusion of Theorem 1.12 holds for `jStd` (`P1hqStd`), and for every smooth almost
   complex structure `J` compatible with `ω` (`P1hqJ`).

The hypothesis consists of the comparisons `P1khInput` of the bundle charts with the weights `δ`. -/
theorem p1kh_theorem_1_12_weights {B : p1wtT.P1hiBase δ hδ} {Q : p1wtT.P1hiExt δ hδ B}
    (I : p1wtT.P1khInput δ hδ B Q) : p1wtT.p1zfd δ hδ = δ 0 ∧
    Nonempty (P1hmShr (p1wtT.p1hiFam δ hδ (B := B) (Q := Q))) ∧
    ∀ T : P1hmShr (p1wtT.p1hiFam δ hδ (B := B) (Q := Q)),
      p1wtT.P1khSpace δ hδ (p1wtT.P1khInput.zh δ hδ I) T ∧
      ∀ (k' : ℕ) (δ' : ℝ), P1khMemoir (p1wtT.P1khInput.zh δ hδ I) T k' δ' ∧
        P1khWhole (p1wtT.P1khInput.zh δ hδ I) T k' δ' ∧
        ∃ (o : P1hpZOr (p1wtT.P1khInput.zh δ hδ I) T k' δ')
          (ho : P1hpZNat (p1wtT.P1khInput.zh δ hδ I) T o),
          (∀ o', P1hpZNat (p1wtT.P1khInput.zh δ hδ I) T o' → o' = o) ∧
          p1wtT.P1hqStd δ hδ (p1wtT.P1khInput.zh δ hδ I) T
            (p1hpZ_rep _ T (p1wtT.P1khInput.or δ hδ I) o ho) ∧
          ∀ (J : AlmostComplexStructure E2 S2) (hJ : IsCompatible omS2 J),
            Nonempty (P1jcUnif J) ∧ ∀ U : P1jcUnif J,
              p1wtT.P1hqJ δ hδ (p1wtT.P1khInput.zh δ hδ I) T
                (p1hpZ_rep _ T (p1wtT.P1khInput.or δ hδ I) o ho) U ((p1jc_tame_iff J).2 hJ) :=
  ⟨p1kh_zfd δ hδ, p1wtT.p1kh_theorem_1_12 δ hδ I⟩

end GWMemoir
