import GWMemoir.P1Na2

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])` with the natural orientation

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorems 1.7, 1.10, 1.11 and
1.12 (pp. 5–9).

In `GWMemoir.P1Fin12` the conclusion is stated for an orientation of `∂̄_J` which is chosen among
those with the conditions of `P1OriModel`.  Here it is stated for the natural orientation: the one
which is complex at every smooth glued map (`P1zbDat.IsNatural`), and there is exactly one.

* `p1na_models`: the statement for the weights `nodeWeights`;
* **`p1na_theorem_1_12`**: the statement for every sequence of weights.
-/

set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff
open Polyfold Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass

noncomputable section

namespace GWMemoir

/-- **Theorem 1.12 for the natural orientation, for the weights `nodeWeights`.**  There is a size
`σ` such that models `M` of `W → Z` below `σ` exist for which `∂̄_J` is oriented and whose
transitions are the pull-back of `(0,1)`-forms, and for each such `M` there is exactly one natural
orientation `r` of `∂̄_J`.  For `r` the conclusion of Theorem 1.12 holds for `jStd`
(`P1fbModel.StdConclO`) and, with the orientation which corresponds to `r`, for every `J` compatible
with `ω` and every biholomorphic map `ψ : (S², jStd) → (S², J)` (`P1fbModel.JConclO`). -/
theorem p1na_models : ∃ σ : P1faSize,
    (∃ M : P1fbModel, P1faFit σ M.F ∧ M.Oriented ∧ P1WiForms M) ∧
    ∀ M : P1fbModel, P1faFit σ M.F → P1WiForms M →
      ∃ r : OrientationRep M.dbar, (M.dat.IsNatural r ∧ ∀ r', M.dat.IsNatural r' → r' = r) ∧
        M.StdConclO r ∧
        ∀ (J : AlmostComplexStructure E2 S2) (hJ : IsCompatible omS2 J) (U : P1jcUnif J),
          M.JConclO r U ((p1jc_tame_iff J).2 hJ) := by
  obtain ⟨σ, h1, h2, -⟩ := p1zb_models
  refine ⟨σ, h1, fun M hM hG => ?_⟩
  obtain ⟨r, hr, hu⟩ := h2 M hM hG
  exact ⟨r, ⟨hr, hu⟩, p1na_std_concl M hr, fun J hJ U => p1na_j_concl M hr U _⟩

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1wt_translate GWMemoir.p1zb_models GWMemoir.p1wi_exists_model

/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])` with the natural orientation:
`Ψ(α₁, α₂, α₃) = ∫α₁ · ∫α₂ · ∫α₃`** (p. 9), for every strictly increasing sequence of weights
`0 < δ₀ < δ₁ < … < 2π`.

There is a size `σ` for families of charts with the weights `δ` (`P1wtFit`) such that:

(a) there is a model `M` of `W → Z` which fits `σ`, for which `∂̄_J` is oriented and whose
transitions are the pull-back of `(0,1)`-forms (`P1WiForms`);

(b) for every model `M` which fits `σ` and whose transitions are the pull-back of `(0,1)`-forms

1. the charts have the weights `δ`; every object of `Z` is a stable map of arithmetic genus `0`,
   with three marked points, of the class `[ℙ¹]`; and `|Z|` is open in the set of all of these for
   the topology of `P1feOpen`;
2. the points and the linear fibres of `W` are those of the bundle of the `(0,1)`-forms of class
   `(2, δ₀)`, with the section `[α] ↦ [α, ∂̄_J α]` (`P1WiMemoir`);
3. there is exactly one natural orientation `r` of `∂̄_J` (`P1zbDat.IsNatural`): it is given by a
   continuous family, invariant under the morphisms, which is complex at every smooth glued map;
4. the conclusion of Theorem 1.12 holds for `jStd` and `r` (`P1fbModel.StdConclO`);
5. for every smooth almost complex structure `J` compatible with `ω` biholomorphic maps
   `ψ : (S², jStd) → (S², J)` exist, and for each of them the conclusion holds for the objects
   `ψ ∘ u` and the orientation of `∂̄_J` which corresponds to `r` (`P1fbModel.JConclO`);

(c) for any two models as in (b), with their natural orientations `r`, `r'`, there is an oriented
Fredholm problem which contains those of the two models as open parts, and the common part of the
two contains all solutions (`P1zbJoin`).

The readings are those of `GWMemoir.memoir_theorem_1_12_p1_general`, except for the orientation. -/
theorem p1na_theorem_1_12 (δ : ℕ → ℝ) (hδ : 0 < δ 0 ∧ StrictMono δ ∧ ∀ m, δ m < 2 * Real.pi) :
    ∃ σ : P1faSize,
      (∃ M : P1fbModel, P1wtFit δ hδ σ M.F ∧ M.Oriented ∧ P1WiForms M) ∧
      (∀ M : P1fbModel, P1wtFit δ hδ σ M.F → P1WiForms M →
        (M.F.D.CT.δ = δ ∧ M.F.NF.C.δ = δ ∧ M.F.D.CC₀.δ = δ ∧ M.F.D.d = δ 0) ∧
        (∀ α : (p1g2Cat M.F.D).Obj, α.1.dom.arithGenus = 0 ∧ P1soClass α.1.dom α.1.u) ∧
        P1feOpen δ hδ M.F ∧ P1WiMemoir M ∧
        ∃ r : OrientationRep M.dbar, (M.dat.IsNatural r ∧ ∀ r', M.dat.IsNatural r' → r' = r) ∧
          M.StdConclO r ∧
          ∀ (J : AlmostComplexStructure E2 S2) (hJ : IsCompatible omS2 J),
            Nonempty (P1jcUnif J) ∧ ∀ U : P1jcUnif J, M.JConclO r U ((p1jc_tame_iff J).2 hJ)) ∧
      ∀ M M' : P1fbModel, P1wtFit δ hδ σ M.F → P1WiForms M → P1wtFit δ hδ σ M'.F →
        P1WiForms M' → ∀ r r', M.dat.IsNatural r → M'.dat.IsNatural r' →
          Nonempty (P1zbJoin M.dat M'.dat r r') := by
  obtain ⟨σ₁, -, h2, h3⟩ := p1wtT.p1zb_models δ hδ
  obtain ⟨σ₂, hs⟩ := p1wtT.P1faSmall.and δ hδ (p1wtT.p1bvg_small_hemi δ hδ)
    (p1wtT.P1faSmall.and δ hδ (p1wtT.p1zf_small_class δ hδ) (p1wtT.p1zf_family_open δ hδ))
  have hl : ∀ {F : P1FinFam}, P1wtFit δ hδ (σ₁.inf σ₂) F → P1wtFit δ hδ σ₁ F := fun h =>
    p1wtT.P1faFit.left δ hδ h
  refine ⟨σ₁.inf σ₂, p1wtT.p1wi_exists_model δ hδ _, fun M hM hG => ?_,
    fun M M' hM hG hM' hG' => h3 M M' (hl hM) hG (hl hM') hG'⟩
  obtain ⟨a1, a2, a3⟩ := hs M.F (p1wtT.P1faFit.right δ hδ hM)
  obtain ⟨r, hr, hu⟩ := h2 M (hl hM) hG
  refine ⟨⟨hM.δ_eq, hM.CN_δ, hM.CC_δ, hM.d_eq⟩, fun α => ?_, a3, p1wi_bundle hG a1, r, ⟨hr, hu⟩,
    p1na_std_concl M hr, fun J hJ => ⟨p1jc_exists_unif J, fun U => p1na_j_concl M hr U _⟩⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 α.2
  exact a2 i α.1 hi

end GWMemoir
