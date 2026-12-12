import GWMemoir.P1NCTAbs
import GWMemoir.P1NCFExc
import Polyfold.Chapter3.SolutionLinearization

/-!
# The level-`0` operators of a filled section: Fredholm property and index

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118), for a filled section `f(a, x) = S_a x + N(x) + c(a)` on `ℂ ⊕ E`
(`GWMemoir.p1ncpMap`): generic statements on the operators `S_a + D N(x)` on level `0`.

## A factorization through an isomorphism

Let `P₀ : X → Y` be Fredholm, `U : Z → Y`, `Q : Y → Z` bounded, and `Θ : Z → Z` an idempotent
with `Q U Θ = Θ`.  Then `Θ̃ = U Θ Q` is an idempotent of `Y`, so `1 + Θ̃` is an isomorphism with
inverse `1 − ½ Θ̃` (`p1ncuIso`).  If `P = P₀ + U Θ Q P₀ + C` with `C` compact, then
`P = (1 + Θ̃) P₀ + C` is Fredholm and `ind P = ind P₀` (**`p1ncu_fredholm_factor`**).

For the filled section of a ghost-bubble chart, `Θ` is the part `1 − π̂_a` of the hat scale
of the gluing at the node, `U = Θ⁺` the transfer from the constant map to `u₀` and `Q = Q₂` the
cut-off towards the node.

## Small perturbations

**`p1ncu_eventually_fredholm`**: for a family `b ↦ L_b` of operators continuous at `b₀` in the
operator norm with `L_{b₀}` Fredholm, `L_b` is Fredholm of index `ind L_{b₀}` near `b₀`.

## A smaller domain

`P1NCTData.restrict`: patching data on `{|a| < r} × W` give patching data on
`{|a| < r} × W'` for an open `W' ⊆ W` containing `0`; **`P1NCTData.core_restrict`**:
`P1NCFCore … (d + 2)` on the smaller domain when the operators `S_a + D N(x)` on level `0` are
Fredholm of index `d` at the smooth points of `W'`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. A factorization through an isomorphism -/

section Banach

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- `Θ̃ = U Θ Q` is idempotent when `Θ` is and `Q U Θ = Θ`. -/
lemma p1ncu_idem (U : Z →L[ℝ] Y) (Q : Y →L[ℝ] Z) (Θ : Z →L[ℝ] Z) (hΘ : ∀ z, Θ (Θ z) = Θ z)
    (hQU : ∀ z, Q (U (Θ z)) = Θ z) (y : Y) :
    (U ∘L Θ ∘L Q) ((U ∘L Θ ∘L Q) y) = (U ∘L Θ ∘L Q) y := by
  simp only [ContinuousLinearMap.comp_apply, hQU, hΘ]

/-- **`1 + U Θ Q` is an isomorphism**, with inverse `1 − ½ U Θ Q`. -/
def p1ncuIso (U : Z →L[ℝ] Y) (Q : Y →L[ℝ] Z) (Θ : Z →L[ℝ] Z) (hΘ : ∀ z, Θ (Θ z) = Θ z)
    (hQU : ∀ z, Q (U (Θ z)) = Θ z) : Y ≃L[ℝ] Y :=
  ContinuousLinearEquiv.equivOfInverse (1 + U ∘L Θ ∘L Q) (1 - (1 / 2 : ℝ) • (U ∘L Θ ∘L Q))
    (fun y => by
      have h := p1ncu_idem U Q Θ hΘ hQU y
      simp only [_root_.sub_apply, _root_.add_apply,
        _root_.one_apply_eq_self, _root_.smul_apply, map_add, h]
      module)
    (fun y => by
      have h := p1ncu_idem U Q Θ hΘ hQU y
      simp only [_root_.sub_apply, _root_.add_apply,
        _root_.one_apply_eq_self, _root_.smul_apply, map_sub, map_smul, h]
      module)

lemma p1ncuIso_apply (U : Z →L[ℝ] Y) (Q : Y →L[ℝ] Z) (Θ : Z →L[ℝ] Z) (hΘ : ∀ z, Θ (Θ z) = Θ z)
    (hQU : ∀ z, Q (U (Θ z)) = Θ z) (y : Y) : p1ncuIso U Q Θ hΘ hQU y = y + U (Θ (Q y)) := rfl

/-- **A factorization through an isomorphism**: if `P₀` is Fredholm, `Θ` is idempotent,
`Q U Θ = Θ` and `P = P₀ + U Θ Q P₀ + C` with `C` compact, then `P` is Fredholm and
`ind P = ind P₀`. -/
theorem p1ncu_fredholm_factor {P₀ P : X →L[ℝ] Y} (hP₀ : P₀.IsFredholm) (U : Z →L[ℝ] Y)
    (Q : Y →L[ℝ] Z) (Θ : Z →L[ℝ] Z) (hΘ : ∀ z, Θ (Θ z) = Θ z) (hQU : ∀ z, Q (U (Θ z)) = Θ z)
    {C : X →L[ℝ] Y} (hC : IsCompactOperator C) (hP : ∀ h, P h = P₀ h + U (Θ (Q (P₀ h))) + C h) :
    P.IsFredholm ∧ fredholmIndex P = fredholmIndex P₀ := by
  set J := p1ncuIso U Q Θ hΘ hQU
  obtain ⟨h1, h2⟩ := p1ncf_isFredholm_conj hP₀ (ContinuousLinearEquiv.refl ℝ X) J
  have e : P = (J : Y →L[ℝ] Y) ∘L P₀ ∘L (ContinuousLinearEquiv.refl ℝ X : X →L[ℝ] X) + C := by
    refine ContinuousLinearMap.ext fun h => ?_
    rw [hP h]
    rfl
  rw [e]
  exact ⟨isFredholm_add_isCompactOperator h1 hC,
    (fredholmIndex_add_isCompactOperator h1 hC).trans h2⟩

/-! ## 2. Small perturbations -/

/-- **Fredholm operators and their index near a Fredholm operator**: for a family `b ↦ L_b`
continuous at `b₀` in the operator norm, with `L_{b₀}` Fredholm, `L_b` is Fredholm of index
`ind L_{b₀}` for `b` near `b₀`. -/
theorem p1ncu_eventually_fredholm {B : Type*} [TopologicalSpace B] {b₀ : B} {L : B → X →L[ℝ] Y}
    (hL : ContinuousAt L b₀) (h : (L b₀).IsFredholm) :
    ∀ᶠ b in 𝓝 b₀, (L b).IsFredholm ∧ fredholmIndex (L b) = fredholmIndex (L b₀) := by
  obtain ⟨v, hv⟩ := h.exists_isQuasiInverse
  have hc : ContinuousAt (fun b => ‖v‖ * ‖L b - L b₀‖) b₀ :=
    continuousAt_const.mul (hL.sub continuousAt_const).norm
  have h0 : ‖v‖ * ‖L b₀ - L b₀‖ < 1 := by simp
  filter_upwards [hc.eventually_lt continuousAt_const h0] with b hb
  have := isFredholm_fredholmIndex_add_of_norm_lt hv hb
  rwa [add_sub_cancel] at this

end Banach

/-! ## 3. A smaller domain -/

variable {E F Eb E₁ F₁ E₂ F₂ : ScBanach}

namespace P1NCTData

variable (D : P1NCTData E F Eb E₁ F₁ E₂ F₂)

/-- **The patching data on a smaller domain** `{|a| < r} × W'`, `W' ⊆ W` open, `0 ∈ W'`. -/
def restrict {W' : Set (E 0)} (hW' : IsOpen W') (hW'0 : (0 : E 0) ∈ W') (hsub : W' ⊆ D.W) :
    P1NCTData E F Eb E₁ F₁ E₂ F₂ :=
  { D with
    W := W'
    hW := hW'
    hW0 := hW'0
    hf := D.hf.of_subset
      ((isScDomain_linFamU (X := E) (r := D.r)).inter_isOpen (hW'.preimage continuous_snd))
      (show p1ncpDom E D.r W' ⊆ p1ncpDom E D.r D.W from fun _ hp => ⟨hp.1, hsub hp.2⟩)
    hW₁ := fun x hx => D.hW₁ x (hsub hx)
    hI₁ := fun p hp => D.hI₁ p ⟨hp.1, hsub hp.2⟩
    hI₂ := fun p hp => D.hI₂ p ⟨hp.1, hsub hp.2⟩ }

/-- **`P1NCFCore` on a smaller domain**, when the operators `S_a + D N(x)` on level `0` are
Fredholm of index `d` at the smooth points of `W'`. -/
theorem core_restrict {W' : Set (E 0)} (hW' : IsOpen W') (hW'0 : (0 : E 0) ∈ W')
    (hsub : W' ⊆ D.W) {d : ℤ}
    (HF : ∀ a : ℂ, ‖a‖ < D.r → ∀ x ∈ W', x ∈ E.smooth →
      (p1ncpOp D.S D.N 0 a x).IsFredholm ∧ fredholmIndex (p1ncpOp D.S D.N 0 a x) = d) :
    P1NCFCore (p1ncpDom E D.r W') D.f (d + 2) :=
  (D.restrict hW' hW'0 hsub).core HF

end P1NCTData

end GWMemoir
