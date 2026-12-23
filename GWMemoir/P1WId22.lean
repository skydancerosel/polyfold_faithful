import GWMemoir.P1WId21
import GWMemoir.P1WId6

/-!
# The bundle `W → Z` is the bundle of the `(0,1)`-forms of class `(2, δ₀)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (pp. 7–8), Theorem 1.10,
Section 4 and Theorem 1.12, for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

* **`p1wi_at_all`**: on small families (`P1bvgHemi`), at every point `x` of every chart `Ψ_i` of
  `Z`, the relation "`v ∈ L_i(x)` represents `ξ`" is a linear bijection of the fibre `L_i(x)` (the
  splicing core over the gluing parameters of `x`) onto the forms of class `(2, δ₀)` along the map
  of `Ψ_i(x)`, the class `P1WiClass` of the memoir;
* `p1wiFib α`: the linear space of the forms of class `(2, δ₀)` along `α`; `p1wi_mem_fib`: for the
  objects `α` of `Z` its elements are exactly the forms with `P1WiClass`;
* **`p1wi_full`**: the fibres of `W` are the spaces `p1wiFib α`;
* **`p1wiPoints`**: hence the points of `W` are the classes `[α, ξ]`, `ξ` of class `(2, δ₀)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

/-! ## 1. The fibres over all points of the charts -/

section All

variable {F : P1FinFam} (H : P1fbIn F) (hH : P1bvgHemi F.D)

include hH in
/-- **At every point of every chart the fibre is the space of the forms of class `(2, δ₀)`.** -/
theorem p1wi_at_all (i) (x : (p1gbΨ F.D H.trans H.h322 i).O) :
    P1WiAt (p1bz7Ob F.D i x).dom (p1bz7Ob F.D i x).u F.D.d ((p1wiReal H).Rep i x) := by
  match i, x with
  | .sm, x => exact p1wi_at_sm F.D H.trans H.h322 x
  | .N s j, x =>
    by_cases h0 : x.down.1.1 = 0
    · have h1 := p1wi_at_N0 F.NF H.trans H.h322 s j x h0 (by
          have h := ((p1gb10_mem_iff F.NF (F.D.rN s j) x.down.1).1 x.down.2).2
          have h' : ‖(p1gb10L F.NF x.down.1).2‖ < F.D.rN s j := h
          rw [← p1bz_norm F.NF]
          exact h'.trans_le (F.hrN s j))
      have e : p1bz12N F.NF H.trans H.h322 s j (F.hrN s j) x = _ := dif_pos h0
      exact h1.congr fun v ζ => by
        change _ ↔ (p1bz12N F.NF H.trans H.h322 s j (F.hrN s j) x).Rep v ζ
        rw [e]
    · exact p1wi_at_Ne F.NF H.trans H.h322 F.hrN hH x h0
  | .T j, x =>
    by_cases h0 : x.down.1.1.2 p1nbJ = 0
    · exact p1wi_at_T0 F.TF H.trans H.h322 (F.hrT j) x h0
    · exact p1wi_at_Te F.TF H.trans H.h322 F.hrT hH x h0
  | .C s j, x =>
    by_cases h1 : x.down.1.1.1 = 0 <;> by_cases h2 : x.down.1.1.2 = 0
    · have h0 : x.down.1.1 = 0 := Prod.ext h1 h2
      have h3 := p1wi_at_C0 F.CF H.trans H.h322 s j ((F.hrC s j).trans (p1bw12Rad_le_C F.D)) x h0
      have e : p1bz13At F.CF H.trans H.h322 F.hrN F.hrT F.hrC
          (p1byCor F.CF H.trans H.h322 F.hrC) (.C s j) x = _ := dif_pos h0
      exact h3.congr fun v ζ => by
        change _ ↔ (p1bz13At F.CF H.trans H.h322 F.hrN F.hrT F.hrC
          (p1byCor F.CF H.trans H.h322 F.hrC) (.C s j) x).Rep v ζ
        rw [e]
    · exact (p1wi_at_C01 F.CF H.trans H.h322 s j F.hrC x h1 h2).congr fun v ζ =>
        (p1bwtC_rep_01 F.CF H.trans H.h322 F.hrC h1 h2 F.hrN F.hrT).symm
    · refine (p1wi_at_C10 F.CF H.trans H.h322 s j F.hrC x h1 h2).congr fun v ζ => ?_
      exact (p1buc16_rep10 F.CF H.trans H.h322 F.hrC F.hrN F.hrT h1 h2).symm
    · exact p1wi_at_C11 F.NF F.TF F.CF H.trans H.h322 F.hrN F.hrT F.hrC hH x h1 h2

end All

/-! ## 2. The space of the forms of class `(2, δ₀)` -/

/-- **The `(0,1)`-forms of class `(2, δ₀)` along `α`**, as a linear space: the span of the set of
the forms with `P1WiClass`.  For the objects of `Z` this set is itself a linear space
(`p1wi_mem_fib`). -/
def p1wiFib {d : ℝ} (α : StableMap omS2 3 3 d) : Submodule ℝ (Form E2 α.dom) :=
  Submodule.span ℝ {ζ | P1WiClass α.dom α.u d ζ}

lemma p1wi_mem_of_at {d : ℝ} {α : StableMap omS2 3 3 d} {L : Type*} [AddCommGroup L] [Module ℝ L]
    {Rep : L → Form E2 α.dom → Prop} (h : P1WiAt α.dom α.u d Rep) (ζ : Form E2 α.dom) :
    ζ ∈ p1wiFib α ↔ P1WiClass α.dom α.u d ζ := by
  refine ⟨fun hζ => ?_, fun hζ => Submodule.subset_span hζ⟩
  refine Submodule.span_induction (p := fun ζ _ => P1WiClass α.dom α.u d ζ) (fun _ h => h) ?_
    (fun _ _ _ _ h1 h2 => h.cadd h1 h2) (fun r _ _ h1 => h.csmul r h1) hζ
  obtain ⟨ζ₀, h0, -⟩ := h.exi 0
  have h1 := h.csmul 0 h0
  rwa [zero_smul] at h1

section Full

variable {M : P1fbModel} (hH : P1bvgHemi M.F.D)

include hH in
/-- **For the objects `α` of `Z` the elements of `p1wiFib α` are the forms of class `(2, δ₀)`.** -/
theorem p1wi_mem_fib (α : P1WiObj M) (ζ : Form E2 (p1wiMap M α).dom) :
    ζ ∈ p1wiFib (p1wiMap M α) ↔ P1WiClass (p1wiMap M α).dom (p1wiMap M α).u M.F.D.d ζ := by
  obtain ⟨i, x, rfl⟩ := p1wi_cov M α
  exact p1wi_mem_of_at (α := p1bz7Ob M.F.D i x) (p1wi_at_all M.tr hH i x) ζ

include hH in
/-- **The fibres of `W` are the spaces of the forms of class `(2, δ₀)`.** -/
theorem p1wi_full : P1WiFull M p1wiFib where
  iso {α β} f ξ hξ := by
    rw [p1wi_mem_fib hH] at hξ ⊢
    exact hξ.iso f
  chart i x := (p1wi_at_all M.tr hH i x).equiv (p1wiFib (p1bz7Ob M.F.D i x))
    (p1wi_mem_of_at (α := p1bz7Ob M.F.D i x) (p1wi_at_all M.tr hH i x))
    fun v w ζ => (p1wiReal M.tr).uniq i x v w ζ

/-- **The points of `W` are the isomorphism classes `[α, ξ]`**: `α` an object of `Z`, `ξ` a
`(0,1)`-form of class `(2, δ₀)` along `α`; `(α, ξ) ~ (β, ζ)` if `ζ ∘ Tf = ξ` for an isomorphism
`f : α ≅ β` of the stable maps. -/
def p1wiPoints (h : P1WiForms M) : M.WPt ≃ Quotient (p1wiSetoid M p1wiFib) :=
  (p1wi_full hH).points h

end Full

end GWMemoir
