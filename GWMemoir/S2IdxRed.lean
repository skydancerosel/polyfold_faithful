import GWMemoir.S2IdxChart

/-!
# Proposition 4.23 (1) at `η = 0` from a level-`0` identity

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118) at the point `η = 0` of `f_u` (`GWMemoir.s2F`), `u = id` on `sphere3`, `J = jStd`.
The linearization operator `L = derivOpAt … 0` of `f_u` at `0` is determined by its level-`0`
map `s2DF` (`GWMemoir.derivOpAt_s2F_zero`).  Hence:

* **`s2_index_of_scPlus`**: if on level `0`, `D f_u(0) = D_Z + S` for one real Cauchy–Riemann
  operator `D_Z = Ψ⁻¹ (1 − P₂)(∂̄ + Z) Ψ` (`GWMemoir.s2CR`) and an sc⁺-operator `S`, then `L` is
  sc-Fredholm of index `6` (`0 < δ₀`);
* `s2_index_of_eq`: the case `S = 0`.

The level-`0` identity is the remaining input; `GWMemoir.coeFn_s2DF_disc` and
`GWMemoir.s2_conj_dbar` give its first-order part in the charts of `S²`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {Z : sphere3.S → C2 →L[ℝ] E2 →L[ℝ] C2} (hZ : IsDiscSmooth Z) (hZa : IsAntiZ (jC2.J 0) Z)

/-- The linearization operator of Proposition 4.23 at `η = 0`, for `J = jStd`. -/
abbrev s2LinOp : ScOperator (s2SecSc hA δ h0 hmono) (s2FibSc jStd hA δ h0 hmono) :=
  derivOpAt (isScSmooth_s2F jStd hA G δ h0 hmono) (s2_zero_mem_lvlSet hA δ h0 hmono)
    (s2SecSc hA δ h0 hmono).zero_mem_smoothLvl_one

/-- **Proposition 4.23 (1) at `0` from `D f_u(0) = D_Z + S`**, `S` an sc⁺-operator. -/
theorem s2_index_of_scPlus (hδ : 0 < δ 0)
    (S : ScPlus (s2SecSc hA δ h0 hmono) (s2FibSc jStd hA δ h0 hmono))
    (h : ∀ v, s2DF jStd hA G δ h0 hmono v =
      s2CR hA G δ h0 hmono hZ hZa 0 v + S.toScOperator 0 v) :
    IsScFredholm (s2LinOp hA G δ h0 hmono) ∧ scIndex (s2LinOp hA G δ h0 hmono) = 6 := by
  have e : s2LinOp hA G δ h0 hmono = s2CR hA G δ h0 hmono hZ hZa + S.toScOperator :=
    ScOperator.ext_base (ContinuousLinearMap.ext fun v => by
      rw [derivOpAt_s2F_zero]; exact h v)
  obtain ⟨h1, h2⟩ := s2CR_index hA G δ h0 hmono hZ hZa hδ
  rw [e]
  exact ⟨proposition_1_1_11_preprint h1 S, (proposition_1_1_11_index h1 S).trans h2⟩

/-- **Proposition 4.23 (1) at `0` from `D f_u(0) = D_Z`** on level `0`. -/
theorem s2_index_of_eq (hδ : 0 < δ 0)
    (h : ∀ v, s2DF jStd hA G δ h0 hmono v = s2CR hA G δ h0 hmono hZ hZa 0 v) :
    IsScFredholm (s2LinOp hA G δ h0 hmono) ∧ scIndex (s2LinOp hA G δ h0 hmono) = 6 := by
  have e : s2LinOp hA G δ h0 hmono = s2CR hA G δ h0 hmono hZ hZa :=
    ScOperator.ext_base (ContinuousLinearMap.ext fun v => by
      rw [derivOpAt_s2F_zero]; exact h v)
  rw [e]
  exact s2CR_index hA G δ h0 hmono hZ hZa hδ

end GWMemoir
