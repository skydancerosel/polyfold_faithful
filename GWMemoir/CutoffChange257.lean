import GWMemoir.CutoffChange257Ops
import GWMemoir.Trans257

/-!
# Theorem 2.57 for two cut-offs

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57
(p. 58), and the maps (M3)–(M4) of the appendix with `φ = id`.

For two cut-offs `β, β'` the identity family `Γ(a, ξ) = η`, `⊕_a η = ⊕'_a ξ`, `⊖_a η = 0`, is
`Γ_a = π_a + (Γ_a - π_a)`.  By `GWMemoir.Neck.Trans257.cc257_Xop_rep`, on representatives
`Γ_a - π_a` is a sum of four order-zero families (multiplications by `G(s ∓ R/2)`,
`G = F(β)(β' - β)` carried by `|s ∓ R/2| ≤ 1`, conjugated by shifts), so it is in the class
`IsScFam n` (`isScFam_fam0K`, descent along `Qrep`); `π_a` is in the class by Theorem 2.49(2).

* `cc257_isScFam_gamOp`: `Γ` is in the class `IsScFam n` for every `n`, when `δ_0 > 0`.
* **`tr257_cutoffChange`**: `tr257_CutoffChange β β'` for every two cut-offs, when `δ_0 > 0`.
* **`memoir_theorem_2_57_transRot_two_cutoffs`**: Theorem 2.57 for translation-rotation families
  and any two cut-offs `β, β'`.
* `cc257_altCutoff`: the cut-off `β'(s) = β₀((s + s³)/2)` (`β₀ = stdCutoff`), with
  `cc257_altCutoff_ne : β' ≠ β₀`; `cc257_rotData_two_cutoffs`: the theorem for the rotation
  family with the two cut-offs `β₀`, `β'`.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

namespace Trans257

open Glue249

/-! ## 1. The class of `Γ` -/

section Class

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')

local notation "Ep" => scPair δ h0 hmono
local notation "B2" => ballπ (ContinuousLinearMap.id ℝ ℂ)

theorem cc257_isScFam_S (n : ℕ) :
    IsScFam n ℂ (Erep δ h0 hmono) Ep (B2) (cc257_S δ h0 hmono hβ hβ') :=
  (((isScFam_fam0K _ n).add (isScFam_fam0K _ n)).add (isScFam_fam0K _ n)).add
    (isScFam_fam0K _ n)

/-- **`Γ - π` is in the class `IsScFam n`**, by descent along `Qrep`. -/
theorem cc257_isScFam_Xop (n : ℕ) : IsScFam n ℂ Ep Ep (B2) (cc257_Xop δ h0 hmono hβ hβ') :=
  IsScFam.descend (isOpen_ballπ _) (Qrep δ h0 hmono) (Qrep_surjective δ h0 hmono)
    (fun a _ m x => cc257_Xop_rep δ h0 hmono hβ hβ' a m x) (cc257_isScFam_S δ h0 hmono hβ hβ' n)

/-- **`Γ` is in the class `IsScFam n`** for every `n`, when `δ_0 > 0`. -/
theorem cc257_isScFam_gamOp (hδ : 0 < δ 0) (n : ℕ) :
    IsScFam n ℂ Ep Ep (B2) (cc257_gamOp δ h0 hmono hβ hβ') := by
  have h := (isScFam_piOp δ h0 hmono hβ hδ n).add (cc257_isScFam_Xop δ h0 hmono hβ hβ' n)
  have e : (fun a => piOp δ h0 hmono hβ a + cc257_Xop δ h0 hmono hβ hβ' a) =
      cc257_gamOp δ h0 hmono hβ hβ' := funext (cc257_piOp_add_Xop δ h0 hmono hβ hβ')
  rwa [e] at h

/-- On `B_{1/2} ⊕ E`, the identity family `Γ` is given by `cc257_gamOp`. -/
lemma cc257_Γ_eq {q : ((ScBanach.const ℂ).prod Ep) 0} (hq : ‖q.1‖ < 1 / 2) :
    tr257_Γ δ h0 hmono hβ hβ' q = famMap (cc257_gamOp δ h0 hmono hβ hβ') q := by
  change _ = cc257_gamOp δ h0 hmono hβ hβ' q.1 0 q.2
  by_cases ha : q.1 = 0
  · rw [cc257_gamOp_of_not δ h0 hmono hβ hβ' (fun h => h.1 ha)]
    apply tr257_sol_eq
    have := tr257_solves_id_zero (δ := δ) (h0 := h0) (hmono := hmono) hβ hβ' q.2
    rwa [← ha] at this
  · rw [cc257_gamOp_of_mem δ h0 hmono hβ hβ' ⟨ha, hq⟩]
    exact tr257_sol_eq (tr257_solves_id_ne hβ hβ' ha hq q.2)

/-- **Theorem 2.57 for the identity family and two cut-offs** (`0 < δ_0`): `Γ` is sc-smooth on
`B_{1/2} ⊕ E`. -/
theorem tr257_cutoffChange (hδ : 0 < δ 0) : tr257_CutoffChange δ h0 hmono hβ hβ' := by
  have hU : IsScDomain ((ScBanach.const ℂ).prod Ep)
      {q : ((ScBanach.const ℂ).prod Ep) 0 | ‖q.1‖ < 1 / 2} := by
    rw [← famDom_ballπ_pair]
    exact isScDomain_famDom (isOpen_ballπ _)
  have hS : IsScSmooth (E := (ScBanach.const ℂ).prod Ep) (F := Ep)
      {q : ((ScBanach.const ℂ).prod Ep) 0 | ‖q.1‖ < 1 / 2}
      (famMap (cc257_gamOp δ h0 hmono hβ hβ')) := fun n => by
    rw [← famDom_ballπ_pair]
    exact (cc257_isScFam_gamOp δ h0 hmono hβ hβ' hδ n).isSck (isOpen_ballπ _)
  exact hS.congr hU fun q hq => (cc257_Γ_eq δ h0 hmono hβ hβ' hq).symm

end Class

/-! ## 2. Theorem 2.57 for translation-rotation families and two cut-offs -/

section Main

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable {D : tr257_Data W} {c θp θm : ℂ × W → ℝ}
variable {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')

/-- **Theorem 2.57** (Memoir p. 58) for translation-rotation families (the normal form (5.5) with
`r = 0`) and any two cut-offs `β, β'`, for weights `0 < δ_0 < δ_1 < ⋯`: `Φ` is sc-smooth on
`(D_ε × V) ⊕ E'`. -/
theorem memoir_theorem_2_57_transRot_two_cutoffs (hδ : 0 < δ 0)
    (hT : tr257_IsTransRot D c θp θm) : MemoirTheorem257 δ h0 hmono hβ hβ' D :=
  memoir_theorem_2_57_transRot_of_cutoffChange δ h0 hmono hβ hβ'
    (tr257_cutoffChange δ h0 hmono hβ hβ' hδ) hT

end Main

/-! ## 3. A second cut-off, and the witness -/

section Witness

/-- `β'(s) = β₀((s + s³)/2)`, with `β₀ = stdCutoff`. -/
def cc257_altCutoff (s : ℝ) : ℝ := stdCutoff ((s + s ^ 3) / 2)

/-- `β'` satisfies (2.1). -/
theorem cc257_isCutoff_alt : IsCutoff cc257_altCutoff where
  smooth := isCutoff_stdCutoff.smooth.comp (by fun_prop)
  mem _ := isCutoff_stdCutoff.mem _
  symm s := by
    unfold cc257_altCutoff
    rw [show ((-s) + (-s) ^ 3) / 2 = -((s + s ^ 3) / 2) by ring]
    exact isCutoff_stdCutoff.symm _
  one_of_le s hs := isCutoff_stdCutoff.one_of_le _ (by
    nlinarith [mul_nonneg (show 0 ≤ -(s + 1) by linarith) (show 0 ≤ s ^ 2 - s + 2 by nlinarith)])
  deriv_neg s hs := by
    obtain ⟨h1, h2⟩ := hs
    have hg : HasDerivAt (fun s : ℝ => (s + s ^ 3) / 2) ((1 + 3 * s ^ 2) / 2) s := by
      have := ((hasDerivAt_id' s).add (hasDerivAt_pow 3 s)).div_const 2
      refine this.congr_deriv ?_
      norm_num
    have hin : (s + s ^ 3) / 2 ∈ Ioo (-1 : ℝ) 1 := by
      constructor
      · nlinarith [mul_pos (show 0 < s + 1 by linarith) (show 0 < s ^ 2 - s + 2 by nlinarith)]
      · nlinarith [mul_pos (show 0 < 1 - s by linarith) (show 0 < s ^ 2 + s + 2 by nlinarith)]
    have hst : HasDerivAt stdCutoff (deriv stdCutoff ((s + s ^ 3) / 2)) ((s + s ^ 3) / 2) :=
      ((isCutoff_stdCutoff.smooth.differentiable (by simp)) _).hasDerivAt
    have hneg := isCutoff_stdCutoff.deriv_neg _ hin
    rw [show cc257_altCutoff = stdCutoff ∘ (fun s : ℝ => (s + s ^ 3) / 2) from rfl,
      (hst.comp s hg).deriv]
    have : 0 < (1 + 3 * s ^ 2) / 2 := by positivity
    nlinarith

/-- `stdCutoff` is strictly decreasing on `[-1, 1]`. -/
lemma cc257_strictAntiOn_std : StrictAntiOn stdCutoff (Icc (-1 : ℝ) 1) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _) isCutoff_stdCutoff.continuous.continuousOn
    fun x hx => by
      rw [interior_Icc] at hx
      exact isCutoff_stdCutoff.deriv_neg x hx

/-- **The two cut-offs differ**: `β'(1/2) = β₀(5/16) > β₀(1/2)`. -/
theorem cc257_altCutoff_ne : cc257_altCutoff ≠ stdCutoff := fun h => by
  have e := congrFun h (1 / 2)
  rw [cc257_altCutoff, show ((1 / 2 : ℝ) + (1 / 2) ^ 3) / 2 = 5 / 16 by norm_num] at e
  have := cc257_strictAntiOn_std (a := 5 / 16) (b := 1 / 2) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ (by norm_num)
  linarith

/-- **Theorem 2.57 for the rotation family with two different cut-offs** `β₀ = stdCutoff` and
`β' = cc257_altCutoff`, for `δ_m = m + 1`. -/
theorem cc257_rotData_two_cutoffs :
    MemoirTheorem257 (fun m : ℕ => (m : ℝ) + 1) (by positivity)
      (fun i j h => by simp only; exact_mod_cast Nat.add_lt_add_right h 1)
      isCutoff_stdCutoff cc257_isCutoff_alt tr257_rotData :=
  memoir_theorem_2_57_transRot_two_cutoffs _ _ _ isCutoff_stdCutoff cc257_isCutoff_alt
    (by norm_num) tr257_rotData_isTransRot

end Witness

end Trans257

end GWMemoir.Neck
