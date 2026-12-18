import GWMemoir.P1CornerRegMain

/-!
# Admissible sections for the corner charts: regularity and area

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.1, 1.4
(pp. 3–4) and §3.1 (Definition 3.9, p. 70), for the corner charts of `M̄₀,₃(ℙ¹, 1)` on the chain
`chain3` (`GWMemoir.P1CornerGlue`).  A section `η` along `c.fold` is admissible
(`P1CornerAdm C η`) if it satisfies `P1crSmall C η` (continuous, matching, represented by a block
tuple, small for the atlas, read in the chart at `e₂`) and the input `P1crFar C.L η` on the main
component.  Then the glued maps of the three types satisfy the regularity and area fields of the
objects of the one-node charts:

* type `10`: `P1NReg0 δ₀` and `P1NArea0` (`P1CornerAdm.reg10`, `P1CornerAdm.area10`);
* type `01`: `P1NReg0 δ₀` and `P1NArea0` (`P1CornerAdm.reg01`, `P1CornerAdm.area01`);
* type `11`: `P1NRegSa a` and `P1NAreaSa a` for every `0 < |a| < 1/2`, and `H³_loc` on every
  marked sphere (`P1CornerAdm.reg11`, `P1CornerAdm.area11`, `P1CornerAdm.hloc11`),

with `δ₀ = C.δ 0`, for `0 < |a₁|, |a₂| < 1/2` and a cut-off `β`.

## Witnesses

* **`p1CornerAdm_zero`**: the centre `η_0 = 0` is admissible, for a chart with `C.L = p1NLoc`;
* **`p1cr_exists_adm`**: there is `r > 0` such that a point `x` of `E_c` with `‖x‖ < r` is
  admissible as soon as `P1crFar` holds for `η_x`; `P1crSmall` holds for all of them;
* **`p1cr_witness`**: a chart on the chain with `C.L = p1NLoc` and `δ₀ = C.δ 0 < 2π` exists, and
  its centre is admissible.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-- **An admissible section for the corner charts**: the input on the whole chain and the input
on the main component. -/
structure P1CornerAdm (C : NTChart chain3 ntCentre3) (η : Section E2 chain3.X) : Prop where
  small : P1crSmall C η
  far : P1crFar C.L η

namespace P1CornerAdm

variable {C : NTChart chain3 ntCentre3} {η : Section E2 chain3.X} (h : P1CornerAdm C η)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (κ : p1Conf3)

include h hβ

/-- Type `10`: the regularity of the objects over `a₂ = 0`. -/
theorem reg10 {a₁ : ℂ} (ha0 : a₁ ≠ 0) (ha : ‖a₁‖ < 1 / 2) :
    P1NReg0 (C.δ 0) (p1CMap10 C.L κ β a₁ η) :=
  p1cr_reg10 h.small hβ κ ha0 ha

/-- Type `10`: area `> 0` on the first sphere, `≥ 0` on the second. -/
theorem area10 {a₁ : ℂ} (ha0 : a₁ ≠ 0) (ha : ‖a₁‖ < 1 / 2) :
    P1NArea0 (p1CMap10 C.L κ β a₁ η) :=
  p1cr_area10 h.small h.far hβ κ ha0 ha

/-- Type `01`: the regularity of the objects over `a₁ = 0`. -/
theorem reg01 {a₂ : ℂ} (ha0 : a₂ ≠ 0) (ha : ‖a₂‖ < 1 / 2) :
    P1NReg0 (C.δ 0) (p1CMap01 C.L κ β a₂ η) :=
  p1cr_reg01 h.small hβ κ ha0 ha

/-- Type `01`: area `> 0` on the first sphere, `≥ 0` on the second. -/
theorem area01 {a₂ : ℂ} (ha0 : a₂ ≠ 0) (ha : ‖a₂‖ < 1 / 2) :
    P1NArea0 (p1CMap01 C.L κ β a₂ η) :=
  p1cr_area01 h.small h.far hβ κ ha0 ha

variable {a₁ a₂ : ℂ} (ha0₁ : a₁ ≠ 0) (ha₁ : ‖a₁‖ < 1 / 2) (ha0₂ : a₂ ≠ 0) (ha₂ : ‖a₂‖ < 1 / 2)

include ha0₁ ha₁ ha0₂ ha₂

/-- Type `11`: the regularity of the objects over `a ≠ 0`. -/
theorem reg11 {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    P1NRegSa a ha0 ha (p1CMap11 C.L κ β a₁ a₂ η) :=
  p1cr_reg11 h.small hβ κ ha0₁ ha₁ ha0₂ ha₂ ha0 ha

/-- Type `11`: the area on the sphere is `≥ 0`. -/
theorem area11 {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    P1NAreaSa a ha0 ha (p1CMap11 C.L κ β a₁ a₂ η) :=
  p1cr_area11 h.small h.far hβ κ ha0₁ ha₁ ha0₂ ha₂ ha0 ha

/-- Type `11`: the area on the sphere is `> 0`. -/
theorem area11_pos {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (x : S2) :
    0 < (nodeSa_surf a ha0 ha).area omS2 (p1CMap11 C.L κ β a₁ a₂ η) x :=
  p1cr_area11_pos h.small h.far hβ κ ha0₁ ha₁ ha0₂ ha₂ ha0 ha x

/-- Type `11`: the class `H³_loc` on every marked sphere, in particular on `p1CDom11`. -/
theorem hloc11 {n : ℕ} (w : Fin n → S2) (hw : Injective w) (x : S2) :
    (p1nmSph w hw).IsHlocNear (E := E2) 3 (p1CMap11 C.L κ β a₁ a₂ η) x :=
  p1cr_hloc11 h.small hβ κ ha0₁ ha₁ ha0₂ ha₂ w hw x

end P1CornerAdm

/-! ## Witnesses -/

/-- **The centre is admissible**, for a chart on the chain with the local addition `p1NLoc`. -/
theorem p1CornerAdm_zero (C : NTChart chain3 ntCentre3) (hL : C.L = p1NLoc) :
    P1CornerAdm C (ntocEta C 0) := by
  obtain ⟨r, hr, h⟩ := p1cr_exists_small C hL
  refine ⟨h 0 (by rw [norm_zero]; exact hr), ?_⟩
  rw [p1cg_ntocEta_zero]
  exact p1crFar_zero _

/-- **The points of `E_c` of small norm**: `P1crSmall` holds for all of them, and they are
admissible as soon as `P1crFar` holds. -/
theorem p1cr_exists_adm (C : NTChart chain3 ntCentre3) (hL : C.L = p1NLoc) :
    ∃ r > 0, ∀ x : (ntEuSc C) 0, ‖x‖ < r → P1crSmall C (ntocEta C x) ∧
      (P1crFar C.L (ntocEta C x) → P1CornerAdm C (ntocEta C x)) := by
  obtain ⟨r, hr, h⟩ := p1cr_exists_small C hL
  exact ⟨r, hr, fun x hx => ⟨h x hx, fun hf => ⟨h x hx, hf⟩⟩⟩

/-- **A chart with an admissible centre exists**: a chart on the chain with `C.L = p1NLoc` and
`C.δ 0 < 2π`, whose centre is admissible. -/
theorem p1cr_witness :
    ∃ C : NTChart chain3 ntCentre3, C.L = p1NLoc ∧ C.δ 0 < 2 * Real.pi ∧
      P1CornerAdm C (ntocEta C 0) := by
  obtain ⟨C, -, hL, -⟩ := nt_exists_chart_chain3
  exact ⟨C, hL, C.hδ 0, p1CornerAdm_zero C hL⟩

end GWMemoir
