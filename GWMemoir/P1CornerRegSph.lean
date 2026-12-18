import GWMemoir.P1CornerRegTwo

/-!
# Regularity of the glued maps of the corner charts of type `11`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.1, 1.4
(pp. 3–4), Theorem 2.49 (p. 50) and §3.1 (Definition 3.9, p. 70), for the corner charts of
`M̄₀,₃(ℙ¹, 1)` on the chain `chain3` (`GWMemoir.P1CornerGlue`).  The map of type `11` is
`M_κ ∘ ⊕_{a₂}(type 10)` on one sphere without nodes, with both necks glued.

At `y ≠ e₂` it has the local form by `p1cr_gl_local`: the first sphere of type `10` has it at
`y ≠ e₂` (`p1cr_loc10`), and `u_C` has it at `Θ_{a₂}(y) ≠ e₂`.  At `e₂` it is `u_C ∘ Θ_{a₂}`
near `e₂` and `Θ_{a₂}(e₂) = -e₂`, which is not a nodal point of `u_C`
(`p1cr_gl_local_pt2`).  On the first sphere of type `10`, near `e₂`, the map is `u_B ∘ r`
(`p1cg10_inner`), so it misses `-e₂` there, as `p1cr_gl_local` asks.

## Main statements

* **`p1cr_loc11`**: the local form of the map of type `11` at every point;
* **`p1cr_reg11`**: `P1NRegSa a (p1CMap11 C.L κ β a₁ a₂ η)` for every `0 < |a| < 1/2` (the
  regularity field of the objects `p1NObjSphM`), and **`p1cr_hloc11`**: the class `H³_loc` on
  every marked sphere, in particular on `p1CDom11`;
* **`p1cr_exists_reg11`**: for a chart with `C.L = p1NLoc` there is `r > 0` such that these hold
  for the maps `p1CMapE11` of all points `x` of `E_c` with `‖x‖ < r`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

section Eleven

variable {C : NTChart chain3 ntCentre3} {η : Section E2 chain3.X} (hη : P1crSmall C η)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (κ : p1Conf3) {a₁ a₂ : ℂ} (ha0₁ : a₁ ≠ 0)
  (ha₁ : ‖a₁‖ < 1 / 2) (ha0₂ : a₂ ≠ 0) (ha₂ : ‖a₂‖ < 1 / 2)

include hη hβ ha0₁ ha₁ ha0₂ ha₂

omit hη hβ ha0₁ ha₁ ha0₂ ha₂ in
lemma p1cr_exp_lt_half' {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    Real.exp (-Real.pi * glLength a) < 1 / 2 := by
  have := p1cg_exp_lt_half ha0 ha; norm_num at this ⊢; linarith

omit hη hβ ha0₁ ha₁ ha0₂ ha₂ in
lemma p1cr_exp_lt_half'' {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    2 * Real.exp (-Real.pi * glLength a) < 1 := by
  have := p1cg_exp_lt_half ha0 ha; linarith

/-- **The map of type `11` has the local form at every point.** -/
theorem p1cr_loc11 (y : S2) :
    P1NGluLocal (p1cgGl11 (ntExp ntCentre3 C.L η) β a₁ a₂) y := by
  set u := ntExp ntCentre3 C.L η with hu
  have hC : ∀ z : S2, p1cgGl10 u β a₁ (Sum.inr z) ≠ -pt 2 :=
    fun z => (hη.read.ghost 2 (by decide) z).1
  by_cases h2 : y = pt 2
  · rw [h2]
    exact p1cr_gl_local_pt2 hβ a₂ hC (hη.loc' 2 (p1cr_nn2 (pt_ne_neg 2).symm))
  · have hWc : Continuous (p1cgGl10 u β a₁) :=
      p1cg10_continuous hη.continuous hβ hη.read.avoid (p1cr_exp_lt_half' ha0₁ ha₁)
    refine p1cr_gl_local hβ a₂ hWc (ρ := 1) (p1cr_exp_lt_half'' ha0₂ ha₂) ?_ hC
      (p1cr_loc10 hη hβ ha0₁ ha₁ h2)
      (fun hy' => hη.loc' 2 (p1cr_nn2 (p1cr_theta_ne_pt2 a₂ hy')))
    intro z hz hzρ
    have h1 : ‖nodeU_chart z‖ ≤ 1 := by
      rw [p1ng_norm_phi hz] at hzρ; linarith [norm_nonneg (nodeU_chart z)]
    have hB := (hη.read.ghost 1 (by decide) (rotS ntFlip z)).1
    rw [p1cg10_inner u hβ ha0₁ ha₁ hz h1 hB]
    exact hB

/-- **The map of type `11` is continuous.** -/
theorem p1cr_continuous11 : Continuous (p1CMap11 C.L κ β a₁ a₂ η) :=
  p1CMap11_continuous hβ C.L κ ha0₁ ha₁ ha0₂ ha₂ hη.continuous hη.read.avoid
    (p1cr_exp_lt_half' ha0₁ ha₁)

/-- **Type `11` satisfies `P1NRegSa`**, for every `0 < |a| < 1/2`. -/
theorem p1cr_reg11 {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    P1NRegSa a ha0 ha (p1CMap11 C.L κ β a₁ a₂ η) where
  continuous := p1cr_continuous11 hη hβ κ ha0₁ ha₁ ha0₂ ha₂
  regular x := (p1cr_loc_comp_left (contMDiff_p1Mob_left κ)
    (p1cr_loc11 hη hβ ha0₁ ha₁ ha0₂ ha₂ x)).isHlocNear ha0 ha

/-- **Type `11` is of class `H³_loc` on every marked sphere**, in particular on `p1CDom11`. -/
theorem p1cr_hloc11 {n : ℕ} (w : Fin n → S2) (hw : Injective w) (x : S2) :
    (p1nmSph w hw).IsHlocNear (E := E2) 3 (p1CMap11 C.L κ β a₁ a₂ η) x :=
  p1cr_isHlocNear_sph w hw (p1cr_continuous11 hη hβ κ ha0₁ ha₁ ha0₂ ha₂)
    (p1cr_loc_comp_left (f := p1cgGl11 (ntExp ntCentre3 C.L η) β a₁ a₂)
      (contMDiff_p1Mob_left κ) (p1cr_loc11 hη hβ ha0₁ ha₁ ha0₂ ha₂ x))

end Eleven

/-- **The regularity of the maps of type `11` of the points of `E_c`**: for a chart on the chain
with `C.L = p1NLoc` there is `r > 0` such that for `‖x‖ < r` and `0 < |a₁|, |a₂| < 1/2` the map
`p1CMapE11` is continuous and of class `H³_loc` on `p1CDom11`. -/
theorem p1cr_exists_reg11 (C : NTChart chain3 ntCentre3) (hL : C.L = p1NLoc) (κ : p1Conf3)
    {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∃ r > 0, ∀ x : (ntEuSc C) 0, ‖x‖ < r → ∀ a₁ a₂ : ℂ, ∀ (h01 : a₁ ≠ 0) (h1 : ‖a₁‖ < 1 / 2)
      (h02 : a₂ ≠ 0) (h2 : ‖a₂‖ < 1 / 2), Continuous (p1CMapE11 C κ β a₁ a₂ x) ∧
        ∀ y, (p1CDom11 a₁ a₂ h01 h1 h02 h2).IsHlocNear (E := E2) 3 (p1CMapE11 C κ β a₁ a₂ x) y := by
  obtain ⟨r, hr, h⟩ := p1cr_exists_small C hL
  exact ⟨r, hr, fun x hx a₁ a₂ h01 h1 h02 h2 =>
    ⟨p1cr_continuous11 (h x hx) hβ κ h01 h1 h02 h2,
      p1cr_hloc11 (h x hx) hβ κ h01 h1 h02 h2 _ _⟩⟩

end GWMemoir
