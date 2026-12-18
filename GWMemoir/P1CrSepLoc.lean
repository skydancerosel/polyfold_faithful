import GWMemoir.P1CornerSig

/-!
# Where the glued map of type `11` takes a value far from the node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12 (p. 69),
for the corner charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` (`GWMemoir.P1CornerSig`).  Let `u = exp_{c.fold}(η)`
with the input `P1csgIn u` and the reading `P1cgRead L 1 η`.  The glued map of type `11` is
`u_A ∘ M_{c₁}` away from the two necks, a map close to `e₂` on the necks and on the ghosts.  So a
value `y₀` with `‖χ(y₀)‖ ≥ 3/4` is taken only at points `y` with `M_{c₁} y` at `‖χ‖ > 1/4`, that
is at `y = -e₂` or at `‖χ(y)‖ > 1/(4|c₁|)` (**`p1crs_gl11_loc`**): near `-e₂`, far from the three
marked points `z_k, z_i, z_j` (at `χ = 1, c₂, -i c₂`).

## Main results

* `p1crs_exp_lt_quarter`: `e^{-π R(a)} < 1/4` for `0 < |a| < 1/2`;
* **`p1crs_gl11_loc`**: the localization above;
* `P1crsFarV v κ'`: every `y` with `M_{κ'}(y) = v` has `y ≠ -e₂` and `‖χ(y)‖ ≥ 3/4`;
  `P1crsFar κ κ' = P1crsFarV (M_κ(e₀)) κ'`; witnesses `p1crs_farV_self`, `p1crs_far_self`;
* **`p1crs_map11_loc`**: under `P1crsFarV v κ'`, the map `M_{κ'} ∘ (glued map)` of type `11`
  takes the value `v` only at `-e₂` or at `‖χ‖ > 1/(4|c₁|)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-- `e^{-π R(a)} < 1/4` for `0 < |a| < 1/2` (`R(a) > 4`). -/
lemma p1crs_exp_lt_quarter {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    Real.exp (-Real.pi * glLength a) < 1 / 4 := by
  have hR := Neck.four_lt_glLength ha0 ha
  have h1 := Real.add_one_le_exp (Real.pi * glLength a)
  have h4 : 4 < Real.exp (Real.pi * glLength a) := by nlinarith [Real.pi_gt_three]
  rw [show -Real.pi * glLength a = -(Real.pi * glLength a) by ring, Real.exp_neg]
  rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

/-- A point `φ⁻¹(w)` with `‖w‖ < 3/2` is not a point `y₀ ≠ -e₂` with `‖χ(y₀)‖ ≥ 3/4`. -/
lemma p1crs_symm_ne {y₀ : S2} (hy₀ : y₀ ≠ -pt 2) (h34 : 3 / 4 ≤ ‖nodeU_chart y₀‖) {w : E2}
    (hw : ‖w‖ < 3 / 2) : (φp).symm w ≠ y₀ := fun h => by
  have e : φp ((φp).symm w) = w := p1ng_phi_symm w
  rw [h] at e
  have := p1ng_norm_phi hy₀
  rw [e] at this
  linarith

section Loc

variable {L : LocalAddition E2 S2} {η : Section E2 chain3.X} (hread : P1cgRead L 1 η)
  (hin : P1csgIn (ntExp ntCentre3 L η)) {β : ℝ → ℝ} (hβ : IsCutoff β)

include hread hin hβ

/-- **Localization on type `11`**: a value `y₀ ≠ -e₂` with `‖χ(y₀)‖ ≥ 3/4` is taken by the glued
map of type `11` only at `y = -e₂` or at `‖χ(y)‖ > 1/(4|c₁|)`.  On the second neck (`‖χ(y)‖` below
`e^{-π R(a₂)}`) the map is `φ⁻¹(G)` with `‖G‖ < 1`; elsewhere it is the map of type `10` at
`z = M_{c₁} y`: on the first neck `φ⁻¹(b φ(z) + G)` with `‖b φ(z) + G‖ < 3/2`, away from it
`u_A(z)`, with `‖φ(u_A z) - φ(z)‖ < 1` on `‖φ(z)‖ ≤ 2`; so `‖χ(z)‖ > 1/4`, and
`χ(z) = c₁ χ(y)`. -/
theorem p1crs_gl11_loc {a₁ a₂ : ℂ} (ha0₁ : a₁ ≠ 0) (ha₁ : ‖a₁‖ < 1 / 2) (ha0₂ : a₂ ≠ 0)
    (ha₂ : ‖a₂‖ < 1 / 2) {y₀ : S2} (hy₀ : y₀ ≠ -pt 2) (h34 : 3 / 4 ≤ ‖nodeU_chart y₀‖) {y : S2}
    (h : p1cgGl11 (ntExp ntCentre3 L η) β a₁ a₂ y = y₀) :
    y = -pt 2 ∨ 1 < 4 * ‖nodeSa_c a₁‖ * ‖nodeU_chart y‖ := by
  by_cases hy : y = -pt 2
  · exact Or.inl hy
  right
  have hφ₀ := p1ng_norm_phi hy₀
  by_cases hf : Real.exp (-Real.pi * glLength a₂) ≤ ‖nodeU_chart y‖
  · rw [p1cg11_eq_10 _ hβ (Or.inr hf)] at h
    have hz : p1cgSc a₁ y ≠ -pt 2 := p1cgSc_ne a₁ hy
    by_cases hf1 : Real.exp (-Real.pi * glLength a₁) ≤ ‖nodeU_chart (p1cgSc a₁ y)‖
    · rw [p1cg10_far _ hβ a₁ (Or.inr hf1)] at h
      have hz4 : 1 / 4 < ‖nodeU_chart (p1cgSc a₁ y)‖ := by
        by_contra hc
        push Not at hc
        have hφz : ‖φp (p1cgSc a₁ y)‖ ≤ 2 := by rw [p1ng_norm_phi hz]; linarith
        have hn := hin.near _ hz hφz
        rw [h] at hn
        have h2 := norm_sub_norm_le (φp y₀) (φp (p1cgSc a₁ y))
        rw [p1ng_norm_phi hz] at h2
        linarith
      rw [p1cgSc_chi_apply a₁ hy, norm_mul] at hz4
      linarith
    · push Not at hf1
      have hexp := p1crs_exp_lt_quarter ha0₁ ha₁
      have hφ : ‖φp (p1cgSc a₁ y)‖ < 1 := by rw [p1ng_norm_phi hz]; linarith
      rw [p1cg10_neck hread β a₁ hz hφ] at h
      refine absurd h (p1crs_symm_ne hy₀ h34 ?_)
      obtain ⟨hb0, hb1⟩ := p1np_b_mem hβ (glLength a₁) (nodeU_chart (p1cgSc a₁ y))
      have hG := p1csg_G1 hread hβ hin a₁ hz hφ
      have hφ' : ‖φp (p1cgSc a₁ y)‖ < 1 / 2 := by rw [p1ng_norm_phi hz]; linarith
      calc _ ≤ ‖nodeSec_b β (glLength a₁) (nodeU_chart (p1cgSc a₁ y)) • φp (p1cgSc a₁ y)‖ +
            ‖nodeSec_G β a₁ (p1cgZeta1 η) (p1cgSc a₁ y)‖ := norm_add_le _ _
        _ ≤ ‖φp (p1cgSc a₁ y)‖ + ‖nodeSec_G β a₁ (p1cgZeta1 η) (p1cgSc a₁ y)‖ := by
            gcongr
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb0]
            exact mul_le_of_le_one_left (norm_nonneg _) hb1
        _ < 3 / 2 := by linarith
  · push Not at hf
    have hexp := p1csg_exp_lt ha0₂ ha₂
    rw [p1cg11_neck2 hread hβ ha0₁ ha₁ a₂ hy (by linarith)] at h
    exact absurd h (p1crs_symm_ne hy₀ h34
      ((p1np_norm_G_lt hβ (p1csg_zeta2 hread hin) a₂ _).trans (by norm_num)))

end Loc

/-! ## The condition on the two Möbius maps -/

/-- **The value `v` is far from the node in the chart of `κ'`**: every `y` with `M_{κ'}(y) = v`
has `y ≠ -e₂` and `‖χ(y)‖ ≥ 3/4`. -/
def P1crsFarV (v : S2) (κ' : p1Conf3) : Prop :=
  ∀ y : S2, p1Mob κ' y = v → y ≠ -pt 2 ∧ 3 / 4 ≤ ‖nodeU_chart y‖

/-- **The value `M_κ(e₀)` is far from the node in the chart of `κ'`**: `P1crsFarV (M_κ(e₀)) κ'`. -/
def P1crsFar (κ κ' : p1Conf3) : Prop := P1crsFarV (p1Mob κ (pt 0)) κ'

/-- **Witness**: `P1crsFarV (M_κ(z₀)) κ` for `z₀ = e₀, e₁` (`y = z₀`, `‖χ(z₀)‖ = 1`). -/
theorem p1crs_farV_self (κ : p1Conf3) {z₀ : S2} (hz₀ : z₀ = pt 0 ∨ z₀ = pt 1) :
    P1crsFarV (p1Mob κ z₀) κ := fun y h => by
  obtain rfl := p1Mob_injective κ h
  refine ⟨p1csg_ne_neg hz₀, ?_⟩
  rw [p1csg_norm_chi hz₀]
  norm_num

/-- **Witness**: `P1crsFar κ κ`. -/
theorem p1crs_far_self (κ : p1Conf3) : P1crsFar κ κ := p1crs_farV_self κ (Or.inl rfl)

/-- **Localization on the map of type `11`** for `M_{κ'}`: under `P1crsFarV v κ'`, the value
`v` is taken only at `-e₂` or at `‖χ‖ > 1/(4|c₁|)`. -/
theorem p1crs_map11_loc {L : LocalAddition E2 S2} {η : Section E2 chain3.X}
    (hread : P1cgRead L 1 η) (hin : P1csgIn (ntExp ntCentre3 L η)) {β : ℝ → ℝ}
    (hβ : IsCutoff β) {v : S2} {κ' : p1Conf3} (hF : P1crsFarV v κ') {a₁ a₂ : ℂ}
    (ha0₁ : a₁ ≠ 0) (ha₁ : ‖a₁‖ < 1 / 2) (ha0₂ : a₂ ≠ 0) (ha₂ : ‖a₂‖ < 1 / 2) {y : S2}
    (h : p1CMap11 L κ' β a₁ a₂ η y = v) :
    y = -pt 2 ∨ 1 < 4 * ‖nodeSa_c a₁‖ * ‖nodeU_chart y‖ := by
  obtain ⟨h1, h2⟩ := hF _ h
  exact p1crs_gl11_loc hread hin hβ ha0₁ ha₁ ha0₂ ha₂ h1 h2 rfl

end GWMemoir
