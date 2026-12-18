import GWMemoir.P1CSmTo4

/-!
# The corner charts and the smooth chart: where the blended point reads the two necks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.55 (p. 56) and
Lemma 3.17 (p. 72), for the chart map `τ_C : C → Ψ_sm` of `GWMemoir.P1CSmTo1`.

The glued map of type `11` is `p1csKE β a₁ y A Z₁ Z₂` (`p1cst_gl_coe_eq`) with
`Z₁ = nodeSec_G β a₁ ζ₁ (M_{c₁} y)` and `Z₂ = nodeSec_G β a₂ ζ₂ y`.  The blended point reads
`ζ₁` only on the first sphere at height `≥ 1/2` and on the second sphere at height `> -1/2`, and
`ζ₂` only on the first sphere at positive height.  So `ζ₁`, `ζ₂` may be replaced by sections
which are cut off near the other nodal points, as the representatives on a sphere atlas need.

* `p1cs_nodeSec_far`: for `0 < |a| < 1/2`, height `y < 1/2` and height `M_c y > 1/2`, the value
  `nodeSec_G β a ζ (M_c y)` depends only on `ζ` at those heights;
* **`p1csKE_congr₁`**, **`p1csKE_congr₂`**: `p1csKE` is unchanged when `ζ₁` (resp. `ζ₂`) is
  replaced by a section agreeing with it there.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Loc

variable {β : ℝ → ℝ}

/-- **The first neck at the far side of the second**: for `0 < |a| < 1/2`, at `y` of height
`< 1/2` with `M_c y` of height `> 1/2`, `nodeSec_G β a ζ (M_c y)` reads `ζ` only on the first
sphere at height `≥ 1/2` and on the second sphere at height `> -1/2`. -/
lemma p1cs_nodeSec_far {a : ℂ} (ha : a ∈ t4kΛ) {ζ ζ' : twoSpheres.S → E2}
    (h1 : ∀ z : S2, 1 / 2 ≤ p1nsHt z → ζ (Sum.inl z) = ζ' (Sum.inl z))
    (h2 : ∀ z : S2, -1 / 2 < p1nsHt z → ζ (Sum.inr z) = ζ' (Sum.inr z))
    {y : S2} (hy : p1nsHt y < 1 / 2) (hs : 1 / 2 < p1nsHt (p1cgSc a y)) :
    nodeSec_G β a ζ (p1cgSc a y) = nodeSec_G β a ζ' (p1cgSc a y) := by
  have hy2 : y ≠ -pt 2 := by
    rintro rfl
    rw [p1cgSc_eq_S ha, p1cs_S_neg ha, p1nsHt_neg_two] at hs
    norm_num at hs
  obtain ⟨w, rfl⟩ : ∃ w, y = nodeU_chart.symm w := ⟨_, (nodeSa_chi_symm_chi hy2).symm⟩
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [p1ns_pt2_eq, p1nsHt_pt2] at hy
    norm_num at hy
  have hc := nodeSa_c_ne_zero a
  have hcw : nodeSa_c a * w ≠ 0 := mul_ne_zero hc hw0
  rw [p1cgSc_eq_S ha, p1tsS_chi ha] at hs ⊢
  rw [nodeSec_G_chi, nodeSec_G_chi, if_neg hcw, if_neg hcw]
  have hr : nodeSa_c a / (nodeSa_c a * w) = w⁻¹ := by field_simp
  rw [hr, h1 _ hs.le, h2 _ ?_]
  rw [p1nsHt_symm] at hy
  rw [p1nsHt_symm, norm_inv, inv_pow]
  have ht : 0 < ‖w‖ ^ 2 := by positivity
  have h3 : (3 : ℝ)⁻¹ < ‖w‖ ^ 2 := by
    rw [div_lt_iff₀ (by positivity)] at hy
    linarith
  have h4 : (‖w‖ ^ 2)⁻¹ < 3 := inv_lt_of_inv_lt₀ (by norm_num) h3
  have h5 : 0 < (‖w‖ ^ 2)⁻¹ := inv_pos.2 ht
  rw [lt_div_iff₀ (by positivity)]
  linarith

/-- **`p1csKE` reads `ζ₁` only near the first neck**: for `0 < |a| < 1/2`, replacing `ζ₁` by a
section which agrees with it on the first sphere at height `≥ 1/2` and on the second sphere at
height `> -1/2` does not change `p1csKE β a y A (nodeSec_G β a ζ₁ (M_c y)) Z₂`. -/
theorem p1csKE_congr₁ {a : ℂ} (ha : a ∈ t4kΛ) {ζ ζ' : twoSpheres.S → E2}
    (h1 : ∀ z : S2, 1 / 2 ≤ p1nsHt z → ζ (Sum.inl z) = ζ' (Sum.inl z))
    (h2 : ∀ z : S2, -1 / 2 < p1nsHt z → ζ (Sum.inr z) = ζ' (Sum.inr z))
    (y : S2) (A : E3) (Z₂ : E2) :
    p1csKE β a y A (nodeSec_G β a ζ (p1cgSc a y)) Z₂ =
      p1csKE β a y A (nodeSec_G β a ζ' (p1cgSc a y)) Z₂ := by
  by_cases hy : 1 / 2 ≤ p1nsHt y
  · simp only [p1csKE, p1csTh2, p1nsCut_eq_one (by norm_num : (0 : ℝ) < 1 / 2) hy, sub_self,
      zero_smul, zero_add]
  by_cases hs : p1nsHt (p1cgSc a y) ≤ 1 / 2
  · simp only [p1csKE, p1nsKE, p1nsTht,
      p1nsCut_eq_zero (by norm_num : (1 / 2 : ℝ) < 4 / 5) hs, zero_smul, add_zero]
  push Not at hy hs
  rw [p1cs_nodeSec_far ha h1 h2 hy hs]

/-- **`p1csKE` reads `ζ₂` only at positive height on the first sphere**: replacing `ζ₂` by a
section which agrees with it on the first sphere at positive height and on the whole second
sphere does not change `p1csKE β a y A Z₁ (nodeSec_G β a₂ ζ₂ y)`. -/
theorem p1csKE_congr₂ {a₂ : ℂ} {ζ ζ' : twoSpheres.S → E2}
    (h1 : ∀ z : S2, 0 < p1nsHt z → ζ (Sum.inl z) = ζ' (Sum.inl z))
    (h2 : ∀ z : S2, ζ (Sum.inr z) = ζ' (Sum.inr z)) (a : ℂ) (y : S2) (A : E3) (Z₁ : E2) :
    p1csKE β a y A Z₁ (nodeSec_G β a₂ ζ y) = p1csKE β a y A Z₁ (nodeSec_G β a₂ ζ' y) := by
  by_cases hy : p1nsHt y ≤ 0
  · simp only [p1csKE, p1csTh2, p1nsCut_eq_zero (by norm_num : (0 : ℝ) < 1 / 2) hy, zero_smul,
      add_zero]
  push Not at hy
  have hy2 : y ≠ -pt 2 := (p1cs_ht_pos hy).1
  have e : nodeSec_G β a₂ ζ y = nodeSec_G β a₂ ζ' y := by
    unfold nodeSec_G
    rw [if_neg hy2, if_neg hy2]
    split_ifs
    · exact h2 _
    · rw [h1 y hy, h2]
  rw [e]

/-- The hypotheses of `p1csKE_congr₁`, `p1csKE_congr₂` hold for `ζ' = ζ`. -/
theorem p1csKE_congr_witness (ζ : twoSpheres.S → E2) :
    (∀ z : S2, 1 / 2 ≤ p1nsHt z → ζ (Sum.inl z) = ζ (Sum.inl z)) ∧
      (∀ z : S2, -1 / 2 < p1nsHt z → ζ (Sum.inr z) = ζ (Sum.inr z)) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

end Loc

end GWMemoir
