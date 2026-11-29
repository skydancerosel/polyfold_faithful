import GWMemoir.Wide257Norm

/-!
# A family whose translation lengths are not balanced

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57 (p. 58).

A witness for `GWMemoir.Neck.Trans257.memoir_theorem_2_57_wide_lipNormalForm` that the condition
`pull257_Middle` of `memoir_theorem_2_57_of_lifts` does not cover:

  `b(a) = A_{3/2}(a)` (so `R(b) = R(a) + 3`, `ϑ(b) = ϑ(a)`),  `φ⁺(z) = z + 3`,  `φ⁻(z') = z'`,

with `V = ℝ`, `ε = 1/2`, `H = 4`.  In the normal form `d⁺ = 3`, `d⁻ = 0`, `r^± = 0`, so
`Re d⁺ + Re d⁻ = 3`: the middle circle `s = R(a)/2` of the `a`-neck goes to `s = R(b)/2 + 3/2`, and
`pull257_Middle` does not hold (`wide257_asymData_not_middle`), nor `lift257_MidHyp` for any normal
form of the family (`wide257_asymData_not_midHyp`).  With `τ = -3/2` and `Δ = 3` the hypotheses of
`memoir_theorem_2_57_wide_lipNormalForm` hold.

## Main results

* `wide257_asymData`: the family.
* **`wide257_asymData_theorem`**: Theorem 2.57 holds for it, for all `δ`, `β`, `β'` with `δ₀ > 0`.
* **`wide257_asymData_not_middle`**, `wide257_asymData_not_midHyp`: the earlier conditions do not
  hold for it.
* `wide257_asymData_h_theorem`: Theorem 2.57 for `h > 0` for its restriction to `Z_a(-h)`
  (`h257_unshift`).
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck.Trans257

/-! ## 1. The family -/

section Data

lemma wide257_norm_A_le (a : ℂ) : ‖h257_A (3 / 2) a‖ ≤ ‖a‖ := by
  have hf := h257_factorA (h := 3 / 2) (by norm_num) a
  have hE := em257_E_nonneg a
  have hl : 0 ≤ Real.log (1 + 2 * (3 / 2) * em257_E a) := Real.log_nonneg (by linarith)
  have h1 : 1 ≤ 1 + (‖a‖ * em257_E a) * h257_ℓ (2 * (3 / 2)) (em257_E a) := by
    rw [hf]; nlinarith [norm_nonneg a]
  rw [h257_A, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (by linarith))]
  calc _ ≤ 1 * ‖a‖ := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ h1) (norm_nonneg a)
    _ = ‖a‖ := one_mul _

lemma wide257_A_zero : h257_A (3 / 2) 0 = 0 := by simp [h257_A]

lemma wide257_len_A {a : ℂ} (ha : a ≠ 0) : glLength (h257_A (3 / 2) a) = glLength a + 3 := by
  rw [h257_len_A (by norm_num) ha]; ring

/-- **The family**: `b(a) = A_{3/2}(a)`, `φ⁺(z) = z + 3`, `φ⁻(z') = z'`, `V = ℝ`, `ε = 1/2`. -/
def wide257_asymData : tr257_Data ℝ where
  ε := 1 / 2
  ε_pos := by norm_num
  ε_le := le_rfl
  V := univ
  isOpen_V := isOpen_univ
  b p := h257_A (3 / 2) p.1
  b_smooth := ((h257_contDiff_A (by norm_num)).comp contDiff_fst).contDiffOn
  b_zero _ _ := wide257_A_zero
  b_lt p hp := lt_of_le_of_lt (wide257_norm_A_le p.1) hp.1
  b_ne _ _ h := h257_A_ne (by norm_num) h
  Fp _ z := z + 3
  Fm _ z := z
  Fp_smooth := (contDiff_snd.add contDiff_const).contDiffOn
  Fm_smooth := contDiff_snd.contDiffOn
  Fp_holo _ _ := (differentiable_id.add_const _).differentiableOn
  Fm_holo _ _ := differentiableOn_id
  Fp_per _ _ := by ring
  Fm_per _ _ := rfl
  Fp_inj _ _ z _ w _ := by
    rintro ⟨k, hk⟩
    exact ⟨k, by linear_combination hk⟩
  Fm_inj _ _ z _ w _ := id
  Fp_maps p _ z hz := by
    refine ⟨by simp; linarith [hz.1], ?_⟩
    rcases hz.2 with h | h
    · left; rw [h, wide257_A_zero]
    · by_cases ha : p.1 = 0
      · left; rw [ha, wide257_A_zero]
      · right
        rw [wide257_len_A ha]
        simp; linarith
  Fm_maps p _ z hz := by
    refine ⟨hz.1, ?_⟩
    rcases hz.2 with h | h
    · left; rw [h, wide257_A_zero]
    · by_cases ha : p.1 = 0
      · left; rw [ha, wide257_A_zero]
      · right
        rw [wide257_len_A ha]
        linarith
  compat p _ ha z _ := ⟨0, by
    rw [wide257_len_A ha, h257_twist_A (by norm_num)]
    push_cast; ring⟩
  H := 4
  H_pos := by norm_num
  covP p _ w hw1 hw2 := by
    refine ⟨w - 3, ⟨by simp; linarith, ?_⟩, 0, by push_cast; ring⟩
    rcases hw2 with h | h
    · exact Or.inl h
    · by_cases ha : p.1 = 0
      · exact Or.inl ha
      · right
        rw [wide257_len_A ha] at h
        simp; linarith
  covM p _ ha w hw := ⟨w, ⟨by linarith, Or.inl ha⟩, 0, by simp⟩

end Data

/-! ## 2. The normal form and the theorem -/

section Thm

/-- The normal form of the family: `d⁺ = 3`, `d⁻ = 0`, `r^± = 0`, `Δ = 3`. -/
theorem wide257_asymData_nf :
    em257_NormalForm wide257_asymData 3 (fun _ => 3) (fun _ => 0) (fun _ _ => 0)
      (fun _ _ => 0) where
  one_lt_Δ := by norm_num
  dp_smooth := contDiffOn_const
  dm_smooth := contDiffOn_const
  rp_smooth := contDiff_const
  rm_smooth := contDiff_const
  rp_per _ _ := rfl
  rm_per _ _ := rfl
  rp_decay := em257_decay_zero _ _ _
  rm_decay := em257_decay_zero _ _ _
  extP_maps p hp z hz := by
    simp only [em257_halfP, mem_ofPred_eq] at hz ⊢
    simp; linarith
  extM_maps p hp z hz := by
    simp only [em257_halfM, mem_ofPred_eq] at hz ⊢
    simpa using hz
  extP_inj _ _ z _ w _ := by
    rintro ⟨k, hk⟩; exact ⟨k, by linear_combination hk⟩
  extM_inj _ _ z _ w _ := by
    rintro ⟨k, hk⟩; exact ⟨k, by linear_combination hk⟩
  Fp_eq _ _ z _ := by change z + 3 = _; ring
  Fm_eq _ _ z _ := by change z = _; ring

/-- The hypotheses `lift257_Ext` for the family. -/
theorem wide257_asymData_ext :
    lift257_Ext wide257_asymData 3 (fun _ => 3) (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) where
  nf := wide257_asymData_nf
  dp_smooth := contDiff_const
  dm_smooth := contDiff_const
  rp_van := ⟨0, fun _ _ _ => rfl⟩
  rm_van := ⟨0, fun _ _ _ => rfl⟩
  rp_lip _ _ x y := by
    simp only [lift257_vecR, pull257_vec, Complex.zero_re, Complex.zero_im, sub_self, norm_zero]
    exact mul_nonneg lift257_q_nonneg (norm_nonneg _)
  rm_lip _ _ x y := by
    simp only [lift257_vecR, pull257_vec, Complex.zero_re, Complex.zero_im, sub_self, norm_zero]
    exact mul_nonneg lift257_q_nonneg (norm_nonneg _)

/-- The condition `wide257_MidHyp` with `τ = -3/2`. -/
theorem wide257_asymData_midHyp :
    wide257_MidHyp wide257_asymData (-3 / 2) (fun _ => 3) (fun _ => 0) (fun _ _ => 0)
      (fun _ _ => 0) where
  rp_re _ _ _ _ := by norm_num
  rm_re _ _ _ _ := by norm_num
  d_re _ _ := by norm_num

/-- **Theorem 2.57 for the family**, for all `δ`, `β`, `β'` with `δ₀ > 0`. -/
theorem wide257_asymData_theorem (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
    {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β') (hδ : 0 < δ 0) :
    MemoirTheorem257 δ h0 hmono hβ hβ' wide257_asymData :=
  memoir_theorem_2_57_wide_lipNormalForm δ h0 hmono hβ hβ' hδ wide257_asymData_ext
    (by norm_num [abs_of_neg]) wide257_asymData_midHyp

end Thm

/-! ## 3. The earlier conditions -/

section Not

/-- **`pull257_Middle` does not hold for the family**: at `a = 1/4`, the circle `s = R(a)/2` goes
to `s = R(a)/2 + 3 = R(b)/2 + 3/2`. -/
theorem wide257_asymData_not_middle : ¬ pull257_Middle wide257_asymData := by
  intro h
  have ha : (1 / 4 : ℂ) ≠ 0 := by norm_num
  have ha2 : ‖(1 / 4 : ℂ)‖ < 1 / 2 := by norm_num
  have hp : ((1 / 4 : ℂ), (0 : ℝ)) ∈ wide257_asymData.dom :=
    ⟨by change ‖(1 / 4 : ℂ)‖ < 1 / 2; norm_num, mem_univ _⟩
  have hR := four_lt_glLength ha ha2
  set R := glLength (1 / 4 : ℂ)
  have hz : ((R / 2 : ℝ) : ℂ) ∈ tr257_stripP (1 / 4 : ℂ) :=
    ⟨by simp; linarith, Or.inr (by simp; linarith)⟩
  have := (h _ hp ha _ hz).1 (by rw [Complex.ofReal_re]; linarith)
  change ((R / 2 : ℝ) + 3 : ℂ).re < glLength (h257_A (3 / 2) (1 / 4 : ℂ)) / 2 + 1 at this
  rw [wide257_len_A ha] at this
  simp at this
  linarith

/-- **`lift257_MidHyp` does not hold for any normal form of the family.** -/
theorem wide257_asymData_not_midHyp {Δ : ℝ} {dp dm : ℂ × ℝ → ℂ} {rp rm : ℂ × ℝ → ℂ → ℂ}
    (hN : em257_NormalForm wide257_asymData Δ dp dm rp rm) :
    ¬ lift257_MidHyp wide257_asymData dp dm rp rm := fun hM =>
  wide257_asymData_not_middle (lift257_middle hN hM)

end Not

/-! ## 4. The case `h > 0` -/

section H

variable {h : ℝ} (hh : 0 < h)

/-- **Theorem 2.57 for `h > 0`** for the restriction of the family to `Z_a(-h)`. -/
theorem wide257_asymData_h_theorem (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
    {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β') (hδ : 0 < δ 0) :
    MemoirTheorem257H δ h0 hmono hβ hβ'
      (h257_unshift wide257_asymData hh (h257_ρ_pos hh.le) le_rfl (h257_εs_le_half hh)) :=
  memoir_theorem_2_57_h_unshift _ hh _ le_rfl _ δ h0 hmono hβ hβ'
    (wide257_asymData_theorem δ h0 hmono hβ hβ' hδ)

end H

end GWMemoir.Neck.Trans257
