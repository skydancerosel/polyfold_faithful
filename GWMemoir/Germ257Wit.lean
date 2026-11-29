import GWMemoir.Germ257Thm
import GWMemoir.Wide257Wit

/-!
# A family whose translation lengths vary by more than `1`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57 (p. 58).

A witness for `GWMemoir.Neck.Trans257.memoir_theorem_2_57_germ` to which
`memoir_theorem_2_57_wide_lipNormalForm` does not apply:

  `b(a, v) = A_{3/2}(a)` (so `R(b) = R(a) + 3`),  `φ⁺_{(a,v)}(z) = z + c⁺(v)`,
  `φ⁻_{(a,v)}(z') = z' - c⁻(v)`,  `c^±(v) = 3/2 ± (3/2) sin v`,

with `V = ℝ`, `ε = 1/2`, `H = 4`.  In the normal form `d⁺ = c⁺(v)`, `d⁻ = -c⁻(v)`, `r^± = 0`, for
every window `Δ > 1`, so `Re d⁺ + Re d⁻ = 3 sin v` takes all values in `[-3, 3]`.  No `τ` gives
`|Re d⁺ + Re d⁻ + 2τ| ≤ 1/2` on the whole domain, for any normal form of the family
(`germ257_sinData_not_wide`), and Theorem 2.57 holds near `{0} × ℝ` (`germ257_sinData_theorem`).

## Main results

* `germ257_sinData`: the family; `germ257_sin_ext`: its normal form for every `Δ > 1`.
* **`germ257_sinData_theorem`**: `Φ` is sc-smooth on `O ⊕ E` for an open `O ⊇ {0} × ℝ`.
* **`germ257_sinData_not_wide`**: `wide257_MidHyp` does not hold for any `τ` and any normal form.
* `germ257_sinData_h_theorem`: the same for its restriction to `Z_a(-h)`, `h > 0`.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck.Trans257

/-! ## 1. The family -/

section Data

/-- `c⁺(v) = 3/2 + (3/2) sin v`. -/
def germ257_cp (v : ℝ) : ℝ := 3 / 2 + 3 / 2 * Real.sin v

/-- `c⁻(v) = 3/2 - (3/2) sin v`. -/
def germ257_cm (v : ℝ) : ℝ := 3 / 2 - 3 / 2 * Real.sin v

lemma germ257_cp_bounds (v : ℝ) : 0 ≤ germ257_cp v ∧ germ257_cp v ≤ 3 := by
  have := Real.neg_one_le_sin v; have := Real.sin_le_one v
  unfold germ257_cp; constructor <;> linarith

lemma germ257_cm_bounds (v : ℝ) : 0 ≤ germ257_cm v ∧ germ257_cm v ≤ 3 := by
  have := Real.neg_one_le_sin v; have := Real.sin_le_one v
  unfold germ257_cm; constructor <;> linarith

lemma germ257_cp_add_cm (v : ℝ) : (germ257_cp v : ℂ) + germ257_cm v = 3 := by
  unfold germ257_cp germ257_cm; push_cast; ring

lemma germ257_contDiff_cp : ContDiff ℝ ∞ germ257_cp :=
  contDiff_const.add (contDiff_const.mul Real.contDiff_sin)

lemma germ257_contDiff_cm : ContDiff ℝ ∞ germ257_cm :=
  contDiff_const.sub (contDiff_const.mul Real.contDiff_sin)

/-- **The family**: `b(a, v) = A_{3/2}(a)`, `φ⁺(z) = z + c⁺(v)`, `φ⁻(z') = z' - c⁻(v)`. -/
def germ257_sinData : tr257_Data ℝ where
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
  Fp p z := z + (germ257_cp p.2 : ℂ)
  Fm p z := z - (germ257_cm p.2 : ℂ)
  Fp_smooth := (contDiff_snd.add (Complex.ofRealCLM.contDiff.comp
    (germ257_contDiff_cp.comp (contDiff_snd.comp contDiff_fst)))).contDiffOn
  Fm_smooth := (contDiff_snd.sub (Complex.ofRealCLM.contDiff.comp
    (germ257_contDiff_cm.comp (contDiff_snd.comp contDiff_fst)))).contDiffOn
  Fp_holo _ _ := (differentiable_id.add_const _).differentiableOn
  Fm_holo _ _ := (differentiable_id.sub_const _).differentiableOn
  Fp_per _ _ := by ring
  Fm_per _ _ := by ring
  Fp_inj _ _ z _ w _ := by
    rintro ⟨k, hk⟩
    exact ⟨k, by linear_combination hk⟩
  Fm_inj _ _ z _ w _ := by
    rintro ⟨k, hk⟩
    exact ⟨k, by linear_combination hk⟩
  Fp_maps p _ z hz := by
    have hc := germ257_cp_bounds p.2
    refine ⟨by simp; linarith [hz.1], ?_⟩
    rcases hz.2 with h | h
    · left; rw [h, wide257_A_zero]
    · by_cases ha : p.1 = 0
      · left; rw [ha, wide257_A_zero]
      · right
        rw [wide257_len_A ha]
        simp; linarith
  Fm_maps p _ z hz := by
    have hc := germ257_cm_bounds p.2
    refine ⟨by simp; linarith [hz.1], ?_⟩
    rcases hz.2 with h | h
    · left; rw [h, wide257_A_zero]
    · by_cases ha : p.1 = 0
      · left; rw [ha, wide257_A_zero]
      · right
        rw [wide257_len_A ha]
        simp; linarith
  compat p _ ha z _ := ⟨0, by
    rw [wide257_len_A ha, h257_twist_A (by norm_num)]
    push_cast
    linear_combination -(germ257_cp_add_cm p.2)⟩
  H := 4
  H_pos := by norm_num
  covP p _ w hw1 hw2 := by
    have hc := germ257_cp_bounds p.2
    refine ⟨w - (germ257_cp p.2 : ℂ), ⟨by simp; linarith, ?_⟩, 0, by push_cast; ring⟩
    rcases hw2 with h | h
    · exact Or.inl h
    · by_cases ha : p.1 = 0
      · exact Or.inl ha
      · right
        rw [wide257_len_A ha] at h
        simp; linarith
  covM p _ ha w hw := by
    have hc := germ257_cm_bounds p.2
    exact ⟨w + (germ257_cm p.2 : ℂ), ⟨by simp; linarith, Or.inl ha⟩, 0, by push_cast; ring⟩

end Data

/-! ## 2. The normal form -/

section NF

/-- **The normal form for every window**, for any data whose embeddings are the translations by
`c⁺(v)` and `-c⁻(v)`. -/
theorem germ257_sin_ext (D : tr257_Data ℝ) (hFp : ∀ p z, D.Fp p z = z + (germ257_cp p.2 : ℂ))
    (hFm : ∀ p z, D.Fm p z = z - (germ257_cm p.2 : ℂ)) {Δ : ℝ} (hΔ : 1 < Δ) :
    lift257_Ext D Δ (fun p => (germ257_cp p.2 : ℂ)) (fun p => -(germ257_cm p.2 : ℂ))
      (fun _ _ => 0) (fun _ _ => 0) where
  nf :=
    { one_lt_Δ := hΔ
      dp_smooth := (Complex.ofRealCLM.contDiff.comp
        (germ257_contDiff_cp.comp contDiff_snd)).contDiffOn
      dm_smooth := (Complex.ofRealCLM.contDiff.comp
        (germ257_contDiff_cm.comp contDiff_snd)).neg.contDiffOn
      rp_smooth := contDiff_const
      rm_smooth := contDiff_const
      rp_per := fun _ _ => rfl
      rm_per := fun _ _ => rfl
      rp_decay := em257_decay_zero _ _ _
      rm_decay := em257_decay_zero _ _ _
      extP_maps := fun p _ z hz => by
        have hc := germ257_cp_bounds p.2
        simp only [em257_halfP, mem_ofPred_eq] at hz ⊢
        simp; linarith
      extM_maps := fun p _ z hz => by
        have hc := germ257_cm_bounds p.2
        simp only [em257_halfM, mem_ofPred_eq] at hz ⊢
        simp; linarith
      extP_inj := fun _ _ z _ w _ => by
        rintro ⟨k, hk⟩; exact ⟨k, by linear_combination hk⟩
      extM_inj := fun _ _ z _ w _ => by
        rintro ⟨k, hk⟩; exact ⟨k, by linear_combination hk⟩
      Fp_eq := fun p _ z _ => by rw [hFp]; ring
      Fm_eq := fun p _ z _ => by rw [hFm]; ring }
  dp_smooth := Complex.ofRealCLM.contDiff.comp (germ257_contDiff_cp.comp contDiff_snd)
  dm_smooth := (Complex.ofRealCLM.contDiff.comp (germ257_contDiff_cm.comp contDiff_snd)).neg
  rp_van := ⟨0, fun _ _ _ => rfl⟩
  rm_van := ⟨0, fun _ _ _ => rfl⟩
  rp_lip _ _ x y := by
    simp only [lift257_vecR, pull257_vec, Complex.zero_re, Complex.zero_im, sub_self, norm_zero]
    exact mul_nonneg lift257_q_nonneg (norm_nonneg _)
  rm_lip _ _ x y := by
    simp only [lift257_vecR, pull257_vec, Complex.zero_re, Complex.zero_im, sub_self, norm_zero]
    exact mul_nonneg lift257_q_nonneg (norm_nonneg _)

lemma germ257_sinData_nfGerm : germ257_NFGerm germ257_sinData :=
  germ257_nfGerm_of_global _ fun _ hΔ =>
    ⟨_, _, _, _, germ257_sin_ext germ257_sinData (fun _ _ => rfl) (fun _ _ => rfl) hΔ⟩

end NF

/-! ## 3. The theorem, and the condition of the wide version -/

section Thm

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')

local notation "Ep" => scPair δ h0 hmono

/-- **Theorem 2.57 for the family near `{0} × ℝ`**, for all `δ`, `β`, `β'` with `δ₀ > 0`. -/
theorem germ257_sinData_theorem (hδ : 0 < δ 0) :
    ∃ O : Set (ℂ × ℝ), IsOpen O ∧ O ⊆ germ257_sinData.dom ∧ (∀ v : ℝ, ((0 : ℂ), v) ∈ O) ∧
      IsScSmooth (famDom Ep O) (tr257_Φ δ h0 hmono hβ hβ' germ257_sinData) := by
  obtain ⟨O, hO, hOD, h0O, hS⟩ :=
    memoir_theorem_2_57_germ δ h0 hmono hβ hβ' hδ germ257_sinData_nfGerm
  exact ⟨O, hO, hOD, fun v => h0O v (mem_univ v), hS⟩

/-- **The condition of the wide version does not hold**: for any normal form of the family and
any `τ`, `|Re d⁺ + Re d⁻ + 2τ| ≤ 1/2` does not hold at `(0, π/2)` or at `(0, -π/2)`, where
`Re d⁺ + Re d⁻ = 3`, respectively `-3`. -/
theorem germ257_sinData_not_wide {Δ τ : ℝ} {dp dm : ℂ × ℝ → ℂ} {rp rm : ℂ × ℝ → ℂ → ℂ}
    (hN : em257_NormalForm germ257_sinData Δ dp dm rp rm) :
    ¬ wide257_MidHyp germ257_sinData τ dp dm rp rm := by
  intro hM
  have hN₀ := (germ257_sin_ext germ257_sinData (fun _ _ => rfl) (fun _ _ => rfl)
    (Δ := 2) (by norm_num)).nf
  have hmem : ∀ v : ℝ, ((0 : ℂ), v) ∈ germ257_sinData.dom := fun v =>
    ⟨by change ‖(0 : ℂ)‖ < 1 / 2; norm_num, mem_univ v⟩
  have hsum : ∀ v : ℝ, (dp (0, v)).re + (dm (0, v)).re = 3 * Real.sin v := fun v => by
    obtain ⟨h1, h2⟩ := germ257_d_unique hN₀ hN rfl rfl (hmem v) (hmem v)
    rw [← h1, ← h2]
    simp only [Complex.neg_re, Complex.ofReal_re, germ257_cp, germ257_cm]; ring
  have a1 := abs_le.1 (hM.d_re _ (hmem (Real.pi / 2)))
  have a2 := abs_le.1 (hM.d_re _ (hmem (-(Real.pi / 2))))
  rw [hsum, Real.sin_pi_div_two] at a1
  rw [hsum, Real.sin_neg, Real.sin_pi_div_two] at a2
  linarith [a1.1, a1.2, a2.1, a2.2]

/-- In particular `lift257_MidHyp` does not hold for any normal form of the family. -/
theorem germ257_sinData_not_midHyp {Δ : ℝ} {dp dm : ℂ × ℝ → ℂ} {rp rm : ℂ × ℝ → ℂ → ℂ}
    (hN : em257_NormalForm germ257_sinData Δ dp dm rp rm) :
    ¬ lift257_MidHyp germ257_sinData dp dm rp rm := fun hM =>
  germ257_sinData_not_wide hN (wide257_midHyp_zero_iff.2 hM)

end Thm

/-! ## 4. The case `h > 0` -/

section H

variable {h : ℝ} (hh : 0 < h)
variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')

local notation "Ep" => scPair δ h0 hmono

/-- **Theorem 2.57 for `h > 0`** for the restriction of the family to `Z_a(-h)`, near
`{0} × ℝ`. -/
theorem germ257_sinData_h_theorem (hδ : 0 < δ 0) :
    ∃ O : Set (ℂ × ℝ), IsOpen O ∧
      O ⊆ (h257_unshift germ257_sinData hh (h257_ρ_pos hh.le) le_rfl (h257_εs_le_half hh)).dom ∧
      (∀ v : ℝ, ((0 : ℂ), v) ∈ O) ∧
      IsScSmooth (famDom Ep O) (h257_Φ δ h0 hmono hβ hβ'
        (h257_unshift germ257_sinData hh (h257_ρ_pos hh.le) le_rfl (h257_εs_le_half hh))) := by
  set D := h257_unshift germ257_sinData hh (h257_ρ_pos hh.le) le_rfl (h257_εs_le_half hh)
  have hFp : ∀ p z, (h257_shift D).Fp p z = z + (germ257_cp p.2 : ℂ) := fun p z => by
    simp only [D, h257_shift, h257_unshift, germ257_sinData]; ring
  have hFm : ∀ p z, (h257_shift D).Fm p z = z - (germ257_cm p.2 : ℂ) := fun p z => by
    simp only [D, h257_shift, h257_unshift, germ257_sinData]; ring
  obtain ⟨O, hO, hOD, h0O, hS⟩ := memoir_theorem_2_57_h_germ δ h0 hmono hβ hβ' hδ
    (germ257_nfGerm_of_global _ fun _ hΔ => ⟨_, _, _, _, germ257_sin_ext _ hFp hFm hΔ⟩)
  exact ⟨O, hO, hOD, fun v => h0O v (mem_univ v), hS⟩

end H

end GWMemoir.Neck.Trans257
