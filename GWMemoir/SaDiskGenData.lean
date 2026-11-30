import GWMemoir.Wide257Wit

/-!
# Theorem 2.57 for the change to disks with unequal scalings at the two nodal points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57 (p. 58),
as used in the proof of Lemma 3.17 (pp. 72–74).

Shrinking the disks at the node by `h_x ≥ 0` at `x` and by `h_y ≥ 0` at `y` (the new disks are
`σ_x([h_x, ∞) × S¹)` and `σ_y((-∞, -h_y] × S¹)`) gives the neck coordinates `s'' = s - h_x`,
`s''' = s' + h_y`.  The glued cylinder of the new disks over `a''` sits in that of the old disks
over `a = A_h(a'')`, `h = (h_x + h_y)/2`, by the translation `s ↦ s + h_x` (`R(a) = R(a'') + h_x
+ h_y`, the same twist).  These are the data of Theorem 2.57 with `b(a'') = A_h(a'')`,
`φ⁺(z) = z + h_x`, `φ⁻(z') = z' - h_y` (`sdg257_data`).  For `h_x ≠ h_y` the translation lengths
at the two ends differ, and the middle circle of the new neck goes to `s = R(a)/2 + (h_x - h_y)/2`
of the old one.

* `sdg257_data hx hy`: the data.
* **`sdg257_theorem`**: Theorem 2.57 for these data, for any two cut-offs and `0 < δ₀`
  (`memoir_theorem_2_57_wide_lipNormalForm` with `τ = (h_y - h_x)/2`).
* **`sdg257_solves`**: `Φ(a'', ξ)` solves the equations of Theorem 2.57,
  `⊕_{a''}(η) = ⊕_{A_h(a'')}(ξ) ∘ φ`, `⊖_{a''}(η) = 0`, at every point of the domain.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck.Trans257

/-! ## 1. The data -/

section Data

variable {hx hy : ℝ} (hx0 : 0 ≤ hx) (hy0 : 0 ≤ hy)

include hx0 hy0 in
lemma sdg257_h_nonneg : 0 ≤ (hx + hy) / 2 := by linarith

include hx0 hy0 in
lemma sdg257_norm_A_le (a : ℂ) : ‖h257_A ((hx + hy) / 2) a‖ ≤ ‖a‖ := by
  have hh := sdg257_h_nonneg hx0 hy0
  have hf := h257_factorA hh a
  have hE := em257_E_nonneg a
  have hl : 0 ≤ Real.log (1 + 2 * ((hx + hy) / 2) * em257_E a) :=
    Real.log_nonneg (by nlinarith)
  have h1 : 1 ≤ 1 + (‖a‖ * em257_E a) * h257_ℓ (2 * ((hx + hy) / 2)) (em257_E a) := by
    rw [hf]; nlinarith [norm_nonneg a]
  rw [h257_A, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (by linarith))]
  calc _ ≤ 1 * ‖a‖ := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ h1) (norm_nonneg a)
    _ = ‖a‖ := one_mul _

include hx0 hy0 in
lemma sdg257_len_A {a : ℂ} (ha : a ≠ 0) :
    glLength (h257_A ((hx + hy) / 2) a) = glLength a + hx + hy := by
  rw [h257_len_A (sdg257_h_nonneg hx0 hy0) ha]; ring

/-- **The data of Theorem 2.57 for the unequal shrinking**: `b(a'') = A_h(a'')`,
`h = (h_x + h_y)/2`, `φ⁺(z) = z + h_x`, `φ⁻(z') = z' - h_y`, `V = ℝ`, `ε = 1/2`,
`H = h_x + h_y + 1`. -/
def sdg257_data : tr257_Data ℝ where
  ε := 1 / 2
  ε_pos := by norm_num
  ε_le := le_rfl
  V := univ
  isOpen_V := isOpen_univ
  b p := h257_A ((hx + hy) / 2) p.1
  b_smooth := ((h257_contDiff_A (sdg257_h_nonneg hx0 hy0)).comp contDiff_fst).contDiffOn
  b_zero _ _ := by simp [h257_A]
  b_lt p hp := lt_of_le_of_lt (sdg257_norm_A_le hx0 hy0 p.1) hp.1
  b_ne _ _ h := h257_A_ne (sdg257_h_nonneg hx0 hy0) h
  Fp _ z := z + hx
  Fm _ z := z - hy
  Fp_smooth := (contDiff_snd.add contDiff_const).contDiffOn
  Fm_smooth := (contDiff_snd.sub contDiff_const).contDiffOn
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
    refine ⟨by simp; linarith [hz.1], ?_⟩
    by_cases ha : p.1 = 0
    · left; rw [ha]; simp [h257_A]
    · right
      have hz2 := hz.2.resolve_left ha
      rw [sdg257_len_A hx0 hy0 ha]
      simp; linarith
  Fm_maps p _ z hz := by
    refine ⟨by simp; linarith [hz.1], ?_⟩
    by_cases ha : p.1 = 0
    · left; rw [ha]; simp [h257_A]
    · right
      have hz2 := hz.2.resolve_left ha
      rw [sdg257_len_A hx0 hy0 ha]
      simp; linarith
  compat p _ ha z _ := ⟨0, by
    rw [sdg257_len_A hx0 hy0 ha, h257_twist_A (sdg257_h_nonneg hx0 hy0)]
    push_cast; ring⟩
  H := hx + hy + 1
  H_pos := by linarith
  covP p _ w hw1 hw2 := by
    refine ⟨w - hx, ⟨by simp; linarith, ?_⟩, 0, by push_cast; ring⟩
    rcases hw2 with h | h
    · exact Or.inl h
    · by_cases ha : p.1 = 0
      · exact Or.inl ha
      · right
        rw [sdg257_len_A hx0 hy0 ha] at h
        simp; linarith
  covM p _ ha w hw := ⟨w + hy, ⟨by simp; linarith, Or.inl ha⟩, 0, by push_cast; ring⟩

end Data

/-! ## 2. Theorem 2.57 for the data -/

section Thm

variable {hx hy : ℝ} (hx0 : 0 ≤ hx) (hy0 : 0 ≤ hy)

/-- The normal form: `d⁺ = h_x`, `d⁻ = -h_y`, `r^± = 0`, `Δ = |h_y - h_x|/2 + 2`. -/
theorem sdg257_nf :
    em257_NormalForm (sdg257_data hx0 hy0) (|hy - hx| / 2 + 2) (fun _ => (hx : ℂ))
      (fun _ => -(hy : ℂ)) (fun _ _ => 0) (fun _ _ => 0) where
  one_lt_Δ := by linarith [abs_nonneg (hy - hx)]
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
    simp; linarith
  extP_inj _ _ z _ w _ := by
    rintro ⟨k, hk⟩; exact ⟨k, by linear_combination hk⟩
  extM_inj _ _ z _ w _ := by
    rintro ⟨k, hk⟩; exact ⟨k, by linear_combination hk⟩
  Fp_eq _ _ z _ := by change z + hx = _; ring
  Fm_eq _ _ z _ := by change z - hy = _; ring

/-- The hypotheses `lift257_Ext` for the data. -/
theorem sdg257_ext :
    lift257_Ext (sdg257_data hx0 hy0) (|hy - hx| / 2 + 2) (fun _ => (hx : ℂ))
      (fun _ => -(hy : ℂ)) (fun _ _ => 0) (fun _ _ => 0) where
  nf := sdg257_nf hx0 hy0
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

/-- The condition `wide257_MidHyp` with `τ = (h_y - h_x)/2`. -/
theorem sdg257_midHyp :
    wide257_MidHyp (sdg257_data hx0 hy0) ((hy - hx) / 2) (fun _ => (hx : ℂ))
      (fun _ => -(hy : ℂ)) (fun _ _ => 0) (fun _ _ => 0) where
  rp_re _ _ _ _ := by norm_num
  rm_re _ _ _ _ := by norm_num
  d_re _ _ := by
    simp only [Complex.ofReal_re, Complex.neg_re]
    rw [show hx + -hy + 2 * ((hy - hx) / 2) = 0 by ring, abs_zero]; norm_num

lemma sdg257_hΔ : |(hy - hx) / 2| + 1 ≤ |hy - hx| / 2 + 2 := by
  rw [abs_div, abs_two]; linarith

/-- **Theorem 2.57 for the change to the disks with unequal scalings** (Memoir p. 58): the map
`Φ : D_{1/2} ⊕ ℝ ⊕ E → E`, `(a'', v, ξ) ↦ η`, `⊕_{a''}(η) = ⊕'_{A_h(a'')}(ξ) ∘ φ`,
`⊖_{a''}(η) = 0`, `φ⁺(z) = z + h_x`, `φ⁻(z') = z' - h_y`, is sc-smooth, for any two cut-offs and
weights `0 < δ₀ < δ₁ < ⋯`. -/
theorem sdg257_theorem (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
    {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β') (hδ : 0 < δ 0) :
    MemoirTheorem257 δ h0 hmono hβ hβ' (sdg257_data hx0 hy0) :=
  memoir_theorem_2_57_wide_lipNormalForm δ h0 hmono hβ hβ' hδ (sdg257_ext hx0 hy0)
    sdg257_hΔ (sdg257_midHyp hx0 hy0)

/-- **The value of `Φ` solves the equations** at every point of the domain. -/
theorem sdg257_solves (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
    {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')
    {q : ((ScBanach.const (ℂ × ℝ)).prod (scPair δ h0 hmono)) 0}
    (hq : q ∈ famDom (scPair δ h0 hmono) (sdg257_data hx0 hy0).dom) :
    tr257_Solves δ h0 hmono hβ hβ' q.1.1 ((sdg257_data hx0 hy0).b q.1)
      (tr257_cylMap ((sdg257_data hx0 hy0).Fp q.1))
      (tr257_cylMap ((sdg257_data hx0 hy0).Fm q.1)) q.2
      (tr257_Φ δ h0 hmono hβ hβ' (sdg257_data hx0 hy0) q) := by
  have hL := wide257_lifts (sdg257_ext hx0 hy0) (sdg257_hΔ (hx := hx) (hy := hy))
  have hMid := wide257_middle (sdg257_nf hx0 hy0) (sdg257_midHyp hx0 hy0)
  obtain ⟨Zp, -, hcP⟩ := wide257_pullP δ h0 hmono hβ' hL hMid
  obtain ⟨Zm, -, hcM⟩ := wide257_pullM δ h0 hmono hβ' hL hMid
  have hp : q.1 ∈ (sdg257_data hx0 hy0).dom := hq
  exact tr257_sol_spec ⟨_, em257_solves_pi hβ hβ' (tr257_lt_half hp)
    (fun ha => ⟨(sdg257_data hx0 hy0).b_ne q.1 hp ha, (sdg257_data hx0 hy0).b_lt q.1 hp⟩)
    (hcP q hq) (hcM q hq)⟩

end Thm

end GWMemoir.Neck.Trans257
