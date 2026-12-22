import GWMemoir.P1NN113

/-!
# The group of the Möbius maps `μ_Q`, and the factor at the node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.15 (p. 73).

The maps `μ_Q` (`e₀ ↦ e₀`, `e₁ ↦ Q`, `e₂ ↦ e₂`) form a group isomorphic to `ℂ*` by the factor at
`e₂` (`p1ng1Fac`, the inverse of the derivative at the node).  The lift of `GWMemoir.P1NN113` needs
the factor in `p1ng1Gd = {λ ∈ slit plane, λ ≠ (1 - i)/2, 1 + i}` (`GWMemoir.P1ng1Good`).  A factor
outside this set enters it after division by any `λ₁` with `|λ₁ - i| < 1/10`
(`p1ng1_gd_div`), so that the other positions are reached in two steps.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. Composition -/

section Comp

variable {Q₁ Q₂ : S2} (h0 : Q₁ ≠ pt 0) (h2 : Q₁ ≠ pt 2) (h0' : Q₂ ≠ pt 0) (h2' : Q₂ ≠ pt 2)

include h0' in
lemma p1ng1_mu_ne0 : p1nnMu Q₁ h0 h2 Q₂ ≠ pt 0 := fun h =>
  h0' (p1nnMu_injective (h0 := h0) (h2 := h2) (h.trans p1nnMu_e0.symm))

include h2' in
lemma p1ng1_mu_ne2 : p1nnMu Q₁ h0 h2 Q₂ ≠ pt 2 := fun h =>
  h2' (p1nnMu_injective (h0 := h0) (h2 := h2) (h.trans p1nnMu_e2.symm))

/-- **`μ_{Q₁} ∘ μ_{Q₂} = μ_{μ_{Q₁}(Q₂)}`.** -/
theorem p1ng1_mu_comp (y : S2) : p1nnMu Q₁ h0 h2 (p1nnMu Q₂ h0' h2' y) =
    p1nnMu (p1nnMu Q₁ h0 h2 Q₂) (p1ng1_mu_ne0 h0 h2 h0') (p1ng1_mu_ne2 h0 h2 h2') y := by
  have h := p1Mob_unique (p1nnConf (p1nnMu Q₁ h0 h2 Q₂) (p1ng1_mu_ne0 h0 h2 h0')
    (p1ng1_mu_ne2 h0 h2 h2')) (p1MAutComp (p1MobAut (p1nnConf Q₂ h0' h2'))
      (p1MobAut (p1nnConf Q₁ h0 h2))) fun i => by
    change p1nnMu Q₁ h0 h2 (p1nnMu Q₂ h0' h2' (pt i)) = _
    fin_cases i
    · change p1nnMu Q₁ h0 h2 (p1nnMu Q₂ h0' h2' (pt 0)) = pt 0
      rw [p1nnMu_e0, p1nnMu_e0]
    · change p1nnMu Q₁ h0 h2 (p1nnMu Q₂ h0' h2' (pt 1)) = p1nnMu Q₁ h0 h2 Q₂
      rw [p1nnMu_e1]
    · change p1nnMu Q₁ h0 h2 (p1nnMu Q₂ h0' h2' (pt 2)) = pt 2
      rw [p1nnMu_e2, p1nnMu_e2]
  exact congrFun h y

/-- The quotient `μ_{Q₁}⁻¹(Q)`. -/
def p1ng1Dv (Q : S2) : S2 := p1MobInv (p1nnConf Q₁ h0 h2) Q

lemma p1ng1_mu_dv (Q : S2) : p1nnMu Q₁ h0 h2 (p1ng1Dv h0 h2 Q) = Q := p1Mob_p1MobInv _ _

lemma p1ng1_dv_ne0 {Q : S2} (hQ : Q ≠ pt 0) : p1ng1Dv h0 h2 Q ≠ pt 0 := fun h => hQ (by
  rw [← p1ng1_mu_dv h0 h2 Q, h, p1nnMu_e0])

lemma p1ng1_dv_ne2 {Q : S2} (hQ : Q ≠ pt 2) : p1ng1Dv h0 h2 Q ≠ pt 2 := fun h => hQ (by
  rw [← p1ng1_mu_dv h0 h2 Q, h, p1nnMu_e2])

/-- **`μ_{Q₁} ∘ μ_{Q₂} = μ_Q`** for `Q₂ = μ_{Q₁}⁻¹(Q)`. -/
theorem p1ng1_mu_dv_comp {Q : S2} (hQ0 : Q ≠ pt 0) (hQ2 : Q ≠ pt 2) (y : S2) :
    p1nnMu Q₁ h0 h2 (p1nnMu (p1ng1Dv h0 h2 Q) (p1ng1_dv_ne0 h0 h2 hQ0)
      (p1ng1_dv_ne2 h0 h2 hQ2) y) = p1nnMu Q hQ0 hQ2 y := by
  rw [p1ng1_mu_comp]
  have key : ∀ (R : S2) (r0 : R ≠ pt 0) (r2 : R ≠ pt 2), R = Q →
      p1nnMu R r0 r2 y = p1nnMu Q hQ0 hQ2 y := by
    rintro _ _ _ rfl; rfl
  exact key _ _ _ (p1ng1_mu_dv h0 h2 Q)

end Comp

/-! ## 2. The factor -/

/-- **The factor of `μ_Q` at the node**: `Λ(0, χ(Q))`, and `(1 - i)/2` at `Q = -e₂`. -/
def p1ng1Fac (Q : S2) : ℂ :=
  open Classical in if Q = -pt 2 then (1 - Complex.I) / 2 else p1ncLfLam 0 (nodeU_chart Q)

lemma p1ng1Fac_neg : p1ng1Fac (-pt 2) = (1 - Complex.I) / 2 := if_pos rfl

lemma p1ng1Fac_of {Q : S2} (h : Q ≠ -pt 2) : p1ng1Fac Q = p1ncLfLam 0 (nodeU_chart Q) := if_neg h

lemma p1ng1Fac_symm (z : ℂ) : p1ng1Fac (nodeU_chart.symm z) = p1ncLfLam 0 z := by
  rw [p1ng1Fac_of (nodeSa_chi_symm_ne z), nodeSa_chi_chi_symm]

lemma p1ng1_lam0 {z : ℂ} (hz : z ≠ 0) :
    p1ncLfLam 0 z = Complex.I * (1 - z) / ((1 - Complex.I) * z) := by
  have h1 := nodeSa_one_sub_I_ne
  rw [p1ncLfLam, sub_zero, sub_zero, one_mul]
  field_simp
  ring

lemma p1ng1Fac_ne {Q : S2} (h0 : Q ≠ pt 0) (h2 : Q ≠ pt 2) : p1ng1Fac Q ≠ 0 := by
  by_cases hn : Q = -pt 2
  · rw [hn, p1ng1Fac_neg]; exact div_ne_zero nodeSa_one_sub_I_ne two_ne_zero
  · rw [p1ng1Fac_of hn, p1ng1_lam0 (p1nn_chi_ne_zero hn h2)]
    exact div_ne_zero (mul_ne_zero Complex.I_ne_zero
      (sub_ne_zero.2 (Ne.symm (p1nn_chi_ne_one hn h0))))
      (mul_ne_zero nodeSa_one_sub_I_ne (p1nn_chi_ne_zero hn h2))

/-- **The factor is multiplicative.** -/
theorem p1ng1Fac_mu {Q₁ Q₂ : S2} (h0 : Q₁ ≠ pt 0) (h2 : Q₁ ≠ pt 2) (hn : Q₁ ≠ -pt 2)
    (h2' : Q₂ ≠ pt 2) :
    p1ng1Fac (p1nnMu Q₁ h0 h2 Q₂) = p1ng1Fac Q₁ * p1ng1Fac Q₂ := by
  have hI := nodeSa_one_sub_I_ne
  have hI2 := Complex.I_sq
  have hI0 := Complex.I_ne_zero
  have z0 := p1nn_chi_ne_zero hn h2
  have z1 := p1nn_chi_ne_one hn h0
  have z1' : (1 : ℂ) - nodeU_chart Q₁ ≠ 0 := sub_ne_zero.2 (Ne.symm z1)
  set l := p1nnLam (nodeU_chart Q₁) with hl
  have hl0 : l ≠ 0 := p1nnLam_ne_zero z0 z1
  have hF1 : p1ng1Fac Q₁ = l⁻¹ := by
    rw [p1ng1Fac_of hn, p1ng1_lam0 z0, hl, p1nnLam, inv_div]
    ring
  rw [hF1]
  by_cases h1 : Q₁ = pt 1
  · have e1 : l = 1 := by
      rw [hl, h1, ← nodeSa_chi_symm_I, nodeSa_chi_chi_symm, p1nnLam]
      field_simp
    have e2 : p1nnMu Q₁ h0 h2 Q₂ = Q₂ := by
      subst h1; exact p1nnMu_one Q₂
    rw [e2, e1, inv_one, one_mul]
  have hl1 : l ≠ 1 := fun h => h1 ((nodeSa_chi_eq_I_iff hn).1 (p1nnLam_eq_one z1 h))
  have hl1' : l - 1 ≠ 0 := sub_ne_zero.2 hl1
  rw [p1nn_mu_eq hn h1]
  by_cases hQn : Q₂ = -pt 2
  · rw [hQn, nodeSaMfd_mob_neg, p1ng1Fac_symm, p1ng1Fac_neg, p1ng1_lam0 (div_ne_zero hl0 hl1')]
    field_simp
    linear_combination (-1 : ℂ) * hI2
  have w0 := p1nn_chi_ne_zero hQn h2'
  rw [p1ng1Fac_of hQn, p1ng1_lam0 w0]
  by_cases hd : 1 + (l - 1) * nodeU_chart Q₂ = 0
  · have e : nodeU_chart Q₂ = -1 / (l - 1) := by
      field_simp
      linear_combination hd
    rw [nodeSaMfd_mob_pole hQn e, p1ng1Fac_neg, e]
    field_simp
    linear_combination l * hI2
  · have e := p1nn_mob_val hl1 hd
    rw [nodeSa_chi_symm_chi hQn] at e
    rw [e, p1ng1Fac_symm, p1nnM, p1ng1_lam0 (div_ne_zero (mul_ne_zero hl0 w0) hd)]
    generalize nodeU_chart Q₂ = w at w0 hd ⊢
    have hd' : 1 + (l - 1) * w ≠ 0 := hd
    have e3 : 1 - l * w / (1 + (l - 1) * w) = (1 - w) / (1 + (l - 1) * w) := by
      rw [eq_div_iff hd', sub_mul, div_mul_cancel₀ _ hd']
      ring
    rw [e3]
    generalize 1 + (l - 1) * w = d at hd'
    field_simp

/-! ## 3. The admissible factors -/

/-- The admissible factors. -/
def p1ng1Gd (l : ℂ) : Prop :=
  l ∈ Complex.slitPlane ∧ l ≠ (1 - Complex.I) / 2 ∧ l ≠ 1 + Complex.I

lemma p1ng1_good_of_gd {Q : S2} (h : p1ng1Gd (p1ng1Fac Q)) : P1ng1Good Q ∧ Q ≠ -pt 2 := by
  have hn : Q ≠ -pt 2 := fun e => h.2.1 (by rw [e, p1ng1Fac_neg])
  rw [p1ng1Fac_of hn] at h
  refine ⟨⟨fun hd => h.2.2 ?_, h.1⟩, hn⟩
  rw [p1ncLfDen] at hd
  linear_combination (-Complex.I) * hd + (p1ncLfLam 0 (nodeU_chart Q) - 1) * Complex.I_sq

/-- **A factor that is not admissible becomes admissible after division by `λ₁` near `i`.** -/
theorem p1ng1_gd_div {l l₁ m : ℂ} (hl0 : l ≠ 0) (hl : ¬ p1ng1Gd l) (h1 : ‖l₁ - Complex.I‖ < 1 / 10)
    (hm : l = l₁ * m) : p1ng1Gd m := by
  have hp : |l₁.re| < 1 / 10 := by
    have := (Complex.abs_re_le_norm (l₁ - Complex.I)).trans_lt h1
    simpa using this
  have hq : |l₁.im - 1| < 1 / 10 := by
    have := (Complex.abs_im_le_norm (l₁ - Complex.I)).trans_lt h1
    simpa using this
  obtain ⟨hp1, hp2⟩ := abs_lt.1 hp
  obtain ⟨hq1, hq2⟩ := abs_lt.1 hq
  have hre : l.re = l₁.re * m.re - l₁.im * m.im := by rw [hm, Complex.mul_re]
  have him : l.im = l₁.re * m.im + l₁.im * m.re := by rw [hm, Complex.mul_im]
  have hcase : (l.im = 0 ∧ l.re < 0) ∨ (l.re = 1 / 2 ∧ l.im = -1 / 2) ∨ (l.re = 1 ∧ l.im = 1) := by
    by_contra hc
    push Not at hc
    obtain ⟨c1, c2, c3⟩ := hc
    refine hl ⟨?_, fun e => ?_, fun e => ?_⟩
    · rw [Complex.mem_slitPlane_iff]
      by_contra hs
      push Not at hs
      rcases lt_or_eq_of_le hs.1 with h | h
      · exact absurd (c1 hs.2) (not_le.2 h)
      · exact hl0 (Complex.ext h hs.2)
    · refine c2 ?_ ?_
      · rw [e]; norm_num [Complex.div_re, Complex.normSq]
      · rw [e]; norm_num [Complex.div_im, Complex.normSq]
    · refine c3 ?_ ?_
      · rw [e]; simp
      · rw [e]; simp
  refine ⟨?_, fun e => ?_, fun e => ?_⟩
  · rw [Complex.mem_slitPlane_iff]
    refine Or.inr fun hm0 => ?_
    rw [hm0] at hre him
    rcases hcase with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · have : m.re = 0 := by
        rcases mul_eq_zero.1 (show l₁.im * m.re = 0 by linarith) with h | h
        · linarith
        · exact h
      rw [this] at hre; linarith
    · have h3 : (l₁.re + l₁.im) * m.re = 0 := by nlinarith
      rcases mul_eq_zero.1 h3 with h | h
      · linarith
      · rw [h] at hre; linarith
    · have h3 : (l₁.im - l₁.re) * m.re = 0 := by nlinarith
      rcases mul_eq_zero.1 h3 with h | h
      · linarith
      · rw [h] at hre; linarith
  · have e1 : m.re = 1 / 2 := by rw [e]; norm_num [Complex.div_re, Complex.normSq]
    have e2 : m.im = -1 / 2 := by rw [e]; norm_num [Complex.div_im, Complex.normSq]
    rw [e1, e2] at hre him
    rcases hcase with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> linarith
  · have e1 : m.re = 1 := by rw [e]; simp
    have e2 : m.im = 1 := by rw [e]; simp
    rw [e1, e2] at hre him
    rcases hcase with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> linarith

/-- `1` and the numbers near `i` are admissible. -/
lemma p1ng1_gd_one : p1ng1Gd 1 := by
  refine ⟨Complex.one_mem_slitPlane, fun e => ?_, fun e => ?_⟩
  · have := congrArg Complex.im e
    norm_num [Complex.div_im, Complex.normSq] at this
  · have := congrArg Complex.im e
    simp at this

lemma p1ng1_gd_near_I {l : ℂ} (h1 : ‖l - Complex.I‖ < 1 / 10) : p1ng1Gd l := by
  have hp : |l.re| < 1 / 10 := by
    have := (Complex.abs_re_le_norm (l - Complex.I)).trans_lt h1
    simpa using this
  have hq : |l.im - 1| < 1 / 10 := by
    have := (Complex.abs_im_le_norm (l - Complex.I)).trans_lt h1
    simpa using this
  obtain ⟨hp1, hp2⟩ := abs_lt.1 hp
  obtain ⟨hq1, hq2⟩ := abs_lt.1 hq
  refine ⟨Complex.mem_slitPlane_iff.2 (Or.inr (by linarith)), fun e => ?_, fun e => ?_⟩
  · have := congrArg Complex.re e
    norm_num [Complex.div_re, Complex.normSq] at this
    linarith
  · have := congrArg Complex.re e
    simp at this
    linarith

/-- **The point with factor `i`.** -/
def p1ng1Qi : S2 := nodeU_chart.symm (1 / (2 - Complex.I))

lemma p1ng1_two_sub_I : (2 : ℂ) - Complex.I ≠ 0 := fun e => by
  have := congrArg Complex.re e
  simp at this

lemma p1ng1Fac_Qi : p1ng1Fac p1ng1Qi = Complex.I := by
  have h := p1ng1_two_sub_I
  have hI := nodeSa_one_sub_I_ne
  rw [p1ng1Qi, p1ng1Fac_symm, p1ng1_lam0 (div_ne_zero one_ne_zero h)]
  field_simp
  ring

lemma p1ng1Qi_ne0 : p1ng1Qi ≠ pt 0 := fun e => by
  have h : (1 : ℂ) / (2 - Complex.I) = 1 := by
    have h1 := congrArg nodeU_chart (e.trans nodeSa_chi_symm_one.symm)
    rwa [p1ng1Qi, nodeSa_chi_chi_symm, nodeSa_chi_chi_symm] at h1
  rw [div_eq_one_iff_eq p1ng1_two_sub_I] at h
  have := congrArg Complex.im h
  simp at this

lemma p1ng1Qi_ne2 : p1ng1Qi ≠ pt 2 := fun e => by
  have h : (1 : ℂ) / (2 - Complex.I) = 0 := by
    have h1 := congrArg nodeU_chart (e.trans nodeSa_chi_symm_zero.symm)
    rwa [p1ng1Qi, nodeSa_chi_chi_symm, nodeSa_chi_chi_symm] at h1
  exact div_ne_zero one_ne_zero p1ng1_two_sub_I h

end GWMemoir
