import GWMemoir.Wide257Pull
import GWMemoir.H257Thm

/-!
# Theorem 2.57 for normal-form families, with any translation lengths

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57 (p. 58),
and Appendix 5.1: the normal form (5.4)–(5.5), `φ^± = id + d^± + r^±`.

`GWMemoir.Neck.Trans257.memoir_theorem_2_57_lipNormalForm` asks for `|Re d⁺ + Re d⁻| ≤ 1/2`
(`lift257_MidHyp`): `φ` keeps the middle circle of the `a`-neck within `1/2` of the middle circle
of the `b`-neck.  With the transition of the localized gluing placed at `s = R(a)/2 + τ`
(`GWMemoir.Wide257Pull`), the condition becomes `|Re d⁺ + Re d⁻ + 2τ| ≤ 1/2`
(`wide257_MidHyp`), so the sum `Re d⁺ + Re d⁻` may take any value, as long as it varies by at most
`1` over the parameter domain; the window of the normal form must then be wide enough,
`|τ| + 1 ≤ Δ`, for the lifts.

**The length of the `b`-neck.**  For `a ≠ 0` the compatibility of `φ⁺` and `φ⁻` at the middle
circle gives `R(b) = R(a) + Re d⁺ - Re d⁻ + ρ` with `|ρ| ≤ 1/4` (`wide257_len_b`), so `φ` moves
the circle `s = R(a)/2 + τ` to about `R(b)/2 + τ + (Re d⁺ + Re d⁻)/2`.

## Main results

* `wide257_MidHyp`: the condition, a named proposition about the data.
* `wide257_middle`: it gives `wide257_Middle D τ`; `wide257_lifts`: the lifts of the normal form
  are wide lifts when `|τ| + 1 ≤ Δ`.
* **`memoir_theorem_2_57_wide_lipNormalForm`**, **`memoir_theorem_2_57_wide_smallNormalForm`**:
  Theorem 2.57 (`h = 0`) for normal-form families with Lipschitz, respectively `C¹`-small,
  remainders and `|Re d⁺ + Re d⁻ + 2τ| ≤ 1/2`.
* **`memoir_theorem_2_57_osc_lipNormalForm`**: the same with the condition that
  `Re d⁺ + Re d⁻` lies in an interval `[c - 1/2, c + 1/2]` with `|c|/2 + 1 ≤ Δ`.
* **`memoir_theorem_2_57_h_wide_lipNormalForm`**, **`memoir_theorem_2_57_h_wide_smallNormalForm`**:
  the case `h > 0`, for the shifted data `h257_shift D`.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck.Trans257

/-! ## 1. The condition and the middle -/

section Mid

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable {D : tr257_Data W} {Δ τ : ℝ} {dp dm : ℂ × W → ℂ} {rp rm : ℂ × W → ℂ → ℂ}

/-- **The condition on the circle `s = R(a)/2 + τ`, for the normal form**: the real parts of the
remainders are at most `1/8` on the closed half-planes, and `|Re d⁺ + Re d⁻ + 2τ| ≤ 1/2`. -/
structure wide257_MidHyp (D : tr257_Data W) (τ : ℝ) (dp dm : ℂ × W → ℂ)
    (rp rm : ℂ × W → ℂ → ℂ) : Prop where
  rp_re : ∀ p ∈ D.dom, ∀ z ∈ em257_halfP, |(rp p z).re| ≤ 1 / 8
  rm_re : ∀ p ∈ D.dom, ∀ z ∈ em257_halfM, |(rm p z).re| ≤ 1 / 8
  d_re : ∀ p ∈ D.dom, |(dp p).re + (dm p).re + 2 * τ| ≤ 1 / 2

/-- For `τ = 0` the condition is `lift257_MidHyp`. -/
lemma wide257_midHyp_zero_iff :
    wide257_MidHyp D 0 dp dm rp rm ↔ lift257_MidHyp D dp dm rp rm := by
  constructor
  · intro h
    exact ⟨h.rp_re, h.rm_re, fun p hp => by simpa using h.d_re p hp⟩
  · intro h
    exact ⟨h.rp_re, h.rm_re, fun p hp => by simpa using h.d_re p hp⟩

/-- **The length of the `b`-neck** in terms of the normal form. -/
lemma wide257_len_b (hN : em257_NormalForm D Δ dp dm rp rm) (hM : wide257_MidHyp D τ dp dm rp rm)
    {p : ℂ × W} (hp : p ∈ D.dom) (ha : p.1 ≠ 0) :
    ∃ ρ : ℝ, |ρ| ≤ 1 / 4 ∧ glLength (D.b p) = glLength p.1 + (dp p).re - (dm p).re + ρ := by
  have hR := four_lt_glLength ha (tr257_lt_half hp)
  have hΔ := hN.one_lt_Δ
  set R := glLength p.1
  set z₀ : ℂ := ((R / 2 : ℝ) : ℂ)
  have hz₀ : z₀.re = R / 2 := by simp [z₀]
  have hz : z₀ ∈ tr257_stripP p.1 := ⟨by rw [hz₀]; linarith, Or.inr (by rw [hz₀]; linarith)⟩
  have hzP : z₀ ∈ em257_winP p.1 Δ := ⟨hz, Or.inr (by rw [hz₀]; linarith)⟩
  have hre : (z₀ - (R + glTwist p.1 * Complex.I)).re = -(R / 2) := by
    simp [z₀]; ring
  have hzM : z₀ - (R + glTwist p.1 * Complex.I) ∈ em257_winM p.1 Δ :=
    ⟨⟨by rw [hre]; linarith, Or.inr (by rw [hre]; linarith)⟩, Or.inr (by rw [hre]; linarith)⟩
  have e := lift257_compat_re hN hp ha hz hzP hzM
  have h1 := hM.rp_re p hp z₀ (show 0 ≤ z₀.re by rw [hz₀]; linarith)
  have h2 := hM.rm_re p hp _ (show (z₀ - (R + glTwist p.1 * Complex.I)).re ≤ 0 by
    rw [hre]; linarith)
  refine ⟨(rp p z₀).re - (rm p (z₀ - (R + glTwist p.1 * Complex.I))).re, ?_, by linarith⟩
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

/-- The real part of `φ⁺` beyond the window, through `φ⁻` and the compatibility condition. -/
lemma wide257_re_of_far (hN : em257_NormalForm D Δ dp dm rp rm) {p : ℂ × W} (hp : p ∈ D.dom)
    (ha : p.1 ≠ 0) {z : ℂ} (hz : z ∈ tr257_stripP p.1) (hw : glLength p.1 / 2 + Δ < z.re) :
    (D.Fp p z).re = z.re - glLength p.1 + (dm p).re +
      (rm p (z - (glLength p.1 + glTwist p.1 * Complex.I))).re + glLength (D.b p) := by
  have hΔ := hN.one_lt_Δ
  have hzR : z.re < glLength p.1 := hz.2.resolve_left ha
  set R := glLength p.1
  have hre : (z - (R + glTwist p.1 * Complex.I)).re = z.re - R := by simp
  have hzM : z - (R + glTwist p.1 * Complex.I) ∈ em257_winM p.1 Δ :=
    ⟨⟨by rw [hre]; linarith, Or.inr (by rw [hre]; linarith [hz.1])⟩,
      Or.inr (by rw [hre]; linarith)⟩
  obtain ⟨k, hk⟩ := D.compat p hp ha z hz
  rw [hN.Fm_eq p hp _ hzM] at hk
  have hk' := congrArg Complex.re hk
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re,
    Complex.intCast_im, mul_zero, zero_mul, sub_zero, add_zero] at hk'
  linarith

/-- **The condition on the circle `s = R(a)/2 + τ` from the normal form.** -/
theorem wide257_middle (hN : em257_NormalForm D Δ dp dm rp rm)
    (hM : wide257_MidHyp D τ dp dm rp rm) : wide257_Middle D τ := by
  intro p hp ha z hz
  have hR := four_lt_glLength ha (tr257_lt_half hp)
  obtain ⟨ρ, hρ, hb⟩ := wide257_len_b hN hM hp ha
  have hρ' := abs_le.1 hρ
  have hd := abs_le.1 (hM.d_re p hp)
  have hzR : z.re < glLength p.1 := hz.2.resolve_left ha
  have hre : (z - (glLength p.1 + glTwist p.1 * Complex.I)).re = z.re - glLength p.1 := by simp
  have hM2 : z.re - glLength p.1 ≤ 0 → |(rm p (z - (glLength p.1 + glTwist p.1 * Complex.I))).re|
      ≤ 1 / 8 := fun h => hM.rm_re p hp _ (show _ ≤ (0 : ℝ) by rw [hre]; exact h)
  have h1 := abs_le.1 (hM.rp_re p hp z hz.1.le)
  constructor
  · intro h
    by_cases hw : z.re ≤ glLength p.1 / 2 + Δ
    · have hzP : z ∈ em257_winP p.1 Δ := ⟨hz, Or.inr hw⟩
      rw [hN.Fp_eq p hp z hzP, hb]
      simp only [Complex.add_re]
      linarith
    · push Not at hw
      have h2 := abs_le.1 (hM2 (by linarith))
      rw [wide257_re_of_far hN hp ha hz hw, hb]
      linarith
  · intro h
    by_cases hw : z.re ≤ glLength p.1 / 2 + Δ
    · have hzP : z ∈ em257_winP p.1 Δ := ⟨hz, Or.inr hw⟩
      rw [hN.Fp_eq p hp z hzP, hb]
      simp only [Complex.add_re]
      linarith
    · push Not at hw
      have h2 := abs_le.1 (hM2 (by linarith))
      rw [wide257_re_of_far hN hp ha hz hw, hb]
      linarith

end Mid

/-! ## 2. The lifts -/

section Lifts

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable {D : tr257_Data W} {Δ τ : ℝ} {dp dm : ℂ × W → ℂ} {rp rm : ℂ × W → ℂ → ℂ}

/-- **The lifts of the normal form are wide lifts** when the window is wide enough,
`|τ| + 1 ≤ Δ`. -/
theorem wide257_lifts (hE : lift257_Ext D Δ dp dm rp rm) (hΔ : |τ| + 1 ≤ Δ) :
    wide257_Lifts D τ (lift257_Ψ dp rp) (lift257_Ψ dm rm) where
  pos := (lift257_lifts hE).pos
  neg := (lift257_lifts hE).neg
  eqP p hp x hx h := by
    have hz : lift257_toC x ∈ em257_winP p.1 Δ := by
      refine ⟨⟨by simpa using hx, ?_⟩, ?_⟩
      · rcases h with h | h
        · exact Or.inl h
        · right; simp only [lift257_toC_re]; exact h.1
      · rcases h with h | h
        · exact Or.inl h
        · right; simp only [lift257_toC_re]; linarith [h.2]
    have e := hE.nf.Fp_eq p hp _ hz
    rw [lift257_toC_apply] at e
    rw [lift257_Ψ_eq, lift257_toC_apply, ← e]
    rfl
  eqM p hp x hx h := by
    have hz : lift257_toC x ∈ em257_winM p.1 Δ := by
      refine ⟨⟨by simpa using hx, ?_⟩, ?_⟩
      · rcases h with h | h
        · exact Or.inl h
        · right; simp only [lift257_toC_re]; exact h.1
      · rcases h with h | h
        · exact Or.inl h
        · right; simp only [lift257_toC_re]; linarith [h.2]
    have e := hE.nf.Fm_eq p hp _ hz
    rw [lift257_toC_apply] at e
    rw [lift257_Ψ_eq, lift257_toC_apply, ← e]
    rfl

/-- The condition for the cut-off remainders of a `C¹`-small normal form. -/
theorem wide257_mid_of_small (hS : lift257_C1Small D rp rm)
    (hd : ∀ p ∈ D.dom, |(dp p).re + (dm p).re + 2 * τ| ≤ 1 / 2) :
    wide257_MidHyp D τ dp dm (lift257_cut 1 rp) (lift257_cut (-1) rm) where
  rp_re := (lift257_mid_of_small (dp := 0) (dm := 0) hS (fun _ _ => by simp)).rp_re
  rm_re := (lift257_mid_of_small (dp := 0) (dm := 0) hS (fun _ _ => by simp)).rm_re
  d_re := hd

end Lifts

/-! ## 3. Theorem 2.57 -/

section Thm

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable {D : tr257_Data W} {Δ τ : ℝ} {dp dm : ℂ × W → ℂ} {rp rm : ℂ × W → ℂ → ℂ}

/-- **Theorem 2.57 for normal-form families with Lipschitz remainders and any translation
lengths** (HWZ, *Applications of Polyfold Theory I*, Theorem 2.57, `h = 0`, normal form
(5.4)–(5.5)): with the hypotheses `lift257_Ext` of `memoir_theorem_2_57_lipNormalForm`,
`|Re r^±| ≤ 1/8` and `|Re d⁺ + Re d⁻ + 2τ| ≤ 1/2` (`wide257_MidHyp`) for some `τ` with
`|τ| + 1 ≤ Δ`, the transition map `Φ` is sc-smooth, for any two cut-offs and `0 < δ₀`. -/
theorem memoir_theorem_2_57_wide_lipNormalForm (hδ : 0 < δ 0) (hE : lift257_Ext D Δ dp dm rp rm)
    (hΔ : |τ| + 1 ≤ Δ) (hM : wide257_MidHyp D τ dp dm rp rm) :
    MemoirTheorem257 δ h0 hmono hβ hβ' D :=
  memoir_theorem_2_57_of_wideLifts δ h0 hmono hβ' hβ hδ (wide257_lifts hE hΔ)
    (wide257_middle hE.nf hM)

/-- **Theorem 2.57 when `Re d⁺ + Re d⁻` varies by at most `1`**: if it lies in
`[c - 1/2, c + 1/2]` on the domain, with `|c|/2 + 1 ≤ Δ`, take `τ = -c/2`. -/
theorem memoir_theorem_2_57_osc_lipNormalForm (hδ : 0 < δ 0) (hE : lift257_Ext D Δ dp dm rp rm)
    {c : ℝ} (hc : |c| / 2 + 1 ≤ Δ) (hd : ∀ p ∈ D.dom, |(dp p).re + (dm p).re - c| ≤ 1 / 2)
    (hr : lift257_MidHyp D 0 0 rp rm) :
    MemoirTheorem257 δ h0 hmono hβ hβ' D := by
  refine memoir_theorem_2_57_wide_lipNormalForm δ h0 hmono hβ hβ' (τ := -c / 2) hδ hE ?_
    ⟨hr.rp_re, hr.rm_re, fun p hp => ?_⟩
  · rw [abs_div, abs_neg, abs_two]; exact hc
  · have := hd p hp
    rwa [show (dp p).re + (dm p).re + 2 * (-c / 2) = (dp p).re + (dm p).re - c by ring]

/-- **Theorem 2.57 for normal-form families with `C¹`-small remainders and any translation
lengths** (`h = 0`): with the hypotheses of `memoir_theorem_2_57_smallNormalForm`, except that
`|Re d⁺ + Re d⁻| ≤ 1/2` is replaced by `|Re d⁺ + Re d⁻ + 2τ| ≤ 1/2` for some `τ` with
`|τ| + 1 ≤ Δ`. -/
theorem memoir_theorem_2_57_wide_smallNormalForm (hδ : 0 < δ 0)
    (hN : em257_NormalForm D Δ dp dm rp rm) (hdp : ContDiff ℝ ∞ dp) (hdm : ContDiff ℝ ∞ dm)
    (hS : lift257_C1Small D rp rm) (hΔ : |τ| + 1 ≤ Δ)
    (hd : ∀ p ∈ D.dom, |(dp p).re + (dm p).re + 2 * τ| ≤ 1 / 2) :
    MemoirTheorem257 δ h0 hmono hβ hβ' D :=
  memoir_theorem_2_57_wide_lipNormalForm δ h0 hmono hβ hβ' hδ
    (lift257_ext_of_small hN hdp hdm hS) hΔ (wide257_mid_of_small hS hd)

end Thm

/-! ## 4. The case `h > 0` -/

section H

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {h : ℝ}
variable {Δ τ : ℝ} {dp dm : ℂ × W → ℂ} {rp rm : ℂ × W → ℂ → ℂ}

/-- **Theorem 2.57 for `h > 0`, normal form with Lipschitz remainders and any translation
lengths**: the hypotheses of `memoir_theorem_2_57_wide_lipNormalForm` for the shifted data
`h257_shift D`. -/
theorem memoir_theorem_2_57_h_wide_lipNormalForm (hδ : 0 < δ 0) {D : h257_Data W h}
    (hE : lift257_Ext (h257_shift D) Δ dp dm rp rm) (hΔ : |τ| + 1 ≤ Δ)
    (hM : wide257_MidHyp (h257_shift D) τ dp dm rp rm) :
    MemoirTheorem257H δ h0 hmono hβ hβ' D :=
  memoir_theorem_2_57_h_of_shift δ h0 hmono hβ hβ' D
    (memoir_theorem_2_57_wide_lipNormalForm δ h0 hmono hβ hβ' hδ hE hΔ hM)

/-- **Theorem 2.57 for `h > 0`, normal form with `C¹`-small remainders and any translation
lengths**, for the shifted data `h257_shift D`. -/
theorem memoir_theorem_2_57_h_wide_smallNormalForm (hδ : 0 < δ 0) {D : h257_Data W h}
    (hN : em257_NormalForm (h257_shift D) Δ dp dm rp rm) (hdp : ContDiff ℝ ∞ dp)
    (hdm : ContDiff ℝ ∞ dm) (hS : lift257_C1Small (h257_shift D) rp rm) (hΔ : |τ| + 1 ≤ Δ)
    (hd : ∀ p ∈ (h257_shift D).dom, |(dp p).re + (dm p).re + 2 * τ| ≤ 1 / 2) :
    MemoirTheorem257H δ h0 hmono hβ hβ' D :=
  memoir_theorem_2_57_h_of_shift δ h0 hmono hβ hβ' D
    (memoir_theorem_2_57_wide_smallNormalForm δ h0 hmono hβ hβ' hδ hN hdp hdm hS hΔ hd)

end H

end GWMemoir.Neck.Trans257
