import GWMemoir.Lift257Ext

/-!
# Theorem 2.57 for normal-form families: the middle of the neck

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57 (p. 58),
and Appendix 5.1, (5.4)–(5.5).

`GWMemoir.Neck.Trans257.memoir_theorem_2_57_of_lifts` asks, besides the lifts, that `φ` move the
middle circle of the `a`-neck by less than `1/2` from the middle circle of the `b`-neck
(`pull257_Middle`).  This file derives that condition from the normal form.

**The length of the `b`-neck.**  For `a ≠ 0` the two normal forms meet in the middle of the neck:
`z₀ = R(a)/2` lies in the `+` window `s ≤ R(a)/2 + Δ`, and `z₀ - (R(a) + iϑ(a))` in the `-`
window.  The compatibility condition of the data (`compat`) at `z₀` gives, in real parts,

  `R(b) = R(a) + Re d⁺ - Re d⁻ + Re r⁺(z₀) - Re r⁻(z₀ - R(a) - iϑ(a))`

(`lift257_len_b`).  So `R(b)/2` differs from `R(a)/2 + (Re d⁺ - Re d⁻)/2` by the remainders only.

**The condition** (`lift257_MidHyp`): `|Re r^±| ≤ 1/8` on the closed half-planes and
`|Re d⁺ + Re d⁻| ≤ 1/2`.  The second is a condition on the translation lengths: `Re d⁺` and
`-Re d⁻` differ by at most `1/2`.  Under it, `φ` maps `s < R(a)/2 + 1/2` into `s < R(b)/2 + 1` and
`s > R(a)/2 - 1/2` into `s > R(b)/2 - 1` (`lift257_middle`): on `s ≤ R(a)/2 + Δ` by the `+` normal
form, beyond it by the `-` normal form and `compat`.

## Main results

* `lift257_MidHyp`: the condition (a named proposition about the data).
* `lift257_middle`: it gives `pull257_Middle`.
* **`memoir_theorem_2_57_lipNormalForm`**: Theorem 2.57 for families in the normal form with the
  hypotheses `lift257_Ext` of the lifts and `lift257_MidHyp`.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck.Trans257

section Mid

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable {D : tr257_Data W} {Δ : ℝ} {dp dm : ℂ × W → ℂ} {rp rm : ℂ × W → ℂ → ℂ}

/-- **The condition on the middle of the neck, for the normal form**: the real parts of the
remainders are at most `1/8` on the closed half-planes, and the translation lengths `Re d⁺` and
`-Re d⁻` differ by at most `1/2`. -/
structure lift257_MidHyp (D : tr257_Data W) (dp dm : ℂ × W → ℂ) (rp rm : ℂ × W → ℂ → ℂ) :
    Prop where
  rp_re : ∀ p ∈ D.dom, ∀ z ∈ em257_halfP, |(rp p z).re| ≤ 1 / 8
  rm_re : ∀ p ∈ D.dom, ∀ z ∈ em257_halfM, |(rm p z).re| ≤ 1 / 8
  d_re : ∀ p ∈ D.dom, |(dp p).re + (dm p).re| ≤ 1 / 2

/-- The compatibility condition in real parts, at a point of both windows. -/
lemma lift257_compat_re (hN : em257_NormalForm D Δ dp dm rp rm) {p : ℂ × W} (hp : p ∈ D.dom)
    (ha : p.1 ≠ 0) {z : ℂ} (hz : z ∈ tr257_stripP p.1) (hzP : z ∈ em257_winP p.1 Δ)
    (hzM : z - (glLength p.1 + glTwist p.1 * Complex.I) ∈ em257_winM p.1 Δ) :
    z.re - glLength p.1 + (dm p).re +
        (rm p (z - (glLength p.1 + glTwist p.1 * Complex.I))).re =
      z.re + (dp p).re + (rp p z).re - glLength (D.b p) := by
  obtain ⟨k, hk⟩ := D.compat p hp ha z hz
  rw [hN.Fm_eq p hp _ hzM, hN.Fp_eq p hp _ hzP] at hk
  have := congrArg Complex.re hk
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im] at this
  linarith

/-- **The length of the `b`-neck** in terms of the normal form. -/
lemma lift257_len_b (hN : em257_NormalForm D Δ dp dm rp rm) (hM : lift257_MidHyp D dp dm rp rm)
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

/-- **The middle condition from the normal form.** -/
theorem lift257_middle (hN : em257_NormalForm D Δ dp dm rp rm)
    (hM : lift257_MidHyp D dp dm rp rm) : pull257_Middle D := by
  intro p hp ha z hz
  have hR := four_lt_glLength ha (tr257_lt_half hp)
  have hΔ := hN.one_lt_Δ
  obtain ⟨ρ, hρ, hb⟩ := lift257_len_b hN hM hp ha
  have hρ' := abs_le.1 hρ
  have hd := abs_le.1 (hM.d_re p hp)
  have hzR : z.re < glLength p.1 := hz.2.resolve_left ha
  constructor
  · intro h
    have hzP : z ∈ em257_winP p.1 Δ := ⟨hz, Or.inr (by linarith)⟩
    rw [hN.Fp_eq p hp z hzP, hb]
    have h1 := abs_le.1 (hM.rp_re p hp z hz.1.le)
    simp only [Complex.add_re]
    linarith
  · intro h
    by_cases hw : z.re ≤ glLength p.1 / 2 + Δ
    · have hzP : z ∈ em257_winP p.1 Δ := ⟨hz, Or.inr hw⟩
      rw [hN.Fp_eq p hp z hzP, hb]
      have h1 := abs_le.1 (hM.rp_re p hp z hz.1.le)
      simp only [Complex.add_re]
      linarith
    · push Not at hw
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
        Complex.intCast_im] at hk'
      have h2 := abs_le.1 (hM.rm_re p hp _ (show (z - (R + glTwist p.1 * Complex.I)).re ≤ 0 by
        rw [hre]; linarith))
      rw [hb]
      linarith

end Mid

/-! ## Theorem 2.57 for normal-form families -/

section Thm

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable {D : tr257_Data W} {Δ : ℝ} {dp dm : ℂ × W → ℂ} {rp rm : ℂ × W → ℂ → ℂ}

/-- **Theorem 2.57 for normal-form families with Lipschitz remainders**
(HWZ, *Applications of Polyfold Theory I*, Theorem 2.57, for families with `h = 0` in the normal
form (5.4)–(5.5)): if `φ^± = id + d^± + r^±` on the windows of (5.4), with `d^±` smooth, the
remainders decaying on the half-planes (`em257_NormalForm`), vanishing beyond the boundary
circles and of Lipschitz constant at most `q₀` (`lift257_Ext`), with `|Re r^±| ≤ 1/8` and
`|Re d⁺ + Re d⁻| ≤ 1/2` (`lift257_MidHyp`), then the transition map `Φ` is sc-smooth, for any two
cut-offs `β`, `β'` and `0 < δ₀`. -/
theorem memoir_theorem_2_57_lipNormalForm (hδ : 0 < δ 0) (hE : lift257_Ext D Δ dp dm rp rm)
    (hM : lift257_MidHyp D dp dm rp rm) : MemoirTheorem257 δ h0 hmono hβ hβ' D :=
  memoir_theorem_2_57_of_lifts δ h0 hmono hβ' hβ hδ (lift257_lifts hE) (lift257_middle hE.nf hM)

end Thm

end GWMemoir.Neck.Trans257
