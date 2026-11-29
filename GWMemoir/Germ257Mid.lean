import GWMemoir.Germ257Restrict

/-!
# The condition on the circle `s = R(a)/2 + τ` from bounded remainders and long necks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57 (p. 58),
and Appendix 5.1, the normal form (5.4)–(5.5).

`GWMemoir.Neck.Trans257.wide257_MidHyp` asks for `|Re r^±| ≤ 1/8` on the closed half-planes.
Only the remainders near the circle `s = R(a)/2 + τ` and near the far end of the neck enter the
argument, and there a weaker condition suffices (`germ257_MidHyp`): the remainders are bounded by
some `M`, they are at most `1/8` beyond `|Re z| ≥ K`, and the necks are long,
`2(K + M + |τ| + 1) ≤ R(a)`.  Near `a = 0` all three follow from the decay of the remainders
(`GWMemoir.Germ257Thm`).

## Main results

* `germ257_MidHyp`: the condition, a named proposition about the data.
* `germ257_len_b`, **`germ257_middle`**: it gives `wide257_Middle D τ`.
* **`memoir_theorem_2_57_germMid_lipNormalForm`**: Theorem 2.57 (`h = 0`) for normal-form
  families with Lipschitz remainders under this condition, with `|τ| + 1 ≤ Δ`.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck.Trans257

section Mid

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable {D : tr257_Data W} {Δ τ M K : ℝ} {dp dm : ℂ × W → ℂ} {rp rm : ℂ × W → ℂ → ℂ}

/-- **The condition on the circle `s = R(a)/2 + τ` for bounded remainders**: `|Re r^±| ≤ M` on the
closed half-planes, `|Re r^±| ≤ 1/8` for `±Re z ≥ K`, `|Re d⁺ + Re d⁻ + 2τ| ≤ 1/2`, and
`2(K + M + |τ| + 1) ≤ R(a)` for `a ≠ 0`. -/
structure germ257_MidHyp (D : tr257_Data W) (τ : ℝ) (dp dm : ℂ × W → ℂ)
    (rp rm : ℂ × W → ℂ → ℂ) (M K : ℝ) : Prop where
  M_nonneg : 0 ≤ M
  rp_bd : ∀ p ∈ D.dom, ∀ z ∈ em257_halfP, |(rp p z).re| ≤ M
  rm_bd : ∀ p ∈ D.dom, ∀ z ∈ em257_halfM, |(rm p z).re| ≤ M
  rp_far : ∀ p ∈ D.dom, ∀ z : ℂ, K ≤ z.re → |(rp p z).re| ≤ 1 / 8
  rm_far : ∀ p ∈ D.dom, ∀ z : ℂ, z.re ≤ -K → |(rm p z).re| ≤ 1 / 8
  d_re : ∀ p ∈ D.dom, |(dp p).re + (dm p).re + 2 * τ| ≤ 1 / 2
  len : ∀ p ∈ D.dom, p.1 ≠ 0 → 2 * (K + M + |τ| + 1) ≤ glLength p.1

/-- `wide257_MidHyp` gives the condition, with `M = 1/8`, `K = 0`, when the necks are long. -/
lemma germ257_midHyp_of_wide (hM : wide257_MidHyp D τ dp dm rp rm)
    (hlen : ∀ p ∈ D.dom, p.1 ≠ 0 → 2 * (0 + 1 / 8 + |τ| + 1) ≤ glLength p.1) :
    germ257_MidHyp D τ dp dm rp rm (1 / 8) 0 where
  M_nonneg := by norm_num
  rp_bd := hM.rp_re
  rm_bd := hM.rm_re
  rp_far p hp z hz := hM.rp_re p hp z hz
  rm_far p hp z hz := hM.rm_re p hp z (show z.re ≤ 0 by linarith)
  d_re := hM.d_re
  len := hlen

/-- **The length of the `b`-neck** in terms of the normal form. -/
lemma germ257_len_b (hN : em257_NormalForm D Δ dp dm rp rm)
    (hM : germ257_MidHyp D τ dp dm rp rm M K) {p : ℂ × W} (hp : p ∈ D.dom) (ha : p.1 ≠ 0) :
    ∃ ρ : ℝ, |ρ| ≤ 1 / 4 ∧ glLength (D.b p) = glLength p.1 + (dp p).re - (dm p).re + ρ := by
  have hR := four_lt_glLength ha (tr257_lt_half hp)
  have hL := hM.len p hp ha
  have hM0 := hM.M_nonneg
  have hτ := abs_nonneg τ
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
  have h1 := hM.rp_far p hp z₀ (by rw [hz₀]; linarith)
  have h2 := hM.rm_far p hp _ (by rw [hre]; linarith)
  refine ⟨(rp p z₀).re - (rm p (z₀ - (R + glTwist p.1 * Complex.I))).re, ?_, by linarith⟩
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

/-- **The condition on the circle `s = R(a)/2 + τ`** from `germ257_MidHyp`. -/
theorem germ257_middle (hN : em257_NormalForm D Δ dp dm rp rm)
    (hM : germ257_MidHyp D τ dp dm rp rm M K) : wide257_Middle D τ := by
  intro p hp ha z hz
  have hR := four_lt_glLength ha (tr257_lt_half hp)
  have hL := hM.len p hp ha
  have hM0 := hM.M_nonneg
  have hτ := abs_nonneg τ
  have hτ1 := le_abs_self τ
  have hτ2 := neg_abs_le τ
  obtain ⟨ρ, hρ, hb⟩ := germ257_len_b hN hM hp ha
  have hρ' := abs_le.1 hρ
  have hd := abs_le.1 (hM.d_re p hp)
  have hzR : z.re < glLength p.1 := hz.2.resolve_left ha
  have hre : (z - (glLength p.1 + glTwist p.1 * Complex.I)).re = z.re - glLength p.1 := by simp
  have hbd := abs_le.1 (hM.rp_bd p hp z hz.1.le)
  have hfarP : K ≤ z.re → |(rp p z).re| ≤ 1 / 8 := hM.rp_far p hp z
  have hbdM : z.re - glLength p.1 ≤ 0 →
      |(rm p (z - (glLength p.1 + glTwist p.1 * Complex.I))).re| ≤ M :=
    fun h => hM.rm_bd p hp _ (show _ ≤ (0 : ℝ) by rw [hre]; exact h)
  have hfarM : z.re - glLength p.1 ≤ -K →
      |(rm p (z - (glLength p.1 + glTwist p.1 * Complex.I))).re| ≤ 1 / 8 :=
    fun h => hM.rm_far p hp _ (by rw [hre]; exact h)
  constructor
  · intro h
    by_cases hw : z.re ≤ glLength p.1 / 2 + Δ
    · have hzP : z ∈ em257_winP p.1 Δ := ⟨hz, Or.inr hw⟩
      rw [hN.Fp_eq p hp z hzP, hb]
      simp only [Complex.add_re]
      by_cases hK : K ≤ z.re
      · have h1 := abs_le.1 (hfarP hK)
        linarith
      · push Not at hK
        linarith
    · push Not at hw
      have h2 := abs_le.1 (hfarM (by linarith))
      rw [wide257_re_of_far hN hp ha hz hw, hb]
      linarith
  · intro h
    by_cases hw : z.re ≤ glLength p.1 / 2 + Δ
    · have hzP : z ∈ em257_winP p.1 Δ := ⟨hz, Or.inr hw⟩
      have h1 := abs_le.1 (hfarP (by linarith))
      rw [hN.Fp_eq p hp z hzP, hb]
      simp only [Complex.add_re]
      linarith
    · push Not at hw
      rw [wide257_re_of_far hN hp ha hz hw, hb]
      by_cases hK : z.re - glLength p.1 ≤ -K
      · have h2 := abs_le.1 (hfarM hK)
        linarith
      · push Not at hK
        have h2 := abs_le.1 (hbdM (by linarith))
        linarith

end Mid

section Thm

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable {D : tr257_Data W} {Δ τ M K : ℝ} {dp dm : ℂ × W → ℂ} {rp rm : ℂ × W → ℂ → ℂ}

/-- **Theorem 2.57 for normal-form families with bounded remainders and long necks**
(HWZ, *Applications of Polyfold Theory I*, Theorem 2.57, `h = 0`): with `lift257_Ext`,
`germ257_MidHyp` and `|τ| + 1 ≤ Δ`, the transition map `Φ` is sc-smooth. -/
theorem memoir_theorem_2_57_germMid_lipNormalForm (hδ : 0 < δ 0)
    (hE : lift257_Ext D Δ dp dm rp rm) (hΔ : |τ| + 1 ≤ Δ)
    (hM : germ257_MidHyp D τ dp dm rp rm M K) : MemoirTheorem257 δ h0 hmono hβ hβ' D :=
  memoir_theorem_2_57_of_wideLifts δ h0 hmono hβ' hβ hδ (wide257_lifts hE hΔ)
    (germ257_middle hE.nf hM)

end Thm

end GWMemoir.Neck.Trans257
