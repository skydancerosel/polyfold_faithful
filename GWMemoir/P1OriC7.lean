import GWMemoir.P1Cls4

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`: the ghost coordinates of the corners over
`a₁ = 0` with `|a₂|` away from `0` lie in a compact set off `{0, 1}`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9) and
§3.1 (the corner charts and the charts at `D₁₂₃`).

A corner normal form of type `01` with gluing parameter `a₂` is a normal form at `D₁₂₃` with the
cross-ratio `κ_m(c(a₂))` (`GWMemoir.p1cls_C01_T`), `c(a) = nodeSa_c a`,
`|c(a)| = e^{-2π(R(a) + 2)}` with `R(a) = e^{1/|a|} - e`.  For `ρ ≤ |a| < 1/2` this gives
`c_ρ ≤ |c(a)| < 1/20`, `c_ρ = e^{-2π(e^{1/ρ} - e + 2)}`; the three maps `κ₀`, `κ_s`, `κ₂` are
continuous on the closed annulus `c_ρ ≤ |c| ≤ 1/20` and take no value `0` or `1` there
(`p1cm0_lam_one`, `p1cm_lam_one`, `p1cm2_lam_inv`).  So the union `p1orieK ρ` of their images
is a compact set off `{0, 1}` holding every `κ_m(c(a))`, `ρ ≤ |a| < 1/2`, `a ≠ 0`.

## Main results

* `p1orieCLo ρ`, `p1orieCAnn ρ`, `p1orieKap m`, `p1orieK ρ`;
* **`p1orieK_compact`**, **`p1orieK_zero`**, **`p1orieK_one`**: `p1orieK ρ` is compact and
  misses `0`, `1`;
* **`p1orieK_mem`**: `κ_m(c(a)) ∈ p1orieK ρ` for `a ≠ 0`, `ρ ≤ |a| < 1/2`.
-/

set_option linter.unusedSectionVars false

open Set Function Metric

noncomputable section

namespace GWMemoir

open Neck (glLength)

/-- The lower bound `c_ρ = e^{-2π(e^{1/ρ} - e + 2)}` of `|c(a)|` for `|a| ≥ ρ`. -/
def p1orieCLo (ρ : ℝ) : ℝ := Real.exp (-2 * Real.pi * (Real.exp ρ⁻¹ - Real.exp 1 + 2))

lemma p1orieCLo_pos (ρ : ℝ) : 0 < p1orieCLo ρ := Real.exp_pos _

/-- The closed annulus `c_ρ ≤ |c| ≤ 1/20`. -/
def p1orieCAnn (ρ : ℝ) : Set ℂ := {c | p1orieCLo ρ ≤ ‖c‖ ∧ ‖c‖ ≤ 1 / 20}

/-- The ghost coordinate `κ_m` as a function of `c`. -/
def p1orieKap : Fin 3 → ℂ → ℂ
  | 0, c => p1cmKap0 c
  | 1, c => p1cmKap c
  | 2, c => p1cmKap2 c

lemma p1orieKap_eq (m : Fin 3) (a : ℂ) : p1clsKap m a = p1orieKap m (nodeSa_c a) := by
  fin_cases m <;> rfl

/-- **The compact set of ghost coordinates**: the images of the annulus under `κ₀, κ_s, κ₂`. -/
def p1orieK (ρ : ℝ) : Set ℂ := ⋃ m : Fin 3, p1orieKap m '' p1orieCAnn ρ

lemma p1orieCAnn_compact (ρ : ℝ) : IsCompact (p1orieCAnn ρ) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1 / 20)).subset fun c hc => ?_
    rw [mem_closedBall, dist_zero_right]; exact hc.2

lemma p1orieCAnn_ne_zero {ρ : ℝ} {c : ℂ} (hc : c ∈ p1orieCAnn ρ) : c ≠ 0 := by
  rintro rfl
  have := hc.1
  rw [norm_zero] at this
  exact absurd this (not_le.2 (p1orieCLo_pos ρ))

lemma p1orieCAnn_lt {ρ : ℝ} {c : ℂ} (hc : c ∈ p1orieCAnn ρ) : ‖c‖ < 1 / 4 :=
  hc.2.trans_lt (by norm_num)

lemma p1orie_one_add_I_ne {c : ℂ} (hc : ‖c‖ < 1) : 1 + Complex.I * c ≠ 0 := by
  intro e
  have h : Complex.I * c = -1 := by linear_combination e
  have hn := congrArg norm h
  rw [norm_mul, Complex.norm_I, one_mul, norm_neg, norm_one] at hn
  linarith

lemma p1orieKap_continuousOn (ρ : ℝ) (m : Fin 3) :
    ContinuousOn (p1orieKap m) (p1orieCAnn ρ) := by
  have hden : ∀ c ∈ p1orieCAnn ρ, 1 + Complex.I * c ≠ 0 := fun c hc =>
    p1orie_one_add_I_ne ((p1orieCAnn_lt hc).trans (by norm_num))
  have hI : (1 + Complex.I) ≠ 0 := by
    intro e
    have := congrArg Complex.re e
    simp at this
  fin_cases m
  · change ContinuousOn (fun c : ℂ => (1 + Complex.I * c) / ((1 + Complex.I) * c)) _
    refine (continuous_const.add (continuous_const.mul continuous_id)).continuousOn.div
      (continuous_const.mul continuous_id).continuousOn fun c hc => ?_
    exact mul_ne_zero hI (p1orieCAnn_ne_zero hc)
  · change ContinuousOn (fun c : ℂ => (1 - c) / (1 + Complex.I * c)) _
    exact (continuous_const.sub continuous_id).continuousOn.div
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn hden
  · change ContinuousOn (fun c : ℂ => (1 + Complex.I) * c / (1 + Complex.I * c)) _
    exact (continuous_const.mul continuous_id).continuousOn.div
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn hden

/-- **`p1orieK ρ` is compact.** -/
theorem p1orieK_compact (ρ : ℝ) : IsCompact (p1orieK ρ) :=
  isCompact_iUnion fun m => (p1orieCAnn_compact ρ).image_of_continuousOn
    (p1orieKap_continuousOn ρ m)

/-- On the annulus `κ_m(c)` is a cross-ratio taken by some chart at `D₁₂₃`. -/
lemma p1orieKap_lam {ρ : ℝ} (m : Fin 3) {c : ℂ} (hc : c ∈ p1orieCAnn ρ) :
    ∃ l, P1TripLam l (p1orieKap m c) := by
  have hc0 := p1orieCAnn_ne_zero hc
  have hc4 := p1orieCAnn_lt hc
  fin_cases m
  · exact ⟨1, p1cm0_lam_one hc0 hc4⟩
  · exact ⟨1, p1cm_lam_one hc0 hc4⟩
  · exact ⟨_, p1cm2_lam_inv hc0 hc4⟩

/-- **`0 ∉ p1orieK ρ`.** -/
theorem p1orieK_zero (ρ : ℝ) : (0 : ℂ) ∉ p1orieK ρ := by
  intro h
  obtain ⟨m, hm⟩ := mem_iUnion.1 h
  obtain ⟨c, hc, e⟩ := hm
  obtain ⟨l, hl⟩ := p1orieKap_lam m hc
  exact hl.1 e

/-- **`1 ∉ p1orieK ρ`.** -/
theorem p1orieK_one (ρ : ℝ) : (1 : ℂ) ∉ p1orieK ρ := by
  intro h
  obtain ⟨m, hm⟩ := mem_iUnion.1 h
  obtain ⟨c, hc, e⟩ := hm
  obtain ⟨l, hl⟩ := p1orieKap_lam m hc
  exact hl.2.1 e

/-- `|c(a)| ≥ c_ρ` for `|a| ≥ ρ > 0`. -/
lemma p1orie_norm_c_ge {ρ : ℝ} (hρ : 0 < ρ) {a : ℂ} (ha : ρ ≤ ‖a‖) :
    p1orieCLo ρ ≤ ‖nodeSa_c a‖ := by
  rw [nodeSa_norm_c, p1orieCLo]
  refine Real.exp_le_exp.2 ?_
  have hR : glLength a ≤ Real.exp ρ⁻¹ - Real.exp 1 := by
    change Real.exp ‖a‖⁻¹ - Real.exp 1 ≤ _
    have : ‖a‖⁻¹ ≤ ρ⁻¹ := inv_anti₀ hρ ha
    linarith [Real.exp_le_exp.2 this]
  have hπ := Real.pi_pos
  nlinarith

/-- **`κ_m(c(a)) ∈ p1orieK ρ`** for `a ≠ 0`, `ρ ≤ |a| < 1/2`. -/
theorem p1orieK_mem {ρ : ℝ} (hρ : 0 < ρ) (m : Fin 3) {a : ℂ} (h0 : a ≠ 0) (ha : ρ ≤ ‖a‖)
    (ha2 : ‖a‖ < 1 / 2) : p1clsKap m a ∈ p1orieK ρ := by
  rw [p1orieKap_eq]
  exact mem_iUnion.2 ⟨m, nodeSa_c a, ⟨p1orie_norm_c_ge hρ ha, (p1cm_c_lt20 h0 ha2).le⟩, rfl⟩

/-- **Witness** for `p1orieK_mem`: `a = 1/4` has `1/8 ≤ |a| < 1/2`, and `p1orieK (1/8)` is
nonempty. -/
theorem p1orieK_witness : ((1 / 4 : ℂ)) ≠ 0 ∧ (1 / 8 : ℝ) ≤ ‖((1 / 4 : ℂ))‖ ∧
    ‖((1 / 4 : ℂ))‖ < 1 / 2 ∧ (p1orieK (1 / 8)).Nonempty := by
  have hn : ‖((1 / 4 : ℂ))‖ = 1 / 4 := by
    rw [norm_div, norm_one, Complex.norm_ofNat]
  have h0 : ((1 / 4 : ℂ)) ≠ 0 := by norm_num
  refine ⟨h0, by rw [hn]; norm_num, by rw [hn]; norm_num, ⟨_, p1orieK_mem
    (by norm_num) 0 h0 (by rw [hn]; norm_num) (by rw [hn]; norm_num)⟩⟩

end GWMemoir
