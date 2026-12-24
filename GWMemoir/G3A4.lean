import GWMemoir.G3A3

/-!
# The scalar data of the multisection: existence

With the height `ht` and the weight-one factor `w` of `GWMemoir.G3A2`, a number `H > 1`
(`G3Const`), and `ε = Δ(H + 2)^{1/12} > 0`, where `Δ(τ)` is the discriminant `g3D`, the 24 values
are

  `χ(ht τ) r ± ε ρ(ht τ) w(τ)`,   `r¹² = Δ(τ)`,

`ρ = 0` up to `H` and `1` from `H + 1` on, `χ = 1` up to `H + 3` and `0` from `H + 4` on.  A value
is zero only if `χ¹² Δ(τ) = ε¹² ρ¹² w¹²`; by the size of `Δ` this needs `H + 1 < ht τ ≤ H + 3`, and
there, for the representative with `Re τ = ht τ`, it says `Δ(τ) = Δ(H + 2)`, that is
`τ ∈ (H + 2) + iℤ`.

* `g3Num r`: the data with `rad = r`; `g3Num_exists`, `g3Num_exists'`.
-/

set_option autoImplicit false

open scoped ContDiff Topology ComplexConjugate
open Set Function Filter

noncomputable section

namespace GWMemoir

local notation "SL2" => Matrix.SpecialLinearGroup (Fin 2) ℤ

/-! ## 1. The constants -/

/-- `H` is large enough for the estimates of the discriminant on `Re t ≥ H`. -/
structure G3Const (H : ℝ) : Prop where
  one_lt : 1 < H
  near : ∀ s t : ℂ, H ≤ s.re → H ≤ t.re →
    ‖g3D s - g3D t - (g3q s - g3q t)‖ ≤ 1 / 2 * ‖g3q s - g3q t‖
  der : ∀ t : ℂ, H ≤ t.re → deriv g3Phi (g3q t) ≠ 0
  lower : ∀ t : ℂ, H ≤ t.re → 1 / 2 * ‖g3q t‖ ≤ ‖g3D t‖
  upper : ∀ t : ℂ, H ≤ t.re → ‖g3D t‖ ≤ 2 * ‖g3q t‖

theorem g3Const_exists : ∃ H, G3Const H := by
  obtain ⟨δ, h0, -, hn, hd⟩ := g3Phi_near
  have hlim : Tendsto (fun x : ℝ => Real.exp (-(2 * Real.pi) * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by linarith [Real.pi_pos]))
  obtain ⟨H, hH, hH1⟩ := ((hlim.eventually (gt_mem_nhds h0)).and (eventually_gt_atTop 1)).exists
  have hq : ∀ t : ℂ, H ≤ t.re → ‖g3q t‖ < δ := fun t ht => by
    rw [g3q_norm]
    refine lt_of_le_of_lt (Real.exp_le_exp.2 ?_) hH
    nlinarith [Real.pi_pos]
  have hz : ∀ t : ℂ, H ≤ t.re → ‖g3D t - g3q t‖ ≤ 1 / 2 * ‖g3q t‖ := fun t ht => by
    have := hn (g3q t) 0 (hq t ht) (by simpa using h0)
    simpa [g3Phi_zero, g3D] using this
  refine ⟨H, hH1, fun s t hs ht => hn _ _ (hq s hs) (hq t ht), fun t ht => hd _ (hq t ht),
    fun t ht => ?_, fun t ht => ?_⟩
  · have h1 := norm_sub_norm_le (g3q t) (g3D t)
    rw [norm_sub_rev] at h1
    linarith [hz t ht]
  · have h1 := norm_sub_norm_le (g3D t) (g3q t)
    linarith [hz t ht, norm_nonneg (g3q t)]

/-- `4 e^{-2π(x+1)} < e^{-2πx}`. -/
theorem g3_exp_step {x y : ℝ} (h : x + 1 ≤ y) :
    4 * Real.exp (-(2 * Real.pi) * y) < Real.exp (-(2 * Real.pi) * x) := by
  have h1 : Real.exp (-(2 * Real.pi) * x) =
      Real.exp (2 * Real.pi * (y - x)) * Real.exp (-(2 * Real.pi) * y) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : 4 < Real.exp (2 * Real.pi * (y - x)) := by
    have := Real.add_one_le_exp (2 * Real.pi * (y - x))
    nlinarith [Real.pi_gt_three]
  rw [h1]
  exact mul_lt_mul_of_pos_right h2 (Real.exp_pos _)

section

variable {H : ℝ} (hH : G3Const H)

/-- The shape `H + 2`. -/
def g3ts : G1ybSh := ⟨((H + 2 : ℝ) : ℂ), by
  rw [Complex.ofReal_re]; linarith [hH.one_lt]⟩

theorem g3ts_re : (g3ts hH).1.re = H + 2 := Complex.ofReal_re _

include hH in
theorem g3eps_exists : ∃ e : ℝ, 0 < e ∧ ((e : ℂ)) ^ 12 = g3D ((H + 2 : ℝ) : ℂ) := by
  have h1 := hH.one_lt
  have hp : 0 < ((H + 2 : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; linarith
  have hq : g3q ((H + 2 : ℝ) : ℂ) = (Real.exp (-(2 * Real.pi) * (H + 2)) : ℝ) := by
    rw [g3q]; push_cast; rfl
  obtain ⟨y, hy, hy'⟩ := g3Phi_ofReal (Real.exp_pos (-(2 * Real.pi) * (H + 2))).le
    (Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos]))
  have e : g3D ((H + 2 : ℝ) : ℂ) = y := by rw [g3D, hq, hy']
  have hy0 : 0 < y := lt_of_le_of_ne hy fun h => g3D_ne_zero hp (by rw [e, ← h]; simp)
  refine ⟨y ^ ((12 : ℕ) : ℝ)⁻¹, Real.rpow_pos_of_pos hy0 _, ?_⟩
  rw [e, ← Complex.ofReal_pow, Real.rpow_inv_natCast_pow hy (by norm_num)]

/-- `ε = Δ(H + 2)^{1/12}`. -/
def g3eps : ℝ := (g3eps_exists hH).choose

theorem g3eps_pos : 0 < g3eps hH := (g3eps_exists hH).choose_spec.1

theorem g3eps_pow : ((g3eps hH : ℝ) : ℂ) ^ 12 = g3D (g3ts hH).1 :=
  (g3eps_exists hH).choose_spec.2

/-! ## 2. The zeros -/

/-- The cut-off `χ`: `1` up to `H + 3`, `0` from `H + 4` on. -/
def g3dn (H x : ℝ) : ℝ := 1 - g3up (H + 3) x

theorem g3dn_one {H x : ℝ} (h : x ≤ H + 3) : g3dn H x = 1 := by rw [g3dn, g3up_zero h, sub_zero]
theorem g3dn_zero {H x : ℝ} (h : H + 4 ≤ x) : g3dn H x = 0 := by
  rw [g3dn, g3up_one (by linarith), sub_self]
theorem g3dn_nonneg (H x : ℝ) : 0 ≤ g3dn H x := sub_nonneg.2 (g3up_le_one _ _)
theorem g3dn_le_one (H x : ℝ) : g3dn H x ≤ 1 := sub_le_self _ (g3up_nonneg _ _)
theorem g3dn_contDiff (H : ℝ) : ContDiff ℝ ∞ (g3dn H) := contDiff_const.sub (g3up_contDiff _)

/-- **The equation of the zeros** for `Re t > 1`. -/
theorem g3_zero_eq {t : ℂ} (ht : 0 < t.re)
    (h : (g3dn H t.re : ℂ) ^ 12 * g3D t = ((g3eps hH : ℂ) * g3up H t.re) ^ 12) :
    ∃ k : ℤ, t = (g3ts hH).1 + k * Complex.I := by
  have hs := g3ts_re hH
  have hD := g3D_ne_zero ht
  have hn := congrArg norm h
  rw [mul_pow, g3eps_pow] at hn
  simp only [norm_mul, norm_pow, Complex.norm_real] at hn
  rw [Real.norm_of_nonneg (g3dn_nonneg _ _), Real.norm_of_nonneg (g3up_nonneg _ _)] at hn
  have hl := hH.lower (g3ts hH).1 (by linarith)
  have hu := hH.upper (g3ts hH).1 (by linarith)
  rw [g3q_norm, hs] at hl hu
  rcases le_or_gt t.re H with h1 | h1
  · rw [g3dn_one (by linarith), g3up_zero h1] at h
    simp at h
    exact absurd h hD
  have hl' := hH.lower t h1.le
  have hu' := hH.upper t h1.le
  rw [g3q_norm] at hl' hu'
  rcases le_or_gt t.re (H + 1) with h2 | h2
  · exfalso
    rw [g3dn_one (by linarith), one_pow, one_mul] at hn
    have h3 : ‖g3D (g3ts hH).1‖ * g3up H t.re ^ 12 ≤ ‖g3D (g3ts hH).1‖ :=
      mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (g3up_nonneg _ _) (g3up_le_one _ _))
    have := g3_exp_step (x := t.re) (y := H + 2) (by linarith)
    linarith
  rcases le_or_gt t.re (H + 3) with h3 | h3
  · rw [g3dn_one h3, g3up_one h2.le] at h
    simp only [Complex.ofReal_one, one_pow, one_mul, mul_one, g3eps_pow] at h
    have h4 := hH.near t (g3ts hH).1 h1.le (by linarith)
    rw [h, sub_self, zero_sub, norm_neg] at h4
    have h5 : ‖g3q t - g3q (g3ts hH).1‖ = 0 := by
      linarith [norm_nonneg (g3q t - g3q (g3ts hH).1)]
    have h6 := sub_eq_zero.1 (norm_eq_zero.1 h5)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h6
    refine ⟨-n, ?_⟩
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    refine mul_left_cancel₀ hpi ?_
    push_cast
    linear_combination -hn
  · exfalso
    rw [g3up_one h2.le, one_pow, mul_one] at hn
    have h4 : g3dn H t.re ^ 12 * ‖g3D t‖ ≤ ‖g3D t‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (g3dn_nonneg _ _) (g3dn_le_one _ _))
    have := g3_exp_step (x := H + 2) (y := t.re) (by linarith)
    linarith

/-! ## 3. The 24 values -/

/-- `χ(ht) Δ^{1/12}`. -/
def g3a (H : ℝ) (t : ℂ) : ℂ := g3dn H (g3ht t) * g3D t ^ (((12 : ℕ) : ℂ)⁻¹)

/-- `ε ρ(ht) w`. -/
def g3b (t : ℂ) : ℂ := (g3eps hH : ℂ) * g3up H (g3ht t) * g3w t

/-- **The 24 values.** -/
def g3br (τ : G1ybSh) : Fin 24 → ℂ := g3vals (g3a H τ.1) (g3b hH τ.1)

theorem g3a_pow (H : ℝ) (t : ℂ) : g3a H t ^ 12 = (g3dn H (g3ht t) : ℂ) ^ 12 * g3D t := by
  rw [g3a, mul_pow, Complex.cpow_nat_inv_pow _ (by norm_num)]

theorem g3b_sq (t : ℂ) :
    g3b hH t ^ 2 = ((g3eps hH : ℂ) * g3up H (g3ht t)) ^ 2 * g3w t ^ 2 := mul_pow _ _ _

theorem g3br_smul (A : SL2) (τ : G1ybSh) : ∃ π : Equiv.Perm (Fin 24), ∀ l,
    g3br hH (A • τ) (π l) = (g1yb_c A τ)⁻¹ * g3br hH τ l := by
  obtain ⟨π, hπ⟩ := g3vals_perm (a := (g1yb_c A τ)⁻¹ * g3a H τ.1) (a' := g3a H (A • τ).1)
    (b := (g1yb_c A τ)⁻¹ * g3b hH τ.1) (b' := g3b hH (A • τ).1)
    (by rw [g3a_pow, mul_pow, g3a_pow, g3ht_smul, g3D_smul]; ring)
    (by rw [g3b_sq, mul_pow (g1yb_c A τ)⁻¹, g3b_sq, g3ht_smul, g3w_smul]; ring)
  exact ⟨π, fun l => (hπ l).trans (g3vals_smul _ _ _ _)⟩

theorem g3vals_contDiffOn {V : Set ℂ} {a b : ℂ → ℂ} (ha : ContDiffOn ℝ ∞ a V)
    (hb : ContDiffOn ℝ ∞ b V) (l : Fin 24) : ContDiffOn ℝ ∞ (fun t => g3vals (a t) (b t) l) V := by
  unfold g3vals
  split_ifs
  · exact (contDiffOn_const.mul ha).add hb
  · exact (contDiffOn_const.mul ha).add hb.neg

/-- A smooth choice of `±g3b` near a point. -/
theorem g3b_local {t₀ : ℂ} (h0 : 0 < t₀.re) : ∃ (V : Set ℂ) (g : ℂ → ℂ), IsOpen V ∧ t₀ ∈ V ∧
    ContDiffOn ℝ ∞ g V ∧ ∀ t ∈ V, g3b hH t ^ 2 = g t ^ 2 := by
  by_cases h : g3Hi t₀
  · obtain ⟨B, hB⟩ := h
    obtain ⟨V, hV, hVo, hm⟩ := eventually_nhds_iff.1 (g3_high h0 hB)
    refine ⟨V, fun t => (g3eps hH : ℂ) * g3up H (g3ht t) * (g1yb_den B t)⁻¹, hVo, hm,
      fun t ht => ?_, fun t ht => ?_⟩
    · have h1 : ContDiffAt ℝ ∞ (fun t => ((g3up H (g3ht t) : ℝ) : ℂ)) t :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp t
          (g3cut_smooth (g3up_contDiff H) hH.one_lt (fun x hx => g3up_zero hx) (hV t ht).1)
      exact ((contDiffAt_const.mul h1).mul (g3c_contDiffAt B (hV t ht).1)).contDiffWithinAt
    · rw [g3b_sq, (hV t ht).2.2]; ring
  · obtain ⟨V, hV, hVo, hm⟩ := eventually_nhds_iff.1 (g3_low h0 h hH.one_lt)
    refine ⟨V, fun _ => 0, hVo, hm, contDiffOn_const, fun t ht => ?_⟩
    rw [g3b_sq, g3up_zero (hV t ht).le]; simp

theorem g3br_smooth (τ₀ : G1ybSh) : ∃ (V : Set ℂ) (g : Fin 24 → ℂ → ℂ), IsOpen V ∧ τ₀.1 ∈ V ∧
    (∀ l, ContDiffOn ℝ ∞ (g l) V) ∧
      ∀ τ : G1ybSh, τ.1 ∈ V → ∃ π : Equiv.Perm (Fin 24), ∀ l, g3br hH τ (π l) = g l τ.1 := by
  obtain ⟨V, r, hV, hm, hp, hr, hr', -⟩ := g3D_local_root τ₀.2
  obtain ⟨W, b, hW, hm', hb, hb'⟩ := g3b_local hH τ₀.2
  refine ⟨V ∩ W, fun l t => g3vals (g3dn H (g3ht t) * r t) (b t) l, hV.inter hW, ⟨hm, hm'⟩,
    fun l => g3vals_contDiffOn (fun t ht => ?_) (hb.mono inter_subset_right) l, fun τ hτ => ?_⟩
  · have h1 : ContDiffAt ℝ ∞ (fun t => ((g3dn H (g3ht t) : ℝ) : ℂ)) t :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp t
        (g3cut_smooth (k := H + 3) (g3dn_contDiff H) (by linarith [hH.one_lt])
          (fun x hx => g3dn_one hx) (hp t ht.1))
    exact h1.contDiffWithinAt.mul ((hr t ht.1).mono inter_subset_left)
  · exact g3vals_perm (by rw [g3a_pow, mul_pow, hr' _ hτ.1]) (hb' _ hτ.2)

theorem g3br_cusp (τ : G1ybSh) (h : H + 4 ≤ τ.1.re) : ∃ π : Equiv.Perm (Fin 24), ∀ l,
    g3br hH τ (π l) = if l.1 < 12 then (g3eps hH : ℂ) else -(g3eps hH : ℂ) := by
  have h1 := hH.one_lt
  obtain ⟨e1, e2⟩ := g3ht_re (t := τ.1) (by linarith)
  obtain ⟨π, hπ⟩ := g3vals_perm (a := 0) (a' := g3a H τ.1) (b := (g3eps hH : ℂ)) (b' := g3b hH τ.1)
    (by rw [g3a_pow, e1, g3dn_zero h]; simp)
    (by rw [g3b_sq, e1, e2, g3up_one (by linarith)]; simp)
  exact ⟨π, fun l => (hπ l).trans (g3vals_zero_left _ l)⟩

/-- `(1 0; k 1)`, which acts by `τ ↦ τ - k i`. -/
def g3Tk (k : ℤ) : SL2 := ⟨!![1, 0; k, 1], by simp [Matrix.det_fin_two_of]⟩

theorem g3Tk_smul (k : ℤ) (τ : G1ybSh) : (g3Tk k • τ).1 = τ.1 - k * Complex.I := by
  rw [g1yb_act_val]
  simp [g1yb_actC, g1yb_den, g3Tk]

/-- At `τs` the numbers `a¹²`, `b²` are `Δ(τs)` and `ε²`. -/
theorem g3ab_ts : g3a H (g3ts hH).1 ^ 12 = g3D (g3ts hH).1 ∧
    g3b hH (g3ts hH).1 ^ 2 = (g3eps hH : ℂ) ^ 2 := by
  have h1 := hH.one_lt
  have hs := g3ts_re hH
  obtain ⟨e1, e2⟩ := g3ht_re (t := (g3ts hH).1) (by linarith)
  constructor
  · rw [g3a_pow, e1, g3dn_one (by linarith)]; simp
  · rw [g3b_sq, e1, e2, g3up_one (by linarith)]; simp

theorem g3br_card : (Finset.univ.filter fun l => g3br hH (g3ts hH) l = 0).card = 2 := by
  obtain ⟨e1, e2⟩ := g3ab_ts hH
  refine g3vals_card (fun h => g3D_ne_zero (g3ts hH).2 ?_) ?_
  · rw [← e1, h, zero_pow (by norm_num)]
  · rw [e1, show g3b hH (g3ts hH).1 ^ 12 = (g3b hH (g3ts hH).1 ^ 2) ^ 6 by ring, e2, ← g3eps_pow]
    ring

theorem g3br_zero (τ : G1ybSh) :
    (∃ l, g3br hH τ l = 0) ↔ ∃ A : SL2, A • g3ts hH = τ := by
  constructor
  · rintro ⟨l, hl⟩
    have h1 : g3a H τ.1 ^ 12 = (g3b hH τ.1 ^ 2) ^ 6 := (g3vals_eq_zero hl).trans (by ring)
    rw [g3a_pow, g3b_sq] at h1
    by_cases h : g3Hi τ.1
    · obtain ⟨B, hB⟩ := h
      rw [g3m_eq] at hB
      obtain ⟨e1, e2⟩ := g3ht_re hB
      rw [g3ht_smul] at e1
      have h2 : (g3dn H (B • τ).1.re : ℂ) ^ 12 * g3D (B • τ).1 =
          ((g3eps hH : ℂ) * g3up H (B • τ).1.re) ^ 12 := by
        rw [g3w_smul, mul_pow] at e2
        rw [e1] at h1
        have h3 : g1yb_c B τ ≠ 0 := g1yb_c_ne B τ
        have h4 : g3w τ.1 ^ 2 = g1yb_c B τ ^ 2 := by
          field_simp at e2; exact e2
        rw [g3D_smul, mul_left_comm, h1, h4]
        field_simp
      obtain ⟨k, hk⟩ := g3_zero_eq hH (B • τ).2 h2
      refine ⟨B⁻¹ * g3Tk (-k), ?_⟩
      rw [mul_smul, inv_smul_eq_iff]
      refine G1ybSh.ext ?_
      rw [g3Tk_smul, hk]; push_cast; ring
    · obtain ⟨e1, e2⟩ := g3ht_not h
      have h2 := hH.one_lt
      rw [e1, e2, g3dn_one (by linarith)] at h1
      simp at h1
      exact absurd h1 (g3D_ne_zero τ.2)
  · rintro ⟨A, rfl⟩
    have h1 : (Finset.univ.filter fun l => g3br hH (g3ts hH) l = 0).Nonempty :=
      Finset.card_pos.1 (by rw [g3br_card]; norm_num)
    obtain ⟨l, hl⟩ := h1
    obtain ⟨π, hπ⟩ := g3br_smul hH A (g3ts hH)
    exact ⟨π l, by rw [hπ, (Finset.mem_filter.1 hl).2, mul_zero]⟩

theorem g3ts_stab (A : SL2) (h : A • g3ts hH = g3ts hH) : A = 1 ∨ A = -1 := by
  have h1 := hH.one_lt
  have hs := g3ts_re hH
  obtain ⟨hq, hp⟩ := g3_q_zero (A := A) (τ := g3ts hH) (by linarith) (by rw [h]; linarith)
  have h2 := g1yb_c_tau A (g3ts hH)
  rw [h, g1yb_c, g1yb_den, hq] at h2
  have h3 := congrArg Complex.im h2
  have h4 : (g3ts hH).1.im = 0 := Complex.ofReal_im _
  have hr : A.1 1 0 = 0 := by
    rcases hp with ⟨hp, -⟩ | ⟨hp, -⟩ <;> rw [hp] at h3 <;> simp [h4] at h3 <;>
      exact_mod_cast h3.symm
  rcases hp with ⟨hp, hs'⟩ | ⟨hp, hs'⟩
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hp, hs', hq, hr]
  · right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hp, hs', hq, hr]

theorem g3br_deriv : ∃ (V : Set ℂ) (g : Fin 24 → ℂ → ℂ), IsOpen V ∧ (g3ts hH).1 ∈ V ∧
    (∀ l, ContDiffOn ℝ ∞ (g l) V) ∧
      (∀ τ : G1ybSh, τ.1 ∈ V → ∃ π : Equiv.Perm (Fin 24), ∀ l, g3br hH τ (π l) = g l τ.1) ∧
        ∀ l, g l (g3ts hH).1 = 0 → ∃ d : ℂ, d ≠ 0 ∧ HasDerivAt (g l) d (g3ts hH).1 := by
  have h1 := hH.one_lt
  have hs := g3ts_re hH
  obtain ⟨V, r, hV, hm, hp, hr, hr', hd⟩ := g3D_local_root (g3ts hH).2
  refine ⟨V ∩ {t | H + 1 < t.re ∧ t.re < H + 3}, fun l t => g3vals (r t) (g3eps hH) l,
    hV.inter ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)),
    ⟨hm, by rw [mem_ofPred_eq, hs]; constructor <;> linarith⟩,
    fun l => g3vals_contDiffOn (hr.mono inter_subset_left) contDiffOn_const l,
    fun τ hτ => ?_, fun l _ => ?_⟩
  · have h2 : H + 1 < τ.1.re := hτ.2.1
    have h3 : τ.1.re < H + 3 := hτ.2.2
    obtain ⟨e1, e2⟩ := g3ht_re (t := τ.1) (by linarith)
    refine g3vals_perm ?_ ?_
    · rw [g3a_pow, e1, g3dn_one h3.le, hr' _ hτ.1]; simp
    · rw [g3b_sq, e1, e2, g3up_one h2.le]; simp
  · have hD := g3D_ne_zero (g3ts hH).2
    refine ⟨g3om ^ l.1 * (r (g3ts hH).1 / (12 * g3D (g3ts hH).1) *
      (deriv g3Phi (g3q (g3ts hH).1) * (-(2 * Real.pi) * g3q (g3ts hH).1))), ?_, ?_⟩
    rotate_left
    · unfold g3vals
      exact (hd.const_mul _).add_const _
    · have hr0 : r (g3ts hH).1 ≠ 0 := fun h => hD (by
        rw [← hr' _ hm, h, zero_pow (by norm_num)])
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      refine mul_ne_zero (pow_ne_zero _ g3om_ne) (mul_ne_zero (div_ne_zero hr0
        (mul_ne_zero (by norm_num) hD)) (mul_ne_zero (hH.der _ (by linarith))
          (mul_ne_zero (neg_ne_zero.2 (mul_ne_zero two_ne_zero hpi)) (Complex.exp_ne_zero _))))

/-! ## 4. The data -/

/-- **The data for given `r` and `H`.** -/
def g3NumOf (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) : G3Num where
  br := g3br hH
  br_smul := g3br_smul hH
  br_smooth := g3br_smooth hH
  h₀ := H + 4
  h₀_pos := by linarith [hH.one_lt]
  ε := g3eps hH
  ε_pos := g3eps_pos hH
  br_cusp := g3br_cusp hH
  τs := g3ts hH
  br_zero := g3br_zero hH
  τs_stab := g3ts_stab hH
  br_card := g3br_card hH
  br_deriv := g3br_deriv hH
  kap := g3kap r H
  kap_smul := g3kap_smul r H
  kap_smooth := ⟨g3K r H, fun _ hz => (g3K_contDiffAt hr hH.one_lt hz).contDiffWithinAt,
    g3kap_pt r H⟩
  kap_nonneg := g3kap_nonneg r H
  kap_pos τ := one_pos.trans_le (g3kap_zero hr τ)
  rad := r
  rad_pos := hr
  rad_lt := hr'
  bump := g3bump r
  bump_smooth := g3bump_contDiff r
  bump_supp _ h := g3bump_supp hr h
  kap_cusp _ h _ h1 h2 := g3kap_cusp hr hr' hH.one_lt (by linarith) h1 h2

end

/-- A number `H` for the estimates. -/
def g3NumH : ℝ := g3Const_exists.choose

theorem g3NumH_spec : G3Const g3NumH := g3Const_exists.choose_spec

/-- **The scalar data of the multisection**, with the radius `r` of the bump function. -/
def g3Num (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) : G3Num := g3NumOf g3NumH_spec r hr hr'

section

variable (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4)

theorem g3Num_rad : (g3Num r hr hr').rad = r := rfl
theorem g3Num_bump : (g3Num r hr hr').bump = g3bump r := rfl
theorem g3Num_bump_zero : (g3Num r hr hr').bump 0 = 1 := g3bump_zero hr
theorem g3Num_bump_nonneg (t : ℝ) : 0 ≤ (g3Num r hr hr').bump t := g3bsq_nonneg _ _
theorem g3Num_bump_le_one (t : ℝ) : (g3Num r hr hr').bump t ≤ 1 := g3bsq_le_one _ _
theorem g3Num_h₀ : (g3Num r hr hr').h₀ = g3NumH + 4 := rfl
theorem g3Num_one_lt_h₀ : 1 < (g3Num r hr hr').h₀ := by
  rw [g3Num_h₀]; linarith [g3NumH_spec.one_lt]
theorem g3Num_τs : (g3Num r hr hr').τs.1 = ((g3NumH + 2 : ℝ) : ℂ) := rfl
theorem g3Num_kap_zero (τ : G1ybSh) : 1 ≤ (g3Num r hr hr').kap τ 0 := g3kap_zero hr τ
theorem g3Num_kap_le_one (τ : G1ybSh) (x : UnitAddCircle × UnitAddCircle) :
    (g3Num r hr hr').kap τ x ≤ 1 := g3kap_le_one hr hr' g3NumH_spec.one_lt τ x
/-- The 24 values are `ωʲ a ± b`. -/
theorem g3Num_br (τ : G1ybSh) :
    (g3Num r hr hr').br τ = g3vals (g3a g3NumH τ.1) (g3b g3NumH_spec τ.1) := rfl

end

/-- **The scalar data of the multisection exist, with a prescribed radius of the bump function.** -/
theorem g3Num_exists (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) :
    ∃ N : G3Num, N.rad = r ∧ (N.bump 0 > 0) :=
  ⟨g3Num r hr hr', rfl, by rw [g3Num_bump_zero]; exact one_pos⟩

/-- The same with more properties: the bump function has values in `[0, 1]`, is `1` near `0`, the
cut-offs are at most `1` and at least `1` at the marked point, `τs` is real, and
`1 < τs + 2 = h₀`. -/
theorem g3Num_exists' (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) :
    ∃ N : G3Num, N.rad = r ∧ N.bump 0 = 1 ∧ (∀ t, 0 ≤ N.bump t ∧ N.bump t ≤ 1) ∧
      (∀ t, t ^ 2 ≤ r ^ 2 / 2 → N.bump t = 1) ∧ (∀ τ x, N.kap τ x ≤ 1) ∧ (∀ τ, N.kap τ 0 = 1) ∧
        N.τs.1.im = 0 ∧ 1 < N.τs.1.re ∧ N.τs.1.re + 2 = N.h₀ :=
  ⟨g3Num r hr hr', rfl, g3bump_zero hr, fun t => ⟨g3bsq_nonneg _ _, g3bsq_le_one _ _⟩,
    fun _ h => g3bump_one hr h, g3Num_kap_le_one r hr hr',
    fun τ => le_antisymm (g3Num_kap_le_one r hr hr' τ 0) (g3Num_kap_zero r hr hr' τ),
    by rw [g3Num_τs, Complex.ofReal_im],
    by rw [g3Num_τs, Complex.ofReal_re]; linarith [g3NumH_spec.one_lt],
    by rw [g3Num_τs, Complex.ofReal_re, g3Num_h₀]; ring⟩

end GWMemoir
