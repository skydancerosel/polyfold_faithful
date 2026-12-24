import GWMemoir.G3A1

/-!
# The height of a shape

For a shape `τ` with a representative `B τ` of real part larger than `1`, that real part and the
number `c(B, τ)²` do not depend on `B` (`g3_uniq`).  They are the height `g3ht τ` and `(g3w τ)²`;
for the other shapes `g3ht = 1` and `g3w = 0`.

* `g3ht_smul`, `g3w_smul`: `g3ht (A τ) = g3ht τ`, `g3w(A τ)² = c(A, τ)⁻² g3w(τ)²`.
* `g3_high`: near a shape with such a `B`, `g3ht = Re(B t)` and `g3w² = c(B, t)²`, smooth functions.
* `g3_low`: near a shape with no such `B`, `g3ht < h`, for every `h > 1`.
* `g3cut_smooth`: a smooth function of the height which is constant on `(-∞, h]`, `h > 1`, is
  smooth.
-/

set_option autoImplicit false

open scoped ContDiff Topology ComplexConjugate
open Set Function Filter

noncomputable section

namespace GWMemoir

local notation "SL2" => Matrix.SpecialLinearGroup (Fin 2) ℤ

/-! ## 1. The real part of `B t` -/

/-- `Re (B t) = |p + q i t|⁻² Re t`, as a function on `ℂ`. -/
def g3m (B : SL2) (t : ℂ) : ℝ := ‖(g1yb_den B t)⁻¹‖ ^ 2 * t.re

theorem g3m_eq (B : SL2) (τ : G1ybSh) : g3m B τ.1 = (B • τ).1.re := (g1yb_act_re B τ).symm

theorem g3c_contDiffAt (B : SL2) {t : ℂ} (h : 0 < t.re) :
    ContDiffAt ℝ ∞ (fun t => (g1yb_den B t)⁻¹) t :=
  ((g1yb_c_contDiffOn B (n := ∞)).contDiffAt (g1yb_isOpen_half.mem_nhds h)).restrict_scalars ℝ

theorem g3m_contDiffAt (B : SL2) {t : ℂ} (h : 0 < t.re) : ContDiffAt ℝ ∞ (g3m B) t :=
  ((g3c_contDiffAt B h).norm_sq ℝ).mul Complex.reCLM.contDiff.contDiffAt

/-- An element `A` with `Re τ > 1` and `Re (A τ) > 1` is `±(1 0; k 1)`. -/
theorem g3_q_zero {A : SL2} {τ : G1ybSh} (h : 1 < τ.1.re) (h' : 1 < (A • τ).1.re) :
    A.1 0 1 = 0 ∧ (A.1 0 0 = 1 ∧ A.1 1 1 = 1 ∨ A.1 0 0 = -1 ∧ A.1 1 1 = -1) := by
  have hq : A.1 0 1 = 0 := by
    by_contra hq
    rw [g1yb_act_re, g1yb_c, norm_inv, inv_pow, inv_mul_eq_div, one_lt_div (by
      have := g1yb_den_ne A τ; positivity)] at h'
    have h1 : |(g1yb_den A τ.1).im| ≤ ‖g1yb_den A τ.1‖ := Complex.abs_im_le_norm _
    rw [g1yb_den_im, abs_mul, abs_of_pos τ.2] at h1
    have h2 : (1 : ℝ) ≤ |(A.1 0 1 : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hq
    have h3 : τ.1.re ≤ ‖g1yb_den A τ.1‖ := (le_mul_of_one_le_left τ.2.le h2).trans h1
    nlinarith
  refine ⟨hq, ?_⟩
  have hd := g1yb_det A
  rw [hq, zero_mul, sub_zero] at hd
  exact Int.mul_eq_one_iff_eq_one_or_neg_one.1 hd

/-- **The representatives with real part larger than `1`** have the same real part, and the same
`c²`. -/
theorem g3_uniq {B B' : SL2} {τ : G1ybSh} (h : 1 < (B • τ).1.re) (h' : 1 < (B' • τ).1.re) :
    (B' • τ).1.re = (B • τ).1.re ∧ g1yb_c B' τ ^ 2 = g1yb_c B τ ^ 2 := by
  have e : B' = (B' * B⁻¹) * B := by group
  have e2 : B' • τ = (B' * B⁻¹) • (B • τ) := by rw [smul_smul, inv_mul_cancel_right]
  have hc : g1yb_c (B' * B⁻¹) (B • τ) ^ 2 = 1 := by
    obtain ⟨h1, h2⟩ := g3_q_zero h (e2 ▸ h')
    rw [g1yb_c, g1yb_den, h1]
    rcases h2 with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h2] <;> norm_num
  constructor
  · rw [e2, g1yb_act_re, ← norm_pow, hc, norm_one, one_mul]
  · conv_lhs => rw [e]
    rw [g1yb_c_mul, mul_pow, hc, one_mul]

/-! ## 2. The height -/

/-- `t` has a representative of real part larger than `1`. -/
def g3Hi (t : ℂ) : Prop := ∃ B : SL2, 1 < g3m B t

open Classical in
/-- **The height.** -/
def g3ht (t : ℂ) : ℝ := if h : g3Hi t then g3m h.choose t else 1

open Classical in
/-- `c(B, t)` for a choice of `B` with `Re (B t) > 1`, and `0` if there is none. -/
def g3w (t : ℂ) : ℂ := if h : g3Hi t then (g1yb_den h.choose t)⁻¹ else 0

theorem g3ht_of {B : SL2} {t : ℂ} (h0 : 0 < t.re) (h : 1 < g3m B t) :
    g3ht t = g3m B t ∧ g3w t ^ 2 = (g1yb_den B t)⁻¹ ^ 2 := by
  have hh : g3Hi t := ⟨B, h⟩
  rw [g3ht, g3w, dif_pos hh, dif_pos hh]
  have h1 := hh.choose_spec
  rw [g3m_eq _ ⟨t, h0⟩] at h1 h
  have := g3_uniq h h1
  refine ⟨?_, this.2⟩
  rw [g3m_eq _ ⟨t, h0⟩, g3m_eq _ ⟨t, h0⟩]
  exact this.1

theorem g3ht_not {t : ℂ} (h : ¬ g3Hi t) : g3ht t = 1 ∧ g3w t = 0 := by
  rw [g3ht, g3w, dif_neg h, dif_neg h]; exact ⟨rfl, rfl⟩

theorem g3Hi_smul (A : SL2) (τ : G1ybSh) : g3Hi (A • τ).1 ↔ g3Hi τ.1 := by
  constructor
  · rintro ⟨B, h⟩
    exact ⟨B * A, by rwa [g3m_eq, mul_smul, ← g3m_eq]⟩
  · rintro ⟨B, h⟩
    exact ⟨B * A⁻¹, by rwa [g3m_eq, smul_smul, inv_mul_cancel_right, ← g3m_eq]⟩

theorem g3_smul (A : SL2) (τ : G1ybSh) :
    g3ht (A • τ).1 = g3ht τ.1 ∧ g3w (A • τ).1 ^ 2 = ((g1yb_c A τ)⁻¹ * g3w τ.1) ^ 2 := by
  by_cases h : g3Hi τ.1
  · obtain ⟨B, hB⟩ := h
    have hB' : 1 < g3m (B * A⁻¹) (A • τ).1 := by
      rwa [g3m_eq, smul_smul, inv_mul_cancel_right, ← g3m_eq]
    obtain ⟨e1, e2⟩ := g3ht_of τ.2 hB
    obtain ⟨e3, e4⟩ := g3ht_of (A • τ).2 hB'
    constructor
    · rw [e1, e3, g3m_eq, smul_smul, inv_mul_cancel_right, ← g3m_eq]
    · rw [mul_pow, e2, e4]
      change g1yb_c (B * A⁻¹) (A • τ) ^ 2 = _ * g1yb_c B τ ^ 2
      rw [g1yb_c_mul, inv_smul_smul, g1yb_c_inv, mul_pow, mul_comm]
  · have h' : ¬ g3Hi (A • τ).1 := fun h' => h ((g3Hi_smul A τ).1 h')
    rw [(g3ht_not h).1, (g3ht_not h).2, (g3ht_not h').1, (g3ht_not h').2]
    simp

theorem g3ht_smul (A : SL2) (τ : G1ybSh) : g3ht (A • τ).1 = g3ht τ.1 := (g3_smul A τ).1

theorem g3w_smul (A : SL2) (τ : G1ybSh) :
    g3w (A • τ).1 ^ 2 = ((g1yb_c A τ)⁻¹ * g3w τ.1) ^ 2 := (g3_smul A τ).2

/-- For `Re t > 1` the height is `Re t` and `g3w² = 1`. -/
theorem g3ht_re {t : ℂ} (h : 1 < t.re) : g3ht t = t.re ∧ g3w t ^ 2 = 1 := by
  have e : g1yb_den 1 t = 1 := by simp [g1yb_den]
  have e2 : g3m 1 t = t.re := by rw [g3m, e]; simp
  have := g3ht_of (B := 1) (one_pos.trans h) (by rwa [e2])
  rw [e, e2] at this
  simpa using this

theorem g3ht_pos (t : ℂ) : 0 < g3ht t := by
  by_cases h : g3Hi t
  · rw [g3ht, dif_pos h]; exact one_pos.trans h.choose_spec
  · rw [(g3ht_not h).1]; exact one_pos

/-! ## 3. Local form -/

/-- **Near a shape of height larger than `1`.** -/
theorem g3_high {B : SL2} {t₀ : ℂ} (h0 : 0 < t₀.re) (h : 1 < g3m B t₀) :
    ∀ᶠ t in 𝓝 t₀, 0 < t.re ∧ g3ht t = g3m B t ∧ g3w t ^ 2 = (g1yb_den B t)⁻¹ ^ 2 := by
  filter_upwards [g1yb_isOpen_half.mem_nhds h0,
    (g3m_contDiffAt B h0).continuousAt.eventually (lt_mem_nhds h)] with t ht ht'
  exact ⟨ht, g3ht_of ht ht'⟩

/-- **Near a shape with no representative of real part larger than `1`** the height is small. -/
theorem g3_low {t₀ : ℂ} (h0 : 0 < t₀.re) (h : ¬ g3Hi t₀) {k : ℝ} (hk : 1 < k) :
    ∀ᶠ t in 𝓝 t₀, g3ht t < k := by
  obtain ⟨Q, hQ⟩ := exists_nat_gt (2 / t₀.re)
  obtain ⟨P, hP⟩ := exists_nat_gt (1 + 2 * t₀.re + Q * (|t₀.im| + 1))
  let S : Set (ℤ × ℤ) := Icc (-(P : ℤ)) P ×ˢ Icc (-(Q : ℤ)) Q
  have hS : S.Finite := (finite_Icc _ _).prod (finite_Icc _ _)
  have h1 : ∀ s ∈ S, ∀ᶠ t in 𝓝 t₀, ∀ B : SL2, B.1 0 0 = s.1 → B.1 0 1 = s.2 → g3m B t < k := by
    intro s _
    by_cases hs : ∃ B : SL2, B.1 0 0 = s.1 ∧ B.1 0 1 = s.2
    · obtain ⟨B, hB1, hB2⟩ := hs
      have h2 : g3m B t₀ < k := (not_lt.1 fun h' => h ⟨B, h'⟩).trans_lt hk
      filter_upwards [(g3m_contDiffAt B h0).continuousAt.eventually (gt_mem_nhds h2)] with t ht
        B' h3 h4
      have : g3m B' t = g3m B t := by
        simp only [g3m, g1yb_den, h3, h4, hB1, hB2]
      rwa [this]
    · exact Eventually.of_forall fun t B h3 h4 => absurd ⟨B, h3, h4⟩ hs
  have h2 := (hS.eventually_all (l := 𝓝 t₀)).2 h1
  have h3 : ∀ᶠ t in 𝓝 t₀, t₀.re / 2 < t.re :=
    Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by linarith))
  have h4 : ∀ᶠ t in 𝓝 t₀, t.re < 2 * t₀.re :=
    Complex.continuous_re.continuousAt.eventually (gt_mem_nhds (by linarith))
  have h5 : ∀ᶠ t in 𝓝 t₀, |t.im| < |t₀.im| + 1 :=
    Complex.continuous_im.abs.continuousAt.eventually (gt_mem_nhds (by linarith))
  filter_upwards [h2, h3, h4, h5] with t e2 e3 e4 e5
  by_cases hh : g3Hi t
  · obtain ⟨B, hB⟩ := hh
    have ht : 0 < t.re := by linarith
    rw [(g3ht_of ht hB).1]
    have hd : 0 < ‖g1yb_den B t‖ := norm_pos_iff.2 (g1yb_den_ne' B ht)
    have h6 : ‖g1yb_den B t‖ ^ 2 < t.re := by
      rwa [g3m, norm_inv, inv_pow, inv_mul_eq_div, one_lt_div (by positivity)] at hB
    have h7 := Complex.abs_im_le_norm (g1yb_den B t)
    have h8 := Complex.abs_re_le_norm (g1yb_den B t)
    rw [g1yb_den_im, abs_mul, abs_of_pos ht] at h7
    rw [g1yb_den_re] at h8
    set q : ℝ := (B.1 0 1 : ℝ)
    set p : ℝ := (B.1 0 0 : ℝ)
    have hq : |q| < Q := by
      refine lt_of_le_of_lt ?_ hQ
      rw [le_div_iff₀ h0]
      by_contra hc
      push Not at hc
      have h9 : 1 < |q| * t.re := by nlinarith [abs_nonneg q]
      have h10 : (|q| * t.re) ^ 2 ≤ ‖g1yb_den B t‖ ^ 2 := by
        gcongr
      have h11 : 1 ≤ |q| := by
        have : B.1 0 1 ≠ 0 := by
          intro h0'
          have : q = 0 := by simp [q, h0']
          rw [this] at h9; norm_num at h9
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs this
      nlinarith
    have hp : |p| < P := by
      refine lt_of_le_of_lt ?_ hP
      have h9 : ‖g1yb_den B t‖ ≤ 1 + 2 * t₀.re := by nlinarith
      have h10 : |p| ≤ |p - q * t.im| + |q| * |t.im| := by
        rw [← abs_mul]
        calc |p| = |(p - q * t.im) + q * t.im| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      have h11 : |q| * |t.im| ≤ Q * (|t₀.im| + 1) := by gcongr
      linarith
    refine e2 (B.1 0 0, B.1 0 1) ⟨?_, ?_⟩ B rfl rfl
    · have : |B.1 0 0| ≤ (P : ℤ) := by
        have := hp.le
        rw [← Int.cast_abs] at this; exact_mod_cast this
      exact abs_le.1 this
    · have : |B.1 0 1| ≤ (Q : ℤ) := by
        have := hq.le
        rw [← Int.cast_abs] at this; exact_mod_cast this
      exact abs_le.1 this
  · rw [(g3ht_not hh).1]; exact hk

/-- **Smoothness of cut-offs of the height.** -/
theorem g3cut_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {k v : ℝ} (hk : 1 < k)
    (hv : ∀ x ≤ k, f x = v) {t : ℂ} (ht : 0 < t.re) : ContDiffAt ℝ ∞ (fun t => f (g3ht t)) t := by
  by_cases h : g3Hi t
  · obtain ⟨B, hB⟩ := h
    refine (hf.contDiffAt.comp t (g3m_contDiffAt B ht)).congr_of_eventuallyEq ?_
    filter_upwards [g3_high ht hB] with s hs
    change f _ = f _
    rw [hs.2.1]
  · refine (contDiffAt_const (c := v)).congr_of_eventuallyEq ?_
    filter_upwards [g3_low ht h hk] with s hs
    exact hv _ hs.le

end GWMemoir
