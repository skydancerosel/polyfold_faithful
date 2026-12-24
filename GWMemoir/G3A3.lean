import GWMemoir.G3A2

/-!
# The invariant cut-off on the tori

`g3bump r` is a smooth even function, `1` near `0` and `0` for `|t| ≥ r`.  With the height `ht` of
`GWMemoir.G3A2` and a cut-off `ρ = g3up H` of the height (`0` up to `H`, `1` from `H + 1` on), the
function `g3K r H` of `(τ, u, v)` is

  `(1 - ρ(ht τ)) + ρ(ht τ) · ∑_{λ ∈ iℤ + τℤ} g3bump r (√(ht τ / Re τ) |u τ + i v - λ|)`.

The number `ht τ / Re τ` is `|c(B, τ)|²` for the representative `B τ` of largest real part, so this
is the bump function around the marked point in the lifts of `T_{Bτ}`.

* `g3K_contDiffAt`: smooth in `(τ, u, v)`; `g3K_add`: periodic in `u, v`; `g3K_smul`: invariant.
* `g3kap r H τ`: the function on `S¹ × S¹`; `g3kap_pt`, `g3kap_smul`, `g3kap_nonneg`, `g3kap_zero`,
  `g3kap_re` (its form for `Re τ > 1`), `g3kap_le_one`.
-/

set_option autoImplicit false

open scoped ContDiff Topology ComplexConjugate
open Set Function Filter

noncomputable section

namespace GWMemoir

local notation "SL2" => Matrix.SpecialLinearGroup (Fin 2) ℤ

/-! ## 1. Cut-offs on the line -/

/-- `0` on `(-∞, H]`, `1` on `[H + 1, ∞)`. -/
def g3up (H x : ℝ) : ℝ := Real.smoothTransition (x - H)

theorem g3up_contDiff (H : ℝ) : ContDiff ℝ ∞ (g3up H) :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem g3up_nonneg (H x : ℝ) : 0 ≤ g3up H x := Real.smoothTransition.nonneg _
theorem g3up_le_one (H x : ℝ) : g3up H x ≤ 1 := Real.smoothTransition.le_one _
theorem g3up_zero {H x : ℝ} (h : x ≤ H) : g3up H x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
theorem g3up_one {H x : ℝ} (h : H + 1 ≤ x) : g3up H x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- **The bump function**, as a function of `t²`. -/
def g3bsq (r s : ℝ) : ℝ := Real.smoothTransition (2 - 2 * s / r ^ 2)

/-- **The bump function.** -/
def g3bump (r t : ℝ) : ℝ := g3bsq r (t ^ 2)

theorem g3bsq_contDiff (r : ℝ) : ContDiff ℝ ∞ (g3bsq r) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul contDiff_id).div_const _))

theorem g3bsq_nonneg (r s : ℝ) : 0 ≤ g3bsq r s := Real.smoothTransition.nonneg _
theorem g3bsq_le_one (r s : ℝ) : g3bsq r s ≤ 1 := Real.smoothTransition.le_one _

theorem g3bsq_zero {r s : ℝ} (hr : 0 < r) (h : r ^ 2 ≤ s) : g3bsq r s = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : 2 ≤ 2 * s / r ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
  linarith

theorem g3bsq_one {r s : ℝ} (hr : 0 < r) (h : s ≤ r ^ 2 / 2) : g3bsq r s = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : 2 * s / r ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  linarith

theorem g3bump_contDiff (r : ℝ) : ContDiff ℝ ∞ fun ζ : ℂ => g3bump r ‖ζ‖ :=
  (g3bsq_contDiff r).comp (contDiff_norm_sq ℝ)

theorem g3bump_supp {r t : ℝ} (hr : 0 < r) (h : r ≤ t) : g3bump r t = 0 :=
  g3bsq_zero hr (by gcongr)

theorem g3bump_one {r t : ℝ} (hr : 0 < r) (h : t ^ 2 ≤ r ^ 2 / 2) : g3bump r t = 1 := g3bsq_one hr h

theorem g3bump_zero {r : ℝ} (hr : 0 < r) : g3bump r 0 = 1 :=
  g3bump_one hr (by rw [zero_pow two_ne_zero]; positivity)

/-! ## 2. The sum over the lattice -/

/-- `u τ + i v - (n τ + m i)`. -/
def g3lat (z : ℂ × ℝ × ℝ) (n : ℤ × ℤ) : ℂ :=
  ((z.2.1 - n.1 : ℝ) : ℂ) * z.1 + ((z.2.2 - n.2 : ℝ) : ℂ) * Complex.I

/-- One term of the sum. -/
def g3T (r : ℝ) (z : ℂ × ℝ × ℝ) (n : ℤ × ℤ) : ℝ :=
  g3bsq r (g3ht z.1 / z.1.re * ‖g3lat z n‖ ^ 2)

/-- **The cut-off as a function of `(τ, u, v)`.** -/
def g3K (r H : ℝ) (z : ℂ × ℝ × ℝ) : ℝ :=
  (1 - g3up H (g3ht z.1)) + g3up H (g3ht z.1) * ∑ᶠ n, g3T r z n

theorem g3ht_one_le (t : ℂ) : 1 ≤ g3ht t := by
  by_cases h : g3Hi t
  · rw [g3ht, dif_pos h]; exact h.choose_spec.le
  · rw [(g3ht_not h).1]

theorem g3_int_box {x : ℝ} {n : ℤ} {P : ℕ} {a : ℝ} (h : |x - n| ≤ a) (hP : |x| + a < P) :
    n ∈ Icc (-(P : ℤ)) P := by
  have h1 : |(n : ℝ)| ≤ |x| + |x - n| := by
    calc |(n : ℝ)| = |x - (x - n)| := by ring_nf
      _ ≤ _ := abs_sub _ _
  have h2 : |n| ≤ (P : ℤ) := by
    have : |(n : ℝ)| ≤ (P : ℝ) := by linarith
    rw [← Int.cast_abs] at this; exact_mod_cast this
  exact abs_le.1 h2

/-- **Locally the sum is finite.** -/
theorem g3T_finite {r : ℝ} (hr : 0 < r) {z₀ : ℂ × ℝ × ℝ} (h0 : 0 < z₀.1.re) :
    ∃ S : Finset (ℤ × ℤ), ∀ᶠ z in 𝓝 z₀, 0 < z.1.re ∧ ∀ n ∉ S, g3T r z n = 0 := by
  set C : ℝ := r * (1 + 2 * z₀.1.re) with hC
  have hC0 : 0 < C := by positivity
  set a : ℝ := C / (z₀.1.re / 2) with ha
  have ha0 : 0 < a := by positivity
  set b : ℝ := C + a * (|z₀.1.im| + 1) with hb
  obtain ⟨P, hP⟩ := exists_nat_gt (|z₀.2.1| + 1 + a)
  obtain ⟨Q, hQ⟩ := exists_nat_gt (|z₀.2.2| + 1 + b)
  have c1 : Continuous fun z : ℂ × ℝ × ℝ => z.1.re := Complex.continuous_re.comp continuous_fst
  have c2 : Continuous fun z : ℂ × ℝ × ℝ => |z.1.im| :=
    (Complex.continuous_im.comp continuous_fst).abs
  have c3 : Continuous fun z : ℂ × ℝ × ℝ => |z.2.1| := (continuous_fst.comp continuous_snd).abs
  have c4 : Continuous fun z : ℂ × ℝ × ℝ => |z.2.2| := (continuous_snd.comp continuous_snd).abs
  refine ⟨Finset.Icc (-(P : ℤ)) P ×ˢ Finset.Icc (-(Q : ℤ)) Q, ?_⟩
  filter_upwards [c1.continuousAt.eventually (lt_mem_nhds (show z₀.1.re / 2 < z₀.1.re by linarith)),
    c1.continuousAt.eventually (gt_mem_nhds (show z₀.1.re < 2 * z₀.1.re by linarith)),
    c2.continuousAt.eventually (gt_mem_nhds (lt_add_one _)),
    c3.continuousAt.eventually (gt_mem_nhds (lt_add_one _)),
    c4.continuousAt.eventually (gt_mem_nhds (lt_add_one _))] with z e1 e2 e3 e4 e5
  have hz : 0 < z.1.re := by linarith
  refine ⟨hz, fun n hn => ?_⟩
  by_contra hne
  refine hn ?_
  have h1 : g3ht z.1 / z.1.re * ‖g3lat z n‖ ^ 2 < r ^ 2 := by
    by_contra hc
    exact hne (g3bsq_zero hr (not_lt.1 hc))
  have h2 : ‖g3lat z n‖ ^ 2 < r ^ 2 * z.1.re := by
    have h3 : 1 / z.1.re * ‖g3lat z n‖ ^ 2 ≤ g3ht z.1 / z.1.re * ‖g3lat z n‖ ^ 2 := by
      have := g3ht_one_le z.1
      gcongr
    have h4 := h3.trans_lt h1
    rwa [one_div, inv_mul_eq_div, div_lt_iff₀ hz] at h4
  have h3 : ‖g3lat z n‖ ≤ C := by
    refine le_of_lt (lt_of_pow_lt_pow_left₀ 2 hC0.le (h2.trans_le ?_))
    rw [hC, mul_pow]
    have : z.1.re ≤ (1 + 2 * z₀.1.re) ^ 2 := by nlinarith
    gcongr
  have h4 : |z.2.1 - n.1| ≤ a := by
    have := (Complex.abs_re_le_norm (g3lat z n)).trans h3
    have e : (g3lat z n).re = (z.2.1 - n.1) * z.1.re := by simp [g3lat]
    rw [e, abs_mul, abs_of_pos hz] at this
    rw [ha, le_div_iff₀ (by linarith)]
    exact (mul_le_mul_of_nonneg_left e1.le (abs_nonneg _)).trans this
  have h5 : |z.2.2 - n.2| ≤ b := by
    have := (Complex.abs_im_le_norm (g3lat z n)).trans h3
    have e : (g3lat z n).im = (z.2.1 - n.1) * z.1.im + (z.2.2 - n.2) := by simp [g3lat]
    rw [e] at this
    have h6 : |z.2.2 - n.2| ≤ |(z.2.1 - n.1) * z.1.im + (z.2.2 - n.2)| +
        |(z.2.1 - n.1) * z.1.im| := by
      calc |z.2.2 - n.2| =
          |((z.2.1 - n.1) * z.1.im + (z.2.2 - n.2)) - (z.2.1 - n.1) * z.1.im| := by ring_nf
        _ ≤ _ := abs_sub _ _
    have h7 : |(z.2.1 - n.1) * z.1.im| ≤ a * (|z₀.1.im| + 1) := by
      rw [abs_mul]; gcongr
    linarith
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  exact ⟨g3_int_box h4 (by linarith), g3_int_box h5 (by linarith)⟩

theorem g3T_support {r : ℝ} (hr : 0 < r) {z : ℂ × ℝ × ℝ} (h0 : 0 < z.1.re) :
    (support (g3T r z)).Finite := by
  obtain ⟨S, hS⟩ := g3T_finite hr h0
  refine S.finite_toSet.subset fun n hn => ?_
  by_contra hc
  exact hn (hS.self_of_nhds.2 n hc)

/-- **`g3K` is smooth in `(τ, u, v)`.** -/
theorem g3K_contDiffAt {r H : ℝ} (hr : 0 < r) (hH : 1 < H) {z₀ : ℂ × ℝ × ℝ} (h0 : 0 < z₀.1.re) :
    ContDiffAt ℝ ∞ (g3K r H) z₀ := by
  have hf : ContDiffAt ℝ ∞ (fun z : ℂ × ℝ × ℝ => z.1) z₀ := contDiffAt_fst
  by_cases h : g3Hi z₀.1
  · obtain ⟨B, hB⟩ := h
    have hu : ContDiffAt ℝ ∞ (fun z : ℂ × ℝ × ℝ => g3up H (g3ht z.1)) z₀ :=
      (g3cut_smooth (g3up_contDiff H) hH (fun x hx => g3up_zero hx) h0).comp z₀ hf
    obtain ⟨S, hS⟩ := g3T_finite hr h0
    have hlat : ∀ n, ContDiff ℝ ∞ fun z : ℂ × ℝ × ℝ => g3lat z n := fun n => by
      unfold g3lat
      have a1 : ContDiff ℝ ∞ fun z : ℂ × ℝ × ℝ => ((z.2.1 - n.1 : ℝ) : ℂ) :=
        Complex.ofRealCLM.contDiff.comp ((contDiff_fst.comp contDiff_snd).sub contDiff_const)
      have a2 : ContDiff ℝ ∞ fun z : ℂ × ℝ × ℝ => ((z.2.2 - n.2 : ℝ) : ℂ) :=
        Complex.ofRealCLM.contDiff.comp ((contDiff_snd.comp contDiff_snd).sub contDiff_const)
      exact (a1.mul contDiff_fst).add (a2.mul contDiff_const)
    have hs : ContDiffAt ℝ ∞ (fun z : ℂ × ℝ × ℝ => ∑ n ∈ S,
        g3bsq r (g3m B z.1 / z.1.re * ‖g3lat z n‖ ^ 2)) z₀ := by
      refine ContDiffAt.sum fun n _ => (g3bsq_contDiff r).contDiffAt.comp z₀ ?_
      refine ContDiffAt.mul (ContDiffAt.div ((g3m_contDiffAt B h0).comp z₀ hf)
        (Complex.reCLM.contDiff.contDiffAt.comp z₀ hf) h0.ne') ((hlat n).contDiffAt.norm_sq ℝ)
    refine ((contDiffAt_const (c := (1 : ℝ))).sub hu |>.add (hu.mul hs)).congr_of_eventuallyEq ?_
    filter_upwards [hS, continuous_fst.continuousAt.eventually (g3_high h0 hB)] with z h1 h2
    change _ + _ * _ = _ + _ * _
    congr 2
    rw [finsum_eq_sum_of_support_subset (s := S) _ fun n hn => by
      by_contra hc; exact hn (h1.2 n hc)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [g3T, h2.2.1]
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.continuousAt.eventually (g3_low h0 h hH)] with z hz
    rw [g3K, g3up_zero hz.le]; ring

/-- **`g3K` is periodic in `u` and `v`.** -/
theorem g3K_add (r H : ℝ) (t : ℂ) (u v : ℝ) (a b : ℤ) :
    g3K r H (t, u + a, v + b) = g3K r H (t, u, v) := by
  unfold g3K
  congr 2
  rw [← finsum_comp_equiv (Equiv.addRight ((a, b) : ℤ × ℤ))]
  refine finsum_congr fun n => ?_
  unfold g3T g3lat
  simp only [Equiv.coe_addRight, Prod.fst_add, Prod.snd_add, Int.cast_add]
  congr 5 <;> ring_nf

/-- `A` on `ℤ²`. -/
def g3slZ (A : SL2) : ℤ × ℤ ≃ ℤ × ℤ where
  toFun n := (A.1 0 0 * n.1 + A.1 0 1 * n.2, A.1 1 0 * n.1 + A.1 1 1 * n.2)
  invFun n := (A.1 1 1 * n.1 - A.1 0 1 * n.2, -A.1 1 0 * n.1 + A.1 0 0 * n.2)
  left_inv n := by
    have h := g1yb_det A
    ext
    · change A.1 1 1 * (A.1 0 0 * n.1 + A.1 0 1 * n.2) -
        A.1 0 1 * (A.1 1 0 * n.1 + A.1 1 1 * n.2) = n.1
      linear_combination n.1 * h
    · change -A.1 1 0 * (A.1 0 0 * n.1 + A.1 0 1 * n.2) +
        A.1 0 0 * (A.1 1 0 * n.1 + A.1 1 1 * n.2) = n.2
      linear_combination n.2 * h
  right_inv n := by
    have h := g1yb_det A
    ext
    · change A.1 0 0 * (A.1 1 1 * n.1 - A.1 0 1 * n.2) +
        A.1 0 1 * (-A.1 1 0 * n.1 + A.1 0 0 * n.2) = n.1
      linear_combination n.1 * h
    · change A.1 1 0 * (A.1 1 1 * n.1 - A.1 0 1 * n.2) +
        A.1 1 1 * (-A.1 1 0 * n.1 + A.1 0 0 * n.2) = n.2
      linear_combination n.2 * h

/-- **`g3K` is invariant under `SL₂(ℤ)`.** -/
theorem g3K_smul (r H : ℝ) (A : SL2) (τ : G1ybSh) (u v : ℝ) :
    g3K r H ((A • τ).1, A.1 0 0 * u + A.1 0 1 * v, A.1 1 0 * u + A.1 1 1 * v) =
      g3K r H (τ.1, u, v) := by
  unfold g3K
  simp only [g3ht_smul]
  congr 2
  rw [← finsum_comp_equiv (g3slZ A)]
  refine finsum_congr fun n => ?_
  have e : g3lat ((A • τ).1, A.1 0 0 * u + A.1 0 1 * v, A.1 1 0 * u + A.1 1 1 * v) (g3slZ A n) =
      g1yb_c A τ * g3lat (τ.1, u, v) n := by
    have h1 := g1yb_c_tau A τ
    have h2 := g1yb_c_I A τ
    simp only [g3lat, g3slZ, Equiv.coe_fn_mk]
    push_cast
    linear_combination (-(u - n.1) : ℂ) * h1 - ((v - n.2) : ℂ) * h2
  have hc : ‖g1yb_c A τ‖ ≠ 0 := norm_ne_zero_iff.2 (g1yb_c_ne A τ)
  have ht := g1yb_re_ne τ
  unfold g3T
  rw [e]
  simp only [g3ht_smul, g1yb_act_re, norm_mul]
  congr 1
  field_simp

/-! ## 3. The function on the torus -/

/-- **The cut-off on `S¹ × S¹`.** -/
def g3kap (r H : ℝ) (τ : G1ybSh) (x : UnitAddCircle × UnitAddCircle) : ℝ :=
  g3K r H (τ.1, Quotient.out x.1, Quotient.out x.2)

theorem g3_out (u : ℝ) : ∃ n : ℤ, Quotient.out (u : UnitAddCircle) = u + n := by
  have h : ((Quotient.out (u : UnitAddCircle) : ℝ) : UnitAddCircle) = (u : UnitAddCircle) :=
    Quotient.out_eq _
  have h2 : ((Quotient.out (u : UnitAddCircle) - u : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨n, hn⟩ := gwIsoT_coe_eq_zero.1 h2
  exact ⟨n, by rw [hn]; ring⟩

theorem g3kap_pt (r H : ℝ) (τ : G1ybSh) (p : ℝ × ℝ) :
    g3kap r H τ (g3_pt p) = g3K r H (τ.1, p) := by
  obtain ⟨a, ha⟩ := g3_out p.1
  obtain ⟨b, hb⟩ := g3_out p.2
  change g3K r H (τ.1, Quotient.out (p.1 : UnitAddCircle), Quotient.out (p.2 : UnitAddCircle)) = _
  rw [ha, hb, g3K_add]

theorem g3_pt_surjective : Surjective g3_pt := by
  rintro ⟨x, y⟩
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective y
  exact ⟨(u, v), rfl⟩

theorem g3kap_smul (r H : ℝ) (A : SL2) (τ : G1ybSh) (x : UnitAddCircle × UnitAddCircle) :
    g3kap r H (A • τ) (g1yb_sl A x) = g3kap r H τ x := by
  obtain ⟨⟨u, v⟩, rfl⟩ := g3_pt_surjective x
  have e : g1yb_sl A (g3_pt (u, v)) =
      g3_pt (A.1 0 0 * u + A.1 0 1 * v, A.1 1 0 * u + A.1 1 1 * v) := g1yb_sl_mk A τ (A • τ) u v
  rw [e, g3kap_pt, g3kap_pt, g3K_smul]

theorem g3kap_nonneg (r H : ℝ) (τ : G1ybSh) (x : UnitAddCircle × UnitAddCircle) :
    0 ≤ g3kap r H τ x :=
  add_nonneg (sub_nonneg.2 (g3up_le_one _ _))
    (mul_nonneg (g3up_nonneg _ _) (finsum_nonneg fun _ => g3bsq_nonneg _ _))

theorem g3kap_zero {r H : ℝ} (hr : 0 < r) (τ : G1ybSh) : 1 ≤ g3kap r H τ 0 := by
  have e : (0 : UnitAddCircle × UnitAddCircle) = g3_pt (0, 0) := rfl
  rw [e, g3kap_pt, g3K]
  have h1 : g3T r (τ.1, 0, 0) (0, 0) = 1 := by
    rw [g3T, g3lat]
    refine g3bsq_one hr ?_
    simp only [Int.cast_zero, sub_self, Complex.ofReal_zero, zero_mul, add_zero, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
  have h2 : 1 ≤ ∑ᶠ n, g3T r (τ.1, 0, 0) n := by
    rw [← h1]
    exact single_le_finsum _ (g3T_support hr τ.2) fun _ => g3bsq_nonneg _ _
  nlinarith [g3up_nonneg H (g3ht τ.1)]

/-- **The form of the cut-off for `Re τ > 1`.** -/
theorem g3kap_re {r H : ℝ} (hr : 0 < r) (hr' : r < 1 / 4) {τ : G1ybSh} (h : 1 < τ.1.re) {ζ : ℂ}
    (h1 : |ζ.re| ≤ τ.1.re / 2) (h2 : |ζ.im| ≤ 1 / 2) :
    g3kap r H τ (g1yb_pi τ ζ) = (1 - g3up H τ.1.re) + g3up H τ.1.re * g3bump r ‖ζ‖ := by
  have e : g1yb_pi τ ζ = g3_pt (g1yb_uv τ ζ) := rfl
  have hτ := g1yb_re_ne τ
  rw [e, g3kap_pt, g3K]
  simp only [(g3ht_re h).1]
  have hl : ∀ n : ℤ × ℤ, g3lat (τ.1, g1yb_uv τ ζ) n = ζ - (n.1 * τ.1 + n.2 * Complex.I) := by
    intro n
    apply Complex.ext
    · simp [g3lat, g1yb_uv]; field_simp
    · simp [g3lat, g1yb_uv]; ring
  have hT : ∀ n, g3T r (τ.1, g1yb_uv τ ζ) n = g3bump r ‖ζ - (n.1 * τ.1 + n.2 * Complex.I)‖ := by
    intro n
    rw [g3T, hl, g3bump, (g3ht_re h).1, div_self hτ, one_mul]
  congr 2
  rw [finsum_eq_single _ (0 : ℤ × ℤ), hT]
  · simp
  · intro n hn
    rw [hT]
    refine g3bump_supp hr ?_
    have key : ∀ k : ℤ, k ≠ 0 → (1 : ℝ) ≤ |(k : ℝ)| := fun k hk => by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk
    by_cases h0 : n.1 = 0
    · have hm : n.2 ≠ 0 := fun hm => hn (Prod.ext h0 hm)
      have h3 := Complex.abs_im_le_norm (ζ - (n.1 * τ.1 + n.2 * Complex.I))
      have e3 : (ζ - (n.1 * τ.1 + n.2 * Complex.I)).im = ζ.im - n.2 := by simp [h0]
      rw [e3] at h3
      have h4 := abs_sub_abs_le_abs_sub (n.2 : ℝ) ζ.im
      rw [abs_sub_comm] at h4
      linarith [key _ hm]
    · have h3 := Complex.abs_re_le_norm (ζ - (n.1 * τ.1 + n.2 * Complex.I))
      have e3 : (ζ - (n.1 * τ.1 + n.2 * Complex.I)).re = ζ.re - n.1 * τ.1.re := by simp
      rw [e3] at h3
      have h4 := abs_sub_abs_le_abs_sub (n.1 * τ.1.re : ℝ) ζ.re
      rw [abs_sub_comm, abs_mul, abs_of_pos τ.2] at h4
      have h5 : τ.1.re ≤ |(n.1 : ℝ)| * τ.1.re := le_mul_of_one_le_left τ.2.le (key _ h0)
      linarith

theorem g3kap_cusp {r H : ℝ} (hr : 0 < r) (hr' : r < 1 / 4) (hH : 1 < H) {τ : G1ybSh}
    (h : H + 1 ≤ τ.1.re) {ζ : ℂ} (h1 : |ζ.re| ≤ τ.1.re / 2) (h2 : |ζ.im| ≤ 1 / 2) :
    g3kap r H τ (g1yb_pi τ ζ) = g3bump r ‖ζ‖ := by
  rw [g3kap_re hr hr' (by linarith) h1 h2, g3up_one h]; ring

/-- For height at most `H` the cut-off is `1`. -/
theorem g3kap_thick {r H : ℝ} {τ : G1ybSh} (h : g3ht τ.1 ≤ H) (x : UnitAddCircle × UnitAddCircle) :
    g3kap r H τ x = 1 := by
  rw [g3kap, g3K, g3up_zero h]; ring

/-- Every point of `T_τ` has a lift with `|Re ζ| ≤ Re τ / 2`, `|Im ζ| ≤ 1 / 2`. -/
theorem g3_lift_box (τ : G1ybSh) (x : UnitAddCircle × UnitAddCircle) :
    ∃ ζ : ℂ, |ζ.re| ≤ τ.1.re / 2 ∧ |ζ.im| ≤ 1 / 2 ∧ g1yb_pi τ ζ = x := by
  obtain ⟨ζ, hζ⟩ := g1yb_pi_surjective τ x
  set n := round (ζ.re / τ.1.re) with hn
  set w := ζ - n * τ.1 with hw
  set m := round w.im with hm
  refine ⟨w - m * Complex.I, ?_, ?_, ?_⟩
  · have e : (w - m * Complex.I).re = (ζ.re / τ.1.re - n) * τ.1.re := by
      have := g1yb_re_ne τ
      simp [hw]; field_simp
    rw [e, abs_mul, abs_of_pos τ.2]
    have := abs_sub_round (ζ.re / τ.1.re)
    nlinarith [τ.2]
  · have e : (w - m * Complex.I).im = w.im - m := by simp
    rw [e]; exact abs_sub_round _
  · have e : w - m * Complex.I = ζ - (n * τ.1 + m * Complex.I) := by rw [hw]; ring
    rw [e, map_sub, (g1yb_pi_eq_zero_iff τ _).2 ⟨n, m, rfl⟩, sub_zero, hζ]

/-- **The cut-off is at most `1`.** -/
theorem g3kap_le_one {r H : ℝ} (hr : 0 < r) (hr' : r < 1 / 4) (hH : 1 < H) (τ : G1ybSh)
    (x : UnitAddCircle × UnitAddCircle) : g3kap r H τ x ≤ 1 := by
  by_cases h : g3Hi τ.1
  · obtain ⟨B, hB⟩ := h
    rw [g3m_eq] at hB
    rw [← g3kap_smul r H B τ x]
    obtain ⟨ζ, h1, h2, h3⟩ := g3_lift_box (B • τ) (g1yb_sl B x)
    rw [← h3, g3kap_re hr hr' hB h1 h2]
    nlinarith [g3up_nonneg H (B • τ).1.re, g3up_le_one H (B • τ).1.re,
      g3bsq_le_one r (‖ζ‖ ^ 2), show g3bump r ‖ζ‖ = g3bsq r (‖ζ‖ ^ 2) from rfl]
  · rw [g3kap_thick (by rw [(g3ht_not h).1]; exact hH.le)]

end GWMemoir
