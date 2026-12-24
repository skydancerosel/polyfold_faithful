import GWMemoir.G3A0
import GWMemoir.G1WB1
import Mathlib.NumberTheory.ModularForms.Discriminant

/-!
# The discriminant on the shapes of tori, and the 24 values `ωʲ a ± b`

* `g3Phi q = q ∏ (1 - qⁿ)²⁴`, on the unit disc; near `0` it is close to the identity
  (`g3Phi_near`): injective, with `|q| / 2 ≤ |g3Phi q| ≤ 2 |q|` and nonzero derivative.
* `g3D t = g3Phi (e^{-2πt})` for `Re t > 0`: the discriminant at `i t`.  It has no zero
  (`g3D_ne_zero`), and `g3D (A τ) = c(A, τ)⁻¹² g3D τ` (`g3D_smul`).
* `g3D_local_root`: near every point there is a smooth twelfth root of `g3D`, with its derivative.
* `g3vals a b : Fin 24 → ℂ`, the values `ωʲ a ± b` with `ω = e^{2πi/12}`.  Up to the order they
  depend on `a¹²` and `b²` only (`g3vals_perm`); one of them is zero only if `a¹² = b¹²`
  (`g3vals_eq_zero`), and then, for `a ≠ 0`, exactly two are (`g3vals_card`).
-/

set_option autoImplicit false

open scoped ContDiff Topology ComplexConjugate
open Set Function Filter

noncomputable section

namespace GWMemoir

local notation "SL2" => Matrix.SpecialLinearGroup (Fin 2) ℤ

/-! ## 1. The function `q ∏ (1 - qⁿ)²⁴` -/

/-- `q ∏ (1 - qⁿ)²⁴`. -/
def g3Phi (q : ℂ) : ℂ := q * ∏' i : ℕ, (1 - q ^ (i + 1)) ^ 24

theorem g3Phi_differentiableOn : DifferentiableOn ℂ g3Phi (Metric.ball 0 1) :=
  differentiableOn_id.mul (ModularForm.differentiableOn_tprod_one_sub_pow_pow 24)

theorem g3Phi_hasDerivAt_zero : HasDerivAt g3Phi 1 0 := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have h1 := ((ModularForm.differentiableOn_tprod_one_sub_pow_pow 24).differentiableAt
    (Metric.isOpen_ball.mem_nhds h0)).hasDerivAt
  have h2 := (hasDerivAt_id (0 : ℂ)).mul h1
  refine h2.congr_deriv ?_
  simp

theorem g3Phi_analyticAt {q : ℂ} (hq : ‖q‖ < 1) : AnalyticAt ℂ g3Phi q :=
  g3Phi_differentiableOn.analyticAt (Metric.isOpen_ball.mem_nhds (by simpa using hq))

/-- **Near `0`, `g3Phi` is close to the identity.** -/
theorem g3Phi_near : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
    (∀ p q : ℂ, ‖p‖ < δ → ‖q‖ < δ → ‖g3Phi p - g3Phi q - (p - q)‖ ≤ 1 / 2 * ‖p - q‖) ∧
    ∀ q : ℂ, ‖q‖ < δ → deriv g3Phi q ≠ 0 := by
  have ha : AnalyticAt ℂ g3Phi 0 := g3Phi_analyticAt (by simp)
  have hs : HasStrictDerivAt g3Phi 1 0 := by
    have := ha.hasStrictDerivAt
    rwa [g3Phi_hasDerivAt_zero.deriv] at this
  have h1 := hs.hasStrictFDerivAt.isLittleO.def (c := 1 / 2) (by norm_num)
  have h2 : ∀ᶠ q in 𝓝 (0 : ℂ), deriv g3Phi q ≠ 0 := by
    refine ha.deriv.continuousAt.eventually_ne ?_
    rw [g3Phi_hasDerivAt_zero.deriv]; exact one_ne_zero
  rw [nhds_prod_eq] at h1
  obtain ⟨p1, hp1, p2, hp2, hp⟩ := eventually_prod_iff.1 h1
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((hp1.and hp2).and h2)
  refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    fun p q h h' => ?_, fun q h => ?_⟩
  · have e1 := hb p (by simpa using h.trans_le (min_le_left _ _))
    have e2 := hb q (by simpa using h'.trans_le (min_le_left _ _))
    simpa using hp e1.1.1 e2.1.2
  · exact (hb q (by simpa using h.trans_le (min_le_left _ _))).2

theorem g3Phi_zero : g3Phi 0 = 0 := by simp [g3Phi]

/-- For real `q ∈ (0, 1)` the value is a nonnegative real number. -/
theorem g3Phi_ofReal {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) : ∃ y : ℝ, 0 ≤ y ∧ g3Phi q = y := by
  have hm : Multipliable fun i : ℕ => (1 - (q : ℂ) ^ (i + 1)) :=
    ModularForm.multipliable_one_sub_pow (by
      rw [Complex.norm_real, Real.norm_of_nonneg h0]; exact h1)
  have hS : IsClosed {z : ℂ | 0 ≤ z.re ∧ z.im = 0} :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_eq Complex.continuous_im continuous_const)
  have h2 : ∏' i : ℕ, (1 - (q : ℂ) ^ (i + 1)) ∈ {z : ℂ | 0 ≤ z.re ∧ z.im = 0} := by
    refine hS.mem_of_tendsto hm.hasProd (Eventually.of_forall fun s => ?_)
    have e : ∏ i ∈ s, (1 - (q : ℂ) ^ (i + 1)) = ((∏ i ∈ s, (1 - q ^ (i + 1)) : ℝ) : ℂ) := by
      push_cast; rfl
    change 0 ≤ (∏ i ∈ s, (1 - (q : ℂ) ^ (i + 1))).re ∧ (∏ i ∈ s, (1 - (q : ℂ) ^ (i + 1))).im = 0
    rw [e]
    refine ⟨?_, Complex.ofReal_im _⟩
    rw [Complex.ofReal_re]
    exact Finset.prod_nonneg fun i _ => sub_nonneg.2 (pow_le_one₀ h0 h1.le)
  set P := ∏' i : ℕ, (1 - (q : ℂ) ^ (i + 1)) with hP
  have h3 : P = (P.re : ℂ) := Complex.ext (by simp) (by simpa using h2.2)
  refine ⟨q * P.re ^ 24, mul_nonneg h0 (pow_nonneg h2.1 _), ?_⟩
  rw [g3Phi, hm.tprod_pow, ← hP]
  push_cast
  rw [← h3]

/-! ## 2. The discriminant on the shapes -/

/-- `e^{-2πt}`. -/
def g3q (t : ℂ) : ℂ := Complex.exp (-(2 * Real.pi) * t)

theorem g3q_norm (t : ℂ) : ‖g3q t‖ = Real.exp (-(2 * Real.pi) * t.re) := by
  rw [g3q, Complex.norm_exp]
  congr 1
  simp

theorem g3q_norm_lt {t : ℂ} (h : 0 < t.re) : ‖g3q t‖ < 1 := by
  rw [g3q_norm, Real.exp_lt_one_iff]
  nlinarith [Real.pi_pos]

/-- **The discriminant** at the point `i t` of the upper half plane, for `Re t > 0`. -/
def g3D (t : ℂ) : ℂ := g3Phi (g3q t)

theorem g3D_eq (τ : G1ybSh) : g3D τ.1 = ModularForm.discriminant (g1yb_toH τ) := by
  have e : Periodic.qParam 1 (g1yb_toH τ : ℂ) = g3q τ.1 := by
    rw [Periodic.qParam, g3q, g1yb_toH_coe]
    congr 1
    push_cast
    linear_combination (2 * Real.pi * τ.1) * Complex.I_sq
  rw [ModularForm.discriminant_eq_q_prod, g3D, g3Phi]
  simp only [ModularForm.eta_q, e]

theorem g3D_ne_zero {t : ℂ} (h : 0 < t.re) : g3D t ≠ 0 := by
  have := g3D_eq ⟨t, h⟩
  exact fun h0 => ModularForm.discriminant_ne_zero _ (this.symm.trans h0)

/-- **`g3D (A τ) = c(A, τ)⁻¹² g3D τ`.** -/
theorem g3D_smul (A : SL2) (τ : G1ybSh) :
    g3D (A • τ).1 = ((g1yb_c A τ)⁻¹) ^ 12 * g3D τ.1 := by
  have h := congrFun (SlashInvariantForm.slash_action_generators_SL2Z
    ModularForm.discriminant_S_invariant ModularForm.discriminant_T_invariant (g1yb_sw A))
    (g1yb_toH τ)
  rw [ModularForm.SL_slash_apply] at h
  have hd : UpperHalfPlane.denom (g1yb_sw A : GL (Fin 2) ℝ) (g1yb_toH τ) = g1yb_den A τ.1 := by
    change (((A.1 0 1 : ℤ) : ℝ) : ℂ) * (Complex.I * τ.1) + (((A.1 0 0 : ℤ) : ℝ) : ℂ) = _
    rw [g1yb_den]; push_cast; ring
  rw [hd] at h
  rw [g3D_eq, g3D_eq, g1yb_toH_smul, ← h, g1yb_c, inv_inv]
  have h0 := g1yb_den_ne A τ
  rw [zpow_neg, mul_comm, mul_assoc]
  have : (g1yb_den A τ.1 ^ (12 : ℤ))⁻¹ * g1yb_den A τ.1 ^ 12 = 1 := by
    rw [show (12 : ℤ) = ((12 : ℕ) : ℤ) by rfl, zpow_natCast]
    exact inv_mul_cancel₀ (pow_ne_zero _ h0)
  rw [this, mul_one]

theorem g3q_hasDerivAt (t : ℂ) : HasDerivAt g3q (-(2 * Real.pi) * g3q t) t := by
  have := ((hasDerivAt_id t).const_mul (-(2 * Real.pi) : ℂ)).cexp
  refine this.congr_deriv ?_
  simp [g3q]; ring

theorem g3D_hasDerivAt {t : ℂ} (h : 0 < t.re) :
    HasDerivAt g3D (deriv g3Phi (g3q t) * (-(2 * Real.pi) * g3q t)) t :=
  (g3Phi_analyticAt (g3q_norm_lt h)).differentiableAt.hasDerivAt.comp t (g3q_hasDerivAt t)

theorem g3D_contDiffAt {t : ℂ} (h : 0 < t.re) : ContDiffAt ℝ ∞ g3D t := by
  have h1 : ContDiffAt ℂ ∞ g3Phi (g3q t) := (g3Phi_analyticAt (g3q_norm_lt h)).contDiffAt
  have h2 : ContDiffAt ℂ ∞ g3q t := (contDiffAt_const.mul contDiffAt_id).cexp
  exact (h1.comp t h2).restrict_scalars ℝ

/-- **A smooth twelfth root of the discriminant** near a point, with its derivative there. -/
theorem g3D_local_root {t₀ : ℂ} (h : 0 < t₀.re) : ∃ (V : Set ℂ) (r : ℂ → ℂ), IsOpen V ∧ t₀ ∈ V ∧
    (∀ t ∈ V, 0 < t.re) ∧ ContDiffOn ℝ ∞ r V ∧ (∀ t ∈ V, r t ^ 12 = g3D t) ∧
      HasDerivAt r (r t₀ / (12 * g3D t₀) *
        (deriv g3Phi (g3q t₀) * (-(2 * Real.pi) * g3q t₀))) t₀ := by
  obtain ⟨W, U, hW, h0, -, hU, hE, hd⟩ := g1wb_local_root (n := 12) (by norm_num) (g3D_ne_zero h)
  have hc : ContinuousOn g3D {t : ℂ | 0 < t.re} := fun t ht =>
    (g3D_contDiffAt ht).continuousAt.continuousWithinAt
  refine ⟨{t : ℂ | 0 < t.re} ∩ g3D ⁻¹' W, U 0 ∘ g3D, hc.isOpen_inter_preimage g1yb_isOpen_half hW,
    ⟨h, h0⟩, fun t ht => ht.1, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · exact ((hU 0 _ ht.2).comp t (g3D_contDiffAt ht.1)).contDiffWithinAt
  · exact ((hE _ ht.2).2 _).2 ⟨0, rfl⟩
  · exact ((hd 0 _ h0).comp t₀ (g3D_hasDerivAt h)).congr_deriv (by push_cast; rfl)

/-! ## 3. The 24 values -/

/-- `e^{2πi/12}`. -/
def g3om : ℂ := Complex.exp (2 * Real.pi * Complex.I / (12 : ℕ))

theorem g3om_prim : IsPrimitiveRoot g3om 12 := Complex.isPrimitiveRoot_exp 12 (by norm_num)

theorem g3om_ne : g3om ≠ 0 := Complex.exp_ne_zero _

/-- **The 24 values** `ωʲ a + b` (`l = j < 12`) and `ωʲ a - b` (`l = 12 + j`). -/
def g3vals (a b : ℂ) (l : Fin 24) : ℂ := g3om ^ l.1 * a + if l.1 < 12 then b else -b

theorem g3om_pow_mod (k : ℕ) : g3om ^ (k % 12) = g3om ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k 12, pow_add, pow_mul, g3om_prim.pow_eq_one, one_pow, one_mul]

theorem g3vals_perm_a {a a' : ℂ} (b : ℂ) (h : a' ^ 12 = a ^ 12) :
    ∃ π : Equiv.Perm (Fin 24), ∀ l, g3vals a' b (π l) = g3vals a b l := by
  by_cases ha : a' = 0
  · have : a = 0 := by
      rw [ha, zero_pow (by norm_num)] at h
      exact pow_eq_zero_iff (by norm_num) |>.1 h.symm
    exact ⟨1, fun l => by rw [ha, this]; rfl⟩
  · obtain ⟨k, hk, hk'⟩ := g3om_prim.eq_pow_of_pow_eq_one (ξ := a / a')
      (by rw [div_pow, h, div_self (h ▸ pow_ne_zero _ ha)])
    have ea : a = g3om ^ k * a' := by rw [hk', div_mul_cancel₀ _ ha]
    let f : Fin 24 → Fin 24 := fun l => ⟨12 * (l.1 / 12) + (l.1 + k) % 12, by omega⟩
    have hf : Injective f := fun l m hlm => by
      have := congrArg Fin.val hlm
      simp only [f] at this
      ext; omega
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), fun l => ?_⟩
    change g3vals a' b (f l) = _
    have e1 : g3om ^ (f l).1 = g3om ^ (l.1 + k) := by
      rw [← g3om_pow_mod, ← g3om_pow_mod (l.1 + k)]
      congr 1
      simp only [f]; omega
    have e2 : ((f l).1 < 12) ↔ l.1 < 12 := by simp only [f]; omega
    simp only [g3vals, e1, e2, ea, pow_add, mul_assoc]

theorem g3vals_perm_b (a b : ℂ) :
    ∃ π : Equiv.Perm (Fin 24), ∀ l, g3vals a (-b) (π l) = g3vals a b l := by
  let f : Fin 24 → Fin 24 := fun l => ⟨(l.1 + 12) % 24, by omega⟩
  have hf : Injective f := fun l m hlm => by
    have := congrArg Fin.val hlm
    simp only [f] at this
    ext; omega
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), fun l => ?_⟩
  change g3vals a (-b) (f l) = _
  have e1 : g3om ^ (f l).1 = g3om ^ l.1 := by
    rw [← g3om_pow_mod, ← g3om_pow_mod l.1]
    congr 1
    simp only [f]; omega
  have e2 : ((f l).1 < 12) ↔ ¬ l.1 < 12 := by simp only [f]; omega
  simp only [g3vals, e1, e2]
  by_cases h : l.1 < 12 <;> simp [h]

/-- **Up to the order, the 24 values depend on `a¹²` and `b²` only.** -/
theorem g3vals_perm {a a' b b' : ℂ} (ha : a' ^ 12 = a ^ 12) (hb : b' ^ 2 = b ^ 2) :
    ∃ π : Equiv.Perm (Fin 24), ∀ l, g3vals a' b' (π l) = g3vals a b l := by
  obtain ⟨π, hπ⟩ := g3vals_perm_a b' ha
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hb with rfl | rfl
  · exact ⟨π, hπ⟩
  · obtain ⟨ρ, hρ⟩ := g3vals_perm_b a b
    exact ⟨ρ.trans π, fun l => (hπ _).trans (hρ l)⟩

theorem g3vals_smul (c a b : ℂ) (l : Fin 24) : g3vals (c * a) (c * b) l = c * g3vals a b l := by
  unfold g3vals
  split_ifs <;> ring

theorem g3vals_zero_left (b : ℂ) (l : Fin 24) :
    g3vals 0 b l = if l.1 < 12 then b else -b := by
  simp [g3vals]

theorem g3vals_eq_zero {a b : ℂ} {l : Fin 24} (h : g3vals a b l = 0) : a ^ 12 = b ^ 12 := by
  have h1 : (g3om ^ l.1) ^ 12 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, g3om_prim.pow_eq_one, one_pow]
  unfold g3vals at h
  split_ifs at h
  · have e : g3om ^ l.1 * a = -b := eq_neg_of_add_eq_zero_left h
    have := congrArg (· ^ 12) e
    simp only [mul_pow, h1, one_mul] at this
    rw [this]; ring
  · have e : g3om ^ l.1 * a = b := by linear_combination h
    have := congrArg (· ^ 12) e
    simpa only [mul_pow, h1, one_mul] using this

/-- **If `a¹² = b¹² ≠ 0`, exactly two of the 24 values are zero.** -/
theorem g3vals_card {a b : ℂ} (ha : a ≠ 0) (h : a ^ 12 = b ^ 12) :
    (Finset.univ.filter fun l => g3vals a b l = 0).card = 2 := by
  obtain ⟨π, hπ⟩ := g3vals_perm_a (a := b) (a' := a) b h
  have hb : b ≠ 0 := by
    rintro rfl
    rw [zero_pow (by norm_num)] at h
    exact ha (pow_eq_zero_iff (by norm_num) |>.1 h)
  have e1 : (Finset.univ.filter fun l => g3vals a b l = 0).card =
      (Finset.univ.filter fun l => g3vals b b l = 0).card := by
    refine (Finset.card_equiv π fun l => ?_).symm
    simp [hπ]
  have h6 : g3om ^ 6 = -1 := by
    have h2 : (g3om ^ 6) ^ 2 = 1 := by rw [← pow_mul]; exact g3om_prim.pow_eq_one
    rcases eq_or_eq_neg_of_sq_eq_sq _ 1 (h2.trans (one_pow 2).symm) with h3 | h3
    · exact absurd h3 (g3om_prim.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num))
    · exact h3
  have e2 : (Finset.univ.filter fun l => g3vals b b l = 0) = {6, 12} := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    unfold g3vals
    constructor
    · intro hl
      split_ifs at hl with hl'
      · left
        have e : g3om ^ l.1 = g3om ^ 6 := by
          rw [h6]; exact mul_right_cancel₀ hb (by linear_combination hl)
        exact Fin.ext (g3om_prim.pow_inj hl' (by norm_num) e)
      · right
        have e : g3om ^ (l.1 - 12) = g3om ^ 0 := by
          have : g3om ^ l.1 = g3om ^ (l.1 - 12) := by
            rw [← g3om_pow_mod, ← g3om_pow_mod (l.1 - 12)]; congr 1; omega
          rw [← this, pow_zero]; exact mul_right_cancel₀ hb (by linear_combination hl)
        have := g3om_prim.pow_inj (by omega) (by norm_num) e
        exact Fin.ext (by change l.1 = 12; omega)
    · rintro (rfl | rfl)
      · change g3om ^ 6 * b + (if (6 : ℕ) < 12 then b else -b) = 0
        rw [h6]; norm_num
      · change g3om ^ 12 * b + (if (12 : ℕ) < 12 then b else -b) = 0
        rw [g3om_prim.pow_eq_one]; norm_num
  rw [e1, e2]
  rfl

end GWMemoir
