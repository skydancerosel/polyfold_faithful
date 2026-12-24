import GWMemoir.General.RegularityCylinder

/-!
# Regularity of the solutions of `∂_s v + J(v) ∂_t v = g` on half-cylinders

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.4, Proposition 4.18: if `v` of class
`(k, δ)` on `[0, ∞) × S¹` solves `v_s + J(v) v_t = g`, `J` a smooth almost complex structure, with `g` of class
`(k, δ')`, `0 < δ ≤ δ' < 2π`, `k ≥ 3`, then `v` is of class `(k + 1, δ')`; and the interior regularity.

The weight is improved first: `v_s + J(c) v_t = g - (J(v) - J(c)) v_t`, `c` the asymptotic constant, has a
right-hand side of class `(k - 1, min(2δ, δ'))`, and the solutions of the equation with constant coefficients on the
cylinder are unique.  For the regularity let `C(y) = ½ (1 - J(c) J(y))`; then `C(y) J(y) = J(c) C(y)` and `C(c) = 1`, and
`cylClass_succ_of_equation` applies to `e^{δ' s} (v - c)`.

* **`exists_quasilinear_regularity`**: the equation on the whole cylinder, for solutions close to a constant.
* **`EndClass.improve_weight`**, **`EndClass.regularity`**: the end of a half-cylinder (Proposition 4.18).
* **`polar_regularity`**: the interior regularity, for functions of `e^{-2π(s+it)}`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology Real NNReal
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

local notation "β" => Real.smoothTransition

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ} {δ δ' : ℝ} {M : E → E →L[ℝ] E} {c : E}

/-! ## 1. The equation on the cylinder -/

/-- **Regularity for `∂_s w + J(c + D) ∂_t w = F`** on the cylinder, for coefficients `D` of class `(k, 0)` with
small values. -/
theorem exists_quasilinear_regularity (hk : 3 ≤ k) (hM : ∀ᶠ y in 𝓝 c, ContDiffAt ℝ ∞ M y)
    (hsq : ∀ᶠ y in 𝓝 c, ∀ v, M y (M y v) = -v) : ∃ r > 0,
    ∀ {D w F : ℝ × ℝ → E} {a : ℝ}, CylClass k 0 D → (∀ p : ℝ × ℝ, p.1 ≤ a → D p = 0) → (∀ p, ‖D p‖ < r) →
      CylClass k 0 w → CylClass k 0 F →
      (∀ p, fderiv ℝ w p (1, 0) + M (c + D p) (fderiv ℝ w p (0, 1)) = F p) → CylClass (k + 1) 0 w := by
  set J₀ := M c with hJ₀
  have hJ : ∀ v, J₀ (J₀ v) = -v := hsq.self_of_nhds
  set C : E → E →L[ℝ] E := fun y => (1 / 2 : ℝ) • (1 - J₀.comp (M (c + y))) with hC
  have hC0 : C 0 = 1 := by
    ext v
    simp only [hC, add_zero, ← hJ₀, smul_apply, sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply, hJ]
    module
  have ht : Tendsto (fun y : E => c + y) (𝓝 0) (𝓝 c) := by
    have : Continuous fun y : E => c + y := by fun_prop
    simpa using this.tendsto 0
  have hCs : ∀ᶠ y in 𝓝 (0 : E), ContDiffAt ℝ ∞ C y := by
    filter_upwards [ht.eventually hM] with y hy
    have h1 : ContDiffAt ℝ ∞ (fun y : E => M (c + y)) y := ContDiffAt.comp y hy (by fun_prop)
    have h2 : ContDiffAt ℝ ∞ (fun y : E => (1 : E →L[ℝ] E) - J₀.comp (M (c + y))) y :=
      contDiffAt_const.sub (contDiffAt_const.clm_comp h1)
    exact h2.const_smul (1 / 2 : ℝ)
  have hCu : ∀ᶠ y in 𝓝 (0 : E), IsUnit (C y) :=
    hCs.self_of_nhds.continuousAt.eventually (by rw [hC0]; exact Units.isOpen.mem_nhds isUnit_one)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hCs.and (hCu.and (ht.eventually hsq)))
  refine ⟨r, hr, fun {D w F a} hD hD0 hDr hw hF heq => ?_⟩
  have hb : ∀ p, D p ∈ Metric.ball (0 : E) r := fun p => mem_ball_zero_iff.2 (hDr p)
  have h0b : (0 : E) ∈ Metric.ball (0 : E) r := Metric.mem_ball_self hr
  have hs1 : ContDiffOn ℝ ∞ C (Metric.ball 0 r) := fun y hy => (hball y hy).1.contDiffWithinAt
  have hs2 : ContDiffOn ℝ ∞ (fun y => Ring.inverse (C y)) (Metric.ball 0 r) := fun y hy => by
    obtain ⟨e, he⟩ := (hball y hy).2.1
    have h2 : ContDiffAt ℝ ∞ Ring.inverse (C y) := by rw [← he]; exact contDiffAt_ringInverse ℝ e
    exact (h2.comp y (hball y hy).1).contDiffWithinAt
  have k1 := hD.comp_sub hk hD0 Metric.isOpen_ball h0b hs1 hb
  have k2 := hD.comp_sub hk hD0 Metric.isOpen_ball h0b hs2 hb
  rw [hC0] at k1
  simp only [hC0, Ring.inverse_one] at k2
  have hCF : CylClass k 0 fun p => C (D p) (F p) := by
    have h := (k1.bilin hk (by omega) le_rfl hF (ContinuousLinearMap.id ℝ (E →L[ℝ] E))).mono le_rfl
      le_rfl (by simp) |>.add hF
    have e : (fun p => (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) (C (D p) - 1) (F p) + F p) =
        fun p => C (D p) (F p) := by
      funext p; simp
    rwa [e] at h
  refine cylClass_succ_of_equation hk hJ k1 k2
    (fun p => Ring.mul_inverse_cancel _ (hball _ (hb p)).2.1)
    (fun p => Ring.inverse_mul_cancel _ (hball _ (hb p)).2.1) hw hCF fun p => ?_
  rw [← heq p, map_add]
  congr 1
  have h3 := (hball _ (hb p)).2.2
  simp only [hC, smul_apply, sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply, map_smul, map_sub, hJ, h3, map_neg]
  module

/-! ## 2. Cut-offs in `s` -/

section Cut

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {y : ℝ × ℝ → V}

/-- The cut-offs of a function of class `(k, δ)` at the end. -/
lemma cylClass_cut (h : P1WiEnd k δ y) :
    ∃ s₀ : ℝ, ∀ s, s₀ ≤ s → CylClass k δ fun p => β (p.1 - s) • y p := by
  have hδ := h.nonneg
  obtain ⟨s₀, h1, h2, h3⟩ := h
  refine ⟨s₀, fun s hs => ⟨?_, fun a t => ?_, fun ℓ => (h3 s hs ℓ).congr' fun p => by simp⟩⟩
  · refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases hp : s₀ ≤ p.1
    · exact ContinuousAt.smul (by fun_prop) (h1 p hp)
    · push Not at hp
      refine (continuousAt_const (y := (0 : V))).congr ?_
      filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hp)] with q hq
      have hq' : q.1 < s₀ := hq
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
  · by_cases ha : s₀ ≤ a
    · simp only [h2 a t ha]
    · push Not at ha
      simp only
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul, zero_smul]

lemma contDiff_beta_sub (s : ℝ) : ContDiff ℝ ∞ fun r : ℝ => β (r - s) :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

/-- The derivative of the cut-off function. -/
def dcut (s r : ℝ) : ℝ := deriv (fun r : ℝ => β (r - s)) r

lemma contDiff_dcut (s : ℝ) : ContDiff ℝ ∞ (dcut s) :=
  (contDiff_infty_iff_deriv.1 (contDiff_beta_sub s)).2

lemma dcut_of_le {s r : ℝ} (h : r ≤ s) : dcut s r = 0 := by
  have hcl : IsClosed {r | dcut s r = 0} := isClosed_eq (contDiff_dcut s).continuous continuous_const
  refine (closure_minimal (s := Iio s) (fun x hx => ?_) hcl) (by rw [closure_Iio]; exact h)
  have : (fun r : ℝ => β (r - s)) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds hx] with q hq
    exact Real.smoothTransition.zero_of_nonpos (by linarith [mem_Iio.1 hq])
  change deriv _ x = 0
  rw [this.deriv_eq, deriv_const]

lemma dcut_of_ge {s r : ℝ} (h : s + 1 ≤ r) : dcut s r = 0 := by
  have hcl : IsClosed {r | dcut s r = 0} := isClosed_eq (contDiff_dcut s).continuous continuous_const
  refine (closure_minimal (s := Ioi (s + 1)) (fun x hx => ?_) hcl) (by rw [closure_Ioi]; exact h)
  have : (fun r : ℝ => β (r - s)) =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [Ioi_mem_nhds hx] with q hq
    exact Real.smoothTransition.one_of_one_le (by linarith [mem_Ioi.1 hq])
  change deriv _ x = 0
  rw [this.deriv_eq, deriv_const]

/-- The partial derivatives of `β(s - s₁) y`. -/
lemma fderiv_cut {s₀ s₁ : ℝ} (hs : s₀ < s₁) (hd : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → DifferentiableAt ℝ y p) (p : ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ => β (p.1 - s₁) • y p) p (1, 0) =
        β (p.1 - s₁) • fderiv ℝ y p (1, 0) + dcut s₁ p.1 • y p ∧
      fderiv ℝ (fun p : ℝ × ℝ => β (p.1 - s₁) • y p) p (0, 1) = β (p.1 - s₁) • fderiv ℝ y p (0, 1) := by
  by_cases hp : s₀ ≤ p.1
  · have h1 : HasFDerivAt (fun p : ℝ × ℝ => β (p.1 - s₁))
        (dcut s₁ p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      (((contDiff_beta_sub s₁).differentiable (by simp) p.1).hasDerivAt.comp_hasFDerivAt p
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt)
    have h2 := (h1.smul (hd p hp).hasFDerivAt).fderiv
    have h3 : fderiv ℝ (fun p : ℝ × ℝ => β (p.1 - s₁) • y p) p = _ := h2
    rw [h3]
    constructor <;> simp
  · push Not at hp
    have h1 : (fun p : ℝ × ℝ => β (p.1 - s₁) • y p) =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hp)] with q hq
      have hq' : q.1 < s₀ := hq
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
    rw [h1.fderiv_eq, dcut_of_le (by linarith), Real.smoothTransition.zero_of_nonpos (by linarith)]
    simp

/-- A smooth function of `s` with bounded support times a function of class `k` has every weight. -/
lemma cylClass_dcut {s : ℝ} (h : CylClass k δ y) (hδ' : 0 ≤ δ') :
    CylClass k δ' fun p => dcut s p.1 • y p := by
  refine CylClass.of_local (a := s) (b := s + 1) (fun a t => by simp only [h.per]) (fun p hp => ?_)
    (fun z => (h.loc z).smul (Eventually.of_forall fun p =>
      ((contDiff_dcut s).comp contDiff_fst).contDiffAt)) hδ'
  rw [mem_Icc, not_and_or, not_le, not_le] at hp
  rcases hp with hp | hp
  · rw [dcut_of_le hp.le, zero_smul]
  · rw [dcut_of_ge hp.le, zero_smul]

lemma dcut_smul_beta {a b x : ℝ} (hab : a + 1 ≤ b) (v : V) : dcut b x • β (x - a) • v = dcut b x • v := by
  by_cases hx : x ≤ b
  · rw [dcut_of_le hx, zero_smul, zero_smul]
  · push Not at hx
    rw [Real.smoothTransition.one_of_one_le (show 1 ≤ x - a by linarith), one_smul]

/-- From the cut-off to the class at the end. -/
lemma endClass_of_cut {s : ℝ} (h : CylClass k δ fun p => β (p.1 - s) • y p) : P1WiEnd k δ y :=
  h.end_.congr (s₁ := s + 1) fun p hp => by
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul]

/-- Functions of class `k ≥ 3` at the end are differentiable there. -/
lemma differentiableAt_of_end (hk : 3 ≤ k) (h : P1WiEnd k δ y) :
    ∃ s₀ : ℝ, ∀ p : ℝ × ℝ, s₀ ≤ p.1 → DifferentiableAt ℝ y p := by
  obtain ⟨s₀, h0⟩ := cylClass_cut h
  refine ⟨s₀ + 2, fun p hp => ?_⟩
  refine (((h0 s₀ le_rfl).contDiff_one hk).differentiable (by simp) p).congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds (show s₀ + 1 < p.1 by linarith))]
    with q hq
  have hq' : s₀ + 1 < q.1 := hq
  rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul]

end Cut

/-! ## 3. The end of a half-cylinder -/

section EndReg

variable {v g : ℝ × ℝ → E}

/-- **The weight of a solution improves** from `δ` to `min(2δ, δ')`. -/
theorem EndClass.improve_weight_step (hk : 3 ≤ k) (h0 : 0 < δ) (hδ : δ ≤ δ') (h1 : δ' < 2 * π)
    (hM : ∀ᶠ y in 𝓝 c, ContDiffAt ℝ ∞ M y) (hsq : ∀ᶠ y in 𝓝 c, ∀ v, M y (M y v) = -v)
    (hv : EndClass k δ v c) (hg : P1WiEnd k δ' g)
    (heq : ∃ s₀ : ℝ, ∀ p : ℝ × ℝ, s₀ ≤ p.1 →
      fderiv ℝ v p (1, 0) + M (v p) (fderiv ℝ v p (0, 1)) = g p) :
    EndClass k (min (2 * δ) δ') v c := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  set δ₂ := min (2 * δ) δ' with hδ₂
  have h02 : δ ≤ δ₂ := le_min (by linarith) hδ
  have hδ' : 0 ≤ δ₂ := h0.le.trans h02
  set J₀ := M c with hJ₀
  have hJ : ∀ v, J₀ (J₀ v) = -v := hsq.self_of_nhds
  set y : ℝ × ℝ → E := fun p => v p - c with hy
  have hye : P1WiEnd (n + 1) δ y := hv
  have hMe : P1WiEnd (n + 1) δ fun p => M (v p) - J₀ := hv.comp hk hM
  obtain ⟨a₁, k1⟩ := cylClass_cut hye
  obtain ⟨a₂, k2⟩ := cylClass_cut hMe
  obtain ⟨a₃, k3⟩ := cylClass_cut hg
  obtain ⟨a₄, k4⟩ := differentiableAt_of_end hk hye
  obtain ⟨a₅, k5⟩ := heq
  obtain ⟨a, l1, l2, l3, l4, l5⟩ : ∃ a, a₁ ≤ a ∧ a₂ ≤ a ∧ a₃ ≤ a ∧ a₄ ≤ a ∧ a₅ ≤ a := by
    refine ⟨max a₁ (max a₂ (max a₃ (max a₄ a₅))), ?_⟩
    simp
  have hyv : ∀ p w, fderiv ℝ y p w = fderiv ℝ v p w := fun p w => by
    rw [show y = fun p => v p - c from rfl, fderiv_sub_const]
  set Y₀ : ℝ × ℝ → E := fun p => β (p.1 - (a + 1)) • y p with hY₀
  set Y : ℝ × ℝ → E := fun p => β (p.1 - (a + 2)) • y p with hY
  have m0 : CylClass (n + 1) δ Y₀ := k1 _ (by linarith)
  have m1 : CylClass (n + 1) δ Y := k1 _ (by linarith)
  have d0 := fderiv_cut (y := y) (s₀ := a) (s₁ := a + 1) (by linarith) fun p hp => k4 p (by linarith)
  have d1 := fderiv_cut (y := y) (s₀ := a) (s₁ := a + 2) (by linarith) fun p hp => k4 p (by linarith)
  -- the right-hand side
  have r1 : CylClass n δ₂ fun p => β (p.1 - (a + 2)) • g p :=
    (k3 _ (by linarith)).mono (by omega) hδ' (min_le_right _ _)
  have r2 : CylClass n δ₂ fun p => (β (p.1 - (a + 2)) • (M (v p) - J₀)) (fderiv ℝ Y₀ p (0, 1)) :=
    ((k2 _ (by linarith)).bilin hk (by omega) (by omega) (CylClass.fderiv_t (by omega) m0)
      (ContinuousLinearMap.id ℝ (E →L[ℝ] E))).mono le_rfl hδ' ((min_le_left _ _).trans (by linarith))
  have r3 : CylClass n δ₂ fun p => dcut (a + 2) p.1 • Y₀ p :=
    cylClass_dcut (m0.mono (by omega) h0.le le_rfl) hδ'
  set H : ℝ × ℝ → E := fun p => (1 / 2 : ℝ) • (β (p.1 - (a + 2)) • g p -
    (β (p.1 - (a + 2)) • (M (v p) - J₀)) (fderiv ℝ Y₀ p (0, 1)) + dcut (a + 2) p.1 • Y₀ p) with hH
  have hHc : CylClass n δ₂ H := ((r1.sub r2).add r3).const_smul _
  have hYeq : ∀ p, dbarC J₀ Y p = H p := fun p => by
    have e1 := (d1 p).1
    have e2 := (d1 p).2
    have e3 := (d0 p).2
    simp only [dbarC, hH]
    rw [e1, e2, e3, show Y₀ p = β (p.1 - (a + 1)) • y p from rfl, dcut_smul_beta (by linarith)]
    congr 1
    by_cases hp : p.1 ≤ a + 2
    · rw [Real.smoothTransition.zero_of_nonpos (show p.1 - (a + 2) ≤ 0 by linarith)]; simp
    · push Not at hp
      have e := k5 p (by linarith)
      rw [Real.smoothTransition.one_of_one_le (show 1 ≤ p.1 - (a + 1) by linarith), hyv, hyv, ← e]
      simp only [one_smul, map_smul, smul_apply, sub_apply]
      module
  obtain ⟨c', h, hh, hhe⟩ := exists_solution hJ (h0.trans_le h02) ((min_le_right _ _).trans_lt h1)
    (by omega : 2 ≤ n) hHc
  have ha0 : AsymClass 3 δ 0 Y := by
    unfold AsymClass; simpa using m1.mono hk h0.le le_rfl
  obtain ⟨e1, e2⟩ := solution_unique hJ h0 (hδ.trans_lt h1) ha0 (hh.mono hk h0.le h02)
    fun p => (hYeq p).trans (hhe p).symm
  refine endClass_of_cut (s := a + 2) (y := y) ?_
  have : CylClass (n + 1) δ₂ Y := by
    have h3 := hh
    rw [← e1, ← e2] at h3
    unfold AsymClass at h3; simpa using h3
  exact this

/-- **The weight of a solution is the weight of the right-hand side.** -/
theorem EndClass.improve_weight (hk : 3 ≤ k) (h0 : 0 < δ) (hδ : δ ≤ δ') (h1 : δ' < 2 * π)
    (hM : ∀ᶠ y in 𝓝 c, ContDiffAt ℝ ∞ M y) (hsq : ∀ᶠ y in 𝓝 c, ∀ v, M y (M y v) = -v)
    (hv : EndClass k δ v c) (hg : P1WiEnd k δ' g)
    (heq : ∃ s₀ : ℝ, ∀ p : ℝ × ℝ, s₀ ≤ p.1 →
      fderiv ℝ v p (1, 0) + M (v p) (fderiv ℝ v p (0, 1)) = g p) :
    EndClass k δ' v c := by
  have key : ∀ n : ℕ, ∀ δ, 0 < δ → δ ≤ δ' → δ' ≤ 2 ^ n * δ → EndClass k δ v c → EndClass k δ' v c := by
    intro n
    induction n with
    | zero =>
      intro δ h0 hδ hn hv
      obtain rfl : δ = δ' := le_antisymm hδ (by simpa using hn)
      exact hv
    | succ n ih =>
      intro δ h0 hδ hn hv
      have h2 := hv.improve_weight_step hk h0 hδ h1 hM hsq hg heq
      refine ih _ (lt_min (by linarith) (h0.trans_le hδ)) (min_le_right _ _) ?_ h2
      rcases le_total (2 * δ) δ' with h | h
      · rw [min_eq_left h]; rw [pow_succ] at hn; linarith
      · rw [min_eq_right h]
        exact le_mul_of_one_le_left (h0.le.trans hδ) (one_le_pow₀ (by norm_num))
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (δ' / δ) (show (1 : ℝ) < 2 by norm_num)
  exact key n δ h0 hδ ((div_lt_iff₀ h0).1 hn).le hv

/-- **Proposition 4.18**: `v` of class `(k, δ)` at the end, with `v_s + J(v) v_t = g` of class `(k, δ')`,
`0 < δ ≤ δ' < 2π`, `k ≥ 3`, is of class `(k + 1, δ')`. -/
theorem EndClass.regularity (hk : 3 ≤ k) (h0 : 0 < δ) (hδ : δ ≤ δ') (h1 : δ' < 2 * π)
    (hM : ∀ᶠ y in 𝓝 c, ContDiffAt ℝ ∞ M y) (hsq : ∀ᶠ y in 𝓝 c, ∀ v, M y (M y v) = -v)
    (hv : EndClass k δ v c) (hg : P1WiEnd k δ' g)
    (heq : ∃ s₀ : ℝ, ∀ p : ℝ × ℝ, s₀ ≤ p.1 →
      fderiv ℝ v p (1, 0) + M (v p) (fderiv ℝ v p (0, 1)) = g p) :
    EndClass (k + 1) δ' v c := by
  have hδ' : 0 ≤ δ' := h0.le.trans hδ
  have hv' := hv.improve_weight hk h0 hδ h1 hM hsq hg heq
  obtain ⟨r, hr, hreg⟩ := exists_quasilinear_regularity hk hM hsq
  set y : ℝ × ℝ → E := fun p => v p - c with hy
  have hye : P1WiEnd k δ' y := hv'
  obtain ⟨a₁, k1⟩ := cylClass_cut hye
  obtain ⟨a₂, k2⟩ := hv'.eventually hk (Metric.ball_mem_nhds c hr)
  obtain ⟨a₃, k3⟩ := cylClass_cut hg
  obtain ⟨a₄, k4⟩ := differentiableAt_of_end hk hye
  obtain ⟨a₅, k5⟩ := heq
  obtain ⟨a, l0, l1, l2, l3, l4, l5⟩ : ∃ a, 0 ≤ a ∧ a₁ ≤ a ∧ a₂ ≤ a ∧ a₃ ≤ a ∧ a₄ ≤ a ∧ a₅ ≤ a := by
    refine ⟨max 0 (max a₁ (max a₂ (max a₃ (max a₄ a₅)))), ?_⟩
    simp
  have hyv : ∀ p w, fderiv ℝ y p w = fderiv ℝ v p w := fun p w => by
    rw [show y = fun p => v p - c from rfl, fderiv_sub_const]
  set D : ℝ × ℝ → E := fun p => β (p.1 - (a + 1)) • y p with hD
  set Y : ℝ × ℝ → E := fun p => β (p.1 - (a + 2)) • y p with hY
  have m0 : CylClass k δ' D := k1 _ (by linarith)
  have m1 : CylClass k δ' Y := k1 _ (by linarith)
  have d1 := fderiv_cut (y := y) (s₀ := a) (s₁ := a + 2) (by linarith) fun p hp => k4 p (by linarith)
  have hY0 : ∀ p : ℝ × ℝ, p.1 ≤ a + 2 → Y p = 0 := fun p hp => by
    simp only [hY]; rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
  have hD0 : ∀ p : ℝ × ℝ, p.1 ≤ a + 1 → D p = 0 := fun p hp => by
    simp only [hD]; rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
  have hDr : ∀ p, ‖D p‖ < r := fun p => by
    by_cases hp : p.1 ≤ a + 1
    · rw [hD0 p hp, norm_zero]; exact hr
    · push Not at hp
      have h3 := k2 p (by linarith)
      rw [mem_ball_iff_norm] at h3
      refine lt_of_le_of_lt ?_ h3
      simp only [hD]
      rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  set W : ℝ × ℝ → E := fun p => Real.exp (δ' * p.1) • Y p with hW
  have hWc : CylClass k 0 W := m1.exp_smul fun p hp => hY0 p (by linarith)
  set R : ℝ × ℝ → E := fun p => β (p.1 - (a + 2)) • g p + dcut (a + 2) p.1 • D p with hR
  have hRc : CylClass k δ' R := (k3 _ (by linarith)).add (cylClass_dcut m0 hδ')
  have hR0 : ∀ p : ℝ × ℝ, p.1 ≤ 0 → R p = 0 := fun p hp => by
    simp only [hR]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), dcut_of_le (by linarith), zero_smul, zero_smul,
      add_zero]
  have hFc : CylClass k 0 fun p => Real.exp (δ' * p.1) • R p + δ' • W p :=
    (hRc.exp_smul hR0).add (hWc.const_smul δ')
  have hYd : ∀ p, DifferentiableAt ℝ Y p := fun p => (m1.contDiff_one hk).differentiable (by simp) p
  have hWd : ∀ p : ℝ × ℝ, fderiv ℝ W p (1, 0) =
      Real.exp (δ' * p.1) • fderiv ℝ Y p (1, 0) + δ' • W p ∧
      fderiv ℝ W p (0, 1) = Real.exp (δ' * p.1) • fderiv ℝ Y p (0, 1) := fun p => by
    have e1 : HasDerivAt (fun s => Real.exp (δ' * s)) (Real.exp (δ' * p.1) * δ') p.1 := by
      simpa using ((hasDerivAt_id p.1).const_mul δ').exp
    have e2 : HasFDerivAt (fun p : ℝ × ℝ => Real.exp (δ' * p.1))
        ((Real.exp (δ' * p.1) * δ') • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      e1.comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have e3 : fderiv ℝ W p = _ := (e2.smul (hYd p).hasFDerivAt).fderiv
    rw [e3]
    constructor
    · simp only [hW]; simp [mul_comm, mul_smul]
    · simp
  have hWreg := hreg (m0.mono le_rfl le_rfl hδ') hD0 hDr hWc hFc fun p => by
    have e1 := (d1 p).1
    have e2 := (d1 p).2
    rw [(hWd p).1, (hWd p).2, map_smul, e1, e2]
    have e4 : dcut (a + 2) p.1 • D p = dcut (a + 2) p.1 • y p := dcut_smul_beta (by linarith) _
    simp only [hR]
    rw [e4]
    by_cases hp : p.1 ≤ a + 2
    · rw [Real.smoothTransition.zero_of_nonpos (show p.1 - (a + 2) ≤ 0 by linarith), dcut_of_le hp]; simp
    · push Not at hp
      have e := k5 p (by linarith)
      have e5 : c + D p = v p := by
        simp only [hD, hy]
        rw [Real.smoothTransition.one_of_one_le (show 1 ≤ p.1 - (a + 1) by linarith), one_smul]; abel
      rw [hyv, hyv, ← e, e5, map_smul]
      module
  refine endClass_of_cut (s := a + 2) (y := y) ?_
  have h4 := hWreg.exp_neg_smul hδ' fun p hp => by
    simp only [hW]; rw [hY0 p (by linarith), smul_zero]
  have h5 : (fun p : ℝ × ℝ => Real.exp (-δ' * p.1) • W p) = Y := by
    funext p
    simp only [hW]
    rw [smul_smul, ← Real.exp_add]; simp
  rw [h5] at h4
  exact h4

end EndReg

/-! ## 4. The interior -/

section Interior

variable {v g : ℝ × ℝ → E} {ζ₀ : ℂ}

private lemma norm_polar (p : ℝ × ℝ) : ‖expPolar p‖ = Real.exp (-(2 * π) * p.1) := by
  rw [expPolar, Complex.norm_exp]; congr 1; simp

/-- Smooth periodic functions with support over a ball in the punctured plane cut off to the class `H^k`. -/
private lemma cylClass_polar_cut {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {ρ ρ' : ℝ} (hρ : ρ < ρ') (hρ' : ρ' ≤ ‖ζ₀‖ / 2) (h0 : ζ₀ ≠ 0) {Θ : ℝ × ℝ → ℝ} (hΘ : ContDiff ℝ ∞ Θ)
    (hΘp : ∀ s t, Θ (s, t + 1) = Θ (s, t))
    (hΘ0 : ∀ p, expPolar p ∉ Metric.closedBall ζ₀ ρ → Θ p = 0) {A : ℝ × ℝ → V}
    (hAp : ∀ s t, A (s, t + 1) = A (s, t))
    (hA : ∀ p, expPolar p ∈ Metric.ball ζ₀ ρ' → SobInvAt saGL k A p) :
    CylClass k 0 (fun p => Θ p • A p) := by
  have hz : 0 < ‖ζ₀‖ := norm_pos_iff.2 h0
  refine CylClass.of_local (a := Real.log (2 * ‖ζ₀‖) / -(2 * π)) (b := Real.log (‖ζ₀‖ / 2) / -(2 * π))
    (fun s t => by simp only [hΘp, hAp]) (fun p hp => ?_) (fun p => ?_) le_rfl
  · by_contra hne
    have h1 : expPolar p ∈ Metric.closedBall ζ₀ ρ := by
      by_contra h2; exact hne (by rw [hΘ0 p h2, zero_smul])
    rw [mem_closedBall_iff_norm] at h1
    have h2 : ‖expPolar p‖ ≤ 2 * ‖ζ₀‖ := by
      have := norm_sub_norm_le (expPolar p) ζ₀; linarith
    have h3 : ‖ζ₀‖ / 2 ≤ ‖expPolar p‖ := by
      have := norm_sub_norm_le ζ₀ (expPolar p)
      rw [norm_sub_rev] at this; linarith
    rw [norm_polar] at h2 h3
    have h4 := (Real.le_log_iff_exp_le (by positivity)).2 h2
    have h5 := (Real.log_le_iff_le_exp (by positivity)).2 h3
    have hπ : -(2 * π) < 0 := by linarith [Real.pi_pos]
    refine hp ⟨?_, ?_⟩
    · rw [div_le_iff_of_neg hπ]; linarith
    · rw [le_div_iff_of_neg hπ]; linarith
  · by_cases hp : expPolar p ∈ Metric.ball ζ₀ ρ'
    · exact (hA p hp).smul (Eventually.of_forall fun q => hΘ.contDiffAt)
    · refine (sobInvAt_const saGL (0 : V) p).congr ?_
      have h1 : expPolar p ∈ (Metric.closedBall ζ₀ ρ)ᶜ := fun h2 =>
        hp (Metric.closedBall_subset_ball hρ h2)
      filter_upwards [continuous_expPolar.continuousAt.preimage_mem_nhds
        (Metric.isClosed_closedBall.isOpen_compl.mem_nhds h1)] with q hq
      rw [hΘ0 q hq, zero_smul]

/-- **Interior regularity**, for functions on the punctured plane written in the coordinates
`e^{-2π(s+it)}`: if near `ζ₀ ≠ 0` the functions `v`, `g` are of class `H^k_loc`, `k ≥ 3`, and
`v_s + J(v) v_t = g`, then `v` is of class `H^{k+1}_loc` at the points over `ζ₀`. -/
theorem polar_regularity (hk : 3 ≤ k) (hM : ∀ᶠ y in 𝓝 c, ContDiffAt ℝ ∞ M y)
    (hsq : ∀ᶠ y in 𝓝 c, ∀ v, M y (M y v) = -v) (h0 : ζ₀ ≠ 0)
    (hvp : ∀ s t, v (s, t + 1) = v (s, t)) (hgp : ∀ s t, g (s, t + 1) = g (s, t))
    (h : ∀ᶠ ζ in 𝓝 ζ₀, ∀ p, expPolar p = ζ → SobInvAt saGL k v p ∧ SobInvAt saGL k g p ∧
      fderiv ℝ v p (1, 0) + M (v p) (fderiv ℝ v p (0, 1)) = g p)
    (hc : ∀ U ∈ 𝓝 c, ∀ᶠ ζ in 𝓝 ζ₀, ∀ p, expPolar p = ζ → v p ∈ U) {p₀ : ℝ × ℝ} (hp₀ : expPolar p₀ = ζ₀) :
    SobInvAt saGL (k + 1) v p₀ := by
  obtain ⟨r₁, hr₁, hreg⟩ := exists_quasilinear_regularity hk hM hsq
  obtain ⟨r₂, hr₂, hM2⟩ := Metric.eventually_nhds_iff_ball.1 hM
  set r := min r₁ r₂ with hrd
  have hr : 0 < r := lt_min hr₁ hr₂
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h.and (hc _ (Metric.ball_mem_nhds c hr)))
  have hz : 0 < ‖ζ₀‖ := norm_pos_iff.2 h0
  set ρ := min ε (‖ζ₀‖ / 2) with hρ
  have hρ0 : 0 < ρ := lt_min hε (by positivity)
  have hρz : ρ ≤ ‖ζ₀‖ / 2 := min_le_right _ _
  have hbρ : ∀ p, expPolar p ∈ Metric.ball ζ₀ ρ → (SobInvAt saGL k v p ∧ SobInvAt saGL k g p ∧
      fderiv ℝ v p (1, 0) + M (v p) (fderiv ℝ v p (0, 1)) = g p) ∧ ‖v p - c‖ < r := fun p hp => by
    obtain ⟨h1, h2⟩ := hb _ (Metric.ball_subset_ball (min_le_left _ _) hp)
    exact ⟨h1 p rfl, mem_ball_iff_norm.1 (h2 p rfl)⟩
  let χ : ContDiffBump ζ₀ := ⟨ρ / 5, 2 * ρ / 5, by positivity, by linarith⟩
  let χ₁ : ContDiffBump ζ₀ := ⟨3 * ρ / 5, 4 * ρ / 5, by positivity, by linarith⟩
  have hes : ContDiff ℝ ∞ expPolar := by
    unfold expPolar
    exact Complex.contDiff_exp.comp (contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp contDiff_fst).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)))
  set Θ : ℝ × ℝ → ℝ := fun p => χ (expPolar p) with hΘ
  set Θ₁ : ℝ × ℝ → ℝ := fun p => χ₁ (expPolar p) with hΘ₁
  have hΘs : ContDiff ℝ ∞ Θ := χ.contDiff.comp hes
  have hΘ₁s : ContDiff ℝ ∞ Θ₁ := χ₁.contDiff.comp hes
  have hΘp : ∀ s t, Θ (s, t + 1) = Θ (s, t) := fun s t => by simp only [hΘ, expPolar_add_one]
  have hΘ₁p : ∀ s t, Θ₁ (s, t + 1) = Θ₁ (s, t) := fun s t => by simp only [hΘ₁, expPolar_add_one]
  have hΘ0 : ∀ p, expPolar p ∉ Metric.closedBall ζ₀ (2 * ρ / 5) → Θ p = 0 := fun p hp =>
    χ.zero_of_le_dist (by rw [Metric.mem_closedBall, not_le] at hp; exact hp.le)
  have hΘ₁0 : ∀ p, expPolar p ∉ Metric.closedBall ζ₀ (4 * ρ / 5) → Θ₁ p = 0 := fun p hp =>
    χ₁.zero_of_le_dist (by rw [Metric.mem_closedBall, not_le] at hp; exact hp.le)
  have hΘd0 : ∀ p w, expPolar p ∉ Metric.closedBall ζ₀ (2 * ρ / 5) → fderiv ℝ Θ p w = 0 := fun p w hp => by
    have : Θ =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [continuous_expPolar.continuousAt.preimage_mem_nhds
        (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hp)] with q hq using hΘ0 q hq
    rw [this.fderiv_eq]; simp
  have hΘds : ∀ w : ℝ × ℝ, ContDiff ℝ ∞ fun p => fderiv ℝ Θ p w := fun w =>
    (hΘs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hΘdp : ∀ (w : ℝ × ℝ) s t, fderiv ℝ Θ (s, t + 1) w = fderiv ℝ Θ (s, t) w := fun w s t => by
    have e : (fun q : ℝ × ℝ => Θ (q + (0, 1))) = Θ := funext fun q => by
      obtain ⟨a, b⟩ := q; simpa using hΘp a b
    have e2 := fderiv_comp_add_right (𝕜 := ℝ) (f := Θ) (x := (s, t)) ((0, 1) : ℝ × ℝ)
    rw [e] at e2
    rw [e2]; simp
  set y : ℝ × ℝ → E := fun p => v p - c with hy
  have hyp : ∀ s t, y (s, t + 1) = y (s, t) := fun s t => by simp only [hy, hvp]
  have hyl : ∀ p, expPolar p ∈ Metric.ball ζ₀ ρ → SobInvAt saGL k y p := fun p hp =>
    ((hbρ p hp).1.1.add (sobInvAt_const saGL (-c) p)).congr
      (Eventually.of_forall fun q => by simp [hy, sub_eq_add_neg])
  have c1 : (2 * ρ / 5) < ρ := by linarith
  have c2 : (4 * ρ / 5) < ρ := by linarith
  have hD := cylClass_polar_cut c2 hρz h0 hΘ₁s hΘ₁p hΘ₁0 hyp hyl
  have hw := cylClass_polar_cut c1 hρz h0 hΘs hΘp hΘ0 hyp hyl
  have hg := cylClass_polar_cut c1 hρz h0 hΘs hΘp hΘ0 hgp fun p hp => (hbρ p hp).1.2.1
  have hs := cylClass_polar_cut c1 hρz h0 (hΘds (1, 0)) (hΘdp (1, 0))
    (fun p => hΘd0 p (1, 0)) hyp hyl
  have ht := cylClass_polar_cut c1 hρz h0 (hΘds (0, 1)) (hΘdp (0, 1))
    (fun p => hΘd0 p (0, 1)) hyp hyl
  set D : ℝ × ℝ → E := fun p => Θ₁ p • y p with hDd
  set w : ℝ × ℝ → E := fun p => Θ p • y p with hwd
  have hDr : ∀ p, ‖D p‖ < r := fun p => by
    by_cases hp : expPolar p ∈ Metric.ball ζ₀ ρ
    · refine lt_of_le_of_lt ?_ (hbρ p hp).2
      simp only [hDd]
      rw [norm_smul, Real.norm_of_nonneg χ₁.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) χ₁.le_one
    · have : D p = 0 := by
        simp only [hDd]
        rw [hΘ₁0 p fun h2 => hp (Metric.closedBall_subset_ball c2 h2), zero_smul]
      rw [this, norm_zero]; exact hr
  -- `D = 0` for very negative `s`
  obtain ⟨a, ha⟩ : ∃ a : ℝ, ∀ p : ℝ × ℝ, p.1 ≤ a → D p = 0 := by
    refine ⟨Real.log (2 * ‖ζ₀‖) / -(2 * π), fun p hp => ?_⟩
    have h1 : expPolar p ∉ Metric.closedBall ζ₀ (4 * ρ / 5) := fun h2 => by
      rw [mem_closedBall_iff_norm] at h2
      have h3 : ‖expPolar p‖ < 2 * ‖ζ₀‖ := by
        have := norm_sub_norm_le (expPolar p) ζ₀
        linarith
      rw [norm_polar] at h3
      have h4 := (Real.lt_log_iff_exp_lt (by positivity)).2 h3
      have hπ : -(2 * π) < 0 := by linarith [Real.pi_pos]
      rw [le_div_iff_of_neg hπ] at hp; linarith
    simp only [hDd]; rw [hΘ₁0 p h1, zero_smul]
  -- the right-hand side
  have hMD : CylClass k 0 fun p => M (c + D p) (fderiv ℝ Θ p (0, 1) • y p) := by
    have hT : ContDiffOn ℝ ∞ (fun y => M (c + y)) (Metric.ball 0 r₂) := fun x hx => by
      have h1 : ContDiffAt ℝ ∞ M (c + x) := hM2 _ (by simpa using hx)
      exact (ContDiffAt.comp x h1 (by fun_prop)).contDiffWithinAt
    have k1 := hD.comp_sub hk ha Metric.isOpen_ball (Metric.mem_ball_self hr₂) hT fun p =>
      mem_ball_zero_iff.2 ((hDr p).trans_le (min_le_right _ _))
    have k2 := ((k1.bilin hk (by omega) le_rfl ht (ContinuousLinearMap.id ℝ (E →L[ℝ] E))).mono le_rfl
      le_rfl (by simp)).add (ht.clm (M (c + 0)))
    have e : (fun p => (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) (M (c + D p) - M (c + 0))
        (fderiv ℝ Θ p (0, 1) • y p) + M (c + 0) (fderiv ℝ Θ p (0, 1) • y p)) =
        fun p => M (c + D p) (fderiv ℝ Θ p (0, 1) • y p) := by
      funext p
      rw [ContinuousLinearMap.id_apply, sub_apply, sub_add_cancel]
    rwa [e] at k2
  have hF := (hg.add hs).add hMD
  have key := hreg hD ha (fun p => (hDr p).trans_le (min_le_left _ _)) hw hF fun p => by
    by_cases hp : expPolar p ∈ Metric.closedBall ζ₀ (2 * ρ / 5)
    · have hpb : expPolar p ∈ Metric.ball ζ₀ ρ := Metric.closedBall_subset_ball c1 hp
      obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hbρ p hpb
      have hO : expPolar ⁻¹' Metric.ball ζ₀ ρ ∈ 𝓝 p :=
        continuous_expPolar.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hpb)
      have hd : DifferentiableAt ℝ y p := (areaH_contDiffAt_of_sobInvAt saGL hk hO
        (fun q hq => (hyl q hq).1.continuousWithinAt) (hyl p hpb)).differentiableAt (by simp)
      have hyv : ∀ w, fderiv ℝ y p w = fderiv ℝ v p w := fun w => by
        rw [show y = fun p => v p - c from rfl, fderiv_sub_const]
      have hwf : ∀ u, fderiv ℝ w p u = Θ p • fderiv ℝ y p u + fderiv ℝ Θ p u • y p := fun u => by
        have e1 := (((hΘs.differentiable (by simp) p).hasFDerivAt).smul hd.hasFDerivAt).fderiv
        have e2 : fderiv ℝ w p = _ := e1
        rw [e2]; simp
      have hΘ₁1 : Θ₁ p = 1 := χ₁.one_of_mem_closedBall
        (Metric.closedBall_subset_closedBall (show 2 * ρ / 5 ≤ 3 * ρ / 5 by linarith) hp)
      have e5 : c + D p = v p := by simp only [hDd, hΘ₁1, one_smul, hy]; abel
      rw [hwf, hwf, hyv, hyv, e5, map_add, map_smul, map_smul, ← h3]
      module
    · have hw0 : w =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [continuous_expPolar.continuousAt.preimage_mem_nhds
          (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hp)] with q hq
        simp only [hwd]; rw [hΘ0 q hq, zero_smul]
      rw [hw0.fderiv_eq, hΘ0 p hp, hΘd0 p _ hp, hΘd0 p _ hp]; simp
  have hfin : (fun p => w p + c) =ᶠ[𝓝 p₀] v := by
    have h1 : expPolar p₀ ∈ Metric.ball ζ₀ (ρ / 5) := by
      rw [hp₀]; exact Metric.mem_ball_self (by positivity)
    filter_upwards [continuous_expPolar.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds h1)]
      with q hq
    have : Θ q = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hq)
    simp only [hwd, hy, this, one_smul, sub_add_cancel]
  exact ((key.loc p₀).add (sobInvAt_const saGL c p₀)).congr hfin

end Interior

end GWMemoir.General
