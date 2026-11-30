import GWMemoir.SobolevCompN

/-!
# Composition with smooth functions of several variables on `H^{k,δ}(ℝ × S¹)`, `k ≥ 3`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179: the correction term `P` of
the varying-`J` Cauchy–Riemann operator in Proposition 4.12 composes an `ℝⁿ`-valued section of
class `H^{k,δ}(ℝ × S¹)` with a smooth matrix function.  For a smooth `F : P × ℝⁿ → ℝ` with
`F (c, 0) = 0`, `k ≥ 3` and `δ ≥ 0`:

* `sobCompN_compH c u ∈ H^{k,δ}` represents `x ↦ F(c, u₁(x), …, uₙ(x))` for
  `u = (u₁, …, uₙ) ∈ (H^{k,δ})ⁿ` (`sobCompN_val_compH`).
* **`sobCompN_lipschitz_compH`**: on every ball, `‖F(c, u) - F(c, v)‖_{k,δ} ≤ C ‖u - v‖`, with
  `C` uniform for `‖c‖ ≤ ρ` (the norm on `(H^{k,δ})ⁿ` is the sup norm of the components).
* `sobCompN_bounded_compH`, `sobCompN_continuous_compH`: bounded on bounded sets, continuous.
* Without parameter (`P = ℝ`, `F` independent of `c`): **`sobCompN_compH0`**, with
  `sobCompN_val_compH0`, `sobCompN_lipschitz_compH0`, `sobCompN_bounded_compH0`.
* **The shifted composition** `sobCompN_compShift c r`, for any smooth `F : ℝⁿ → ℝ`, a constant
  `c ∈ ℝⁿ` and `r ∈ (H^{k,δ})ⁿ`: it represents `F(c + r) - F(c)`
  (`sobCompN_val_compShift`), and `‖F(c + r) - F(c)‖_{k,δ} ≤ C ‖r‖`,
  `‖(F(c + r) - F(c)) - (F(c + r') - F(c))‖_{k,δ} ≤ C ‖r - r'‖` for `‖c‖ ≤ ρ`, `‖r‖, ‖r'‖ ≤ R`
  (`sobCompN_compShift_le`, `sobCompN_compShift_lip`).

The proof passes the estimate `sobCompN_comp_lip` of `GWMemoir.SobolevCompN` to limits of test
functions, as `GWMemoir.SobolevAlgebraCompH` does for one variable.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff
open Set Filter Topology MeasureTheory Finset
open Polyfold Polyfold.CylinderSobolev GWMemoir.SobAlg

noncomputable section

namespace GWMemoir.SobCompN

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P] {n : ℕ}
  {δ : ℝ} {k : ℕ} (hk : 3 ≤ k) (hδ : 0 ≤ δ) {F : P × (Fin n → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
  (hF0 : ∀ c, F (c, 0) = 0)

/-! ## 1. The estimate for test functions, in norms -/

lemma sobCompN_sum_norm_sq_le (u : Fin n → H k hδ) : ∑ m, ‖u m‖ ^ 2 ≤ n * ‖u‖ ^ 2 := by
  have : ∑ m, ‖u m‖ ^ 2 ≤ ∑ _m : Fin n, ‖u‖ ^ 2 :=
    Finset.sum_le_sum fun m _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u m) 2
  simpa using this

include hk hF hF0 in
/-- The Lipschitz estimate for tuples of test functions, in norms. -/
lemma sobCompN_norm_toH_comp_sub_le (ρ R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ c : P, ‖c‖ ≤ ρ →
    ∀ {φ ψ : Fin n → ℝ × ℝ → ℝ} (hφ : ∀ m, IsTest (φ m)) (hψ : ∀ m, IsTest (ψ m)),
      ‖(fun m => toH k hδ (hφ m))‖ ≤ R → ‖(fun m => toH k hδ (hψ m))‖ ≤ R →
      ‖toH k hδ (sobCompN_isTest_comp hF hF0 c hφ) -
        toH k hδ (sobCompN_isTest_comp hF hF0 c hψ)‖ ≤
        C * ‖(fun m => toH k hδ (hφ m)) - (fun m => toH k hδ (hψ m))‖ := by
  obtain ⟨C, hC0, hC⟩ := sobCompN_comp_lip k hδ hF hF0 ρ (n * R ^ 2)
  have hmax : max k 3 = k := max_eq_left hk
  refine ⟨Real.sqrt (C * n), Real.sqrt_nonneg _, fun c hc {φ ψ} hφ hψ hRφ hRψ => ?_⟩
  have hsum : ∀ {f : Fin n → ℝ × ℝ → ℝ} (hf : ∀ m, IsTest (f m)),
      ∑ m, Nsq k δ (f m) = ∑ m, ‖(fun m => toH k hδ (hf m)) m‖ ^ 2 := fun hf =>
    Finset.sum_congr rfl fun m _ => (norm_sq_toH k hδ (hf m)).symm
  have hbd : ∀ {f : Fin n → ℝ × ℝ → ℝ} (hf : ∀ m, IsTest (f m)),
      ‖(fun m => toH k hδ (hf m))‖ ≤ R → ∑ m, Nsq (max k 3) δ (f m) ≤ n * R ^ 2 := by
    intro f hf hR
    rw [hmax, hsum hf]
    exact (sobCompN_sum_norm_sq_le hδ _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hR 2) (Nat.cast_nonneg _))
  have h3 := hC c hc hφ hψ (hbd hφ hRφ) (hbd hψ hRψ)
  have hd : ∀ m, IsTest (fun x => φ m x - ψ m x) := fun m => isTest_sub (hφ m) (hψ m)
  rw [hmax, hsum hd] at h3
  have e1 : ∀ m, (fun m => toH k hδ (hd m)) m =
      ((fun m => toH k hδ (hφ m)) - (fun m => toH k hδ (hψ m))) m := fun m =>
    toH_sub_eq hδ (hφ m) (hψ m)
  simp only [e1] at h3
  rw [← norm_sq_toH k hδ (isTest_sub (sobCompN_isTest_comp hF hF0 c hφ)
    (sobCompN_isTest_comp hF hF0 c hψ)), toH_sub_eq hδ (sobCompN_isTest_comp hF hF0 c hφ)
    (sobCompN_isTest_comp hF hF0 c hψ)] at h3
  set Δ := (fun m => toH k hδ (hφ m)) - (fun m => toH k hδ (hψ m))
  have h4 := h3.trans (mul_le_mul_of_nonneg_left (sobCompN_sum_norm_sq_le hδ Δ) hC0)
  have e : C * (n * ‖Δ‖ ^ 2) = (Real.sqrt (C * n) * ‖Δ‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hC0 (Nat.cast_nonneg _))]; ring
  rw [e] at h4
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h4

/-! ## 2. Limits -/

include hk hF hF0 in
/-- For tuples of test functions `φⱼ → u` in `(H^{k,δ})ⁿ`, the compositions `F(c, φⱼ)` converge
in `H^{k,δ}` to an element representing `F(c, u)`. -/
theorem sobCompN_exists_lim_comp (c : P) {φ : ℕ → Fin n → ℝ × ℝ → ℝ}
    (hφ : ∀ j m, IsTest (φ j m)) {u : Fin n → H k hδ}
    (h : Tendsto (fun j => fun m => toH k hδ (hφ j m)) atTop (𝓝 u)) : ∃ w : H k hδ,
      Tendsto (fun j => toH k hδ (sobCompN_isTest_comp hF hF0 c (hφ j))) atTop (𝓝 w) ∧
      (H.val w : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => F (c, fun m => H.val (u m) x) := by
  obtain ⟨A, -, hA⟩ := exists_norm_bound h
  obtain ⟨C, hC0, hC⟩ := sobCompN_norm_toH_comp_sub_le hk hδ hF hF0 ‖c‖ A
  have hP : CauchySeq (fun j => toH k hδ (sobCompN_isTest_comp hF hF0 c (hφ j))) := by
    refine cauchySeq_of_dist_le (a := fun j => fun m => toH k hδ (hφ j m))
      (b := fun j => fun m => toH k hδ (hφ j m)) hC0 (fun i l => ?_) h.cauchySeq h.cauchySeq
    rw [dist_eq_norm, dist_eq_norm]
    have := hC c le_rfl (hφ i) (hφ l) (hA i) (hA l)
    nlinarith [mul_nonneg hC0 (norm_nonneg ((fun m => toH k hδ (hφ i m)) -
      (fun m => toH k hδ (hφ l m))))]
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hP
  refine ⟨w, hw, ?_⟩
  have hm : ∀ m, Tendsto (fun j => toH k hδ (hφ j m)) atTop (𝓝 (u m)) :=
    tendsto_pi_nhds.1 h
  choose g _ hgu hdg _ using fun m =>
    exists_unif_limit (a := 0) (b := 0) (by omega) hδ (fun j => hφ j m) (hm m)
  have hL := ae_eq_of_tendsto_Lp (((valCLM k hδ).continuous.tendsto w).comp hw)
    (F := fun j x => F (c, fun m => φ j m x)) (G := fun x => F (c, fun m => g m x))
    (fun j => val_toH_ae (k := k) hδ (sobCompN_isTest_comp hF hF0 c (hφ j)))
    (ae_of_all _ fun x => (hF.continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds
      (tendsto_pi_nhds.2 fun m => (hgu m).tendsto_at x)))
  have hu' : ∀ m, (H.val (u m) : ℝ × ℝ → ℝ) =ᵐ[cyl] g m := fun m =>
    (dv_idx0 (H.toSub (u m))).symm.trans (hdg m)
  have hu'' : ∀ᵐ x ∂cyl, ∀ m, H.val (u m) x = g m x := ae_all_iff.2 hu'
  filter_upwards [hL, hu''] with x h1 h2
  rw [show H.val w x = (valCLM k hδ w : ℝ × ℝ → ℝ) x from rfl, h1]
  simp only [h2]

/-! ## 3. The composition -/

/-- Test sequences converging to the components of a tuple. -/
def sobCompN_seq (u : Fin n → H k hδ) : ℕ → Fin n → ℝ × ℝ → ℝ :=
  fun j m => (exists_test_seq hδ (u m)).choose j

lemma sobCompN_seq_isTest (u : Fin n → H k hδ) : ∀ j m, IsTest (sobCompN_seq hδ u j m) :=
  fun j m => (exists_test_seq hδ (u m)).choose_spec.choose j

lemma sobCompN_seq_tendsto (u : Fin n → H k hδ) :
    Tendsto (fun j => fun m => toH k hδ (sobCompN_seq_isTest hδ u j m)) atTop (𝓝 u) :=
  tendsto_pi_nhds.2 fun m => (exists_test_seq hδ (u m)).choose_spec.choose_spec

/-- **`F(c, u₁, …, uₙ)`** for `uₗ ∈ H^{k,δ}`, `k ≥ 3`, `F` smooth with `F (c, 0) = 0`. -/
def sobCompN_compH (c : P) (u : Fin n → H k hδ) : H k hδ :=
  (sobCompN_exists_lim_comp hk hδ hF hF0 c (sobCompN_seq_isTest hδ u)
    (sobCompN_seq_tendsto hδ u)).choose

lemma sobCompN_val_compH (c : P) (u : Fin n → H k hδ) :
    (H.val (sobCompN_compH hk hδ hF hF0 c u) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => F (c, fun m => H.val (u m) x) :=
  (sobCompN_exists_lim_comp hk hδ hF hF0 c (sobCompN_seq_isTest hδ u)
    (sobCompN_seq_tendsto hδ u)).choose_spec.2

include hk hF hF0 in
lemma sobCompN_eq_compH {c : P} {u : Fin n → H k hδ} {w : H k hδ}
    (hw : (H.val w : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => F (c, fun m => H.val (u m) x)) :
    w = sobCompN_compH hk hδ hF hF0 c u :=
  valCLM_injective (Lp.ext (hw.trans (sobCompN_val_compH hk hδ hF hF0 c u).symm))

include hk hF hF0 in
lemma sobCompN_tendsto_compH (c : P) {φ : ℕ → Fin n → ℝ × ℝ → ℝ}
    (hφ : ∀ j m, IsTest (φ j m)) {u : Fin n → H k hδ}
    (h : Tendsto (fun j => fun m => toH k hδ (hφ j m)) atTop (𝓝 u)) :
    Tendsto (fun j => toH k hδ (sobCompN_isTest_comp hF hF0 c (hφ j))) atTop
      (𝓝 (sobCompN_compH hk hδ hF hF0 c u)) := by
  obtain ⟨w, hw, hwu⟩ := sobCompN_exists_lim_comp hk hδ hF hF0 c hφ h
  rwa [← sobCompN_eq_compH hk hδ hF hF0 hwu]

include hk hF hF0 in
/-- **Lipschitz on balls, uniformly in the parameter**: for all `ρ`, `R` there is `C` with
`‖F(c, u) - F(c, v)‖_{k,δ} ≤ C ‖u - v‖` for `‖c‖ ≤ ρ` and `‖u‖, ‖v‖ ≤ R`. -/
theorem sobCompN_lipschitz_compH (ρ R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ c : P, ‖c‖ ≤ ρ →
    ∀ u v : Fin n → H k hδ, ‖u‖ ≤ R → ‖v‖ ≤ R →
      ‖sobCompN_compH hk hδ hF hF0 c u - sobCompN_compH hk hδ hF hF0 c v‖ ≤ C * ‖u - v‖ := by
  obtain ⟨C, hC0, hC⟩ := sobCompN_norm_toH_comp_sub_le hk hδ hF hF0 ρ (R + 1)
  refine ⟨C, hC0, fun c hc u v hu hv => ?_⟩
  have hφu := sobCompN_seq_tendsto hδ u
  have hψv := sobCompN_seq_tendsto hδ v
  have e1 : ∀ᶠ j in atTop, ‖(fun m => toH k hδ (sobCompN_seq_isTest hδ u j m))‖ ≤ R + 1 :=
    hφu.norm.eventually (Iic_mem_nhds (by linarith))
  have e2 : ∀ᶠ j in atTop, ‖(fun m => toH k hδ (sobCompN_seq_isTest hδ v j m))‖ ≤ R + 1 :=
    hψv.norm.eventually (Iic_mem_nhds (by linarith))
  refine le_of_tendsto_of_tendsto
    (((sobCompN_tendsto_compH hk hδ hF hF0 c _ hφu).sub
      (sobCompN_tendsto_compH hk hδ hF hF0 c _ hψv)).norm)
    ((hφu.sub hψv).norm.const_mul C) ?_
  filter_upwards [e1, e2] with j h1 h2
  exact hC c hc _ _ h1 h2

include hk hF hF0 in
lemma sobCompN_compH_zero (c : P) : sobCompN_compH hk hδ hF hF0 c 0 = 0 := by
  refine (sobCompN_eq_compH hk hδ hF hF0 ?_).symm
  have hF0' : F (c, fun _ => 0) = 0 := hF0 c
  filter_upwards [val_zero_ae (k := k) (hd := hδ)] with x hx
  simp only [Pi.zero_apply, hx, hF0']

include hk hF hF0 in
/-- **Bounded on bounded sets**: `‖F(c, u)‖_{k,δ} ≤ C ‖u‖` for `‖c‖ ≤ ρ`, `‖u‖ ≤ R`. -/
theorem sobCompN_bounded_compH (ρ R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ c : P, ‖c‖ ≤ ρ →
    ∀ u : Fin n → H k hδ, ‖u‖ ≤ R → ‖sobCompN_compH hk hδ hF hF0 c u‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC0, hC⟩ := sobCompN_lipschitz_compH hk hδ hF hF0 ρ R
  refine ⟨C, hC0, fun c hc u hu => ?_⟩
  have hR : 0 ≤ R := (norm_nonneg _).trans hu
  have := hC c hc u 0 hu (by rw [norm_zero]; exact hR)
  rwa [sobCompN_compH_zero, sub_zero, sub_zero] at this

include hk hF hF0 in
/-- **Continuity** of `u ↦ F(c, u)` on `(H^{k,δ})ⁿ`. -/
theorem sobCompN_continuous_compH (c : P) : Continuous (sobCompN_compH hk hδ hF hF0 c) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  obtain ⟨C, hC0, hC⟩ := sobCompN_lipschitz_compH hk hδ hF hF0 ‖c‖ (‖u‖ + 1)
  refine ⟨min 1 (ε / (C + 1)), by positivity, fun v hv => ?_⟩
  have hv1 : dist v u < 1 := lt_of_lt_of_le hv (min_le_left _ _)
  have hv2 : dist v u < ε / (C + 1) := lt_of_lt_of_le hv (min_le_right _ _)
  rw [dist_eq_norm] at hv1 hv2 ⊢
  have hvn : ‖v‖ ≤ ‖u‖ + 1 := by
    have := norm_le_insert' v u
    linarith [norm_sub_rev v u]
  have h := hC c le_rfl v u hvn (by linarith)
  calc ‖sobCompN_compH hk hδ hF hF0 c v - sobCompN_compH hk hδ hF hF0 c u‖ ≤ C * ‖v - u‖ := h
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hv2.le hC0
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith

/-! ## 4. Without parameter -/

/-- A function on `ℝⁿ`, seen on `ℝ × ℝⁿ` (it does not depend on the first factor). -/
def sobCompN_lift (G : (Fin n → ℝ) → ℝ) (z : ℝ × (Fin n → ℝ)) : ℝ := G z.2

lemma sobCompN_contDiff_lift {G : (Fin n → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (sobCompN_lift G) :=
  hG.comp contDiff_snd

lemma sobCompN_lift_zero {G : (Fin n → ℝ) → ℝ} (hG0 : G 0 = 0) :
    ∀ c, sobCompN_lift G (c, 0) = 0 := fun _ => hG0

section NoParam

variable {G : (Fin n → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) (hG0 : G 0 = 0)

/-- **`G(u₁, …, uₙ)`** for `uₗ ∈ H^{k,δ}`, `k ≥ 3`, `G : ℝⁿ → ℝ` smooth with `G 0 = 0`. -/
def sobCompN_compH0 (u : Fin n → H k hδ) : H k hδ :=
  sobCompN_compH hk hδ (sobCompN_contDiff_lift hG) (sobCompN_lift_zero hG0) 0 u

lemma sobCompN_val_compH0 (u : Fin n → H k hδ) :
    (H.val (sobCompN_compH0 hk hδ hG hG0 u) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => G (fun m => H.val (u m) x) :=
  sobCompN_val_compH hk hδ (sobCompN_contDiff_lift hG) (sobCompN_lift_zero hG0) 0 u

include hk hG hG0 in
lemma sobCompN_eq_compH0 {u : Fin n → H k hδ} {w : H k hδ}
    (hw : (H.val w : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => G (fun m => H.val (u m) x)) :
    w = sobCompN_compH0 hk hδ hG hG0 u :=
  sobCompN_eq_compH hk hδ (sobCompN_contDiff_lift hG) (sobCompN_lift_zero hG0) hw

include hk hG hG0 in
/-- **Lipschitz on balls**: `‖G(u) - G(v)‖_{k,δ} ≤ C ‖u - v‖` for `‖u‖, ‖v‖ ≤ R`. -/
theorem sobCompN_lipschitz_compH0 (R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ u v : Fin n → H k hδ,
    ‖u‖ ≤ R → ‖v‖ ≤ R →
      ‖sobCompN_compH0 hk hδ hG hG0 u - sobCompN_compH0 hk hδ hG hG0 v‖ ≤ C * ‖u - v‖ := by
  obtain ⟨C, hC0, hC⟩ := sobCompN_lipschitz_compH hk hδ (sobCompN_contDiff_lift hG)
    (sobCompN_lift_zero hG0) 0 R
  exact ⟨C, hC0, fun u v hu hv => hC 0 (by simp) u v hu hv⟩

include hk hG hG0 in
/-- **Bounded on bounded sets**: `‖G(u)‖_{k,δ} ≤ C ‖u‖` for `‖u‖ ≤ R`. -/
theorem sobCompN_bounded_compH0 (R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ u : Fin n → H k hδ,
    ‖u‖ ≤ R → ‖sobCompN_compH0 hk hδ hG hG0 u‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC0, hC⟩ := sobCompN_bounded_compH hk hδ (sobCompN_contDiff_lift hG)
    (sobCompN_lift_zero hG0) 0 R
  exact ⟨C, hC0, fun u hu => hC 0 (by simp) u hu⟩

include hk hG hG0 in
theorem sobCompN_continuous_compH0 : Continuous (sobCompN_compH0 hk hδ hG hG0) :=
  sobCompN_continuous_compH hk hδ (sobCompN_contDiff_lift hG) (sobCompN_lift_zero hG0) 0

end NoParam

/-! ## 5. The shifted composition `F(c + r) - F(c)` -/

/-- `(c, y) ↦ G(c + y) - G(c)`. -/
def sobCompN_shiftFun (G : (Fin n → ℝ) → ℝ) (z : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  G (z.1 + z.2) - G z.1

lemma sobCompN_contDiff_shiftFun {G : (Fin n → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (sobCompN_shiftFun G) :=
  (hG.comp (contDiff_fst.add contDiff_snd)).sub (hG.comp contDiff_fst)

lemma sobCompN_shiftFun_zero (G : (Fin n → ℝ) → ℝ) : ∀ c, sobCompN_shiftFun G (c, 0) = 0 :=
  fun c => by simp [sobCompN_shiftFun]

section Shift

variable {G : (Fin n → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G)

/-- **`G(c + r) - G(c)`** for a constant `c ∈ ℝⁿ` and `r ∈ (H^{k,δ})ⁿ`, `k ≥ 3`, `G` smooth. -/
def sobCompN_compShift (c : Fin n → ℝ) (r : Fin n → H k hδ) : H k hδ :=
  sobCompN_compH hk hδ (sobCompN_contDiff_shiftFun hG) (sobCompN_shiftFun_zero G) c r

lemma sobCompN_val_compShift (c : Fin n → ℝ) (r : Fin n → H k hδ) :
    (H.val (sobCompN_compShift hk hδ hG c r) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => G (c + fun m => H.val (r m) x) - G c :=
  sobCompN_val_compH hk hδ (sobCompN_contDiff_shiftFun hG) (sobCompN_shiftFun_zero G) c r

include hk hG in
lemma sobCompN_eq_compShift {c : Fin n → ℝ} {r : Fin n → H k hδ} {w : H k hδ}
    (hw : (H.val w : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => G (c + fun m => H.val (r m) x) - G c) :
    w = sobCompN_compShift hk hδ hG c r :=
  sobCompN_eq_compH hk hδ (sobCompN_contDiff_shiftFun hG) (sobCompN_shiftFun_zero G) hw

include hk hG in
/-- **The shifted composition on bounded sets**: for all `ρ`, `R` there is `C` with
`‖G(c + r) - G(c)‖_{k,δ} ≤ C ‖r‖` for `‖c‖ ≤ ρ` and `‖r‖ ≤ R`. -/
theorem sobCompN_compShift_le (ρ R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ c : Fin n → ℝ, ‖c‖ ≤ ρ →
    ∀ r : Fin n → H k hδ, ‖r‖ ≤ R → ‖sobCompN_compShift hk hδ hG c r‖ ≤ C * ‖r‖ :=
  sobCompN_bounded_compH hk hδ (sobCompN_contDiff_shiftFun hG) (sobCompN_shiftFun_zero G) ρ R

include hk hG in
/-- **The shifted composition is Lipschitz on bounded sets**, uniformly in `‖c‖ ≤ ρ`. -/
theorem sobCompN_compShift_lip (ρ R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ c : Fin n → ℝ, ‖c‖ ≤ ρ →
    ∀ r r' : Fin n → H k hδ, ‖r‖ ≤ R → ‖r'‖ ≤ R →
      ‖sobCompN_compShift hk hδ hG c r - sobCompN_compShift hk hδ hG c r'‖ ≤ C * ‖r - r'‖ :=
  sobCompN_lipschitz_compH hk hδ (sobCompN_contDiff_shiftFun hG) (sobCompN_shiftFun_zero G) ρ R

end Shift

end GWMemoir.SobCompN
