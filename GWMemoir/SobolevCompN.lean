import GWMemoir.SobolevAlgebraCompH

/-!
# Composition with smooth functions of several variables: the estimates for test functions

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179: the varying-`J` correction
term of Proposition 4.12 composes an `ℝⁿ`-valued section of class `H^{k,δ}(ℝ × S¹)` with a smooth
matrix function.  This file gives the estimate behind it for a smooth `F : P × ℝⁿ → ℝ` with
`F (c, 0) = 0`, where `P` is a parameter space (`P = ℝⁿ` for the shifted functions
`F(c + y) - F(c)`), uniformly for `‖c‖ ≤ ρ`, and tuples `φ = (φ₁, …, φₙ)` of test functions on
the cylinder.  It is the several-variable form of `GWMemoir.SobolevAlgebraComp`.

* `sobCompN_Dv_comp`: the chain rule `∂(F(c, φ)) = ∑ₗ ∂ₗF(c, φ) ∂φₗ`.
* `sobCompN_exists_lip`: on `‖c‖ ≤ ρ`, `‖y‖ ≤ M`, `F` is bounded and Lipschitz in `y`.
* `sobCompN_sup1`: the pointwise differences of `F(c, φ) - F(c, ψ)` and of its first derivatives
  are bounded by `C ∑ₗ ‖φₗ - ψₗ‖²_{3,0}`.
* `sobCompN_term_bound`: the bound in `H^{k,δ}` of one term `G(c, φ) ∂φₗ - G(c, ψ) ∂ψₗ` of the
  chain rule, from the bounds for `G₁(c, y) = G(c, y) - G(c, 0)` at the weight `0`.
* **`sobCompN_comp_lip`**: for every `k`, `δ ≥ 0`, `ρ`, `R` there is `C` with
  `‖F(c, φ) - F(c, ψ)‖²_{k,δ} ≤ C ∑ₗ ‖φₗ - ψₗ‖²_{max(k,3),δ}` whenever `‖c‖ ≤ ρ` and
  `∑ₗ ‖φₗ‖²_{max(k,3),δ}, ∑ₗ ‖ψₗ‖²_{max(k,3),δ} ≤ R`.  By induction on `k`, with the induction
  hypothesis used for the functions `∂ₗF(c, y) - ∂ₗF(c, 0)` at the weight `0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff
open Set Filter Topology MeasureTheory Finset
open Polyfold Polyfold.CylinderSobolev GWMemoir.SobAlg

noncomputable section

namespace GWMemoir.SobCompN

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P] {n : ℕ}

/-! ## 1. Partial derivatives, shifts and compositions -/

/-- The partial derivative `∂F/∂yₗ (c, y)` of `F : P × ℝⁿ → ℝ`. -/
def sobCompN_pF (F : P × (Fin n → ℝ) → ℝ) (l : Fin n) (z : P × (Fin n → ℝ)) : ℝ :=
  fderiv ℝ F z (0, Pi.single l 1)

lemma sobCompN_contDiff_pF {F : P × (Fin n → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (l : Fin n) :
    ContDiff ℝ ∞ (sobCompN_pF F l) :=
  (hF.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

/-- The shift `G₁(c, y) = G(c, y) - G(c, 0)`. -/
def sobCompN_shift (G : P × (Fin n → ℝ) → ℝ) (z : P × (Fin n → ℝ)) : ℝ := G z - G (z.1, 0)

lemma sobCompN_contDiff_shift {G : P × (Fin n → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (sobCompN_shift G) :=
  hG.sub (hG.comp (contDiff_fst.prodMk contDiff_const))

@[simp] lemma sobCompN_shift_zero (G : P × (Fin n → ℝ) → ℝ) (c : P) :
    sobCompN_shift G (c, 0) = 0 := sub_self _

@[simp] lemma sobCompN_shift_zero' (G : P × (Fin n → ℝ) → ℝ) (c : P) :
    sobCompN_shift G (c, fun _ => 0) = 0 := sub_self _

lemma sobCompN_smPer_comp {G : P × (Fin n → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) (c : P)
    {φ : Fin n → ℝ × ℝ → ℝ} (hφ : ∀ m, IsTest (φ m)) :
    SmPer (fun x => G (c, fun m => φ m x)) :=
  ⟨hG.comp (contDiff_const.prodMk (contDiff_pi.2 fun m => (hφ m).smooth)),
    fun s t => by simp only [(hφ _).periodic]⟩

/-- `F(c, φ)` is a test function when `F (c, 0) = 0`. -/
lemma sobCompN_isTest_comp {F : P × (Fin n → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hF0 : ∀ c, F (c, 0) = 0) (c : P) {φ : Fin n → ℝ × ℝ → ℝ} (hφ : ∀ m, IsTest (φ m)) :
    IsTest (fun x => F (c, fun m => φ m x)) where
  smooth := (sobCompN_smPer_comp hF c hφ).smooth
  periodic := (sobCompN_smPer_comp hF c hφ).periodic
  bddSupp := by
    choose R hR using fun m => (hφ m).bddSupp
    refine ⟨∑ m, |R m|, fun s t h => ?_⟩
    have : (fun m => φ m (s, t)) = 0 := by
      funext m
      exact hR m s t (lt_of_le_of_lt ((le_abs_self _).trans
        (Finset.single_le_sum (fun i _ => abs_nonneg (R i)) (Finset.mem_univ m))) h)
    rw [this, hF0]

lemma sobCompN_isTest_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ × ℝ → ℝ}
    (hf : ∀ l, IsTest (f l)) : IsTest (fun x => ∑ l ∈ s, f l x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isTest_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a).add ih

/-- `‖∑ₗ fₗ‖²_{k,ν} ≤ 2^{#s} ∑ₗ ‖fₗ‖²_{k,ν}`. -/
lemma sobCompN_Nsq_sum_le {ι : Type*} (s : Finset ι) {f : ι → ℝ × ℝ → ℝ}
    (hf : ∀ l, IsTest (f l)) {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) :
    Nsq k ν (fun x => ∑ l ∈ s, f l x) ≤ 2 ^ s.card * ∑ l ∈ s, Nsq k ν (f l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nsq_zero_fun]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    refine (Nsq_add_le (hf a) (sobCompN_isTest_sum s hf) hν k).trans ?_
    have h1 := Nsq_nonneg k ν (f a)
    have h3 : (1 : ℝ) ≤ 2 ^ s.card := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right h3 h1]

/-! ## 2. The chain rule -/

lemma sobCompN_clm_apply_pair (L : P × (Fin n → ℝ) →L[ℝ] ℝ) (w : Fin n → ℝ) :
    L (0, w) = ∑ m, w m * L (0, Pi.single m 1) := by
  have e : ((0 : P), w) = ∑ m, w m • ((0 : P), (Pi.single m (1 : ℝ) : Fin n → ℝ)) := by
    ext i
    · simp [Prod.fst_sum]
    · simp [Finset.sum_apply, Pi.single_apply, Prod.snd_sum]
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, smul_eq_mul]

/-- **The chain rule** `∂ᵥ(G(c, φ)) = ∑ₗ ∂ₗG(c, φ) ∂ᵥφₗ`. -/
lemma sobCompN_Dv_comp {G : P × (Fin n → ℝ) → ℝ} (hG : Differentiable ℝ G) (c : P)
    {φ : Fin n → ℝ × ℝ → ℝ} (hφ : ∀ m, Differentiable ℝ (φ m)) (v : ℝ × ℝ) :
    Dv v (fun x => G (c, fun m => φ m x)) =
      fun x => ∑ m, sobCompN_pF G m (c, fun m => φ m x) * Dv v (φ m) x := by
  funext x
  have hΦ : HasFDerivAt (fun x => (c, fun m => φ m x))
      ((0 : ℝ × ℝ →L[ℝ] P).prod (ContinuousLinearMap.pi fun m => fderiv ℝ (φ m) x)) x :=
    (hasFDerivAt_const c x).prodMk (hasFDerivAt_pi.2 fun m => (hφ m x).hasFDerivAt)
  change fderiv ℝ (G ∘ fun x => (c, fun m => φ m x)) x v = _
  rw [((hG _).hasFDerivAt.comp x hΦ).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply]
  rw [sobCompN_clm_apply_pair]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [sobCompN_pF, Dv, ContinuousLinearMap.pi_apply]
  ring

/-! ## 3. Bounds on boxes -/

lemma sobCompN_single_le (f : Fin n → ℝ) (hf : ∀ m, 0 ≤ f m) (m : Fin n) : f m ≤ ∑ i, f i :=
  Finset.single_le_sum (fun i _ => hf i) (Finset.mem_univ m)

lemma sobCompN_norm_sq_le (y : Fin n → ℝ) : ‖y‖ ^ 2 ≤ ∑ m, (y m) ^ 2 := by
  have h0 : 0 ≤ ∑ m, (y m) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have : ‖y‖ ≤ Real.sqrt (∑ m, (y m) ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun m => ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (sobCompN_single_le _ (fun i => sq_nonneg (y i)) m)
  calc ‖y‖ ^ 2 ≤ (Real.sqrt (∑ m, (y m) ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = _ := Real.sq_sqrt h0

lemma sobCompN_norm_le {y : Fin n → ℝ} {M : ℝ} (hM : 0 ≤ M) (h : ∀ m, |y m| ≤ M) : ‖y‖ ≤ M :=
  (pi_norm_le_iff_of_nonneg hM).2 fun m => by rw [Real.norm_eq_abs]; exact h m

lemma sobCompN_sq_le_of_lip {a L : ℝ} {y : Fin n → ℝ} (h : |a| ≤ L * ‖y‖) :
    a ^ 2 ≤ L ^ 2 * ∑ m, (y m) ^ 2 := by
  have h1 : a ^ 2 ≤ (L * ‖y‖) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [mul_pow] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (sobCompN_norm_sq_le y) (sq_nonneg L))

/-- On `‖c‖ ≤ ρ`, `‖y‖ ≤ M`, a smooth `G` is bounded and Lipschitz in `y`. -/
lemma sobCompN_exists_lip {G : P × (Fin n → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) (ρ M : ℝ) :
    ∃ L, 0 ≤ L ∧ ∀ c : P, ‖c‖ ≤ ρ →
      (∀ y z : Fin n → ℝ, ‖y‖ ≤ M → ‖z‖ ≤ M → |G (c, y) - G (c, z)| ≤ L * ‖y - z‖) ∧
      ∀ y : Fin n → ℝ, ‖y‖ ≤ M → |G (c, y)| ≤ L := by
  have hB := isCompact_closedBall (0 : P × (Fin n → ℝ)) (max ρ M)
  obtain ⟨L1, hL1⟩ := hB.exists_bound_of_continuousOn
    (hG.continuous_fderiv (by simp)).continuousOn
  obtain ⟨L2, hL2⟩ := hB.exists_bound_of_continuousOn hG.continuous.continuousOn
  refine ⟨max (max L1 L2) 0, le_max_right _ _, fun c hc => ?_⟩
  have memB : ∀ w : Fin n → ℝ, ‖w‖ ≤ M →
      (c, w) ∈ Metric.closedBall (0 : P × (Fin n → ℝ)) (max ρ M) := fun w hw => by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le_max hc hw
  refine ⟨fun y z hy hz => ?_, fun y hy => ?_⟩
  · have := (convex_closedBall (0 : P × (Fin n → ℝ)) (max ρ M)).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => (hG.differentiable (by simp) w)) (fun w hw => (hL1 w hw).trans
        ((le_max_left L1 L2).trans (le_max_left _ 0))) (memB z hz) (memB y hy)
    have e : ((c, y) : P × (Fin n → ℝ)) - (c, z) = (0, y - z) := by simp
    rwa [e, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), Real.norm_eq_abs] at this
  · have := hL2 (c, y) (memB y hy)
    rw [Real.norm_eq_abs] at this
    exact this.trans ((le_max_right L1 L2).trans (le_max_left _ 0))

/-- The values of a tuple of test functions lie in a box. -/
lemma sobCompN_tuple_norm_le {φ : Fin n → ℝ × ℝ → ℝ} (hφ : ∀ m, IsTest (φ m)) {k : ℕ}
    (hk : 2 ≤ k) {ν R : ℝ} (hν : 0 ≤ ν) (h : ∑ m, Nsq k ν (φ m) ≤ R) (x : ℝ × ℝ) :
    ‖(fun m => φ m x)‖ ≤ Real.sqrt (K0 * R) :=
  sobCompN_norm_le (Real.sqrt_nonneg _) fun m => abs_le_of_Nsq (hφ m) hk hν
    ((sobCompN_single_le _ (fun i => Nsq_nonneg k ν (φ i)) m).trans h) x

/-- The pointwise values of the differences are bounded by the norms. -/
lemma sobCompN_sum_sq_le {φ ψ : Fin n → ℝ × ℝ → ℝ} (hφ : ∀ m, IsTest (φ m))
    (hψ : ∀ m, IsTest (ψ m)) {k : ℕ} (hk : 2 ≤ k) (x : ℝ × ℝ) :
    ∑ m, (φ m x - ψ m x) ^ 2 ≤ K0 * ∑ m, Nsq k 0 (fun x => φ m x - ψ m x) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  have := pD_sq_le (i := 0) (j := 0) (isTest_sub (hφ m) (hψ m)) (by omega) x
  simpa using this

/-- `En ν (G(c, φ) - G(c, ψ)) ≤ L² ∑ₗ En ν (φₗ - ψₗ)` when the values lie in a box. -/
lemma sobCompN_En_comp_le {G : P × (Fin n → ℝ) → ℝ} {c : P} {φ ψ : Fin n → ℝ × ℝ → ℝ}
    (hφ : ∀ m, IsTest (φ m)) (hψ : ∀ m, IsTest (ψ m)) {ν M L : ℝ} (hν : 0 ≤ ν)
    (hφM : ∀ x, ‖(fun m => φ m x)‖ ≤ M) (hψM : ∀ x, ‖(fun m => ψ m x)‖ ≤ M)
    (hL : ∀ y z : Fin n → ℝ, ‖y‖ ≤ M → ‖z‖ ≤ M → |G (c, y) - G (c, z)| ≤ L * ‖y - z‖) :
    En ν (fun x => G (c, fun m => φ m x) - G (c, fun m => ψ m x)) ≤
      L ^ 2 * ∑ m, En ν (fun x => φ m x - ψ m x) := by
  have hI : ∀ m, Integrable (fun x => (wt ν x * (φ m x - ψ m x)) ^ 2) cyl := fun m =>
    integrable_wsq (isTest_sub (hφ m) (hψ m)) hν
  simp only [En]
  rw [← integral_finsetSum _ (fun m _ => hI m), ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    ((integrable_finsetSum _ fun m _ => hI m).const_mul _) (ae_of_all _ fun x => ?_)
  have h1 := sobCompN_sq_le_of_lip (hL _ _ (hφM x) (hψM x))
  simp only [Pi.sub_apply] at h1
  change (wt ν x * (G (c, fun m => φ m x) - G (c, fun m => ψ m x))) ^ 2 ≤
    L ^ 2 * ∑ m, (wt ν x * (φ m x - ψ m x)) ^ 2
  calc (wt ν x * (G (c, fun m => φ m x) - G (c, fun m => ψ m x))) ^ 2
      = wt ν x ^ 2 * (G (c, fun m => φ m x) - G (c, fun m => ψ m x)) ^ 2 := by ring
    _ ≤ wt ν x ^ 2 * (L ^ 2 * ∑ m, (φ m x - ψ m x) ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = L ^ 2 * ∑ m, (wt ν x * (φ m x - ψ m x)) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring

/-! ## 4. First-order pointwise differences -/

/-- **First-order pointwise differences**: if `‖c‖ ≤ ρ` and
`∑ₗ ‖φₗ‖²_{3,0}, ∑ₗ ‖ψₗ‖²_{3,0} ≤ R`, then for `i + j ≤ 1`,
`(∂^{(i,j)} G(c, φ) - ∂^{(i,j)} G(c, ψ))² ≤ C ∑ₗ ‖φₗ - ψₗ‖²_{3,0}`. -/
lemma sobCompN_sup1 {G : P × (Fin n → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) (ρ R : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ c : P, ‖c‖ ≤ ρ → ∀ {φ ψ : Fin n → ℝ × ℝ → ℝ}, (∀ m, IsTest (φ m)) →
      (∀ m, IsTest (ψ m)) → ∑ m, Nsq 3 0 (φ m) ≤ R → ∑ m, Nsq 3 0 (ψ m) ≤ R →
      ∀ i j, i + j ≤ 1 → ∀ x, (pD i j (fun x => G (c, fun m => φ m x)) x -
        pD i j (fun x => G (c, fun m => ψ m x)) x) ^ 2 ≤
          C * ∑ m, Nsq 3 0 (fun x => φ m x - ψ m x) := by
  set R' := max R 0
  have hR' : 0 ≤ R' := le_max_right _ _
  set M := Real.sqrt (K0 * R')
  obtain ⟨L, -, hL⟩ := sobCompN_exists_lip hG ρ M
  choose L' hL'0 hL' using fun l => sobCompN_exists_lip (sobCompN_contDiff_pF hG l) ρ M
  set Lp := ∑ l, L' l
  have hLp : ∀ l, L' l ≤ Lp := sobCompN_single_le _ hL'0
  have hK := K0_nonneg
  set A := 2 * (Lp ^ 2 * K0 * (K0 * R') + Lp ^ 2 * K0) with hAdef
  have hA : 0 ≤ A := by positivity
  refine ⟨L ^ 2 * K0 + (n : ℝ) * ((n : ℝ) * A), by positivity, ?_⟩
  intro c hc φ ψ hφ hψ hRφ hRψ i j hij x
  replace hRφ := hRφ.trans (le_max_left R 0)
  replace hRψ := hRψ.trans (le_max_left R 0)
  set D := ∑ m, Nsq 3 0 (fun x => φ m x - ψ m x)
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => Nsq_nonneg _ _ _
  have hφM := sobCompN_tuple_norm_le hφ (by norm_num) le_rfl hRφ
  have hψM := sobCompN_tuple_norm_le hψ (by norm_num) le_rfl hRψ
  have e0 : ∑ m, (φ m x - ψ m x) ^ 2 ≤ K0 * D := sobCompN_sum_sq_le hφ hψ (by norm_num) x
  have hnA : 0 ≤ (n : ℝ) * ((n : ℝ) * A) * D := by positivity
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hij with h0 | h1
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    simp only [pD_zero]
    have h3 := sobCompN_sq_le_of_lip ((hL c hc).1 _ _ (hφM x) (hψM x))
    simp only [Pi.sub_apply] at h3
    nlinarith [mul_le_mul_of_nonneg_left e0 (sq_nonneg L)]
  · obtain ⟨v, hv⟩ : ∃ v, ∀ f : ℝ × ℝ → ℝ, pD i j f = Dv v f := by
      rcases (show (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨(1, 0), fun f => rfl⟩
      · exact ⟨(0, 1), fun f => rfl⟩
    have hdφ : ∀ m, Differentiable ℝ (φ m) := fun m => (hφ m).smooth.differentiable (by simp)
    have hdψ : ∀ m, Differentiable ℝ (ψ m) := fun m => (hψ m).smooth.differentiable (by simp)
    have hdG := hG.differentiable (by simp)
    rw [hv, hv, sobCompN_Dv_comp hdG c hdφ, sobCompN_Dv_comp hdG c hdψ, ← Finset.sum_sub_distrib]
    have hterm : ∀ l, (sobCompN_pF G l (c, fun m => φ m x) * Dv v (φ l) x -
        sobCompN_pF G l (c, fun m => ψ m x) * Dv v (ψ l) x) ^ 2 ≤ A * D := by
      intro l
      have eφ : (Dv v (φ l) x) ^ 2 ≤ K0 * R' := by
        have := pD_sq_le (hφ l) (show i + j + 2 ≤ 3 by omega) x
        rw [hv] at this
        exact this.trans (mul_le_mul_of_nonneg_left
          ((sobCompN_single_le _ (fun m => Nsq_nonneg 3 0 (φ m)) l).trans hRφ) hK)
      have ed : (Dv v (φ l) x - Dv v (ψ l) x) ^ 2 ≤ K0 * D := by
        have := pD_sq_le (isTest_sub (hφ l) (hψ l)) (show i + j + 2 ≤ 3 by omega) x
        rw [hv, Dv_sub (hdφ l) (hdψ l)] at this
        exact this.trans (mul_le_mul_of_nonneg_left
          (sobCompN_single_le (fun m => Nsq 3 0 (fun x => φ m x - ψ m x))
            (fun m => Nsq_nonneg _ _ _) l) hK)
      have h3 : (sobCompN_pF G l (c, fun m => φ m x) - sobCompN_pF G l (c, fun m => ψ m x)) ^ 2
          ≤ Lp ^ 2 * (K0 * D) := by
        have := sobCompN_sq_le_of_lip ((hL' l c hc).1 _ _ (hφM x) (hψM x))
        simp only [Pi.sub_apply] at this
        exact this.trans (mul_le_mul (pow_le_pow_left₀ (hL'0 l) (hLp l) 2) e0
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
      have h4 : (sobCompN_pF G l (c, fun m => ψ m x)) ^ 2 ≤ Lp ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (((hL' l c hc).2 _ (hψM x)).trans (hLp l)) 2
      have e : sobCompN_pF G l (c, fun m => φ m x) * Dv v (φ l) x -
          sobCompN_pF G l (c, fun m => ψ m x) * Dv v (ψ l) x =
          (sobCompN_pF G l (c, fun m => φ m x) - sobCompN_pF G l (c, fun m => ψ m x)) *
            Dv v (φ l) x + sobCompN_pF G l (c, fun m => ψ m x) *
              (Dv v (φ l) x - Dv v (ψ l) x) := by ring
      rw [e]
      have t1 : ((sobCompN_pF G l (c, fun m => φ m x) - sobCompN_pF G l (c, fun m => ψ m x)) *
          Dv v (φ l) x) ^ 2 ≤ Lp ^ 2 * K0 * (K0 * R') * D := by
        rw [mul_pow]
        calc _ ≤ (Lp ^ 2 * (K0 * D)) * (K0 * R') :=
              mul_le_mul h3 eφ (sq_nonneg _) (by positivity)
          _ = _ := by ring
      have t2 : (sobCompN_pF G l (c, fun m => ψ m x) * (Dv v (φ l) x - Dv v (ψ l) x)) ^ 2 ≤
          Lp ^ 2 * (K0 * D) := by
        rw [mul_pow]; exact mul_le_mul h4 ed (sq_nonneg _) (sq_nonneg _)
      have t3 : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := fun a b => by
        nlinarith [sq_nonneg (a - b)]
      refine (t3 _ _).trans ?_
      rw [hAdef]
      nlinarith [t1, t2]
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    rw [Finset.card_univ, Fintype.card_fin]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => hterm l)
      (Nat.cast_nonneg _)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg L) hK) hD0]

/-! ## 5. One term of the chain rule -/

/-- **One term of the chain rule**: the bound for `G(c, φ) ∂ᵥφₗ - G(c, ψ) ∂ᵥψₗ` in `H^{k,δ}`,
from the bounds for the shift `G₁(c, y) = G(c, y) - G(c, 0)` at the weight `0`. -/
lemma sobCompN_term_bound {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {G : P × (Fin n → ℝ) → ℝ}
    (hG : ContDiff ℝ ∞ G) {ρ R : ℝ} (hR : 0 ≤ R) (l : Fin n) {v : ℝ × ℝ} {a0 b0 : ℕ}
    (hab0 : a0 + b0 = 1) (hv : ∀ φ, Dv v φ = pD a0 b0 φ) {CI : ℝ} (hCI0 : 0 ≤ CI)
    (hCI : ∀ c : P, ‖c‖ ≤ ρ → ∀ {φ ψ : Fin n → ℝ × ℝ → ℝ}, (∀ m, IsTest (φ m)) →
      (∀ m, IsTest (ψ m)) → ∑ m, Nsq (max k 3) 0 (φ m) ≤ R → ∑ m, Nsq (max k 3) 0 (ψ m) ≤ R →
      Nsq k 0 (fun x => sobCompN_shift G (c, fun m => φ m x) -
        sobCompN_shift G (c, fun m => ψ m x)) ≤
          CI * ∑ m, Nsq (max k 3) 0 (fun x => φ m x - ψ m x))
    {CS : ℝ} (hCS0 : 0 ≤ CS)
    (hCS : ∀ c : P, ‖c‖ ≤ ρ → ∀ {φ ψ : Fin n → ℝ × ℝ → ℝ}, (∀ m, IsTest (φ m)) →
      (∀ m, IsTest (ψ m)) → ∑ m, Nsq 3 0 (φ m) ≤ R → ∑ m, Nsq 3 0 (ψ m) ≤ R →
      ∀ i j, i + j ≤ 1 → ∀ x, (pD i j (fun x => sobCompN_shift G (c, fun m => φ m x)) x -
        pD i j (fun x => sobCompN_shift G (c, fun m => ψ m x)) x) ^ 2 ≤
          CS * ∑ m, Nsq 3 0 (fun x => φ m x - ψ m x)) :
    ∃ C, 0 ≤ C ∧ ∀ c : P, ‖c‖ ≤ ρ → ∀ {φ ψ : Fin n → ℝ × ℝ → ℝ}, (∀ m, IsTest (φ m)) →
      (∀ m, IsTest (ψ m)) → ∑ m, Nsq (max (k + 1) 3) δ (φ m) ≤ R →
      ∑ m, Nsq (max (k + 1) 3) δ (ψ m) ≤ R →
      Nsq k δ (fun x => G (c, fun m => φ m x) * Dv v (φ l) x -
        G (c, fun m => ψ m x) * Dv v (ψ l) x) ≤
          C * ∑ m, Nsq (max (k + 1) 3) δ (fun x => φ m x - ψ m x) := by
  set G1 := sobCompN_shift G
  have hG1 : ContDiff ℝ ∞ G1 := sobCompN_contDiff_shift hG
  obtain ⟨L0, hL00, hL0⟩ := sobCompN_exists_lip hG ρ 0
  set k' := max (k + 1) 3 - 1
  set c2 : ℝ := ((idx 2).card : ℝ)
  set ck : ℝ := ((idx k).card : ℝ)
  set ck' : ℝ := ((idx k').card : ℝ)
  have hc2 : 0 ≤ c2 := Nat.cast_nonneg _
  have hck : 0 ≤ ck := Nat.cast_nonneg _
  have hck' : 0 ≤ ck' := Nat.cast_nonneg _
  have hK0 := K0_nonneg
  have hCδ := Csup_nonneg hδ
  have hKL := KL_nonneg k
  set Q := KL k * ((K0 * CI + CS) * ck * R + Csup δ * c2 * ck' * R * CI) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  refine ⟨6 * Q + 4 * L0 ^ 2 * ck, by positivity, ?_⟩
  intro c hc φ ψ hφ hψ hRφ hRψ
  set D := ∑ m, Nsq (max (k + 1) 3) δ (fun x => φ m x - ψ m x)
  have hd : ∀ m, IsTest (fun x => φ m x - ψ m x) := fun m => isTest_sub (hφ m) (hψ m)
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => Nsq_nonneg _ _ _
  -- monotonicity of the norms
  have mono : ∀ {f : ℝ × ℝ → ℝ}, IsTest f → ∀ {j : ℕ}, j ≤ max (k + 1) 3 → ∀ {ν : ℝ}, 0 ≤ ν →
      ν ≤ δ → Nsq j ν f ≤ Nsq (max (k + 1) 3) δ f := fun hf j hj ν hν hνδ =>
    (Nsq_mono hj ν _).trans (Nsq_mono_wt hν hνδ _ hf)
  have monoS : ∀ {f : Fin n → ℝ × ℝ → ℝ}, (∀ m, IsTest (f m)) → ∀ {j : ℕ}, j ≤ max (k + 1) 3 →
      ∀ {ν : ℝ}, 0 ≤ ν → ν ≤ δ → ∑ m, Nsq j ν (f m) ≤ ∑ m, Nsq (max (k + 1) 3) δ (f m) :=
    fun hf j hj ν hν hνδ => Finset.sum_le_sum fun m _ => mono (hf m) hj hν hνδ
  have m1φ : ∑ m, Nsq (max k 3) 0 (φ m) ≤ R := (monoS hφ (by omega) le_rfl hδ).trans hRφ
  have m1ψ : ∑ m, Nsq (max k 3) 0 (ψ m) ≤ R := (monoS hψ (by omega) le_rfl hδ).trans hRψ
  have m3φ : ∑ m, Nsq 3 0 (φ m) ≤ R := (monoS hφ (by omega) le_rfl hδ).trans hRφ
  have m3ψ : ∑ m, Nsq 3 0 (ψ m) ≤ R := (monoS hψ (by omega) le_rfl hδ).trans hRψ
  have hφ1 : Nsq (k + 1) δ (φ l) ≤ R := (mono (hφ l) (by omega) hδ le_rfl).trans
    ((sobCompN_single_le (fun m => Nsq (max (k + 1) 3) δ (φ m))
      (fun m => Nsq_nonneg _ _ _) l).trans hRφ)
  have dk : ∑ m, Nsq (max k 3) 0 (fun x => φ m x - ψ m x) ≤ D :=
    monoS hd (by omega) le_rfl hδ
  have d3 : ∑ m, Nsq 3 0 (fun x => φ m x - ψ m x) ≤ D := monoS hd (by omega) le_rfl hδ
  have dk1 : Nsq (k + 1) δ (fun x => φ l x - ψ l x) ≤ D :=
    (mono (hd l) (by omega) hδ le_rfl).trans
      (sobCompN_single_le (fun m => Nsq (max (k + 1) 3) δ (fun x => φ m x - ψ m x))
        (fun m => Nsq_nonneg _ _ _) l)
  have hφ1T : IsTest (fun x => G1 (c, fun m => φ m x)) :=
    sobCompN_isTest_comp hG1 (sobCompN_shift_zero G) c hφ
  have hψ1T : IsTest (fun x => G1 (c, fun m => ψ m x)) :=
    sobCompN_isTest_comp hG1 (sobCompN_shift_zero G) c hψ
  -- the two factors `F = G₁(c, φ) - G₁(c, ψ)` and `F₂ = G₁(c, ψ)`
  have hFT := isTest_sub hφ1T hψ1T
  have hFA1 : ∀ i j, i + j + 2 ≤ max k 3 → ∀ x,
      (pD i j (fun x => G1 (c, fun m => φ m x) - G1 (c, fun m => ψ m x)) x) ^ 2 ≤
        (K0 * CI + CS) * D := by
    intro i j hij x
    by_cases h : i + j + 2 ≤ k
    · refine (pD_sq_le hFT h x).trans ?_
      have := (hCI c hc hφ hψ m1φ m1ψ).trans (mul_le_mul_of_nonneg_left dk hCI0)
      nlinarith [mul_le_mul_of_nonneg_left this hK0, mul_nonneg hCS0 hD0]
    · rw [pD_sub hφ1T.smooth hψ1T.smooth]
      refine (hCS c hc hφ hψ m3φ m3ψ i j (by omega) x).trans ?_
      nlinarith [mul_le_mul_of_nonneg_left d3 hCS0, mul_nonneg (mul_nonneg hK0 hCI0) hD0]
  have hFA2 : Nsq k 0 (fun x => G1 (c, fun m => φ m x) - G1 (c, fun m => ψ m x)) ≤ CI * D :=
    (hCI c hc hφ hψ m1φ m1ψ).trans (mul_le_mul_of_nonneg_left dk hCI0)
  have hz : ∀ m : Fin n, IsTest ((fun _ _ => (0 : ℝ)) m : ℝ × ℝ → ℝ) := fun _ => isTest_zero
  have hF2A2 : Nsq k 0 (fun x => G1 (c, fun m => ψ m x)) ≤ CI * R := by
    have := hCI c hc hψ hz m1ψ (by simpa [Nsq_zero_fun] using hR)
    simp only [G1, sobCompN_shift_zero', sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left m1ψ hCI0)
  have hF2A1 : ∀ i j, i + j + 2 ≤ max k 3 → ∀ x,
      (pD i j (fun x => G1 (c, fun m => ψ m x)) x) ^ 2 ≤ (K0 * CI + CS) * R := by
    intro i j hij x
    by_cases h : i + j + 2 ≤ k
    · refine (pD_sq_le hψ1T h x).trans ?_
      nlinarith [mul_le_mul_of_nonneg_left hF2A2 hK0, mul_nonneg hCS0 hR]
    · have := hCS c hc hψ hz m3ψ (by simpa [Nsq_zero_fun] using hR) i j (by omega) x
      simp only [G1, sobCompN_shift_zero', pD_zero_fun', sub_zero] at this
      refine this.trans ?_
      nlinarith [mul_le_mul_of_nonneg_left m3ψ hCS0, mul_nonneg (mul_nonneg hK0 hCI0) hR]
  -- the factors `Dv v φₗ` and `Dv v (φₗ - ψₗ)`
  have hgT : ∀ {f : ℝ × ℝ → ℝ}, IsTest f → IsTest (Dv v f) := fun hf => by
    rw [hv]; exact hf.pD _ _
  have hg1 : ∀ {f : ℝ × ℝ → ℝ} {B : ℝ}, IsTest f → Nsq (max (k + 1) 3) δ f ≤ B →
      ∀ i j, i + j + max k 3 ≤ k + 1 → ∀ x,
        (wt δ x * pD i j (Dv v f) x) ^ 2 ≤ Csup δ * c2 * (ck' * B) := by
    intro f B hf hB i j hij x
    refine (wt_pD_sq_le (hgT hf) hδ (show i + j + 2 ≤ k' by omega) x).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCδ hc2)
    rw [hv]
    exact (Nsq_pD_le hf (show a0 + b0 + k' ≤ max (k + 1) 3 by omega) δ).trans
      (mul_le_mul_of_nonneg_left hB hck')
  have hg2 : ∀ {f : ℝ × ℝ → ℝ} {B : ℝ}, IsTest f → Nsq (k + 1) δ f ≤ B →
      Nsq k δ (Dv v f) ≤ ck * B := by
    intro f B hf hB
    rw [hv]
    exact (Nsq_pD_le hf (show a0 + b0 + k ≤ k + 1 by omega) δ).trans
      (mul_le_mul_of_nonneg_left hB hck)
  have hφlB : Nsq (max (k + 1) 3) δ (φ l) ≤ R :=
    (sobCompN_single_le (fun m => Nsq (max (k + 1) 3) δ (φ m))
      (fun m => Nsq_nonneg _ _ _) l).trans hRφ
  have hdlB : Nsq (max (k + 1) 3) δ (fun x => φ l x - ψ l x) ≤ D :=
    sobCompN_single_le (fun m => Nsq (max (k + 1) 3) δ (fun x => φ m x - ψ m x))
      (fun m => Nsq_nonneg _ _ _) l
  -- the three terms
  have hX : Nsq k δ (fun x => (G1 (c, fun m => φ m x) - G1 (c, fun m => ψ m x)) *
      Dv v (φ l) x) ≤ Q * D := by
    refine (Nsq_mul_le_split hFT (hgT (hφ l)) hδ (mul_nonneg (by positivity) hD0)
      (mul_nonneg (mul_nonneg hCδ hc2) (mul_nonneg hck' hR)) hFA1 hFA2 (hg1 (hφ l) hφlB)
      (hg2 (hφ l) hφ1)).trans (le_of_eq ?_)
    rw [hQ]; ring
  have hZ : Nsq k δ (fun x => G1 (c, fun m => ψ m x) * Dv v (fun x => φ l x - ψ l x) x) ≤
      Q * D := by
    refine (Nsq_mul_le_split hψ1T (hgT (hd l)) hδ (mul_nonneg (by positivity) hR)
      (mul_nonneg (mul_nonneg hCδ hc2) (mul_nonneg hck' hD0)) hF2A1 hF2A2 (hg1 (hd l) hdlB)
      (hg2 (hd l) dk1)).trans (le_of_eq ?_)
    rw [hQ]; ring
  set g0 := G (c, 0) with hg0
  have hg0b : g0 ^ 2 ≤ L0 ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((hL0 c hc).2 0 (by simp)) 2
  have hY : Nsq k δ (fun x => g0 * Dv v (fun x => φ l x - ψ l x) x) ≤ L0 ^ 2 * ck * D := by
    rw [Nsq_const_mul (hgT (hd l)).smooth, mul_assoc]
    exact mul_le_mul hg0b (hg2 (hd l) dk1) (Nsq_nonneg _ _ _) (sq_nonneg _)
  -- the decomposition
  have hdφ := (hφ l).smooth.differentiable (by simp)
  have hdψ := (hψ l).smooth.differentiable (by simp)
  have e : (fun x => G (c, fun m => φ m x) * Dv v (φ l) x -
      G (c, fun m => ψ m x) * Dv v (ψ l) x) = fun x =>
      ((G1 (c, fun m => φ m x) - G1 (c, fun m => ψ m x)) * Dv v (φ l) x +
        g0 * Dv v (fun x => φ l x - ψ l x) x) +
        G1 (c, fun m => ψ m x) * Dv v (fun x => φ l x - ψ l x) x := by
    rw [Dv_sub hdφ hdψ]
    funext x
    simp only [G1, sobCompN_shift, g0]
    ring
  rw [e]
  have hXT := isTest_mul hFT (hgT (hφ l))
  have hYT := (hgT (hd l)).const_mul g0
  have hZT := isTest_mul hψ1T (hgT (hd l))
  have hXYT : IsTest (fun x => (G1 (c, fun m => φ m x) - G1 (c, fun m => ψ m x)) *
      Dv v (φ l) x + g0 * Dv v (fun x => φ l x - ψ l x) x) := hXT.add hYT
  refine (Nsq_add_le hXYT hZT hδ k).trans ?_
  have h1 := Nsq_add_le hXT hYT hδ k
  have : Nsq k δ (fun x => (G1 (c, fun m => φ m x) - G1 (c, fun m => ψ m x)) *
      Dv v (φ l) x + g0 * Dv v (fun x => φ l x - ψ l x) x) ≤
        2 * (Q * D + L0 ^ 2 * ck * D) :=
    h1.trans (by gcongr)
  rw [show (6 * Q + 4 * L0 ^ 2 * ck) * D = 6 * (Q * D) + 4 * (L0 ^ 2 * ck * D) by ring]
  linarith

/-! ## 6. The induction -/

/-- **Composition with a smooth function of several variables, on bounded sets**: for `F` smooth
with `F (c, 0) = 0`, every `k`, `δ ≥ 0`, `ρ` and `R`, there is `C` with
`‖F(c, φ) - F(c, ψ)‖²_{k,δ} ≤ C ∑ₗ ‖φₗ - ψₗ‖²_{max(k,3),δ}` for `‖c‖ ≤ ρ` and tuples of test
functions with `∑ₗ ‖φₗ‖²_{max(k,3),δ}, ∑ₗ ‖ψₗ‖²_{max(k,3),δ} ≤ R`. -/
theorem sobCompN_comp_lip (k : ℕ) : ∀ {δ : ℝ}, 0 ≤ δ → ∀ {F : P × (Fin n → ℝ) → ℝ},
    ContDiff ℝ ∞ F → (∀ c, F (c, 0) = 0) → ∀ ρ R : ℝ, ∃ C, 0 ≤ C ∧ ∀ c : P, ‖c‖ ≤ ρ →
      ∀ {φ ψ : Fin n → ℝ × ℝ → ℝ}, (∀ m, IsTest (φ m)) → (∀ m, IsTest (ψ m)) →
      ∑ m, Nsq (max k 3) δ (φ m) ≤ R → ∑ m, Nsq (max k 3) δ (ψ m) ≤ R →
      Nsq k δ (fun x => F (c, fun m => φ m x) - F (c, fun m => ψ m x)) ≤
        C * ∑ m, Nsq (max k 3) δ (fun x => φ m x - ψ m x) := by
  induction k with
  | zero =>
    intro δ hδ F hF hF0 ρ R
    obtain ⟨L, -, hL⟩ := sobCompN_exists_lip hF ρ (Real.sqrt (K0 * max R 0))
    have hc : (0 : ℝ) ≤ (idx 0).card := Nat.cast_nonneg _
    refine ⟨(idx 0).card * L ^ 2, by positivity, fun c hc' {φ ψ} hφ hψ hRφ hRψ => ?_⟩
    have hφM := sobCompN_tuple_norm_le hφ (by norm_num) hδ (hRφ.trans (le_max_left R 0))
    have hψM := sobCompN_tuple_norm_le hψ (by norm_num) hδ (hRψ.trans (le_max_left R 0))
    have h1 := sobCompN_En_comp_le hφ hψ hδ hφM hψM (hL c hc').1
    have h2 : ∑ m, En δ (fun x => φ m x - ψ m x) ≤
        ∑ m, Nsq (max 0 3) δ (fun x => φ m x - ψ m x) :=
      Finset.sum_le_sum fun m _ => En_le_Nsq (a := 0) (b := 0) (by norm_num) δ _
    calc Nsq 0 δ (fun x => F (c, fun m => φ m x) - F (c, fun m => ψ m x))
        ≤ (idx 0).card * En δ (fun x => F (c, fun m => φ m x) - F (c, fun m => ψ m x)) :=
          Nsq_zero_le _ _
      _ ≤ (idx 0).card * (L ^ 2 * ∑ m, Nsq (max 0 3) δ (fun x => φ m x - ψ m x)) := by
          gcongr; exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg L))
      _ = (idx 0).card * L ^ 2 * ∑ m, Nsq (max 0 3) δ (fun x => φ m x - ψ m x) := by ring
  | succ k ih =>
    intro δ hδ F hF hF0 ρ R
    set R' := max R 0
    have hR' : 0 ≤ R' := le_max_right _ _
    have hG : ∀ l : Fin n, ContDiff ℝ ∞ (sobCompN_pF F l) := sobCompN_contDiff_pF hF
    choose CI hCI0 hCI using fun l : Fin n =>
      ih le_rfl (sobCompN_contDiff_shift (hG l)) (sobCompN_shift_zero _) ρ R'
    choose CS hCS0 hCS using fun l : Fin n =>
      sobCompN_sup1 (sobCompN_contDiff_shift (hG l)) ρ R'
    choose Cs hCs0 hCs using fun l : Fin n =>
      sobCompN_term_bound (k := k) hδ (hG l) hR' l (v := (1, 0)) (a0 := 1) (b0 := 0) rfl
        (fun _ => rfl) (hCI0 l) (hCI l) (hCS0 l) (hCS l)
    choose Ct hCt0 hCt using fun l : Fin n =>
      sobCompN_term_bound (k := k) hδ (hG l) hR' l (v := (0, 1)) (a0 := 0) (b0 := 1) rfl
        (fun _ => rfl) (hCI0 l) (hCI l) (hCS0 l) (hCS l)
    obtain ⟨L, -, hL⟩ := sobCompN_exists_lip hF ρ (Real.sqrt (K0 * R'))
    have hc : (0 : ℝ) ≤ (idx (k + 1)).card := Nat.cast_nonneg _
    have hSs : 0 ≤ ∑ l, Cs l := Finset.sum_nonneg fun l _ => hCs0 l
    have hSt : 0 ≤ ∑ l, Ct l := Finset.sum_nonneg fun l _ => hCt0 l
    refine ⟨(idx (k + 1)).card * (L ^ 2 + 2 ^ n * ∑ l, Cs l + 2 ^ n * ∑ l, Ct l),
      by positivity, fun c hc' {φ ψ} hφ hψ hRφ hRψ => ?_⟩
    replace hRφ := hRφ.trans (le_max_left R 0)
    replace hRψ := hRψ.trans (le_max_left R 0)
    set D := ∑ m, Nsq (max (k + 1) 3) δ (fun x => φ m x - ψ m x)
    have hφM := sobCompN_tuple_norm_le hφ (by omega) hδ hRφ
    have hψM := sobCompN_tuple_norm_le hψ (by omega) hδ hRψ
    have hdφ : ∀ m, Differentiable ℝ (φ m) := fun m => (hφ m).smooth.differentiable (by simp)
    have hdψ : ∀ m, Differentiable ℝ (ψ m) := fun m => (hψ m).smooth.differentiable (by simp)
    have hFφ := sobCompN_isTest_comp hF hF0 c hφ
    have hFψ := sobCompN_isTest_comp hF hF0 c hψ
    have hf : ContDiff ℝ ∞ (fun x => F (c, fun m => φ m x) - F (c, fun m => ψ m x)) :=
      (isTest_sub hFφ hFψ).smooth
    have h1 := sobCompN_En_comp_le hφ hψ hδ hφM hψM (hL c hc').1
    have h2 : ∑ m, En δ (fun x => φ m x - ψ m x) ≤ D :=
      Finset.sum_le_sum fun m _ => En_le_Nsq (a := 0) (b := 0) (by omega) δ _
    -- a first derivative is a sum of terms of the chain rule
    have hstep : ∀ (v : ℝ × ℝ) (a0 b0 : ℕ), (∀ f, Dv v f = pD a0 b0 f) → ∀ Cv : Fin n → ℝ,
        (∀ l, Nsq k δ (fun x => sobCompN_pF F l (c, fun m => φ m x) * Dv v (φ l) x -
          sobCompN_pF F l (c, fun m => ψ m x) * Dv v (ψ l) x) ≤ Cv l * D) →
        Nsq k δ (Dv v (fun x => F (c, fun m => φ m x) - F (c, fun m => ψ m x))) ≤
          2 ^ n * ((∑ l, Cv l) * D) := by
      intro v a0 b0 hv Cv hCv
      have hdF := hF.differentiable (by simp)
      have e : Dv v (fun x => F (c, fun m => φ m x) - F (c, fun m => ψ m x)) = fun x =>
          ∑ l, (sobCompN_pF F l (c, fun m => φ m x) * Dv v (φ l) x -
            sobCompN_pF F l (c, fun m => ψ m x) * Dv v (ψ l) x) := by
        rw [Dv_sub (hFφ.smooth.differentiable (by simp)) (hFψ.smooth.differentiable (by simp)),
          sobCompN_Dv_comp hdF c hdφ, sobCompN_Dv_comp hdF c hdψ]
        funext x
        simp only [Finset.sum_sub_distrib]
      rw [e]
      have hgT : ∀ {f : ℝ × ℝ → ℝ}, IsTest f → IsTest (Dv v f) := fun hf => by
        rw [hv]; exact hf.pD _ _
      have hT : ∀ l, IsTest (fun x => sobCompN_pF F l (c, fun m => φ m x) * Dv v (φ l) x -
          sobCompN_pF F l (c, fun m => ψ m x) * Dv v (ψ l) x) := fun l =>
        isTest_sub ((hgT (hφ l)).mul_smPer (sobCompN_smPer_comp (hG l) c hφ))
          ((hgT (hψ l)).mul_smPer (sobCompN_smPer_comp (hG l) c hψ))
      refine (sobCompN_Nsq_sum_le _ hT hδ k).trans ?_
      rw [Finset.card_univ, Fintype.card_fin, Finset.sum_mul]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => hCv l) (by positivity)
    calc Nsq (k + 1) δ (fun x => F (c, fun m => φ m x) - F (c, fun m => ψ m x))
        ≤ (idx (k + 1)).card * (En δ (fun x => F (c, fun m => φ m x) - F (c, fun m => ψ m x)) +
            Nsq k δ (Ds (fun x => F (c, fun m => φ m x) - F (c, fun m => ψ m x))) +
            Nsq k δ (Dt (fun x => F (c, fun m => φ m x) - F (c, fun m => ψ m x)))) :=
          Nsq_succ_le hf k δ
      _ ≤ (idx (k + 1)).card * (L ^ 2 * D + 2 ^ n * ((∑ l, Cs l) * D) +
            2 ^ n * ((∑ l, Ct l) * D)) := by
          gcongr
          · exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg L))
          · exact hstep (1, 0) 1 0 (fun _ => rfl) Cs fun l => hCs l c hc' hφ hψ hRφ hRψ
          · exact hstep (0, 1) 0 1 (fun _ => rfl) Ct fun l => hCt l c hc' hφ hψ hRφ hRψ
      _ = (idx (k + 1)).card * (L ^ 2 + 2 ^ n * ∑ l, Cs l + 2 ^ n * ∑ l, Ct l) * D := by ring

/-- **The bound on bounded sets**: `‖F(c, φ)‖²_{k,δ} ≤ C ∑ₗ ‖φₗ‖²_{max(k,3),δ}`. -/
theorem sobCompN_comp_bdd (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) {F : P × (Fin n → ℝ) → ℝ}
    (hF : ContDiff ℝ ∞ F) (hF0 : ∀ c, F (c, 0) = 0) (ρ R : ℝ) : ∃ C, 0 ≤ C ∧
      ∀ c : P, ‖c‖ ≤ ρ → ∀ {φ : Fin n → ℝ × ℝ → ℝ}, (∀ m, IsTest (φ m)) →
      ∑ m, Nsq (max k 3) δ (φ m) ≤ R →
      Nsq k δ (fun x => F (c, fun m => φ m x)) ≤ C * ∑ m, Nsq (max k 3) δ (φ m) := by
  obtain ⟨C, hC0, hC⟩ := sobCompN_comp_lip k hδ hF hF0 ρ (max R 0)
  refine ⟨C, hC0, fun c hc {φ} hφ hR => ?_⟩
  have := hC c hc (ψ := fun _ _ => 0) hφ (fun _ => isTest_zero) (hR.trans (le_max_left _ _))
    (by simp [Nsq_zero_fun])
  have hF0' : F (c, fun _ => 0) = 0 := hF0 c
  simpa [hF0'] using this

end GWMemoir.SobCompN
