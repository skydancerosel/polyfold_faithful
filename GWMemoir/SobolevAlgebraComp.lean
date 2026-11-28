import GWMemoir.SobolevAlgebraH

/-!
# Composition with smooth functions: the estimates for test functions

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179: the nonlinear Cauchy–Riemann
operator in charts (Lemmas 3.32–3.34, the smoothness statements of §4 and Appendix 5) composes
sections of class `H^{3+m,δ}` with smooth functions.  This file gives the estimate behind it for a
smooth `G : ℝ → ℝ` with `G 0 = 0` and test functions on the cylinder.

* `exists_lip`: on `[-M, M]`, `G` is bounded and Lipschitz.
* `comp_sup1`: the pointwise differences of `G ∘ φ - G ∘ ψ` and of its first derivatives are
  bounded by `C ‖φ - ψ‖²_{3,0}` when `‖φ‖_{3,0}, ‖ψ‖_{3,0}` are bounded.
* `Nsq_mul_le_split`: a product estimate in which the first factor is bounded in `C^{k-2}`
  (or `C¹` for `k ≤ 2`) and in `H^{k,0}`, and the second in `H^{k,δ}` and, after weighting, in
  `C^{k+1-max(k,3)}`.
* **`comp_lip`**: for every `k`, `δ ≥ 0`, `R`, there is `C` with
  `‖G ∘ φ - G ∘ ψ‖²_{k,δ} ≤ C ‖φ - ψ‖²_{max(k,3),δ}` whenever
  `‖φ‖²_{max(k,3),δ}, ‖ψ‖²_{max(k,3),δ} ≤ R`.  By induction on `k`: the derivative
  `∂(G ∘ φ) = G'(φ) ∂φ` is split as `(G₁(φ) - G₁(ψ)) ∂φ + G'(0) ∂(φ - ψ) + G₁(ψ) ∂(φ - ψ)` with
  `G₁ = G' - G'(0)`, and the induction hypothesis is used for `G₁` with the weight `0`.
* `comp_bdd`: the bound `‖G ∘ φ‖²_{k,δ} ≤ C ‖φ‖²_{max(k,3),δ}`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff
open Set Filter Topology MeasureTheory Finset
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.SobAlg

/-! ## 1. Linearity, the chain rule and the norm of a derivative -/

lemma isTest_zero : IsTest (fun _ : ℝ × ℝ => (0 : ℝ)) :=
  ⟨contDiff_const, fun _ _ => rfl, ⟨0, fun _ _ _ => rfl⟩⟩

lemma isTest_comp {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (hG0 : G 0 = 0) {φ : ℝ × ℝ → ℝ}
    (hφ : IsTest φ) : IsTest (fun x => G (φ x)) where
  smooth := hG.comp hφ.smooth
  periodic s t := by simp only [hφ.periodic]
  bddSupp := by
    obtain ⟨R, hR⟩ := hφ.bddSupp
    exact ⟨R, fun s t h => by simp only [hR s t h, hG0]⟩

lemma Dv_add {F G : ℝ × ℝ → ℝ} (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    (v : ℝ × ℝ) : Dv v (fun x => F x + G x) = fun x => Dv v F x + Dv v G x := by
  funext x
  change fderiv ℝ (F + G) x v = _
  rw [((hF x).hasFDerivAt.add (hG x).hasFDerivAt).fderiv]
  rfl

lemma iterate_Dv_add {F G : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (v : ℝ × ℝ) : ∀ n, (Dv v)^[n] (fun x => F x + G x) =
      fun x => (Dv v)^[n] F x + (Dv v)^[n] G x
  | 0 => rfl
  | n + 1 => by
    rw [iterate_succ_Dv, iterate_Dv_add hF hG v n,
      Dv_add ((contDiff_iterate_Dv hF v n).differentiable (by simp))
        ((contDiff_iterate_Dv hG v n).differentiable (by simp))]
    simp only [iterate_succ_Dv]

lemma pD_add {F G : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (a b : ℕ) :
    pD a b (fun x => F x + G x) = fun x => pD a b F x + pD a b G x := by
  change (Dv (1, 0))^[a] ((Dv (0, 1))^[b] (fun x => F x + G x)) = _
  rw [iterate_Dv_add hF hG, iterate_Dv_add (contDiff_iterate_Dv hF _ b)
    (contDiff_iterate_Dv hG _ b)]
  rfl

lemma pD_const_mul {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (c : ℝ) (a b : ℕ) :
    pD a b (fun x => c * F x) = fun x => c * pD a b F x := by
  have h := pD_mul (F := fun _ => c) (G := F) contDiff_const hF a b
  rw [h]
  funext x
  have hc : ∀ i j, pD i j (fun _ : ℝ × ℝ => c) = fun _ => if i = 0 ∧ j = 0 then c else 0 := by
    intro i j
    rcases i with _ | i
    · rcases j with _ | j
      · rfl
      · rw [pD_succ_t]
        have : Dt (fun _ : ℝ × ℝ => c) = 0 := by funext y; simp [Dt]
        rw [this, pD_zero_fun]; funext y; simp
    · rw [pD_succ_s contDiff_const]
      have : Ds (fun _ : ℝ × ℝ => c) = 0 := by funext y; simp [Ds]
      rw [this, pD_zero_fun]; funext y; simp
  simp only [hc]
  rw [Finset.sum_eq_single 0, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; simp at h
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [hi]
  · intro h; simp at h

lemma Dv_comp {G : ℝ → ℝ} (hG : Differentiable ℝ G) {φ : ℝ × ℝ → ℝ}
    (hφ : Differentiable ℝ φ) (v : ℝ × ℝ) :
    Dv v (fun x => G (φ x)) = fun x => deriv G (φ x) * Dv v φ x := by
  funext x
  change fderiv ℝ (G ∘ φ) x v = _
  rw [((hG (φ x)).hasDerivAt.comp_hasFDerivAt x (hφ x).hasFDerivAt).fderiv]
  rfl

lemma En_add_le {f g : ℝ × ℝ → ℝ} (hf : IsTest f) (hg : IsTest g) {ν : ℝ} (hν : 0 ≤ ν) :
    En ν (fun x => f x + g x) ≤ 2 * (En ν f + En ν g) := by
  rw [En, En, En, ← integral_add (integrable_wsq hf hν) (integrable_wsq hg hν),
    ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (((integrable_wsq hf hν).add (integrable_wsq hg hν)).const_mul 2) (ae_of_all _ fun x => ?_)
  nlinarith [sq_nonneg (wt ν x * f x - wt ν x * g x)]

lemma Nsq_add_le {f g : ℝ × ℝ → ℝ} (hf : IsTest f) (hg : IsTest g) {ν : ℝ} (hν : 0 ≤ ν)
    (k : ℕ) : Nsq k ν (fun x => f x + g x) ≤ 2 * (Nsq k ν f + Nsq k ν g) := by
  rw [Nsq, Nsq, Nsq, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [pD_add hf.smooth hg.smooth]
  exact En_add_le (hf.pD _ _) (hg.pD _ _) hν

lemma Nsq_const_mul {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (c ν : ℝ) (k : ℕ) :
    Nsq k ν (fun x => c * f x) = c ^ 2 * Nsq k ν f := by
  rw [Nsq, Nsq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [pD_const_mul hf, En, En, ← integral_const_mul]
  congr 1; funext x; ring

lemma Nsq_succ_le {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) (ν : ℝ) :
    Nsq (k + 1) ν f ≤ (idx (k + 1)).card * (En ν f + Nsq k ν (Ds f) + Nsq k ν (Dt f)) := by
  rw [Nsq, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun p hp => ?_
  have hp' := mem_idx.1 hp
  have h1 := En_nonneg ν f
  have h2 := Nsq_nonneg k ν (Ds f)
  have h3 := Nsq_nonneg k ν (Dt f)
  obtain ⟨a, b⟩ := p
  simp only at hp' ⊢
  rcases a with _ | a
  · rcases b with _ | b
    · simp only [pD_zero]; linarith
    · rw [pD_succ_t]
      have := En_le_Nsq (show 0 + b ≤ k by omega) ν (Dt f); linarith
  · rw [pD_succ_s hf]
    have := En_le_Nsq (show a + b ≤ k by omega) ν (Ds f); linarith

lemma Nsq_zero_le (f : ℝ × ℝ → ℝ) (ν : ℝ) : Nsq 0 ν f ≤ (idx 0).card * En ν f := by
  rw [Nsq, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun p hp => ?_
  have hp' := mem_idx.1 hp
  obtain ⟨a, b⟩ := p
  simp only at hp' ⊢
  obtain rfl : a = 0 := by omega
  obtain rfl : b = 0 := by omega
  rfl

/-! ## 2. Pointwise bounds -/

/-- The sup constant at the weight `0`. -/
def K0 : ℝ := Csup 0 * (idx 2).card

lemma K0_nonneg : 0 ≤ K0 := mul_nonneg (Csup_nonneg le_rfl) (Nat.cast_nonneg _)

lemma pD_sq_le {f : ℝ × ℝ → ℝ} (hf : IsTest f) {k i j : ℕ} (h : i + j + 2 ≤ k) (x : ℝ × ℝ) :
    (pD i j f x) ^ 2 ≤ K0 * Nsq k 0 f := by
  have := wt_pD_sq_le hf le_rfl h x
  rwa [wt_zero, one_mul] at this

lemma abs_le_of_Nsq {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) {k : ℕ} (hk : 2 ≤ k) {ν R : ℝ}
    (hν : 0 ≤ ν) (h : Nsq k ν φ ≤ R) (x : ℝ × ℝ) : |φ x| ≤ Real.sqrt (K0 * R) := by
  refine Real.abs_le_sqrt ?_
  have h1 := pD_sq_le hφ (show 0 + 0 + 2 ≤ 2 by norm_num) x
  have h2 : Nsq 2 0 φ ≤ R :=
    ((Nsq_mono hk 0 φ).trans (Nsq_mono_wt le_rfl hν k hφ)).trans h
  simp only [pD_zero] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left h2 K0_nonneg)

/-- On `[-M, M]` a smooth function is bounded and Lipschitz. -/
lemma exists_lip {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (M : ℝ) : ∃ L, 0 ≤ L ∧
    (∀ y z, |y| ≤ M → |z| ≤ M → |G y - G z| ≤ L * |y - z|) ∧ ∀ y, |y| ≤ M → |G y| ≤ L := by
  obtain ⟨L1, hL1⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
    (hG.continuous_deriv (by simp)).continuousOn
  obtain ⟨L2, hL2⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
    hG.continuous.continuousOn
  refine ⟨max (max L1 L2) 0, le_max_right _ _, fun y z hy hz => ?_, fun y hy => ?_⟩
  · have hy' : y ∈ Icc (-M) M := abs_le.1 hy
    have hz' : z ∈ Icc (-M) M := abs_le.1 hz
    have := (convex_Icc (-M) M).norm_image_sub_le_of_norm_deriv_le
      (fun w _ => (hG.differentiable (by simp) w)) (fun w hw => (hL1 w hw).trans
        ((le_max_left L1 L2).trans (le_max_left _ 0))) hz' hy'
    simpa [Real.norm_eq_abs] using this
  · have := hL2 y (abs_le.1 hy)
    rw [Real.norm_eq_abs] at this
    exact this.trans ((le_max_right L1 L2).trans (le_max_left _ 0))

/-- `En ν (G ∘ φ - G ∘ ψ) ≤ L² En ν (φ - ψ)` when `φ, ψ` take values in `[-M, M]`. -/
lemma En_comp_le {G : ℝ → ℝ} {φ ψ : ℝ × ℝ → ℝ} (hφ : IsTest φ) (hψ : IsTest ψ) {ν M L : ℝ}
    (hν : 0 ≤ ν) (hφM : ∀ x, |φ x| ≤ M) (hψM : ∀ x, |ψ x| ≤ M)
    (hL : ∀ y z, |y| ≤ M → |z| ≤ M → |G y - G z| ≤ L * |y - z|) :
    En ν (fun x => G (φ x) - G (ψ x)) ≤ L ^ 2 * En ν (fun x => φ x - ψ x) := by
  rw [En, En, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    ((integrable_wsq (isTest_sub hφ hψ) hν).const_mul _) (ae_of_all _ fun x => ?_)
  have h1 := hL _ _ (hφM x) (hψM x)
  have h2 : (G (φ x) - G (ψ x)) ^ 2 ≤ L ^ 2 * (φ x - ψ x) ^ 2 := by
    have := abs_nonneg (G (φ x) - G (ψ x))
    rw [← sq_abs, ← sq_abs (φ x - ψ x), ← mul_pow]
    exact pow_le_pow_left₀ this h1 2
  simp only [mul_pow]
  nlinarith [sq_nonneg (wt ν x)]

/-- **First-order pointwise differences**: if `‖φ‖²_{3,0}, ‖ψ‖²_{3,0} ≤ R`, then for `i + j ≤ 1`,
`(∂^{(i,j)}(G ∘ φ) - ∂^{(i,j)}(G ∘ ψ))² ≤ C ‖φ - ψ‖²_{3,0}`. -/
lemma comp_sup1 {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (R : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ {φ ψ : ℝ × ℝ → ℝ}, IsTest φ → IsTest ψ → Nsq 3 0 φ ≤ R → Nsq 3 0 ψ ≤ R →
      ∀ i j, i + j ≤ 1 → ∀ x, (pD i j (fun x => G (φ x)) x - pD i j (fun x => G (ψ x)) x) ^ 2 ≤
        C * Nsq 3 0 (fun x => φ x - ψ x) := by
  set R' := max R 0
  have hR' : 0 ≤ R' := le_max_right _ _
  set M := Real.sqrt (K0 * R')
  have hG' : ContDiff ℝ ∞ (deriv G) := hG.iterate_deriv 1
  obtain ⟨L, -, hL, -⟩ := exists_lip hG M
  obtain ⟨L', -, hL', hL'b⟩ := exists_lip hG' M
  refine ⟨2 * L ^ 2 * K0 + 2 * (L' ^ 2 * K0 * (K0 * R') + L' ^ 2 * K0), by
    have := K0_nonneg; positivity, ?_⟩
  intro φ ψ hφ hψ hRφ hRψ i j hij x
  replace hRφ := hRφ.trans (le_max_left R 0)
  replace hRψ := hRψ.trans (le_max_left R 0)
  have hd := isTest_sub hφ hψ
  have hN := Nsq_nonneg 3 0 (fun x => φ x - ψ x)
  have hφM := abs_le_of_Nsq hφ (by norm_num) le_rfl hRφ
  have hψM := abs_le_of_Nsq hψ (by norm_num) le_rfl hRψ
  have hK := K0_nonneg
  have e0 : (φ x - ψ x) ^ 2 ≤ K0 * Nsq 3 0 (fun x => φ x - ψ x) := by
    have := pD_sq_le hd (show 0 + 0 + 2 ≤ 3 by norm_num) x
    simpa using this
  have hR0 : 0 ≤ R' := hR'
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hij with h0 | h1
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    simp only [pD_zero]
    have h2 := hL _ _ (hφM x) (hψM x)
    have h3 : (G (φ x) - G (ψ x)) ^ 2 ≤ L ^ 2 * (φ x - ψ x) ^ 2 := by
      rw [← sq_abs, ← sq_abs (φ x - ψ x), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    nlinarith [sq_nonneg L, mul_nonneg (mul_nonneg (sq_nonneg L') hK) (mul_nonneg hK hR0),
      mul_nonneg (mul_nonneg (sq_nonneg L') hK) hN,
      mul_le_mul_of_nonneg_left e0 (sq_nonneg L)]
  · -- `∂^{(i,j)} = Dv v` for `v = (1,0)` or `(0,1)`.
    obtain ⟨v, hv⟩ : ∃ v, ∀ f : ℝ × ℝ → ℝ, pD i j f = Dv v f := by
      rcases (show (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨(1, 0), fun f => rfl⟩
      · exact ⟨(0, 1), fun f => rfl⟩
    have hdφ := hφ.smooth.differentiable (by simp)
    have hdψ := hψ.smooth.differentiable (by simp)
    rw [hv, hv, Dv_comp (hG.differentiable (by simp)) hdφ,
      Dv_comp (hG.differentiable (by simp)) hdψ]
    have eφ : (Dv v φ x) ^ 2 ≤ K0 * R' := by
      have := pD_sq_le hφ (show i + j + 2 ≤ 3 by omega) x
      rw [hv] at this
      exact this.trans (mul_le_mul_of_nonneg_left hRφ hK)
    have ed : (Dv v φ x - Dv v ψ x) ^ 2 ≤ K0 * Nsq 3 0 (fun x => φ x - ψ x) := by
      have := pD_sq_le hd (show i + j + 2 ≤ 3 by omega) x
      rwa [hv, Dv_sub hdφ hdψ] at this
    have h2 := hL' _ _ (hφM x) (hψM x)
    have h3 : (deriv G (φ x) - deriv G (ψ x)) ^ 2 ≤ L' ^ 2 * (φ x - ψ x) ^ 2 := by
      rw [← sq_abs, ← sq_abs (φ x - ψ x), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have h4 : (deriv G (ψ x)) ^ 2 ≤ L' ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hL'b _ (hψM x)) 2
    have e : deriv G (φ x) * Dv v φ x - deriv G (ψ x) * Dv v ψ x =
        (deriv G (φ x) - deriv G (ψ x)) * Dv v φ x + deriv G (ψ x) * (Dv v φ x - Dv v ψ x) := by
      ring
    rw [e]
    have t1 : ((deriv G (φ x) - deriv G (ψ x)) * Dv v φ x) ^ 2 ≤
        L' ^ 2 * K0 * (K0 * R') * Nsq 3 0 (fun x => φ x - ψ x) := by
      rw [mul_pow]
      calc (deriv G (φ x) - deriv G (ψ x)) ^ 2 * Dv v φ x ^ 2
          ≤ (L' ^ 2 * (K0 * Nsq 3 0 (fun x => φ x - ψ x))) * (K0 * R') := by
            gcongr
            exact h3.trans (mul_le_mul_of_nonneg_left e0 (sq_nonneg _))
        _ = L' ^ 2 * K0 * (K0 * R') * Nsq 3 0 (fun x => φ x - ψ x) := by ring
    have t2 : (deriv G (ψ x) * (Dv v φ x - Dv v ψ x)) ^ 2 ≤
        L' ^ 2 * K0 * Nsq 3 0 (fun x => φ x - ψ x) := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul h4 ed (sq_nonneg _) (sq_nonneg _)
    have t3 : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := fun a b => by
      nlinarith [sq_nonneg (a - b)]
    refine (t3 _ _).trans ?_
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg L) hK) hN]

/-! ## 3. A product estimate with mixed bounds -/

/-- **The product estimate used for compositions.**  If `F` is bounded in `C^{max(k,3)-2}` by
`A₁` and in `H^{k,0}` by `A₂`, and `g` is bounded in `H^{k,δ}` by `B₂` and, weighted, in
`C^{k+1-max(k,3)}` by `B₁`, then `‖F g‖²_{k,δ} ≤ KL k (A₁ B₂ + B₁ A₂)`. -/
theorem Nsq_mul_le_split {F g : ℝ × ℝ → ℝ} (hF : IsTest F) (hg : IsTest g) {k : ℕ} {δ : ℝ}
    (hδ : 0 ≤ δ) {A₁ A₂ B₁ B₂ : ℝ} (hA₁ : 0 ≤ A₁) (hB₁ : 0 ≤ B₁)
    (hF1 : ∀ i j, i + j + 2 ≤ max k 3 → ∀ x, (pD i j F x) ^ 2 ≤ A₁) (hF2 : Nsq k 0 F ≤ A₂)
    (hg1 : ∀ i j, i + j + max k 3 ≤ k + 1 → ∀ x, (wt δ x * pD i j g x) ^ 2 ≤ B₁)
    (hg2 : Nsq k δ g ≤ B₂) :
    Nsq k δ (fun x => F x * g x) ≤ KL k * (A₁ * B₂ + B₁ * A₂) := by
  refine Nsq_mul_le hF.smPer hg hδ fun a b i j hab hi hj => ?_
  have e : δ = 0 + δ := by ring
  have hB₂ : 0 ≤ B₂ := (Nsq_nonneg k δ g).trans hg2
  have hA₂ : 0 ≤ A₂ := (Nsq_nonneg k 0 F).trans hF2
  by_cases hij : i + j + 2 ≤ max k 3
  · rw [e]
    refine (En_mul_le_left hδ (hg.pD _ _) (A := A₁) fun y => ?_).trans ?_
    · rw [wt_zero, one_mul]; exact hF1 i j hij y
    · have := (En_le_Nsq (show a - i + (b - j) ≤ k by omega) δ g).trans hg2
      have : A₁ * En δ (pD (a - i) (b - j) g) ≤ A₁ * B₂ := mul_le_mul_of_nonneg_left this hA₁
      nlinarith [mul_nonneg hB₁ hA₂]
  · rw [e]
    refine (En_mul_le_right le_rfl (hF.pD _ _) (B := B₁) fun y =>
      hg1 (a - i) (b - j) (by omega) y).trans ?_
    have := (En_le_Nsq (show i + j ≤ k by omega) 0 F).trans hF2
    have : B₁ * En 0 (pD i j F) ≤ B₁ * A₂ := mul_le_mul_of_nonneg_left this hB₁
    nlinarith [mul_nonneg hA₁ hB₂]

/-! ## 4. The induction -/

/-- `G₁ = G' - G'(0)`. -/
def shiftD (G : ℝ → ℝ) (y : ℝ) : ℝ := deriv G y - deriv G 0

lemma contDiff_shiftD {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (shiftD G) :=
  (hG.iterate_deriv 1).sub contDiff_const

@[simp] lemma shiftD_zero (G : ℝ → ℝ) : shiftD G 0 = 0 := sub_self _

lemma Nsq_zero_fun (k : ℕ) (ν : ℝ) : Nsq k ν (fun _ => (0 : ℝ)) = 0 := by
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [show (fun _ : ℝ × ℝ => (0 : ℝ)) = 0 from rfl, pD_zero_fun, En]
  simp

@[simp] lemma pD_zero_fun' (a b : ℕ) : pD a b (fun _ : ℝ × ℝ => (0 : ℝ)) = fun _ => 0 :=
  pD_zero_fun a b

/-- One direction of the induction step: the bound for `Dv v (G ∘ φ - G ∘ ψ)` in `H^{k,δ}`. -/
lemma dir_bound {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) {R : ℝ}
    (hR : 0 ≤ R) {v : ℝ × ℝ} {a0 b0 : ℕ} (hab0 : a0 + b0 = 1) (hv : ∀ φ, Dv v φ = pD a0 b0 φ)
    {CI : ℝ} (hCI0 : 0 ≤ CI)
    (hCI : ∀ {φ ψ : ℝ × ℝ → ℝ}, IsTest φ → IsTest ψ → Nsq (max k 3) 0 φ ≤ R →
      Nsq (max k 3) 0 ψ ≤ R → Nsq k 0 (fun x => shiftD G (φ x) - shiftD G (ψ x)) ≤
        CI * Nsq (max k 3) 0 (fun x => φ x - ψ x))
    {CS : ℝ} (hCS0 : 0 ≤ CS)
    (hCS : ∀ {φ ψ : ℝ × ℝ → ℝ}, IsTest φ → IsTest ψ → Nsq 3 0 φ ≤ R → Nsq 3 0 ψ ≤ R →
      ∀ i j, i + j ≤ 1 → ∀ x, (pD i j (fun x => shiftD G (φ x)) x -
        pD i j (fun x => shiftD G (ψ x)) x) ^ 2 ≤ CS * Nsq 3 0 (fun x => φ x - ψ x)) :
    ∃ C, 0 ≤ C ∧ ∀ {φ ψ : ℝ × ℝ → ℝ}, IsTest φ → IsTest ψ → Nsq (max (k + 1) 3) δ φ ≤ R →
      Nsq (max (k + 1) 3) δ ψ ≤ R → Nsq k δ (Dv v (fun x => G (φ x) - G (ψ x))) ≤
        C * Nsq (max (k + 1) 3) δ (fun x => φ x - ψ x) := by
  set G1 := shiftD G
  have hG1 : ContDiff ℝ ∞ G1 := contDiff_shiftD hG
  set k' := max (k + 1) 3 - 1
  set c := deriv G 0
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
  refine ⟨6 * Q + 4 * c ^ 2 * ck, by positivity, ?_⟩
  intro φ ψ hφ hψ hRφ hRψ
  set D := Nsq (max (k + 1) 3) δ (fun x => φ x - ψ x)
  have hd := isTest_sub hφ hψ
  have hD0 : 0 ≤ D := Nsq_nonneg _ _ _
  -- monotonicity of the norms
  have mono : ∀ {f : ℝ × ℝ → ℝ}, IsTest f → ∀ {j : ℕ}, j ≤ max (k + 1) 3 → ∀ {ν : ℝ}, 0 ≤ ν →
      ν ≤ δ → Nsq j ν f ≤ Nsq (max (k + 1) 3) δ f := fun hf j hj ν hν hνδ =>
    (Nsq_mono hj ν _).trans (Nsq_mono_wt hν hνδ _ hf)
  have m1φ : Nsq (max k 3) 0 φ ≤ R := (mono hφ (by omega) le_rfl hδ).trans hRφ
  have m1ψ : Nsq (max k 3) 0 ψ ≤ R := (mono hψ (by omega) le_rfl hδ).trans hRψ
  have m3φ : Nsq 3 0 φ ≤ R := (mono hφ (by omega) le_rfl hδ).trans hRφ
  have m3ψ : Nsq 3 0 ψ ≤ R := (mono hψ (by omega) le_rfl hδ).trans hRψ
  have hφ1 : Nsq (k + 1) δ φ ≤ R := (mono hφ (by omega) hδ le_rfl).trans hRφ
  have dk : Nsq (max k 3) 0 (fun x => φ x - ψ x) ≤ D := mono hd (by omega) le_rfl hδ
  have d3 : Nsq 3 0 (fun x => φ x - ψ x) ≤ D := mono hd (by omega) le_rfl hδ
  have dk1 : Nsq (k + 1) δ (fun x => φ x - ψ x) ≤ D := mono hd (by omega) hδ le_rfl
  have hφ1T := isTest_comp hG1 (shiftD_zero G) hφ
  have hψ1T := isTest_comp hG1 (shiftD_zero G) hψ
  -- the two factors `F = G₁ ∘ φ - G₁ ∘ ψ` and `F₂ = G₁ ∘ ψ`
  have hFT := isTest_sub hφ1T hψ1T
  have hFA1 : ∀ i j, i + j + 2 ≤ max k 3 → ∀ x,
      (pD i j (fun x => G1 (φ x) - G1 (ψ x)) x) ^ 2 ≤ (K0 * CI + CS) * D := by
    intro i j hij x
    by_cases h : i + j + 2 ≤ k
    · refine (pD_sq_le hFT h x).trans ?_
      have := (hCI hφ hψ m1φ m1ψ).trans (mul_le_mul_of_nonneg_left dk hCI0)
      nlinarith [mul_le_mul_of_nonneg_left this hK0, mul_nonneg hCS0 hD0]
    · rw [pD_sub hφ1T.smooth hψ1T.smooth]
      refine (hCS hφ hψ m3φ m3ψ i j (by omega) x).trans ?_
      nlinarith [mul_le_mul_of_nonneg_left d3 hCS0, mul_nonneg (mul_nonneg hK0 hCI0) hD0]
  have hFA2 : Nsq k 0 (fun x => G1 (φ x) - G1 (ψ x)) ≤ CI * D :=
    (hCI hφ hψ m1φ m1ψ).trans (mul_le_mul_of_nonneg_left dk hCI0)
  have hF2A2 : Nsq k 0 (fun x => G1 (ψ x)) ≤ CI * R := by
    have := hCI hψ isTest_zero m1ψ (by rw [Nsq_zero_fun]; exact hR)
    simp only [G1, shiftD_zero, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left m1ψ hCI0)
  have hF2A1 : ∀ i j, i + j + 2 ≤ max k 3 → ∀ x,
      (pD i j (fun x => G1 (ψ x)) x) ^ 2 ≤ (K0 * CI + CS) * R := by
    intro i j hij x
    by_cases h : i + j + 2 ≤ k
    · refine (pD_sq_le hψ1T h x).trans ?_
      nlinarith [mul_le_mul_of_nonneg_left hF2A2 hK0, mul_nonneg hCS0 hR]
    · have := hCS hψ isTest_zero m3ψ (by rw [Nsq_zero_fun]; exact hR) i j (by omega) x
      simp only [G1, shiftD_zero, pD_zero_fun', sub_zero] at this
      refine this.trans ?_
      nlinarith [mul_le_mul_of_nonneg_left m3ψ hCS0, mul_nonneg (mul_nonneg hK0 hCI0) hR]
  -- the factors `Dv v φ` and `Dv v (φ - ψ)`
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
  -- the three terms
  have hX : Nsq k δ (fun x => (G1 (φ x) - G1 (ψ x)) * Dv v φ x) ≤ Q * D := by
    refine (Nsq_mul_le_split hFT (hgT hφ) hδ (mul_nonneg (by positivity) hD0)
      (mul_nonneg (mul_nonneg hCδ hc2) (mul_nonneg hck' hR)) hFA1 hFA2 (hg1 hφ hRφ)
      (hg2 hφ hφ1)).trans (le_of_eq ?_)
    rw [hQ]; ring
  have hZ : Nsq k δ (fun x => G1 (ψ x) * Dv v (fun x => φ x - ψ x) x) ≤ Q * D := by
    refine (Nsq_mul_le_split hψ1T (hgT hd) hδ (mul_nonneg (by positivity) hR)
      (mul_nonneg (mul_nonneg hCδ hc2) (mul_nonneg hck' hD0)) hF2A1 hF2A2 (hg1 hd le_rfl)
      (hg2 hd dk1)).trans (le_of_eq ?_)
    rw [hQ]; ring
  have hY : Nsq k δ (fun x => c * Dv v (fun x => φ x - ψ x) x) ≤ c ^ 2 * ck * D := by
    rw [Nsq_const_mul (hgT hd).smooth, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hg2 hd dk1) (sq_nonneg c)
  -- the decomposition
  have hdφ := hφ.smooth.differentiable (by simp)
  have hdψ := hψ.smooth.differentiable (by simp)
  have hdG := hG.differentiable (by simp)
  have e : Dv v (fun x => G (φ x) - G (ψ x)) = fun x =>
      ((G1 (φ x) - G1 (ψ x)) * Dv v φ x + c * Dv v (fun x => φ x - ψ x) x) +
        G1 (ψ x) * Dv v (fun x => φ x - ψ x) x := by
    have hGφ : Differentiable ℝ (fun x => G (φ x)) := (hG.comp hφ.smooth).differentiable (by simp)
    have hGψ : Differentiable ℝ (fun x => G (ψ x)) := (hG.comp hψ.smooth).differentiable (by simp)
    rw [Dv_sub hGφ hGψ, Dv_comp hdG hdφ, Dv_comp hdG hdψ, Dv_sub hdφ hdψ]
    funext x
    simp only [G1, shiftD, c]
    ring
  rw [e]
  have hXT := isTest_mul hFT (hgT hφ)
  have hYT := (hgT hd).const_mul c
  have hZT := isTest_mul hψ1T (hgT hd)
  have hXYT : IsTest (fun x => (G1 (φ x) - G1 (ψ x)) * Dv v φ x +
      c * Dv v (fun x => φ x - ψ x) x) := hXT.add hYT
  refine (Nsq_add_le hXYT hZT hδ k).trans ?_
  have h1 := Nsq_add_le hXT hYT hδ k
  have : Nsq k δ (fun x => (G1 (φ x) - G1 (ψ x)) * Dv v φ x +
      c * Dv v (fun x => φ x - ψ x) x) ≤ 2 * (Q * D + c ^ 2 * ck * D) :=
    h1.trans (by gcongr)
  rw [show (6 * Q + 4 * c ^ 2 * ck) * D = 6 * (Q * D) + 4 * (c ^ 2 * ck * D) by ring]
  linarith

/-- **Composition with a smooth function, on bounded sets**: for `G` smooth with `G 0 = 0`, every
`k`, `δ ≥ 0` and `R`, there is `C` with `‖G ∘ φ - G ∘ ψ‖²_{k,δ} ≤ C ‖φ - ψ‖²_{max(k,3),δ}` for test
functions with `‖φ‖²_{max(k,3),δ}, ‖ψ‖²_{max(k,3),δ} ≤ R`. -/
theorem comp_lip (k : ℕ) : ∀ {δ : ℝ}, 0 ≤ δ → ∀ {G : ℝ → ℝ}, ContDiff ℝ ∞ G → G 0 = 0 →
    ∀ R : ℝ, ∃ C, 0 ≤ C ∧ ∀ {φ ψ : ℝ × ℝ → ℝ}, IsTest φ → IsTest ψ →
      Nsq (max k 3) δ φ ≤ R → Nsq (max k 3) δ ψ ≤ R →
      Nsq k δ (fun x => G (φ x) - G (ψ x)) ≤ C * Nsq (max k 3) δ (fun x => φ x - ψ x) := by
  induction k with
  | zero =>
    intro δ hδ G hG hG0 R
    set R' := max R 0
    obtain ⟨L, -, hL, -⟩ := exists_lip hG (Real.sqrt (K0 * R'))
    have hc : (0 : ℝ) ≤ (idx 0).card := Nat.cast_nonneg _
    refine ⟨(idx 0).card * L ^ 2, by positivity, fun {φ ψ} hφ hψ hRφ hRψ => ?_⟩
    have hφM := abs_le_of_Nsq hφ (by norm_num) hδ (hRφ.trans (le_max_left R 0))
    have hψM := abs_le_of_Nsq hψ (by norm_num) hδ (hRψ.trans (le_max_left R 0))
    have h1 := En_comp_le hφ hψ hδ hφM hψM hL
    have h2 : En δ (fun x => φ x - ψ x) ≤ Nsq (max 0 3) δ (fun x => φ x - ψ x) :=
      En_le_Nsq (a := 0) (b := 0) (by norm_num) δ _
    calc Nsq 0 δ (fun x => G (φ x) - G (ψ x))
        ≤ (idx 0).card * En δ (fun x => G (φ x) - G (ψ x)) := Nsq_zero_le _ _
      _ ≤ (idx 0).card * (L ^ 2 * Nsq (max 0 3) δ (fun x => φ x - ψ x)) := by
          gcongr; exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg L))
      _ = (idx 0).card * L ^ 2 * Nsq (max 0 3) δ (fun x => φ x - ψ x) := by ring
  | succ k ih =>
    intro δ hδ G hG hG0 R
    set R' := max R 0
    have hR' : 0 ≤ R' := le_max_right _ _
    obtain ⟨CI, hCI0, hCI⟩ := ih le_rfl (contDiff_shiftD hG) (shiftD_zero G) R'
    obtain ⟨CS, hCS0, hCS⟩ := comp_sup1 (contDiff_shiftD hG) R'
    obtain ⟨Cs, hCs0, hCs⟩ := dir_bound (k := k) hδ hG hR' (v := (1, 0)) (a0 := 1) (b0 := 0)
      rfl (fun _ => rfl) hCI0 hCI hCS0 hCS
    obtain ⟨Ct, hCt0, hCt⟩ := dir_bound (k := k) hδ hG hR' (v := (0, 1)) (a0 := 0) (b0 := 1)
      rfl (fun _ => rfl) hCI0 hCI hCS0 hCS
    obtain ⟨L, -, hL, -⟩ := exists_lip hG (Real.sqrt (K0 * R'))
    have hc : (0 : ℝ) ≤ (idx (k + 1)).card := Nat.cast_nonneg _
    refine ⟨(idx (k + 1)).card * (L ^ 2 + Cs + Ct), by positivity,
      fun {φ ψ} hφ hψ hRφ hRψ => ?_⟩
    replace hRφ := hRφ.trans (le_max_left R 0)
    replace hRψ := hRψ.trans (le_max_left R 0)
    have hφM := abs_le_of_Nsq hφ (by omega) hδ hRφ
    have hψM := abs_le_of_Nsq hψ (by omega) hδ hRψ
    have hf : ContDiff ℝ ∞ (fun x => G (φ x) - G (ψ x)) :=
      (hG.comp hφ.smooth).sub (hG.comp hψ.smooth)
    have h1 := En_comp_le hφ hψ hδ hφM hψM hL
    have h2 : En δ (fun x => φ x - ψ x) ≤ Nsq (max (k + 1) 3) δ (fun x => φ x - ψ x) :=
      En_le_Nsq (a := 0) (b := 0) (by omega) δ _
    have hD := Nsq_nonneg (max (k + 1) 3) δ (fun x => φ x - ψ x)
    calc Nsq (k + 1) δ (fun x => G (φ x) - G (ψ x))
        ≤ (idx (k + 1)).card * (En δ (fun x => G (φ x) - G (ψ x)) +
            Nsq k δ (Ds (fun x => G (φ x) - G (ψ x))) +
            Nsq k δ (Dt (fun x => G (φ x) - G (ψ x)))) := Nsq_succ_le hf k δ
      _ ≤ (idx (k + 1)).card * (L ^ 2 * Nsq (max (k + 1) 3) δ (fun x => φ x - ψ x) +
            Cs * Nsq (max (k + 1) 3) δ (fun x => φ x - ψ x) +
            Ct * Nsq (max (k + 1) 3) δ (fun x => φ x - ψ x)) := by
          gcongr
          · exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg L))
          · exact hCs hφ hψ hRφ hRψ
          · exact hCt hφ hψ hRφ hRψ
      _ = (idx (k + 1)).card * (L ^ 2 + Cs + Ct) *
            Nsq (max (k + 1) 3) δ (fun x => φ x - ψ x) := by ring

/-- **The bound on bounded sets**: `‖G ∘ φ‖²_{k,δ} ≤ C ‖φ‖²_{max(k,3),δ}` if
`‖φ‖²_{max(k,3),δ} ≤ R`. -/
theorem comp_bdd (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (hG0 : G 0 = 0)
    (R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ {φ : ℝ × ℝ → ℝ}, IsTest φ → Nsq (max k 3) δ φ ≤ R →
      Nsq k δ (fun x => G (φ x)) ≤ C * Nsq (max k 3) δ φ := by
  obtain ⟨C, hC0, hC⟩ := comp_lip k hδ hG hG0 (max R 0)
  refine ⟨C, hC0, fun {φ} hφ hR => ?_⟩
  have := hC hφ isTest_zero (hR.trans (le_max_left _ _))
    (by rw [Nsq_zero_fun]; exact le_max_right _ _)
  simpa [hG0] using this

end GWMemoir.SobAlg
