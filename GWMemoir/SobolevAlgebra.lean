import GWMemoir.Completeness

/-!
# Products in `H^{k,δ}(ℝ × S¹)`: the estimates for test functions (Memoir §5.6, pp. 164–165)

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §5.6 (Banach algebra
properties, Theorem 5.7) and the Sobolev embedding used there.  The disc blocks and the neck blocks
of `GWMemoir.SectionSpaces` are both the spaces `H^{k,δ}(ℝ × S¹)` of
`Polyfold.Chapter1.CylinderSobolevSpaces`, so everything is stated on the cylinder.

This file works with test functions only; `GWMemoir.SobolevAlgebraH` passes to the completions.

* `Dv v`: the derivative in the direction `v` (`Ds = Dv (1,0)`, `Dt = Dv (0,1)`), and the
  **Leibniz rule** `pD_mul`:
  `∂_s^a ∂_t^b (F G) = ∑_{i ≤ a, j ≤ b} C(a,i) C(b,j) ∂_s^i ∂_t^j F · ∂_s^{a-i} ∂_t^{b-j} G`.
* `En ν f = ∫ (e^{ν|s|} f)²` and `Nsq k ν φ = ∑_{a+b ≤ k} En ν (∂_s^a ∂_t^b φ)`, which is
  `‖φ‖²_{k,ν}` (`norm_sq_toH`).
* `En_pD_mul_le`, `Nsq_mul_le`: the square norm of a product is bounded by a constant times any
  common bound of the energies of the terms of the Leibniz rule.
* **Weighted Sobolev bound** `wt_sq_le`: `(e^{ν|s|} ψ(x))² ≤ C_ν ‖ψ‖²_{2,ν}`; the weight is carried
  by `e^{±νs} ψ` and the unweighted bound `test_abs_le_norm` of `GWMemoir.Completeness`.  For the
  derivatives (`wt_pD_sq_le`): `(e^{ν|s|} ∂^α ψ(x))² ≤ C ‖ψ‖²_{k,ν}` for `|α| ≤ k - 2`.
* **Products** `Nsq_mul_le_prod`: for `m ≥ 3`, `k ≤ m`, `δ, σ ≥ 0`,
  `‖φ ψ‖²_{k,δ+σ} ≤ C ‖φ‖²_{m,δ} ‖ψ‖²_{k,σ}` (the proof of Theorem 5.7, p. 164: in every term of
  the Leibniz rule one factor has order `≤ m - 2` or the other has order `≤ k - 2`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff
open Set Filter Topology MeasureTheory Finset
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.SobAlg

/-! ## 1. Directional derivatives and the Leibniz rule -/

/-- The derivative in the direction `v`; `Ds = Dv (1,0)` and `Dt = Dv (0,1)`. -/
def Dv (v : ℝ × ℝ) (φ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun x => fderiv ℝ φ x v

lemma Ds_eq_Dv : Ds = Dv (1, 0) := rfl

lemma Dt_eq_Dv : Dt = Dv (0, 1) := rfl

lemma contDiff_Dv {φ : ℝ × ℝ → ℝ} (h : ContDiff ℝ ∞ φ) (v : ℝ × ℝ) : ContDiff ℝ ∞ (Dv v φ) :=
  (h.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

lemma contDiff_iterate_Dv {φ : ℝ × ℝ → ℝ} (h : ContDiff ℝ ∞ φ) (v : ℝ × ℝ) :
    ∀ n, ContDiff ℝ ∞ ((Dv v)^[n] φ)
  | 0 => h
  | n + 1 => by
    rw [Function.iterate_succ_apply']; exact contDiff_Dv (contDiff_iterate_Dv h v n) v

lemma iterate_succ_Dv (v : ℝ × ℝ) (n : ℕ) (F : ℝ × ℝ → ℝ) :
    (Dv v)^[n + 1] F = Dv v ((Dv v)^[n] F) :=
  Function.iterate_succ_apply' _ _ _

lemma Dv_mul {F G : ℝ × ℝ → ℝ} (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    (v : ℝ × ℝ) : Dv v (fun y => F y * G y) = fun x => Dv v F x * G x + F x * Dv v G x := by
  funext x
  simp only [Dv]
  rw [show (fun y => F y * G y) = F * G from rfl,
    ((hF x).hasFDerivAt.mul (hG x).hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

lemma Dv_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : ι → ℝ × ℝ → ℝ)
    (hf : ∀ i, Differentiable ℝ (f i)) (v : ℝ × ℝ) :
    Dv v (fun x => ∑ i ∈ s, c i * f i x) = fun x => ∑ i ∈ s, c i * Dv v (f i) x := by
  funext x
  simp only [Dv]
  have : HasFDerivAt (fun x => ∑ i ∈ s, c i * f i x) (∑ i ∈ s, c i • fderiv ℝ (f i) x) x :=
    HasFDerivAt.fun_sum (fun i _ => (hf i x).hasFDerivAt.const_mul (c i))
  rw [this.fderiv]
  simp

lemma iterate_Dv_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : ι → ℝ × ℝ → ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (v : ℝ × ℝ) : ∀ n,
    (Dv v)^[n] (fun x => ∑ i ∈ s, c i * f i x) = fun x => ∑ i ∈ s, c i * (Dv v)^[n] (f i) x
  | 0 => rfl
  | n + 1 => by
    rw [iterate_succ_Dv, iterate_Dv_sum s c f hf v n,
      Dv_sum s c _ (fun i => (contDiff_iterate_Dv (hf i) v n).differentiable (by simp)) v]
    simp only [iterate_succ_Dv]

/-- The Leibniz rule in one direction. -/
lemma iterate_Dv_mul {F G : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (v : ℝ × ℝ) : ∀ n, (Dv v)^[n] (fun x => F x * G x) = fun x =>
      ∑ i ∈ range (n + 1), (n.choose i : ℝ) * ((Dv v)^[i] F x * (Dv v)^[n - i] G x)
  | 0 => by funext x; simp
  | n + 1 => by
    rw [iterate_succ_Dv, iterate_Dv_mul hF hG v n,
      Dv_sum (range (n + 1)) (fun i => (n.choose i : ℝ))
        (fun i x => (Dv v)^[i] F x * (Dv v)^[n - i] G x)
        (fun i => ((contDiff_iterate_Dv hF v i).mul
          (contDiff_iterate_Dv hG v (n - i))).differentiable (by simp)) v]
    funext x
    have key := Finset.sum_choose_succ_mul (R := ℝ)
      (fun i j => (Dv v)^[i] F x * (Dv v)^[j] G x) n
    refine Eq.trans ?_ key.symm
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [Dv_mul ((contDiff_iterate_Dv hF v i).differentiable (by simp))
      ((contDiff_iterate_Dv hG v (n - i)).differentiable (by simp)) v]
    rw [← iterate_succ_Dv, ← iterate_succ_Dv, show n + 1 - i = n - i + 1 by omega]
    ring

/-- **The Leibniz rule** for `∂_s^a ∂_t^b`. -/
theorem pD_mul {F G : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (a b : ℕ) :
    pD a b (fun x => F x * G x) = fun x => ∑ i ∈ range (a + 1), ∑ j ∈ range (b + 1),
      ((a.choose i : ℝ) * (b.choose j : ℝ)) * (pD i j F x * pD (a - i) (b - j) G x) := by
  have e : pD a b (fun x => F x * G x) =
      (Dv (1, 0))^[a] ((Dv (0, 1))^[b] (fun x => F x * G x)) := rfl
  rw [e, iterate_Dv_mul hF hG, iterate_Dv_sum (range (b + 1)) (fun j => (b.choose j : ℝ))
    (fun j x => (Dv (0, 1))^[j] F x * (Dv (0, 1))^[b - j] G x)
    (fun j => (contDiff_iterate_Dv hF _ j).mul (contDiff_iterate_Dv hG _ (b - j)))]
  funext x
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iterate_Dv_mul (contDiff_iterate_Dv hF _ j) (contDiff_iterate_Dv hG _ (b - j)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [pD, Ds_eq_Dv, Dt_eq_Dv]
  ring

/-! ## 2. Weighted energies -/

/-- The weighted energy `∫ (e^{ν|s|} f)²`. -/
def En (ν : ℝ) (f : ℝ × ℝ → ℝ) : ℝ := ∫ x, (wt ν x * f x) ^ 2 ∂cyl

lemma En_nonneg (ν : ℝ) (f : ℝ × ℝ → ℝ) : 0 ≤ En ν f :=
  integral_nonneg fun _ => sq_nonneg _

/-- `∑_{a+b ≤ k} En ν (∂_s^a ∂_t^b φ)`, the square of the norm of `H^{k,ν}` (`norm_sq_toH`). -/
def Nsq (k : ℕ) (ν : ℝ) (φ : ℝ × ℝ → ℝ) : ℝ := ∑ p ∈ idx k, En ν (pD p.1 p.2 φ)

lemma Nsq_nonneg (k : ℕ) (ν : ℝ) (φ : ℝ × ℝ → ℝ) : 0 ≤ Nsq k ν φ :=
  Finset.sum_nonneg fun _ _ => En_nonneg _ _

lemma En_le_Nsq {k a b : ℕ} (h : a + b ≤ k) (ν : ℝ) (φ : ℝ × ℝ → ℝ) :
    En ν (pD a b φ) ≤ Nsq k ν φ := by
  unfold Nsq
  exact Finset.single_le_sum (f := fun p : ℕ × ℕ => En ν (pD p.1 p.2 φ))
    (fun _ _ => En_nonneg _ _) (mem_idx.2 h : (a, b) ∈ idx k)

lemma idx_mono {k k' : ℕ} (h : k ≤ k') : idx k ⊆ idx k' := fun _ hp =>
  mem_idx.2 ((mem_idx.1 hp).trans h)

lemma Nsq_mono {k k' : ℕ} (h : k ≤ k') (ν : ℝ) (φ : ℝ × ℝ → ℝ) : Nsq k ν φ ≤ Nsq k' ν φ :=
  Finset.sum_le_sum_of_subset_of_nonneg (idx_mono h) fun _ _ _ => En_nonneg _ _

lemma wt_add (a b : ℝ) (x : ℝ × ℝ) : wt (a + b) x = wt a x * wt b x := by
  rw [wt, wt, wt, add_mul, Real.exp_add]

lemma wt_zero (x : ℝ × ℝ) : wt 0 x = 1 := by simp [wt]

/-- For a test function, `(e^{ν|s|} f)²` is integrable. -/
lemma integrable_wsq {f : ℝ × ℝ → ℝ} (hf : IsTest f) {ν : ℝ} (hν : 0 ≤ ν) :
    Integrable (fun x => (wt ν x * f x) ^ 2) cyl := by
  obtain ⟨R, hR⟩ := hf.bddSupp
  set R' := max R 0
  have hb : ∀ x : ℝ × ℝ, (wt ν x * f x) ^ 2 ≤ Real.exp (ν * R') ^ 2 * f x ^ 2 := by
    intro x
    rw [mul_pow]
    by_cases hx : R < |x.1|
    · have : f x = 0 := by simpa using hR x.1 x.2 hx
      simp [this]
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h1 : wt ν x ≤ Real.exp (ν * R') :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ((not_lt.1 hx).trans (le_max_left _ _)) hν)
      exact pow_le_pow_left₀ (wt_pos ν x).le h1 2
  refine Integrable.mono' (((hf.memLp 2).integrable_sq).const_mul (Real.exp (ν * R') ^ 2)) ?_
    (ae_of_all _ fun x => ?_)
  · exact (((continuous_wt ν).mul hf.smooth.continuous).pow 2).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hb x

lemma En_mono {ν ν' : ℝ} (h0 : 0 ≤ ν) (h : ν ≤ ν') {f : ℝ × ℝ → ℝ} (hf : IsTest f) :
    En ν f ≤ En ν' f := by
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (integrable_wsq hf (h0.trans h)) (ae_of_all _ fun x => ?_)
  simp only [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact pow_le_pow_left₀ (wt_pos ν x).le (wt_mono h x) 2

lemma Nsq_mono_wt {ν ν' : ℝ} (h0 : 0 ≤ ν) (h : ν ≤ ν') (k : ℕ) {φ : ℝ × ℝ → ℝ}
    (hφ : IsTest φ) : Nsq k ν φ ≤ Nsq k ν' φ :=
  Finset.sum_le_sum fun _ _ => En_mono h0 h (hφ.pD _ _)

/-- **`‖φ‖²_{k,δ} = Nsq k δ φ`** for a test function. -/
theorem norm_sq_toH (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) :
    ‖toH k hδ hφ‖ ^ 2 = Nsq k δ φ := by
  rw [norm_sq_H, Nsq, ← Finset.sum_coe_sort (idx k)]
  refine Finset.sum_congr rfl fun p _ => ?_
  set u := toH k hδ hφ
  have hg : HasWeakDeriv p.1.1 p.1.2 ((H.toSub u : Hsub k hδ) : Lp ℝ 2 cyl) (pD p.1.1 p.1.2 φ) :=
    (hφ.smPer.hasWeakDeriv _ _).congr_ae (hφ.memLp 2).coeFn_toLp.symm (ae_eq_refl _)
  have hdv : dv (H.toSub u) p =ᵐ[cyl] pD p.1.1 p.1.2 φ :=
    dv_unique (H.toSub u) p hg ((hφ.pD _ _).memLp 2)
  rw [norm_sq_eq_integral, En]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_wdv (H.toSub u) p, hdv] with x hx h2
  rw [hx, h2]

/-! ## 3. The energy of a product -/

/-- A product with a factor bounded after weighting: `En (ν₁+ν₂) (u v) ≤ A · En ν₂ v`. -/
lemma En_mul_le_left {u v : ℝ × ℝ → ℝ} {ν₁ ν₂ A : ℝ} (hν₂ : 0 ≤ ν₂) (hv : IsTest v)
    (hu : ∀ x, (wt ν₁ x * u x) ^ 2 ≤ A) : En (ν₁ + ν₂) (fun x => u x * v x) ≤ A * En ν₂ v := by
  rw [En, En, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    ((integrable_wsq hv hν₂).const_mul _) (ae_of_all _ fun x => ?_)
  have e : (wt (ν₁ + ν₂) x * (u x * v x)) ^ 2 = (wt ν₁ x * u x) ^ 2 * (wt ν₂ x * v x) ^ 2 := by
    rw [wt_add]; ring
  simp only [e]
  exact mul_le_mul_of_nonneg_right (hu x) (sq_nonneg _)

lemma En_mul_le_right {u v : ℝ × ℝ → ℝ} {ν₁ ν₂ B : ℝ} (hν₁ : 0 ≤ ν₁) (hu : IsTest u)
    (hv : ∀ x, (wt ν₂ x * v x) ^ 2 ≤ B) : En (ν₁ + ν₂) (fun x => u x * v x) ≤ B * En ν₁ u := by
  have := En_mul_le_left (u := v) (v := u) hν₁ hu hv
  rw [add_comm ν₂ ν₁] at this
  simpa only [mul_comm (v _) (u _)] using this

/-- The constant of the Leibniz rule in order `(a,b)`. -/
def Kl (a b : ℕ) : ℝ :=
  ((range (a + 1) ×ˢ range (b + 1)).card : ℝ) *
    ∑ q ∈ range (a + 1) ×ˢ range (b + 1), ((a.choose q.1 : ℝ) * (b.choose q.2 : ℝ)) ^ 2

lemma Kl_nonneg (a b : ℕ) : 0 ≤ Kl a b :=
  mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- **The energy of `∂^{(a,b)}(F G)`** is at most `Kl a b · M` if every term of the Leibniz rule
has energy `≤ M`. -/
theorem En_pD_mul_le {F G : ℝ × ℝ → ℝ} (hF : SmPer F) (hG : IsTest G) {ν : ℝ} (hν : 0 ≤ ν)
    {a b : ℕ} {M : ℝ}
    (hM : ∀ i j, i ≤ a → j ≤ b → En ν (fun x => pD i j F x * pD (a - i) (b - j) G x) ≤ M) :
    En ν (pD a b (fun x => F x * G x)) ≤ Kl a b * M := by
  set s := range (a + 1) ×ˢ range (b + 1)
  set c : ℕ × ℕ → ℝ := fun q => (a.choose q.1 : ℝ) * (b.choose q.2 : ℝ)
  set y : ℕ × ℕ → ℝ × ℝ → ℝ := fun q x => pD q.1 q.2 F x * pD (a - q.1) (b - q.2) G x
  have hyT : ∀ q, IsTest (y q) := fun q =>
    (hG.pD (a - q.1) (b - q.2)).mul_smPer (hF.pDer q.1 q.2)
  have hform : ∀ x, pD a b (fun x => F x * G x) x = ∑ q ∈ s, c q * y q x := by
    intro x
    rw [pD_mul hF.smooth hG.smooth, Finset.sum_product]
  have hpt : ∀ x, (wt ν x * pD a b (fun x => F x * G x) x) ^ 2 ≤
      (s.card : ℝ) * ∑ q ∈ s, c q ^ 2 * (wt ν x * y q x) ^ 2 := by
    intro x
    rw [hform, Finset.mul_sum]
    refine (sq_sum_le_card_mul_sum_sq (s := s) (f := fun q => wt ν x * (c q * y q x))).trans ?_
    refine le_of_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  have hint : ∀ q, Integrable (fun x => c q ^ 2 * (wt ν x * y q x) ^ 2) cyl := fun q =>
    (integrable_wsq (hyT q) hν).const_mul _
  calc En ν (pD a b (fun x => F x * G x))
      ≤ ∫ x, (s.card : ℝ) * ∑ q ∈ s, c q ^ 2 * (wt ν x * y q x) ^ 2 ∂cyl :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
          ((integrable_finsetSum _ fun q _ => hint q).const_mul _) (ae_of_all _ hpt)
    _ = (s.card : ℝ) * ∑ q ∈ s, c q ^ 2 * En ν (y q) := by
        rw [integral_const_mul, integral_finsetSum _ fun q _ => hint q]
        congr 1
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [integral_const_mul]; rfl
    _ ≤ (s.card : ℝ) * ∑ q ∈ s, c q ^ 2 * M := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q hq => ?_) (Nat.cast_nonneg _)
        have hq' := Finset.mem_product.1 hq
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        exact hM q.1 q.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hq'.1))
          (Nat.lt_succ_iff.1 (Finset.mem_range.1 hq'.2))
    _ = Kl a b * M := by
        rw [Kl, ← Finset.sum_mul]; ring

/-- The constant of the Leibniz rule up to order `k`. -/
def KL (k : ℕ) : ℝ := ∑ p ∈ idx k, Kl p.1 p.2

lemma KL_nonneg (k : ℕ) : 0 ≤ KL k := Finset.sum_nonneg fun _ _ => Kl_nonneg _ _

/-- **`‖F G‖²_{k,ν} ≤ KL k · M`** if every term of the Leibniz rule in order `≤ k` has energy
`≤ M`. -/
theorem Nsq_mul_le {F G : ℝ × ℝ → ℝ} (hF : SmPer F) (hG : IsTest G) {ν : ℝ} (hν : 0 ≤ ν)
    {k : ℕ} {M : ℝ} (hM : ∀ a b i j, a + b ≤ k → i ≤ a → j ≤ b →
      En ν (fun x => pD i j F x * pD (a - i) (b - j) G x) ≤ M) :
    Nsq k ν (fun x => F x * G x) ≤ KL k * M := by
  rw [Nsq, KL, Finset.sum_mul]
  exact Finset.sum_le_sum fun p hp =>
    En_pD_mul_le hF hG hν fun i j hi hj => hM p.1 p.2 i j (mem_idx.1 hp) hi hj

/-! ## 4. The weighted Sobolev bound -/

/-- `e^{cs}`. -/
def Ex (c : ℝ) (x : ℝ × ℝ) : ℝ := Real.exp (c * x.1)

lemma contDiff_Ex (c : ℝ) : ContDiff ℝ ∞ (Ex c) := by unfold Ex; fun_prop

lemma smPer_Ex (c : ℝ) : SmPer (Ex c) := ⟨contDiff_Ex c, fun _ _ => rfl⟩

lemma Ds_Ex (c : ℝ) : Ds (Ex c) = fun x => c * Ex c x := by
  funext x
  obtain ⟨s, t⟩ := x
  have h1 : HasDerivAt (fun s' : ℝ => Ex c (s', t)) (c * Ex c (s, t)) s := by
    have := ((hasDerivAt_id s).const_mul c).exp
    simp only [Ex, id, mul_one] at this ⊢
    convert this using 1; ring
  exact (hasDerivAt_s ((contDiff_Ex c).differentiable (by simp)) s t).unique h1

lemma Dt_Ex (c : ℝ) : Dt (Ex c) = 0 := by
  funext x
  obtain ⟨s, t⟩ := x
  have h1 : HasDerivAt (fun t' : ℝ => Ex c (s, t')) 0 t := by
    simp only [Ex]; exact hasDerivAt_const _ _
  exact (hasDerivAt_t ((contDiff_Ex c).differentiable (by simp)) s t).unique h1

lemma Dv_zero (v : ℝ × ℝ) : Dv v (0 : ℝ × ℝ → ℝ) = 0 := by
  funext x; simp [Dv]

lemma iterate_Dv_zero (v : ℝ × ℝ) : ∀ n, (Dv v)^[n] (0 : ℝ × ℝ → ℝ) = 0
  | 0 => rfl
  | n + 1 => by rw [iterate_succ_Dv, iterate_Dv_zero v n, Dv_zero]

lemma pD_zero_fun (a b : ℕ) : pD a b (0 : ℝ × ℝ → ℝ) = 0 := by
  change (Dv (1, 0))^[a] ((Dv (0, 1))^[b] 0) = 0
  rw [iterate_Dv_zero, iterate_Dv_zero]

lemma iterate_Ds_Ex (c : ℝ) : ∀ i, Ds^[i] (Ex c) = fun x => c ^ i * Ex c x
  | 0 => by funext x; simp
  | i + 1 => by
    rw [Function.iterate_succ_apply', iterate_Ds_Ex c i]
    have := Dv_sum ({()} : Finset Unit) (fun _ => c ^ i) (fun _ => Ex c)
      (fun _ => (contDiff_Ex c).differentiable (by simp)) (1, 0)
    simp only [Finset.sum_singleton] at this
    rw [Ds_eq_Dv, this, ← Ds_eq_Dv, Ds_Ex]
    funext x; ring

lemma pD_Ex (c : ℝ) (i j : ℕ) :
    pD i j (Ex c) = fun x => if j = 0 then c ^ i * Ex c x else 0 := by
  cases j with
  | zero => simp only [if_true]; exact iterate_Ds_Ex c i
  | succ j =>
    rw [pD_succ_t, Dt_Ex, pD_zero_fun]
    funext x; simp

lemma wt_neg_pD_Ex_sq_le {ν c : ℝ} (hν : 0 ≤ ν) (hc : |c| ≤ ν) {i j : ℕ} (hi : i ≤ 2)
    (x : ℝ × ℝ) : (wt (-ν) x * pD i j (Ex c) x) ^ 2 ≤ (1 + ν) ^ 4 := by
  rw [pD_Ex]
  split_ifs
  · have h1 : wt (-ν) x * Ex c x ≤ 1 := by
      rw [wt, Ex, ← Real.exp_add, Real.exp_le_one_iff]
      have := neg_abs_le c
      have h2 : c * x.1 ≤ |c| * |x.1| := by
        rw [← abs_mul]; exact le_abs_self _
      nlinarith [abs_nonneg x.1]
    have h0 : 0 ≤ wt (-ν) x * Ex c x := mul_nonneg (wt_pos _ _).le (Real.exp_pos _).le
    have h3 : |c| ^ i ≤ (1 + ν) ^ 2 :=
      (pow_le_pow_left₀ (abs_nonneg c) (by linarith) i).trans
        (pow_le_pow_right₀ (by linarith) hi)
    have e : (wt (-ν) x * (c ^ i * Ex c x)) ^ 2 = (|c| ^ i) ^ 2 * (wt (-ν) x * Ex c x) ^ 2 := by
      rw [pow_abs, sq_abs]; ring
    rw [e]
    calc (|c| ^ i) ^ 2 * (wt (-ν) x * Ex c x) ^ 2 ≤ ((1 + ν) ^ 2) ^ 2 * 1 := by
          gcongr
          · exact pow_le_one₀ h0 h1
      _ = (1 + ν) ^ 4 := by ring
  · rw [mul_zero, sq, mul_zero]; positivity

/-- The constant of the weighted Sobolev bound. -/
def Csup (ν : ℝ) : ℝ := 36 * KL 2 * (1 + ν) ^ 4

lemma Csup_nonneg {ν : ℝ} (hν : 0 ≤ ν) : 0 ≤ Csup ν := by
  have := KL_nonneg 2; unfold Csup; positivity

lemma sq_Ex_mul_le {ψ : ℝ × ℝ → ℝ} (hψ : IsTest ψ) {ν c : ℝ} (hν : 0 ≤ ν) (hc : |c| ≤ ν)
    (x : ℝ × ℝ) : (Ex c x * ψ x) ^ 2 ≤ 9 * (KL 2 * ((1 + ν) ^ 4 * Nsq 2 ν ψ)) := by
  have hT : IsTest (fun x => Ex c x * ψ x) := hψ.mul_smPer (smPer_Ex c)
  have h1 := test_abs_le_norm (hδ := le_refl (0 : ℝ)) hT x
  have h2 : (Ex c x * ψ x) ^ 2 ≤ 9 * ‖toH 2 (le_refl (0 : ℝ)) hT‖ ^ 2 := by
    have := abs_nonneg (Ex c x * ψ x)
    nlinarith [sq_abs (Ex c x * ψ x)]
  rw [norm_sq_toH] at h2
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine Nsq_mul_le (smPer_Ex c) hψ le_rfl fun a b i j hab hi _ => ?_
  have e : (0 : ℝ) = -ν + ν := by ring
  rw [e]
  refine (En_mul_le_left hν (hψ.pD _ _) fun y => wt_neg_pD_Ex_sq_le hν hc (by omega) y).trans ?_
  exact mul_le_mul_of_nonneg_left (En_le_Nsq (by omega) _ _) (by positivity)

/-- **The weighted Sobolev bound**: `(e^{ν|s|} ψ(x))² ≤ C_ν ‖ψ‖²_{2,ν}` for a test function. -/
theorem wt_sq_le {ψ : ℝ × ℝ → ℝ} (hψ : IsTest ψ) {ν : ℝ} (hν : 0 ≤ ν) (x : ℝ × ℝ) :
    (wt ν x * ψ x) ^ 2 ≤ Csup ν * Nsq 2 ν ψ := by
  have hw : wt ν x ≤ Ex ν x + Ex (-ν) x := by
    rcases le_total 0 x.1 with h | h
    · have : wt ν x = Ex ν x := by rw [wt, Ex, abs_of_nonneg h]
      linarith [Real.exp_pos (-ν * x.1), show 0 < Ex (-ν) x from Real.exp_pos _]
    · have : wt ν x = Ex (-ν) x := by rw [wt, Ex, abs_of_nonpos h]; ring_nf
      linarith [show 0 < Ex ν x from Real.exp_pos _]
  have h1 := sq_Ex_mul_le hψ hν (c := ν) (by rw [abs_of_nonneg hν]) x
  have h2 := sq_Ex_mul_le hψ hν (c := -ν) (by rw [abs_neg, abs_of_nonneg hν]) x
  have h3 : |wt ν x * ψ x| ≤ |Ex ν x * ψ x| + |Ex (-ν) x * ψ x| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (wt_pos _ _), abs_of_pos (show 0 < Ex ν x from Real.exp_pos _),
      abs_of_pos (show 0 < Ex (-ν) x from Real.exp_pos _), ← add_mul]
    exact mul_le_mul_of_nonneg_right hw (abs_nonneg _)
  have h4 : (wt ν x * ψ x) ^ 2 ≤ 2 * ((Ex ν x * ψ x) ^ 2 + (Ex (-ν) x * ψ x) ^ 2) := by
    have := abs_nonneg (wt ν x * ψ x)
    nlinarith [sq_abs (wt ν x * ψ x), sq_abs (Ex ν x * ψ x), sq_abs (Ex (-ν) x * ψ x),
      sq_nonneg (|Ex ν x * ψ x| - |Ex (-ν) x * ψ x|), abs_nonneg (Ex ν x * ψ x),
      abs_nonneg (Ex (-ν) x * ψ x)]
  unfold Csup
  nlinarith

/-! ## 5. Derivatives of derivatives -/

lemma iterate_Dt_iterate_Ds {ψ : ℝ × ℝ → ℝ} (h : ContDiff ℝ ∞ ψ) (d : ℕ) :
    ∀ a, Dt^[d] (Ds^[a] ψ) = Ds^[a] (Dt^[d] ψ)
  | 0 => rfl
  | a + 1 => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      iterate_Dt_iterate_Ds (contDiff_Ds h) d a, Ds_iterate_Dt h d]

/-- `∂^{(c,d)} ∂^{(a,b)} φ = ∂^{(c+a, d+b)} φ`. -/
lemma pD_pD {φ : ℝ × ℝ → ℝ} (h : ContDiff ℝ ∞ φ) (a b c d : ℕ) :
    pD c d (pD a b φ) = pD (c + a) (d + b) φ := by
  simp only [pD]
  rw [iterate_Dt_iterate_Ds (contDiff_iterate_Dt h b), Function.iterate_add_apply,
    Function.iterate_add_apply]

lemma Nsq_pD_le {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) {j k a b : ℕ} (h : a + b + j ≤ k) (ν : ℝ) :
    Nsq j ν (pD a b φ) ≤ (idx j).card * Nsq k ν φ := by
  rw [Nsq, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun p hp => ?_
  rw [pD_pD hφ.smooth]
  exact En_le_Nsq (by have := mem_idx.1 hp; omega) _ _

/-- **The weighted sup bound for derivatives**: `(e^{ν|s|} ∂^{(a,b)} φ)² ≤ C ‖φ‖²_{k,ν}` for
`a + b ≤ k - 2`. -/
theorem wt_pD_sq_le {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) {ν : ℝ} (hν : 0 ≤ ν) {k a b : ℕ}
    (h : a + b + 2 ≤ k) (x : ℝ × ℝ) :
    (wt ν x * pD a b φ x) ^ 2 ≤ Csup ν * (idx 2).card * Nsq k ν φ := by
  rw [mul_assoc]
  exact (wt_sq_le (hφ.pD a b) hν x).trans
    (mul_le_mul_of_nonneg_left (Nsq_pD_le hφ h ν) (Csup_nonneg hν))

/-! ## 6. Products -/

/-- The constant of the product estimate. -/
def Cprod (k : ℕ) (δ σ : ℝ) : ℝ := KL k * ((Csup δ + Csup σ) * (idx 2).card)

/-- **The product estimate for test functions** (the proof of Theorem 5.7, p. 164): for `m ≥ 3`,
`k ≤ m` and `δ, σ ≥ 0`, `‖φ ψ‖²_{k,δ+σ} ≤ C ‖φ‖²_{m,δ} ‖ψ‖²_{k,σ}`. -/
theorem Nsq_mul_le_prod {m k : ℕ} (hm : 3 ≤ m) (hkm : k ≤ m) {δ σ : ℝ} (hδ : 0 ≤ δ)
    (hσ : 0 ≤ σ) {φ ψ : ℝ × ℝ → ℝ} (hφ : IsTest φ) (hψ : IsTest ψ) :
    Nsq k (δ + σ) (fun x => φ x * ψ x) ≤ Cprod k δ σ * Nsq m δ φ * Nsq k σ ψ := by
  have hNφ := Nsq_nonneg m δ φ
  have hNψ := Nsq_nonneg k σ ψ
  have hc := (idx 2).card.cast_nonneg (α := ℝ)
  rw [Cprod, mul_assoc, mul_assoc]
  refine Nsq_mul_le hφ.smPer hψ (add_nonneg hδ hσ) fun a b i j hab hi hj => ?_
  by_cases hij : i + j + 2 ≤ m
  · refine (En_mul_le_left hσ (hψ.pD _ _) fun y => wt_pD_sq_le hφ hδ hij y).trans ?_
    have := En_le_Nsq (show a - i + (b - j) ≤ k by omega) σ ψ
    have := Csup_nonneg hδ
    have := Csup_nonneg hσ
    calc Csup δ * (idx 2).card * Nsq m δ φ * En σ (pD (a - i) (b - j) ψ)
        ≤ Csup δ * (idx 2).card * Nsq m δ φ * Nsq k σ ψ := by gcongr
      _ ≤ (Csup δ + Csup σ) * (idx 2).card * (Nsq m δ φ * Nsq k σ ψ) := by
          nlinarith [mul_nonneg (mul_nonneg (Csup_nonneg hσ) hc) (mul_nonneg hNφ hNψ)]
  · refine (En_mul_le_right hδ (hφ.pD _ _) fun y =>
      wt_pD_sq_le hψ hσ (show a - i + (b - j) + 2 ≤ k by omega) y).trans ?_
    have := En_le_Nsq (show i + j ≤ m by omega) δ φ
    have := Csup_nonneg hδ
    have := Csup_nonneg hσ
    calc Csup σ * (idx 2).card * Nsq k σ ψ * En δ (pD i j φ)
        ≤ Csup σ * (idx 2).card * Nsq k σ ψ * Nsq m δ φ := by gcongr
      _ ≤ (Csup δ + Csup σ) * (idx 2).card * (Nsq m δ φ * Nsq k σ ψ) := by
          nlinarith [mul_nonneg (mul_nonneg (Csup_nonneg hδ) hc) (mul_nonneg hNφ hNψ)]

end GWMemoir.SobAlg
