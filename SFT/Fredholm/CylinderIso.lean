import SFT.Fredholm.WeakUniqueness

/-!
# `∂_s + J ∂_t + S(t) : H^{m+1}(ℝ × S¹, V) → H^m(ℝ × S¹, V)` is an isomorphism when `0 ∉ σ(A)`

Fish–Hofer, *Polyfold and SFT Notes II*, Theorem G.4 (stated there without proof), the unweighted case;
`A = -J ∂_t - S(t)`.

* `weak_dOp`: `D v = f` in the weak form.
* `dOp_injective`: `D` is injective on `H^{m+1,δ}`, for every `m` and `δ ≥ 0`.
* `level0_estimate`: `‖v‖_{H¹} ≤ C ‖D v‖_{L²}`; `level0_surjective'`: `D : H¹ → L²` is onto (closed range, and the
  orthogonal complement of the range vanishes by `weak_unique`).
* **`dOp_surjective`**: `D : H^{m+1} → H^m` is onto for every `m` (regularity: `∂_s v` is the solution for `∂_s f`, and
  `∂_t v` is given by the equation).
* **`dIso`**: the isomorphism `H^{m+1}(ℝ × S¹, V) ≃ H^m(ℝ × S¹, V)`, with bounded inverse.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology RealInnerProductSpace
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Fredholm

/-! ### The pairing with test functions -/

/-- `∫ f φ`. -/
def pr (f : Lp ℝ 2 cyl) (φ : ℝ × ℝ → ℝ) : ℝ := ∫ x, f x * φ x ∂cyl

theorem pr_add (f g : Lp ℝ 2 cyl) {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) :
    pr (f + g) φ = pr f φ + pr g φ := by
  rw [pr, pr, pr, ← integral_add (hφ.integrable_mul (Lp.memLp f)) (hφ.integrable_mul (Lp.memLp g))]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add f g] with x hx
  rw [hx, Pi.add_apply, add_mul]

theorem pr_smul (c : ℝ) (f : Lp ℝ 2 cyl) (φ : ℝ × ℝ → ℝ) : pr (c • f) φ = c * pr f φ := by
  rw [pr, pr, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c f] with x hx
  rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem pr_sub (f g : Lp ℝ 2 cyl) {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) :
    pr (f - g) φ = pr f φ - pr g φ := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ g, pr_add _ _ hφ, pr_smul]; ring

theorem pr_sum {ι : Type*} (s : Finset ι) (f : ι → Lp ℝ 2 cyl) {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) :
    pr (∑ i ∈ s, f i) φ = ∑ i ∈ s, pr (f i) φ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, ← zero_smul ℝ (0 : Lp ℝ 2 cyl), pr_smul, zero_mul]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, pr_add _ _ hφ, ih]

theorem pr_add_right (f : Lp ℝ 2 cyl) {φ ψ : ℝ × ℝ → ℝ} (hφ : IsTest φ) (hψ : IsTest ψ) :
    pr f (fun x => φ x + ψ x) = pr f φ + pr f ψ := by
  rw [pr, pr, pr, ← integral_add (hφ.integrable_mul (Lp.memLp f)) (hψ.integrable_mul (Lp.memLp f))]
  exact integral_congr_ae (ae_of_all _ fun x => mul_add _ _ _)

theorem pr_smul_right (c : ℝ) (f : Lp ℝ 2 cyl) (φ : ℝ × ℝ → ℝ) : pr f (fun x => c * φ x) = c * pr f φ := by
  rw [pr, pr, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => mul_left_comm _ _ _)

theorem pr_sum_right {ι : Type*} (s : Finset ι) (f : Lp ℝ 2 cyl) {φ : ι → ℝ × ℝ → ℝ}
    (hφ : ∀ i, IsTest (φ i)) : pr f (fun x => ∑ i ∈ s, φ i x) = ∑ i ∈ s, pr f (φ i) := by
  simp only [pr, Finset.mul_sum]
  exact integral_finsetSum _ fun i _ => (hφ i).integrable_mul (Lp.memLp f)

variable {m : ℕ} {δ : ℝ} {hδ : 0 ≤ δ}

theorem pr_dsH (u : H (m + 1) hδ) {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) :
    pr (valCLM m hδ (dsH m hδ u)) φ = -pr (valCLM (m + 1) hδ u) (Ds φ) := by
  have h := hasWeakDeriv_dsH u φ hφ
  simp only [pD, Function.iterate_one, Function.iterate_zero, id] at h
  rw [pr, pr, h]; ring

theorem pr_dtH (u : H (m + 1) hδ) {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) :
    pr (valCLM m hδ (dtH m hδ u)) φ = -pr (valCLM (m + 1) hδ u) (Dt φ) := by
  have h := hasWeakDeriv_dtH u φ hφ
  simp only [pD, Function.iterate_one, Function.iterate_zero, id] at h
  rw [pr, pr, h]; ring

theorem pr_mulF {A : ℝ × ℝ → ℝ} (hA : IsCoef A) (u : H m hδ) (φ : ℝ × ℝ → ℝ) :
    pr (valCLM m hδ (mulF m hδ A hA u)) φ = pr (valCLM m hδ u) fun x => A x * φ x := by
  refine integral_congr_ae ?_
  filter_upwards [val_mulF hA u] with x hx
  rw [hx]; ring

/-! ### The weak form of `D v = f` -/

universe v

variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {n : ℕ} {b : OrthonormalBasis (Fin n) ℝ V} {J : ComplexStr V} {S : C(S¹, V →L[ℝ] V)}

/-- **The weak form of `D v`**: `∫ ⟨D v, r⟩ = ∫ ⟨v, -∂_s r + J ∂_t r + S r⟩`. -/
theorem weak_dOp (hS : IsSymm S) (hs : IsLoopSmooth S) (v : Fin n → H (m + 1) hδ)
    {r : Fin n → ℝ × ℝ → ℝ} (hr : ∀ k, IsTest (r k)) :
    ∑ k, pr (valCLM m hδ (dOp m hδ (matJ b J) (matS b S) (isCoef_matS hs) v k)) (r k) =
      ∑ k, pr (valCLM (m + 1) hδ (v k))
        (fun x => (-1) * Ds (r k) x + tFun (matJ b J) (matS b S) r k x) := by
  have hZ := isCoef_matS (b := b) hs
  have e1 : ∀ k, pr (valCLM m hδ (dOp m hδ (matJ b J) (matS b S) hZ v k)) (r k) =
      -pr (valCLM (m + 1) hδ (v k)) (Ds (r k)) +
        ∑ l, (matJ b J k l * -pr (valCLM (m + 1) hδ (v l)) (Dt (r k)) +
          pr (valCLM (m + 1) hδ (v l)) fun x => matS b S k l x * r k x) := fun k => by
    rw [dOp_apply, tOp_apply, map_add, map_sum, pr_add _ _ (hr k), pr_sum _ _ (hr k), pr_dsH _ (hr k)]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_add, map_smul, pr_add _ _ (hr k), pr_smul, pr_dtH _ (hr k), pr_mulF, val_lowH]
  have e2 : ∀ k, pr (valCLM (m + 1) hδ (v k))
      (fun x => (-1) * Ds (r k) x + tFun (matJ b J) (matS b S) r k x) =
      -pr (valCLM (m + 1) hδ (v k)) (Ds (r k)) +
        ∑ l, (matJ b J k l * pr (valCLM (m + 1) hδ (v k)) (Dt (r l)) +
          pr (valCLM (m + 1) hδ (v k)) fun x => matS b S k l x * r l x) := fun k => by
    rw [pr_add_right _ ((hr k).ds.const_mul (-1)) (isTest_tFun hZ hr k), pr_smul_right, neg_one_mul]
    congr 1
    change pr _ (fun x => ∑ l, (matJ b J k l * Dt (r l) x + matS b S k l x * r l x)) = _
    rw [pr_sum_right (φ := fun l x => matJ b J k l * Dt (r l) x + matS b S k l x * r l x) _ _
      fun l => ((hr l).dt.const_mul _).add ((hr l).mul_smPer (hZ k l).smPer)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [pr_add_right _ ((hr l).dt.const_mul _) ((hr l).mul_smPer (hZ k l).smPer), pr_smul_right]
  simp only [e1, e2, Finset.sum_add_distrib]
  congr 1
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    rw [matJ_skew]; ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    congr 1; funext x; rw [matS_symm hS]

/-- Weak uniqueness, in terms of the pairing. -/
theorem weak_unique' (hS : IsSymm S) (hs : IsLoopSmooth S) (z : Fin n → Lp ℝ 2 cyl)
    (h : ∀ r : Fin n → ℝ × ℝ → ℝ, (∀ k, IsTest (r k)) →
      ∑ k, pr (z k) (fun x => (-1) * Ds (r k) x + tFun (matJ b J) (matS b S) r k x) = 0) :
    ∀ k, z k = 0 := weak_unique (b := b) (J := J) hS hs (by norm_num : (-1 : ℝ) ≠ 0) z h

/-- **`D` is injective.** -/
theorem dOp_injective (hS : IsSymm S) (hs : IsLoopSmooth S) :
    Injective (dOp m hδ (matJ b J) (matS b S) (isCoef_matS hs)) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h := weak_unique' (b := b) (J := J) hS hs (fun k => valCLM (m + 1) hδ (v k)) fun r hr => by
    rw [← weak_dOp hS hs v hr, hv]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Pi.zero_apply, map_zero, ← zero_smul ℝ (0 : Lp ℝ 2 cyl), pr_smul, zero_mul]
  funext k
  exact valCLM_injective ((h k).trans (map_zero _).symm)

/-! ### `∂_t v` from the equation -/

variable (m hδ) in
/-- `g ↦ -J g`. -/
def recG (J' : Fin n → Fin n → ℝ) : (Fin n → H m hδ) →L[ℝ] (Fin n → H m hδ) :=
  ContinuousLinearMap.pi fun l => -∑ k, J' l k • ContinuousLinearMap.proj k

variable (m hδ) in
/-- `u ↦ J Z u`. -/
def recU (J' : Fin n → Fin n → ℝ) (Z : Fin n → Fin n → ℝ × ℝ → ℝ) (hZ : IsCoefMat Z) :
    (Fin n → H m hδ) →L[ℝ] (Fin n → H m hδ) :=
  ContinuousLinearMap.pi fun l =>
    ∑ k, J' l k • ∑ j, (mulF m hδ (Z k j) (hZ k j)).comp (ContinuousLinearMap.proj j)

/-- `∂_t v = -J (D v - ∂_s v) + J S v`. -/
theorem dtH_eq (hs : IsLoopSmooth S) (v : Fin n → H (m + 1) hδ) (l : Fin n) :
    dtH m hδ (v l) =
      recG m hδ (matJ b J) (dOp m hδ (matJ b J) (matS b S) (isCoef_matS hs) v - fun k => dsH m hδ (v k)) l +
      recU m hδ (matJ b J) (matS b S) (isCoef_matS hs) (fun k => lowH m hδ (v k)) l := by
  have h1 : ∀ k, (dOp m hδ (matJ b J) (matS b S) (isCoef_matS hs) v - fun k => dsH m hδ (v k)) k =
      ∑ j, matJ b J k j • dtH m hδ (v j) +
        ∑ j, mulF m hδ (matS b S k j) (isCoef_matS hs k j) (lowH m hδ (v j)) := fun k => by
    rw [Pi.sub_apply, dOp_apply, add_sub_cancel_left, tOp_apply, Finset.sum_add_distrib]
  have h2 : ∑ k, matJ b J l k • ∑ j, matJ b J k j • dtH m hδ (v j) = -dtH m hδ (v l) := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, matJ_sq]
    simp
  have h3 : recG m hδ (matJ b J) (dOp m hδ (matJ b J) (matS b S) (isCoef_matS hs) v -
      fun k => dsH m hδ (v k)) l = -∑ k, matJ b J l k •
        (dOp m hδ (matJ b J) (matS b S) (isCoef_matS hs) v - fun k => dsH m hδ (v k)) k := by
    simp [recG]
  have h4 : recU m hδ (matJ b J) (matS b S) (isCoef_matS hs) (fun k => lowH m hδ (v k)) l =
      ∑ k, matJ b J l k • ∑ j, mulF m hδ (matS b S k j) (isCoef_matS hs k j) (lowH m hδ (v j)) := by
    simp [recU]
  rw [h3, h4]
  simp only [h1, smul_add, Finset.sum_add_distrib]
  rw [h2]; abel

/-! ### Level `0` -/

/-- `‖u‖²_{m+1} ≤ ‖u‖²_{L²} + ‖∂_s u‖²_m + ‖∂_t u‖²_m`. -/
theorem norm_sq_succ_le (u : H (m + 1) zle) :
    ‖u‖ ^ 2 ≤ ‖valCLM (m + 1) zle u‖ ^ 2 + ‖dsH m zle u‖ ^ 2 + ‖dtH m zle u‖ ^ 2 := by
  have h := norm_sq_le_shift u
  rw [Finset.sum_add_distrib] at h
  rw [norm_sq_H (dsH m zle u), norm_sq_H (dtH m zle u), add_assoc]
  have h1 : ‖wdv (H.toSub u) (CylinderSobolev.idx0 (m + 1))‖ = ‖valCLM (m + 1) zle u‖ := norm_wdv_idx0 u
  rw [h1] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  congr 1
  · exact Finset.sum_congr rfl fun p _ => by rw [← wdv_dsH]; rfl
  · exact Finset.sum_congr rfl fun p _ => by rw [← wdv_dtH]; rfl

theorem norm_val0 (u : H 0 zle) : ‖valCLM 0 zle u‖ = ‖u‖ := (norm_H00 u).symm

theorem norm_val_lowH (u : H 1 zle) : ‖lowH 0 zle u‖ = ‖valCLM 1 zle u‖ := by
  rw [← norm_val0, val_lowH]

/-- **`‖v‖_{H¹} ≤ C ‖D v‖_{L²}`.** -/
theorem level0_estimate (hS : IsSymm S) (hs : IsLoopSmooth S) (h0 : (0 : ℝ) ∉ specSet (asymOp J S)) :
    ∃ C, 0 ≤ C ∧ ∀ v : Fin n → H (0 + 1) zle,
      ‖v‖ ≤ C * ‖dOp 0 zle (matJ b J) (matS b S) (isCoef_matS hs) v‖ := by
  obtain ⟨c, hc, hgap⟩ := exists_pos_gap (J := J) hS h0
  set D := dOp 0 zle (matJ b J) (matS b S) (isCoef_matS hs) with hD
  obtain ⟨q, hq, hq2⟩ : ∃ q : ℝ, 0 ≤ q ∧ q ^ 2 = n :=
    ⟨Real.sqrt n, Real.sqrt_nonneg _, Real.sq_sqrt (Nat.cast_nonneg n)⟩
  obtain ⟨G, hG, hG'⟩ : ∃ G : ℝ, 0 ≤ G ∧ ‖recG (n := n) 0 zle (matJ b J)‖ = G :=
    ⟨_, norm_nonneg _, rfl⟩
  obtain ⟨U, hU, hU'⟩ : ∃ U : ℝ, 0 ≤ U ∧ ‖recU 0 zle (matJ b J) (matS b S) (isCoef_matS hs)‖ = U :=
    ⟨_, norm_nonneg _, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = G * (1 + q) + U * (q / c) := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  refine ⟨q / c + q + Q, by positivity, fun v => ?_⟩
  obtain ⟨N, hN, hN'⟩ : ∃ N : ℝ, 0 ≤ N ∧ ‖D v‖ = N := ⟨_, norm_nonneg _, rfl⟩
  rw [hN']
  have h1 : ∑ k, ‖valCLM 0 zle (D v k)‖ ^ 2 ≤ q ^ 2 * N ^ 2 := by
    rw [hq2]
    refine (Finset.sum_le_card_nsmul _ _ (N ^ 2) fun k _ => ?_).trans (by simp)
    rw [norm_val0]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ _).trans_eq hN') 2
  have h2 := norm_sq_dOp (b := b) (J := J) (m := 0) (hδ := zle) hS hs v
  have h3 := gap_tOp (b := b) (J := J) (m := 0) (hδ := zle) hS hs hc.le hgap v
  have p1 : 0 ≤ ∑ k, ‖valCLM 0 zle (dsH 0 zle (v k))‖ ^ 2 := by positivity
  have p2 : 0 ≤ ∑ k, ‖valCLM 0 zle (tOp 0 zle (matJ b J) (matS b S) (isCoef_matS hs) v k)‖ ^ 2 := by
    positivity
  -- the three parts
  have a1 : ∀ k, ‖valCLM 1 zle (v k)‖ ≤ q / c * N := fun k => by
    have h4 : ‖valCLM 1 zle (v k)‖ ^ 2 ≤ ∑ k, ‖valCLM 1 zle (v k)‖ ^ 2 :=
      Finset.single_le_sum (f := fun k => ‖valCLM 1 zle (v k)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
    have h5 : c ^ 2 * ‖valCLM 1 zle (v k)‖ ^ 2 ≤ q ^ 2 * N ^ 2 :=
      (mul_le_mul_of_nonneg_left h4 (sq_nonneg c)).trans (h3.trans (by linarith))
    rw [← mul_pow, ← mul_pow] at h5
    have h6 := le_of_sq_le_sq h5 (by positivity)
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
  have a2 : ∀ k, ‖dsH 0 zle (v k)‖ ≤ q * N := fun k => by
    have h4 : ‖valCLM 0 zle (dsH 0 zle (v k))‖ ^ 2 ≤ ∑ k, ‖valCLM 0 zle (dsH 0 zle (v k))‖ ^ 2 :=
      Finset.single_le_sum (f := fun k => ‖valCLM 0 zle (dsH 0 zle (v k))‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ k)
    rw [← norm_val0]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow]; linarith
  have b1 : ‖fun k => lowH 0 zle (v k)‖ ≤ q / c * N :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => (norm_val_lowH (v k)).trans_le (a1 k)
  have b2 : ‖fun k => dsH 0 zle (v k)‖ ≤ q * N := (pi_norm_le_iff_of_nonneg (by positivity)).2 a2
  have a3 : ∀ k, ‖dtH 0 zle (v k)‖ ≤ Q * N := fun k => by
    rw [dtH_eq (b := b) (J := J) hs]
    refine (norm_add_le _ _).trans ?_
    have c1 := (norm_le_pi_norm (recG 0 zle (matJ b J) (D v - fun k => dsH 0 zle (v k))) k).trans
      ((recG (n := n) 0 zle (matJ b J)).le_opNorm _)
    have c2 := (norm_le_pi_norm (recU 0 zle (matJ b J) (matS b S) (isCoef_matS hs)
      (fun k => lowH 0 zle (v k))) k).trans
      ((recU 0 zle (matJ b J) (matS b S) (isCoef_matS hs)).le_opNorm _)
    rw [hG'] at c1
    rw [hU'] at c2
    have c3 : ‖D v - fun k => dsH 0 zle (v k)‖ ≤ (1 + q) * N :=
      (norm_sub_le _ _).trans (by linarith)
    calc _ ≤ G * ((1 + q) * N) + U * (q / c * N) := add_le_add
          (c1.trans (mul_le_mul_of_nonneg_left c3 hG)) (c2.trans (mul_le_mul_of_nonneg_left b1 hU))
      _ = Q * N := by rw [hQ]; ring
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
  refine le_of_sq_le_sq ((norm_sq_succ_le (v k)).trans ?_) (by positivity)
  have d1 := pow_le_pow_left₀ (norm_nonneg _) (a1 k) 2
  have d2 := pow_le_pow_left₀ (norm_nonneg _) (a2 k) 2
  have d3 := pow_le_pow_left₀ (norm_nonneg _) (a3 k) 2
  have x1 : 0 ≤ q / c * N := by positivity
  have x2 : 0 ≤ q * N := by positivity
  have x3 : 0 ≤ Q * N := by positivity
  refine (add_le_add (add_le_add d1 d2) d3).trans ?_
  nlinarith [mul_nonneg x1 x2, mul_nonneg x1 x3, mul_nonneg x2 x3]

/-- `D : H¹ → L²` is onto. -/
theorem level0_surjective' (hS : IsSymm S) (hs : IsLoopSmooth S) (h0 : (0 : ℝ) ∉ specSet (asymOp J S)) :
    Surjective (dOp 0 zle (matJ b J) (matS b S) (isCoef_matS hs)) := by
  obtain ⟨C, hC0, hC⟩ := level0_estimate (b := b) (J := J) hS hs h0
  set D := dOp 0 zle (matJ b J) (matS b S) (isCoef_matS hs)
  -- the operator into the Hilbert space `L²(ℝ × S¹)ⁿ`
  let X := PiLp 2 fun _ : Fin n => Lp ℝ 2 cyl
  let T : (Fin n → H (0 + 1) zle) →L[ℝ] X :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => Lp ℝ 2 cyl).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun k => (valCLM 0 zle).comp ((ContinuousLinearMap.proj k).comp D))
  have hT : ∀ v k, T v k = valCLM 0 zle (D v k) := fun v k => rfl
  have hTn : ∀ v, ‖v‖ ≤ C * ‖T v‖ := fun v => by
    refine (hC v).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => ?_
    rw [← norm_val0, ← hT]
    exact PiLp.norm_apply_le (T v) k
  have hcl : IsClosed (LinearMap.range (T : (Fin n → H (0 + 1) zle) →ₗ[ℝ] X) : Set X) := by
    have h1 : AntilipschitzWith ⟨C, hC0⟩ T := AddMonoidHomClass.antilipschitz_of_bound T hTn
    exact h1.isClosed_range T.uniformContinuous
  have : CompleteSpace (LinearMap.range (T : (Fin n → H (0 + 1) zle) →ₗ[ℝ] X)) := hcl.completeSpace_coe
  have hbot : (LinearMap.range (T : (Fin n → H (0 + 1) zle) →ₗ[ℝ] X))ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun w hw => ?_
    have h2 := weak_unique (b := b) (J := J) hS hs (one_ne_zero : (1 : ℝ) ≠ 0) (fun k => w k) fun r hr => by
      have h3 := (Submodule.mem_orthogonal _ _).1 hw (T (toHn (0 + 1) zle hr)) ⟨_, rfl⟩
      rw [PiLp.inner_apply] at h3
      rw [← h3]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hT, real_inner_comm, inner_L2_eq]
      have e : D (toHn (0 + 1) zle hr) k = toH 0 zle ((hr k).ds.add
          (isTest_tFun (J := matJ b J) (isCoef_matS (b := b) hs) hr k)) := by
        rw [dOp_toHn]; rfl
      rw [e]
      refine integral_congr_ae ?_
      filter_upwards [Neck.val_toH (m := 0) (hδ := zle) ((hr k).ds.add
          (isTest_tFun (J := matJ b J) (isCoef_matS (b := b) hs) hr k))] with x hx
      rw [hx, one_mul]; rfl
    exact PiLp.ext fun k => h2 k
  have htop := (Submodule.orthogonal_eq_bot_iff).1 hbot
  intro f
  have hf : (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => Lp ℝ 2 cyl).symm
      (fun k => valCLM 0 zle (f k)) ∈ LinearMap.range (T : (Fin n → H (0 + 1) zle) →ₗ[ℝ] X) := by
    rw [htop]; trivial
  obtain ⟨v, hv⟩ := hf
  refine ⟨v, funext fun k => valCLM_injective ?_⟩
  rw [← hT]
  exact congrFun (congrArg (fun x : X => (x : Fin n → Lp ℝ 2 cyl)) hv) k

/-! ### Regularity -/

/-- `∂_s` commutes with `D`, weakly: `∫ ⟨∂_s v, D^* r⟩ = ∫ ⟨∂_s D v, r⟩`. -/
theorem weak_ds (hS : IsSymm S) (hs : IsLoopSmooth S) {f : Fin n → H (m + 1) hδ}
    {v : Fin n → H (m + 1) hδ}
    (hv : dOp m hδ (matJ b J) (matS b S) (isCoef_matS hs) v = fun k => lowH m hδ (f k))
    {r : Fin n → ℝ × ℝ → ℝ} (hr : ∀ k, IsTest (r k)) :
    ∑ k, pr (valCLM m hδ (dsH m hδ (v k)))
        (fun x => (-1) * Ds (r k) x + tFun (matJ b J) (matS b S) r k x) =
      ∑ k, pr (valCLM m hδ (dsH m hδ (f k))) (r k) := by
  have hZ := isCoef_matS (b := b) hs
  have ht : ∀ k, IsTest fun x => (-1) * Ds (r k) x + tFun (matJ b J) (matS b S) r k x := fun k =>
    ((hr k).ds.const_mul (-1)).add (isTest_tFun hZ hr k)
  have hd : ∀ {φ : ℝ × ℝ → ℝ}, IsTest φ → Differentiable ℝ φ := fun h => h.smooth.differentiable (by simp)
  -- `∂_s D^* r = D^* ∂_s r`
  have hc : ∀ k, Ds (fun x => (-1) * Ds (r k) x + tFun (matJ b J) (matS b S) r k x) =
      fun x => (-1) * Ds (Ds (r k)) x + tFun (matJ b J) (matS b S) (fun k => Ds (r k)) k x := fun k => by
    funext x
    refine (hasDerivAt_s (hd (ht k)) x.1 x.2).unique ?_
    refine (((hasDerivAt_s (hd (hr k).ds) x.1 x.2).const_mul (-1))).add ?_
    refine HasDerivAt.fun_sum fun l _ => ?_
    have h1 := (hasDerivAt_s (hd (hr l).dt) x.1 x.2).const_mul (matJ b J k l)
    have h2 := (hasDerivAt_s (hd (hr l)) x.1 x.2).const_mul (matS b S k l x)
    have h3 := h1.add h2
    rw [Ds_Dt (hr l).smooth] at h3
    exact h3
  have h1 := weak_dOp (b := b) (J := J) hS hs v fun k => (hr k).ds
  rw [hv] at h1
  simp only [pr_dsH _ (ht _), pr_dsH _ (hr _), hc, Finset.sum_neg_distrib]
  rw [← h1]
  rfl

/-- **`D : H^{m+1} → H^m` is onto**, for every `m`. -/
theorem dOp_surjective (hS : IsSymm S) (hs : IsLoopSmooth S) (h0 : (0 : ℝ) ∉ specSet (asymOp J S)) :
    ∀ m : ℕ, Surjective (dOp m zle (matJ b J) (matS b S) (isCoef_matS hs))
  | 0 => level0_surjective' hS hs h0
  | m + 1 => fun f => by
    obtain ⟨v, hv⟩ := dOp_surjective hS hs h0 m fun k => lowH m zle (f k)
    obtain ⟨w, hw⟩ := dOp_surjective hS hs h0 m fun k => dsH m zle (f k)
    -- `∂_s v = w`
    have h1 : ∀ k, lowH m zle (w k) = dsH m zle (v k) := fun k => by
      have h2 := weak_unique' (b := b) (J := J) hS hs
        (fun k => valCLM (m + 1) zle (w k) - valCLM m zle (dsH m zle (v k))) (fun r hr => by
          have ht : ∀ k, IsTest fun x => (-1) * Ds (r k) x + tFun (matJ b J) (matS b S) r k x := fun k =>
            ((hr k).ds.const_mul (-1)).add (isTest_tFun (isCoef_matS hs) hr k)
          simp only [pr_sub _ _ (ht _), Finset.sum_sub_distrib]
          rw [weak_ds hS hs hv hr, ← weak_dOp hS hs w hr, hw, sub_self]) k
      exact valCLM_injective (sub_eq_zero.1 h2)
    -- `∂_t v` from the equation
    have h3 : ∀ l, ∃ b' : H (m + 1) zle, lowH m zle b' = dtH m zle (v l) := fun l => by
      refine ⟨recG (m + 1) zle (matJ b J) (f - w) l +
        recU (m + 1) zle (matJ b J) (matS b S) (isCoef_matS hs) v l, ?_⟩
      rw [dtH_eq (b := b) (J := J) hs, hv, map_add]
      simp only [recG, recU, ContinuousLinearMap.pi_apply, neg_apply, sum_apply, smul_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply, map_neg, map_sum, map_smul, lowH_mulF,
        map_sub, h1]
    choose b' hb' using h3
    choose u hu using fun k => H.exists_lift (h1 k) (hb' k)
    refine ⟨u, funext fun k => lowH_injective ?_⟩
    rw [lowH_dOp]
    simp only [hu]
    exact congrFun hv k

variable (b m) in
/-- **`∂_s + J ∂_t + S(t) : H^{m+1}(ℝ × S¹, V) ≃ H^m(ℝ × S¹, V)`** if `0 ∉ σ(A)`. -/
def dIso (hS : IsSymm S) (hs : IsLoopSmooth S) (h0 : (0 : ℝ) ∉ specSet (asymOp J S)) :
    (Fin n → H (m + 1) zle) ≃L[ℝ] (Fin n → H m zle) :=
  ContinuousLinearEquiv.ofBijective (dOp m zle (matJ b J) (matS b S) (isCoef_matS hs))
    (LinearMap.ker_eq_bot.2 (dOp_injective hS hs))
    (LinearMap.range_eq_top.2 (dOp_surjective hS hs h0 m))

theorem dIso_apply (hS : IsSymm S) (hs : IsLoopSmooth S) (h0 : (0 : ℝ) ∉ specSet (asymOp J S))
    (v : Fin n → H (m + 1) zle) :
    dIso m b hS hs h0 v = dOp m zle (matJ b J) (matS b S) (isCoef_matS hs) v := rfl

end SFT.Fredholm
