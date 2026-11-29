import GWMemoir.NcFrozenRegShift
import GWMemoir.NcFrozenRegMul
import GWMemoir.EllipticEstimate

/-!
# Local elliptic regularity for a first-order system with `H^{k+1}` coefficients

On the cylinder `ℝ × S¹` consider `P u = C ∂_s u + J₀ C ∂_t u`, with `C = 1 + G` a matrix of
functions in `H^{k+1,0}` with pointwise inverse `C' = 1 + G'` and `J₀² = -1` constant.
If `w ∈ H^{k+1,0}` and `P w = F ∈ H^{k+1,0}`, then `w ∈ H^{k+2,0}` (`ncFR_core`).

* `ncFR_cm`: the multiplier `v ↦ (1 + A) v` on tuples in `H^{j,0}` (`2 ≤ j ≤ k + 1`).
* `ncFR_P`: the operator `P : (H^{k+1,0})ⁿ → (H^{k,0})ⁿ`.
* `ncFR_est`: `‖u‖_{H^{k+1}} ≤ K (‖P u‖_{H^k} + ‖u‖_{H^k})`, by conjugating with `C` to the
  constant coefficient operator `∂_s + J₀ ∂_t` (`cyl_estimate`); the lower order products
  are bounded in `H^k` by the product `ncFR_HasMul k`.
* `ncFR_dq_P`: the difference quotient in `s` commutes with `P` up to a term bounded
  uniformly in `h`; with `ncFR_ds_mem` this gives `∂_s w ∈ H^{k+1,0}`.
* `∂_t w ∈ H^{k+1,0}` is read off from the equation, and `ncFR_up` concludes.

This is the analytic core of the regularizing clause of HWZ, *Applications of Polyfold
Theory I*, Prop. 4.7, at a nonconstant almost complex structure.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Polyfold Polyfold.CylinderSobolev
open MeasureTheory Filter Set

noncomputable section

namespace GWMemoir

variable {n : ℕ}

/-- The inclusion `H^{k+1,0} → H^{k,0}`. -/
local notation "ι[" k "]" => inclH (le_refl (0:ℝ)) (le_refl (0:ℝ)) (Nat.le_succ k) le_rfl

/-! ## 1. Values and finite sums -/

lemma ncFR_val_sum {j : ℕ} {ι : Type*} (s : Finset ι) (f : ι → H j (le_refl (0:ℝ))) :
    (H.val (∑ i ∈ s, f i) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => ∑ i ∈ s, H.val (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [val_zero_ae (k := j) (hd := le_refl (0:ℝ))] with x hx
    rw [Finset.sum_empty, hx, Finset.sum_empty]; rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [val_add_ae (f i) (∑ i ∈ s, f i), ih] with x h1 h2
    rw [h1, h2, Finset.sum_insert hi]

lemma ncFR_val_inclH {m m' : ℕ} (hm : m ≤ m') (u : H m' (le_refl (0:ℝ))) :
    H.val (inclH (le_refl (0:ℝ)) (le_refl (0:ℝ)) hm le_rfl u) = H.val u := rfl

lemma ncFR_val_sub {j : ℕ} (a b : H j (le_refl (0:ℝ))) :
    (H.val (a - b) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => H.val a x - H.val b x :=
  Lp.coeFn_sub (H.val a) (H.val b)

lemma ncFR_val_dq (j : ℕ) (h : ℝ) (u : H j (le_refl (0:ℝ))) :
    (H.val (ncFR_dq j h u) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => h⁻¹ * (H.val u (ncFR_sh h x) - H.val u x) := by
  rw [ncFR_dq_apply]
  filter_upwards [val_smul_ae h⁻¹ (ncFR_tau j h u - u), ncFR_val_sub (ncFR_tau j h u) u,
    ncFR_val_tau j h u] with x h1 h2 h3
  rw [h1, h2, h3, smul_eq_mul]

lemma ncFR_norm_val_le {j : ℕ} (u : H j (le_refl (0:ℝ))) : ‖H.val u‖ ≤ ‖u‖ := by
  rw [← norm_wdv_idx0]; exact norm_wdv_le u _

/-! ## 2. Finite-dimensional algebra -/

lemma ncFR_alg_swap (J : Fin n → Fin n → ℝ) (Cm : Fin n → Fin n → ℝ) (e : Fin n → ℝ) (a : Fin n) :
    ∑ l, (∑ j, J a j * Cm j l) * e l = ∑ j, J a j * ∑ l, Cm j l * e l := by
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

lemma ncFR_alg_J (J : Fin n → Fin n → ℝ) (hJ : IsCxMat J) (y : Fin n → ℝ) (b : Fin n) :
    ∑ a, (-J b a) * ∑ j, J a j * y j = y b := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, neg_mul, Finset.sum_neg_distrib, hJ b]
  simp

lemma ncFR_alg_inv (C' Cm : Fin n → Fin n → ℝ)
    (hinv : ∀ c l, ∑ b, C' c b * Cm b l = if c = l then (1:ℝ) else 0) (e : Fin n → ℝ) (c : Fin n) :
    ∑ b, C' c b * ∑ l, Cm b l * e l = e c := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hinv c]
  simp

lemma ncFR_le_sum2 {f : Fin n → Fin n → ℝ} (hf : ∀ a l, 0 ≤ f a l) (a l : Fin n) :
    f a l ≤ ∑ a', ∑ l', f a' l' :=
  (Finset.single_le_sum (fun l' _ => hf a l') (Finset.mem_univ l)).trans
    (Finset.single_le_sum (f := fun a' => ∑ l', f a' l')
      (fun a' _ => Finset.sum_nonneg fun l' _ => hf a' l') (Finset.mem_univ a))

/-! ## 3. Matrix multipliers -/

/-- The multiplier `v ↦ (1 + A) v` on `n`-tuples in `H^{j,0}`, `A ∈ H^{k+1,0}`. -/
def ncFR_cm {k : ℕ} (hk : 2 ≤ k) (j : ℕ) (hj : 2 ≤ j) (hjk : j ≤ k + 1)
    (A : Fin n → Fin n → H (k + 1) (le_refl (0:ℝ))) (v : Fin n → H j (le_refl (0:ℝ)))
    (a : Fin n) : H j (le_refl (0:ℝ)) :=
  v a + ∑ l, ncFR_mulL (j := k + 1) (k := j) (by omega) hj hjk (A a l) (v l)

lemma ncFR_val_cm {k : ℕ} (hk : 2 ≤ k) (j : ℕ) (hj : 2 ≤ j) (hjk : j ≤ k + 1)
    (A : Fin n → Fin n → H (k + 1) (le_refl (0:ℝ))) (v : Fin n → H j (le_refl (0:ℝ)))
    (a : Fin n) :
    (H.val (ncFR_cm hk j hj hjk A v a) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      ∑ l, ((if a = l then (1:ℝ) else 0) + H.val (A a l) x) * H.val (v l) x := by
  have hl : ∀ l, (H.val (ncFR_mulL (j := k + 1) (k := j) (by omega) hj hjk (A a l) (v l)) :
      ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => H.val (A a l) x * H.val (v l) x :=
    fun l => ncFR_val_mulL _ _ _ _ _
  filter_upwards [val_add_ae (v a) (∑ l, ncFR_mulL (j := k + 1) (k := j) (by omega) hj hjk
      (A a l) (v l)), ncFR_val_sum Finset.univ (fun l => ncFR_mulL (j := k + 1) (k := j)
      (by omega) hj hjk (A a l) (v l)), ae_all_iff.2 hl] with x h1 h2 h3
  rw [ncFR_cm, h1, h2]
  simp only [h3, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma ncFR_norm_cm_le {k : ℕ} (hk : 2 ≤ k) (j : ℕ) (hj : 2 ≤ j) (hjk : j ≤ k + 1)
    (A : Fin n → Fin n → H (k + 1) (le_refl (0:ℝ))) (v : Fin n → H j (le_refl (0:ℝ)))
    (a : Fin n) :
    ‖ncFR_cm hk j hj hjk A v a‖ ≤
      (1 + ‖ncFR_mulL (j := k + 1) (k := j) (by omega) hj hjk‖ * ∑ a', ∑ l', ‖A a' l'‖) *
        ∑ l, ‖v l‖ := by
  have h1 : ‖v a‖ ≤ ∑ l, ‖v l‖ :=
    Finset.single_le_sum (fun l _ => norm_nonneg (v l)) (Finset.mem_univ a)
  have h2 : ‖∑ l, ncFR_mulL (j := k + 1) (k := j) (by omega) hj hjk (A a l) (v l)‖ ≤
      ‖ncFR_mulL (j := k + 1) (k := j) (by omega) hj hjk‖ * (∑ a', ∑ l', ‖A a' l'‖) *
        ∑ l, ‖v l‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
    gcongr
    exact ncFR_le_sum2 (f := fun a l => ‖A a l‖) (fun _ _ => norm_nonneg _) a l
  calc ‖ncFR_cm hk j hj hjk A v a‖ ≤ ∑ l, ‖v l‖ +
        ‖ncFR_mulL (j := k + 1) (k := j) (by omega) hj hjk‖ * (∑ a', ∑ l', ‖A a' l'‖) *
          ∑ l, ‖v l‖ :=
        (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = _ := by ring

lemma ncFR_cm_def {k : ℕ} (hk : 2 ≤ k) (j : ℕ) (hj : 2 ≤ j) (hjk : j ≤ k + 1)
    (A : Fin n → Fin n → H (k + 1) (le_refl (0:ℝ))) (v : Fin n → H j (le_refl (0:ℝ)))
    (a : Fin n) : ncFR_cm hk j hj hjk A v a =
      v a + ∑ l, ncFR_mulL (j := k + 1) (k := j) (by omega) hj hjk (A a l) (v l) := rfl

/-! ## 4. Commutation rules -/

lemma ncFR_dq_dsH (k : ℕ) (h : ℝ) (u : H (k + 1) (le_refl (0:ℝ))) :
    ncFR_dq k h (dsH k (le_refl 0) u) = dsH k (le_refl 0) (ncFR_dq (k + 1) h u) := by
  rw [ncFR_dq_apply, ncFR_dq_apply, map_smul, map_sub, ncFR_tau_dsH]

lemma ncFR_dq_dtH (k : ℕ) (h : ℝ) (u : H (k + 1) (le_refl (0:ℝ))) :
    ncFR_dq k h (dtH k (le_refl 0) u) = dtH k (le_refl 0) (ncFR_dq (k + 1) h u) := by
  rw [ncFR_dq_apply, ncFR_dq_apply, map_smul, map_sub, ncFR_tau_dtH]

lemma ncFR_dq_inclH (k : ℕ) (h : ℝ) (u : H (k + 1) (le_refl (0:ℝ))) :
    ncFR_dq k h (inclH (le_refl (0:ℝ)) (le_refl (0:ℝ)) (Nat.le_succ k) le_rfl u) =
      inclH (le_refl (0:ℝ)) (le_refl (0:ℝ)) (Nat.le_succ k) le_rfl (ncFR_dq (k + 1) h u) := by
  rw [ncFR_dq_apply, ncFR_dq_apply, map_smul, map_sub, ncFR_tau_inclH]

lemma ncFR_inclH_mulL {k : ℕ} (hk : 2 ≤ k) (A u : H (k + 1) (le_refl (0:ℝ))) :
    inclH (le_refl (0:ℝ)) (le_refl (0:ℝ)) (Nat.le_succ k) le_rfl
        (ncFR_mulL (j := k + 1) (k := k + 1) (by omega) (by omega) le_rfl A u) =
      ncFR_mulL (j := k + 1) (k := k) (by omega) hk (Nat.le_succ k) A
        (inclH (le_refl (0:ℝ)) (le_refl (0:ℝ)) (Nat.le_succ k) le_rfl u) := by
  refine ncFR_ext ?_
  rw [ncFR_val_inclH]
  filter_upwards [ncFR_val_mulL (j := k + 1) (k := k + 1) (by omega) (by omega) le_rfl A u,
    ncFR_val_mulL (j := k + 1) (k := k) (by omega) hk (Nat.le_succ k) A
      (inclH (le_refl (0:ℝ)) (le_refl (0:ℝ)) (Nat.le_succ k) le_rfl u)] with x h1 h2
  rw [h1, h2, ncFR_val_inclH]

lemma ncFR_inclH_cm {k : ℕ} (hk : 2 ≤ k) (A : Fin n → Fin n → H (k + 1) (le_refl (0:ℝ)))
    (u : Fin n → H (k + 1) (le_refl (0:ℝ))) (a : Fin n) :
    inclH (le_refl (0:ℝ)) (le_refl (0:ℝ)) (Nat.le_succ k) le_rfl
        (ncFR_cm hk (k + 1) (by omega) le_rfl A u a) =
      ncFR_cm hk k hk (Nat.le_succ k) A
        (fun l => inclH (le_refl (0:ℝ)) (le_refl (0:ℝ)) (Nat.le_succ k) le_rfl (u l)) a := by
  rw [ncFR_cm_def, ncFR_cm_def, map_add, map_sum]
  simp_rw [ncFR_inclH_mulL hk]

section Mul

variable {k : ℕ} (hk : 2 ≤ k)
  (Pm : H k (le_refl (0:ℝ)) →L[ℝ] H k (le_refl (0:ℝ)) →L[ℝ] H k (le_refl (0:ℝ)))
  (hPm : ∀ a b, (H.val (Pm a b) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => H.val a x * H.val b x)
include hPm

lemma ncFR_mulL_eq_Pm (b : H (k + 1) (le_refl (0:ℝ))) (c : H k (le_refl (0:ℝ))) :
    ncFR_mulL (j := k + 1) (k := k) (by omega) hk (Nat.le_succ k) b c =
      Pm c (inclH (le_refl (0:ℝ)) (le_refl (0:ℝ)) (Nat.le_succ k) le_rfl b) := by
  refine ncFR_ext ?_
  filter_upwards [ncFR_val_mulL (j := k + 1) (k := k) (by omega) hk (Nat.le_succ k) b c,
    hPm c (inclH (le_refl (0:ℝ)) (le_refl (0:ℝ)) (Nat.le_succ k) le_rfl b)] with x h1 h2
  rw [h1, h2, ncFR_val_inclH, mul_comm]

lemma ncFR_dq_mulL (h : ℝ) (A : H (k + 1) (le_refl (0:ℝ))) (v : H k (le_refl (0:ℝ))) :
    ncFR_dq k h (ncFR_mulL (j := k + 1) (k := k) (by omega) hk (Nat.le_succ k) A v) =
      ncFR_mulL (j := k + 1) (k := k) (by omega) hk (Nat.le_succ k) A (ncFR_dq k h v) +
        Pm (ncFR_dq k h (inclH (le_refl (0:ℝ)) (le_refl (0:ℝ)) (Nat.le_succ k) le_rfl A))
          (ncFR_tau k h v) := by
  refine ncFR_ext ?_
  have hM := ncFR_val_mulL (j := k + 1) (k := k) (by omega) hk (Nat.le_succ k) A v
  filter_upwards [ncFR_val_dq k h (ncFR_mulL (j := k + 1) (k := k) (by omega) hk
      (Nat.le_succ k) A v), ncFR_comp_ae (h := h) hM, hM,
    val_add_ae (ncFR_mulL (j := k + 1) (k := k) (by omega) hk (Nat.le_succ k) A
      (ncFR_dq k h v)) (Pm (ncFR_dq k h (inclH (le_refl (0:ℝ)) (le_refl (0:ℝ)) (Nat.le_succ k)
        le_rfl A)) (ncFR_tau k h v)),
    ncFR_val_mulL (j := k + 1) (k := k) (by omega) hk (Nat.le_succ k) A (ncFR_dq k h v),
    hPm (ncFR_dq k h (inclH (le_refl (0:ℝ)) (le_refl (0:ℝ)) (Nat.le_succ k) le_rfl A))
      (ncFR_tau k h v),
    ncFR_val_dq k h v,
    ncFR_val_dq k h (inclH (le_refl (0:ℝ)) (le_refl (0:ℝ)) (Nat.le_succ k) le_rfl A),
    ncFR_val_tau k h v] with x h1 h2 h3 h4 h5 h6 h7 h8 h9
  simp only [Function.comp] at h2
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, ncFR_val_inclH]
  ring

lemma ncFR_dq_cm (h : ℝ) (A : Fin n → Fin n → H (k + 1) (le_refl (0:ℝ)))
    (v : Fin n → H k (le_refl (0:ℝ))) (a : Fin n) :
    ncFR_dq k h (ncFR_cm hk k hk (Nat.le_succ k) A v a) =
      ncFR_cm hk k hk (Nat.le_succ k) A (fun l => ncFR_dq k h (v l)) a +
        ∑ l, Pm (ncFR_dq k h (inclH (le_refl (0:ℝ)) (le_refl (0:ℝ)) (Nat.le_succ k) le_rfl
          (A a l))) (ncFR_tau k h (v l)) := by
  rw [ncFR_cm_def, ncFR_cm_def, map_add, map_sum]
  simp_rw [ncFR_dq_mulL hk Pm hPm h]
  rw [Finset.sum_add_distrib, add_assoc]

lemma ncFR_dsH_cm (A : Fin n → Fin n → H (k + 1) (le_refl (0:ℝ)))
    (u : Fin n → H (k + 1) (le_refl (0:ℝ))) (a : Fin n) :
    dsH k (le_refl 0) (ncFR_cm hk (k + 1) (by omega) le_rfl A u a) =
      ncFR_cm hk k hk (Nat.le_succ k) A (fun l => dsH k (le_refl 0) (u l)) a +
        ∑ l, Pm (dsH k (le_refl 0) (A a l))
          (inclH (le_refl (0:ℝ)) (le_refl (0:ℝ)) (Nat.le_succ k) le_rfl (u l)) := by
  rw [ncFR_cm_def, ncFR_cm_def, map_add, map_sum]
  simp_rw [ncFR_dsH_mulL hk, ncFR_mulL_eq_Pm hk Pm hPm (u _)]
  rw [Finset.sum_add_distrib]
  abel

lemma ncFR_dtH_cm (A : Fin n → Fin n → H (k + 1) (le_refl (0:ℝ)))
    (u : Fin n → H (k + 1) (le_refl (0:ℝ))) (a : Fin n) :
    dtH k (le_refl 0) (ncFR_cm hk (k + 1) (by omega) le_rfl A u a) =
      ncFR_cm hk k hk (Nat.le_succ k) A (fun l => dtH k (le_refl 0) (u l)) a +
        ∑ l, Pm (dtH k (le_refl 0) (A a l))
          (inclH (le_refl (0:ℝ)) (le_refl (0:ℝ)) (Nat.le_succ k) le_rfl (u l)) := by
  rw [ncFR_cm_def, ncFR_cm_def, map_add, map_sum]
  simp_rw [ncFR_dtH_mulL hk, ncFR_mulL_eq_Pm hk Pm hPm (u _)]
  rw [Finset.sum_add_distrib]
  abel

end Mul

/-! ## 5. The operator `P u = C ∂_s u + J₀ C ∂_t u` -/

/-- `P u = (1 + G) ∂_s u + J₀ (1 + G) ∂_t u`, from `(H^{k+1,0})ⁿ` to `(H^{k,0})ⁿ`. -/
def ncFR_P {k : ℕ} (hk : 2 ≤ k) (J0 : Fin n → Fin n → ℝ)
    (G : Fin n → Fin n → H (k + 1) (le_refl (0:ℝ))) (u : Fin n → H (k + 1) (le_refl (0:ℝ)))
    (a : Fin n) : H k (le_refl (0:ℝ)) :=
  ncFR_cm hk k hk (Nat.le_succ k) G (fun l => dsH k (le_refl 0) (u l)) a +
    ∑ j, J0 a j • ncFR_cm hk k hk (Nat.le_succ k) G (fun l => dtH k (le_refl 0) (u l)) j

lemma ncFR_val_P {k : ℕ} (hk : 2 ≤ k) (J0 : Fin n → Fin n → ℝ)
    (G : Fin n → Fin n → H (k + 1) (le_refl (0:ℝ))) (u : Fin n → H (k + 1) (le_refl (0:ℝ)))
    (a : Fin n) :
    (H.val (ncFR_P hk J0 G u a) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      ∑ l, ((if a = l then (1:ℝ) else 0) + H.val (G a l) x) * H.val (dsH k (le_refl 0) (u l)) x +
        ∑ l, (∑ j, J0 a j * ((if j = l then (1:ℝ) else 0) + H.val (G j l) x)) *
          H.val (dtH k (le_refl 0) (u l)) x := by
  filter_upwards [val_add_ae (ncFR_cm hk k hk (Nat.le_succ k) G
      (fun l => dsH k (le_refl 0) (u l)) a)
      (∑ j, J0 a j • ncFR_cm hk k hk (Nat.le_succ k) G (fun l => dtH k (le_refl 0) (u l)) j),
    ncFR_val_sum Finset.univ
      (fun j => J0 a j • ncFR_cm hk k hk (Nat.le_succ k) G (fun l => dtH k (le_refl 0) (u l)) j),
    ae_all_iff.2 fun j => val_smul_ae (J0 a j)
      (ncFR_cm hk k hk (Nat.le_succ k) G (fun l => dtH k (le_refl 0) (u l)) j),
    ae_all_iff.2 fun j => ncFR_val_cm hk k hk (Nat.le_succ k) G
      (fun l => dtH k (le_refl 0) (u l)) j,
    ncFR_val_cm hk k hk (Nat.le_succ k) G (fun l => dsH k (le_refl 0) (u l)) a]
    with x h1 h2 h3 h4 h5
  rw [ncFR_P, h1, h2, h5]
  simp only [h3, h4, smul_eq_mul]
  rw [ncFR_alg_swap J0 (fun j l => (if j = l then (1:ℝ) else 0) + H.val (G j l) x)
    (fun l => H.val (dtH k (le_refl 0) (u l)) x) a]

/-! ## 6. The estimate for `P` -/

section Est

variable {k : ℕ} (hk : 2 ≤ k)
  (Pm : H k (le_refl (0:ℝ)) →L[ℝ] H k (le_refl (0:ℝ)) →L[ℝ] H k (le_refl (0:ℝ)))
  (hPm : ∀ a b, (H.val (Pm a b) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => H.val a x * H.val b x)
include hPm

/-- `(∂_s + J₀ ∂_t)(C u) = P u + E u`, `E u` of order zero. -/
lemma ncFR_crOp_cm (J0 : Fin n → Fin n → ℝ) (G : Fin n → Fin n → H (k + 1) (le_refl (0:ℝ)))
    (u : Fin n → H (k + 1) (le_refl (0:ℝ))) (a : Fin n) :
    crOp k J0 (ncFR_cm hk (k + 1) (by omega) le_rfl G u) a =
      ncFR_P hk J0 G u a +
        (∑ l, Pm (dsH k (le_refl 0) (G a l))
            (inclH (le_refl (0:ℝ)) (le_refl (0:ℝ)) (Nat.le_succ k) le_rfl (u l)) +
          ∑ j, J0 a j • ∑ l, Pm (dtH k (le_refl 0) (G j l))
            (inclH (le_refl (0:ℝ)) (le_refl (0:ℝ)) (Nat.le_succ k) le_rfl (u l))) := by
  rw [crOp, ncFR_dsH_cm hk Pm hPm]
  simp_rw [ncFR_dtH_cm hk Pm hPm]
  rw [ncFR_P]
  simp only [smul_add, Finset.sum_add_distrib]
  abel

omit hPm in
lemma ncFR_norm_Pm_sum (B : Fin n → H k (le_refl (0:ℝ))) (y : Fin n → H k (le_refl (0:ℝ)))
    {Q : ℝ} (hB : ∀ l, ‖B l‖ ≤ Q) :
    ‖∑ l, Pm (B l) (y l)‖ ≤ ‖Pm‖ * Q * ∑ l, ‖y l‖ := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
  gcongr
  exact hB l

omit hPm in
lemma ncFR_norm_J_sum (J0 : Fin n → Fin n → ℝ) (X : Fin n → H k (le_refl (0:ℝ))) {Q : ℝ}
    (hQ : 0 ≤ Q) (hX : ∀ j, ‖X j‖ ≤ Q) (a : Fin n) :
    ‖∑ j, J0 a j • X j‖ ≤ (∑ a', ∑ j', |J0 a' j'|) * Q := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j, ‖J0 a j • X j‖ ≤ ∑ j, |J0 a j| * Q := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hX j) (abs_nonneg _)
    _ = (∑ j, |J0 a j|) * Q := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ a', ∑ j', |J0 a' j'|) * Q := by
        refine mul_le_mul_of_nonneg_right ?_ hQ
        exact Finset.single_le_sum (f := fun a' => ∑ j', |J0 a' j'|)
          (fun a' _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)

lemma ncFR_crOp_bound (J0 : Fin n → Fin n → ℝ) (G : Fin n → Fin n → H (k + 1) (le_refl (0:ℝ))) :
    ∃ cE : ℝ, 0 ≤ cE ∧ ∀ (u : Fin n → H (k + 1) (le_refl (0:ℝ))) (m : Fin n),
      ‖crOp k J0 (ncFR_cm hk (k + 1) (by omega) le_rfl G u) m‖ ≤
        ‖ncFR_P hk J0 G u m‖ + cE * ∑ l, ‖ι[k] (u l)‖ := by
  refine ⟨‖Pm‖ * (∑ a', ∑ l', ‖G a' l'‖) * (1 + ∑ a', ∑ j', |J0 a' j'|), by positivity,
    fun u m => ?_⟩
  rw [ncFR_crOp_cm hk Pm hPm]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  have hG : ∀ a l, ‖G a l‖ ≤ ∑ a', ∑ l', ‖G a' l'‖ :=
    ncFR_le_sum2 (f := fun a l => ‖G a l‖) (fun _ _ => norm_nonneg _)
  have h1 : ∀ a, ‖∑ l, Pm (dsH k (le_refl 0) (G a l)) (ι[k] (u l))‖ ≤
      ‖Pm‖ * (∑ a', ∑ l', ‖G a' l'‖) * ∑ l, ‖ι[k] (u l)‖ := fun a =>
    ncFR_norm_Pm_sum Pm _ _ fun l => (norm_dsH_le _).trans (hG a l)
  have h2 : ∀ a, ‖∑ l, Pm (dtH k (le_refl 0) (G a l)) (ι[k] (u l))‖ ≤
      ‖Pm‖ * (∑ a', ∑ l', ‖G a' l'‖) * ∑ l, ‖ι[k] (u l)‖ := fun a =>
    ncFR_norm_Pm_sum Pm _ _ fun l => (norm_dtH_le _).trans (hG a l)
  have h3 := ncFR_norm_J_sum J0 (fun j => ∑ l, Pm (dtH k (le_refl 0) (G j l)) (ι[k] (u l)))
    (Q := ‖Pm‖ * (∑ a', ∑ l', ‖G a' l'‖) * ∑ l, ‖ι[k] (u l)‖) (by positivity) h2 m
  refine (norm_add_le _ _).trans ?_
  calc _ ≤ ‖Pm‖ * (∑ a', ∑ l', ‖G a' l'‖) * ∑ l, ‖ι[k] (u l)‖ +
        (∑ a', ∑ j', |J0 a' j'|) * (‖Pm‖ * (∑ a', ∑ l', ‖G a' l'‖) * ∑ l, ‖ι[k] (u l)‖) :=
        add_le_add (h1 m) h3
    _ = _ := by ring

/-- **The estimate for `P`**: `‖u‖_{H^{k+1}} ≤ K (‖P u‖_{H^k} + ‖u‖_{H^k})`. -/
theorem ncFR_est (J0 : Fin n → Fin n → ℝ) (hJ : IsCxMat J0)
    (G G' : Fin n → Fin n → H (k + 1) (le_refl (0:ℝ)))
    (hinv' : ∀ a c, ∀ᵐ x ∂cyl, ∑ l, ((if a = l then (1:ℝ) else 0) + H.val (G' a l) x) *
        ((if l = c then (1:ℝ) else 0) + H.val (G l c) x) = if a = c then 1 else 0) :
    ∃ K, ∀ (u : Fin n → H (k + 1) (le_refl (0:ℝ))) (a : Fin n), ‖u a‖ ≤
      K * (∑ l, ‖ncFR_P hk J0 G u l‖ + ∑ l, ‖ι[k] (u l)‖) := by
  obtain ⟨Cc, hCc⟩ := cyl_estimate J0 hJ k
  obtain ⟨c', hc'0, hcm'⟩ : ∃ c' : ℝ, 0 ≤ c' ∧ ∀ (v : Fin n → H (k + 1) (le_refl (0:ℝ))) a,
      ‖ncFR_cm hk (k + 1) (by omega) le_rfl G' v a‖ ≤ c' * ∑ l, ‖v l‖ :=
    ⟨_, by positivity, ncFR_norm_cm_le hk (k + 1) (by omega) le_rfl G'⟩
  obtain ⟨c1, hc10, hcm1⟩ : ∃ c1 : ℝ, 0 ≤ c1 ∧ ∀ (v : Fin n → H k (le_refl (0:ℝ))) a,
      ‖ncFR_cm hk k hk (Nat.le_succ k) G v a‖ ≤ c1 * ∑ l, ‖v l‖ :=
    ⟨_, by positivity, ncFR_norm_cm_le hk k hk (Nat.le_succ k) G⟩
  obtain ⟨cE, hcE0, hcE⟩ := ncFR_crOp_bound hk Pm hPm J0 G
  refine ⟨c' * ((n : ℝ) * |Cc|) * (1 + n * c1 + n * cE), fun u a => ?_⟩
  have hS0 : 0 ≤ ∑ l, ‖ι[k] (u l)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hT0 : 0 ≤ ∑ l, ‖ncFR_P hk J0 G u l‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hu : u a = ncFR_cm hk (k + 1) (by omega) le_rfl G'
      (ncFR_cm hk (k + 1) (by omega) le_rfl G u) a := by
    refine (ncFR_ext ?_).symm
    filter_upwards [ncFR_val_cm hk (k + 1) (by omega) le_rfl G'
        (ncFR_cm hk (k + 1) (by omega) le_rfl G u) a,
      ae_all_iff.2 fun b => ncFR_val_cm hk (k + 1) (by omega) le_rfl G u b,
      ae_all_iff.2 fun c => ae_all_iff.2 fun l => hinv' c l] with x h1 h2 h3
    rw [h1]
    simp only [h2]
    exact ncFR_alg_inv _ _ (fun c l => h3 c l) _ a
  have hval : ∀ m, ‖H.val (ncFR_cm hk (k + 1) (by omega) le_rfl G u m)‖ ≤
      c1 * ∑ l, ‖ι[k] (u l)‖ := fun m => by
    have : H.val (ncFR_cm hk (k + 1) (by omega) le_rfl G u m) =
        H.val (ι[k] (ncFR_cm hk (k + 1) (by omega) le_rfl G u m)) := rfl
    rw [this, ncFR_inclH_cm hk]
    exact (ncFR_norm_val_le _).trans (hcm1 _ m)
  have hX : ∑ m, ‖H.val (ncFR_cm hk (k + 1) (by omega) le_rfl G u m)‖ +
      ∑ m, ‖crOp k J0 (ncFR_cm hk (k + 1) (by omega) le_rfl G u) m‖ ≤
      n * (c1 * ∑ l, ‖ι[k] (u l)‖) +
        (∑ l, ‖ncFR_P hk J0 G u l‖ + n * (cE * ∑ l, ‖ι[k] (u l)‖)) := by
    refine add_le_add ((Finset.sum_le_sum fun m _ => hval m).trans_eq ?_)
      ((Finset.sum_le_sum fun m _ => hcE u m).trans_eq ?_)
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
  have hpl : ∀ l, ‖ncFR_cm hk (k + 1) (by omega) le_rfl G u l‖ ≤
      |Cc| * (∑ m, ‖H.val (ncFR_cm hk (k + 1) (by omega) le_rfl G u m)‖ +
        ∑ m, ‖crOp k J0 (ncFR_cm hk (k + 1) (by omega) le_rfl G u) m‖) := fun l =>
    (hCc _ l).trans (mul_le_mul_of_nonneg_right (le_abs_self Cc) (by positivity))
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  calc ‖u a‖ = ‖ncFR_cm hk (k + 1) (by omega) le_rfl G'
        (ncFR_cm hk (k + 1) (by omega) le_rfl G u) a‖ := congrArg norm hu
    _ ≤ c' * ∑ l, ‖ncFR_cm hk (k + 1) (by omega) le_rfl G u l‖ := hcm' _ a
    _ ≤ c' * ∑ l, (|Cc| * (∑ m, ‖H.val (ncFR_cm hk (k + 1) (by omega) le_rfl G u m)‖ +
        ∑ m, ‖crOp k J0 (ncFR_cm hk (k + 1) (by omega) le_rfl G u) m‖)) := by
        gcongr with l; exact hpl l
    _ = c' * (n * (|Cc| * (∑ m, ‖H.val (ncFR_cm hk (k + 1) (by omega) le_rfl G u m)‖ +
        ∑ m, ‖crOp k J0 (ncFR_cm hk (k + 1) (by omega) le_rfl G u) m‖))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ c' * (n * (|Cc| * ((1 + n * c1 + n * cE) *
        (∑ l, ‖ncFR_P hk J0 G u l‖ + ∑ l, ‖ι[k] (u l)‖)))) := by
        gcongr
        refine hX.trans ?_
        nlinarith [mul_nonneg hn hc10, mul_nonneg hn hcE0,
          mul_nonneg (mul_nonneg hn hc10) hT0, mul_nonneg (mul_nonneg hn hcE0) hT0]
    _ = _ := by ring

end Est

/-! ## 7. Difference quotients and `P` -/

section DQ

variable {k : ℕ} (hk : 2 ≤ k)
  (Pm : H k (le_refl (0:ℝ)) →L[ℝ] H k (le_refl (0:ℝ)) →L[ℝ] H k (le_refl (0:ℝ)))

/-- The commutator term `D_h (P w) - P (D_h w)`. -/
def ncFR_R (J0 : Fin n → Fin n → ℝ) (G : Fin n → Fin n → H (k + 1) (le_refl (0:ℝ)))
    (w : Fin n → H (k + 1) (le_refl (0:ℝ))) (h : ℝ) (a : Fin n) : H k (le_refl (0:ℝ)) :=
  ∑ l, Pm (ncFR_dq k h (ι[k] (G a l))) (ncFR_tau k h (dsH k (le_refl 0) (w l))) +
    ∑ j, J0 a j • ∑ l, Pm (ncFR_dq k h (ι[k] (G j l))) (ncFR_tau k h (dtH k (le_refl 0) (w l)))

lemma ncFR_dq_P
    (hPm : ∀ a b, (H.val (Pm a b) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => H.val a x * H.val b x)
    (J0 : Fin n → Fin n → ℝ) (G : Fin n → Fin n → H (k + 1) (le_refl (0:ℝ)))
    (w : Fin n → H (k + 1) (le_refl (0:ℝ))) (h : ℝ) (a : Fin n) :
    ncFR_dq k h (ncFR_P hk J0 G w a) =
      ncFR_P hk J0 G (fun l => ncFR_dq (k + 1) h (w l)) a + ncFR_R Pm J0 G w h a := by
  rw [ncFR_P, ncFR_P, map_add, map_sum]
  simp_rw [map_smul, ncFR_dq_cm hk Pm hPm, ncFR_dq_dsH, ncFR_dq_dtH]
  rw [ncFR_R]
  simp only [smul_add, Finset.sum_add_distrib]
  abel

lemma ncFR_norm_R (J0 : Fin n → Fin n → ℝ) (G : Fin n → Fin n → H (k + 1) (le_refl (0:ℝ)))
    (w : Fin n → H (k + 1) (le_refl (0:ℝ))) {h : ℝ} (hh : h ≠ 0) (a : Fin n) :
    ‖ncFR_R Pm J0 G w h a‖ ≤ ‖Pm‖ * (∑ a', ∑ l', ‖G a' l'‖) * ∑ l, ‖w l‖ +
      (∑ a', ∑ j', |J0 a' j'|) * (‖Pm‖ * (∑ a', ∑ l', ‖G a' l'‖) * ∑ l, ‖w l‖) := by
  have hG : ∀ a l, ‖G a l‖ ≤ ∑ a', ∑ l', ‖G a' l'‖ :=
    ncFR_le_sum2 (f := fun a l => ‖G a l‖) (fun _ _ => norm_nonneg _)
  have hs : ∑ l, ‖ncFR_tau k h (dsH k (le_refl 0) (w l))‖ ≤ ∑ l, ‖w l‖ :=
    Finset.sum_le_sum fun l _ => by rw [ncFR_norm_tau]; exact norm_dsH_le _
  have ht : ∑ l, ‖ncFR_tau k h (dtH k (le_refl 0) (w l))‖ ≤ ∑ l, ‖w l‖ :=
    Finset.sum_le_sum fun l _ => by rw [ncFR_norm_tau]; exact norm_dtH_le _
  have h1 : ∀ a, ‖∑ l, Pm (ncFR_dq k h (ι[k] (G a l))) (ncFR_tau k h (dsH k (le_refl 0) (w l)))‖
      ≤ ‖Pm‖ * (∑ a', ∑ l', ‖G a' l'‖) * ∑ l, ‖w l‖ := fun a => by
    have hB : ∀ l, ‖ncFR_dq k h (ι[k] (G a l))‖ ≤ ∑ a', ∑ l', ‖G a' l'‖ := fun l =>
      (ncFR_norm_dq_le k hh (G a l)).trans ((norm_dsH_le (G a l)).trans (hG a l))
    have h0 := ncFR_norm_Pm_sum Pm (fun l => ncFR_dq k h (ι[k] (G a l)))
      (fun l => ncFR_tau k h (dsH k (le_refl 0) (w l))) hB
    exact h0.trans (mul_le_mul_of_nonneg_left hs (mul_nonneg (norm_nonneg _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)))
  have h2 : ∀ a, ‖∑ l, Pm (ncFR_dq k h (ι[k] (G a l))) (ncFR_tau k h (dtH k (le_refl 0) (w l)))‖
      ≤ ‖Pm‖ * (∑ a', ∑ l', ‖G a' l'‖) * ∑ l, ‖w l‖ := fun a => by
    have hB : ∀ l, ‖ncFR_dq k h (ι[k] (G a l))‖ ≤ ∑ a', ∑ l', ‖G a' l'‖ := fun l =>
      (ncFR_norm_dq_le k hh (G a l)).trans ((norm_dsH_le (G a l)).trans (hG a l))
    have h0 := ncFR_norm_Pm_sum Pm (fun l => ncFR_dq k h (ι[k] (G a l)))
      (fun l => ncFR_tau k h (dtH k (le_refl 0) (w l))) hB
    exact h0.trans (mul_le_mul_of_nonneg_left ht (mul_nonneg (norm_nonneg _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)))
  have hQ : 0 ≤ ‖Pm‖ * (∑ a', ∑ l', ‖G a' l'‖) * ∑ l, ‖w l‖ :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => norm_nonneg _)) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have h3 := ncFR_norm_J_sum J0 (fun j => ∑ l, Pm (ncFR_dq k h (ι[k] (G j l)))
    (ncFR_tau k h (dtH k (le_refl 0) (w l)))) hQ h2 a
  rw [ncFR_R]
  exact (norm_add_le _ _).trans (add_le_add (h1 a) h3)

end DQ

/-! ## 8. Regularity -/

theorem ncFR_core {n k : ℕ} (hk : 2 ≤ k) (hmul : ncFR_HasMul k)
    (J0 : Fin n → Fin n → ℝ) (hJ : IsCxMat J0)
    (G G' : Fin n → Fin n → H (k + 1) (le_refl (0:ℝ)))
    (hinv : ∀ a c, ∀ᵐ x ∂cyl, ∑ l, ((if a = l then (1:ℝ) else 0) + H.val (G a l) x) *
        ((if l = c then (1:ℝ) else 0) + H.val (G' l c) x) = if a = c then 1 else 0)
    (hinv' : ∀ a c, ∀ᵐ x ∂cyl, ∑ l, ((if a = l then (1:ℝ) else 0) + H.val (G' a l) x) *
        ((if l = c then (1:ℝ) else 0) + H.val (G l c) x) = if a = c then 1 else 0)
    (w F : Fin n → H (k + 1) (le_refl (0:ℝ)))
    (heq : ∀ a, ∀ᵐ x ∂cyl,
      ∑ l, ((if a = l then (1:ℝ) else 0) + H.val (G a l) x) * H.val (dsH k (le_refl 0) (w l)) x +
        ∑ l, (∑ j, J0 a j * ((if j = l then (1:ℝ) else 0) + H.val (G j l) x)) *
          H.val (dtH k (le_refl 0) (w l)) x = H.val (F a) x) :
    ∀ l, ∃ u : H (k + 2) (le_refl (0:ℝ)), H.val u = H.val (w l) := by
  -- only the left inverse `hinv'` (`C' C = 1`) enters the argument
  have _ := hinv
  obtain ⟨Pm, hPm⟩ := hmul
  -- `P w = F`
  have hPw : ∀ a, ncFR_P hk J0 G w a = ι[k] (F a) := fun a => by
    refine ncFR_ext ?_
    filter_upwards [ncFR_val_P hk J0 G w a, heq a] with x h1 h2
    rw [h1, h2, ncFR_val_inclH]
  -- `∂_s w ∈ H^{k+1}`
  obtain ⟨K, hK⟩ := ncFR_est hk Pm hPm J0 hJ G G' hinv'
  have hds : ∀ l, ∃ v : H (k + 1) (le_refl (0:ℝ)), H.val v = H.val (dsH k (le_refl 0) (w l)) := by
    intro l
    refine ncFR_ds_mem k (w l) (M := |K| * (∑ a, (‖F a‖ +
      (‖Pm‖ * (∑ a', ∑ l', ‖G a' l'‖) * ∑ l, ‖w l‖ +
        (∑ a', ∑ j', |J0 a' j'|) * (‖Pm‖ * (∑ a', ∑ l', ‖G a' l'‖) * ∑ l, ‖w l‖))) +
      ∑ a, ‖w a‖)) fun m => ?_
    have hh : (1 / ((m : ℝ) + 1)) ≠ 0 := by positivity
    have hu := hK (fun l => ncFR_dq (k + 1) (1 / ((m : ℝ) + 1)) (w l)) l
    refine hu.trans ((mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)).trans ?_)
    refine mul_le_mul_of_nonneg_left (add_le_add (Finset.sum_le_sum fun a _ => ?_)
      (Finset.sum_le_sum fun a _ => ?_)) (abs_nonneg K)
    · have hP := eq_sub_of_add_eq (ncFR_dq_P hk Pm hPm J0 G w (1 / ((m : ℝ) + 1)) a).symm
      rw [hP, hPw a]
      refine (norm_sub_le _ _).trans (add_le_add ?_ (ncFR_norm_R Pm J0 G w hh a))
      exact (ncFR_norm_dq_le k hh _).trans (norm_dsH_le _)
    · rw [← ncFR_dq_inclH]
      exact (ncFR_norm_dq_le k hh _).trans (norm_dsH_le _)
  -- `∂_t w ∈ H^{k+1}`, from the equation
  choose v hv using hds
  let q : Fin n → H (k + 1) (le_refl (0:ℝ)) := fun a =>
    F a - ncFR_cm hk (k + 1) (by omega) le_rfl G v a
  let r : Fin n → H (k + 1) (le_refl (0:ℝ)) := fun b => ∑ a, (-J0 b a) • q a
  have hqv : ∀ a, (H.val (q a) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      H.val (F a) x - H.val (ncFR_cm hk (k + 1) (by omega) le_rfl G v a) x :=
    fun a => ncFR_val_sub _ _
  have hrv : ∀ b, (H.val (r b) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      ∑ a, (-J0 b a) * H.val (q a) x := fun b => by
    filter_upwards [ncFR_val_sum Finset.univ (fun a => (-J0 b a) • q a),
      ae_all_iff.2 fun a => val_smul_ae (-J0 b a) (q a)] with x h1 h2
    rw [show r b = ∑ a, (-J0 b a) • q a from rfl, h1]
    simp only [h2, smul_eq_mul]
  have hdt : ∀ c, ∃ z : H (k + 1) (le_refl (0:ℝ)),
      H.val z = H.val (dtH k (le_refl 0) (w c)) := by
    intro c
    refine ⟨ncFR_cm hk (k + 1) (by omega) le_rfl G' r c, Lp.ext ?_⟩
    filter_upwards [ncFR_val_cm hk (k + 1) (by omega) le_rfl G' r c, ae_all_iff.2 hrv,
      ae_all_iff.2 hqv, ae_all_iff.2 fun a => ncFR_val_cm hk (k + 1) (by omega) le_rfl G v a,
      ae_all_iff.2 heq, ae_all_iff.2 fun c => ae_all_iff.2 fun l => hinv' c l]
      with x h1 h2 h3 h4 h5 h6
    have hq : ∀ a, H.val (q a) x = ∑ j, J0 a j *
        ∑ l, ((if j = l then (1:ℝ) else 0) + H.val (G j l) x) *
          H.val (dtH k (le_refl 0) (w l)) x := by
      intro a
      rw [h3 a, h4 a]
      simp_rw [hv]
      rw [← h5 a, ← ncFR_alg_swap J0 (fun j l => (if j = l then (1:ℝ) else 0) + H.val (G j l) x)
        (fun l => H.val (dtH k (le_refl 0) (w l)) x) a]
      ring
    have hr : ∀ b, H.val (r b) x = ∑ l, ((if b = l then (1:ℝ) else 0) + H.val (G b l) x) *
        H.val (dtH k (le_refl 0) (w l)) x := by
      intro b
      rw [h2 b]
      simp_rw [hq]
      exact ncFR_alg_J J0 hJ _ b
    rw [h1]
    simp_rw [hr]
    exact ncFR_alg_inv _ _ (fun c l => h6 c l) _ c
  exact fun l => ncFR_up k (w l) ⟨v l, hv l⟩ (hdt l)

end GWMemoir
