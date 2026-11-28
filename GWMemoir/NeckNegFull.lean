import GWMemoir.NeckNegModes
import GWMemoir.NeckNegOnto

/-!
# Memoir Proposition 4.16 for `0 < δ < 2π`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.16 (p. 110)
and §5.8 (p. 170).

`NeckNegSpaces` and `NeckNegOnto` prove the estimate, the kernel and ontoness of
`L = ∂_s + J ∂_t + δ (1 - 2β)` for `0 < δ < π`. The only place where `δ < π` enters is the bound
for the circle modes `≠ 0` (`pair_perp`). With the mode-by-mode bound of `NeckNegModes`
(`exists_test_estimate_neg_modes`) the same arguments run for `0 < δ < 2π`:

* `low_estimate_neg_full`, **`neg_estimate_sq_full`**: the estimate on `(H^{m+1})ⁿ` at every level;
* `norm_le_Lop_trT_full`, `Lop_eq_zero_iff_full`, `isClosed_range_Lop_full`,
  `Lop_surjective_full`;
* **`cyl_dbar_neg_full`**, **`memoir_proposition_4_16_full`**, and the witness
  `memoir_proposition_4_16_full_hyps` at `δ = 4`, which lies in `(π, 2π)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology Real
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir.NeckNeg

/-! ## 1. The estimate on `H^{m+1}` -/

section Estimate

variable {n : ℕ} {J : Fin n → Fin n → ℝ} {β : ℝ → ℝ} {δ : ℝ}

/-- **The estimate at level `0`** on `(H^{m+1})ⁿ`, for `0 < δ < 2π`, with one constant for all
`m`: `∑_k ‖v_k‖²_{L²} + ‖∂_s v_k‖²_{L²} + ‖∂_t v_k‖²_{L²} ≤
C (∑_k ‖(L v)_k‖²_{L²} + ∑_k [v_k]_0²)`. -/
theorem low_estimate_neg_full (hJ : IsCxMat J) (hβ : IsCutoff β) (hδ : 0 < δ)
    (h2π : δ < 2 * π) :
    ∃ C, 0 ≤ C ∧ ∀ (m : ℕ) (v : Fin n → H (m + 1) zle),
      ∑ k, (‖wdv (H.toSub (v k)) (CylinderSobolev.idx0 (m + 1))‖ ^ 2 +
        ‖wdv (H.toSub (dsH m zle (v k))) (CylinderSobolev.idx0 m)‖ ^ 2 +
        ‖wdv (H.toSub (dtH m zle (v k))) (CylinderSobolev.idx0 m)‖ ^ 2) ≤
      C * (∑ k, ‖wdv (H.toSub (Lop m J hβ hδ.le v k)) (CylinderSobolev.idx0 m)‖ ^ 2 +
        ∑ k, trH (Nat.le_add_left 1 m) 0 (v k) ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := exists_test_estimate_neg_modes hJ (contDiff_negA (δ := δ) hβ) hδ h2π
    (fun s hs => negA_nonneg hβ hδ.le hs) (fun s hs => negA_nonpos hβ hδ.le hs)
    (abs_negA_le hβ hδ.le) (fun s hs => le_abs_negA hβ hδ.le hs)
  refine ⟨C, hC0, fun m v => ?_⟩
  set T : Set (H (m + 1) zle) := {u | ∃ φ, ∃ hφ : IsTest φ, u = toH (m + 1) zle hφ}
  have hD : Dense (Set.pi Set.univ fun _ : Fin n => T) :=
    dense_pi Set.univ fun k _ => dense_test (m + 1) zle
  have hCl : IsClosed {g : Fin n → H (m + 1) zle |
      ∑ k, (‖wdvCLM (m + 1) zle (CylinderSobolev.idx0 (m + 1)) (g k)‖ ^ 2 +
        ‖wdvCLM m zle (CylinderSobolev.idx0 m) (dsH m zle (g k))‖ ^ 2 +
        ‖wdvCLM m zle (CylinderSobolev.idx0 m) (dtH m zle (g k))‖ ^ 2) ≤
      C * (∑ k, ‖wdvCLM m zle (CylinderSobolev.idx0 m) (Lop m J hβ hδ.le g k)‖ ^ 2 +
        ∑ k, trH (Nat.le_add_left 1 m) 0 (g k) ^ 2)} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hsub := closure_minimal (s := Set.pi Set.univ fun _ : Fin n => T) ?_ hCl
  · rw [hD.closure_eq] at hsub
    exact hsub (Set.mem_univ v)
  intro g hg
  simp only [Set.mem_pi, Set.mem_univ, true_implies, T, Set.mem_ofPred_eq] at hg
  choose r hr hgr using hg
  have hg' : g = fun l => toH (m + 1) zle (hr l) := funext hgr
  subst hg'
  change ∑ k, (‖wdv (H.toSub (toH (m + 1) zle (hr k))) (CylinderSobolev.idx0 (m + 1))‖ ^ 2 +
        ‖wdv (H.toSub (dsH m zle (toH (m + 1) zle (hr k)))) (CylinderSobolev.idx0 m)‖ ^ 2 +
        ‖wdv (H.toSub (dtH m zle (toH (m + 1) zle (hr k)))) (CylinderSobolev.idx0 m)‖ ^ 2) ≤
      C * (∑ k, ‖wdv (H.toSub (Lop m J hβ hδ.le (fun l => toH (m + 1) zle (hr l)) k))
        (CylinderSobolev.idx0 m)‖ ^ 2 +
        ∑ k, trH (Nat.le_add_left 1 m) 0 (toH (m + 1) zle (hr k)) ^ 2)
  simp only [dsH_toH, dtH_toH, Lop_toH hr, nsq_toH, trH_toH]
  have h := hC r hr
  simp only [cmean, intervalIntegral.integral_of_le zero_le_one] at h
  simp only [wt, zero_mul, Real.exp_zero, one_mul]
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_add, integral_add]
  · exact tInt_sq (hr k)
  · exact tInt_sq (hr k).ds
  · exact (tInt_sq (hr k)).add (tInt_sq (hr k).ds)
  · exact tInt_sq (hr k).dt

/-- **The estimate modulo the average, at every level**: for `0 < δ < 2π` and `J² = -1`, every
`m` has `C` with `∑_k ‖v_k‖²_{H^{m+1}} ≤ C (∑_k ‖(L v)_k‖²_{H^m} + ∑_k [v_k]_0²)`. -/
theorem neg_estimate_sq_full (hJ : IsCxMat J) (hβ : IsCutoff β) (hδ : 0 < δ)
    (h2π : δ < 2 * π) :
    ∀ m : ℕ, ∃ C, 0 ≤ C ∧ ∀ v : Fin n → H (m + 1) zle,
      ∑ k, ‖v k‖ ^ 2 ≤ C * (∑ k, ‖Lop m J hβ hδ.le v k‖ ^ 2 +
        ∑ k, trH (Nat.le_add_left 1 m) 0 (v k) ^ 2) := by
  obtain ⟨C0, hC0, hL⟩ := low_estimate_neg_full (n := n) hJ hβ hδ h2π
  intro m
  induction m with
  | zero =>
    refine ⟨C0, hC0, fun v => ?_⟩
    have h := hL 0 v
    simp only [← norm_sq_H0] at h
    calc ∑ k, ‖v k‖ ^ 2 ≤ ∑ k, (‖wdv (H.toSub (v k)) (CylinderSobolev.idx0 (0 + 1))‖ ^ 2 +
          ‖dsH 0 zle (v k)‖ ^ 2 + ‖dtH 0 zle (v k)‖ ^ 2) :=
          Finset.sum_le_sum fun k _ => norm_sq_le_split (v k)
      _ ≤ _ := h
  | succ m ih =>
    obtain ⟨C, hC, hCv⟩ := ih
    set T1 := trH (hδ := zle) (Nat.le_add_left 1 m) 0
    set M := ‖mulHL (hδ := zle) (deriv (negA δ β)) (mult_deriv_negA hβ m)‖
    refine ⟨C0 + C * (3 + ‖T1‖ ^ 2) + 2 * C * M ^ 2 * C, by positivity, fun v => ?_⟩
    set P := ∑ k, ‖Lop (m + 1) J hβ hδ.le v k‖ ^ 2
    set Q := ∑ k, trH (Nat.le_add_left 1 (m + 1)) 0 (v k) ^ 2
    have hP : 0 ≤ P := by positivity
    have hQ : 0 ≤ Q := by positivity
    -- the `L²` part
    have hA : ∑ k, ‖wdv (H.toSub (v k)) (CylinderSobolev.idx0 (m + 1 + 1))‖ ^ 2 ≤ C0 * (P + Q) := by
      have h := hL (m + 1) v
      refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left
        (add_le_add (sum_sq_wdv_le' _) le_rfl) hC0))
      refine Finset.sum_le_sum fun k _ => ?_
      have := sq_nonneg ‖wdv (H.toSub (dsH (m + 1) zle (v k))) (CylinderSobolev.idx0 (m + 1))‖
      have := sq_nonneg ‖wdv (H.toSub (dtH (m + 1) zle (v k))) (CylinderSobolev.idx0 (m + 1))‖
      linarith
    -- the inclusion `H^{m+2} ⊂ H^{m+1}`
    have hU : ∑ k, ‖lowH (m + 1) zle (v k)‖ ^ 2 ≤ C * (P + Q) := by
      refine (hCv fun l => lowH (m + 1) zle (v l)).trans (mul_le_mul_of_nonneg_left
        (add_le_add (Finset.sum_le_sum fun k _ => ?_) (le_of_eq (Finset.sum_congr rfl
          fun k _ => ?_))) hC)
      · rw [Lop_lowH]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_lowH_le _) 2
      · rw [trH_lowH]
    -- `∂_t`
    have hT : ∑ k, ‖dtH (m + 1) zle (v k)‖ ^ 2 ≤ C * P := by
      refine (hCv fun l => dtH (m + 1) zle (v l)).trans (mul_le_mul_of_nonneg_left ?_ hC)
      have h0 : ∀ k, T1 (dtH (m + 1) zle (v k)) = 0 := fun k => trH_dtH _ _ _
      simp only [h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, add_zero]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [Lop_dtH]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_dtH_le _) 2
    -- `∂_s`
    have hS : ∑ k, ‖dsH (m + 1) zle (v k)‖ ^ 2 ≤
        C * ((2 + ‖T1‖ ^ 2) * P + 2 * M ^ 2 * ∑ k, ‖lowH (m + 1) zle (v k)‖ ^ 2) := by
      refine (hCv fun l => dsH (m + 1) zle (v l)).trans (mul_le_mul_of_nonneg_left ?_ hC)
      have e1 : ∀ k, ‖Lop m J hβ hδ.le (fun l => dsH (m + 1) zle (v l)) k‖ ^ 2 ≤
          2 * ‖Lop (m + 1) J hβ hδ.le v k‖ ^ 2 + 2 * M ^ 2 * ‖lowH (m + 1) zle (v k)‖ ^ 2 := by
        intro k
        rw [Lop_dsH]
        have h1 := norm_sub_le (dsH m zle (Lop (m + 1) J hβ hδ.le v k))
          (mulHL (deriv (negA δ β)) (mult_deriv_negA hβ m)
            (lowH m zle (lowH (m + 1) zle (v k))))
        have h2 := norm_dsH_le (Lop (m + 1) J hβ hδ.le v k)
        have h3 : ‖mulHL (deriv (negA δ β)) (mult_deriv_negA hβ m)
            (lowH m zle (lowH (m + 1) zle (v k)))‖ ≤ M * ‖lowH (m + 1) zle (v k)‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left (norm_lowH_le _) (norm_nonneg _))
        have hle := h1.trans (add_le_add h2 h3)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
        nlinarith [sq_nonneg (‖Lop (m + 1) J hβ hδ.le v k‖ - M * ‖lowH (m + 1) zle (v k)‖)]
      have e2 : ∀ k, trH (Nat.le_add_left 1 m) 0 (dsH (m + 1) zle (v k)) ^ 2 ≤
          ‖T1‖ ^ 2 * ‖Lop (m + 1) J hβ hδ.le v k‖ ^ 2 := by
        intro k
        rw [trH_dsH_Lop (hβ := hβ) (hδ := hδ.le) (J := J), ← mul_pow, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (by
          rw [← Real.norm_eq_abs]; exact T1.le_opNorm _) 2
      calc ∑ k, ‖Lop m J hβ hδ.le (fun l => dsH (m + 1) zle (v l)) k‖ ^ 2 +
            ∑ k, trH (Nat.le_add_left 1 m) 0 (dsH (m + 1) zle (v k)) ^ 2
          ≤ ∑ k, (2 * ‖Lop (m + 1) J hβ hδ.le v k‖ ^ 2 +
              2 * M ^ 2 * ‖lowH (m + 1) zle (v k)‖ ^ 2) +
            ∑ k, ‖T1‖ ^ 2 * ‖Lop (m + 1) J hβ hδ.le v k‖ ^ 2 :=
            add_le_add (Finset.sum_le_sum fun k _ => e1 k) (Finset.sum_le_sum fun k _ => e2 k)
        _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
          ring
    have hS' : C * (2 * M ^ 2 * ∑ k, ‖lowH (m + 1) zle (v k)‖ ^ 2) ≤
        C * (2 * M ^ 2 * (C * (P + Q))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU (by positivity)) hC
    have hT1 : 0 ≤ ‖T1‖ ^ 2 := by positivity
    calc ∑ k, ‖v k‖ ^ 2 ≤ ∑ k, (‖wdv (H.toSub (v k)) (CylinderSobolev.idx0 (m + 1 + 1))‖ ^ 2 +
          ‖dsH (m + 1) zle (v k)‖ ^ 2 + ‖dtH (m + 1) zle (v k)‖ ^ 2) :=
          Finset.sum_le_sum fun k _ => norm_sq_le_split (v k)
      _ = ∑ k, ‖wdv (H.toSub (v k)) (CylinderSobolev.idx0 (m + 1 + 1))‖ ^ 2 +
          ∑ k, ‖dsH (m + 1) zle (v k)‖ ^ 2 + ∑ k, ‖dtH (m + 1) zle (v k)‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ C0 * (P + Q) + C * ((2 + ‖T1‖ ^ 2) * P + 2 * M ^ 2 * (C * (P + Q))) + C * P := by
          nlinarith
      _ ≤ _ := by nlinarith [mul_nonneg hC hQ, mul_nonneg hC hP, mul_nonneg hT1 hP,
          mul_nonneg (mul_nonneg hC hT1) hQ]

end Estimate

/-! ## 2. Kernel, closed range, ontoness -/

section Onto

variable {m n : ℕ} {J : Fin n → Fin n → ℝ} {β : ℝ → ℝ} {δ : ℝ}

/-- **`‖v‖ ≤ K (‖L v‖ + |[v]_0|)`** on `(H^{m+1})ⁿ`. -/
theorem norm_le_Lop_trT_full (hJ : IsCxMat J) (hβ : IsCutoff β) (hδ : 0 < δ)
    (h2π : δ < 2 * π) (m : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ v : Fin n → H (m + 1) zle,
      ‖v‖ ≤ K * (‖Lop m J hβ hδ.le v‖ + ‖trT m v‖) := by
  obtain ⟨C, hC, hCv⟩ := neg_estimate_sq_full hJ hβ hδ h2π m
  refine ⟨1 + C * n, by positivity, fun v => ?_⟩
  set S := ‖Lop m J hβ hδ.le v‖ + ‖trT m v‖
  have hS : 0 ≤ S := by positivity
  have h1 : ∑ k, ‖Lop m J hβ hδ.le v k‖ ^ 2 ≤ n * ‖Lop m J hβ hδ.le v‖ ^ 2 := by
    refine (Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _)
      (norm_le_pi_norm (Lop m J hβ hδ.le v) k) 2).trans (le_of_eq ?_)
    simp
  have h2 : ∑ k, trH (Nat.le_add_left 1 m) 0 (v k) ^ 2 ≤ n * ‖trT m v‖ ^ 2 := by
    refine (Finset.sum_le_sum fun k _ => ?_).trans (le_of_eq (by simp : ∑ _k : Fin n,
      ‖trT m v‖ ^ 2 = n * ‖trT m v‖ ^ 2))
    rw [← trT_apply, ← sq_abs, ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (trT m v) k) 2
  have h3 : ‖Lop m J hβ hδ.le v‖ ^ 2 + ‖trT m v‖ ^ 2 ≤ S ^ 2 := by
    nlinarith [norm_nonneg (Lop m J hβ hδ.le v), norm_nonneg (trT m v)]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
  have hk : ‖v k‖ ^ 2 ≤ ∑ l, ‖v l‖ ^ 2 :=
    Finset.single_le_sum (f := fun l => ‖v l‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ k)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h4 : ‖v k‖ ^ 2 ≤ ((1 + C * n) * S) ^ 2 := by
    have := hCv v
    have h5 : C * (∑ k, ‖Lop m J hβ hδ.le v k‖ ^ 2 + ∑ k, trH (Nat.le_add_left 1 m) 0 (v k) ^ 2)
        ≤ C * n * S ^ 2 := by
      calc _ ≤ C * (n * ‖Lop m J hβ hδ.le v‖ ^ 2 + n * ‖trT m v‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC
        _ = C * n * (‖Lop m J hβ hδ.le v‖ ^ 2 + ‖trT m v‖ ^ 2) := by ring
        _ ≤ C * n * S ^ 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
    nlinarith [mul_nonneg (mul_nonneg hC hn) (sq_nonneg S), sq_nonneg S,
      mul_nonneg (mul_nonneg (mul_nonneg hC hn) (mul_nonneg hC hn)) (sq_nonneg S)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h4

/-- **The kernel of `L` is `{c ψ}`**: `L v = 0 ↔ v = [v]_0 ψ`. -/
theorem Lop_eq_zero_iff_full (hJ : IsCxMat J) (hβ : IsCutoff β) (hδ : 0 < δ)
    (h2π : δ < 2 * π) (m : ℕ)
    (v : Fin n → H (m + 1) zle) :
    Lop m J hβ hδ.le v = 0 ↔ v = psiL m hβ hδ (trT m v) := by
  constructor
  · intro hv
    obtain ⟨K, hK, hKv⟩ := norm_le_Lop_trT_full hJ hβ hδ h2π m
    have h := hKv (v - psiL m hβ hδ (trT m v))
    simp only [map_sub, hv, Lop_psiL, trT_psiL, sub_self, norm_zero, add_zero,
      mul_zero] at h
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 h))
  · intro h
    rw [h]
    exact Lop_psiL _

/-- **The range of `L` is closed.** -/
theorem isClosed_range_Lop_full (hJ : IsCxMat J) (hβ : IsCutoff β) (hδ : 0 < δ) (h2π : δ < 2 * π)
    (m : ℕ) : IsClosed (range (Lop (n := n) m J hβ hδ.le)) := by
  obtain ⟨K, hK0, hK⟩ := norm_le_Lop_trT_full (n := n) hJ hβ hδ h2π m
  set N := LinearMap.ker (trT (n := n) m : (Fin n → H (m + 1) zle) →ₗ[ℝ] (Fin n → ℝ))
  have : CompleteSpace N := (ContinuousLinearMap.isClosed_ker (trT (n := n) m)).completeSpace_coe
  set L' := (Lop (n := n) m J hβ hδ.le).comp N.subtypeL
  have hb : ∀ x : N, ‖x‖ ≤ (Real.toNNReal K : ℝ) * ‖L' x‖ := by
    intro x
    have hx : trT m (x : Fin n → H (m + 1) zle) = 0 := x.2
    have := hK x
    rw [hx, norm_zero, add_zero] at this
    rw [Real.coe_toNNReal _ hK0]
    exact this
  have hcl := (L'.antilipschitz_of_bound hb).isClosed_range L'.uniformContinuous
  have heq : range (Lop (n := n) m J hβ hδ.le) = range L' := by
    ext y
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨⟨v - psiL m hβ hδ (trT m v), ?_⟩, ?_⟩
      · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, trT_psiL, sub_self]
      · simp [L', map_sub, Lop_psiL]
    · rintro ⟨x, rfl⟩
      exact ⟨x, rfl⟩
  rw [heq]
  exact hcl

/-- **`L : (H^{m+1})ⁿ → (H^m)ⁿ` is onto**, for `0 < δ < 2π`. -/
theorem Lop_surjective_full (hJ : IsCxMat J) (hβ : IsCutoff β) (hδ : 0 < δ)
    (h2π : δ < 2 * π) (m : ℕ) :
    Surjective (Lop (n := n) m J hβ hδ.le) := by
  have hcl := isClosed_range_Lop_full (n := n) hJ hβ hδ h2π m
  set T : Set (H m zle) := {u | ∃ φ, ∃ hφ : IsTest φ, u = toH m zle hφ}
  have hD : Dense (Set.pi Set.univ fun _ : Fin n => T) :=
    dense_pi Set.univ fun k _ => dense_test m zle
  have hsub : Set.pi Set.univ (fun _ : Fin n => T) ⊆ range (Lop (n := n) m J hβ hδ.le) := by
    intro g hg
    simp only [Set.mem_pi, Set.mem_univ, true_implies, T, Set.mem_ofPred_eq] at hg
    choose φ hφ hgφ using hg
    have : g = fun k => toH m zle (hφ k) := funext hgφ
    rw [this]
    exact test_mem_range_neg hJ hβ hδ m hφ
  have := hD.closure_eq ▸ closure_minimal hsub hcl
  exact fun y => this (mem_univ y)

end Onto

/-! ## 3. The statements -/

section Statements

variable {n : ℕ} {J : Fin n → Fin n → ℝ} {β : ℝ → ℝ} {δ : ℝ}

/-- **`∂̄` on the spaces with growth `e^{δ|s|}`, for `0 < δ < 2π`**, in the picture
`u = e^{δ h} v` (`h(s) = ∫₀^s (1 - 2β)`, `h(0) = 0`; see `dbar_transport`): for `J² = -1` and
every `m`, `L = ∂_s + J ∂_t + δ (1 - 2β(s)) : (H^{m+1})ⁿ → (H^m)ⁿ`

* is onto;
* has kernel `{c ψ : c ∈ ℝⁿ}`, `ψ = e^{-δ h}`, which is `u = c`: the constants;
* satisfies `∑_k ‖v_k‖²_{m+1} ≤ C (∑_k ‖(L v)_k‖²_m + ∑_k [v_k]_0²)`.

This is `cyl_dbar_neg` on the whole range of Memoir Proposition 4.16; the circle modes `≠ 0` are
estimated one at a time (`cyl_gap_modes`). -/
theorem cyl_dbar_neg_full (hJ : IsCxMat J) (hβ : IsCutoff β) (hδ : 0 < δ)
    (h2π : δ < 2 * π) (m : ℕ) :
    Surjective (Lop (n := n) m J hβ hδ.le) ∧
    (∀ v : Fin n → H (m + 1) zle,
      Lop m J hβ hδ.le v = 0 ↔ ∃ c : Fin n → ℝ, v = fun k => c k • negPsiH (m + 1) hβ hδ) ∧
    ∃ C, 0 ≤ C ∧ ∀ v : Fin n → H (m + 1) zle,
      ∑ k, ‖v k‖ ^ 2 ≤ C * (∑ k, ‖Lop m J hβ hδ.le v k‖ ^ 2 +
        ∑ k, trH (Nat.le_add_left 1 m) 0 (v k) ^ 2) := by
  refine ⟨Lop_surjective_full hJ hβ hδ h2π m, fun v => ?_, neg_estimate_sq_full hJ hβ hδ h2π m⟩
  constructor
  · intro h
    exact ⟨trT m v, (Lop_eq_zero_iff_full hJ hβ hδ h2π m v).1 h⟩
  · rintro ⟨c, rfl⟩
    exact Lop_negPsiH c

/-- **Memoir Proposition 4.16, p. 110**, the `a`-free core, for the Memoir's range
`0 < δ < 2π`. After the translation by `R/2` (Memoir §5.8, p. 170) the operator is `∂̄₀` on
`H^{3+m,-δ}(ℝ × S¹)`; in the picture `u = e^{δ h} v` of `cyl_dbar_neg_full`, with `ℝⁿ` in place
of `ℂⁿ` (`J² = -1`, so `n` is the real dimension, `2n` in the Memoir's count), for every `m`:

* `L : (H^{m+1})ⁿ → (H^m)ⁿ` is onto;
* its kernel is `{c ψ}`, of dimension `n`: the constants `u = c`. So `L` is Fredholm of index
  `n`, as stated on p. 170;
* (4.9) in the centred form: with `w = v - [v]_0 ψ` (so `[w]_0 = 0`; this is `u - [u]_0`),
  `(1/C) ‖w‖ ≤ ‖L w‖ ≤ C ‖w‖`.

`memoir_proposition_4_16` is the case `δ < π`. The Memoir states (4.9) on the finite cylinders
`Z_a^*` with the norms (4.7)/(4.8) and `C_m` independent of `a`; that form needs the
`a`-dependent gluing and is not stated here. The spaces are the `v`-spaces `H^m`; the passage to
`u = e^{δh} v` is the pointwise identity `dbar_transport`. -/
theorem memoir_proposition_4_16_full (hJ : IsCxMat J) (hβ : IsCutoff β) (hδ : 0 < δ)
    (h2π : δ < 2 * π) (m : ℕ) :
    Surjective (Lop (n := n) m J hβ hδ.le) ∧
    Module.finrank ℝ (LinearMap.ker
      (Lop (n := n) m J hβ hδ.le : (Fin n → H (m + 1) zle) →ₗ[ℝ] (Fin n → H m zle))) = n ∧
    ∃ C, 0 < C ∧ ∀ v : Fin n → H (m + 1) zle,
      trT m (v - psiL m hβ hδ (trT m v)) = 0 ∧
      1 / C * ‖v - psiL m hβ hδ (trT m v)‖ ≤ ‖Lop m J hβ hδ.le (v - psiL m hβ hδ (trT m v))‖ ∧
      ‖Lop m J hβ hδ.le (v - psiL m hβ hδ (trT m v))‖ ≤ C * ‖v - psiL m hβ hδ (trT m v)‖ := by
  refine ⟨Lop_surjective_full hJ hβ hδ h2π m, ?_, ?_⟩
  · have hker : LinearMap.ker
        (Lop (n := n) m J hβ hδ.le : (Fin n → H (m + 1) zle) →ₗ[ℝ] (Fin n → H m zle)) =
        LinearMap.range (psiL (n := n) m hβ hδ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → H (m + 1) zle)) := by
      ext v
      simp only [LinearMap.mem_ker, LinearMap.mem_range, ContinuousLinearMap.coe_coe]
      constructor
      · intro h
        exact ⟨trT m v, ((Lop_eq_zero_iff_full hJ hβ hδ h2π m v).1 h).symm⟩
      · rintro ⟨c, rfl⟩
        exact Lop_psiL c
    rw [hker, LinearMap.finrank_range_of_inj (by exact psiL_injective), Module.finrank_fin_fun]
  · obtain ⟨K, hK0, hK⟩ := norm_le_Lop_trT_full (n := n) hJ hβ hδ h2π m
    set Lm := Lop (n := n) m J hβ hδ.le
    refine ⟨K + ‖Lm‖ + 1, by positivity, fun v => ?_⟩
    have ht : trT m (v - psiL m hβ hδ (trT m v)) = 0 := by rw [map_sub, trT_psiL, sub_self]
    refine ⟨ht, ?_, ?_⟩
    · have h := hK (v - psiL m hβ hδ (trT m v))
      rw [ht, norm_zero, add_zero] at h
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg (Lm (v - psiL m hβ hδ (trT m v))), norm_nonneg Lm]
    · refine (Lm.le_opNorm _).trans (mul_le_mul_of_nonneg_right (by linarith)
        (norm_nonneg _))

/-- The hypotheses are satisfiable with `δ` beyond `π`: `J = Jstd`, `β = stdCutoff`, `δ = 4`,
and `π < 4 < 2π`. -/
theorem memoir_proposition_4_16_full_hyps : IsCxMat Jstd ∧ IsCutoff stdCutoff ∧ (0 : ℝ) < 4 ∧
    π < 4 ∧ (4 : ℝ) < 2 * π :=
  ⟨isCxMat_Jstd, isCutoff_stdCutoff, by norm_num, Real.pi_lt_four, by linarith [Real.pi_gt_three]⟩

end Statements

end GWMemoir.NeckNeg
