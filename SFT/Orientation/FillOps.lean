import SFT.Fredholm.GluedFamily
import SFT.Orientation.FillPath

/-!
# The linearized operators of a surface with necks and the change of the values

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4–4.5; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, §3.1; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §11.

`Necks` patches the operator `D` of a surface with families `L_n(p)` in the necks: `D + ∑_n η'_n (L_n(p) - L_n(p₀)) ρ_n`. In the necks of a filled section `L_n(p)` is asymptotic to `(1 + q_n(p))(L_n(p₀) + N_n(p))`, `q_n(p)` the change of the values and `N_n(p)` of order zero.

* **`Necks.tendsto_op_fillLim`**: then the patched operator is asymptotic to `(1 + ∑_n Q_n)(D + ∑_n A_n)`, `Q_n = η'_n q_n ρ'_n`, `A_n = η'_n N_n ρ_n`.
* `Necks.tendsto_op_fillLim_add`: the same after a compact operator is added to `D`.
* `Necks.change_idem`, `Necks.change_ne`: `Q_n` is a projection, and `Q_n A_k = 0` for `n ≠ k`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Polyfold Topology Filter SFT.Fredholm SFT.Orientation

noncomputable section

namespace SFT.Fredholm

variable {P : Type*} [TopologicalSpace P] {E F : ScBanach} {𝒩 : Type*} [Fintype 𝒩] [DecidableEq 𝒩] (H : Necks P E F 𝒩) (D : ScOperator E F) (p₀ : P) (m : ℕ)

namespace Necks

omit [Fintype 𝒩] [DecidableEq 𝒩] in
/-- `Q_n = η'_n q ρ'_n` is a projection if `q` is one and sees only the part of the neck where `ρ'_n η'_n = 1`. -/
theorem change_idem {n : 𝒩} {q : H.Y n m →L[ℝ] H.Y n m} (hi : ∀ y, q (q y) = q y) (hr : ∀ y, q (H.ρ' n m (H.η' n m y)) = q y) (y : F m) :
    ((H.η' n m).comp (q.comp (H.ρ' n m))) (((H.η' n m).comp (q.comp (H.ρ' n m))) y) = ((H.η' n m).comp (q.comp (H.ρ' n m))) y := by
  change H.η' n m (q (H.ρ' n m (H.η' n m (q (H.ρ' n m y))))) = H.η' n m (q (H.ρ' n m y))
  rw [hr, hi]

omit [Fintype 𝒩] [DecidableEq 𝒩] in
/-- Different necks do not see each other. -/
theorem change_ne {n k : 𝒩} (h : n ≠ k) (q : H.Y n m →L[ℝ] H.Y n m) (N : H.X k m →L[ℝ] H.Y k m) (v : E m) :
    ((H.η' n m).comp (q.comp (H.ρ' n m))) (((H.η' k m).comp (N.comp (H.ρ k m))) v) = 0 := by
  change H.η' n m (q (H.ρ' n m (H.η' k m (N (H.ρ k m v))))) = 0
  rw [H.disj' n k h, map_zero, map_zero]

/-- **The patched operator is asymptotic to `(1 + ∑_n Q_n)(D + ∑_n A_n)`.** -/
theorem tendsto_op_fillLim {l : Filter P} {N : ∀ n, P → H.X n m →L[ℝ] H.Y n m} {q : ∀ n, P → H.Y n m →L[ℝ] H.Y n m}
    (hL : ∀ n, Tendsto (fun p => ‖H.L n p m - (ContinuousLinearMap.id ℝ (H.Y n m) + q n p).comp (H.L n p₀ m + N n p)‖) l (𝓝 0))
    (hr : ∀ n, IsCompactOperator ((H.ρ' n m).comp (D m) - (H.L n p₀ m).comp (H.ρ n m))) (hb : ∀ n, ∃ C : ℝ, ∀ᶠ p in l, ‖q n p‖ ≤ C) (hq : ∀ n y, Tendsto (fun p => q n p y) l (𝓝 0))
    (hs : ∀ n, ∀ᶠ p in l, ∀ y, q n p (H.ρ' n m (H.η' n m y)) = q n p y) :
    Tendsto (fun p => ‖H.op D p₀ p m - fillLim (D m) (fun n => (H.η' n m).comp ((N n p).comp (H.ρ n m))) fun n => (H.η' n m).comp ((q n p).comp (H.ρ' n m))‖) l (𝓝 0) := by
  set c : ∀ n, E m →L[ℝ] H.Y n m := fun n => (H.ρ' n m).comp (D m) - (H.L n p₀ m).comp (H.ρ n m)
  set r : ∀ n, P → H.X n m →L[ℝ] H.Y n m := fun n p => H.L n p m - (ContinuousLinearMap.id ℝ (H.Y n m) + q n p).comp (H.L n p₀ m + N n p)
  have t1 : Tendsto (fun p => ∑ n, (‖H.η' n m‖ * (‖r n p‖ * ‖H.ρ n m‖) + ‖H.η' n m‖ * ‖(q n p).comp (c n)‖)) l (𝓝 0) := by
    have := tendsto_finsetSum Finset.univ fun n _ => (((hL n).mul_const ‖H.ρ n m‖).const_mul ‖H.η' n m‖).add ((tendsto_comp_compact_left (hb n).choose_spec (hq n) (hr n)).const_mul ‖H.η' n m‖)
    simpa only [mul_zero, zero_mul, add_zero, Finset.sum_const_zero] using this
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ t1
  filter_upwards [eventually_all.2 hs] with p hp
  have e : H.op D p₀ p m - fillLim (D m) (fun n => (H.η' n m).comp ((N n p).comp (H.ρ n m))) (fun n => (H.η' n m).comp ((q n p).comp (H.ρ' n m))) =
      ∑ n, ((H.η' n m).comp ((r n p).comp (H.ρ n m)) - (H.η' n m).comp ((q n p).comp (c n))) := ContinuousLinearMap.ext fun v => by
    have e1 : H.op D p₀ p m v = D m v + ∑ n, H.η' n m (H.L n p m (H.ρ n m v) - H.L n p₀ m (H.ρ n m v)) := op_apply H D p₀ m p v
    have e2 : ∀ n, ((H.η' n m).comp ((q n p).comp (H.ρ' n m))) (D m v + ∑ k, ((H.η' k m).comp ((N k p).comp (H.ρ k m))) v) = H.η' n m (q n p (H.ρ' n m (D m v))) + H.η' n m (q n p (N n p (H.ρ n m v))) := fun n => by
      rw [map_add, map_sum, Finset.sum_eq_single n (fun k _ hk => H.change_ne m hk.symm _ _ v) fun h => absurd (Finset.mem_univ n) h]
      change H.η' n m (q n p (H.ρ' n m (D m v))) + H.η' n m (q n p (H.ρ' n m (H.η' n m (N n p (H.ρ n m v))))) = _
      rw [hp n]
    have e3 : ∀ n, ((H.η' n m).comp ((r n p).comp (H.ρ n m)) - (H.η' n m).comp ((q n p).comp (c n))) v = H.η' n m (H.L n p m (H.ρ n m v) - H.L n p₀ m (H.ρ n m v)) - H.η' n m (N n p (H.ρ n m v)) -
        (H.η' n m (q n p (H.ρ' n m (D m v))) + H.η' n m (q n p (N n p (H.ρ n m v)))) := fun n => by
      change H.η' n m (H.L n p m (H.ρ n m v) - ((H.L n p₀ m (H.ρ n m v) + N n p (H.ρ n m v)) + q n p (H.L n p₀ m (H.ρ n m v) + N n p (H.ρ n m v)))) - H.η' n m (q n p (H.ρ' n m (D m v) - H.L n p₀ m (H.ρ n m v))) = _
      simp only [map_sub, map_add]; abel
    rw [_root_.sub_apply, fillLim_apply, e1, _root_.sum_apply]
    simp only [e2, e3, Finset.sum_sub_distrib]
    change _ - (D m v + ∑ n, H.η' n m (N n p (H.ρ n m v)) + _) = _
    abel
  rw [e]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => (norm_sub_le _ _).trans (add_le_add ?_ (ContinuousLinearMap.opNorm_comp_le _ _)))
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))

/-- **The same for `D + Z`** with a compact operator `Z`. -/
theorem tendsto_op_fillLim_add {l : Filter P} {N : ∀ n, P → H.X n m →L[ℝ] H.Y n m} {q : ∀ n, P → H.Y n m →L[ℝ] H.Y n m}
    (hL : ∀ n, Tendsto (fun p => ‖H.L n p m - (ContinuousLinearMap.id ℝ (H.Y n m) + q n p).comp (H.L n p₀ m + N n p)‖) l (𝓝 0))
    (hr : ∀ n, IsCompactOperator ((H.ρ' n m).comp (D m) - (H.L n p₀ m).comp (H.ρ n m))) (hb : ∀ n, ∃ C : ℝ, ∀ᶠ p in l, ‖q n p‖ ≤ C) (hq : ∀ n y, Tendsto (fun p => q n p y) l (𝓝 0))
    (hs : ∀ n, ∀ᶠ p in l, ∀ y, q n p (H.ρ' n m (H.η' n m y)) = q n p y) {Z : E m →L[ℝ] F m} (hZ : IsCompactOperator Z) :
    Tendsto (fun p => ‖H.op D p₀ p m + Z - fillLim (D m + Z) (fun n => (H.η' n m).comp ((N n p).comp (H.ρ n m))) fun n => (H.η' n m).comp ((q n p).comp (H.ρ' n m))‖) l (𝓝 0) := by
  have t1 := (H.tendsto_op_fillLim D p₀ m hL hr hb hq hs).add (tendsto_finsetSum Finset.univ fun n _ => (tendsto_comp_compact_left (L := (H.ρ' n m).comp Z) (hb n).choose_spec (hq n) (hZ.clm_comp (H.ρ' n m))).const_mul ‖H.η' n m‖)
  simp only [mul_zero, Finset.sum_const_zero, add_zero] at t1
  refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) t1
  have e : H.op D p₀ p m + Z - fillLim (D m + Z) (fun n => (H.η' n m).comp ((N n p).comp (H.ρ n m))) (fun n => (H.η' n m).comp ((q n p).comp (H.ρ' n m))) =
      (H.op D p₀ p m - fillLim (D m) (fun n => (H.η' n m).comp ((N n p).comp (H.ρ n m))) fun n => (H.η' n m).comp ((q n p).comp (H.ρ' n m))) - ∑ n, (H.η' n m).comp ((q n p).comp ((H.ρ' n m).comp Z)) := ContinuousLinearMap.ext fun v => by
    change H.op D p₀ p m v + Z v - fillLim (D m + Z) _ _ v = H.op D p₀ p m v - fillLim (D m) _ _ v - (∑ n, (H.η' n m).comp ((q n p).comp ((H.ρ' n m).comp Z))) v
    rw [fillLim_apply, fillLim_apply, _root_.add_apply, _root_.sum_apply]
    have e1 : ∀ n, ((H.η' n m).comp ((q n p).comp (H.ρ' n m))) (D m v + Z v + ∑ k, ((H.η' k m).comp ((N k p).comp (H.ρ k m))) v) =
        ((H.η' n m).comp ((q n p).comp (H.ρ' n m))) (D m v + ∑ k, ((H.η' k m).comp ((N k p).comp (H.ρ k m))) v) + ((H.η' n m).comp ((q n p).comp ((H.ρ' n m).comp Z))) v := fun n => by
      rw [add_right_comm, map_add]; rfl
    simp only [e1, Finset.sum_add_distrib]
    abel
  rw [e]
  exact (norm_sub_le _ _).trans (add_le_add_right ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ContinuousLinearMap.opNorm_comp_le _ _)) _)

end Necks

end SFT.Fredholm
