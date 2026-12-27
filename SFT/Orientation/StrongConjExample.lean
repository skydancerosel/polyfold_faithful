import SFT.Orientation.StrongConj
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# Rotations of the circle: an example for the conjugation by strongly continuous families

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §15.4: the rotations of the domain act on the spaces of sections continuously for every fixed section, but not in the operator norm.

* `rotL2 p`: the rotation `(rot_p u)(t) = u(t + p)` of `L²(ℝ/ℤ)`, an isomorphism.
* `continuous_rotL2`: `p ↦ rot_p u` is continuous for every `u`; **`not_continuousAt_rotL2`**: `p ↦ rot_p` is not continuous in the operator norm at any point.
* `rankOnePert e e'`: the Fredholm operator `u ↦ u + ⟨e, u⟩ e'`. The rotation conjugates it to `rankOnePert (rot_p e) (rot_p e')`, which is continuous in the norm in `p`.
* **`isOrn_rotL2`**: the rotated orientations are an orientation along this family. This follows from `IsOrn.conj_strong`; the hypotheses of `IsOrn.conj_family` do not hold here.
* **`isOrn_glue_rotL2`**: the same for gluing, by `IsOrn.glue_strong`, with operators which are conjugate only up to compact operators.
* `ker_rankOnePert`: for `‖e‖ = 1` the operator `rankOnePert e (-e)` has the kernel `ℝ e`, so it is not an isomorphism.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open MeasureTheory Polyfold Topology Filter SFT.Fredholm
open scoped ENNReal

noncomputable section

namespace SFT.Orientation

/-- The circle `ℝ/ℤ`. -/
abbrev Loop1 : Type := AddCircle (1 : ℝ)

/-- `L²(ℝ/ℤ)`. -/
abbrev L2Loop : Type := Lp ℝ 2 (volume : Measure Loop1)

/-- The rotation `t ↦ t + p`. -/
def rotMap (p : Loop1) : C(Loop1, Loop1) := ⟨fun t => t + p, continuous_id.add continuous_const⟩

theorem measurePreserving_rotMap (p : Loop1) : MeasurePreserving (rotMap p) (volume : Measure Loop1) volume := measurePreserving_add_right volume p

theorem continuous_rotMap : Continuous rotMap := (ContinuousMap.curry ⟨fun q : Loop1 × Loop1 => q.2 + q.1, continuous_snd.add continuous_fst⟩).continuous

/-- The rotation of functions, `(rot_p u)(t) = u(t + p)`. -/
def rotFun (p : Loop1) (u : L2Loop) : L2Loop := Lp.compMeasurePreserving (rotMap p) (measurePreserving_rotMap p) u

theorem rotFun_ae (p : Loop1) (u : L2Loop) : rotFun p u =ᵐ[volume] fun t => u (t + p) := Lp.coeFn_compMeasurePreserving u (measurePreserving_rotMap p)

theorem rotFun_rotFun {p p' : Loop1} (h : p + p' = 0) (u : L2Loop) : rotFun p (rotFun p' u) = u := by
  refine Lp.ext ?_
  have h1 := (measurePreserving_rotMap p).quasiMeasurePreserving.ae_eq_comp (rotFun_ae p' u)
  filter_upwards [rotFun_ae p (rotFun p' u), h1] with t a b
  have b' : rotFun p' u (t + p) = u (t + p + p') := b
  rw [a, b', add_assoc, h, add_zero]

/-- **The rotation as an isometric isomorphism of `L²(ℝ/ℤ)`.** -/
def rotL2 (p : Loop1) : L2Loop ≃ₗᵢ[ℝ] L2Loop where
  toFun := rotFun p
  invFun := rotFun (-p)
  map_add' := (Lp.compMeasurePreservingₗᵢ ℝ (rotMap p) (measurePreserving_rotMap p)).map_add
  map_smul' := (Lp.compMeasurePreservingₗᵢ ℝ (rotMap p) (measurePreserving_rotMap p)).map_smul
  left_inv := rotFun_rotFun (neg_add_cancel p)
  right_inv := rotFun_rotFun (add_neg_cancel p)
  norm_map' := (Lp.compMeasurePreservingₗᵢ ℝ (rotMap p) (measurePreserving_rotMap p)).norm_map

/-- **The rotations are strongly continuous.** -/
theorem continuous_rotL2 (u : L2Loop) : Continuous fun p => rotL2 p u := Continuous.compMeasurePreservingLp continuous_const continuous_rotMap measurePreserving_rotMap (by norm_num)

theorem continuous_rotL2_symm (u : L2Loop) : Continuous fun p => (rotL2 p).symm u := (continuous_rotL2 u).comp continuous_neg

/-- The function `cos 2πnt`. -/
def cosLoop (n : ℤ) : C(Loop1, ℝ) := ⟨fun t => (fourier n t : ℂ).re, Complex.continuous_re.comp (fourier n).continuous⟩

/-- `cos 2πnt` in `L²(ℝ/ℤ)`. -/
def cosL2 (n : ℤ) : L2Loop := ContinuousMap.toLp 2 volume ℝ (cosLoop n)

theorem cosL2_ne_zero (n : ℤ) : cosL2 n ≠ 0 := fun h => by
  have h1 : cosLoop n = 0 := ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) (volume : Measure Loop1) (h.trans (map_zero _).symm)
  have h2 : (fourier n (0 : Loop1) : ℂ).re = 0 := DFunLike.congr_fun h1 (0 : Loop1)
  rw [fourier_eval_zero, Complex.one_re] at h2
  exact one_ne_zero h2

/-- The rotation by half a period changes the sign of `cos 2πnt`. -/
theorem rotL2_cosL2 {n : ℤ} (hn : n ≠ 0) : rotL2 (((1 : ℝ) / 2 / n : ℝ) : Loop1) (cosL2 n) = -cosL2 n := by
  refine Lp.ext ?_
  set p : Loop1 := (((1 : ℝ) / 2 / n : ℝ) : Loop1)
  have a0 : cosL2 n =ᵐ[volume] cosLoop n := ContinuousMap.coeFn_toLp volume (cosLoop n)
  have a1 := (measurePreserving_rotMap p).quasiMeasurePreserving.ae_eq_comp a0
  filter_upwards [rotFun_ae p (cosL2 n), a0, a1, Lp.coeFn_neg (cosL2 n)] with t b0 b1 b2 b3
  have b2' : cosL2 n (t + p) = cosLoop n (t + p) := b2
  have b0' : rotL2 p (cosL2 n) t = cosL2 n (t + p) := b0
  rw [b0', b2', b3, Pi.neg_apply, b1]
  change (fourier n (t + p) : ℂ).re = -(fourier n t : ℂ).re
  rw [fourier_add_half_inv_index hn one_pos, Complex.neg_re]

/-- The operator `rot_p`, as a continuous linear map. -/
def rotCLM (p : Loop1) : L2Loop →L[ℝ] L2Loop := ((rotL2 p).toContinuousLinearEquiv : L2Loop →L[ℝ] L2Loop)

theorem norm_rotCLM_le (p : Loop1) : ‖rotCLM p‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
  rw [one_mul]; exact ((rotL2 p).norm_map u).le

theorem norm_rotL2_symm_le (p : Loop1) : ‖((rotL2 p).toContinuousLinearEquiv.symm : L2Loop →L[ℝ] L2Loop)‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
  rw [one_mul]; exact ((rotL2 p).symm.norm_map u).le

/-- Near every rotation there are rotations at distance at least `2` in the operator norm. -/
theorem two_le_norm_rotCLM_sub (q : Loop1) {n : ℤ} (hn : n ≠ 0) : 2 ≤ ‖rotCLM (q + (((1 : ℝ) / 2 / n : ℝ) : Loop1)) - rotCLM q‖ := by
  set p : Loop1 := (((1 : ℝ) / 2 / n : ℝ) : Loop1)
  have h1 : rotL2 (q + p) (cosL2 n) = rotL2 q (rotL2 p (cosL2 n)) := by
    refine Lp.ext ?_
    have a := (measurePreserving_rotMap q).quasiMeasurePreserving.ae_eq_comp (rotFun_ae p (cosL2 n))
    filter_upwards [rotFun_ae (q + p) (cosL2 n), rotFun_ae q (rotFun p (cosL2 n)), a] with t b1 b2 b3
    have b3' : rotFun p (cosL2 n) (t + q) = cosL2 n (t + q + p) := b3
    exact b1.trans ((congrArg (cosL2 n) (add_assoc t q p).symm).trans (b3'.symm.trans b2.symm))
  have h2 : (rotCLM (q + p) - rotCLM q) (cosL2 n) = (-2 : ℝ) • rotL2 q (cosL2 n) := by
    change rotL2 (q + p) (cosL2 n) - rotL2 q (cosL2 n) = _
    rw [h1, rotL2_cosL2 hn, map_neg, neg_smul, two_smul]; abel
  have h3 := (rotCLM (q + p) - rotCLM q).le_opNorm (cosL2 n)
  rw [h2, norm_smul, (rotL2 q).norm_map, norm_neg, Real.norm_of_nonneg zero_le_two] at h3
  exact le_of_mul_le_mul_right h3 (norm_pos_iff.2 (cosL2_ne_zero n))

/-- **The rotations are not continuous in the operator norm**, at any point. -/
theorem not_continuousAt_rotL2 (q : Loop1) : ¬ ContinuousAt rotCLM q := fun h => by
  have l1 : Tendsto (fun n : ℕ => (1 : ℝ) / 2 / ((n + 1 : ℕ) : ℤ)) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := (1 : ℝ) / 2)).div_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
    refine this.congr fun n => ?_
    rw [Int.cast_natCast]; rfl
  have l2 : Tendsto (fun n : ℕ => q + (((1 : ℝ) / 2 / ((n + 1 : ℕ) : ℤ) : ℝ) : Loop1)) atTop (𝓝 q) := by
    have a : Tendsto (fun x : ℝ => q + (x : Loop1)) (𝓝 0) (𝓝 (q + ((0 : ℝ) : Loop1))) := (continuous_const.add (AddCircle.continuous_mk' (1 : ℝ))).tendsto 0
    rw [AddCircle.coe_zero, add_zero] at a
    exact a.comp l1
  have l3 := tendsto_iff_norm_sub_tendsto_zero.1 (h.tendsto.comp l2)
  obtain ⟨n, hn⟩ := (l3.eventually (gt_mem_nhds two_pos)).exists
  exact absurd (two_le_norm_rotCLM_sub q (n := ((n + 1 : ℕ) : ℤ)) (by exact_mod_cast n.succ_ne_zero)) (not_le.2 hn)

/-! ## A Fredholm operator and its rotations -/

/-- The operator `u ↦ ⟨e, u⟩ e'`. -/
def rankOneL (e e' : L2Loop) : L2Loop →L[ℝ] L2Loop := (innerSL ℝ e).smulRight e'

theorem isCompactOperator_rankOneL (e e' : L2Loop) : IsCompactOperator (rankOneL e e') := by
  have h1 : IsCompactOperator (ContinuousLinearMap.toSpanSingleton ℝ e' : ℝ →L[ℝ] L2Loop) := isCompactOperator_of_locallyCompactSpace_rng (ContinuousLinearMap.toSpanSingleton ℝ e' : ℝ →L[ℝ] L2Loop)
  exact h1.comp_clm (innerSL ℝ e : L2Loop →L[ℝ] ℝ)

/-- **The Fredholm operator `u ↦ u + ⟨e, u⟩ e'`.** -/
def rankOnePert (e e' : L2Loop) : FredholmOp L2Loop L2Loop := ⟨1 + rankOneL e e', isFredholm_one_add (isCompactOperator_rankOneL e e')⟩

theorem rankOnePert_apply (e e' u : L2Loop) : (rankOnePert e e').1 u = u + inner ℝ e u • e' := rfl

theorem continuous_rankOnePert : Continuous fun x : L2Loop × L2Loop => rankOnePert x.1 x.2 := by
  refine Continuous.subtype_mk (continuous_const.add ?_) _
  exact (ContinuousLinearMap.smulRightL ℝ L2Loop L2Loop).continuous₂.comp (((innerSL ℝ).continuous.comp continuous_fst).prodMk continuous_snd)

/-- For `‖e‖ = 1` the operator `u ↦ u - ⟨e, u⟩ e` has the kernel `ℝ e`. -/
theorem ker_rankOnePert {e : L2Loop} (he : ‖e‖ = 1) (u : L2Loop) : (rankOnePert e (-e)).1 u = 0 ↔ ∃ x : ℝ, u = x • e := by
  rw [rankOnePert_apply, smul_neg, ← sub_eq_add_neg, sub_eq_zero]
  refine ⟨fun h => ⟨_, h⟩, ?_⟩
  rintro ⟨x, rfl⟩
  rw [inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one]

/-- The rotation conjugates `rankOnePert e e'` to `rankOnePert (rot_p e) (rot_p e')`. -/
theorem rotL2_rankOnePert (e e' : L2Loop) (p : Loop1) (u : L2Loop) :
    (rankOnePert (rotL2 p e) (rotL2 p e')).1 ((rotL2 p).toContinuousLinearEquiv u) = (rotL2 p).toContinuousLinearEquiv ((rankOnePert e e').1 u) := by
  change rotL2 p u + inner ℝ (rotL2 p e) (rotL2 p u) • rotL2 p e' = rotL2 p (u + inner ℝ e u • e')
  rw [map_add, map_smul, (rotL2 p).inner_map_map]

/-- **The rotated orientations are an orientation along the rotated operators.** The operators `rankOnePert (rot_p e) (rot_p e')` are continuous in the norm in `p`, the isomorphisms `rot_p` are continuous only strongly (`not_continuousAt_rotL2`). -/
theorem isOrn_rotL2 (e e' : L2Loop) (o : Or (rankOnePert e e')) :
    IsOrn (fun p => rankOnePert (rotL2 p e) (rotL2 p e')) fun p => conjOr (rotL2 p).toContinuousLinearEquiv (rotL2 p).toContinuousLinearEquiv (rotL2_rankOnePert e e' p) o :=
  IsOrn.conj_strong (T := fun _ : Loop1 => rankOnePert e e') (A := fun p => (rotL2 p).toContinuousLinearEquiv) (Γ := fun p => (rotL2 p).toContinuousLinearEquiv) continuous_const
    (continuous_rankOnePert.comp ((continuous_rotL2 e).prodMk (continuous_rotL2 e'))) continuous_rotL2 (fun _ => ⟨1, Eventually.of_forall norm_rotCLM_le⟩) continuous_rotL2_symm (rotL2_rankOnePert e e') (isOrn_const o)

/-- The compact operators `S_p rot_p - rot_p T`, for `T = rankOnePert e₀ e₀'` and `S_p = rankOnePert (rot_p e) (rot_p e')`. -/
theorem rankOnePert_sub (e₀ e₀' e e' : L2Loop) (p : Loop1) :
    (rankOnePert (rotL2 p e) (rotL2 p e')).1 ∘L ((rotL2 p).toContinuousLinearEquiv : L2Loop →L[ℝ] L2Loop) - ((rotL2 p).toContinuousLinearEquiv : L2Loop →L[ℝ] L2Loop) ∘L (rankOnePert e₀ e₀').1 = rankOneL e (rotL2 p e') - rankOneL e₀ (rotL2 p e₀') :=
  ContinuousLinearMap.ext fun u => by
    change (rotL2 p u + inner ℝ (rotL2 p e) (rotL2 p u) • rotL2 p e') - rotL2 p (u + inner ℝ e₀ u • e₀') = inner ℝ e u • rotL2 p e' - inner ℝ e₀ u • rotL2 p e₀'
    rw [map_add, map_smul, (rotL2 p).inner_map_map, add_sub_add_left_eq_sub]

theorem continuous_rankOneL (a b : L2Loop) : Continuous fun p => rankOneL a (rotL2 p b) := (ContinuousLinearMap.smulRightL ℝ L2Loop L2Loop (innerSL ℝ a)).continuous.comp (continuous_rotL2 b)

theorem near_rankOnePert (e₀ e₀' e e' : L2Loop) (p : Loop1) : Near (rotL2 p).toContinuousLinearEquiv (rotL2 p).toContinuousLinearEquiv (rankOnePert e₀ e₀') (rankOnePert (rotL2 p e) (rotL2 p e')) :=
  near_of_isCompact ((congrArg (fun L : L2Loop →L[ℝ] L2Loop => IsCompactOperator L) (rankOnePert_sub e₀ e₀' e e' p)).mpr ((isCompactOperator_rankOneL e (rotL2 p e')).sub (isCompactOperator_rankOneL e₀ (rotL2 p e₀'))))

/-- **Gluing with the rotations**: an orientation of `rankOnePert e₀ e₀'`, for example of the identity (`e₀ = 0`), is glued to an orientation along `rankOnePert (rot_p e) (rot_p e')`, for all `e`, `e'`. The two operators are conjugate by `rot_p` only up to compact operators. -/
theorem isOrn_glue_rotL2 (e₀ e₀' e e' : L2Loop) (o : Or (rankOnePert e₀ e₀')) : IsOrn (fun p => rankOnePert (rotL2 p e) (rotL2 p e')) fun p => glue (near_rankOnePert e₀ e₀' e e' p) o := by
  refine IsOrn.glue_strong (T := fun _ : Loop1 => rankOnePert e₀ e₀') (A := fun p => (rotL2 p).toContinuousLinearEquiv) (Γ := fun p => (rotL2 p).toContinuousLinearEquiv) continuous_const
    (continuous_rankOnePert.comp ((continuous_rotL2 e).prodMk (continuous_rotL2 e'))) continuous_rotL2 (fun _ => ⟨1, Eventually.of_forall norm_rotCLM_le⟩) continuous_rotL2_symm (fun _ => ⟨1, Eventually.of_forall norm_rotL2_symm_le⟩) ?_ (near_rankOnePert e₀ e₀' e e') (isOrn_const o)
  exact ((continuous_rankOneL e e').sub (continuous_rankOneL e₀ e₀')).congr fun p => (rankOnePert_sub e₀ e₀' e e' p).symm

end SFT.Orientation
