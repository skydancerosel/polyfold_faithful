import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Towers of directional derivatives

Fish–Hofer, *Lectures on Polyfold Constructions in Symplectic Field Theory*, Notes II, Appendix C.1
(the smoothness of `h ↦ f(t, h)` in weighted Sobolev spaces, there cited to Eliasson).  This file
contains the calculus which turns estimates into smoothness.

`Tower n f`, for a map `f : X → Y` between normed spaces, is defined by induction:

* `Tower 0 f`: `f` is Lipschitz on every ball (`LipBall f`);
* `Tower (n + 1) f`: `f` is Lipschitz on every ball and has a directional derivative
  `g (x, h) = d/dθ f(x + θ h)` at `θ = 0`, linear in `h`, with `Tower n g` on `X × X`.

Main results:

* `Tower.contDiff`: `Tower n f` implies that `f` is `C^n` in the sense of Fréchet.
* `Tower.descend`: a map on a quotient has a tower if its pull-back has one.  No linear section of
  the projection is needed.
* `Tower.clm_comp`, `Tower.comp_clm`: composition with continuous linear maps; `Tower.add`,
  `Tower.sum`, `Tower.bilin`: sums and products.

The point is that for the composition operators `(p, h) ↦ Ψ(p, t, h)` the directional derivative is
again a composition operator, so that a tower only asks for one estimate, for all `Ψ` at once.
-/

set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace SFT.Orbit

variable {X X' Y Y' Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X']
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-! ## 1. Definitions -/

/-- `f` is Lipschitz on every ball. -/
def LipBall (f : X → Y) : Prop :=
  ∀ R : ℝ, ∃ C, 0 ≤ C ∧ ∀ x y : X, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖f x - f y‖ ≤ C * ‖x - y‖

/-- `g (x, h)` is the derivative of `f` at `x` in the direction `h`, and it is linear in `h`. -/
structure IsDirDeriv (f : X → Y) (g : X × X → Y) : Prop where
  linear : ∀ x, IsLinearMap ℝ fun h => g (x, h)
  deriv : ∀ x h, HasDerivAt (fun θ : ℝ => f (x + θ • h)) (g (x, h)) 0

/-- `n` iterated directional derivatives, all of them Lipschitz on balls. -/
def Tower : ℕ → ∀ {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y], (X → Y) → Prop
  | 0, _, _, _, _, _, _, f => LipBall f
  | n + 1, X, Y, _, _, _, _, f => LipBall f ∧ ∃ g : X × X → Y, IsDirDeriv f g ∧ Tower n g

lemma Tower.lip : ∀ {n : ℕ} {f : X → Y}, Tower n f → LipBall f
  | 0, _, h => h
  | _ + 1, _, h => h.1

lemma LipBall.continuous {f : X → Y} (hf : LipBall f) : Continuous f := by
  rw [Metric.continuous_iff]
  intro u ε hε
  obtain ⟨C, hC0, hC⟩ := hf (‖u‖ + 1)
  refine ⟨min 1 (ε / (C + 1)), by positivity, fun v hv => ?_⟩
  have hv1 : dist v u < 1 := lt_of_lt_of_le hv (min_le_left _ _)
  have hv2 : dist v u < ε / (C + 1) := lt_of_lt_of_le hv (min_le_right _ _)
  rw [dist_eq_norm] at hv1 hv2 ⊢
  have hvn : ‖v‖ ≤ ‖u‖ + 1 := by linarith [norm_le_insert' v u]
  calc ‖f v - f u‖ ≤ C * ‖v - u‖ := hC v u hvn (by linarith)
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hv2.le hC0
    _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith

lemma LipBall.comp_clm {f : X → Y} (hf : LipBall f) (A : X' →L[ℝ] X) :
    LipBall fun x => f (A x) := by
  intro R
  obtain ⟨C, hC0, hC⟩ := hf (‖A‖ * R)
  refine ⟨C * ‖A‖, by positivity, fun x y hx hy => ?_⟩
  refine (hC _ _ ((A.le_opNorm x).trans (by gcongr)) ((A.le_opNorm y).trans (by gcongr))).trans ?_
  rw [← map_sub, mul_assoc]
  exact mul_le_mul_of_nonneg_left (A.le_opNorm _) hC0

lemma LipBall.clm_comp {f : X → Y} (hf : LipBall f) (B : Y →L[ℝ] Y') :
    LipBall fun x => B (f x) := by
  intro R
  obtain ⟨C, hC0, hC⟩ := hf R
  refine ⟨‖B‖ * C, by positivity, fun x y hx hy => ?_⟩
  rw [← map_sub, mul_assoc]
  exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC x y hx hy) (norm_nonneg _))

/-- Precomposition with a continuous linear map. -/
theorem Tower.comp_clm : ∀ {n : ℕ} {X X' Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y}, Tower n f → ∀ A : X' →L[ℝ] X, Tower n fun x => f (A x)
  | 0, _, _, _, _, _, _, _, _, _, _, h, A => LipBall.comp_clm h A
  | n + 1, _, _, _, _, _, _, _, _, _, f, h, A => by
    obtain ⟨h0, g, hg, hT⟩ := h
    refine ⟨h0.comp_clm A, fun z => g (A z.1, A z.2), ⟨fun x => ?_, fun x h => ?_⟩,
      hT.comp_clm (A.prodMap A)⟩
    · exact ⟨fun a b => by simp only [map_add, (hg.linear (A x)).map_add],
        fun c a => by simp only [map_smul, (hg.linear (A x)).map_smul]⟩
    · simpa only [map_add, map_smul] using hg.deriv (A x) (A h)

/-- Postcomposition with a continuous linear map. -/
theorem Tower.clm_comp : ∀ {n : ℕ} {X Y Y' : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    {f : X → Y}, Tower n f → ∀ B : Y →L[ℝ] Y', Tower n fun x => B (f x)
  | 0, _, _, _, _, _, _, _, _, _, _, h, B => LipBall.clm_comp h B
  | n + 1, _, _, _, _, _, _, _, _, _, f, h, B => by
    obtain ⟨h0, g, hg, hT⟩ := h
    refine ⟨h0.clm_comp B, fun z => B (g z), ⟨fun x => ?_, fun x h => ?_⟩, hT.clm_comp B⟩
    · exact ⟨fun a b => by simp only [(hg.linear x).map_add, map_add],
        fun c a => by simp only [(hg.linear x).map_smul, map_smul]⟩
    · exact B.hasFDerivAt.comp_hasDerivAt 0 (hg.deriv x h)

/-! ## 2. From directional derivatives to operators -/

/-- A map `g (x, h)`, linear in `h` and Lipschitz on balls, is given by a map into the bounded
operators which is Lipschitz on balls. -/
lemma exists_op_lip {g : X × Z → Y} (hl : ∀ x, IsLinearMap ℝ fun h => g (x, h))
    (hg : LipBall g) : ∃ T : X → Z →L[ℝ] Y, (∀ x h, T x h = g (x, h)) ∧ LipBall T := by
  have hb : ∀ x : X, ∃ C, ∀ h : Z, ‖(hl x).mk' _ h‖ ≤ C * ‖h‖ := by
    intro x
    obtain ⟨C, hC0, hC⟩ := hg (max ‖x‖ 1)
    refine ⟨C, fun h => ?_⟩
    rcases eq_or_ne h 0 with rfl | hh
    · simp [(hl x).map_zero]
    have hn : 0 < ‖h‖ := norm_pos_iff.2 hh
    have h1 := hC (x, ‖h‖⁻¹ • h) (x, 0)
      (by rw [Prod.norm_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
      (by rw [Prod.norm_def, norm_zero]; exact max_le_max le_rfl zero_le_one)
    have e0 : g (x, 0) = 0 := (hl x).map_zero
    have e1 : g (x, ‖h‖⁻¹ • h) = ‖h‖⁻¹ • g (x, h) := (hl x).map_smul _ _
    have e2 : ‖((x, ‖h‖⁻¹ • h) : X × Z) - (x, 0)‖ = 1 := by
      rw [Prod.mk_sub_mk, sub_self, sub_zero, Prod.norm_def, norm_zero, norm_smul, norm_inv,
        norm_norm, inv_mul_cancel₀ hn.ne', max_eq_right zero_le_one]
    rw [e0, e1, e2, sub_zero, norm_smul, norm_inv, norm_norm, mul_one, inv_mul_le_iff₀ hn] at h1
    change ‖g (x, h)‖ ≤ _
    linarith
  choose C hC using hb
  refine ⟨fun x => LinearMap.mkContinuous ((hl x).mk' _) (C x) (hC x), fun x h => rfl, ?_⟩
  intro R
  obtain ⟨K, hK0, hK⟩ := hg (max R 1)
  refine ⟨K, hK0, fun x y hx hy => ?_⟩
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun h hh => ?_
  have := hK (x, h) (y, h) (by rw [Prod.norm_def]; exact max_le_max hx hh.le)
    (by rw [Prod.norm_def]; exact max_le_max hy hh.le)
  rwa [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)] at this

/-- The directional derivative along a segment. -/
lemma IsDirDeriv.deriv_at {f : X → Y} {g : X × X → Y} (hg : IsDirDeriv f g) (x h : X) (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => f (x + θ • h)) (g (x + θ • h, h)) θ := by
  have h0 := hg.deriv (x + θ • h) h
  have h2 : HasDerivAt (fun σ : ℝ => f (x + θ • h + σ • h)) (g (x + θ • h, h)) (θ - θ) := by
    rw [sub_self]; exact h0
  refine (HasDerivAt.comp_sub_const θ θ h2).congr_of_eventuallyEq (Eventually.of_forall fun σ => ?_)
  dsimp only
  congr 1
  module

/-- **The quadratic remainder** for a directional derivative given by operators that are Lipschitz
on balls. -/
lemma remainder_le {f : X → Y} {g : X × X → Y} (hg : IsDirDeriv f g) {T : X → X →L[ℝ] Y}
    (hT : ∀ x h, T x h = g (x, h)) (hTL : LipBall T) (R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ x h : X,
      ‖x‖ ≤ R → ‖h‖ ≤ R → ‖f (x + h) - f x - T x h‖ ≤ C * ‖h‖ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := hTL (R + R)
  refine ⟨C, hC0, fun x h hx hh => ?_⟩
  have hd : ∀ θ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun θ : ℝ => f (x + θ • h) - θ • T x h)
      (g (x + θ • h, h) - T x h) (Icc 0 1) θ := fun θ _ => by
    have h2 : HasDerivAt (fun θ : ℝ => θ • T x h) (T x h) θ := by
      simpa using (hasDerivAt_id θ).smul_const (T x h)
    exact ((hg.deriv_at x h θ).sub h2).hasDerivWithinAt
  have hb : ∀ θ ∈ Ico (0 : ℝ) 1, ‖g (x + θ • h, h) - T x h‖ ≤ C * ‖h‖ ^ 2 := by
    intro θ hθ
    have hθh : ‖θ • h‖ ≤ ‖h‖ := by
      rw [norm_smul, Real.norm_of_nonneg hθ.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hθ.2.le
    rw [← hT, ← sub_apply]
    have h1 := hC (x + θ • h) x ((norm_add_le _ _).trans (add_le_add hx (hθh.trans hh)))
      (by linarith [norm_nonneg x])
    rw [add_sub_cancel_left] at h1
    calc ‖(T (x + θ • h) - T x) h‖ ≤ ‖T (x + θ • h) - T x‖ * ‖h‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C * ‖h‖) * ‖h‖ := by gcongr; exact h1.trans (by gcongr)
      _ = _ := by ring
  have := norm_image_sub_le_of_norm_deriv_le_segment' hd hb 1 (right_mem_Icc.2 zero_le_one)
  simp only [one_smul, zero_smul, add_zero, sub_zero, mul_one] at this
  convert this using 2
  abel

/-- A bound `‖f(θ) - f(0) - θ v‖ ≤ C θ²` for `|θ| ≤ 1` gives the derivative at `0`. -/
lemma hasDerivAt_zero_of_sq {f : ℝ → Y} {v : Y} {C : ℝ}
    (h : ∀ θ : ℝ, |θ| ≤ 1 → ‖f θ - f 0 - θ • v‖ ≤ C * θ ^ 2) : HasDerivAt f v 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have h1 : (fun θ : ℝ => f (0 + θ) - f 0 - θ • v) =O[𝓝 0] fun θ : ℝ => θ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with θ hθ
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hθ
    rw [zero_add, Real.norm_of_nonneg (sq_nonneg θ)]
    exact h θ hθ
  refine h1.trans_isLittleO ?_
  simpa using Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (show 1 < 2 by norm_num)

/-- **Towers of operators**: if `g (x, h)` is linear in `h` and has a tower, so has the associated
map into the bounded operators. -/
theorem Tower.exists_op : ∀ {n : ℕ} {X Z Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : X × Z → Y}, (∀ x, IsLinearMap ℝ fun h => g (x, h)) → Tower n g →
    ∃ T : X → Z →L[ℝ] Y, (∀ x h, T x h = g (x, h)) ∧ Tower n T
  | 0, _, _, _, _, _, _, _, _, _, _, hl, hg => exists_op_lip hl hg
  | n + 1, X, Z, Y, _, _, _, _, _, _, g, hl, hg => by
    obtain ⟨h0, g₁, hg₁, hT₁⟩ := hg
    obtain ⟨T, hT, hTL⟩ := exists_op_lip hl h0
    obtain ⟨T₁, hT₁', hT₁L⟩ := exists_op_lip hg₁.linear hT₁.lip
    -- the derivative of `T`
    set A : (X × X) × Z →L[ℝ] (X × Z) × (X × Z) :=
      (((ContinuousLinearMap.fst ℝ X X).comp (ContinuousLinearMap.fst ℝ (X × X) Z)).prod
        (ContinuousLinearMap.snd ℝ (X × X) Z)).prod
        (((ContinuousLinearMap.snd ℝ X X).comp (ContinuousLinearMap.fst ℝ (X × X) Z)).prod 0)
    have hA : ∀ x k h, A ((x, k), h) = ((x, h), (k, 0)) := fun x k h => rfl
    have hd : ∀ x k h, HasDerivAt (fun θ : ℝ => g (x + θ • k, h)) (g₁ (A ((x, k), h))) 0 := by
      intro x k h
      have := hg₁.deriv (x, h) (k, 0)
      simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero] at this
      exact this
    have hl₂ : ∀ y : X × X, IsLinearMap ℝ fun h => g₁ (A (y, h)) := by
      rintro ⟨x, k⟩
      refine ⟨fun a b => ?_, fun c a => ?_⟩
      · have h1 := (hd x k a).add (hd x k b)
        refine (hd x k (a + b)).unique (h1.congr_of_eventuallyEq (Eventually.of_forall fun θ => ?_))
        exact (hl _).map_add a b
      · have h1 := (hd x k a).const_smul c
        refine (hd x k (c • a)).unique (h1.congr_of_eventuallyEq (Eventually.of_forall fun θ => ?_))
        exact (hl _).map_smul c a
    obtain ⟨S, hS, hST⟩ := Tower.exists_op (g := fun z => g₁ (A z)) hl₂ (hT₁.comp_clm A)
    refine ⟨T, hT, hTL, S, ⟨fun x => ⟨fun a b => ?_, fun c a => ?_⟩, fun x k => ?_⟩, hST⟩
    · ext h
      rw [add_apply, hS, hS, hS, hA, hA, hA, ← (hg₁.linear (x, h)).map_add]
      simp
    · ext h
      rw [smul_apply, hS, hS, hA, hA, ← (hg₁.linear (x, h)).map_smul]
      simp
    · obtain ⟨C, hC0, hC⟩ := remainder_le hg₁ hT₁' hT₁L (max (max ‖x‖ 1) ‖k‖)
      refine hasDerivAt_zero_of_sq (C := C * ‖k‖ ^ 2) fun θ hθ => ?_
      refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun h hh => ?_
      have hk : ‖((θ • k, 0) : X × Z)‖ ≤ |θ| * ‖k‖ := by
        rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), norm_smul, Real.norm_eq_abs]
      have h1 := hC (x, h) (θ • k, 0)
        (by rw [Prod.norm_def, hh]; exact le_max_left _ _)
        (hk.trans ((mul_le_of_le_one_left (norm_nonneg _) hθ).trans (le_max_right _ _)))
      have e : T₁ (x, h) (θ • k, 0) = θ • S (x, k) h := by
        rw [hS, hA, ← hT₁', ← map_smul, Prod.smul_mk, smul_zero]
      rw [e] at h1
      simp only [zero_smul, add_zero, sub_apply, smul_apply, hT]
      simp only [Prod.mk_add_mk, add_zero] at h1
      refine h1.trans ?_
      calc C * ‖((θ • k, 0) : X × Z)‖ ^ 2 ≤ C * (|θ| * ‖k‖) ^ 2 := by gcongr
        _ = _ := by rw [mul_pow, sq_abs]; ring

/-- **`Tower n f` implies `C^n`.** -/
theorem Tower.contDiff : ∀ {n : ℕ} {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y}, Tower n f → ContDiff ℝ n f
  | 0, _, _, _, _, _, _, _, h => contDiff_zero.2 (LipBall.continuous h)
  | n + 1, X, Y, _, _, _, _, f, h => by
    obtain ⟨-, g, hg, hT⟩ := h
    obtain ⟨T, hT', hTT⟩ := Tower.exists_op hg.linear hT
    have hf : ∀ x, HasFDerivAt f (T x) x := by
      intro x
      obtain ⟨C, hC0, hC⟩ := remainder_le hg hT' hTT.lip (max ‖x‖ 1)
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      have h1 : (fun h : X => f (x + h) - f x - T x h) =O[𝓝 0] fun h : X => ‖h‖ ^ 2 := by
        refine Asymptotics.IsBigO.of_bound C ?_
        filter_upwards [Metric.closedBall_mem_nhds (0 : X) one_pos] with h hh
        rw [Metric.mem_closedBall, dist_zero_right] at hh
        rw [Real.norm_of_nonneg (by positivity)]
        exact hC x h (le_max_left _ _) (hh.trans (le_max_right _ _))
      exact h1.trans_isLittleO (Asymptotics.isLittleO_norm_pow_id one_lt_two)
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by push_cast; rfl, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hf x).differentiableAt, by simp, ?_⟩
    rw [funext fun x => (hf x).fderiv]
    exact hTT.contDiff

/-- A map with towers of every height is `C^∞`. -/
theorem contDiff_of_tower {f : X → Y} (h : ∀ n, Tower n f) : ContDiff ℝ ∞ f :=
  contDiff_infty.2 fun n => (h n).contDiff

/-! ## 3. Descent to quotients -/

lemma LipBall.descend {q : X →L[ℝ] X'} {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ y, ∃ x, q x = y ∧ ‖x‖ ≤ K * ‖y‖) {f : X' → Y} (hf : LipBall fun x => f (q x)) :
    LipBall f := by
  intro R
  obtain ⟨C, hC0, hC⟩ := hf (K * R + K * (R + R))
  refine ⟨C * K, by positivity, fun a b ha hb => ?_⟩
  obtain ⟨x, rfl, hx⟩ := hK a
  obtain ⟨d, hd, hdn⟩ := hK (q x - b)
  have hR : 0 ≤ R := (norm_nonneg _).trans ha
  have hb' : q (x - d) = b := by rw [map_sub, hd]; abel
  have h1 : ‖x‖ ≤ K * R := hx.trans (by gcongr)
  have h2 : ‖d‖ ≤ K * (R + R) := hdn.trans (by gcongr; exact (norm_sub_le _ _).trans (by gcongr))
  have h3 := hC x (x - d) (h1.trans (by nlinarith)) ((norm_sub_le _ _).trans (add_le_add h1 h2))
  simp only [hb', sub_sub_cancel] at h3
  exact h3.trans (by rw [mul_assoc]; gcongr)

/-- **Descent**: if `q` is a continuous linear surjection with bounded lifts and `f ∘ q` has a tower,
then `f` has a tower. -/
theorem Tower.descend_of_bound : ∀ {n : ℕ} {X X' Y : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {q : X →L[ℝ] X'} {K : ℝ}, 0 ≤ K → (∀ y, ∃ x, q x = y ∧ ‖x‖ ≤ K * ‖y‖) →
    ∀ {f : X' → Y}, Tower n (fun x => f (q x)) → Tower n f
  | 0, _, _, _, _, _, _, _, _, _, _, _, hK0, hK, _, h => LipBall.descend hK0 hK h
  | n + 1, X, X', Y, _, _, _, _, _, _, q, K, hK0, hK, f, h => by
    obtain ⟨h0, g, hg, hT⟩ := h
    choose s hs hsn using hK
    have key : ∀ x h, HasDerivAt (fun θ : ℝ => f (q x + θ • q h)) (g (x, h)) 0 := fun x h => by
      simpa only [map_add, map_smul] using hg.deriv x h
    have e : ∀ x h, g (s (q x), s (q h)) = g (x, h) := fun x h => by
      have := key (s (q x)) (s (q h))
      rw [hs, hs] at this
      exact this.unique (key x h)
    refine ⟨h0.descend hK0 fun y => ⟨s y, hs y, hsn y⟩, fun z => g (s z.1, s z.2),
      ⟨fun y => ⟨fun a b => ?_, fun c a => ?_⟩, fun y h => ?_⟩, ?_⟩
    · have h1 : g (s y, s (a + b)) = g (s y, s a + s b) := by
        rw [← e (s y) (s a + s b), map_add, hs, hs, hs]
      exact h1.trans ((hg.linear _).map_add _ _)
    · have h1 : g (s y, s (c • a)) = g (s y, c • s a) := by
        rw [← e (s y) (c • s a), map_smul, hs, hs]
      exact h1.trans ((hg.linear _).map_smul _ _)
    · have := key (s y) (s h)
      rwa [hs, hs] at this
    · refine Tower.descend_of_bound (q := q.prodMap q) (K := K) hK0
        (fun z => ⟨(s z.1, s z.2), Prod.ext (hs _) (hs _), ?_⟩) ?_
      · rw [Prod.norm_def, Prod.norm_def]
        exact max_le ((hsn _).trans (by gcongr; exact le_max_left _ _))
          ((hsn _).trans (by gcongr; exact le_max_right _ _))
      · have : (fun z : X × X => g (s ((q.prodMap q) z).1, s ((q.prodMap q) z).2)) = g :=
          funext fun z => e z.1 z.2
        simpa only [this] using hT

/-- **Descent along a surjection of Banach spaces.** -/
theorem Tower.descend [CompleteSpace X] [CompleteSpace X'] {n : ℕ} (q : X →L[ℝ] X')
    (hq : Function.Surjective q) {f : X' → Y} (h : Tower n fun x => f (q x)) : Tower n f := by
  obtain ⟨K, hK0, hK⟩ := q.exists_preimage_norm_le hq
  exact Tower.descend_of_bound hK0.le hK h

/-! ## 4. Sums, linear and bilinear maps -/

lemma Tower.of_succ : ∀ {n : ℕ} {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y}, Tower (n + 1) f → Tower n f
  | 0, _, _, _, _, _, _, _, h => h.1
  | _ + 1, _, _, _, _, _, _, _, h => ⟨h.1, h.2.choose, h.2.choose_spec.1, h.2.choose_spec.2.of_succ⟩

lemma lipBall_clm (A : X →L[ℝ] Y) : LipBall fun x => A x := fun _ =>
  ⟨‖A‖, norm_nonneg _, fun x y _ _ => by rw [← map_sub]; exact A.le_opNorm _⟩

theorem tower_clm : ∀ (n : ℕ) {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : X →L[ℝ] Y), Tower n fun x => A x
  | 0, _, _, _, _, _, _, A => lipBall_clm A
  | n + 1, X, _, _, _, _, _, A => ⟨lipBall_clm A, fun z => A z.2,
      ⟨fun _ => ⟨fun a b => A.map_add a b, fun c a => A.map_smul c a⟩, fun x h => by
        have h2 : HasDerivAt (fun θ : ℝ => x + θ • h) h 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add x
        exact A.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2⟩,
      tower_clm n (A.comp (ContinuousLinearMap.snd ℝ X X))⟩

lemma LipBall.add {f g : X → Y} (hf : LipBall f) (hg : LipBall g) :
    LipBall fun x => f x + g x := by
  intro R
  obtain ⟨C, hC0, hC⟩ := hf R
  obtain ⟨D, hD0, hD⟩ := hg R
  refine ⟨C + D, by positivity, fun x y hx hy => ?_⟩
  rw [add_sub_add_comm, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hC x y hx hy) (hD x y hx hy))

theorem Tower.add : ∀ {n : ℕ} {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f g : X → Y}, Tower n f → Tower n g →
    Tower n fun x => f x + g x
  | 0, _, _, _, _, _, _, _, _, hf, hg => LipBall.add hf hg
  | n + 1, _, _, _, _, _, _, _, _, hf, hg => by
    obtain ⟨h0, f', hf', hF⟩ := hf
    obtain ⟨k0, g', hg', hG⟩ := hg
    refine ⟨h0.add k0, _, ⟨fun x => ?_, fun x h => (hf'.deriv x h).add (hg'.deriv x h)⟩, hF.add hG⟩
    exact ⟨fun a b => by rw [(hf'.linear x).map_add, (hg'.linear x).map_add]; abel,
      fun c a => by rw [(hf'.linear x).map_smul, (hg'.linear x).map_smul, smul_add]⟩

theorem Tower.sum {n : ℕ} {κ : Type} (s : Finset κ) {f : κ → X → Y} (h : ∀ i, Tower n (f i)) :
    Tower n fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tower_clm n (0 : X →L[ℝ] Y)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

variable {Y₁ Y₂ : Type} [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂]
  [NormedSpace ℝ Y₂]

lemma LipBall.exists_bound {f : X → Y} (hf : LipBall f) (R : ℝ) :
    ∃ A, 0 ≤ A ∧ ∀ x, ‖x‖ ≤ R → ‖f x‖ ≤ A := by
  obtain ⟨C, hC0, hC⟩ := hf R
  refine ⟨‖f 0‖ + C * max R 0, by positivity, fun x hx => ?_⟩
  have h1 := hC x 0 hx (by rw [norm_zero]; exact (norm_nonneg _).trans hx)
  rw [sub_zero] at h1
  calc ‖f x‖ ≤ ‖f 0‖ + ‖f x - f 0‖ := norm_le_insert' _ _
    _ ≤ ‖f 0‖ + C * max R 0 := by gcongr; exact h1.trans (by gcongr; exact hx.trans (le_max_left _ _))

lemma LipBall.bilin (B : Y₁ →L[ℝ] Y₂ →L[ℝ] Y) {f : X → Y₁} {g : X → Y₂} (hf : LipBall f)
    (hg : LipBall g) : LipBall fun x => B (f x) (g x) := by
  intro R
  obtain ⟨C, hC0, hC⟩ := hf R
  obtain ⟨D, hD0, hD⟩ := hg R
  obtain ⟨A₁, h₁, H₁⟩ := hf.exists_bound R
  obtain ⟨A₂, h₂, H₂⟩ := hg.exists_bound R
  refine ⟨‖B‖ * C * A₂ + ‖B‖ * A₁ * D, by positivity, fun x y hx hy => ?_⟩
  have e : B (f x) (g x) - B (f y) (g y) = B (f x - f y) (g x) + B (f y) (g x - g y) := by
    simp only [map_sub, sub_apply]; abel
  rw [e, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · calc _ ≤ ‖B‖ * ‖f x - f y‖ * ‖g x‖ := B.le_opNorm₂ _ _
      _ ≤ ‖B‖ * (C * ‖x - y‖) * A₂ := by gcongr; exacts [hC x y hx hy, H₂ x hx]
      _ = _ := by ring
  · calc _ ≤ ‖B‖ * ‖f y‖ * ‖g x - g y‖ := B.le_opNorm₂ _ _
      _ ≤ ‖B‖ * A₁ * (D * ‖x - y‖) := by gcongr; exacts [H₁ y hy, hD x y hx hy]
      _ = _ := by ring

/-- **Products**: a bounded bilinear map of two maps with towers has a tower. -/
theorem Tower.bilin : ∀ {n : ℕ} {X Y Y₁ Y₂ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] (B : Y₁ →L[ℝ] Y₂ →L[ℝ] Y) {f : X → Y₁} {g : X → Y₂},
    Tower n f → Tower n g → Tower n fun x => B (f x) (g x)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, B, _, _, hf, hg => LipBall.bilin B hf hg
  | n + 1, X, _, _, _, _, _, _, _, _, _, _, _, B, f, g, hf, hg => by
    have hf1 := hf.of_succ
    have hg1 := hg.of_succ
    obtain ⟨h0, f', hf', hF⟩ := hf
    obtain ⟨k0, g', hg', hG⟩ := hg
    refine ⟨h0.bilin B k0, fun z => B (f z.1) (g' z) + B (f' z) (g z.1), ⟨fun x => ?_, fun x h => ?_⟩,
      ((hf1.comp_clm (ContinuousLinearMap.fst ℝ X X)).bilin B hG).add
        (hF.bilin B (hg1.comp_clm (ContinuousLinearMap.fst ℝ X X)))⟩
    · exact ⟨fun a b => by
          simp only [(hf'.linear x).map_add, (hg'.linear x).map_add, map_add, add_apply]; abel,
        fun c a => by
          simp only [(hf'.linear x).map_smul, (hg'.linear x).map_smul, map_smul, smul_apply,
            smul_add]⟩
    · have := B.hasDerivAt_of_bilinear (fun _ => hf'.deriv x h) (fun _ => hg'.deriv x h)
      simpa only [zero_smul, add_zero] using this

end SFT.Orbit
