import SFT.Orientation.MatchNeck
import SFT.Fredholm.MiddleLoop

/-!
# The mean value over one loop

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4; Fish–Hofer, *Polyfold and SFT Notes II*, §3.6: the anti-gluing uses the mean value over the loop `s = R/2` in the middle of the neck, `λ_i = ½ [∮ ⟨Y_i, h^x(R/2, ·)⟩ + ∮ ⟨Y_i, h^y(-R/2, ·)⟩]`, `Y_i` loops which are dual to a basis `X_i` of the asymptotic constants.

* `LoopWeights`: a basis `X_i` of `ker A` and dual smooth loops `Y_i`.
* `LoopWeights.mean`: `u ↦ ∑ (∮ ⟨Y_i, u(0, ·)⟩) X_i`.
* **`LoopWeights.isAverage_mean`**: this is an average in the sense of `IsAverage`, with `μ χ = χ(0)`. So the gluing and the transport of orientations with constants hold for the mean value over one loop.
* `LoopWeights.avP_mean`: in the coordinates of the two cylinders the mean value of a pair is the formula above.
* `exists_loopWeights`: weights exist for every smooth symmetric loop, with `Y_i ∈ ker A`; then `mean` is the `L²`-projection of the loop `u(0, ·)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology RealInnerProductSpace unitInterval
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg SFT.Fredholm
open Polyfold.ZhouLine (IsTest1)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

universe v
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {n : ℕ} {b : OrthonormalBasis (Fin n) ℝ V} {J : ComplexStr V} {S : C(S¹, V →L[ℝ] V)}
variable {m : ℕ} {δ : ℝ} {hδ : 0 ≤ δ} (hs : IsLoopSmooth S)

variable (b J S) in
/-- **A basis `X_i` of `ker A` and dual smooth loops `Y_i`**: `∮ ⟨Y_i, X_j⟩ dt = δ_{ij}`. -/
structure LoopWeights (d : ℕ) where
  X : Basis (Fin d) ℝ (kerLoops J S)
  Y : Fin d → Fin n → ℝ × ℝ → ℝ
  coef : ∀ i l, IsCoef (Y i l)
  const : ∀ i l s t, Y i l (s, t) = Y i l (0, t)
  dual : ∀ i j, ∑ l, ∫ t in Ioc (0 : ℝ) 1, Y i l (0, t) * lp b (X j) l (0, t) = if j = i then 1 else 0

namespace LoopWeights

variable {d : ℕ} (w : LoopWeights b J S d)

/-- `u ↦ ∮ ⟨Y_i, u(σ, ·)⟩`. -/
def pairAt (hm : 1 ≤ m) (r₀ : ℝ) (i : Fin d) : (Fin n → H m hδ) →L[ℝ] ℝ := ∑ l, trH hm r₀ ∘L mulF m hδ (w.Y i l) (w.coef i l) ∘L ContinuousLinearMap.proj l

theorem pairAt_apply (hm : 1 ≤ m) (r₀ : ℝ) (i : Fin d) (u : Fin n → H m hδ) : w.pairAt hm r₀ i u = ∑ l, trH hm r₀ (mulF m hδ (w.Y i l) (w.coef i l) (u l)) := by
  rw [pairAt, _root_.sum_apply]; rfl

/-- **The mean value over the loop `s = 0`**, with values in `ker A`. -/
def mean (hm : 1 ≤ m) : (Fin n → H m hδ) →L[ℝ] kerLoops J S := ∑ i, (w.pairAt hm 0 i).smulRight (w.X i)

theorem mean_apply (hm : 1 ≤ m) (u : Fin n → H m hδ) : w.mean hm u = ∑ i, w.pairAt hm 0 i u • w.X i := by
  rw [mean, _root_.sum_apply]; rfl

/-- On `χ(s) a(t)` the mean value over the loop `s = 0` is `χ(0) a`. -/
theorem pairAt_cutL (hm : 1 ≤ m) {χ : ℝ → ℝ} (hχ : IsTest1 χ) (i : Fin d) (a : kerLoops J S) : w.pairAt hm 0 i (cutL b J m hδ hs hχ a) = χ 0 * w.X.repr a i := by
  have h1 : ∀ a : kerLoops J S, w.pairAt hm 0 i (cutL b J m hδ hs hχ a) = χ 0 * ∑ l, ∫ t in Ioc (0 : ℝ) 1, w.Y i l (0, t) * lp b a l (0, t) := fun a => by
    rw [pairAt_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hT : IsTest fun x : ℝ × ℝ => w.Y i l x * cutK b χ a l x := (isTest_cutK' (b := b) hs hχ a.2 l).mul_smPer (w.coef i l).smPer
    have e : mulF m hδ (w.Y i l) (w.coef i l) (cutL b J m hδ hs hχ a l) = toH m hδ hT := H.ext_ae (by
      filter_upwards [val_mulF (w.coef i l) (cutL b J m hδ hs hχ a l), val_cutL (b := b) (m := m) (hδ := hδ) hs hχ a l, Neck.val_toH (m := m) (hδ := hδ) hT] with x h1 h2 h3
      rw [h1, h2, h3])
    rw [e, trH_toH, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    change w.Y i l (0, t) * (χ 0 * lp b a l (0, t)) = χ 0 * (w.Y i l (0, t) * lp b a l (0, t))
    ring
  have h2 : (w.pairAt (hδ := hδ) hm 0 i).toLinearMap ∘ₗ cutL b J m hδ hs hχ = χ 0 • (w.X.coord i) := w.X.ext fun j => by
    change w.pairAt hm 0 i (cutL b J m hδ hs hχ (w.X j)) = χ 0 * w.X.repr (w.X j) i
    rw [h1, w.dual, Basis.repr_self, Finsupp.single_apply]
  exact LinearMap.congr_fun h2 a

/-- **The mean value over one loop is an average.** -/
theorem isAverage_mean (hm : 1 ≤ m) : IsAverage (b := b) (J := J) (hδ := hδ) hs (w.mean hm) fun χ => χ 0 where
  cut {χ} hχ a := by
    rw [mean_apply]
    simp only [w.pairAt_cutL hs hm hχ, mul_smul]
    rw [← Finset.smul_sum, w.X.sum_repr]
  pos _ h := h 0 (by simp)
  one _ h := h 0 (by simp)
  loc {f} hf h u := by
    rw [mean_apply, mean_apply]
    refine Finset.sum_congr rfl fun i _ => congrArg (· • w.X i) ?_
    rw [pairAt_apply, pairAt_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    have e : mulF m hδ (w.Y i l) (w.coef i l) (cutN n m hδ f hf u l) = mulHL f (hf m) (mulF m hδ (w.Y i l) (w.coef i l) (u l)) := H.ext_ae (by
      filter_upwards [val_mulF (w.coef i l) (cutN n m hδ f hf u l), ev_cutN hf u l, val_mulHL (hδ := hδ) f (hf m) (mulF m hδ (w.Y i l) (w.coef i l) (u l)), val_mulF (w.coef i l) (u l)] with x h1 h2 h3 h4
      rw [h1, h3, h4]
      exact (congrArg (w.Y i l x * ·) h2).trans (mul_left_comm _ _ _))
    rw [e, trH_mulHL, h 0 (by simp), one_mul]

/-- **The mean value of a pair** on the two cylinders: `½ [∮ ⟨Y_i, y₁(R, ·)⟩ + ∮ ⟨Y_i, y₂(-R, ·)⟩]`; `2 R` is the length of the neck. -/
theorem avP_mean (hm : 1 ≤ m) (R : ℝ) (y : P n m hδ) : avP (w.mean hm) (B n m hδ R y) = ∑ i, ((1 / 2 : ℝ) * (w.pairAt hm R i y.1 + w.pairAt hm (-R) i y.2)) • w.X i := by
  have h1 : ∀ (r : ℝ) (i : Fin d) (u : Fin n → H m hδ), w.pairAt hm 0 i (shN n m hδ r u) = w.pairAt hm (-r) i u := fun r i u => by
    rw [pairAt_apply, pairAt_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    have e : mulF m hδ (w.Y i l) (w.coef i l) (shN n m hδ r u l) = shH r 0 (mulF m hδ (w.Y i l) (w.coef i l) (u l)) := by
      rw [shH_mulF r (w.coef i l) (u l)]
      refine H.ext_ae ?_
      filter_upwards [val_mulF (w.coef i l) (shH r 0 (u l)), val_mulF (isCoef_shift r (w.coef i l)) (shH r 0 (u l))] with x h1 h2
      refine h1.trans (Eq.trans ?_ h2.symm)
      rw [w.const i l x.1 x.2, w.const i l (x.1 - r) x.2]
    rw [e, trH_shH, zero_sub]
  rw [avP, mean_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul]
  refine congrArg (fun q : ℝ => (1 / 2 * q) • w.X i) ?_
  change w.pairAt hm 0 i (shN n m hδ (-R) y.1 + shN n m hδ R y.2) = _
  rw [map_add, h1, h1, neg_neg]

end LoopWeights

include hs in
/-- **Weights exist** for every smooth symmetric loop, with `Y_i ∈ ker A`: the mean value is then the `L²`-projection of the loop `u(0, ·)` to `ker A`. -/
theorem exists_loopWeights (b : OrthonormalBasis (Fin n) ℝ V) (hS : IsSymm S) : ∃ (d : ℕ) (w : LoopWeights b J S d), ∀ i, ∃ e : kerLoops J S, ∀ l, w.Y i l = kFun b e l := by
  obtain ⟨d, e, X, hX⟩ := exists_dual_basis (J := J) hS
  refine ⟨d, ⟨e, fun i l => kFun b (X i) l, fun i l => isCoef_kFun hs (X i).2 l, fun _ _ _ _ => rfl, fun i j => ?_⟩, fun i => ⟨X i, fun _ => rfl⟩⟩
  have h1 : loopForm J S (X i) (e j) = if j = i then 1 else 0 := by rw [hX, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  rw [← h1, loopForm_apply, ← integral_finsetSum _ fun l _ => ?_]
  · refine integral_congr_ae (ae_of_all _ fun t => ?_)
    have h2 := sum_kFun (b := b) (X i : C(S¹, V)) (e j) (0, t)
    exact h2.trans (real_inner_comm _ _)
  · have h1 := (isCoef_kFun (b := b) hs (X i).2 l).smPer.1.continuous
    have h2 := (isCoef_kFun (b := b) hs (e j).2 l).smPer.1.continuous
    exact ((h1.mul h2).comp (by fun_prop : Continuous fun t : ℝ => ((0 : ℝ), t))).integrableOn_Ioc

end SFT.Orientation
