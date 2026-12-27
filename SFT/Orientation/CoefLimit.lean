import SFT.Orientation.CapFrames
import SFT.Orientation.FrameEnds
import SFT.Building.IndexGlueFrame

/-!
# Coefficients which tend to the identity at an end

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3 and Lemma 18.13; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.3 (for nodes).

The frames at the two points of a neck tend to the frame along the orbit, uniformly for `s → ∞`, and their derivatives are bounded. Then all derivatives converge, and the operators of multiplication, cut off in a part of the neck which moves to the end, tend to the identity in the operator norm.

* **`tendsto_pD`**: a function with bounded derivatives of all orders which tends to `0` for `s → ∞` tends to `0` with all derivatives.
* **`exists_nearOne`**: for a matrix `C` with bounded derivatives and `C → 1` there are operators `T_R → 1` in norm, with `(T_R u)(s, t) = C(s, t) u(s, t)` for `|s - R| ≤ 1`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Module
open scoped ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm SFT.EndSystem.EndBundle

noncomputable section

namespace SFT.Orientation

/-! ## 1. Interpolation -/

/-- `f(s, t) → 0` for `s → ∞`, uniformly in `t`. -/
def ToZero (f : ℝ × ℝ → ℝ) : Prop := ∀ ε > 0, ∃ s₁ : ℝ, ∀ p : ℝ × ℝ, s₁ ≤ p.1 → |f p| < ε

/-- **Interpolation**: the first derivative tends to `0` if the function does and the second derivative is bounded. -/
theorem ToZero.fderiv_apply {f : ℝ × ℝ → ℝ} {s₀ : ℝ} (hf : DomBy {p : ℝ × ℝ | s₀ ≤ p.1} (fun _ => 1) f) (h0 : ToZero f) {v : ℝ × ℝ} (hv : 0 ≤ v.1) : ToZero fun x => fderiv ℝ f x v := by
  intro ε hε
  have h1 := hf.fderiv_apply v
  obtain ⟨M, hM0, hM⟩ := (h1.fderiv_apply v).norm_le
  set h : ℝ := ε / (4 * (M + 1)) with hh
  have hp : 0 < h := by positivity
  obtain ⟨s₁, hs₁⟩ := h0 (ε * h / 8) (by positivity)
  refine ⟨max s₀ s₁, fun p hp1 => ?_⟩
  have line : ∀ {g : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ g → ∀ r : ℝ, HasDerivAt (fun r : ℝ => g (p + r • v)) (fderiv ℝ g (p + r • v) v) r := fun hg r => by
    have a1 : HasDerivAt (fun r : ℝ => p + r • v) v r := by simpa using ((hasDerivAt_id r).smul_const v).const_add p
    exact ((hg.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt r a1
  have dom : ∀ r : ℝ, 0 ≤ r → max s₀ s₁ ≤ (p + r • v).1 := fun r hr => by
    change _ ≤ p.1 + r * v.1
    have := mul_nonneg hr hv
    linarith
  obtain ⟨ξ, hξ, eξ⟩ := exists_hasDerivAt_eq_slope (fun r : ℝ => f (p + r • v)) (fun r => fderiv ℝ f (p + r • v) v) hp (fun r _ => (line hf.smooth r).continuousAt.continuousWithinAt) fun r _ => line hf.smooth r
  have b1 : |fderiv ℝ f (p + ξ • v) v| ≤ ε / 4 := by
    rw [eξ, abs_div, sub_zero, abs_of_pos hp, div_le_iff₀ hp]
    have c1 := hs₁ (p + h • v) ((le_max_right _ _).trans (dom h hp.le))
    have c2 := hs₁ (p + (0 : ℝ) • v) ((le_max_right _ _).trans (dom 0 le_rfl))
    refine (abs_sub _ _).trans ?_
    linarith
  have b2 : |fderiv ℝ f (p + ξ • v) v - fderiv ℝ f p v| ≤ M * h := by
    have c := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r : ℝ => fderiv ℝ f (p + r • v) v) (f' := fun r => fderiv ℝ (fun x => fderiv ℝ f x v) (p + r • v) v) (s := Icc 0 h) (C := M)
      (fun r _ => (line h1.smooth r).hasDerivWithinAt) (fun r hr => by simpa using hM (p + r • v) ((le_max_left _ _).trans (dom r hr.1))) (convex_Icc 0 h) (left_mem_Icc.2 hp.le) (Ioo_subset_Icc_self hξ)
    simp only [zero_smul, add_zero, sub_zero, Real.norm_eq_abs] at c
    refine c.trans (mul_le_mul_of_nonneg_left ?_ hM0)
    rw [abs_of_pos hξ.1]; exact hξ.2.le
  have b3 : M * h ≤ ε / 4 := by
    rw [hh, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have b4 := abs_sub_abs_le_abs_sub (fderiv ℝ f p v) (fderiv ℝ f (p + ξ • v) v)
  rw [abs_sub_comm] at b4
  change |fderiv ℝ f p v| < ε
  linarith

/-- **All derivatives tend to `0`.** -/
theorem tendsto_pD {f : ℝ × ℝ → ℝ} {s₀ : ℝ} (hf : DomBy {p : ℝ × ℝ | s₀ ≤ p.1} (fun _ => 1) f) (h0 : ToZero f) (a b : ℕ) : ToZero (pD a b f) := by
  have key : ∀ {v : ℝ × ℝ}, 0 ≤ v.1 → ∀ g : ℝ × ℝ → ℝ, DomBy {p : ℝ × ℝ | s₀ ≤ p.1} (fun _ => 1) g → ToZero g → ∀ j : ℕ,
      DomBy {p : ℝ × ℝ | s₀ ≤ p.1} (fun _ => 1) ((fun g : ℝ × ℝ → ℝ => fun x => fderiv ℝ g x v)^[j] g) ∧ ToZero ((fun g : ℝ × ℝ → ℝ => fun x => fderiv ℝ g x v)^[j] g) := fun hv g hg h j => by
    induction j with
    | zero => exact ⟨hg, h⟩
    | succ j ih => rw [Function.iterate_succ_apply']; exact ⟨ih.1.fderiv_apply _, ih.2.fderiv_apply ih.1 hv⟩
  have h1 := key (v := (0, 1)) le_rfl f hf h0 b
  exact (key (v := (1, 0)) zero_le_one _ h1.1 h1.2 a).2

/-! ## 2. The operators near the identity -/

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ} {d : ℝ}

/-- The cut-off function of the part `|s - R| ≤ 2` of the cylinder. -/
def midCut (R s : ℝ) : ℝ := neckCut stdCutoff (R - 3) (2 * R) s

theorem midCut_one {R s : ℝ} (h : |s - R| ≤ 2) : midCut R s = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  exact neckCut_eq_one isCutoff_stdCutoff (by linarith) (by linarith)

/-- **A coefficient which tends to `0`, cut off in the middle of the necks, is small in every `C^k`.** -/
theorem exists_midCut_small {f : ℝ × ℝ → ℝ} {s₀ : ℝ} (hf : DomBy {p : ℝ × ℝ | s₀ ≤ p.1} (fun _ => 1) f) (hp : ∀ s t, f (s, t + 1) = f (s, t)) (h0 : ToZero f) :
    (∀ R, s₀ + 4 ≤ R → IsCoef fun x => midCut R x.1 * f x) ∧ ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ R in atTop, CkLe k ε fun x => midCut R x.1 * f x := by
  have hM : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ R, CkLe k M fun x : ℝ × ℝ => midCut R x.1 := fun k => by
    obtain ⟨M, hM⟩ := (GWMemoir.NeckNeg.mult_cut isCutoff_stdCutoff k).bdd
    have h := fun R => (isCoef_neckCut isCutoff_stdCutoff (R - 3) (2 * R) k hM).2
    exact ⟨2 ^ k * M * M, (h 0).nonneg, h⟩
  have hs : ∀ R, ContDiff ℝ ∞ fun x : ℝ × ℝ => midCut R x.1 := fun R => (isCoef_neckCut isCutoff_stdCutoff (R - 3) (2 * R) 0 (M := 1) fun i hi s => by
    obtain rfl : i = 0 := by omega
    rw [iteratedDeriv_zero, abs_le]
    have := isCutoff_stdCutoff.mem s
    exact ⟨by linarith [this.1], this.2⟩).1
  have hz : ∀ (R : ℝ) (x : ℝ × ℝ), x.1 < R - 4 → ∀ a b, pD a b (fun y => midCut R y.1 * f y) x = 0 := fun R x hx a b =>
    pD_neckCut_mul_zero isCutoff_stdCutoff f (fun h => by have := h.1; linarith) a b
  constructor
  · intro R hR
    refine ⟨⟨(hs R).mul hf.smooth, fun s t => by simp only [hp]⟩, fun a b => ?_⟩
    obtain ⟨M, hM0, hM⟩ := hM (a + b)
    choose C h0 hC using fun q : ℕ × ℕ => (hf.pD q.1 q.2).norm_le
    set Q := ∑ q ∈ Finset.range (a + b + 1) ×ˢ Finset.range (a + b + 1), C q
    have hQ : ∀ a' b', a' + b' ≤ a + b → C (a', b') ≤ Q := fun a' b' h => Finset.single_le_sum (f := C) (fun q _ => h0 q) (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩)
    have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun q _ => h0 q
    refine ⟨2 ^ (a + b) * M * Q, fun x => ?_⟩
    rcases lt_or_ge x.1 (R - 4) with hx | hx
    · rw [hz R x hx, abs_zero]; positivity
    · exact pD_mul_le (a + b) (hs R) hf.smooth x hM0 hQ0 (fun a' b' h => hM R a' b' h x) (fun a' b' h => (by simpa using hC (a', b') x (show s₀ ≤ x.1 by linarith) : |pD a' b' f x| ≤ C (a', b')).trans (hQ a' b' h)) a b le_rfl
  · intro k ε hε
    obtain ⟨M, hM0, hM⟩ := hM k
    have hη : 0 < ε / (2 ^ k * (M + 1)) := by positivity
    choose s₁ hs₁ using fun q : ℕ × ℕ => tendsto_pD hf h0 q.1 q.2 _ hη
    set r := ∑ q ∈ Finset.range (k + 1) ×ˢ Finset.range (k + 1), |s₁ q|
    filter_upwards [eventually_ge_atTop (r + 4)] with R hR a b hab x
    rcases lt_or_ge x.1 (R - 4) with hx | hx
    · rw [hz R x hx, abs_zero]; exact hε.le
    · refine (pD_mul_le k (hs R) hf.smooth x hM0 hη.le (fun a' b' h => hM R a' b' h x) (fun a' b' h => (hs₁ (a', b') x ?_).le) a b hab).trans ?_
      · have := Finset.single_le_sum (f := fun q : ℕ × ℕ => |s₁ q|) (s := Finset.range (k + 1) ×ˢ Finset.range (k + 1)) (a := (a', b')) (fun q _ => abs_nonneg _) (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega : a' < k + 1), Finset.mem_range.2 (by omega : b' < k + 1)⟩)
        have h2 := le_abs_self (s₁ (a', b'))
        change |s₁ (a', b')| ≤ r at this
        linarith
      · rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        have : (0 : ℝ) < 2 ^ k := by positivity
        nlinarith [mul_pos this hε]

/-- **Operators near the identity**: `C` has bounded derivatives and tends to `1` for `s → ∞`; there are operators `T_R` which tend to `1` in norm, `T_R u = C u` for `|s - R| ≤ 1`, and `T_R u` vanishes where `u` does. -/
theorem exists_nearOne {C : ℝ × ℝ → V →L[ℝ] V} (hC : BddEnd C) (h1 : UL C fun _ => ContinuousLinearMap.id ℝ V) (hk : 2 ≤ k) (hd : 0 ≤ d) :
    ∃ T : ℝ → Mdl.Sp V k hd →L[ℝ] Mdl.Sp V k hd, Tendsto (fun R => ‖T R - ContinuousLinearMap.id ℝ _‖) atTop (𝓝 0) ∧
      (∀ᶠ R in atTop, ∀ (u : Mdl.Sp V k hd) (p : ℝ × ℝ), |p.1 - R| ≤ 1 → Mdl.val hk (T R u) p = C p (Mdl.val hk u p)) ∧
      ∀ R (u : Mdl.Sp V k hd) (p : ℝ × ℝ), Mdl.val hk u p = 0 → Mdl.val hk (T R u) p = 0 := by
  classical
  obtain ⟨g, s₀, g1, g2, g3⟩ := hC
  set E : ℝ × ℝ → V →L[ℝ] V := fun p => g p - ContinuousLinearMap.id ℝ V with hE
  have e1 : ∀ i l, DomBy {p : ℝ × ℝ | s₀ ≤ p.1} (fun _ => 1) (matG E i l) := fun i l =>
    (g1.sub (DomBy.const _)).clm ((innerSL ℝ (Mdl.bas V i)) ∘L ContinuousLinearMap.apply ℝ V (Mdl.bas V l))
  have e2 : ∀ i l s t, matG E i l (s, t + 1) = matG E i l (s, t) := fun i l s t => by simp only [matG, hE, g2]
  have e3 : ∀ i l, ToZero (matG E i l) := fun i l ε hε => by
    obtain ⟨s₁, hs₁⟩ := h1 ε hε
    refine ⟨max s₀ s₁, fun p hp => ?_⟩
    have a1 := hs₁ p ((le_max_right _ _).trans hp)
    rw [g3 p ((le_max_left _ _).trans hp)] at a1
    refine ((abs_real_inner_le_norm _ _).trans ?_).trans_lt a1
    rw [(Mdl.bas V).norm_eq_one, one_mul]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [(Mdl.bas V).norm_eq_one, mul_one]
  have c1 : ∀ R, s₀ + 4 ≤ R → IsCoefMat (matG fun p => midCut R p.1 • E p) := fun R hR i l => by
    have := (exists_midCut_small (e1 i l) (e2 i l) (e3 i l)).1 R hR
    convert this using 2 with x
    simp only [matG, _root_.smul_apply, inner_smul_right]
  refine ⟨fun R => if h : s₀ + 4 ≤ R then ContinuousLinearMap.id ℝ _ + mulG k hd _ (c1 R h) else ContinuousLinearMap.id ℝ _, ?_, ?_, ?_⟩
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    set c : ℝ := (finrank ℝ V : ℝ) * 4 ^ k + 1
    have hc : 0 < c := by positivity
    have small : ∀ᶠ R in atTop, ∀ i l, CkLe k (ε / (2 * c)) (matG (fun p => midCut R p.1 • E p) i l) := by
      refine eventually_all.2 fun i => eventually_all.2 fun l => ?_
      filter_upwards [(exists_midCut_small (e1 i l) (e2 i l) (e3 i l)).2 k (ε / (2 * c)) (by positivity)] with R hR
      convert hR using 2 with x
      simp only [matG, _root_.smul_apply, inner_smul_right]
    filter_upwards [small, eventually_ge_atTop (s₀ + 4)] with R hR h
    rw [dist_zero_right, norm_norm, dif_pos h, add_sub_cancel_left]
    refine (norm_mulMat_le (c1 R h) (by positivity) hR).trans_lt ?_
    have : (finrank ℝ V : ℝ) * (4 ^ k * (ε / (2 * c))) = (finrank ℝ V : ℝ) * 4 ^ k * ε / (2 * c) := by ring
    rw [this, div_lt_iff₀ (by positivity)]
    have h2 : (finrank ℝ V : ℝ) * 4 ^ k = c - 1 := by simp only [c]; ring
    rw [h2]
    nlinarith [mul_pos hε hc]
  · filter_upwards [eventually_ge_atTop (s₀ + 4)] with R h u p hp
    rw [dif_pos h]
    change Mdl.valL hk p (u + _) = _
    rw [map_add]
    change Mdl.val hk u p + Mdl.val hk (mulG k hd _ (c1 R h) u) p = _
    rw [val_mulG, midCut_one (by linarith), one_smul, g3 p (by linarith [(abs_le.1 hp).1])]
    simp [hE]
  · intro R u p h0
    beta_reduce
    by_cases h : s₀ + 4 ≤ R
    · rw [dif_pos h]
      change Mdl.valL hk p (u + _) = _
      rw [map_add]
      change Mdl.val hk u p + Mdl.val hk (mulG k hd _ (c1 R h) u) p = _
      rw [val_mulG, h0, map_zero, add_zero]
    · rw [dif_neg h]; exact h0

end SFT.Orientation
