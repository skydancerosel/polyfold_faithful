import SFT.Orientation.ConstGlue
import SFT.Orientation.CapShift

/-!
# The total gluing map does not depend on the cut-off functions and the mean value

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4 and §4.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §15 (the gluing of orientations does not depend on the choices).

The total gluing map `totE` of a neck uses a matrix of cut-off functions `(c, σ; -σ, c)`, `c, σ ≥ 0`, and a mean value `λ` over loops in the middle. The set of the pairs `(c, σ)` is convex, and so is the set of the mean values. The map is affine in each of them.

* **`glue_segment`**: two pairs `(A₀, Γ₀)`, `(A₁, Γ₁)` which take `T` to `S` up to compact operators act in the same way on orientations, if the segments between them consist of isomorphisms.
* `NeckMatrix.exists_mid`: the convex combinations of two matrices of cut-off functions are of the same kind.
* `IsAverage.mid`: the convex combinations of two mean values.
* **`glue_tot_eq`**: the action of the total gluing map on orientations does not depend on the matrix and on the mean value.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped ContDiff Topology RealInnerProductSpace unitInterval
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg SFT.Fredholm
open Polyfold.ZhouLine (IsTest1)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

/-! ## 1. Segments -/

section Seg

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  {T : FredholmOp E F} {S : FredholmOp G H} {A₀ A₁ : E ≃L[ℝ] G} {Γ₀ Γ₁ : F ≃L[ℝ] H}

theorem isCompact_of_near {A : E ≃L[ℝ] G} {Γ : F ≃L[ℝ] H} (h : Near A Γ T S) : IsCompactOperator (S.1 ∘L (A : E →L[ℝ] G) - (Γ : F →L[ℝ] H) ∘L T.1) := by
  have h2 : IsCompactOperator ((S.1 - (conjOp A Γ T).1) ∘L (A : E →L[ℝ] G)) := IsCompactOperator.comp_clm h (A : E →L[ℝ] G)
  refine (congrArg (fun f : E →L[ℝ] H => IsCompactOperator f) (ContinuousLinearMap.ext fun x => ?_)).mp h2
  change S.1 (A x) - (conjOp A Γ T).1 (A x) = S.1 (A x) - Γ (T.1 x)
  rw [conjOp_spec]

/-- **Two pairs of maps which are joined by segments of isomorphisms act in the same way on orientations.** -/
theorem glue_segment (h₀ : Near A₀ Γ₀ T S) (h₁ : Near A₁ Γ₁ T S) (hA : ∀ t : I, ∃ A : E ≃L[ℝ] G, ∀ v, A v = A₀ v + (t : ℝ) • (A₁ v - A₀ v)) (hΓ : ∀ t : I, ∃ Γ : F ≃L[ℝ] H, ∀ v, Γ v = Γ₀ v + (t : ℝ) • (Γ₁ v - Γ₀ v)) (r : Or T) : glue h₀ r = glue h₁ r := by
  choose A a using hA
  choose Γ g using hΓ
  have cA : Continuous fun t => (A t : E →L[ℝ] G) := by
    have e : (fun t => (A t : E →L[ℝ] G)) = fun t : I => (A₀ : E →L[ℝ] G) + (t : ℝ) • ((A₁ : E →L[ℝ] G) - A₀) := funext fun t => ContinuousLinearMap.ext (a t)
    rw [e]; exact continuous_const.add (continuous_subtype_val.smul continuous_const)
  have cΓ : Continuous fun t => (Γ t : F →L[ℝ] H) := by
    have e : (fun t => (Γ t : F →L[ℝ] H)) = fun t : I => (Γ₀ : F →L[ℝ] H) + (t : ℝ) • ((Γ₁ : F →L[ℝ] H) - Γ₀) := funext fun t => ContinuousLinearMap.ext (g t)
    rw [e]; exact continuous_const.add (continuous_subtype_val.smul continuous_const)
  have k : ∀ t, Near (A t) (Γ t) T S := fun t => by
    refine near_of_isCompact ?_
    have c0 := isCompact_of_near h₀
    have c1 := isCompact_of_near h₁
    refine (congrArg (fun f : E → H => IsCompactOperator f) (funext fun v => ?_)).mp (c0.add ((c1.sub c0).smul (t : ℝ)))
    change S.1 (A₀ v) - Γ₀ (T.1 v) + (t : ℝ) • (S.1 (A₁ v) - Γ₁ (T.1 v) - (S.1 (A₀ v) - Γ₀ (T.1 v))) = S.1 (A t v) - Γ t (T.1 v)
    rw [a, g, map_add, map_smul, map_sub]; module
  have ho : IsOrn (fun _ : I => S) fun t => glue (k t) r := IsOrn.glue (T := fun _ : I => T) continuous_const continuous_const cA cΓ k (isOrn_const r)
  have h2 := tr_eq_of_isOrn (f := fun _ : I => S) continuous_const ho 0 1 fun _ => Cpt.refl S
  rw [tr_self] at h2
  have e0 : glue h₀ r = glue (k 0) r := glue_congr _ _ (fun v => by rw [a, Icc.coe_zero, zero_smul, add_zero]) (fun v => by rw [g, Icc.coe_zero, zero_smul, add_zero]) r
  have e1 : glue h₁ r = glue (k 1) r := glue_congr _ _ (fun v => by rw [a, Icc.coe_one, one_smul, add_sub_cancel]) (fun v => by rw [g, Icc.coe_one, one_smul, add_sub_cancel]) r
  rw [e0, e1]; exact h2

end Seg

/-! ## 2. Convex combinations -/

section Mid

variable {ρ θ ρ' θ' : ℝ → ℝ}

theorem NeckMatrix.mC_nonneg (h : NeckMatrix ρ θ) (s : ℝ) : 0 ≤ mC ρ θ 1 s := by
  rw [mC, one_mul, one_mul]
  exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨by linarith [h.nonneg s, Real.pi_pos], h.le s⟩)

/-- Every smooth pair `(c, σ) ≠ 0` with `c, σ ≥ 0` which is `(1, 0)` on the left and `(0, 1)` on the right comes from a matrix of cut-off functions. -/
theorem NeckMatrix.exists_of {c e₂ : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (hσ : ContDiff ℝ ∞ e₂) (h0 : ∀ s, 0 ≤ c s) (h1 : ∀ s, 0 ≤ e₂ s) (h2 : ∀ s, 0 < c s + e₂ s) (hl : ∀ s, s ≤ -1 → c s = 1 ∧ e₂ s = 0) (hr : ∀ s, 1 ≤ s → c s = 0 ∧ e₂ s = 1) :
    ∃ ρ θ, NeckMatrix ρ θ ∧ (∀ s, mC ρ θ 1 s = c s) ∧ ∀ s, mS ρ θ 1 s = e₂ s := by
  have hq : ∀ s, 0 < c s * c s + e₂ s * e₂ s := fun s => by
    rcases (h0 s).eq_or_lt with h | h
    · have : 0 < e₂ s := by have := h2 s; rwa [← h, zero_add] at this
      nlinarith [mul_pos this this, mul_self_nonneg (c s)]
    · nlinarith [mul_pos h h, mul_self_nonneg (e₂ s)]
  let r : ℝ → ℝ := fun s => √(c s * c s + e₂ s * e₂ s)
  have r0 : ∀ s, 0 < r s := fun s => Real.sqrt_pos.2 (hq s)
  have r2 : ∀ s, r s * r s = c s * c s + e₂ s * e₂ s := fun s => Real.mul_self_sqrt (hq s).le
  have hd : ∀ s, 0 < r s + c s := fun s => by linarith [r0 s, h0 s]
  have sq : ContDiff ℝ ∞ fun s => c s * c s + e₂ s * e₂ s := (hc.mul hc).add (hσ.mul hσ)
  have rs : ContDiff ℝ ∞ r := sq.sqrt fun s => (hq s).ne'
  let x : ℝ → ℝ := fun s => e₂ s / (r s + c s)
  have x0 : ∀ s, 0 ≤ x s := fun s => div_nonneg (h1 s) (hd s).le
  have x1 : ∀ s, x s ≤ 1 := fun s => (div_le_one (hd s)).2 (by
    by_contra hh
    push Not at hh
    nlinarith [r0 s, h0 s, r2 s, mul_nonneg (h0 s) (r0 s).le, mul_pos (r0 s) (r0 s), mul_nonneg (h0 s) (h0 s)])
  have hx : ∀ s, x s * (r s + c s) = e₂ s := fun s => div_mul_cancel₀ _ (hd s).ne'
  have hw : ∀ s, 0 < 1 + x s ^ 2 := fun s => by positivity
  have hcos : ∀ s, Real.cos (Real.arctan (x s)) * Real.cos (Real.arctan (x s)) = 1 / (1 + x s ^ 2) := fun s => by rw [← _root_.sq, Real.cos_sq_arctan]
  have hsin : ∀ s, Real.sin (Real.arctan (x s)) = x s * Real.cos (Real.arctan (x s)) := fun s => by
    have hne := (Real.cos_arctan_pos (x s)).ne'
    have := Real.tan_arctan (x s)
    rw [Real.tan_eq_sin_div_cos, div_eq_iff hne] at this
    exact this
  have ex : ∀ s, Real.exp (1 * Real.log (r s)) = r s := fun s => by rw [one_mul, Real.exp_log (r0 s)]
  refine ⟨fun s => Real.log (r s), fun s => 2 * Real.arctan (x s), ⟨rs.log fun s => (r0 s).ne', contDiff_const.mul (Real.contDiff_arctan.comp (hσ.div (rs.add hc) fun s => (hd s).ne')), fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s => ?_, fun s => ?_⟩, fun s => ?_, fun s => ?_⟩
  · have e : r s = 1 := by
      change √(c s * c s + e₂ s * e₂ s) = 1
      rcases le_abs.1 hs with h | h
      · rw [(hr s h).1, (hr s h).2]; norm_num
      · rw [(hl s (by linarith)).1, (hl s (by linarith)).2]; norm_num
    change Real.log (r s) = 0
    rw [e, Real.log_one]
  · change 2 * Real.arctan (e₂ s / (r s + c s)) = 0
    rw [(hl s hs).2, zero_div, Real.arctan_zero, mul_zero]
  · have e : r s = 1 := by
      change √(c s * c s + e₂ s * e₂ s) = 1
      rw [(hr s hs).1, (hr s hs).2]; norm_num
    change 2 * Real.arctan (e₂ s / (r s + c s)) = _
    rw [e, (hr s hs).1, (hr s hs).2, add_zero, div_one, Real.arctan_one]; ring
  · have := Real.arctan_strictMono.monotone (x0 s)
    rw [Real.arctan_zero] at this
    change 0 ≤ 2 * Real.arctan (x s); linarith
  · have := Real.arctan_strictMono.monotone (x1 s)
    rw [Real.arctan_one] at this
    change 2 * Real.arctan (x s) ≤ _; linarith
  · change Real.exp (1 * Real.log (r s)) * Real.cos (1 * (2 * Real.arctan (x s))) = c s
    rw [ex, one_mul, Real.cos_two_mul, _root_.sq, hcos]
    have e := hx s
    have e2 := r2 s
    rw [← e] at e2
    have h3 := hw s
    field_simp
    have h4 : (r s + c s) * (r s - c s - x s ^ 2 * (r s + c s)) = 0 := by linear_combination e2
    have h5 := (mul_eq_zero.1 h4).resolve_left (hd s).ne'
    linear_combination h5
  · change Real.exp (1 * Real.log (r s)) * Real.sin (1 * (2 * Real.arctan (x s))) = e₂ s
    rw [ex, one_mul, Real.sin_two_mul, hsin]
    have e := hx s
    have e2 := r2 s
    rw [← e] at e2
    have h3 := hw s
    have h4 : (r s + c s) * (r s - c s - x s ^ 2 * (r s + c s)) = 0 := by linear_combination e2
    have h5 := (mul_eq_zero.1 h4).resolve_left (hd s).ne'
    have h6 : r s * (2 * (x s * Real.cos (Real.arctan (x s))) * Real.cos (Real.arctan (x s))) = r s * (2 * x s) * (1 / (1 + x s ^ 2)) := by rw [← hcos]; ring
    rw [h6, ← e]
    field_simp
    linear_combination x s * h5

/-- **The convex combinations** of two matrices of cut-off functions. -/
theorem NeckMatrix.exists_mid (h : NeckMatrix ρ θ) (h' : NeckMatrix ρ' θ') (t : I) :
    ∃ ρ₁ θ₁, NeckMatrix ρ₁ θ₁ ∧ (∀ s, mC ρ₁ θ₁ 1 s = mC ρ θ 1 s + t * (mC ρ' θ' 1 s - mC ρ θ 1 s)) ∧ ∀ s, mS ρ₁ θ₁ 1 s = mS ρ θ 1 s + t * (mS ρ' θ' 1 s - mS ρ θ 1 s) := by
  have t0 := t.2.1
  have t1 := t.2.2
  have pos : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ a + t * (b - a) := fun {a b} ha hb => by nlinarith [mul_nonneg t0 hb, mul_nonneg (sub_nonneg.2 t1) ha]
  have p := fun s => neckMatrix_pos (s := s) h ⟨zero_le_one, le_rfl⟩
  have p' := fun s => neckMatrix_pos (s := s) h' ⟨zero_le_one, le_rfl⟩
  refine NeckMatrix.exists_of ((h.smooth_mC 1).add (contDiff_const.mul ((h'.smooth_mC 1).sub (h.smooth_mC 1)))) ((h.smooth_mS 1).add (contDiff_const.mul ((h'.smooth_mS 1).sub (h.smooth_mS 1)))) (fun s => pos (h.mC_nonneg s) (h'.mC_nonneg s)) (fun s => pos (p s).1 (p' s).1) (fun s => ?_) (fun s hs => ?_) fun s hs => ?_
  · have h1 := (p s).2.1
    have h2 := (p' s).2.1
    rcases t0.eq_or_lt with e | e
    · change 0 < mC ρ θ 1 s + (t : ℝ) * (mC ρ' θ' 1 s - mC ρ θ 1 s) + (mS ρ θ 1 s + (t : ℝ) * (mS ρ' θ' 1 s - mS ρ θ 1 s))
      rw [← e]; linarith
    · nlinarith [mul_pos e h2, mul_nonneg (sub_nonneg.2 t1) h1.le]
  · change mC ρ θ 1 s + (t : ℝ) * (mC ρ' θ' 1 s - mC ρ θ 1 s) = 1 ∧ mS ρ θ 1 s + (t : ℝ) * (mS ρ' θ' 1 s - mS ρ θ 1 s) = 0
    rw [fc_left h hs, fs_left h hs, fc_left h' hs, fs_left h' hs]; constructor <;> ring
  · change mC ρ θ 1 s + (t : ℝ) * (mC ρ' θ' 1 s - mC ρ θ 1 s) = 0 ∧ mS ρ θ 1 s + (t : ℝ) * (mS ρ' θ' 1 s - mS ρ θ 1 s) = 1
    rw [fc_right h hs, fs_right h hs, fc_right h' hs, fs_right h' hs]; constructor <;> ring

end Mid

/-! ## 3. The total gluing map -/

section Tot

universe v

variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ} {b : OrthonormalBasis (Fin n) ℝ V} {J : ComplexStr V} {S : C(S¹, V →L[ℝ] V)} {k m : ℕ} {δ : ℝ} {hδ : 0 ≤ δ} (hs : IsLoopSmooth S)
  {ρ θ ρ' θ' : ℝ → ℝ} (h : NeckMatrix ρ θ) (h' : NeckMatrix ρ' θ') {lam lam' : (Fin n → H m hδ) →L[ℝ] kerLoops J S} {μ μ' : (ℝ → ℝ) → ℝ}

/-- **The convex combinations of two mean values.** -/
theorem IsAverage.mid (hl : IsAverage (b := b) hs lam μ) (hl' : IsAverage (b := b) hs lam' μ') (t : I) : IsAverage (b := b) hs (lam + (t : ℝ) • (lam' - lam)) fun χ => μ χ + t * (μ' χ - μ χ) where
  cut hχ a := by
    change lam _ + (t : ℝ) • (lam' _ - lam _) = _
    rw [hl.cut, hl'.cut]; module
  pos {χ} hχ h := by
    have h1 := hl.pos hχ h
    have h2 := hl'.pos hχ h
    have t0 := t.2.1
    have t1 := t.2.2
    rcases t0.eq_or_lt with e | e
    · change 0 < μ χ + (t : ℝ) * (μ' χ - μ χ); rw [← e]; linarith
    · nlinarith [mul_pos e h2, mul_nonneg (sub_nonneg.2 t1) h1.le]
  one {χ} hχ h := by
    rw [hl.one hχ h, hl'.one hχ h]; ring
  loc hf h1 u := by
    change lam _ + (t : ℝ) • (lam' _ - lam _) = lam u + (t : ℝ) • (lam' u - lam u)
    rw [hl.loc hf h1, hl'.loc hf h1]

variable {ρ₁ θ₁ : ℝ → ℝ} (h₁ : NeckMatrix ρ₁ θ₁)

theorem mulM_affine {t : ℝ} (hc : ∀ s, mC ρ₁ θ₁ 1 s = mC ρ θ 1 s + t * (mC ρ' θ' 1 s - mC ρ θ 1 s)) (hσ : ∀ s, mS ρ₁ θ₁ 1 s = mS ρ θ 1 s + t * (mS ρ' θ' 1 s - mS ρ θ 1 s)) (y : P n m hδ) :
    mulM n m hδ h₁ y = mulM n m hδ h y + t • (mulM n m hδ h' y - mulM n m hδ h y) := by
  refine Prod.ext (ext_ev fun i => ?_) (ext_ev fun i => ?_)
  · change ∀ᵐ x ∂CylinderSobolev.cyl, ev (mulM n m hδ h₁ y).1 i x = ev ((mulM n m hδ h y).1 + t • ((mulM n m hδ h' y).1 - (mulM n m hδ h y).1)) i x
    filter_upwards [ev_matL (h₁.mult_mC 1) (h₁.mult_mS 1) y i, ev_matL (h.mult_mC 1) (h.mult_mS 1) y i, ev_matL (h'.mult_mC 1) (h'.mult_mS 1) y i, ev_add (mulM n m hδ h y).1 (t • ((mulM n m hδ h' y).1 - (mulM n m hδ h y).1)) i, ev_smul t ((mulM n m hδ h' y).1 - (mulM n m hδ h y).1) i,
      ev_sub (mulM n m hδ h' y).1 (mulM n m hδ h y).1 i] with x a1 a2 a3 a4 a5 a6
    rw [a4, a5, a6, mulM_apply, mulM_apply, mulM_apply, a1.1, a2.1, a3.1, hc, hσ]; ring
  · change ∀ᵐ x ∂CylinderSobolev.cyl, ev (mulM n m hδ h₁ y).2 i x = ev ((mulM n m hδ h y).2 + t • ((mulM n m hδ h' y).2 - (mulM n m hδ h y).2)) i x
    filter_upwards [ev_matL (h₁.mult_mC 1) (h₁.mult_mS 1) y i, ev_matL (h.mult_mC 1) (h.mult_mS 1) y i, ev_matL (h'.mult_mC 1) (h'.mult_mS 1) y i, ev_add (mulM n m hδ h y).2 (t • ((mulM n m hδ h' y).2 - (mulM n m hδ h y).2)) i, ev_smul t ((mulM n m hδ h' y).2 - (mulM n m hδ h y).2) i,
      ev_sub (mulM n m hδ h' y).2 (mulM n m hδ h y).2 i] with x a1 a2 a3 a4 a5 a6
    rw [a4, a5, a6, mulM_apply, mulM_apply, mulM_apply, a1.2, a2.2, a3.2, hc, hσ]; ring

theorem cutL_affine {χ χ' χ₁ : ℝ → ℝ} (h0 : IsTest1 χ) (h0' : IsTest1 χ') (h1 : IsTest1 χ₁) {t : ℝ} (e : ∀ s, χ₁ s = χ s + t * (χ' s - χ s)) (a : kerLoops J S) : cutL b J m hδ hs h1 a = cutL b J m hδ hs h0 a + t • (cutL b J m hδ hs h0' a - cutL b J m hδ hs h0 a) := ext_ev fun i => by
  filter_upwards [ev_cutL (b := b) (m := m) (hδ := hδ) hs h1 a i, ev_cutL (b := b) (m := m) (hδ := hδ) hs h0 a i, ev_cutL (b := b) (m := m) (hδ := hδ) hs h0' a i, ev_add (cutL b J m hδ hs h0 a) (t • (cutL b J m hδ hs h0' a - cutL b J m hδ hs h0 a)) i, ev_smul t (cutL b J m hδ hs h0' a - cutL b J m hδ hs h0 a) i,
    ev_sub (cutL b J m hδ hs h0' a) (cutL b J m hδ hs h0 a) i] with x a1 a2 a3 a4 a5 a6
  rw [a4, a5, a6, a1, a2, a3, e]; ring

variable [FiniteDimensional ℝ (kerLoops J S)] {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]

/-- The total gluing map is affine in the matrix. -/
theorem totL_affine {t : ℝ} (hc : ∀ s, mC ρ₁ θ₁ 1 s = mC ρ θ 1 s + t * (mC ρ' θ' 1 s - mC ρ θ 1 s)) (hσ : ∀ s, mS ρ₁ θ₁ 1 s = mS ρ θ 1 s + t * (mS ρ' θ' 1 s - mS ρ θ 1 s)) (R : ℝ) (x : P n m hδ × (kerLoops J S × U)) :
    totL lam hs b U h₁ R x = totL lam hs b U h R x + t • (totL lam hs b U h' R x - totL lam hs b U h R x) := by
  rw [totL_apply, totL_apply, totL_apply, mulM_affine h h' h₁ hc hσ,
    cutL_affine hs (test_w₀ h) (test_w₀ h') (test_w₀ h₁) (t := t) (fun s => by rw [w₀, w₀, w₀, hc, hσ]; ring), cutL_affine hs (test_w₁ h) (test_w₁ h') (test_w₁ h₁) (t := t) (fun s => by rw [w₁, w₁, w₁, hc, hσ]; ring),
    cutL_affine hs (test_kR h R) (test_kR h' R) (test_kR h₁ R) (t := t) (fun s => by rw [kR, kR, kR, w₀, w₀, w₀, hc, hσ]; ring)]
  set y := B n m hδ R x.1
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · change ((mulM n m hδ h y).1 + t • ((mulM n m hδ h' y).1 - (mulM n m hδ h y).1)) + _ = _ + t • (_ - _)
    module
  · change x.2.2 = x.2.2 + t • (x.2.2 - x.2.2); module
  · change ((mulM n m hδ h y).2 + t • ((mulM n m hδ h' y).2 - (mulM n m hδ h y).2)) + _ = _ + t • (_ - _)
    module
  · change avP lam y = avP lam y + t • (avP lam y - avP lam y); module

/-- The total gluing map is affine in the mean value. -/
theorem totL_affine_lam (t : ℝ) (R : ℝ) (x : P n m hδ × (kerLoops J S × U)) :
    totL (lam + t • (lam' - lam)) hs b U h R x = totL lam hs b U h R x + t • (totL lam' hs b U h R x - totL lam hs b U h R x) := by
  rw [totL_apply, totL_apply, totL_apply]
  set y := B n m hδ R x.1
  have e : avP (lam + t • (lam' - lam)) y = avP lam y + t • (avP lam' y - avP lam y) := by
    change (1 / 2 : ℝ) • (lam (y.1 + y.2) + t • (lam' (y.1 + y.2) - lam (y.1 + y.2))) = (1 / 2 : ℝ) • lam (y.1 + y.2) + t • ((1 / 2 : ℝ) • lam' (y.1 + y.2) - (1 / 2 : ℝ) • lam (y.1 + y.2)); module
  rw [e, map_add, map_smul, map_sub, map_add, map_smul, map_sub]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · change _ = _ + t • (_ - _)
    module
  · change x.2.2 = x.2.2 + t • (x.2.2 - x.2.2); module
  · change _ = _ + t • (_ - _)
    module
  · rfl

variable {lam lam' : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S}

/-- **The action of the total gluing map on orientations does not depend on the matrix of cut-off functions and on the mean value.** -/
theorem glue_tot_eq (hl : IsAverage (b := b) hs lam μ) (hl' : IsAverage (b := b) hs lam' μ') {R : ℝ} (hR : 4 ≤ R) {T : FredholmOp (P n (k + 1) hδ × (kerLoops J S × U)) (P n k hδ)} {T' : FredholmOp (((Fin n → H (k + 1) hδ) × U) × ((Fin n → H (k + 1) hδ) × kerLoops J S)) (P n k hδ)}
    (e : Near (totE hs h hl U hR) ((B n k hδ R).trans (mulM n k hδ h)) T T') (e' : Near (totE hs h' hl' U hR) ((B n k hδ R).trans (mulM n k hδ h')) T T') (e'' : Near (totE hs h' hl U hR) ((B n k hδ R).trans (mulM n k hδ h')) T T') (r : Or T) : glue e r = glue e' r := by
  refine (glue_segment e e'' (fun t => ?_) (fun t => ?_) r).trans (glue_segment e'' e' (fun t => ?_) (fun t => ?_) r)
  · obtain ⟨ρ₁, θ₁, h₁, hc, hσ⟩ := h.exists_mid h' t
    exact ⟨totE hs h₁ hl U hR, totL_affine hs h h' h₁ hc hσ R⟩
  · obtain ⟨ρ₁, θ₁, h₁, hc, hσ⟩ := h.exists_mid h' t
    exact ⟨(B n k hδ R).trans (mulM n k hδ h₁), fun y => mulM_affine h h' h₁ hc hσ (B n k hδ R y)⟩
  · exact ⟨totE hs h' (hl.mid hs hl' t) U hR, totL_affine_lam hs h' t R⟩
  · exact ⟨(B n k hδ R).trans (mulM n k hδ h'), fun y => by rw [sub_self, smul_zero, add_zero]⟩

end Tot

end SFT.Orientation
