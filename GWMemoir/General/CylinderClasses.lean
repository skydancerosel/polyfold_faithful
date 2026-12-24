import GWMemoir.P1WId9
import GWMemoir.G2B1
import GWMemoir.GwIsoQOutScReg
import GWMemoir.NeckModels

/-!
# Functions on the cylinder: multipliers and derivatives

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.3: the weighted spaces
`H^{k,δ}(ℝ × S¹)` and Proposition 4.15 (p. 109), written for functions instead of classes.  An
element of `H^{k,δ}`, `k ≥ 2`, has one continuous `1`-periodic representative; all statements of
this file are about such functions.

* `CylClass k δ F`: `F : ℝ × ℝ → V` is continuous, `1`-periodic in `t`, and its coordinates
  are of class `H^{k,δ}(ℝ × S¹)`.
* `IsMultiplier ρ A`: `A` is smooth and periodic, with all derivatives `O(e^{-ρ|s|})`;
  **`IsMultiplier.mul`**: `A · H^{k,δ} ⊆ H^{k,δ+ρ}` for every `k`.
  `isMultiplier_polar`: `a(e^{-2π(s+it)})` for `a` smooth with compact support on `ℂ`, with
  `ρ = 0`, and `ρ = 2π` when `a(0) = 0`.
* `endClass_mul`, `endClass_mul_zero`, `endClass_polar`: smooth functions of `e^{-2π(s+it)}` act on
  the class at the end `s → ∞`; `cylH_glue`: the local class and the class at the end.
* `CylClass.contDiff_one`, `CylClass.fderiv_s`, `CylClass.fderiv_t`: functions of class `k + 1 ≥ 3`
  are `C¹` and their partial derivatives are of class `k`.

The solution operator is in `GWMemoir.General.CylinderSolution`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real NNReal
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

/-! ## 1. Weak derivatives of products -/

section Weak

variable {δ : ℝ} {k : ℕ}

/-- A smooth periodic function with all derivatives `O(e^{-ρ|s|})`. -/
structure IsMultiplier (ρ : ℝ) (A : ℝ × ℝ → ℝ) : Prop where
  smPer : SmPer A
  bound : ∀ a b, ∃ C, ∀ x, |pD a b A x| ≤ C * wt (-ρ) x

lemma IsMultiplier.ds {ρ : ℝ} {A : ℝ × ℝ → ℝ} (h : IsMultiplier ρ A) : IsMultiplier ρ (Ds A) :=
  ⟨h.smPer.ds, fun a b => by rw [← pD_succ_s h.smPer.1]; exact h.bound (a + 1) b⟩

lemma IsMultiplier.dt {ρ : ℝ} {A : ℝ × ℝ → ℝ} (h : IsMultiplier ρ A) : IsMultiplier ρ (Dt A) :=
  ⟨h.smPer.dt, fun a b => by rw [← pD_succ_t]; exact h.bound a (b + 1)⟩

lemma ds_mul {A φ : ℝ × ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (hφ : ContDiff ℝ ∞ φ) (x : ℝ × ℝ) :
    Ds (fun y => A y * φ y) x = A x * Ds φ x + Ds A x * φ x := by
  simp only [Ds]
  rw [fderiv_fun_mul (hA.differentiable (by simp) x) (hφ.differentiable (by simp) x)]
  simp; ring

lemma dt_mul {A φ : ℝ × ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (hφ : ContDiff ℝ ∞ φ) (x : ℝ × ℝ) :
    Dt (fun y => A y * φ y) x = A x * Dt φ x + Dt A x * φ x := by
  simp only [Dt]
  rw [fderiv_fun_mul (hA.differentiable (by simp) x) (hφ.differentiable (by simp) x)]
  simp; ring

lemma hasWeakDeriv_mul_s {A u g : ℝ × ℝ → ℝ} (hA : SmPer A) (hu : MemLp u 2 cyl)
    (hg : MemLp g 2 cyl) (h : HasWeakDeriv 1 0 u g) :
    HasWeakDeriv 1 0 (fun x => A x * u x) (fun x => A x * g x + Ds A x * u x) := fun φ hφ => by
  have hAφ : IsTest fun x => A x * φ x := hφ.mul_smPer hA
  have hdφ : IsTest fun x => Ds A x * φ x := hφ.mul_smPer hA.ds
  have h1 := h _ hAφ
  simp only [pD, Function.iterate_one, Function.iterate_zero, id] at h1 ⊢
  have e : ∀ x, A x * u x * Ds φ x =
      u x * Ds (fun y => A y * φ y) x - u x * (Ds A x * φ x) := fun x => by
    rw [ds_mul hA.1 hφ.smooth]; ring
  simp only [e]
  rw [show (∫ x, (u x * Ds (fun y => A y * φ y) x - u x * (Ds A x * φ x)) ∂cyl) = _ from
    integral_sub (hu.integrable_mul (hAφ.ds.memLp 2)) (hu.integrable_mul (hdφ.memLp 2)), h1]
  have e2 : ∀ x, (A x * g x + Ds A x * u x) * φ x =
      g x * (A x * φ x) + u x * (Ds A x * φ x) := fun x => by ring
  simp only [e2]
  rw [show (∫ x, (g x * (A x * φ x) + u x * (Ds A x * φ x)) ∂cyl) = _ from
    integral_add (hg.integrable_mul (hAφ.memLp 2)) (hu.integrable_mul (hdφ.memLp 2))]
  ring

lemma hasWeakDeriv_mul_t {A u g : ℝ × ℝ → ℝ} (hA : SmPer A) (hu : MemLp u 2 cyl)
    (hg : MemLp g 2 cyl) (h : HasWeakDeriv 0 1 u g) :
    HasWeakDeriv 0 1 (fun x => A x * u x) (fun x => A x * g x + Dt A x * u x) := fun φ hφ => by
  have hAφ : IsTest fun x => A x * φ x := hφ.mul_smPer hA
  have hdφ : IsTest fun x => Dt A x * φ x := hφ.mul_smPer hA.dt
  have h1 := h _ hAφ
  simp only [pD, Function.iterate_one, Function.iterate_zero, id] at h1 ⊢
  have e : ∀ x, A x * u x * Dt φ x =
      u x * Dt (fun y => A y * φ y) x - u x * (Dt A x * φ x) := fun x => by
    rw [dt_mul hA.1 hφ.smooth]; ring
  simp only [e]
  rw [show (∫ x, (u x * Dt (fun y => A y * φ y) x - u x * (Dt A x * φ x)) ∂cyl) = _ from
    integral_sub (hu.integrable_mul (hAφ.dt.memLp 2)) (hu.integrable_mul (hdφ.memLp 2)), h1]
  have e2 : ∀ x, (A x * g x + Dt A x * u x) * φ x =
      g x * (A x * φ x) + u x * (Dt A x * φ x) := fun x => by ring
  simp only [e2]
  rw [show (∫ x, (g x * (A x * φ x) + u x * (Dt A x * φ x)) ∂cyl) = _ from
    integral_add (hg.integrable_mul (hAφ.memLp 2)) (hu.integrable_mul (hdφ.memLp 2))]
  ring

/-- Order `k + 1` from the function and its two first derivatives. -/
lemma memH_succ {f gs gt : ℝ × ℝ → ℝ} (h0 : MemLp (fun x => wt δ x * f x) 2 cyl)
    (hs : HasWeakDeriv 1 0 f gs) (ht : HasWeakDeriv 0 1 f gt) (hs' : MemH k δ gs)
    (ht' : MemH k δ gt) : MemH (k + 1) δ f := by
  intro a b hab
  rcases a with _ | a
  · rcases b with _ | b
    · exact ⟨f, hasWeakDeriv_zero f, h0⟩
    · obtain ⟨g, hg, hgw⟩ := ht' 0 b (by omega)
      refine ⟨g, fun φ hφ => ?_, hgw⟩
      have h1 := ht (pD 0 b φ) (hφ.pD 0 b)
      have h2 := hg φ hφ
      have e : pD 0 1 (pD 0 b φ) = pD 0 (b + 1) φ := by
        simp only [pD, Function.iterate_zero, id, Function.iterate_succ_apply']
      rw [e, h2] at h1
      rw [h1]; ring
  · obtain ⟨g, hg, hgw⟩ := hs' a b (by omega)
    refine ⟨g, fun φ hφ => ?_, hgw⟩
    have h1 := hs (pD a b φ) (hφ.pD a b)
    have h2 := hg φ hφ
    have e : pD 1 0 (pD a b φ) = pD (a + 1) b φ := by
      simp only [pD, Function.iterate_zero, id, Function.iterate_succ_apply']
    rw [e, h2] at h1
    rw [h1]; ring

lemma memLp_wt_mul {ρ : ℝ} {A : ℝ × ℝ → ℝ} (hA : IsMultiplier ρ A) {f : ℝ × ℝ → ℝ}
    (hf : MemLp f 2 cyl) (h : MemLp (fun x => wt δ x * f x) 2 cyl) :
    MemLp (fun x => wt (δ + ρ) x * (A x * f x)) 2 cyl := by
  obtain ⟨C, hC⟩ := hA.bound 0 0
  refine (h.const_mul C).of_le ((continuous_wt _).aestronglyMeasurable.mul
    (hA.smPer.1.continuous.aestronglyMeasurable.mul hf.1)) (Eventually.of_forall fun x => ?_)
  have h1 : |A x| ≤ C * wt (-ρ) x := by simpa using hC x
  have h2 : wt (δ + ρ) x * wt (-ρ) x = wt δ x := by
    simp only [wt, ← Real.exp_add]; congr 1; ring
  have hC0 : 0 ≤ C * wt (-ρ) x := (abs_nonneg _).trans h1
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (wt_pos _ _)]
  calc wt (δ + ρ) x * (|A x| * |f x|) ≤ wt (δ + ρ) x * (C * wt (-ρ) x * |f x|) := by
        gcongr; exact (wt_pos _ _).le
    _ = C * (wt δ x * |f x|) := by rw [← h2]; ring
    _ ≤ |C| * (wt δ x * |f x|) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (mul_nonneg (wt_pos _ _).le (abs_nonneg _))

/-- `f` with its weighted integrability and its weak derivatives. -/
lemma cylH_zero_spec {f : ℝ × ℝ → ℝ} (h : P1WiH k δ f) :
    MemLp (fun x => wt δ x * f x) 2 cyl := by
  obtain ⟨hδ, a, ha⟩ := h
  refine (dv_spec (H.toSub a) (CylinderSobolev.idx0 k)).2.ae_eq ?_
  filter_upwards [dv_idx0 (H.toSub a), ha] with x h1 h2
  rw [h1]; exact congrArg (wt δ x * ·) h2

/-- **Multipliers**: `A · H^{k,δ} ⊆ H^{k,δ+ρ}`. -/
theorem IsMultiplier.mul {ρ : ℝ} (hρ : 0 ≤ ρ) : ∀ {k : ℕ} {A f : ℝ × ℝ → ℝ},
    IsMultiplier ρ A → P1WiH k δ f → P1WiH k (δ + ρ) fun x => A x * f x := by
  intro k
  induction k with
  | zero =>
    intro A f hA hf
    have hw := memLp_wt_mul hA hf.memLp (cylH_zero_spec hf)
    have hδ : 0 ≤ δ := hf.choose
    refine p1wi_H_of (add_nonneg hδ hρ) (memLp_of_weighted (add_nonneg hδ hρ) hw) ?_
    intro a b hab
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    exact ⟨_, hasWeakDeriv_zero _, hw⟩
  | succ k ih =>
    intro A f hA hf
    have hw := memLp_wt_mul hA hf.memLp (cylH_zero_spec hf)
    obtain ⟨hδ, a, ha⟩ := id hf
    have hL := memLp_of_weighted (add_nonneg hδ hρ) hw
    refine p1wi_H_of (add_nonneg hδ hρ) hL ?_
    have hfk : P1WiH k δ f := hf.mono (Nat.le_succ k)
    have gs : P1WiH k δ (H.val (dsH k hδ a) : ℝ × ℝ → ℝ) := ⟨hδ, _, ae_eq_refl _⟩
    have gt : P1WiH k δ (H.val (dtH k hδ a) : ℝ × ℝ → ℝ) := ⟨hδ, _, ae_eq_refl _⟩
    have ws : HasWeakDeriv 1 0 f (H.val (dsH k hδ a) : ℝ × ℝ → ℝ) :=
      (dv_spec (H.toSub a) (idxS k)).1.congr_ae ha (coeFn_dsH a).symm
    have wt' : HasWeakDeriv 0 1 f (H.val (dtH k hδ a) : ℝ × ℝ → ℝ) :=
      (dv_spec (H.toSub a) (idxT k)).1.congr_ae ha (coeFn_dtH a).symm
    exact memH_succ hw (hasWeakDeriv_mul_s hA.smPer hf.memLp gs.memLp ws)
      (hasWeakDeriv_mul_t hA.smPer hf.memLp gt.memLp wt')
      ((ih hA gs).add (ih hA.ds hfk)).memH ((ih hA gt).add (ih hA.dt hfk)).memH

lemma smPer_pD {A : ℝ × ℝ → ℝ} (h : SmPer A) (a b : ℕ) : SmPer (pD a b A) := by
  have ht : ∀ b, SmPer (Dt^[b] A) := fun b => by
    induction b with
    | zero => exact h
    | succ b ih => rw [Function.iterate_succ_apply']; exact ih.dt
  induction a with
  | zero => exact ht b
  | succ a ih => rw [pD, Function.iterate_succ_apply']; exact ih.ds

/-- A multiplier with decay `ρ > δ` is an element of every `H^{k,δ}`. -/
theorem IsMultiplier.memClass {ρ : ℝ} {A : ℝ × ℝ → ℝ} (h : IsMultiplier ρ A) (hδ : 0 ≤ δ)
    (hρ : δ < ρ) : P1WiH k δ A := by
  have key : ∀ a b, MemLp (fun x => wt δ x * pD a b A x) 2 cyl := fun a b => by
    obtain ⟨C, hC⟩ := h.bound a b
    refine ((memLp_wt_neg (δ := ρ - δ) (by linarith)).const_mul C).of_le
      ((continuous_wt _).mul (smPer_pD h.smPer a b).1.continuous).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    have h2 : wt δ x * wt (-ρ) x = wt (-(ρ - δ)) x := by
      simp only [wt, ← Real.exp_add]; congr 1; ring
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (wt_pos _ _)]
    calc wt δ x * |pD a b A x| ≤ wt δ x * (C * wt (-ρ) x) :=
          mul_le_mul_of_nonneg_left (hC x) (wt_pos _ _).le
      _ = C * wt (-(ρ - δ)) x := by rw [← h2]; ring
      _ ≤ |C| * wt (-(ρ - δ)) x := mul_le_mul_of_nonneg_right (le_abs_self C) (wt_pos _ _).le
  exact p1wi_H_of hδ (memLp_of_weighted hδ (by simpa using key 0 0))
    fun a b _ => ⟨pD a b A, h.smPer.hasWeakDeriv a b, key a b⟩

end Weak

/-! ## 2. Smooth functions of `z = e^{-2π(s+it)}` as multipliers -/

section Polar

lemma ePol_zero : ePol 0 = expPolar := by funext p; simp [ePol]

/-- `|G(e^{-2π(s+it)})| ≤ C e^{-2π|s|}` for `G` in the class `NeckCls r`. -/
lemma neckCls_polar_bound {r : ℝ} {G : ℂ → ℝ} (hG : NeckCls r G) :
    ∃ C, ∀ x : ℝ × ℝ, |G (expPolar x)| ≤ C * wt (-(2 * π)) x := by
  obtain ⟨M, hM⟩ := hG.bound
  have hM0 : 0 ≤ M := by
    have := (abs_nonneg _).trans (hM 1); simpa using this
  set r' := |r| + 1
  have hr' : 0 < r' := by positivity
  refine ⟨M * (1 + r' ^ 2), fun x => ?_⟩
  have hn : ‖expPolar x‖ = Real.exp (-2 * π * x.1) := norm_expPolar x
  by_cases hx : r < ‖expPolar x‖
  · rw [hG.vanish _ hx, abs_zero]
    exact mul_nonneg (by positivity) (wt_pos _ _).le
  · push Not at hx
    refine (hM _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hM0
    rcases le_total 0 x.1 with hs | hs
    · have e : wt (-(2 * π)) x = ‖expPolar x‖ := by
        rw [hn, wt, abs_of_nonneg hs]; congr 1; ring
      rw [e]
      nlinarith [norm_nonneg (expPolar x), sq_nonneg r',
        mul_nonneg (sq_nonneg r') (norm_nonneg (expPolar x))]
    · have hle : ‖expPolar x‖ ≤ r' := hx.trans ((le_abs_self r).trans (by simp [r']))
      have e : wt (-(2 * π)) x * ‖expPolar x‖ = 1 := by
        rw [hn, wt, abs_of_nonpos hs, ← Real.exp_add]
        convert Real.exp_zero using 2; ring
      have hp := wt_pos (-(2 * π)) x
      have h0 := norm_nonneg (expPolar x)
      have h1 : ‖expPolar x‖ = wt (-(2 * π)) x * ‖expPolar x‖ ^ 2 := by
        rw [sq, ← mul_assoc, e, one_mul]
      calc ‖expPolar x‖ = wt (-(2 * π)) x * ‖expPolar x‖ ^ 2 := h1
        _ ≤ wt (-(2 * π)) x * r' ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hle 2) hp.le
        _ ≤ (1 + r' ^ 2) * wt (-(2 * π)) x := by nlinarith

/-- **`a(e^{-2π(s+it)})` with `a` smooth, of compact support, `a(0) = 0`**: decay `e^{-2π|s|}`. -/
theorem isMultiplier_polar_zero {r : ℝ} {a : ℂ → ℝ} (ha : NeckCls r a) :
    IsMultiplier (2 * π) fun p => a (expPolar p) := by
  have hsp : SmPer (a ∘ ePol 0) :=
    ⟨ha.smooth.comp (contDiff_ePol 0), fun s t => by simp only [comp_apply, ePol_add_one]⟩
  rw [ePol_zero] at hsp
  refine ⟨hsp, fun i j => ?_⟩
  obtain ⟨G, hG, e⟩ := pD_comp_ePol ha 0 i j
  rw [ePol_zero] at e
  obtain ⟨C, hC⟩ := neckCls_polar_bound hG
  exact ⟨C, fun x => by rw [show (fun p => a (expPolar p)) = a ∘ expPolar from rfl, e]; exact hC x⟩

lemma neckCls_dir {r : ℝ} {a : ℂ → ℝ} (ha : ContDiff ℝ ∞ a) (hr : ∀ w : ℂ, r < ‖w‖ → a w = 0)
    (c : ℂ) : NeckCls r (dirH c a) where
  smooth := (ha.fderiv_right (m := ∞) le_rfl).clm_apply (contDiff_const.mul contDiff_id)
  zero := by simp [dirH]
  vanish w hw := by
    have hev : a =ᶠ[𝓝 w] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hw] with x hx
      exact hr x hx
    simp [dirH, hev.fderiv_eq]

/-- **`a(e^{-2π(s+it)})` with `a` smooth, of compact support**: bounded with all derivatives. -/
theorem isMultiplier_polar {r : ℝ} {a : ℂ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hr : ∀ w : ℂ, r < ‖w‖ → a w = 0) : IsMultiplier 0 fun p => a (expPolar p) := by
  have hsp : SmPer (a ∘ ePol 0) :=
    ⟨ha.comp (contDiff_ePol 0), fun s t => by simp only [comp_apply, ePol_add_one]⟩
  have hd : Differentiable ℝ a := ha.differentiable (by simp)
  have hw0 : ∀ x : ℝ × ℝ, wt (-0) x = 1 := fun x => by simp [wt]
  have fin : ∀ {G : ℂ → ℝ}, NeckCls r G → ∀ i j, ∃ C, ∀ x, |pD i j (G ∘ ePol 0) x| ≤
      C * wt (-0) x := fun {G} hG i j => by
    obtain ⟨G', hG', e⟩ := pD_comp_ePol hG 0 i j
    obtain ⟨C, hC⟩ := neckCls_polar_bound hG'
    refine ⟨|C|, fun x => ?_⟩
    rw [e, hw0, mul_one, ePol_zero]
    refine (hC x).trans ((le_abs_self _).trans ?_)
    rw [abs_mul, abs_of_pos (wt_pos _ _)]
    refine mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)
    nlinarith [Real.pi_pos, abs_nonneg x.1]
  have e0 : (fun p => a (expPolar p)) = a ∘ ePol 0 := by rw [ePol_zero]; rfl
  rw [e0]
  refine ⟨hsp, fun i j => ?_⟩
  rcases j with _ | j
  · rcases i with _ | i
    · have hc : HasCompactSupport a := by
        refine (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset (isClosed_tsupport a) ?_
        refine closure_minimal (fun w hw => ?_) Metric.isClosed_closedBall
        rw [Metric.mem_closedBall, dist_zero_right]
        by_contra hc
        exact hw (hr w (not_le.1 hc))
      obtain ⟨M, hM⟩ := ha.continuous.bounded_above_of_compact_support hc
      exact ⟨M, fun x => by rw [hw0, mul_one]; exact hM _⟩
    · obtain ⟨C, hC⟩ := fin (neckCls_dir ha hr (-2 * π)) i 0
      refine ⟨C, fun x => ?_⟩
      rw [pD_succ_s hsp.1, Ds_comp_ePol hd]
      exact hC x
  · obtain ⟨C, hC⟩ := fin (neckCls_dir ha hr (-2 * π * Complex.I)) i j
    refine ⟨C, fun x => ?_⟩
    rw [pD_succ_t, Dt_comp_ePol hd]
    exact hC x

/-- A function which is smooth near `0` agrees near `0` with a smooth function of compact
support. -/
lemma exists_smooth_germ {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {a : ℂ → W}
    (ha : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ a z) : ∃ (b : ℂ → W) (r : ℝ), ContDiff ℝ ∞ b ∧
      (∀ w : ℂ, r < ‖w‖ → b w = 0) ∧ ∀ᶠ z in 𝓝 0, b z = a z := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 ha
  set f : ContDiffBump (0 : ℂ) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨fun z => f z • a z, ε / 2, ?_, fun w hw => ?_, ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ Metric.ball (0 : ℂ) ε
    · exact f.contDiff.contDiffAt.smul (hb z hz)
    · have h0 : (fun z => f z • a z) =ᶠ[𝓝 z] fun _ => 0 := by
        have hz' : z ∉ tsupport f := by
          rw [f.tsupport_eq]
          intro h
          rw [Metric.mem_closedBall] at h
          rw [Metric.mem_ball, not_lt] at hz
          have h' : dist z 0 ≤ ε / 2 := h
          linarith
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz'] with y hy
        rw [hy]; simp
      exact contDiffAt_const.congr_of_eventuallyEq h0
  · have h1 : f w = 0 := f.zero_of_le_dist (by rw [dist_zero_right]; exact hw.le)
    simp only [h1, zero_smul]
  · filter_upwards [f.eventuallyEq_one] with z hz
    rw [hz]; simp

/-- Small `z = e^{-2π(s+it)}` are large `s`. -/
lemma eventually_polar {P : ℂ → Prop} (h : ∀ᶠ z in 𝓝 0, P z) :
    ∃ s₁ : ℝ, ∀ p : ℝ × ℝ, s₁ ≤ p.1 → P (expPolar p) := by
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff_ball.1 h
  refine ⟨-Real.log ε / (2 * π) + 1, fun p hp => hP _ ?_⟩
  have h2 : (0 : ℝ) < 2 * π := by positivity
  rw [Metric.mem_ball, dist_zero_right, norm_expPolar, ← Real.lt_log_iff_exp_lt hε]
  have h3 : -Real.log ε / (2 * π) < p.1 := by linarith
  rw [div_lt_iff₀ h2] at h3
  linarith

end Polar

/-! ## 3. Classes at the end -/

section End

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ} {δ : ℝ}

/-- The transition function `β`. -/
local notation "β" => Real.smoothTransition

lemma endClass_mul_aux {ρ : ℝ} (hρ : 0 ≤ ρ) {b : ℂ → V →L[ℝ] W} (hb : Continuous b)
    (hm : ∀ (ℓ : W →L[ℝ] ℝ) (v : V), IsMultiplier ρ fun p => ℓ (b (expPolar p) v))
    {F : ℝ × ℝ → V} (hF : P1WiEnd k δ F) :
    P1WiEnd k (δ + ρ) fun p => b (expPolar p) (F p) := by
  have hδ := hF.nonneg
  obtain ⟨s₀, h1, h2, h3⟩ := hF
  refine ⟨s₀, fun p hp => (hb.comp continuous_expPolar).continuousAt.clm_apply (h1 p hp),
    fun s t hs => by simp only [expPolar_add_one, h2 s t hs], fun s hs ℓ => ?_⟩
  have h4 := P1WiH.sum (k := k) Finset.univ (add_nonneg hδ hρ) fun i _ =>
    (hm ℓ (Module.finBasis ℝ V i)).mul hρ (h3 s hs (p1wiCo V i))
  refine h4.congr' fun p => ?_
  change _ = β (p.1 - s) * ℓ (b (expPolar p) (F p))
  conv_rhs => rw [← p1wiCo_sum (F p)]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Smooth matrices act on the class at the end.** -/
theorem endClass_mul {A : ℂ → V →L[ℝ] W} (hA : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ A z)
    {F : ℝ × ℝ → V} (hF : P1WiEnd k δ F) : P1WiEnd k δ fun p => A (expPolar p) (F p) := by
  obtain ⟨b, r, hb, hr, he⟩ := exists_smooth_germ hA
  obtain ⟨s₁, hs₁⟩ := eventually_polar he
  have h := endClass_mul_aux le_rfl hb.continuous (fun ℓ v => isMultiplier_polar (r := r)
    (a := fun z => ℓ (b z v)) (ℓ.contDiff.comp (hb.clm_apply contDiff_const))
    fun w hw => by simp only [hr w hw, zero_apply, map_zero]) hF
  rw [add_zero] at h
  exact h.congr (s₁ := s₁) fun p hp => by simp only [hs₁ p hp]

/-- **Smooth matrices which vanish at the point raise the weight by `2π`.** -/
theorem endClass_mul_zero {A : ℂ → V →L[ℝ] W} (hA : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ A z)
    (hA0 : A 0 = 0) {F : ℝ × ℝ → V} (hF : P1WiEnd k δ F) :
    P1WiEnd k (δ + 2 * π) fun p => A (expPolar p) (F p) := by
  obtain ⟨b, r, hb, hr, he⟩ := exists_smooth_germ hA
  obtain ⟨s₁, hs₁⟩ := eventually_polar he
  have h := endClass_mul_aux (by positivity) hb.continuous
    (fun ℓ v => isMultiplier_polar_zero (r := r)
    (a := fun z => ℓ (b z v)) ⟨ℓ.contDiff.comp (hb.clm_apply contDiff_const),
      by simp only [he.self_of_nhds, hA0, zero_apply, map_zero],
      fun w hw => by simp only [hr w hw, zero_apply, map_zero]⟩) hF
  exact h.congr (s₁ := s₁) fun p hp => by simp only [hs₁ p hp]

/-- **A smooth function of `z = e^{-2π(s+it)}` with value `0` at `0`** is of every class
`(k, δ)`, `δ < 2π`, at the end. -/
theorem endClass_polar {a : ℂ → W} (ha : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ a z) (h0 : a 0 = 0)
    (hδ : 0 ≤ δ) (hδ' : δ < 2 * π) : P1WiEnd k δ fun p => a (expPolar p) := by
  obtain ⟨b, r, hb, hr, he⟩ := exists_smooth_germ ha
  obtain ⟨s₁, hs₁⟩ := eventually_polar he
  have h : P1WiEnd k δ fun p => b (expPolar p) := by
    refine ⟨0, fun p _ => (hb.continuous.comp continuous_expPolar).continuousAt,
      fun s t _ => by simp only [expPolar_add_one], fun s _ ℓ => ?_⟩
    have hm := isMultiplier_polar_zero (r := r) (a := fun z => ℓ (b z)) ⟨ℓ.contDiff.comp hb,
      by simp only [he.self_of_nhds, h0, map_zero],
      fun w hw => by simp only [hr w hw, map_zero]⟩
    exact (hm.memClass hδ hδ').cut s
  exact h.congr (s₁ := s₁) fun p hp => hs₁ p hp

lemma cylH_weight {δ' : ℝ} (hδ' : 0 ≤ δ') (h : δ' ≤ δ) {F : ℝ × ℝ → ℝ}
    (hF : P1WiH k δ F) : P1WiH k δ' F := by
  obtain ⟨hδ, a, ha⟩ := hF
  have e : H.val (inclH hδ' hδ le_rfl h a) = H.val a := valCLM_inclH hδ' hδ le_rfl h a
  exact ⟨hδ', inclH hδ' hδ le_rfl h a, by rw [e]; exact ha⟩

/-- The class at the end for a smaller weight. -/
theorem endClass_weight {δ' : ℝ} (hδ' : 0 ≤ δ') (h : δ' ≤ δ) {F : ℝ × ℝ → W}
    (hF : P1WiEnd k δ F) : P1WiEnd k δ' F := by
  obtain ⟨s₀, h1, h2, h3⟩ := hF
  exact ⟨s₀, h1, h2, fun s hs ℓ => cylH_weight hδ' h (h3 s hs ℓ)⟩

/-- A continuous periodic function in `H^{k,δ}` is of class `k` at every point. -/
theorem cylH_local {f : ℝ × ℝ → ℝ} (h : P1WiH k δ f) (hc : Continuous f)
    (hp : ∀ s t, f (s, t + 1) = f (s, t)) (z : ℝ × ℝ) : SobInvAt saGL k f z := by
  obtain ⟨hδ, a, ha⟩ := h
  exact gwIsoQOS_rep_sobInvAt a hc hp ha z

/-- **The class at the end contains the local class.** -/
theorem endClass_local {F : ℝ × ℝ → V} (hF : P1WiEnd k δ F) :
    ∃ s₁ : ℝ, ∀ p : ℝ × ℝ, s₁ ≤ p.1 → SobInvAt saGL k F p := by
  obtain ⟨s₀, h1, h2, h3⟩ := hF
  refine ⟨s₀ + 2, fun p hp => p1wi_of_coord fun i => ?_⟩
  have h4 := cylH_local (h3 s₀ le_rfl (p1wiCo V i)) (p1wi_rd_cont (f := fun p => p1wiCo V i (F p))
    (fun p hps => (p1wiCo V i).continuous.continuousAt.comp (h1 p hps)) le_rfl)
    (p1wi_rd_per h2 le_rfl (p1wiCo V i)) p
  refine h4.congr ?_
  have : s₀ + 1 < p.1 := by linarith
  filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds this)] with q hq
  have hq : s₀ + 1 < q.1 := hq
  rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]

lemma smooth_beta (a : ℝ) : ContDiff ℝ ∞ fun p : ℝ × ℝ => β (p.1 - a) :=
  Real.smoothTransition.contDiff.comp (contDiff_fst.sub contDiff_const)

lemma local_smul {f : ℝ × ℝ → ℝ} {h : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (hf : SobInvAt saGL k f z)
    (hh : ContDiff ℝ ∞ h) : SobInvAt saGL k (fun p => h p * f p) z :=
  hf.smul (Eventually.of_forall fun _ => hh.contDiffAt)

/-- **The local class and the class at the end** give an element of `H^{k,δ}`. -/
theorem cylH_glue {F : ℝ × ℝ → ℝ} {s₀ : ℝ} (hc : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → SobInvAt saGL k F p)
    (hp : ∀ s t, s₀ ≤ s → F (s, t + 1) = F (s, t)) (he : P1WiEnd k δ F) :
    P1WiH k δ fun p => β (p.1 - s₀) * F p := by
  have hδ := he.nonneg
  obtain ⟨s₁, -, -, h3⟩ := he
  set s := max s₁ (s₀ + 1) with hs
  have hs1 : s₁ ≤ s := le_max_left _ _
  have hs0 : s₀ + 1 ≤ s := le_max_right _ _
  have h4 := h3 s hs1 (ContinuousLinearMap.id ℝ ℝ)
  set G : ℝ × ℝ → ℝ := fun p => (β (p.1 - s₀) - β (p.1 - s)) * F p with hG
  have h5 : P1WiH k δ G := by
    have h6 := gwIsoIL_good_per (k := k) (F := G) (a := s₀) (b := s + 1) (fun a t n => ?_)
      (fun x hx => ?_) (fun z => ?_) hδ
    · exact ⟨hδ, h6⟩
    · simp only [hG]
      by_cases ha : s₀ ≤ a
      · have hper : Function.Periodic (fun t => F (a, t)) 1 := fun t => hp a t ha
        have h7 := hper.int_mul n t
        rw [mul_one] at h7
        have h7 : F (a, t + n) = F (a, t) := h7
        rw [h7]
      · push Not at ha
        rw [Real.smoothTransition.zero_of_nonpos (by linarith),
          Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, zero_mul, zero_mul]
    · simp only [hG]
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hx | hx
      · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
          Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, zero_mul]
      · rw [Real.smoothTransition.one_of_one_le (by linarith),
          Real.smoothTransition.one_of_one_le (by linarith), sub_self, zero_mul]
    · by_cases hz : s₀ ≤ z.1
      · exact local_smul (hc z hz) ((smooth_beta s₀).sub (smooth_beta s))
      · push Not at hz
        refine (sobInvAt_const saGL (0 : ℝ) z).congr ?_
        filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hz)] with q hq
        have hq : q.1 < s₀ := hq
        simp only [hG]
        rw [Real.smoothTransition.zero_of_nonpos (by linarith),
          Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, zero_mul]
  refine (h5.add h4).congr' fun p => ?_
  simp only [hG, ContinuousLinearMap.id_apply]; ring

end End

/-! ## 4. Functions of class `H^{k,δ}` on the whole cylinder -/

section Cyl

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ} {δ : ℝ}

/-- `F : ℝ × ℝ → V` is continuous, `1`-periodic in `t`, and of class `H^{k,δ}(ℝ × S¹)`. -/
structure CylClass (k : ℕ) (δ : ℝ) (F : ℝ × ℝ → V) : Prop where
  cont : Continuous F
  per : ∀ s t, F (s, t + 1) = F (s, t)
  cls : ∀ ℓ : V →L[ℝ] ℝ, P1WiH k δ fun p => ℓ (F p)

namespace CylClass

variable {F G : ℝ × ℝ → V}

lemma nonneg (h : CylClass k δ F) : 0 ≤ δ := (h.cls 0).choose

lemma zero (hδ : 0 ≤ δ) : CylClass k δ (fun _ => (0 : V)) :=
  ⟨continuous_const, fun _ _ => rfl, fun ℓ => by simpa using p1wi_H_zero hδ⟩

lemma add (hF : CylClass k δ F) (hG : CylClass k δ G) : CylClass k δ fun p => F p + G p :=
  ⟨hF.cont.add hG.cont, fun s t => by simp only [hF.per, hG.per],
    fun ℓ => ((hF.cls ℓ).add (hG.cls ℓ)).congr' fun p => (map_add ℓ _ _).symm⟩

lemma clm (hF : CylClass k δ F) (L : V →L[ℝ] W) : CylClass k δ fun p => L (F p) :=
  ⟨L.continuous.comp hF.cont, fun s t => by simp only [hF.per], fun ℓ => hF.cls (ℓ.comp L)⟩

lemma const_smul (c : ℝ) (hF : CylClass k δ F) : CylClass k δ fun p => c • F p :=
  hF.clm (c • ContinuousLinearMap.id ℝ V)

lemma sub (hF : CylClass k δ F) (hG : CylClass k δ G) : CylClass k δ fun p => F p - G p := by
  simpa [sub_eq_add_neg] using hF.add (hG.const_smul (-1))

lemma sum {ι : Type*} (s : Finset ι) (hδ : 0 ≤ δ) {F : ι → ℝ × ℝ → V}
    (h : ∀ i ∈ s, CylClass k δ (F i)) : CylClass k δ fun p => ∑ i ∈ s, F i p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero hδ
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma mono {k' : ℕ} {δ' : ℝ} (hF : CylClass k δ F) (hk : k' ≤ k) (hδ' : 0 ≤ δ') (h : δ' ≤ δ) :
    CylClass k' δ' F := ⟨hF.cont, hF.per, fun ℓ => cylH_weight hδ' h ((hF.cls ℓ).mono hk)⟩

lemma per_int (hF : CylClass k δ F) (s t : ℝ) (n : ℤ) : F (s, t + n) = F (s, t) := by
  have hper : Function.Periodic (fun t => F (s, t)) 1 := fun t => hF.per s t
  have h7 := hper.int_mul n t
  rwa [mul_one] at h7

lemma loc [FiniteDimensional ℝ V] (hF : CylClass k δ F) (z : ℝ × ℝ) : SobInvAt saGL k F z :=
  p1wi_of_coord fun i => cylH_local (hF.cls (p1wiCo V i)) ((p1wiCo V i).continuous.comp hF.cont)
    (fun s t => by simp only [hF.per]) z

/-- From coordinates. -/
lemma of_coord [FiniteDimensional ℝ V] (hc : Continuous F) (hp : ∀ s t, F (s, t + 1) = F (s, t))
    (hδ : 0 ≤ δ) (h : ∀ i, P1WiH k δ fun p => p1wiCo V i (F p)) : CylClass k δ F := by
  refine ⟨hc, hp, fun ℓ => ?_⟩
  refine (P1WiH.sum Finset.univ hδ fun i _ =>
    (h i).smul (ℓ (Module.finBasis ℝ V i))).congr' fun p => ?_
  conv_rhs => rw [← p1wiCo_sum (F p)]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma end_ (hF : CylClass k δ F) : P1WiEnd k δ F :=
  ⟨0, fun _ _ => hF.cont.continuousAt, fun s t _ => hF.per s t, fun s _ ℓ => (hF.cls ℓ).cut s⟩

/-- **Matrices whose entries are multipliers.** -/
lemma mul [FiniteDimensional ℝ V] {ρ : ℝ} (hρ : 0 ≤ ρ) {A : ℝ × ℝ → V →L[ℝ] W}
    (hA : Continuous A) (hAp : ∀ s t, A (s, t + 1) = A (s, t))
    (hm : ∀ (ℓ : W →L[ℝ] ℝ) (v : V), IsMultiplier ρ fun p => ℓ (A p v)) (hF : CylClass k δ F) :
    CylClass k (δ + ρ) fun p => A p (F p) := by
  refine ⟨hA.clm_apply hF.cont, fun s t => by simp only [hAp, hF.per], fun ℓ => ?_⟩
  refine (P1WiH.sum (k := k) Finset.univ (add_nonneg hF.nonneg hρ) fun i _ =>
    (hm ℓ (Module.finBasis ℝ V i)).mul hρ (hF.cls (p1wiCo V i))).congr' fun p => ?_
  conv_rhs => rw [← p1wiCo_sum (F p)]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A periodic function of the local class `k` with bounded support in `s`. -/
lemma of_local {a b : ℝ} (hp : ∀ s t, F (s, t + 1) = F (s, t))
    (h0 : ∀ x : ℝ × ℝ, x.1 ∉ Icc a b → F x = 0) (h : ∀ z, SobInvAt saGL k F z) (hδ : 0 ≤ δ) :
    CylClass k δ F := by
  refine ⟨continuous_iff_continuousAt.2 fun z => (h z).1, hp, fun ℓ => ?_⟩
  refine ⟨hδ, gwIsoIL_good_per (fun s t n => ?_) (fun x hx => by rw [h0 x hx, map_zero])
    (fun z => gwIsoIR_sobInvAt_clm (h z) ℓ) hδ⟩
  have hper : Function.Periodic (fun t => F (s, t)) 1 := fun t => hp s t
  have h7 := hper.int_mul n t
  rw [mul_one] at h7
  exact congrArg ℓ h7

lemma contDiff_one [FiniteDimensional ℝ V] (hk : 3 ≤ k) (hF : CylClass k δ F) : ContDiff ℝ 1 F :=
  contDiff_iff_contDiffAt.2 fun z =>
    areaH_contDiffAt_of_sobInvAt saGL hk univ_mem hF.cont.continuousOn (hF.loc z)

lemma fderiv_clm [FiniteDimensional ℝ V] (hk : 3 ≤ k) (hF : CylClass k δ F) (ℓ : V →L[ℝ] ℝ)
    (p v : ℝ × ℝ) : ℓ (fderiv ℝ F p v) = fderiv ℝ (fun q => ℓ (F q)) p v := by
  have := (ℓ.hasFDerivAt.comp p ((hF.contDiff_one hk).differentiable (by simp) p).hasFDerivAt)
  rw [show (fun q => ℓ (F q)) = ℓ ∘ F from rfl, this.fderiv]; rfl

/-- **The partial derivatives of a function of class `k + 1 ≥ 3` are of class `k`**, and they are
the weak ones. -/
theorem fderiv_aux (hk : 2 ≤ k) {f : ℝ × ℝ → ℝ} (hf : CylClass (k + 1) δ f) (hδ : 0 ≤ δ)
    (a : H (k + 1) hδ) (ha : (H.val a : ℝ × ℝ → ℝ) =ᵐ[cyl] f) :
    (H.val (dsH k hδ a) : ℝ × ℝ → ℝ) =ᵐ[cyl] (fun p => fderiv ℝ f p (1, 0)) ∧
    (H.val (dtH k hδ a) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => fderiv ℝ f p (0, 1) := by
  set a' : H 3 hδ := inclH hδ hδ (show 2 + 1 ≤ k + 1 by omega) le_rfl a
  have ha' : (H.val a' : ℝ × ℝ → ℝ) =ᵐ[cyl] f := by
    have e : H.val a' = H.val a := valCLM_inclH hδ hδ (show 2 + 1 ≤ k + 1 by omega) le_rfl a
    rw [e]; exact ha
  have hd := p1wi_H3_d a' ha' isOpen_openStrip subset_rfl hf.cont.continuousOn
  have hstrip : ∀ᵐ x : ℝ × ℝ ∂cyl, x ∈ openStrip := ae_openStrip
  have es : H.val (dsH 2 hδ a') = H.val (dsH k hδ a) := val_dsH_inclH' hδ hδ (by omega) le_rfl a
  have et : H.val (dtH 2 hδ a') = H.val (dtH k hδ a) := val_dtH_inclH' hδ hδ (by omega) le_rfl a
  constructor
  · filter_upwards [hstrip, gwIsoQ_repH_ae (dsH 2 hδ a')] with x hx h1
    rw [es] at h1
    rw [h1, (hd x hx).fderiv]; simp
  · filter_upwards [hstrip, gwIsoQ_repH_ae (dtH 2 hδ a')] with x hx h1
    rw [et] at h1
    rw [h1, (hd x hx).fderiv]; simp

theorem fderiv_s [FiniteDimensional ℝ V] (hk : 2 ≤ k) (hF : CylClass (k + 1) δ F) :
    CylClass k δ fun p => fderiv ℝ F p (1, 0) := by
  have hC := hF.contDiff_one (by omega)
  refine ⟨(hC.continuous_fderiv one_ne_zero).clm_apply continuous_const, fun s t => ?_,
    fun ℓ => ?_⟩
  · have e : (fun q : ℝ × ℝ => F (q + (0, 1))) = F := funext fun q => by
      change F (q.1 + 0, q.2 + 1) = F q
      rw [add_zero]; exact hF.per q.1 q.2
    have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := F) (x := (s, t)) (0, 1)
    rw [e] at h1
    rw [h1]; simp
  · obtain ⟨hδ, a, ha⟩ := hF.cls ℓ
    exact ⟨hδ, dsH k hδ a, ((fderiv_aux hk (hF.clm ℓ) hδ a ha).1).trans
      (Eventually.of_forall fun p => (hF.fderiv_clm (by omega) ℓ p _).symm)⟩

theorem fderiv_t [FiniteDimensional ℝ V] (hk : 2 ≤ k) (hF : CylClass (k + 1) δ F) :
    CylClass k δ fun p => fderiv ℝ F p (0, 1) := by
  have hC := hF.contDiff_one (by omega)
  refine ⟨(hC.continuous_fderiv one_ne_zero).clm_apply continuous_const, fun s t => ?_,
    fun ℓ => ?_⟩
  · have e : (fun q : ℝ × ℝ => F (q + (0, 1))) = F := funext fun q => by
      change F (q.1 + 0, q.2 + 1) = F q
      rw [add_zero]; exact hF.per q.1 q.2
    have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := F) (x := (s, t)) (0, 1)
    rw [e] at h1
    rw [h1]; simp
  · obtain ⟨hδ, a, ha⟩ := hF.cls ℓ
    exact ⟨hδ, dtH k hδ a, ((fderiv_aux hk (hF.clm ℓ) hδ a ha).2).trans
      (Eventually.of_forall fun p => (hF.fderiv_clm (by omega) ℓ p _).symm)⟩

end CylClass

end Cyl

end GWMemoir.General
