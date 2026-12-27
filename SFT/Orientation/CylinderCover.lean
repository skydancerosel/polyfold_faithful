import SFT.Orientation.FiniteOrder
import SFT.Fredholm.CylinderOperator

/-!
# The covering `(s, t) ↦ (ks, kt)` of the cylinder

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §15.3.

A cylinder over the `k`-fold cover of a periodic orbit is, if it has the symmetry `t ↦ t + 1/k`, a cylinder over the simple orbit after the covering `(s, t) ↦ (ks, kt)` of `ℝ × S¹`.

* **`covH k`**: the map `u ↦ u(ks, kt)` from `H^{m,δ'}` to `H^{m,δ}`, `δ = k δ'`; `covH_toH`: its values on test functions; `norm_covH_ge`: it is bounded below.
* **`mem_range_covH`**: its image is the space of all functions with `u(s, t + 1/k) = u(s, t)`.
* `covH_dsH`, `covH_dtH`, `covH_mulF`: derivatives and multiplications.
* `covN`: the same for tuples; **`covN_dOp`**: `D_{k Z(k·)} (u(k·)) = k (D_Z u)(k·)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped ContDiff Topology
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg SFT.Fredholm

noncomputable section

namespace SFT.Orientation

/-! ## 1. The covering on functions -/

/-- `(s, t) ↦ (ks, kt)`. -/
def covM (k : ℕ) (x : ℝ × ℝ) : ℝ × ℝ := (k * x.1, k * x.2)

theorem contDiff_covM (k : ℕ) : ContDiff ℝ ∞ (covM k) := (contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)

theorem periodic_nat {f : ℝ → ℝ} (h : ∀ t, f (t + 1) = f t) (k : ℕ) (t : ℝ) : f (t + k) = f t := by
  induction k with
  | zero => rw [Nat.cast_zero, add_zero]
  | succ k ih => rw [Nat.cast_succ, ← add_assoc, h, ih]

theorem isTest_cov {φ : ℝ × ℝ → ℝ} (h : IsTest φ) {k : ℕ} (hk : 0 < k) : IsTest fun x => φ (covM k x) where
  smooth := h.smooth.comp (contDiff_covM k)
  periodic s t := by
    change φ (k * s, k * (t + 1)) = φ (k * s, k * t)
    rw [mul_add, mul_one]; exact periodic_nat (f := fun t => φ (k * s, t)) (fun t => h.periodic _ _) k _
  bddSupp := by
    obtain ⟨R, hR⟩ := h.bddSupp
    refine ⟨|R|, fun s t hs => hR _ _ ?_⟩
    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [abs_mul, Nat.abs_cast]
    nlinarith [le_abs_self R, abs_nonneg s]

theorem Ds_cov {φ : ℝ × ℝ → ℝ} (h : ContDiff ℝ ∞ φ) (k : ℕ) : Ds (fun x => φ (covM k x)) = fun x => k * Ds φ (covM k x) := funext fun x => by
  have h1 : HasFDerivAt (covM k) ((k : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ)) x := (hasFDerivAt_id x).const_smul (k : ℝ)
  have h2 : HasFDerivAt (fun x => φ (covM k x)) _ x := ((h.differentiable (by simp)) (covM k x)).hasFDerivAt.comp x h1
  rw [Ds, h2.fderiv]; simp [Ds]

theorem Dt_cov {φ : ℝ × ℝ → ℝ} (h : ContDiff ℝ ∞ φ) (k : ℕ) : Dt (fun x => φ (covM k x)) = fun x => k * Dt φ (covM k x) := funext fun x => by
  have h1 : HasFDerivAt (covM k) ((k : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ)) x := (hasFDerivAt_id x).const_smul (k : ℝ)
  have h2 : HasFDerivAt (fun x => φ (covM k x)) _ x := ((h.differentiable (by simp)) (covM k x)).hasFDerivAt.comp x h1
  rw [Dt, h2.fderiv]; simp [Dt]

theorem Ds_mul {φ : ℝ × ℝ → ℝ} (h : ContDiff ℝ ∞ φ) (c : ℝ) : Ds (fun x => c * φ x) = fun x => c * Ds φ x := funext fun x => by
  rw [Ds, fderiv_const_mul ((h.differentiable (by simp)) x)]; rfl

theorem Dt_mul {φ : ℝ × ℝ → ℝ} (h : ContDiff ℝ ∞ φ) (c : ℝ) : Dt (fun x => c * φ x) = fun x => c * Dt φ x := funext fun x => by
  rw [Dt, fderiv_const_mul ((h.differentiable (by simp)) x)]; rfl

theorem pD_cov {φ : ℝ × ℝ → ℝ} (h : ContDiff ℝ ∞ φ) (k a b : ℕ) : pD a b (fun x => φ (covM k x)) = fun x => (k : ℝ) ^ (a + b) * pD a b φ (covM k x) := by
  have e1 : ∀ b, Dt^[b] (fun x => φ (covM k x)) = fun x => (k : ℝ) ^ b * Dt^[b] φ (covM k x) := fun b => by
    induction b with
    | zero => funext x; simp
    | succ b ih =>
      rw [iterate_succ_apply', ih, Dt_mul (φ := fun x => Dt^[b] φ (covM k x)) ((contDiff_iterate_Dt h b).comp (contDiff_covM k)), Dt_cov (contDiff_iterate_Dt h b)]
      funext x; rw [iterate_succ_apply', pow_succ, mul_assoc]
  have hb := contDiff_iterate_Dt h b
  have e2 : ∀ a, Ds^[a] (fun x => (k : ℝ) ^ b * Dt^[b] φ (covM k x)) = fun x => (k : ℝ) ^ (a + b) * Ds^[a] (Dt^[b] φ) (covM k x) := fun a => by
    induction a with
    | zero => funext x; simp
    | succ a ih =>
      rw [iterate_succ_apply', ih, Ds_mul (φ := fun x => Ds^[a] (Dt^[b] φ) (covM k x)) ((contDiff_iterate_Ds hb a).comp (contDiff_covM k)), Ds_cov (contDiff_iterate_Ds hb a)]
      funext x; rw [iterate_succ_apply', show a + 1 + b = a + b + 1 by ring, pow_succ, mul_assoc]
  rw [pD, e1, e2]; rfl

/-- **The change of variables.** -/
theorem integral_cov {F : ℝ × ℝ → ℝ} (hF : Continuous F) (hp : ∀ s t, F (s, t + 1) = F (s, t)) (hi : Integrable F cyl) {k : ℕ} (hk : 0 < k) (hi' : Integrable (fun x => F (covM k x)) cyl) :
    ∫ x, F (covM k x) ∂cyl = (k : ℝ)⁻¹ * ∫ x, F x ∂cyl := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have e1 : ∀ s : ℝ, ∫ t in Ioc (0 : ℝ) 1, F (s, k * t) = ∫ t in Ioc (0 : ℝ) 1, F (s, t) := fun s => by
    rw [← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_comp_mul_left (fun t => F (s, t)) hk0, mul_zero, mul_one]
    have h1 : Function.Periodic (fun t => F (s, t)) 1 := fun t => hp s t
    have h2 := h1.intervalIntegral_add_zsmul_eq (k : ℤ) 0 fun a b => (hF.comp (by fun_prop : Continuous fun t : ℝ => (s, t))).intervalIntegrable a b
    simp only [zero_add, natCast_zsmul, nsmul_eq_mul, mul_one] at h2
    rw [h2, smul_eq_mul, inv_mul_cancel_left₀ hk0]
  rw [cyl] at hi hi' ⊢
  rw [integral_prod _ hi, integral_prod _ hi']
  simp only [covM, e1]
  rw [Measure.integral_comp_mul_left (fun s => ∫ t in Ioc (0 : ℝ) 1, F (s, t)) (k : ℝ), abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg k)), smul_eq_mul]

/-! ## 2. Test functions -/

/-- The space of the test functions. -/
def testSub : Submodule ℝ (ℝ × ℝ → ℝ) where
  carrier := {φ | IsTest φ}
  add_mem' := IsTest.add
  zero_mem' := ⟨contDiff_const, fun _ _ => rfl, ⟨0, fun _ _ _ => rfl⟩⟩
  smul_mem' c _ h := h.const_mul c

variable {m : ℕ} {δ δ' : ℝ} {hδ : 0 ≤ δ} {hδ' : 0 ≤ δ'}

variable (m hδ) in
/-- Test functions as elements of `H^{m,δ}`. -/
def toHl : testSub →ₗ[ℝ] H m hδ where
  toFun φ := toH m hδ φ.2
  map_add' φ ψ := toH_add' φ.2 ψ.2
  map_smul' c φ := (toH_smul φ.2 c).symm

theorem denseRange_toHl : DenseRange (toHl m hδ) := (dense_test m hδ).mono (by rintro u ⟨φ, hφ, e⟩; exact ⟨⟨φ, hφ⟩, e.symm⟩)

/-- Two continuous maps agree if they agree on test functions. -/
theorem ext_test {X : Type*} [TopologicalSpace X] [T2Space X] {f g : H m hδ → X} (hf : Continuous f) (hg : Continuous g) (h : ∀ (φ : ℝ × ℝ → ℝ) (hφ : IsTest φ), f (toH m hδ hφ) = g (toH m hδ hφ)) (u : H m hδ) : f u = g u :=
  congrFun ((denseRange_toHl (m := m) (hδ := hδ)).equalizer hf hg (funext fun φ => h φ.1 φ.2)) u

/-- The covering on test functions. -/
def covT (k : ℕ) (hk : 0 < k) : testSub →ₗ[ℝ] testSub where
  toFun φ := ⟨fun x => φ.1 (covM k x), isTest_cov φ.2 hk⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem wdv_toH {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) (p : idx m) : (wdv (H.toSub (toH m hδ hφ)) p : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => wt δ x * pD p.1.1 p.1.2 φ x := by
  have h := dv_unique (H.toSub (toH m hδ hφ)) p ((hφ.smPer.hasWeakDeriv _ _).congr_ae (hφ.memLp 2).coeFn_toLp.symm (ae_eq_refl _)) ((hφ.pD _ _).memLp 2)
  filter_upwards [coeFn_wdv (H.toSub (toH m hδ hφ)) p, h] with x h1 h2
  rw [h1, h2]

/-- The norm of a test function. -/
theorem norm_sq_toH {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) : ‖toH m hδ hφ‖ ^ 2 = ∑ p : idx m, ∫ x, (wt δ x * pD p.1.1 p.1.2 φ x) ^ 2 ∂cyl := by
  rw [norm_sq_H]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [norm_sq_eq_integral]
  exact integral_congr_ae ((wdv_toH (hδ := hδ) hφ p).mono fun x hx => congrArg (· ^ 2) hx)

theorem integrable_sq {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) (δ : ℝ) : Integrable (fun x => (wt δ x * φ x) ^ 2) cyl := (hφ.memLp_wt δ).integrable_sq

theorem norm_sq_cov {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) {k : ℕ} (hk : 0 < k) (hd : δ = k * δ') : ‖toH m hδ (isTest_cov hφ hk)‖ ^ 2 = ∑ p : idx m, (k : ℝ)⁻¹ * ((k : ℝ) ^ (p.1.1 + p.1.2)) ^ 2 * ∫ x, (wt δ' x * pD p.1.1 p.1.2 φ x) ^ 2 ∂cyl := by
  rw [norm_sq_toH]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 := hφ.pD p.1.1 p.1.2
  have e : ∀ x, (wt δ x * pD p.1.1 p.1.2 (fun x => φ (covM k x)) x) ^ 2 = ((k : ℝ) ^ (p.1.1 + p.1.2)) ^ 2 * (wt δ' (covM k x) * pD p.1.1 p.1.2 φ (covM k x)) ^ 2 := fun x => by
    have e1 : wt δ x = wt δ' (covM k x) := by rw [wt, wt, covM, abs_mul, Nat.abs_cast, hd]; ring_nf
    rw [pD_cov hφ.smooth, e1]; ring
  simp only [e]
  rw [integral_const_mul, integral_cov (F := fun x => (wt δ' x * pD p.1.1 p.1.2 φ x) ^ 2) (((continuous_wt δ').mul h1.smooth.continuous).pow 2) (fun s t => by simp only [wt, h1.periodic]) (integrable_sq h1 δ') hk]
  · ring
  · have h2 := integrable_sq (isTest_cov h1 hk) δ
    refine h2.congr (ae_of_all _ fun x => ?_)
    have e1 : wt δ x = wt δ' (covM k x) := by rw [wt, wt, covM, abs_mul, Nat.abs_cast, hd]; ring_nf
    simp only [e1]

theorem norm_cov_le {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) {k : ℕ} (hk : 0 < k) (hd : δ = k * δ') : ‖toH m hδ (isTest_cov hφ hk)‖ ≤ (k : ℝ) ^ m * ‖toH m hδ' hφ‖ := by
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_sq_cov hφ hk hd, mul_pow, norm_sq_toH, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun x => sq_nonneg _)
  calc (k : ℝ)⁻¹ * ((k : ℝ) ^ (p.1.1 + p.1.2)) ^ 2 ≤ 1 * ((k : ℝ) ^ m) ^ 2 := mul_le_mul (inv_le_one_of_one_le₀ h1) (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ h1 (mem_idx.1 p.2)) 2) (by positivity) zero_le_one
    _ = _ := one_mul _

theorem norm_cov_ge {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) {k : ℕ} (hk : 0 < k) (hd : δ = k * δ') : (k : ℝ)⁻¹ * ‖toH m hδ' hφ‖ ^ 2 ≤ ‖toH m hδ (isTest_cov hφ hk)‖ ^ 2 := by
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [norm_sq_cov hφ hk hd, norm_sq_toH, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun x => sq_nonneg _)
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_le_pow₀ h1))

/-! ## 3. The covering on `H^{m,δ}` -/

variable (m hδ hδ') in
/-- **`u ↦ u(ks, kt)`**, from `H^{m,δ'}` to `H^{m,δ}`; it is used for `δ = k δ'`. -/
def covH (k : ℕ) (hk : 0 < k) : H m hδ' →L[ℝ] H m hδ := ((toHl m hδ).comp (covT k hk)).extendOfNorm (toHl m hδ')

variable {k : ℕ} (hk : 0 < k) (hd : δ = k * δ')
include hd

theorem covH_toH {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) : covH m hδ hδ' k hk (toH m hδ' hφ) = toH m hδ (isTest_cov hφ hk) :=
  LinearMap.extendOfNorm_eq (f := (toHl m hδ).comp (covT k hk)) (e := toHl m hδ') denseRange_toHl ⟨(k : ℝ) ^ m, fun φ => norm_cov_le φ.2 hk hd⟩ ⟨φ, hφ⟩

theorem norm_covH_ge (u : H m hδ') : (k : ℝ)⁻¹ * ‖u‖ ^ 2 ≤ ‖covH m hδ hδ' k hk u‖ ^ 2 := by
  refine (denseRange_toHl (m := m) (hδ := hδ')).induction (P := fun u => (k : ℝ)⁻¹ * ‖u‖ ^ 2 ≤ ‖covH m hδ hδ' k hk u‖ ^ 2) ?_ (isClosed_le (by fun_prop) (by fun_prop)) u
  rintro _ ⟨φ, rfl⟩
  have h := norm_cov_ge (m := m) (hδ := hδ) (hδ' := hδ') φ.2 hk hd
  rw [← covH_toH hk hd φ.2] at h; exact h

theorem antilipschitz_covH : ∃ K, AntilipschitzWith K (covH m hδ hδ' k hk) := by
  refine ⟨_, AddMonoidHomClass.antilipschitz_of_bound (K := ⟨k, Nat.cast_nonneg k⟩) (covH m hδ hδ' k hk) fun u => ?_⟩
  have h := norm_covH_ge hk hd u (m := m) (hδ := hδ) (hδ' := hδ')
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h0 : (0 : ℝ) < k := by linarith
  refine le_of_sq_le_sq ?_ (by positivity)
  change ‖u‖ ^ 2 ≤ ((k : ℝ) * ‖covH m hδ hδ' k hk u‖) ^ 2
  rw [inv_mul_le_iff₀ h0] at h
  nlinarith [sq_nonneg ‖covH m hδ hδ' k hk u‖]

theorem covH_injective : Injective (covH m hδ hδ' k hk) := (antilipschitz_covH hk hd).choose_spec.injective

theorem isClosed_range_covH : IsClosed (range (covH m hδ hδ' k hk)) := (antilipschitz_covH hk hd).choose_spec.isClosed_range (covH m hδ hδ' k hk).uniformContinuous

/-- The functions `u(ks, kt)` have the period `1/k` in `t`. -/
theorem shH_covH (u : H m hδ') : shH 0 (-(k : ℝ)⁻¹) (covH m hδ hδ' k hk u) = covH m hδ hδ' k hk u := by
  refine ext_test ((ContinuousLinearMap.continuous _).comp (ContinuousLinearMap.continuous _)) (ContinuousLinearMap.continuous _) (fun φ hφ => ?_) u
  rw [comp_apply, covH_toH hk hd hφ, shH_toH]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  congr 1
  funext x
  change φ (k * (x.1 + -0), k * (x.2 + - -(k : ℝ)⁻¹)) = φ (k * x.1, k * x.2)
  rw [neg_zero, add_zero, neg_neg, mul_add, mul_inv_cancel₀ hk0, hφ.periodic]

/-! ## 4. The image -/

omit hd in
include hk in
/-- `u ↦ u(s, t + 1/k)` has the order `k`. -/
theorem iterate_shH (u : H m hδ) : (shH 0 (-(k : ℝ)⁻¹))^[k] u = u := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine ext_test ((ContinuousLinearMap.continuous _).iterate k) continuous_id (fun φ hφ => ?_) u
  have h : ∀ j : ℕ, (shH 0 (-(k : ℝ)⁻¹))^[j] (toH m hδ hφ) = toH m hδ (hφ.add_const (0, j * (k : ℝ)⁻¹)) := fun j => by
    induction j with
    | zero => rw [iterate_zero_apply]; congr 1; funext x; exact congrArg φ (Prod.ext (add_zero _).symm (by change x.2 = x.2 + ((0 : ℕ) : ℝ) * _; rw [Nat.cast_zero, zero_mul, add_zero]))
    | succ j ih =>
      rw [iterate_succ_apply', ih, shH_toH]; congr 1; funext x
      refine congrArg φ (Prod.ext ?_ ?_)
      · change x.1 + -0 + 0 = x.1 + 0; ring
      · change x.2 + - -(k : ℝ)⁻¹ + j * (k : ℝ)⁻¹ = x.2 + ((j + 1 : ℕ) : ℝ) * (k : ℝ)⁻¹; push_cast; ring
  rw [h, id]; congr 1; funext x
  change φ (x.1 + 0, x.2 + k * (k : ℝ)⁻¹) = φ x
  rw [mul_inv_cancel₀ hk0, add_zero, hφ.periodic]

/-- The mean over the points of a fibre of the covering. -/
def descF (k : ℕ) (φ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ := (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, φ ((k : ℝ)⁻¹ * x.1, (k : ℝ)⁻¹ * x.2 + j * (k : ℝ)⁻¹)

include hk in
omit hd in
theorem isTest_descF {φ : ℝ × ℝ → ℝ} (h : IsTest φ) : IsTest (descF k φ) where
  smooth := by
    refine contDiff_const.mul (ContDiff.sum fun j _ => h.smooth.comp ?_)
    fun_prop
  periodic s t := by
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
    set f : ℕ → ℝ := fun j => φ ((k : ℝ)⁻¹ * s, (k : ℝ)⁻¹ * t + j * (k : ℝ)⁻¹)
    have e1 := Finset.sum_range_succ f k
    have e2 := Finset.sum_range_succ' f k
    have e3 : f k = f 0 := by
      change φ (_, _ + k * (k : ℝ)⁻¹) = φ (_, _ + ((0 : ℕ) : ℝ) * (k : ℝ)⁻¹)
      rw [mul_inv_cancel₀ hk0, h.periodic, Nat.cast_zero, zero_mul, add_zero]
    rw [e1, e3] at e2
    refine congrArg ((k : ℝ)⁻¹ * ·) (Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (add_right_cancel e2).symm)
    change φ (_, (k : ℝ)⁻¹ * (t + 1) + j * (k : ℝ)⁻¹) = φ (_, (k : ℝ)⁻¹ * t + ((j + 1 : ℕ) : ℝ) * (k : ℝ)⁻¹)
    congr 2; push_cast; ring
  bddSupp := by
    obtain ⟨R, hR⟩ := h.bddSupp
    refine ⟨k * R, fun s t hs => ?_⟩
    have h0 : (0 : ℝ) < k := by exact_mod_cast hk
    have h1 : R < |(k : ℝ)⁻¹ * s| := by rw [abs_mul, abs_of_pos (inv_pos.2 h0), lt_inv_mul_iff₀ h0]; exact hs
    rw [descF, Finset.sum_eq_zero fun j _ => hR _ _ h1, mul_zero]

theorem meanL_toH {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) : meanL k ((shH 0 (-(k : ℝ)⁻¹) : H m hδ →L[ℝ] H m hδ) : H m hδ →ₗ[ℝ] H m hδ) (toH m hδ hφ) = covH m hδ hδ' k hk (toH m hδ' (isTest_descF hk hφ)) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have h : ∀ j : ℕ, (((shH 0 (-(k : ℝ)⁻¹) : H m hδ →L[ℝ] H m hδ) : H m hδ →ₗ[ℝ] H m hδ) ^ j) (toH m hδ hφ) = toHl m hδ ⟨_, hφ.add_const (0, j * (k : ℝ)⁻¹)⟩ := fun j => by
    induction j with
    | zero =>
      refine congrArg (toHl m hδ) (a₁ := ⟨φ, hφ⟩) (a₂ := ⟨_, hφ.add_const (0, ((0 : ℕ) : ℝ) * (k : ℝ)⁻¹)⟩) (Subtype.ext (funext fun x => congrArg φ (Prod.ext (add_zero _).symm (by change x.2 = x.2 + ((0 : ℕ) : ℝ) * _; rw [Nat.cast_zero, zero_mul, add_zero]))))
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, ih]
      refine (shH_toH _ _ (hφ.add_const (0, j * (k : ℝ)⁻¹))).trans ?_
      refine congrArg (toHl m hδ) (a₁ := ⟨_, (hφ.add_const (0, j * (k : ℝ)⁻¹)).add_const (-0, - -(k : ℝ)⁻¹)⟩) (a₂ := ⟨_, hφ.add_const (0, ((j + 1 : ℕ) : ℝ) * (k : ℝ)⁻¹)⟩) (Subtype.ext (funext fun x => congrArg φ (Prod.ext ?_ ?_)))
      · change x.1 + -0 + 0 = x.1 + 0; ring
      · change x.2 + - -(k : ℝ)⁻¹ + j * (k : ℝ)⁻¹ = x.2 + ((j + 1 : ℕ) : ℝ) * (k : ℝ)⁻¹; push_cast; ring
  rw [covH_toH hk hd, meanL, LinearMap.smul_apply, LinearMap.sum_apply, Finset.sum_congr rfl fun j _ => h j, ← map_sum, ← map_smul]
  refine congrArg (toHl m hδ) (a₂ := ⟨_, isTest_cov (isTest_descF hk hφ) hk⟩) (Subtype.ext (funext fun x => ?_))
  change (((k : ℝ)⁻¹ • ∑ j ∈ Finset.range k, (⟨_, hφ.add_const (0, j * (k : ℝ)⁻¹)⟩ : testSub) : testSub) : ℝ × ℝ → ℝ) x = descF k φ (covM k x)
  rw [Submodule.coe_smul, Submodule.coe_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, descF]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => congrArg φ (Prod.ext ?_ ?_))
  · change x.1 + 0 = (k : ℝ)⁻¹ * (k * x.1); rw [inv_mul_cancel_left₀ hk0, add_zero]
  · change x.2 + _ = (k : ℝ)⁻¹ * (k * x.2) + _; rw [inv_mul_cancel_left₀ hk0]

/-- **The image of the covering map** consists of the functions with the period `1/k` in `t`. -/
theorem mem_range_covH (u : H m hδ) : shH 0 (-(k : ℝ)⁻¹) u = u ↔ u ∈ LinearMap.range (covH m hδ hδ' k hk : H m hδ' →ₗ[ℝ] H m hδ) := by
  constructor
  · intro h
    have h1 : ∀ u : H m hδ, meanL k ((shH 0 (-(k : ℝ)⁻¹) : H m hδ →L[ℝ] H m hδ) : H m hδ →ₗ[ℝ] H m hδ) u ∈ range (covH m hδ hδ' k hk) := fun u => by
      have hc : Continuous fun u : H m hδ => meanL k ((shH 0 (-(k : ℝ)⁻¹) : H m hδ →L[ℝ] H m hδ) : H m hδ →ₗ[ℝ] H m hδ) u := by
        have e : (fun u : H m hδ => meanL k ((shH 0 (-(k : ℝ)⁻¹) : H m hδ →L[ℝ] H m hδ) : H m hδ →ₗ[ℝ] H m hδ) u) = fun u => ((k : ℝ)⁻¹ • ∑ j ∈ Finset.range k, (shH 0 (-(k : ℝ)⁻¹) : H m hδ →L[ℝ] H m hδ) ^ j) u := funext fun u => by
          rw [meanL, LinearMap.smul_apply, LinearMap.sum_apply, _root_.smul_apply, _root_.sum_apply]
          refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
          rw [← ContinuousLinearMap.toLinearMap_pow]; rfl
        rw [e]; exact ContinuousLinearMap.continuous _
      refine (denseRange_toHl (m := m) (hδ := hδ)).induction (P := fun u => _ ∈ range (covH m hδ hδ' k hk)) ?_ ((isClosed_range_covH hk hd).preimage hc) u
      rintro _ ⟨φ, rfl⟩
      exact ⟨_, (meanL_toH hk hd φ.2).symm⟩
    obtain ⟨v, hv⟩ := h1 u
    exact ⟨v, hv.trans (meanL_of_fixed hk h)⟩
  · rintro ⟨v, rfl⟩; exact shH_covH hk hd v

/-! ## 5. Derivatives and multiplications -/

theorem covH_lowH (u : H (m + 1) hδ') : lowH m hδ (covH (m + 1) hδ hδ' k hk u) = covH m hδ hδ' k hk (lowH m hδ' u) := by
  refine ext_test ((ContinuousLinearMap.continuous _).comp (ContinuousLinearMap.continuous _)) ((ContinuousLinearMap.continuous _).comp (ContinuousLinearMap.continuous _)) (fun φ hφ => ?_) u
  rw [comp_apply, comp_apply, covH_toH hk hd hφ, lowH_toH, lowH_toH, covH_toH hk hd hφ]

theorem covH_dsH (u : H (m + 1) hδ') : dsH m hδ (covH (m + 1) hδ hδ' k hk u) = (k : ℝ) • covH m hδ hδ' k hk (dsH m hδ' u) := by
  refine ext_test ((ContinuousLinearMap.continuous _).comp (ContinuousLinearMap.continuous _)) (((ContinuousLinearMap.continuous _).comp (ContinuousLinearMap.continuous _)).const_smul (k : ℝ)) (fun φ hφ => ?_) u
  rw [Pi.smul_apply, comp_apply, comp_apply, covH_toH hk hd hφ, dsH_toH, dsH_toH, covH_toH hk hd hφ.ds, toH_smul]
  congr 1; exact Ds_cov hφ.smooth k

theorem covH_dtH (u : H (m + 1) hδ') : dtH m hδ (covH (m + 1) hδ hδ' k hk u) = (k : ℝ) • covH m hδ hδ' k hk (dtH m hδ' u) := by
  refine ext_test ((ContinuousLinearMap.continuous _).comp (ContinuousLinearMap.continuous _)) (((ContinuousLinearMap.continuous _).comp (ContinuousLinearMap.continuous _)).const_smul (k : ℝ)) (fun φ hφ => ?_) u
  rw [Pi.smul_apply, comp_apply, comp_apply, covH_toH hk hd hφ, dtH_toH, dtH_toH, covH_toH hk hd hφ.dt, toH_smul]
  congr 1; exact Dt_cov hφ.smooth k

theorem covH_mulF {B B' : ℝ × ℝ → ℝ} (hB : IsCoef B) (hB' : IsCoef B') (e : ∀ x, B x = k * B' (covM k x)) (u : H m hδ') : mulF m hδ B hB (covH m hδ hδ' k hk u) = (k : ℝ) • covH m hδ hδ' k hk (mulF m hδ' B' hB' u) := by
  refine ext_test ((ContinuousLinearMap.continuous _).comp (ContinuousLinearMap.continuous _)) (((ContinuousLinearMap.continuous _).comp (ContinuousLinearMap.continuous _)).const_smul (k : ℝ)) (fun φ hφ => ?_) u
  rw [Pi.smul_apply, comp_apply, comp_apply, covH_toH hk hd hφ, mulF_toH, mulF_toH, covH_toH hk hd (hφ.mul_smPer hB'.smPer), toH_smul]
  congr 1; funext x
  rw [e]; ring

/-! ## 6. Tuples -/

variable (n : ℕ)

variable (m hδ hδ') in
omit hd in
/-- The covering map for tuples. -/
def covN (k : ℕ) (hk : 0 < k) : (Fin n → H m hδ') →L[ℝ] (Fin n → H m hδ) := ContinuousLinearMap.pi fun i => (covH m hδ hδ' k hk).comp (ContinuousLinearMap.proj i)

variable (m hδ) in
omit hd in
/-- The rotation `u ↦ u(s, t + ϑ)` for tuples. -/
def rtL (ϑ : ℝ) : (Fin n → H m hδ) →L[ℝ] (Fin n → H m hδ) := ContinuousLinearMap.pi fun i => (shH 0 (-ϑ)).comp (ContinuousLinearMap.proj i)

variable {n}

theorem covN_injective : Injective (covN m hδ hδ' n k hk) := fun _ _ h => funext fun i => covH_injective hk hd (congrFun h i)

theorem mem_range_covN (u : Fin n → H m hδ) : rtL m hδ n (k : ℝ)⁻¹ u = u ↔ u ∈ LinearMap.range (covN m hδ hδ' n k hk : (Fin n → H m hδ') →ₗ[ℝ] (Fin n → H m hδ)) := by
  constructor
  · intro h
    choose v hv using fun i => (mem_range_covH hk hd (u i)).1 (congrFun h i)
    exact ⟨v, funext hv⟩
  · rintro ⟨v, rfl⟩; exact funext fun i => shH_covH hk hd (v i)

/-- **The operators under the covering**: `D_Z (u(k·)) = k (D_{Z'} u)(k·)` for `Z = k Z'(k·)`. -/
theorem covN_dOp {J' : Fin n → Fin n → ℝ} {Z Z' : Fin n → Fin n → ℝ × ℝ → ℝ} (hZ : IsCoefMat Z) (hZ' : IsCoefMat Z') (e : ∀ i l x, Z i l x = k * Z' i l (covM k x)) (u : Fin n → H (m + 1) hδ') :
    dOp m hδ J' Z hZ (covN (m + 1) hδ hδ' n k hk u) = (k : ℝ) • covN m hδ hδ' n k hk (dOp m hδ' J' Z' hZ' u) := funext fun i => by
  rw [dOp_apply, tOp_apply]
  change dsH m hδ (covH (m + 1) hδ hδ' k hk (u i)) + ∑ l, (J' i l • dtH m hδ (covH (m + 1) hδ hδ' k hk (u l)) + mulF m hδ (Z i l) (hZ i l) (lowH m hδ (covH (m + 1) hδ hδ' k hk (u l)))) = (k : ℝ) • covH m hδ hδ' k hk (dOp m hδ' J' Z' hZ' u i)
  rw [dOp_apply, tOp_apply, map_add, map_sum, smul_add, Finset.smul_sum, covH_dsH hk hd]
  refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  rw [covH_dtH hk hd, covH_lowH hk hd, covH_mulF hk hd (hZ i l) (hZ' i l) (e i l), map_add, map_smul, smul_add, smul_comm]

end SFT.Orientation
