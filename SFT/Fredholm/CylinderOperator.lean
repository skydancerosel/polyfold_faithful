import SFT.Fredholm.AsymptoticBasis
import SFT.Fredholm.CylinderCoefficients

/-!
# The operator `∂_s + J ∂_t + S(t)` on `ℝ × S¹`: the identity on level `0`

Fish–Hofer, *Polyfold and SFT Notes II*, Theorem G.4 (stated there without proof); *Lectures on Polyfolds and Symplectic
Field Theory*, §18.3.2.

Maps `v : ℝ × S¹ → V` are given by their components `v_k = ⟨b_k, v⟩` in an orthonormal basis `b` of `V`; so
`H^{m,δ}(ℝ × S¹, V)` is `Fin n → H^{m,δ}(ℝ × S¹)`.

## Main definitions

* `tOp J Z`: `(T v)_k = ∑_l J_{kl} ∂_t v_l + Z_{kl} v_l`, `H^{m+1,δ} → H^{m,δ}`, for a constant matrix `J` and a matrix of
  bounded smooth functions `Z`; **`dOp J Z = ∂_s + T`**.
* `matJ b J`, `matS b S`: the matrices of `J` and `S(t)` in the basis `b`; `IsLoopSmooth S`: `S` is smooth.

## Main results (`A = -J ∂_t - S`, `T = -A`)

* **`gap_tOp`**: `c² ‖v‖² ≤ ‖A v‖²` in `L²(ℝ × S¹)`, if `c ≤ |λ|` for all `λ ∈ σ(A)`.
* `cross_tOp`: `⟨∂_s v, A v⟩ = 0`; **`norm_sq_dOp`**: `‖(∂_s - A) v‖² = ‖∂_s v‖² + ‖A v‖²`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology RealInnerProductSpace
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Fredholm

/-! ### The operators -/

section Operator

variable {n m : ℕ} {δ : ℝ} {hδ : 0 ≤ δ}

/-- A matrix of coefficients. -/
abbrev IsCoefMat (Z : Fin n → Fin n → ℝ × ℝ → ℝ) : Prop := ∀ k l, IsCoef (Z k l)

variable (m hδ) in
/-- `(T v)_k = ∑_l J_{kl} ∂_t v_l + Z_{kl} v_l`. -/
def tOp (J : Fin n → Fin n → ℝ) (Z : Fin n → Fin n → ℝ × ℝ → ℝ) (hZ : IsCoefMat Z) :
    (Fin n → H (m + 1) hδ) →L[ℝ] (Fin n → H m hδ) :=
  ContinuousLinearMap.pi fun k => ∑ l, (J k l • (dtH m hδ).comp (ContinuousLinearMap.proj l) +
    (mulF m hδ (Z k l) (hZ k l)).comp ((lowH m hδ).comp (ContinuousLinearMap.proj l)))

variable (m hδ) in
/-- **`∂_s + J ∂_t + Z`** on `H^{m+1,δ}(ℝ × S¹, ℝⁿ)`. -/
def dOp (J : Fin n → Fin n → ℝ) (Z : Fin n → Fin n → ℝ × ℝ → ℝ) (hZ : IsCoefMat Z) :
    (Fin n → H (m + 1) hδ) →L[ℝ] (Fin n → H m hδ) :=
  ContinuousLinearMap.pi (fun k => (dsH m hδ).comp (ContinuousLinearMap.proj k)) + tOp m hδ J Z hZ

variable {J : Fin n → Fin n → ℝ} {Z : Fin n → Fin n → ℝ × ℝ → ℝ} {hZ : IsCoefMat Z}

theorem tOp_apply (v : Fin n → H (m + 1) hδ) (k : Fin n) : tOp m hδ J Z hZ v k =
    ∑ l, (J k l • dtH m hδ (v l) + mulF m hδ (Z k l) (hZ k l) (lowH m hδ (v l))) := by
  simp [tOp]

theorem dOp_apply (v : Fin n → H (m + 1) hδ) (k : Fin n) :
    dOp m hδ J Z hZ v k = dsH m hδ (v k) + tOp m hδ J Z hZ v k := rfl

/-- `T` on functions. -/
def tFun (J : Fin n → Fin n → ℝ) (Z : Fin n → Fin n → ℝ × ℝ → ℝ) (r : Fin n → ℝ × ℝ → ℝ)
    (k : Fin n) (x : ℝ × ℝ) : ℝ := ∑ l, (J k l * Dt (r l) x + Z k l x * r l x)

theorem isTest_sum {ι : Type*} (s : Finset ι) {φ : ι → ℝ × ℝ → ℝ} (h : ∀ i, IsTest (φ i)) :
    IsTest fun x => ∑ i ∈ s, φ i x := by
  have := isTest_finsum s h fun _ => 1
  simpa using this

theorem isTest_tFun (hZ : IsCoefMat Z) {r : Fin n → ℝ × ℝ → ℝ} (hr : ∀ k, IsTest (r k)) (k : Fin n) :
    IsTest (tFun J Z r k) :=
  isTest_sum _ fun l => ((hr l).dt.const_mul (J k l)).add ((hr l).mul_smPer (hZ k l).smPer)

/-- The tuple of a tuple of test functions. -/
def toHn (m : ℕ) (hδ : 0 ≤ δ) {r : Fin n → ℝ × ℝ → ℝ} (hr : ∀ k, IsTest (r k)) : Fin n → H m hδ :=
  fun k => toH m hδ (hr k)

theorem dense_toHn (n m : ℕ) (hδ : 0 ≤ δ) : Dense {v : Fin n → H m hδ |
    ∃ (r : Fin n → ℝ × ℝ → ℝ) (hr : ∀ k, IsTest (r k)), v = toHn m hδ hr} := by
  have h := dense_pi (univ : Set (Fin n)) (fun _ _ => dense_test m hδ)
  refine h.mono fun v hv => ?_
  choose r hr h' using fun k => hv k trivial
  exact ⟨r, hr, funext h'⟩

theorem toH_smul {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) (c : ℝ) :
    c • toH m hδ hφ = toH m hδ (hφ.const_mul c) := by
  refine H.ext_ae ?_
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul c (valCLM m hδ (toH m hδ hφ)), Neck.val_toH (m := m) (hδ := hδ) hφ,
    Neck.val_toH (m := m) (hδ := hδ) (hφ.const_mul c)] with x h1 h2 h3
  rw [h1, Pi.smul_apply, h2, h3]; rfl

theorem toH_sum {ι : Type*} (s : Finset ι) {φ : ι → ℝ × ℝ → ℝ} (h : ∀ i, IsTest (φ i)) :
    ∑ i ∈ s, toH m hδ (h i) = toH m hδ (isTest_sum s h) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine H.ext_ae ?_
    rw [Finset.sum_empty, map_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 cyl, Neck.val_toH (m := m) (hδ := hδ) (isTest_sum (∅ : Finset ι) h)]
      with x h1 h2
    rw [h1, h2]; simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, ih, ← toH_add']
    exact toH_congr (by funext x; simp only [Pi.add_apply, Finset.sum_insert hj]) _ _

theorem tOp_toHn {r : Fin n → ℝ × ℝ → ℝ} (hr : ∀ k, IsTest (r k)) :
    tOp m hδ J Z hZ (toHn (m + 1) hδ hr) = toHn m hδ (isTest_tFun (J := J) hZ hr) := by
  funext k
  rw [tOp_apply]
  simp only [toHn, dtH_toH, lowH_toH, mulF_toH, toH_smul, ← toH_add']
  rw [toH_sum]
  rfl

theorem dOp_toHn {r : Fin n → ℝ × ℝ → ℝ} (hr : ∀ k, IsTest (r k)) :
    dOp m hδ J Z hZ (toHn (m + 1) hδ hr) =
      toHn m hδ fun k => (hr k).ds.add (isTest_tFun (J := J) hZ hr k) := by
  funext k
  rw [dOp_apply, tOp_toHn]
  simp only [toHn, dsH_toH, ← toH_add']

theorem norm_sq_val_toH {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) :
    ‖valCLM m hδ (toH m hδ hφ)‖ ^ 2 = ∫ x, φ x ^ 2 ∂cyl := by
  rw [CylinderSobolev.norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [Neck.val_toH (m := m) (hδ := hδ) hφ] with x hx
  rw [hx]

theorem inner_val_toH {φ ψ : ℝ × ℝ → ℝ} (hφ : IsTest φ) (hψ : IsTest ψ) :
    ⟪valCLM m hδ (toH m hδ hφ), valCLM m hδ (toH m hδ hψ)⟫ = ∫ x, φ x * ψ x ∂cyl := by
  rw [inner_L2_eq]
  refine integral_congr_ae ?_
  filter_upwards [Neck.val_toH (m := m) (hδ := hδ) hφ, Neck.val_toH (m := m) (hδ := hδ) hψ] with x h1 h2
  rw [h1, h2]

/-- `D` and the inclusions. -/
theorem lowH_dOp (v : Fin n → H (m + 1 + 1) hδ) (k : Fin n) :
    lowH m hδ (dOp (m + 1) hδ J Z hZ v k) = dOp m hδ J Z hZ (fun l => lowH (m + 1) hδ (v l)) k := by
  simp only [dOp_apply, tOp_apply, map_add, map_sum, map_smul, lowH_dsH, lowH_dtH, lowH_mulF]

end Operator

/-! ### The matrices of `J` and `S` -/

section Loop

universe v

variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ V) (J : ComplexStr V) (S : C(S¹, V →L[ℝ] V))

/-- `S` is smooth. -/
def IsLoopSmooth (S : C(S¹, V →L[ℝ] V)) : Prop := ContDiff ℝ ∞ fun t : ℝ => S (t : S¹)

/-- `J_{kl} = ⟨b_k, J b_l⟩`. -/
def matJ (k l : Fin n) : ℝ := ⟪b k, J.J (b l)⟫

/-- `S_{kl}(s,t) = ⟨b_k, S(t) b_l⟩`. -/
def matS (k l : Fin n) (x : ℝ × ℝ) : ℝ := ⟪b k, S (x.2 : S¹) (b l)⟫

variable {b J S}

theorem isCoef_matS (hs : IsLoopSmooth S) : IsCoefMat (matS b S) := fun k l => by
  refine isCoef_of_t (f := fun t : ℝ => ⟪b k, S (t : S¹) (b l)⟫) ?_ fun t => ?_
  · exact contDiff_const.inner ℝ (hs.clm_apply contDiff_const)
  · simp only [AddCircle.coe_add, AddCircle.coe_period, add_zero]

theorem matJ_skew (k l : Fin n) : matJ b J k l = -matJ b J l k := by
  rw [matJ, matJ, real_inner_comm, J.skew]

theorem matS_symm (hS : IsSymm S) (k l : Fin n) (x : ℝ × ℝ) : matS b S k l x = matS b S l k x := by
  rw [matS, matS, real_inner_comm, hS]

/-- `J² = -1` for the matrix. -/
theorem matJ_sq (k l : Fin n) : ∑ j, matJ b J k j * matJ b J j l = -(if k = l then 1 else 0) := by
  have h1 : ∀ j, matJ b J k j * matJ b J j l = -(⟪J.J (b k), b j⟫ * ⟪b j, J.J (b l)⟫) := fun j => by
    rw [matJ, matJ, J.skew, neg_mul, neg_neg]
  simp only [h1, Finset.sum_neg_distrib]
  rw [b.sum_inner_mul_inner, J.skew, J.sq, inner_neg_right, neg_neg, b.inner_eq_ite]

/-- The map with components `r`. -/
def vec (b : OrthonormalBasis (Fin n) ℝ V) (r : Fin n → ℝ) : V := ∑ k, r k • b k

theorem inner_vec (r : Fin n → ℝ) (k : Fin n) : ⟪b k, vec b r⟫ = r k := by
  rw [vec, inner_sum]
  simp [real_inner_smul_right, b.inner_eq_ite]

theorem norm_sq_vec (r : Fin n → ℝ) : ‖vec b r‖ ^ 2 = ∑ k, r k ^ 2 := by
  rw [← b.sum_sq_norm_inner_right (vec b r)]
  simp only [inner_vec, Real.norm_eq_abs, sq_abs]

theorem inner_clm_vec (L : V →L[ℝ] V) (r : Fin n → ℝ) (k : Fin n) :
    ⟪b k, L (vec b r)⟫ = ∑ l, ⟪b k, L (b l)⟫ * r l := by
  rw [vec, map_sum, inner_sum]
  simp only [map_smul, real_inner_smul_right, mul_comm]

theorem tFun_eq (r : Fin n → ℝ × ℝ → ℝ) (k : Fin n) (x : ℝ × ℝ) :
    tFun (matJ b J) (matS b S) r k x =
      ⟪b k, J.J (vec b fun l => Dt (r l) x) + S (x.2 : S¹) (vec b fun l => r l x)⟫ := by
  rw [inner_add_right, inner_clm_vec, inner_clm_vec, tFun, Finset.sum_add_distrib]; rfl

theorem sum_sq_tFun (r : Fin n → ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    ∑ k, tFun (matJ b J) (matS b S) r k x ^ 2 =
      ‖J.J (vec b fun l => Dt (r l) x) + S (x.2 : S¹) (vec b fun l => r l x)‖ ^ 2 := by
  rw [← b.sum_sq_norm_inner_right]
  simp only [tFun_eq, Real.norm_eq_abs, sq_abs]

/-! ### The gap on test functions -/

theorem test_gap (hS : IsSymm S) (hs : IsLoopSmooth S) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ μ ∈ specSet (asymOp J S), c ≤ |μ|) {r : Fin n → ℝ × ℝ → ℝ} (hr : ∀ k, IsTest (r k)) :
    c ^ 2 * ∑ k, ∫ x, r k x ^ 2 ∂cyl ≤ ∑ k, ∫ x, tFun (matJ b J) (matS b S) r k x ^ 2 ∂cyl := by
  have hT := isTest_tFun (J := matJ b J) (isCoef_matS (b := b) hs) hr
  have i1 : Integrable (fun x => ∑ k, r k x ^ 2) cyl := integrable_finsetSum _ fun k _ => tInt_sq (hr k)
  have i2 : Integrable (fun x => ∑ k, tFun (matJ b J) (matS b S) r k x ^ 2) cyl :=
    integrable_finsetSum _ fun k _ => tInt_sq (hT k)
  rw [← integral_finsetSum _ fun k _ => tInt_sq (hr k), ← integral_finsetSum _ fun k _ => tInt_sq (hT k)]
  rw [cyl] at i1 i2 ⊢
  rw [← integral_const_mul, integral_prod _ (i1.const_mul _), integral_prod _ i2]
  refine integral_mono (i1.const_mul _).integral_prod_left i2.integral_prod_left fun s => ?_
  have hd : ∀ l, Differentiable ℝ (r l) := fun l => (hr l).smooth.differentiable (by simp)
  have hw : ∀ t, HasDerivAt (fun t => vec b fun l => r l (s, t)) (vec b fun l => Dt (r l) (s, t)) t :=
    fun t => HasDerivAt.fun_sum fun l _ => (hasDerivAt_t (hd l) s t).smul_const (b l)
  have hc' : Continuous fun t => vec b fun l => Dt (r l) (s, t) :=
    continuous_finsetSum _ fun l _ =>
      ((hr l).dt.smooth.continuous.comp (by fun_prop : Continuous fun t : ℝ => (s, t))).smul
        continuous_const
  have hp : Periodic (fun t => vec b fun l => r l (s, t)) 1 := fun t => by
    simp only [fun l => (hr l).periodic s t]
  have key := gap_loop hS hc h hw hc' hp
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one] at key
  simp only [integral_const_mul, sum_sq_tFun]
  simpa only [norm_sq_vec] using key

/-! ### The cross term -/

theorem sum_antisymm {f : Fin n → Fin n → ℝ} (h : ∀ k l, f k l = -f l k) : ∑ k, ∑ l, f k l = 0 := by
  have h1 : ∑ k, ∑ l, f k l = -∑ k, ∑ l, f k l := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => h l k
  linarith

theorem test_cross (hS : IsSymm S) (hs : IsLoopSmooth S) {r : Fin n → ℝ × ℝ → ℝ}
    (hr : ∀ k, IsTest (r k)) :
    ∑ k, ∫ x, Ds (r k) x * tFun (matJ b J) (matS b S) r k x ∂cyl = 0 := by
  have hZ := isCoef_matS (b := b) hs
  have j1 : ∀ k l, Integrable (fun x => matJ b J k l * (Ds (r k) x * Dt (r l) x)) cyl := fun k l =>
    (tInt (test_mul (hr k).ds (hr l).dt)).const_mul _
  have t2 : ∀ k l, IsTest fun x => matS b S k l x * (Ds (r k) x * r l x) := fun k l =>
    (test_mul (hr k).ds (hr l)).mul_smPer (hZ k l).smPer
  have e : ∀ k, ∫ x, Ds (r k) x * tFun (matJ b J) (matS b S) r k x ∂cyl =
      ∑ l, (matJ b J k l * ∫ x, Ds (r k) x * Dt (r l) x ∂cyl +
        ∫ x, matS b S k l x * (Ds (r k) x * r l x) ∂cyl) := fun k => by
    have e1 : ∀ x, Ds (r k) x * tFun (matJ b J) (matS b S) r k x =
        ∑ l, (matJ b J k l * (Ds (r k) x * Dt (r l) x) + matS b S k l x * (Ds (r k) x * r l x)) :=
      fun x => by
        rw [tFun, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
    simp only [e1]
    refine (integral_finsetSum _ (f := fun l x => matJ b J k l * (Ds (r k) x * Dt (r l) x) +
      matS b S k l x * (Ds (r k) x * r l x)) fun l _ => (j1 k l).add (tInt (t2 k l))).trans ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_add (j1 k l) (tInt (t2 k l)), integral_const_mul]
  simp only [e, Finset.sum_add_distrib]
  rw [sum_antisymm (fun k l => ?_), sum_antisymm (fun k l => ?_), add_zero]
  · -- the term with `S`
    have h1 : IsTest fun x => matS b S k l x * (r k x * r l x) :=
      (test_mul (hr k) (hr l)).mul_smPer (hZ k l).smPer
    have h2 := h1.integral_ds
    have hd : ∀ l, Differentiable ℝ (r l) := fun l => (hr l).smooth.differentiable (by simp)
    have h3 : ∀ x, Ds (matS b S k l) x = 0 := fun x => by
      have hdz : Differentiable ℝ (matS b S k l) := (hZ k l).smPer.1.differentiable (by simp)
      have h4 := hasDerivAt_s hdz x.1 x.2
      have h5 : (fun s' : ℝ => matS b S k l (s', x.2)) = fun _ => matS b S k l x := rfl
      rw [h5] at h4
      exact (h4.unique (hasDerivAt_const _ _))
    have h4 : ∀ x, Ds (fun x => matS b S k l x * (r k x * r l x)) x =
        matS b S k l x * (Ds (r k) x * r l x) + matS b S l k x * (Ds (r l) x * r k x) := fun x => by
      rw [Ds_mul' (hZ k l).smPer (test_mul (hr k) (hr l)), h3, Ds_mul (hd k) (hd l),
        matS_symm hS l k]
      ring
    simp only [h4] at h2
    rw [integral_add (tInt (t2 k l)) (tInt (t2 l k))] at h2
    linarith
  · -- the term with `J`
    rw [matJ_skew, ibp_cross (hr k) (hr l)]
    have : ∫ x, Dt (r k) x * Ds (r l) x ∂cyl = ∫ x, Ds (r l) x * Dt (r k) x ∂cyl :=
      integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
    rw [this]; ring

/-! ### The identities on `H^{m+1,δ}` -/

variable {m : ℕ} {δ : ℝ} {hδ : 0 ≤ δ}

/-- **`c² ‖v‖² ≤ ‖A v‖²`** in `L²(ℝ × S¹)`. -/
theorem gap_tOp (hS : IsSymm S) (hs : IsLoopSmooth S) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ μ ∈ specSet (asymOp J S), c ≤ |μ|) (v : Fin n → H (m + 1) hδ) :
    c ^ 2 * ∑ k, ‖valCLM (m + 1) hδ (v k)‖ ^ 2 ≤
      ∑ k, ‖valCLM m hδ (tOp m hδ (matJ b J) (matS b S) (isCoef_matS hs) v k)‖ ^ 2 := by
  have hcl : IsClosed {v : Fin n → H (m + 1) hδ | c ^ 2 * ∑ k, ‖valCLM (m + 1) hδ (v k)‖ ^ 2 ≤
      ∑ k, ‖valCLM m hδ (tOp m hδ (matJ b J) (matS b S) (isCoef_matS hs) v k)‖ ^ 2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  refine closure_minimal ?_ hcl (dense_toHn n (m + 1) hδ v)
  rintro _ ⟨r, hr, rfl⟩
  rw [mem_ofPred_eq, tOp_toHn]
  simp only [toHn, norm_sq_val_toH]
  exact test_gap hS hs hc h hr

/-- `⟨∂_s v, A v⟩ = 0`. -/
theorem cross_tOp (hS : IsSymm S) (hs : IsLoopSmooth S) (v : Fin n → H (m + 1) hδ) :
    ∑ k, ⟪valCLM m hδ (dsH m hδ (v k)),
      valCLM m hδ (tOp m hδ (matJ b J) (matS b S) (isCoef_matS hs) v k)⟫ = 0 := by
  have hcl : IsClosed {v : Fin n → H (m + 1) hδ | ∑ k, ⟪valCLM m hδ (dsH m hδ (v k)),
      valCLM m hδ (tOp m hδ (matJ b J) (matS b S) (isCoef_matS hs) v k)⟫ = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  refine closure_minimal ?_ hcl (dense_toHn n (m + 1) hδ v)
  rintro _ ⟨r, hr, rfl⟩
  rw [mem_ofPred_eq, tOp_toHn]
  simp only [toHn, dsH_toH, inner_val_toH]
  exact test_cross hS hs hr

/-- **`‖(∂_s - A) v‖² = ‖∂_s v‖² + ‖A v‖²`** in `L²(ℝ × S¹)`. -/
theorem norm_sq_dOp (hS : IsSymm S) (hs : IsLoopSmooth S) (v : Fin n → H (m + 1) hδ) :
    ∑ k, ‖valCLM m hδ (dOp m hδ (matJ b J) (matS b S) (isCoef_matS hs) v k)‖ ^ 2 =
      ∑ k, ‖valCLM m hδ (dsH m hδ (v k))‖ ^ 2 +
        ∑ k, ‖valCLM m hδ (tOp m hδ (matJ b J) (matS b S) (isCoef_matS hs) v k)‖ ^ 2 := by
  have h1 := cross_tOp (b := b) (J := J) hS hs v
  have h2 : ∀ k, ‖valCLM m hδ (dOp m hδ (matJ b J) (matS b S) (isCoef_matS hs) v k)‖ ^ 2 =
      ‖valCLM m hδ (dsH m hδ (v k))‖ ^ 2 + 2 * ⟪valCLM m hδ (dsH m hδ (v k)),
        valCLM m hδ (tOp m hδ (matJ b J) (matS b S) (isCoef_matS hs) v k)⟫ +
      ‖valCLM m hδ (tOp m hδ (matJ b J) (matS b S) (isCoef_matS hs) v k)‖ ^ 2 := fun k => by
    rw [dOp_apply, map_add, norm_add_sq_real]
  simp only [h2, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h1]; ring

end Loop

end SFT.Fredholm
