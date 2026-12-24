import SFT.Fredholm.SmallGrowth
import GWMemoir.NeckModels

/-!
# `∂_s + J ∂_t + S(t)` on `ℝ × S¹` with the weight `e^{δ|s|}` and asymptotic constants

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §11 and §18.3.2 (maps which approach a periodic orbit
with weight `δ`, up to elements of the kernel of the asymptotic operator); *Polyfold and SFT Notes II*, Theorem G.4.
`A = -J ∂_t - S(t)`; `δ > 0` is such that `0` is the only possible point of `σ(A)` in `[-δ, δ]`; `β` is a cut-off with
`β = 1` for `s ≤ -1` and `β = 0` for `s ≥ 1`.

* `isWeakSol_cut`: `D(β k) = β' k` for `k ∈ ker A`.
* **`dIsoC`**: `(u, k) ↦ D(u + β k)` is an isomorphism `H^{m+1,δ}(ℝ × S¹, V) × ker A ≃ H^{m,δ}(ℝ × S¹, V)`, for every `m`.
* **`dConst`**: `D` on the maps `u + β k₋ + (1 - β) k₊` with asymptotic constants `k₋`, `k₊ ∈ ker A`;
  **`dConst_surjective`**, **`dConst_eq_zero_iff`**: the kernel consists of the constant maps `k₋ = k₊`.
* **`dIsoA`**: the isomorphism `(u, k) ↦ D(u + (1 - 2β) k)` with antipodal constants (the form used by the filler).
* **`dIsoT`**: if `σ(A)` does not meet `[-δ, δ]`, `D : H^{m+1,δ} → H^{m,δ}` is an isomorphism.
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

universe v

variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {n : ℕ} {b : OrthonormalBasis (Fin n) ℝ V} {J : ComplexStr V} {S : C(S¹, V →L[ℝ] V)}

/-! ### Smooth maps -/

theorem IsWeakSol.add {J' : Fin n → Fin n → ℝ} {Z : Fin n → Fin n → ℝ × ℝ → ℝ} (hZ : IsCoefMat Z)
    {u f u' f' : Fin n → ℝ × ℝ → ℝ} (h : IsWeakSol J' Z u f) (h' : IsWeakSol J' Z u' f')
    (hu : ∀ k, LocL (u k)) (hu' : ∀ k, LocL (u' k)) (hf : ∀ k, LocL (f k)) (hf' : ∀ k, LocL (f' k)) :
    IsWeakSol J' Z (fun k x => u k x + u' k x) fun k x => f k x + f' k x := fun r hr => by
  have ht : ∀ k, IsTest fun x => (-1) * Ds (r k) x + tFun J' Z r k x := fun k =>
    ((hr k).ds.const_mul (-1)).add (isTest_tFun hZ hr k)
  simp only [add_mul]
  simp only [fun k => integral_add (hu k _ (ht k)) (hu' k _ (ht k)),
    fun k => integral_add (hf k _ (hr k)) (hf' k _ (hr k)), Finset.sum_add_distrib]
  rw [h r hr, h' r hr]

/-- A smooth periodic map is a weak solution for its classical image under `D`. -/
theorem isWeakSol_smPer (hS : IsSymm S) (hs : IsLoopSmooth S) {p : Fin n → ℝ × ℝ → ℝ}
    (hp : ∀ k, SmPer (p k)) : IsWeakSol (matJ b J) (matS b S) p
      fun k x => Ds (p k) x + tFun (matJ b J) (matS b S) p k x := fun r hr => by
  have hZ := isCoef_matS (b := b) hs
  have i0 : ∀ {q φ : ℝ × ℝ → ℝ}, SmPer q → IsTest φ → Integrable (fun x => q x * φ x) cyl :=
    fun hq hφ => hq.locL _ hφ
  have e1 : ∀ k, ∫ x, (Ds (p k) x + tFun (matJ b J) (matS b S) p k x) * r k x ∂cyl =
      -∫ x, p k x * Ds (r k) x ∂cyl + ∑ l, (matJ b J k l * -∫ x, p l x * Dt (r k) x ∂cyl +
        ∫ x, p l x * (matS b S k l x * r k x) ∂cyl) := fun k => by
    have e : ∀ x, (Ds (p k) x + tFun (matJ b J) (matS b S) p k x) * r k x = Ds (p k) x * r k x +
        ∑ l, (matJ b J k l * (Dt (p l) x * r k x) + p l x * (matS b S k l x * r k x)) := fun x => by
      rw [add_mul, tFun, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun l _ => by ring
    have i1 : ∀ l, Integrable (fun x => matJ b J k l * (Dt (p l) x * r k x) +
        p l x * (matS b S k l x * r k x)) cyl := fun l =>
      ((i0 (hp l).dt (hr k)).const_mul _).add (i0 (hp l) ((hr k).mul_smPer (hZ k l).smPer))
    simp only [e]
    rw [integral_add (i0 (hp k).ds (hr k)) (integrable_finsetSum _ fun l _ => i1 l),
      integral_finsetSum _ fun l _ => i1 l, (hp k).integral_mul_ds (hr k), neg_neg]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_add ((i0 (hp l).dt (hr k)).const_mul _)
      (i0 (hp l) ((hr k).mul_smPer (hZ k l).smPer)), integral_const_mul,
      (hp l).integral_mul_dt (hr k), neg_neg]
  have e2 : ∀ k, ∫ x, p k x * ((-1) * Ds (r k) x + tFun (matJ b J) (matS b S) r k x) ∂cyl =
      -∫ x, p k x * Ds (r k) x ∂cyl + ∑ l, (matJ b J k l * ∫ x, p k x * Dt (r l) x ∂cyl +
        ∫ x, p k x * (matS b S k l x * r l x) ∂cyl) := fun k => by
    have e : ∀ x, p k x * ((-1) * Ds (r k) x + tFun (matJ b J) (matS b S) r k x) =
        -(p k x * Ds (r k) x) +
        ∑ l, (matJ b J k l * (p k x * Dt (r l) x) + p k x * (matS b S k l x * r l x)) := fun x => by
      rw [mul_add, tFun, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun l _ => by ring
    have i1 : ∀ l, Integrable (fun x => matJ b J k l * (p k x * Dt (r l) x) +
        p k x * (matS b S k l x * r l x)) cyl := fun l =>
      ((i0 (hp k) (hr l).dt).const_mul _).add (i0 (hp k) ((hr l).mul_smPer (hZ k l).smPer))
    simp only [e]
    rw [integral_add (f := fun x => -(p k x * Ds (r k) x)) (i0 (hp k) (hr k).ds).neg
      (integrable_finsetSum _ fun l _ => i1 l), integral_neg, integral_finsetSum _ fun l _ => i1 l]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_add ((i0 (hp k) (hr l).dt).const_mul _)
      (i0 (hp k) ((hr l).mul_smPer (hZ k l).smPer)), integral_const_mul]
  simp only [e1, e2, Finset.sum_add_distrib]
  congr 1
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    rw [matJ_skew]; ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [matS_symm hS k l]

/-! ### Kernel loops with a cut-off -/

variable (b) in
/-- The components of `χ(s) k(t)`. -/
def cutK (χ : ℝ → ℝ) (k : C(S¹, V)) (j : Fin n) (x : ℝ × ℝ) : ℝ := χ x.1 * ⟪b j, k (x.2 : S¹)⟫

theorem smPer_cutK (hs : IsLoopSmooth S) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {k : C(S¹, V)}
    (hk : k ∈ kerLoops J S) (j : Fin n) : SmPer (cutK b χ k j) where
  smooth := (hχ.comp contDiff_fst).mul (contDiff_const.inner ℝ
    ((IsEigenLoop.contDiff (mem_kerLoops.1 hk) hs).comp contDiff_snd))
  periodic s t := by simp only [cutK, AddCircle.coe_add, AddCircle.coe_period, add_zero]

theorem isTest_cutK (hs : IsLoopSmooth S) {β : ℝ → ℝ} (hβ : IsCutoff β) {k : C(S¹, V)}
    (hk : k ∈ kerLoops J S) (j : Fin n) : IsTest (cutK b (deriv β) k j) where
  smooth := (smPer_cutK hs (contDiff_deriv_cut hβ) hk j).smooth
  periodic := (smPer_cutK hs (contDiff_deriv_cut hβ) hk j).periodic
  bddSupp := ⟨2, fun s t h => by simp only [cutK, deriv_cut_eq_zero hβ h.le, zero_mul]⟩

/-- **`D(χ k) = χ' k`** for `k ∈ ker A`. -/
theorem isWeakSol_cut (hS : IsSymm S) (hs : IsLoopSmooth S) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {k : C(S¹, V)} (hk : k ∈ kerLoops J S) :
    IsWeakSol (matJ b J) (matS b S) (cutK b χ k) (cutK b (deriv χ) k) := by
  have hp := smPer_cutK (b := b) hs hχ hk
  have hd : ∀ j, Differentiable ℝ (cutK b χ k j) := fun j => (hp j).smooth.differentiable (by simp)
  refine (isWeakSol_smPer (b := b) (J := J) hS hs hp).congr_ae (fun _ => ae_eq_refl _) fun j =>
    ae_of_all _ fun x => ?_
  have d1 : Ds (cutK b χ k j) x = deriv χ x.1 * ⟪b j, k (x.2 : S¹)⟫ :=
    (hasDerivAt_s (hd j) x.1 x.2).unique
      ((hχ.differentiable (by simp) x.1).hasDerivAt.mul_const (⟪b j, k (x.2 : S¹)⟫))
  have d2 : ∀ l, Dt (cutK b χ k l) x = χ x.1 * ⟪b l, J.J (S x.2 (k (x.2 : S¹)))⟫ := fun l => by
    refine (hasDerivAt_t (hd l) x.1 x.2).unique (HasDerivAt.const_mul (χ x.1) ?_)
    have h1 := (hasDerivAt_const x.2 (b l)).inner ℝ (mem_kerLoops.1 hk x.2)
    simpa using h1
  have d3 : tFun (matJ b J) (matS b S) (cutK b χ k) j x = 0 := by
    rw [tFun_eq]
    have e1 : vec b (fun l => Dt (cutK b χ k l) x) = χ x.1 • J.J (S x.2 (k (x.2 : S¹))) := by
      simp only [d2]; rw [vec_smul, vec_inner]
    have e2 : vec b (fun l => cutK b χ k l x) = χ x.1 • k (x.2 : S¹) := by
      change vec b (fun l => χ x.1 * ⟪b l, k (x.2 : S¹)⟫) = _
      rw [vec_smul, vec_inner]
    rw [e1, e2, map_smul, J.sq, map_smul, ← smul_add, neg_add_cancel, smul_zero, inner_zero_right]
  change Ds (cutK b χ k j) x + _ = _
  rw [d1, d3, add_zero]; rfl

variable {m : ℕ} {δ : ℝ} {hδ : 0 ≤ δ} {β : ℝ → ℝ}

variable (m hδ b J) in
/-- `k ↦ β'(s) k(t)`, `ker A → H^{m,δ}`. -/
def kerL (hs : IsLoopSmooth S) (hβ : IsCutoff β) : kerLoops J S →ₗ[ℝ] (Fin n → H m hδ) where
  toFun k j := toH m hδ (isTest_cutK (b := b) hs hβ k.2 j)
  map_add' k l := funext fun j => by
    rw [Pi.add_apply, ← toH_add']
    exact toH_congr (by
      funext x; simp only [cutK, Pi.add_apply, Submodule.coe_add, ContinuousMap.add_apply, inner_add_right,
        mul_add]) _ _
  map_smul' c k := funext fun j => by
    rw [Pi.smul_apply, RingHom.id_apply, toH_smul]
    exact toH_congr (by
      funext x; simp only [cutK, Submodule.coe_smul, ContinuousMap.smul_apply, real_inner_smul_right]
      ring) _ _

theorem val_kerL (hs : IsLoopSmooth S) (hβ : IsCutoff β) (k : kerLoops J S) (j : Fin n) :
    valCLM m hδ (kerL b J m hδ hs hβ k j) =ᵐ[cyl] cutK b (deriv β) k j :=
  Neck.val_toH (isTest_cutK (b := b) hs hβ k.2 j)

variable (m hδ b J) in
/-- **`(u, k) ↦ D(u + β k) = D u + β' k`** on `H^{m+1,δ}(ℝ × S¹, V) × ker A`. -/
def dOpC (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β) :
    ((Fin n → H (m + 1) hδ) × kerLoops J S) →L[ℝ] (Fin n → H m hδ) :=
  haveI := finiteDimensional_kerLoops (J := J) hS
  (dOp m hδ (matJ b J) (matS b S) (isCoef_matS hs)).coprod
    (LinearMap.toContinuousLinearMap (kerL b J m hδ hs hβ))

theorem dOpC_apply (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β)
    (p : (Fin n → H (m + 1) hδ) × kerLoops J S) : dOpC b J m hδ hS hs hβ p =
      dOp m hδ (matJ b J) (matS b S) (isCoef_matS hs) p.1 + kerL b J m hδ hs hβ p.2 := rfl

theorem locL_val (u : H m hδ) : LocL (valCLM m hδ u) := locL_of_memLp (Lp.memLp _)

/-- `dOpC (u, k)` is `D(u + β k)`. -/
theorem isWeakSol_dOpC (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β)
    (p : (Fin n → H (m + 1) hδ) × kerLoops J S) : IsWeakSol (matJ b J) (matS b S)
      (fun j x => valCLM (m + 1) hδ (p.1 j) x + cutK b β p.2 j x)
      fun j => valCLM m hδ (dOpC b J m hδ hS hs hβ p j) := by
  refine ((isWeakSol_dOp (b := b) (J := J) hS hs p.1).add (isCoef_matS hs)
    (isWeakSol_cut hS hs hβ.smooth p.2.2) (fun j => locL_val _)
    (fun j => (smPer_cutK hs hβ.smooth p.2.2 j).locL) (fun j => locL_val _)
    fun j => (smPer_cutK hs (contDiff_deriv_cut hβ) p.2.2 j).locL).congr_ae (fun _ => ae_eq_refl _)
    fun j => ?_
  rw [dOpC_apply, Pi.add_apply, map_add]
  filter_upwards [Lp.coeFn_add (valCLM m hδ (dOp m hδ (matJ b J) (matS b S) (isCoef_matS hs) p.1 j))
    (valCLM m hδ (kerL b J m hδ hs hβ p.2 j)), val_kerL (m := m) (hδ := hδ) (b := b) hs hβ p.2 j]
    with x h1 h2
  rw [h1, Pi.add_apply, h2]

/-! ### Weights -/

theorem iteratedDeriv_cut_zero (hβ : IsCutoff β) (i : ℕ) {s : ℝ} (hs : 1 < s) : iteratedDeriv i β s = 0 := by
  have h1 : β =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [lt_mem_nhds hs] with t ht using hβ.zero_of_ge ht.le
  rw [h1.iteratedDeriv_eq]
  rcases i with _ | i
  · simp
  · simp

/-- `e^{δ|s|} |β^{(i)}(s)| ≤ C e^{-δ s}`. -/
theorem cut_bound (hβ : IsCutoff β) (hδ : 0 ≤ δ) (i : ℕ) :
    ∃ C, ∀ s, |Real.exp (δ * |s|) * iteratedDeriv i β s| ≤ C * Real.exp (-δ * s) := by
  obtain ⟨C, hC⟩ := (mult_cut hβ i).bdd
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC i le_rfl 0)
  refine ⟨C * Real.exp (2 * δ), fun s => ?_⟩
  rcases lt_or_ge 1 s with h | h
  · rw [iteratedDeriv_cut_zero hβ i h, mul_zero, abs_zero]; positivity
  · rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm, mul_assoc, ← Real.exp_add]
    refine mul_le_mul (hC i le_rfl s) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hC0
    rcases abs_cases s with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> nlinarith

/-- `e^{δ|s|} |(1-β)^{(i)}(s)| ≤ C e^{δ s}`. -/
theorem cut_bound' (hβ : IsCutoff β) (hδ : 0 ≤ δ) (i : ℕ) :
    ∃ C, ∀ s, |Real.exp (δ * |s|) * iteratedDeriv i (fun s => β (-s)) s| ≤ C * Real.exp (δ * s) := by
  obtain ⟨C, hC⟩ := cut_bound hβ hδ i
  refine ⟨C, fun s => ?_⟩
  have h1 := hC (-s)
  rw [abs_neg, neg_mul_neg] at h1
  rw [iteratedDeriv_comp_neg, smul_eq_mul, mul_left_comm, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul]
  exact h1

/-- **Gluing**: `(1 - β) u₊ + β u₋` has the weight `e^{δ|s|}` if `u₊` has the weight `e^{δ s}` and `u₋` the weight
`e^{-δ s}`. -/
theorem glue_memH (hβ : IsCutoff β) (hδ : 0 ≤ δ) {u u' : ℝ × ℝ → ℝ} (hu : MemW m δ u)
    (hu' : MemW m (-δ) u') : ∃ v : H m hδ, valCLM m hδ v =ᵐ[cyl] fun x => β (-x.1) * u x + β x.1 * u' x := by
  have hρ : Continuous fun s : ℝ => Real.exp (δ * |s|) := by fun_prop
  have hβ' : ContDiff ℝ ∞ fun s => β (-s) := hβ.smooth.comp contDiff_neg
  have h1 := weighted_mul (locL_of_exp hu.1) hu.1 (fun p q hpq => by
    obtain ⟨g, h1, h2⟩ := hu.2 p q hpq
    exact ⟨g, locL_of_exp h2, h1, h2⟩) hβ' hρ (contDiff_exp_mul δ).continuous
    (fun s => Real.exp_pos _) (cut_bound' hβ hδ)
  have h2 := weighted_mul (locL_of_exp hu'.1) hu'.1 (fun p q hpq => by
    obtain ⟨g, h1, h2⟩ := hu'.2 p q hpq
    exact ⟨g, locL_of_exp h2, h1, h2⟩) hβ.smooth hρ (contDiff_exp_mul (-δ)).continuous
    (fun s => Real.exp_pos _) (cut_bound hβ hδ)
  have k1 : MemLp (fun x => β (-x.1) * u x) 2 cyl := by
    obtain ⟨C, hC⟩ := cut_bound' hβ hδ 0
    simp only [iteratedDeriv_zero] at hC
    refine hu.1.of_le_mul (c := C) (((hβ'.continuous.comp continuous_fst).aestronglyMeasurable).mul ?_)
      (ae_of_all _ fun x => ?_)
    · refine (((contDiff_exp_mul (-δ)).continuous.comp continuous_fst).aestronglyMeasurable.mul
        hu.1.1).congr (ae_of_all _ fun x => ?_)
      simp only [Pi.mul_apply, Function.comp]
      rw [← mul_assoc, ← Real.exp_add]; simp
    · rw [norm_mul, norm_mul, ← mul_assoc, Real.norm_eq_abs, Real.norm_eq_abs (Real.exp _),
        abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (hC x.1)) (norm_nonneg _)
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (by positivity))
  have k2 : MemLp (fun x => β x.1 * u' x) 2 cyl := by
    obtain ⟨C, hC⟩ := cut_bound hβ hδ 0
    simp only [iteratedDeriv_zero] at hC
    refine hu'.1.of_le_mul (c := C) (((hβ.continuous.comp continuous_fst).aestronglyMeasurable).mul ?_)
      (ae_of_all _ fun x => ?_)
    · refine (((contDiff_exp_mul δ).continuous.comp continuous_fst).aestronglyMeasurable.mul
        hu'.1.1).congr (ae_of_all _ fun x => ?_)
      simp only [Pi.mul_apply, Function.comp]
      rw [← mul_assoc, ← Real.exp_add]; simp
    · rw [norm_mul, norm_mul, ← mul_assoc, Real.norm_eq_abs, Real.norm_eq_abs (Real.exp _),
        abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (hC x.1)) (norm_nonneg _)
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (by positivity))
  have h3 : MemH m δ fun x => β (-x.1) * u x + β x.1 * u' x := fun p q hpq => by
    obtain ⟨g, a1, a2⟩ := h1 p q hpq
    obtain ⟨g', b1, b2⟩ := h2 p q hpq
    refine ⟨g + g', a1.add b1 k1 k2 (memLp_of_weighted hδ a2) (memLp_of_weighted hδ b2), ?_⟩
    refine (a2.add b2).ae_eq (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply, wt]; ring
  have h4 : MemLp (fun x => β (-x.1) * u x + β x.1 * u' x) 2 cyl := k1.add k2
  have h5 : MemH m δ h4.toLp := fun p q hpq => by
    obtain ⟨g, a1, a2⟩ := h3 p q hpq
    exact ⟨g, a1.congr_ae h4.coeFn_toLp.symm (ae_eq_refl _), a2⟩
  exact ⟨((⟨h4.toLp, h5⟩ : Hsub m hδ) : H m hδ), h4.coeFn_toLp⟩

/-- `H^{m,δ}` with the weight `e^{δ|s|}` is contained in the space with the weight `e^{c s}`, `|c| ≤ δ`. -/
theorem memW_of_H (u : H m hδ) {c : ℝ} (hc : |c| ≤ δ) : MemW m c (valCLM m hδ u) := by
  have key : ∀ g : ℝ × ℝ → ℝ, MemLp (fun x => wt δ x * g x) 2 cyl →
      MemLp (fun x => Real.exp (c * x.1) * g x) 2 cyl := fun g hg => by
    refine hg.of_le_mul (c := 1) ?_ (ae_of_all _ fun x => ?_)
    · exact ((contDiff_exp_mul c).continuous.comp continuous_fst).aestronglyMeasurable.mul
        (memLp_of_weighted hδ hg).1
    · rw [one_mul, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs (wt _ _), abs_of_pos (Real.exp_pos _),
        abs_of_pos (wt_pos _ _)]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ((le_abs_self _).trans ?_)) (norm_nonneg _)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  refine ⟨key _ (memLp_wt_val u), fun p q hpq => ?_⟩
  obtain ⟨g, h1, h2⟩ := memH_val u p q hpq
  exact ⟨g, h1, key g h2⟩

/-- `β k` has the weight `e^{δ s}`, in `L²`. -/
theorem memLp_cutK (hβ : IsCutoff β) (hδ0 : 0 < δ) (k : C(S¹, V)) (j : Fin n) :
    MemLp (fun x => Real.exp (δ * x.1) * cutK b β k j x) 2 cyl ∧
      MemLp (fun x => Real.exp (-δ * x.1) * cutK b (fun s => β (-s)) k j x) 2 cyl := by
  have hkc : Continuous fun x : ℝ × ℝ => ⟪b j, k (x.2 : S¹)⟫ :=
    continuous_const.inner (k.continuous.comp ((AddCircle.continuous_mk' 1).comp continuous_snd))
  have hkb : ∀ x : ℝ × ℝ, ‖⟪b j, k (x.2 : S¹)⟫‖ ≤ ‖k‖ := fun x => by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [b.orthonormal.1 j, one_mul]; exact k.norm_coe_le_norm _
  have key : ∀ {c C : ℝ} {χ : ℝ → ℝ}, Continuous χ →
      (∀ s, |Real.exp (δ * |s|) * χ s| ≤ C * Real.exp (-c * s)) →
      MemLp (fun x => Real.exp (c * x.1) * cutK b χ k j x) 2 cyl := fun {c C χ} hχ h => by
    refine (memLp_wt_neg hδ0).of_le_mul (c := C * ‖k‖) ?_ (ae_of_all _ fun x => ?_)
    · exact (((contDiff_exp_mul c).continuous.comp continuous_fst).mul
        ((hχ.comp continuous_fst).mul hkc)).aestronglyMeasurable
    · have h1 := h x.1
      have hC0 : 0 ≤ C := by
        have := (abs_nonneg _).trans h1
        exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
      rw [abs_mul, abs_of_pos (Real.exp_pos _)] at h1
      have h2 : Real.exp (c * x.1) * |χ x.1| ≤ C * Real.exp (-δ * |x.1|) := by
        have h3 := mul_le_mul_of_nonneg_left h1
          (mul_pos (Real.exp_pos (c * x.1)) (Real.exp_pos (-δ * |x.1|))).le
        have e1 : Real.exp (-δ * |x.1|) * Real.exp (δ * |x.1|) = 1 := by rw [← Real.exp_add]; simp
        have e2 : Real.exp (c * x.1) * Real.exp (-c * x.1) = 1 := by rw [← Real.exp_add]; simp
        calc Real.exp (c * x.1) * |χ x.1| = Real.exp (c * x.1) * Real.exp (-δ * |x.1|) *
              (Real.exp (δ * |x.1|) * |χ x.1|) := by
              linear_combination (-(Real.exp (c * x.1) * |χ x.1|)) * e1
          _ ≤ _ := h3
          _ = _ := by linear_combination (C * Real.exp (-δ * |x.1|)) * e2
      rw [norm_mul, cutK, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        Real.norm_eq_abs (wt _ _), abs_of_pos (wt_pos _ _), ← mul_assoc]
      calc _ ≤ C * Real.exp (-δ * |x.1|) * ‖k‖ :=
            mul_le_mul h2 (hkb x) (norm_nonneg _) (by positivity)
        _ = _ := by rw [wt]; ring
  obtain ⟨C, hC⟩ := cut_bound hβ hδ0.le 0
  obtain ⟨C', hC'⟩ := cut_bound' hβ hδ0.le 0
  simp only [iteratedDeriv_zero] at hC hC'
  exact ⟨key hβ.continuous hC, key (hβ.continuous.comp continuous_neg) (by simpa only [neg_neg] using hC')⟩

/-! ### The isomorphism -/

variable (hδ0 : 0 < δ) (h0 : ∀ μ ∈ specSet (asymOp J S), |μ| ≤ δ → μ = 0)

include hδ0 in
theorem dOpC_injective (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β) :
    Injective (dOpC b J m hδ hS hs hβ) := by
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  have h1 := isWeakSol_dOpC (b := b) (J := J) (m := m) (hδ := hδ) hS hs hβ p
  rw [hp] at h1
  have h1' : IsWeakSol (matJ b J) (matS b S)
      (fun j x => valCLM (m + 1) hδ (p.1 j) x + cutK b β p.2 j x) fun _ _ => 0 :=
    h1.congr_ae (fun _ => ae_eq_refl _) fun j => by
      rw [Pi.zero_apply, map_zero]; exact Lp.coeFn_zero ℝ 2 cyl
  -- `u + β k = 0`
  have h2 := weak_unique_exp hS hs δ (fun j => by
    refine ((memW_of_H (p.1 j) (abs_of_pos hδ0).le).1.add
      (memLp_cutK (b := b) hβ hδ0 (p.2 : C(S¹, V)) j).1).ae_eq (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply]; ring) h1'
  -- `u - (1 - β) k = 0`
  have hk := isWeakSol_cut (b := b) hS hs (χ := fun _ => 1) contDiff_const p.2.2
  have h3 : IsWeakSol (matJ b J) (matS b S) (fun j x => valCLM (m + 1) hδ (p.1 j) x -
      cutK b (fun s => β (-s)) p.2 j x) fun _ _ => 0 := by
    refine (h1'.sub (isCoef_matS hs) hk
      (fun j => (locL_val _).add (smPer_cutK hs hβ.smooth p.2.2 j).locL)
      (fun j => (smPer_cutK hs contDiff_const p.2.2 j).locL) (fun _ => LocL.zero)
      fun j => (smPer_cutK hs (by simp only [deriv_const']; exact contDiff_const) p.2.2 j).locL).congr_ae
      (fun j => ae_of_all _ fun x => ?_) fun j => ae_of_all _ fun x => ?_
    · simp only [cutK]
      linear_combination ⟪b j, (p.2 : C(S¹, V)) (x.2 : S¹)⟫ * hβ.symm x.1
    · simp [cutK]
  have h4 := weak_unique_exp hS hs (-δ) (fun j => by
    refine ((memW_of_H (p.1 j) (by rw [abs_neg, abs_of_pos hδ0])).1.sub
      (memLp_cutK (b := b) hβ hδ0 (p.2 : C(S¹, V)) j).2).ae_eq (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply]; ring) h3
  -- `k = 0`
  have h5 : ∀ j, (fun x : ℝ × ℝ => ⟪b j, (p.2 : C(S¹, V)) (x.2 : S¹)⟫) =ᵐ[cyl] 0 := fun j => by
    filter_upwards [h2 j, h4 j] with x a1 a2
    simp only [cutK, Pi.zero_apply] at a1 a2 ⊢
    linear_combination a1 - a2 - ⟪b j, (p.2 : C(S¹, V)) (x.2 : S¹)⟫ * hβ.symm x.1
  have hk0 : p.2 = 0 := by
    refine Subtype.ext (ContinuousMap.ext fun y => ?_)
    have h6 : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ⟪b j, (p.2 : C(S¹, V)) (t : S¹)⟫ = 0 := fun j => by
      have h7 : ∀ᵐ s : ℝ, ∀ᵐ t : ℝ ∂(volume.restrict (Ioc (0 : ℝ) 1)),
          ⟪b j, (p.2 : C(S¹, V)) (t : S¹)⟫ = 0 := Measure.ae_ae_of_ae_prod (h5 j)
      obtain ⟨s, hs'⟩ := h7.exists
      have hc : Continuous fun t : ℝ => ⟪b j, (p.2 : C(S¹, V)) (t : S¹)⟫ :=
        continuous_const.inner ((p.2 : C(S¹, V)).continuous.comp (AddCircle.continuous_mk' 1))
      have h8 : ∀ᵐ t : ℝ ∂(volume.restrict (Icc (0 : ℝ) 1)),
          ⟪b j, (p.2 : C(S¹, V)) (t : S¹)⟫ = 0 := by rwa [← restrict_Ioc_eq_restrict_Icc]
      exact fun t ht => Measure.eqOn_Icc_of_ae_eq volume zero_ne_one h8 hc.continuousOn
        continuousOn_const ht
    obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Icc (0 : ℝ) 1, (t : S¹) = y := by
      obtain ⟨t, ht⟩ := (AddCircle.equivIco 1 0).symm.surjective y
      exact ⟨t, ⟨t.2.1, by simpa using t.2.2.le⟩, ht⟩
    rw [← vec_inner (b := b) ((p.2 : C(S¹, V)) (t : S¹))]
    simp only [h6 _ t ht, vec, zero_smul, Finset.sum_const_zero]
    rfl
  refine Prod.ext (funext fun j => H.ext_ae ?_) hk0
  have h9 := h2 j
  rw [Prod.fst_zero, Pi.zero_apply, map_zero]
  filter_upwards [h9, Lp.coeFn_zero ℝ 2 cyl] with x a1 a2
  rw [a2, Pi.zero_apply]
  simpa [cutK, hk0] using a1

include hδ0 h0 in
theorem dOpC_surjective (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β) :
    Surjective (dOpC b J m hδ hS hs hβ) := fun f => by
  have hf : ∀ {c : ℝ}, |c| ≤ δ → ∀ j, MemW m c (valCLM m hδ (f j)) := fun hc j => memW_of_H _ hc
  have a1 : |δ| ≤ δ := (abs_of_pos hδ0).le
  have a2 : |-δ| ≤ δ := by rw [abs_neg]; exact a1
  obtain ⟨u, hu, hu1, -⟩ := exists_unique_weakSol (b := b) (J := J) (a := δ) hS hs
    (fun h => hδ0.ne' (neg_eq_zero.1 (h0 _ h a2))) (hf a1)
  obtain ⟨u', hu', hu1', -⟩ := exists_unique_weakSol (b := b) (J := J) (a := -δ) hS hs
    (fun h => hδ0.ne' (by rw [neg_neg] at h; exact h0 _ h a1)) (hf a2)
  have hl : ∀ {l : ℕ} {c : ℝ} {g : ℝ × ℝ → ℝ}, MemW l c g → LocL g := fun h => locL_of_exp h.1
  have h1 := hu1.sub (isCoef_matS hs) hu1' (fun j => hl (hu j)) (fun j => hl (hu' j))
    (fun j => locL_val _) fun j => locL_val _
  simp only [sub_self] at h1
  obtain ⟨k, hk, hk'⟩ := weak_modes (b := b) (J := J) hS hs hδ (fun μ hμ hlt => h0 μ hμ hlt.le)
    (fun j => memLp_sub_cosh hδ (hu j).1 (hu' j).1) h1
  choose v hv using fun j => glue_memH hβ hδ (hu j) (hu' j)
  -- `v = u - β k`
  have hv' : ∀ j, (fun x => valCLM (m + 1) hδ (v j) x + cutK b β k j x) =ᵐ[cyl] u j := fun j => by
    filter_upwards [hv j, hk' j] with x c1 c2
    rw [c1, cutK, ← c2]
    linear_combination (u j x) * hβ.symm x.1
  refine ⟨(v, ⟨k, hk⟩), ?_⟩
  have h2 := (isWeakSol_dOpC (b := b) (J := J) (m := m) (hδ := hδ) hS hs hβ (v, ⟨k, hk⟩)).congr_ae hv'
    fun _ => ae_eq_refl _
  -- both sides are images of `u`
  have h3 : IsWeakSol (matJ b J) (matS b S)
      (fun j => valCLM (m + 1) hδ ((0 : Fin n → H (m + 1) hδ) j)) fun j => valCLM m hδ
        ((dOpC b J m hδ hS hs hβ (v, ⟨k, hk⟩) - f) j) := by
    refine (h2.sub (isCoef_matS hs) hu1 (fun j => hl (hu j)) (fun j => hl (hu j))
      (fun j => locL_val _) fun j => locL_val _).congr_ae (fun j => ?_) fun j => ?_
    · rw [Pi.zero_apply, map_zero]
      filter_upwards [Lp.coeFn_zero ℝ 2 cyl] with x hx
      rw [hx, sub_self]; rfl
    · rw [Pi.sub_apply, map_sub]
      exact (Lp.coeFn_sub _ _).symm
  have h4 := h3.dOp_eq hS hs
  rw [map_zero] at h4
  exact (sub_eq_zero.1 h4.symm)

variable (m b) in
/-- **`(u, k) ↦ D(u + β k)`, `H^{m+1,δ}(ℝ × S¹, V) × ker A ≃ H^{m,δ}(ℝ × S¹, V)`**, for every `m`, if `0` is the only possible
point of `σ(A)` in `[-δ, δ]`, `δ > 0`. -/
def dIsoC (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β) :
    ((Fin n → H (m + 1) hδ0.le) × kerLoops J S) ≃L[ℝ] (Fin n → H m hδ0.le) :=
  haveI := finiteDimensional_kerLoops (J := J) hS
  haveI : CompleteSpace (kerLoops J S) := FiniteDimensional.complete ℝ _
  ContinuousLinearEquiv.ofBijective (dOpC b J m hδ0.le hS hs hβ)
    (LinearMap.ker_eq_bot.2 (dOpC_injective hδ0 hS hs hβ))
    (LinearMap.range_eq_top.2 (dOpC_surjective hδ0 h0 hS hs hβ))

theorem dIsoC_apply (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β)
    (p : (Fin n → H (m + 1) hδ0.le) × kerLoops J S) :
    dIsoC b m hδ0 h0 hS hs hβ p = dOpC b J m hδ0.le hS hs hβ p := rfl

/-! ### Asymptotic constants at both ends -/

variable (m hδ b J) in
/-- **`D` on the maps `u + β k₋ + (1 - β) k₊`** with asymptotic constants `k₋`, `k₊ ∈ ker A`. -/
def dConst (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β) :
    ((Fin n → H (m + 1) hδ) × (kerLoops J S × kerLoops J S)) →L[ℝ] (Fin n → H m hδ) :=
  (dOpC b J m hδ hS hs hβ).comp ((ContinuousLinearMap.id ℝ _).prodMap
    (ContinuousLinearMap.fst ℝ _ _ - ContinuousLinearMap.snd ℝ _ _))

theorem dConst_apply (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β)
    (p : (Fin n → H (m + 1) hδ) × (kerLoops J S × kerLoops J S)) :
    dConst b J m hδ hS hs hβ p = dOpC b J m hδ hS hs hβ (p.1, p.2.1 - p.2.2) := rfl

theorem isWeakSol_dConst (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β)
    (p : (Fin n → H (m + 1) hδ) × (kerLoops J S × kerLoops J S)) : IsWeakSol (matJ b J) (matS b S)
      (fun j x => valCLM (m + 1) hδ (p.1 j) x + (β x.1 * ⟪b j, (p.2.1 : C(S¹, V)) (x.2 : S¹)⟫ +
        (1 - β x.1) * ⟪b j, (p.2.2 : C(S¹, V)) (x.2 : S¹)⟫))
      fun j => valCLM m hδ (dConst b J m hδ hS hs hβ p j) := by
  have hk := isWeakSol_cut (b := b) hS hs (χ := fun _ => 1) contDiff_const p.2.2.2
  have hq := isWeakSol_dOpC (b := b) (J := J) (m := m) (hδ := hδ) hS hs hβ (p.1, p.2.1 - p.2.2)
  refine (hq.add (isCoef_matS hs) hk
    (fun j => (locL_val _).add (smPer_cutK hs hβ.smooth (p.2.1 - p.2.2).2 j).locL)
    (fun j => (smPer_cutK hs contDiff_const p.2.2.2 j).locL) (fun j => locL_val _)
    fun j => (smPer_cutK hs (by simp only [deriv_const']; exact contDiff_const) p.2.2.2 j).locL).congr_ae
    (fun j => ae_of_all _ fun x => ?_) fun j => ae_of_all _ fun x => ?_
  · simp only [cutK, Submodule.coe_sub, ContinuousMap.sub_apply, inner_sub_right]; ring
  · simp [cutK, dConst_apply]

include hδ0 h0 in
/-- **`D` with asymptotic constants is onto.** -/
theorem dConst_surjective (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β) :
    Surjective (dConst b J m hδ hS hs hβ) := fun f => by
  obtain ⟨p, hp⟩ := dOpC_surjective (m := m) (hδ := hδ) (b := b) hδ0 h0 hS hs hβ f
  exact ⟨(p.1, p.2, 0), by rw [dConst_apply, sub_zero]; exact hp⟩

include hδ0 in
/-- **The kernel of `D` with asymptotic constants** is `ker A`: the maps `k(t)`, constant in `s`. -/
theorem dConst_eq_zero_iff (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β)
    (p : (Fin n → H (m + 1) hδ) × (kerLoops J S × kerLoops J S)) :
    dConst b J m hδ hS hs hβ p = 0 ↔ p.1 = 0 ∧ p.2.1 = p.2.2 := by
  rw [dConst_apply, ← map_zero (dOpC b J m hδ hS hs hβ), (dOpC_injective hδ0 hS hs hβ).eq_iff,
    Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, sub_eq_zero]

/-! ### Antipodal constants -/

variable (m hδ b J) in
/-- **`D` on the maps with antipodal asymptotic constants**: `(u, k) ↦ D(u + (1 - 2β) k)`, `k ∈ ker A`; the limits are
`k` at `+∞` and `-k` at `-∞`. -/
def dAnti (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β) :
    ((Fin n → H (m + 1) hδ) × kerLoops J S) →L[ℝ] (Fin n → H m hδ) :=
  (dConst b J m hδ hS hs hβ).comp ((ContinuousLinearMap.id ℝ _).prodMap
    ((-ContinuousLinearMap.id ℝ _).prod (ContinuousLinearMap.id ℝ _)))

theorem dAnti_apply (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β)
    (p : (Fin n → H (m + 1) hδ) × kerLoops J S) :
    dAnti b J m hδ hS hs hβ p = dConst b J m hδ hS hs hβ (p.1, -p.2, p.2) := rfl

include hδ0 h0 in
/-- The analogue of HWZ, *Applications of Polyfold Theory I*, Proposition 4.15, for the loop `S`. -/
theorem dAnti_bijective (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β) :
    Bijective (dAnti b J m hδ hS hs hβ) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun p hp => ?_, fun f => ?_⟩
  · rw [dAnti_apply, dConst_eq_zero_iff hδ0] at hp
    have h2 : (2 : ℝ) • p.2 = 0 := by
      rw [two_smul]; nth_rewrite 1 [← hp.2]; exact neg_add_cancel _
    exact Prod.ext hp.1 ((smul_eq_zero.1 h2).resolve_left two_ne_zero)
  · obtain ⟨p, hp⟩ := dOpC_surjective (m := m) (hδ := hδ) (b := b) hδ0 h0 hS hs hβ f
    refine ⟨(p.1, (-(1 / 2) : ℝ) • p.2), ?_⟩
    rw [dAnti_apply, dConst_apply, ← hp]
    congr 1
    refine Prod.ext rfl ?_
    module

variable (m b) in
/-- **`(u, k) ↦ D(u + (1 - 2β) k)` is an isomorphism** `H^{m+1,δ}(ℝ × S¹, V) × ker A ≃ H^{m,δ}(ℝ × S¹, V)`. -/
def dIsoA (hS : IsSymm S) (hs : IsLoopSmooth S) (hβ : IsCutoff β) :
    ((Fin n → H (m + 1) hδ0.le) × kerLoops J S) ≃L[ℝ] (Fin n → H m hδ0.le) :=
  haveI := finiteDimensional_kerLoops (J := J) hS
  haveI : CompleteSpace (kerLoops J S) := FiniteDimensional.complete ℝ _
  ContinuousLinearEquiv.ofBijective (dAnti b J m hδ0.le hS hs hβ)
    (LinearMap.ker_eq_bot.2 (dAnti_bijective hδ0 h0 hS hs hβ).1)
    (LinearMap.range_eq_top.2 (dAnti_bijective hδ0 h0 hS hs hβ).2)

/-! ### The case without kernel -/

/-- **`D : H^{m+1,δ} → H^{m,δ}` is bijective** if `σ(A)` does not meet `[-δ, δ]`, `δ ≥ 0`. -/
theorem dOp_bijective (hδ : 0 ≤ δ) (h0 : ∀ μ ∈ specSet (asymOp J S), δ < |μ|) (hS : IsSymm S)
    (hs : IsLoopSmooth S) : Bijective (dOp m hδ (matJ b J) (matS b S) (isCoef_matS hs)) := by
  refine ⟨dOp_injective hS hs, ?_⟩
  have h00 : (0 : ℝ) ∉ specSet (asymOp J S) := fun h => absurd (h0 0 h) (by simpa using hδ)
  rcases hδ.eq_or_lt with rfl | hδ0
  · exact dOp_surjective hS hs h00 m
  · intro f
    obtain ⟨p, hp⟩ := dOpC_surjective (m := m) (hδ := hδ) (b := b) hδ0
      (fun μ hμ h => absurd (h0 μ hμ) (not_lt.2 h)) hS hs isCutoff_stdCutoff f
    have hk : p.2 = 0 := Subtype.ext ((Submodule.eq_bot_iff _).1 (kerLoops_eq_bot h00) _ p.2.2)
    rw [dOpC_apply, hk, map_zero, add_zero] at hp
    exact ⟨p.1, hp⟩

variable (m b) in
/-- **`∂_s + J ∂_t + S(t) : H^{m+1,δ}(ℝ × S¹, V) ≃ H^{m,δ}(ℝ × S¹, V)`** with the weight `e^{δ|s|}`, if `σ(A)` does not meet
`[-δ, δ]`. -/
def dIsoT (hδ : 0 ≤ δ) (h0 : ∀ μ ∈ specSet (asymOp J S), δ < |μ|) (hS : IsSymm S) (hs : IsLoopSmooth S) :
    (Fin n → H (m + 1) hδ) ≃L[ℝ] (Fin n → H m hδ) :=
  ContinuousLinearEquiv.ofBijective (dOp m hδ (matJ b J) (matS b S) (isCoef_matS hs))
    (LinearMap.ker_eq_bot.2 (dOp_bijective hδ h0 hS hs).1)
    (LinearMap.range_eq_top.2 (dOp_bijective hδ h0 hS hs).2)

end SFT.Fredholm
