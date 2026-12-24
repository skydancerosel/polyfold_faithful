import SFT.Fredholm.HalfCylinder
import SFT.Fredholm.NegativeWeight
import Mathlib.Analysis.Complex.Periodic

/-!
# The hypotheses of `SFT/Fredholm` are satisfied

The theorems about `D = ∂_s + J ∂_t + S(t)` suppose that `S` is symmetric and smooth, and that the weight avoids the spectrum of
`A = -J ∂_t - S(t)`.

* **`exists_admissible`**: for every symmetric `S` there is `δ₀ > 0` such that `0` is the only possible point of `σ(A)` in
  `[-δ₀, δ₀]`; so the hypothesis on the weight is satisfied for all `0 < δ ≤ δ₀`.
* `V = ℂ`, `J = i`, `S = c` a real constant: `isSymm_constS`, `isLoopSmooth_constS`; **`zero_not_mem_specSet_constS`**: `0 ∉ σ(A)`
  when `c ∉ 2πℤ`, for instance `c = 1`; **`mem_kerLoops_zero`**: for `S = 0`, the constant loops are the kernel of `A`.
* `exists_dIso`, `exists_dIsoA`, `exists_dNeg_uniform`: the main theorems applied to these.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open scoped ContDiff Topology RealInnerProductSpace
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg GWMemoir.NegWeight

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Fredholm

universe v

variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {J : ComplexStr V} {S : C(S¹, V →L[ℝ] V)}

/-- **Admissible weights exist** for every symmetric loop `S`. -/
theorem exists_admissible (J : ComplexStr V) (hS : IsSymm S) :
    ∃ δ₀, 0 < δ₀ ∧ ∀ μ ∈ specSet (asymOp J S), |μ| ≤ δ₀ → μ = 0 := by
  obtain ⟨B⟩ := exists_eigenBasis J hS
  have hf : {i | |B.lam i| ≤ 1}.Finite := by
    have h1 := B.tendsto.eventually (eventually_gt_atTop (1 : ℝ))
    rw [eventually_cofinite] at h1
    simpa only [not_lt] using h1
  have key : ∀ s : Finset ℝ, ∃ d, 0 < d ∧ ∀ μ ∈ s, |μ| ≤ d → μ = 0 := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | insert x s _ ih =>
      obtain ⟨d, hd, h⟩ := ih
      by_cases hx : x = 0
      · refine ⟨d, hd, fun μ hμ hle => ?_⟩
        rcases Finset.mem_insert.1 hμ with h1 | h1
        · rw [h1, hx]
        · exact h μ h1 hle
      · refine ⟨min d (|x| / 2), lt_min hd (by positivity), fun μ hμ hle => ?_⟩
        rcases Finset.mem_insert.1 hμ with h1 | h1
        · have h2 := hle.trans (min_le_right _ _)
          rw [h1] at h2
          have := abs_pos.2 hx
          linarith
        · exact h μ h1 (hle.trans (min_le_left _ _))
  obtain ⟨d, hd, h⟩ := key (hf.image B.lam).toFinset
  refine ⟨min d 1, lt_min hd one_pos, fun μ hμ hle => ?_⟩
  obtain ⟨i, rfl⟩ := (B.mem_specSet_iff hS).1 hμ
  exact h _ ((hf.image B.lam).mem_toFinset.2 ⟨i, hle.trans (min_le_right _ _), rfl⟩)
    (hle.trans (min_le_left _ _))

/-! ### `V = ℂ` -/

/-- Multiplication by `i` on `ℂ`. -/
def iStr : ComplexStr ℂ where
  J := Complex.I • ContinuousLinearMap.id ℝ ℂ
  sq v := by
    change Complex.I * (Complex.I * v) = -v
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  skew u v := by
    change ⟪Complex.I * u, v⟫ = -⟪u, Complex.I * v⟫
    simp only [Complex.inner, map_mul, Complex.conj_I, Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
    ring

/-- The constant loop `S(t) = c`. -/
def constS (c : ℝ) : C(S¹, ℂ →L[ℝ] ℂ) := ContinuousMap.const _ (c • ContinuousLinearMap.id ℝ ℂ)

theorem constS_apply (c : ℝ) (x : S¹) (v : ℂ) : constS c x v = c • v := rfl

theorem isSymm_constS (c : ℝ) : IsSymm (constS c) := fun x u v => by
  rw [constS_apply, constS_apply, real_inner_smul_left, real_inner_smul_right]

theorem isLoopSmooth_constS (c : ℝ) : IsLoopSmooth (constS c) := contDiff_const

/-- `0` is not in the spectrum of `-i ∂_t - c` when `c ∉ 2πℤ`. -/
theorem zero_not_mem_specSet_constS {c : ℝ} (hc : ∀ n : ℤ, c ≠ n * (2 * Real.pi)) :
    (0 : ℝ) ∉ specSet (asymOp iStr (constS c)) := by
  rw [mem_specSet_iff_loop]
  rintro ⟨u, hu0, hu⟩
  have hu' : ∀ t : ℝ, HasDerivAt (fun t : ℝ => u (t : S¹)) (Complex.I * (c * u (t : S¹))) t := fun t => by
    refine (hu t).congr_deriv ?_
    change Complex.I * (constS c t (u (t : S¹)) + (0 : ℝ) • u (t : S¹)) = _
    rw [constS_apply, zero_smul, add_zero, Complex.real_smul]
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (-(Complex.I * c * t)) * u (t : S¹)) 0 t := fun t => by
    have e1 : HasDerivAt (fun t : ℝ => -(Complex.I * c * (t : ℂ))) (-(Complex.I * c)) t := by
      have h := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * c)).neg
      exact h.congr_deriv (by simp)
    exact (e1.cexp.mul (hu' t)).congr_deriv (by ring)
  have h2 : ∀ t : ℝ, Complex.exp (-(Complex.I * c * t)) * u (t : S¹) = u 0 := fun t => by
    have := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv) t 0
    simpa using this
  have h3 : ∀ t : ℝ, u (t : S¹) = Complex.exp (Complex.I * c * t) * u 0 := fun t => by
    rw [← h2 t, ← mul_assoc, ← Complex.exp_add]; simp
  have h4 : u 0 ≠ 0 := fun h => hu0 (ContinuousMap.ext fun x => by
    induction x using QuotientAddGroup.induction_on with
    | H t =>
      have := h3 t
      rw [h, mul_zero] at this
      exact this)
  have h5 := h3 1
  rw [show ((1 : ℝ) : S¹) = 0 from AddCircle.coe_period 1] at h5
  have h6 : Complex.exp (Complex.I * c * (1 : ℝ)) = 1 :=
    mul_right_cancel₀ h4 (by rw [one_mul]; exact h5.symm)
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h6
  refine hc n ?_
  have h7 := congrArg Complex.im hn
  simpa using h7

theorem one_ne_two_pi (n : ℤ) : (1 : ℝ) ≠ n * (2 * Real.pi) := fun h => by
  have h1 := Real.pi_gt_three
  rcases le_or_gt n 0 with h2 | h2
  · have : (n : ℝ) ≤ 0 := by exact_mod_cast h2
    nlinarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h2
    nlinarith

/-- For `S = 0` the kernel of `A` consists of the constant loops. -/
theorem mem_kerLoops_zero {k : C(S¹, ℂ)} : k ∈ kerLoops iStr (constS 0) ↔ ∃ z, ∀ x, k x = z := by
  rw [mem_kerLoops]
  constructor
  · intro h
    have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => k (t : S¹)) 0 t := fun t =>
      (h t).congr_deriv (by simp only [constS_apply, zero_smul, add_zero, map_zero])
    refine ⟨k 0, fun x => ?_⟩
    induction x using QuotientAddGroup.induction_on with
    | H t => exact is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv) t 0
  · rintro ⟨z, hz⟩ t
    simp only [hz, constS_apply, zero_smul, add_zero, map_zero]
    exact hasDerivAt_const t z

/-- `∂_s + i ∂_t + 1` is an isomorphism `H^{m+1}(ℝ × S¹, ℂ) → H^m(ℝ × S¹, ℂ)`. -/
theorem exists_dIso (m : ℕ) : Nonempty ((Fin 2 → H (m + 1) zle) ≃L[ℝ] (Fin 2 → H m zle)) :=
  ⟨dIso m Complex.orthonormalBasisOneI (isSymm_constS 1) (isLoopSmooth_constS 1)
    (zero_not_mem_specSet_constS one_ne_two_pi)⟩

/-- `∂_s + i ∂_t`, with antipodal asymptotic constants in `ℂ`, for some weight `δ > 0`. -/
theorem exists_dIsoA (m : ℕ) : ∃ (δ : ℝ) (hδ : 0 < δ),
    Nonempty (((Fin 2 → H (m + 1) hδ.le) × kerLoops iStr (constS 0)) ≃L[ℝ] (Fin 2 → H m hδ.le)) := by
  obtain ⟨δ, hδ, h0⟩ := exists_admissible iStr (isSymm_constS 0)
  exact ⟨δ, hδ, ⟨dIsoA Complex.orthonormalBasisOneI m hδ h0 (isSymm_constS 0) (isLoopSmooth_constS 0)
    isCutoff_stdCutoff⟩⟩

/-- The estimate with the weight `e^{-δ|s - c|}`, uniform in `c`, for `∂_s + i ∂_t`. -/
theorem exists_dNeg_uniform (k : ℕ) : ∃ (δ : ℝ) (hδ : 0 < δ) (C : ℝ), ∀ (c : ℝ) (f : Fin 2 → NegW k δ c),
    ∃ u, dNeg Complex.orthonormalBasisOneI iStr k δ (isLoopSmooth_constS 0) isCutoff_stdCutoff hδ.le c u = f ∧
      ‖u‖ ≤ C * ‖f‖ := by
  obtain ⟨δ, hδ, h0⟩ := exists_admissible iStr (isSymm_constS 0)
  obtain ⟨C, -, h⟩ := dNeg_uniform (k := k) (b := Complex.orthonormalBasisOneI) hδ h0 (isSymm_constS 0)
    (isLoopSmooth_constS 0) isCutoff_stdCutoff
  exact ⟨δ, hδ, C, fun c f => (h c).1 f⟩

end SFT.Fredholm
