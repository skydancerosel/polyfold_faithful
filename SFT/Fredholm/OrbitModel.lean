import SFT.Fredholm.Examples

/-!
# The model of the asymptotic operator of the symplectization

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Lemma 18.14, Definition 18.15; the operator on `ℝ × TQ = (ℝ ∂_a ⊕ ℝ R) ⊕ ξ` along
a periodic orbit.

`F` is a finite-dimensional inner product space with the complex structure `J₀`, `S` a loop of symmetric maps of `F`.  On `V = ℂ ⊕ F` let
`sumCS J₀ = i ⊕ J₀` and `sumS S = 0 ⊕ S`.

* **`isEigenLoop_sum_iff`**: the eigenvalue equation splits.
* **`spec_sum`**: if `σ(-J₀ ∂_t - S)` does not meet `[-d, d]` and `d < 2π`, then `0` is the only point of the spectrum for `V` in `[-d, d]`.
* **`exists_kerBasis`**: if `0 ∉ σ(-J₀ ∂_t - S)`, the constants `(1, 0)`, `(τ i, 0)` are a basis of the kernel for `V`, for every `τ ≠ 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology RealInnerProductSpace
open Set Function Filter Module

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Fredholm

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

variable (F) in
/-- `ℂ ⊕ F` with the sum of the inner products. -/
abbrev SumV : Type := WithLp 2 (ℂ × F)

variable (F) in
/-- `ℂ ⊕ F` as a product. -/
def sumE : SumV F ≃L[ℝ] ℂ × F := WithLp.prodContinuousLinearEquiv 2 ℝ ℂ F

theorem inner_sumV (u v : SumV F) : ⟪u, v⟫ = ⟪(sumE F u).1, (sumE F v).1⟫ + ⟪(sumE F u).2, (sumE F v).2⟫ :=
  WithLp.prod_inner_apply u v

/-- The endomorphism `A ⊕ B` of `ℂ ⊕ F`. -/
def sumMap (A : ℂ →L[ℝ] ℂ) (B : F →L[ℝ] F) : SumV F →L[ℝ] SumV F :=
  ((sumE F).symm : ℂ × F →L[ℝ] SumV F).comp ((A.prodMap B).comp (sumE F : SumV F →L[ℝ] ℂ × F))

theorem sumE_sumMap (A : ℂ →L[ℝ] ℂ) (B : F →L[ℝ] F) (v : SumV F) :
    sumE F (sumMap A B v) = (A (sumE F v).1, B (sumE F v).2) := (sumE F).apply_symm_apply _

theorem sumV_ext {u v : SumV F} (h1 : (sumE F u).1 = (sumE F v).1) (h2 : (sumE F u).2 = (sumE F v).2) : u = v :=
  (sumE F).injective (Prod.ext h1 h2)

/-- `i ⊕ J₀`. -/
def sumCS (J₀ : ComplexStr F) : ComplexStr (SumV F) where
  J := sumMap iStr.J J₀.J
  sq v := by
    apply sumV_ext <;> simp only [sumE_sumMap, iStr.sq, J₀.sq, map_neg, Prod.fst_neg, Prod.snd_neg]
  skew u v := by
    simp only [inner_sumV, sumE_sumMap, iStr.skew, J₀.skew]; ring

/-- `0 ⊕ S`. -/
def sumS (S : C(S¹, F →L[ℝ] F)) : C(S¹, SumV F →L[ℝ] SumV F) :=
  ⟨fun x => sumMap 0 (S x), by
    have h : Continuous fun B : F →L[ℝ] F => sumMap 0 B :=
      continuous_const.clm_comp (((ContinuousLinearMap.prodMapL ℝ ℂ ℂ F F).continuous.comp (continuous_const.prodMk continuous_id)).clm_comp
        continuous_const)
    exact h.comp S.continuous⟩

variable {J₀ : ComplexStr F} {S : C(S¹, F →L[ℝ] F)}

theorem sumE_sumS (x : S¹) (v : SumV F) : sumE F (sumS S x v) = (0, S x (sumE F v).2) := sumE_sumMap _ _ v

theorem isSymm_sumS (hS : IsSymm S) : IsSymm (sumS S) := fun x u v => by
  simp only [inner_sumV, sumE_sumS, inner_zero_left, inner_zero_right, hS x]

theorem isLoopSmooth_sumS (hs : IsLoopSmooth S) : IsLoopSmooth (sumS S) := by
  have h : ContDiff ℝ ∞ fun B : F →L[ℝ] F => sumMap 0 B :=
    contDiff_const.clm_comp (((ContinuousLinearMap.prodMapL ℝ ℂ ℂ F F).contDiff.comp (contDiff_const.prodMk contDiff_id)).clm_comp
      contDiff_const)
  exact h.comp hs

/-! ## The eigenvalue equation -/

/-- The part of a loop in `ℂ`. -/
def loopC (u : C(S¹, SumV F)) : C(S¹, ℂ) := ⟨fun x => (sumE F (u x)).1, continuous_fst.comp ((sumE F).continuous.comp u.continuous)⟩

/-- The part of a loop in `F`. -/
def loopF (u : C(S¹, SumV F)) : C(S¹, F) := ⟨fun x => (sumE F (u x)).2, continuous_snd.comp ((sumE F).continuous.comp u.continuous)⟩

/-- **The equation splits.** -/
theorem isEigenLoop_sum_iff {μ : ℝ} {u : C(S¹, SumV F)} : IsEigenLoop (sumCS J₀) (sumS S) μ u ↔
    IsEigenLoop iStr (constS 0) μ (loopC u) ∧ IsEigenLoop J₀ S μ (loopF u) := by
  have key : ∀ t : ℝ, HasDerivAt (fun t : ℝ => u (t : S¹)) ((sumCS J₀).J (sumS S t (u (t : S¹)) + μ • u (t : S¹))) t ↔
      HasDerivAt (fun t : ℝ => loopC u (t : S¹)) (iStr.J (constS 0 t (loopC u (t : S¹)) + μ • loopC u (t : S¹))) t ∧
        HasDerivAt (fun t : ℝ => loopF u (t : S¹)) (J₀.J (S t (loopF u (t : S¹)) + μ • loopF u (t : S¹))) t := fun t => by
    have e : sumE F ((sumCS J₀).J (sumS S t (u (t : S¹)) + μ • u (t : S¹))) =
        (iStr.J (constS 0 t (loopC u (t : S¹)) + μ • loopC u (t : S¹)), J₀.J (S t (loopF u (t : S¹)) + μ • loopF u (t : S¹))) := by
      refine (sumE_sumMap _ _ _).trans ?_
      rw [map_add, map_smul, sumE_sumS, constS_apply, zero_smul]; rfl
    constructor
    · intro h
      have h1 := (sumE F : SumV F →L[ℝ] ℂ × F).hasFDerivAt.comp_hasDerivAt t h
      have h2 : HasDerivAt (fun t : ℝ => sumE F (u (t : S¹))) _ t := h1.congr_deriv e
      exact ⟨h2.fst, h2.snd⟩
    · rintro ⟨h1, h2⟩
      have h3 := ((sumE F).symm : ℂ × F →L[ℝ] SumV F).hasFDerivAt.comp_hasDerivAt t (h1.prodMk h2)
      rw [← e] at h3
      have h4 := h3.congr_deriv ((sumE F).symm_apply_apply _)
      exact h4.congr_of_eventuallyEq (Eventually.of_forall fun t => ((sumE F).symm_apply_apply _).symm)
  exact ⟨fun h => ⟨fun t => ((key t).1 (h t)).1, fun t => ((key t).1 (h t)).2⟩, fun h t => (key t).2 ⟨h.1 t, h.2 t⟩⟩

/-- The eigenvalues of `-i ∂_t` are in `2πℤ`. -/
theorem eigen_const {μ : ℝ} {u : C(S¹, ℂ)} (h : IsEigenLoop iStr (constS 0) μ u) (hu : u ≠ 0) : ∃ n : ℤ, μ = n * (2 * Real.pi) := by
  by_contra hn
  push Not at hn
  refine zero_not_mem_specSet_constS hn (mem_specSet_iff_loop.2 ⟨u, hu, fun t => (h t).congr_deriv ?_⟩)
  simp only [constS_apply, zero_smul, add_zero, zero_add]

/-- **The spectrum in `[-d, d]`.** -/
theorem spec_sum {d : ℝ} (hd : d < 2 * Real.pi) (h : ∀ μ ∈ specSet (asymOp J₀ S), d < |μ|) :
    ∀ μ ∈ specSet (asymOp (sumCS J₀) (sumS S)), |μ| ≤ d → μ = 0 := fun μ hμ hle => by
  obtain ⟨u, hu0, hu⟩ := mem_specSet_iff_loop.1 hμ
  obtain ⟨h1, h2⟩ := isEigenLoop_sum_iff.1 hu
  have h3 : loopF u = 0 := by
    by_contra hF
    exact absurd (h μ (mem_specSet_iff_loop.2 ⟨_, hF, h2⟩)) (not_lt.2 hle)
  have h4 : loopC u ≠ 0 := fun hC => hu0 (ContinuousMap.ext fun x => sumV_ext
    ((DFunLike.congr_fun hC x).trans (by simp)) ((DFunLike.congr_fun h3 x).trans (by simp)))
  obtain ⟨n, hn⟩ := eigen_const h1 h4
  have hpi := Real.pi_pos
  have h5 : |(n : ℝ)| < 1 := by
    rw [hn, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hle
    by_contra h6
    push Not at h6
    nlinarith
  have h6 : n = 0 := by
    have : |n| < 1 := by exact_mod_cast h5
    exact Int.abs_lt_one_iff.1 this
  rw [hn, h6, Int.cast_zero, zero_mul]

/-- The constant loop `(z, 0)`. -/
def cstLoop (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (z : ℂ) : C(S¹, SumV F) :=
  ContinuousMap.const _ ((sumE F).symm (z, 0))

theorem sumE_cstLoop (z : ℂ) (x : S¹) : sumE F (cstLoop F z x) = (z, 0) := (sumE F).apply_symm_apply _

theorem cstLoop_mem (z : ℂ) : cstLoop F z ∈ kerLoops (sumCS J₀) (sumS S) := by
  refine mem_kerLoops.2 fun t => ?_
  have e : (sumCS J₀).J (sumS S t (cstLoop F z t)) = 0 := by
    have e1 : sumS S t (cstLoop F z t) = 0 := by
      apply sumV_ext <;> simp [sumE_sumS, sumE_cstLoop]
    rw [e1, map_zero]
  have h : HasDerivAt (fun _ : ℝ => (sumE F).symm (z, (0 : F))) 0 t := hasDerivAt_const t _
  exact h.congr_deriv (by simpa using e.symm)

/-- **The kernel**: if `0 ∉ σ(-J₀ ∂_t - S)`, the kernel consists of the constants `(z, 0)`. -/
theorem eq_cstLoop (h0 : (0 : ℝ) ∉ specSet (asymOp J₀ S)) {u : C(S¹, SumV F)} (hu : u ∈ kerLoops (sumCS J₀) (sumS S)) :
    ∃ z, u = cstLoop F z := by
  have hu' : IsEigenLoop (sumCS J₀) (sumS S) 0 u := fun t => (mem_kerLoops.1 hu t).congr_deriv (by simp)
  obtain ⟨h1, h2⟩ := isEigenLoop_sum_iff.1 hu'
  have h3 : loopF u = 0 := by
    by_contra hF
    exact h0 (mem_specSet_iff_loop.2 ⟨_, hF, h2⟩)
  obtain ⟨z, hz⟩ := mem_kerLoops_zero.1 (mem_kerLoops.2 fun t => (h1 t).congr_deriv (by simp))
  refine ⟨z, ContinuousMap.ext fun x => sumV_ext ?_ ?_⟩
  · rw [sumE_cstLoop]; exact hz x
  · rw [sumE_cstLoop]; exact DFunLike.congr_fun h3 x

/-- **A basis of the kernel**: the constants `(1, 0)` and `(τ i, 0)`. -/
theorem exists_kerBasis (h0 : (0 : ℝ) ∉ specSet (asymOp J₀ S)) {τ : ℝ} (hτ : τ ≠ 0) :
    ∃ e : Basis (Fin 2) ℝ (kerLoops (sumCS J₀) (sumS S)),
      (e 0 : C(S¹, SumV F)) = cstLoop F 1 ∧ (e 1 : C(S¹, SumV F)) = cstLoop F (τ * Complex.I) := by
  let v : Fin 2 → kerLoops (sumCS J₀) (sumS S) := ![⟨cstLoop F 1, cstLoop_mem _⟩, ⟨cstLoop F (τ * Complex.I), cstLoop_mem _⟩]
  have hv : ∀ c : Fin 2 → ℝ, ((∑ j, c j • v j : kerLoops (sumCS J₀) (sumS S)) : C(S¹, SumV F)) = cstLoop F ⟨c 0, c 1 * τ⟩ := fun c => by
    refine ContinuousMap.ext fun x => (sumE F).injective ?_
    rw [Fin.sum_univ_two, sumE_cstLoop]
    change sumE F (c 0 • cstLoop F 1 x + c 1 • cstLoop F (τ * Complex.I) x) = _
    rw [map_add, map_smul, map_smul, sumE_cstLoop, sumE_cstLoop]
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp
  have h1 : LinearIndependent ℝ v := Fintype.linearIndependent_iff.2 fun c hc => by
    have h2 := hv c
    rw [hc] at h2
    have h3 := congrArg (fun u : C(S¹, SumV F) => sumE F (u 0)) h2
    simp only [sumE_cstLoop] at h3
    have h4 := (Prod.ext_iff.1 h3).1
    have h5 := Complex.ext_iff.1 h4
    simp only [ZeroMemClass.coe_zero, ContinuousMap.zero_apply, map_zero, Prod.fst_zero, Complex.zero_re, Complex.zero_im] at h5
    intro i
    fin_cases i
    · exact h5.1.symm
    · exact (mul_eq_zero.1 h5.2.symm).resolve_right hτ
  have h2 : ⊤ ≤ Submodule.span ℝ (range v) := fun u _ => by
    obtain ⟨z, hz⟩ := eq_cstLoop h0 u.2
    have h3 : u = ∑ j, (![z.re, z.im / τ] : Fin 2 → ℝ) j • v j := Subtype.ext (by
      rw [hv, hz]; congr 1
      refine Complex.ext ?_ ?_
      · simp
      · simp [div_mul_cancel₀ _ hτ])
    rw [h3]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self j))
  refine ⟨Basis.mk h1 h2, ?_, ?_⟩ <;> rw [Basis.mk_apply] <;> rfl

end SFT.Fredholm
