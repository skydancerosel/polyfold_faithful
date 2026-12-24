import SFT.Fredholm.OneSided
import GWMemoir.NeckModels

/-!
# Solutions of `∂_s z + J ∂_t z + S(t) z = 0` of small growth, and improvement of the weight

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §18.3.2; *Polyfold and SFT Notes II*, Theorem G.4.
`A = -J ∂_t - S(t)`.

* **`kerLoops J S`**: the kernel of `A` (loops with `J k' + S k = 0`); `finiteDimensional_kerLoops`.
* **`weak_modes`**: a weak solution of `D z = 0` on `ℝ × S¹` with `z / cosh(δ s) ∈ L²` is a kernel loop, constant in
  `s`, if `0` is the only possible point of `σ(A)` in `(-δ, δ)`.
* `weak_unique_exp`: uniqueness with a weight `e^{a s}`.
* **`weight_improvement`**: if `e^{a s} u ∈ L²` and `D u = f` is of class `H^{m,a'}`, `a ≤ a'`, and `σ(A)` does not meet
  `[-a', -a]`, then `u` is of class `H^{m+1,a'}`.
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

/-! ### The kernel of `A` -/

variable (J S) in
/-- **The kernel of `A`**: the loops with `J k' + S k = 0`. -/
def kerLoops : Submodule ℝ C(S¹, V) where
  carrier := {k | IsEigenLoop J S 0 k}
  add_mem' {k l} hk hl t := ((hk t).add (hl t)).congr_deriv (by
    simp only [zero_smul, add_zero, ContinuousMap.add_apply, map_add])
  zero_mem' t := (hasDerivAt_const t (0 : V)).congr_deriv (by simp)
  smul_mem' c k hk t := ((hk t).const_smul c).congr_deriv (by
    simp only [zero_smul, add_zero, ContinuousMap.smul_apply, map_smul])

theorem mem_kerLoops {k : C(S¹, V)} : k ∈ kerLoops J S ↔ IsEigenLoop J S 0 k := Iff.rfl

theorem kerLoops_eq_bot (h : (0 : ℝ) ∉ specSet (asymOp J S)) : kerLoops J S = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun k hk => by
    by_contra hne
    exact h (mem_specSet_iff_loop.2 ⟨k, hne, hk⟩)

namespace EigenBasis

variable (B : EigenBasis J S)

/-- The finite set of indices with `λ_i = 0`. -/
theorem finite_zero : {i | B.lam i = 0}.Finite := by
  have h := Filter.eventually_cofinite.1 (B.tendsto.eventually_ge_atTop (1 : ℝ))
  refine h.subset fun i hi => ?_
  change ¬ (1 : ℝ) ≤ |B.lam i|
  rw [show B.lam i = 0 from hi]; simp

/-- `ker A` is spanned by the `e_i` with `λ_i = 0`. -/
theorem kerLoops_le (hS : IsSymm S) : kerLoops J S ≤ Submodule.span ℝ (B.e '' {i | B.lam i = 0}) := by
  classical
  intro k hk
  have hd : IsDeriv k (toL2 V (mulC (jLoop J S) k)) := isDeriv_toL2_iff.2 fun t =>
    (hk t).congr_deriv (by rw [zero_smul, add_zero]; rfl)
  let h : (asymOp J S).domain := ⟨toL2 V k, hd.mem_H1⟩
  have h1 : asymOp J S h = (0 : ℝ) • (h : L2 V) := by
    refine sub_eq_zero.1 (loopOp_sub_eq_iff.2 ?_)
    rw [map_zero, add_zero, zero_smul, add_zero]
    exact (derivH1_eq hd (k := h) rfl).trans (mulOp_toL2 _ _).symm
  have h2 : ∀ i, B.lam i ≠ 0 → ⟪B.b i, toL2 V k⟫ = 0 := fun i hi => by
    have h3 := B.inner_asymOp hS i h
    rw [h1, zero_smul, inner_zero_right] at h3
    exact (mul_eq_zero.1 h3.symm).resolve_left hi
  have h3 := B.b.hasSum_repr (toL2 V k)
  simp only [HilbertBasis.repr_apply_apply] at h3
  have h4 := h3.unique (hasSum_sum_of_ne_finset_zero (s := B.finite_zero.toFinset) fun i hi => by
    rw [h2 i fun h0 => hi (B.finite_zero.mem_toFinset.2 h0), zero_smul])
  have h5 : k = ∑ i ∈ B.finite_zero.toFinset, ⟪B.b i, toL2 V k⟫ • B.e i := by
    refine toL2_injective ?_
    rw [map_sum]
    refine h4.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_smul, B.toL2_e]
  rw [h5]
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨i, B.finite_zero.mem_toFinset.1 hi, rfl⟩)

end EigenBasis

theorem finiteDimensional_kerLoops (hS : IsSymm S) : FiniteDimensional ℝ (kerLoops J S) := by
  obtain ⟨B⟩ := exists_eigenBasis J hS
  have : FiniteDimensional ℝ (Submodule.span ℝ (B.e '' {i | B.lam i = 0})) :=
    FiniteDimensional.span_of_finite ℝ (B.finite_zero.image _)
  exact Submodule.finiteDimensional_of_le (B.kerLoops_le hS)

/-! ### Solutions of `D z = 0` of small growth -/

theorem contDiff_cosh (δ : ℝ) : ContDiff ℝ ∞ fun s : ℝ => Real.cosh (δ * s) :=
  Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)

/-- `e^{λ s} / cosh(δ s)` is not in `L²(ℝ)` if `|λ| ≥ δ ≥ 0`. -/
theorem not_memLp_exp_div_cosh {δ lam c : ℝ} (hδ : 0 ≤ δ) (hl : δ ≤ |lam|)
    (h : MemLp (fun s => (Real.cosh (δ * s))⁻¹ * (c * Real.exp (lam * s))) 2 volume) : c = 0 := by
  by_contra hc0
  have h6 := h.integrable_sq.measure_ge_lt_top (ε := c ^ 2) (by positivity)
  have h7 : ∀ s, δ * |s| ≤ lam * s → c ^ 2 ≤ ((Real.cosh (δ * s))⁻¹ * (c * Real.exp (lam * s))) ^ 2 :=
    fun s hs => by
      have h1 : Real.cosh (δ * s) ≤ Real.exp (lam * s) := by
        have h3 : Real.exp (δ * |s|) ≤ Real.exp (lam * s) := Real.exp_le_exp.2 hs
        have h4 : Real.exp (-(δ * |s|)) ≤ Real.exp (δ * |s|) :=
          Real.exp_le_exp.2 (by linarith [mul_nonneg hδ (abs_nonneg s)])
        rw [← Real.cosh_abs, abs_mul, abs_of_nonneg hδ, Real.cosh_eq]
        linarith
      have h2 : 1 ≤ (Real.cosh (δ * s))⁻¹ * Real.exp (lam * s) := by
        rw [inv_mul_eq_div, one_le_div (Real.cosh_pos _)]; exact h1
      rw [mul_left_comm, mul_pow]
      exact le_mul_of_one_le_right (sq_nonneg c) (one_le_pow₀ h2)
  rcases le_total 0 lam with hμ | hμ
  · rw [abs_of_nonneg hμ] at hl
    have h8 : Ici (0 : ℝ) ⊆ {s | c ^ 2 ≤ ((Real.cosh (δ * s))⁻¹ * (c * Real.exp (lam * s))) ^ 2} :=
      fun s hs => h7 s (by rw [abs_of_nonneg hs]; exact mul_le_mul_of_nonneg_right hl hs)
    have := (measure_mono h8).trans_lt h6
    simp at this
  · rw [abs_of_nonpos hμ] at hl
    have h8 : Iic (0 : ℝ) ⊆ {s | c ^ 2 ≤ ((Real.cosh (δ * s))⁻¹ * (c * Real.exp (lam * s))) ^ 2} :=
      fun s hs => h7 s (by
        rw [abs_of_nonpos hs]; nlinarith [mul_le_mul_of_nonneg_right hl (neg_nonneg.2 (mem_Iic.1 hs))])
    have := (measure_mono h8).trans_lt h6
    simp at this

/-- **Solutions of `∂_s z + J ∂_t z + S z = 0` with `z / cosh(δ s) ∈ L²`** do not depend on `s` and lie in `ker A`, if `0`
is the only possible point of `σ(A)` in `(-δ, δ)`. -/
theorem weak_modes (hS : IsSymm S) (hs : IsLoopSmooth S) {δ : ℝ} (hδ : 0 ≤ δ)
    (h0 : ∀ μ ∈ specSet (asymOp J S), |μ| < δ → μ = 0) {z : Fin n → ℝ × ℝ → ℝ}
    (hz : ∀ k, MemLp (fun x => (Real.cosh (δ * x.1))⁻¹ * z k x) 2 cyl)
    (h : IsWeakSol (matJ b J) (matS b S) z fun _ _ => 0) :
    ∃ k ∈ kerLoops J S, ∀ j, z j =ᵐ[cyl] fun x => ⟪b j, k (x.2 : S¹)⟫ := by
  classical
  obtain ⟨B⟩ := exists_eigenBasis J hS
  have := B.countable
  let w : Fin n → Lp ℝ 2 cyl := fun k => (hz k).toLp
  let γ : ℝ → ℝ := fun s => Real.cosh (δ * s)
  have hγ : ContDiff ℝ ∞ γ := contDiff_cosh δ
  have hγ0 : ∀ s, γ s ≠ 0 := fun s => (Real.cosh_pos _).ne'
  have hw : ∀ k, (fun x => γ x.1 * w k x) =ᵐ[cyl] z k := fun k => by
    filter_upwards [(hz k).coeFn_toLp] with x hx
    change γ x.1 * (hz k).toLp _ x = _
    rw [hx]; exact mul_inv_cancel_left₀ (hγ0 _) _
  have h1 : ∀ r : Fin n → ℝ × ℝ → ℝ, (∀ k, IsTest (r k)) → ∑ k, ∫ x, w k x *
      (γ x.1 * ((-1) * Ds (r k) x + tFun (matJ b J) (matS b S) r k x)) ∂cyl = 0 := fun r hr => by
    have h2 := h r hr
    simp only [zero_mul, integral_zero, Finset.sum_const_zero] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun k _ => integral_congr_ae ?_
    filter_upwards [hw k] with x hx
    rw [← hx]; ring
  -- the coefficients
  let W : B.ι → ℝ → ℝ := fun i s => ∑ k, coefS (w k) (B.comp b i k) s
  have hWL : ∀ i, MemLp (W i) 2 volume := fun i =>
    memLp_finsetSum _ fun k _ => memLp_coefS (w k) (B.contDiff_comp hs i k).continuous
      (B.bdd_comp hs i k).choose_spec
  have hW : ∀ i, ∃ c, ∀ᵐ s, γ s * W i s = c * Real.exp (B.lam i * s) := fun i => by
    have hl : LocallyIntegrable fun s => γ s * W i s := by
      have h2 := (hWL i).locallyIntegrable (by norm_num)
      rw [← locallyIntegrableOn_univ] at h2 ⊢
      exact h2.continuousOn_mul hγ.continuous.continuousOn isOpen_univ.isLocallyClosed
    obtain ⟨c, hc⟩ := ode_const (μ := -B.lam i) hl fun f hf hfc => by
      have h2 := B.coef_ode (b := b) hs (-1) w hγ h1 i hf hfc
      have e : ∀ s, γ s * W i s * (deriv f s - -B.lam i * f s) =
          -(γ s * W i s * (-1 * deriv f s - B.lam i * f s)) := fun s => by ring
      simp only [e, integral_neg]
      exact neg_eq_zero.2 h2
    exact ⟨c, hc.mono fun s hs => by rw [hs]; congr 2; ring⟩
  choose c hc using hW
  have hc0 : ∀ i, B.lam i ≠ 0 → c i = 0 := fun i hi => by
    refine not_memLp_exp_div_cosh (δ := δ) (lam := B.lam i) hδ ?_ ((hWL i).ae_eq ?_)
    · by_contra hlt
      exact hi (h0 _ ((B.mem_specSet_iff hS).2 ⟨i, rfl⟩) (not_le.1 hlt))
    · filter_upwards [hc i] with s hs
      rw [← hs]; exact (inv_mul_cancel_left₀ (hγ0 s) _).symm
  let F := B.finite_zero.toFinset
  let k : C(S¹, V) := ∑ i ∈ F, c i • B.e i
  have hk : k ∈ kerLoops J S := Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (by
    have h2 := B.eigen i
    rw [show B.lam i = 0 from B.finite_zero.mem_toFinset.1 hi] at h2
    exact h2)
  have hkc : ∀ i, ⟪toL2 V k, B.b i⟫ = c i := fun i => by
    rw [map_sum, sum_inner]
    have h2 : ∀ l ∈ F, ⟪toL2 V (c l • B.e l), B.b i⟫ = if l = i then c l else 0 := fun l _ => by
      rw [map_smul, B.toL2_e, real_inner_smul_left, orthonormal_iff_ite.1 B.b.orthonormal]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq']
    split_ifs with hi
    · rfl
    · exact (hc0 i fun h0 => hi (B.finite_zero.mem_toFinset.2 h0)).symm
  have hkcont : Continuous fun t : ℝ => k (t : S¹) := k.continuous.comp (AddCircle.continuous_mk' 1)
  have hkL : ∀ j, MemLp (fun t : ℝ => ⟪b j, k (t : S¹)⟫) 2 (volume.restrict (Ioc (0 : ℝ) 1)) := fun j => by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (continuous_const.inner hkcont : Continuous fun t : ℝ => ⟪b j, k (t : S¹)⟫).continuousOn
    refine MemLp.of_bound (continuous_const.inner hkcont).aestronglyMeasurable C ?_
    exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht => hC t ⟨ht.1.le, ht.2⟩
  -- the slices
  have h3 : ∀ᵐ s : ℝ, ∀ j, ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)),
      γ s * w j (s, t) - ⟪b j, k (t : S¹)⟫ = 0 := by
    filter_upwards [ae_all_iff.2 hc, ae_all_iff.2 fun k => ae_slice_memLp (w k)] with s h1 h2
    refine B.slice_zero (b := b) hs (q := fun j t => γ s * w j (s, t) - ⟪b j, k (t : S¹)⟫)
      (fun j => ((h2 j).const_mul (γ s)).sub (hkL j)) fun i => ?_
    have i1 : ∀ j, Integrable (fun t => w j (s, t) * B.comp b i j t) (volume.restrict (Ioc (0 : ℝ) 1)) :=
      fun j => (memLp_mul_bdd (h2 j) (B.contDiff_comp hs i j).continuous
        (B.bdd_comp hs i j).choose_spec).integrable (by norm_num)
    have i2 : ∀ j, Integrable (fun t : ℝ => ⟪b j, k (t : S¹)⟫ * B.comp b i j t)
        (volume.restrict (Ioc (0 : ℝ) 1)) :=
      fun j => (memLp_mul_bdd (hkL j) (B.contDiff_comp hs i j).continuous
        (B.bdd_comp hs i j).choose_spec).integrable (by norm_num)
    have e1 : ∀ j, ∫ t in Ioc (0 : ℝ) 1, (γ s * w j (s, t) - ⟪b j, k (t : S¹)⟫) * B.comp b i j t =
        γ s * coefS (w j) (B.comp b i j) s - ∫ t in Ioc (0 : ℝ) 1, ⟪b j, k (t : S¹)⟫ * B.comp b i j t :=
      fun j => by
        rw [coefS, ← integral_const_mul, ← integral_sub ((i1 j).const_mul _) (i2 j)]
        exact integral_congr_ae (ae_of_all _ fun t => by ring)
    simp only [e1, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, h1 i, ← integral_finsetSum _ fun j _ => i2 j]
    have e2 : ∫ t in Ioc (0 : ℝ) 1, ∑ j, ⟪b j, k (t : S¹)⟫ * B.comp b i j t = c i := by
      rw [← hkc i, ← B.toL2_e, inner_toL2, intervalIntegral.integral_of_le zero_le_one]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp only
      rw [← b.sum_inner_mul_inner]
      exact Finset.sum_congr rfl fun j _ => by rw [real_inner_comm]; rfl
    rw [e2]
    by_cases hi : B.lam i = 0
    · rw [hi]; simp
    · rw [hc0 i hi]; simp
  refine ⟨k, hk, fun j => (hw j).symm.trans ?_⟩
  have hm : MeasurableSet {x : ℝ × ℝ | γ x.1 * w j x - ⟪b j, k (x.2 : S¹)⟫ = 0} := by
    refine measurableSet_eq_fun ?_ measurable_const
    exact ((hγ.continuous.comp continuous_fst).measurable.mul (Lp.stronglyMeasurable (w j)).measurable).sub
      (continuous_const.inner (hkcont.comp continuous_snd)).measurable
  have h4 := (Measure.ae_prod_mem_iff_ae_ae_mem hm).2 (h3.mono fun s hs => hs j)
  exact h4.mono fun x hx => sub_eq_zero.1 hx

theorem IsWeakSol.sub {J' : Fin n → Fin n → ℝ} {Z : Fin n → Fin n → ℝ × ℝ → ℝ} (hZ : IsCoefMat Z)
    {u f u' f' : Fin n → ℝ × ℝ → ℝ} (h : IsWeakSol J' Z u f) (h' : IsWeakSol J' Z u' f')
    (hu : ∀ k, LocL (u k)) (hu' : ∀ k, LocL (u' k)) (hf : ∀ k, LocL (f k)) (hf' : ∀ k, LocL (f' k)) :
    IsWeakSol J' Z (fun k x => u k x - u' k x) fun k x => f k x - f' k x := fun r hr => by
  have ht : ∀ k, IsTest fun x => (-1) * Ds (r k) x + tFun J' Z r k x := fun k =>
    ((hr k).ds.const_mul (-1)).add (isTest_tFun hZ hr k)
  simp only [sub_mul]
  simp only [fun k => integral_sub (hu k _ (ht k)) (hu' k _ (ht k)),
    fun k => integral_sub (hf k _ (hr k)) (hf' k _ (hr k)), Finset.sum_sub_distrib]
  rw [h r hr, h' r hr]

/-- **Uniqueness with a weight `e^{a s}`**, for every `a`. -/
theorem weak_unique_exp (hS : IsSymm S) (hs : IsLoopSmooth S) (a : ℝ) {z : Fin n → ℝ × ℝ → ℝ}
    (hz : ∀ k, MemLp (fun x => Real.exp (a * x.1) * z k x) 2 cyl)
    (h : IsWeakSol (matJ b J) (matS b S) z fun _ _ => 0) (k : Fin n) : z k =ᵐ[cyl] 0 := by
  have h1 := weak_unique' (b := b) (J := J) (hS.shift a) (hs.shift a) (fun k => (hz k).toLp) (fun r hr => by
    have h2 := h.exp' (a := a) r hr
    simp only [mul_zero, zero_mul, integral_zero, Finset.sum_const_zero] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun k _ => integral_congr_ae ?_
    filter_upwards [(hz k).coeFn_toLp] with x hx
    rw [hx]) k
  have h2 := (hz k).coeFn_toLp
  rw [h1] at h2
  filter_upwards [h2, Lp.coeFn_zero ℝ 2 cyl] with x h3 h4
  rw [h4] at h3
  exact (mul_eq_zero.1 h3.symm).resolve_left (Real.exp_pos _).ne'

theorem MemLp.of_bdd_cont {g : ℝ × ℝ → ℝ} (hg : MemLp g 2 cyl) {q : ℝ → ℝ} (hq : Continuous q) {C : ℝ}
    (hC : ∀ s, |q s| ≤ C) : MemLp (fun x => q x.1 * g x) 2 cyl :=
  memLp_mul (hq.comp continuous_fst).aestronglyMeasurable (fun x => hC x.1) hg

theorem abs_exp_div_cosh_le {δ c : ℝ} (hc : |c| ≤ δ) (s : ℝ) :
    |(Real.cosh (δ * s))⁻¹ * Real.exp (c * s)| ≤ 2 := by
  rw [abs_of_pos (mul_pos (inv_pos.2 (Real.cosh_pos _)) (Real.exp_pos _)), inv_mul_eq_div,
    div_le_iff₀ (Real.cosh_pos _), Real.cosh_eq]
  have h1 : Real.exp (c * s) ≤ Real.exp |δ * s| := Real.exp_le_exp.2 ((le_abs_self _).trans (by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (hc.trans (le_abs_self _)) (abs_nonneg _)))
  have h2 : Real.exp |δ * s| ≤ Real.exp (δ * s) + Real.exp (-(δ * s)) := by
    rcases abs_cases (δ * s) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · linarith [Real.exp_pos (-(δ * s))]
    · linarith [Real.exp_pos (δ * s)]
  linarith

theorem continuous_exp_div_cosh (δ c : ℝ) :
    Continuous fun s : ℝ => (Real.cosh (δ * s))⁻¹ * Real.exp (c * s) :=
  ((contDiff_cosh δ).continuous.inv₀ fun _ => (Real.cosh_pos _).ne').mul (contDiff_exp_mul c).continuous

/-- The difference of a map with weight `e^{δ s}` and one with weight `e^{-δ s}`. -/
theorem memLp_sub_cosh {δ : ℝ} (hδ : 0 ≤ δ) {u u' : ℝ × ℝ → ℝ}
    (hu : MemLp (fun x => Real.exp (δ * x.1) * u x) 2 cyl)
    (hu' : MemLp (fun x => Real.exp (-δ * x.1) * u' x) 2 cyl) :
    MemLp (fun x => (Real.cosh (δ * x.1))⁻¹ * (u x - u' x)) 2 cyl := by
  have h1 := MemLp.of_bdd_cont hu (continuous_exp_div_cosh δ (-δ))
    (abs_exp_div_cosh_le (by rw [abs_neg, abs_of_nonneg hδ]))
  have h2 := MemLp.of_bdd_cont hu' (continuous_exp_div_cosh δ δ)
    (abs_exp_div_cosh_le (by rw [abs_of_nonneg hδ]))
  refine (h1.sub h2).ae_eq (ae_of_all _ fun x => ?_)
  have e : Real.exp (-δ * x.1) * Real.exp (δ * x.1) = 1 := by rw [← Real.exp_add]; simp
  simp only [Pi.sub_apply]
  linear_combination ((Real.cosh (δ * x.1))⁻¹ * u x - (Real.cosh (δ * x.1))⁻¹ * u' x) * e

/-- **Improvement of the weight**: let `e^{a s} u ∈ L²(ℝ × S¹)` and `∂_s u + J ∂_t u + S u = f` with `f` of class `H^{m,a'}`,
`a ≤ a'`.  If `σ(A)` does not meet `[-a', -a]`, then `u` is of class `H^{m+1,a'}`. -/
theorem weight_improvement (hS : IsSymm S) (hs : IsLoopSmooth S) {m : ℕ} {a a' : ℝ} (haa : a ≤ a')
    (hgap : ∀ μ ∈ specSet (asymOp J S), μ ∉ Icc (-a') (-a)) {u f : Fin n → ℝ × ℝ → ℝ}
    (hu : ∀ k, MemLp (fun x => Real.exp (a * x.1) * u k x) 2 cyl) (hf : ∀ k, MemW m a' (f k))
    (h : IsWeakSol (matJ b J) (matS b S) u f) :
    ∃ v : Fin n → ℝ × ℝ → ℝ, (∀ k, MemW (m + 1) a' (v k)) ∧ ∀ k, u k =ᵐ[cyl] v k := by
  obtain ⟨v, hv, hv', -⟩ := exists_unique_weakSol (b := b) (J := J) (m := m) (a := a') hS hs
    (fun hh => hgap _ hh ⟨le_rfl, neg_le_neg haa⟩) hf
  refine ⟨v, hv, ?_⟩
  -- shift to the middle of the interval
  set c := (a + a') / 2 with hcdef
  set δ := (a' - a) / 2 with hδdef
  have hδ : 0 ≤ δ := by rw [hδdef]; linarith
  have hloc : ∀ {a : ℝ} {g : ℝ × ℝ → ℝ}, MemLp (fun x => Real.exp (a * x.1) * g x) 2 cyl → LocL g :=
    fun h => locL_of_exp h
  have h1 := (hv'.sub (isCoef_matS hs) h (fun k => hloc (hv k).1) (fun k => hloc (hu k))
    (fun k => hloc (hf k).1) fun k => hloc (hf k).1).exp' (a := c)
  simp only [sub_self, mul_zero] at h1
  have h2 : ∀ k, MemLp (fun x => (Real.cosh (δ * x.1))⁻¹ *
      (Real.exp (c * x.1) * (v k x - u k x))) 2 cyl := fun k => by
    have e1 : ∀ s : ℝ, Real.exp (δ * s) * Real.exp (c * s) = Real.exp (a' * s) := fun s => by
      rw [← Real.exp_add]; congr 1; rw [hδdef, hcdef]; ring
    have e2 : ∀ s : ℝ, Real.exp (-δ * s) * Real.exp (c * s) = Real.exp (a * s) := fun s => by
      rw [← Real.exp_add]; congr 1; rw [hδdef, hcdef]; ring
    have h3 := memLp_sub_cosh hδ (u := fun x => Real.exp (c * x.1) * v k x)
      (u' := fun x => Real.exp (c * x.1) * u k x)
      ((hv k).1.ae_eq (ae_of_all _ fun x => by simp only; rw [← mul_assoc, e1]))
      ((hu k).ae_eq (ae_of_all _ fun x => by simp only; rw [← mul_assoc, e2]))
    exact h3.ae_eq (ae_of_all _ fun x => by simp only; ring)
  have hsp : ∀ μ ∈ specSet (asymOp J (shiftS S c)), δ < |μ| := fun μ hμ => by
    rw [mem_specSet_shiftS] at hμ
    by_contra hlt
    have h3 := abs_le.1 (not_lt.1 hlt)
    refine hgap _ hμ ⟨?_, ?_⟩ <;> rw [hcdef] <;> rw [hδdef] at h3 <;> linarith [h3.1, h3.2]
  obtain ⟨k, hk, hk'⟩ := weak_modes (b := b) (J := J) (hS.shift c) (hs.shift c) hδ
    (fun μ hμ hlt => absurd (hsp μ hμ) (not_lt.2 hlt.le)) h2 h1
  rw [kerLoops_eq_bot (fun h0 => absurd (hsp 0 h0) (by simpa using hδ)), Submodule.mem_bot] at hk
  intro j
  filter_upwards [hk' j] with x hx
  rw [hk, ContinuousMap.zero_apply, inner_zero_right] at hx
  exact (sub_eq_zero.1 ((mul_eq_zero.1 hx).resolve_left (Real.exp_pos _).ne')).symm

end SFT.Fredholm
