import SFT.Index.ConleyZehnder

/-!
# The correction term of the Conley–Zehnder index near a degenerate end point

Let `M_ε ∈ Sp(n)`, `ε ∈ ℝ`, be differentiable at `0`, with `⟨J₀ M'_0 k, k⟩ < 0` for all `k ≠ 0` with `M_0 k = k`.  The correction term
`2 θ(S_ε)`, `J₀ S_ε = (M_ε + 1)(M_ε - 1)⁻¹`, of the index has one-sided limits at `ε = 0`, and
`lim_{ε ↓ 0} - lim_{ε ↑ 0} = - dim ker(M_0 - 1)`: the eigenvalues of `S_ε` which belong to the kernel pass from `+∞` to `-∞`.

* `theta_eq_sum`: `θ(S) = (1/2π) ∑ arctan λ_i`.
* `theta_moebius`: the change of `θ` under `S ↦ (S - a)(1 + a S)⁻¹`; it counts the eigenvalues below `-1/a`.
* `card_neg_eq`: the number of negative eigenvalues as the dimension of a negative subspace.
* `eventually_neg`: small perturbations of a semi-definite form.
* **`theta_jump`**: the statement above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Topology RealInnerProductSpace TensorProduct
open Set Function Filter Module unitInterval

noncomputable section

namespace SFT

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => UnitAddCircle

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {J : ComplexStr F}

/-! ### `θ` as a sum over the eigenvalues -/

theorem angle_one_add (x : ℝ) : 1 + (x : ℂ) * Complex.I ≠ 0 ∧ angle (1 + x * Complex.I) = ((Real.arctan x / (2 * Real.pi) : ℝ) : S¹) := by
  have hp := Real.pi_pos.ne'
  have e1 : 2 * Real.pi * (Real.arctan x / (2 * Real.pi)) = Real.arctan x := by field_simp
  have hs0 : (0 : ℝ) < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hs : Real.sqrt (1 + x ^ 2) ≠ 0 := hs0.ne'
  have h2 : (1 + x * Complex.I) = (Real.sqrt (1 + x ^ 2) : ℝ) *
      Complex.exp ((2 * Real.pi * (Real.arctan x / (2 * Real.pi)) : ℝ) * Complex.I) := by
    rw [e1]
    refine Complex.ext ?_ ?_
    · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_arctan]
      simp; field_simp
    · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_arctan]
      simp; field_simp
  have hne : ((Real.sqrt (1 + x ^ 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs
  rw [h2]
  exact ⟨mul_ne_zero hne (Complex.exp_ne_zero _), by
    rw [angle_mul hne (Complex.exp_ne_zero _), angle_ofReal hs0, zero_add, angle_exp]⟩

theorem angle_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ) (h : ∀ i, f i ≠ 0) : angle (∏ i ∈ s, f i) = ∑ i ∈ s, angle (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [angle_one]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, angle_mul (h i) (Finset.prod_ne_zero_iff.2 fun j _ => h j), ih]

variable {ι : Type*} [Fintype ι]

theorem symG_eq_prod (e : OrthonormalBasis ι ℝ F) {S : F →L[ℝ] F} {lam : ι → ℝ} (h : ∀ i, S (e i) = lam i • e i) :
    symG S = ∏ i, (1 + (lam i : ℂ) * Complex.I) := by
  classical
  set B := e.toBasis.baseChange ℂ
  have h1 : LinearMap.toMatrix B B (1 + Complex.I • bc S) = Matrix.diagonal fun i => 1 + (lam i : ℂ) * Complex.I := by
    ext i j
    have h2 : (1 + Complex.I • bc S) (B j) = (1 + (lam j : ℂ) * Complex.I) • B j := by
      have h3 : B j = 1 ⊗ₜ[ℝ] e j := by rw [Basis.baseChange_apply]; simp
      have h4 : bc S (B j) = (lam j : ℂ) • B j := by
        rw [h3]
        change (1 : ℂ) ⊗ₜ[ℝ] (S (e j)) = _
        rw [h, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Complex.real_smul, smul_eq_mul]
      change B j + Complex.I • bc S (B j) = _
      rw [h4, smul_smul, add_smul, one_smul, mul_comm]
    rw [LinearMap.toMatrix_apply, h2, map_smul, Finsupp.smul_apply, Basis.repr_self, Matrix.diagonal_apply, Finsupp.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg hij, if_neg (Ne.symm hij)]; simp
  rw [symG, ← LinearMap.det_toMatrix B, h1, Matrix.det_diagonal]

/-- **`θ(S) = (1/2π) ∑ arctan λ_i`**. -/
theorem theta_eq_sum (e : OrthonormalBasis ι ℝ F) {S : F →L[ℝ] F} {lam : ι → ℝ} (h : ∀ i, S (e i) = lam i • e i) :
    theta S = ∑ i, Real.arctan (lam i) / (2 * Real.pi) := by
  have h1 : (fun s : I => angle (symG ((s : ℝ) • S))) =
      fun s : I => ((∑ i, Real.arctan (s * lam i) / (2 * Real.pi) : ℝ) : S¹) := funext fun s => by
    have h2 : ∀ i, ((s : ℝ) • S) (e i) = ((s : ℝ) * lam i) • e i := fun i => by
      change (s : ℝ) • S (e i) = _
      rw [h, smul_smul]
    rw [symG_eq_prod e h2, angle_prod _ _ fun i => (angle_one_add _).1, Finset.sum_congr rfl fun i _ => (angle_one_add _).2]
    exact (map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) _ _).symm
  rw [theta, h1, circleVar_coe (continuous_finsetSum _ fun i _ => by fun_prop)]
  simp

/-! ### Fractional linear maps -/

theorem arctan_moebius {a x : ℝ} (ha : 0 < a) (h : 1 + a * x ≠ 0) : Real.arctan x =
    Real.arctan ((x - a) / (1 + a * x)) + Real.arctan a - if 1 + a * x < 0 then Real.pi else 0 := by
  have e : (x + -a) / (1 - x * -a) = (x - a) / (1 + a * x) := by (congr 1; all_goals ring)
  split_ifs with h1
  · have h2 := Real.arctan_add_eq_sub_pi (x := x) (y := -a) (by nlinarith) (by nlinarith)
    rw [Real.arctan_neg, e] at h2; linarith
  · have h3 : 0 < 1 + a * x := lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h)
    have h2 := Real.arctan_add (x := x) (y := -a) (by nlinarith)
    rw [Real.arctan_neg, e] at h2; linarith

/-- **`θ` under `S ↦ G = (S - a)(1 + a S)⁻¹`**, `a > 0`. -/
theorem theta_moebius (e : OrthonormalBasis ι ℝ F) {S G : F →L[ℝ] F} {lam : ι → ℝ} (h : ∀ i, S (e i) = lam i • e i) {a : ℝ}
    (ha : 0 < a) (h0 : ∀ w, w + a • S w = 0 → w = 0) (hG : ∀ w, G (w + a • S w) = S w - a • w) :
    2 * theta S = 2 * theta G + Fintype.card ι * Real.arctan a / Real.pi - (Finset.univ.filter fun i => 1 + a * lam i < 0).card := by
  have h1 : ∀ i, 1 + a * lam i ≠ 0 := fun i hi => by
    have h2 : e i + a • S (e i) = (1 + a * lam i) • e i := by rw [h, smul_smul, add_smul, one_smul]
    exact e.orthonormal.ne_zero i (h0 _ (by rw [h2, hi, zero_smul]))
  have h2 : ∀ i, G (e i) = ((lam i - a) / (1 + a * lam i)) • e i := fun i => by
    have h3 := hG (e i)
    have h4 : e i + a • S (e i) = (1 + a * lam i) • e i := by rw [h, smul_smul, add_smul, one_smul]
    rw [h4, map_smul, h, ← sub_smul] at h3
    have h5 := congrArg (fun v => (1 + a * lam i)⁻¹ • v) h3
    simp only [smul_smul] at h5
    rw [inv_mul_cancel₀ (h1 i), one_smul] at h5
    rw [h5, div_eq_inv_mul]
  have hp := Real.pi_pos.ne'
  rw [theta_eq_sum e h, theta_eq_sum e h2, Finset.sum_congr rfl fun i _ => by rw [arctan_moebius ha (h1 i)], ← Finset.sum_div, ← Finset.sum_div,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_filter, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
  generalize (∑ i, Real.arctan ((lam i - a) / (1 + a * lam i))) = q
  field_simp

/-! ### Counting negative eigenvalues -/

theorem inner_eigen (e : OrthonormalBasis ι ℝ F) {T : F →L[ℝ] F} {mu : ι → ℝ} (h : ∀ i, T (e i) = mu i • e i) (w : F) :
    ⟪T w, w⟫ = ∑ i, mu i * ⟪e i, w⟫ ^ 2 := by
  have h1 : T w = ∑ i, (⟪e i, w⟫ * mu i) • e i := by
    conv_lhs => rw [← e.sum_repr w]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, h, smul_smul, e.repr_apply_apply]
  rw [h1, sum_inner]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left]; ring

/-- The span of some vectors of an orthonormal basis. -/
theorem mem_span_iff_coord (e : OrthonormalBasis ι ℝ F) (p : ι → Prop) [DecidablePred p] :
    ∃ W : Submodule ℝ F, finrank ℝ W = (Finset.univ.filter p).card ∧ ∀ w ∈ W, ∀ i, ¬ p i → ⟪e i, w⟫ = 0 := by
  refine ⟨Submodule.span ℝ (range fun i : {i // p i} => e i), ?_, fun w hw i hi => ?_⟩
  · have h1 : LinearIndependent ℝ fun i : {i // p i} => e i := e.toBasis.linearIndependent.comp _ Subtype.val_injective |> fun h => by
      simpa [Function.comp_def] using h
    rw [finrank_span_eq_card h1, Fintype.card_subtype]
  · induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact e.orthonormal.2 fun h => hi (h ▸ j.2)
    | zero => exact inner_zero_right _
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [real_inner_smul_right, hx, mul_zero]

theorem disjoint_finrank_le {U W : Submodule ℝ F} (h : ∀ v ∈ U, v ∈ W → v = 0) : finrank ℝ U + finrank ℝ W ≤ finrank ℝ F := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq U W
  have h2 : U ⊓ W = ⊥ := (Submodule.eq_bot_iff _).2 fun v hv => h v hv.1 hv.2
  rw [h2, finrank_bot, add_zero] at h1
  rw [← h1]; exact Submodule.finrank_le _

/-- **The number of negative eigenvalues** is the dimension of a negative definite subspace with a positive definite complement. -/
theorem card_neg_eq (e : OrthonormalBasis ι ℝ F) {T : F →L[ℝ] F} {mu : ι → ℝ} (h : ∀ i, T (e i) = mu i • e i) {U U' : Submodule ℝ F}
    (hU : ∀ w ∈ U, w ≠ 0 → ⟪T w, w⟫ < 0) (hU' : ∀ w ∈ U', w ≠ 0 → 0 < ⟪T w, w⟫) (hd : finrank ℝ F ≤ finrank ℝ U + finrank ℝ U') :
    (Finset.univ.filter fun i => mu i < 0).card = finrank ℝ U := by
  obtain ⟨W, h1, h2⟩ := mem_span_iff_coord e fun i => mu i < 0
  obtain ⟨W', h1', h2'⟩ := mem_span_iff_coord e fun i => ¬ mu i < 0
  have hn : (Finset.univ.filter fun i => mu i < 0).card + (Finset.univ.filter fun i => ¬ mu i < 0).card = finrank ℝ F := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, finrank_eq_card_basis e.toBasis]
  have a1 := disjoint_finrank_le (U := U) (W := W') fun v hv hw => by
    by_contra hv0
    refine absurd (hU v hv hv0) (not_lt.2 ?_)
    rw [inner_eigen e h]
    refine Finset.sum_nonneg fun i _ => ?_
    by_cases hi : mu i < 0
    · rw [h2' v hw i (not_not.2 hi)]; simp
    · exact mul_nonneg (not_lt.1 hi) (sq_nonneg _)
  have a2 := disjoint_finrank_le (U := U') (W := W) fun v hv hw => by
    by_contra hv0
    refine absurd (hU' v hv hv0) (not_lt.2 ?_)
    rw [inner_eigen e h]
    refine Finset.sum_nonpos fun i _ => ?_
    by_cases hi : mu i < 0
    · exact mul_nonpos_of_nonpos_of_nonneg hi.le (sq_nonneg _)
    · rw [h2 v hw i hi]; simp
  omega

/-! ### Perturbation of semi-definite forms -/

/-- **A form which is `≤ 0` on `U`, with a derivative which is negative on its null vectors**, is negative definite on `U` for small
positive `ε`. -/
theorem eventually_neg {B : ℝ → F →L[ℝ] F} {B₁ : F →L[ℝ] F} (hB : HasDerivWithinAt B B₁ (Ioi 0) 0) (U : Submodule ℝ F)
    (h0 : ∀ v ∈ U, ⟪B 0 v, v⟫ ≤ 0) (h1 : ∀ v ∈ U, v ≠ 0 → ⟪B 0 v, v⟫ = 0 → ⟪B₁ v, v⟫ < 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ v ∈ U, v ≠ 0 → ⟪B ε v, v⟫ < 0 := by
  set K : Set F := (U : Set F) ∩ Metric.sphere 0 1
  have hK : IsCompact K := (isCompact_sphere 0 1).inter_left U.closed_of_finiteDimensional
  have hne : ∀ v ∈ K, v ≠ 0 := fun v hv h => by
    have := hv.2; rw [h, mem_sphere_zero_iff_norm, norm_zero] at this; exact zero_ne_one this
  have c0 : Continuous fun v => ⟪B 0 v, v⟫ := by fun_prop
  have c1 : Continuous fun v => ⟪B₁ v, v⟫ := by fun_prop
  -- a constant `λ` with `λ B₀ + B₁ < 0`
  obtain ⟨lam, hl, hlam⟩ : ∃ lam : ℝ, 0 < lam ∧ ∀ v ∈ K, lam * ⟪B 0 v, v⟫ + ⟪B₁ v, v⟫ < 0 := by
    set K' := K ∩ {v | 0 ≤ ⟪B₁ v, v⟫}
    have hK' : IsCompact K' := hK.inter_right (isClosed_le continuous_const c1)
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn c1.continuousOn
    rcases K'.eq_empty_or_nonempty with he | he
    · refine ⟨1, one_pos, fun v hv => ?_⟩
      have h2 : ⟪B₁ v, v⟫ < 0 := by
        by_contra h; have : v ∈ K' := ⟨hv, not_lt.1 h⟩
        rw [he] at this; exact this
      linarith [h0 v hv.1]
    · obtain ⟨x, hx, hx'⟩ := hK'.exists_isMaxOn he c0.continuousOn
      have h2 : ⟪B 0 x, x⟫ < 0 := lt_of_le_of_ne (h0 x hx.1.1) fun h => not_lt.2 hx.2 (h1 x hx.1.1 (hne x hx.1) h)
      set m := -⟪B 0 x, x⟫
      have hm : 0 < m := by simp only [m]; linarith
      refine ⟨(|C| + 1) / m, by positivity, fun v hv => ?_⟩
      by_cases h3 : v ∈ K'
      · have h4 : ⟪B 0 v, v⟫ ≤ -m := by simp only [m, neg_neg]; exact hx' h3
        have h5 := (le_abs_self _).trans ((hC v hv).trans (le_abs_self C))
        have h6 : (|C| + 1) / m * ⟪B 0 v, v⟫ ≤ (|C| + 1) / m * -m := mul_le_mul_of_nonneg_left h4 (by positivity)
        have h7 : (|C| + 1) / m * -m = -(|C| + 1) := by field_simp
        linarith
      · have h4 : ⟪B₁ v, v⟫ < 0 := by
          by_contra h; exact h3 ⟨hv, not_lt.1 h⟩
        have h5 : (|C| + 1) / m * ⟪B 0 v, v⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (h0 v hv.1)
        linarith
  rcases K.eq_empty_or_nonempty with he | he
  · refine Eventually.of_forall fun ε v hv hv0 => ?_
    have : ‖v‖⁻¹ • v ∈ K := ⟨U.smul_mem _ hv, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]⟩
    rw [he] at this; exact this.elim
  obtain ⟨x, hx, hx'⟩ := hK.exists_isMaxOn he ((c0.const_mul lam).add c1).continuousOn
  set η := -(lam * ⟪B 0 x, x⟫ + ⟪B₁ x, x⟫)
  have hη : 0 < η := by have := hlam x hx; simp only [η]; linarith
  have h3 : ∀ v ∈ K, lam * ⟪B 0 v, v⟫ + ⟪B₁ v, v⟫ ≤ -η := fun v hv => by simp only [η, neg_neg]; exact hx' hv
  have h4 := (hasDerivWithinAt_iff_isLittleO.1 hB).def (half_pos hη)
  have h5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 / lam := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
  filter_upwards [h4, h5, self_mem_nhdsWithin] with ε a1 a2 a3
  have a3 : 0 < ε := a3
  rw [sub_zero, Real.norm_of_nonneg a3.le] at a1
  have key : ∀ v ∈ K, ⟪B ε v, v⟫ < 0 := fun v hv => by
    have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 hv.2
    have b1 : ⟪(B ε - B 0 - ε • B₁) v, v⟫ ≤ η / 2 * ε := by
      refine (real_inner_le_norm _ _).trans ?_
      rw [hv1, mul_one]
      refine ((B ε - B 0 - ε • B₁).le_opNorm v).trans ?_
      rw [hv1, mul_one]; exact a1
    have b2 : ⟪(B ε - B 0 - ε • B₁) v, v⟫ = ⟪B ε v, v⟫ - ⟪B 0 v, v⟫ - ε * ⟪B₁ v, v⟫ := by
      change ⟪B ε v - B 0 v - ε • B₁ v, v⟫ = _
      rw [inner_sub_left, inner_sub_left, real_inner_smul_left]
    have b3 := mul_le_mul_of_nonneg_left (h3 v hv) a3.le
    have b4 : ε * lam ≤ 1 := by rw [lt_div_iff₀ hl] at a2; exact a2.le
    have b5 : ⟪B 0 v, v⟫ ≤ ε * lam * ⟪B 0 v, v⟫ := by nlinarith [h0 v hv.1]
    nlinarith
  intro v hv hv0
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have := key (‖v‖⁻¹ • v) ⟨U.smul_mem _ hv, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']⟩
  rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc] at this
  by_contra h
  exact absurd this (not_lt.2 (mul_nonneg (by positivity) (not_lt.1 h)))

/-! ### The jump of `θ` -/

theorem form_moebius {A : F →L[ℝ] F} (hA : A ∈ Sp J) (v w : F) :
    ⟪-J.J (A v + v), A w - w⟫ = ⟪J.J (A v), w⟫ + ⟪v, J.J (A w)⟫ := by
  have h1 := mem_Sp_iff.1 hA v w
  have h2 := J.skew v (A w)
  rw [map_add, neg_add, inner_add_left, inner_sub_right, inner_sub_right, inner_neg_left, inner_neg_left, inner_neg_left, inner_neg_left, h1, h2]
  ring

/-- For some `a > 0` the map `(A - 1) - a J₀ (A + 1)` is injective. -/
theorem exists_regular {A : F →L[ℝ] F} (hA : A ∈ Sp J) :
    ∃ a : ℝ, 0 < a ∧ ∀ v, (A v - v) + a • (-J.J (A v + v)) = 0 → v = 0 := by
  by_contra hcon
  push Not at hcon
  have hc : ∀ a : Ioi (0 : ℝ), ∃ v, (A v - v) + (a : ℝ) • (-J.J (A v + v)) = 0 ∧ v ≠ 0 := fun a => hcon a a.2
  choose v h1 h2 using hc
  have sy : ∀ u w, ⟪-J.J (A u + u), A w - w⟫ = ⟪A u - u, -J.J (A w + w)⟫ := fun u w => by
    rw [form_moebius hA, real_inner_comm _ (A u - u), form_moebius hA, real_inner_comm w, real_inner_comm _ u]; ring
  have h3 : ∀ a, A (v a) - v a = -((a : ℝ) • (-J.J (A (v a) + v a))) := fun a => eq_neg_of_add_eq_zero_left (h1 a)
  have h4 : ∀ a, -J.J (A (v a) + v a) ≠ 0 := fun a h => h2 a (by
    have e1 := h3 a
    rw [h, smul_zero, neg_zero, sub_eq_zero] at e1
    rw [e1, neg_eq_zero, map_add, ← two_smul ℝ] at h
    have e2 : J.J (v a) = 0 := (smul_eq_zero.1 h).resolve_left two_ne_zero
    have e3 := J.sq (v a)
    rw [e2, map_zero] at e3
    exact neg_eq_zero.1 e3.symm)
  have h5 : Pairwise fun a a' => ⟪-J.J (A (v a) + v a), -J.J (A (v a') + v a')⟫ = 0 := fun a a' haa => by
    have := sy (v a) (v a')
    rw [h3 a, h3 a', inner_neg_right, inner_neg_left _ (-J.J (A (v a') + v a')), real_inner_smul_left, real_inner_smul_right] at this
    have h6 : ((a : ℝ) - a') * ⟪-J.J (A (v a) + v a), -J.J (A (v a') + v a')⟫ = 0 := by linarith
    exact (mul_eq_zero.1 h6).resolve_left fun h => haa (Subtype.ext (sub_eq_zero.1 h))
  have h7 := linearIndependent_of_ne_zero_of_inner_eq_zero h4 h5
  have h8 : Finite (Ioi (0 : ℝ)) := h7.finite
  exact (Ioi_infinite (0 : ℝ)) h8

/-- The adjoint as a linear map. -/
def adjL : (F →L[ℝ] F) →L[ℝ] (F →L[ℝ] F) := LinearMap.toContinuousLinearMap
  { toFun := fun A => ContinuousLinearMap.adjoint A
    map_add' := fun A B => map_add _ A B
    map_smul' := fun c A => by
      refine ContinuousLinearMap.ext fun v => ext_inner_right ℝ fun w => ?_
      change ⟪ContinuousLinearMap.adjoint (c • A) v, w⟫ = ⟪c • ContinuousLinearMap.adjoint A v, w⟫
      rw [ContinuousLinearMap.adjoint_inner_left, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
      exact real_inner_smul_right _ _ _ }

theorem inner_adjL (A : F →L[ℝ] F) (v w : F) : ⟪adjL A v, w⟫ = ⟪v, A w⟫ := ContinuousLinearMap.adjoint_inner_left _ _ _

variable (J) in
/-- The symmetric map with the form `‖(A - 1) v‖² + 2 a ⟨J₀ A v, v⟩`. -/
def jumpForm (a : ℝ) (A : F →L[ℝ] F) : F →L[ℝ] F := adjL (A - 1) * (A - 1) + a • (J.J * A + adjL (J.J * A))

theorem inner_jumpForm (a : ℝ) {A : F →L[ℝ] F} (hA : A ∈ Sp J) (v w : F) :
    ⟪jumpForm J a A v, w⟫ = ⟪(A v - v) + a • (-J.J (A v + v)), A w - w⟫ := by
  change ⟪adjL (A - 1) ((A - 1) v) + a • (J.J (A v) + adjL (J.J * A) v), w⟫ = _
  rw [inner_add_left, inner_adjL, real_inner_smul_left, inner_add_left, inner_adjL, inner_add_left, real_inner_smul_left, form_moebius hA]
  rfl

theorem hasDerivAt_adjL {N : ℝ → F →L[ℝ] F} {N₁ : F →L[ℝ] F} {x : ℝ} (h : HasDerivAt N N₁ x) :
    HasDerivAt (fun ε => adjL (N ε)) (adjL N₁) x := by
  have h1 : HasFDerivAt (fun A : F →L[ℝ] F => adjL A) (adjL (F := F)) (N x) := (adjL (F := F)).hasFDerivAt
  exact h1.comp_hasDerivAt x h

theorem hasDerivAt_jumpForm (a : ℝ) {M : ℝ → F →L[ℝ] F} {M₁ : F →L[ℝ] F} {x : ℝ} (h : HasDerivAt M M₁ x) :
    HasDerivAt (fun ε => jumpForm J a (M ε)) (adjL M₁ * (M x - 1) + adjL (M x - 1) * M₁ + a • (J.J * M₁ + adjL (J.J * M₁))) x := by
  have h1 : HasDerivAt (fun ε => M ε - 1) M₁ x := h.sub_const 1
  have h2 := hasDerivAt_adjL h1
  have h3 : HasDerivAt (fun ε => J.J * M ε) (J.J * M₁) x := by
    have := (hasDerivAt_const x J.J).mul h
    rw [zero_mul, zero_add] at this
    exact this
  have h4 := hasDerivAt_adjL h3
  have h5 := h2.mul h1
  have h6 := (h3.add h4).const_smul a
  exact h5.add h6

theorem exists_eigenbasis {T : F →L[ℝ] F} (h : ∀ u v, ⟪T u, v⟫ = ⟪u, T v⟫) :
    ∃ (e : OrthonormalBasis (Fin (finrank ℝ F)) ℝ F) (mu : Fin (finrank ℝ F) → ℝ), ∀ i, T (e i) = mu i • e i := by
  have hs : T.toLinearMap.IsSymmetric := fun u v => h u v
  exact ⟨hs.eigenvectorBasis rfl, hs.eigenvalues rfl, fun i => hs.apply_eigenvectorBasis rfl i⟩

/-- The value of `2 θ` by means of a splitting `F = U ⊕ U'` which is negative and positive for `jumpForm`. -/
theorem theta_of_split {a : ℝ} (ha : 0 < a) {A G : F →L[ℝ] F} (hA : A ∈ Sp J) (hn : ∀ v, A v = v → v = 0)
    (hL : ∀ v, (A v - v) + a • (-J.J (A v + v)) = 0 → v = 0)
    (hG : ∀ v, G ((A v - v) + a • (-J.J (A v + v))) = -J.J (A v + v) - a • (A v - v)) {U U' : Submodule ℝ F}
    (hU : ∀ v ∈ U, v ≠ 0 → ⟪jumpForm J a A v, v⟫ < 0) (hU' : ∀ v ∈ U', v ≠ 0 → 0 < ⟪jumpForm J a A v, v⟫)
    (hd : finrank ℝ F ≤ finrank ℝ U + finrank ℝ U') :
    2 * theta (cayleyS J A) = 2 * theta G + finrank ℝ F * Real.arctan a / Real.pi - finrank ℝ U := by
  have hnd : Nondeg (⟨A, hA⟩ : Sp J) := hn
  have hu : IsUnit (A - 1) := hnd.isUnit
  have hX : Injective (A - 1).toLinearMap := (injective_iff_map_eq_zero _).2 fun v hv => hn v (sub_eq_zero.1 hv)
  have hsurj : ∀ w, ∃ v, w = A v - v := fun w => by
    obtain ⟨v, hv⟩ := LinearMap.injective_iff_surjective.1 hX w
    exact ⟨v, hv.symm⟩
  obtain ⟨e, lam, he⟩ := exists_eigenbasis (cayleyS_symm hnd)
  change ∀ i, cayleyS J A (e i) = _ at he
  have h1 := theta_moebius e he ha (G := G) (fun w hw => by
      obtain ⟨v, rfl⟩ := hsurj w
      rw [cayleyS_apply hu] at hw
      rw [hL v hw, map_zero, sub_zero]) fun w => by
      obtain ⟨v, rfl⟩ := hsurj w
      rw [cayleyS_apply hu]; exact hG v
  have h2 := card_neg_eq e (T := 1 + a • cayleyS J A) (mu := fun i => 1 + a * lam i) (fun i => by
      change e i + a • cayleyS J A (e i) = _
      rw [he, smul_smul, add_smul, one_smul]) (U := U.map (A - 1).toLinearMap) (U' := U'.map (A - 1).toLinearMap) (by
      rintro _ ⟨v, hv, rfl⟩ hv0
      have := hU v hv fun h => hv0 (by rw [h, map_zero])
      rw [inner_jumpForm a hA] at this
      change ⟪(A v - v) + a • cayleyS J A (A v - v), A v - v⟫ < 0
      rwa [cayleyS_apply hu]) (by
      rintro _ ⟨v, hv, rfl⟩ hv0
      have := hU' v hv fun h => hv0 (by rw [h, map_zero])
      rw [inner_jumpForm a hA] at this
      change 0 < ⟪(A v - v) + a • cayleyS J A (A v - v), A v - v⟫
      rwa [cayleyS_apply hu]) (by
      rwa [← (Submodule.equivMapOfInjective _ hX U).finrank_eq, ← (Submodule.equivMapOfInjective _ hX U').finrank_eq])
  rw [h1, h2, ← (Submodule.equivMapOfInjective _ hX U).finrank_eq, Fintype.card_fin]

/-- **The jump of `θ`.** -/
theorem theta_jump {M : ℝ → F →L[ℝ] F} (hM : ∀ ε, M ε ∈ Sp J) {M₁ : F →L[ℝ] F} (hd : HasDerivAt M M₁ 0)
    (hneg : ∀ k, M 0 k = k → k ≠ 0 → ⟪J.J (M₁ k), k⟫ < 0) : ∃ (g : ℝ → ℝ) (N : ℕ), ContinuousAt g 0 ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ v, M ε v = v → v = 0) →
        2 * theta (cayleyS J (M ε)) = g ε - (N + finrank ℝ (LinearMap.ker (M 0 - 1).toLinearMap))) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ v, M (-ε) v = v → v = 0) → 2 * theta (cayleyS J (M (-ε))) = g (-ε) - N := by
  classical
  obtain ⟨a, ha, hreg⟩ := exists_regular (hM 0)
  have hMc : ContinuousAt M 0 := hd.continuousAt
  -- the map `G`
  set X : ℝ → F →L[ℝ] F := fun ε => M ε - 1
  set Y : ℝ → F →L[ℝ] F := fun ε => -(J.J * (M ε + 1))
  have hXc : ContinuousAt X 0 := hMc.sub continuousAt_const
  have hYc : ContinuousAt Y 0 := (continuousAt_const.mul (hMc.add continuousAt_const)).neg
  set L : ℝ → F →L[ℝ] F := fun ε => X ε + a • Y ε
  have hLc : ContinuousAt L 0 := hXc.add (hYc.const_smul a)
  have hLv : ∀ ε v, L ε v = (M ε v - v) + a • (-J.J (M ε v + v)) := fun _ _ => rfl
  have hL0 : IsUnit (L 0) := clm_isUnit_of_ker fun v hv => hreg v hv
  have hLu : ∀ᶠ ε in 𝓝 (0 : ℝ), IsUnit (L ε) := hLc.eventually (Units.isOpen.mem_nhds hL0)
  set G : ℝ → F →L[ℝ] F := fun ε => (Y ε - a • X ε) * Ring.inverse (L ε)
  have hGc : ContinuousAt G 0 := by
    obtain ⟨u, hu⟩ := hL0
    have h1 := NormedRing.inverse_continuousAt u
    rw [hu] at h1
    exact (hYc.sub (hXc.const_smul a)).mul (ContinuousAt.comp (f := L) h1 hLc)
  have hGv : ∀ ε, IsUnit (L ε) → ∀ v, G ε (L ε v) = -J.J (M ε v + v) - a • (M ε v - v) := fun ε hu v => by
    have h1 := congrArg (fun B : F →L[ℝ] F => B v) (Ring.inverse_mul_cancel _ hu)
    change (Y ε - a • X ε) (Ring.inverse (L ε) (L ε v)) = _
    change Ring.inverse (L ε) (L ε v) = v at h1
    rw [h1]; rfl
  have hGs : ∀ ε, IsUnit (L ε) → ∀ u v, ⟪G ε u, v⟫ = ⟪u, G ε v⟫ := fun ε hu u v => by
    have hs : ∀ w, ∃ v, w = L ε v := fun w => ⟨Ring.inverse (L ε) w, by
      have h1 := congrArg (fun B : F →L[ℝ] F => B w) (Ring.mul_inverse_cancel _ hu)
      exact h1.symm⟩
    obtain ⟨u, rfl⟩ := hs u
    obtain ⟨v, rfl⟩ := hs v
    rw [hGv ε hu, hGv ε hu, hLv, hLv]
    have sy : ⟪-J.J (M ε u + u), M ε v - v⟫ = ⟪M ε u - u, -J.J (M ε v + v)⟫ := by
      rw [form_moebius (hM ε), real_inner_comm _ (M ε u - u), form_moebius (hM ε), real_inner_comm v, real_inner_comm _ u]; ring
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at sy ⊢
    linear_combination (1 + a ^ 2) * sy
  have hθ : ContinuousAt (fun ε => theta (G ε)) 0 := by
    set Q : Set (F →L[ℝ] F) := {S | ∀ u v, ⟪S u, v⟫ = ⟪u, S v⟫}
    have h1 : ContinuousOn (theta : (F →L[ℝ] F) → ℝ) Q :=
      continuousOn_iff_continuous_domRestrict.2 (continuous_theta (S := fun S : Q => (S : F →L[ℝ] F)) continuous_subtype_val fun S => S.2)
    have h2 : Tendsto G (𝓝 0) (𝓝[Q] (G 0)) := tendsto_nhdsWithin_iff.2 ⟨hGc, hLu.mono fun ε h => hGs ε h⟩
    exact (h1 (G 0) (hGs 0 hL0)).tendsto.comp h2
  -- the form at `0`
  obtain ⟨e, mu, he⟩ := exists_eigenbasis (T := jumpForm J a (M 0)) fun u v => by
    have h1 := form_moebius (hM 0) u v
    have h2 := form_moebius (hM 0) v u
    rw [real_inner_comm _ u, inner_jumpForm a (hM 0), inner_jumpForm a (hM 0), inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, h1, h2, real_inner_comm (M 0 u - u), real_inner_comm u, real_inner_comm _ v]
    ring
  have hker : ∀ w, jumpForm J a (M 0) w = 0 → M 0 w = w := fun w hw => by
    obtain ⟨v, hv⟩ : ∃ v, M 0 w - w = L 0 v := ⟨Ring.inverse (L 0) (M 0 w - w), by
      have h1 := congrArg (fun B : F →L[ℝ] F => B (M 0 w - w)) (Ring.mul_inverse_cancel _ hL0)
      exact h1.symm⟩
    have hs : ⟪jumpForm J a (M 0) v, w⟫ = ⟪v, jumpForm J a (M 0) w⟫ := by
      have h1 := form_moebius (hM 0) v w
      have h2 := form_moebius (hM 0) w v
      rw [real_inner_comm _ v, inner_jumpForm a (hM 0), inner_jumpForm a (hM 0), inner_add_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, h1, h2, real_inner_comm (M 0 v - v), real_inner_comm v, real_inner_comm _ w]
      ring
    rw [hw, inner_zero_right, inner_jumpForm a (hM 0), ← hLv, ← hv] at hs
    exact sub_eq_zero.1 (inner_self_eq_zero.1 hs)
  have hker' : ∀ w, M 0 w = w → jumpForm J a (M 0) w = 0 := fun w hw => ext_inner_right ℝ fun v => by
    have h1 := form_moebius (hM 0) w v
    have h2 := form_moebius (hM 0) v w
    rw [hw, sub_self, inner_zero_right] at h2
    rw [inner_jumpForm a (hM 0), inner_add_left, real_inner_smul_left, h1, hw, sub_self, inner_zero_left, inner_zero_left]
    rw [hw] at h1
    rw [real_inner_comm v, real_inner_comm _ w]
    linear_combination -a * h2
  have hzero : ∀ {v : F}, (∀ i, mu i * ⟪e i, v⟫ ^ 2 = 0) → jumpForm J a (M 0) v = 0 := fun {v} h => by
    conv_lhs => rw [← e.sum_repr v]
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, he, smul_smul, e.repr_apply_apply]
    rcases mul_eq_zero.1 (h i) with h1 | h1
    · rw [h1, mul_zero, zero_smul]
    · rw [pow_eq_zero_iff two_ne_zero] at h1; rw [h1, zero_mul, zero_smul]
  obtain ⟨Um, m1, m2⟩ := mem_span_iff_coord e fun i => mu i < 0
  obtain ⟨Up, p1, p2⟩ := mem_span_iff_coord e fun i => 0 < mu i
  obtain ⟨Um', m1', m2'⟩ := mem_span_iff_coord e fun i => ¬ 0 < mu i
  obtain ⟨Up', p1', p2'⟩ := mem_span_iff_coord e fun i => ¬ mu i < 0
  obtain ⟨U0, z1, z2⟩ := mem_span_iff_coord e fun i => mu i = 0
  obtain ⟨Un, n1, n2⟩ := mem_span_iff_coord e fun i => ¬ mu i = 0
  have card : ∀ p : Fin (finrank ℝ F) → Prop, (Finset.univ.filter p).card + (Finset.univ.filter fun i => ¬ p i).card = finrank ℝ F :=
    fun p => by rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have c1 := card fun i => mu i < 0
  have c2 := card fun i => 0 < mu i
  have c3 := card fun i => mu i = 0
  have c4 : (Finset.univ.filter fun i => ¬ 0 < mu i).card = (Finset.univ.filter fun i => mu i < 0).card +
      (Finset.univ.filter fun i => mu i = 0).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, not_lt]
      exact le_iff_lt_or_eq
    · exact Finset.disjoint_filter.2 fun i _ h h' => h.ne h'
  have hdim : finrank ℝ (LinearMap.ker (M 0 - 1).toLinearMap) = (Finset.univ.filter fun i => mu i = 0).card := by
    have a1 := disjoint_finrank_le (U := LinearMap.ker (M 0 - 1).toLinearMap) (W := Un) fun v hv hw => by
      have hv' : M 0 v = v := sub_eq_zero.1 hv
      have h1 := hker' v hv'
      refine e.toBasis.ext_elem fun i => ?_
      rw [map_zero, Finsupp.zero_apply, OrthonormalBasis.coe_toBasis_repr_apply, e.repr_apply_apply]
      by_cases hi : mu i = 0
      · exact n2 v hw i (not_not.2 hi)
      · have h2 : ⟪jumpForm J a (M 0) (e i), v⟫ = 0 := by
          have hs : ⟪jumpForm J a (M 0) (e i), v⟫ = ⟪jumpForm J a (M 0) v, e i⟫ := by
            have h1 := form_moebius (hM 0) (e i) v
            have h2 := form_moebius (hM 0) v (e i)
            rw [inner_jumpForm a (hM 0), inner_jumpForm a (hM 0), inner_add_left, inner_add_left, real_inner_smul_left,
              real_inner_smul_left, h1, h2, real_inner_comm (M 0 (e i) - e i), real_inner_comm (e i), real_inner_comm _ v]
            ring
          rw [hs, h1, inner_zero_left]
        rw [he, real_inner_smul_left] at h2
        exact (mul_eq_zero.1 h2).resolve_left hi
    have a2 : U0 ≤ LinearMap.ker (M 0 - 1).toLinearMap := fun v hv => by
      refine sub_eq_zero.2 (hker v (hzero fun i => ?_))
      by_cases hi : mu i = 0
      · rw [hi, zero_mul]
      · rw [z2 v hv i hi]; ring
    have a3 := Submodule.finrank_mono a2
    omega
  -- signs of the form at `0`
  have sg1 : ∀ v ∈ Um', ∀ i, mu i * ⟪e i, v⟫ ^ 2 ≤ 0 := fun v hv i => by
    by_cases hi : 0 < mu i
    · rw [m2' v hv i (not_not.2 hi)]; simp
    · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hi) (sq_nonneg _)
  have sg2 : ∀ v ∈ Up', ∀ i, 0 ≤ mu i * ⟪e i, v⟫ ^ 2 := fun v hv i => by
    by_cases hi : mu i < 0
    · rw [p2' v hv i (not_not.2 hi)]; simp
    · exact mul_nonneg (not_lt.1 hi) (sq_nonneg _)
  have nz1 : ∀ v ∈ Um, ⟪jumpForm J a (M 0) v, v⟫ ≤ 0 ∧ (⟪jumpForm J a (M 0) v, v⟫ = 0 → v = 0) := fun v hv => by
    have s1 : ∀ i, mu i * ⟪e i, v⟫ ^ 2 ≤ 0 := fun i => by
      by_cases hi : mu i < 0
      · exact mul_nonpos_of_nonpos_of_nonneg hi.le (sq_nonneg _)
      · rw [m2 v hv i hi]; simp
    rw [inner_eigen e he]
    refine ⟨Finset.sum_nonpos fun i _ => s1 i, fun h => e.toBasis.ext_elem fun i => ?_⟩
    rw [map_zero, Finsupp.zero_apply, OrthonormalBasis.coe_toBasis_repr_apply, e.repr_apply_apply]
    have h1 := (Finset.sum_eq_zero_iff_of_nonpos fun i _ => s1 i).1 h i (Finset.mem_univ i)
    by_cases hi : mu i < 0
    · exact (pow_eq_zero_iff two_ne_zero).1 ((mul_eq_zero.1 h1).resolve_left hi.ne)
    · exact m2 v hv i hi
  have nz2 : ∀ v ∈ Up, 0 ≤ ⟪jumpForm J a (M 0) v, v⟫ ∧ (⟪jumpForm J a (M 0) v, v⟫ = 0 → v = 0) := fun v hv => by
    have s1 : ∀ i, 0 ≤ mu i * ⟪e i, v⟫ ^ 2 := fun i => by
      by_cases hi : 0 < mu i
      · exact mul_nonneg hi.le (sq_nonneg _)
      · rw [p2 v hv i hi]; simp
    rw [inner_eigen e he]
    refine ⟨Finset.sum_nonneg fun i _ => s1 i, fun h => e.toBasis.ext_elem fun i => ?_⟩
    rw [map_zero, Finsupp.zero_apply, OrthonormalBasis.coe_toBasis_repr_apply, e.repr_apply_apply]
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => s1 i).1 h i (Finset.mem_univ i)
    by_cases hi : 0 < mu i
    · exact (pow_eq_zero_iff two_ne_zero).1 ((mul_eq_zero.1 h1).resolve_left hi.ne')
    · exact p2 v hv i hi
  -- the derivative of the form
  set B : ℝ → F →L[ℝ] F := fun ε => jumpForm J a (M ε)
  obtain ⟨B₁, hB, hB₁⟩ : ∃ B₁ : F →L[ℝ] F, HasDerivAt B B₁ 0 ∧ ∀ k, M 0 k = k → k ≠ 0 → ⟪B₁ k, k⟫ < 0 := by
    refine ⟨_, hasDerivAt_jumpForm a hd, fun k hk hk0 => ?_⟩
    change ⟪adjL M₁ (M 0 k - k) + adjL (M 0 - 1) (M₁ k) + a • (J.J (M₁ k) + adjL (J.J * M₁) k), k⟫ < 0
    rw [inner_add_left, inner_add_left, inner_adjL, inner_adjL, real_inner_smul_left, inner_add_left, inner_adjL]
    change ⟪M 0 k - k, M₁ k⟫ + ⟪M₁ k, M 0 k - k⟫ + a * (⟪J.J (M₁ k), k⟫ + ⟪k, J.J (M₁ k)⟫) < 0
    rw [hk, sub_self, inner_zero_left, inner_zero_right, real_inner_comm _ k]
    nlinarith [hneg k hk hk0]
  have hBn : HasDerivAt (fun ε => -B ε) (-B₁) 0 := hB.neg
  have hB' : HasDerivAt (fun ε => B (-ε)) (-B₁) 0 := by
    have h1 : HasDerivAt B B₁ (-0) := by rw [neg_zero]; exact hB
    have := h1.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    simpa [Function.comp_def] using this
  have hBn' : HasDerivAt (fun ε => -B (-ε)) (- -B₁) 0 := hB'.neg
  have nullm : ∀ v ∈ Um', ⟪B 0 v, v⟫ = 0 → M 0 v = v := fun v hv h => by
    rw [inner_eigen e he] at h
    exact hker v (hzero fun i => (Finset.sum_eq_zero_iff_of_nonpos fun i _ => sg1 v hv i).1 h i (Finset.mem_univ i))
  have nullp : ∀ v ∈ Up', ⟪B 0 v, v⟫ = 0 → M 0 v = v := fun v hv h => by
    rw [inner_eigen e he] at h
    exact hker v (hzero fun i => (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sg2 v hv i).1 h i (Finset.mem_univ i))
  have q1 := eventually_neg hB.hasDerivWithinAt Um' (fun v hv => by
      rw [inner_eigen e he]; exact Finset.sum_nonpos fun i _ => sg1 v hv i) fun v hv hv0 h => hB₁ v (nullm v hv h) hv0
  have q2 := eventually_neg hBn.hasDerivWithinAt Up (fun v hv => by
      change ⟪-(B 0 v), v⟫ ≤ 0
      rw [inner_neg_left]; linarith [(nz2 v hv).1]) fun v hv hv0 h => by
      change ⟪-(B 0 v), v⟫ = 0 at h
      rw [inner_neg_left, neg_eq_zero] at h
      exact absurd ((nz2 v hv).2 h) hv0
  have q3 := eventually_neg hB'.hasDerivWithinAt Um (fun v hv => by rw [neg_zero]; exact (nz1 v hv).1) fun v hv hv0 h => by
      rw [neg_zero] at h
      exact absurd ((nz1 v hv).2 h) hv0
  have q4 := eventually_neg hBn'.hasDerivWithinAt Up' (fun v hv => by
      change ⟪-(B (-0) v), v⟫ ≤ 0
      rw [neg_zero, inner_neg_left, inner_eigen e he]
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sg2 v hv i]) fun v hv hv0 h => by
      change ⟪-(B (-0) v), v⟫ = 0 at h
      rw [neg_zero, inner_neg_left, neg_eq_zero] at h
      rw [neg_neg]; exact hB₁ v (nullp v hv h) hv0
  have hLu1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsUnit (L ε) := hLu.filter_mono nhdsWithin_le_nhds
  have hLu2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsUnit (L (-ε)) := by
    have h1 : Tendsto (fun ε : ℝ => -ε) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg (G := ℝ)).tendsto 0
    exact (h1.eventually hLu).filter_mono nhdsWithin_le_nhds
  have hinj : ∀ ε, IsUnit (L ε) → ∀ v, (M ε v - v) + a • (-J.J (M ε v + v)) = 0 → v = 0 := fun ε hu v hv => by
    have h1 := congrArg (fun B : F →L[ℝ] F => B v) (Ring.inverse_mul_cancel _ hu)
    change Ring.inverse (L ε) (L ε v) = v at h1
    rw [← h1, hLv, hv, map_zero]
  refine ⟨fun ε => 2 * theta (G ε) + finrank ℝ F * Real.arctan a / Real.pi, (Finset.univ.filter fun i => mu i < 0).card,
    (hθ.const_mul 2).add continuousAt_const, ?_, ?_⟩
  · filter_upwards [q1, q2, hLu1] with ε r1 r2 r3 hn
    rw [theta_of_split ha (hM ε) hn (hinj ε r3) (hGv ε r3) (U := Um') (U' := Up) r1 (fun v hv hv0 => by
      have := r2 v hv hv0
      change ⟪-(B ε v), v⟫ < 0 at this
      rw [inner_neg_left] at this; linarith) (by omega), hdim, m1', c4]
    push_cast; ring
  · filter_upwards [q3, q4, hLu2] with ε r1 r2 r3 hn
    rw [theta_of_split ha (hM (-ε)) hn (hinj _ r3) (hGv _ r3) (U := Um) (U' := Up') r1 (fun v hv hv0 => by
      have := r2 v hv hv0
      change ⟪-(B (-ε) v), v⟫ < 0 at this
      rw [inner_neg_left] at this; linarith) (by omega), m1]

end SFT
