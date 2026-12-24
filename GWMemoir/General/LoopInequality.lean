import GWMemoir.General.ClosedForms

/-!
# The isoperimetric inequality for short loops

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179: the exponential decay of `J`-holomorphic maps towards the nodal points, with the weights
of `(0, 2π)`, rests on this inequality with its optimal constant `1/(4π)` for loops
`ℝ/ℤ → Q`.

* **`wirtinger_inequality`**: `∫₀¹ f² ≤ (4π²)⁻¹ ∫₀¹ f'²` for `f(0) = f(1)`, `∫₀¹ f = 0`.
* `wirtinger_bilinear`: the same for a positive symmetric bilinear form.
* `abs_integral_form_le`: `|∫₀¹ ω(γ, γ')| ≤ (2π)⁻¹ ∫₀¹ ω(γ', Jγ')` for loops in a vector space.
* **`AreaPrim.green`**: Stokes' theorem on a rectangle for `F^*ω`, `ω = dλ`.
* **`AreaPrim.exists_isoperimetric`**: `|∫ γ^*λ| ≤ κ ∫₀¹ |γ'|²` for short loops, for every
  `κ > 1/(4π)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology ContDiff
open Set Filter MeasureTheory Metric intervalIntegral

noncomputable section

namespace GWMemoir.General

/-! ## 1. The inequality of Wirtinger -/

/-- **The inequality of Wirtinger** for periodic functions of mean zero. -/
theorem wirtinger_inequality {f f' : ℝ → ℝ} (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Icc 0 1)) (h01 : f 0 = f 1) (hm : ∫ t in (0 : ℝ)..1, f t = 0) :
    ∫ t in (0 : ℝ)..1, f t ^ 2 ≤ 1 / (4 * Real.pi ^ 2) * ∫ t in (0 : ℝ)..1, f' t ^ 2 := by
  have hu : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hfc : ContinuousOn f (Icc 0 1) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  set F : ℝ → ℂ := fun t => (f t : ℂ) with hF
  set F' : ℝ → ℂ := fun t => (f' t : ℂ) with hF'
  have hFc : ContinuousOn F (Icc 0 1) := Complex.continuous_ofReal.comp_continuousOn hfc
  have hF'c : ContinuousOn F' (Icc 0 1) := Complex.continuous_ofReal.comp_continuousOn hf'
  have hL : ∀ G : ℝ → ℂ, ContinuousOn G (Icc 0 1) → MemLp G 2 (volume.restrict (Ioc 0 1)) :=
    fun G hG => by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hG
      exact MemLp.of_bound ((hG.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C
        ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht =>
          hC t (Ioc_subset_Icc_self ht)))
  have h1 := hasSum_sq_fourierCoeffOn (zero_lt_one' ℝ) (hL F hFc)
  have h2 := hasSum_sq_fourierCoeffOn (zero_lt_one' ℝ) (hL F' hF'c)
  have h3 : ∀ n : ℤ, ‖fourierCoeffOn (zero_lt_one' ℝ) F n‖ ^ 2 ≤
      1 / (4 * Real.pi ^ 2) * ‖fourierCoeffOn (zero_lt_one' ℝ) F' n‖ ^ 2 := by
    intro n
    by_cases hn : n = 0
    · subst hn
      have h0 : fourierCoeffOn (zero_lt_one' ℝ) F 0 = 0 := by
        rw [fourierCoeffOn_eq_integral]
        simp [hF, intervalIntegral.integral_ofReal, hm]
      rw [h0]; simp; positivity
    · have h4 := fourierCoeffOn_of_hasDerivAt (zero_lt_one' ℝ) (f := F) (f' := F') hn
        (fun t ht => (hf t (hu ▸ ht)).ofReal_comp) (hu ▸ hF'c).intervalIntegrable
      have h5 : F 1 - F 0 = 0 := by simp [hF, h01]
      rw [h5, mul_zero, zero_sub, mul_neg] at h4
      have h6 : ‖fourierCoeffOn (zero_lt_one' ℝ) F n‖ =
          1 / (2 * Real.pi * |(n : ℝ)|) * ‖fourierCoeffOn (zero_lt_one' ℝ) F' n‖ := by
        rw [h4, norm_neg]
        simp [abs_of_pos Real.pi_pos]
      rw [h6, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h7 : 1 ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      rw [div_pow, one_pow]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have h8 : 1 ≤ |(n : ℝ)| ^ 2 := one_le_pow₀ h7
      have h9 : 0 < Real.pi ^ 2 := by positivity
      nlinarith
  have h4 := hasSum_le h3 h1 (h2.mul_left _)
  simpa [hF, hF'] using h4

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The inequality of Wirtinger for a symmetric positive semidefinite bilinear form. -/
theorem wirtinger_bilinear {B : E →L[ℝ] E →L[ℝ] ℝ} (hs : ∀ a b, B a b = B b a)
    (hp : ∀ a, 0 ≤ B a a) {γ γ' : ℝ → E} (hγ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (γ' t) t)
    (hγ' : ContinuousOn γ' (Icc 0 1)) (h01 : γ 0 = γ 1) :
    ∃ m : E, ∫ t in (0 : ℝ)..1, B (γ t - m) (γ t - m) ≤
      1 / (4 * Real.pi ^ 2) * ∫ t in (0 : ℝ)..1, B (γ' t) (γ' t) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hu : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  set B' : LinearMap.BilinForm ℝ E := LinearMap.mk₂ ℝ (fun a b => B a b) (by simp) (by simp)
    (by simp) (by simp) with hB'
  have hsym : LinearMap.IsSymm B' := ⟨fun a b => by simpa [hB'] using hs a b⟩
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis hsym
  obtain ⟨c, hc0, hdiag⟩ : ∃ c : Fin (Module.finrank ℝ E) → ℝ, (∀ i, 0 ≤ c i) ∧
      ∀ a, B a a = ∑ i, c i * (v.repr a i) ^ 2 := by
    refine ⟨fun i => B (v i) (v i), fun i => hp _, fun a => ?_⟩
    conv_lhs => rw [← v.sum_repr a]
    simp only [map_sum, _root_.sum_apply, map_smul, smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · ring
    · intro j _ hj
      have h1 : B (v j) (v i) = 0 := LinearMap.isOrthoᵢ_def.1 hv j i hj
      rw [h1]; ring
    · simp
  have hγc : ContinuousOn γ (Icc 0 1) := fun t ht => (hγ t ht).continuousAt.continuousWithinAt
  set ℓ : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ := fun i =>
    LinearMap.toContinuousLinearMap ((LinearMap.proj i).comp v.equivFun.toLinearMap) with hℓ
  have hℓa : ∀ i a, ℓ i a = v.repr a i := fun i a => rfl
  set m := ∫ t in (0 : ℝ)..1, γ t with hm
  refine ⟨m, ?_⟩
  have hint : ∀ G : ℝ → ℝ, ContinuousOn G (Icc 0 1) → IntervalIntegrable G volume 0 1 :=
    fun G hG => (hu ▸ hG).intervalIntegrable
  have hi : IntervalIntegrable γ volume 0 1 := (hu ▸ hγc).intervalIntegrable
  have h1 : ∀ i, ∫ t in (0 : ℝ)..1, (ℓ i (γ t - m)) ^ 2 ≤
      1 / (4 * Real.pi ^ 2) * ∫ t in (0 : ℝ)..1, (ℓ i (γ' t)) ^ 2 := fun i => by
    refine wirtinger_inequality (fun t ht => ?_) ((ℓ i).continuous.comp_continuousOn hγ')
      (by rw [h01]) ?_
    · exact (ℓ i).hasFDerivAt.comp_hasDerivAt t ((hγ t ht).sub_const m)
    · simp only [map_sub]
      have i1 : IntervalIntegrable (fun t => ℓ i (γ t)) volume 0 1 :=
        hint _ ((ℓ i).continuous.comp_continuousOn hγc)
      rw [intervalIntegral.integral_sub i1 intervalIntegrable_const, (ℓ i).intervalIntegral_comp_comm hi]
      simp [hm]
  simp only [hdiag]
  rw [intervalIntegral.integral_finsetSum, intervalIntegral.integral_finsetSum, Finset.mul_sum]
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have h2 := mul_le_mul_of_nonneg_left (h1 i) (hc0 i)
    simp only [hℓa] at h2
    linarith
  · exact fun i _ => hint _ (continuousOn_const.mul
      (((ℓ i).continuous.comp_continuousOn hγ').pow 2))
  · exact fun i _ => hint _ (continuousOn_const.mul
      (((ℓ i).continuous.comp_continuousOn (hγc.sub continuousOn_const)).pow 2))

/-- `ω` and `J` on a vector space with `ω(J·, J·) = ω`, `J² = -1` and `ω(v, Jv) ≥ 0`. -/
structure LinearCompatible (W : E →L[ℝ] E →L[ℝ] ℝ) (A : E →L[ℝ] E) : Prop where
  antisymm : ∀ a b, W a b = -W b a
  sq : ∀ a, A (A a) = -a
  inv : ∀ a b, W (A a) (A b) = W a b
  nonneg : ∀ a, 0 ≤ W a (A a)

namespace LinearCompatible

variable {W : E →L[ℝ] E →L[ℝ] ℝ} {A : E →L[ℝ] E}

/-- The scalar product `ω(·, J·)`. -/
def metric (W : E →L[ℝ] E →L[ℝ] ℝ) (A : E →L[ℝ] E) : E →L[ℝ] E →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ E E ℝ).flip A).comp W

lemma metric_apply (a b : E) : metric W A a b = W a (A b) := rfl

lemma metric_symm (h : LinearCompatible W A) (a b : E) : metric W A a b = metric W A b a := by
  rw [metric_apply, metric_apply, ← h.inv a (A b), h.sq, map_neg, ← h.antisymm]

/-- `|ω(a, b)| ≤ ½ (c |a|² + c⁻¹ |b|²)`. -/
lemma abs_form_le (h : LinearCompatible W A) {c : ℝ} (hc : 0 < c) (a b : E) :
    |W a b| ≤ (1 / 2) * (c * W a (A a) + c⁻¹ * W b (A b)) := by
  have e1 : W (A b) (A (A b)) = W b (A b) := h.inv b (A b)
  have e2 : W (A b) (A a) = -W a b := by rw [h.inv, h.antisymm]
  have e3 : W a (A (A b)) = -W a b := by rw [h.sq, map_neg]
  have h1 := h.nonneg (c • a + A b)
  have h2 := h.nonneg (c • a - A b)
  simp only [map_add, map_sub, map_smul, add_apply, _root_.sub_apply, smul_apply, smul_eq_mul, e1,
    e2, e3] at h1 h2
  have h3 : c * (c⁻¹ * W b (A b)) = W b (A b) := by field_simp
  rw [abs_le]
  constructor
  · refine le_of_mul_le_mul_left ?_ hc
    linarith
  · refine le_of_mul_le_mul_left ?_ hc
    linarith

/-- **The isoperimetric inequality in a vector space.** -/
theorem abs_integral_form_le (h : LinearCompatible W A) {γ γ' : ℝ → E}
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (γ' t) t) (hγ' : ContinuousOn γ' (Icc 0 1))
    (h01 : γ 0 = γ 1) (c : E) :
    |∫ t in (0 : ℝ)..1, W (γ t - c) (γ' t)| ≤
      1 / (2 * Real.pi) * ∫ t in (0 : ℝ)..1, W (γ' t) (A (γ' t)) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hu : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hγc : ContinuousOn γ (Icc 0 1) := fun t ht => (hγ t ht).continuousAt.continuousWithinAt
  have hint : ∀ G : ℝ → ℝ, ContinuousOn G (Icc 0 1) → IntervalIntegrable G volume 0 1 :=
    fun G hG => (hu ▸ hG).intervalIntegrable
  obtain ⟨m, hm⟩ := wirtinger_bilinear (B := metric W A) h.metric_symm h.nonneg hγ hγ' h01
  simp only [metric_apply] at hm
  have hi' : IntervalIntegrable γ' volume 0 1 := (hu ▸ hγ').intervalIntegrable
  have h0 : ∫ t in (0 : ℝ)..1, γ' t = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hγ t (hu ▸ ht)) hi', h01,
      sub_self]
  have hW : ∀ d : E, ContinuousOn (fun t => W (γ t - d) (γ' t)) (Icc 0 1) := fun d =>
    (W.continuous.comp_continuousOn (hγc.sub continuousOn_const)).clm_apply hγ'
  have e1 : ∫ t in (0 : ℝ)..1, W (γ t - c) (γ' t) = ∫ t in (0 : ℝ)..1, W (γ t - m) (γ' t) := by
    rw [← sub_eq_zero, ← intervalIntegral.integral_sub (hint _ (hW c)) (hint _ (hW m))]
    have : ∀ t, W (γ t - c) (γ' t) - W (γ t - m) (γ' t) = W (m - c) (γ' t) := fun t => by
      simp only [map_sub, _root_.sub_apply]; ring
    simp only [this]
    rw [(W (m - c)).intervalIntegral_comp_comm hi', h0, map_zero]
  have hS : ∀ {δ : ℝ → E}, ContinuousOn δ (Icc 0 1) →
      ContinuousOn (fun t => W (δ t) (A (δ t))) (Icc 0 1) := fun hδ =>
    (W.continuous.comp_continuousOn hδ).clm_apply (A.continuous.comp_continuousOn hδ)
  have hS1 : ContinuousOn (fun t => W (γ t - m) (A (γ t - m))) (Icc 0 1) :=
    hS (hγc.sub (continuousOn_const (c := m)))
  have hS2 := hS hγ'
  have i1 : IntervalIntegrable (fun t => 2 * Real.pi * W (γ t - m) (A (γ t - m))) volume 0 1 :=
    hint _ (continuousOn_const.mul hS1)
  have i2 : IntervalIntegrable (fun t => (2 * Real.pi)⁻¹ * W (γ' t) (A (γ' t))) volume 0 1 :=
    hint _ (continuousOn_const.mul hS2)
  rw [e1]
  have hπ := Real.pi_pos
  calc |∫ t in (0 : ℝ)..1, W (γ t - m) (γ' t)|
      ≤ ∫ t in (0 : ℝ)..1, |W (γ t - m) (γ' t)| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, (1 / 2) * (2 * Real.pi * W (γ t - m) (A (γ t - m)) +
          (2 * Real.pi)⁻¹ * W (γ' t) (A (γ' t))) := by
        refine intervalIntegral.integral_mono_on zero_le_one (hint _ (hW m).abs)
          (hint _ (continuousOn_const.mul ((continuousOn_const.mul hS1).add
            (continuousOn_const.mul hS2)))) fun t _ => h.abs_form_le (by positivity) _ _
    _ = (1 / 2) * (2 * Real.pi * (∫ t in (0 : ℝ)..1, W (γ t - m) (A (γ t - m))) +
          (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..1, W (γ' t) (A (γ' t))) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add i1 i2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ ≤ (1 / 2) * (2 * Real.pi * (1 / (4 * Real.pi ^ 2) *
          ∫ t in (0 : ℝ)..1, W (γ' t) (A (γ' t))) +
          (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..1, W (γ' t) (A (γ' t))) := by gcongr
    _ = _ := by field_simp; ring

end LinearCompatible

/-! ## 2. Stokes' theorem on a rectangle -/

namespace AreaPrimGreen

variable (P : AreaPrim E) {F : ℝ × ℝ → E} {O : Set (ℝ × ℝ)}

/-- The derivative of `x ↦ λ_{F(x)}(DF(x) v)`. -/
lemma hasFDerivAt_lam (hO : IsOpen O) (hF : ContDiffOn ℝ 2 F O) (v : ℝ × ℝ) {x : ℝ × ℝ}
    (hx : x ∈ O) : ∃ L : ℝ × ℝ →L[ℝ] ℝ,
      HasFDerivAt (fun x => P.lam (F x) (fderiv ℝ F x v)) L x ∧
      ∀ w, L w = P.lam' (F x) (fderiv ℝ F x w) (fderiv ℝ F x v) +
        P.lam (F x) (fderiv ℝ (fderiv ℝ F) x w v) := by
  have h1 : HasFDerivAt F (fderiv ℝ F x) x :=
    ((hF.contDiffAt (hO.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) x) x :=
    (((hF.fderiv_of_isOpen hO (m := 1) (by norm_num)).contDiffAt (hO.mem_nhds hx)).differentiableAt
      (by norm_num)).hasFDerivAt
  have h3 := ((P.hasDeriv (F x)).comp x h1).clm_apply (h2.clm_apply (hasFDerivAt_const v x))
  refine ⟨_, h3, fun w => ?_⟩
  simp
  ring

/-- **Stokes' theorem on a rectangle**, for `F^*ω` with `ω = dλ`. -/
theorem green (hO : IsOpen O) (hF : ContDiffOn ℝ 2 F O) {a b c d : ℝ}
    (hsub : uIcc a b ×ˢ uIcc c d ⊆ O) :
    ∫ s in a..b, ∫ t in c..d, P.om (F (s, t)) (fderiv ℝ F (s, t) (1, 0))
        (fderiv ℝ F (s, t) (0, 1)) =
      ((∫ t in c..d, P.lam (F (b, t)) (fderiv ℝ F (b, t) (0, 1))) -
        ∫ t in c..d, P.lam (F (a, t)) (fderiv ℝ F (a, t) (0, 1))) -
      ((∫ s in a..b, P.lam (F (s, d)) (fderiv ℝ F (s, d) (1, 0))) -
        ∫ s in a..b, P.lam (F (s, c)) (fderiv ℝ F (s, c) (1, 0))) := by
  classical
  have hL := fun (v x : ℝ × ℝ) (hx : x ∈ O) => hasFDerivAt_lam P hO hF v hx
  set Lf : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun v x =>
    fderiv ℝ (fun x => P.lam (F x) (fderiv ℝ F x v)) x with hLf
  have hL1 : ∀ v, ∀ x ∈ O, HasFDerivAt (fun x => P.lam (F x) (fderiv ℝ F x v)) (Lf v x) x :=
    fun v x hx => by obtain ⟨L, h1, -⟩ := hL v x hx; exact h1.differentiableAt.hasFDerivAt
  have hL2 : ∀ v, ∀ x ∈ O, ∀ w, Lf v x w = P.lam' (F x) (fderiv ℝ F x w) (fderiv ℝ F x v) +
      P.lam (F x) (fderiv ℝ (fderiv ℝ F) x w v) := fun v x hx w => by
    obtain ⟨L, h1, h2⟩ := hL v x hx; rw [hLf]; simp only; rw [h1.fderiv]; exact h2 w
  have hsymm : ∀ x ∈ O, ∀ v w, fderiv ℝ (fderiv ℝ F) x v w = fderiv ℝ (fderiv ℝ F) x w v :=
    fun x hx v w => ((hF.contDiffAt (hO.mem_nhds hx)).isSymmSndFDerivAt (by simp)).eq v w
  have hcF : ContinuousOn F O := hF.continuousOn
  have hcD : ContinuousOn (fderiv ℝ F) O := hF.continuousOn_fderiv_of_isOpen hO (by norm_num)
  have hcv : ∀ v, ContinuousOn (fun x => P.lam (F x) (fderiv ℝ F x v)) O := fun v x hx =>
    (hL1 v x hx).continuousAt.continuousWithinAt
  have hcom : ContinuousOn (fun x => P.om (F x) (fderiv ℝ F x (1, 0)) (fderiv ℝ F x (0, 1))) O :=
    ((P.cont_om.comp_continuousOn hcF).clm_apply (hcD.clm_apply continuousOn_const)).clm_apply
      (hcD.clm_apply continuousOn_const)
  have hid : ∀ x ∈ O, Lf (0, 1) x (1, 0) + (-Lf (1, 0) x) (0, 1) =
      P.om (F x) (fderiv ℝ F x (1, 0)) (fderiv ℝ F x (0, 1)) := fun x hx => by
    rw [_root_.neg_apply, hL2 _ x hx, hL2 _ x hx, hsymm x hx (0, 1) (1, 0), ← P.d_lam]; ring
  have hcpt : IsCompact (uIcc a b ×ˢ uIcc c d) := isCompact_uIcc.prod isCompact_uIcc
  have hio : Ioo (min a b) (max a b) ×ˢ Ioo (min c d) (max c d) ⊆ O :=
    (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans hsub
  have h := integral2_divergence_prod_of_hasFDerivAt
    (fun x => P.lam (F x) (fderiv ℝ F x (0, 1))) (fun x => -P.lam (F x) (fderiv ℝ F x (1, 0)))
    (Lf (0, 1)) (fun x => -Lf (1, 0) x) a c b d ((hcv _).mono hsub) ((hcv _).neg.mono hsub)
    (fun x hx => hL1 _ x (hio hx)) (fun x hx => (hL1 _ x (hio hx)).neg)
    (((hcom.mono hsub).integrableOn_compact hcpt).congr_fun (fun x hx => (hid x (hsub hx)).symm)
      hcpt.measurableSet)
  have e1 : ∫ s in a..b, ∫ t in c..d, P.om (F (s, t)) (fderiv ℝ F (s, t) (1, 0))
      (fderiv ℝ F (s, t) (0, 1)) =
      ∫ s in a..b, ∫ t in c..d, Lf (0, 1) (s, t) (1, 0) + (-Lf (1, 0) (s, t)) (0, 1) :=
    intervalIntegral.integral_congr fun s hs => intervalIntegral.integral_congr fun t ht =>
      (hid (s, t) (hsub ⟨hs, ht⟩)).symm
  rw [e1, h]
  simp only [intervalIntegral.integral_neg]
  ring

end AreaPrimGreen

/-! ## 3. Short loops -/

/-- `∫₀¹ |γ - γ(0)| |γ'| ≤ ∫₀¹ |γ'|²`. -/
lemma integral_norm_mul_le {γ γ' : ℝ → E} (hγ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (γ' t) t)
    (hγ' : ContinuousOn γ' (Icc 0 1)) :
    ∫ t in (0 : ℝ)..1, ‖γ t - γ 0‖ * ‖γ' t‖ ≤ ∫ t in (0 : ℝ)..1, ‖γ' t‖ ^ 2 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hu : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hγc : ContinuousOn γ (Icc 0 1) := fun t ht => (hγ t ht).continuousAt.continuousWithinAt
  have hint : ∀ G : ℝ → ℝ, ContinuousOn G (Icc 0 1) → IntervalIntegrable G volume 0 1 :=
    fun G hG => (hu ▸ hG).intervalIntegrable
  have i1 : IntervalIntegrable (fun t => ‖γ' t‖) volume 0 1 := hint _ hγ'.norm
  have i2 : IntervalIntegrable (fun t => ‖γ' t‖ ^ 2) volume 0 1 := hint _ (hγ'.norm.pow 2)
  set ℓ := ∫ t in (0 : ℝ)..1, ‖γ' t‖ with hℓ
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - γ 0‖ ≤ ℓ := fun t ht => by
    have hs : uIcc 0 t ⊆ Icc 0 1 := by
      rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ hτ => hγ τ (hs hτ))
      (hγ'.mono hs).intervalIntegrable]
    refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
    exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Eventually.of_forall fun _ => norm_nonneg _) i1
  have h2 : ∫ t in (0 : ℝ)..1, ‖γ t - γ 0‖ * ‖γ' t‖ ≤ ℓ * ℓ := by
    conv_rhs => rw [hℓ, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on zero_le_one
      (hint _ ((hγc.sub continuousOn_const).norm.mul hγ'.norm)) (i1.const_mul _)
      fun t ht => mul_le_mul_of_nonneg_right (h1 t ht) (norm_nonneg _)
  have h3 : 0 ≤ ∫ t in (0 : ℝ)..1, (‖γ' t‖ - ℓ) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  have h4 : ∫ t in (0 : ℝ)..1, (‖γ' t‖ - ℓ) ^ 2 =
      (∫ t in (0 : ℝ)..1, ‖γ' t‖ ^ 2) - ℓ * ℓ := by
    have e : ∀ t, (‖γ' t‖ - ℓ) ^ 2 = (‖γ' t‖ ^ 2 - 2 * ℓ * ‖γ' t‖) + ℓ * ℓ := fun t => by ring
    simp only [e]
    rw [intervalIntegral.integral_add (i2.sub (i1.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub i2 (i1.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    simp only [sub_zero, one_smul, ← hℓ]; ring
  linarith

/-- The action of a loop as an integral of `ω` over the cone from its initial point. -/
lemma _root_.GWMemoir.AreaPrim.action_eq (P : AreaPrim E) {γ : ℝ → E} (hγ : ContDiff ℝ 2 γ) (h01 : γ 0 = γ 1) :
    ∫ t in (0 : ℝ)..1, P.lam (γ t) (deriv γ t) =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        s * P.om (γ 0 + s • (γ t - γ 0)) (γ t - γ 0) (deriv γ t) := by
  set c := γ 0 with hc
  set F : ℝ × ℝ → E := fun p => c + p.1 • (γ p.2 - c) with hF
  have hFs : ContDiff ℝ 2 F :=
    contDiff_const.add (contDiff_fst.smul ((hγ.comp contDiff_snd).sub contDiff_const))
  have hd : ∀ (s t : ℝ) (w : ℝ × ℝ),
      fderiv ℝ F (s, t) w = w.1 • (γ t - c) + (s * w.2) • deriv γ t := by
    intro s t w
    have h1 : HasFDerivAt γ (fderiv ℝ γ t) t :=
      (hγ.differentiable (by norm_num) t).hasFDerivAt
    have h2 : HasFDerivAt (fun p : ℝ × ℝ => γ p.2 - c)
        ((fderiv ℝ γ t).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, t) :=
      (h1.comp (s, t) (hasFDerivAt_snd (p := (s, t)))).sub_const c
    have h3 := ((hasFDerivAt_fst (p := (s, t))).fun_smul h2).const_add c
    rw [h3.fderiv]
    have h4 : fderiv ℝ γ t w.2 = w.2 • deriv γ t := fderiv_eq_smul_deriv _
    simp [h4, smul_smul, add_comm]
  have h := AreaPrimGreen.green P isOpen_univ hFs.contDiffOn (a := 0) (b := 1) (c := 0) (d := 1)
    (subset_univ _)
  have hv : ∀ s t, F (s, t) = c + s • (γ t - c) := fun _ _ => rfl
  simp only [hd, hv, one_smul, zero_smul, zero_add, add_zero, mul_zero, mul_one,
    ← h01, ← hc, sub_self, map_zero, map_smul, smul_eq_mul, add_sub_cancel,
    intervalIntegral.integral_zero, sub_zero] at h
  exact h.symm

/-- **The isoperimetric inequality for short loops**, with every constant above `1/(4π)`. -/
theorem _root_.GWMemoir.AreaPrim.exists_isoperimetric (P : AreaPrim E) {Jc : E → E →L[ℝ] E} {K : Set E}
    (hK : IsCompact K) (hJ : ContinuousOn Jc K)
    (hc : ∀ y ∈ K, LinearCompatible (P.om y) (Jc y)) {M : ℝ} (hM0 : 0 < M)
    (hM : ∀ y ∈ K, ∀ a, ‖a‖ ^ 2 ≤ M * P.om y a (Jc y a)) {κ : ℝ} (hκ : 1 / (4 * Real.pi) < κ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ γ : ℝ → E, ContDiff ℝ 2 γ → γ 0 = γ 1 → (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ K) →
      (∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - γ 0‖ ≤ δ) →
      |∫ t in (0 : ℝ)..1, P.lam (γ t) (deriv γ t)| ≤
        κ * ∫ t in (0 : ℝ)..1, P.om (γ t) (deriv γ t) (Jc (γ t) (deriv γ t)) := by
  have hu : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hint : ∀ G : ℝ → ℝ, ContinuousOn G (Icc 0 1) → IntervalIntegrable G volume 0 1 :=
    fun G hG => (hu ▸ hG).intervalIntegrable
  have hπ := Real.pi_pos
  set η := (κ - 1 / (4 * Real.pi)) / M with hη
  have hη0 : 0 < η := div_pos (by linarith) hM0
  -- uniform continuity of `ω` and of the metric
  have hK' : IsCompact (cthickening 1 K) := hK.cthickening
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.uniformContinuousOn_iff.1
    (hK'.uniformContinuousOn_of_continuous P.cont_om.continuousOn) η hη0
  have hTc : ContinuousOn (fun y => LinearCompatible.metric (P.om y) (Jc y)) K :=
    (((ContinuousLinearMap.compL ℝ E E ℝ).flip.continuous.comp_continuousOn hJ)).clm_comp
      P.cont_om.continuousOn
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hTc) η hη0
  set δ := min 1 (min (δ₁ / 2) (δ₂ / 2)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hδa : δ ≤ 1 := min_le_left _ _
  have hδb : δ < δ₁ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hδc : δ < δ₂ := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  refine ⟨δ, hδ0, fun γ hγ h01 hγK hγδ => ?_⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (deriv γ t) t := fun t _ =>
    (hγ.differentiable (by norm_num) t).hasDerivAt
  have hdc : Continuous (deriv γ) := hγ.continuous_deriv (by norm_num)
  have hγc : Continuous γ := hγ.continuous
  rw [P.action_eq hγ h01]
  have hI := integral_norm_mul_le hd hdc.continuousOn
  set c := γ 0 with hcdef
  have hcK : c ∈ K := hγK 0 h0
  set I := ∫ t in (0 : ℝ)..1, ‖deriv γ t‖ ^ 2 with hIdef
  set S := ∫ t in (0 : ℝ)..1, P.om (γ t) (deriv γ t) (Jc (γ t) (deriv γ t)) with hS
  set X := ∫ t in (0 : ℝ)..1, P.om c (γ t - c) (deriv γ t) with hX
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  have hSc : ContinuousOn (fun t => P.om (γ t) (deriv γ t) (Jc (γ t) (deriv γ t))) (Icc 0 1) :=
    ((P.cont_om.comp hγc).clm_apply hdc).continuousOn.clm_apply
      ((hJ.comp hγc.continuousOn hγK).clm_apply hdc.continuousOn)
  have hIS : I ≤ M * S := by
    rw [hS, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on zero_le_one (hint _ (hdc.norm.pow 2).continuousOn)
      ((hint _ hSc).const_mul _) fun t ht => hM _ (hγK t ht) _
  -- the metric at the initial point
  have hX1 : |X| ≤ 1 / (2 * Real.pi) * (S + η * I) := by
    refine ((hc c hcK).abs_integral_form_le hd hdc.continuousOn h01 c).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have i2 : IntervalIntegrable (fun t => η * ‖deriv γ t‖ ^ 2) volume 0 1 :=
      hint _ (continuousOn_const.mul (hdc.norm.pow 2).continuousOn)
    rw [hS, hIdef, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (hint _ hSc) i2]
    refine intervalIntegral.integral_mono_on zero_le_one (hint _ ?_) ((hint _ hSc).add i2)
      fun t ht => ?_
    · exact (((P.om c).continuous.comp hdc).clm_apply ((Jc c).continuous.comp hdc)).continuousOn
    · have h3 := h2 c hcK (γ t) (hγK t ht) (by
        rw [dist_comm, dist_eq_norm]; exact (hγδ t ht).trans_lt hδc)
      rw [dist_eq_norm] at h3
      have h4 := (ContinuousLinearMap.le_opNorm₂ (LinearCompatible.metric (P.om c) (Jc c) -
        LinearCompatible.metric (P.om (γ t)) (Jc (γ t))) (deriv γ t) (deriv γ t))
      have h5 := (le_abs_self _).trans h4
      simp only [_root_.sub_apply, LinearCompatible.metric_apply] at h5
      have h6 := mul_le_mul_of_nonneg_right h3.le (sq_nonneg ‖deriv γ t‖)
      nlinarith
  -- the cone
  set G : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..1,
    s * P.om (c + s • (γ t - c)) (γ t - c) (deriv γ t) with hG
  have hGc : Continuous G := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    exact continuous_fst.mul (((P.cont_om.comp (continuous_const.add (continuous_fst.smul
      ((hγc.comp continuous_snd).sub continuous_const)))).clm_apply
      ((hγc.comp continuous_snd).sub continuous_const)).clm_apply (hdc.comp continuous_snd))
  have hGs : ∀ s ∈ Icc (0 : ℝ) 1, |G s| ≤ s * (|X| + η * I) := by
    intro s hs
    have e1 : G s = s * ∫ t in (0 : ℝ)..1, P.om (c + s • (γ t - c)) (γ t - c) (deriv γ t) := by
      rw [hG]; simp only [intervalIntegral.integral_const_mul]
    rw [e1, abs_mul, abs_of_nonneg hs.1]
    refine mul_le_mul_of_nonneg_left ?_ hs.1
    have c1 : Continuous fun t => P.om (c + s • (γ t - c)) (γ t - c) (deriv γ t) :=
      ((P.cont_om.comp (continuous_const.add ((hγc.sub continuous_const).const_smul
        s))).clm_apply (hγc.sub continuous_const)).clm_apply hdc
    have c2 : Continuous fun t => P.om c (γ t - c) (deriv γ t) :=
      ((P.om c).continuous.comp (hγc.sub continuous_const)).clm_apply hdc
    have e2 : ∫ t in (0 : ℝ)..1, P.om (c + s • (γ t - c)) (γ t - c) (deriv γ t) =
        X + ∫ t in (0 : ℝ)..1, (P.om (c + s • (γ t - c)) (γ t - c) (deriv γ t) -
          P.om c (γ t - c) (deriv γ t)) := by
      rw [intervalIntegral.integral_sub (hint _ c1.continuousOn) (hint _ c2.continuousOn)]
      ring
    rw [e2]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hI hη0.le)
    rw [← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    refine intervalIntegral.integral_mono_on zero_le_one (hint _ (c1.sub c2).abs.continuousOn)
      (hint _ (continuousOn_const.mul ((hγc.sub continuous_const).norm.mul
        hdc.norm).continuousOn)) fun t ht => ?_
    have h3 : ‖s • (γ t - c)‖ ≤ δ := by
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (hγδ t ht)
    have h4 : c + s • (γ t - c) ∈ cthickening 1 K :=
      closedBall_subset_cthickening hcK 1 (by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact h3.trans hδa)
    have h5 := h1 _ h4 c (self_subset_cthickening K hcK) (by
      rw [dist_eq_norm, add_sub_cancel_left]; exact h3.trans_lt hδb)
    rw [dist_eq_norm] at h5
    have h6 := ContinuousLinearMap.le_opNorm₂ (P.om (c + s • (γ t - c)) - P.om c) (γ t - c)
      (deriv γ t)
    simp only [_root_.sub_apply] at h6
    refine h6.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right h5.le (by positivity)
  have hA : |∫ s in (0 : ℝ)..1, G s| ≤ (1 / 2) * (|X| + η * I) := by
    have i3 : IntervalIntegrable (fun s : ℝ => s * (|X| + η * I)) volume 0 1 :=
      hint _ (continuousOn_id.mul continuousOn_const)
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    refine (intervalIntegral.integral_mono_on zero_le_one (hint _ hGc.abs.continuousOn)
      i3 hGs).trans (le_of_eq ?_)
    rw [intervalIntegral.integral_mul_const, integral_id]; norm_num
  refine hA.trans ?_
  have h7 : 1 / (2 * Real.pi) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
  have h8 : η * I ≤ η * (M * S) := mul_le_mul_of_nonneg_left hIS hη0.le
  have h9 : η * M = κ - 1 / (4 * Real.pi) := by rw [hη]; field_simp
  have h10 : 0 ≤ η * I := by positivity
  have h11 : 1 / (2 * Real.pi) = 2 * (1 / (4 * Real.pi)) := by field_simp; norm_num
  calc (1 / 2) * (|X| + η * I) ≤ (1 / 2) * (1 / (2 * Real.pi) * (S + η * I) + η * I) := by gcongr
    _ = 1 / (4 * Real.pi) * S + (1 / 2) * (1 / (2 * Real.pi) * (η * I) + η * I) := by
        rw [h11]; ring
    _ ≤ 1 / (4 * Real.pi) * S + η * I := by nlinarith
    _ ≤ 1 / (4 * Real.pi) * S + η * (M * S) := by gcongr
    _ = κ * S := by rw [← mul_assoc, h9]; ring

end GWMemoir.General
