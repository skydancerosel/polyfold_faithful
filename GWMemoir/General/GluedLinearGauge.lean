import GWMemoir.General.GluedLinearNeckRemainder
import GWMemoir.General.FilledCRSectionDiscs
import GWMemoir.ParamIntegralContDiff

/-!
# Gauge transformations on the necks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.3: on the neck the
linearized operator is `½ (∂_s + 𝒥 ∂_t) + N` with a matrix function `𝒥`, `𝒥² = -1`, which is close to
the complex structure `J₀` at the node and converges exponentially.  With `Φ = ½ (1 - 𝒥 J₀)` one has
`𝒥 Φ = Φ J₀`, so that the operator is `Φ ∘ ½ (∂_s + J₀ ∂_t) ∘ Φ⁻¹` up to a term of order zero.

* `UniSmooth.comp`, `UniSmooth.comp_sub`: composition of bounded families with smooth functions.
* `UniSmooth.inverse`: families of invertible matrices.
* `LinCoeff`: the coefficients `𝒥`, `N`; `LinCoeff.gauge`; **`LinCoeff.op_eq`**: the operator
  `L = ½ (∂_s + 𝒥 ∂_t) + N` in the gauge.
* `NeckCoeff`: the coefficients on a family of necks; `NeckCoeff.data`: the data `NeckData` of the
  parametrix; **`NeckCoeff.lin_eq`**.
* `LinCoeff.par`: the parametrix at the ends which are not glued; **`LinCoeff.par_bound`**,
  **`LinCoeff.right_bound`**, **`LinCoeff.left_bound`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real NNReal ENNReal
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open Neck (IsCutoff)

/-! ## 1. Compositions with smooth functions -/

section Comp

variable {ι : Type*} {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {w : ι → ℝ × ℝ → ℝ}

/-- **Compositions** of a smooth function with a bounded family. -/
theorem UniSmooth.comp {f : ι → ℝ × ℝ → V} (hf : UniSmooth (fun _ _ => 1) f) {g : V → W}
    (hg : ContDiff ℝ ∞ g) : UniSmooth (fun _ _ => 1) fun i x => g (f i x) := by
  refine ⟨fun i => hg.comp (hf.smooth i), fun i s t => by simp only [hf.per], fun n => ?_⟩
  choose C hC0 hC using fun j => hf.bound' (fun _ _ => zero_le_one) j
  have hK : IsCompact (Metric.closedBall (0 : V) (C 0)) := isCompact_closedBall _ _
  choose B hB using fun j : ℕ => hK.exists_bound_of_continuousOn
    ((hg.continuous_iteratedFDeriv (m := j) (by exact_mod_cast le_top)).continuousOn)
  set D := ∑ j ∈ Finset.range (n + 1), C j + 1
  set M := ∑ j ∈ Finset.range (n + 1), |B j|
  have hD : ∀ j ≤ n, C j ≤ D := fun j hj => (Finset.single_le_sum (fun j _ => hC0 j)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hj))).trans (le_add_of_nonneg_right zero_le_one)
  have hD1 : 1 ≤ D := le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => hC0 j)
  refine ⟨n.factorial * M * D ^ n, fun i x => ?_⟩
  rw [mul_one]
  have hx : f i x ∈ Metric.closedBall (0 : V) (C 0) := by
    have := hC 0 i x
    rw [mul_one, norm_iteratedFDeriv_zero] at this
    exact mem_closedBall_zero_iff.2 this
  refine norm_iteratedFDeriv_comp_le hg (hf.smooth i) (by exact_mod_cast le_top) x
    (fun j hj => (hB j _ hx).trans ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun j => |B j|) (fun j _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))))
    fun j h1 hj => ?_
  have h2 := hC j i x
  rw [mul_one] at h2
  exact (h2.trans (hD j hj)).trans (le_self_pow₀ hD1 (by omega))

/-- **Hadamard's lemma**: `g(p) - g(q) = G(p, q)(p - q)` with a smooth matrix function `G`. -/
lemma exists_hadamard [CompleteSpace W] {g : V → W} (hg : ContDiff ℝ ∞ g) :
    ∃ G : V × V → V →L[ℝ] W, ContDiff ℝ ∞ G ∧ ∀ p q, g p - g q = G (p, q) (p - q) := by
  refine ⟨fun z => ∫ s in (0 : ℝ)..1, fderiv ℝ g (z.2 + s • (z.1 - z.2)), ?_, fun p q => ?_⟩
  · exact paramInt_contDiff (F := fun y : (V × V) × ℝ => fderiv ℝ g (y.1.2 + y.2 • (y.1.1 - y.1.2)))
      ((hg.fderiv_right (m := ∞) le_rfl).comp (by fun_prop))
  · have hc : Continuous fun s : ℝ => fderiv ℝ g (q + s • (p - q)) :=
      (hg.continuous_fderiv (by simp)).comp (by fun_prop)
    have h1 : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => g (q + s • (p - q)))
        (fderiv ℝ g (q + s • (p - q)) (p - q)) s := fun s _ => by
      have h2 : HasDerivAt (fun s : ℝ => q + s • (p - q)) (p - q) s := by
        simpa using ((hasDerivAt_id s).smul_const (p - q)).const_add q
      exact ((hg.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s h2
    have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1
      ((hc.clm_apply continuous_const).intervalIntegrable _ _)
    rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable _ _), h3]
    simp

/-- **Differences of compositions** have the bounds of the difference. -/
theorem UniSmooth.comp_sub [CompleteSpace W] {f l : ι → ℝ × ℝ → V}
    (hf : UniSmooth (fun _ _ => 1) f) (hl : UniSmooth (fun _ _ => 1) l) (hw : ∀ i x, 0 ≤ w i x)
    (h : UniSmooth w fun i x => f i x - l i x) {g : V → W} (hg : ContDiff ℝ ∞ g) :
    UniSmooth w fun i x => g (f i x) - g (l i x) := by
  obtain ⟨G, hG, e⟩ := exists_hadamard hg
  have h1 : UniSmooth (fun _ _ => 1) fun i x => (f i x, l i x) := by
    have := (hf.clm (ContinuousLinearMap.inl ℝ V V)).add (hl.clm (ContinuousLinearMap.inr ℝ V V))
    simpa using this
  have h2 := (h1.comp hG).one_apply hw h
  simpa only [← e] using h2

/-- **Inverses** of matrices with `|A - 1| ≤ ½`. -/
theorem UniSmooth.inverse {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : ι → ℝ × ℝ → E →L[ℝ] E} (hA : UniSmooth (fun _ _ => 1) A)
    (h : ∀ i x, ‖A i x - 1‖ ≤ 1 / 2) :
    (∀ i x, IsUnit (A i x)) ∧ UniSmooth (fun _ _ => 1) fun i x => Ring.inverse (A i x) := by
  have hu : ∀ B : E →L[ℝ] E, ‖B - 1‖ < 1 → IsUnit B := fun B hB => by
    have h1 : ‖1 - B‖ < 1 := by rwa [norm_sub_rev]
    have := (Units.oneSub (1 - B) h1).isUnit
    rwa [Units.val_oneSub, sub_sub_cancel] at this
  have hK : IsCompact (Metric.closedBall (1 : E →L[ℝ] E) (1 / 2)) := isCompact_closedBall _ _
  obtain ⟨g, hg, N, -, hKN, -, e⟩ := exists_smooth_eqOn_nhds_vec (V := E →L[ℝ] E) (F := E →L[ℝ] E)
    (Φ := Ring.inverse) (D := Metric.ball 1 1) Metric.isOpen_ball hK
      (Metric.closedBall_subset_ball (by norm_num)) (fun B hB => by
        obtain ⟨v, rfl⟩ := hu B (mem_ball_iff_norm.1 hB)
        exact (contDiffAt_ringInverse ℝ v).contDiffWithinAt)
  have hm : ∀ i x, A i x ∈ Metric.closedBall (1 : E →L[ℝ] E) (1 / 2) := fun i x =>
    mem_closedBall_iff_norm.2 (h i x)
  refine ⟨fun i x => hu _ ((h i x).trans_lt (by norm_num)), ?_⟩
  have h2 := hA.comp hg
  have e' : (fun i x => g (A i x)) = fun i x => Ring.inverse (A i x) :=
    funext fun i => funext fun x => e (hKN (hm i x))
  rwa [e'] at h2

end Comp

/-! ## 2. The coefficients on a family of necks -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*}

variable (E) in
/-- **The coefficients of the operator** `L = ½ (∂_s + 𝒥 ∂_t) + N`: `𝒥 - J₁` and `N` have the bounds
`w` with all derivatives, `J₁` is independent of the point, `𝒥` is close to the structure `J₀`. -/
structure LinCoeff (w : ι → ℝ × ℝ → ℝ) where
  /-- The complex structure at the node. -/
  J₀ : E →L[ℝ] E
  J₀_sq : ∀ v, J₀ (J₀ v) = -v
  w_nonneg : ∀ i x, 0 ≤ w i x
  w_le : ∀ i x, w i x ≤ 2
  /-- The complex structure on the neck. -/
  JJ : ι → ℝ × ℝ → E →L[ℝ] E
  /-- The limit of the complex structure. -/
  J₁ : ι → E →L[ℝ] E
  /-- The term of order zero. -/
  N : ι → ℝ × ℝ → E →L[ℝ] E
  JJ_sq : ∀ i x v, JJ i x (JJ i x v) = -v
  J₁_le : ∃ C, ∀ i, ‖J₁ i‖ ≤ C
  close : ∀ i x, ‖(JJ i x - J₀).comp J₀‖ ≤ 1
  smooth_JJ : UniSmooth w fun i x => JJ i x - J₁ i
  smooth_N : UniSmooth w N

namespace LinCoeff

variable {w : ι → ℝ × ℝ → ℝ} (C : LinCoeff E w)

/-- The operator `½ (∂_s + 𝒥 ∂_t) + N`. -/
def op (q : ι → ℝ × ℝ → E) (i : ι) (x : ℝ × ℝ) : E :=
  (1 / 2 : ℝ) • (fderiv ℝ (q i) x (1, 0) + C.JJ i x (fderiv ℝ (q i) x (0, 1))) + C.N i x (q i x)

/-- The gauge `½ (1 - 𝒥 J₀)`. -/
def gauge (i : ι) (x : ℝ × ℝ) : E →L[ℝ] E := (1 / 2 : ℝ) • (1 - (C.JJ i x).comp C.J₀)

/-- The term of order zero in the gauge. -/
def zero (i : ι) (x : ℝ × ℝ) : E →L[ℝ] E :=
  (1 / 2 : ℝ) • (fderiv ℝ (C.gauge i) x (1, 0) + (C.JJ i x).comp (fderiv ℝ (C.gauge i) x (0, 1))) +
    (C.N i x).comp (C.gauge i x)

lemma JJ_gauge (i : ι) (x : ℝ × ℝ) (v : E) :
    C.JJ i x (C.gauge i x v) = C.gauge i x (C.J₀ v) := by
  simp only [gauge, smul_apply, sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply, map_smul, map_sub,
    C.JJ_sq, C.J₀_sq, map_neg, sub_neg_eq_add]
  rw [add_comm]

lemma gauge_sub_one (i : ι) (x : ℝ × ℝ) : ‖C.gauge i x - 1‖ ≤ 1 / 2 := by
  have e : C.gauge i x - 1 = (-(1 / 2) : ℝ) • (C.JJ i x - C.J₀).comp C.J₀ := by
    ext v
    simp only [gauge, sub_apply, smul_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply, C.J₀_sq]
    module
  rw [e, norm_smul, norm_neg, Real.norm_of_nonneg (by norm_num)]
  linarith [C.close i x]

/-- Matrices with bounded derivatives on the necks. -/
lemma uniSmooth_JJ : UniSmooth (fun _ _ => 1) C.JJ := by
  obtain ⟨B, hB⟩ := C.J₁_le
  have h1 := (C.smooth_JJ.mono C.w_nonneg (w' := fun _ _ => 1) (K := 2)
    fun i x => by rw [mul_one]; exact C.w_le i x).add (UniSmooth.const hB)
  simpa using h1

lemma smooth_gauge_sub : UniSmooth (w) fun i x =>
    C.gauge i x - (1 / 2 : ℝ) • (1 - (C.J₁ i).comp C.J₀) := by
  have h := C.smooth_JJ.clm ((-(1 / 2) : ℝ) • (ContinuousLinearMap.compL ℝ E E E).flip C.J₀)
  refine cast (congrArg _ (funext fun i => funext fun x => ?_)) h
  ext v
  simp only [gauge, smul_apply, sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
  module

lemma smooth_gauge : UniSmooth (fun _ _ => 1) C.gauge := by
  have h := (C.uniSmooth_JJ.clm ((-(1 / 2) : ℝ) • (ContinuousLinearMap.compL ℝ E E E).flip C.J₀)).add
    (UniSmooth.const (c := fun _ => (1 / 2 : ℝ) • (1 : E →L[ℝ] E)) fun _ => le_rfl)
  refine cast (congrArg _ (funext fun i => funext fun x => ?_)) h
  ext v
  simp only [gauge, smul_apply, sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
  module

lemma smooth_zero : UniSmooth (w) C.zero := by
  have hw := C.w_nonneg
  have hd : ∀ v, UniSmooth (w) fun i x => fderiv ℝ (C.gauge i) x v := fun v => by
    have := C.smooth_gauge_sub.fderiv v
    simpa only [fderiv_sub_const] using this
  have h1 := C.uniSmooth_JJ.bilin (hd (0, 1)) (fun _ _ => zero_le_one) hw
    (ContinuousLinearMap.compL ℝ E E E)
  have h2 := C.smooth_N.bilin C.smooth_gauge hw (fun _ _ => zero_le_one)
    (ContinuousLinearMap.compL ℝ E E E)
  simp only [one_mul, mul_one] at h1 h2
  exact (((hd (1, 0)).add h1).clm ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (E →L[ℝ] E))).add h2

/-- The inverse gauge. -/
def gaugeInv (i : ι) (x : ℝ × ℝ) : E →L[ℝ] E := Ring.inverse (C.gauge i x)

lemma gauge_gaugeInv (i : ι) (x : ℝ × ℝ) (v : E) : C.gauge i x (C.gaugeInv i x v) = v :=
  congrArg (fun L : E →L[ℝ] E => L v)
    (Ring.mul_inverse_cancel _ ((C.smooth_gauge.inverse C.gauge_sub_one).1 i x))

lemma gaugeInv_gauge (i : ι) (x : ℝ × ℝ) (v : E) : C.gaugeInv i x (C.gauge i x v) = v :=
  congrArg (fun L : E →L[ℝ] E => L v)
    (Ring.inverse_mul_cancel _ ((C.smooth_gauge.inverse C.gauge_sub_one).1 i x))

lemma smooth_gaugeInv : UniSmooth (fun _ _ => 1) C.gaugeInv :=
  (C.smooth_gauge.inverse C.gauge_sub_one).2

/-- **The operator in the gauge**: `L = Φ ∘ ½ (∂_s + J₀ ∂_t) ∘ Φ⁻¹ + B Φ⁻¹`. -/
theorem op_eq {q : ι → ℝ × ℝ → E} {i : ι} {x : ℝ × ℝ} (hq : DifferentiableAt ℝ (q i) x) :
    C.gauge i x (dbarC C.J₀ (fun y => C.gaugeInv i y (q i y)) x) +
      C.zero i x (C.gaugeInv i x (q i x)) = C.op q i x := by
  set f : ℝ × ℝ → E := fun y => C.gaugeInv i y (q i y) with hf
  have dΨ : DifferentiableAt ℝ (C.gaugeInv i) x :=
    (C.smooth_gaugeInv.smooth i).differentiable (by simp) x
  have dΦ : DifferentiableAt ℝ (C.gauge i) x := (C.smooth_gauge.smooth i).differentiable (by simp) x
  have df : DifferentiableAt ℝ f x := dΨ.clm_apply hq
  have e : q i = fun y => C.gauge i y (f y) := funext fun y => (C.gauge_gaugeInv i y (q i y)).symm
  have h1 : ∀ v, fderiv ℝ (q i) x v = C.gauge i x (fderiv ℝ f x v) + fderiv ℝ (C.gauge i) x v (f x) :=
    fun v => by
      conv_lhs => rw [e]
      rw [fderiv_clm_apply dΦ df]
      simp
  have h2 : q i x = C.gauge i x (f x) := congrFun e x
  rw [op, h1, h1, h2]
  have h3 : C.gaugeInv i x (C.gauge i x (f x)) = f x := C.gaugeInv_gauge i x _
  rw [h3, dbarC, zero]
  simp only [map_add, map_smul, C.JJ_gauge, add_apply, smul_apply, ContinuousLinearMap.comp_apply]
  module

end LinCoeff

/-! ## 3. Necks -/

variable (ι E) in
/-- **The coefficients of the linearized operator on a family of necks**, with the bounds
`e^{-ρ|s|} + e^{-ρ|R - s|}`. -/
structure NeckCoeff where
  /-- The cut-off function (2.1). -/
  β : ℝ → ℝ
  isCutoff : IsCutoff β
  /-- The exchange of the two ends. -/
  inv : ι → ι
  inv_inv : ∀ i, inv (inv i) = i
  /-- The length. -/
  R : ι → ℝ
  /-- The twist. -/
  ϑ : ι → ℝ
  R_le : ∀ i, 8 ≤ R i
  R_inv : ∀ i, R (inv i) = R i
  ϑ_inv : ∀ i, ϑ (inv i) = ϑ i
  /-- The rate. -/
  ρ : ℝ
  ρ_pos : 0 < ρ
  /-- The coefficients. -/
  co : LinCoeff E (neckWt ρ R)
  JJ_refl : ∀ i x, co.JJ (inv i) ((R i, ϑ i) - x) = co.JJ i x
  N_refl : ∀ i x, co.N (inv i) ((R i, ϑ i) - x) = -co.N i x

namespace NeckCoeff

variable (C : NeckCoeff E ι)

lemma gauge_refl (i : ι) (x : ℝ × ℝ) :
    C.co.gauge (C.inv i) ((C.R i, C.ϑ i) - x) = C.co.gauge i x := by
  rw [LinCoeff.gauge, C.JJ_refl]; rfl

lemma zero_refl (i : ι) (x : ℝ × ℝ) :
    C.co.zero (C.inv i) ((C.R i, C.ϑ i) - x) = -C.co.zero i x := by
  have h1 : C.co.gauge (C.inv i) = fun y => C.co.gauge i ((C.R i, C.ϑ i) - y) := funext fun y => by
    rw [← C.gauge_refl i, sub_sub_cancel]
  have h2 : ∀ v, fderiv ℝ (C.co.gauge (C.inv i)) ((C.R i, C.ϑ i) - x) v =
      -fderiv ℝ (C.co.gauge i) x v := fun v => by
    rw [h1, fderiv_comp_reflect, sub_sub_cancel]
  rw [LinCoeff.zero, LinCoeff.zero, h2, h2, C.gauge_refl, C.JJ_refl, C.N_refl,
    ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg]
  module

/-- **The data of the parametrix**, with the gauge `½ (1 - 𝒥 J₀)`. -/
def data : NeckData E ι where
  J := C.co.J₀
  J_sq := C.co.J₀_sq
  β := C.β
  isCutoff := C.isCutoff
  inv := C.inv
  inv_inv := C.inv_inv
  R := C.R
  ϑ := C.ϑ
  R_le := C.R_le
  R_inv := C.R_inv
  ϑ_inv := C.ϑ_inv
  Φ := C.co.gauge
  Ψ := C.co.gaugeInv
  B := C.co.zero
  Φ_Ψ := C.co.gauge_gaugeInv
  Ψ_Φ := C.co.gaugeInv_gauge
  ρ := C.ρ
  ρ_pos := C.ρ_pos
  A i := (1 / 2 : ℝ) • (1 - (C.co.J₁ i).comp C.co.J₀)
  A_le := by
    obtain ⟨B, hB⟩ := C.co.J₁_le
    refine ⟨1 / 2 * (‖(1 : E →L[ℝ] E)‖ + B * ‖C.co.J₀‖), fun i => ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add_right ?_ _)) (by norm_num)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hB i) (norm_nonneg _))
  smooth_Φ := C.co.smooth_gauge_sub
  smooth_Ψ := C.co.smooth_gaugeInv
  smooth_B := C.co.smooth_zero
  Φ_refl := C.gauge_refl
  Ψ_refl i x := by rw [LinCoeff.gaugeInv, C.gauge_refl]; rfl
  B_refl := C.zero_refl

/-- **The operator** `L = ½ (∂_s + 𝒥 ∂_t) + N`. -/
theorem lin_eq {q : ι → ℝ × ℝ → E} {i : ι} {x : ℝ × ℝ} (hq : DifferentiableAt ℝ (q i) x) :
    C.data.lin q i x = C.co.op q i x := C.co.op_eq hq

end NeckCoeff

/-! ## 4. The ends without gluing -/

namespace LinCoeff

variable {ρ : ℝ} (C : LinCoeff E fun (_ : ι) x => wt (-ρ) x) {k : ℕ} {δ δ' : ℝ}
  {ξ h : ι → ℝ × ℝ → E}

/-- **The parametrix at an end which is not glued.** -/
def par (ξ : ι → ℝ × ℝ → E) : ι → ℝ × ℝ → E := fun i x =>
  C.gauge i x ((dbarSol C.J₀ fun y => C.gaugeInv i y (ξ i y)).2 x)

lemma uni_gaugeInv (hδ : 0 ≤ δ) (hξ : UniCyl k δ ξ) :
    UniCyl k δ fun i y => C.gaugeInv i y (ξ i y) :=
  hξ.mul hδ C.smooth_gaugeInv (fun _ _ => zero_le_one) (K := 1) fun _ _ => le_rfl

/-- The solution at the end is bounded for `s ≥ 1`. -/
lemma uniHalf_sol {G : ι → ℝ × ℝ → E} (h0 : 0 < δ) (h1 : δ < 2 * π) (hk : 2 ≤ k)
    (hG : UniCyl k δ G) : UniHalf (k + 1) δ fun i => (dbarSol C.J₀ (G i)).2 :=
  ((hG.dbarSol C.J₀_sq h0 h1 hk).2.toHalf h0.le).congr fun i x hx => by
    rw [Neck.isCutoff_stdCutoff.zero_of_ge hx]; simp

lemma _root_.GWMemoir.General.UniHalf.mul {q : ι → ℝ × ℝ → E} (hq : UniHalf k δ q) {r : ℝ}
    (hδ' : 0 ≤ δ') (hd : δ' ≤ δ + r) {B : ι → ℝ × ℝ → E →L[ℝ] E}
    (hB : UniSmooth (fun _ x => wt (-r) x) B) : UniHalf k δ' fun i x => B i x (q i x) :=
  fun A hA => ((hq A hA).mul hδ' hB (fun _ _ => (wt_pos _ _).le) (K := 1) fun i x => by
    rw [one_mul, wt, wt, wt, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [abs_nonneg x.1])).congr fun i x => map_smul _ _ _

lemma _root_.GWMemoir.General.UniHalf.mul_one {q : ι → ℝ × ℝ → E} (hq : UniHalf k δ q)
    (hδ : 0 ≤ δ) {B : ι → ℝ × ℝ → E →L[ℝ] E} (hB : UniSmooth (fun _ _ => 1) B) :
    UniHalf k δ fun i x => B i x (q i x) :=
  hq.mul (r := 0) hδ (by simp) (hB.mono (fun _ _ => zero_le_one) (K := 1) fun i x => by simp [wt])

/-- **The parametrix is bounded.** -/
theorem par_bound (h0 : 0 < δ) (h1 : δ < 2 * π) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) :
    UniHalf (k + 1) δ (C.par ξ) :=
  (C.uniHalf_sol h0 h1 hk (C.uni_gaugeInv h0.le hξ)).mul_one h0.le C.smooth_gauge

lemma differentiable_par (h0 : 0 < δ) (h1 : δ < 2 * π) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (i : ι) :
    Differentiable ℝ (C.par ξ i) :=
  ((C.smooth_gauge.smooth i).differentiable (by simp)).clm_apply
    (dbarSol_spec C.J₀_sq h0 h1 hk ((C.uni_gaugeInv h0.le hξ).member i)).2.differentiable

theorem op_par (h0 : 0 < δ) (h1 : δ < 2 * π) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ) (i : ι) (x : ℝ × ℝ) :
    C.op (C.par ξ) i x = ξ i x +
      C.zero i x ((dbarSol C.J₀ fun y => C.gaugeInv i y (ξ i y)).2 x) := by
  rw [← C.op_eq (C.differentiable_par h0 h1 hk hξ i x)]
  have e : (fun y => C.gaugeInv i y (C.par ξ i y)) =
      (dbarSol C.J₀ fun y => C.gaugeInv i y (ξ i y)).2 := funext fun y => C.gaugeInv_gauge i y _
  have h2 := (dbarSol_spec C.J₀_sq h0 h1 hk ((C.uni_gaugeInv h0.le hξ).member i)).2.choose_spec.2.2.2 x
  rw [show C.gaugeInv i x (C.par ξ i x) = _ from congrFun e x, e, h2, C.gauge_gaugeInv]

/-- **The right remainder gains a derivative and the weight** `ρ`. -/
theorem right_bound (h0 : 0 < δ) (h1 : δ < 2 * π) (hk : 2 ≤ k) (hξ : UniCyl k δ ξ)
    (h0' : 0 ≤ δ') (hd : δ' ≤ δ + ρ) :
    UniHalf (k + 1) δ' fun i x => C.op (C.par ξ) i x - ξ i x :=
  ((C.uniHalf_sol h0 h1 hk (C.uni_gaugeInv h0.le hξ)).mul h0' hd C.smooth_zero).congr
    fun i x _ => by rw [C.op_par h0 h1 hk hξ, add_sub_cancel_left]

/-- Smooth functions with bounds `e^{-ρ|s|}`. -/
lemma _root_.GWMemoir.General.UniSmooth.toCyl_wt {A : ι → ℝ × ℝ → E} {r : ℝ} (hδ : 0 ≤ δ)
    (hr : δ < r) (hA : UniSmooth (fun _ x => wt (-r) x) A) : UniCyl k δ A := by
  have hL := memLp_wt_neg (δ := r - δ) (by linarith)
  have e : ∀ x, wt δ x * wt (-r) x = wt (-(r - δ)) x := fun x => by
    rw [wt, wt, wt, ← Real.exp_add]; congr 1; ring
  refine UniCyl.of_smooth hδ (fun _ _ => (wt_pos _ _).le)
    (C := (eLpNorm (wt (-(r - δ))) 2 cyl).toReal) (fun _ => ?_) hA
  simp only [e]
  exact ⟨hL, (ENNReal.ofReal_toReal hL.eLpNorm_ne_top).ge⟩

/-- The operator on the constants `κ c₀`. -/
lemma uni_op_const (h0' : 0 ≤ δ') (hρ : δ' < ρ) {c₀ : ι → E} {B : ℝ} (hB : ∀ i, ‖c₀ i‖ ≤ B) :
    UniCyl k δ' (C.op fun i x => capCut x.1 • c₀ i) := by
  have hρ0 : 0 ≤ ρ := h0'.trans hρ.le
  have u1 : UniSmooth (fun (_ : ι) x => (Icc (2 : ℝ) 3).indicator (fun _ => (1 : ℝ)) (x.1 - 0))
      fun _ (x : ℝ × ℝ) => deriv capCut (x.1 - 0) := by
    have hd : ∀ {s c : ℝ} {S : Set ℝ}, IsOpen S → s ∈ S → (∀ r ∈ S, capCut r = c) →
        deriv capCut s = 0 := fun {s c S} hS hs h => by
      rw [Filter.EventuallyEq.deriv_eq (f := fun _ => c) (Filter.eventually_of_mem (hS.mem_nhds hs) h)]
      exact deriv_const _ _
    have hlt : ∀ s < 2, deriv capCut s = 0 := fun s hs =>
      hd isOpen_Iio hs fun r hr => capCut_zero (le_of_lt hr)
    have hgt : ∀ s, 3 < s → deriv capCut s = 0 := fun s hs =>
      hd isOpen_Ioi hs fun r hr => capCut_one (le_of_lt hr)
    refine uniSmooth_cut (contDiff_infty_iff_deriv.1 contDiff_capCut).2 isClosed_Icc
      (fun s hs => ?_) (a₁ := 1) (a₂ := 4) (c₁ := 0) (c₂ := 0) (fun s hs => hlt s (by linarith))
      (fun s hs => hgt s (by linarith)) fun _ => 0
    rcases lt_or_ge s 2 with h | h
    · exact hlt s h
    · exact hgt s (by by_contra h'; exact hs ⟨h, not_lt.1 h'⟩)
  have u2 : UniSmooth (fun (_ : ι) x => wt (-ρ) x) fun i x => deriv capCut x.1 • c₀ i := by
    simp only [sub_zero] at u1
    refine (u1.smul_const (fun _ _ => indicator_one_nonneg _ _) hB).mono
      (fun _ _ => indicator_one_nonneg _ _) (K := Real.exp (3 * ρ)) fun i x => ?_
    by_cases hx : x.1 ∈ Icc (2 : ℝ) 3
    · rw [indicator_of_mem hx, wt, ← Real.exp_add]
      refine Real.one_le_exp ?_
      rw [abs_of_nonneg (by linarith [hx.1])]
      nlinarith [hx.2]
    · rw [indicator_of_notMem hx]
      exact mul_nonneg (Real.exp_pos _).le (wt_pos _ _).le
  have u3 : UniSmooth (fun (_ : ι) x => wt (-ρ) x) fun i x => C.N i x (capCut x.1 • c₀ i) :=
    C.smooth_N.apply_one (fun _ _ => (wt_pos _ _).le)
      (uniSmooth_capCut.smul_const (fun _ _ => zero_le_one) hB)
  refine (UniSmooth.toCyl_wt h0' hρ ((u2.clm ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E)).add
    u3)).congr fun i x => ?_
  have h3 : HasFDerivAt (fun y : ℝ × ℝ => capCut y.1 • c₀ i)
      (((deriv capCut x.1) • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (c₀ i)) x := by
    have h4 : HasDerivAt capCut (deriv capCut x.1) x.1 :=
      (contDiff_capCut.differentiable (by simp) _).hasDerivAt
    exact (h4.comp_hasFDerivAt x hasFDerivAt_fst).smul_const (c₀ i)
  rw [op, h3.fderiv]
  simp [smul_comm (deriv capCut x.1) (2 : ℝ)⁻¹]

/-- **The left remainder**: `par (L h) - h + κ c₀` is bounded in `H^{k+2,δ'}` for `δ' < min(ρ, 2π)`, if
`h - κ c₀` is bounded in `H^{k+1,δ}`. -/
theorem left_bound (hk : 2 ≤ k) (h0 : 0 < δ) (h1 : δ < 2 * π) (h0' : 0 < δ') (h1' : δ' < 2 * π)
    (hρ : δ' < ρ) {c₀ : ι → E}
    (hh : UniCyl (k + 1) δ fun i x => h i x - capCut x.1 • c₀ i) {B : ℝ} (hB : ∀ i, ‖c₀ i‖ ≤ B) :
    UniHalf (k + 2) δ' fun i x => C.par (C.op h) i x - h i x + capCut x.1 • c₀ i := by
  set η : ι → ℝ × ℝ → E := fun i x => h i x - capCut x.1 • c₀ i with hη
  set z₁ : ι → ℝ × ℝ → E := fun i x => C.gaugeInv i x (C.zero i x (C.gaugeInv i x (η i x))) with hz₁
  set z₂ : ι → ℝ × ℝ → E := fun i x =>
    C.gaugeInv i x (C.op (fun i x => capCut x.1 • c₀ i) i x) with hz₂
  have b₁ : UniCyl (k + 1) δ' z₁ := C.uni_gaugeInv h0'.le ((C.uni_gaugeInv h0.le hh).mul h0'.le
    C.smooth_zero (fun _ _ => (wt_pos _ _).le) (K := 1) fun i x => by
      rw [one_mul, wt, wt, wt, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith [abs_nonneg x.1]))
  have b₂ : UniCyl (k + 1) δ' z₂ := C.uni_gaugeInv h0'.le (C.uni_op_const h0'.le hρ hB)
  have s₁ := fun i => (dbarSol_spec C.J₀_sq h0' h1' (by omega) (b₁.member i)).2
  have s₂ := fun i => (dbarSol_spec C.J₀_sq h0' h1' (by omega) (b₂.member i)).2
  have dη : ∀ i, Differentiable ℝ (η i) := fun i =>
    ((hh.member i).contDiff_one (by omega)).differentiable (by simp)
  have dκ : ∀ i, Differentiable ℝ fun x : ℝ × ℝ => capCut x.1 • c₀ i := fun i =>
    ((contDiff_capCut.comp contDiff_fst).smul contDiff_const).differentiable (by simp)
  have s₀ : ∀ i, IsDbarSol C.J₀ (fun x => dbarC C.J₀ (fun y => C.gaugeInv i y (η i y)) x)
      (0, fun y => C.gaugeInv i y (η i y)) := fun i => by
    refine ⟨δ, h0, h1, ?_, fun p => rfl⟩
    have := ((C.uni_gaugeInv h0.le hh).member i).mono (show 3 ≤ k + 1 by omega) h0.le le_rfl
    simpa [AsymClass] using this
  have e : ∀ i, (fun x => C.gaugeInv i x (C.op h i x)) = fun x =>
      dbarC C.J₀ (fun y => C.gaugeInv i y (η i y)) x + z₁ i x + z₂ i x := fun i => funext fun x => by
    have e1 : C.op h i x = C.op η i x + C.op (fun i x => capCut x.1 • c₀ i) i x := by
      have e2 : h i = fun y => η i y + capCut y.1 • c₀ i := funext fun y => (sub_add_cancel _ _).symm
      have e3 : fderiv ℝ (h i) x = fderiv ℝ (η i) x +
          fderiv ℝ (fun y : ℝ × ℝ => capCut y.1 • c₀ i) x := by
        conv_lhs => rw [e2]
        exact fderiv_fun_add (dη i x) (dκ i x)
      rw [op, op, op, e3, show h i x = η i x + capCut x.1 • c₀ i from congrFun e2 x]
      simp only [add_apply, map_add]
      module
    rw [e1, map_add, ← C.op_eq (dη i x), map_add, C.gaugeInv_gauge]
  have key : ∀ i x, C.par (C.op h) i x - h i x + capCut x.1 • c₀ i =
      C.gauge i x ((dbarSol C.J₀ (z₁ i)).2 x + (dbarSol C.J₀ (z₂ i)).2 x) := fun i x => by
    have h5 := (((s₀ i).add (s₁ i)).add (s₂ i)).eq C.J₀_sq
    rw [par, e i, h5]
    simp only [Prod.snd_add, Pi.add_apply, map_add, C.gauge_gaugeInv, hη]
    abel
  refine UniHalf.congr (((C.uniHalf_sol h0' h1' (by omega) b₁).add
    (C.uniHalf_sol h0' h1' (by omega) b₂)).mul_one h0'.le C.smooth_gauge) fun i x _ => (key i x).symm

end LinCoeff

end GWMemoir.General
