import SFT.Orientation.ConstNeck

/-!
# Mean values over loops in the middle of a neck

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4: the anti-gluing uses the mean value of the two maps in the middle of the neck. Here the mean value has its values in the kernel of the asymptotic operator.

* `avgL`: the mean value `λ(u) = (∫ w)⁻¹ ∫ w(s) P(u(s, ·)) ds`, `P` the `L²`-projection onto `ker A`, `w ≥ 0` a function with support in `[-1, 1]`.
* **`isAverage_avgL`**: this is an average in the sense of `IsAverage`; so the hypothesis is satisfied for every asymptotic operator.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology RealInnerProductSpace unitInterval
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg SFT.Fredholm
open Polyfold.ZhouLine (IsTest1)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

universe v
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {n : ℕ} {b : OrthonormalBasis (Fin n) ℝ V} {J : ComplexStr V} {S : C(S¹, V →L[ℝ] V)}
variable {k m : ℕ} {δ : ℝ} {hδ : 0 ≤ δ} (hs : IsLoopSmooth S)

/-- The weight function: `1` for `|s| ≤ 1/4`, `0` for `|s| > 3/4`. -/
def wA (s : ℝ) : ℝ := psi (4 * s)

theorem wA_nonneg (s : ℝ) : 0 ≤ wA s := mul_nonneg (isCutoff_stdCutoff.mem _).1 (isCutoff_stdCutoff.mem _).1
theorem wA_zero {s : ℝ} (h : 1 < |s|) : wA s = 0 := psi_zero _ (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith)
theorem wA_one : wA 0 = 1 := by rw [wA, mul_zero]; exact psi_one (by simp)
theorem test_wA : IsTest1 wA := isTest1_of (test_psi.smooth.comp (contDiff_const.mul contDiff_id)) fun _ => wA_zero

theorem wA_mul {χ : ℝ → ℝ} (h : ∀ s, |s| ≤ 1 → χ s = 1) (s : ℝ) : wA s * χ s = wA s := by
  rcases le_or_gt |s| 1 with h' | h'
  · rw [h s h', mul_one]
  · rw [wA_zero h', zero_mul]

theorem wA_integral_pos {χ : ℝ → ℝ} (hχ : Continuous χ) (h : ∀ s, |s| ≤ 1 → 0 < χ s) : 0 < ∫ s, wA s * χ s := by
  have hc : HasCompactSupport fun s => wA s * χ s := HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun s hs => by
    rw [wA_zero (not_le.1 fun h' => hs (abs_le.1 h')), zero_mul]
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (test_wA.smooth.continuous.mul hχ) hc (fun s => ?_) (x := 0) ?_
  · rcases le_or_gt |s| 1 with h' | h'
    · exact mul_nonneg (wA_nonneg s) (h s h').le
    · change 0 ≤ wA s * χ s; rw [wA_zero h', zero_mul]
  · rw [wA_one, one_mul]; exact (h 0 (by simp)).ne'

/-- The mean value of a function. -/
def muA (χ : ℝ → ℝ) : ℝ := (∫ s, wA s)⁻¹ * ∫ s, wA s * χ s

theorem integral_wA_pos : 0 < ∫ s, wA s := by
  have := wA_integral_pos (χ := fun _ => 1) continuous_const fun _ _ => one_pos
  simpa using this

/-- The `L²`-product of two kernel loops. -/
def gA (b : OrthonormalBasis (Fin n) ℝ V) (a a' : kerLoops J S) : ℝ := ∑ i, ∫ t in Ioc (0 : ℝ) 1, ⟪b i, a.1 (t : S¹)⟫ * ⟪b i, a'.1 (t : S¹)⟫

theorem gA_self {a : kerLoops J S} (h : gA b a a = 0) : a = 0 := by
  have hc : ∀ i, Continuous fun t : ℝ => ⟪b i, a.1 (t : S¹)⟫ := fun i => continuous_const.inner (a.1.continuous.comp (AddCircle.continuous_mk' 1))
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => integral_nonneg fun t => mul_self_nonneg _).1 h
  have h2 : ∀ i, ∀ t ∈ Ioc (0 : ℝ) 1, ⟪b i, a.1 (t : S¹)⟫ = 0 := fun i t ht => by
    have h3 := (integral_eq_zero_iff_of_nonneg (fun t => mul_self_nonneg _) (((hc i).mul (hc i)).integrableOn_Ioc)).1 (h1 i (Finset.mem_univ i))
    have h4 := Measure.eqOn_Ioc_of_ae_eq (μ := volume) h3 ((hc i).mul (hc i)).continuousOn continuousOn_const ht
    exact mul_self_eq_zero.1 h4
  refine Subtype.ext (ContinuousMap.ext fun t => ?_)
  obtain ⟨t', ht', rfl⟩ : ∃ t' ∈ Ioc (0 : ℝ) 1, (t' : S¹) = t := AddCircle.eq_coe_Ioc t
  refine b.repr.injective (PiLp.ext fun i => ?_)
  rw [b.repr_apply_apply, b.repr_apply_apply, h2 i t' ht']; exact (inner_zero_right _).symm

variable (b J m hδ) in
/-- `u ↦ (a ↦ ∑_i ∫ w a_i u_i)`. -/
def lA [FiniteDimensional ℝ (kerLoops J S)] (hs : IsLoopSmooth S) : (Fin n → H m hδ) →ₗ[ℝ] Module.Dual ℝ (kerLoops J S) where
  toFun u := ∑ i, ((innerSL ℝ (valCLM m hδ (u i))).toLinearMap ∘ₗ (valCLM m hδ).toLinearMap ∘ₗ LinearMap.proj i ∘ₗ cutL b J m hδ hs test_wA)
  map_add' u v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => LinearMap.ext fun a => by simp
  map_smul' c u := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => LinearMap.ext fun a => by simp

variable [FiniteDimensional ℝ (kerLoops J S)]

theorem lA_apply (u : Fin n → H m hδ) (a : kerLoops J S) : lA b J m hδ hs u a = ∑ i, ∫ x, (wA x.1 * lp b a i x) * ev u i x ∂cyl := by
  change (∑ i, _ : Module.Dual ℝ (kerLoops J S)) a = _
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ⟪valCLM m hδ (u i), valCLM m hδ (cutL b J m hδ hs test_wA a i)⟫ = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ev_cutL (b := b) (m := m) (hδ := hδ) hs test_wA a i] with x hx
  change ev (cutL b J m hδ hs test_wA a) i x * ev u i x = _
  rw [hx]

theorem lA_cutL {χ : ℝ → ℝ} (hχ : IsTest1 χ) (a a' : kerLoops J S) : lA b J m hδ hs (cutL b J m hδ hs hχ a) a' = (∫ s, wA s * χ s) * gA b a a' := by
  rw [lA_apply, gA, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := volume.restrict (Ioc (0 : ℝ) 1)) (fun s => wA s * χ s) fun t => ⟪b i, a.1 (t : S¹)⟫ * ⟪b i, a'.1 (t : S¹)⟫
  rw [← h1]
  refine integral_congr_ae ?_
  filter_upwards [ev_cutL (b := b) (m := m) (hδ := hδ) hs hχ a i] with x hx
  rw [hx]; simp only [lp]; ring

/-- `a ↦ (a' ↦ ∫ w ⟨a, a'⟩)`. -/
def gE (b : OrthonormalBasis (Fin n) ℝ V) (m : ℕ) (hδ : 0 ≤ δ) (hs : IsLoopSmooth S) : kerLoops J S →ₗ[ℝ] Module.Dual ℝ (kerLoops J S) := lA b J m hδ hs ∘ₗ cutL b J m hδ hs test_Psi

theorem gE_injective : Function.Injective (gE (J := J) b m hδ hs) := (injective_iff_map_eq_zero _).2 fun a ha => by
  have h1 : lA b J m hδ hs (cutL b J m hδ hs test_Psi a) a = 0 := LinearMap.congr_fun ha a
  rw [lA_cutL, mul_eq_zero] at h1
  exact gA_self (h1.resolve_left (wA_integral_pos test_Psi.smooth.continuous fun s h => by rw [Psi_one (by linarith)]; exact one_pos).ne')

/-- `gE` as an isomorphism. -/
def gI (b : OrthonormalBasis (Fin n) ℝ V) (m : ℕ) (hδ : 0 ≤ δ) (hs : IsLoopSmooth S) : kerLoops J S ≃ₗ[ℝ] Module.Dual ℝ (kerLoops J S) := LinearEquiv.ofInjectiveOfFinrankEq (gE b m hδ hs) (gE_injective hs) (Subspace.dual_finrank_eq).symm

theorem gI_apply (a a' : kerLoops J S) : gI b m hδ hs a a' = (∫ s, wA s) * gA b a a' := by
  have h1 : gI b m hδ hs a = gE b m hδ hs a := rfl
  have h2 : (fun s => wA s * Psi s) = wA := funext (wA_mul fun s h => Psi_one (by linarith))
  rw [h1]
  refine (lA_cutL hs test_Psi a a').trans ?_
  rw [h2]

/-- `u ↦ ∑_i ∫ w a_i u_i` as a continuous map. -/
def lC (m : ℕ) (hδ : 0 ≤ δ) (b : OrthonormalBasis (Fin n) ℝ V) (hs : IsLoopSmooth S) (a : kerLoops J S) : (Fin n → H m hδ) →L[ℝ] ℝ :=
  ∑ i, innerSL ℝ (valCLM m hδ (cutL b J m hδ hs test_wA a i)) ∘L valCLM m hδ ∘L ContinuousLinearMap.proj i

theorem lC_apply (a : kerLoops J S) (u : Fin n → H m hδ) : lC m hδ b hs a u = lA b J m hδ hs u a := by
  change (∑ i, _ : (Fin n → H m hδ) →L[ℝ] ℝ) u = (∑ i, _ : Module.Dual ℝ (kerLoops J S)) a
  rw [LinearMap.sum_apply, _root_.sum_apply]
  exact Finset.sum_congr rfl fun i _ => real_inner_comm (valCLM m hδ (u i)) (valCLM m hδ (cutL b J m hδ hs test_wA a i))

/-- **The mean value over loops with `|s| ≤ 1`**, with values in `ker A`. -/
def avgL (b : OrthonormalBasis (Fin n) ℝ V) (m : ℕ) (hδ : 0 ≤ δ) (hs : IsLoopSmooth S) : (Fin n → H m hδ) →L[ℝ] kerLoops J S :=
  ∑ j, (lC m hδ b hs (finBasis ℝ (kerLoops J S) j)).smulRight ((gI b m hδ hs).symm ((finBasis ℝ (kerLoops J S)).coord j))

theorem gI_avgL (u : Fin n → H m hδ) : gI b m hδ hs (avgL b m hδ hs u) = lA b J m hδ hs u := by
  have h1 : avgL (J := J) b m hδ hs u = ∑ j, lC m hδ b hs (finBasis ℝ (kerLoops J S) j) u • (gI b m hδ hs).symm ((finBasis ℝ (kerLoops J S)).coord j) := by
    rw [avgL, _root_.sum_apply]; rfl
  rw [h1, map_sum]
  refine (finBasis ℝ (kerLoops J S)).ext fun i => ?_
  rw [LinearMap.sum_apply, Finset.sum_eq_single i]
  · rw [map_smul, LinearEquiv.apply_symm_apply, LinearMap.smul_apply, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one, lC_apply]
  · intro j _ hj
    rw [map_smul, LinearEquiv.apply_symm_apply, LinearMap.smul_apply, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_of_ne hj, smul_zero]
  · exact fun h => (h (Finset.mem_univ i)).elim

/-- **The mean value is an average** in the sense of `IsAverage`. -/
theorem isAverage_avgL : IsAverage (b := b) (J := J) (hδ := hδ) hs (avgL b m hδ hs) muA where
  cut {χ} hχ a := (gI b m hδ hs).injective (LinearMap.ext fun a' => by
    rw [gI_avgL, lA_cutL, map_smul, LinearMap.smul_apply, gI_apply, muA, smul_eq_mul]
    have := (integral_wA_pos).ne'
    field_simp)
  pos hχ h := mul_pos (inv_pos.2 integral_wA_pos) (wA_integral_pos hχ.smooth.continuous h)
  one {χ} _ h := by
    rw [muA, show (fun s => wA s * χ s) = wA from funext (wA_mul h)]
    exact inv_mul_cancel₀ integral_wA_pos.ne'
  loc {f} hf h u := (gI b m hδ hs).injective (LinearMap.ext fun a => by
    rw [gI_avgL, gI_avgL, lA_apply, lA_apply]
    refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
    filter_upwards [ev_cutN hf u i] with x hx
    rw [hx]; linear_combination (lp b a i x * ev u i x) * wA_mul h x.1)

end SFT.Orientation
