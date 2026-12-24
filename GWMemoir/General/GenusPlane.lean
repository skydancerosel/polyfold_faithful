import GWMemoir.General.GenusPeriods
import GWMemoir.NcAnyCompC1

/-!
# The compactly supported Poincaré lemma in the plane

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §1.1 and §2.1; used for the first and second cohomology of the closed surfaces, on which
the genus and the arithmetic genus depend.

* `planeBox c r`: the closed square with centre `c` and side `2r`.
* **`exists_compact_primitive`**: a smooth function `s` on the plane which vanishes off a square and
  has the integral `0` is `∂₀ L₁ - ∂₁ L₀` for a smooth `1`-form `L` which vanishes off the square.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory intervalIntegral

noncomputable section

namespace GWMemoir.General

/-- A smooth function on the line with integral `1` over `[-r, r]` which vanishes off `[-r, r]`. -/
lemma exists_unit_bump {r : ℝ} (hr : 0 < r) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x, x ∉ Ioo (-r) r → φ x = 0) ∧ ∫ x in (-r)..r, φ x = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨r / 2, r, by linarith, by linarith⟩
  refine ⟨b.normed volume, b.contDiff_normed, fun x hx => ?_, ?_⟩
  · have h1 : x ∉ support (b.normed volume) := by
      rw [b.support_normed_eq, Real.ball_eq_Ioo]; simpa using hx
    exact notMem_support.1 h1
  · have h1 := b.integral_normed (μ := volume)
    rw [integral_of_le (by linarith), ← h1]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have h2 : x ∉ support (b.normed volume) := by
      rw [b.support_normed_eq, Real.ball_eq_Ioo]
      exact fun h => hx ⟨by linarith [h.1], by linarith [h.2]⟩
    exact notMem_support.1 h2

/-- The primitive in the first variable is smooth. -/
lemma contDiff_primitive {h : ℝ × ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (a : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => ∫ t in a..p.1, h (t, p.2) := by
  have e : (fun p : ℝ × ℝ => ∫ t in a..p.1, h (t, p.2)) = fun p =>
      (p.1 - a) * ∫ s in (0 : ℝ)..1, h (a + s * (p.1 - a), p.2) := by
    funext p
    have := intervalIntegral.smul_integral_comp_add_mul (fun t => h (t, p.2)) (p.1 - a) a
      (a := 0) (b := 1)
    simp only [mul_zero, add_zero, mul_one, smul_eq_mul, add_sub_cancel] at this
    rw [← this]
    simp only [mul_comm]
  rw [e]
  refine (contDiff_fst.sub contDiff_const).mul ?_
  exact NcAny.contDiff_integral01_infty (f := fun (p : ℝ × ℝ) s => h (a + s * (p.1 - a), p.2))
    (hh.comp (g := h) (f := fun q : (ℝ × ℝ) × ℝ => (a + q.2 * (q.1.1 - a), q.1.2)) (by fun_prop))

/-- A primitive of a function on the line which vanishes off `(-r, r)` and has integral `0`. -/
lemma primitive_eq_zero {k : ℝ → ℝ} (hk : Continuous k) {r : ℝ} (hk0 : ∀ x, ¬ |x| < r → k x = 0)
    (hk1 : ∫ x in (-r)..r, k x = 0) {x : ℝ} (hx : ¬ |x| < r) : ∫ t in (-r)..x, k t = 0 := by
  have h0 : ∀ a b : ℝ, (∀ t ∈ uIoc a b, ¬ |t| < r) → ∫ t in a..b, k t = 0 := fun a b h => by
    have h4 : ∫ t in a..b, k t = ∫ t in a..b, (0 : ℝ) :=
      integral_congr_ae (ae_of_all _ fun t ht => hk0 t (h t ht))
    rw [h4]; simp
  by_cases h1 : x < r
  · have h2 : x ≤ -r := by
      by_contra h3; exact hx (abs_lt.2 ⟨not_le.1 h3, h1⟩)
    refine h0 _ _ fun t ht h5 => ?_
    rw [uIoc_of_ge h2] at ht
    linarith [(abs_lt.1 h5).1, ht.2]
  · push Not at h1
    rw [← integral_add_adjacent_intervals (hk.intervalIntegrable (-r) r)
      (hk.intervalIntegrable r x), hk1, zero_add]
    refine h0 _ _ fun t ht h5 => ?_
    rw [uIoc_of_le h1] at ht
    linarith [(abs_lt.1 h5).2, ht.1]

/-- **The compactly supported Poincaré lemma in the plane**, in coordinates. -/
theorem exists_compact_primitive_prod {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {r : ℝ} (hr : 0 < r)
    (h0 : ∀ p : ℝ × ℝ, ¬ (|p.1| < r ∧ |p.2| < r) → f p = 0)
    (hI : ∫ y in (-r)..r, ∫ x in (-r)..r, f (x, y) = 0) :
    ∃ P R : ℝ × ℝ → ℝ, ContDiff ℝ ∞ P ∧ ContDiff ℝ ∞ R ∧
      (∀ p : ℝ × ℝ, ¬ (|p.1| < r ∧ |p.2| < r) → P p = 0 ∧ R p = 0) ∧
      ∀ p, fderiv ℝ P p (1, 0) - fderiv ℝ R p (0, 1) = f p := by
  obtain ⟨φ, hφ, hφ0, hφ1⟩ := exists_unit_bump hr
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => ∫ t in (-r)..p.1, f (t, p.2) := contDiff_primitive hf _
  let g : ℝ → ℝ := fun y => ∫ x in (-r)..r, f (x, y)
  have hg : ContDiff ℝ ∞ g :=
    hc.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun y : ℝ => (r, y))
  have hg0 : ∀ y, ¬ |y| < r → g y = 0 := fun y hy => by
    refine (integral_congr fun x _ => h0 (x, y) fun h => hy h.2).trans ?_
    simp
  let h : ℝ × ℝ → ℝ := fun p => f p - φ p.1 * g p.2
  have hh : ContDiff ℝ ∞ h := hf.sub ((hφ.comp contDiff_fst).mul (hg.comp contDiff_snd))
  have hφ0' : ∀ x, ¬ |x| < r → φ x = 0 := fun x hx => hφ0 x fun h2 => hx (abs_lt.2 h2)
  have hh0 : ∀ p : ℝ × ℝ, ¬ (|p.1| < r ∧ |p.2| < r) → h p = 0 := fun p hp => by
    simp only [h, h0 p hp, zero_sub, neg_eq_zero]
    by_cases h1 : |p.1| < r
    · rw [hg0 _ fun h2 => hp ⟨h1, h2⟩, mul_zero]
    · rw [hφ0' _ h1, zero_mul]
  let P : ℝ × ℝ → ℝ := fun p => ∫ t in (-r)..p.1, h (t, p.2)
  let G : ℝ → ℝ := fun y => ∫ t in (-r)..y, g t
  have hG : ContDiff ℝ ∞ G := (contDiff_primitive (h := fun p => g p.1) (hg.comp contDiff_fst)
    (-r)).comp (contDiff_id.prodMk contDiff_const : ContDiff ℝ ∞ fun y : ℝ => (y, (0 : ℝ)))
  let R : ℝ × ℝ → ℝ := fun p => -(φ p.1 * G p.2)
  have hP : ContDiff ℝ ∞ P := contDiff_primitive hh _
  have hR : ContDiff ℝ ∞ R := ((hφ.comp contDiff_fst).mul (hG.comp contDiff_snd)).neg
  have hslice : ∀ y : ℝ, Continuous fun t => h (t, y) := fun y =>
    hh.continuous.comp (by fun_prop)
  refine ⟨P, R, hP, hR, fun p hp => ⟨?_, ?_⟩, fun p => ?_⟩
  · by_cases h2 : |p.2| < r
    · refine primitive_eq_zero (hslice p.2) (fun x hx => hh0 _ fun h3 => hx h3.1) ?_
        fun h3 => hp ⟨h3, h2⟩
      have c1 : Continuous fun x => f (x, p.2) := hf.continuous.comp (by fun_prop)
      have c2 : Continuous fun x => φ x * g p.2 := hφ.continuous.mul continuous_const
      simp only [h]
      rw [integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
        intervalIntegral.integral_mul_const, hφ1, one_mul]
      exact sub_self _
    · refine (integral_congr fun x _ => hh0 (x, p.2) fun h3 => h2 h3.2).trans ?_
      simp
  · by_cases h1 : |p.1| < r
    · have h2 : G p.2 = 0 := primitive_eq_zero hg.continuous hg0 hI fun h3 => hp ⟨h1, h3⟩
      simp only [R, h2, mul_zero, neg_zero]
    · simp only [R, hφ0' _ h1, zero_mul, neg_zero]
  · obtain ⟨x, y⟩ := p
    have e1 : fderiv ℝ P (x, y) (1, 0) = h (x, y) := by
      have h1 : HasDerivAt (fun x => P (x, y)) (fderiv ℝ P (x, y) (1, 0)) x :=
        ((hP.differentiable (by simp)) (x, y)).hasFDerivAt.comp_hasDerivAt (l := P)
          (f := fun x => (x, y)) x
          ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
      have h2 : HasDerivAt (fun x => P (x, y)) (h (x, y)) x :=
        integral_hasDerivAt_right ((hslice y).intervalIntegrable _ _)
          ((hslice y).stronglyMeasurableAtFilter _ _) (hslice y).continuousAt
      exact h1.unique h2
    have e2 : fderiv ℝ R (x, y) (0, 1) = -(φ x * g y) := by
      have h1 : HasDerivAt (fun y => R (x, y)) (fderiv ℝ R (x, y) (0, 1)) y :=
        ((hR.differentiable (by simp)) (x, y)).hasFDerivAt.comp_hasDerivAt (l := R)
          (f := fun y => (x, y)) y
          ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
      have h2 : HasDerivAt G (g y) y :=
        integral_hasDerivAt_right (hg.continuous.intervalIntegrable _ _)
          (hg.continuous.stronglyMeasurableAtFilter _ _) hg.continuous.continuousAt
      exact h1.unique (h2.const_mul (φ x)).neg
    rw [e1, e2]
    simp only [h]; ring

/-! ## The plane `E2` -/

/-- The open square with centre `c` and side `2r`. -/
def planeBox (c : E2) (r : ℝ) : Set E2 := {y | |y 0 - c 0| < r ∧ |y 1 - c 1| < r}

/-- The closed square. -/
def closedPlaneBox (c : E2) (r : ℝ) : Set E2 := {y | |y 0 - c 0| ≤ r ∧ |y 1 - c 1| ≤ r}

lemma isOpen_planeBox (c : E2) (r : ℝ) : IsOpen (planeBox c r) :=
  (isOpen_lt (f := fun y : E2 => |y 0 - c 0|) (by fun_prop) continuous_const).inter
    (isOpen_lt (f := fun y : E2 => |y 1 - c 1|) (by fun_prop) continuous_const)

lemma isClosed_closedPlaneBox (c : E2) (r : ℝ) : IsClosed (closedPlaneBox c r) :=
  (isClosed_le (f := fun y : E2 => |y 0 - c 0|) (by fun_prop) continuous_const).inter
    (isClosed_le (f := fun y : E2 => |y 1 - c 1|) (by fun_prop) continuous_const)

lemma planeBox_subset_closed (c : E2) (r : ℝ) : planeBox c r ⊆ closedPlaneBox c r :=
  fun _ h => ⟨h.1.le, h.2.le⟩

lemma center_mem_planeBox (c : E2) {r : ℝ} (hr : 0 < r) : c ∈ planeBox c r := by
  simp [planeBox, hr]

/-- Small closed squares lie in small balls. -/
lemma closedPlaneBox_subset_ball (c : E2) {r ρ : ℝ} (h : 2 * r < ρ) :
    closedPlaneBox c r ⊆ Metric.ball c ρ := by
  intro y hy
  have h0 : 0 ≤ r := (abs_nonneg _).trans hy.1
  rw [Metric.mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_lt' (by linarith),
    Real.dist_eq, Real.dist_eq]
  nlinarith [hy.1, hy.2, abs_nonneg (y 0 - c 0), abs_nonneg (y 1 - c 1)]

/-- The coordinates of the plane. -/
def planeCoord (c : E2) (p : ℝ × ℝ) : E2 := c + (p.1 • areaE 0 + p.2 • areaE 1)

lemma planeCoord_zero (c : E2) (p : ℝ × ℝ) : planeCoord c p 0 = c 0 + p.1 := by
  simp [planeCoord, areaE]

lemma planeCoord_one (c : E2) (p : ℝ × ℝ) : planeCoord c p 1 = c 1 + p.2 := by
  simp [planeCoord, areaE]

lemma planeCoord_sub (c y : E2) : planeCoord c (y 0 - c 0, y 1 - c 1) = y := by
  ext i
  fin_cases i
  · exact (planeCoord_zero c _).trans (by simp)
  · exact (planeCoord_one c _).trans (by simp)

lemma contDiff_planeCoord (c : E2) : ContDiff ℝ ∞ (planeCoord c) := by
  unfold planeCoord; fun_prop

/-- The integral over the plane as an iterated integral. -/
lemma integral_plane {s : E2 → ℝ} (hs : Continuous s) (c : E2) {r : ℝ} (hr : 0 < r)
    (h0 : ∀ y ∉ planeBox c r, s y = 0) :
    ∫ y, s y = ∫ y in (-r)..r, ∫ x in (-r)..r, s (planeCoord c (x, y)) := by
  let g : ℝ × ℝ → ℝ := fun p => s (planeCoord c p)
  have hgc : Continuous g := hs.comp (contDiff_planeCoord c).continuous
  have hg0 : ∀ p : ℝ × ℝ, ¬ (|p.1| < r ∧ |p.2| < r) → g p = 0 := fun p hp =>
    h0 _ fun h => hp (by
      have h1 := h.1
      have h2 := h.2
      rw [planeCoord_zero, add_sub_cancel_left] at h1
      rw [planeCoord_one, add_sub_cancel_left] at h2
      exact ⟨h1, h2⟩)
  let e : E2 ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have h1 : ∫ y, s y = ∫ p, g p := by
    rw [← he.integral_comp' g, ← integral_add_left_eq_self (fun y => s y) c]
    refine integral_congr_ae (ae_of_all _ fun y => congrArg s ?_)
    have h2 : e y = (y 0, y 1) := rfl
    rw [h2]
    ext i
    fin_cases i
    · exact (planeCoord_zero c (y 0, y 1)).symm
    · exact (planeCoord_one c (y 0, y 1)).symm
  have hint : Integrable g := hgc.integrable_of_hasCompactSupport
    (HasCompactSupport.intro ((isCompact_Icc (a := -r) (b := r)).prod (isCompact_Icc (a := -r) (b := r)))
      fun p hp => hg0 p fun h => hp ⟨abs_le.1 h.1.le, abs_le.1 h.2.le⟩)
  have hset : ∀ k : ℝ → ℝ, (∀ x, ¬ |x| < r → k x = 0) → ∫ x, k x = ∫ x in (-r)..r, k x := by
    intro k hk
    rw [integral_of_le (by linarith)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hk x fun h => hx ?_).symm
    exact ⟨(abs_lt.1 h).1, (abs_lt.1 h).2.le⟩
  rw [h1, Measure.volume_eq_prod, integral_prod_symm g (by rwa [← Measure.volume_eq_prod]), hset]
  · refine integral_congr fun y _ => hset _ fun x hx => hg0 _ fun h => hx h.1
  · intro y hy
    rw [integral_congr_ae (ae_of_all _ fun x => hg0 (x, y) fun h => hy h.2)]
    simp

/-- **The compactly supported Poincaré lemma in the plane.** -/
theorem exists_compact_primitive {s : E2 → ℝ} (hs : ContDiff ℝ ∞ s) (c : E2) {r : ℝ} (hr : 0 < r)
    (h0 : ∀ y ∉ planeBox c r, s y = 0) (hI : ∫ y, s y = 0) :
    ∃ L : E2 → E2 →L[ℝ] ℝ, ContDiff ℝ ∞ L ∧ (∀ y ∉ planeBox c r, L y = 0) ∧
      ∀ y, fderiv ℝ L y (areaE 0) (areaE 1) - fderiv ℝ L y (areaE 1) (areaE 0) = s y := by
  have h0' : ∀ p : ℝ × ℝ, ¬ (|p.1| < r ∧ |p.2| < r) → s (planeCoord c p) = 0 := fun p hp =>
    h0 _ fun h => hp (by
      have h1 := h.1
      have h2 := h.2
      rw [planeCoord_zero, add_sub_cancel_left] at h1
      rw [planeCoord_one, add_sub_cancel_left] at h2
      exact ⟨h1, h2⟩)
  obtain ⟨P, R, hP, hR, hPR, h1⟩ := exists_compact_primitive_prod
    (hs.comp (contDiff_planeCoord c)) hr h0' (by rw [← hI, integral_plane hs.continuous c hr h0]; rfl)
  let κ : E2 → ℝ × ℝ := fun y => (y 0 - c 0, y 1 - c 1)
  let κ' : E2 →L[ℝ] ℝ × ℝ := (EuclideanSpace.proj 0).prod (EuclideanSpace.proj 1)
  have hκd : ∀ y, HasFDerivAt κ κ' y := fun y =>
    ((EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ).hasFDerivAt.sub_const _).prodMk
      ((EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ).hasFDerivAt.sub_const _)
  have hκ : ContDiff ℝ ∞ κ := by fun_prop
  let d0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let d1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  refine ⟨fun y => P (κ y) • d1 + R (κ y) • d0, ?_, fun y hy => ?_, fun y => ?_⟩
  · exact ((hP.comp hκ).smul contDiff_const).add ((hR.comp hκ).smul contDiff_const)
  · obtain ⟨h2, h3⟩ := hPR (κ y) hy
    simp only [h2, h3, zero_smul, add_zero]
  · have hP' : HasFDerivAt (fun y => P (κ y)) ((fderiv ℝ P (κ y)).comp κ') y :=
      ((hP.differentiable (by simp)) (κ y)).hasFDerivAt.comp y (hκd y)
    have hR' : HasFDerivAt (fun y => R (κ y)) ((fderiv ℝ R (κ y)).comp κ') y :=
      ((hR.differentiable (by simp)) (κ y)).hasFDerivAt.comp y (hκd y)
    have hD : fderiv ℝ (fun y => P (κ y) • d1 + R (κ y) • d0) y = _ :=
      ((hP'.smul_const d1).add (hR'.smul_const d0)).fderiv
    rw [hD]
    have e0 : κ' (areaE 0) = (1, 0) := by simp [κ', areaE]
    have e1 : κ' (areaE 1) = (0, 1) := by simp [κ', areaE]
    have e2 : d1 (areaE 0) = 0 := by simp [d1, areaE]
    have e3 : d1 (areaE 1) = 1 := by simp [d1, areaE]
    have e4 : d0 (areaE 0) = 1 := by simp [d0, areaE]
    have e5 : d0 (areaE 1) = 0 := by simp [d0, areaE]
    simp only [_root_.add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      _root_.smul_apply, e0, e1, e2, e3, e4, e5, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
    rw [h1 (κ y)]
    exact congrArg s (planeCoord_sub c y)

end GWMemoir.General
