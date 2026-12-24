import SFT.Building.StabilizingPoints
import SFT.Building.ConstraintsExample

/-!
# A building with a plane of positive area

An example for the condition of stability in the definition of a building (Fish–Hofer, arXiv 1808.07147, Definition 18.32), for the additional marked
points of the first kind (Lecture 8.4) and for `Building.exists_stabilizing_constraints`.

* `surfaceIntegral_pos`: if `u*ω` is integrable and positive on the complex lines off a finite set, then `∫ u*ω > 0`.
* `plane : ℂ → S³`, `w ↦ (w, 1)/√(1 + |w|²)`, and **`plane_pos`**: `(plane)*dλ` is positive at every point, for the contact form of the ellipsoid.
* `planeData`: the sphere with one positive puncture `0`, the orbit `{z₂ = 0}` at it, and the map `(½ log(1 + |w|²), plane w)`, `w` the coordinate at
  `∞`. The map is smooth on the plane and asymptotic to the trivial cylinder over the orbit; it is not claimed to be pseudoholomorphic.
* **`isBuilding_plane`**: this is a building of height one. Its only component has one special point, so it is not stable, it is not a trivial cylinder,
  and its area is positive (`area_plane_pos`).
* **`exists_stabilizing_plane`**: the constraints given by `Building.exists_stabilizing_constraints` for this building contain at least two points; all
  of them are of the first kind (without a level), and `u` maps none of them to an orbit of an end.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric MeasureTheory
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface

/-! ## 1. Positivity of the integral -/

section Positive

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q]

/-- **If `u*ω` is integrable and positive off a finite set, its integral is positive.** -/
theorem surfaceIntegral_pos {m : ℕ} {X : NodalSurface m} {om : Form E Q 2} {u : X.S → Q} {N : Set X.S} (hN : N.Finite)
    (hint : SurfIntegrable X (pullOm om u)) (h : ∀ z ∉ N, IsPosAt X.j om u z) {z : X.S} (hz : z ∉ N) :
    0 < X.surfaceIntegral (pullOm om u) := by
  classical
  obtain ⟨ρ, s, hsupp, h1, hsum⟩ := p1na_surfaceIntegral_eq_sum X
  set σ := pullOm om u with hσ
  have hd : ∀ i y, X.areaDens i (fun z => ρ i z • σ z) y = ρ i (X.areaPt i y) * X.areaDens i σ y := fun i y => by
    simp only [NodalSurface.areaDens, _root_.smul_apply, smul_eq_mul]; ring
  have hfin : ∀ i : X.S, ((extChartAt 𝓘(ℝ, E2) i) '' N).Finite := fun i => hN.image _
  have hnn : ∀ i, 0 ≤ᵐ[volume.restrict (extChartAt 𝓘(ℝ, E2) i).target] X.areaDens i fun z => ρ i z • σ z := fun i => by
    have h2 : ∀ᵐ y ∂(volume.restrict (extChartAt 𝓘(ℝ, E2) i).target), y ∉ (extChartAt 𝓘(ℝ, E2) i) '' N :=
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 ((hfin i).measure_zero _))
    filter_upwards [h2, ae_restrict_mem (isOpen_extChartAt_target i).measurableSet] with y hy hyt
    rw [hd]
    refine mul_nonneg (ρ.nonneg i _) ((isPosAt_iff_dens hyt).1 (h _ fun h3 => hy ⟨_, h3, ?_⟩)).le
    exact (extChartAt 𝓘(ℝ, E2) i).right_inv hyt
  have h0 : ∀ i ∈ s, 0 ≤ X.chartIntegral i fun z => ρ i z • σ z := fun i _ => by
    rw [NodalSurface.chartIntegral_eq_areaDens]; exact integral_nonneg_of_ae (hnn i)
  obtain ⟨i, hi, hiz⟩ : ∃ i ∈ s, 0 < ρ i z := by
    by_contra hcon
    push Not at hcon
    have := h1 z ▸ Finset.sum_nonpos hcon
    linarith
  rw [hsum]
  refine Finset.sum_pos' h0 ⟨i, hi, ?_⟩
  rw [NodalSurface.chartIntegral_eq_areaDens, setIntegral_pos_iff_support_of_nonneg_ae (hnn i) (hint i _ (ρ i).contMDiff (hsupp i))]
  set κ := extChartAt 𝓘(ℝ, E2) i with hκ
  have hzs : z ∈ κ.source := hsupp i (subset_tsupport _ hiz.ne')
  let W : Set X.S := {y | 0 < ρ i y} ∩ Nᶜ
  have hW : IsOpen W := (isOpen_lt continuous_const (ρ i).contMDiff.continuous).inter hN.isClosed.isOpen_compl
  have hO : IsOpen (κ.target ∩ κ.symm ⁻¹' W) := (continuousOn_extChartAt_symm i).isOpen_inter_preimage (isOpen_extChartAt_target i) hW
  refine (hO.measure_pos volume ⟨κ z, κ.map_source hzs, ?_⟩).trans_le (measure_mono ?_)
  · change κ.symm (κ z) ∈ W
    rw [κ.left_inv hzs]; exact ⟨hiz, hz⟩
  · rintro y ⟨hy, hy1, hy2⟩
    refine ⟨?_, hy⟩
    rw [mem_support, hd]
    exact (mul_pos hy1 ((isPosAt_iff_dens hy).1 (h _ hy2))).ne'

end Positive

/-! ## 2. The plane -/

namespace Ellipsoid

variable {b : ℝ}

/-- `1/√(1 + |w|²)`. -/
def rad (w : ℂ) : ℝ := (√(1 + (w.re ^ 2 + w.im ^ 2)))⁻¹

theorem rad_arg_pos (w : ℂ) : 0 < 1 + (w.re ^ 2 + w.im ^ 2) := by positivity

theorem rad_pos (w : ℂ) : 0 < rad w := inv_pos.2 (Real.sqrt_pos.2 (rad_arg_pos w))

theorem rad_sq (w : ℂ) : rad w ^ 2 * (1 + (w.re ^ 2 + w.im ^ 2)) = 1 := by
  rw [rad, inv_pow, Real.sq_sqrt (rad_arg_pos w).le, inv_mul_cancel₀ (rad_arg_pos w).ne']

theorem contDiff_rad : ContDiff ℝ ∞ rad := by
  have h : ContDiff ℝ ∞ fun w : ℂ => 1 + (w.re ^ 2 + w.im ^ 2) :=
    contDiff_const.add ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2))
  exact (h.sqrt fun w => (rad_arg_pos w).ne').inv fun w => (Real.sqrt_pos.2 (rad_arg_pos w)).ne'

theorem hasFDerivAt_rad (w : ℂ) :
    HasFDerivAt rad (-(rad w ^ 3) • (w.re • Complex.reCLM + w.im • Complex.imCLM)) w := by
  have hr : HasFDerivAt (fun w : ℂ => w.re) Complex.reCLM w := Complex.reCLM.hasFDerivAt
  have hi : HasFDerivAt (fun w : ℂ => w.im) Complex.imCLM w := Complex.imCLM.hasFDerivAt
  have hs := Real.sqrt_pos.2 (rad_arg_pos w)
  have h1 := (((hr.pow 2).add (hi.pow 2)).const_add 1).sqrt (rad_arg_pos w).ne'
  have h2 := (hasDerivAt_inv hs.ne').comp_hasFDerivAt w h1
  refine h2.congr_fderiv ?_
  ext v
  simp only [rad, _root_.smul_apply, _root_.add_apply, Pi.add_apply, smul_eq_mul, nsmul_eq_mul]
  push_cast
  field_simp

/-- The vector `(w, 1)/√(1 + |w|²)`. -/
def planeV (w : ℂ) : R4 := rad w • (w.re • EuclideanSpace.single 0 1 + w.im • EuclideanSpace.single 1 1 + EuclideanSpace.single 2 1)

theorem planeV_0 (w : ℂ) : planeV w 0 = rad w * w.re := by simp [planeV]
theorem planeV_1 (w : ℂ) : planeV w 1 = rad w * w.im := by simp [planeV]
theorem planeV_2 (w : ℂ) : planeV w 2 = rad w := by simp [planeV]
theorem planeV_3 (w : ℂ) : planeV w 3 = 0 := by simp [planeV]

theorem planeV_mem (w : ℂ) : planeV w ∈ sphere (0 : R4) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_four, planeV_0, planeV_1, planeV_2, planeV_3, Real.sqrt_eq_one]
  simp only [Real.norm_eq_abs, sq_abs]
  linear_combination rad_sq w

theorem contDiff_planeV : ContDiff ℝ ∞ planeV :=
  contDiff_rad.smul (((Complex.reCLM.contDiff.smul contDiff_const).add (Complex.imCLM.contDiff.smul contDiff_const)).add contDiff_const)

/-- **The plane** `w ↦ (w, 1)/√(1 + |w|²)` in `S³`. -/
def plane (w : ℂ) : S3 := ⟨planeV w, planeV_mem w⟩

theorem incl_plane (w : ℂ) : incl (plane w) = planeV w := rfl

theorem contMDiff_plane : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, R3) ∞ plane :=
  ContMDiff.codRestrict_sphere (E := R4) (n := 3) (f := planeV) contDiff_planeV.contMDiff planeV_mem

/-- The derivative of the plane in `ℝ⁴`. -/
theorem fderiv_planeV (w v : ℂ) :
    (fderiv ℝ planeV w v) 0 = rad w * v.re - rad w ^ 3 * (w.re * v.re + w.im * v.im) * w.re ∧
    (fderiv ℝ planeV w v) 1 = rad w * v.im - rad w ^ 3 * (w.re * v.re + w.im * v.im) * w.im ∧
    (fderiv ℝ planeV w v) 2 = -(rad w ^ 3 * (w.re * v.re + w.im * v.im)) ∧ (fderiv ℝ planeV w v) 3 = 0 := by
  have hD : HasFDerivAt planeV (fderiv ℝ planeV w) w := (contDiff_planeV.differentiable (by simp) w).hasFDerivAt
  have hc : ∀ i, HasFDerivAt (fun w => planeV w i) ((co i).comp (fderiv ℝ planeV w)) w := fun i => (co i).hasFDerivAt.comp w hD
  have hr : HasFDerivAt (fun w : ℂ => w.re) Complex.reCLM w := Complex.reCLM.hasFDerivAt
  have hi : HasFDerivAt (fun w : ℂ => w.im) Complex.imCLM w := Complex.imCLM.hasFDerivAt
  have hR := hasFDerivAt_rad w
  have key : ∀ (i : Fin (3 + 1)) (f : ℂ → ℝ) (L : ℂ →L[ℝ] ℝ), HasFDerivAt f L w → (∀ w, planeV w i = f w) → (fderiv ℝ planeV w v) i = L v :=
    fun i f L hf he => DFunLike.congr_fun ((hc i).unique (hf.congr_of_eventuallyEq (Eventually.of_forall he))) v
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [key 0 _ _ (hR.mul hr) planeV_0]; simp; ring
  · rw [key 1 _ _ (hR.mul hi) planeV_1]; simp; ring
  · rw [key 2 _ _ hR planeV_2]; simp; ring
  · rw [key 3 _ _ (hasFDerivAt_const 0 w) planeV_3]; simp

/-- **`dλ(∂_v u, ∂_{iv} u) = 2 b |v|² / (|w|² + b)²`** for the plane `u`, with `1/(|w|² + b) = g/(1 + |w|²)`. -/
theorem ambD_plane (hb : 1 ≤ b) (w v : ℂ) :
    ambD b (planeV w) (fderiv ℝ planeV w v) (fderiv ℝ planeV w (Complex.I * v)) =
      2 * b * gf b (planeV w) ^ 2 * rad w ^ 4 * (v.re ^ 2 + v.im ^ 2) := by
  obtain ⟨a0, a1, a2, a3⟩ := fderiv_planeV w v
  obtain ⟨c0, c1, c2, c3⟩ := fderiv_planeV w (Complex.I * v)
  have h1 := rad_sq w
  have h2 : gf b (planeV w) * (1 + (b - 1) * rad w ^ 2) = 1 := by
    have h3 := inv_mul_cancel₀ (den_pos hb (planeV w)).ne'
    rw [planeV_2, planeV_3] at h3
    rw [gf, planeV_2, planeV_3]
    simpa using h3
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add] at c0 c1 c2
  simp only [ambD, sig, a0, a1, a2, a3, c0, c1, c2, c3, planeV_0, planeV_1, planeV_2, planeV_3]
  generalize gf b (planeV w) = g at h2 ⊢
  generalize rad w = R at h1 h2 ⊢
  linear_combination (-(2 * g * R ^ 2 * (v.re ^ 2 + v.im ^ 2)) + 2 * g ^ 2 * R ^ 4 * (v.re ^ 2 + v.im ^ 2) * (b - 1)) * h1 -
    2 * g * R ^ 4 * (v.re ^ 2 + v.im ^ 2) * h2

/-- **`dλ` is positive on the plane.** Here `T` is the derivative of the plane at `w`. -/
theorem plane_pos (hb : 1 ≤ b) (w : ℂ) {T : ℂ →L[ℝ] R3} (hT : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, R3) plane w T) {v : ℂ} (hv : v ≠ 0) :
    0 < twoL R3 ((ellSH hb).om (plane w)) (T v) (T (Complex.I * v)) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, R4) (fun w => incl (plane w)) w ((inc (plane w)).comp T : ℂ →L[ℝ] R4) :=
    HasMFDerivAt.comp w (hasMFDerivAt_incl _) hT
  have h1' : HasFDerivAt planeV ((inc (plane w)).comp T) w := hasMFDerivAt_iff_hasFDerivAt.1 h1
  have h2 : ∀ v : ℂ, inc (plane w) (T v) = fderiv ℝ planeV w v := fun v => (DFunLike.congr_fun h1'.fderiv v).symm
  rw [twoL_apply]
  have h3 := dForm_ell hb (plane w) (T v) (T (Complex.I * v))
  rw [h2, h2, incl_plane, ambD_plane hb] at h3
  refine lt_of_lt_of_eq ?_ h3.symm
  have h4 : 0 < v.re ^ 2 + v.im ^ 2 := by
    have := Complex.normSq_pos.2 hv
    rw [Complex.normSq_apply] at this; nlinarith
  have := gf_pos hb (planeV w)
  have := rad_pos w
  have : 0 < b := by linarith
  positivity

/-! ## 3. The end of the plane -/

/-- The plane near `∞`: `(e^{2πit}, w e^{2πit})/√(1 + |w|²)`. -/
def endV (p : ℝ × ℂ) : R4 := rad p.2 • (Real.cos (2 * Real.pi * p.1) • EuclideanSpace.single 0 1 +
  Real.sin (2 * Real.pi * p.1) • EuclideanSpace.single 1 1 +
  (p.2.re * Real.cos (2 * Real.pi * p.1) - p.2.im * Real.sin (2 * Real.pi * p.1)) • EuclideanSpace.single 2 1 +
  (p.2.re * Real.sin (2 * Real.pi * p.1) + p.2.im * Real.cos (2 * Real.pi * p.1)) • EuclideanSpace.single 3 1)

theorem endV_0 (p : ℝ × ℂ) : endV p 0 = rad p.2 * Real.cos (2 * Real.pi * p.1) := by simp [endV]
theorem endV_1 (p : ℝ × ℂ) : endV p 1 = rad p.2 * Real.sin (2 * Real.pi * p.1) := by simp [endV]
theorem endV_2 (p : ℝ × ℂ) : endV p 2 = rad p.2 * (p.2.re * Real.cos (2 * Real.pi * p.1) - p.2.im * Real.sin (2 * Real.pi * p.1)) := by
  simp [endV]
theorem endV_3 (p : ℝ × ℂ) : endV p 3 = rad p.2 * (p.2.re * Real.sin (2 * Real.pi * p.1) + p.2.im * Real.cos (2 * Real.pi * p.1)) := by
  simp [endV]

theorem endV_mem (p : ℝ × ℂ) : endV p ∈ sphere (0 : R4) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_four, endV_0, endV_1, endV_2, endV_3, Real.sqrt_eq_one]
  simp only [Real.norm_eq_abs, sq_abs]
  linear_combination rad_sq p.2 + rad p.2 ^ 2 * (1 + (p.2.re ^ 2 + p.2.im ^ 2)) * Real.sin_sq_add_cos_sq (2 * Real.pi * p.1)

theorem contDiff_endV : ContDiff ℝ ∞ endV := by
  have hr : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have hi : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have hR : ContDiff ℝ ∞ fun p : ℝ × ℂ => rad p.2 := contDiff_rad.comp contDiff_snd
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℂ => Real.cos (2 * Real.pi * p.1) := by fun_prop
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℂ => Real.sin (2 * Real.pi * p.1) := by fun_prop
  exact hR.smul ((((hc.smul contDiff_const).add (hs.smul contDiff_const)).add (((hr.mul hc).sub (hi.mul hs)).smul contDiff_const)).add
    (((hr.mul hs).add (hi.mul hc)).smul contDiff_const))

/-- `endV` as a map to `S³`. -/
def endMap (p : ℝ × ℂ) : S3 := ⟨endV p, endV_mem p⟩

theorem contMDiff_endMap : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, R3) ∞ endMap :=
  ContMDiff.codRestrict_sphere (E := R4) (n := 3) (f := endV) contDiff_endV.contMDiff endV_mem

theorem endMap_add_one (t : ℝ) (w : ℂ) : endMap (t + 1, w) = endMap (t, w) := by
  have h1 : Real.cos (2 * Real.pi * (t + 1)) = Real.cos (2 * Real.pi * t) := by rw [mul_add, mul_one, Real.cos_add_two_pi]
  have h2 : Real.sin (2 * Real.pi * (t + 1)) = Real.sin (2 * Real.pi * t) := by rw [mul_add, mul_one, Real.sin_add_two_pi]
  refine Subtype.ext ?_
  change endV _ = endV _
  simp only [endV, h1, h2]

theorem endMap_zero (t : ℝ) : endMap (t, 0) = circ b (t : S¹) := by
  refine Subtype.ext ?_
  change endV (t, 0) = incl (circ b (t : S¹))
  have h : rad 0 = 1 := by simp [rad]
  rw [circ_coe, incl_fw]
  refine ext4 ?_ ?_ ?_ ?_
  · rw [endV_0, rot_0, pt_0, pt_1, h]; ring
  · rw [endV_1, rot_1, pt_0, pt_1, h]; ring
  · rw [endV_2, rot_2, pt_2, pt_3]; simp
  · rw [endV_3, rot_3, pt_2, pt_3]; simp

/-- **The plane in the coordinates of the end**, `w = e^{2π(s+it)}`. -/
theorem plane_expPolar (p : ℝ × ℝ) : plane (expPolar (-p)) = endMap (p.2, expPolar p) := by
  have he : ∀ q : ℝ × ℝ, (expPolar q).re = Real.exp (-2 * Real.pi * q.1) * Real.cos (2 * Real.pi * q.2) ∧
      (expPolar q).im = -(Real.exp (-2 * Real.pi * q.1) * Real.sin (2 * Real.pi * q.2)) := fun q => by
    have h1 : expPolar q = Complex.exp ((-2 * Real.pi * q.1 : ℝ) + (-(2 * Real.pi * q.2) : ℝ) * Complex.I) := by
      rw [expPolar]; congr 1; push_cast; ring
    rw [h1, Complex.exp_re, Complex.exp_im]
    simp [Real.cos_neg, Real.sin_neg]
  obtain ⟨h1, h2⟩ := he p
  obtain ⟨h3, h4⟩ := he (-p)
  rw [Prod.fst_neg, Prod.snd_neg, mul_neg, mul_neg, Real.cos_neg] at h3
  rw [Prod.fst_neg, Prod.snd_neg, mul_neg, mul_neg, Real.sin_neg, mul_neg, neg_neg] at h4
  set r := Real.exp (-2 * Real.pi * p.1) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr' : Real.exp (-(-2 * Real.pi * p.1)) = r⁻¹ := Real.exp_neg _
  rw [hr'] at h3 h4
  have hcs := Real.sin_sq_add_cos_sq (2 * Real.pi * p.2)
  have hR : rad (expPolar (-p)) = r * rad (expPolar p) := by
    have e1 : (expPolar p).re ^ 2 + (expPolar p).im ^ 2 = r ^ 2 := by rw [h1, h2]; linear_combination r ^ 2 * hcs
    have e2 : (expPolar (-p)).re ^ 2 + (expPolar (-p)).im ^ 2 = (r ^ 2)⁻¹ := by
      rw [h3, h4, ← inv_pow]; linear_combination r⁻¹ ^ 2 * hcs
    rw [rad, rad, e1, e2, show 1 + (r ^ 2)⁻¹ = (1 + r ^ 2) / r ^ 2 by field_simp; ring, Real.sqrt_div (by positivity), Real.sqrt_sq hr0.le,
      inv_div, div_eq_mul_inv]
  refine Subtype.ext ?_
  change planeV _ = endV _
  refine ext4 ?_ ?_ ?_ ?_
  · rw [planeV_0, endV_0, hR, h3]; field_simp
  · rw [planeV_1, endV_1, hR, h4]; field_simp
  · rw [planeV_2, endV_2, hR, h1, h2]; linear_combination (-(r * rad (expPolar p))) * hcs
  · rw [planeV_3, endV_3, h1, h2]; ring

/-! ## 4. The building -/

/-- The orbit `{z₂ = 0}`, simply covered. -/
def planeOrbit (hb : 1 ≤ b) : orbits (ellSH hb) := ⟨circOrb hb 1 le_rfl, isReebOrbit_circle hb 1 le_rfl⟩

/-- The sphere with one positive puncture `0` and the map `(½ log(1 + |w|²), plane w)`, `w` the coordinate at `∞`. -/
def planeData (hb : 1 ≤ b) : BuildingData (ellSH hb) (spheres Unit) where
  neg := ∅
  mark := ∅
  pos := {sp () zeroS}
  top := 0
  floor _ := 0
  orbit x := open Classical in if x = sp () zeroS then some (planeOrbit hb) else none
  a x := 2⁻¹ * Real.log (1 + ((etaS x.2).re ^ 2 + (etaS x.2).im ^ 2))
  u x := plane (etaS x.2)
  angle _ _ := ∅

section Data

variable (hb : 1 ≤ b)

theorem planeData_iface (z z' : (spheres Unit).S) : ¬ (planeData hb).IsIface z z' := fun h => by
  have h1 := h.1; rw [nodes_spheres] at h1; exact h1

theorem planeData_posAll : (planeData hb).posAll = {sp () zeroS} := by
  have : {z | ∃ z', (planeData hb).IsIface z z'} = ∅ := eq_empty_of_forall_notMem fun z ⟨z', h⟩ => planeData_iface hb z z' h
  rw [BuildingData.posAll, this, union_empty]; rfl

theorem planeData_negAll : (planeData hb).negAll = ∅ := by
  have : {z' | ∃ z, (planeData hb).IsIface z z'} = ∅ := eq_empty_of_forall_notMem fun z ⟨z', h⟩ => planeData_iface hb z' z h
  rw [BuildingData.negAll, this, union_empty]; rfl

theorem planeData_punct : (planeData hb).punct = {sp () zeroS} := by
  rw [BuildingData.punct, planeData_posAll, planeData_negAll, union_empty]

theorem planeData_special : (planeData hb).special = {sp () zeroS} := by
  rw [BuildingData.special, nodalPts_spheres, union_empty]
  change ∅ ∪ ∅ ∪ {sp () zeroS} = _
  rw [union_empty, empty_union]

theorem planeData_smooth {x : (spheres Unit).S} (hx : x ∉ (planeData hb).punct) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (planeData hb).a x ∧ ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, R3) ∞ (planeData hb).u x := by
  obtain ⟨i, p, rfl⟩ := sp_surj x
  rw [planeData_punct] at hx
  have hp : p ∈ etaS.source := mem_etaS_source.2 fun h => hx (by rw [h]; rfl)
  have hs : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (etaS : S2 → ℂ) p := holChart_etaS.smooth p hp
  have ha : ContDiff ℝ ∞ fun w : ℂ => 2⁻¹ * Real.log (1 + (w.re ^ 2 + w.im ^ 2)) :=
    contDiff_const.mul ((contDiff_const.add ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2))).log fun w => (rad_arg_pos w).ne')
  exact ⟨contMDiffAt_sp_iff.2 ((ha.contMDiff _).comp p hs), contMDiffAt_sp_iff.2 ((contMDiff_plane _).comp p hs)⟩

/-- **`u*ω` is positive on the plane.** -/
theorem isPosAt_plane {x : (spheres Unit).S} (hx : x ∉ (planeData hb).punct) :
    IsPosAt (spheres Unit).j (ellSH hb).om (planeData hb).u x := by
  obtain ⟨i, p, rfl⟩ := sp_surj x
  rw [planeData_punct] at hx
  have hp : p ∈ etaS.source := mem_etaS_source.2 fun h => hx (by rw [h]; rfl)
  have hs : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (etaS : S2 → ℂ) p := holChart_etaS.smooth p hp
  let D : E2 →L[ℝ] ℂ := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (etaS : S2 → ℂ) p
  have hD : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (etaS : S2 → ℂ) p D := (hs.mdifferentiableAt (by simp)).hasMFDerivAt
  have hDi : ∀ v, D v = 0 → v = 0 := by
    have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) etaS.symm (etaS p) :=
      (holChart_etaS.smooth_symm _ (etaS.map_source hp)).mdifferentiableAt (by simp)
    let D' : ℂ →L[ℝ] E2 := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) etaS.symm (etaS p)
    have h2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun q => etaS.symm (etaS q)) p (D'.comp D : E2 →L[ℝ] E2) :=
      HasMFDerivAt.comp p h1.hasMFDerivAt hD
    have h3 : (fun q => etaS.symm (etaS q)) =ᶠ[𝓝 p] id := by
      filter_upwards [etaS.open_source.mem_nhds hp] with q hq using etaS.left_inv hq
    have h4 : D'.comp D = ContinuousLinearMap.id ℝ E2 := hasMFDerivAt_unique (h2.congr_of_eventuallyEq h3.symm) (hasMFDerivAt_id p)
    intro v hv
    have h5 := DFunLike.congr_fun h4 v
    rw [ContinuousLinearMap.comp_apply, hv, map_zero] at h5
    exact h5.symm
  have hJ : ∀ v : E2, D (jStd.J p v) = Complex.I * D v := fun v => holChart_etaS.holo p hp v
  let T : ℂ →L[ℝ] R3 := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, R3) plane (etaS p)
  have hT : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, R3) plane (etaS p) T := ((contMDiff_plane _).mdifferentiableAt (by simp)).hasMFDerivAt
  have h1 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, R3) (planeData hb).u (sp i p) : E2 →L[ℝ] R3) = T.comp D :=
    (mfderiv_sp (E := R3) (i := i) (f := (planeData hb).u) (g := fun q => plane (etaS q)) (fun _ => rfl) p).trans
      (HasMFDerivAt.comp p hT hD).mfderiv
  intro v hv
  have h2 := plane_pos hb (etaS p) hT (v := D v) fun h => hv (hDi v h)
  rw [← hJ] at h2
  have key : ∀ T' : E2 →L[ℝ] R3, T' = T.comp D → 0 < twoL R3 ((ellSH hb).om (plane (etaS p))) (T' v) (T' (jStd.J p v)) := by
    rintro _ rfl; exact h2
  exact key _ h1

/-- **The end of the plane.** -/
theorem planeData_end {k : ℕ} (hk : 3 ≤ k) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 2 * Real.pi) :
    (spheres Unit).HasEnd k δ 1 (planeOrbit hb).1 (planeData hb).a (planeData hb).u (sp () zeroS) := by
  have hφ := (isPolar_zeta () 0).1
  have he : ∀ p : ℝ × ℝ, etaS (zetaS.symm (expPolar p)) = expPolar (-p) := fun p => by
    rw [expPolar_neg, ← etaS_symm_apply (expPolar p)⁻¹, eta_symm (inv_ne_zero (expPolar_ne_zero p)), inv_inv]
  have hn : ∀ p : ℝ × ℝ, (expPolar p).re ^ 2 + (expPolar p).im ^ 2 = Real.exp (-2 * Real.pi * p.1) ^ 2 := fun p => by
    rw [← norm_expPolar', ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  refine EndRep.hasEnd (φ := liftChart () zetaS) (c := 0) (γ := ⟨circ b, isEmbeddedLoop_circ hb⟩) (Or.inl rfl) hk hφ rfl ⟨?_, fun f hf => ?_⟩
  · have hg : ContDiff ℝ ∞ fun q : ℝ × ℂ => 2⁻¹ * Real.log (1 + (q.2.re ^ 2 + q.2.im ^ 2)) :=
      contDiff_const.mul ((contDiff_const.add (((Complex.reCLM.contDiff.comp contDiff_snd).pow 2).add
        ((Complex.imCLM.contDiff.comp contDiff_snd).pow 2))).log fun q => (rad_arg_pos q.2).ne')
    refine (end_of_smooth (k := k) (by omega) hδ hδ' hg (fun _ _ => rfl) fun t => by simp).congr (s₁ := 0) fun p _ => ?_
    have hT : (planeOrbit hb).1.T = 2 * Real.pi := by
      change 2 * Real.pi * ((1 : ℕ) : ℝ) = _; simp
    rw [polar_zeta, hT]
    change 2⁻¹ * Real.log (1 + ((expPolar p).re ^ 2 + (expPolar p).im ^ 2)) =
      2⁻¹ * Real.log (1 + ((etaS (zetaS.symm (expPolar p))).re ^ 2 + (etaS (zetaS.symm (expPolar p))).im ^ 2)) - _
    rw [he, hn, hn, Prod.fst_neg]
    set r := Real.exp (-2 * Real.pi * p.1) with hr
    have hr0 : 0 < r := Real.exp_pos _
    have h1 : Real.exp (-2 * Real.pi * -p.1) = r⁻¹ := by rw [hr, ← Real.exp_neg]; congr 1; ring
    have h2 : Real.log r = -2 * Real.pi * p.1 := Real.log_exp _
    rw [h1, show 1 + r⁻¹ ^ 2 = (1 + r ^ 2) / r ^ 2 by field_simp; ring, Real.log_div (by positivity) (by positivity), Real.log_pow, h2]
    push_cast; ring
  · have hg : ContDiff ℝ ∞ fun q : ℝ × ℂ => f (endMap q) - f (endMap (q.1, 0)) := by
      have h1 : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) ∞ fun q => f (endMap q) := hf.comp contMDiff_endMap
      have h2 : ContDiff ℝ ∞ fun q : ℝ × ℂ => (q.1, (0 : ℂ)) := contDiff_fst.prodMk contDiff_const
      exact h1.contDiff.sub (h1.contDiff.comp h2)
    refine (end_of_smooth (k := k) (by omega) hδ hδ' hg (fun t w => by simp only [endMap_add_one]) fun t => sub_self _).congr (s₁ := 0)
      fun p _ => ?_
    have hk1 : ((planeOrbit hb).1.k : ℝ) = 1 := by change ((1 : ℕ) : ℝ) = 1; simp
    rw [polar_zeta, hk1]
    change f (endMap (p.2, expPolar p)) - f (endMap (p.2, 0)) =
      f (plane (etaS (zetaS.symm (expPolar p)))) - f (circ b ((1 * 1 * p.2 : ℝ) : S¹))
    rw [he, plane_expPolar, endMap_zero (b := b), one_mul, one_mul]

theorem component_plane (x : (spheres Unit).S) : connectedComponent x = univ := by
  obtain ⟨i, p, rfl⟩ := sp_surj x
  rw [component_sp]
  exact eq_univ_of_forall fun y => ⟨y.2, rfl⟩

/-- **The area of the plane is positive.** -/
theorem area_plane_pos (x : (spheres Unit).S) : 0 < (planeData hb).area x := by
  have hne : Nonempty (spheres Unit).S := ⟨x⟩
  have hfin : (planeData hb).punct.Finite := by rw [planeData_punct]; exact finite_singleton _
  have hu : ∀ y ∉ (planeData hb).punct, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, R3) 1 (planeData hb).u y := fun y hy =>
    (planeData_smooth hb hy).2.of_le (by simp)
  have hint : (spheres Unit).Integrable (pullOm (ellSH hb).om (planeData hb).u) := by
    refine integrable_of_densBd fun {_} y => ?_
    by_cases hy : y ∈ (planeData hb).punct
    · obtain rfl : y = sp () zeroS := by rw [planeData_punct] at hy; exact hy
      have h1 : ∀ᶠ z in 𝓝[≠] (sp () zeroS : (spheres Unit).S), z ∉ (planeData hb).punct := by
        filter_upwards [self_mem_nhdsWithin] with z hz
        rw [planeData_punct]; exact hz
      exact densBd_end (ellSH hb).smooth_om (Or.inl rfl) (le_refl 3) one_pos (h1.mono fun z hz => (planeData_smooth hb hz).1.continuousAt)
        (h1.mono fun z hz => hu z hz) (planeData_end hb (le_refl 3) zero_le_one (by linarith [Real.pi_gt_three]))
    · exact densBd_smooth (ellSH hb).smooth_om (hu y hy)
  rw [BuildingData.area, component_plane, indicator_univ]
  refine surfaceIntegral_pos (X := (spheres Unit).conn) hfin (hint hne) (fun z hz => isPosAt_plane hb hz) (z := sp () inftyS) ?_
  rw [planeData_punct]
  exact fun h => zeroS_ne_inftyS (sp_inj.1 h).2.symm

theorem not_isTrivialCyl_plane (x : (spheres Unit).S) : ¬ (planeData hb).IsTrivialCyl x := by
  rintro ⟨-, z, -, z', hz', -⟩
  rw [planeData_negAll] at hz'
  exact hz'

theorem isUnstable_plane (x : (spheres Unit).S) : (planeData hb).IsUnstable x := by
  obtain ⟨i, p, rfl⟩ := sp_surj x
  refine Or.inl ⟨simplyConnected_component i p, ?_⟩
  rw [planeData_special]
  exact (ncard_le_ncard inter_subset_left (finite_singleton _)).trans (by rw [ncard_singleton]; norm_num)

/-- **The plane is a stable building of height one**, although its only component is not stable. -/
theorem isBuilding_plane {k : ℕ} (hk : 3 ≤ k) {δ : OrbitsStar (ellSH hb) → ℝ} (hδ : ∀ o, 0 ≤ δ o) (hδ' : ∀ o, δ o < 2 * Real.pi) :
    (planeData hb).IsBuilding k δ := by
  have ho : (planeData hb).orbit (sp () zeroS) = some (planeOrbit hb) := if_pos rfl
  constructor
  case finite_neg => exact finite_empty
  case finite_mark => exact finite_empty
  case finite_pos => exact finite_singleton _
  case neg_mark => exact disjoint_empty _
  case neg_pos => exact empty_disjoint _
  case mark_pos => exact empty_disjoint _
  case free_nodal => rw [nodalPts_spheres]; exact disjoint_empty _
  case floor_const => exact IsLocallyConstant.const 0
  case floor_le => exact fun _ => le_rfl
  case floor_node => exact fun _ _ _ => Or.inl rfl
  case floor_neg => exact fun _ _ => rfl
  case floor_pos => exact fun _ _ => rfl
  case orbit_none =>
    intro x
    rw [planeData_punct]
    by_cases h : x = sp () zeroS
    · have h1 : (planeData hb).orbit x = some (planeOrbit hb) := if_pos h
      rw [h1]
      exact ⟨fun h2 => absurd h2 (by simp), fun h2 => absurd h h2⟩
    · have h1 : (planeData hb).orbit x = none := if_neg h
      exact ⟨fun _ => h, fun _ => h1⟩
  case orbit_iface => exact fun z z' h => absurd h (planeData_iface hb z z')
  case continuousOn_a => exact fun x hx => (planeData_smooth hb hx).1.continuousAt.continuousWithinAt
  case continuousOn_u => exact fun x hx => (planeData_smooth hb hx).2.continuousAt.continuousWithinAt
  case regular =>
    intro x hx _
    have hfin : (planeData hb).punct.Finite := by rw [planeData_punct]; exact finite_singleton _
    have h1 : ∀ᶠ y in 𝓝 x, y ∉ (planeData hb).punct := hfin.isClosed.isOpen_compl.mem_nhds hx
    exact ⟨isHlocNear_of_contMDiffAt hk (h1.mono fun y hy => (planeData_smooth hb hy).1),
      isHlocNear_of_contMDiffAt hk (h1.mono fun y hy => (planeData_smooth hb hy).2)⟩
  case nodal =>
    intro x y h
    have h1 := h.1; rw [nodes_spheres] at h1; exact absurd h1 (notMem_empty _)
  case end_pos =>
    intro z hz P' hP'
    rw [planeData_posAll] at hz
    obtain rfl : z = sp () zeroS := hz
    obtain rfl : planeOrbit hb = P' := Option.some.inj (ho.symm.trans hP')
    exact planeData_end hb hk (hδ _) (hδ' _)
  case end_neg =>
    intro z hz
    rw [planeData_negAll] at hz; exact absurd hz (notMem_empty _)
  case angle_iface => exact fun z z' h => absurd h (planeData_iface hb z z')
  case angle_empty => exact fun _ _ _ => rfl
  case angle_match => exact fun _ _ v hv => absurd hv (notMem_empty v)
  case area_nonneg => exact fun x => (area_plane_pos hb x).le
  case stable => exact fun x _ _ => area_plane_pos hb x
  case nontrivial => exact fun i hi => ⟨sp () zeroS, (Nat.le_zero.1 hi).symm, not_isTrivialCyl_plane hb _⟩

end Data

/-! ## 5. The constraints -/

/-- **Stabilizing constraints for the plane.** The constraints of `Building.exists_stabilizing_constraints` contain at least two points. All of them are
of the first kind: they have no level, the slice is a submanifold of `Q` of codimension two, and `u` maps them to no orbit of an end. -/
theorem exists_stabilizing_plane (hb : 1 ≤ b) (hirr : Irrational b) :
    CompactSpace S3 ∧ (ellSH hb).IsNondegenerate ∧ ∃ (δ : WeightSequence (ellCJ hb)) (α : Building (ellSH hb) 3 (δ.δ 0).δ),
      α.data.top = 0 ∧ (∀ x, ¬ α.data.IsTrivialCyl x ∧ α.data.IsUnstable x ∧ 0 < α.data.area x) ∧ α.data.special.ncard = 1 ∧
      ∃ (I : Type) (_ : Finite I) (Y : I → NodalSurface 0) (e : (NodedSurface.sigma Y).Iso α.dom) (hB : (α.data.pull e).IsBuilding 3 (δ.δ 0).δ) (N : ℕ)
        (L : BaseLoops (α.data.pull e) N) (ℛ : RN N → RN N) (A : Anchors (α.data.pull e)) (𝔅 : BuildingDisks (α.data.pull e))
        (K : Constraints (E := R3) 𝔅 A L.emb ℛ) (v₀ : (ZSp δ hB N) 0),
        IsCenter 𝔅 L v₀ ∧ v₀ ∈ K.dom L hB ∧ K.kap L hB v₀ = v₀ ∧ (∀ c, HasStableComponents (Y c) (piecePts ((α.data.pull e).special ∪ K.pts) c)) ∧
        2 ≤ K.pts.card ∧ ∀ z ∈ K.pts, (K.type z).lev = none ∧ (K.type z).d = 2 ∧ (α.data.pull e).u z ∉ (α.data.pull e).circles := by
  have hn := isNondegenerate_ell hb hirr
  obtain ⟨δ⟩ := exists_weightSequence (ellCJ hb) hn
  let α : Building (ellSH hb) 3 (δ.δ 0).δ := ⟨spheres Unit, planeData hb, isBuilding_plane hb le_rfl (fun o => ((δ.δ 0).pos o).le) (δ.δ 0).lt⟩
  have hsp : α.data.special = {sp () zeroS} := planeData_special hb
  refine ⟨inferInstance, hn, δ, α, rfl, fun x => ⟨not_isTrivialCyl_plane hb x, isUnstable_plane hb x, area_plane_pos hb x⟩,
    by rw [hsp, ncard_singleton], ?_⟩
  obtain ⟨I, hI, Y, e, hB, N, L, ℛ, O₁, A, 𝔅, K, v₀, -, -, -, hc, hst, hK, -, -, hv, hv'⟩ := α.exists_stabilizing_constraints δ
  refine ⟨I, hI, Y, e, hB, N, L, ℛ, A, 𝔅, K, v₀, hc, hv, hv', hst, ?_, fun z hz => ?_⟩
  · obtain ⟨⟨c, y⟩, -⟩ := e.surjective (sp () zeroS)
    by_contra hcard
    let m : (Y c).S → (NodedSurface.sigma Y).S := fun x => ⟨c, x⟩
    have hmi : Injective m := sigma_mk_injective (β := fun c => (Y c).S) (i := c)
    have hme : Topology.IsEmbedding m := (Topology.IsClosedEmbedding.sigmaMk (σ := fun c => (Y c).S) (i := c)).isEmbedding
    have hcc : connectedComponent (m y) = m '' connectedComponent y := connectedComponent_sigma (M := fun c => (Y c).S) c y
    let f : connectedComponent y ≃ₜ connectedComponent (e.φ (m y)) :=
      ((hme.homeomorphImage _).trans (Homeomorph.setCongr hcc.symm)).trans (e.componentHomeo (m y))
    have hsc : SimplyConnectedSpace (connectedComponent (e.φ (m y))) := by
      obtain ⟨i, p, h⟩ := sp_surj (I := Unit) (e.φ (m y))
      have h1 := simplyConnected_component i p
      rwa [← h] at h1
    set S := (α.data.pull e).special ∪ (K.pts : Set (NodedSurface.sigma Y).S) with hS
    have hs1 : (α.data.pull e).special.ncard = 1 := by
      rw [BuildingData.special_pull, hsp, ncard_preimage_of_injective_subset_range e.injective fun y _ => e.surjective y, ncard_singleton]
    have hSf : S.Finite := (finite_of_ncard_ne_zero (by rw [hs1]; exact one_ne_zero)).union K.pts.finite_toSet
    have hS2 : S.ncard ≤ 2 := (ncard_union_le _ _).trans (by rw [hs1, ncard_coe_finset]; omega)
    have hnod : piecePts S c ∪ (Y c).nodalPts = piecePts S c :=
      union_eq_left.2 fun x hx => Or.inl (Or.inr (mem_nodalPts_sigma.2 hx))
    refine hst c y (Or.inl ⟨f.toHomotopyEquiv.simplyConnectedSpace, ?_⟩)
    rw [hnod]
    refine le_trans ?_ hS2
    rw [← ncard_image_of_injective _ hmi]
    refine ncard_le_ncard ?_ hSf
    rintro _ ⟨x, ⟨h1, -⟩, rfl⟩; exact h1
  · obtain ⟨-, -, h1, h2⟩ := hK z hz
    have hl : (K.type z).lev = none := by
      by_contra h
      obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 h
      exact not_isTrivialCyl_plane hb _ ((BuildingData.isTrivialCyl_pull α.data e z).1 (h1.second r hr).1)
    refine ⟨hl, ?_, (h2 hl).1⟩
    have key : ∀ (d : ℕ) (T : E2 →L[ℝ] RN d), Bijective T → d = 2 := fun d T hT => by
      have h4 := (LinearEquiv.ofBijective (T : E2 →ₗ[ℝ] RN d) hT).finrank_eq
      simpa using h4.symm
    exact key _ _ (h1.first hl).2

end Ellipsoid

end SFT
