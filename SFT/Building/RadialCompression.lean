import SFT.Building.PubLim
import GWMemoir.General.BubbleTreeCentres

/-!
# Compression of the plane to a disk

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory* (arXiv math/0308183), Sections 4.4 and 4.5: the maps `φ_n` of a sequence of curves which breaks are diffeomorphisms from the punctured surface onto a part of
the domain, and they converge to a holomorphic map with all derivatives.  An example is `c_ε(z) = z / √(1 + ε² |z|²)`, a diffeomorphism from `ℂ` onto the disk of radius `1/ε`.

* `cmpr`, `xpd`: the map and its inverse; `contDiff_cmpr`, `cmpr_xpd`, `xpd_cmpr`, `cmpr_mul`.
* `isInvertible_cmpr`: the differential is invertible.
* **`pointJetConv_cmprStr`**: for a local holomorphic coordinate change `h` the structures `(c_ε ∘ h)^* i` converge to `i` with all derivatives for `ε → 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

/-- `c_ε(z) = z / √(1 + ε² |z|²)`. -/
def cmpr (ε : ℝ) (z : ℂ) : ℂ := (√(1 + ε ^ 2 * ‖z‖ ^ 2))⁻¹ • z

/-- The inverse `y / √(1 - ε² |y|²)`, for `ε |y| < 1`. -/
def xpd (ε : ℝ) (y : ℂ) : ℂ := (√(1 - ε ^ 2 * ‖y‖ ^ 2))⁻¹ • y

theorem cmpr_zero : cmpr 0 = fun z => z := funext fun z => by simp [cmpr]

theorem cmpr_pos (ε : ℝ) (z : ℂ) : 0 < 1 + ε ^ 2 * ‖z‖ ^ 2 := by positivity

theorem contDiff_cmpr : ContDiff ℝ ∞ fun p : ℝ × ℂ => cmpr p.1 p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => 1 + p.1 ^ 2 * ‖p.2‖ ^ 2 := contDiff_const.add ((contDiff_fst.pow 2).mul (contDiff_snd.norm_sq ℝ))
  exact ((h1.sqrt fun p => (cmpr_pos _ _).ne').inv fun p => (Real.sqrt_pos.2 (cmpr_pos _ _)).ne').smul contDiff_snd

theorem contDiff_cmpr' (ε : ℝ) : ContDiff ℝ ∞ (cmpr ε) := contDiff_cmpr.comp (contDiff_const.prodMk contDiff_id)

theorem norm_cmpr (ε : ℝ) (z : ℂ) : ‖cmpr ε z‖ = ‖z‖ / √(1 + ε ^ 2 * ‖z‖ ^ 2) := by
  rw [cmpr, norm_smul, Real.norm_of_nonneg (by positivity)]; ring

theorem norm_cmpr_sq (ε : ℝ) (z : ℂ) : ‖cmpr ε z‖ ^ 2 = ‖z‖ ^ 2 / (1 + ε ^ 2 * ‖z‖ ^ 2) := by
  rw [norm_cmpr, div_pow, Real.sq_sqrt (cmpr_pos _ _).le]

theorem norm_cmpr_lt (ε : ℝ) (z : ℂ) : ε ^ 2 * ‖cmpr ε z‖ ^ 2 < 1 := by
  rw [norm_cmpr_sq, ← mul_div_assoc, div_lt_one (cmpr_pos _ _)]; linarith

theorem xpd_cmpr (ε : ℝ) (z : ℂ) : xpd ε (cmpr ε z) = z := by
  have h := cmpr_pos ε z
  have h1 : 1 - ε ^ 2 * ‖cmpr ε z‖ ^ 2 = (1 + ε ^ 2 * ‖z‖ ^ 2)⁻¹ := by rw [norm_cmpr_sq]; field_simp; ring
  rw [xpd, h1, Real.sqrt_inv, inv_inv, cmpr, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 h).ne', one_smul]

theorem cmpr_xpd {ε : ℝ} {y : ℂ} (hy : ε ^ 2 * ‖y‖ ^ 2 < 1) : cmpr ε (xpd ε y) = y := by
  have h : 0 < 1 - ε ^ 2 * ‖y‖ ^ 2 := by linarith
  have h2 : ‖xpd ε y‖ ^ 2 = ‖y‖ ^ 2 / (1 - ε ^ 2 * ‖y‖ ^ 2) := by
    rw [xpd, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow, Real.sq_sqrt h.le]; ring
  have h1 : 1 + ε ^ 2 * ‖xpd ε y‖ ^ 2 = (1 - ε ^ 2 * ‖y‖ ^ 2)⁻¹ := by rw [h2]; field_simp; ring
  rw [cmpr, h1, Real.sqrt_inv, inv_inv, xpd, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 h).ne', one_smul]

theorem cmpr_injective (ε : ℝ) : Injective (cmpr ε) := LeftInverse.injective (xpd_cmpr ε)

theorem cmpr_eq_zero {ε : ℝ} {z : ℂ} : cmpr ε z = 0 ↔ z = 0 := by
  rw [cmpr, smul_eq_zero, or_iff_right (inv_ne_zero (Real.sqrt_pos.2 (cmpr_pos _ _)).ne')]

theorem cmpr_mul (ε : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : Circle) : cmpr ε ((ρ : ℂ) * θ) = ((ρ / √(1 + ε ^ 2 * ρ ^ 2) : ℝ) : ℂ) * θ := by
  rw [cmpr, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ, Complex.real_smul]
  push_cast; ring

theorem continuous_cmpr : Continuous fun p : ℝ × ℂ => cmpr p.1 p.2 := contDiff_cmpr.continuous

theorem tendsto_cmpr {ι : Type*} {l : Filter ι} {ε : ι → ℝ} (hε : Tendsto ε l (𝓝 0)) (w : ℂ) : Tendsto (fun p : ι × ℂ => cmpr (ε p.1) p.2) (l ×ˢ 𝓝 w) (𝓝 w) := by
  have h1 : Tendsto (fun p : ι × ℂ => (ε p.1, p.2)) (l ×ˢ 𝓝 w) (𝓝 ((0 : ℝ), w)) := Tendsto.prodMk_nhds (hε.comp tendsto_fst) tendsto_snd
  have h2 := continuous_cmpr.tendsto ((0 : ℝ), w)
  have e : cmpr 0 w = w := by rw [cmpr_zero]
  have h3 := h2.comp h1
  beta_reduce at h3
  rw [e] at h3
  exact h3

/-- The differential is invertible. -/
theorem isInvertible_cmpr (ε : ℝ) (z : ℂ) : (fderiv ℝ (cmpr ε) z).IsInvertible := by
  have h1 := ((contDiff_cmpr' ε).differentiable (by simp) z).hasFDerivAt
  have h2 : DifferentiableAt ℝ (xpd ε) (cmpr ε z) := by
    have h3 : 0 < 1 - ε ^ 2 * ‖cmpr ε z‖ ^ 2 := by linarith [norm_cmpr_lt ε z]
    have h4 : ContDiffAt ℝ ∞ (fun y : ℂ => 1 - ε ^ 2 * ‖y‖ ^ 2) (cmpr ε z) := (contDiff_const.sub (contDiff_const.mul (contDiff_id.norm_sq ℝ))).contDiffAt
    exact (((h4.sqrt h3.ne').inv (Real.sqrt_pos.2 h3).ne').smul contDiffAt_id).differentiableAt (by simp)
  have h3 : HasFDerivAt (fun w => w) ((fderiv ℝ (xpd ε) (cmpr ε z)).comp (fderiv ℝ (cmpr ε) z)) z :=
    (h2.hasFDerivAt.comp z h1).congr_of_eventuallyEq (Eventually.of_forall fun w => (xpd_cmpr ε w).symm)
  have h4 := h3.unique (hasFDerivAt_id z)
  have hi : Injective (fderiv ℝ (cmpr ε) z : ℂ →ₗ[ℝ] ℂ) :=
    LeftInverse.injective (g := fderiv ℝ (xpd ε) (cmpr ε z)) fun v => congrArg (fun T : ℂ →L[ℝ] ℂ => T v) h4
  exact ⟨(LinearEquiv.ofInjectiveEndo _ hi).toContinuousLinearEquiv, ContinuousLinearMap.ext fun v => rfl⟩

/-! ## The structures -/

/-- The structure `(c_ε ∘ h)^* i`. -/
def cmprStr (h : ℂ → ℂ) (ε : ℝ) (z : ℂ) : ℂ →L[ℝ] ℂ := (fderiv ℝ (fun z => cmpr ε (h z)) z).inverse.comp (mulIC.comp (fderiv ℝ (fun z => cmpr ε (h z)) z))

variable {h : ℂ → ℂ} {z : ℂ}

theorem fderiv_cmpr_comp (ε : ℝ) (hh : ContDiffAt ℝ ∞ h z) : fderiv ℝ (fun z => cmpr ε (h z)) z = (fderiv ℝ (cmpr ε) (h z)).comp (fderiv ℝ h z) :=
  fderiv_comp (g := cmpr ε) z ((contDiff_cmpr' ε).differentiable (by simp) _) (hh.differentiableAt (by simp))

theorem isInvertible_cmpr_comp (ε : ℝ) (hh : ContDiffAt ℝ ∞ h z) (hi : (fderiv ℝ h z).IsInvertible) : (fderiv ℝ (fun z => cmpr ε (h z)) z).IsInvertible := by
  rw [fderiv_cmpr_comp ε hh]; exact (isInvertible_cmpr ε _).comp hi

theorem fderiv_cmprStr (ε : ℝ) (hh : ContDiffAt ℝ ∞ h z) (hi : (fderiv ℝ h z).IsInvertible) (v : ℂ) :
    fderiv ℝ (fun z => cmpr ε (h z)) z (cmprStr h ε z v) = Complex.I * fderiv ℝ (fun z => cmpr ε (h z)) z v := by
  obtain ⟨e, he⟩ := isInvertible_cmpr_comp ε hh hi
  rw [cmprStr, ← he, ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply _

/-- **The structures converge.** -/
theorem pointJetConv_cmprStr {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (hh' : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ h y) (hi : (fderiv ℝ h z).IsInvertible)
    (hol : ∀ᶠ y in 𝓝 z, ∀ v, fderiv ℝ h y (Complex.I * v) = Complex.I * fderiv ℝ h y v) :
    PointJetConv ⊤ atTop (fun n => cmprStr h (ε n)) (fun _ => mulIC) z := by
  have hh := hh'.self_of_nhds
  have hid : PointJetConv ⊤ atTop (fun (_ : ℕ) (z : ℂ) => h z) (fun z => h z) z := PointJetConv.const hh'
  have j1 : PointJetConv ⊤ atTop (fun n z => cmpr (ε n) (h z)) (fun z => cmpr 0 (h z)) z :=
    PointJetConv.smooth_comp (g₂ := fun p : ℝ × ℂ => cmpr p.1 p.2) (g := fun z : ℂ => ((0 : ℝ), h z)) (Eventually.of_forall fun p => contDiff_cmpr.contDiffAt) ((PointJetConv.of_const hε).prodMk hid)
  have j2 := j1.fderiv_top
  have j3 : PointJetConv ⊤ atTop (fun n z => (fderiv ℝ (fun z => cmpr (ε n) (h z)) z).inverse) (fun z => (fderiv ℝ (fun z => cmpr 0 (h z)) z).inverse) z := by
    refine PointJetConv.smooth_comp (g := fun z => fderiv ℝ (fun z => cmpr 0 (h z)) z) ?_ j2
    filter_upwards [ContinuousLinearEquiv.isOpen.mem_nhds (isInvertible_cmpr_comp 0 hh hi)] with T hT
    obtain ⟨e, rfl⟩ := hT
    exact contDiffAt_map_inverse e
  have j4 : PointJetConv ⊤ atTop (fun (_ : ℕ) (_ : ℂ) => mulIC) (fun _ => mulIC) z := PointJetConv.const (Eventually.of_forall fun _ => contDiffAt_const)
  have hi' : ∀ᶠ y in 𝓝 z, (fderiv ℝ h y).IsInvertible := (hh.fderiv_right (m := 0) (by simp)).continuousAt.eventually (ContinuousLinearEquiv.isOpen.mem_nhds hi)
  refine (j3.clm_comp (j4.clm_comp j2)).congr (Eventually.of_forall fun _ => rfl) ?_
  filter_upwards [hi', hol] with y hy hy'
  have h1 : (fun z => cmpr 0 (h z)) = h := by rw [cmpr_zero]
  rw [h1]
  refine ContinuousLinearMap.ext fun v => ?_
  change Complex.I * v = (fderiv ℝ h y).inverse (Complex.I * fderiv ℝ h y v)
  rw [← hy']
  obtain ⟨e, he⟩ := hy
  rw [← he, ContinuousLinearMap.inverse_equiv]
  exact (e.symm_apply_apply _).symm

end SFT
