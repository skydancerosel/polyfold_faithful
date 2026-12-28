import SFT.Examples.PantsUniqueTube
import SFT.Examples.MappingTorusStrip

/-!
# The coordinate `a + it` of a holomorphic sphere with three punctures

Let `(a, u)` be a holomorphic map of `ℂ ∖ {0, 1}` to `ℝ × Q_A`, as in Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §3.1, with negative ends of period `1` at `0` and `1`, and a positive end of period `2` at `∞`.

* `EigenBasis.PantsMap`: such maps.
* **`PantsMap.lift_smooth`, `lift_eq`**: lifts to `ℝ³` are smooth and satisfy the equation in the coordinates `t, U, S`.
* **`PantsMap.exists_const`**: `e^{2π(a + it)} = C z (1 - z)`: the function `e^{2π(a + it)} / (z (1 - z))` is bounded and holomorphic.
* **`PantsMap.a_eq`, `t_lift`**: so `a = (1/2π) log |z (z - 1)| + c`, and for lifts `t` is a branch of `(1/2π) arg (z (1 - z)) + θ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff MatrixGroups
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT

open Pants hiding dt pt
open MappingTorus E3 QuotientMfd

local notation "pt" => Pants.pt

variable {A : SL(2, ℤ)}

namespace EigenBasis

/-- **Holomorphic maps of the sphere with the punctures `0, 1, ∞`** to `ℝ × Q_A`, with negative ends at `P₀`, `P₁` of period `1` and a positive end at `P₂` of period `2`. -/
structure PantsMap (e : EigenBasis A) (P₀ P₁ P₂ : PeriodicOrbit E3 (MappingTorus A)) (δ₀ δ₁ δ₂ : ℝ) (a : dom.S → ℝ) (u : dom.S → MappingTorus A) : Prop where
  smooth_a : ∀ y ∉ punct, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ a y
  smooth_u : ∀ y ∉ punct, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ u y
  hol : ∀ y ∉ punct, ∀ v, dom.tmap a u y (dom.j.J y v) = e.mappingTorusJ.Jtilde (u y) (dom.tmap a u y v)
  T₀ : P₀.T = 1
  T₁ : P₁.T = 1
  T₂ : P₂.T = 2
  end₀ : ∃ c, ∃ γ ∈ P₀.reps, dom.EndRep 3 δ₀ (-1) P₀ a u (chP (pt 0)) c γ
  end₁ : ∃ c, ∃ γ ∈ P₁.reps, dom.EndRep 3 δ₁ (-1) P₁ a u (chP (pt 1)) c γ
  end₂ : ∃ c, ∃ γ ∈ P₂.reps, dom.EndRep 3 δ₂ 1 P₂ a u (chP inft) c γ

/-! ## 1. Polar coordinates at the punctures -/

theorem polar_zero (x : ℝ × ℝ) : dom.polar (chP (pt 0)) x = pt (expPolar x) := by
  change (chP (pt 0)).symm (expPolar x) = _; rw [chP, if_neg (pt_ne_inft 0), Zc_pt, Zs_symm, add_zero]
theorem polar_one (x : ℝ × ℝ) : dom.polar (chP (pt 1)) x = pt (expPolar x + 1) := by
  change (chP (pt 1)).symm (expPolar x) = _; rw [chP, if_neg (pt_ne_inft 1), Zc_pt, Zs_symm]
theorem polar_inft (x : ℝ × ℝ) : dom.polar (chP inft) x = pt (expPolar x)⁻¹ := by
  change (chP inft).symm (expPolar x) = _; rw [chP, if_pos rfl, pt_inv (expPolar_ne_zero x)]

/-- Every `z ≠ 0` is `e^{-2π(s + it)}`. -/
theorem exists_expPolar {z : ℂ} (hz : z ≠ 0) : expPolar (-Real.log ‖z‖ / (2 * Real.pi), -Complex.arg z / (2 * Real.pi)) = z := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [expPolar, ← Complex.exp_log hz]
  congr 1
  refine Eq.trans ?_ (Complex.re_add_im (Complex.log z))
  rw [Complex.log_re, Complex.log_im, Complex.exp_log hz]
  push_cast
  field_simp
  ring

namespace PantsMap

open EigenBasis.PantsLift (aM aM_pt)

variable {e : EigenBasis A} {P₀ P₁ P₂ : PeriodicOrbit E3 (MappingTorus A)} {δ₀ δ₁ δ₂ : ℝ} {a : dom.S → ℝ} {u : dom.S → MappingTorus A} (h : e.PantsMap P₀ P₁ P₂ δ₀ δ₁ δ₂ a u)
include h

/-! ## 2. The equation for lifts -/

theorem contMDiffAt_u {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E3) ∞ (fun z => u (pt z)) z := by
  refine ContMDiffAt.comp (g := u) z (h.smooth_u _ (not_punct.2 ⟨z, h0, h1, rfl⟩)) ?_
  have := hol_Zc.smooth_symm z (by rw [Zc_target]; trivial)
  exact this.congr_of_eventuallyEq (Eventually.of_forall fun w => (Zc_symm w).symm)

theorem contDiffAt_a {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) : ContDiffAt ℝ ∞ (fun z => a (pt z)) z := by
  refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := a) z (h.smooth_a _ (not_punct.2 ⟨z, h0, h1, rfl⟩)) ?_)
  have := hol_Zc.smooth_symm z (by rw [Zc_target]; trivial)
  exact this.congr_of_eventuallyEq (Eventually.of_forall fun w => (Zc_symm w).symm)

/-- **Lifts are smooth.** -/
theorem lift_smooth {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) {F : ℂ → E3} (hc : ContinuousAt F z) (hF : ∀ᶠ w in 𝓝 z, proj (DeckGroup A) (F w) = u (pt w)) : ContDiffAt ℝ ∞ F z := by
  obtain ⟨σ, a1, a2⟩ := MappingTorus.exists_section (A := A) (F z)
  rw [hF.self_of_nhds] at a2
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E3) ∞ (fun w => σ (u (pt w))) z := ContMDiffAt.comp (g := σ) z a2.self_of_nhds.1 (h.contMDiffAt_u h0 h1)
  refine (contMDiffAt_iff_contDiffAt.1 h2).congr_of_eventuallyEq ?_
  filter_upwards [hc.eventually a1, hF] with w b1 b2
  rw [← b2, b1]

/-- **The equation for lifts** in the coordinates `t, U, S`. -/
theorem lift_eq {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) {F : ℂ → E3} (hc : ContinuousAt F z) (hF : ∀ᶠ w in 𝓝 z, proj (DeckGroup A) (F w) = u (pt w)) (c : ℂ) :
    fderiv ℝ (fun z => a (pt z)) z (Complex.I * c) = -t (fderiv ℝ F z c) ∧ t (fderiv ℝ F z (Complex.I * c)) = fderiv ℝ (fun z => a (pt z)) z c ∧
      e.U (fderiv ℝ F z (Complex.I * c)) = -(Real.exp (2 * e.μ * t (F z)) * e.S (fderiv ℝ F z c)) ∧ e.S (fderiv ℝ F z (Complex.I * c)) = Real.exp (-(2 * e.μ * t (F z))) * e.U (fderiv ℝ F z c) := by
  obtain ⟨g, b1, b2⟩ := exists_hasMFDerivAt_proj (A := A) (F z)
  have hy : pt z ∉ punct := not_punct.2 ⟨z, h0, h1, rfl⟩
  have hd := (h.lift_smooth h0 h1 hc hF).differentiableAt (by simp)
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E3) (fun w => u (pt w)) z ((mapL (A ^ g.k)).comp (fderiv ℝ F z)) :=
    (HasMFDerivAt.comp z b2 hd.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq (hF.mono fun w hw => hw.symm)
  have h3 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) Zc (pt z) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) Zc (pt z)) := ((hol_Zc.smooth _ (pt_mem z)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h4 := (HasMFDerivAt.comp (g := fun w => u (pt w)) (pt z) (by rw [Zc_pt]; exact h2) h3).congr_of_eventuallyEq (f₁ := u) (by
    filter_upwards [Zc.open_source.mem_nhds (pt_mem z)] with y hy
    exact congrArg u (pt_Zc (mem_Zc.1 hy)).symm)
  have ha : ∀ v : E2, dom.d a (pt z) v = fderiv ℝ (fun z => a (pt z)) z (dom.dφ Zc (pt z) v) := fun v =>
    (areaMD_comp_chart (X := Xs) (κ := Zc) (g := a) (G := fun z => a (pt z)) hol_Zc.holChart (pt_mem z) ((Zc_pt z).symm ▸ (h.contDiffAt_a h0 h1).differentiableAt (by simp))
      (by filter_upwards [Zc.open_source.mem_nhds (pt_mem z)] with y hy using congrArg a (pt_Zc (mem_Zc.1 hy)).symm) v).trans
      (congrArg (fun w => fderiv ℝ (fun z => a (pt z)) w (dom.dφ Zc (pt z) v)) (Zc_pt z))
  have ht : ∀ v : E2, dom.tmap a u (pt z) v = ((fderiv ℝ (fun z => a (pt z)) z (dom.dφ Zc (pt z) v), mapL (A ^ g.k) (fderiv ℝ F z (dom.dφ Zc (pt z) v))) : ℝ × E3) := fun v =>
    Prod.ext (ha v) (congrArg (fun T : E2 →L[ℝ] E3 => T v) h4.mfderiv)
  obtain ⟨v, hv⟩ := areaMD_surjective (X := Xs) hol_Zc.holChart (pt_mem z) c
  have hv : dom.dφ Zc (pt z) v = c := hv
  have hj : dom.dφ Zc (pt z) (dom.j.J (pt z) v) = Complex.I * c := ((hol_Zc.2.2 _ (pt_mem z)).2 v).trans (congrArg (Complex.I * ·) hv)
  have h5 := (ht _).symm.trans ((h.hol _ hy v).trans (congrArg (fun x : ℝ × E3 => e.mappingTorusJ.Jtilde (u (pt z)) x) (ht v)))
  rw [hj, hv] at h5
  refine e.jtilde_lift_eq b1 ?_
  rw [DeckGroup.fderiv_smul, hF.self_of_nhds]
  exact h5

/-- Lifts near a point. -/
theorem exists_lift_near {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) : ∃ F : ℂ → E3, ContinuousAt F z ∧ ∀ᶠ w in 𝓝 z, proj (DeckGroup A) (F w) = u (pt w) := by
  obtain ⟨z₀, hz₀⟩ := surjective_proj (Γ := DeckGroup A) (u (pt z))
  obtain ⟨σ, -, a2⟩ := MappingTorus.exists_section (A := A) z₀
  rw [hz₀] at a2
  have hu := (h.contMDiffAt_u h0 h1).continuousAt
  exact ⟨fun w => σ (u (pt w)), ContinuousAt.comp (g := σ) a2.self_of_nhds.1.continuousAt hu, (hu.eventually a2).mono fun w hw => hw.2⟩

/-! ## 3. The function `e^{2π(a + it)}` -/

omit h in
/-- `e^{2π(r + it)}` at a point of `Q_A`. -/
def expT (r : ℝ) (q : MappingTorus A) : ℂ := Complex.exp (2 * Real.pi * (r + t (lift q) * Complex.I))

omit h in
theorem exp_add_int (r s : ℝ) (k : ℤ) : Complex.exp (2 * Real.pi * (r + ((s + k : ℝ) : ℂ) * Complex.I)) = Complex.exp (2 * Real.pi * (r + s * Complex.I)) := by
  rw [show (2 * Real.pi * (r + ((s + k : ℝ) : ℂ) * Complex.I) : ℂ) = 2 * Real.pi * (r + s * Complex.I) + k * (2 * Real.pi * Complex.I) by push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

omit h in
theorem expT_proj (r : ℝ) (x : E3) : expT r (proj (DeckGroup A) x) = Complex.exp (2 * Real.pi * (r + t x * Complex.I)) := by
  obtain ⟨g, hg⟩ := proj_eq_iff.1 (proj_lift (proj (DeckGroup A) x))
  have h1 : t (lift (proj (DeckGroup A) x)) = t x + g.k := by rw [← hg]; rfl
  rw [expT, h1, exp_add_int]

omit h in
theorem norm_exp (r s : ℝ) : ‖Complex.exp (2 * Real.pi * (r + s * Complex.I))‖ = Real.exp (2 * Real.pi * r) := by
  rw [Complex.norm_exp]; simp

omit h in
theorem exp_eq_exp {r s r' s' : ℝ} (h : Complex.exp (2 * Real.pi * (r + s * Complex.I)) = Complex.exp (2 * Real.pi * (r' + s' * Complex.I))) : r = r' ∧ ∃ k : ℤ, s = s' + k := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h2 : (r + s * Complex.I : ℂ) = r' + ((s' + k : ℝ) : ℂ) * Complex.I := by
    have h3 : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    apply mul_left_cancel₀ h3
    rw [hk]; push_cast; ring
  exact ⟨by simpa using congrArg Complex.re h2, k, by simpa using congrArg Complex.im h2⟩

theorem differentiableAt_expT {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) : DifferentiableAt ℂ (fun z => expT (a (pt z)) (u (pt z))) z := by
  obtain ⟨F, hc, hF⟩ := h.exists_lift_near h0 h1
  have hd := ((h.lift_smooth h0 h1 hc hF).differentiableAt (by simp)).hasFDerivAt
  have ha := ((h.contDiffAt_a h0 h1).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fun w => ((a (pt w) : ℝ) : ℂ) + (t (F w) : ℂ) * Complex.I) (Complex.ofRealCLM ∘L fderiv ℝ (fun z => a (pt z)) z + (ContinuousLinearMap.mul ℝ ℂ Complex.I) ∘L Complex.ofRealCLM ∘L (coordL 1 none) ∘L fderiv ℝ F z) z := by
    have b1 := Complex.ofRealCLM.hasFDerivAt.comp z ha
    have b2 := (ContinuousLinearMap.mul ℝ ℂ Complex.I).hasFDerivAt.comp z (Complex.ofRealCLM.hasFDerivAt.comp z ((coordL 1 none).hasFDerivAt.comp z hd))
    exact (b1.add b2).congr_of_eventuallyEq (Eventually.of_forall fun w => congrArg _ (mul_comm _ _))
  have h3 : DifferentiableAt ℂ (fun w => ((a (pt w) : ℝ) : ℂ) + (t (F w) : ℂ) * Complex.I) z := by
    refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨h2.differentiableAt, ?_⟩
    rw [h2.fderiv]
    obtain ⟨e1, e2, -⟩ := h.lift_eq h0 h1 hc hF 1
    rw [mul_one] at e1 e2
    change ((fderiv ℝ (fun z => a (pt z)) z Complex.I : ℝ) : ℂ) + Complex.I * ((t (fderiv ℝ F z Complex.I) : ℝ) : ℂ) = Complex.I • (((fderiv ℝ (fun z => a (pt z)) z 1 : ℝ) : ℂ) + Complex.I * ((t (fderiv ℝ F z 1) : ℝ) : ℂ))
    rw [e1, e2, smul_eq_mul, mul_add, ← mul_assoc, Complex.I_mul_I]; push_cast; ring
  refine ((h3.const_mul (2 * Real.pi : ℂ)).cexp).congr_of_eventuallyEq ?_
  filter_upwards [hF] with w hw
  rw [← hw, expT_proj]

omit h in
/-- The growth of `a` at an end. -/
theorem growth {φ : OpenPartialHomeomorph dom.S ℂ} {δ ε : ℝ} {P : PeriodicOrbit E3 (MappingTorus A)} (hP : ∃ c, ∃ γ ∈ P.reps, dom.EndRep 3 δ ε P a u φ c γ) : ∃ C r : ℝ, 0 < r ∧ ∀ w : ℂ, w ≠ 0 → ‖w‖ < r → Real.exp (2 * Real.pi * a (φ.symm w)) ≤ C * Real.exp (-(ε * P.T) * Real.log ‖w‖) := by
  obtain ⟨c, γ, -, h1⟩ := hP
  obtain ⟨s, hs⟩ := eventually_lt_of_end le_rfl h1.a_cls (one_pos)
  refine ⟨Real.exp (2 * Real.pi * (c + 1)), Real.exp (-2 * Real.pi * s), Real.exp_pos _, fun w hw hr => ?_⟩
  have hπ := Real.pi_pos
  have h2 : s ≤ -Real.log ‖w‖ / (2 * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]
    have := (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hw)).2 hr
    linarith
  have h3 := (abs_lt.1 (hs (-Real.log ‖w‖ / (2 * Real.pi), -Complex.arg w / (2 * Real.pi)) h2)).2
  rw [NodedSurface.polar, exists_expPolar hw] at h3
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h4 : ε * P.T * (-Real.log ‖w‖ / (2 * Real.pi)) * (2 * Real.pi) = -(ε * P.T) * Real.log ‖w‖ := by field_simp
  have h5 : a (φ.symm w) < ε * P.T * (-Real.log ‖w‖ / (2 * Real.pi)) + c + 1 := by
    change a (φ.symm w) - (ε * P.T * (-Real.log ‖w‖ / (2 * Real.pi)) + c) < 1 at h3
    linarith
  nlinarith [mul_lt_mul_of_pos_left h5 (show 0 < 2 * Real.pi by positivity)]

/-- **`e^{2π(a + it)} = C z (1 - z)`.** -/
theorem exists_const : ∃ C : ℂ, C ≠ 0 ∧ ∀ z, z ≠ 0 → z ≠ 1 → expT (a (pt z)) (u (pt z)) = C * (z * (1 - z)) := by
  let G : ℂ → ℂ := fun z => expT (a (pt z)) (u (pt z)) / (z * (1 - z))
  have hG : ∀ z, z ≠ 0 → z ≠ 1 → DifferentiableAt ℂ G z := fun z h0 h1 => (h.differentiableAt_expT h0 h1).div (by fun_prop) (mul_ne_zero h0 (sub_ne_zero.2 h1.symm))
  have hn : ∀ z, ‖G z‖ = Real.exp (2 * Real.pi * a (pt z)) / (‖z‖ * ‖1 - z‖) := fun z => by rw [norm_div, norm_mul, expT, norm_exp]
  -- bounds at the punctures
  obtain ⟨C₀, r₀, r0, b0⟩ := growth h.end₀
  obtain ⟨C₁, r₁, r1, b1⟩ := growth h.end₁
  obtain ⟨C₂, r₂, r2, b2⟩ := growth h.end₂
  have hC : ∀ {C x y : ℝ}, 0 < x → 0 < y → y ≤ C * x → 0 ≤ C := fun {C x y} hx hy h => by
    by_contra hC; push Not at hC; nlinarith
  have k0 : ∀ z, z ≠ 0 → ‖z‖ < min r₀ (1 / 2) → ‖G z‖ ≤ C₀ * 2 := fun z hz hr => by
    have h2 := b0 z hz (hr.trans_le (min_le_left _ _))
    rw [show (chP (pt 0)).symm z = pt z by rw [chP, if_neg (pt_ne_inft 0), Zc_pt, Zs_symm, add_zero], h.T₀, show -(-1 * (1 : ℝ)) = 1 by norm_num, one_mul, Real.exp_log (norm_pos_iff.2 hz)] at h2
    have h3 : (1 : ℝ) / 2 ≤ ‖1 - z‖ := by
      have := norm_sub_norm_le (1 : ℂ) z
      rw [norm_one] at this; linarith [hr.trans_le (min_le_right _ _)]
    have hzp := norm_pos_iff.2 hz
    rw [hn, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (hC hzp (Real.exp_pos _) h2) hzp.le]
  have k1 : ∀ z, z ≠ 1 → ‖z - 1‖ < min r₁ (1 / 2) → ‖G z‖ ≤ C₁ * 2 := fun z hz hr => by
    have hz' := sub_ne_zero.2 hz
    have h2 := b1 (z - 1) hz' (hr.trans_le (min_le_left _ _))
    rw [show (chP (pt 1)).symm (z - 1) = pt z by rw [chP, if_neg (pt_ne_inft 1), Zc_pt, Zs_symm, sub_add_cancel], h.T₁, show -(-1 * (1 : ℝ)) = 1 by norm_num, one_mul, Real.exp_log (norm_pos_iff.2 hz')] at h2
    have h3 : (1 : ℝ) / 2 ≤ ‖z‖ := by
      have := norm_sub_norm_le (1 : ℂ) (1 - z)
      rw [norm_one, sub_sub_cancel, norm_sub_rev] at this; linarith [hr.trans_le (min_le_right _ _)]
    have hzp := norm_pos_iff.2 hz'
    rw [hn, norm_sub_rev 1 z, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (hC hzp (Real.exp_pos _) h2) hzp.le]
  have k2 : ∀ z : ℂ, max (r₂⁻¹) 2 < ‖z‖ → ‖G z‖ ≤ C₂ * 2 := fun z hz => by
    have hz2 : 2 < ‖z‖ := (le_max_right _ _).trans_lt hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
    have h2 := b2 z⁻¹ (inv_ne_zero hz0) (by rw [norm_inv]; exact inv_lt_of_inv_lt₀ r2 ((le_max_left _ _).trans_lt hz))
    rw [show (chP inft).symm z⁻¹ = pt z by rw [chP, if_pos rfl, pt_inv (inv_ne_zero hz0), inv_inv], h.T₂, norm_inv, Real.log_inv, show -(1 * (2 : ℝ)) * -Real.log ‖z‖ = Real.log ‖z‖ + Real.log ‖z‖ by ring, Real.exp_add, Real.exp_log (norm_pos_iff.2 hz0)] at h2
    have h3 : ‖z‖ / 2 ≤ ‖1 - z‖ := by
      have := norm_sub_norm_le z 1
      rw [norm_one, norm_sub_rev] at this; linarith
    have hzp := norm_pos_iff.2 hz0
    have hC2 := hC (mul_pos hzp hzp) (Real.exp_pos _) h2
    rw [hn, div_le_iff₀ (by nlinarith)]
    nlinarith [mul_le_mul_of_nonneg_left h3 (mul_nonneg hC2 hzp.le)]
  -- removable singularities
  have bd : ∀ {c : ℂ} {f : ℂ → ℂ} {r M : ℝ}, 0 < r → (∀ z ∈ ball c r \ {c}, DifferentiableAt ℂ f z) → (∀ z ∈ ball c r \ {c}, ‖f z‖ ≤ M) → ∃ f' : ℂ → ℂ, (∀ z, z ≠ c → f' z = f z) ∧ DifferentiableAt ℂ f' c := fun {c f r M} hr hd hM =>
    ⟨_, fun z hz => update_of_ne hz _ _, (Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds c hr) (fun z hz => (hd z hz).differentiableWithinAt) ⟨M, by rintro _ ⟨z, hz, rfl⟩; exact hM z hz⟩).differentiableAt (ball_mem_nhds c hr)⟩
  have hball : ∀ z ∈ ball (0 : ℂ) (1 / 2) \ {0}, z ≠ 0 ∧ z ≠ 1 := fun z hz => ⟨hz.2, fun h1 => by have := hz.1; rw [h1, mem_ball_zero_iff, norm_one] at this; norm_num at this⟩
  have hball' : ∀ z ∈ ball (1 : ℂ) (1 / 2) \ {1}, z ≠ 0 ∧ z ≠ 1 := fun z hz => ⟨fun h1 => by have := hz.1; rw [h1, mem_ball, dist_eq_norm, zero_sub, norm_neg, norm_one] at this; norm_num at this, hz.2⟩
  obtain ⟨G', g1, g2⟩ := bd (c := 0) (f := G) (r := min r₀ (1 / 2)) (M := C₀ * 2) (by positivity) (fun z hz => by
    have := hball z ⟨ball_subset_ball (min_le_right _ _) hz.1, hz.2⟩; exact hG z this.1 this.2) fun z hz => k0 z hz.2 (mem_ball_zero_iff.1 hz.1)
  have g3 : ∀ z, z ≠ 1 → DifferentiableAt ℂ G' z := fun z h1 => by
    by_cases h0 : z = 0
    · rw [h0]; exact g2
    · exact (hG z h0 h1).congr_of_eventuallyEq (Filter.mem_of_superset (isOpen_ne.mem_nhds h0) fun w hw => g1 w hw)
  obtain ⟨G'', q1, q2⟩ := bd (c := 1) (f := G') (r := min r₁ (1 / 2)) (M := C₁ * 2) (by positivity) (fun z hz => g3 z hz.2) fun z hz => by
    have := hball' z ⟨ball_subset_ball (min_le_right _ _) hz.1, hz.2⟩
    rw [g1 z this.1]; exact k1 z hz.2 (by simpa [dist_eq_norm] using hz.1)
  have q3 : Differentiable ℂ G'' := fun z => by
    by_cases h1 : z = 1
    · rw [h1]; exact q2
    · exact (g3 z h1).congr_of_eventuallyEq (Filter.mem_of_superset (isOpen_ne.mem_nhds h1) fun w hw => q1 w hw)
  have q4 : ∀ z, z ≠ 0 → z ≠ 1 → G'' z = G z := fun z h0 h1 => (q1 z h1).trans (g1 z h0)
  have q5 : Bornology.IsBounded (range G'') := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (max (r₂⁻¹) 2)).exists_bound_of_continuousOn q3.continuous.continuousOn
    refine isBounded_iff_forall_norm_le.2 ⟨max M (C₂ * 2), ?_⟩
    rintro _ ⟨z, rfl⟩
    by_cases hz : ‖z‖ ≤ max (r₂⁻¹) 2
    · exact (hM z (by simpa using hz)).trans (le_max_left _ _)
    · push Not at hz
      have hz2 : 2 < ‖z‖ := (le_max_right _ _).trans_lt hz
      rw [q4 z (fun h => by rw [h, norm_zero] at hz2; linarith) (fun h => by rw [h, norm_one] at hz2; linarith)]
      exact (k2 z hz).trans (le_max_right _ _)
  refine ⟨G'' 0, fun h2 => ?_, fun z h0 h1 => ?_⟩
  · have h3 := (q3.apply_eq_apply_of_bounded q5 2 0).trans h2
    rw [q4 2 (by norm_num) (by norm_num)] at h3
    exact div_ne_zero (Complex.exp_ne_zero _) (by norm_num) h3
  · rw [← q3.apply_eq_apply_of_bounded q5 z 0, q4 z h0 h1]
    exact (div_mul_cancel₀ _ (mul_ne_zero h0 (sub_ne_zero.2 h1.symm))).symm

/-! ## 4. The functions `a` and `t` -/

omit h in
/-- The branches of `t`: the functions `τ` with `e^{2πiτ} = z (1 - z) / |z (1 - z)|`. -/
def IsArg (τ : ℂ → ℝ) (z : ℂ) : Prop := Complex.exp (2 * Real.pi * ((aM (pt z) : ℝ) + τ z * Complex.I)) = z * (1 - z)

omit h in
theorem exp_arg {z : ℂ} (hz : z ≠ 0) : Complex.exp (Real.log ‖z‖ + Complex.arg z * Complex.I) = z := by
  have := Complex.exp_log hz
  rwa [← Complex.re_add_im (Complex.log z), Complex.log_re, Complex.log_im] at this

omit h in
theorem isArg_tD {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) : IsArg tD z := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h2 := sub_ne_zero.2 h1.symm
  refine Eq.trans ?_ (congrArg₂ (· * ·) (exp_arg h0) (exp_arg h2))
  rw [aM_pt, tD, ← Complex.exp_add, norm_sub_rev z 1]
  congr 1; push_cast; field_simp; ring

omit h in
theorem isArg_t0 {z : ℂ} (h1 : z ≠ 1) (hz : z.re < 0) : IsArg t0 z := by
  have h0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have h2 := isArg_tD h0 h1
  rw [IsArg, tD_eq_t0 hz] at h2
  have h3 : up z = 1 ∨ up z = 0 := by unfold up; split_ifs <;> simp
  rw [IsArg, ← h2]
  rcases h3 with h3 | h3 <;> rw [h3]
  · simp
  · rw [← exp_add_int _ (t0 z + 0 - 1) 1]; simp

omit h in
theorem isArg_t1 {z : ℂ} (hz : 1 < z.re) : IsArg t1 z := by
  have h0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz; linarith
  have h1 : z ≠ 1 := fun h => by rw [h] at hz; simp at hz
  have h2 := isArg_tD h0 h1
  rw [IsArg, tD_eq_t1 hz] at h2
  have h3 : up z = 1 ∨ up z = 0 := by unfold up; split_ifs <;> simp
  rw [IsArg, ← h2]
  rcases h3 with h3 | h3 <;> rw [h3]
  · simp
  · rw [← exp_add_int _ (t1 z) 1]; simp

/-- **`a` and `t` of the curve.** There are constants `c, θ` with `a = (1/2π) log |z (z - 1)| + c`, and `t = τ + θ` modulo `ℤ` for the branches `τ`. -/
theorem exists_shift : ∃ c θ : ℝ, (∀ z, z ≠ 0 → z ≠ 1 → a (pt z) = aM (pt z) + c) ∧ ∀ (τ : ℂ → ℝ) (z : ℂ), z ≠ 0 → z ≠ 1 → IsArg τ z → ∀ x : E3, proj (DeckGroup A) x = u (pt z) → ∃ k : ℤ, t x = τ z + θ + k := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  obtain ⟨C, hC, h2⟩ := h.exists_const
  have h3 : C = Complex.exp (2 * Real.pi * ((Real.log ‖C‖ / (2 * Real.pi) : ℝ) + (Complex.arg C / (2 * Real.pi) : ℝ) * Complex.I)) := by
    conv_lhs => rw [← exp_arg hC]
    congr 1; push_cast; field_simp
  have key : ∀ (τ : ℂ → ℝ) (z : ℂ), z ≠ 0 → z ≠ 1 → IsArg τ z → ∀ x : E3, proj (DeckGroup A) x = u (pt z) → a (pt z) = aM (pt z) + Real.log ‖C‖ / (2 * Real.pi) ∧ ∃ k : ℤ, t x = τ z + Complex.arg C / (2 * Real.pi) + k := fun τ z h0 h1 hτ x hx => by
    have h4 := h2 z h0 h1
    rw [← hx, expT_proj, ← hτ, h3, ← Complex.exp_add, show (2 * Real.pi * ((Real.log ‖C‖ / (2 * Real.pi) : ℝ) + (Complex.arg C / (2 * Real.pi) : ℝ) * Complex.I) + 2 * Real.pi * ((aM (pt z) : ℝ) + τ z * Complex.I) : ℂ) = 2 * Real.pi * ((aM (pt z) + Real.log ‖C‖ / (2 * Real.pi) : ℝ) + (τ z + Complex.arg C / (2 * Real.pi) : ℝ) * Complex.I) by push_cast; ring] at h4
    exact exp_eq_exp h4
  refine ⟨Real.log ‖C‖ / (2 * Real.pi), Complex.arg C / (2 * Real.pi), fun z h0 h1 => ?_, fun τ z h0 h1 hτ x hx => (key τ z h0 h1 hτ x hx).2⟩
  obtain ⟨x, hx⟩ := surjective_proj (Γ := DeckGroup A) (u (pt z))
  exact (key tD z h0 h1 (isArg_tD h0 h1) x hx).1

end PantsMap

end EigenBasis

end SFT
