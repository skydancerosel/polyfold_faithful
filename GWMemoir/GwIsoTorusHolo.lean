import GWMemoir.GwIsoTorusInv
import GWMemoir.CokernelSphere

/-!
# The complex structure of `S_a` is that of its pieces

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (pp. 13–14: the glued
surface `S_a` carries the complex structure `j(a)` of the core `S \ (D_x ∪ D_y)` and of the
neck `Z_a`), for the glued torus `gwIsoT_surf` at the self-node of `sphereNode`.

The structure of `S_a` is read from the torus `T_a` through `Φ_a`.  This file checks that it is
the one of the pieces.

* **`gwIsoT_pi_mfderiv`**: the projection `π : ℂ → T_a` has derivative `E` (the identification
  `ℂ ≅ E2`) in the charts; so the neck coordinate `s + it` of `Z_a` is a holomorphic
  coordinate of `S_a` (`gwIsoT_Phi_cyl_pi`: `Φ_a([s, t]) = π(s + 1 + it)`).
* `gwIsoT_Pm_eq_pi`: `P(z) = π(ζ)` whenever `e^{-2πζ} = z`.
* **`gwIsoT_core_holo`**: the inclusion of the core `S² \ (D_x ∪ D_y)` into `S_a` is
  differentiable with a bijective derivative `D` satisfying `D ∘ j_{S²} = j(a) ∘ D`: on the core,
  `j(a)` is the complex structure `jStd` of the sphere.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Neck

section Pi

variable (P : GwIsoTP)

/-- Rigidity with distance hypotheses: lifts `ξᵢ` in one ball of `π(ζᵢ)`, `‖ζ₁ - ζ₂‖ < 1/2`. -/
lemma gwIsoT_rigid' {y : GwIsoTor P} {ζ₁ ζ₂ ξ₁ ξ₂ : ℂ} (hz : ‖ζ₁ - ζ₂‖ < 1 / 2)
    (k1 : ξ₁ ∈ gwIsoT_B P y) (k2 : ξ₂ ∈ gwIsoT_B P y) (e1 : gwIsoT_pi P ξ₁ = gwIsoT_pi P ζ₁)
    (e2 : gwIsoT_pi P ξ₂ = gwIsoT_pi P ζ₂) : ξ₁ - ζ₁ = ξ₂ - ζ₂ := by
  refine gwIsoT_eq_of_close P ?_ ?_
  · rw [map_sub, map_sub, e1, e2, sub_self, sub_self]
  · have hx := gwIsoT_close P k1 k2
    have : ξ₁ - ζ₁ - (ξ₂ - ζ₂) = (ξ₁ - ξ₂) - (ζ₁ - ζ₂) := by ring
    rw [this]
    calc ‖(ξ₁ - ξ₂) - (ζ₁ - ζ₂)‖ ≤ ‖ξ₁ - ξ₂‖ + ‖ζ₁ - ζ₂‖ := norm_sub_le _ _
      _ < 1 := by linarith

/-- **`π` reads `ζ ↦ ζ + k` in the charts** near every point. -/
lemma gwIsoT_pi_written (ζ₀ : ℂ) : ∃ k : ℂ,
    writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ζ₀ (gwIsoT_pi P) =ᶠ[𝓝 ζ₀]
      fun ζ => gwIsoT_E (ζ + k) := by
  set y := gwIsoT_pi P ζ₀
  have hy : y ∈ (gwIsoT_chart P y).source := gwIsoT_mem_chart_source P y
  obtain ⟨k0, e0⟩ := gwIsoT_chart_spec P y y hy
  refine ⟨gwIsoT_E.symm (gwIsoT_chart P y y) - ζ₀, ?_⟩
  have hsrc : gwIsoT_pi P ⁻¹' (gwIsoT_chart P y).source ∈ 𝓝 ζ₀ :=
    (gwIsoT_continuous_pi P).continuousAt.preimage_mem_nhds
      ((gwIsoT_chart P y).open_source.mem_nhds hy)
  filter_upwards [hsrc, Metric.ball_mem_nhds ζ₀ (by norm_num : (0 : ℝ) < 1 / 2)] with ζ hζ hb
  change extChartAt 𝓘(ℝ, E2) y (gwIsoT_pi P ((extChartAt 𝓘(ℝ, ℂ) ζ₀).symm ζ)) = _
  rw [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id,
    gwIsoT_extChart]
  obtain ⟨k1, e1⟩ := gwIsoT_chart_spec P y _ hζ
  have := gwIsoT_rigid' P (by rw [← dist_eq_norm]; exact hb) k1 k0 e1 e0
  rw [show gwIsoT_E.symm (gwIsoT_chart P y y) - ζ₀ =
    gwIsoT_E.symm (gwIsoT_chart P y (gwIsoT_pi P ζ)) - ζ from this.symm]
  simp

lemma gwIsoT_contMDiffAt_pi (ζ₀ : ℂ) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (gwIsoT_pi P) ζ₀ := by
  rw [contMDiffAt_iff]
  refine ⟨(gwIsoT_continuous_pi P).continuousAt, ?_⟩
  obtain ⟨k, hk⟩ := gwIsoT_pi_written P ζ₀
  simp only [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ,
    extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id]
  refine ContDiffAt.congr_of_eventuallyEq ?_ hk
  have : (fun ζ => gwIsoT_E (ζ + k)) = fun ζ => gwIsoT_E ζ + gwIsoT_E k := by
    funext ζ; rw [map_add]
  rw [this]
  exact (gwIsoT_E.toContinuousLinearEquiv.contDiff.add contDiff_const).contDiffAt

/-- **The derivative of `π : ℂ → T` is the identification `E : ℂ ≅ E2`**: `π` is a local
biholomorphism, its local inverses being the charts. -/
theorem gwIsoT_pi_mfderiv (ζ₀ : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (gwIsoT_pi P) ζ₀ =
      gwIsoT_E.toContinuousLinearEquiv.toContinuousLinearMap := by
  have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (gwIsoT_pi P) ζ₀ :=
    (gwIsoT_contMDiffAt_pi P ζ₀).mdifferentiableAt (by simp)
  obtain ⟨k, hk⟩ := gwIsoT_pi_written P ζ₀
  rw [hmd.mfderiv]
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ,
    extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id]
  refine HasFDerivAt.fderiv ?_
  refine HasFDerivAt.congr_of_eventuallyEq ?_ hk
  have h := (gwIsoT_E.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := ζ₀ + k)).comp
    ζ₀ ((hasFDerivAt_id ζ₀).add_const k)
  rw [ContinuousLinearMap.comp_id] at h
  exact h

/-- `π` is holomorphic: `Dπ(i w) = j(Dπ w)`. -/
theorem gwIsoT_pi_holo (ζ₀ w : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (gwIsoT_pi P) ζ₀ (Complex.I * w) =
      gwIsoT_Jc (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (gwIsoT_pi P) ζ₀ w) := by
  rw [gwIsoT_pi_mfderiv]
  change gwIsoT_E (Complex.I * w) = gwIsoT_Jc (gwIsoT_E w)
  rw [gwIsoT_Jc_apply, LinearIsometryEquiv.symm_apply_apply]

/-- **`P(z) = π(ζ)` whenever `e^{-2πζ} = z`.** -/
theorem gwIsoT_Pm_eq_pi {z ζ : ℂ} (hz : z ≠ 0) (h : Complex.exp (-2 * Real.pi * ζ) = z) :
    gwIsoT_Pm P z = gwIsoT_pi P ζ := by
  set ζ' : ℂ := -Complex.log z / (2 * Real.pi)
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h' : Complex.exp (-2 * Real.pi * ζ') = z := by
    rw [show -2 * (Real.pi : ℂ) * ζ' = Complex.log z by simp only [ζ']; field_simp]
    exact Complex.exp_log hz
  have hc : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  have hP : gwIsoT_Pm P z = gwIsoT_pi P ζ' := by
    rw [gwIsoT_Pm]
    have e1 : (gwIsoT_q z).1 + 1 = ζ'.re := by
      simp only [gwIsoT_q, ζ']
      rw [hc, Complex.div_ofReal_re, Complex.neg_re, Complex.log_re]
      ring
    have e2 : (gwIsoT_q z).2 = ((ζ'.im : ℝ) : S1) := by
      simp only [gwIsoT_q, ζ']
      rw [hc, Complex.div_ofReal_im, Complex.neg_im, Complex.log_im]
    rw [e1, e2, gwIsoT_kap_coe]
  rw [hP]
  rw [← h', Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  have hζ : ζ = ζ' - n * Complex.I := by
    have h2 : -2 * (Real.pi : ℂ) * ζ = -2 * Real.pi * (ζ' - n * Complex.I) := by
      rw [hn]; ring
    have h3 : (-2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.2 two_ne_zero) hpi
    exact mul_left_cancel₀ h3 h2
  rw [hζ, map_sub]
  have h0 : gwIsoT_pi P ((n : ℂ) * Complex.I) = 0 :=
    (gwIsoT_pi_eq_zero_iff P _).2 ⟨n, 0, by simp⟩
  rw [h0, sub_zero]

/-- **On the neck, `Φ_a` is `π` in the coordinate `s + 1 + it`.** -/
theorem gwIsoT_Phi_cyl_pi {a : ℂ} (s t : ℝ) (hs : s ∈ Icc 0 (glLength a)) :
    gwIsoT_Phi a (Sum.inr (⟨s, hs⟩, (t : S1))) = gwIsoT_pi (gwIsoT_P a) ⟨s + 1, t⟩ :=
  gwIsoT_kap_coe _ _ _

end Pi

/-! ## The core -/

section Core

variable {P : GwIsoTP}

/-- The local branch `ζ(z) = ζ₀ - log(z / z₀)/(2π)` of `-log z / (2π)` near `z₀`. -/
def gwIsoT_br (ζ₀ z₀ z : ℂ) : ℂ := ζ₀ - Complex.log (z / z₀) / (2 * Real.pi)

lemma gwIsoT_hasDerivAt_br (ζ₀ : ℂ) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    HasDerivAt (gwIsoT_br ζ₀ z₀) (-(1 / z₀ / (2 * Real.pi))) z₀ := by
  have h1 : HasDerivAt (fun z : ℂ => z / z₀) (1 / z₀) z₀ := (hasDerivAt_id z₀).div_const z₀
  have h2 : z₀ / z₀ ∈ Complex.slitPlane := by rw [div_self hz₀]; exact Complex.one_mem_slitPlane
  have h3 := (h1.clog h2).div_const (2 * (Real.pi : ℂ))
  rw [div_self hz₀, div_one] at h3
  have h4 := h3.const_sub ζ₀
  exact h4

/-- `P = π ∘ ζ` near `z₀ ≠ 0`, `ζ` the local branch of `-log z/(2π)`. -/
lemma gwIsoT_Pm_eventually {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    gwIsoT_Pm P =ᶠ[𝓝 z₀]
      gwIsoT_pi P ∘ gwIsoT_br (-Complex.log z₀ / (2 * Real.pi)) z₀ := by
  have hne : ∀ᶠ z in 𝓝 z₀, z ≠ 0 := isOpen_ne.mem_nhds hz₀
  filter_upwards [hne] with z hz
  refine gwIsoT_Pm_eq_pi P hz ?_
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [gwIsoT_br, show -2 * (Real.pi : ℂ) * (-Complex.log z₀ / (2 * Real.pi) -
    Complex.log (z / z₀) / (2 * Real.pi)) = Complex.log z₀ + Complex.log (z / z₀) by
      field_simp; ring, Complex.exp_add, Complex.exp_log hz₀,
    Complex.exp_log (div_ne_zero hz hz₀)]
  field_simp

/-- **`P : ℂ* → T` is holomorphic**, with derivative `w ↦ E(w d)`, `d = -1/(2π z₀) ≠ 0`. -/
theorem gwIsoT_Pm_mfderiv {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (gwIsoT_Pm P) z₀ ∧ ∀ w : ℂ,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (gwIsoT_Pm P) z₀ w =
        gwIsoT_E (w * -(1 / z₀ / (2 * Real.pi))) := by
  set ζ₀ := -Complex.log z₀ / (2 * Real.pi)
  have hd := gwIsoT_hasDerivAt_br ζ₀ hz₀
  have hbr : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (gwIsoT_br ζ₀ z₀) z₀ :=
    (hd.differentiableAt.restrictScalars ℝ).mdifferentiableAt
  have hpi : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (gwIsoT_pi P) (gwIsoT_br ζ₀ z₀ z₀) :=
    (gwIsoT_contMDiffAt_pi P _).mdifferentiableAt (by simp)
  have hev := gwIsoT_Pm_eventually (P := P) hz₀
  refine ⟨(hpi.comp z₀ hbr).congr_of_eventuallyEq hev, fun w => ?_⟩
  rw [hev.mfderiv_eq, mfderiv_comp z₀ hpi hbr, mfderiv_eq_fderiv, gwIsoT_pi_mfderiv]
  have hf : fderiv ℝ (gwIsoT_br ζ₀ z₀) z₀ w = w * -(1 / z₀ / (2 * Real.pi)) := by
    rw [(hd.hasFDerivAt.restrictScalars ℝ).fderiv]
    simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul]
  change gwIsoT_E (fderiv ℝ (gwIsoT_br ζ₀ z₀) z₀ w) = _
  rw [hf]

end Core

section Incl

variable {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)

/-- **The inclusion of the core into `S_a`**, `p ↦ Φ_a⁻¹(P(χ(p)))`. -/
def gwIsoT_incl (p : S2) : GwIsoTT (gwIsoT_e ha0 ha) :=
  (gwIsoT_e ha0 ha).symm (gwIsoT_Pm (gwIsoT_P a) (nodeU_chart p))

lemma gwIsoT_incl_core (p : gwIsoT_Core) : gwIsoT_incl ha0 ha p.1 = Sum.inl p :=
  (Equiv.symm_apply_eq _).2 rfl

/-- **On the core, the complex structure of `S_a` is that of `S²`**: the inclusion of the core
is differentiable, with a bijective derivative `D` and `D ∘ j_{S²} = j(a) ∘ D`. -/
theorem gwIsoT_core_holo (x : S2) (hx : ¬ nodeSa_disc x ∧ ¬ nodeSa_disc (gwIso_R x)) :
    gwIsoT_incl ha0 ha x = Sum.inl ⟨x, hx⟩ ∧
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (gwIsoT_incl ha0 ha) x ∧
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (gwIsoT_incl ha0 ha) x).comp (jStdMap x) =
      ((gwIsoTT_j (gwIsoT_e ha0 ha)).J (gwIsoT_incl ha0 ha x)).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (gwIsoT_incl ha0 ha) x) ∧
    Bijective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (gwIsoT_incl ha0 ha) x) := by
  obtain ⟨hn, -, -, -⟩ := (gwIsoT_core_iff x).1 hx
  have hz : nodeU_chart x ≠ 0 := gwIsoT_chi_ne_zero ⟨x, hx⟩
  set z₀ := nodeU_chart x
  set d : ℂ := -(1 / z₀ / (2 * Real.pi))
  have hd0 : d ≠ 0 := by
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      exact mul_ne_zero two_ne_zero this
    exact neg_ne_zero.2 (div_ne_zero (one_div_ne_zero hz) hpi)
  have hsrc : x ∈ nodeU_chart.source := (nodeSa_mem_chi_source_iff x).2 hn
  obtain ⟨hχ, hχJ⟩ := holChart_holo (-1) (by norm_num) x hsrc
  have hχJ' : ∀ v : E2, (show ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeU_chart x (jStdMap x v)) =
      Complex.I * (show ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeU_chart x v) := hχJ
  obtain ⟨hP, hP'⟩ := gwIsoT_Pm_mfderiv (P := gwIsoT_P a) hz
  have hS : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      ((gwIsoTT_diffeo (gwIsoT_e ha0 ha)).symm : GwIsoTor (gwIsoT_P a) → _)
      (gwIsoT_Pm (gwIsoT_P a) z₀) :=
    ((gwIsoTT_diffeo (gwIsoT_e ha0 ha)).symm.contMDiff _).mdifferentiableAt (by simp)
  have hF : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (gwIsoT_Pm (gwIsoT_P a) ∘ nodeU_chart) x := hP.comp x hχ
  have hcomp : (gwIsoT_incl ha0 ha) =
      ((gwIsoTT_diffeo (gwIsoT_e ha0 ha)).symm : GwIsoTor (gwIsoT_P a) → _) ∘
        (gwIsoT_Pm (gwIsoT_P a) ∘ nodeU_chart) := rfl
  have hD : ∀ v : E2, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (gwIsoT_incl ha0 ha) x v =
      gwIsoT_E ((show ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeU_chart x v) * d) := by
    intro v
    rw [hcomp, mfderiv_comp x hS hF, mfderiv_comp x hP hχ, gwIsoTT_mfderiv_symm]
    exact hP' _
  refine ⟨gwIsoT_incl_core ha0 ha ⟨x, hx⟩, hS.comp x hF, ?_, ?_⟩
  · refine ContinuousLinearMap.ext fun v => ?_
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (gwIsoT_incl ha0 ha) x (jStdMap x v) =
      (gwIsoTT_j (gwIsoT_e ha0 ha)).J (gwIsoT_incl ha0 ha x)
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (gwIsoT_incl ha0 ha) x v)
    rw [hD, hD, gwIsoTT_j_apply, gwIsoT_Jc_apply, LinearIsometryEquiv.symm_apply_apply, hχJ' v,
      mul_assoc]
  · have hsurj : Surjective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (gwIsoT_incl ha0 ha) x) := by
      intro w
      refine ⟨DtauS (-1) (by norm_num) z₀ (gwIsoT_E.symm w / d), ?_⟩
      have h := DsigS_DtauS (-1) (by norm_num) z₀ (gwIsoT_E.symm w / d)
      rw [show (holChart (-1) (by norm_num)).symm z₀ = x from nodeSa_chi_symm_chi hn] at h
      change (show ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeU_chart x
        (DtauS (-1) (by norm_num) z₀ (gwIsoT_E.symm w / d))) = _ at h
      change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (gwIsoT_incl ha0 ha) x
        (DtauS (-1) (by norm_num) z₀ (gwIsoT_E.symm w / d)) = w
      rw [hD, h, div_mul_cancel₀ _ hd0]
      exact gwIsoT_E.apply_symm_apply w
    refine ⟨?_, hsurj⟩
    set D : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (gwIsoT_incl ha0 ha) x
    exact (LinearMap.injective_iff_surjective (f := (D : E2 →ₗ[ℝ] E2))).2 hsurj

end Incl

end GWMemoir
