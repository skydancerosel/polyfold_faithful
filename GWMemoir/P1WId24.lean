import GWMemoir.P1WId23

/-!
# The section `∂̄_J` takes values in the forms of class `(2, δ₀)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2–1.3 (pp. 7–8), for
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.

* `p1wiOff X ξ`: the form `ξ` off the nodal points, `0` at the nodal points;
* **`p1wi_dbar_class`**: on a surface with components, for `u` of class `(3, δ)`, the form `∂̄_J u`
  (with the value `0` at the nodal points) is of class `(2, δ)`;
* `P1WiDb α`: this statement for a stable map `α`; **`P1WiDb.of_comps`**, **`P1WiDb.of_iso`**: it
  holds for the stable maps whose domain has components, or is isomorphic to the sphere.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open AreaR

local notation "β" => Real.smoothTransition

/-! ## 1. The section on a component -/

/-- **The form `ξ` off the nodal points**, and `0` at the nodal points. -/
def p1wiOff {m : ℕ} (X : NodalSurface m) (ξ : Form E2 X) : Form E2 X := fun x =>
  open Classical in if x ∈ X.nodalPts then 0 else ξ x

lemma p1wi_off_eq {m : ℕ} {X : NodalSurface m} (ξ : Form E2 X) {x : X.S} (h : x ∉ X.nodalPts) :
    p1wiOff X ξ x = ξ x := if_neg h

lemma p1wi_off_zero {m : ℕ} {X : NodalSurface m} (ξ : Form E2 X) {x : X.S} (h : x ∈ X.nodalPts) :
    p1wiOff X ξ x = 0 := if_pos h

/-- The complex structure of `S²` in `ℝ³`. -/
lemma p1wiHat_j (q : S2) : p1wiHat q q (jStdMap q) = crossL (q : E3) :=
  ContinuousLinearMap.ext fun w => by
    have h1 : ∀ a, incD q (jStdMap q a) = crossL (q : E3) (incD q a) := fun a =>
      incD_retrD_of_perp q (inner_crossL_self _ _)
    rw [p1wiHat_apply, h1, p1wi_incD_retrD, p1wiP_apply, map_sub, map_smul]
    have h5 : crossL (q : E3) (q : E3) = 0 := by
      rw [crossL_apply]; simp
    rw [h5, smul_zero, sub_zero]

section Cmp

variable {m : ℕ} {X : NodalSurface m} {c : S2 → X.S} (hc : P1WiCmp c)
  (hJ : ∀ z, X.j.J (c z) = jStdMap z) (u : X.S → S2)

include hc in
/-- The tangent map on a component. -/
lemma p1wi_mfderiv_cmp (z : S2) : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) u (c z) : E2 →L[ℝ] E2) =
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (u ∘ c) z := by
  have h1 : writtenInExtChartAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (c z) u =
      writtenInExtChartAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) z (u ∘ c) := by
    simp only [writtenInExtChartAt, hc.symm]; rfl
  have h2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) u (c z) ↔
      MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (u ∘ c) z := by
    rw [mdifferentiableAt_iff, mdifferentiableAt_iff, h1, hc.val]
    exact and_congr_left fun _ => hc.oe.continuousAt_iff.symm
  by_cases h : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) u (c z)
  · refine h.mfderiv.trans (Eq.trans ?_ (h2.1 h).mfderiv.symm)
    rw [h1, hc.val]
  · rw [mfderiv_zero_of_not_mdifferentiableAt h,
      mfderiv_zero_of_not_mdifferentiableAt fun h' => h (h2.2 h')]
    rfl

/-- The tangent map of `v`. -/
def p1wiDv (v : S2 → S2) (y : S2) : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) v y

/-- The tangent map of `v`, in `ℝ³`. -/
def p1wiTh (v : S2 → S2) (y : S2) : E3 →L[ℝ] E3 := p1wiHat y (v y) (p1wiDv v y)

include hc hJ in
/-- **`∂̄_J u = ½ (Tu + J Tu j)`** on a component, in `ℝ³`. -/
theorem p1wi_dbar_hat (z : S2) : p1wiHF (u ∘ c) (fun y => X.dbar jStd u (c y)) z =
    (1 / 2 : ℝ) • (p1wiTh (u ∘ c) z +
      (crossL (u (c z) : E3)).comp ((p1wiTh (u ∘ c) z).comp (crossL (z : E3)))) := by
  have h1 : X.dbar jStd u (c z) = (1 / 2 : ℝ) • (p1wiDv (u ∘ c) z +
      (jStdMap (u (c z))).comp ((p1wiDv (u ∘ c) z).comp (jStdMap z))) := by
    have h2 : p1wiDv (u ∘ c) z = X.Tu u (c z) := (p1wi_mfderiv_cmp hc u z).symm
    rw [h2, ← hJ z]; rfl
  change p1wiHat z (u (c z)) (X.dbar jStd u (c z)) = _
  rw [h1, p1wiHat_smul, p1wiHat_add, p1wiHat_comp z (u (c z)) (u (c z)), p1wiHat_comp z z (u (c z)),
    p1wiHat_j, p1wiHat_j]
  rfl

include hc hJ in
/-- **At a regular point the section is of class `2`**, and continuous. -/
theorem p1wi_dbar_reg (hu : Continuous u) {z : S2} (h : P1WiU (u ∘ c) z) :
    P1WiF (u ∘ c) (fun y => X.dbar jStd u (c y)) z ∧
      ContinuousAt (p1wiHF (u ∘ c) fun y => X.dbar jStd u (c y)) z := by
  have hv : Continuous (u ∘ c) := hu.comp hc.oe.continuous
  obtain ⟨h1, h2⟩ := p1wi_F_d hv h
  have e : (p1wiHF (u ∘ c) fun y => X.dbar jStd u (c y)) = fun y => (1 / 2 : ℝ) •
      (p1wiTh (u ∘ c) y + (crossL ((u ∘ c) y : E3)).comp
        ((p1wiTh (u ∘ c) y).comp (crossL (y : E3)))) :=
    funext fun y => p1wi_dbar_hat hc hJ u y
  have k1 : SobInvHloc 3 (fun y => crossL ((u ∘ c) y : E3)) z :=
    p1wi_comp h (T := fun e => crossL e) (Eventually.of_forall fun _ => crossL.contDiff.contDiffAt)
  have k2 : SobInvHloc 3 (fun y : S2 => crossL (y : E3)) z :=
    p1wi_comp (p1wi_hloc_id 3) (T := fun e => crossL e)
      (Eventually.of_forall fun _ => crossL.contDiff.contDiffAt)
  constructor
  · change SobInvHloc 2 (p1wiHF (u ∘ c) fun y => X.dbar jStd u (c y)) z
    rw [e]
    have k3 := SobInvAt.add h1 (p1wi_clm32 k1 (p1wi_clm23 h1 k2))
    exact gwIsoIR_sobInvAt_clm k3 ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (E3 →L[ℝ] E3))
  · rw [e]
    have k3 : ContinuousAt (fun y => crossL ((u ∘ c) y : E3)) z :=
      (crossL.continuous.comp (continuous_subtype_val.comp hv)).continuousAt
    have k4 : ContinuousAt (fun y : S2 => crossL (y : E3)) z :=
      (crossL.continuous.comp continuous_subtype_val).continuousAt
    exact (h2.add (k3.clm_comp (h2.clm_comp k4))).const_smul (1 / 2 : ℝ)

end Cmp

/-! ## 2. At a nodal point -/

/-- `∂_t e^{-2π(s+it)} = -2πi e^{-2π(s+it)}`. -/
lemma p1wi_expPolar_dt (p : ℝ × ℝ) :
    fderiv ℝ expPolar p (0, 1) = Complex.I * (-2 * Real.pi * expPolar p) := by
  have hf : HasFDerivAt (fun p : ℝ × ℝ => (-2 * Real.pi : ℂ) *
      (Complex.ofRealCLM p.1 + Complex.ofRealCLM p.2 * Complex.I))
      ((-2 * Real.pi : ℂ) • ((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
        Complex.I • (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)))) p :=
    (((Complex.ofRealCLM.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ))).add
      ((Complex.ofRealCLM.hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ))).mul_const
        Complex.I)).const_mul (-2 * Real.pi : ℂ))
  have h := hf.cexp
  have e : (fun p : ℝ × ℝ => Complex.exp ((-2 * Real.pi : ℂ) *
      (Complex.ofRealCLM p.1 + Complex.ofRealCLM p.2 * Complex.I))) = expPolar := by
    funext p; simp [expPolar]
  rw [e] at h
  rw [h.fderiv]
  simp only [smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Complex.ofRealCLM_apply, smul_eq_mul]
  simp only [expPolar, Complex.ofReal_one, Complex.ofReal_zero]
  ring

/-- The derivatives of the polar coordinates. -/
lemma p1wi_sg_d {ψ : OpenPartialHomeomorph S2 ℂ} (hψ : P1WiHol ψ) {p : ℝ × ℝ}
    (hp : expPolar p ∈ ψ.target) :
    DifferentiableAt ℝ (fun p => (p1wiSg ψ p : E3)) p ∧
      fderiv ℝ (fun p => (p1wiSg ψ p : E3)) p (1, 0) = p1wiVe ψ p ∧
      fderiv ℝ (fun p => (p1wiSg ψ p : E3)) p (0, 1) = crossL (p1wiSg ψ p : E3) (p1wiVe ψ p) := by
  have h1 := (p1wi_dh_smooth hψ hp).1.differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ expPolar p := p1wi_contDiff_expPolar.contDiffAt.differentiableAt
    (by simp)
  have h3 := h1.hasFDerivAt.comp p h2.hasFDerivAt
  refine ⟨h3.differentiableAt, ?_, ?_⟩
  · refine (congrArg (fun T : ℝ × ℝ →L[ℝ] E3 => T (1, 0)) h3.fderiv).trans ?_
    change p1wiDh ψ (expPolar p) (fderiv ℝ expPolar p (1, 0)) = _
    rw [fderiv_expPolar_one_zero]; rfl
  · refine (congrArg (fun T : ℝ × ℝ →L[ℝ] E3 => T (0, 1)) h3.fderiv).trans ?_
    change p1wiDh ψ (expPolar p) (fderiv ℝ expPolar p (0, 1)) = _
    rw [p1wiVe, p1wiSg, ← hψ.holo _ hp, p1wi_expPolar_dt]

/-- **The tangent map in polar coordinates.** -/
lemma p1wi_th_sg {ψ : OpenPartialHomeomorph S2 ℂ} (hψ : P1WiHol ψ) {p : ℝ × ℝ}
    (hp : expPolar p ∈ ψ.target) {v : S2 → S2}
    (hv : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 v (p1wiSg ψ p)) (e : ℝ × ℝ) :
    p1wiTh v (p1wiSg ψ p) (fderiv ℝ (fun p => (p1wiSg ψ p : E3)) p e) =
      fderiv ℝ (fun p => (v (p1wiSg ψ p) : E3)) p e := by
  have h1 := p1wi_hat_dv (hv.mdifferentiableAt (by simp))
  have h2 : DifferentiableAt ℝ (fun e : E3 => (v (retr e) : E3)) (p1wiSg ψ p : E3) := by
    refine ContDiffAt.differentiableAt (n := 1) (contMDiffAt_iff_contDiffAt.1 ?_) (by simp)
    refine ((contMDiff_coe_sphere (m := 1) (n := 2)).contMDiffAt).comp (p1wiSg ψ p : E3)
      (ContMDiffAt.comp (p1wiSg ψ p : E3) (g := v) ?_ ((contMDiffAt_retr _).of_le (by simp)))
    rwa [retr_coe]
  have h3 := h2.hasFDerivAt.comp p (p1wi_sg_d hψ hp).1.hasFDerivAt
  have h4 : ((fun e : E3 => (v (retr e) : E3)) ∘ fun p => (p1wiSg ψ p : E3)) =
      fun p => (v (p1wiSg ψ p) : E3) := funext fun q => by simp only [comp_apply, retr_coe]
  rw [h4] at h3
  have h5 : p1wiTh v (p1wiSg ψ p) = _ := h1
  rw [h5, h3.fderiv]; rfl

section Comp

variable {m : ℕ} {X : NodalSurface m} {ι : Type} {c : ι → S2 → X.S} (hC : P1WiComps c)
  (hJ : ∀ w z, X.j.J (c w z) = jStdMap z) {u : X.S → S2} {δ : ℝ}

include hJ in
/-- **At a nodal point the section is of class `(2, δ)`**, in one holomorphic chart. -/
theorem p1wi_dbar_node (hu : Continuous u) (hδ : 0 ≤ δ) {w : ι} {z : S2}
    {φ : OpenPartialHomeomorph X.S ℂ} {s₀ : ℝ} (P : P1WiPc hC u w z φ s₀)
    (h : ∀ ℓ : E2 →L[ℝ] ℝ, MemH 3 δ fun p => β (p.1 - s₀) * ℓ (extChartAt 𝓘(ℝ, E2) (u (c w z))
      (u (X.polar φ p)) - extChartAt 𝓘(ℝ, E2) (u (c w z)) (u (c w z))))
    (hr : ∀ y, c w y ∉ X.nodalPts → P1WiU (u ∘ c w) y) :
    P1WiEnd 2 δ (p1wiRd (p1wiCc (hC.cmp w) φ) (u ∘ c w)
      fun y => p1wiOff X (X.dbar jStd u) (c w y)) := by
  set ψ := p1wiCc (hC.cmp w) φ with hψ
  set a := u (c w z) with ha
  set v := u ∘ c w with hv
  have huc : Continuous v := hu.comp (hC.cmp w).oe.continuous
  have hsc : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → ContinuousAt (p1wiSg ψ) p := fun p hp =>
    (ψ.continuousAt_symm (P.tgt p hp)).comp p1wi_contDiff_expPolar.continuous.continuousAt
  let G : ℝ × ℝ → E2 := fun p => extChartAt 𝓘(ℝ, E2) a (v (p1wiSg ψ p)) - extChartAt 𝓘(ℝ, E2) a a
  have hG : P1WiEnd 3 δ G := by
    refine p1wi_end_of hδ (s₀ := s₀) (fun p hp => ?_) (fun s t _ => ?_) fun ℓ => ?_
    · refine ContinuousAt.sub ?_ continuousAt_const
      exact ContinuousAt.comp (g := extChartAt 𝓘(ℝ, E2) a)
        (continuousAt_extChartAt' (P.chart p hp)) (huc.continuousAt.comp (hsc p hp))
    · simp only [G, (p1wi_sg_per ψ s t).1]
    · refine memH_congr (h ℓ) (Eventually.of_forall fun p => ?_)
      by_cases hp : s₀ ≤ p.1
      · exact congrArg (fun x => β (p.1 - s₀) * ℓ (extChartAt 𝓘(ℝ, E2) a (u x) -
          extChartAt 𝓘(ℝ, E2) a a)) (P.pol p hp).symm
      · push Not at hp
        simp only [Real.smoothTransition.zero_of_nonpos (show p.1 - s₀ ≤ 0 by linarith), zero_mul]
  obtain ⟨s₁, hs₁⟩ := p1wi_sg_near P.src P.zero (p1wi_near_nodal hC w z)
  set s₂ := max s₀ s₁ + 1 with hs₂
  have h02 : s₀ < s₂ := by have := le_max_left s₀ s₁; linarith
  have h12 : s₁ < s₂ := by have := le_max_right s₀ s₁; linarith
  have hvC : ∀ p : ℝ × ℝ, s₂ ≤ p.1 → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 v (p1wiSg ψ p) :=
    fun p hp => (p1wi_U_c1 huc (hr _ (hs₁ p (by linarith)).2)).self_of_nhds
  have hσ : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) 1 (p1wiSg ψ) p :=
    fun p hp => ((P.hol.smooth_symm _ (P.tgt p hp)).comp p
      p1wi_contDiff_expPolar.contMDiff.contMDiffAt).of_le (by simp)
  have hGC : ∀ p : ℝ × ℝ, s₂ ≤ p.1 → ContDiffAt ℝ 1 G p := fun p hp => by
    have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (extChartAt 𝓘(ℝ, E2) a) (v (p1wiSg ψ p)) :=
      contMDiffAt_extChartAt' (by
        have := P.chart p (by linarith); rwa [extChartAt_source] at this)
    have h2 := (h1.comp p ((hvC p hp).comp p (hσ p (by linarith)))).contDiffAt
    exact h2.sub contDiffAt_const
  -- the derivatives of the map in `ℝ³`
  have hF : ∀ p : ℝ × ℝ, s₂ ≤ p.1 → ∀ e, fderiv ℝ (fun p => (v (p1wiSg ψ p) : E3)) p e =
      p1wiT2 a (extChartAt 𝓘(ℝ, E2) a (v (p1wiSg ψ p))) (fderiv ℝ G p e) := fun p hp e => by
    have h1 : (fun p => (v (p1wiSg ψ p) : E3)) =ᶠ[𝓝 p]
        fun p => s2Inc a (G p + extChartAt 𝓘(ℝ, E2) a a) := by
      have : {q : ℝ × ℝ | s₀ < q.1} ∈ 𝓝 p :=
        (isOpen_lt continuous_const continuous_fst).mem_nhds (lt_of_lt_of_le h02 hp)
      filter_upwards [this] with q hq
      have hq : s₀ < q.1 := hq
      simp only [G, sub_add_cancel, s2Inc]
      exact congrArg Subtype.val ((extChartAt 𝓘(ℝ, E2) a).left_inv (P.chart q hq.le)).symm
    have h2 := (((hGC p hp).differentiableAt (by simp)).hasFDerivAt.add_const
      (extChartAt 𝓘(ℝ, E2) a a))
    have h3 := (((contDiff_s2Inc a).differentiable (by simp)
      (G p + extChartAt 𝓘(ℝ, E2) a a)).hasFDerivAt).comp p h2
    have h4 := (h3.congr_of_eventuallyEq h1).fderiv
    rw [h4]
    change p1wiT2 a (G p + extChartAt 𝓘(ℝ, E2) a a) (fderiv ℝ G p e) = _
    simp only [G, sub_add_cancel]
  -- the multipliers
  have hM := P.mu hu hδ h
  have hM1 : P1WiMu (fun p => p1wiT2 a (extChartAt 𝓘(ℝ, E2) a (retr (v (p1wiSg ψ p) : E3))))
      (p1wiT2 a (extChartAt 𝓘(ℝ, E2) a (retr (a : E3)))) := hM.comp
        (T := fun e => p1wiT2 a (extChartAt 𝓘(ℝ, E2) a (retr e)))
        ((p1wi_chart_retr (mem_extChartAt_source _)).mono fun e he =>
          (contDiff_p1wiT2 _).contDiffAt.comp e he)
  have hd : ∀ e, P1WiEnd 2 δ fun p => fderiv ℝ (fun p => (v (p1wiSg ψ p) : E3)) p e := fun e => by
    refine (hM1.bilin (p1wi_end_fd hG hGC e) (ContinuousLinearMap.id ℝ (E2 →L[ℝ] E3))).congr
      (s₁ := s₂) fun p hp => ?_
    rw [hF p hp e, retr_coe]; rfl
  have h5 := ((hd (1, 0)).add (hM.bilin (hd (0, 1)) crossL)).clm
    ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E3)
  refine h5.congr (s₁ := s₂) fun p hp => ?_
  have hp0 := P.tgt p (by linarith)
  have hn := (hs₁ p (by linarith)).2
  have e1 : p1wiRd ψ v (fun y => p1wiOff X (X.dbar jStd u) (c w y)) p =
      p1wiHF v (fun y => X.dbar jStd u (c w y)) (p1wiSg ψ p) (p1wiVe ψ p) := by
    rw [p1wiRd, p1wiHF, p1wiHF, p1wi_off_eq _ hn]
  rw [e1, p1wi_dbar_hat (hC.cmp w) (hJ w) u, ← p1wi_th_sg P.hol hp0 (hvC p hp),
    ← p1wi_th_sg P.hol hp0 (hvC p hp), (p1wi_sg_d P.hol hp0).2.1, (p1wi_sg_d P.hol hp0).2.2]
  rfl

include hC hJ in
/-- **The section takes values in the forms of class `(2, δ)`**: on a surface with components, for
a continuous map `u` of class `(3, δ)` at the nodal points and `H³_loc` elsewhere, the form
`∂̄_J u`, with the value `0` at the nodal points, is of class `(2, δ)` along `u`. -/
theorem p1wi_dbar_class (hu : Continuous u) (hδ : 0 ≤ δ)
    (hn : ∀ x ∈ X.nodalPts, X.IsClassNear (E := E2) 3 δ u x)
    (hr : ∀ x ∉ X.nodalPts, X.IsHlocNear (E := E2) 3 u x) :
    P1WiClass X u δ (p1wiOff X (X.dbar jStd u)) := by
  have hB := p1wi_base_of hC hJ hu hδ hn hr
  have hanti : ∀ w z, (jStdMap (u (c w z))).comp (X.dbar jStd u (c w z)) =
      -((X.dbar jStd u (c w z)).comp (jStdMap z)) := fun w z => by
    have h1 := NodalSurface.dbar_mem_antiLinearForms jStd X u (c w z)
    rw [NodalSurface.mem_antiLinearForms, hJ] at h1
    exact ContinuousLinearMap.ext h1
  refine (p1wi_class_iff hC hJ hB hδ).2 ⟨⟨fun w z hz => ?_, fun w z hz => ?_,
    fun w z hz ψ hψ hs h0 => ?_⟩, fun x hx => p1wi_off_zero _ hx⟩
  · rw [p1wi_off_eq _ hz]; exact hanti w z
  · obtain ⟨h1, h2⟩ := p1wi_dbar_reg (hC.cmp w) (hJ w) u hu (hB.reg w z hz)
    have h3 : ∀ᶠ y in 𝓝 z, X.dbar jStd u (c w y) = p1wiOff X (X.dbar jStd u) (c w y) :=
      (p1wi_near hC hz).mono fun y hy => (p1wi_off_eq _ hy).symm
    exact ⟨h1.congr h3, h2.congr (h3.mono fun y hy => by simp only [p1wiHF, hy])⟩
  · obtain ⟨φ, hφ, s₀, h1, h2⟩ := hn _ hz
    have P := p1wi_pc_of hC hJ hφ h1
    refine p1wi_node_change P.hol hψ P.src hs P.zero h0
      (hu.comp (hC.cmp w).oe.continuous).continuousAt (hB.node w z hz _ P.hol P.src P.zero)
      ((p1wi_near_nodal hC w z).mono fun y hy => ?_)
      (p1wi_dbar_node hC hJ hu hδ P h2 (hB.reg w))
    rw [p1wi_off_eq _ hy]; exact hanti w y

include hC hJ in
/-- The same on a surface without nodal points, for a map of class `3`. -/
theorem p1wi_dbar_class0 (hB : P1WiBase c u) (hδ : 0 ≤ δ) (h0 : ∀ x, x ∉ X.nodalPts) :
    P1WiClass X u δ (X.dbar jStd u) := by
  refine (p1wi_class_iff hC hJ hB hδ).2 ⟨⟨fun w z _ => ?_, fun w z hz =>
    p1wi_dbar_reg (hC.cmp w) (hJ w) u hB.cont (hB.reg w z hz), fun w z hz => absurd hz (h0 _)⟩,
    fun x hx => absurd hx (h0 x)⟩
  have h1 := NodalSurface.dbar_mem_antiLinearForms jStd X u (c w z)
  rw [NodalSurface.mem_antiLinearForms, hJ] at h1
  exact ContinuousLinearMap.ext h1

end Comp

/-! ## 3. Stable maps -/

/-- **The section at `α` is of class `(2, δ₀)`.** -/
def P1WiDb {m : ℕ} {d : ℝ} (α : StableMap omS2 m 3 d) : Prop :=
  P1WiClass α.dom α.u d (p1wiOff α.dom (α.dbar jStd))

/-- The surface `X` consists of spheres. -/
def P1WiSph {m : ℕ} (X : NodalSurface m) : Prop :=
  ∃ (ι : Type) (c : ι → S2 → X.S), P1WiComps c ∧ ∀ w z, X.j.J (c w z) = jStdMap z

theorem P1WiDb.of_comps {m : ℕ} {d : ℝ} (hd : 0 ≤ d) {α : StableMap omS2 m 3 d}
    (h : P1WiSph α.dom) : P1WiDb α := by
  obtain ⟨ι, c, hC, hJ⟩ := h
  exact p1wi_dbar_class hC hJ α.continuous hd (fun x hx => by
      obtain ⟨q, hq, h⟩ := hx
      exact α.nodal q hq x h)
    fun x hx => α.regular x fun q hq h => hx ⟨q, hq, h⟩

/-- **The section is natural**, off the nodal points too. -/
theorem p1wi_off_iso {m k : ℕ} {d : ℝ} {α α' : StableMap omS2 m k d} (f : α.Iso α') :
    f.symm.φ.pullbackForm (p1wiOff α.dom (α.dbar jStd)) =
      p1wiOff α'.dom (α'.dbar jStd) := by
  funext y
  have h1 : f.symm.φ.φ y ∈ α.dom.nodalPts ↔ y ∈ α'.dom.nodalPts := p1wi_nodal_iso f.symm.φ y
  by_cases hy : y ∈ α'.dom.nodalPts
  · rw [p1wi_off_zero _ hy, NodalSurface.Iso.pullbackForm, p1wi_off_zero _ (h1.2 hy)]
    exact ContinuousLinearMap.zero_comp _
  · rw [p1wi_off_eq _ hy, NodalSurface.Iso.pullbackForm, p1wi_off_eq _ fun h => hy (h1.1 h)]
    exact f.symm.dbar_comp jStd y

theorem P1WiDb.iso {m : ℕ} {d : ℝ} {α α' : StableMap omS2 m 3 d} (f : α.Iso α') (h : P1WiDb α) :
    P1WiDb α' := by
  have h1 := P1WiClass.iso f h
  rwa [p1wi_off_iso] at h1

/-- **The section at a stable map with domain `S²`.** -/
theorem P1WiDb.of_iso {d : ℝ} (hd : 0 ≤ d) {α : StableMap omS2 3 3 d} (φ : α.dom.Iso sphere3) :
    P1WiDb α := by
  have hB : P1WiBase (X := sphere3) (fun _ : Unit => (id : S2 → S2)) (α.u ∘ φ.symm.φ) :=
    p1wi_base_iso φ.symm
  have h0 : ∀ x, x ∉ sphere3.nodalPts := by
    rintro x ⟨q, hq, -⟩; exact absurd hq (notMem_empty q)
  have h1 := p1wi_dbar_class0 (X := sphere3) p1wiComps_id (fun _ _ => rfl) hB hd h0
  have h2 := h1.pull φ hB.cont
  have e : (α.u ∘ φ.symm.φ) ∘ φ.φ = α.u :=
    funext fun x => congrArg α.u (φ.φ.symm_apply_apply x)
  rw [φ.pullbackForm_dbar jStd, e] at h2
  have e2 : p1wiOff α.dom (α.dbar jStd) = α.dom.dbar jStd α.u := funext fun x =>
    p1wi_off_eq _ fun hx => h0 _ ((p1wi_nodal_iso φ x).2 hx)
  rw [P1WiDb, e2]; exact h2

end GWMemoir
