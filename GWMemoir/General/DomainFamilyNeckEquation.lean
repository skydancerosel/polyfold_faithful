import GWMemoir.General.DomainFamilyNeckMap
import GWMemoir.General.DomainFamilyPerturbed

/-!
# Holomorphic maps in the necks

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, Theorems 2.13 and 2.19: the change of the plumbing coordinates.

For a solution `ψ` of the perturbed equation the function `ψ_x (1 + β (Q(0) / Q(c / w) - 1))` of the
coordinate `w` is holomorphic in the neck.

## Main results

* `Neck.srcS`, `Neck.srcN_eq`: `T N = S i - i S`.
* **`Neck.hasFDerivAt_neck`**: the derivative of `ψ_x`, in terms of the equation in a disc of the atlas.
* `hasDerivAt_circQ`: the Cauchy integral is holomorphic in `ξ`.
* **`hasDerivAt_cutoff`**: the function `f (1 + β μ)` is holomorphic if `∂̄f = - f μ ∂̄β / (1 + β μ)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open NodalSurface

variable {m : ℕ} {X : NodalSurface m} {Z : Set X.S} {k : AlmostComplexStructure E2 X.S}

/-! ## 1. The equation in a disc of the atlas -/

lemma conjL_comm (s : ℂ) : conjL s * mulI = -(mulI * conjL s) := by
  refine ContinuousLinearMap.ext fun w => ?_
  change s * (starRingEnd ℂ) (Complex.I * w) = -(Complex.I * (s * (starRingEnd ℂ) w))
  rw [map_mul, Complex.conj_I]; ring

lemma rhoMap_eq (r : ℂ) : Neck.rhoMap r = -(conjL r * mulI - mulI * conjL r) := by
  rw [conjL_comm]
  refine ContinuousLinearMap.ext fun w => ?_
  change r * (2 * Complex.I * (starRingEnd ℂ) w) =
    -(-(Complex.I * (r * (starRingEnd ℂ) w)) - Complex.I * (r * (starRingEnd ℂ) w))
  ring

namespace Neck

variable (n : Neck k) (𝒜 : DiscAtlas k Z) (L : LocalAddition E2 X.S)

/-- The coefficient of the perturbation at the data `a`. -/
def cof (i : 𝒜.ι) (a : NData) : ℂ :=
  n.coefN (n.φ₁ (imgPt 𝒜 L i a)) a.2.2.2.1 a.2.2.2.2 ((𝒜.ψ i).symm a.1)

/-- The antilinear part `S` of the derivative of a solution. -/
def srcS (i : 𝒜.ι) (a : NData) : ℂ →L[ℝ] ℂ :=
  -(chg n.φ₁ (𝒜.ψ i) (exR L (𝒜.ψ i) (a.1, a.2.1)) * (conjL (n.cof 𝒜 L i a) *
    ((dc n.φ ((𝒜.ψ i).symm a.1)).comp (dci (𝒜.ψ i) ((𝒜.ψ i).symm a.1)))))

variable {𝒜 L}

lemma cof_zero_off {i : 𝒜.ι} {a : NData} (hp : (𝒜.ψ i).symm a.1 ∉ n.reg) : n.cof 𝒜 L i a = 0 := by
  rw [cof, coefN, n.dbarCut_zero_off hp, mul_zero, zero_div]

lemma chg_comm {i : 𝒜.ι} {a : NData} (h1 : (a.1, a.2.1) ∈ addDom L (𝒜.ψ i))
    (h2 : imgPt 𝒜 L i a ∈ n.φ₁.source) :
    chg n.φ₁ (𝒜.ψ i) (exR L (𝒜.ψ i) (a.1, a.2.1)) * mulI =
      mulI * chg n.φ₁ (𝒜.ψ i) (exR L (𝒜.ψ i) (a.1, a.2.1)) :=
  n.hol₁.dc_comp_dci_comm (𝒜.hol i) h2 ((𝒜.ψ i).map_target (exR_mem_target h1))

/-- **`T N = S i - i S`.** -/
theorem srcN_eq {i : 𝒜.ι} {a : NData} (ha : a ∈ n.dom 𝒜 L i) :
    n.srcN 𝒜 L i a = n.srcS 𝒜 L i a * mulI - mulI * n.srcS 𝒜 L i a := by
  by_cases hp : (𝒜.ψ i).symm a.1 ∈ n.reg
  · have hs := (n.reg4_mem (n.reg_subset hp)).1
    have e1 := n.chg_comm ha.1 (ha.2.2.2.2 hp)
    have e2 : ((dc n.φ ((𝒜.ψ i).symm a.1)).comp (dci (𝒜.ψ i) ((𝒜.ψ i).symm a.1))) * mulI =
        mulI * ((dc n.φ ((𝒜.ψ i).symm a.1)).comp (dci (𝒜.ψ i) ((𝒜.ψ i).symm a.1))) :=
      (𝒜.hol i).dc_comp_dci_comm n.hol ((𝒜.ψ i).map_target ha.1.1) hs
    change chg n.φ₁ (𝒜.ψ i) (exR L (𝒜.ψ i) (a.1, a.2.1)) * (rhoMap (n.cof 𝒜 L i a) *
      ((dc n.φ ((𝒜.ψ i).symm a.1)).comp (dci (𝒜.ψ i) ((𝒜.ψ i).symm a.1)))) = _
    rw [srcS, rhoMap_eq]
    set A := chg n.φ₁ (𝒜.ψ i) (exR L (𝒜.ψ i) (a.1, a.2.1))
    set B := (dc n.φ ((𝒜.ψ i).symm a.1)).comp (dci (𝒜.ψ i) ((𝒜.ψ i).symm a.1))
    set C := conjL (n.cof 𝒜 L i a)
    calc A * (-(C * mulI - mulI * C) * B) = -(A * (C * (mulI * B))) + (A * mulI) * (C * B) := by noncomm_ring
      _ = _ := by rw [← e2, e1]; noncomm_ring
  · rw [n.srcN_zero_off hp, srcS, n.cof_zero_off hp, show conjL 0 = 0 from by ext1 w; simp]
    simp

/-- `T N = S i - i S` for the formula of `N`. -/
lemma tanN_mul_nf {i : 𝒜.ι} {a : NData} (ha : a ∈ n.dom 𝒜 L i) :
    tanN 𝒜 L i a * n.nf 𝒜 L i a = n.srcS 𝒜 L i a * mulI - mulI * n.srcS 𝒜 L i a := by
  rw [nf, ← mul_assoc, Ring.mul_inverse_cancel _ ha.2.1, one_mul, n.srcN_eq ha]

/-- **The derivative of `ψ_x`.**  At a point `p` of the neck in the disc `i`: if `T - S` commutes with `i`, the
antilinear part of the derivative of `ψ_x = z ∘ ψ ∘ w⁻¹` is given by `-S`. -/
theorem hasFDerivAt_neck {u : 𝒜.FieldSpace} (hg : 𝒜.GoodData L u) {i : 𝒜.ι} {p : X.S}
    (hp : p ∈ (𝒜.ψ i).source) (hd : ‖𝒜.ψ i p‖ < 1) (hφ : p ∈ n.φ.source)
    (h₁ : 𝒜.psi L u p ∈ n.φ₁.source) {q δ : ℂ}
    (h : (𝒜.tanR L i (𝒜.ψ i p, (u.1 i).1.fn (𝒜.ψ i p), (u.1 i).2.fn (𝒜.ψ i p)) -
        n.srcS 𝒜 L i (𝒜.ψ i p, (u.1 i).1.fn (𝒜.ψ i p), (u.1 i).2.fn (𝒜.ψ i p), q, δ)) * mulI =
      mulI * (𝒜.tanR L i (𝒜.ψ i p, (u.1 i).1.fn (𝒜.ψ i p), (u.1 i).2.fn (𝒜.ψ i p)) -
        n.srcS 𝒜 L i (𝒜.ψ i p, (u.1 i).1.fn (𝒜.ψ i p), (u.1 i).2.fn (𝒜.ψ i p), q, δ))) :
    ∃ D : ℂ →L[ℝ] ℂ, HasFDerivAt (fun w => n.φ₁ (𝒜.psi L u (n.φ.symm w))) D (n.φ p) ∧
      (D + conjL (n.coefN (n.φ₁ (𝒜.psi L u p)) q δ p)) * mulI =
        mulI * (D + conjL (n.coefN (n.φ₁ (𝒜.psi L u p)) q δ p)) := by
  have hd' : 𝒜.ψ i p ∈ Disc := mem_closedBall_zero_iff.2 hd.le
  obtain ⟨h3, h4⟩ := hg.read hp hd'
  set z := 𝒜.ψ i p with hz
  have hzp : (𝒜.ψ i).symm z = p := (𝒜.ψ i).left_inv hp
  set a : NData := (z, (u.1 i).1.fn z, (u.1 i).2.fn z, q, δ) with ha
  set T := 𝒜.tanR L i (z, (u.1 i).1.fn z, (u.1 i).2.fn z) with hT
  have himg : imgPt 𝒜 L i a = 𝒜.psi L u p := by
    change (𝒜.ψ i).symm (exR L (𝒜.ψ i) (z, (u.1 i).1.fn z)) = _
    rw [← h4, (𝒜.ψ i).left_inv h3]
  have hy : (𝒜.ψ i).symm (exR L (𝒜.ψ i) (a.1, a.2.1)) = 𝒜.psi L u p := himg
  set A := (dc n.φ₁ (𝒜.psi L u p)).comp (dci (𝒜.ψ i) (𝒜.psi L u p)) with hA
  set B := (dc (𝒜.ψ i) p).comp (dci n.φ p) with hB
  have hder : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w => n.φ₁ (𝒜.psi L u (n.φ.symm w))) (n.φ p)
      ((dc n.φ₁ (𝒜.psi L u p)).comp (((dci (𝒜.ψ i) (𝒜.psi L u p)).comp (T.comp (dc (𝒜.ψ i) p))).comp
        (dci n.φ p))) := by
    have k1 := n.hol.smoothChart.hasMFDerivAt_symm hφ
    have k2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (𝒜.psi L u) (n.φ.symm (n.φ p))
        ((dci (𝒜.ψ i) (𝒜.psi L u p)).comp (T.comp (dc (𝒜.ψ i) p))) := by
      rw [n.φ.left_inv hφ]; exact hg.hasMFDerivAt hp hd
    have k3 := HasMFDerivAt.comp (n.φ p) (g := 𝒜.psi L u) (f := n.φ.symm) k2 k1
    refine HasMFDerivAt.comp (n.φ p) (g := n.φ₁) (f := fun w => 𝒜.psi L u (n.φ.symm w)) ?_ k3
    rw [n.φ.left_inv hφ]; exact n.hol₁.smoothChart.hasMFDerivAt h₁
  refine ⟨A * (T * B), hasMFDerivAt_iff_hasFDerivAt.1 hder, ?_⟩
  have e1 : A * mulI = mulI * A := (𝒜.hol i).dc_comp_dci_comm n.hol₁ h3 h₁
  have e2 : B * mulI = mulI * B := n.hol.dc_comp_dci_comm (𝒜.hol i) hφ hp
  set cf := n.coefN (n.φ₁ (𝒜.psi L u p)) q δ p with hcf
  have hS : A * (n.srcS 𝒜 L i a * B) = -conjL cf := by
    have h5 : n.srcS 𝒜 L i a = -(((dc (𝒜.ψ i) (𝒜.psi L u p)).comp (dci n.φ₁ (𝒜.psi L u p))) *
        (conjL cf * ((dc n.φ p).comp (dci (𝒜.ψ i) p)))) := by
      rw [srcS, chg, hy, cof, himg]
      change -(_ * (conjL (n.coefN _ q δ ((𝒜.ψ i).symm z)) * ((dc n.φ ((𝒜.ψ i).symm z)).comp
        (dci (𝒜.ψ i) ((𝒜.ψ i).symm z))))) = _
      rw [hzp]
    rw [h5]
    refine ContinuousLinearMap.ext fun w => ?_
    change dc n.φ₁ (𝒜.psi L u p) (dci (𝒜.ψ i) (𝒜.psi L u p) (-(dc (𝒜.ψ i) (𝒜.psi L u p)
      (dci n.φ₁ (𝒜.psi L u p) (conjL cf (dc n.φ p (dci (𝒜.ψ i) p (dc (𝒜.ψ i) p (dci n.φ p w))))))))) =
        -(conjL cf w)
    rw [(𝒜.smooth i).dci_dc hp, n.hol.smoothChart.dc_dci hφ, map_neg, (𝒜.smooth i).dci_dc h3, map_neg,
      n.hol₁.smoothChart.dc_dci h₁]
  have e3 : A * (T * B) + conjL cf = A * ((T - n.srcS 𝒜 L i a) * B) := by
    rw [sub_mul, mul_sub, hS, sub_neg_eq_add]
  rw [e3]
  calc A * ((T - n.srcS 𝒜 L i a) * B) * mulI = A * ((T - n.srcS 𝒜 L i a) * (B * mulI)) := by noncomm_ring
    _ = A * (((T - n.srcS 𝒜 L i a) * mulI) * B) := by rw [e2]; noncomm_ring
    _ = (A * mulI) * ((T - n.srcS 𝒜 L i a) * B) := by rw [h]; noncomm_ring
    _ = _ := by rw [e1]; noncomm_ring

end Neck

/-! ## 2. Two computations in one complex variable -/

/-- **The Cauchy integral is holomorphic** in `ξ`. -/
theorem hasDerivAt_circQ {R : ℝ} {ξ : ℂ} (hξ : ‖ξ‖ < R) (g : C(Ang, ℂ)) :
    DifferentiableAt ℂ (fun ξ => circQ R ξ g) ξ := by
  have h1 : HasDerivAt (fun ξ : ℂ => circ R - ContinuousMap.const Ang ξ) (-(1 : C(Ang, ℂ))) ξ := by
    have h2 : HasDerivAt (fun ξ : ℂ => ContinuousMap.const Ang ξ) (1 : C(Ang, ℂ)) ξ := by
      have h3 := (hasDerivAt_id ξ).smul_const (1 : C(Ang, ℂ))
      rw [one_smul] at h3
      refine h3.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
      ext θ; simp
    exact h2.const_sub _
  obtain ⟨U, hU⟩ := isUnit_circ_sub hξ
  have h4 : DifferentiableAt ℂ (fun ξ : ℂ => Ring.inverse (circ R - ContinuousMap.const Ang ξ)) ξ := by
    refine DifferentiableAt.comp ξ (g := Ring.inverse) ?_ h1.differentiableAt
    rw [← hU]; exact differentiableAt_inverse ⟨U, rfl⟩
  -- the integral is complex linear
  let Λ : C(Ang, ℂ) →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun f => (2 * Real.pi)⁻¹ • circInt f g
      map_add' := fun a b => by rw [map_add, add_apply, smul_add]
      map_smul' := fun r a => by
        have e : circInt (r • a) g = r * circInt a g := by
          change angInt ((r • a) * g) = r * angInt (a * g)
          rw [smul_mul_assoc]
          change (∫ θ in (0 : ℝ)..2 * Real.pi, IccExtend _ (r • (a * g)) θ) =
            r * ∫ θ in (0 : ℝ)..2 * Real.pi, IccExtend _ (a * g) θ
          rw [← intervalIntegral.integral_const_mul]; rfl
        rw [e, RingHom.id_apply, smul_eq_mul, Complex.real_smul, Complex.real_smul]; ring }
    ((2 * Real.pi)⁻¹ * (‖circInt‖ * ‖g‖)) fun f => by
      change ‖(2 * Real.pi)⁻¹ • circInt f g‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
      refine mul_le_mul_of_nonneg_left ((circInt.le_opNorm₂ f g).trans (le_of_eq (by ring))) (by positivity)
  refine (Λ.differentiableAt.comp ξ h4).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  change circInt ((2 * Real.pi)⁻¹ • Ring.inverse _) g = (2 * Real.pi)⁻¹ • circInt _ g
  rw [map_smul]; rfl

/-- **The modified function is holomorphic**: if `∂̄f = - f μ ∂̄β / (1 + β μ)` at `w` and `μ` is
holomorphic, then `f (1 + β μ)` is complex differentiable at `w`. -/
theorem hasDerivAt_cutoff {f μ : ℂ → ℂ} {β : ℂ → ℝ} {w : ℂ} {D : ℂ →L[ℝ] ℂ} (hf : HasFDerivAt f D w)
    (hμ : DifferentiableAt ℂ μ w) (hβ : DifferentiableAt ℝ β w) (h1 : 1 + β w * μ w ≠ 0)
    (hD : (D + conjL (f w * μ w * dbarCut β w / (1 + β w * μ w))) * mulI =
      mulI * (D + conjL (f w * μ w * dbarCut β w / (1 + β w * μ w)))) :
    DifferentiableAt ℂ (fun w => f w * (1 + β w * μ w)) w := by
  have k1 : HasFDerivAt (fun w => (β w : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ β w)) w :=
    Complex.ofRealCLM.hasFDerivAt.comp w hβ.hasFDerivAt
  have k2 : HasFDerivAt μ ((fderiv ℂ μ w).restrictScalars ℝ) w := hμ.hasFDerivAt.restrictScalars ℝ
  have k3 := hf.mul ((k1.mul k2).const_add 1)
  refine (hasDerivAt_of_comm k3 ?_).differentiableAt
  have hc := congrArg (fun S : ℂ →L[ℝ] ℂ => S 1) hD
  set r := f w * μ w * dbarCut β w / (1 + β w * μ w) with hr
  have hr' : r * (1 + β w * μ w) = f w * μ w * dbarCut β w := div_mul_cancel₀ _ h1
  -- the values at `1` and `i` determine a real-linear map
  have key : ∀ T : ℂ →L[ℝ] ℂ, T Complex.I = Complex.I * T 1 → T * mulI = mulI * T := fun T hT => by
    refine ContinuousLinearMap.ext fun v => ?_
    change T (Complex.I * v) = Complex.I * T v
    have e1 : ∀ v : ℂ, T v = v * T 1 := fun v => by
      conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • Complex.I by
        rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]]
      rw [map_add, map_smul, map_smul, hT, Complex.real_smul, Complex.real_smul]
      conv_rhs => rw [← Complex.re_add_im v]
      ring
    rw [e1, e1 v]; ring
  refine key _ ?_
  have hc' : D Complex.I - Complex.I * D 1 = 2 * Complex.I * r := by
    have h5 : D (Complex.I * 1) + r * (starRingEnd ℂ) (Complex.I * 1) =
      Complex.I * (D 1 + r * (starRingEnd ℂ) 1) := hc
    rw [mul_one, Complex.conj_I, map_one (starRingEnd ℂ)] at h5
    linear_combination h5
  have hμ' : fderiv ℂ μ w Complex.I = Complex.I * fderiv ℂ μ w 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have hdb : 2 * dbarCut β w = fderiv ℝ β w 1 + Complex.I * fderiv ℝ β w Complex.I := by
    rw [dbarCut]; ring
  change f w * ((β w : ℂ) * (fderiv ℂ μ w Complex.I) + μ w * (fderiv ℝ β w Complex.I : ℂ)) +
      (1 + β w * μ w) * D Complex.I =
    Complex.I * (f w * ((β w : ℂ) * (fderiv ℂ μ w 1) + μ w * (fderiv ℝ β w 1 : ℂ)) +
      (1 + β w * μ w) * D 1)
  rw [hμ']
  have hI := Complex.I_mul_I
  linear_combination (1 + β w * μ w) * hc' + 2 * Complex.I * hr' + (Complex.I * f w * μ w) * hdb +
    (f w * μ w * (fderiv ℝ β w Complex.I : ℂ)) * hI

end GWMemoir.General
