import GWMemoir.P1UnA5
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The functional of a dipole

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.2 (p. 3).

Let `φ₀` be a holomorphic chart with `φ₀(p) = 0`, `χ` a cut-off function in this chart, equal to one
near `0`, and `c ∈ ℂ`.  With `H = χ Re(c/z)` the form `θ = dH - *d(χ Im(c/z))` (up to the sign
convention of `*`) is smooth and vanishes near `p`, since `c/z` is holomorphic.  The functional
`ℓ(g) = -∫ dg ∧ *θ` is bounded by the Dirichlet integral, vanishes if `g` has its support near `p`,
and it is `-∫ dg ∧ *dH` if the support of `g` does not contain `p`.

* `p1ua_green`, `p1ua_antisymm`: integration by parts in the plane.
* `p1uaPull φ θ`: a function with compact support in a chart as a function on `S`.
* `P1uaDip`: the data `φ₀, p, c, χ`; `P1uaDip.H`; `P1uaDip.ell`: the functional `ℓ`;
  `P1uaDip.ell_le`, **`P1uaDip.ell_near`**, **`P1uaDip.ell_off`**: its three properties.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Complex (I)

noncomputable section

namespace GWMemoir

/-! ## 1. Integration by parts in the plane -/

/-- A function which vanishes off a compact set and is continuous at its points is integrable. -/
lemma p1ua_integrable_cs {F : ℂ → ℝ} {K : Set ℂ} (hK : IsCompact K) (h0 : ∀ z ∉ K, F z = 0)
    (hc : ∀ z ∈ K, ContinuousAt F z) : Integrable F := by
  have h1 : IntegrableOn F K :=
    ContinuousOn.integrableOn_compact hK fun z hz => (hc z hz).continuousWithinAt
  refine (integrableOn_iff_integrable_of_support_subset fun z hz => ?_).1 h1
  by_contra h
  exact hz (h0 z h)

lemma p1ua_d_cont {a : ℂ → ℝ} {z : ℂ} (ha : ContDiffAt ℝ ∞ a z) (v : ℂ) :
    ContDiffAt ℝ ∞ (fun w => fderiv ℝ a w v) z :=
  (ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

lemma p1ua_tsupport_d {θ : ℂ → ℝ} (v : ℂ) : tsupport (fun w => fderiv ℝ θ w v) ⊆ tsupport θ :=
  tsupport_fderiv_apply_subset ℝ v

lemma p1ua_d_zero {θ : ℂ → ℝ} {z : ℂ} (hz : z ∉ tsupport θ) (v : ℂ) : fderiv ℝ θ z v = 0 := by
  rw [(notMem_tsupport_iff_eventuallyEq.1 hz).fderiv_eq]; simp

/-- **Green's formula** against a test function. -/
theorem p1ua_green {a θ : ℂ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (ha : ∀ z ∈ tsupport θ, ContDiffAt ℝ ∞ a z) :
    ∫ z, a z * p1uaLap θ z = -∫ z, p1uaG a θ z := by
  have hd := fun v => p1ua_contDiff_d hθ v
  have i1 : ∀ v, Integrable fun z => a z * fderiv ℝ (fun w => fderiv ℝ θ w v) z v := fun v =>
    p1ua_integrable_cs hθc (fun z hz => by
      rw [p1ua_d_zero (fun h => hz (p1ua_tsupport_d v h)), mul_zero]) fun z hz =>
        (ha z hz).continuousAt.mul (p1ua_contDiff_d (hd v) v).continuous.continuousAt
  have i2 : ∀ v, Integrable fun z => fderiv ℝ a z v * fderiv ℝ θ z v := fun v =>
    p1ua_integrable_cs hθc (fun z hz => by rw [p1ua_d_zero hz, mul_zero]) fun z hz =>
      (p1ua_d_cont (ha z hz) v).continuousAt.mul (hd v).continuous.continuousAt
  have i3 : ∀ v, Integrable fun z => a z * fderiv ℝ θ z v := fun v =>
    p1ua_integrable_cs hθc (fun z hz => by rw [p1ua_d_zero hz, mul_zero]) fun z hz =>
      (ha z hz).continuousAt.mul (hd v).continuous.continuousAt
  have key : ∀ v, ∫ z, a z * fderiv ℝ (fun w => fderiv ℝ θ w v) z v =
      -∫ z, fderiv ℝ a z v * fderiv ℝ θ z v := fun v =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (i2 v) (i1 v) (i3 v)
      (fun z hz => (ha z (p1ua_tsupport_d v hz)).differentiableAt (by simp))
      fun z _ => ((hd v).differentiable (by simp)) z
  have e1 : (fun z => a z * p1uaLap θ z) = fun z =>
      a z * fderiv ℝ (fun w => fderiv ℝ θ w 1) z 1 +
        a z * fderiv ℝ (fun w => fderiv ℝ θ w I) z I := by
    funext z; rw [p1uaLap]; ring
  rw [e1, integral_add (i1 1) (i1 I), key, key, ← neg_add, ← integral_add (i2 1) (i2 I)]
  rfl

/-- **`∫ dk ∧ dh = 0`** for `h` with compact support, singular at most where `k` vanishes. -/
theorem p1ua_antisymm {h k : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U) (hhc : HasCompactSupport h)
    (hhU : tsupport h ⊆ U) (hk : ContDiffOn ℝ ∞ k U)
    (hs : ∀ z ∈ U, k =ᶠ[𝓝 z] (fun _ => 0) ∨ ContDiffAt ℝ ∞ h z) :
    ∫ z, (fderiv ℝ h z 1 * fderiv ℝ k z I - fderiv ℝ h z I * fderiv ℝ k z 1) = 0 := by
  have hka : ∀ z ∈ tsupport h, ContDiffAt ℝ ∞ k z := fun z hz =>
    hk.contDiffAt (hU.mem_nhds (hhU hz))
  have hkz : ∀ {z}, k =ᶠ[𝓝 z] (fun _ => 0) → ∀ v,
      (fun w => fderiv ℝ k w v) =ᶠ[𝓝 z] fun _ => 0 := fun {z} hz v => by
    filter_upwards [eventually_eventually_nhds.2 hz] with w hw
    have : k =ᶠ[𝓝 w] fun _ => 0 := hw
    rw [this.fderiv_eq]; simp
  have c0 : ∀ {f g : ℂ → ℝ} {z}, g =ᶠ[𝓝 z] (fun _ => 0) → ContinuousAt (fun w => f w * g w) z :=
    fun {f g z} hz => (continuousAt_const (y := (0 : ℝ))).congr (by
      filter_upwards [hz] with w hw; rw [hw, mul_zero])
  have i1 : ∀ v w, Integrable fun z => h z * fderiv ℝ (fun u => fderiv ℝ k u v) z w := fun v w =>
    p1ua_integrable_cs hhc (fun z hz => by rw [image_eq_zero_of_notMem_tsupport hz, zero_mul])
      fun z hz => by
        rcases hs z (hhU hz) with h1 | h1
        · refine c0 ?_
          filter_upwards [eventually_eventually_nhds.2 (hkz h1 v)] with u hu
          have : (fun w => fderiv ℝ k w v) =ᶠ[𝓝 u] fun _ => 0 := hu
          rw [this.fderiv_eq]; simp
        · exact h1.continuousAt.mul (p1ua_d_cont (p1ua_d_cont (hka z hz) v) w).continuousAt
  have i2 : ∀ v w, Integrable fun z => fderiv ℝ h z w * fderiv ℝ k z v := fun v w =>
    p1ua_integrable_cs hhc (fun z hz => by rw [p1ua_d_zero hz, zero_mul]) fun z hz => by
      rcases hs z (hhU hz) with h1 | h1
      · exact c0 (hkz h1 v)
      · exact (p1ua_d_cont h1 w).continuousAt.mul (p1ua_d_cont (hka z hz) v).continuousAt
  have i3 : ∀ v, Integrable fun z => h z * fderiv ℝ k z v := fun v =>
    p1ua_integrable_cs hhc (fun z hz => by rw [image_eq_zero_of_notMem_tsupport hz, zero_mul])
      fun z hz => by
        rcases hs z (hhU hz) with h1 | h1
        · exact c0 (hkz h1 v)
        · exact h1.continuousAt.mul (p1ua_d_cont (hka z hz) v).continuousAt
  have key : ∀ v w, ∫ z, h z * fderiv ℝ (fun u => fderiv ℝ k u v) z w =
      -∫ z, fderiv ℝ h z w * fderiv ℝ k z v := fun v w => by
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (i2 v w) (i1 v w) (i3 v)
      (fun z hz => ?_) fun z hz => (p1ua_d_cont (hka z hz) v).differentiableAt (by simp)
    by_cases hzh : z ∈ tsupport h
    · rcases hs z (hhU hzh) with h1 | h1
      · exact absurd hz (notMem_tsupport_iff_eventuallyEq.2 (hkz h1 v))
      · exact h1.differentiableAt (by simp)
    · exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 hzh)
  have hsym : ∫ z, h z * fderiv ℝ (fun u => fderiv ℝ k u 1) z I =
      ∫ z, h z * fderiv ℝ (fun u => fderiv ℝ k u I) z 1 := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ tsupport h
    · have h1 := hka z hz
      have h2 : DifferentiableAt ℝ (fderiv ℝ k) z :=
        (h1.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
      have e : ∀ v w, fderiv ℝ (fun u => fderiv ℝ k u v) z w = fderiv ℝ (fderiv ℝ k) z w v :=
        fun v w => by rw [fderiv_clm_apply h2 (differentiableAt_const v)]; simp
      have h3 : IsSymmSndFDerivAt ℝ k z :=
        ContDiffAt.isSymmSndFDerivAt (n := 2) (contDiffAt_infty.1 h1 2) (by simp)
      simp only
      rw [e, e, h3 I 1]
    · simp only
      rw [image_eq_zero_of_notMem_tsupport hz, zero_mul, zero_mul]
  rw [key, key, neg_inj] at hsym
  rw [integral_sub (i2 I 1) (i2 1 I), hsym, sub_self]

/-! ## 2. Functions with support in a chart -/

variable {m : ℕ} {X : NodalSurface m}

/-- A function with support in the image of a chart as a function on `S`. -/
def p1uaPull (φ : OpenPartialHomeomorph X.S ℂ) (θ : ℂ → ℝ) : X.S → ℝ :=
  φ.source.indicator fun x => θ (φ x)

section Pull

variable {φ : OpenPartialHomeomorph X.S ℂ} {θ : ℂ → ℝ}

lemma p1ua_rd_pull {z : ℂ} (hz : z ∈ φ.target) : p1uaRd φ (p1uaPull φ θ) z = θ z := by
  rw [p1uaRd, p1uaPull, indicator_of_mem (φ.map_target hz), φ.right_inv hz]

variable (hθc : HasCompactSupport θ) (hθt : tsupport θ ⊆ φ.target)

include hθc hθt

lemma p1ua_pull_closed : IsClosed (φ.symm '' tsupport θ) :=
  (IsCompact.image_of_continuousOn hθc (φ.continuousOn_symm.mono hθt)).isClosed

lemma p1ua_pull_zero {x : X.S} (hx : x ∉ φ.symm '' tsupport θ) :
    p1uaPull φ θ =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [(p1ua_pull_closed hθc hθt).isOpen_compl.mem_nhds hx] with y hy
  by_cases hys : y ∈ φ.source
  · rw [p1uaPull, indicator_of_mem hys]
    by_contra h
    exact hy ⟨φ y, subset_tsupport _ h, φ.left_inv hys⟩
  · rw [p1uaPull, indicator_of_notMem hys]

lemma p1ua_pull_tsupport : tsupport (p1uaPull φ θ) ⊆ φ.symm '' tsupport θ := fun x hx => by
  by_contra h
  exact notMem_tsupport_iff_eventuallyEq.2 (p1ua_pull_zero hθc hθt h) hx

lemma p1ua_pull_sm (hφ : P1soHolChart X φ) {x : X.S}
    (hx : x ∈ φ.source → ContDiffAt ℝ ∞ θ (φ x)) : P1uaSm X (p1uaPull φ θ) x := by
  by_cases h : x ∈ φ.symm '' tsupport θ
  · have hxs : x ∈ φ.source := by
      obtain ⟨z, hz, rfl⟩ := h; exact φ.map_target (hθt hz)
    have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (fun x => θ (φ x)) x :=
      (hx hxs).contMDiffAt.comp x (hφ.smooth x hxs)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [φ.open_source.mem_nhds hxs] with y hy
    rw [p1uaPull, indicator_of_mem hy]
  · exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (p1ua_pull_zero hθc hθt h)

end Pull

/-- `f_x g_x + f_y g_y` vanishes where one of the functions vanishes near the point. -/
lemma p1ua_G_zero {φ : OpenPartialHomeomorph X.S ℂ} {f g : X.S → ℝ} {z : ℂ} (hz : z ∈ φ.target)
    (h : f =ᶠ[𝓝 (φ.symm z)] (fun _ => 0) ∨ g =ᶠ[𝓝 (φ.symm z)] fun _ => 0) :
    p1uaG (p1uaRd φ f) (p1uaRd φ g) z = 0 := by
  have key : ∀ f : X.S → ℝ, f =ᶠ[𝓝 (φ.symm z)] (fun _ => 0) → ∀ v,
      fderiv ℝ (p1uaRd φ f) z v = 0 := fun f hf v => by
    have h1 : p1uaRd φ f =ᶠ[𝓝 z] fun _ => 0 := (φ.continuousAt_symm hz).eventually hf
    rw [h1.fderiv_eq]; simp
  rcases h with h | h <;> simp [p1uaG, key _ h]

/-! ## 3. The dipole and its functional -/

variable (X) in
/-- The data of a dipole: a holomorphic chart with `φ₀(p) = 0`, the coefficient `c`, and the radius
`R` of the cut-off function. -/
structure P1uaDip where
  p : X.S
  φ : OpenPartialHomeomorph X.S ℂ
  hol : P1soHolChart X φ
  mem : p ∈ φ.source
  zero : φ p = 0
  c : ℂ
  R : ℝ
  pos : 0 < R
  sub : closedBall (0 : ℂ) (2 * R) ⊆ φ.target

namespace P1uaDip

variable (d : P1uaDip X)

/-- The cut-off function. -/
def χ : ContDiffBump (0 : ℂ) := ⟨d.R, 2 * d.R, d.pos, by linarith [d.pos]⟩

/-- The disc of radius `2 R`. -/
def B : Set ℂ := closedBall 0 (2 * d.R)

lemma χ_tsupport : tsupport d.χ = d.B := d.χ.tsupport_eq

/-- `χ Re(c/z)`. -/
def h₁ (z : ℂ) : ℝ := d.χ z * (d.c / z).re

/-- `χ Im(c/z)`. -/
def h₂ (z : ℂ) : ℝ := d.χ z * (d.c / z).im

lemma χ_one {z : ℂ} (hz : z ∈ ball (0 : ℂ) d.R) : d.χ =ᶠ[𝓝 z] fun _ => 1 := by
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  exact d.χ.one_of_mem_closedBall (ball_subset_closedBall hw)

lemma tsupport_h₁ : tsupport d.h₁ ⊆ d.B := by
  rw [← d.χ_tsupport]; exact tsupport_mul_subset_left
lemma tsupport_h₂ : tsupport d.h₂ ⊆ d.B := by
  rw [← d.χ_tsupport]; exact tsupport_mul_subset_left
lemma B_compact : IsCompact d.B := isCompact_closedBall _ _
lemma hcs_h₁ : HasCompactSupport d.h₁ :=
  d.B_compact.of_isClosed_subset (isClosed_tsupport _) d.tsupport_h₁
lemma hcs_h₂ : HasCompactSupport d.h₂ :=
  d.B_compact.of_isClosed_subset (isClosed_tsupport _) d.tsupport_h₂

/-- The differential of `c/z`. -/
lemma hasFDerivAt_div {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (fun w => d.c / w) ((-(d.c / z ^ 2)) • (1 : ℂ →L[ℝ] ℂ)) z := by
  have h1 : HasDerivAt (fun w => d.c / w) (-(d.c / z ^ 2)) z := by
    have := (hasDerivAt_inv hz).const_mul d.c
    simpa [div_eq_mul_inv] using this
  exact h1.complexToReal_fderiv

lemma smooth_div {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (fun w => d.c / w) z :=
  ContDiffAt.restrict_scalars ℝ
    ((contDiffAt_const (c := d.c)).div (contDiffAt_id (𝕜 := ℂ) (n := ∞)) hz)

lemma smooth_re {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (fun w => (d.c / w).re) z :=
  Complex.reCLM.contDiff.contDiffAt.comp z (d.smooth_div hz)
lemma smooth_im {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (fun w => (d.c / w).im) z :=
  Complex.imCLM.contDiff.contDiffAt.comp z (d.smooth_div hz)
lemma smooth_h₁ {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ d.h₁ z :=
  d.χ.contDiff.contDiffAt.mul (d.smooth_re hz)
lemma smooth_h₂ {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ d.h₂ z :=
  d.χ.contDiff.contDiffAt.mul (d.smooth_im hz)

/-- The first component of `θ`. -/
def Θ₁ (z : ℂ) : ℝ := fderiv ℝ d.χ z 1 * (d.c / z).re - fderiv ℝ d.χ z I * (d.c / z).im

/-- The second component of `θ`. -/
def Θ₂ (z : ℂ) : ℝ := fderiv ℝ d.χ z I * (d.c / z).re + fderiv ℝ d.χ z 1 * (d.c / z).im

lemma Θ_eq {z : ℂ} (hz : z ≠ 0) : d.Θ₁ z = fderiv ℝ d.h₁ z 1 - fderiv ℝ d.h₂ z I ∧
    d.Θ₂ z = fderiv ℝ d.h₁ z I + fderiv ℝ d.h₂ z 1 := by
  have h1 := d.hasFDerivAt_div hz
  set a : ℂ := -(d.c / z ^ 2) with ha
  have hr : HasFDerivAt (fun w => (d.c / w).re) (Complex.reCLM.comp (a • (1 : ℂ →L[ℝ] ℂ))) z :=
    Complex.reCLM.hasFDerivAt.comp z h1
  have hi : HasFDerivAt (fun w => (d.c / w).im) (Complex.imCLM.comp (a • (1 : ℂ →L[ℝ] ℂ))) z :=
    Complex.imCLM.hasFDerivAt.comp z h1
  have hχ : HasFDerivAt d.χ (fderiv ℝ d.χ z) z :=
    (d.χ.contDiff (n := 1)).differentiable (by simp) z |>.hasFDerivAt
  have e1 : fderiv ℝ d.h₁ z = _ := (hχ.mul hr).fderiv
  have e2 : fderiv ℝ d.h₂ z = _ := (hχ.mul hi).fderiv
  rw [e1, e2, Θ₁, Θ₂]
  constructor <;> simp <;> ring

lemma d_χ_zero {z : ℂ} (hz : z ∈ ball (0 : ℂ) d.R) (v : ℂ) : fderiv ℝ d.χ z v = 0 := by
  rw [(d.χ_one hz).fderiv_eq]; simp

lemma Θ_zero {z : ℂ} (hz : z ∈ ball (0 : ℂ) d.R) : d.Θ₁ z = 0 ∧ d.Θ₂ z = 0 := by
  rw [Θ₁, Θ₂, d.d_χ_zero hz, d.d_χ_zero hz]; simp

lemma Θ_cont : Continuous d.Θ₁ ∧ Continuous d.Θ₂ := by
  have hd : ∀ v, Continuous fun z => fderiv ℝ d.χ z v := fun v =>
    (p1ua_contDiff_d d.χ.contDiff v).continuous
  constructor <;> refine continuous_iff_continuousAt.2 fun z => ?_ <;>
    by_cases hz : z = 0
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [ball_mem_nhds z d.pos] with w hw
    exact (d.Θ_zero (by rwa [hz] at hw)).1.symm
  · exact ((hd 1).continuousAt.mul (d.smooth_re hz).continuousAt).sub
      ((hd I).continuousAt.mul (d.smooth_im hz).continuousAt)
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [ball_mem_nhds z d.pos] with w hw
    exact (d.Θ_zero (by rwa [hz] at hw)).2.symm
  · exact ((hd I).continuousAt.mul (d.smooth_re hz).continuousAt).add
      ((hd 1).continuousAt.mul (d.smooth_im hz).continuousAt)

/-- The singular function `χ Re(c/φ₀)` on `S`. -/
def H : X.S → ℝ := p1uaPull d.φ d.h₁

lemma H_smooth {x : X.S} (hx : x ≠ d.p) : P1uaSm X d.H x :=
  p1ua_pull_sm d.hcs_h₁ (d.tsupport_h₁.trans d.sub) d.hol fun hxs => d.smooth_h₁ fun h =>
    hx (d.φ.injOn hxs d.mem (h.trans d.zero.symm))

lemma H_zero {x : X.S} (hx : x ∉ d.φ.symm '' tsupport d.h₁) : d.H =ᶠ[𝓝 x] fun _ => 0 :=
  p1ua_pull_zero d.hcs_h₁ (d.tsupport_h₁.trans d.sub) hx

lemma H_near : ∀ᶠ x in 𝓝 d.p, d.H x = (d.c / d.φ x).re := by
  have h1 : d.φ ⁻¹' ball 0 d.R ∈ 𝓝 d.p :=
    (d.φ.continuousAt d.mem).preimage_mem_nhds (by rw [d.zero]; exact ball_mem_nhds _ d.pos)
  filter_upwards [d.φ.open_source.mem_nhds d.mem, h1] with x hx hx'
  rw [H, p1uaPull, indicator_of_mem hx, h₁, (d.χ_one hx').self_of_nhds, one_mul]

/-- The integrand of the functional. -/
def L (g : X.S → ℝ) (z : ℂ) : ℝ :=
  fderiv ℝ (p1uaRd d.φ g) z 1 * d.Θ₁ z + fderiv ℝ (p1uaRd d.φ g) z I * d.Θ₂ z

lemma rd_smooth (g : P1uaV X) : ContDiffOn ℝ ∞ (p1uaRd d.φ g) d.φ.target :=
  p1ua_rd_contDiffOn d.hol fun x _ => g.sm x

lemma L_integrable (g : P1uaV X) : IntegrableOn (d.L g) d.B := by
  have h1 := (d.rd_smooth g).continuousOn_fderiv_of_isOpen d.φ.open_target (by simp)
  refine ContinuousOn.integrableOn_compact d.B_compact ?_
  refine ContinuousOn.mono ?_ d.sub
  exact ((h1.clm_apply continuousOn_const).mul d.Θ_cont.1.continuousOn).add
    ((h1.clm_apply continuousOn_const).mul d.Θ_cont.2.continuousOn)

/-- **The functional of the dipole.** -/
def ell : P1uaV X →ₗ[ℝ] ℝ where
  toFun g := -∫ z in d.B, d.L g z
  map_add' f g := by
    rw [← neg_add, ← integral_add (d.L_integrable f) (d.L_integrable g)]
    congr 1
    refine setIntegral_congr_fun d.B_compact.isClosed.measurableSet fun z hz => ?_
    simp only [L, P1uaAt.rd_add _ d.hol f g (d.sub hz)]
    ring
  map_smul' a g := by
    rw [RingHom.id_apply, smul_eq_mul, mul_neg, ← integral_const_mul]
    congr 1
    refine setIntegral_congr_fun d.B_compact.isClosed.measurableSet fun z hz => ?_
    simp only [L, P1uaAt.rd_smul _ d.hol a g (d.sub hz)]
    ring

lemma ell_apply (g : P1uaV X) : d.ell g = -∫ z in d.B, d.L g z := rfl

/-- The functional is bounded by the Dirichlet integral. -/
lemma ell_le (A : P1uaAt X) (g : P1uaV X) :
    2 * d.ell g ≤ A.D g g + ∫ z in d.B, (d.Θ₁ z ^ 2 + d.Θ₂ z ^ 2) := by
  have h1 := A.D_ge d.hol g d.B_compact d.sub
  have hc : ContinuousOn (p1uaE (p1uaRd d.φ g)) d.φ.target := by
    have := p1ua_G_cont d.φ.open_target (d.rd_smooth g) (d.rd_smooth g)
    exact this.congr fun z _ => (p1ua_G_self _ z).symm
  have i1 : IntegrableOn (p1uaE (p1uaRd d.φ g)) d.B :=
    (hc.mono d.sub).integrableOn_compact d.B_compact
  have i2 : IntegrableOn (fun z => d.Θ₁ z ^ 2 + d.Θ₂ z ^ 2) d.B :=
    ((d.Θ_cont.1.pow 2).add (d.Θ_cont.2.pow 2)).continuousOn.integrableOn_compact d.B_compact
  refine le_trans ?_ (add_le_add_left h1 _)
  rw [ell_apply, mul_neg, ← integral_const_mul, ← integral_neg, ← integral_add i1 i2]
  refine setIntegral_mono ((d.L_integrable g).const_mul 2).neg (i1.add i2) fun z => ?_
  simp only [L, p1uaE]
  nlinarith [sq_nonneg (fderiv ℝ (p1uaRd d.φ g) z 1 + d.Θ₁ z),
    sq_nonneg (fderiv ℝ (p1uaRd d.φ g) z I + d.Θ₂ z)]

lemma rd_zero {g : X.S → ℝ} {z : ℂ} (hz : z ∈ d.φ.target) (h : d.φ.symm z ∉ tsupport g) :
    p1uaRd d.φ g =ᶠ[𝓝 z] fun _ => 0 :=
  (d.φ.continuousAt_symm hz).eventually (notMem_tsupport_iff_eventuallyEq.1 h)

/-- **The functional vanishes on functions with support near `p`.** -/
theorem ell_near (g : P1uaV X) (hg : ∀ x ∈ tsupport g, x ∈ d.φ.source ∧ d.φ x ∈ ball (0 : ℂ) d.R) :
    d.ell g = 0 := by
  rw [ell_apply, neg_eq_zero]
  refine setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_
  by_cases h : d.φ.symm z ∈ tsupport g
  · have h1 := (hg _ h).2
    rw [d.φ.right_inv (d.sub hz)] at h1
    rw [L, (d.Θ_zero h1).1, (d.Θ_zero h1).2, mul_zero, mul_zero, add_zero]
  · rw [L, (d.rd_zero (d.sub hz) h).fderiv_eq]; simp

/-- **The functional on functions with support away from `p`**, read in any chart. -/
theorem ell_off {ψ : OpenPartialHomeomorph X.S ℂ} (hψ : P1soHolChart X ψ) (g : P1uaV X)
    (hg : tsupport g ⊆ ψ.source) (hp : d.p ∉ tsupport g) :
    d.ell g = -∫ z in ψ.target, p1uaG (p1uaRd ψ d.H) (p1uaRd ψ g) z := by
  classical
  set k := p1uaRd d.φ g with hk
  have hz0 : ∀ z ∈ d.φ.target, d.φ.symm z ∈ tsupport g → z ≠ 0 := fun z hz h h0 => hp (by
    have : d.φ.symm z = d.p := by rw [h0, ← d.zero, d.φ.left_inv d.mem]
    rwa [this] at h)
  -- the term which integrates to zero
  have hanti := p1ua_antisymm (h := d.h₂) (k := k) d.φ.open_target d.hcs_h₂
    (d.tsupport_h₂.trans d.sub) (d.rd_smooth g) fun z hz => by
      by_cases h : d.φ.symm z ∈ tsupport g
      · exact Or.inr (d.smooth_h₂ (hz0 z hz h))
      · exact Or.inl (d.rd_zero hz h)
  have hBm : MeasurableSet d.B := d.B_compact.isClosed.measurableSet
  have hanti' : ∫ z in d.B, (fderiv ℝ d.h₂ z 1 * fderiv ℝ k z I -
      fderiv ℝ d.h₂ z I * fderiv ℝ k z 1) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, hanti]
    intro z hz
    rw [p1ua_d_zero fun h => hz (d.tsupport_h₂ h), p1ua_d_zero fun h => hz (d.tsupport_h₂ h)]
    ring
  have e1 : ∀ z ∈ d.B, d.L g z - (fderiv ℝ d.h₂ z 1 * fderiv ℝ k z I -
      fderiv ℝ d.h₂ z I * fderiv ℝ k z 1) = p1uaG d.h₁ k z := fun z hz => by
    by_cases h : d.φ.symm z ∈ tsupport g
    · obtain ⟨h1, h2⟩ := d.Θ_eq (hz0 z (d.sub hz) h)
      rw [L, h1, h2, p1uaG]; ring
    · have h1 : ∀ v, fderiv ℝ k z v = 0 := fun v => by
        rw [hk, (d.rd_zero (d.sub hz) h).fderiv_eq]; simp
      rw [L, p1uaG, ← hk, h1, h1]; ring
  have i2 : IntegrableOn (fun z => fderiv ℝ d.h₂ z 1 * fderiv ℝ k z I -
      fderiv ℝ d.h₂ z I * fderiv ℝ k z 1) d.B := by
    refine ContinuousOn.integrableOn_compact d.B_compact fun z hz =>
      ContinuousAt.continuousWithinAt ?_
    by_cases h : d.φ.symm z ∈ tsupport g
    · have h2 := d.smooth_h₂ (hz0 z (d.sub hz) h)
      have h3 := (d.rd_smooth g).contDiffAt (d.φ.open_target.mem_nhds (d.sub hz))
      exact ((p1ua_d_cont h2 1).continuousAt.mul (p1ua_d_cont h3 I).continuousAt).sub
        ((p1ua_d_cont h2 I).continuousAt.mul (p1ua_d_cont h3 1).continuousAt)
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [eventually_eventually_nhds.2 (d.rd_zero (d.sub hz) h)] with w hw
      have : k =ᶠ[𝓝 w] fun _ => 0 := hw
      rw [this.fderiv_eq]; simp
  have e2 : ∫ z in d.B, d.L g z = ∫ z in d.B, p1uaG d.h₁ k z := by
    rw [← setIntegral_congr_fun hBm e1, integral_sub (d.L_integrable g) i2, hanti', sub_zero]
  -- the change of charts
  set O := (d.φ.source ∩ ψ.source) ∩ {d.p}ᶜ with hO
  have hOo : IsOpen O := (d.φ.open_source.inter ψ.open_source).inter isOpen_compl_singleton
  set w : X.S → ℝ := O.indicator fun _ => 1 with hw
  have e3 : ∫ z in d.B, p1uaG d.h₁ k z = p1uaI d.φ w d.H g := by
    rw [p1uaI, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero d.φ.open_target.measurableSet d.sub]
    · refine setIntegral_congr_fun hBm fun z hz => ?_
      have hzt := d.sub hz
      have e4 : p1uaG (p1uaRd d.φ d.H) k z = p1uaG d.h₁ k z := by
        have : p1uaRd d.φ d.H =ᶠ[𝓝 z] d.h₁ := by
          filter_upwards [d.φ.open_target.mem_nhds hzt] with u hu using p1ua_rd_pull hu
        rw [p1uaG, this.fderiv_eq, p1uaG]
      rw [← e4]
      by_cases h : d.φ.symm z ∈ tsupport g
      · have hm : d.φ.symm z ∈ O := ⟨⟨d.φ.map_target hzt, hg h⟩, fun h' => hp (by
          rw [mem_singleton_iff] at h'; rwa [h'] at h)⟩
        rw [hw, indicator_of_mem hm, one_mul]
      · rw [hk, p1ua_G_zero hzt (Or.inr (notMem_tsupport_iff_eventuallyEq.1 h)), mul_zero]
    · intro z hz
      rw [p1ua_G_zero hz.1 (Or.inl (d.H_zero ?_)),
        mul_zero]
      rintro ⟨z', hz', h'⟩
      rw [← d.φ.symm.injOn (d.sub (d.tsupport_h₁ hz')) hz.1 h'] at hz
      exact hz.2 (d.tsupport_h₁ hz')
  have e5 : p1uaI ψ w d.H g = ∫ z in ψ.target, p1uaG (p1uaRd ψ d.H) (p1uaRd ψ g) z := by
    refine setIntegral_congr_fun ψ.open_target.measurableSet fun z hz => ?_
    by_cases h : ψ.symm z ∈ tsupport g
    · by_cases h' : ψ.symm z ∈ d.φ.source
      · have hm : ψ.symm z ∈ O := ⟨⟨h', hg h⟩, fun h' => hp (by
          rw [mem_singleton_iff] at h'; rwa [h'] at h)⟩
        rw [hw, indicator_of_mem hm, one_mul]
      · rw [p1ua_G_zero hz (Or.inl (d.H_zero ?_)),
          mul_zero]
        rintro ⟨z', hz', h2⟩
        exact h' (h2 ▸ d.φ.map_target (d.sub (d.tsupport_h₁ hz')))
    · rw [p1ua_G_zero hz (Or.inr (notMem_tsupport_iff_eventuallyEq.1 h)), mul_zero]
  rw [ell_apply, e2, e3, p1ua_I_eq d.hol hψ hOo (fun x hx => hx.1.1) (fun x hx => hx.1.2)
    (fun x hx => indicator_of_notMem hx _) (fun x hx => d.H_smooth hx.2) (fun x _ => g.sm x), e5]

end P1uaDip

end GWMemoir
