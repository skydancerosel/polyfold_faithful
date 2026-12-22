import GWMemoir.P1Sol3
import Mathlib.Analysis.Complex.Harmonic.Analytic

/-!
# Harmonic functions with a dipole singularity on a component: definitions and statement

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.2 (p. 3): the
noded Riemann surfaces `(S, j, M, D)`.  Let `C` be a component of `S`, `p ∈ C`, and `z` a
holomorphic coordinate at `p` with `z(p) = 0`.  For every `c ∈ ℂ` there is a harmonic function `u`
on `C \ {p}` with `u = Re(c/z) +` (a harmonic function) near `p` (the classical existence theorem
for a dipole, proved with Dirichlet's principle in the form of Weyl).  The differentials `du` for
`c = 1` and `c = -i` are the closed and co-closed forms with the singularities `d Re(1/z)`,
`d Im(1/z)`.

Harmonic is meant in the form: near each point `u` is the real part of a holomorphic function.
This does not refer to a metric.

* `P1uaHolAt`: a complex function on `S` is holomorphic near a point (read in one holomorphic
  chart); `P1uaHolAt.read`: then so it is in every holomorphic chart at the point;
  `P1uaHolAt.eventually`, `.add`, `.sub`, `.mul`, `.const`, `.congr`, `p1ua_hol_chart`.
* `P1uaPot X p φ c u`: `u` is harmonic on `C \ {p}` with the singularity `Re(c/φ)` at `p`.
* **`P1uaMain`**: the statement of the existence theorem.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Complex (I)

noncomputable section

namespace GWMemoir

variable {m : ℕ} {X : NodalSurface m}

/-! ## 1. Transitions between holomorphic charts -/

/-- **The transition between two holomorphic charts is holomorphic.** -/
theorem p1ua_trans_differentiableAt {φ ψ : OpenPartialHomeomorph X.S ℂ} (hφ : P1soHolChart X φ)
    (hψ : P1soHolChart X ψ) {z : ℂ} (hz : z ∈ φ.target) (hzψ : φ.symm z ∈ ψ.source) :
    DifferentiableAt ℂ (fun w => ψ (φ.symm w)) z := by
  have h1 := (hψ.mdiff hzψ).hasMFDerivAt
  have h2 := (hφ.mdiff_symm hz).hasMFDerivAt
  have h3 : HasFDerivAt (fun w => ψ (φ.symm w))
      ((X.areaMD ψ (φ.symm z)).comp (P1soHolChart.Dsymm φ z)) z :=
    (HasMFDerivAt.comp z h1 h2).hasFDerivAt
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨h3.differentiableAt, ?_⟩
  rw [h3.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have h4 := hφ.Dsymm_I hz 1
  rw [mul_one] at h4
  rw [h4, hψ.holo _ hzψ, smul_eq_mul]

/-- The transition is analytic. -/
theorem p1ua_trans_analyticAt {φ ψ : OpenPartialHomeomorph X.S ℂ} (hφ : P1soHolChart X φ)
    (hψ : P1soHolChart X ψ) {z : ℂ} (hz : z ∈ φ.target) (hzψ : φ.symm z ∈ ψ.source) :
    AnalyticAt ℂ (fun w => ψ (φ.symm w)) z := by
  have hO : IsOpen (φ.target ∩ φ.symm ⁻¹' ψ.source) := φ.symm.isOpen_inter_preimage ψ.open_source
  exact DifferentiableOn.analyticAt (s := φ.target ∩ φ.symm ⁻¹' ψ.source)
    (fun w hw => (p1ua_trans_differentiableAt hφ hψ hw.1 hw.2).differentiableWithinAt)
    (hO.mem_nhds ⟨hz, hzψ⟩)

/-! ## 2. Holomorphic functions near a point -/

/-- **`f` is holomorphic near `y`**: read in some holomorphic chart at `y` it is analytic. -/
def P1uaHolAt (X : NodalSurface m) (f : X.S → ℂ) (y : X.S) : Prop :=
  ∃ φ : OpenPartialHomeomorph X.S ℂ, P1soHolChart X φ ∧ y ∈ φ.source ∧
    AnalyticAt ℂ (fun z => f (φ.symm z)) (φ y)

/-- A holomorphic function is analytic in every holomorphic chart at the point. -/
theorem P1uaHolAt.read {f : X.S → ℂ} {y : X.S} (h : P1uaHolAt X f y)
    {ψ : OpenPartialHomeomorph X.S ℂ} (hψ : P1soHolChart X ψ) (hy : y ∈ ψ.source) :
    AnalyticAt ℂ (fun z => f (ψ.symm z)) (ψ y) := by
  obtain ⟨φ, hφ, hyφ, hf⟩ := h
  have ht : AnalyticAt ℂ (fun w => φ (ψ.symm w)) (ψ y) :=
    p1ua_trans_analyticAt hψ hφ (ψ.map_source hy) (by rwa [ψ.left_inv hy])
  have hc := AnalyticAt.fun_comp (g := fun z => f (φ.symm z)) (f := fun w => φ (ψ.symm w))
    (x := ψ y) (by rwa [ψ.left_inv hy]) ht
  refine hc.congr ?_
  have hO : IsOpen (ψ.target ∩ ψ.symm ⁻¹' φ.source) := ψ.symm.isOpen_inter_preimage φ.open_source
  filter_upwards [hO.mem_nhds ⟨ψ.map_source hy, by rwa [mem_preimage, ψ.left_inv hy]⟩] with w hw
  rw [φ.left_inv hw.2]

/-- Holomorphy near a point is an open condition. -/
theorem P1uaHolAt.eventually {f : X.S → ℂ} {y : X.S} (h : P1uaHolAt X f y) :
    ∀ᶠ x in 𝓝 y, P1uaHolAt X f x := by
  obtain ⟨φ, hφ, hyφ, hf⟩ := h
  filter_upwards [φ.open_source.mem_nhds hyφ,
    (φ.continuousAt hyφ).eventually hf.eventually_analyticAt] with x hx hx'
  exact ⟨φ, hφ, hx, hx'⟩

lemma p1ua_comp_symm {β : Type*} {f g : X.S → β} {y : X.S} {φ : OpenPartialHomeomorph X.S ℂ}
    (hy : y ∈ φ.source) (h : f =ᶠ[𝓝 y] g) :
    (fun z => f (φ.symm z)) =ᶠ[𝓝 (φ y)] fun z => g (φ.symm z) := by
  have := φ.continuousAt_symm (φ.map_source hy)
  rw [ContinuousAt, φ.left_inv hy] at this
  exact this.eventually h

theorem P1uaHolAt.congr {f g : X.S → ℂ} {y : X.S} (h : P1uaHolAt X f y) (hg : f =ᶠ[𝓝 y] g) :
    P1uaHolAt X g y := by
  obtain ⟨φ, hφ, hyφ, hf⟩ := h
  exact ⟨φ, hφ, hyφ, hf.congr (p1ua_comp_symm hyφ hg)⟩

theorem P1uaHolAt.continuousAt {f : X.S → ℂ} {y : X.S} (h : P1uaHolAt X f y) :
    ContinuousAt f y := by
  obtain ⟨φ, hφ, hyφ, hf⟩ := h
  have h1 : ContinuousAt (fun x => f (φ.symm (φ x))) y :=
    ContinuousAt.comp (g := fun z => f (φ.symm z)) hf.continuousAt (φ.continuousAt hyφ)
  refine h1.congr ?_
  filter_upwards [φ.open_source.mem_nhds hyφ] with x hx
  rw [φ.left_inv hx]

theorem P1uaHolAt.const (c : ℂ) (y : X.S) : P1uaHolAt X (fun _ => c) y := by
  obtain ⟨φ, hφ, hy, -⟩ := p1so_exists_holChart X y
  exact ⟨φ, hφ, hy, analyticAt_const⟩

theorem P1uaHolAt.add {f g : X.S → ℂ} {y : X.S} (hf : P1uaHolAt X f y) (hg : P1uaHolAt X g y) :
    P1uaHolAt X (fun x => f x + g x) y := by
  obtain ⟨φ, hφ, hy, h⟩ := hf
  exact ⟨φ, hφ, hy, h.add (hg.read hφ hy)⟩

theorem P1uaHolAt.sub {f g : X.S → ℂ} {y : X.S} (hf : P1uaHolAt X f y) (hg : P1uaHolAt X g y) :
    P1uaHolAt X (fun x => f x - g x) y := by
  obtain ⟨φ, hφ, hy, h⟩ := hf
  exact ⟨φ, hφ, hy, h.sub (hg.read hφ hy)⟩

theorem P1uaHolAt.mul {f g : X.S → ℂ} {y : X.S} (hf : P1uaHolAt X f y) (hg : P1uaHolAt X g y) :
    P1uaHolAt X (fun x => f x * g x) y := by
  obtain ⟨φ, hφ, hy, h⟩ := hf
  exact ⟨φ, hφ, hy, h.mul (hg.read hφ hy)⟩

/-- A holomorphic chart is a holomorphic function. -/
theorem p1ua_hol_chart {φ : OpenPartialHomeomorph X.S ℂ} (hφ : P1soHolChart X φ) {y : X.S}
    (hy : y ∈ φ.source) : P1uaHolAt X φ y := by
  refine ⟨φ, hφ, hy, analyticAt_id.congr ?_⟩
  filter_upwards [φ.open_target.mem_nhds (φ.map_source hy)] with z hz
  exact (φ.right_inv hz).symm

/-! ## 3. Harmonic functions and the statement -/

/-- `u` is harmonic near `y`: it is the real part of a holomorphic function near `y`. -/
def P1uaHarmAt (X : NodalSurface m) (u : X.S → ℝ) (y : X.S) : Prop :=
  ∃ F, P1uaHolAt X F y ∧ ∀ᶠ x in 𝓝 y, u x = (F x).re

/-- **`u` is a potential with the singularity `Re(c/φ)` at `p`**: harmonic at the points of the
component of `p` other than `p`, and `u = Re(c/φ + G)` near `p`, off `p`, with `G` holomorphic
near `p`. -/
structure P1uaPot (X : NodalSurface m) (p : X.S) (φ : OpenPartialHomeomorph X.S ℂ) (c : ℂ)
    (u : X.S → ℝ) : Prop where
  harm : ∀ y ∈ connectedComponent p, y ≠ p → P1uaHarmAt X u y
  pole : ∃ G, P1uaHolAt X G p ∧ ∀ᶠ x in 𝓝[≠] p, u x = (c / φ x + G x).re

/-- **The existence theorem for dipoles**: at every point `p`, for every holomorphic chart `φ` with
`φ(p) = 0` and every `c ∈ ℂ`, there is a harmonic function on the component of `p`, off `p`, with
the singularity `Re(c/φ)`. -/
def P1uaMain : Prop :=
  ∀ (m : ℕ) (X : NodalSurface m) (p : X.S) (φ : OpenPartialHomeomorph X.S ℂ),
    P1soHolChart X φ → p ∈ φ.source → φ p = 0 → ∀ c : ℂ, ∃ u, P1uaPot X p φ c u

end GWMemoir
