import GWMemoir.General.HolomorphicIsomorphism

/-!
# Maps which are holomorphic for two complex structures

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1: tools for Theorems 2.13 and 2.19.

## Main results

* **`holMapAt_of_hasMFDerivAt`**: a differentiable map whose differential is complex linear is holomorphic.
* **`holMapAt_symm`**: the inverse of a holomorphic homeomorphism with injective differentials is
  holomorphic.
* `surjective_of_isOpenMap`: an open map of a compact surface which preserves the components is onto.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open NodalSurface

variable {m : ℕ} {X X' : NodalSurface m}

/-- **The reading of a map with complex linear differential** has a complex derivative. -/
theorem hasDerivAt_read {f : X.S → X'.S} {φ : OpenPartialHomeomorph X.S ℂ}
    {ψ : OpenPartialHomeomorph X'.S ℂ} (hφ : P1soHolChart X φ) (hψ : P1soHolChart X' ψ) {z : ℂ}
    (hz : z ∈ φ.target) (hzs : f (φ.symm z) ∈ ψ.source) {T : E2 →L[ℝ] E2}
    (hT : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) f (φ.symm z) T)
    (hTj : ∀ v, T (X.j.J (φ.symm z) v) = X'.j.J (f (φ.symm z)) (T v)) :
    ∃ w : E2, X.areaMD φ (φ.symm z) w = 1 ∧
      HasDerivAt (fun w => ψ (f (φ.symm w))) (X'.areaMD ψ (f (φ.symm z)) (T w)) z := by
  have hy := φ.map_target hz
  set y := φ.symm z with hyd
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm z (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm z) :=
    ((hφ.smooth_symm z hz).mdifferentiableAt (by simp)).hasMFDerivAt
  set S : ℂ →L[ℝ] E2 := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm z with hS
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w => ψ (f (φ.symm w))) z
      ((X'.areaMD ψ (f y)).comp (T.comp S)) :=
    HasMFDerivAt.comp z (g := ψ) (hψ.mdiff hzs).hasMFDerivAt (HasMFDerivAt.comp z (g := f) hT h1)
  have h3 : HasFDerivAt (fun w => ψ (f (φ.symm w))) ((X'.areaMD ψ (f y)).comp (T.comp S)) z :=
    hasMFDerivAt_iff_hasFDerivAt.1 h2
  -- the differential of the inverse chart is complex linear
  have h4 : ∀ w : ℂ, X.areaMD φ y (S w) = w := fun w => by
    have h5 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w => φ (φ.symm w)) z ((X.areaMD φ y).comp S) :=
      HasMFDerivAt.comp z (g := φ) (hφ.mdiff hy).hasMFDerivAt h1
    have h6 : HasFDerivAt (𝕜 := ℝ) (fun w => φ (φ.symm w)) (ContinuousLinearMap.id ℝ ℂ) z := by
      refine (hasFDerivAt_id (𝕜 := ℝ) z).congr_of_eventuallyEq ?_
      filter_upwards [φ.open_target.mem_nhds hz] with w hw using φ.right_inv hw
    have h7 : HasFDerivAt (𝕜 := ℝ) (fun w => φ (φ.symm w)) ((X.areaMD φ y).comp S) z :=
      hasMFDerivAt_iff_hasFDerivAt.1 h5
    exact congrArg (fun T : ℂ →L[ℝ] ℂ => T w) (h7.unique h6)
  have h5 : S Complex.I = X.j.J y (S 1) := areaMD_injective hφ hy (by
    rw [h4]
    refine Eq.trans ?_ (hφ.holo y hy (S 1)).symm
    change Complex.I = Complex.I * X.areaMD φ y (S 1)
    rw [h4, mul_one])
  have h6 : DifferentiableAt ℂ (fun w => ψ (f (φ.symm w))) z := by
    refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨h3.differentiableAt, ?_⟩
    rw [h3.fderiv]
    change X'.areaMD ψ (f y) (T (S Complex.I)) = Complex.I * X'.areaMD ψ (f y) (T (S 1))
    rw [h5, hTj]
    exact hψ.holo _ hzs _
  refine ⟨S 1, h4 1, ?_⟩
  have h7 := (h6.hasDerivAt.hasFDerivAt.restrictScalars ℝ).unique h3
  have h8 : deriv (fun w => ψ (f (φ.symm w))) z = X'.areaMD ψ (f y) (T (S 1)) := by
    have h9 := congrArg (fun T : ℂ →L[ℝ] ℂ => T 1) h7
    refine Eq.trans ?_ h9
    simp
  rw [← h8]
  exact h6.hasDerivAt

/-- **A differentiable map with complex linear differentials is holomorphic.** -/
theorem holMapAt_of_hasMFDerivAt {f : X.S → X'.S} {x : X.S} (hc : ContinuousAt f x)
    (h : ∀ᶠ y in 𝓝 x, ∃ T : E2 →L[ℝ] E2, HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y T ∧
      ∀ v, T (X.j.J y v) = X'.j.J (f y) (T v)) : HolMapAt X X' f x := by
  obtain ⟨φ, hφ, hx, -⟩ := p1so_exists_holChart X x
  obtain ⟨ψ, hψ, hs, -⟩ := p1so_exists_holChart X' (f x)
  have hsc : ContinuousAt φ.symm (φ x) := φ.continuousAt_symm (φ.map_source hx)
  have hsc' : Tendsto φ.symm (𝓝 (φ x)) (𝓝 x) := by
    have := hsc.tendsto
    rwa [φ.left_inv hx] at this
  have hs' : f (φ.symm (φ x)) ∈ ψ.source := by rwa [φ.left_inv hx]
  refine ⟨φ, hφ, hx, ContinuousAt.comp (g := f) (by rwa [φ.left_inv hx]) hsc, ψ, hψ, hs', ?_⟩
  refine Complex.analyticAt_iff_eventually_differentiableAt.2 ?_
  filter_upwards [φ.open_target.mem_nhds (φ.map_source hx), hsc'.eventually h,
    hsc'.eventually (hc.eventually (ψ.open_source.mem_nhds hs))] with z hz ⟨T, hT, hTj⟩ hzs
  obtain ⟨w, -, hw⟩ := hasDerivAt_read hφ hψ hz hzs hT hTj
  exact hw.differentiableAt

/-- **The inverse of a holomorphic homeomorphism** with injective differentials is holomorphic. -/
theorem holMapAt_symm (F : X.S ≃ₜ X'.S) (h : ∀ x, HolMapAt X X' F x)
    (hd : ∀ x, Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) F x)) (y : X'.S) : HolMapAt X' X F.symm y := by
  obtain ⟨x, rfl⟩ := F.surjective y
  obtain ⟨φ, hφ, hx, -⟩ := p1so_exists_holChart X x
  obtain ⟨ψ, hψ, hs, -⟩ := p1so_exists_holChart X' (F x)
  have hsc' : Tendsto ψ.symm (𝓝 (ψ (F x))) (𝓝 (F x)) := by
    have := (ψ.continuousAt_symm (ψ.map_source hs)).tendsto
    rwa [ψ.left_inv hs] at this
  have hsF : Tendsto (fun w => F.symm (ψ.symm w)) (𝓝 (ψ (F x))) (𝓝 x) := by
    have := (F.symm.continuous.tendsto (F x)).comp hsc'
    rwa [F.symm_apply_apply] at this
  have e0 : F.symm (ψ.symm (ψ (F x))) = x := by rw [ψ.left_inv hs, F.symm_apply_apply]
  have hc : ContinuousAt (fun w => F.symm (ψ.symm w)) (ψ (F x)) := by
    rw [ContinuousAt, e0]; exact hsF
  refine ⟨ψ, hψ, hs, hc, φ, hφ, (congrArg (· ∈ φ.source) e0).mpr hx, ?_⟩
  refine Complex.analyticAt_iff_eventually_differentiableAt.2 ?_
  filter_upwards [eventually_mem_nhds_iff.2 (ψ.open_target.mem_nhds (ψ.map_source hs)),
    eventually_eventually_nhds.2 (hsF.eventually (φ.open_source.mem_nhds hx))] with w hw hwφ
  have hwt : w ∈ ψ.target := mem_of_mem_nhds hw
  have hws : F.symm (ψ.symm w) ∈ φ.source := hwφ.self_of_nhds
  set z := φ (F.symm (ψ.symm w)) with hz
  have hzt : z ∈ φ.target := φ.map_source hws
  have e1 : φ.symm z = F.symm (ψ.symm w) := φ.left_inv hws
  have e2 : F (φ.symm z) = ψ.symm w := by rw [e1, F.apply_symm_apply]
  obtain ⟨v, hv, hder⟩ := hasDerivAt_read (f := F) hφ hψ hzt (by rw [e2]; exact ψ.map_target hwt)
    ((h (φ.symm z)).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
    (fun v => congrArg (fun T : E2 →L[ℝ] E2 => T v) (h (φ.symm z)).holo)
  have hne : X'.areaMD ψ (F (φ.symm z))
      ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) F (φ.symm z) : E2 →L[ℝ] E2) v) ≠ 0 := fun h0 => by
    have h1 := areaMD_injective hψ (by rw [e2]; exact ψ.map_target hwt) (h0.trans (map_zero _).symm)
    have h2 := hd (φ.symm z) (h1.trans (map_zero _).symm)
    have h3 : X.areaMD φ (φ.symm z) v = 0 := (congrArg (X.areaMD φ (φ.symm z)) h2).trans (map_zero _)
    exact zero_ne_one (h3.symm.trans hv)
  have hcw : ContinuousAt (fun w => φ (F.symm (ψ.symm w))) w :=
    ContinuousAt.comp (g := φ) (φ.continuousAt hws)
      (ContinuousAt.comp (g := F.symm) F.symm.continuous.continuousAt (ψ.continuousAt_symm hwt))
  refine (HasDerivAt.of_local_left_inverse (f := fun z => ψ (F (φ.symm z))) hcw hder hne
    ?_).differentiableAt
  filter_upwards [hw, hwφ] with w' h1 h2
  rw [φ.left_inv h2, F.apply_symm_apply, ψ.right_inv h1]

/-- **An open map of a compact surface which preserves the components is onto.** -/
theorem surjective_of_isOpenMap {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    {f : S → S} (hc : Continuous f) (ho : IsOpenMap f)
    (hf : ∀ x, f x ∈ connectedComponent x) : Surjective f := fun y => by
  have h1 : IsClopen (range f) := ⟨(isCompact_range hc).isClosed, ho.isOpen_range⟩
  exact isPreconnected_connectedComponent.subset_isClopen h1 ⟨f y, hf y, mem_range_self y⟩
    (mem_connectedComponent (x := y))

end GWMemoir.General
