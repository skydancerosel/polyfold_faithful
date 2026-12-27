import SFT.Orientation.Linearize
import SFT.Orientation.FrameChart
import SFT.Perturbation.DiscCombination
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-!
# A square root of the change of coordinates at a puncture

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8 (the asymptotic markers).

Two holomorphic coordinates `φ`, `φ'` at a point `x` with the same asymptotic marker, where `φ' = h ∘ φ` and `0 < h'(0) < 1`. By Koenigs' theorem `h` is linear in a suitable coordinate, `k ∘ h = h'(0) k`; hence `h = j ∘ j` for `j = k⁻¹(√h'(0) k)`.

* `exists_sqrt`: the function `j`.
* **`exists_root_chart`**: there are a coordinate `ψ` with the same marker and a local map `τ` of the surface with `ψ = φ ∘ τ` and `φ' = ψ ∘ τ` near `x`.
* `Angle.deriv_symm`, `Angle.of_deriv`: the marker is the argument of the derivative of the change of coordinates.
-/

set_option autoImplicit false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT.Orientation

open NodedSurface

/-! ## 1. The square root of a function -/

/-- **A holomorphic function `h` with `h(0) = 0`, `0 < h'(0) < 1` is `j ∘ j` near `0`**, with `j(0) = 0`, `j'(0) > 0`. -/
theorem exists_sqrt {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (h0 : h 0 = 0) {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (hd : deriv h 0 = c) :
    ∃ j : ℂ → ℂ, ∃ r : ℝ, 0 < r ∧ AnalyticAt ℂ j 0 ∧ j 0 = 0 ∧ deriv j 0 = r ∧ ∀ᶠ z in 𝓝 0, j (j z) = h z := by
  obtain ⟨k, k1, k2, k3, k4⟩ := exists_linearization hh h0 hd (Complex.ofReal_ne_zero.2 hc.ne') (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]; exact hc1)
  have k3' : deriv k 0 ≠ 0 := by rw [k3]; exact one_ne_zero
  let l : ℂ → ℂ := k1.hasStrictDerivAt.localInverse _ _ _ k3'
  have l1 : AnalyticAt ℂ l 0 := by have := k1.analyticAt_localInverse k3'; rwa [k2] at this
  have l2 : ∀ᶠ z in 𝓝 0, l (k z) = z := HasStrictDerivAt.eventually_left_inverse k1.hasStrictDerivAt k3'
  have l3 : ∀ᶠ z in 𝓝 0, k (l z) = z := by have := HasStrictDerivAt.eventually_right_inverse k1.hasStrictDerivAt k3'; rwa [k2] at this
  have l0 : l 0 = 0 := by have := l2.self_of_nhds; rwa [k2] at this
  have l4 : deriv l 0 = 1 := by
    have e1 : HasDerivAt (fun z => l (k z)) (deriv l 0 * deriv k 0) 0 := HasDerivAt.comp (h₂ := l) (h := k) 0 (by rw [k2]; exact l1.differentiableAt.hasDerivAt) k1.differentiableAt.hasDerivAt
    have e2 := (e1.congr_of_eventuallyEq (l2.mono fun _ h => h.symm)).unique (hasDerivAt_id (0 : ℂ))
    rwa [k3, mul_one] at e2
  let s : ℂ := (Real.sqrt c : ℝ)
  have hs : s * s = c := by change ((Real.sqrt c : ℝ) : ℂ) * _ = _; rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc.le]
  have m1 : AnalyticAt ℂ (fun z => s * k z) 0 := analyticAt_const.mul k1
  have m2 : s * k 0 = 0 := by rw [k2, mul_zero]
  have hj : AnalyticAt ℂ (fun z => l (s * k z)) 0 := AnalyticAt.fun_comp (g := l) (f := fun z => s * k z) (by rw [m2]; exact l1) m1
  refine ⟨fun z => l (s * k z), Real.sqrt c, Real.sqrt_pos.2 hc, hj, (congrArg l m2).trans l0, ?_, ?_⟩
  · have e1 : HasDerivAt (fun z => l (s * k z)) (deriv l 0 * (s * deriv k 0)) 0 := HasDerivAt.comp (h₂ := l) (h := fun z => s * k z) 0 (by rw [m2]; exact l1.differentiableAt.hasDerivAt) (k1.differentiableAt.hasDerivAt.const_mul s)
    rw [e1.deriv, l4, k3, one_mul, mul_one]
  · have t1 : Tendsto (fun z => s * k z) (𝓝 0) (𝓝 0) := by have := m1.continuousAt.tendsto; rwa [m2] at this
    have t2 : Tendsto h (𝓝 0) (𝓝 0) := by have := hh.continuousAt.tendsto; rwa [h0] at this
    filter_upwards [k4, t1.eventually l3, t2.eventually l2] with z a1 a2 a3
    rw [a2, ← mul_assoc, hs, ← a1, a3]

/-! ## 2. The markers -/

variable {X : NodedSurface} {x : X.S} {φ φ' ψ : OpenPartialHomeomorph X.S ℂ}

/-- The derivatives of the two changes of coordinates are inverse to each other. -/
theorem deriv_change_mul (hφ : X.IsHolChart φ x) (hφ' : X.IsHolChart φ' x) : deriv (fun w => φ (φ'.symm w)) 0 * deriv (fun w => φ' (φ.symm w)) 0 = 1 := by
  obtain ⟨a1, a2, -⟩ := hφ.analytic_change hφ'
  obtain ⟨b1, b2, -⟩ := hφ'.analytic_change hφ
  have e1 : HasDerivAt (fun w => φ (φ'.symm (φ' (φ.symm w)))) (deriv (fun w => φ (φ'.symm w)) 0 * deriv (fun w => φ' (φ.symm w)) 0) 0 :=
    HasDerivAt.comp (h₂ := fun w => φ (φ'.symm w)) (h := fun w => φ' (φ.symm w)) 0 (by rw [b2]; exact a1.differentiableAt.hasDerivAt) b1.differentiableAt.hasDerivAt
  refine (e1.congr_of_eventuallyEq ?_).unique (hasDerivAt_id (0 : ℂ))
  have h0 : (0 : ℂ) ∈ φ.target := by rw [← hφ.2.1]; exact φ.map_source hφ.1
  filter_upwards [φ.open_target.mem_nhds h0, (Perturbation.tendsto_chart_symm hφ).eventually (Perturbation.eventually_left_inv hφ')] with w h1 h2
  exact (congrArg φ h2 |>.trans (φ.right_inv h1)).symm

theorem Angle.of_deriv (hφ : X.IsHolChart φ x) (hφ' : X.IsHolChart φ' x) {r : ℝ} (hr : 0 < r) (h : deriv (fun w => φ' (φ.symm w)) 0 = r) : Angle φ φ' 0 := by
  refine ⟨r⁻¹, inv_pos.2 hr, ?_⟩
  have h1 := deriv_change_mul hφ hφ'
  rw [h] at h1
  rw [Complex.ofReal_zero, zero_mul, mul_zero, Complex.exp_zero, mul_one, Complex.ofReal_inv]
  exact eq_inv_of_mul_eq_one_left h1

theorem Angle.deriv_symm (h : Angle φ φ' 0) (hφ : X.IsHolChart φ x) (hφ' : X.IsHolChart φ' x) : ∃ r : ℝ, 0 < r ∧ deriv (fun w => φ' (φ.symm w)) 0 = r := by
  obtain ⟨r, hr, e⟩ := h
  refine ⟨r⁻¹, inv_pos.2 hr, ?_⟩
  have h1 := deriv_change_mul hφ hφ'
  rw [Complex.ofReal_zero, zero_mul, mul_zero, Complex.exp_zero, mul_one] at e
  rw [e] at h1
  rw [Complex.ofReal_inv]
  exact eq_inv_of_mul_eq_one_right h1

/-! ## 3. The coordinate in the middle -/

/-- **If `φ' = h ∘ φ` with `0 < h'(0) < 1`, then there are a coordinate `ψ` and a local map `τ` with `ψ = φ ∘ τ` and `φ' = ψ ∘ τ`.** The source and the target of `τ` can be chosen in any neighbourhoods `N'`, `N` of `x`. -/
theorem exists_root_chart (hφ : X.IsHolChart φ x) (hφ' : X.IsHolChart φ' x) {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (h : deriv (fun w => φ' (φ.symm w)) 0 = c) :
    ∃ ψ : OpenPartialHomeomorph X.S ℂ, X.IsHolChart ψ x ∧ Angle φ ψ 0 ∧ ∀ N ∈ 𝓝 x, ∃ τ : OpenPartialHomeomorph X.S X.S, x ∈ τ.source ∧ τ x = x ∧ τ.source ⊆ N ∧ τ.target ⊆ N ∧ ContMDiffOn 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ τ τ.source ∧
      ∀ y ∈ τ.source, ψ y = φ (τ y) ∧ φ' y = ψ (τ y) := by
  obtain ⟨b1, b2, -⟩ := hφ'.analytic_change hφ
  obtain ⟨j, r, hr, j1, j2, j3, j4⟩ := exists_sqrt b1 b2 hc hc1 h
  obtain ⟨ψ, hψ, e⟩ := Perturbation.exists_isHolChart_isCoord hφ (k := j) ⟨j1, j2, by rw [j3]; exact Complex.ofReal_ne_zero.2 hr.ne'⟩
  have h0 : (0 : ℂ) ∈ φ.target := by rw [← hφ.2.1]; exact φ.map_source hφ.1
  have hs0 : φ.symm 0 = x := by rw [← hφ.2.1]; exact φ.left_inv hφ.1
  refine ⟨ψ, hψ, Angle.of_deriv hφ hψ hr ?_, fun N hN => ?_⟩
  · rw [← j3]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [φ.open_target.mem_nhds h0] with w hw
    rw [e, φ.right_inv hw]
  · have t1 : Tendsto (fun y => φ.symm (ψ y)) (𝓝 x) (𝓝 x) := (Perturbation.tendsto_chart_symm hφ).comp (Perturbation.tendsto_chart hψ)
    have ev : ∀ᶠ y in 𝓝 x, y ∈ N ∧ φ.symm (ψ y) ∈ N ∧ y ∈ φ.source ∧ y ∈ ψ.source ∧ ψ y ∈ φ.target ∧ j (j (φ y)) = φ' (φ.symm (φ y)) := by
      filter_upwards [hN, t1.eventually hN, φ.open_source.mem_nhds hφ.1, ψ.open_source.mem_nhds hψ.1, (Perturbation.tendsto_chart hψ).eventually (φ.open_target.mem_nhds h0), (Perturbation.tendsto_chart hφ).eventually j4] with y a1 a2 a3 a4 a5 a6
      exact ⟨a1, a2, a3, a4, a5, a6⟩
    obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 ev
    have hτ : ∀ y, ((ψ.trans φ.symm).restrOpen O hOo) y = φ.symm (ψ y) := fun _ => rfl
    have hsrc : ((ψ.trans φ.symm).restrOpen O hOo).source ⊆ O := by rw [OpenPartialHomeomorph.restrOpen_source]; exact inter_subset_right
    refine ⟨(ψ.trans φ.symm).restrOpen O hOo, ?_, ?_, fun y hy => (hO y (hsrc hy)).1, ?_, fun y hy => ?_, fun y hy => ?_⟩
    · obtain ⟨-, -, -, a4, a5, -⟩ := hO x hxO
      rw [OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.trans_source]
      exact ⟨⟨a4, a5⟩, hxO⟩
    · rw [hτ, hψ.2.1, hs0]
    · intro z hz
      have h1 := ((ψ.trans φ.symm).restrOpen O hOo).map_target hz
      have h2 := (hO _ (hsrc h1)).2.1
      rwa [← hτ, ((ψ.trans φ.symm).restrOpen O hOo).right_inv hz] at h2
    · obtain ⟨-, -, -, a4, a5, -⟩ := hO y (hsrc hy)
      exact ((hφ.smooth_symm _ a5).comp y (hψ.smooth y a4)).contMDiffWithinAt
    · obtain ⟨-, -, a3, a4, a5, a6⟩ := hO y (hsrc hy)
      rw [hτ, φ.right_inv a5]
      refine ⟨rfl, ?_⟩
      rw [e (φ.symm (ψ y)), φ.right_inv a5, e y, a6, φ.left_inv a3]

end SFT.Orientation
