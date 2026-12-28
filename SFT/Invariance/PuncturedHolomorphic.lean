import SFT.Invariance.ConstSphereKernel

/-!
# Holomorphic functions with limits at the punctures

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

* **`NodedSurface.eq_const_of_holo_off`**: a holomorphic function on a connected closed Riemann surface without finitely many points, which has limits at these points, is constant: the singularities are removable, and the maximum principle applies.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface

/-- `h` is differentiable near `w₀`, off `w₀`, and continuous at `w₀`: then it is differentiable at `w₀`. -/
theorem differentiableAt_of_punctured {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {h : ℂ → F} {w₀ : ℂ} (h1 : ∀ᶠ w in 𝓝[≠] w₀, DifferentiableAt ℂ h w) (h2 : ContinuousAt h w₀) : DifferentiableAt ℂ h w₀ :=
  (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt h1 h2).differentiableAt

variable (Y : NodedSurface) {k : ℕ}

/-- In a holomorphic coordinate, a map with `df(j v) = i df(v)` is complex differentiable. -/
theorem NodedSurface.differentiableAt_chart {f : Y.S → CxE k} {φ : OpenPartialHomeomorph Y.S ℂ} {x : Y.S} (hφ : Y.IsHolChart φ x) {z : ℂ} (hz : z ∈ φ.target) (hf : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, CxE k) f (φ.symm z))
    (hJ : ∀ v, Y.d f (φ.symm z) (Y.j.J (φ.symm z) v) = Complex.I • Y.d f (φ.symm z) v) : DifferentiableAt ℂ (fun z => f (φ.symm z)) z := by
  have hy : φ.symm z ∈ φ.source := φ.map_target hz
  have hr : φ (φ.symm z) = z := φ.right_inv hz
  have h1 : HasFDerivAt (fun z => f (φ.symm z)) _ (φ (φ.symm z)) := hφ.d_vec hy hf
  rw [hr] at h1
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨h1.differentiableAt, ?_⟩
  have h2 : ∀ c : ℂ, fderiv ℝ (fun z => f (φ.symm z)) z (Complex.I * c) = Complex.I • fderiv ℝ (fun z => f (φ.symm z)) z c := fun c => by
    obtain ⟨v, rfl⟩ : ∃ v, Y.dφ φ (φ.symm z) v = c := ⟨Y.vec φ (φ.symm z) c, hφ.dφ_vec hy c⟩
    have h3 : Y.dφ φ (φ.symm z) (Y.j.J (φ.symm z) v) = Complex.I * Y.dφ φ (φ.symm z) v := (hφ.2.2 _ hy).2 v
    have h4 := d_cylChart hφ hy hf (Y.j.J (φ.symm z) v)
    have h5 := d_cylChart hφ hy hf v
    rw [hr] at h4 h5
    rw [← h3]
    exact h4.symm.trans ((hJ v).trans (congrArg (Complex.I • ·) h5))
  simpa using h2 1

/-- **A holomorphic map off finitely many points, with limits there, is constant.** -/
theorem NodedSurface.eq_const_of_holo_off [ConnectedSpace Y.S] {P : Set Y.S} (hP : P.Finite) {f : Y.S → CxE k} (hf : ∀ y ∉ P, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, CxE k) f y)
    (hJ : ∀ y ∉ P, ∀ v, Y.d f y (Y.j.J y v) = Complex.I • Y.d f y v) (hl : ∀ p ∈ P, ∃ l, Tendsto f (𝓝[≠] p) (𝓝 l)) : ∃ c, ∀ y ∉ P, f y = c := by
  classical
  choose! l hl using hl
  let g : Y.S → CxE k := fun y => if y ∈ P then l y else f y
  have hg : ∀ y ∉ P, g y = f y := fun y hy => if_neg hy
  have hne : ∀ y, ∀ᶠ z in 𝓝[≠] y, z ∉ P := fun y => by
    have h1 : (P \ {y})ᶜ ∈ 𝓝 y := (hP.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with z hz hz' h
    exact hz ⟨h, hz'⟩
  have hgn : ∀ y ∉ P, g =ᶠ[𝓝 y] f := fun y hy => by
    filter_upwards [hP.isClosed.isOpen_compl.mem_nhds hy] with z hz using hg z hz
  have hgd : ∀ y ∉ P, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, CxE k) g y := fun y hy => (hf y hy).congr_of_eventuallyEq (hgn y hy)
  have hgJ : ∀ y ∉ P, ∀ v, Y.d g y (Y.j.J y v) = Complex.I • Y.d g y v := fun y hy v => by
    have h1 : Y.d g y = Y.d f y := (hgn y hy).mfderiv_eq
    rw [h1]; exact hJ y hy v
  -- the points of `P`
  have hp : ∀ p, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, CxE k) g p ∧ ∀ v, Y.d g p (Y.j.J p v) = Complex.I • Y.d g p v := fun p => by
    by_cases hpP : p ∈ P
    swap
    · exact ⟨hgd p hpP, hgJ p hpP⟩
    obtain ⟨φ, hφ⟩ := Y.exists_isHolChart p
    have hs : φ.symm (φ p) = p := φ.left_inv hφ.1
    have ht := φ.map_source hφ.1
    have hc : ContinuousAt g p := by
      refine continuousAt_iff_punctured_nhds.2 ?_
      have h1 : g p = l p := if_pos hpP
      rw [h1]
      refine (hl p hpP).congr' ?_
      filter_upwards [hne p] with z hz using (hg z hz).symm
    have hsy : ContinuousAt φ.symm (φ p) := φ.continuousAt_symm ht
    have hcg : ContinuousAt (fun z => g (φ.symm z)) (φ p) := ContinuousAt.comp (g := g) (by rwa [hs]) hsy
    have h2 : Tendsto φ.symm (𝓝[≠] (φ p)) (𝓝[≠] p) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := hsy.tendsto.mono_left (nhdsWithin_le_nhds (s := {φ p}ᶜ)); rwa [hs] at this
      · filter_upwards [nhdsWithin_le_nhds (φ.open_target.mem_nhds ht), self_mem_nhdsWithin] with z hz hz' h
        exact hz' (by rw [← φ.right_inv hz, show φ.symm z = p from h]; rfl)
    have h3 : DifferentiableAt ℂ (fun z => g (φ.symm z)) (φ p) := differentiableAt_of_punctured (by
      filter_upwards [h2.eventually (hne p), nhdsWithin_le_nhds (φ.open_target.mem_nhds ht)] with z hz hz'
      exact Y.differentiableAt_chart hφ hz' (hgd _ hz) (hgJ _ hz)) hcg
    have h4 := (hφ.2.2 p hφ.1)
    have h5 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, CxE k) ((fun z => g (φ.symm z)) ∘ φ) p ((fderiv ℝ (fun z => g (φ.symm z)) (φ p)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ p : E2 →L[ℝ] ℂ)) :=
      HasMFDerivAt.comp (I' := 𝓘(ℝ, ℂ)) p (h3.restrictScalars ℝ).hasFDerivAt.hasMFDerivAt h4.1.hasMFDerivAt
    have h6 : g =ᶠ[𝓝 p] (fun z => g (φ.symm z)) ∘ φ := by
      filter_upwards [φ.open_source.mem_nhds hφ.1] with z hz
      simp only [comp_apply, φ.left_inv hz]
    have h7 := h5.congr_of_eventuallyEq h6
    refine ⟨h7.mdifferentiableAt, fun v => ?_⟩
    have h8 : Y.d g p = (fderiv ℝ (fun z => g (φ.symm z)) (φ p)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ p : E2 →L[ℝ] ℂ) := h7.mfderiv
    rw [h8, h3.fderiv_restrictScalars ℝ]
    change (fderiv ℂ (fun z => g (φ.symm z)) (φ p)) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ p : E2 →L[ℝ] ℂ) (Y.j.J p v)) = Complex.I • (fderiv ℂ (fun z => g (φ.symm z)) (φ p)) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ p : E2 →L[ℝ] ℂ) v)
    have h9 : ∀ (T : ℂ →L[ℂ] CxE k) (c c' : ℂ), c' = Complex.I * c → T c' = Complex.I • T c := fun T c c' h => by rw [h, ← smul_eq_mul, map_smul]
    exact h9 _ _ _ (h4.2 v)
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Y.S)
  exact ⟨g y₀, fun y hy => (hg y hy).symm.trans (Y.eq_const_of_holo (fun y => (hp y).1) (fun y => (hp y).2) y y₀)⟩

end SFT
