import SFT.Building.FilledFredholmCentre

/-!
# The derivative of the Cauchy–Riemann expression along a family of maps and reparametrizations

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.4 and 9.3, §18.3.

Let `W_t` be a family of maps, `G_t(z) = D W_t(z) + K(W_t(z)) D W_t(z) i` and `G_0 = 0` near `z₀`. For a family of points `ψ_t`, `ψ_0 = z₀`, and of vectors `b_t` the derivative of `G_t(ψ_t) b_t` at `t = 0` is the linearization
of `G` at `W_0` in the direction `ξ = ∂_t W_t`: it depends neither on the derivative of `ψ_t` nor on the one of `b_t`.

* **`hasDerivAt_cr_move`**: this statement, for maps between normed spaces.
* **`hasDerivAt_cr_surface`**: for maps on a surface, and holomorphic reparametrizations `ψ_t` from a family `j_t` of complex structures.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open NodedSurface

/-! ## 1. Normed spaces -/

section Normed

variable {A V : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivative in the second variable, of a function of two variables. -/
theorem fderiv_snd {W : ℝ × A → V} {t : ℝ} {a : A} (h : DifferentiableAt ℝ W (t, a)) : fderiv ℝ (fun a => W (t, a)) a = (fderiv ℝ W (t, a)).comp (ContinuousLinearMap.inr ℝ ℝ A) :=
  (HasFDerivAt.comp (g := W) a h.hasFDerivAt (hasFDerivAt_prodMk_right t a)).fderiv

theorem deriv_fst {W : ℝ × A → V} {t : ℝ} {a : A} (h : DifferentiableAt ℝ W (t, a)) : HasDerivAt (fun t => W (t, a)) (fderiv ℝ W (t, a) (1, 0)) t := by
  have h1 : HasDerivAt (fun t : ℝ => (t, a)) ((1 : ℝ), (0 : A)) t := (hasDerivAt_id t).prodMk (hasDerivAt_const t a)
  exact HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, a)) t h.hasFDerivAt h1

/-- **The derivative of `G_t(ψ_t) b_t`**, `G_t = D W_t + K(W_t) D W_t i`, if `G_0 = 0` near `a₀ = ψ_0`: the linearization at `W_0` in the direction of `ξ = ∂_t W_t`. -/
theorem hasDerivAt_cr_move {W : ℝ × A → V} {a₀ : A} (hW : ContDiffAt ℝ 2 W (0, a₀)) {K : V → V →L[ℝ] V} (hK : ContDiff ℝ ∞ K) (i : A →L[ℝ] A) {ξ : A → V}
    (hξ : ∀ᶠ a in 𝓝 a₀, HasDerivAt (fun t => W (t, a)) (ξ a) 0) (h0 : ∀ᶠ a in 𝓝 a₀, fderiv ℝ (fun a => W (0, a)) a + (K (W (0, a))).comp ((fderiv ℝ (fun a => W (0, a)) a).comp i) = 0)
    {ψ : ℝ → A} (hψ : DifferentiableAt ℝ ψ 0) (hψ0 : ψ 0 = a₀) {b : ℝ → A} (hb : DifferentiableAt ℝ b 0) :
    HasDerivAt (fun t => fderiv ℝ (fun a => W (t, a)) (ψ t) (b t) + K (W (t, ψ t)) (fderiv ℝ (fun a => W (t, a)) (ψ t) (i (b t))))
      (fderiv ℝ ξ a₀ (b 0) + (fderiv ℝ K (W (0, a₀)) (ξ a₀) (fderiv ℝ (fun a => W (0, a)) a₀ (i (b 0))) + K (W (0, a₀)) (fderiv ℝ ξ a₀ (i (b 0))))) 0 := by
  subst hψ0
  set a₀ := ψ 0
  -- the function `G` of `(t, a)`
  let D : ℝ × A → A →L[ℝ] V := fun p => (fderiv ℝ W p).comp (ContinuousLinearMap.inr ℝ ℝ A)
  let G : ℝ × A → A →L[ℝ] V := fun p => D p + (K (W p)).comp ((D p).comp i)
  have hWd : ∀ᶠ p in 𝓝 ((0 : ℝ), a₀), DifferentiableAt ℝ W p := (hW.eventually (by simp)).mono fun p hp => hp.differentiableAt two_ne_zero
  have hD1 : ContDiffAt ℝ 1 (fderiv ℝ W) (0, a₀) := hW.fderiv_right (m := 1) (by norm_num [one_add_one_eq_two])
  have hD : DifferentiableAt ℝ D (0, a₀) := (hD1.differentiableAt one_ne_zero).clm_comp (differentiableAt_const _)
  have hKW : DifferentiableAt ℝ (fun p => K (W p)) (0, a₀) := ((hK.differentiable (by simp)) _).comp (0, a₀) hWd.self_of_nhds
  have hG : DifferentiableAt ℝ G (0, a₀) := hD.add (hKW.clm_comp (hD.clm_comp (differentiableAt_const _)))
  have tA : Tendsto (fun a : A => ((0 : ℝ), a)) (𝓝 a₀) (𝓝 (0, a₀)) := (Continuous.prodMk_right (0 : ℝ)).tendsto a₀
  have tψ : Tendsto (fun t : ℝ => (t, ψ t)) (𝓝 0) (𝓝 (0, a₀)) := continuousAt_id.prodMk hψ.continuousAt
  have hG0 : ∀ᶠ a in 𝓝 a₀, G (0, a) = 0 := by
    filter_upwards [h0, tA.eventually hWd] with a h1 h2
    rw [fderiv_snd h2] at h1; exact h1
  have e0 : G (0, a₀) = 0 := hG0.self_of_nhds
  -- the derivative of `G` in the direction of `A` vanishes
  have hGA : ∀ v, fderiv ℝ G (0, a₀) (0, v) = 0 := fun v => by
    have h1 := (HasFDerivAt.comp (g := G) a₀ hG.hasFDerivAt (hasFDerivAt_prodMk_right (0 : ℝ) a₀)).unique ((hasFDerivAt_const (0 : A →L[ℝ] V) a₀).congr_of_eventuallyEq hG0)
    exact congrArg (fun T : A →L[ℝ] A →L[ℝ] V => T v) h1
  have hGt : HasDerivAt (fun t => G (t, a₀)) (fderiv ℝ G (0, a₀) (1, 0)) 0 := deriv_fst hG
  -- the derivative in the direction of `t`
  have hS := (hW.isSymmSndFDerivAt (by simp)).eq
  have hξ' : ∀ᶠ a in 𝓝 a₀, ξ a = fderiv ℝ W (0, a) (1, 0) := by
    filter_upwards [hξ, tA.eventually hWd] with a h1 h2 using h1.unique (deriv_fst h2)
  have hdξ : ∀ v, fderiv ℝ ξ a₀ v = fderiv ℝ (fderiv ℝ W) (0, a₀) (0, v) (1, 0) := fun v => by
    have h1 : HasFDerivAt (fun a : A => fderiv ℝ W (0, a)) ((fderiv ℝ (fderiv ℝ W) (0, a₀)).comp (ContinuousLinearMap.inr ℝ ℝ A)) a₀ :=
      HasFDerivAt.comp (g := fderiv ℝ W) a₀ (hD1.differentiableAt one_ne_zero).hasFDerivAt (hasFDerivAt_prodMk_right (0 : ℝ) a₀)
    have h2 := (h1.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : A)) a₀)).congr_of_eventuallyEq hξ'
    rw [h2.fderiv]; simp
  have hDt : ∀ v, HasDerivAt (fun t => D (t, a₀) v) (fderiv ℝ ξ a₀ v) 0 := fun v => by
    have h1 := (deriv_fst (hD1.differentiableAt one_ne_zero)).clm_apply (hasDerivAt_const (0 : ℝ) ((0 : ℝ), v))
    rw [map_zero, add_zero, hS, ← hdξ] at h1
    exact h1
  have hWt : HasDerivAt (fun t => W (t, a₀)) (ξ a₀) 0 := hξ.self_of_nhds
  have hGv : ∀ v, fderiv ℝ G (0, a₀) (1, 0) v = fderiv ℝ ξ a₀ v + (fderiv ℝ K (W (0, a₀)) (ξ a₀) (D (0, a₀) (i v)) + K (W (0, a₀)) (fderiv ℝ ξ a₀ (i v))) := fun v => by
    have h1 : HasDerivAt (fun t => G (t, a₀) v) (fderiv ℝ G (0, a₀) (1, 0) v) 0 := by
      have := hGt.clm_apply (hasDerivAt_const (0 : ℝ) v); rwa [map_zero, add_zero] at this
    have h2 : HasDerivAt (fun t => K (W (t, a₀))) (fderiv ℝ K (W (0, a₀)) (ξ a₀)) 0 := ((hK.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hWt
    exact h1.unique ((hDt v).add (h2.clm_apply (hDt (i v))))
  -- the family
  have hψG : HasDerivAt (fun t => G (t, ψ t)) (fderiv ℝ G (0, a₀) (1, 0)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (t, ψ t)) ((1 : ℝ), deriv ψ 0) 0 := (hasDerivAt_id (0 : ℝ)).prodMk hψ.hasDerivAt
    have h2 := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, ψ t)) (0 : ℝ) hG.hasFDerivAt h1
    have h3 : ((1 : ℝ), deriv ψ 0) = (1, 0) + (0, deriv ψ 0) := by simp
    rw [h3, map_add, hGA, add_zero] at h2
    exact h2
  have h4 := hψG.clm_apply hb.hasDerivAt
  rw [show G (0, ψ 0) = 0 from e0, _root_.zero_apply, add_zero, hGv] at h4
  rw [fderiv_snd hWd.self_of_nhds]
  refine h4.congr_of_eventuallyEq ?_
  filter_upwards [tψ.eventually hWd] with t ht
  rw [fderiv_snd ht]; rfl

end Normed

/-! ## 2. Surfaces -/

section Surface

variable {Y : NodedSurface} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem d_cylChart {φ : OpenPartialHomeomorph Y.S ℂ} {c y : Y.S} (hφ : Y.IsHolChart φ c) (hy : y ∈ φ.source) {h : Y.S → V} (hh : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, V) h y) (v : E2) :
    Y.d h y v = fderiv ℝ (fun z => h (φ.symm z)) (φ y) (Y.dφ φ y v) := by
  rw [(hφ.d_vec hy hh).fderiv, ContinuousLinearMap.comp_apply, hφ.vec_dφ hy]

/-- The chain rule for a reparametrization of the surface. -/
theorem d_comp_map {g : Y.S → Y.S} {y : Y.S} {h : Y.S → V} (hh : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, V) h (g y)) (hg : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g y) (v : E2) :
    Y.d (fun z => h (g z)) y v = Y.d h (g y) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g y : E2 →L[ℝ] E2) v) :=
  congrArg (fun T : E2 →L[ℝ] V => T v) (hh.hasMFDerivAt.comp y hg.hasMFDerivAt).mfderiv

/-- **The derivative of the Cauchy–Riemann expression along a family of maps and reparametrizations.** Let `W_t` be maps on a surface with `d W_0 + K(W_0) d W_0 j = 0` near `y₀`, and `ψ_t` a smooth family of maps of the surface with `ψ_0 = id` near `y₀`, holomorphic at `y₀` for the
structures `j_t` in the source. Then the expression for `W_t ∘ ψ_t` and `j_t` at `y₀` has the derivative which one gets from `ξ = ∂_t W_t` without the reparametrizations. -/
theorem hasDerivAt_cr_surface {W : ℝ × Y.S → V} {y₀ : Y.S} (hW : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, V) ∞ W (0, y₀)) {K : V → V →L[ℝ] V} (hK : ContDiff ℝ ∞ K) {ξ : Y.S → V}
    (hξ : ∀ᶠ y in 𝓝 y₀, HasDerivAt (fun t => W (t, y)) (ξ y) 0) (hξd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, V) ξ y₀)
    (h0 : ∀ᶠ y in 𝓝 y₀, ∀ v, Y.d (fun y => W (0, y)) y v + K (W (0, y)) (Y.d (fun y => W (0, y)) y (Y.j.J y v)) = 0)
    {ψ : ℝ × Y.S → Y.S} (hψ : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ ψ (0, y₀)) (hψ0 : ∀ᶠ y in 𝓝 y₀, ψ (0, y) = y) {jt : ℝ → E2 →L[ℝ] E2}
    (hj : ∀ᶠ t in 𝓝 0, ∀ v, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => ψ (t, y)) y₀ : E2 →L[ℝ] E2) (jt t v) = Y.j.J (ψ (t, y₀)) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => ψ (t, y)) y₀ : E2 →L[ℝ] E2) v)) (v : E2) :
    HasDerivAt (fun t => Y.d (fun y => W (t, ψ (t, y))) y₀ v + K (W (t, ψ (t, y₀))) (Y.d (fun y => W (t, ψ (t, y))) y₀ (jt t v)))
      (Y.d ξ y₀ v + (fderiv ℝ K (W (0, y₀)) (ξ y₀) (Y.d (fun y => W (0, y)) y₀ (Y.j.J y₀ v)) + K (W (0, y₀)) (Y.d ξ y₀ (Y.j.J y₀ v)))) 0 := by
  obtain ⟨φ, hφ⟩ := Y.exists_isHolChart y₀
  have hs : ∀ᶠ y in 𝓝 y₀, y ∈ φ.source := φ.open_source.mem_nhds hφ.1
  have hl : φ.symm (φ y₀) = y₀ := φ.left_inv hφ.1
  have hsym : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ φ.symm (φ y₀) := hφ.smooth_symm _ (φ.map_source hφ.1)
  have tz : Tendsto φ.symm (𝓝 (φ y₀)) (𝓝 y₀) := by have := hsym.continuousAt.tendsto; rwa [hl] at this
  have ht : ∀ᶠ z in 𝓝 (φ y₀), z ∈ φ.target := φ.open_target.mem_nhds (φ.map_source hφ.1)
  have hψ00 : ψ (0, y₀) = y₀ := hψ0.self_of_nhds
  -- the maps in the chart
  have rd : ∀ {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {f : ℝ × Y.S → V'}, ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, V') ∞ f (0, y₀) → ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => f (p.1, φ.symm p.2)) (0, φ y₀) :=
    fun {V'} _ _ {f} hf => by
      refine contMDiffAt_iff_contDiffAt.1 ?_
      have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) ∞ (fun p : ℝ × ℂ => (p.1, φ.symm p.2)) (0, φ y₀) :=
        (contDiff_fst.contMDiff.contMDiffAt).prodMk (ContMDiffAt.comp (g := φ.symm) ((0 : ℝ), φ y₀) hsym contDiff_snd.contMDiff.contMDiffAt)
      refine ContMDiffAt.comp (g := f) (f := fun p : ℝ × ℂ => (p.1, φ.symm p.2)) ((0 : ℝ), φ y₀) ?_ h1
      change ContMDiffAt _ _ _ f (0, φ.symm (φ y₀)); rwa [hl]
  have hWc := rd hW
  have hψφ : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞ (fun p => φ (ψ p)) (0, y₀) :=
    ContMDiffAt.comp (g := φ) (f := ψ) (0, y₀) (hφ.smooth _ (by rw [hψ00]; exact hφ.1)) hψ
  have hΨ := rd hψφ
  -- differentiability near the point
  have tt : Tendsto (fun t : ℝ => (t, y₀)) (𝓝 0) (𝓝 (0, y₀)) := (Continuous.prodMk_left y₀).tendsto 0
  have tψ : Tendsto (fun t : ℝ => (t, ψ (t, y₀))) (𝓝 0) (𝓝 (0, y₀)) := by
    have h1 := (continuousAt_id (x := (0 : ℝ))).tendsto.prodMk_nhds (hψ.continuousAt.tendsto.comp tt)
    rwa [hψ00] at h1
  have slice : ∀ {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] {V' M' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [TopologicalSpace M'] [ChartedSpace V' M'] {f : ℝ × M → M'} {t : ℝ} {y : M}, ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, V') 1 f (t, y) →
      MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, V') (fun y => f (t, y)) y := fun {M} _ _ {V' M'} _ _ _ _ {f t y} h =>
    (ContMDiffAt.comp (g := f) (f := fun y : M => (t, y)) y h (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt one_ne_zero
  have hI : IsManifold 𝓘(ℝ, E2) 1 Y.S := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hW1 : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, V) 1 W p := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hW.of_le (by exact_mod_cast le_top))
  have hψ1 : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) 1 ψ p := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hψ.of_le (by exact_mod_cast le_top))
  have hsψ : ∀ᶠ t : ℝ in 𝓝 0, ψ (t, y₀) ∈ φ.source := (tψ.eventually (continuousAt_snd.eventually hs))
  have e0 : ∀ᶠ y in 𝓝 y₀, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, V) (fun y => W (0, y)) y := ((Continuous.prodMk_right (0 : ℝ)).tendsto y₀ |>.eventually hW1).mono fun y hy => slice hy
  let b : ℝ → ℂ := fun t => fderiv ℝ (fun z => φ (ψ (t, φ.symm z))) (φ y₀) (Y.dφ φ y₀ v)
  have hb : DifferentiableAt ℝ b 0 := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ fun p : ℝ × ℂ => φ (ψ (p.1, φ.symm p.2))) (0, φ y₀) := (contDiffAt_infty.1 hΨ 2).fderiv_right (m := 1) (by norm_num [one_add_one_eq_two])
    have h2 : DifferentiableAt ℝ (fun t : ℝ => fderiv ℝ (fun p : ℝ × ℂ => φ (ψ (p.1, φ.symm p.2))) (t, φ y₀) (0, Y.dφ φ y₀ v)) 0 :=
      (DifferentiableAt.comp (g := fderiv ℝ fun p : ℝ × ℂ => φ (ψ (p.1, φ.symm p.2))) (f := fun t : ℝ => (t, φ y₀)) (0 : ℝ) (h1.differentiableAt one_ne_zero) (differentiableAt_id.prodMk (differentiableAt_const _))).clm_apply (differentiableAt_const _)
    refine h2.congr_of_eventuallyEq ?_
    have h3 : ∀ᶠ p in 𝓝 ((0 : ℝ), φ y₀), DifferentiableAt ℝ (fun p : ℝ × ℂ => φ (ψ (p.1, φ.symm p.2))) p := ((contDiffAt_infty.1 hΨ 1).eventually (by simp)).mono fun p hp => hp.differentiableAt (by simp)
    filter_upwards [((Continuous.prodMk_left (φ y₀)).tendsto (0 : ℝ)).eventually h3] with t ht
    exact congrArg (fun T : ℂ →L[ℝ] ℂ => T (Y.dφ φ y₀ v)) (fderiv_snd (W := fun p : ℝ × ℂ => φ (ψ (p.1, φ.symm p.2))) ht)
  have hb' : ∀ᶠ t in 𝓝 0, b t = Y.dφ φ (ψ (t, y₀)) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => ψ (t, y)) y₀ : E2 →L[ℝ] E2) v) := by
    filter_upwards [tt.eventually hψ1, hsψ] with t a1 a2
    have a3 := (hφ.hasMFDerivAt a2).comp y₀ (slice a1).hasMFDerivAt
    exact (d_cylChart (h := fun y => φ (ψ (t, y))) hφ hφ.1 a3.mdifferentiableAt v).symm.trans (congrArg (fun T : E2 →L[ℝ] ℂ => T v) a3.mfderiv)
  have b0 : b 0 = Y.dφ φ y₀ v := by
    have h1 : (fun z => φ (ψ (0, φ.symm z))) =ᶠ[𝓝 (φ y₀)] id := by
      filter_upwards [tz.eventually hψ0, ht] with z a1 a2
      rw [a1, φ.right_inv a2]; rfl
    change fderiv ℝ (fun z => φ (ψ (0, φ.symm z))) (φ y₀) (Y.dφ φ y₀ v) = _
    rw [h1.fderiv_eq, fderiv_id]; rfl
  have hc := hasDerivAt_cr_move (W := fun p : ℝ × ℂ => W (p.1, φ.symm p.2)) (a₀ := φ y₀) (contDiffAt_infty.1 hWc 2) hK (Complex.I • ContinuousLinearMap.id ℝ ℂ) (ξ := fun z => ξ (φ.symm z)) (tz.eventually hξ) (by
      filter_upwards [tz.eventually h0, tz.eventually e0, ht] with z a1 a2 a3
      refine ContinuousLinearMap.ext fun w => ?_
      have hz := φ.map_target a3
      have h1 := a1 (Y.vec φ (φ.symm z) w)
      rw [d_cylChart hφ hz a2, d_cylChart hφ hz a2, hφ.J_vec hz, hφ.dφ_vec hz, hφ.dφ_vec hz, φ.right_inv a3] at h1
      exact h1) (ψ := fun t => φ (ψ (t, y₀))) (by
      have h1 : ContDiffAt ℝ ∞ (fun t : ℝ => φ (ψ (t, y₀))) 0 := contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := fun p => φ (ψ p)) (f := fun t : ℝ => (t, y₀)) (0 : ℝ) hψφ (contMDiffAt_id.prodMk contMDiffAt_const))
      exact h1.differentiableAt (by simp)) (by simp only [hψ00]) hb
  simp only [hl] at hc
  rw [b0] at hc
  have hI' : ∀ w : ℂ, (Complex.I • ContinuousLinearMap.id ℝ ℂ) w = Complex.I * w := fun w => rfl
  simp only [hI'] at hc
  have k0 : Complex.I * Y.dφ φ y₀ v = Y.dφ φ y₀ (Y.j.J y₀ v) := ((hφ.2.2 y₀ hφ.1).2 v).symm
  rw [k0, ← d_cylChart hφ hφ.1 hξd, ← d_cylChart hφ hφ.1 hξd, ← d_cylChart hφ hφ.1 e0.self_of_nhds] at hc
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [tt.eventually hψ1, tψ.eventually hW1, hsψ, hj, hb'] with t a1 a2 a3 a4 a5
  have k1 : ∀ w, Y.d (fun y => W (t, ψ (t, y))) y₀ w = fderiv ℝ (fun z => W (t, φ.symm z)) (φ (ψ (t, y₀))) (Y.dφ φ (ψ (t, y₀)) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => ψ (t, y)) y₀ : E2 →L[ℝ] E2) w)) := fun w =>
    (d_comp_map (h := fun y => W (t, y)) (g := fun y => ψ (t, y)) (slice a2) (slice a1) w).trans (d_cylChart hφ a3 (slice a2) _)
  have k2 : ∀ w, Y.dφ φ (ψ (t, y₀)) (Y.j.J (ψ (t, y₀)) w) = Complex.I * Y.dφ φ (ψ (t, y₀)) w := (hφ.2.2 _ a3).2
  rw [k1, k1, a4, φ.left_inv a3, a5]
  exact congrArg (fun w : ℂ => _ + K (W (t, ψ (t, y₀))) (fderiv ℝ (fun z => W (t, φ.symm z)) (φ (ψ (t, y₀))) w)) (k2 _)

end Surface

end SFT
