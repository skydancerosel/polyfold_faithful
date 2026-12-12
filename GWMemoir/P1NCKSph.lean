import GWMemoir.P1NCKHol
import GWMemoir.P1NCRNeck
import GWMemoir.LinearCRNodes

/-!
# Holomorphy of functions and vector fields on `S²` in the charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9) for
genus `0`, three marked points, `Q = S²`, `J = jStd`.  Pointwise statements used for the kernel
of the Cauchy–Riemann operator along the centre of a ghost-bubble chart.

## Main results

* `p1nck_tw_iff`: for `R² = J₀² = -1`, `L + J₀ L R = 0` if and only if `L R = J₀ L`;
* **`p1nck_chart_iff`**: a function `f : S² → ℝ²` which reads `g` in the chart `ψ_z` near `y` is
  differentiable at `y` with `df ∘ j = J₀ ∘ df` if and only if `g` is differentiable at `ψ_z(y)`
  with `Dg J̃ = J₀ Dg`, `J̃ = s2J jStd z`;
* `p1nck_inl_iff`, `p1nck_inr_iff`: holomorphy at a point of `S² ⊔ S²` and on the component;
* `p1nck_projF_eq_zero`: `½ (dg + J₀ dg j) = 0` at a point where `dg ∘ j = J₀ ∘ dg`;
* **`p1nck_continuousAt_F`**: the reading `p1kF s ξ` of a vector field in the holomorphic chart
  `σ_s` is continuous at `w₀` if the field, read in the chart of `S²` at `σ_s⁻¹(w₀)`, is
  continuous there.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

/-- For `R² = J₀² = -1`: `L + J₀ L R = 0` if and only if `L R = J₀ L`. -/
lemma p1nck_tw_iff {L R J₀ : E2 →L[ℝ] E2} (hR : ∀ w, R (R w) = -w) (hJ : ∀ w, J₀ (J₀ w) = -w) :
    L + J₀ ∘L L ∘L R = 0 ↔ L ∘L R = J₀ ∘L L := by
  constructor
  · intro h
    ext1 u
    have h1 := congrArg (fun T : E2 →L[ℝ] E2 => T (R u)) h
    simp only [_root_.add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      _root_.zero_apply, hR, map_neg] at h1
    rw [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply]
    exact add_neg_eq_zero.1 h1
  · intro h
    ext1 u
    have h1 : L (R u) = J₀ (L u) := congrArg (fun T : E2 →L[ℝ] E2 => T u) h
    simp only [_root_.add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      _root_.zero_apply, h1, hJ]
    exact add_neg_cancel _

/-- **Holomorphy at a point, in a chart of `S²`**: if `f = g ∘ ψ_z` near `y`, then `f` is
differentiable at `y` with `df ∘ j = J₀ ∘ df` if and only if `g` is differentiable at `ψ_z(y)`
with `Dg J̃ = J₀ Dg`. -/
theorem p1nck_chart_iff {f : S2 → E2} {g : E2 → E2} {z y : S2}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E2) z).source)
    (hev : f =ᶠ[𝓝 y] g ∘ extChartAt 𝓘(ℝ, E2) z) (J₀ : E2 →L[ℝ] E2) :
    (MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y ∧ ∀ w,
        mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y (jStdMap y w) =
          J₀ (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y w)) ↔
      (DifferentiableAt ℝ g (extChartAt 𝓘(ℝ, E2) z y) ∧
        fderiv ℝ g (extChartAt 𝓘(ℝ, E2) z y) ∘L s2J jStd z (extChartAt 𝓘(ℝ, E2) z y) =
          J₀ ∘L fderiv ℝ g (extChartAt 𝓘(ℝ, E2) z y)) := by
  set ψ := extChartAt 𝓘(ℝ, E2) z
  have hψ := s2_mdifferentiableAt_chart z y hy
  have hsx : ψ.symm (ψ y) = y := ψ.left_inv hy
  have hsymm := s2_mdifferentiableAt_symm z (ψ y)
  constructor
  · rintro ⟨hf, hh⟩
    have hev' : g =ᶠ[𝓝 (ψ y)] f ∘ ψ.symm := by
      have h1 : ∀ᶠ x' in 𝓝 (ψ y), f (ψ.symm x') = (g ∘ ψ) (ψ.symm x') :=
        hsymm.continuousAt.tendsto.eventually (by rw [hsx]; exact hev)
      filter_upwards [h1] with x' hx'
      rw [Function.comp_apply, hx', Function.comp_apply, ψ.right_inv (s2_mem_target z x')]
    have hf' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) f (ψ.symm (ψ y)) := by rw [hsx]; exact hf
    have hgm : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (ψ y) :=
      (hf'.comp (ψ y) hsymm).congr_of_eventuallyEq hev'
    have hfd0 : fderiv ℝ g (ψ y) = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y).comp
        (tangentCoordChange 𝓘(ℝ, E2) z y y) := by
      rw [← mfderiv_eq_fderiv, hev'.mfderiv_eq, mfderiv_comp (ψ y) hf' hsymm,
        s2_mfderiv_symm z (ψ y), hsx]
      rfl
    have hfd : ∀ u, fderiv ℝ g (ψ y) u =
        mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y (tangentCoordChange 𝓘(ℝ, E2) z y y u) := fun u => by
      rw [hfd0]; rfl
    refine ⟨mdifferentiableAt_iff_differentiableAt.1 hgm, ?_⟩
    ext1 u
    have key : tangentCoordChange 𝓘(ℝ, E2) z y y (s2J jStd z (ψ y) u) =
        jStdMap y (tangentCoordChange 𝓘(ℝ, E2) z y y u) := by
      have h1 := p1k_tcc_j hy (tangentCoordChange 𝓘(ℝ, E2) z y y u)
      rw [s2_tcc_inv' z y hy] at h1
      have h2 := congrArg (tangentCoordChange 𝓘(ℝ, E2) z y y) h1
      rw [s2_tcc_inv z y hy] at h2
      exact h2.symm
    change fderiv ℝ g (ψ y) (s2J jStd z (ψ y) u) = J₀ (fderiv ℝ g (ψ y) u)
    rw [hfd, hfd, key]
    exact hh _
  · rintro ⟨hg, hcomm⟩
    have hg' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (ψ y) := hg.mdifferentiableAt
    have hf : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y :=
      (hg'.comp y hψ).congr_of_eventuallyEq hev
    have hmf0 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y = (fderiv ℝ g (ψ y)).comp
        (tangentCoordChange 𝓘(ℝ, E2) y z y) := by
      rw [hev.mfderiv_eq, mfderiv_comp y hg' hψ, mfderiv_eq_fderiv, s2_mfderiv_chart z y hy]
      rfl
    have hmf : ∀ w, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f y w =
        fderiv ℝ g (ψ y) (tangentCoordChange 𝓘(ℝ, E2) y z y w) := fun w => by
      rw [hmf0]; rfl
    refine ⟨hf, fun w => ?_⟩
    refine (hmf _).trans ?_
    rw [p1k_tcc_j hy]
    exact (congrArg (fun T : E2 →L[ℝ] E2 => T (tangentCoordChange 𝓘(ℝ, E2) y z y w))
      hcomm).trans (congrArg J₀ (hmf w).symm)

/-- Holomorphy at a point of the first sphere of `S² ⊔ S²` and on the component. -/
lemma p1nck_inl_iff (g : twoSpheres.S → E2) (J₀ : E2 →L[ℝ] E2) (y : S2) :
    (MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (Sum.inl y) ∧ ∀ w,
        mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (Sum.inl y) (twoSpheres.j.J (Sum.inl y) w) =
          J₀ (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (Sum.inl y) w)) ↔
      (MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (g ∘ Sum.inl) y ∧ ∀ w,
        mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (g ∘ Sum.inl) y (jStdMap y w) =
          J₀ (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (g ∘ Sum.inl) y w)) := by
  have e := mfderiv_inl (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) (M' := S2) g y
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨mdifferentiableAt_inl_iff.1 h1, fun w => ?_⟩
    erw [← e]
    exact h2 w
  · rintro ⟨h1, h2⟩
    refine ⟨mdifferentiableAt_inl_iff.2 h1, fun w => ?_⟩
    erw [e]
    exact h2 w

/-- Holomorphy at a point of the second sphere of `S² ⊔ S²` and on the component. -/
lemma p1nck_inr_iff (g : twoSpheres.S → E2) (J₀ : E2 →L[ℝ] E2) (y : S2) :
    (MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (Sum.inr y) ∧ ∀ w,
        mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (Sum.inr y) (twoSpheres.j.J (Sum.inr y) w) =
          J₀ (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g (Sum.inr y) w)) ↔
      (MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (g ∘ Sum.inr) y ∧ ∀ w,
        mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (g ∘ Sum.inr) y (jStdMap y w) =
          J₀ (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (g ∘ Sum.inr) y w)) := by
  have e := mfderiv_inr (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) (M := S2) g y
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨mdifferentiableAt_inr_iff.1 h1, fun w => ?_⟩
    erw [← e]
    exact h2 w
  · rintro ⟨h1, h2⟩
    refine ⟨mdifferentiableAt_inr_iff.2 h1, fun w => ?_⟩
    erw [e]
    exact h2 w

/-- `½ (dg + J₀ dg j) = 0` at a point where `dg ∘ j = J₀ ∘ dg`. -/
lemma p1nck_projF_eq_zero {g : Section E2 twoSpheres} {J₀ : E2 →L[ℝ] E2}
    (hJ : ∀ w, J₀ (J₀ w) = -w) {y : twoSpheres.S}
    (h : ∀ w, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g y (twoSpheres.j.J y w) =
      J₀ (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g y w)) :
    projF J₀ (dForm g) y = 0 := by
  ext1 w
  set T : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g y
  have e : T w + J₀ (T (twoSpheres.j.J y w)) = 0 := by
    rw [show T (twoSpheres.j.J y w) = J₀ (T w) from h w, hJ]
    exact add_neg_cancel _
  exact (congrArg (fun v : E2 => (1 / 2 : ℝ) • v) e).trans (smul_zero _)

/-- **The reading of a vector field in a holomorphic chart is continuous at `w₀`** if the
field, read in the chart of `S²` at `z`, is continuous at `σ_s⁻¹(w₀)`. -/
theorem p1nck_continuousAt_F (ξ : Section E2 sphere3) (s : ℝ) (hs : s ^ 2 = 1) (w₀ : ℂ) (z : S2)
    (hy₀ : (holChart s hs).symm w₀ ∈ (extChartAt 𝓘(ℝ, E2) z).source)
    (hc : ContinuousAt (fun y : S2 => tangentCoordChange 𝓘(ℝ, E2) y z y (ξ y))
      ((holChart s hs).symm w₀)) : ContinuousAt (p1kF s hs ξ) w₀ := by
  set σ := holChart s hs
  set y₀ := σ.symm w₀
  set ψ := extChartAt 𝓘(ℝ, E2) z
  set κ : E2 → ℂ := fun x' => σ (ψ.symm x')
  have hσc : Continuous σ.symm := by
    have := σ.continuousOn_symm
    rw [show σ.target = univ from rfl] at this
    exact continuousOn_univ.1 this
  set N : Set ℂ := σ.symm ⁻¹' ψ.source
  have hNo : IsOpen N := (isOpen_extChartAt_source z).preimage hσc
  have hw₀ : w₀ ∈ N := hy₀
  have hsrc : ∀ w, σ.symm w ∈ σ.source := fun w => σ.map_target (mem_univ w)
  -- the derivative of `κ`
  have hκ : ∀ x', ψ.symm x' ∈ σ.source → fderiv ℝ κ x' =
      (DsigS s hs (ψ.symm x')).comp (tangentCoordChange 𝓘(ℝ, E2) z (ψ.symm x') (ψ.symm x')) := by
    intro x' hx'
    have h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) σ (ψ.symm x') :=
      (contMDiffAt_holChart s hs hx').mdifferentiableAt (by simp)
    have h2 := mfderiv_comp x' h1 (s2_mdifferentiableAt_symm z x')
    rw [s2_mfderiv_symm z x'] at h2
    rw [← mfderiv_eq_fderiv]
    exact h2
  have hF : ∀ w ∈ N, p1kF s hs ξ w = fderiv ℝ κ (ψ (σ.symm w))
      (tangentCoordChange 𝓘(ℝ, E2) (σ.symm w) z (σ.symm w) (ξ (σ.symm w))) := by
    intro w hw
    have hl : ψ.symm (ψ (σ.symm w)) = σ.symm w := ψ.left_inv hw
    rw [hκ _ (by rw [hl]; exact hsrc w), ContinuousLinearMap.comp_apply, hl,
      s2_tcc_inv z _ hw]
    rfl
  have hl₀ : ψ.symm (ψ y₀) = y₀ := ψ.left_inv hy₀
  have hκd : ContDiffAt ℝ ∞ κ (ψ y₀) := by
    have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ σ (ψ.symm (ψ y₀)) := by
      rw [hl₀]; exact contMDiffAt_holChart s hs (hsrc w₀)
    exact contMDiffAt_iff_contDiffAt.1 (h1.comp (ψ y₀) (contMDiff_s2_symm z (ψ y₀)))
  have hfd : ContinuousAt (fderiv ℝ κ) (ψ y₀) := (hκd.fderiv_right (m := 0) (by simp)).continuousAt
  have hχc : ContinuousAt (fun w => ψ (σ.symm w)) w₀ :=
    (continuousAt_extChartAt' (I := 𝓘(ℝ, E2)) hy₀).comp hσc.continuousAt
  have hZ : ContinuousAt (fun w => tangentCoordChange 𝓘(ℝ, E2) (σ.symm w) z (σ.symm w)
      (ξ (σ.symm w))) w₀ :=
    ContinuousAt.comp (g := fun y : S2 => tangentCoordChange 𝓘(ℝ, E2) y z y (ξ y)) hc
      hσc.continuousAt
  have hcomp : ContinuousAt (fun w => fderiv ℝ κ (ψ (σ.symm w))) w₀ :=
    ContinuousAt.comp (g := fderiv ℝ κ) hfd hχc
  refine (hcomp.clm_apply hZ).congr ?_
  filter_upwards [hNo.mem_nhds hw₀] with w hw using (hF w hw).symm

end GWMemoir
