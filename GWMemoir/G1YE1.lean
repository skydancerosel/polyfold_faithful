import GWMemoir.G1YA5
import GWMemoir.G1YB4

/-!
# The class `H^k` of maps on `S¹ × S¹` in the charts of the tori `T_τ`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.1 and 1.4
(pp. 3–4), §2.4 (pp. 45–47), for the smooth tori `T_τ = ℂ/(iℤ + τℤ)`, `Re τ > 0`
(`g1yb_surf τ`); the radii of the charts of `T_τ` depend on `τ`.

* **`g1ye_Hk_iff`**: a map `f` on `S¹ × S¹` is of class `H^k` exactly when it is locally `H^k` at
  every point of `T_τ`, for every `τ` with `Re τ > 0`.
* **`g1ye_hloc_diffeo`**: the local class `H^k` is preserved by diffeomorphisms of surfaces.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The class `H^k` in the charts of `T_τ` -/

section Class

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {k : ℕ} (τ : G1ybSh)

lemma g1ye_contDiff_uv : ContDiff ℝ ∞ (g1yb_uv τ) := by
  have h1 : ContDiff ℝ ∞ fun ζ : ℂ => ζ.re := Complex.reCLM.contDiff
  have h2 : ContDiff ℝ ∞ fun ζ : ℂ => ζ.im := Complex.imCLM.contDiff
  exact (h1.div_const _).prodMk (h2.sub (contDiff_const.mul (h1.div_const _)))

/-- The point of `ℂ` with real coordinates `p` in the basis `τ`, `i`. -/
def g1ye_uvi (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) * τ.1 + (p.2 : ℂ) * Complex.I

lemma g1ye_contDiff_uvi : ContDiff ℝ ∞ (g1ye_uvi τ) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 : ℂ) := Complex.ofRealCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.2 : ℂ) := Complex.ofRealCLM.contDiff.comp contDiff_snd
  exact (h1.mul contDiff_const).add (h2.mul contDiff_const)

lemma g1ye_uv_uvi (p : ℝ × ℝ) : g1yb_uv τ (g1ye_uvi τ p) = p := by
  have h := g1yb_re_ne τ
  refine Prod.ext ?_ ?_
  · simp [g1yb_uv, g1ye_uvi, h]
  · simp [g1yb_uv, g1ye_uvi, h]
    ring

lemma g1ye_uvi_uv (ζ : ℂ) : g1ye_uvi τ (g1yb_uv τ ζ) = ζ := g1ya_basis τ.2 ζ

lemma g1ye_pi_uvi (p : ℝ × ℝ) : g1yb_pi τ (g1ye_uvi τ p) = g1ya_mk p := g1yb_pi_xy τ p.1 p.2

lemma g1ye_pi_eq (ζ : ℂ) : (g1yb_pi τ ζ : G1yaT) = g1ya_mk (g1yb_uv τ ζ) := rfl

/-- The coordinate functions of the two parts agree. -/
lemma g1ye_pi_ya (ζ : ℂ) : g1ya_pi τ.1 ζ = (g1yb_pi τ ζ : G1yaT) := rfl

/-- The class read on `ℂ` in the real coordinates of `τ`. -/
theorem g1ye_Hk_iff_pi (f : G1yaT → E) :
    f ∈ g1ya_Hk E k ↔ ∀ ζ, SobInvAt sobInv_Lℂ k (fun ζ => f (g1yb_pi τ ζ : G1yaT)) ζ := by
  constructor
  · intro h ζ
    exact (h (g1yb_uv τ ζ)).comp (L₁ := sobInv_Lℂ) (ψ := g1yb_uv τ) (φ := g1ye_uvi τ) rfl
      (Eventually.of_forall fun ξ => ⟨(g1ye_contDiff_uv τ).contDiffAt, g1ye_uvi_uv τ ξ,
        (g1ye_contDiff_uvi τ).differentiable (by simp) _⟩)
  · intro h p
    have := (h (g1ye_uvi τ p)).comp (L₁ := saGL) (ψ := g1ye_uvi τ) (φ := g1yb_uv τ) rfl
      (Eventually.of_forall fun ξ => ⟨(g1ye_contDiff_uvi τ).contDiffAt, g1ye_uv_uvi τ ξ,
        (g1ye_contDiff_uv τ).differentiable (by simp) _⟩)
    refine this.congr (Eventually.of_forall fun q => ?_)
    exact congrArg f (g1ye_pi_uvi τ q)

/-- **The class on `S¹ × S¹` is the class on the surface `T_τ`**, for every `τ` with `Re τ > 0`. -/
theorem g1ye_Hk_iff (f : G1yaT → E) :
    f ∈ g1ya_Hk E k ↔ ∀ x : (g1yb_surf τ).S,
      SobInvHloc k (fun y : (g1yb_surf τ).S => f (y : G1yaT)) x := by
  rw [g1ye_Hk_iff_pi τ]
  constructor
  · intro h x
    exact (h (gwIsoT_E.symm (extChartAt 𝓘(ℝ, E2) x x))).comp (L₁ := sobInv_LE2)
      (ψ := fun w => gwIsoT_E.symm w) (φ := fun ζ => gwIsoT_E ζ) rfl
      (Eventually.of_forall fun w =>
        ⟨gwIsoT_E.symm.toContinuousLinearEquiv.contDiff.contDiffAt, by simp,
          (gwIsoT_E.toContinuousLinearEquiv : ℂ →L[ℝ] E2).differentiableAt⟩)
  · intro h ζ₀
    obtain ⟨κ, hκ, hmem⟩ := g1yb_pi_eq_chart τ ζ₀
    set x : G1ybTor τ := g1yb_pi τ ζ₀ with hx
    have h0 : extChartAt 𝓘(ℝ, E2) x x = gwIsoT_E (ζ₀ + κ) := by
      rw [g1yb_extChart]
      have := (g1yb_chart τ x).right_inv hmem
      rwa [← hκ ζ₀] at this
    have h1 : SobInvAt sobInv_LE2 k ((fun y : (g1yb_surf τ).S => f (y : G1yaT)) ∘
        (extChartAt 𝓘(ℝ, E2) x).symm) (gwIsoT_E (ζ₀ + κ)) := h0 ▸ h x
    have hs : ContDiff ℝ ∞ fun ζ : ℂ => gwIsoT_E (ζ + κ) :=
      gwIsoT_E.toContinuousLinearEquiv.contDiff.comp (contDiff_id.add contDiff_const)
    have h2 := h1.comp (L₁ := sobInv_Lℂ) (ψ := fun ζ => gwIsoT_E (ζ + κ))
      (φ := fun w => gwIsoT_E.symm w - κ) (w := ζ₀) rfl
      (Eventually.of_forall fun ζ => ⟨hs.contDiffAt, by simp,
        ((gwIsoT_E.symm.toContinuousLinearEquiv : E2 →L[ℝ] ℂ).differentiableAt).sub_const κ⟩)
    refine h2.congr (Eventually.of_forall fun ζ => ?_)
    exact congrArg f (hκ ζ).symm

end Class

/-! ## 2. Diffeomorphisms of surfaces -/

section Hloc

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {k : ℕ}

/-- **Local `H^k` is preserved by diffeomorphisms of surfaces.** -/
theorem g1ye_hloc_diffeo {M N : Type} [TopologicalSpace M] [ChartedSpace E2 M]
    [IsManifold 𝓘(ℝ, E2) ∞ M] [TopologicalSpace N] [ChartedSpace E2 N] [IsManifold 𝓘(ℝ, E2) ∞ N]
    (φ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M N ∞) {f : N → E} {x : M} (h : SobInvHloc k f (φ x)) :
    SobInvHloc k (fun y => f (φ y)) x := by
  set c := chartAt E2 (φ x)
  set χ : OpenPartialHomeomorph M E2 := φ.toHomeomorph.toOpenPartialHomeomorph ≫ₕ c
  have hs : ∀ y, y ∈ χ.source ↔ φ y ∈ c.source := fun y => by
    simp only [χ, OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      univ_inter]
    rfl
  have ht : χ.target = c.target := by
    simp only [χ, OpenPartialHomeomorph.trans_target, Homeomorph.toOpenPartialHomeomorph_target,
      preimage_univ, inter_univ]
  refine (sobInvHloc_iff_chart sobInv_LE2 χ (fun y hy => ?_) (fun v hv => ?_)
    ((hs x).2 (mem_chart_source E2 (φ x))) _).2 ?_
  · exact ((contMDiffOn_chart (I := 𝓘(ℝ, E2)) (n := ∞) (x := φ x)).contMDiffAt
      (c.open_source.mem_nhds ((hs y).1 hy))).comp y (φ.contMDiff y)
  · rw [ht] at hv
    exact (φ.symm.contMDiff _).comp v
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, E2)) (n := ∞) (x := φ x)).contMDiffAt
        (c.open_target.mem_nhds hv))
  · have h' := h
    unfold SobInvHloc at h'
    refine SobInvAt.congr h' (Eventually.of_forall fun v => ?_)
    change f ((extChartAt 𝓘(ℝ, E2) (φ x)).symm v) = f (φ (φ.symm (c.symm v)))
    rw [φ.apply_symm_apply]
    rfl

end Hloc

end GWMemoir
