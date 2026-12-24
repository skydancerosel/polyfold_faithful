import GWMemoir.General.HomotopyClass
import SFT.Building.RelativePrimitive

/-!
# Integrals of closed forms on open sets of a vector space, and homotopies

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §3.1: the integral `∫_C u*ω` depends on the homotopy class of
`u`. Here `ω` is a closed `2`-form on an open set `W` of a Euclidean space `F`, and the maps are defined on a closed surface.

* `formPull τ v`: the field `v*τ` on the surface.
* `toOpens τ`: the form as a closed `2`-form on the manifold `W`; `pullTwo_toOpens`: its pull-back.
* **`integral_eq_of_homotopy`**: `∫_S v₀*τ = ∫_S v₁*τ` for `C¹` maps `v₀, v₁ : S → W` with a continuous homotopy in `W`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General TopologicalSpace

noncomputable section

namespace SFT

variable {m : ℕ} {X : NodalSurface m}

/-- The field `v*τ = τ(v)(dv ·, dv ·)`. -/
def formPull {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (τ : F → F →L[ℝ] F →L[ℝ] ℝ) (v : X.S → F) (y : X.S) :
    E2 →L[ℝ] E2 →L[ℝ] ℝ := (τ (v y)).bilinearComp (X.areaMD v y) (X.areaMD v y)

section Opens

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {W : Opens F}

theorem extChartAt_opens (q p : W) : extChartAt 𝓘(ℝ, F) q p = p.1 := by
  simp only [extChartAt, OpenPartialHomeomorph.extend, PartialEquiv.coe_trans, comp_apply]
  rw [Opens.chartAt_eq]
  simp [chartAt_self_eq]

theorem extChartAt_opens_target (q : W) : (extChartAt 𝓘(ℝ, F) q).target = (W : Set F) := by
  ext y
  constructor
  · intro hy
    have h := extChartAt_opens q ((extChartAt 𝓘(ℝ, F) q).symm y)
    rw [(extChartAt 𝓘(ℝ, F) q).right_inv hy] at h
    rw [h]; exact Subtype.coe_prop _
  · intro hy
    have hs : (⟨y, hy⟩ : W) ∈ (extChartAt 𝓘(ℝ, F) q).source := by
      rw [extChartAt_source, Opens.chartAt_eq]
      simp [chartAt_self_eq]
    have := (extChartAt 𝓘(ℝ, F) q).map_source hs
    rwa [extChartAt_opens] at this

theorem extChartAt_opens_symm_val (q : W) {y : F} (hy : y ∈ W) : ((extChartAt 𝓘(ℝ, F) q).symm y).1 = y := by
  have hy' : y ∈ (extChartAt 𝓘(ℝ, F) q).target := by rw [extChartAt_opens_target]; exact hy
  rw [← extChartAt_opens q, (extChartAt 𝓘(ℝ, F) q).right_inv hy']

theorem tangentCoordChange_opens_normed (q q' p : W) : tangentCoordChange 𝓘(ℝ, F) q q' p = ContinuousLinearMap.id ℝ F := by
  rw [tangentCoordChange_def]
  have e : (extChartAt 𝓘(ℝ, F) q' ∘ (extChartAt 𝓘(ℝ, F) q).symm) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, F) q p)] id := by
    rw [extChartAt_opens]
    filter_upwards [W.isOpen.mem_nhds p.2] with y hy
    rw [comp_apply, extChartAt_opens, extChartAt_opens_symm_val q hy, id]
  rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ, e.fderiv_eq, fderiv_id]

theorem mfderiv_opens_val_normed (q : W) : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : W → F) q (ContinuousLinearMap.id ℝ F) := by
  have h : HasFDerivAt (writtenInExtChartAt 𝓘(ℝ, F) 𝓘(ℝ, F) q (Subtype.val : W → F)) (ContinuousLinearMap.id ℝ F)
      (extChartAt 𝓘(ℝ, F) q q) := by
    rw [extChartAt_opens]
    refine (hasFDerivAt_id _).congr_of_eventuallyEq ?_
    filter_upwards [W.isOpen.mem_nhds q.2] with y hy
    simp only [writtenInExtChartAt, comp_apply, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id]
    exact extChartAt_opens_symm_val q hy
  exact ⟨continuous_subtype_val.continuousAt, h.hasFDerivWithinAt⟩

/-- A closed `2`-form on `W ⊂ F` as a form on the manifold `W`. -/
def toOpens [FiniteDimensional ℝ F] (W : Opens F) (τ : F → F →L[ℝ] F →L[ℝ] ℝ) (h1 : ContDiffOn ℝ ∞ τ W) (h2 : ∀ p ∈ W, ∀ a b, τ p a b = -τ p b a)
    (h3 : ∀ p ∈ W, ∀ a b c, fderiv ℝ τ p a b c + fderiv ℝ τ p b c a + fderiv ℝ τ p c a b = 0) : closedTwoForms F W := by
  have e : ∀ (q : W) (y : F), y ∈ W → inChart (fun p : W => τ p.1) q y = τ y := fun q y hy => by
    ext a b
    simp only [inChart, tangentCoordChange_opens_normed, extChartAt_opens_symm_val q hy]
    rfl
  refine ⟨fun p => τ p.1, fun p a b => h2 p.1 p.2 a b, fun q => ?_, fun q y hy a b c => ?_⟩
  · rw [extChartAt_opens_target]
    exact h1.congr fun y hy => e q y hy
  · rw [extChartAt_opens_target] at hy
    have : inChart (fun p : W => τ p.1) q =ᶠ[𝓝 y] τ := by
      filter_upwards [W.isOpen.mem_nhds hy] with z hz using e q z hz
    rw [this.fderiv_eq]
    exact h3 y hy a b c

variable {τ : F → F →L[ℝ] F →L[ℝ] ℝ}

theorem contMDiff_toOpens {v : X.S → W} (hv : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, F) 1 fun y => (v y).1) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, F) 1 v := fun y => by
  rw [contMDiffAt_iff_target]
  refine ⟨(continuous_induced_rng.2 hv.continuous).continuousAt, (hv y).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)⟩
  exact extChartAt_opens _ _

theorem pullTwo_toOpens {v : X.S → W} (hv : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, F) 1 fun y => (v y).1) :
    pullTwo X (fun p : W => τ p.1) v = formPull τ fun y => (v y).1 := by
  funext y
  have h1 := (contMDiff_toOpens hv y).mdifferentiableAt one_ne_zero
  have h2 := ((mfderiv_opens_val_normed (v y)).comp y h1.hasMFDerivAt).mfderiv
  have h3 : X.areaMD (fun y => (v y).1) y = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, F) v y : E2 →L[ℝ] F) := h2
  rw [formPull, h3]
  rfl

variable [FiniteDimensional ℝ F]

/-- **Homotopy invariance** for closed forms on an open set of a Euclidean space. The homotopy is continuous only. -/
theorem integral_eq_of_homotopy {W : Set F} (hW : IsOpen W) (h1 : ContDiffOn ℝ ∞ τ W)
    (h2 : ∀ p ∈ W, ∀ a b, τ p a b = -τ p b a)
    (h3 : ∀ p ∈ W, ∀ a b c, fderiv ℝ τ p a b c + fderiv ℝ τ p b c a + fderiv ℝ τ p c a b = 0) {v₀ v₁ : X.S → F}
    (hv₀ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, F) 1 v₀) (hv₁ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, F) 1 v₁) {H : unitInterval × X.S → F}
    (hH : Continuous H) (hHW : ∀ p, H p ∈ W) (h0 : ∀ y, H (0, y) = v₀ y) (h1' : ∀ y, H (1, y) = v₁ y) :
    X.surfaceIntegral (formPull τ v₀) = X.surfaceIntegral (formPull τ v₁) := by
  let W' : Opens F := ⟨W, hW⟩
  let u₀ : X.S → W' := fun y => ⟨v₀ y, h0 y ▸ hHW _⟩
  let u₁ : X.S → W' := fun y => ⟨v₁ y, h1' y ▸ hHW _⟩
  have c₀ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, F) 1 u₀ := contMDiff_toOpens hv₀
  have c₁ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, F) 1 u₁ := contMDiff_toOpens hv₁
  have a₀ := punctAdm_of_contMDiff c₀ ∅
  have a₁ := punctAdm_of_contMDiff c₁ ∅
  have hh : ContinuousMap.Homotopic (⟨u₀, c₀.continuous⟩ : C(X.S, W')) ⟨u₁, c₁.continuous⟩ :=
    ⟨⟨⟨fun p => ⟨H p, hHW p⟩, continuous_induced_rng.2 hH⟩, fun y => Subtype.ext (h0 y), fun y => Subtype.ext (h1' y)⟩⟩
  have key := homologyClass_eq_of_homotopic (u := ⟨u₀, c₀.continuous⟩) (w := ⟨u₁, c₁.continuous⟩) a₀ a₁ hh
  have key' := congrArg (fun A => A (deRhamClass (toOpens W' τ h1 h2 h3))) key
  simp only [PunctAdm.homologyClass_apply] at key'
  have e₀ : pullTwo X (toOpens W' τ h1 h2 h3).1 u₀ = formPull τ v₀ := pullTwo_toOpens (v := u₀) hv₀
  have e₁ : pullTwo X (toOpens W' τ h1 h2 h3).1 u₁ = formPull τ v₁ := pullTwo_toOpens (v := u₁) hv₁
  rw [← e₀, ← e₁]
  exact key'

end Opens

end SFT
