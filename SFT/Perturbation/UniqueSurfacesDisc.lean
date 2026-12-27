import SFT.Perturbation.InductionDiscEnds
import SFT.Perturbation.DecompositionRadii

/-!
# Discs with given germs

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3, step 2.

A holomorphic coordinate `φ` at a point `x`, which maps a disc `D` onto `{|z| < 1}`, is determined on `D` by its germ at `x`, by the identity theorem for `φ⁻¹`.

* **`disc_match`**: if `φ(k(w)) = u g(w)` near `w = 0`, for a holomorphic parametrization `k` of a neighbourhood of `x` and a holomorphic change `g` of the coordinate, and `|u|` is large, then `D = k({|u g| < 1})`, and the equation holds on `D`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

open NodedSurface Perturbation

/-- A curve in the surface which is holomorphic at `t` in all holomorphic coordinates. -/
def HolInCharts (Y : NodedSurface) (k : ℂ → Y.S) (t : ℂ) : Prop :=
  ContinuousAt k t ∧ ∀ (φ : OpenPartialHomeomorph Y.S ℂ) (x : Y.S), Y.IsHolChart φ x → k t ∈ φ.source → DifferentiableAt ℂ (fun w => φ (k w)) t

/-- The inverse of a coordinate, composed with a holomorphic map of surfaces. -/
theorem holInCharts_symm {X Y : NodedSurface} {f : X.S → Y.S} {ψ : OpenPartialHomeomorph X.S ℂ} {x : X.S} (hψ : X.IsHolChart ψ x) {t : ℂ} (ht : t ∈ ψ.target) (hf : Intertwines X.j Y.j f (ψ.symm t)) : HolInCharts Y (fun w => f (ψ.symm w)) t :=
  ⟨ContinuousAt.comp (g := f) (f := ψ.symm) (let ⟨_, h, _⟩ := hf; h.continuousAt) (ψ.continuousAt_symm ht), fun φ _ hφ hs => HolFun.differentiableAt (H := fun y => φ (f y)) hψ ht (holFun_of_intertwines hφ hf hs)⟩

theorem HolInCharts.comp {Y : NodedSurface} {k : ℂ → Y.S} {g : ℂ → ℂ} {t : ℂ} (h : HolInCharts Y k (g t)) (hg : DifferentiableAt ℂ g t) : HolInCharts Y (fun w => k (g w)) t :=
  ⟨ContinuousAt.comp (g := k) h.1 hg.continuousAt, fun φ x hφ hs => DifferentiableAt.comp (g := fun w => φ (k w)) t (h.2 φ x hφ hs) hg⟩

/-- **A disc is determined by the germ of the coordinate.** -/
theorem disc_match {Y : NodedSurface} {φ : OpenPartialHomeomorph Y.S ℂ} {x : Y.S} (hφ : Y.IsHolChart φ x) (ht : ball (0 : ℂ) 1 ⊆ φ.target) {k : ℂ → Y.S} (hk : InjOn k (ball 0 1)) (hkh : ∀ w ∈ ball (0 : ℂ) 1, HolInCharts Y k w) (hk0 : k 0 = x)
    {g g' : ℂ → ℂ} {u : ℂ} (hu : u ≠ 0) (gg' : ∀ z, g (g' z) = z) (g'g : ∀ z, g' (g z) = z) (h0 : g' 0 = 0) (hg' : ∀ η, ‖η‖ < 1 → ‖g' (η / u)‖ < 1 ∧ DifferentiableAt ℂ g' (η / u)) (h : ∀ᶠ w in 𝓝 (0 : ℂ), φ (k w) = u * g w) :
    (∀ y ∈ φ.source, ‖φ y‖ < 1 → ∃ w, ‖w‖ < 1 ∧ y = k w) ∧
      ∀ w, ‖w‖ < 1 → ((k w ∈ φ.source ∧ ‖φ (k w)‖ < 1) ↔ ‖u‖ * ‖g w‖ < 1) ∧ (‖u‖ * ‖g w‖ < 1 → φ (k w) = u * g w) := by
  have hball : ∀ {η : ℂ}, η ∈ ball (0 : ℂ) 1 ↔ ‖η‖ < 1 := mem_ball_zero_iff
  have hd : ∀ η, DifferentiableAt ℂ (fun η => η / u) η := fun η => by fun_prop
  have hk1 : ∀ η ∈ ball (0 : ℂ) 1, HolInCharts Y (fun η => k (g' (η / u))) η := fun η hη =>
    HolInCharts.comp (k := k) (g := fun η => g' (η / u)) (hkh _ (hball.2 (hg' η (hball.1 hη)).1)) (DifferentiableAt.comp (g := g') η (hg' η (hball.1 hη)).2 (hd η))
  have hk2 : ∀ η ∈ ball (0 : ℂ) 1, HolInCharts Y (fun η => φ.symm η) η := fun η hη => holInCharts_symm (X := Y) (f := fun y => y) hφ (ht hη) intertwines_id
  have h00 : g' (0 / u) = 0 := by rw [zero_div, h0]
  have hlim : Tendsto (fun η : ℂ => g' (η / u)) (𝓝 0) (𝓝 0) := by
    have := (DifferentiableAt.comp (g := g') 0 (hg' 0 (by simp)).2 (hd 0)).continuousAt.tendsto
    rwa [comp_apply, h00] at this
  have hE : EqOn (fun η => k (g' (η / u))) (fun η => φ.symm η) (ball 0 1) := by
    refine eqOn_ball_of_hol isOpen_ball (convex_ball _ _).isPreconnected (fun w hw => (hk1 w hw).1) (fun w hw => (hk2 w hw).1) (fun φ x hφ w hw hs => (hk1 w hw).2 φ x hφ hs) (fun φ x hφ w hw hs => (hk2 w hw).2 φ x hφ hs) (mem_ball_self one_pos) ?_
    have hs : ∀ᶠ w in 𝓝 (0 : ℂ), k w ∈ φ.source := (hkh 0 (mem_ball_self one_pos)).1.eventually (φ.open_source.mem_nhds (hk0 ▸ hφ.1))
    filter_upwards [hlim.eventually h, hlim.eventually hs] with η h1 h2
    rw [gg', mul_div_cancel₀ _ hu] at h1
    change k _ = φ.symm η
    rw [← h1, φ.left_inv h2, h1]
  have key : ∀ w, ‖w‖ < 1 → ‖u‖ * ‖g w‖ < 1 → k w = φ.symm (u * g w) := fun w hw h1 => by
    refine Eq.trans ?_ (hE (hball.2 (by rwa [norm_mul])))
    change _ = k (g' (u * g w / u))
    rw [mul_div_cancel_left₀ _ hu, g'g]
  refine ⟨fun y hy h1 => ⟨g' (φ y / u), (hg' _ h1).1, ?_⟩, fun w hw => ⟨⟨fun h1 => ?_, fun h1 => ?_⟩, fun h1 => ?_⟩⟩
  · exact ((hE (hball.2 h1)).trans (φ.left_inv hy)).symm
  · have h2 : k w = k (g' (φ (k w) / u)) := ((hE (hball.2 h1.2)).trans (φ.left_inv h1.1)).symm
    have h3 := hk (hball.2 hw) (hball.2 (hg' _ h1.2).1) h2
    have h4 : g w = φ (k w) / u := (congrArg g h3).trans (gg' _)
    rw [h4, norm_div, mul_div_cancel₀ _ (norm_ne_zero_iff.2 hu)]
    exact h1.2
  · have h2 : u * g w ∈ φ.target := ht (hball.2 (by rwa [norm_mul]))
    rw [key w hw h1, φ.right_inv h2, norm_mul]
    exact ⟨φ.map_target h2, h1⟩
  · rw [key w hw h1, φ.right_inv (ht (hball.2 (by rwa [norm_mul])))]

end SFT
