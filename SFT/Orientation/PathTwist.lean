import SFT.Orientation.PathModel
import SFT.Orientation.TwistStructure
import SFT.Orientation.CentreMarker
import SFT.Lift.BasePoints

/-!
# The orientation of a map with other phases on the surface of the centre

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8.

`ρ_η` is the rotation of the surface near the punctures by the angles `η`. For a complex structure `j`, `ρ_η : (S, j) → (S, ρ_{-η}^* j)` is an isomorphism.

* `TwistDisks.mfderiv_ρ`: the derivative of `ρ_ϑ` at the puncture `x` is the rotation of the tangent space by `-ϑ_x`.
* `TwistDisks.isoTo`: the isomorphism `ρ_η`.
* **`exists_mapOr_rot`**: if `u₁` is near `u₀ ∘ ρ_η`, the orbits at the punctures are the same and the markers of `(a₁, u₁)` are those of `(a₀, u₀)` rotated by `η`, then `ρ_η` and the complex linear part of the projection take the orientation of the linearized operator of `(a₀, u₀)` for the
structure `ρ_{-η}^* j` to the one of `(a₁, u₁)` for `j`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open EndSystem EndSystem.EndBundle Orientation SFT.Glue NodedSurface

namespace Orientation

namespace TwistDisks

variable {X : NodedSurface} {W : EndSystem X} (T : TwistDisks W) [Fintype W.Γ]

/-- **The derivative of `ρ_ϑ` at a puncture** is the rotation of the tangent space by `-ϑ`. -/
theorem mfderiv_ρ (ϑ : W.Γ → ℝ) (x : W.Γ) (v : E2) : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (T.ρ ϑ) x.1 v : E2) = X.rot x.1 (-(ϑ x)) v := by
  have hol := (T.disk x).hol
  have hx : T.ρ ϑ x.1 = x.1 := ρ_pts ϑ (Or.inl x.2)
  have hD : x.1 ∈ T.D x := T.mem_D.2 ⟨hol.1, by rw [hol.2.1, norm_zero]; exact one_pos⟩
  let c : ℂ := Complex.exp ((-2 * Real.pi * ϑ x : ℝ) * Complex.I)
  have d1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (T.φ x) x.1 (X.dφ (T.φ x) x.1) := (hol.2.2 _ hol.1).1.hasMFDerivAt
  have d2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => c * z) (T.φ x x.1) (ContinuousLinearMap.mul ℝ ℂ c) := (ContinuousLinearMap.mul ℝ ℂ c).hasFDerivAt.hasMFDerivAt
  have d3 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (T.ρ ϑ) x.1 (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (T.ρ ϑ) x.1) := ((T.contMDiff_ρ_right ϑ).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  have d4 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (T.φ x) (T.ρ ϑ x.1) (X.dφ (T.φ x) (T.ρ ϑ x.1)) := (hol.2.2 _ (by rw [hx]; exact hol.1)).1.hasMFDerivAt
  have h1 : (fun z => c * z) ∘ (T.φ x) =ᶠ[𝓝 x.1] (T.φ x) ∘ T.ρ ϑ := by
    have hr : ‖T.φ x x.1‖ < 1 / 2 := by rw [hol.2.1, norm_zero]; norm_num
    filter_upwards [(T.isOpen_D x).mem_nhds hD, ((T.φ x).continuousAt hol.1).eventually ((isOpen_lt continuous_norm continuous_const).mem_nhds hr)] with z hz hz'
    change c * T.φ x z = T.φ x (T.ρ ϑ z)
    rw [φ_ρ ϑ hz, discTwist, twistCutoff_one (le_of_lt hz'), mul_one]
  have h2 := hasMFDerivAt_unique (d4.comp x.1 d3) ((d2.comp x.1 d1).congr_of_eventuallyEq h1.symm)
  have h3 : X.dφ (T.φ x) (T.ρ ϑ x.1) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (T.ρ ϑ) x.1 v) = c * X.dφ (T.φ x) x.1 v := congrArg (fun L : E2 →L[ℝ] ℂ => L v) h2
  rw [hx] at h3
  refine hol.dφ_injective (h3.trans ?_)
  rw [hol.dφ_rot]
  refine congrArg (fun z => Complex.exp z * _) ?_
  push_cast; ring

/-- **`ρ_η : (S, j) → (S, ρ_{-η}^* j)`.** -/
def isoTo (hN : X.nodalPts ⊆ W.pts) (j : AlmostComplexStructure E2 X.S) (η : W.Γ → ℝ) : (X.withJ j).Iso (X.withJ (T.rotJ j (-η))) := (T.rotIso hN j (-η)).symm

theorem isoTo_apply (hN : X.nodalPts ⊆ W.pts) (j : AlmostComplexStructure E2 X.S) (η : W.Γ → ℝ) (y : X.S) : (T.isoTo hN j η).φ y = T.ρ η y := by
  change T.ρ (- -η) y = _
  rw [neg_neg]

theorem isoTo_D (hN : X.nodalPts ⊆ W.pts) (j : AlmostComplexStructure E2 X.S) (η : W.Γ → ℝ) (y : X.S) (v : E2) : (T.isoTo hN j η).D y v = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (T.ρ η) y v : E2) := by
  have h : ((T.isoTo hN j η).φ : X.S → X.S) = T.ρ η := funext (T.isoTo_apply hN j η)
  change (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ((T.isoTo hN j η).φ : X.S → X.S) y v : E2) = _
  rw [h]; rfl

/-- The isomorphism respects the punctures and the weights. -/
theorem compatOn_isoTo (hN : X.nodalPts ⊆ W.pts) (j : AlmostComplexStructure E2 X.S) (η : W.Γ → ℝ) : EndSystem.CompatOn (T.isoTo hN j η) (W.withJ j) (W.withJ (T.rotJ j (-η))) where
  Γ y := by
    have h := (T.compatOn_rotIso hN j (-η)).Γ ((T.isoTo hN j η).φ y)
    have e : (T.rotIso hN j (-η)).φ ((T.isoTo hN j η).φ y) = y := (T.rotIso hN j (-η)).φ_symm_apply y
    rw [e] at h
    exact h.symm
  D x y := by
    have h := (T.compatOn_rotIso hN j (-η)).D ((T.isoTo hN j η).φ x) ((T.isoTo hN j η).φ y)
    have e : ∀ y, (T.rotIso hN j (-η)).φ ((T.isoTo hN j η).φ y) = y := fun y => (T.rotIso hN j (-η)).φ_symm_apply y
    rw [e, e] at h
    exact h.symm
  w m x hx := by
    change W.w m x = W.w m ((T.isoTo hN j η).φ x)
    exact congrArg (W.w m) ((T.isoTo_apply hN j η x).trans (ρ_pts η (show x ∈ W.pts from hx))).symm

end TwistDisks

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} (T : TwistDisks W) {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ)
  {a₀ a₁ : X.S → ℝ} {u₀ u₁ : X.S → Q} {j : AlmostComplexStructure E2 X.S} {η : W.Γ → ℝ} {ℓ m : ℕ}

variable [Fintype W.Γ]

/-- **The rotated markers.** -/
theorem angle_rot (hN : X.nodalPts ⊆ W.pts) {φ₀ φ₁ : OpenPartialHomeomorph X.S ℂ} (x : W.Γ) (h₀ : (X.withJ (T.rotJ j (-η))).IsHolChart φ₀ ((T.isoTo hN j η).φ x.1)) (h₁ : (X.withJ j).IsHolChart φ₁ x.1) {ray : X.S → E2}
    (m₀ : ∃ r : ℝ, 0 < r ∧ X.dφ φ₀ ((T.isoTo hN j η).φ x.1) (ray ((T.isoTo hN j η).φ x.1)) = r) (m₁ : ∃ r : ℝ, 0 < r ∧ X.dφ φ₁ x.1 (X.rot x.1 (η x) (ray x.1)) = r) : Angle φ₁ ((T.isoTo hN j η).chart φ₀) 0 := by
  obtain ⟨r', hr', e'⟩ := m₀
  obtain ⟨r, hr, e⟩ := m₁
  have hx : (T.isoTo hN j η).φ x.1 = x.1 := (T.isoTo_apply hN j η x.1).trans (TwistDisks.ρ_pts η (Or.inl x.2))
  have e1 : (T.isoTo hN j η).D x.1 (X.rot x.1 (η x) (ray x.1)) = ray ((T.isoTo hN j η).φ x.1) := by
    refine (T.isoTo_D hN j η x.1 _).trans ((T.mfderiv_ρ η x _).trans ?_)
    rw [hx]
    refine (T.disk x).hol.dφ_injective ?_
    rw [(T.disk x).hol.dφ_rot, (T.disk x).hol.dφ_rot, ← mul_assoc, ← Complex.exp_add]
    refine (congrArg (· * _) ((congrArg Complex.exp ?_).trans Complex.exp_zero)).trans (one_mul _)
    push_cast; ring
  have e2 : X.dφ ((T.isoTo hN j η).chart φ₀) x.1 (X.rot x.1 (η x) (ray x.1)) = r' := by
    refine (NodedSurface.Iso.dφ_chart (T.isoTo hN j η) h₀ _).trans ?_
    rw [e1]; exact e'
  have h2 : (X.withJ j).dφ φ₁ x.1 (X.rot x.1 (η x) (ray x.1)) = _ * (X.withJ j).dφ ((T.isoTo hN j η).chart φ₀) x.1 (X.rot x.1 (η x) (ray x.1)) := h₁.dφ_change (NodedSurface.IsHolChart.comp_iso (T.isoTo hN j η) h₀) _
  have h1 : (r : ℂ) = deriv (fun w => φ₁ (((T.isoTo hN j η).chart φ₀).symm w)) 0 * r' := e.symm.trans (h2.trans (congrArg _ e2))
  refine ⟨r / r', div_pos hr hr', ?_⟩
  rw [Complex.ofReal_zero, zero_mul, mul_zero, Complex.exp_zero, mul_one, Complex.ofReal_div, eq_div_iff (Complex.ofReal_ne_zero.2 hr'.ne')]
  exact h1.symm

variable [DecidableEq W.Γ]

local instance (j : AlmostComplexStructure E2 X.S) : Fintype (W.withJ j).Γ := ‹Fintype W.Γ›

local instance (j : AlmostComplexStructure E2 X.S) : DecidableEq (W.withJ j).Γ := ‹DecidableEq W.Γ›

/-- **The orientation of a map near `(a₀, u₀) ∘ ρ_η`.** -/
theorem exists_mapOr_rot (hN : X.nodalPts ⊆ W.pts) (hD : W.D = ∅) (h₀ : (W.withJ (T.rotJ j (-η))).IsSmoothCylMap J.Jtilde a₀ u₀) (h₁ : (W.withJ j).IsSmoothCylMap J.Jtilde a₁ u₁) {𝒪₀ : OrbitData (W.withJ (T.rotJ j (-η))) J a₀ u₀}
    {𝒪₁ : OrbitData (W.withJ j) J a₁ u₁} {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)} (hℓ : 2 ≤ ℓ) (hU₀ : 𝒪₀.Uses 𝔉 m) (hU₁ : 𝒪₁.Uses 𝔉 m) (hn : IsNearMap 𝒜 (W.withJ j) (fun y => u₀ (T.ρ η y)) u₁) (hP : ∀ x : W.Γ, 𝒪₁.P x = 𝒪₀.P x)
    (hε : ∀ x : W.Γ, 𝒪₁.ε x = 𝒪₀.ε x) {ray : X.S → E2} (m₀ : ∀ x : W.Γ, ∃ r : ℝ, 0 < r ∧ X.dφ (𝒪₀.φ x) x.1 (ray x.1) = r) (m₁ : ∀ x : W.Γ, ∃ r : ℝ, 0 < r ∧ X.dφ (𝒪₁.φ x) x.1 (X.rot x.1 (η x) (ray x.1)) = r)
    {l : List W.Γ} (hd : l.Nodup) (hd' : ∀ x, x ∈ l) :
    ∃ (S : (sec (isMatched_mapBundle 𝒜 h₀) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m ≃L[ℝ] (sec (isMatched_mapBundle 𝒜 h₁) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (R : ((mapBundle 𝒜 h₀).sp ℓ hℓ) m ≃L[ℝ] ((mapBundle 𝒜 h₁).sp ℓ hℓ) m)
      (hN : Near S R (floorSec 𝒜 h₀ 𝒪₀.hasOrbitEnds hℓ m) (floorSec 𝒜 h₁ 𝒪₁.hasOrbitEnds hℓ m)),
      (∀ v y, sev (isMatched_mapBundle 𝒜 h₁) (hℓ.trans (Nat.le_succ ℓ)) m y (S v) = cxNear 𝒜 (Φ (u₁ y), Φ (u₀ (T.ρ η y))) (sev (isMatched_mapBundle 𝒜 h₀) (hℓ.trans (Nat.le_succ ℓ)) m (T.ρ η y) v)) ∧
      (∀ ξ y w, (mapBundle 𝒜 h₁).ev hℓ m y (R ξ) w = cxNear 𝒜 (Φ (u₁ y), Φ (u₀ (T.ρ η y))) ((mapBundle 𝒜 h₀).ev hℓ m (T.ρ η y) ξ (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (T.ρ η) y w : E2))) ∧
      Orientation.glue hN (mapOr (W := W.withJ (T.rotJ j (-η))) 𝒜 h₀ hℓ hU₀ (l := l) hd hd') = mapOr (W := W.withJ j) 𝒜 h₁ hℓ hU₁ (l := l) hd hd' := by
  have hc := T.compatOn_isoTo hN j η
  have hl : IsLocallyConstant fun _ : X.S => (0 : ℝ) := IsLocallyConstant.const 0
  have ha : ∀ y ∉ (W.withJ j).pts, (fun y => a₀ (T.ρ η y)) y = a₀ ((T.isoTo hN j η).φ y) + (0 : ℝ) := fun y _ => (congrArg a₀ (T.isoTo_apply hN j η y).symm).trans (add_zero _).symm
  have hu : ∀ y ∉ (W.withJ j).pts, (fun y => u₀ (T.ρ η y)) y = u₀ ((T.isoTo hN j η).φ y) := fun y _ => congrArg u₀ (T.isoTo_apply hN j η y).symm
  have h : (W.withJ j).IsSmoothCylMap J.Jtilde (fun y => a₀ (T.ρ η y)) fun y => u₀ (T.ρ η y) := h₀.pull hc ha hu hD
  have hpt : ∀ x : W.Γ, (along_map hc 𝒜 hl ha hu h h₀).pt x = x := fun x => Subtype.ext ((T.isoTo_apply hN j η x.1).trans (TwistDisks.ρ_pts η (Or.inl x.2)))
  obtain ⟨S, R, n, e1, e2, e3⟩ := exists_mapOr_twist hc 𝒜 hl ha hu h h₀ h₁ (𝒪' := 𝒪₀) (𝒪₁ := 𝒪₁) hℓ hU₀ hU₁ hn (fun x => (hP x).trans (congrArg 𝒪₀.P (hpt x)).symm) (fun x => (hε x).trans (congrArg 𝒪₀.ε (hpt x)).symm)
    (fun x => angle_rot T hN x (𝒪₀.end_ _).end_.hol (𝒪₁.end_ x).end_.hol (m₀ ((along_map hc 𝒜 hl ha hu h h₀).pt x)) (m₁ x)) (l := l) hd hd' (l' := l) ((List.map_congr_left fun x _ => hpt x).trans (List.map_id l)).symm hd hd'
  refine ⟨S, R, n, fun v y => ?_, fun ξ y w => ?_, e3⟩
  · refine (e1 v y).trans ?_
    rw [show (T.isoTo hN j η).φ y = T.ρ η y from T.isoTo_apply hN j η y]
  · refine (e2 ξ y w).trans ?_
    rw [show (T.isoTo hN j η).φ y = T.ρ η y from T.isoTo_apply hN j η y]
    exact congrArg (fun z => cxNear 𝒜 (Φ (u₁ y), Φ (u₀ (T.ρ η y))) ((mapBundle 𝒜 h₀).ev hℓ m (T.ρ η y) ξ z)) (T.isoTo_D hN j η y w)

end Orientation

end SFT
