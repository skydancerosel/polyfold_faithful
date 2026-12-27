import SFT.Orientation.BreakGerm
import SFT.Orientation.ChangeDeriv
import SFT.Orientation.VariationsPar

/-!
# The velocity of a germ of isomorphisms at a glued surface

Sources: H. Hofer, K. Wysocki, E. Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 2.1 (Theorems 2.13 and 2.19); J. Fish, H. Hofer, *Lectures on Polyfold Theory and Symplectic Field Theory*, arXiv 1808.07147, Lecture 10 and Section 18.3.

Let `m_w : (α_{o₀}, j*(ν(w))) → (α'_{o₀'}, j*(ν'(w)))` be the maps of `movedMap`, and `w = θ(t)` a curve with `θ(0) = 0`. The velocity of `t ↦ m_{θ(t)}⁻¹(χ(p))` is a smooth vector field `η` on `α_{o₀}`, also on the necks of `α'_{o₀'}`, because the surfaces are fixed and the changes of the necks are in the complex structures.

* **`exists_movedVelocity`**: `∂̄ η = ½ i (A_{Dν θ'} - χ^* A'_{Dν' θ'})`, with the variations `neckVar` of the two surfaces, and `η = 0` at the points `y_i` which do not move.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SmallDiskStructure FrozenBase LocalFamily

noncomputable section

namespace SFT.Orientation

variable {L : Type} {α : MarkedSurface L} {α' : MarkedSurface L} {F : LocalFamily α} {F' : LocalFamily α'} {o₀ : F.O} {o₀' : F'.O} {χ : (F.surf .exponential o₀).X.Iso (F'.surf .exponential o₀').X} {y : α'.marks → α.X.S}
  (g : PtGerm χ y) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {O : W → F.O} {q : W → α'.marks → α.X.S} {ν : W → F.Npar o₀ × F.𝔡.E} {ν' : W → F'.Npar o₀' × F'.𝔡.E}
  (h : NeckAlong o₀ O ν) (hq : ∀ i, ContMDiffAt 𝓘(ℝ, W) 𝓘(ℝ, E2) ∞ (fun w => q w i) 0) (hq0 : q 0 = y) (h' : NeckAlong o₀' (fun w => g.μ (movT O q w)) ν')

include h hq hq0 h' in
/-- **The velocity of the germ.** `η(p)` is the velocity of `t ↦ m_{θ(t)}⁻¹(χ(p))` at `t = 0`. -/
theorem exists_movedVelocity (hF : IsUniformizing .exponential F) (hF' : IsUniformizing .exponential F') (hy : IsStartPt χ y) (hyd : ∀ i x, y i ∉ F.𝒟.cdisk x 1) (hn : nodalPts (F'.surf .exponential o₀').X = ∅)
    {θ : ℝ → W} {θd : W} (hθ : HasDerivAt θ θd 0) (hθ0 : θ 0 = 0) :
    ∃ η : (F.surf .exponential o₀).X.S → E2, SmoothVectorField η ∧
      IsDbar (F.surf .exponential o₀).X.j η ((Complex.I / 2) • ((neckVar o₀ hF).A (fderiv ℝ ν 0 θd) - (HolEmb.ofDiffeo χ.holo).pullΩ ((neckVar o₀' hF').A (fderiv ℝ ν' 0 θd)))).val ∧
      (∀ p, MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (fun t => movedBack g O q (θ t) (χ.φ p)) 0 ∧ mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (fun t => movedBack g O q (θ t) (χ.φ p)) 0 (1 : ℝ) = η p) ∧
      ∀ i, (∀ᶠ w in 𝓝 (0 : W), q w i = y i) → η (F.𝒟.proj (F.c .exponential o₀) (y i)) = 0 := by
  have : Finite α'.marks := hF'.adm.finite
  obtain ⟨k1, k2, k3⟩ := movedMap_spec g h hq hq0 h' hy hyd
  obtain ⟨b1, b2⟩ := movedBack_spec g h hq hq0 h' hy hyd
  have b2 : ∀ p, ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun z : W × (F'.surf .exponential o₀').X.S => movedBack g O q z.1 z.2) (0, p) := fun p => b2 p (by rw [hn]; exact notMem_empty _)
  have hθt : Tendsto θ (𝓝 0) (𝓝 0) := by simpa only [hθ0] using hθ.continuousAt.tendsto
  -- the inverse maps at `0`
  have b0 : ∀ p, movedBack g O q 0 p = χ.φ.symm p := fun p => by
    have e : movedMap g O q 0 (χ.φ.symm p) = p := (k2 _).trans (χ.φ.apply_symm_apply p)
    exact (congrArg (movedBack g O q 0) e).symm.trans (b1.self_of_nhds.1 _)
  have d1 : HasDerivAt (fun t => ν (θ t)) (fderiv ℝ ν 0 θd) 0 := ((h.smooth.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ) hθ hθ0.symm
  have d2 : HasDerivAt (fun t => ν' (θ t)) (fderiv ℝ ν' 0 θd) 0 := ((h'.smooth.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ) hθ hθ0.symm
  have z1 : ν (θ 0) = 0 := by rw [hθ0, h.zero]
  have z2 : ν' (θ 0) = 0 := by rw [hθ0, h'.zero]
  have hhol : ∀ᶠ w in 𝓝 (0 : W), ∀ p, ∀ u : E2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (movedBack g O q w) p : E2 →L[ℝ] E2) ((neckJ o₀' (ν' w)).J p u) = (neckJ o₀ (ν w)).J (movedBack g O q w p) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (movedBack g O q w) p : E2 →L[ℝ] E2) u) := by
    filter_upwards [k1, b1] with w ⟨⟨Φ, hΦ⟩, _⟩ hw p u
    have e : movedBack g O q w = fun p => Φ.symm.φ p := funext fun p => by
      have e1 : movedMap g O q w (Φ.φ.symm p) = p := (hΦ _).symm.trans (Φ.φ.apply_symm_apply p)
      exact (congrArg (movedBack g O q w) e1).symm.trans (hw.1 _)
    rw [e]
    exact DFunLike.congr_fun (Φ.symm.holo p) u
  obtain ⟨c1, c2⟩ := isDbar_of_variation (X := (F'.surf .exponential o₀').X) (Y := (F.surf .exponential o₀).X) (g := χ.symm.φ) (b := fun t => movedBack g O q (θ t)) (θ := θ) (θd := θd) (j := neckJ o₀') (j' := neckJ o₀) (v := fun t => ν' (θ t)) (v' := fun t => ν (θ t))
    (by rw [z2]; exact smoothJ_neckJ o₀') (by rw [z1]; exact smoothJ_neckJ o₀) d2 d1 (k := (F'.surf .exponential o₀').X.j) (k' := (F.surf .exponential o₀).X.j) (by rw [z2]; exact neckJ_zero o₀') (by rw [z1]; exact neckJ_zero o₀) χ.symm.holo
    (fun p => ⟨fun z => movedBack g O q z.1 z.2, by rw [hθ0]; exact b2 p, Eventually.of_forall fun _ => rfl⟩) hθ (fun p => by rw [hθ0]; exact b0 p) (fun p => hθt.eventually (hhol.mono fun w hw => hw p))
    ((neckVar o₀' hF').A (fderiv ℝ ν' 0 θd)) ((neckVar o₀ hF).A (fderiv ℝ ν 0 θd)) (fun x => by rw [z2]; exact neckVar_val o₀' hF' _ x) (fun x => by rw [z1]; exact neckVar_val o₀ hF _ x)
  have hd : ∀ p, MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (fun t => movedBack g O q (θ t) (χ.φ p)) 0 := fun p =>
    MDifferentiableAt.comp (I' := 𝓘(ℝ, W).prod 𝓘(ℝ, E2)) (0 : ℝ) (g := fun z : W × (F'.surf .exponential o₀').X.S => movedBack g O q z.1 z.2) (f := fun t => (θ t, χ.φ p)) (by rw [hθ0]; exact (b2 _).mdifferentiableAt (by simp))
      (hθ.differentiableAt.mdifferentiableAt.prodMk mdifferentiableAt_const)
  refine ⟨_, c1, c2, fun p => ⟨hd p, rfl⟩, fun i hi => ?_⟩
  -- the points which do not move
  have e1 : (fun t => movedBack g O q (θ t) (χ.φ (F.𝒟.proj (F.c .exponential o₀) (y i)))) =ᶠ[𝓝 0] fun _ => F.𝒟.proj (F.c .exponential o₀) (y i) := by
    filter_upwards [hθt.eventually (k3.and (hi.and b1))] with t ⟨a1, a2, a3⟩
    have e2 := (k2 (F.𝒟.proj (F.c .exponential o₀) (y i))).symm.trans ((congrArg (fun z => movedMap g O q 0 (F.𝒟.proj (F.c .exponential o₀) z)) hi.self_of_nhds).symm.trans (k3.self_of_nhds i))
    have e3 : movedMap g O q (θ t) (F.𝒟.proj (F.c .exponential o₀) (y i)) = _ := (congrArg (fun z => movedMap g O q (θ t) (F.𝒟.proj (F.c .exponential o₀) z)) a2).symm.trans (a1 i)
    exact (congrArg (movedBack g O q (θ t)) (e2.trans e3.symm)).trans (a3.1 _)
  have e2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (fun t => movedBack g O q (θ t) (χ.φ (F.𝒟.proj (F.c .exponential o₀) (y i)))) 0 (0 : ℝ →L[ℝ] E2) := (hasMFDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq e1
  exact congrArg (fun T : ℝ →L[ℝ] E2 => T 1) e2.mfderiv

end SFT.Orientation
