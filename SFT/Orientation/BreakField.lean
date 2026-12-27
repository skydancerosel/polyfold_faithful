import SFT.Orientation.BreakVelocity
import SFT.Orientation.VariationsPieces

/-!
# Vector fields on the pieces, and the velocity of a germ which starts at a surface without nodes

Sources: H. Hofer, K. Wysocki, E. Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 2.1 (Theorems 2.13 and 2.19); J. Fish, H. Hofer, *Lectures on Polyfold Theory and Symplectic Field Theory*, arXiv 1808.07147, Lecture 10 and Section 18.3.

* `exists_field_sigma`: vector fields on the pieces give a vector field on the disjoint union, with the same equation for `∂̄`.
* `pull_neckVar_zero`: for a surface `α` without nodes the variation `(0, v)` of the member `α_0` is the variation `v` of `α`, as a form.
* **`exists_pieceVelocity`**: `exists_movedVelocity` for a germ which starts at the centre of a family of surfaces without nodes, on the surface `α` itself.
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

/-! ## 1. Fields on a disjoint union -/

/-- Vector fields `ξ_c` on the pieces with `∂̄ ξ_c = B_c` give a vector field on the disjoint union. -/
theorem exists_field_sigma {I : Type} [Finite I] {Y : I → NodalSurface 0} (ξ : ∀ c, (Y c).S → E2) (B : ∀ c, Omega01 (Y c).j) (h1 : ∀ c, SmoothVectorField (ξ c)) (h2 : ∀ c, IsDbar (Y c).j (ξ c) (B c).val) :
    ∃ η : (NodedSurface.sigma Y).S → E2, SmoothVectorField η ∧ IsDbar (NodedSurface.sigma Y).j η (DomainVar.sumΩ B).val ∧ ∀ c y, η ⟨c, y⟩ = ξ c y := by
  have hξ : ∀ c, ξ c ∈ Gamma0 ((HolEmb.mkSigma Y c).f ⁻¹' (∅ : Set (NodedSurface.sigma Y).S)) := fun c => ⟨h1 c, fun _ h => h.elim⟩
  choose η hη hη1 hη2 using fun c => (HolEmb.mkSigma Y c).exists_extV (DomainVar.isClosed_range_mkSigma c) (hξ c)
  refine ⟨patchV fun C => η (DomainVar.pieceIdx C), (patchV_mem fun C => hη _).1, isDbar_patch fun C => ?_, fun c y => ?_⟩
  · have : Nonempty (NodedSurface.sigma Y).S := ⟨Quotient.out C⟩
    exact (HolEmb.mkSigma Y (DomainVar.pieceIdx C)).isDbar_ext (X := (NodedSurface.sigma Y).conn) (DomainVar.isClosed_range_mkSigma _) (hη _).1 (hη1 _) (hη2 _) (h2 _)
  · have e : DomainVar.pieceIdx (ConnectedComponents.mk (⟨c, y⟩ : (NodedSurface.sigma Y).S)) = c := DomainVar.pieceIdx_mk _
    have h3 : tf (HolEmb.mkSigma Y c).f y = ContinuousLinearMap.id ℝ E2 := mfderiv_sigmaMk (M := fun c => (Y c).S) c y
    refine (congrArg (fun d => η d (⟨c, y⟩ : (NodedSurface.sigma Y).S)) e).trans ((hη1 c y).trans ?_)
    rw [h3]; rfl

/-! ## 2. The centre of a family of surfaces without nodes -/

section Zero

variable {L : Type} {α : MarkedSurface L} {F : LocalFamily α}

/-- For a surface `α` without nodes the variation `(0, v)` of the member `α_0` is the variation `v` of `α`. -/
theorem pull_neckVar_zero [IsEmpty α.X.nodes] (hF : IsUniformizing .exponential F) {A : F.𝔡.E → Omega01 α.X.j} (hA : ∀ v x, (A v).val x = fderiv ℝ (fun w => (F.𝔡.j w).J x) 0 v) {o : F.O} (h : o = 0) (v : F.𝔡.E) :
    (HolEmb.ofDiffeo (surfZero h).holo).pullΩ (A v) = (neckVar o hF).A (0, v) := by
  refine Omega01.ext fun ζ u => (HolEmb.ofDiffeo (surfZero h).holo).tf_inj ζ ?_
  rw [HolEmb.tf_pullΩ, hA]
  let T : E2 →L[ℝ] E2 := tf (HolEmb.ofDiffeo (surfZero h).holo).f ζ
  let ι : F.𝔡.E →L[ℝ] F.Npar o × F.𝔡.E := ContinuousLinearMap.inr ℝ _ _
  have d1 : HasFDerivAt (fun w => (F.𝔡.j w).J ((surfZero h).φ ζ)) (fderiv ℝ (fun w => (F.𝔡.j w).J ((surfZero h).φ ζ)) 0) 0 := ((SmoothFamilyAt.contDiffAt (F.smoothJ 0) _).differentiableAt (by simp)).hasFDerivAt
  have d2 : HasFDerivAt (fun w => (neckJ o w).J ζ) (fderiv ℝ (fun w => (neckJ o w).J ζ) 0) (ι 0) := by
    rw [map_zero]; exact ((SmoothFamilyAt.contDiffAt (smoothJ_neckJ o) ζ).differentiableAt (by simp)).hasFDerivAt
  have d3 : HasFDerivAt (fun w => (neckJ o (ι w)).J ζ) ((fderiv ℝ (fun w => (neckJ o w).J ζ) 0).comp ι) 0 := d2.comp 0 ι.hasFDerivAt
  have e1 : (fun w => T ((neckJ o (ι w)).J ζ u)) =ᶠ[𝓝 0] fun w => (F.𝔡.j w).J ((surfZero h).φ ζ) (T u) := by
    filter_upwards [eventually_surfZero_iso h] with w ⟨Φ, hΦ⟩
    have e2 : (fun p => Φ.φ p) = fun p => (surfZero h).φ p := funext hΦ
    have e3 := DFunLike.congr_fun (Φ.holo ζ) u
    have e4 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun p => Φ.φ p) ζ : E2 →L[ℝ] E2) = T := by rw [e2]; rfl
    have e5 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun p => Φ.φ p) ζ : E2 →L[ℝ] E2) ((neckJ o (ι w)).J ζ u) = (F.𝔡.j w).J (Φ.φ ζ) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun p => Φ.φ p) ζ : E2 →L[ℝ] E2) u) := e3
    rw [e4, hΦ] at e5
    exact e5
  have k1 := (T.hasFDerivAt.comp (0 : F.𝔡.E) ((ContinuousLinearMap.apply ℝ E2 u).hasFDerivAt.comp (0 : F.𝔡.E) d3))
  have k2 := (ContinuousLinearMap.apply ℝ E2 (T u)).hasFDerivAt.comp (0 : F.𝔡.E) d1
  have k3 := k1.unique (k2.congr_of_eventuallyEq e1)
  have k4 := congrArg (fun S : F.𝔡.E →L[ℝ] E2 => S v) k3
  refine (k4.symm : _ = T ((fderiv ℝ (fun w => (neckJ o w).J ζ) 0 (0, v)) u)).trans ?_
  exact congrArg (fun S : E2 →L[ℝ] E2 => T (S u)) (neckVar_val o hF (0, v) ζ).symm

variable {α' : MarkedSurface L} {F' : LocalFamily α'} {o₀ : F.O} {o₀' : F'.O} {χ : (F.surf .exponential o₀).X.Iso (F'.surf .exponential o₀').X} {y : α'.marks → α.X.S}
  (g : PtGerm χ y) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {O : W → F.O} {q : W → α'.marks → α.X.S} {ν : W → F.Npar o₀ × F.𝔡.E} {ν' : W → F'.Npar o₀' × F'.𝔡.E}
  (h : NeckAlong o₀ O ν) (hq : ∀ i, ContMDiffAt 𝓘(ℝ, W) 𝓘(ℝ, E2) ∞ (fun w => q w i) 0) (hq0 : q 0 = y) (h' : NeckAlong o₀' (fun w => g.μ (movT O q w)) ν')

include h hq hq0 h' in
/-- **The velocity on `α`**, for a germ which starts at the member `α_{o₀}`, `o₀ = 0`, of a family of surfaces without nodes. -/
theorem exists_pieceVelocity [IsEmpty α.X.nodes] (hF : IsUniformizing .exponential F) (hF' : IsUniformizing .exponential F') {A : F.𝔡.E → Omega01 α.X.j} (hA : ∀ v x, (A v).val x = fderiv ℝ (fun w => (F.𝔡.j w).J x) 0 v) (h0 : o₀ = 0)
    (hy : IsStartPt χ y) {θ : ℝ → W} {θd : W} (hθ : HasDerivAt θ θd 0) (hθ0 : θ 0 = 0) :
    ∃ η : α.X.S → E2, SmoothVectorField η ∧
      IsDbar α.X.j η ((Complex.I / 2) • (A (fderiv ℝ ν 0 θd).2 - (HolEmb.ofDiffeo ((surfZero h0).symm.trans χ).holo).pullΩ ((neckVar o₀' hF').A (fderiv ℝ ν' 0 θd)))).val ∧
      (∀ x, MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (fun t => (surfZero h0).φ (movedBack g O q (θ t) (((surfZero h0).symm.trans χ).φ x))) 0 ∧
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (fun t => (surfZero h0).φ (movedBack g O q (θ t) (((surfZero h0).symm.trans χ).φ x))) 0 (1 : ℝ) = η x) ∧
      ∀ i, (∀ᶠ w in 𝓝 (0 : W), q w i = y i) → η (y i) = 0 := by
  have : Finite α'.marks := hF'.adm.finite
  have hyd : ∀ i x, y i ∉ F.𝒟.cdisk x 1 := fun i x => isEmptyElim (nodeOf x)
  have hn : nodalPts (F'.surf .exponential o₀').X = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
    obtain ⟨e, he⟩ := nodeOf ⟨p, hp⟩
    rw [← χ.nodes] at he
    obtain ⟨e', he', -⟩ := he
    rw [← (surfZero h0).symm.nodes] at he'
    obtain ⟨e'', he'', -⟩ := he'
    exact isEmptyElim (⟨e'', he''⟩ : α.X.nodes)
  obtain ⟨η, c1, c2, c3, c4⟩ := exists_movedVelocity g h hq hq0 h' hF hF' hy hyd hn hθ hθ0
  let s := surfZero h0
  let e := HolEmb.ofDiffeo (g := s.φ.symm) (IsHolDiffeo.symm s.holo)
  have hsp : ∀ p : α.X.S, s.φ.symm p = F.𝒟.proj (F.c .exponential o₀) p := fun p => by subst h0; rfl
  have hN0 : (fderiv ℝ ν 0 θd).1 = 0 := Subtype.ext (funext fun e => isEmptyElim e)
  refine ⟨e.pullV η, (e.pullV_mem (Z := ∅) (Z' := ∅) (mapsTo_empty _ _) ⟨c1, fun _ h => h.elim⟩).1, ?_, fun x => ?_, fun i hi => ?_⟩
  · have k1 := e.isDbar_pull c1 c2
    refine (congrArg (fun B : Omega01 α.X.j => IsDbar α.X.j (e.pullV η) B.val) ?_).mp k1
    rw [map_smul, map_sub]
    refine congrArg _ (congrArg₂ _ ?_ ?_)
    · have e1 : fderiv ℝ ν 0 θd = (0, (fderiv ℝ ν 0 θd).2) := Prod.ext hN0 rfl
      rw [e1, ← pull_neckVar_zero hF hA h0, ← HolEmb.pullΩ_comp]
      refine Omega01.ext fun x u => ?_
      refine ((HolEmb.ofDiffeo s.holo).comp e).tf_inj x ?_
      rw [HolEmb.tf_pullΩ]
      have e2 : ((HolEmb.ofDiffeo s.holo).comp e).f = id := funext fun x => s.φ.apply_symm_apply x
      have e3 : tf ((HolEmb.ofDiffeo s.holo).comp e).f x = ContinuousLinearMap.id ℝ E2 := by rw [e2]; exact mfderiv_id
      rw [e3]
      exact congrArg (fun z => (A (fderiv ℝ ν 0 θd).2).val z u) (congrFun e2 x)
    · rw [← HolEmb.pullΩ_comp]; exact HolEmb.pullΩ_congr (fun _ => rfl) _
  · obtain ⟨a1, a2⟩ := c3 (s.φ.symm x)
    have b1 : movedBack g O q (θ 0) (χ.φ (s.φ.symm x)) = s.φ.symm x := by
      obtain ⟨-, k2, -⟩ := movedMap_spec g h hq hq0 h' hy hyd
      obtain ⟨b1, -⟩ := movedBack_spec g h hq hq0 h' hy hyd
      rw [hθ0]
      exact (congrArg (movedBack g O q 0) (k2 _)).symm.trans (b1.self_of_nhds.1 _)
    have b2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) s.φ (movedBack g O q (θ 0) (χ.φ (s.φ.symm x))) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) s.φ (movedBack g O q (θ 0) (χ.φ (s.φ.symm x)))) := ((s.φ.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt
    have b3 := b2.comp (0 : ℝ) a1.hasMFDerivAt
    refine ⟨b3.mdifferentiableAt, (congrArg (fun T : ℝ →L[ℝ] E2 => T 1) b3.mfderiv).trans ?_⟩
    change (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) s.φ (movedBack g O q (θ 0) (χ.φ (s.φ.symm x))) : E2 →L[ℝ] E2) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (fun t => movedBack g O q (θ t) (χ.φ (s.φ.symm x))) 0 (1 : ℝ)) = _
    rw [b1]
    exact congrArg (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) s.φ (s.φ.symm x) : E2 →L[ℝ] E2) a2
  · change tf e.g (e.f (y i)) (η (s.φ.symm (y i))) = 0
    rw [hsp, c4 i hi, map_zero]

end Zero

end SFT.Orientation
