import SFT.Orientation.StructureExchange
import SFT.Orientation.StructureContinuity
import SFT.Orientation.ExchangePath
import SFT.Orientation.GlueExample

/-!
# The orientation of an operator on a surface along a family of complex structures

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8 (the orientations are continuous in the complex structure); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §14.4 and §18.3.

`κ_p` are complex structures on a surface, equal to `j` on a neighbourhood `N` of the punctures and nodal points. `B`, with the term `A`, is the same bundle for all `p`. The operators `D_p` for `κ_p` are considered on the sections and forms for `j`, by the isomorphisms `Shifted.secI` and `Shifted.formI`.

* `Shifted.ex_T_sub`: the change of the loops at the punctures changes the operators by an operator which does not depend on `p`.
* **`Shifted.isOrn_surfOr`**: if the operators are continuous in `p`, the orientations of `D_p` which are obtained from fixed orientations of the ends and the complex orientation are continuous in `p`.
* **`Shifted.isOrn_surfOr_of_smooth`**: this holds for a smooth finite-dimensional family `κ_p` over a contractible open set of parameters.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev
open SFT.Fredholm (SmLoop)

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle

namespace Shifted

variable {X : NodedSurface} {W : EndSystem X} {N : Set X.S} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {ℓ m : ℕ} {hB : B.IsMatched} {hℓ : 2 ≤ ℓ} {𝓕 : B.PunctureFrames A} [DecidableEq W.Γ] [Fintype W.Γ]

attribute [local instance] dec fin

section Diff

variable {κ : AlmostComplexStructure E2 X.S} {B' : (W.withJ κ).EndBundle F} {A' : (X.withJ κ).S → F →L[ℝ] E2 →L[ℝ] F} (a : Shifted κ N B B' A A') (hB' : B'.IsMatched)
  {𝒞 : Cuts 𝓕 hB hℓ m} (h : ∀ x, tsupport (𝒞.χ x).χ ⊆ N ∧ tsupport (𝒞.C x).χ.χ ⊆ N) (hA' : B'.IsZeroOrder A') (hE' : ∀ x ∈ (W.withJ κ).pts, ∃ U, x ∈ U ∧ HasFrame B' A' U)

/-- **The change of the loops** is the same operator for all `κ`. -/
theorem ex_T_sub (hA : B.IsZeroOrder A) (hE : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U) (s : Finset W.Γ) :
    ((a.ex hB' h hA' hE').T s).1 = (a.op hB hB' hℓ hA' hE').1 + ((crF m hB hℓ (𝒞.isZeroOrder hA s) (𝒞.hasFrame hE s)).1 - (crF m hB hℓ hA hE).1) := by
  refine ContinuousLinearMap.ext fun v => BunMap.ev_ext fun y hy w => ?_
  have e1 := (a.term hB' 𝒞 h s).ev_op (m := m) (hB := hB) (hB' := hB') (hℓ := hℓ) (hA' := Cuts.isZeroOrder (W := W.withJ κ) (a.cuts hB' 𝒞 h) hA' s) (hE' := Cuts.hasFrame (W := W.withJ κ) (a.cuts hB' 𝒞 h) hE' s) v hy w
  have e2 := a.ev_op (m := m) (hB := hB) (hB' := hB') (hℓ := hℓ) (hA' := hA') (hE' := hE') v hy w
  refine e1.trans ?_
  simp only [_root_.add_apply, _root_.sub_apply, map_add, map_sub, crF_apply, cr_off _ _ hy]
  rw [e2]; abel

end Diff

variable {Par : Type*} [TopologicalSpace Par] {κ : Par → AlmostComplexStructure E2 X.S} {B' : ∀ p, (W.withJ (κ p)).EndBundle F} {A' : ∀ p, (X.withJ (κ p)).S → F →L[ℝ] E2 →L[ℝ] F} (a : ∀ p, Shifted (κ p) N B (B' p) A (A' p))
  (hB' : ∀ p, (B' p).IsMatched) {hA' : ∀ p, (B' p).IsZeroOrder (A' p)} {hE' : ∀ p, ∀ x ∈ (W.withJ (κ p)).pts, ∃ U, x ∈ U ∧ HasFrame (B' p) (A' p) U}
  (hc : IsCxMatched B) {hc' : ∀ p, IsCxMatched (B' p)} {u : EndOrs 𝓕 m ℓ} {l : List W.Γ}

include hc in
/-- **The orientations of the operators `D_p` are continuous in `p`.** The frames for `κ_p` are the restrictions to `N` of one system `𝓕` of frames, the orientations `u` of the ends and the order `l` of the punctures do not depend on `p`; the cut-off functions `𝒞' p` are arbitrary. -/
theorem isOrn_surfOr [SimplyConnectedSpace Par] [LocallyPathConnectedSpace Par] (hA : B.IsZeroOrder A) (hE : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U) (hT : Continuous fun p => (a p).op (m := m) hB (hB' p) hℓ (hA' p) (hE' p))
    {𝒞' : ∀ p, Cuts ((a p).frames 𝓕) (hB' p) hℓ m} {r : ∀ p, Or (crF m (hB' p) hℓ (hA' p) (hE' p))} (hr : ∀ p, IsSurfOr (W := W.withJ (κ p)) (𝓕 := (a p).frames 𝓕) (𝒞' p) (hc' p) (hA' p) (hE' p) u l (r p)) :
    IsOrn (fun p => (a p).op (m := m) hB (hB' p) hℓ (hA' p) (hE' p)) fun p => conjOr ((a p).secI hB (hB' p) (hℓ.trans (Nat.le_succ ℓ)) m).symm ((a p).formI hℓ m).symm (conjOp_spec _ _ _) (r p) := by
  obtain ⟨p₀⟩ : Nonempty Par := inferInstance
  obtain ⟨𝒞, h⟩ := (a p₀).exists_cuts (𝓕 := 𝓕) (hB := hB) (hℓ := hℓ) (m := m)
  have hTs : ∀ s, Continuous fun p => ((a p).ex (hB' p) h (hA' p) (hE' p)).T s := fun s => by
    refine continuous_induced_rng.2 ?_
    refine ((continuous_subtype_val.comp hT).add (continuous_const (y := (crF m hB hℓ (𝒞.isZeroOrder hA s) (𝒞.hasFrame hE s)).1 - (crF m hB hℓ hA hE).1))).congr fun p => ?_
    exact ((a p).ex_T_sub (hB' p) h (hA' p) (hE' p) hA hE s).symm
  have key := EndExchange.isOrn_glued (D := fun p => (a p).ex (hB' p) h (hA' p) (hE' p)) ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, hTs, fun _ => continuous_const, fun _ => continuous_const⟩ (𝔬 := fun p => (a p).start (hB' p) h (hA' p) (hE' p) hc (hc' p) u)
    (isOrn_cplxOr (hTs ∅) (secJ_sq hc _) (formJ_sq hc hℓ) fun p => (a p).isCompactOperator_J (hB' p) h (hA' p) (hE' p) hc (hc' p)) (fun i => isOrn_const _) (fun i => isOrn_const _) (fun p => (a p).glued_of_isSurfOr (hB' p) h (hA' p) (hE' p) hc (hc' p) u (hr p))
  have k := IsOrn.tr (hTs Finset.univ) hT (fun p => ((a p).cpt_ex (hB' p) h (hA' p) (hE' p)).symm) key
  refine (congrArg (IsOrn _) (funext fun p => ?_)).mp k
  exact (tr_trans _ _ (Cpt.refl _) _).trans (tr_self _ _)

end Shifted

namespace Shifted

variable {X : NodedSurface} {W : EndSystem X} {N : Set X.S} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {ℓ m : ℕ} {hB : B.IsMatched} {hℓ : 2 ≤ ℓ} {𝓕 : B.PunctureFrames A} [DecidableEq W.Γ] [Fintype W.Γ]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {κ : P → AlmostComplexStructure E2 X.S} {V : Set P}
  {B' : ∀ p : V, (W.withJ (κ p)).EndBundle F} {A' : ∀ p : V, (X.withJ (κ p)).S → F →L[ℝ] E2 →L[ℝ] F} (a : ∀ p : V, Shifted (κ p) N B (B' p) A (A' p))
  (hB' : ∀ p, (B' p).IsMatched) {hA' : ∀ p, (B' p).IsZeroOrder (A' p)} {hE' : ∀ p : V, ∀ x ∈ (W.withJ (κ p)).pts, ∃ U, x ∈ U ∧ HasFrame (B' p) (A' p) U}
  (hc : IsCxMatched B) {hc' : ∀ p, IsCxMatched (B' p)} {u : EndOrs 𝓕 m ℓ} {l : List W.Γ}

attribute [local instance] dec fin

omit [DecidableEq W.Γ] [Fintype W.Γ] in
/-- **For a smooth family of complex structures the operators are continuous** for the operator norm. -/
theorem continuous_op (hV : IsOpen V) (hs : ∀ p ∈ V, SmoothJ κ p) : Continuous fun p => (a p).op (m := m) hB (hB' p) hℓ (hA' p) (hE' p) := by
  by_cases hne : Nonempty V
  · obtain ⟨p₀⟩ := hne
    refine continuous_induced_rng.2 (continuous_shiftedOp (hB := hB) (hℓ := hℓ) (m := m) (κ := κ) (A := A) (N := N) (T := fun p => ((a p).op (m := m) hB (hB' p) hℓ (hA' p) (hE' p)).1) (fun p v y hy w => (a p).ev_op v hy w) hV hs (fun p hp => (a ⟨p, hp⟩).inj) (a p₀).isOpen (a p₀).sub fun p hp => (a ⟨p, hp⟩).eq)
  · exact continuous_iff_continuousAt.2 fun p => (hne ⟨p⟩).elim

include hc in
/-- **The orientations are continuous along a smooth finite-dimensional family of complex structures**, over an open set `V` of parameters which is simply connected and locally path connected, for example a ball. -/
theorem isOrn_surfOr_of_smooth [SimplyConnectedSpace V] [LocallyPathConnectedSpace V] (hV : IsOpen V) (hs : ∀ p ∈ V, SmoothJ κ p) (hA : B.IsZeroOrder A) (hE : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U)
    {𝒞' : ∀ p, Cuts ((a p).frames 𝓕) (hB' p) hℓ m} {r : ∀ p, Or (crF m (hB' p) hℓ (hA' p) (hE' p))} (hr : ∀ p : V, IsSurfOr (W := W.withJ (κ p)) (𝓕 := (a p).frames 𝓕) (𝒞' p) (hc' p) (hA' p) (hE' p) u l (r p)) :
    IsOrn (fun p => (a p).op (m := m) hB (hB' p) hℓ (hA' p) (hE' p)) fun p => conjOr ((a p).secI hB (hB' p) (hℓ.trans (Nat.le_succ ℓ)) m).symm ((a p).formI hℓ m).symm (conjOp_spec _ _ _) (r p) :=
  isOrn_surfOr (Par := V) (κ := fun p => κ p) (B' := B') (A' := A') (hA' := hA') (hE' := hE') (hc' := hc') (u := u) (l := l) (𝒞' := 𝒞') (r := r) a hB' hc hA hE (continuous_op (κ := κ) (hA' := hA') (hE' := hE') a hB' hV hs) hr

end Shifted

end SFT.Orientation
