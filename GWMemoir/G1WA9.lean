import GWMemoir.G1WA8
import GWMemoir.TorusEvalMap

/-!
# `P(4,6)` with a parameter: the parameter spaces `ℝⁿ`, a point, a closed manifold, the 2-torus

For Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definition 2.3.4.

## What is formalized (namespace `GWMemoir`)

* `isLocallyRn_rn n`: `ℝⁿ` is locally `ℝⁿ`; for `n = 0` this is a point, which is compact.
* **`isLocallyRn_manifold`**: a manifold without boundary of dimension `n`, as an M-polyfold with
  the constant sc-structure (`manifoldMPolyfold`), is locally sc-diffeomorphic to `ℝⁿ`.
* `G1wT2 = ℝ²/ℤ²`, `g1wPT2`, `isLocallyRn_g1wPT2`: the 2-torus, compact and second countable.
* `g1wPt_summary`, `g1wT2_summary`: the data of `G1WA7` and `G1WA8` for `M` a point (index `0`)
  and for `M = T²` (index `2`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Polyfold Polyfold.MPolyfold Filter

open scoped ContDiff Manifold

noncomputable section

namespace GWMemoir

/-- `ℝⁿ` is locally sc-diffeomorphic to `ℝⁿ`. -/
theorem isLocallyRn_rn (n : ℕ) : IsLocallyRn (rnPolyfold n) n := fun m =>
  ⟨univ, univ, id, id, mem_univ m, isScSmoothMap_id, isScSmoothMap_id, mapsTo_univ _ _,
    mapsTo_univ _ _, fun _ _ => rfl, fun _ _ => rfl⟩

section Manifold

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {X : Type} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (h : X ≃ₜ M)

/-- **A manifold without boundary of dimension `n` is locally sc-diffeomorphic to `ℝⁿ`**, by its
charts followed by a linear isomorphism `F ≅ ℝⁿ`. -/
theorem isLocallyRn_manifold {n : ℕ} (hn : Module.finrank ℝ F = n) :
    IsLocallyRn (manifoldMPolyfold I M h) n := by
  intro m
  let L : F ≃L[ℝ] (Fin n → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by rw [hn]; simp)
  let c := manifoldChart I h (chartAt H (h m))
  have hcc : (manifoldMPolyfold I M h).IsChart c := isChart_manifoldChart_chartAt h m
  let S : Set X := c.source
  let T : Set F := c.toPartialEquiv.target
  let f : X → F := c
  let g : F → X := c.symm
  have hT : IsOpen T := (chartAt H (h m)).isOpen_extend_target (I := I)
  have hLT : IsOpen (L.symm ⁻¹' T) := hT.preimage L.symm.continuous
  have hfc : ContinuousOn f S := c.continuousOn_toFun
  have hgc : ContinuousOn g T := c.continuousOn_invFun
  have hf : ∀ x ∈ S, f x ∈ T := fun _ hx => c.toPartialEquiv.map_source hx
  have hg : ∀ y ∈ T, g y ∈ S := fun _ hy => c.toPartialEquiv.map_target hy
  have hgf : ∀ x ∈ S, g (f x) = x := fun _ hx => c.toPartialEquiv.left_inv hx
  have hfg : ∀ y ∈ T, f (g y) = y := fun _ hy => c.toPartialEquiv.right_inv hy
  have himg : c '' S = T := c.toPartialEquiv.image_source_eq_target
  have e : rnChart n 0 '' (L.symm ⁻¹' T) = L.symm ⁻¹' T := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [rnChart_apply, sub_zero]; exact hw
    · intro hz
      exact ⟨z, hz, sub_zero (z : Fin n → ℝ)⟩
  refine ⟨S, L.symm ⁻¹' T, fun x => L (f x), fun y => g (L.symm y),
    mem_manifoldChart_chartAt_source h m, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine MPolyfold.IsScSmoothOn.of_exists_charts c.isOpen_source
      (L.continuous.comp_continuousOn hfc) fun x hx => ?_
    refine ⟨c, rnChart n 0, S, hcc, isChart_rnChart 0, c.isOpen_source, hx,
      fun y hy => ⟨hy, hy⟩, fun _ _ => mem_univ _, ?_⟩
    rw [himg]
    have k : IsScSmoothRetractMap (ScBanach.const F) univ T (ScBanach.const (Fin n → ℝ)) univ univ
        (fun y => L (f (g y)) - 0) := by
      refine isScSmoothRetractMap_const_of_contDiffOn hT ?_ fun _ _ => mem_univ _
      refine L.contDiff.contDiffOn.congr fun y hy => ?_
      rw [sub_zero, hfg y hy]
    exact k
  · refine MPolyfold.IsScSmoothOn.of_exists_charts hLT
      (hgc.comp L.symm.continuous.continuousOn fun y hy => hy) fun y hy => ?_
    refine ⟨rnChart n 0, c, L.symm ⁻¹' T, isChart_rnChart 0, hcc, hLT, hy,
      fun z hz => ⟨hz, mem_univ _⟩, fun z hz => hg _ hz, ?_⟩
    rw [e]
    have hmaps : ∀ z ∈ L.symm ⁻¹' T, f (g (L.symm (z + 0))) = L.symm z := fun z hz => by
      rw [add_zero, hfg _ hz]
    have k : IsScSmoothRetractMap (ScBanach.const (Fin n → ℝ)) univ (L.symm ⁻¹' T)
        (ScBanach.const F) univ T (fun z => f (g (L.symm (z + 0)))) := by
      refine isScSmoothRetractMap_const_of_contDiffOn hLT
        (L.symm.contDiff.contDiffOn.congr hmaps) fun z hz => ?_
      rw [hmaps z hz]
      exact hz
    exact k
  · intro x hx
    change L.symm (L (f x)) ∈ T
    rw [L.symm_apply_apply]; exact hf x hx
  · exact fun y hy => hg _ hy
  · intro x hx
    rw [L.symm_apply_apply, hgf x hx]
  · intro y hy
    rw [hfg _ hy, L.apply_symm_apply]

end Manifold

/-! ### The 2-torus -/

instance g1wFactT2 : Fact (stdLattice 1).Cocompact := ⟨stdLattice_cocompact 1⟩

/-- **The 2-torus `ℝ²/ℤ²`.** -/
abbrev G1wT2 : Type := TorusQ (stdLattice 1)

instance g1wT2SecondCountable : SecondCountableTopology G1wT2 :=
  inferInstanceAs (SecondCountableTopology (StdE 1 ⧸ (stdLattice 1).Λ))

/-- **The 2-torus as an M-polyfold.** -/
abbrev g1wPT2 : MPolyfold G1wT2 := manifoldMPolyfold 𝓘(ℝ, StdE 1) G1wT2 (Homeomorph.refl _)

theorem isLocallyRn_g1wPT2 : IsLocallyRn g1wPT2 2 :=
  isLocallyRn_manifold _ (by simp)

/-! ### The two cases -/

/-- **`M` a point**: an sc-Fredholm section of index `0` with compact solution set, controlled by
the norm and the whole base, over a base without boundary. -/
theorem g1wPt_summary :
    (∀ x, (g1wAM (rnPolyfold 0)).B.IsIndexAt (g1wFM (rnPolyfold 0)) x 0) ∧
      (g1wFredholmSection (isLocallyRn_rn 0)).1.ControlsCompactness (g1wNorm (rnPolyfold 0))
        univ ∧
      (g1wFredholmSection (isLocallyRn_rn 0)).1.HasCompactSolutionSet ∧
      (g1wBundle (rnPolyfold 0)).polyfold.boundary = ∅ :=
  ⟨isIndexAt_g1wFM (isLocallyRn_rn 0), controlsCompactness_g1wNorm _,
    hasCompactSolutionSet_g1wFredholmSection _, g1wBundle_boundary_eq_empty (isLocallyRn_rn 0)⟩

/-- **`M = T²`**: an sc-Fredholm section of index `2` with compact solution set, controlled by the
norm and the whole base, over a base without boundary. -/
theorem g1wT2_summary :
    (∀ x, (g1wAM g1wPT2).B.IsIndexAt (g1wFM g1wPT2) x 2) ∧
      (g1wFredholmSection isLocallyRn_g1wPT2).1.ControlsCompactness (g1wNorm g1wPT2) univ ∧
      (g1wFredholmSection isLocallyRn_g1wPT2).1.HasCompactSolutionSet ∧
      (g1wBundle g1wPT2).polyfold.boundary = ∅ :=
  ⟨isIndexAt_g1wFM isLocallyRn_g1wPT2, controlsCompactness_g1wNorm _,
    hasCompactSolutionSet_g1wFredholmSection _, g1wBundle_boundary_eq_empty isLocallyRn_g1wPT2⟩

end GWMemoir
