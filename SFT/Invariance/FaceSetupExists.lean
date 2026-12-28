import SFT.Invariance.FloorGermPath

/-!
# Charts and a path at a joined building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14 and 18; HWZ, *Polyfold and Fredholm Theory* (2021), Section 6.6.

* **`exists_faceSetup_floors`**: at every smooth object there are charts whose parts are the floors of the building at the centre (`FaceSetup.HasParts` for the partition into floors);
* **`exists_faceSetup_join`**: over a building joined from two buildings of height one without trivial cylinders there are such charts with exactly two parts, a domain `U` for the germs of variations, a path in `U` which opens the nodes of the floors, and maps `Λ_z` which determine the forms on the trivial cylinders.
The floors may be disconnected and may have nodes, and the matching may be empty.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.MPolyfold Polyfold.StrongRetr
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ}

/-- **Charts whose parts are the floors** exist at every smooth object. -/
theorem exists_faceSetup_floors {x : R.S.A.X.PObj.Level 1} (hsm : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) :
    letI _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
    ∃ (𝒥 : Type) (_ : Fintype 𝒥) (F : FaceSetup R x 𝒥), F.HasParts := by
  let _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
  obtain ⟨𝒥, h𝒥, F, e, he⟩ := exists_faceSetup_parts hsm fun β _ => invariantParts_floor β
  refine ⟨𝒥, Fintype.ofFinite 𝒥, F, fun p hp hr ha _ b => F.exists_floorPart hp hr e (fun b => ?_) ha b⟩
  obtain ⟨g, hg⟩ := he b
  have h3 : range ((bld F.hB).pieceIncl (e b)) = pieceSet (e b) := (bld F.hB).dom.range_incl _
  refine Eq.trans ?_ h3
  rw [← g.φ.surjective.range_comp]
  exact congrArg range (funext fun y => (hg y).symm)

/-- **Charts and a path at a joined building.** Let the building over the smooth object `x` be joined by `M` from `v` (below) and `u` (above), two buildings of height one without trivial cylinders; they may be disconnected and may have nodes, and `M` may be empty. Then there are charts whose parts are the floors, with exactly two parts `bv` on the lower and `bu` on the upper floor; a domain `U` for the germs of variations and a path `γ` in `U` which opens the nodes of the floors; and maps `Λ_z` which vanish on the forms that are `0` on the trivial cylinders, and which determine the forms there. The building over `x` is joined by `M` also for the chart `F.T`. -/
theorem exists_faceSetup_join (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hs : IsSection R.S.A.P R.F) {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (nv : ∀ z, ¬ v.data.IsTrivialCyl z) (nu : ∀ z, ¬ u.data.IsTrivialCyl z) (M : PMatching v u)
    {x : R.S.A.X.PObj.Level 1} (hsm : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (f : Nonempty (Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (T.bld (R.S.A.X.PObj.levelVal 1 x)))) :
    letI _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
    ∃ (𝒥 : Type) (_ : Fintype 𝒥) (F : FaceSetup R x 𝒥) (U : Set (F.X.Var 0)) (_ : F.GermDom U) (_ : F.X.OpenPath U) (N : ℕ) (Λ : CylPt (F.T.bld (R.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (Fin N → ℝ)) (bv bu : 𝒥),
      F.HasParts ∧ F.CylInj Λ ∧ F.VanishCond Λ ∧ F.CylHol ∧ F.B.top = 1 ∧ (F.𝔓.i bv).1 = 0 ∧ (F.𝔓.i bu).1 = 1 ∧ bu ≠ bv ∧ (∀ b, b = bu ∨ b = bv) ∧
        Nonempty (Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (F.T.bld (R.S.A.X.PObj.levelVal 1 x))) := by
  let _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
  obtain ⟨N, Φ, hΦ⟩ := HasProperEmbedding.exists_emb (E := E) (Q := Q)
  obtain ⟨𝒜⟩ := SFT.Fredholm.exists_ambient J (hΦ.linearEquiv_comp (EuclideanSpace.equiv (Fin N) ℝ))
  obtain ⟨𝒥, h𝒥, F, hP⟩ := exists_faceSetup_floors hsm
  obtain ⟨U, G, -⟩ := F.exists_germDom univ_mem
  obtain ⟨γ⟩ := nonempty_openPath F.smooth_v₀ G.isOpen G.zero_mem
  obtain ⟨Λ, h1, h2, -⟩ := F.exists_pieceVariations_inj 𝒜 (ontoCylStatement (𝒜 := 𝒜)) hP hR hs
  obtain ⟨f⟩ := f
  obtain ⟨g⟩ := buildingClass_eq.1 ((buildingClass_bld T T.mem).trans (buildingClass_bld F.T F.T.mem).symm)
  have f' : Nonempty (Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (F.T.bld (R.S.A.X.PObj.levelVal 1 x))) := ⟨f.trans g⟩
  obtain ⟨h3, h4, bv, bu, h5, h6, h7⟩ := FaceSetup.exists_floors_of_join G hv hu nv nu M hP f'
  exact ⟨𝒥, h𝒥, F, U, G, γ, N, Λ, bv, bu, hP, h2, h1, h4, h3, h5, h6, fun h => by rw [h, h5] at h6; exact zero_ne_one h6, h7, f'⟩

end SFT
