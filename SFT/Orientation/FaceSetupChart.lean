import SFT.Invariance.FaceSetupExists
import SFT.Orientation.GermChart

/-!
# One system of charts at a joined building, with the loops at the base points

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14 and 18; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

`exists_faceSetup_join` gives charts at a joined building whose parts are the floors, together with a path. Here the parametrizations of the orbits begin in addition at given base points, so that the data of `GermChart` exist for the same charts.

* **`FaceSetup.hasParts_of_pieces`**: if the parts of the charts are the floors of the building at the centre, then they are the floors of the buildings near it;
* **`FaceSetup.exists_join_data`**: the domain, the path, the maps `Λ_z` and the two parts, for every such system of charts;
* **`exists_faceSetup_join_loops`**: `exists_faceSetup_join` with parametrizations which begin at the base points;
* **`IsFloorGerm.exists_setup_path_germChart`**: one system of charts with all these data and with the data of `GermChart`, for floors without nodes.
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

open SFT.Orientation NodedSurface Polyfold.SBLocalization ChartData Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ}

/-- **The parts are the floors near the centre**, if they are the floors at the centre. -/
theorem FaceSetup.hasParts_of_pieces {x : R.S.A.X.PObj.Level 1} {𝒥 : Type} (F : FaceSetup R x 𝒥) : letI _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
    ∀ e : 𝒥 ≃ (bld F.hB).floorPieces, (∀ b, ∃ g : Building.Iso (bld (F.𝔓.hC b)) ((bld F.hB).piece (e b)), ∀ y, (bld F.hB).pieceIncl (e b) (g.φ.φ y) = F.𝔓.e b y) → F.HasParts := by
  let _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
  intro e he p hp hr ha _ b
  refine F.exists_floorPart hp hr e (fun b => ?_) ha b
  obtain ⟨g, hg⟩ := he b
  have h3 : range ((bld F.hB).pieceIncl (e b)) = pieceSet (e b) := (bld F.hB).dom.range_incl _
  refine Eq.trans ?_ h3
  rw [← g.φ.surjective.range_comp]
  exact congrArg range (funext fun y => (hg y).symm)

/-- **The data at a joined building, for a given system of charts whose parts are the floors**: a domain for the germs of variations, a path which opens the nodes of the floors, maps `Λ_z`, and the two parts. -/
theorem FaceSetup.exists_join_data (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hs : IsSection R.S.A.P R.F) {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (nv : ∀ z, ¬ v.data.IsTrivialCyl z) (nu : ∀ z, ¬ u.data.IsTrivialCyl z) (M : PMatching v u)
    {x : R.S.A.X.PObj.Level 1} {𝒥 : Type} [Fintype 𝒥] (F : FaceSetup R x 𝒥) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (f : Nonempty (Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (T.bld (R.S.A.X.PObj.levelVal 1 x)))) :
    letI _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
    F.HasParts → ∃ (U : Set (F.X.Var 0)) (_ : F.GermDom U) (_ : F.X.OpenPath U) (N : ℕ) (Λ : CylPt (F.T.bld (R.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (Fin N → ℝ)) (bv bu : 𝒥),
      F.CylInj Λ ∧ F.VanishCond Λ ∧ F.CylHol ∧ F.B.top = 1 ∧ (F.𝔓.i bv).1 = 0 ∧ (F.𝔓.i bu).1 = 1 ∧ bu ≠ bv ∧ (∀ b, b = bu ∨ b = bv) ∧
        Nonempty (Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (F.T.bld (R.S.A.X.PObj.levelVal 1 x))) := by
  let _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
  intro hP
  obtain ⟨N, Φ, hΦ⟩ := HasProperEmbedding.exists_emb (E := E) (Q := Q)
  obtain ⟨𝒜⟩ := SFT.Fredholm.exists_ambient J (hΦ.linearEquiv_comp (EuclideanSpace.equiv (Fin N) ℝ))
  obtain ⟨U, G, -⟩ := F.exists_germDom univ_mem
  obtain ⟨γ⟩ := nonempty_openPath F.smooth_v₀ G.isOpen G.zero_mem
  obtain ⟨Λ, h1, h2, -⟩ := F.exists_pieceVariations_inj 𝒜 (ontoCylStatement (𝒜 := 𝒜)) hP hR hs
  obtain ⟨f⟩ := f
  obtain ⟨g⟩ := buildingClass_eq.1 ((buildingClass_bld T T.mem).trans (buildingClass_bld F.T F.T.mem).symm)
  have f' : Nonempty (Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (F.T.bld (R.S.A.X.PObj.levelVal 1 x))) := ⟨f.trans g⟩
  obtain ⟨h3, h4, bv, bu, h5, h6, h7⟩ := FaceSetup.exists_floors_of_join G hv hu nv nu M hP f'
  exact ⟨U, G, γ, N, Λ, bv, bu, h2, h1, h4, h3, h5, h6, fun h => by rw [h, h5] at h6; exact zero_ne_one h6, h7, f'⟩

/-- **Charts and a path at a joined building, with the loops at the base points.** This is `exists_faceSetup_join`; in addition the parametrization of every orbit in the chart begins at the base point `bp P`. -/
theorem exists_faceSetup_join_loops (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hs : IsSection R.S.A.P R.F) {bp : orbits H → Q} (hb : IsBase H bp) {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (nv : ∀ z, ¬ v.data.IsTrivialCyl z)
    (nu : ∀ z, ¬ u.data.IsTrivialCyl z) (M : PMatching v u) {x : R.S.A.X.PObj.Level 1} (hsm : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (f : Nonempty (Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (T.bld (R.S.A.X.PObj.levelVal 1 x)))) :
    letI _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
    ∃ (𝒥 : Type) (_ : Fintype 𝒥) (F : FaceSetup R x 𝒥) (e : 𝒥 ≃ (bld F.hB).floorPieces) (U : Set (F.X.Var 0)) (_ : F.GermDom U) (_ : F.X.OpenPath U) (N : ℕ) (Λ : CylPt (F.T.bld (R.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (Fin N → ℝ)) (bv bu : 𝒥),
      (∀ z P, F.T.i.X.B.orbit z = some P → F.T.i.X.L.γ z 0 = bp P) ∧ (∀ b, ∃ g : Building.Iso (bld (F.𝔓.hC b)) ((bld F.hB).piece (e b)), ∀ y, (bld F.hB).pieceIncl (e b) (g.φ.φ y) = F.𝔓.e b y) ∧
      F.HasParts ∧ F.CylInj Λ ∧ F.VanishCond Λ ∧ F.CylHol ∧ F.B.top = 1 ∧ (F.𝔓.i bv).1 = 0 ∧ (F.𝔓.i bu).1 = 1 ∧ bu ≠ bv ∧ (∀ b, b = bu ∨ b = bv) ∧
        Nonempty (Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (F.T.bld (R.S.A.X.PObj.levelVal 1 x))) := by
  let _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
  obtain ⟨𝒥, h𝒥, F, e, h1, h2⟩ := exists_faceSetup_loops hb hsm fun β _ => invariantParts_floor β
  have := Fintype.ofFinite 𝒥
  have hP := F.hasParts_of_pieces e h2
  obtain ⟨U, G, γ, N, Λ, bv, bu, h⟩ := F.exists_join_data hR hs hv hu nv nu M T f hP
  exact ⟨𝒥, this, F, e, U, G, γ, N, Λ, bv, bu, h1, h2, hP, h⟩

/-- **One system of charts with all data**, at a floor germ whose floors have no nodes: the parts are the floors, there are a domain, a path and maps `Λ_z`, and the data of `GermChart` exist for the chart `F.T`, for the given decorations `d`, `d'` of the floors. -/
theorem IsFloorGerm.exists_setup_path_germChart (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hs : IsSection R.S.A.P R.F) {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u} {x : R.S.A.X.PObj.Level 1}
    {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {𝒥' : Type} {xb : 𝒥' → R.S.A.X.PObj.Level 1} {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))} {Y : Type} {G : Y → ScBanach} {𝔤 : VarGerm R.S.A x xb G} {bv' bu' : 𝒥'} (hg : IsFloorGerm hv hu M T Tb 𝔤 bv' bu')
    (nv : v.IsSmoothFloor) (nu : u.IsSmoothFloor) {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q} (hb : 𝔉.IsBased bp) {d : Deco bp v} {d' : Deco bp u} (hd : Fits M d d') (hsm : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) :
    letI _P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
    ∃ (𝒥 : Type) (_ : Fintype 𝒥) (F : FaceSetup R x 𝒥) (e : 𝒥 ≃ (bld F.hB).floorPieces) (U : Set (F.X.Var 0)) (_ : F.GermDom U) (_ : F.X.OpenPath U) (N : ℕ) (Λ : CylPt (F.T.bld (R.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (Fin N → ℝ)) (bv bu : 𝒥),
      Nonempty (GermChart F.T 𝔉 hv hu M d d') ∧ (∀ b, ∃ g : Building.Iso (bld (F.𝔓.hC b)) ((bld F.hB).piece (e b)), ∀ y, (bld F.hB).pieceIncl (e b) (g.φ.φ y) = F.𝔓.e b y) ∧
      F.HasParts ∧ F.CylInj Λ ∧ F.VanishCond Λ ∧ F.CylHol ∧ F.B.top = 1 ∧ (F.𝔓.i bv).1 = 0 ∧ (F.𝔓.i bu).1 = 1 ∧ bu ≠ bv ∧ (∀ b, b = bu ∨ b = bv) ∧
        Nonempty (Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (F.T.bld (R.S.A.X.PObj.levelVal 1 x))) := by
  have hb' : IsBase H bp := by
    obtain rfl : 𝔉.basePoint = bp := funext hb
    exact 𝔉.isBase_basePoint
  obtain ⟨𝒥, h𝒥, F, e, U, G, γ, N, Λ, bv, bu, h1, h⟩ := exists_faceSetup_join_loops hR hs hb' hv hu hg.nv hg.nu M hsm T hg.iso
  exact ⟨𝒥, h𝒥, F, e, U, G, γ, N, Λ, bv, bu, hg.nonempty_germChart_setup nv nu hb hd hsm F h1, h⟩

end SFT
