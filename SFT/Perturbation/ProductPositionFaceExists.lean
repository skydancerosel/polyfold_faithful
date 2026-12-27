import SFT.Perturbation.ProductPositionAssembly
import SFT.Perturbation.PartitionIso

/-!
# Compatible charts at a building and at its pieces exist

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 14, §18.3.

* `Building.isLevel_piece`: the pieces of a building have all levels which the building has;
* **`exists_faceSetup_parts`**, `exists_faceSetup`: a `FaceSetup` exists at every smooth object `x`, for partitions of the floors which are invariant under the automorphisms, and for the connected pieces;
* **`exists_faceGerm`**: at every smooth object `x` there is a germ of variations which parametrizes the stratum of `x` with all pieces, and which satisfies the conditions of `PieceVariations` if the building over `x` is holomorphic on its trivial cylinders.
* `exists_faceGerm_parts`: the same for partitions into parts which need not be connected.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter Module TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor StrongBundle MPolyfold
open GWMemoir.Neck
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem.EndBundle Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-- **The pieces of a building have all levels which the building has.** -/
theorem Building.isLevel_piece {α : Building H 3 (δ.δ 0).δ} [α.Partition] {m : ℕ} (h : α.IsLevel δ m) (c : α.floorPieces) : (pieceBuilding le_rfl (δ.δ 0).pos c).IsLevel δ m :=
  (isPart_pieceSet c).isBuilding h (by omega) (δ.δ m).pos

variable {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}

/-- The building at the centre of the system is the building over `x`. -/
theorem FaceSetup.nonempty_isoCenter {x : a.S.A.X.PObj.Level 1} {𝒥 : Type} (F : FaceSetup a x 𝒥) : Nonempty (Building.Iso (bld F.hB) (F.T.bld (a.S.A.X.PObj.levelVal 1 x))) := by
  have key : ∀ p : F.X.O, p = ⟨F.X.center, F.X.center_mem⟩ → Nonempty (Building.Iso (bld F.hB) (F.X.glued p.1 p.2)) := by
    rintro _ rfl
    let ⟨Φ, _⟩ := F.X.exists_isoCenter
    exact ⟨Φ⟩
  exact key _ F.pt_center

/-- **There are compatible charts and trivializations at every smooth object** and at objects over the parts of its building, for partitions of the floors which the automorphisms of the building carry to itself. The parts of the system are the parts of the building at the centre. -/
theorem exists_faceSetup_parts [∀ β : Building H 3 (δ.δ 0).δ, β.Partition] {x : a.S.A.X.PObj.Level 1} (hx : a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet) (hinv : ∀ β : Building H 3 (δ.δ 0).δ, (∃ T : ChartTriv a (a.S.A.X.PObj.levelVal 1 x), Nonempty (Building.Iso β (T.bld (a.S.A.X.PObj.levelVal 1 x)))) → β.InvariantParts) :
    ∃ (𝒥 : Type) (_ : Finite 𝒥) (F : FaceSetup a x 𝒥) (e : 𝒥 ≃ (bld F.hB).floorPieces),
      ∀ b, ∃ g : Building.Iso (bld (F.𝔓.hC b)) ((bld F.hB).piece (e b)), ∀ y, (bld F.hB).pieceIncl (e b) (g.φ.φ y) = F.𝔓.e b y := by
  obtain ⟨T⟩ := ChartTriv.nonempty a (a.S.A.X.PObj.levelVal 1 x)
  have hα := T.rep T.mem
  have hl := T.isLevel_of_smooth T.mem hx
  obtain ⟨I, hI, Y, e, hB, -⟩ := Building.exists_goodData δ (T.bld (a.S.A.X.PObj.levelVal 1 x))
  let f : Building.Iso (bld hB) (T.bld (a.S.A.X.PObj.levelVal 1 x)) := (T.bld (a.S.A.X.PObj.levelVal 1 x)).transportIso le_rfl (δ.δ 0).pos _ e
  have hlB : ∀ m, (bld hB).IsLevel δ m := fun m => f.isLevel (hl m)
  have hInv := hinv (bld hB) ⟨T, ⟨f⟩⟩
  obtain ⟨𝔓, h𝔓⟩ := Building.exists_pieceSystem hB fun f c => by
    obtain ⟨κ, -, hκ⟩ := Building.exists_partsEquiv f (Building.InvariantParts.carries f)
    exact ⟨κ c, hκ c⟩
  choose g hg using h𝔓
  obtain ⟨β, hβ⟩ : ∃ β : ℝ → ℝ, IsCutoff β := ⟨_, isCutoff_stdCutoff⟩
  obtain ⟨N, L, R, D, ρ, 𝔮, hnat, ⟨S₀⟩, harea, hS'⟩ := 𝔓.exists_parts_area hβ
  obtain ⟨S, h1, h2, ⟨K⟩⟩ := S₀.exists_good h𝒞
  choose S' h1' h2' h3' using fun b => (hS' b).some.exists_good h𝒞
  obtain ⟨t⟩ := exists_trivAt (i := (⟨D.chart S, h1, h2, K⟩ : CRChart δ 𝒞)) hα f.symm
  choose y hy using fun b => exists_obj a (bld (𝔓.hC b))
  have h4 : ∀ b, Nonempty (TrivAt a (⟨(𝔮 b).D'.chart (S' b), h1' b, h2' b, (h3' b).some⟩ : CRChart δ 𝒞) (y b)) := fun b => exists_trivAt (i := (⟨(𝔮 b).D'.chart (S' b), h1' b, h2' b, (h3' b).some⟩ : CRChart δ 𝒞)) (hy b) (Building.Iso.refl _)
  have h5 : ∀ b, y b ∈ a.S.A.X.PObj.levelSet 1 := fun b => mem_iInter.1 ((h4 b).some.mem_smoothSet fun m => (g b).isLevel (Building.isLevel_piece (hlB m) b)) 1
  let F : FaceSetup a x (bld hB).floorPieces := {
    I := I, finI := hI, Y := Y, B := _, hB := hB, level := hlB, 𝔓 := 𝔓, N := N, L := L, R := R, D := D, ρ := ρ, nat := hnat, 𝔮 := 𝔮, β := β, hβ := hβ, S := S, area := harea S, full := h1, cond := h2, K := K
    S' := S', full' := h1', cond' := h2', K' := fun b => (h3' b).some, t := t, xb := fun b => a.S.A.X.PObj.levelMk 1 (y b) (h5 b), tb := fun b => (h4 b).some }
  exact ⟨_, inferInstance, F, Equiv.refl _, fun b => ⟨g b, hg b⟩⟩

/-- **There are compatible charts and trivializations at every smooth object** and at objects over the connected pieces of its building. -/
theorem exists_faceSetup {x : a.S.A.X.PObj.Level 1} (hx : a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet) : ∃ (𝒥 : Type) (_ : Finite 𝒥) (F : FaceSetup a x 𝒥), F.HasParts := by
  obtain ⟨𝒥, h𝒥, F, e, h⟩ := exists_faceSetup_parts hx fun β _ => inferInstance
  exact ⟨𝒥, h𝒥, F, F.hasParts_of_isConn fun b => Building.isConn_of_iso_piece (h b).choose⟩

/-- **At every smooth object there is a germ of variations which parametrizes its stratum with all parts**, for partitions of the floors which the automorphisms of the building carry to itself, if the parts of the systems at `x` belong to the partitions of the buildings near `x` (`FaceSetup.HasParts`); it satisfies the conditions of `PieceVariations` if the building over the object is holomorphic on its trivial cylinders. -/
theorem exists_faceGerm_parts [∀ β : Building H 3 (δ.δ 0).δ, β.Partition] (𝒜 : Ambient J Φ) (hO : OntoCylStatement (δ := δ) 𝒜) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) {x : a.S.A.X.PObj.Level 1} (hx : a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet)
    (hinv : ∀ β : Building H 3 (δ.δ 0).δ, (∃ T : ChartTriv a (a.S.A.X.PObj.levelVal 1 x), Nonempty (Building.Iso β (T.bld (a.S.A.X.PObj.levelVal 1 x)))) → β.InvariantParts)
    (hparts : ∀ (𝒥 : Type) (_ : Finite 𝒥) (F : FaceSetup a x 𝒥) (e : 𝒥 ≃ (bld F.hB).floorPieces), (∀ b, ∃ g : Building.Iso (bld (F.𝔓.hC b)) ((bld F.hB).piece (e b)), ∀ y, (bld F.hB).pieceIncl (e b) (g.φ.φ y) = F.𝔓.e b y) → F.HasParts) :
    ∃ (𝒥 : Type) (_ : Fintype 𝒥) (T : ChartTriv a (a.S.A.X.PObj.levelVal 1 x)) (xb : 𝒥 → a.S.A.X.PObj.Level 1) (Tb : ∀ b, ChartTriv a (a.S.A.X.PObj.levelVal 1 (xb b))) (𝔤 : VarGerm a.S.A x xb fun _ : CylPt (T.bld (a.S.A.X.PObj.levelVal 1 x)) => valSp ι),
      IsFaceGerm T xb Tb 𝔤 ∧ ((∀ z, (T.bld (a.S.A.X.PObj.levelVal 1 x)).data.IsTrivialCyl z → (T.bld (a.S.A.X.PObj.levelVal 1 x)).crSection δ z = 0) → PieceVariations T xb Tb 𝒜 𝔤) := by
  obtain ⟨𝒥, h𝒥, F, e, h⟩ := exists_faceSetup_parts hx hinv
  obtain ⟨Λ, U, G, h1, h2⟩ := FaceSetup.exists_pieceVariations 𝒜 hO F (hparts 𝒥 h𝒥 F e h) ha hF
  exact ⟨𝒥, Fintype.ofFinite 𝒥, F.T, F.xb, F.Tb, F.germ G Λ, h1, h2⟩

/-- **At every smooth object there is a germ of variations which parametrizes its stratum with all pieces**; it satisfies the conditions of `PieceVariations` if the building over the object is holomorphic on its trivial cylinders. -/
theorem exists_faceGerm (𝒜 : Ambient J Φ) (hO : OntoCylStatement (δ := δ) 𝒜) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) {x : a.S.A.X.PObj.Level 1} (hx : a.S.A.X.PObj.levelVal 1 x ∈ a.S.A.X.PObj.smoothSet) :
    ∃ (𝒥 : Type) (_ : Fintype 𝒥) (T : ChartTriv a (a.S.A.X.PObj.levelVal 1 x)) (xb : 𝒥 → a.S.A.X.PObj.Level 1) (Tb : ∀ b, ChartTriv a (a.S.A.X.PObj.levelVal 1 (xb b))) (𝔤 : VarGerm a.S.A x xb fun _ : CylPt (T.bld (a.S.A.X.PObj.levelVal 1 x)) => valSp ι),
      IsFaceGerm T xb Tb 𝔤 ∧ ((∀ z, (T.bld (a.S.A.X.PObj.levelVal 1 x)).data.IsTrivialCyl z → (T.bld (a.S.A.X.PObj.levelVal 1 x)).crSection δ z = 0) → PieceVariations T xb Tb 𝒜 𝔤) := by
  obtain ⟨𝒥, h𝒥, F, hP⟩ := exists_faceSetup hx
  obtain ⟨Λ, U, G, h1, h2⟩ := FaceSetup.exists_pieceVariations 𝒜 hO F hP ha hF
  exact ⟨𝒥, Fintype.ofFinite 𝒥, F.T, F.xb, F.Tb, F.germ G Λ, h1, h2⟩

end SFT
