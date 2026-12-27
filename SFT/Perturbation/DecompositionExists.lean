import SFT.Perturbation.DecompositionMain
import SFT.Perturbation.DecompositionPieceIso
import SFT.Building.RestrictTransition
import SFT.Building.PartTransitionNat
import SFT.Building.GivenFamilies
import SFT.Building.PlaneExample

/-!
# Charts with the data of the pieces

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 12 and 13.

* `PieceModel`: a piece of a floor, on a surface `⨆ Y'`, with neighbourhoods of its punctures and nodal points such that the glued data are buildings, if the discs lie in them.
* **`exists_pieceInput`**: for charts with natural families and sufficiently small discs the data `PieceInput` exist, for the pieces of the floors which are not trivial cylinders.
* **`exists_fullChart_pieceInput`**: every building is the centre of a full chart with these data, and the families are those of its pieces (`PieceInput.IsPieces`).
* `exists_fullChart_parts`: the same for every partition of the floors into parts (`Building.Partition`); the chart does not depend on the partition.
* **`exists_chart_hasPieceMaps`**: every building is the centre of a chart for which the pieces exist (`HasPieceMaps`).
* `exists_hasPieceMaps_plane`: the plane in the ellipsoid, with one free puncture.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily ChartData Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-! ## 1. The pieces of one building -/

/-- A building with one floor has no interface pairs. -/
theorem isEmpty_iface_of_top {X : NodedSurface} {C : BuildingData H X} {k : ℕ} {δ₁ : OrbitsStar H → ℝ} (hC : C.IsBuilding k δ₁) (h : C.top = 0) : IsEmpty {z : X.S × X.S // C.IsIface z.1 z.2} := ⟨fun ⟨⟨a, b⟩, _, h3⟩ => by
  have h1 := hC.floor_le a
  have h2 := hC.floor_le b
  simp only at h3
  omega⟩

variable {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)}

/-- The parts of the floors of a building: the unions of components, closed under the nodes, which belong to one floor and contain not only trivial cylinders. -/
abbrev PartIdx (hB : B.IsBuilding 3 (δ.δ 0).δ) : Type := {t : Set (bld hB).dom.S × ℕ // B.IsPart t.1 t.2 t.2}

/-- There are only finitely many parts. -/
theorem finite_partIdx (hB : B.IsBuilding 3 (δ.δ 0).δ) : Finite (PartIdx hB) := by
  let S := (bld hB).dom.S
  have hloc : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace E2 _
  have hfin : Finite (ConnectedComponents S) := by
    have : DiscreteTopology (ConnectedComponents S) := inferInstance
    exact finite_of_compact_of_discrete
  refine Finite.of_injective (fun t : PartIdx hB => {κ : ConnectedComponents S | ∃ x ∈ t.1.1, (x : ConnectedComponents S) = κ}) fun t t' h => ?_
  have key : ∀ (t : PartIdx hB) (x : S), (∃ y ∈ t.1.1, (y : ConnectedComponents S) = x) ↔ x ∈ t.1.1 := fun t x =>
    ⟨fun ⟨y, hy, h⟩ => t.2.clopen.connectedComponent_subset hy (ConnectedComponents.coe_eq_coe.1 h ▸ mem_connectedComponent), fun hx => ⟨x, hx, rfl⟩⟩
  have h1 : t.1.1 = t'.1.1 := by
    ext x
    rw [← key t, ← key t']
    exact Set.ext_iff.1 h (x : ConnectedComponents S)
  refine Subtype.ext (Prod.ext h1 ?_)
  obtain ⟨x, hx, h2, -⟩ := t.2.nontrivial _ le_rfl le_rfl
  exact h2.symm.trans (le_antisymm (t'.2.floor_le x (h1 ▸ hx)) (t'.2.floor_ge x (h1 ▸ hx)))

/-- **A part of a floor on a surface `⨆ Y'`**, embedded in the surface of `B`, with neighbourhoods `V z` such that the glued data are buildings for discs in `V z`. -/
structure PieceModel (hB : B.IsBuilding 3 (δ.δ 0).δ) (c : PartIdx hB) : Type 1 where
  I' : Type
  fin : Fintype I'
  Y' : I' → NodalSurface 0
  C : BuildingData H (NodedSurface.sigma Y')
  hC : C.IsBuilding 3 (δ.δ 0).δ
  e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S
  hR : C.IsRestr B e
  top : C.top = 0
  same : ∀ y y', C.IsIface y y' → (e y).1 = (e y').1
  range_e : range e = c.1.1
  /-- the building on `⨆ Y'` is isomorphic to the part, and `e` is the inclusion of the part -/
  iso : ∃ g : Building.Iso ((bld hB).restrict le_rfl (δ.δ 0).pos c.2) (bld hC), ∀ y, (bld hB).dom.incl c.2.clopen (g.φ.symm.φ y) = e y
  V : (NodedSurface.sigma Y').S → Set (NodedSurface.sigma Y').S
  hV : ∀ z, V z ∈ 𝓝 z
  good : ∀ {P F : Set (NodedSurface.sigma Y').S} (𝓕 : BuildingFamily C P F) (_ : ∀ z ∈ C.punct ∪ (NodedSurface.sigma Y').nodalPts, (𝓕.𝔅.chart z).symm '' closedBall 0 1 ⊆ V z)
    {N : ℕ} (L : BaseLoops C N) (_ : TargetProj L) {β : ℝ → ℝ} (_ : IsCutoff β) {v₀ : (ZSp δ hC N) 0} (_ : IsCenter 𝓕.𝔅 L v₀),
    ∀ᶠ p in 𝓝 (𝓕.pZero N hC v₀), (∀ m, 0 ≤ p.1.1 m) →
      (∀ q ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p.1), q ∉ C.punct → (glueAt β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1 q).2 ∈ range L.emb) → (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).IsBuilding 3 (δ.δ 0).δ

theorem nonempty_pieceModel [CompactSpace Q] (hB : B.IsBuilding 3 (δ.δ 0).δ) (c : PartIdx hB) : Nonempty (PieceModel hB c) := by
  have hp := c.2
  obtain ⟨I₁, hI, Y₁, φ, h1, h2, h3⟩ := exists_sigma_part hB hp
  obtain ⟨V, hV, hg⟩ := exists_isBuilding_values h1
  refine ⟨⟨I₁, hI, Y₁, _, h1, _, h2, Nat.sub_self _, h3, ?_, ⟨(Building.Iso.ofRel (α := bld h1) (β := (bld hB).restrict le_rfl (δ.δ 0).pos c.2) φ (BuildingData.Rel.refl _)).symm, fun _ => rfl⟩, V, hV, hg⟩⟩
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact (φ.φ z).2
  · intro hx
    obtain ⟨z, hz⟩ := φ.surjective ⟨x, hx⟩
    exact ⟨z, congrArg ((NodedSurface.sigma Y).incl hp.clopen) hz⟩

/-- The chosen models. -/
def pieceModel [CompactSpace Q] (hB : B.IsBuilding 3 (δ.δ 0).δ) (c : PartIdx hB) : PieceModel hB c := (nonempty_pieceModel hB c).some

attribute [instance] PieceModel.fin

/-- The neighbourhoods of the points of `B` which belong to the neighbourhoods on all parts of the floors. -/
def pieceNhd [CompactSpace Q] (hB : B.IsBuilding 3 (δ.δ 0).δ) (z : (NodedSurface.sigma Y).S) : Set (NodedSurface.sigma Y).S :=
  ⋂ c : PartIdx hB, {x | ∀ y, (pieceModel hB c).e y = z → x ∈ (pieceModel hB c).e '' (pieceModel hB c).V y}

theorem pieceNhd_mem [CompactSpace Q] (hB : B.IsBuilding 3 (δ.δ 0).δ) (z : (NodedSurface.sigma Y).S) : pieceNhd hB z ∈ 𝓝 z := by
  have := finite_partIdx hB
  refine iInter_mem.2 fun c => ?_
  by_cases h : ∃ y, (pieceModel hB c).e y = z
  · obtain ⟨y, rfl⟩ := h
    filter_upwards [(pieceModel hB c).hR.emb.emb.isOpenMap.image_mem_nhds ((pieceModel hB c).hV y)] with x hx y' hy'
    obtain rfl := (pieceModel hB c).hR.emb.injective hy'
    exact hx
  · exact Filter.mem_of_superset univ_mem fun x _ y hy => absurd ⟨y, hy⟩ h

/-! ## 2. The data for a chart -/

/-- The projection onto the image of `Q`, for the restricted loops. -/
def targetProj_restr {I' : Type} [Fintype I'] {Y' : I' → NodalSurface 0} {C : BuildingData H (NodedSurface.sigma Y')} {N : ℕ} {L : BaseLoops B N} {L' : BaseLoops C N} (R : TargetProj L) (h : L'.emb = L.emb) : TargetProj L' where
  toFun := R.toFun
  nhd := R.nhd
  smooth := R.smooth
  isOpen_nhd := R.isOpen_nhd
  range_subset := h ▸ R.range_subset
  apply_emb := h ▸ R.apply_emb
  mem_range := h ▸ R.mem_range

/-- **The data of the pieces exist** for charts with natural families and discs in the neighbourhoods `pieceNhd`, with isomorphisms to the pieces of the building. The pieces are the connected pieces, or the parts of another partition of the floors. -/
theorem exists_pieceInput [CompactSpace Q] (X : ChartData δ) [(bld X.hB).Partition] (hX : ∃ ρ, X.𝓕.IsNat ρ) (hdisc : ∀ z ∈ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts, (X.𝓕.𝔅.chart z).symm '' closedBall 0 1 ⊆ pieceNhd X.hB z)
    (hA : X.AreaNear) :
    ∃ 𝔛 : PieceInput X (bld X.hB).floorPieces, 𝔛.IsPieces := by
  obtain ⟨ρ, h𝓕⟩ := hX
  let M := fun c : (bld X.hB).floorPieces => pieceModel X.hB ⟨(pieceSet c, pieceFloor c), isPart_pieceSet c⟩
  have hre : ∀ c, range (M c).e = pieceSet c := fun c => (M c).range_e
  have hme : ∀ (c : (bld X.hB).floorPieces) y, (M c).e y ∈ pieceSet c := fun c y => (hre c).subset ⟨y, rfl⟩
  have ex := fun c => X.exists_restriction h𝓕 (M c).hC (M c).hR (M c).same
  choose 𝔭 𝓕' κ lam h1 h2 h3 h4 h5 h6 h7 using ex
  refine ⟨{
    I' := fun c => (M c).I'
    fin := fun c => (M c).fin
    Y' := fun c => (M c).Y'
    C := fun c => (M c).C
    hC := fun c => (M c).hC
    e := fun c => (M c).e
    hR := fun c => (M c).hR
    hI := fun c => isEmpty_iface_of_top (M c).hC (M c).top
    P' := fun c => (M c).e ⁻¹' X.P
    F' := fun c => (M c).e ⁻¹' ⋃ i, X.A.Υ i
    𝓕' := 𝓕'
    hD := h2
    L' := fun c => X.L.restr X.hL (M c).hR (M c).hC
    hL := fun c => X.L.loopRestr X.hL (M c).hR (M c).hC
    v₁ := fun c => (M c).hR.resZ (M c).hC X.hB (κ c) X.v₀
    h₁ := h5
    β' := fun _ => X.β
    hβ' := fun _ => X.hβ
    lam := fun c => (lam c).restrictScalars ℝ
    hol := ?_
    cover := fun x hx => ?_
    not_cyl := fun c y => ?_
    inj := ?_
    area := hA
    floor := fun c y y' => ?_
    good := fun c => ?_ }, fun c => (M c).iso⟩
  · filter_upwards [eventually_all.2 h6] with v hv c ⟨c', y⟩
    have e1 : Intertwines ((𝓕' c).S.G c' |>.𝔡.j (lam c v c')) ((X.𝓕.S.G ((𝔭 c).κ c')).𝔡.j (v ((𝔭 c).κ c'))) ((𝔭 c).f c').f y :=
      ⟨tf ((𝔭 c).f c').f y, (((𝔭 c).f c').smooth.mdifferentiable (by simp) y).hasMFDerivAt, h7 c v (hv c).1 (hv c).2 c' y⟩
    have e2 := Intertwines.comp (χ := fun p => (⟨(𝔭 c).κ c', p⟩ : (NodedSurface.sigma X.Y).S)) (θ := ((𝔭 c).f c').f) (intertwines_sigmaMk (Z := X.Y) (fun c => (X.𝓕.S.G c).𝔡.j (v c)) ((𝔭 c).κ c') _) e1
    refine intertwines_of_piece (Z := (M c).Y') (k' := fun c' => ((𝓕' c).S.G c').𝔡.j (lam c v c')) (f := (M c).e) (e2.congr (Eventually.of_forall fun p => (𝔭 c).spec c' p))
  · obtain ⟨c, hc⟩ := exists_pieceSet (α := bld X.hB) hx
    exact mem_iUnion.2 ⟨c, (hre c).superset hc⟩
  · exact not_isTrivialCyl_of_mem_pieceSet (α := bld X.hB) (c := c) (hme c y)
  · rintro ⟨c, y⟩ ⟨c', y'⟩ h
    have h : (M c).e y = (M c').e y' := h
    have h8 : c = c' := by
      by_contra hne
      exact Set.disjoint_left.1 (pieceSet_disjoint (α := bld X.hB) hne) (hme c y) (h ▸ hme c' y')
    subst h8
    exact congrArg (Sigma.mk c) ((M c).hR.emb.injective h)
  · exact (floor_of_mem_pieceSet (α := bld X.hB) (hme c y)).trans (floor_of_mem_pieceSet (α := bld X.hB) (hme c y')).symm
  · refine (M c).good (𝓕' c) (fun z hz => ?_) _ (targetProj_restr X.R rfl) X.hβ (h5 c)
    rintro _ ⟨w, hw, rfl⟩
    have hz' : (M c).e z ∈ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts := by
      rcases hz with hz | hz
      · exact Or.inl (((M c).hR.punct z).2 hz)
      · rcases ((M c).hR.special z).2 (Or.inr hz) with ((h | h) | h) | h
        · exact Or.inl (mem_punct_of_free (Or.inl h))
        · exact absurd hz fun hz => Set.disjoint_left.1 (M c).hC.free_nodal (Or.inl (Or.inr (((M c).hR.mark z).1 h))) hz
        · exact Or.inl (mem_punct_of_free (Or.inr h))
        · exact Or.inr h
    have h8 := mem_iInter.1 (hdisc _ hz' ⟨w, hw, (h2 c z hz w hw).symm⟩) ⟨(pieceSet c, pieceFloor c), isPart_pieceSet c⟩ z rfl
    exact ((M c).hR.emb.injective.mem_set_image).1 h8

/-! ## 3. Existence -/

/-- **Every building is the centre of a full chart with the data of the parts**, for every partition of its floors into parts, with isomorphisms to the parts of the building. -/
theorem exists_fullChart_parts [CompactSpace Q] (α : Building H 3 (δ.δ 0).δ) :
    ∃ X : ChartData δ, X.IsFull ∧ Nonempty (Building.Iso (bld X.hB) α) ∧ X.B.top = α.data.top ∧ ∀ [(bld X.hB).Partition], ∃ 𝔛 : PieceInput X (bld X.hB).floorPieces, 𝔛.IsPieces := by
  have area : ∀ {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} (hB : B.IsBuilding 3 (δ.δ 0).δ), _ := fun {I} _ {Y B} hB => exists_integral_model (H := H) (I := I) (Y := Y) (B := B) hB
  obtain ⟨X, -, ⟨f⟩, h2, h3, h4⟩ := Building.exists_nat_chartData_discs δ (fun hB z => pieceNhd hB z ∩ (area hB).choose z) (fun hB z => inter_mem (pieceNhd_mem hB z) ((area hB).choose_spec.1 z)) α isCutoff_stdCutoff
  have hA : X.AreaNear := by
    refine ((area X.hB).choose_spec.2 X.𝓕 (fun z hz => (h4 z hz).trans inter_subset_right) X.L X.R X.hβ X.h₀).mono fun p hp hpO => ?_
    exact hp (ChartData.r_nonneg hpO) (ChartData.mem_O_iff.1 hpO).1.2.2.2.1
  obtain ⟨U, a1, a2, a3, a4, -, -, h5⟩ := X.exists_isFull univ_mem
  exact ⟨X.withU U a1 a2 a3 a4, h5, ⟨f⟩, h2, fun {_} => exists_pieceInput (X.withU U a1 a2 a3 a4) h3 (fun z hz => (h4 z hz).trans inter_subset_left) (hA.withU a1 a2 a3 a4)⟩

/-- **Every building is the centre of a full chart with the data of the pieces**, with isomorphisms to the pieces of the building. -/
theorem exists_fullChart_pieceInput [CompactSpace Q] (α : Building H 3 (δ.δ 0).δ) :
    ∃ X : ChartData δ, X.IsFull ∧ Nonempty (Building.Iso (bld X.hB) α) ∧ X.B.top = α.data.top ∧ ∃ 𝔛 : PieceInput X (bld X.hB).floorPieces, 𝔛.IsPieces :=
  let ⟨X, h1, h2, h3, h4⟩ := exists_fullChart_parts α
  ⟨X, h1, h2, h3, h4⟩

/-- **Every building is the centre of a chart with the data of the pieces.** -/
theorem exists_chart_pieceInput [CompactSpace Q] (α : Building H 3 (δ.δ 0).δ) :
    ∃ X : ChartData δ, Nonempty (Building.Iso (bld X.hB) α) ∧ X.B.top = α.data.top ∧ Nonempty (PieceInput X (bld X.hB).floorPieces) :=
  let ⟨X, _, h1, h2, 𝔛, _⟩ := exists_fullChart_pieceInput α
  ⟨X, h1, h2, ⟨𝔛⟩⟩

/-- **The pieces exist** for a chart at every building. -/
theorem exists_chart_hasPieceMaps [CompactSpace Q] [HasProperEmbedding E Q] [Nonempty Q] (α : Building H 3 (δ.δ 0).δ) :
    ∃ X : ChartData δ, Nonempty (Building.Iso (bld X.hB) α) ∧ ∃ 𝔛 : PieceInput X (bld X.hB).floorPieces, HasPieceMaps stdRho X 𝔛.fam fun b y s => s = 𝔛.e b y := by
  obtain ⟨X, h1, -, ⟨𝔛⟩⟩ := exists_chart_pieceInput α
  exact ⟨X, h1, 𝔛, 𝔛.hasPieceMaps fun _ _ _ => rfl⟩

open Ellipsoid in
/-- **Example**: the plane in the ellipsoid. It has one piece with one free puncture. -/
theorem exists_hasPieceMaps_plane {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) : ∃ (δ : WeightSequence (ellCJ hb)) (X : ChartData δ) (𝔛 : PieceInput X (bld X.hB).floorPieces), Nonempty (bld X.hB).floorPieces ∧ (X.B.neg ∪ X.B.pos).Nonempty ∧
    HasPieceMaps stdRho X 𝔛.fam fun b y s => s = 𝔛.e b y := by
  have hn := Ellipsoid.isNondegenerate_ell hb hirr
  obtain ⟨δ⟩ := exists_weightSequence (ellCJ hb) hn
  let α : Building (ellSH hb) 3 (δ.δ 0).δ := ⟨spheres Unit, planeData hb, isBuilding_plane hb le_rfl (fun o => ((δ.δ 0).pos o).le) (δ.δ 0).lt⟩
  have : Nonempty S3 := ⟨plane 0⟩
  obtain ⟨X, ⟨f⟩, 𝔛, h⟩ := exists_chart_hasPieceMaps α
  have hp : sp () zeroS ∈ α.data.pos := rfl
  rw [← f.pos] at hp
  obtain ⟨x, hx, -⟩ := hp
  have hx' : x ∈ X.B.neg ∪ X.B.pos := Or.inr hx
  have hc : ¬ X.B.IsTrivialCyl x := fun h => not_isTrivialCyl_plane hb (f.φ.φ x) ((Building.isTrivialCyl_iso f x).2 h)
  obtain ⟨c, -⟩ := exists_pieceSet (α := bld X.hB) hc
  exact ⟨δ, X, 𝔛, ⟨c⟩, ⟨x, hx'⟩, h⟩

end SFT.Perturbation
