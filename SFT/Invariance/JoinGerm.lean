import SFT.Invariance.FloorBranches
import SFT.Invariance.FloorJoin
import SFT.Invariance.FloorGermShift
import SFT.Invariance.MarkedGermValue

/-!
# The germ of variations at a joined building

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13, 14 and 18.

Two buildings `v` (below) and `u` (above) with one floor are joined along a partial matching. At an object over the joined building there is a germ of variations whose two parts are the floors (`IsFloorGerm`). No orientation occurs.

* **`PieceVariations.connPieces`**, **`IsFaceGerm.connPieces`**: if the parts of a germ, in any partition of the floors, are connected, then they are the connected pieces;
* `exists_floorGerm`: the germ whose parts are the floors, without a perturbation, at every smooth object over the joined building; here the floors need not be connected;
* **`ConsistentPerturbation.exists_floorGerm`**: this germ at two rigid curves of a consistent perturbation, with the connected pieces as parts;
* **`MarkedPerturbation.hasFloorGerm_upp`**, **`MarkedPerturbation.hasFloorGerm_low`**: the germ at a rigid curve below a rigid block, and at a rigid block below a rigid curve, for every partial matching, the empty one included; along it the perturbation is the product over the floors, and the marked sphere has the same value in the building and in the block (`HasFloorGerm`).

A rigid curve or a rigid block with one floor has no trivial cylinders: a rigid curve is connected, and no connected part of a building with a marked sphere has the invariant of a trivial cylinder (`Building.IsMarked`). The trivial cylinders over the unmatched ends belong to the joined building only.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

variable {R : CRRep δ}

/-! ## 1. Connected parts -/

/-- All buildings of a trivialization are connected if one of them is. -/
theorem _root_.SFT.ChartTriv.isConn_bld {x : R.S.A.Obj} (T : ChartTriv R x) {y : R.S.A.Obj} (h : (T.bld y).cls.IsConn) (y' : R.S.A.Obj) : (T.bld y').cls.IsConn := by
  have h1 : (T.bld y).cls.1 = (bld T.i.X.hB).cls.1 := ChartData.type_glued _
  have h2 : (T.bld y').cls.1 = (bld T.i.X.hB).cls.1 := ChartData.type_glued _
  rw [BClass.IsConn, h2, ← h1]
  exact h

/-- **A connected part of a partition is a connected piece**, with the same restriction of the forms. The part may be a floor with trivial cylinders beside it: these belong to no part. -/
theorem RestrictsTo.exists_connPiece (P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition) {x x' : R.S.A.Obj} {T : ChartTriv R x} {T' : ChartTriv R x'} {y y' : R.S.A.Obj} {Rel : R.S.A.W → R.S.A.W → Prop} (hc : (T'.bld y').cls.IsConn) (c : (P (T.bld y)).idx)
    (h : letI := P; RestrictsTo T T' y y' c Rel) :
    letI Q : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => connPartition β
    ∃ c' : (connPartition (T.bld y)).idx, (connPartition (T.bld y)).set c' = (P (T.bld y)).set c ∧ (T.bld y).data.floor ((connPartition (T.bld y)).base c') = (T.bld y).data.floor ((P (T.bld y)).base c) ∧ RestrictsTo T T' y y' c' Rel := by
  obtain ⟨f, hf⟩ := h
  have key : ∀ (W : Set (T.bld y).dom.S) (l : ℕ) (hp : (T.bld y).data.IsPart W l l) (f : ((T.bld y).restrict le_rfl (δ.δ 0).pos hp).Iso (T'.bld y')),
      (∀ w : R.S.A.P ⁻¹' {y}, ∃ w' : R.S.A.P ⁻¹' {y'}, Rel w w' ∧ T'.form y' w' = f.act 0 (partForm hp (T.form y w))) →
      letI Q : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => connPartition β
      ∃ c' : (connPartition (T.bld y)).idx, (connPartition (T.bld y)).set c' = W ∧ (T.bld y).data.floor ((connPartition (T.bld y)).base c') = l ∧ RestrictsTo T T' y y' c' Rel := by
    intro W l hp f hf
    have h1 : ((T.bld y).restrict le_rfl (δ.δ 0).pos hp).cls.IsConn := by
      have h2 := Building.cls_iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt
      rw [← h2]; exact hc
    letI Q : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => connPartition β
    obtain ⟨c', rfl, rfl⟩ := exists_floorPiece hp h1
    exact ⟨c', rfl, rfl, f, hf⟩
  exact key _ _ _ f hf

set_option maxHeartbeats 2000000 in
/-- **Variations with connected parts are variations with the connected pieces.** If `𝔤` varies `x` together with the parts of its floors in a partition `P`, and the buildings over the `x_b` are connected, then the parts are the connected pieces. -/
theorem PieceVariations.connPieces (P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition) {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} {𝒜 : Ambient J Φ} {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {𝒥 : Type} {xb : 𝒥 → R.S.A.X.PObj.Level 1}
    {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))} {𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι} (hc : ∀ b, ((Tb b).bld (R.S.A.X.PObj.levelVal 1 (xb b))).cls.IsConn) (𝔓 : letI := P; PieceVariations T xb Tb 𝒜 𝔤) :
    letI Q : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => connPartition β
    PieceVariations T xb Tb 𝒜 𝔤 := by
  have k_mem_V := 𝔓.mem_V
  have k_mem_Vb := 𝔓.mem_Vb
  have k_degIndex := 𝔓.degIndex
  have k_value := 𝔓.value
  have k_value_zero := 𝔓.value_zero
  have k_onto_pieces := 𝔓.onto_pieces
  have k_onto_cyl := 𝔓.onto_cyl
  have h1 := 𝔓.piece
  have h2 := 𝔓.cover
  letI Q : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => connPartition β
  exact
    { mem_V := k_mem_V
      mem_Vb := k_mem_Vb
      degIndex := k_degIndex
      piece := fun b u hu => by
        obtain ⟨c, hr⟩ := h1 b u hu
        obtain ⟨c', -, -, h'⟩ := RestrictsTo.exists_connPiece P ((Tb b).isConn_bld (hc b) _) c hr
        exact ⟨c', h'⟩
      cover := fun c => by
        have hx : ¬ (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.IsTrivialCyl ((connPartition _).base c) := (connPartition _).not_cyl ((connPartition _).base_mem c)
        obtain ⟨c₁, hc₁⟩ := (P (T.bld (R.S.A.X.PObj.levelVal 1 x))).exists_mem hx
        obtain ⟨b, hr⟩ := h2 c₁
        obtain ⟨c', e, -, h'⟩ := RestrictsTo.exists_connPiece P (hc b) c₁ hr
        have h3 : c' = c := by
          by_contra hne
          exact disjoint_left.1 ((connPartition _).disjoint hne) (e.symm ▸ hc₁) ((connPartition _).base_mem c)
        subst h3
        exact ⟨b, h'⟩
      value := k_value
      value_zero := k_value_zero
      onto_pieces := k_onto_pieces
      onto_cyl := k_onto_cyl }

set_option maxHeartbeats 2000000 in
/-- **The connected pieces along the whole stratum**: the same for the property `IsFaceGerm`. -/
theorem IsFaceGerm.connPieces (P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition) {ι : Type} [Fintype ι] {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {𝒥 : Type} {xb : 𝒥 → R.S.A.X.PObj.Level 1}
    {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))} {𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι} (hc : ∀ b, ((Tb b).bld (R.S.A.X.PObj.levelVal 1 (xb b))).cls.IsConn) (h : letI := P; IsFaceGerm T xb Tb 𝔤) :
    letI Q : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => connPartition β
    IsFaceGerm T xb Tb 𝔤 := by
  have k_onto := h.onto_face
  obtain ⟨fl, h1⟩ := h.pieces_floor
  letI Q : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => connPartition β
  refine ⟨k_onto, fl, fun u hu => ?_⟩
  obtain ⟨e, h2, h3⟩ := h1 u hu
  choose κ k1 k2 k3 using fun b => RestrictsTo.exists_connPiece P ((Tb b).isConn_bld (hc b) _) (e b) (h3 b)
  have hb : Bijective κ := by
    refine ⟨fun b b' hbb => e.injective ?_, fun c => ?_⟩
    · by_contra hne
      exact disjoint_left.1 ((P (T.bld (𝔤.pt u))).disjoint hne) ((P (T.bld (𝔤.pt u))).base_mem (e b)) ((k1 b').subset (hbb ▸ (k1 b).symm.subset ((P (T.bld (𝔤.pt u))).base_mem (e b))))
    · have hx : ¬ (T.bld (𝔤.pt u)).data.IsTrivialCyl ((connPartition _).base c) := (connPartition _).not_cyl ((connPartition _).base_mem c)
      obtain ⟨c₁, hc₁⟩ := (P (T.bld (𝔤.pt u))).exists_mem hx
      obtain ⟨b, rfl⟩ := e.surjective c₁
      refine ⟨b, ?_⟩
      by_contra hne
      exact disjoint_left.1 ((connPartition _).disjoint hne) ((k1 b).symm.subset hc₁) ((connPartition _).base_mem c)
  exact ⟨Equiv.ofBijective κ hb, fun b => (k2 b).trans (h2 b), k3⟩

/-! ## 2. The germ without a perturbation -/

set_option maxHeartbeats 4000000 in
/-- A germ whose parts `bv`, `bu` are the floors `0` and `1` of the varied buildings satisfies `IsFloorGerm`. -/
theorem PieceVariations.isFloorGerm {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} {𝒜 : Ambient J Φ} {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u) (nv : ∀ z, ¬ v.data.IsTrivialCyl z) (nu : ∀ z, ¬ u.data.IsTrivialCyl z)
    {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) {𝒥 : Type} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {xb : 𝒥 → R.S.A.X.PObj.Level 1} {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))}
    {𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι} {bv bu : 𝒥} (hne : bv ≠ bu) (hall : ∀ b, b = bv ∨ b = bu) (hxv : R.g (R.S.A.X.PObj.levelVal 1 (xb bv)) = buildingClass δ v) (hxu : R.g (R.S.A.X.PObj.levelVal 1 (xb bu)) = buildingClass δ u) :
    letI P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
    PieceVariations T xb Tb 𝒜 𝔤 →
      (∀ u ∈ 𝔤.U, (∃ c : (T.bld (𝔤.pt u)).floorPieces, pieceFloor c = 0 ∧ RestrictsTo T (Tb bv) (𝔤.pt u) (𝔤.ptb bv u) c fun w w' => ((𝔤.cb bv) w').2 = 𝔤.n bv u (𝔤.c w).2) ∧
        ∃ c : (T.bld (𝔤.pt u)).floorPieces, pieceFloor c = 1 ∧ RestrictsTo T (Tb bu) (𝔤.pt u) (𝔤.ptb bu u) c fun w w' => ((𝔤.cb bu) w').2 = 𝔤.n bu u (𝔤.c w).2) → IsFloorGerm hv hu M T Tb 𝔤 bv bu := by
  letI P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
  intro 𝔓 hfl
  exact
    { nv := nv
      nu := nu
      ne := hne.symm
      all := fun b => (hall b).symm
      iso := buildingClass_eq.1 (hx.symm.trans (class_bld T))
      isov := buildingClass_eq.1 (hxv.symm.trans (class_bld (Tb bv)))
      isou := buildingClass_eq.1 (hxu.symm.trans (class_bld (Tb bu)))
      low := by
        filter_upwards [𝔤.isOpen.mem_nhds 𝔤.zero_mem] with w hw
        obtain ⟨⟨c, h1, h2⟩, -⟩ := hfl w hw
        exact restrictsToFloor_of_restrictsTo c h1 h2
      upp := by
        filter_upwards [𝔤.isOpen.mem_nhds 𝔤.zero_mem] with w hw
        obtain ⟨-, c, h1, h2⟩ := hfl w hw
        exact restrictsToFloor_of_restrictsTo c h1 h2
      value := by
        filter_upwards [𝔤.isOpen.mem_nhds 𝔤.zero_mem] with w hw
        exact 𝔓.value w hw }

set_option maxHeartbeats 4000000 in
/-- **At every smooth object over a joined building there is a germ of variations whose parts are the floors.** No perturbation occurs: `v` and `u` have one floor and no trivial cylinders, and `M` is any partial matching. -/
theorem exists_floorGerm (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hs : IsSection R.S.A.P R.F) {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u)
    (nv : ∀ z, ¬ v.data.IsTrivialCyl z) (nu : ∀ z, ¬ u.data.IsTrivialCyl z) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) (hsm : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) :
    letI P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
    ∃ (𝒥 : Type) (_ : Fintype 𝒥) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (xb : 𝒥 → R.S.A.X.PObj.Level 1) (Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))) (𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι)
      (bv bu : 𝒥), IsFaceGerm T xb Tb 𝔤 ∧ PieceVariations T xb Tb 𝒜 𝔤 ∧ IsFloorGerm hv hu M T Tb 𝔤 bv bu := by
  letI P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
  obtain ⟨𝒥, h𝒥, T, xb, Tb, 𝔤, e, hface, 𝔓, -, hxb, hfl⟩ := exists_faceGerm_floor hR hs 𝒜 (stdCyl_join hv hu nv nu M).cylHolomorphic hx hsm
  obtain ⟨bv, hbv⟩ := e.surjective (⟨0, Nat.succ_pos _⟩ : Fin (1 + 1))
  obtain ⟨bu, hbu⟩ := e.surjective (⟨1, Nat.lt_succ_self _⟩ : Fin (1 + 1))
  have hv0 : (e bv).1 = 0 := congrArg Fin.val hbv
  have hu1 : (e bu).1 = 1 := congrArg Fin.val hbu
  have hne : bv ≠ bu := fun h5 => by rw [h5, hu1] at hv0; exact one_ne_zero hv0
  have hall : ∀ b, b = bv ∨ b = bu := fun b => by
    have h5 : (e b).1 < 2 := (e b).2
    rcases (show (e b).1 = 0 ∨ (e b).1 = 1 by omega) with h6 | h6
    · exact Or.inl (e.injective (Fin.ext (h6.trans hv0.symm)))
    · exact Or.inr (e.injective (Fin.ext (h6.trans hu1.symm)))
  have hcl : ∀ (i j : ℕ) (hi : i ≤ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.top) (hj : j ≤ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.top), i = j →
      buildingClass δ ((join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).floorBlock hi) = buildingClass δ ((join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).floorBlock hj) := by
    rintro i j hi hj rfl; rfl
  refine ⟨𝒥, h𝒥, T, xb, Tb, 𝔤, bv, bu, hface, 𝔓, PieceVariations.isFloorGerm hv hu M nv nu hx hne hall ?_ ?_ 𝔓 fun w hw => ?_⟩
  · exact (hxb bv).trans ((hcl _ 0 _ (Nat.zero_le _) hv0).trans (buildingClass_eq.2 (floorBlock_join_low hv hu M nv)))
  · exact (hxb bu).trans ((hcl _ 1 _ le_rfl hu1).trans (buildingClass_eq.2 (floorBlock_join_upp hv hu M nu)))
  · obtain ⟨e', h2, h3, -⟩ := hfl w hw
    exact ⟨⟨e' bv, (h2 bv).trans hv0, h3 bv⟩, e' bu, (h2 bu).trans hu1, h3 bu⟩

set_option maxHeartbeats 4000000 in
/-- **The germ at two rigid curves** of a consistent perturbation, joined along a partial matching which is not empty, at every object `x` over the joined building. Both curves are connected, so the parts of the germ are the connected pieces of the joined building which are not trivial cylinders, and also the parts of its floors which are not trivial cylinders. Trivial cylinders may occur at the ends which are not matched. -/
theorem ConsistentPerturbation.exists_floorGerm {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} (h : ConsistentPerturbation R 𝒰 Λ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hadd : IndexAdditive R)
    {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u) (hM : M.dom.Nonempty) (rv : IsRigid R 𝒰 Λ v) (ru : IsRigid R 𝒰 Λ u)
    {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) :
    ∃ (𝒥 : Type) (_ : Fintype 𝒥) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (xb : 𝒥 → R.S.A.X.PObj.Level 1) (Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))) (𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι)
      (bv bu : 𝒥), IsFaceGerm T xb Tb 𝔤 ∧ PieceVariations T xb Tb 𝒜 𝔤 ∧ IsFloorGerm hv hu M T Tb 𝔤 bv bu := by
  obtain ⟨𝒥, h𝒥, T, xb, Tb, 𝔤, bv, bu, hface, 𝔓, hg⟩ := SFT.exists_floorGerm hR hF.1.1.1 𝒜 hv hu M (not_isTrivialCyl_of_conn hv rv.2.1) (not_isTrivialCyl_of_conn hu ru.2.1) hx
      (smooth_of_solution h hR hF ((OrientationSigns.isFace_join_iff h hR hF hadd hv hu rv.2.1 ru.2.1 M hM).2 ⟨rv, ru⟩).1.1 hx)
  have hc : ∀ b, ((Tb b).bld (R.S.A.X.PObj.levelVal 1 (xb b))).cls.IsConn := fun b => by
    rcases hg.all b with rfl | rfl
    · rw [Building.cls_iso hg.isou.some le_rfl (δ.δ 0).pos (δ.δ 0).lt]; exact ru.2.1
    · rw [Building.cls_iso hg.isov.some le_rfl (δ.δ 0).pos (δ.δ 0).lt]; exact rv.2.1
  exact ⟨𝒥, h𝒥, T, xb, Tb, 𝔤, bv, bu, IsFaceGerm.connPieces (fun β => β.floorPartition) hc hface, PieceVariations.connPieces (fun β => β.floorPartition) hc 𝔓, hg⟩

/-! ## 3. The germ at a rigid curve and a rigid block -/

namespace MarkedPerturbation

variable {𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)} {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0} {q₀ : Q} (h : MarkedPerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (h₀ : ConsistentPerturbation R 𝒰₀ Λ₀) (h₁ : ConsistentPerturbation R 𝒰₁ Λ₁)
  (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F)

set_option maxHeartbeats 4000000 in
include h h₀ h₁ hR hF in
/-- **The germ at a solution with two floors**, joined from `v` and `u`; `up` says which of the two contains the marked sphere. -/
theorem hasFloorGerm_join {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u) (nv : ∀ z, ¬ v.data.IsTrivialCyl z) (nu : ∀ z, ¬ u.data.IsTrivialCyl z)
    (hα : IsSolutionFor 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) (up : Bool) (hm : (if up then u else v).IsMarked) :
    HasFloorGerm R Λ (blockWeight Λ₀ Λ₁ Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).sphereFloor 0) (blockWeight Λ₀ Λ₁ Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).sphereFloor 1) up hv hu M := by
  classical
  letI P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
  obtain ⟨N, Φ, hΦ⟩ := HasProperEmbedding.exists_emb (E := E) (Q := Q)
  obtain ⟨𝒜⟩ := SFT.Fredholm.exists_ambient J (hΦ.linearEquiv_comp (EuclideanSpace.equiv (Fin N) ℝ))
  obtain ⟨x, T₀, ⟨f₀⟩⟩ := h.exists_triv hR hF hα
  have hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) := (class_bld T₀).trans (buildingClass_eq.2 ⟨f₀.symm⟩)
  have hαm := h.isMarked hα
  have hcyl := ((h.solution_iff _ hαm (h.ncard_mark_eq hα)).1 hα).1
  obtain ⟨𝒥, h𝒥, T, xb, Tb, 𝔤, bv, bu, hne, hall, -, 𝔓, hdg, hxv, hxu, hfl, hcls, ⟨Λb, hΛv, hΛu, hprod, hsupp⟩, -⟩ := h.exists_branch_product_join h₀ h₁ hR hF 𝒜 hv hu M nv nu hα hx
  have hg : IsFloorGerm hv hu M T Tb 𝔤 bv bu := PieceVariations.isFloorGerm hv hu M nv nu hx hne hall hxv hxu 𝔓 hfl
  have hmark : ∀ (b : 𝒥) (s : ℕ), R.g (R.S.A.X.PObj.levelVal 1 (xb b)) ∈ markedSet δ → (∀ w ∈ 𝔤.U, ∃ y, (T.bld (𝔤.pt w)).data.floor y = s) → (∀ w ∈ 𝔤.U, ∀ hs : s ≤ (T.bld (𝔤.pt w)).data.top, R.g (𝔤.ptb b w) = buildingClass δ ((T.bld (𝔤.pt w)).floorBlock hs)) →
      ∀ {k : ℕ} (Ψ : Q → EuclideanSpace ℝ (Fin k)), ∀ᶠ w in 𝓝 (0 : 𝔤.V 0), markVal R Ψ (𝔤.pt w) = markVal R Ψ (𝔤.ptb b w) := fun b s hb h1 h2 _ Ψ =>
    markVal_eq_part 𝔤 b s (hx ▸ mem_markedSet.2 hαm) hb (eventually_floor T 𝔤 b s h1 h2) Ψ
  refine ⟨x, T, 𝒥, h𝒥, xb, Tb, _, _, 𝔓.toPartGerm hR hF.1.1.1, Λb, bv, bu, hg, ?_, hΛv, hΛu⟩
  exact
    { iso := hg.iso
      ne := hg.ne
      all := hg.all
      product := hprod
      supports := hsupp 𝔓
      onto := 𝔓.onto hR hF.1.1.1 (T.isLevel_of_smooth T.mem (h.mem_smoothSet hR hF hα hx)) (hcyl.iso hg.iso.some)
      deriv := hdg
      value := by
        cases up
        · exact hmark bv 0 (hxv ▸ mem_markedSet.2 hm) (fun w hw => let ⟨⟨_, h1, _⟩, _⟩ := hfl w hw; ⟨_, h1⟩) fun w hw _ => (hcls w hw).1
        · exact hmark bu 1 (hxu ▸ mem_markedSet.2 hm) (fun w hw => let ⟨_, _, h1, _⟩ := hfl w hw; ⟨_, h1⟩) fun w hw => (hcls w hw).2 }

include h h₀ h₁ hR in
/-- **The germ at a rigid curve below a rigid block**, for every partial matching. -/
theorem hasFloorGerm_upp (hn : 2 ≤ n) {v β : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : β.data.top = 0) (M : PMatching v β) (rv : IsRigid R 𝒰₀ Λ₀ v) (rβ : IsRigidBlock R 𝒰 Λ q₀ β) : HasFloorGerm R Λ Λ₀ Λ true hv hu M := by
  have nv := not_isTrivialCyl_of_conn hv rv.2.1
  have nu := h.not_isTrivialCyl_of_top rβ.1 hu
  have hs := (isMarked_join_upp hv hu nv nu M (h.isMarked rβ.1) (BuildingData.sphereMark_eq_empty rv.2.2)).2
  have h2 := h.hasFloorGerm_join h₀ h₁ hR (isTameFredholm_rep hn hR).1 hv hu M nv nu (h.isBlockFace_join_upp hn hR hv hu rv rβ M).1 true (h.isMarked rβ.1)
  rwa [hs, blockWeight_self, blockWeight_lt one_pos] at h2

include h h₀ h₁ hR in
/-- **The germ at a rigid block below a rigid curve**, for every partial matching. -/
theorem hasFloorGerm_low (hn : 2 ≤ n) {β u : Building H 3 (δ.δ 0).δ} (hv : β.data.top = 0) (hu : u.data.top = 0) (M : PMatching β u) (rβ : IsRigidBlock R 𝒰 Λ q₀ β) (ru : IsRigid R 𝒰₁ Λ₁ u) : HasFloorGerm R Λ Λ Λ₁ false hv hu M := by
  have nv := h.not_isTrivialCyl_of_top rβ.1 hv
  have nu := not_isTrivialCyl_of_conn hu ru.2.1
  have hs := (isMarked_join_low hv hu nv nu M (h.isMarked rβ.1) (BuildingData.sphereMark_eq_empty ru.2.2)).2
  have h2 := h.hasFloorGerm_join h₀ h₁ hR (isTameFredholm_rep hn hR).1 hv hu M nv nu (h.isBlockFace_join_low hn hR hv hu ru rβ M).1 false (h.isMarked rβ.1)
  rwa [hs, blockWeight_self, blockWeight_gt one_pos] at h2

end MarkedPerturbation

end SFT
