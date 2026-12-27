import SFT.Orientation.CentreOp
import SFT.Orientation.CentreMarker
import SFT.Orientation.FloorSurfOr
import SFT.Orientation.ProductKernel
import SFT.Lift.ModelDeco
import SFT.Perturbation.EndBlindSectionsTriv
import SFT.SectionIndex.BuildingIndex
import SFT.Building.FilledClassical

/-!
# The orientation `o (x, d)` at an object whose building has one floor and no nodes

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4 and Lecture 11.1; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; HWZ, *Polyfold and Fredholm Theory* (2021), Section 12.5.

`a` is a representative of `∂̄_J̃`, `x` a smooth object, `d` a decoration of the building at `x`: an order of the negative and of the positive punctures, and an asymptotic marker at each of them. Let the building at `x` have one floor and no nodes. In a chart
centred at `x` the operator of the floor has the orientation `floorSurfOr`: the punctures are taken in the order of `d`, the positive ones first, with coordinates for which the markers of `d` are the positive real axes. The isomorphism `floorIso` carries it to the
variables of the chart, where the operator differs from the derivative of the section by a compact operator. This gives an orientation of `DET (f, x)`.

* `oneFloorOr`: the orientation `+ ∂_a` of the space of the levels of one floor;
* `ChartData.chartOp`, **`ChartData.chartOr`**: the orientation in the variables of the chart; `isCompactOperator_chartOp`;
* `Building.Deco.ends`: the list of all punctures, the positive ones first;
* **`CentreSetup`**: all choices in a chart centred at `x`; **`CentreSetup.or`**: the orientation of `DET (f, x)`;
* **`CentreSetup.exists_setup`**: for every decoration at every smooth object of this kind the choices exist;
* **`IsCentreOr`**: the relation between `d` and the orientations at `x`; `exists_isCentreOr`; **`centreOrx`**: the orientation `o (x, d)`.

The uniqueness of `o` in `IsCentreOr` is not proved here.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT StrongBundle MPolyfold
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

/-! ## 1. The levels of one floor -/

/-- One floor. -/
@[reducible] def uniqueFloor (N : ℕ) [IsEmpty (Fin N)] : Unique (Fin (N + 1)) := ⟨⟨0⟩, fun i => Fin.ext (by
  have h : N = 0 := by by_contra h; exact IsEmpty.false (⟨0, Nat.pos_of_ne_zero h⟩ : Fin N)
  have := i.2; change i.1 = 0; omega)⟩

/-- **The orientation `+ ∂_a`** of the space of the levels of one floor. -/
def oneFloorOr (N : ℕ) [IsEmpty (Fin N)] : Or (Orientation.zK (Fin (N + 1) → ℝ)) :=
  letI := uniqueFloor N
  conjOr (ContinuousLinearEquiv.funUnique (Fin (N + 1)) ℝ ℝ).symm (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) lineK

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

/-! ## 2. The orientation in the variables of a chart -/

namespace ChartData

/-- The punctures of a chart have a decidable equality. -/
@[reducible] def decEnds (X : ChartData δ) : DecidableEq (endSystem δ X.hB).Γ := Classical.decEq _

attribute [local instance] decEnds

section Chart

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} [Fintype (endSystem δ X.hB).Γ] [IsEmpty (Fin X.B.top)] [IsEmpty (FloorNode X.B)]
  {D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u} {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] (c : ConstraintCut ((X.pointCon 𝒜).conV 𝒜 h D₀ (le_refl 2) 0 X.𝓕.DefPar) X₁)

/-- The operator of the floor in the variables of the chart. -/
def chartOp (ho : HasOrbitEnds (endSystem δ X.hB) J X.B.a X.B.u) (hD : CutVanishes D₀ X.condPts) : FredholmOp ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 (le_refl 2)) 0) :=
  conjOp (floorIso c hD).symm (ContinuousLinearEquiv.refl ℝ _) (floorOp c ho)

theorem chartOp_val (ho : HasOrbitEnds (endSystem δ X.hB) J X.B.a X.B.u) (hD : CutVanishes D₀ X.condPts) : (chartOp c ho hD).1 = (floorOp c ho).1 ∘L (floorIso c hD : (KSrc X 𝒜 h) 0 →L[ℝ] CutKer c) := rfl

/-- **The orientation of the operator of the floor in the variables of the chart**, for data `𝒪` at the punctures and an order `l` of the punctures. -/
def chartOr (hD : CutVanishes D₀ X.condPts) {𝒪 : OrbitData (endSystem δ X.hB) J X.B.a X.B.u} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} (hU : 𝒪.Uses 𝔉 0) {l : List (endSystem δ X.hB).Γ} (hl : l.Nodup) (hl' : ∀ x, x ∈ l) :
    Or (chartOp c 𝒪.hasOrbitEnds hD) :=
  conjOr (floorIso c hD).symm (ContinuousLinearEquiv.refl ℝ _) (conjOp_spec _ _ _)
    (floorSurfOr 𝒜 h D₀ (le_refl 2) 0 X.𝓕.domainVar (X.pointCon 𝒜) pts_subset_marked (X.pointCon_isTransversal 𝒜 h) c (oneFloorOr X.B.top) hU hl hl')

end Chart

end ChartData

/-! ## 3. The punctures in the order of a decoration -/

section Ends

variable {κ : ℕ} {δ₀ : Option (orbits H) → ℝ} {bp : orbits H → Q}

/-- **All free punctures in the order of the decoration**: the positive ones, then the negative ones. -/
def Building.Deco.ends {α : Building H κ δ₀} (d : Deco bp α) : List α.dom.S := d.P ++ d.N

end Ends

namespace ChartData

variable {X : ChartData δ}

theorem mem_punct_iff_of_top (hT : X.B.top = 0) {x : X.Srf.S} : x ∈ X.B.punct ↔ x ∈ X.B.pos ∨ x ∈ X.B.neg := by
  have h1 : ∀ z z', ¬ X.B.IsIface z z' := fun z z' h => by
    have h2 := h.2
    have h3 := X.hB.floor_le z'
    omega
  refine ⟨?_, fun h => h.elim (fun h => Or.inl (Or.inl h)) fun h => Or.inr (Or.inl h)⟩
  rintro ((h | ⟨z', h⟩) | (h | ⟨z', h⟩))
  · exact Or.inl h
  · exact (h1 _ _ h).elim
  · exact Or.inr h
  · exact (h1 _ _ h).elim

/-- The punctures of the end system in the order of a decoration. -/
def IsEndOrder {bp : orbits H → Q} (d : Deco bp (bld X.hB)) (l : List (endSystem δ X.hB).Γ) : Prop := l.map (fun x => x.1) = d.ends

theorem exists_isEndOrder {bp : orbits H → Q} (d : Deco bp (bld X.hB)) (hT : X.B.top = 0) : ∃ l : List (endSystem δ X.hB).Γ, IsEndOrder d l ∧ l.Nodup ∧ ∀ x, x ∈ l := by
  have hm : ∀ x, x ∈ d.ends ↔ x ∈ X.B.punct := fun x => by
    rw [mem_punct_iff_of_top hT, Building.Deco.ends, List.mem_append]
    exact or_congr (d.memP x) (d.memN x)
  have hn : d.ends.Nodup := List.nodup_append.2 ⟨d.nodupP, d.nodupN, fun x h1 y h2 e => by
    subst e
    exact disjoint_left.1 X.hB.neg_pos ((d.memN x).1 h2) ((d.memP x).1 h1)⟩
  have hm' : ∀ x ∈ d.ends, x ∈ (endSystem δ X.hB).Γ := fun x h => (hm x).1 h
  refine ⟨d.ends.pmap (fun x h => ⟨x, h⟩) hm', ?_, ?_, fun x => ?_⟩
  · unfold IsEndOrder
    exact (List.map_pmap ..).trans ((List.pmap_eq_map ..).trans (List.map_id _))
  · exact hn.pmap fun a _ b _ h => congrArg Subtype.val h
  · exact List.mem_pmap.2 ⟨x.1, (hm x.1).2 x.2, rfl⟩

end ChartData

/-! ## 4. Buildings with one floor and no nodes -/

section SmoothFloor

variable {κ : ℕ} {δ₀ : Option (orbits H) → ℝ}

/-- The building has one floor and no nodes. -/
def Building.IsSmoothFloor (α : Building H κ δ₀) : Prop := α.data.top = 0 ∧ α.dom.nodes = ∅

theorem Building.Iso.isSmoothFloor {α β : Building H κ δ₀} (f : Building.Iso α β) (h : α.IsSmoothFloor) : β.IsSmoothFloor :=
  ⟨f.top.trans h.1, by rw [← f.φ.nodes, h.2, image_empty]⟩

end SmoothFloor

/-! ## 5. The choices in a chart centred at an object -/

namespace ChartData

/-- The punctures of a chart are finitely many. -/
@[reducible] def finEnds (X : ChartData δ) : Fintype (endSystem δ X.hB).Γ := (endSystem δ X.hB).finite.fintype

end ChartData

attribute [local instance] ChartData.decEnds ChartData.finEnds

namespace ChartData

variable {X : ChartData δ}

/-- A chart whose building has one floor and no nodes. -/
theorem isEmpty_top (hP : (bld X.hB).IsSmoothFloor) : IsEmpty (Fin X.B.top) := by rw [show X.B.top = 0 from hP.1]; infer_instance

theorem isEmpty_floorNode (hP : (bld X.hB).IsSmoothFloor) : IsEmpty (FloorNode X.B) := ⟨fun p => (Set.ext_iff.1 hP.2 p.1).1 p.2.1⟩

theorem isEmpty_iface_of_smooth (hP : (bld X.hB).IsSmoothFloor) : IsEmpty (IfacePair X.B) :=
  ⟨fun z => by have h0 : X.B.top = 0 := hP.1; have h1 := z.2.2; have h2 := X.hB.floor_le z.1.2; omega⟩

/-- **Adapted data at the punctures of a chart** exist for every decoration. -/
theorem exists_centreEnds [CompactSpace Q] {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} (hb : 𝔉.IsBased bp) (hT : X.B.top = 0) (hl : ∀ m, (bld X.hB).IsLevel δ m) (e : Deco bp (bld X.hB)) :
    ∃ 𝒪 : OrbitData (endSystem δ X.hB) J X.B.a X.B.u, 𝒪.Uses 𝔉 0 ∧ 𝒪.Marked e.ray := by
  choose γ hγ hγ' using fun P => 𝔉.isFor P
  obtain ⟨𝒪₀, h𝒪₀⟩ := Building.exists_hasTriv (β := bld X.hB) hl (γ := γ) (ψ := 𝔉.ψ) fun P => ⟨hγ P, hγ' P⟩
  have hat : ∀ y : (endSystem δ X.hB).Γ, X.B.orbit y.1 = some (OrbitData.at_ (W := endSystem δ X.hB) 𝒪₀ y) := fun y => by
    obtain ⟨P, hP⟩ := X.hB.exists_orbit y.2
    rw [hP]; exact congrArg some (Subtype.ext (h𝒪₀ y P hP).1.symm)
  obtain ⟨𝒪, hU, -, -, hm⟩ := OrbitData.exists_marked (W := endSystem δ X.hB) (m := 0) 𝒪₀ hb (fun y => (congrArg (δ.δ 0).δ (hat y)).symm) e.ray_ne fun y =>
    e.lim y.1 ((mem_punct_iff_of_top hT).1 y.2) _ (hat y)
  exact ⟨𝒪, hU, hm⟩

/-- Cut-off functions which vanish at the points with conditions, and a splitting of the conditions. -/
theorem exists_centreCut {𝒜 : Ambient J (emC X.L)} (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u) :
    ∃ D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u, CutVanishes D₀ X.condPts ∧
      ∃ (X₁ : Type) (_ : NormedAddCommGroup X₁) (_ : NormedSpace ℝ X₁) (_ : CompleteSpace X₁), Nonempty (ConstraintCut ((X.pointCon 𝒜).conV 𝒜 h D₀ (le_refl 2) 0 X.𝓕.DefPar) X₁) := by
  obtain ⟨D₁⟩ := nonempty_punctChoice h
  obtain ⟨D₀, -, hD⟩ := exists_cutVanishes D₁ X.condPts_finite fun y hy hy' => X.condPts_notMem hy (Or.inl hy')
  obtain ⟨c, -⟩ := ConstraintCut.exists_ofKer ((X.pointCon 𝒜).conV_surjective (V := X.𝓕.DefPar) 𝒜 h D₀ (le_refl 2) 0 (X.pointCon_isTransversal 𝒜 h))
  exact ⟨D₀, hD, _, _, _, inferInstance, ⟨c⟩⟩

end ChartData

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q}

/-- **All choices for the orientation at `x`**: a trivialization by a chart centred at `x` whose building has one floor and no nodes; the coordinates by sections, the filled section and the parametrization of the chart; cut-off functions; a decoration of the building
of the chart; coordinates at the punctures adapted to its markers, with the trivializations of `𝔉`; the punctures in its order. -/
structure CentreSetup (a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) (bp : orbits H → Q) {x : a.S.A.Obj} (hx : x ∈ a.S.A.X.PObj.smoothSet) where
  T : ChartTriv a x
  centred : (T.pt x).1 = T.i.X.center
  top_eq : T.i.X.B.top = 0
  [top : IsEmpty (Fin T.i.X.B.top)]
  [node : IsEmpty (FloorNode T.i.X.B)]
  [iface : IsEmpty (IfacePair T.i.X.B)]
  𝒜 : Ambient J (emC T.i.X.L)
  h : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u
  level : ∀ m, T.i.X.B.IsBuilding (2 + m + 1) (δ.δ m).δ
  C : SecCoord T.i.X 𝒜 h
  link : LinkNear C
  Fc : FibreChange C
  f : (KSrc T.i.X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0
  W : Set ((KSrc T.i.X 𝒜 h) 0)
  s₂ : ℝ
  filled : IsFilledSection Fc T.i.D f W s₂
  M : ChartParam (T.centrePt T.mem hx) (KSrc T.i.X 𝒜 h) ((mapBundle 𝒜 h).sp 2 le_rfl) (kquad T.i.X 𝒜 h)
  M_g : M.g = fun p => C.fwd (inclK p)
  M_A : M.A = fun p => Fc.A (C.fwd (inclK p))
  M_cen : (KSrc T.i.X 𝒜 h).toBase 1 M.cen = kcen T.i.X 𝒜 h
  M_inv : M.inv = fun w => projK (C.inv w)
  M_Bc : M.Bc = Fc.B T.i.X.center
  D₀ : PunctChoice (endSystem δ T.i.X.hB) J T.i.X.B.a T.i.X.B.u
  cut : CutVanishes D₀ T.i.X.condPts
  X₁ : Type
  [i₁ : NormedAddCommGroup X₁]
  [i₂ : NormedSpace ℝ X₁]
  [i₃ : CompleteSpace X₁]
  c : ConstraintCut ((T.i.X.pointCon 𝒜).conV 𝒜 h D₀ (le_refl 2) 0 T.i.X.𝓕.DefPar) X₁
  d : NumDeco bp (bld T.i.X.hB)
  𝒪 : OrbitData (endSystem δ T.i.X.hB) J T.i.X.B.a T.i.X.B.u
  uses : 𝒪.Uses 𝔉 0
  marked : 𝒪.Marked d.ray
  l : List (endSystem δ T.i.X.hB).Γ
  order : IsEndOrder d.toDeco l
  nodup : l.Nodup
  all : ∀ x, x ∈ l

namespace CentreSetup

attribute [instance] top node iface i₁ i₂ i₃

variable {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x : a.S.A.Obj} {hx : x ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hx)

/-- The operator in the variables of the chart. -/
def op : FredholmOp ((KSrc S.T.i.X S.𝒜 S.h) 0) (((mapBundle S.𝒜 S.h).sp 2 (le_refl 2)) 0) := chartOp S.c S.𝒪.hasOrbitEnds S.cut

/-- **It differs from the derivative of the section by a compact operator.** -/
theorem isCompactOperator_op (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) : IsCompactOperator (S.op.1 - S.M.lin a.F) := by
  rw [← S.filled.scDeriv_eq_lin ha hF.1.1.1 hF.2.isScSmooth S.M S.M_g S.M_A S.M_cen]
  exact S.filled.isReadSection_of_isEmpty.isCompactOperator_floorIso S.c S.𝒪.hasOrbitEnds (rest_smooth S.level) S.cut

/-- The orientation of the operator in the variables of the chart. -/
def opOr : Or S.op := chartOr S.c S.cut S.uses S.nodup S.all

/-- **The orientation of `DET (f, x)`** given by the choices. -/
def or (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) (hsec : a.S.A.B.HasScPlusSectionsThrough) : Orx a.F hF.2 x hx :=
  S.M.toOrx hF.2 hx hsec (S.isCompactOperator_op ha hF) S.opOr

/-- The decoration at the object `x`. -/
def deco : ModelDeco a bp x := (ModelDeco.inTriv S.T S.T.mem).symm (transport bp (S.T.pt x).2 S.d.cls)

/-- **The choices exist** in every chart centred at `x`, for every decoration of its building. -/
theorem exists_setup_chart (hn : 2 ≤ n) (hb : 𝔉.IsBased bp) (T : ChartTriv a x) (hc : (T.pt x).1 = T.i.X.center) (hP : (bld T.i.X.hB).IsSmoothFloor) (hl : ∀ m, (bld T.i.X.hB).IsLevel δ m) (e : NumDeco bp (bld T.i.X.hB)) :
    ∃ S : CentreSetup a 𝔉 bp hx, S.deco = (ModelDeco.inTriv T T.mem).symm (transport bp (T.pt x).2 e.cls) := by
  have i1 := isEmpty_top hP
  have i2 := isEmpty_floorNode hP
  have i3 := isEmpty_iface_of_smooth hP
  have h := isSmoothCylMap hl
  obtain ⟨𝒜⟩ := SFT.Fredholm.exists_ambient J (SFT.Filler.isProperEmbedding_emC T.i.X.L)
  obtain ⟨C, hL⟩ := SFT.Filler.exists_secCoord_near hn T.i.X 𝒜 h hl
  obtain ⟨Fc⟩ := SFT.Filler.exists_fibreChange (C := C) (rest_smooth hl)
  obtain ⟨f, W, s₂, hf⟩ := exists_isFilledSection hL Fc T.i.D
  obtain ⟨M, m1, m2, m3, m4, m5⟩ := ChartTriv.exists_centreParam T.mem hx hc C Fc
  obtain ⟨D₀, hD, X₁, _, _, _, ⟨c⟩⟩ := T.i.X.exists_centreCut (𝒜 := 𝒜) h
  obtain ⟨𝒪, hU, hm⟩ := T.i.X.exists_centreEnds hb hP.1 hl e.toDeco
  obtain ⟨l, l1, l2, l3⟩ := exists_isEndOrder e.toDeco hP.1
  exact ⟨⟨T, hc, hP.1, 𝒜, h, hl, C, hL, Fc, f, W, s₂, hf, M, m1, m2, m3, m4, m5, D₀, hD, X₁, c, e, 𝒪, hU, hm, l, l1, l2, l3⟩, rfl⟩

/-- **The choices exist** for every decoration at every smooth object whose building has one floor and no nodes. -/
theorem exists_setup (hn : 2 ≤ n) (hb : 𝔉.IsBased bp) (hp : ((modelTriv a x).bld x).IsSmoothFloor) (d : ModelDeco a bp x) : ∃ S : CentreSetup a 𝔉 bp hx, S.deco = d := by
  obtain ⟨T, hT, -⟩ := exists_triv_centered a x
  have hc : (T.pt x).1 = T.i.X.center := congrArg (fun q => q.down.1) hT
  have key : ∀ (p : T.i.X.Sp 0) (hp : p ∈ T.i.X.O), p = T.i.X.center → Nonempty (Building.Iso (glued p hp) (bld T.i.X.hB)) := by
    rintro p hp rfl
    obtain ⟨Φ, -⟩ := T.i.X.exists_isoCenter
    exact ⟨Φ.symm⟩
  obtain ⟨g⟩ := key _ (T.pt x).2 hc
  have hP : (bld T.i.X.hB).IsSmoothFloor := g.isSmoothFloor ((ChartTriv.morIso (T := modelTriv a x) (T' := T) (a.S.A.X.unit x) (a.S.A.X.src_unit x) (a.S.A.X.tgt_unit x) (modelTriv a x).mem T.mem).isSmoothFloor hp)
  obtain ⟨e, he⟩ := ((transport bp (T.pt x).2).symm (ModelDeco.inTriv T T.mem d)).exists_rep
  obtain ⟨S, hS⟩ := exists_setup_chart (hx := hx) hn hb T hc hP (fun m => g.isLevel_near (T.isLevel_of_smooth T.mem hx m)) e
  exact ⟨S, by rw [hS, he, Equiv.apply_symm_apply, Equiv.symm_apply_apply]⟩

end CentreSetup

/-! ## 6. The orientation `o (x, d)` -/

section Value

variable (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) (hsec : a.S.A.B.HasScPlusSectionsThrough) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) {x : a.S.A.Obj} (hx : x ∈ a.S.A.X.PObj.smoothSet)

/-- **`o` is an orientation at `x` for the decoration `d`**: it is given by some choices in a chart centred at `x`. -/
def IsCentreOr (d : ModelDeco a bp x) (o : Orx a.F hF.2 x hx) : Prop := ∃ S : CentreSetup a 𝔉 bp hx, S.deco = d ∧ S.or ha hF hsec = o

variable {𝔉}

theorem exists_isCentreOr (hn : 2 ≤ n) (hb : 𝔉.IsBased bp) (hp : ((modelTriv a x).bld x).IsSmoothFloor) (d : ModelDeco a bp x) : ∃ o, IsCentreOr ha hF hsec 𝔉 hx d o := by
  obtain ⟨S, hS⟩ := CentreSetup.exists_setup (hx := hx) hn hb hp d
  exact ⟨_, S, hS, rfl⟩

/-- **The orientation `o (x, d)`** at a smooth object `x` whose building has one floor and no nodes, for all decorations `d`. -/
def centreOrx (hn : 2 ≤ n) (hb : 𝔉.IsBased bp) (hp : ((modelTriv a x).bld x).IsSmoothFloor) (d : ModelDeco a bp x) : Orx a.F hF.2 x hx := (exists_isCentreOr ha hF hsec hx hn hb hp d).choose

theorem isCentreOr_centreOrx (hn : 2 ≤ n) (hb : 𝔉.IsBased bp) (hp : ((modelTriv a x).bld x).IsSmoothFloor) (d : ModelDeco a bp x) : IsCentreOr ha hF hsec 𝔉 hx d (centreOrx ha hF hsec hx hn hb hp d) :=
  (exists_isCentreOr ha hF hsec hx hn hb hp d).choose_spec

end Value

end SFT
