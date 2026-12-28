import SFT.Invariance.FloorGermCyl
import SFT.Orientation.NeckChartStack
import SFT.Invariance.FrameBasePoints
import SFT.Orientation.NeckJoinMarkers
import SFT.Orientation.TransportExists
import SFT.Perturbation.FaceSetupLoops
import SFT.Invariance.FloorGerm

/-!
# The chart at a floor germ, with the choices which are made once

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

The inputs of the sign rule at a building with two floors use the same chart, the same decoration and the same coordinates at the punctures.

* `Building.isIface_of_node_join`, `ChartData.isEmpty_floorNode_of_iso`: a building which is joined from two floors without nodes has no nodes in its floors.
* `GermChart`: a given chart at the building with its decoration and its orbit data. **`IsFloorGerm.nonempty_germChart`**: they exist for every centred chart at a floor germ whose floors have no nodes, if the parametrizations of the orbits begin at the base points of the frames.
* `IsFloorGerm.nonempty_germChart_setup`, **`IsFloorGerm.exists_setup_germChart`**: the same for the chart of a `FaceSetup`, and the existence of a `FaceSetup` with these properties.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.StrongBundle Polyfold.MPolyfold

noncomputable section

namespace SFT

open NodedSurface ChartData Building SFT.Orientation StrongPolyfoldBundle Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. No nodes in the floors -/

/-- **The nodal pairs of a joined building** are its interface pairs, if the two floors have no nodes. -/
theorem Building.isIface_of_node_join {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} (nv : v.dom.nodes = ∅) (nu : u.dom.nodes = ∅) (M : PMatching v u) {z z' : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).dom.S}
    (h : s(z, z') ∈ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).dom.nodes) : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.IsIface z z' ∨ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.IsIface z' z := by
  have key : ∀ {w : Building H 3 (δ.δ 0).δ} (hw : w.data.top = 0) (nw : w.dom.nodes = ∅) {A : Type} [Finite A] (P : A → orbits H) (y y' : (plus P le_rfl (δ.δ 0).pos hw).dom.S), s(y, y') ∉ (plus P le_rfl (δ.δ 0).pos hw).dom.nodes := by
    intro w hw nw A _ P y y' hy
    obtain ⟨i, a, a', h1, -, -⟩ := NodedSurface.mem_nodes_dUnion.1 hy
    rcases i with - | i
    · exact absurd h1 (by change _ ∉ w.dom.nodes; rw [nw]; exact notMem_empty _)
    · exact absurd h1 (by change _ ∉ (spheres Unit).nodes; rw [nodes_spheres]; exact notMem_empty _)
  let N := coreOf (k := 3) le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M
  rcases N.mem_nodes.1 h with ⟨y, y', h1, -, -⟩ | ⟨y, y', h1, -, -⟩ | ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩
  · exact absurd h1 (key hv nv _ y y')
  · exact absurd h1 (key hu nu _ y y')
  · exact Or.inl ((N.isIface_cross _ _).2 ⟨q, rfl, rfl⟩)
  · exact Or.inr ((N.isIface_cross _ _).2 ⟨q, rfl, rfl⟩)

/-- **No nodes in the floors**: at the centre of a chart whose building is joined from two floors without nodes. -/
theorem ChartData.isEmpty_floorNode_of_iso {X : ChartData δ} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} (nv : v.dom.nodes = ∅) (nu : u.dom.nodes = ∅) {M : PMatching v u}
    (f : Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (bld X.hB)) : IsEmpty (FloorNode X.B) := ⟨fun p => by
  obtain ⟨p, h1, h2⟩ := p
  induction p with | _ x x' => ?_
  have h3 : s(f.symm.φ.φ x, f.symm.φ.φ x') ∈ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).dom.nodes := (f.symm.φ.mem_nodes_iff _ _).2 h1
  have h4 : ∀ a b, X.B.IsIface a b → a ∈ X.B.punct ∧ b ∈ X.B.punct := fun a b hab => iface_punct (⟨(a, b), hab⟩ : IfacePair X.B)
  rcases Building.isIface_of_node_join nv nu M h3 with h | h
  · exact h2 x (Sym2.mem_mk_left _ _) (h4 _ _ ((f.symm.isIface_iff _ _).1 h)).1
  · exact h2 x (Sym2.mem_mk_left _ _) (h4 _ _ ((f.symm.isIface_iff _ _).1 h)).2⟩


/-! ## 2. The chart at a joined building -/

section Chart

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}

/-- **A chart `T` at an object `x` whose building is joined from two floors**, with the choices which are made once. The chart, the decorations `d`, `d'` of the floors and the frames `𝔉` are given.
`T` is centred at `x`; its building has two floors, no nodes in the floors and separated trivial cylinders; the deformations respect the components (`split`), the areas of the parts are constant near the centre, and the parametrizations of the orbits begin at the base points of `𝔉`. `Φ` identifies the joined building with the centre, `e₀` is the decoration there which belongs to `d`, `d'`, and `μ`, `𝒪` are the coordinates at the interface pairs and at all punctures which are adapted to `e₀`. -/
structure GermChart {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x : a.S.A.Obj} (T : ChartTriv a x) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) {bp : orbits H → Q} {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u) (d : Deco bp v) (d' : Deco bp u) where
  centred : (T.pt x).1 = T.i.X.center
  top : T.i.X.B.top = 1
  noNode : IsEmpty (FloorNode T.i.X.B)
  sep : T.i.X.B.CylSeparated
  split : ∀ c, IsSplit (T.i.X.𝓕.S.G c).𝔡
  area : T.i.X.AreaNear
  based : IsBasedAt T.i.X 𝔉
  level : ∀ m, T.i.X.B.IsBuilding (2 + m + 1) (δ.δ m).δ
  Φ : Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (bld T.i.X.hB)
  e₀ : Deco bp (bld T.i.X.hB)
  join : IsJoinDeco Φ d d' e₀
  μ : Marking T.i.X
  𝒪 : OrbitData (endSystem δ T.i.X.hB).free J T.i.X.B.a T.i.X.B.u
  isOf : μ.IsOf 𝔉
  uses : 𝒪.Uses 𝔉 0
  pairs : IsPairData μ 𝒪
  marked : 𝒪.Marked e₀.ray

end Chart

section Germ

variable [CompactSpace Q] [HasProperEmbedding E Q] {R : CRRep δ} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u} {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)}
  {𝒥 : Type} {xb : 𝒥 → R.S.A.X.PObj.Level 1} {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))} {Y : Type} {G : Y → ScBanach} {𝔤 : VarGerm R.S.A x xb G} {bv bu : 𝒥}

/-- **The choices exist for every centred chart `T₀` at a floor germ** whose floors have no nodes, for all decorations which fit to the matching, if the deformations of `T₀` respect the components, the areas are constant near the centre and the parametrizations of the orbits begin at the base points. -/
theorem IsFloorGerm.nonempty_germChart (hg : IsFloorGerm hv hu M T Tb 𝔤 bv bu) (nv : v.IsSmoothFloor) (nu : u.IsSmoothFloor) {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q} (hb : 𝔉.IsBased bp) {d : Deco bp v} {d' : Deco bp u} (hd : Fits M d d')
    (hx : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (T₀ : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (hc : (T₀.pt (R.S.A.X.PObj.levelVal 1 x)).1 = T₀.i.X.center) (hs : ∀ c, IsSplit (T₀.i.X.𝓕.S.G c).𝔡) (hA : T₀.i.X.AreaNear)
    (hL : ∀ z P, T₀.i.X.B.orbit z = some P → T₀.i.X.L.γ z 0 = bp P) : Nonempty (GermChart T₀ 𝔉 hv hu M d d') := by
  obtain rfl : 𝔉.basePoint = bp := funext hb
  obtain ⟨g⟩ := T₀.nonempty_iso_centre hc
  obtain ⟨g'⟩ := buildingClass_eq.1 ((buildingClass_bld T T.mem).trans (buildingClass_bld T₀ T₀.mem).symm)
  obtain ⟨f⟩ := hg.iso
  let Φ := (f.trans g').trans g
  have h5 := ChartTriv.isBuilding_centre hc hx
  have := isEmpty_floorNode_of_iso nv.2 nu.2 Φ
  obtain ⟨e₀, he⟩ := exists_isJoinDeco Φ hd
  obtain ⟨μ, 𝒪, k1, k2, k3, k4⟩ := exists_orbitData_join (m := 0) h5 hL hb he
  exact ⟨⟨hc, Φ.top, this, hg.cylSeparated T₀ hc, hs, hA, hL, h5, Φ, e₀, he, μ, 𝒪, k1, k2, k3, k4⟩⟩

/-- **The choices exist for the chart of a `FaceSetup` at `x`** whose parametrizations of the orbits begin at the base points. -/
theorem IsFloorGerm.nonempty_germChart_setup (hg : IsFloorGerm hv hu M T Tb 𝔤 bv bu) (nv : v.IsSmoothFloor) (nu : u.IsSmoothFloor) {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q} (hb : 𝔉.IsBased bp) {d : Deco bp v} {d' : Deco bp u} (hd : Fits M d d')
    (hx : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) {𝒥' : Type} (F : FaceSetup R x 𝒥') (hL : ∀ z P, F.T.i.X.B.orbit z = some P → F.T.i.X.L.γ z 0 = bp P) : Nonempty (GermChart F.T 𝔉 hv hu M d d') :=
  hg.nonempty_germChart nv nu hb hd hx F.T (congrArg Subtype.val F.pt_center) F.nat.split F.area hL

/-- **There is a `FaceSetup` at `x` with parts for the floors, and the choices exist for its chart.** -/
theorem IsFloorGerm.exists_setup_germChart (hg : IsFloorGerm hv hu M T Tb 𝔤 bv bu) (nv : v.IsSmoothFloor) (nu : u.IsSmoothFloor) {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {bp : orbits H → Q} (hb : 𝔉.IsBased bp) {d : Deco bp v} {d' : Deco bp u} (hd : Fits M d d')
    (hx : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) :
    letI P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
    ∃ (𝒥' : Type) (_ : Finite 𝒥') (F : FaceSetup R x 𝒥') (e : 𝒥' ≃ (bld F.hB).floorPieces), Nonempty (GermChart F.T 𝔉 hv hu M d d') ∧
      ∀ b, ∃ g : Building.Iso (bld (F.𝔓.hC b)) ((bld F.hB).piece (e b)), ∀ y, (bld F.hB).pieceIncl (e b) (g.φ.φ y) = F.𝔓.e b y := by
  letI P : ∀ β : Building H 3 (δ.δ 0).δ, β.Partition := fun β => β.floorPartition
  have hb' : IsBase H bp := by
    obtain rfl : 𝔉.basePoint = bp := funext hb
    exact 𝔉.isBase_basePoint
  obtain ⟨𝒥', h𝒥, F, e, h1, h2⟩ := exists_faceSetup_loops hb' hx fun β _ => invariantParts_floor β
  exact ⟨𝒥', h𝒥, F, e, hg.nonempty_germChart_setup nv nu hb hd hx F h1, h2⟩

end Germ

end SFT

/-! The statements of these theorems are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["isIface_of_node_join", "isEmpty_floorNode_of_iso", "nonempty_germChart", "nonempty_germChart_setup", "exists_setup_germChart", "GermChart", "mk", "rec", "recOn", "casesOn"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
