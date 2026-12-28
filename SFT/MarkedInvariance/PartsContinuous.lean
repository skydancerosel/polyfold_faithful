import SFT.Invariance.AreaTriv
import SFT.Invariance.SphereOnto
import SFT.Invariance.UnionNearForms
import SFT.Invariance.UnionValue

/-!
# The parts of a building depend continuously on the building

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 8.2 and 11.1.

Let `α` be a building with one floor and without trivial cylinders, over a smooth object `x`. Its connected parts, where the points of a node belong together, are indexed by `α.dom.PieceIdx`.

* `isPart_pieces`: the union of the connected parts `i ∈ D`, `D ≠ ∅`, is a part of the building.
* `UnionSetup.coord`: the variation which belongs to an object near `x`.
* `UnionSetup.partSet_eq_pieces`: the parts along the germ are unions of connected parts.
* `UnionSetup.cutClass`: the class of the building over a part of an object near `x`; it is continuous at `x`.
* **`exists_pieces_setup`**: the connected parts of the buildings near `α` correspond to those of `α`, and for each set `D ≠ ∅` the class of the union of the parts in `D` is `cutClass D`. Nodes are allowed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle

section Pieces

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-- **The union of the connected parts in `D`** is a part of a building with one floor and without trivial cylinders. -/
theorem Building.isPart_pieces {α : Building H 3 (δ.δ 0).δ} (h0 : α.data.top = 0) (hcyl : ∀ z, ¬ α.data.IsTrivialCyl z) {D : Set α.dom.PieceIdx} (hD : D.Nonempty) : α.data.IsPart (α.dom.pieceOf ⁻¹' D) 0 0 := by
  have hf : ∀ y, α.data.floor y = 0 := fun y => Nat.le_zero.1 ((α.isBuilding.floor_le y).trans h0.le)
  have hc : IsClopen (α.dom.pieceOf ⁻¹' D) := by
    have h1 : α.dom.pieceOf ⁻¹' D = ⋃ c ∈ D, α.connSet c := by ext x; simp [connSet]
    rw [h1]
    exact D.toFinite.isClopen_biUnion fun c _ => α.isClopen_connSet c
  refine ⟨hc, fun x y hxy hx => ?_, le_rfl, fun _ _ => Nat.zero_le _, fun x _ => (hf x).le, fun z _ _ _ => hf z, fun z _ _ _ => hf z, fun j _ hj => ?_⟩
  · change α.dom.pieceOf y ∈ D
    rw [← α.dom.pieceOf_eq hxy.1]; exact hx
  · obtain ⟨c, hc⟩ := hD
    obtain ⟨x, rfl⟩ := α.exists_pieceOf c
    exact ⟨x, hc, (hf _).trans (Nat.le_zero.1 hj).symm, hcyl _⟩

/-- An isomorphism of buildings gives a bijection of the connected parts. -/
theorem Building.exists_pieces_equiv {α β : Building H 3 (δ.δ 0).δ} (f : Iso α β) : ∃ κ : α.dom.PieceIdx ≃ β.dom.PieceIdx, ∀ y, κ (α.dom.pieceOf y) = β.dom.pieceOf (f.φ.φ y) := by
  choose x hx using α.exists_pieceOf
  let F : α.dom.PieceIdx → β.dom.PieceIdx := fun i => β.dom.pieceOf (f.φ.φ (x i))
  have hF : ∀ y, F (α.dom.pieceOf y) = β.dom.pieceOf (f.φ.φ y) := fun y => (pieceOf_iso f.φ _ _).2 (hx _)
  have h1 : Injective F := fun i j hij => by rw [← hx i, ← hx j]; exact (pieceOf_iso f.φ _ _).1 hij
  have h2 : Surjective F := fun j => by
    obtain ⟨y, rfl⟩ := β.exists_pieceOf j
    obtain ⟨z, rfl⟩ := f.φ.surjective y
    exact ⟨_, hF z⟩
  exact ⟨Equiv.ofBijective F ⟨h1, h2⟩, hF⟩

end Pieces

section Setup

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [HasProperEmbedding E Q] [CompactSpace Q]
  {R : CRRep δ} {x : R.S.A.X.PObj.Level 1} {𝒦 : Type}

namespace UnionSetup

variable (F : UnionSetup R x 𝒦)

/-- The variation which belongs to a difference of parameters. -/
def coordOf (p : F.X.Sp 0) : F.X.Var 0 := (p.1.2, p.2)

theorem coordOf_zero : F.coordOf 0 = 0 := rfl

theorem continuous_coordOf : Continuous F.coordOf := (continuous_snd.comp continuous_fst).prodMk continuous_snd

/-- **The variation which belongs to the object `y`**: the difference of the parameters of `y` and of the centre. -/
def coord (y : R.S.A.Obj) : F.X.Var 0 := F.coordOf ((F.T.pt y).1 - F.X.center)

theorem ins_coord (y : R.S.A.Obj) : F.X.ins 0 (F.coord y) = (F.T.pt y).1 - F.X.center := Prod.ext (Prod.ext (funext fun m => (F.r_zero _ m).symm) rfl) rfl

theorem var_coord (y : R.S.A.Obj) : F.X.var (F.coord y) = (F.T.pt y).1 := by
  have h1 : F.X.center + F.X.ins 0 (F.coord y) = (F.T.pt y).1 := by rw [ins_coord, add_sub_cancel]
  exact (congrArg F.X.retr h1).trans (F.X.retr.apply_eq_self_of_mem_retract (F.T.pt y).2)

theorem coord_center : F.coord (R.S.A.X.PObj.levelVal 1 x) = 0 := by
  have h1 : (F.T.pt (R.S.A.X.PObj.levelVal 1 x)).1 = F.X.center := congrArg Subtype.val F.pt_center
  exact (congrArg F.coordOf (sub_eq_zero.2 h1)).trans F.coordOf_zero

theorem tendsto_coord : Tendsto F.coord (𝓝 (R.S.A.X.PObj.levelVal 1 x)) (𝓝 0) := by
  have h1 := F.T.tendsto_pt.sub_const F.X.center
  have h3 : Tendsto F.coord (𝓝 (R.S.A.X.PObj.levelVal 1 x)) (𝓝 (F.coord (R.S.A.X.PObj.levelVal 1 x))) := (F.continuous_coordOf.tendsto _).comp h1
  exact (congrArg (fun q => Tendsto F.coord (𝓝 (R.S.A.X.PObj.levelVal 1 x)) (𝓝 q)) F.coord_center).mp h3

variable {F} {U : Set (F.X.Var 0)} (G : F.GermDom U)

/-- The object `y` is the object of its variation. -/
theorem pt_coord {y : R.S.A.Obj} (hy : y ∈ F.T.V) : (F.germ G).pt (F.coord y) = y := by
  have h1 : F.T.chart.φ y = F.X.var (F.coord y) := (F.var_coord y).symm
  have h2 : y ∈ F.T.chart.φ.source := F.T.chart_source.symm.subset hy
  exact (congrArg F.T.chart.φ.symm h1.symm).trans (F.T.chart.φ.symm_apply_apply h2)

variable (F) in
/-- **The parts along the germ are unions of connected parts**, with the indices which they have at the centre. -/
theorem partSet_eq_pieces (k : 𝒦) {T : Set F.I} (hT : range (F.e k) = {z | z.1 ∈ T}) (y : R.S.A.Obj) : F.partSet k y = {ζ | ζ.1 ∈ T} := by
  ext ζ
  constructor
  · rintro ⟨z, ⟨hz, -⟩, rfl⟩
    exact hT.subset hz
  · intro h
    obtain ⟨z, hz, rfl⟩ := ChartData.exists_pr (X := F.X) (F.T.pt y).1 ζ
    exact ⟨z, ⟨hT.superset h, hz⟩, rfl⟩

variable (F) in
/-- The connected parts of the building at the centre correspond to the indices of the parts in the chart. -/
theorem exists_index {α : Building H 3 (δ.δ 0).δ} (g : Building.Iso (bld F.hB) α) : ∃ j : α.dom.PieceIdx ≃ F.I, ∀ z : (NodedSurface.sigma F.Y).S, j (α.dom.pieceOf (g.φ.φ z)) = z.1 := by
  have := F.finI
  have K := Building.exists_pieces_equiv g
  obtain ⟨κ, hκ⟩ := K
  refine ⟨((NodedSurface.sigmaIdx F.Y).trans κ).symm, fun z => ((NodedSurface.sigmaIdx F.Y).trans κ).symm_apply_eq.2 ?_⟩
  exact (hκ z).symm.trans (congrArg κ ((NodedSurface.pieceOf_eq_sigmaIdx z z.1).2 rfl))

end UnionSetup

/-- A part of the building over an object, with its class, for a second name of the object and of the part. -/
theorem exists_isPart_of_eq {x₀ : R.S.A.Obj} (T : ChartTriv R x₀) {y y' : R.S.A.Obj} (e : y' = y) {P S : ∀ y, Set (T.bld y).dom.S} (hPS : ∀ y, P y = S y) {β : Building H 3 (δ.δ 0).δ} (hp : (T.bld y').data.IsPart (P y') 0 0) (f : Nonempty (Building.Iso (Building.part hp) β)) :
    ∃ hp : (T.bld y).data.IsPart (S y) 0 0, buildingClass δ (Building.part hp) = buildingClass δ β := by
  subst e
  obtain rfl : P = S := funext hPS
  exact ⟨hp, buildingClass_eq.2 f⟩

/-- The class of the building over the part `D` of the object `y`. -/
def UnionSetup.cutClass {𝒦 : Type} {F : UnionSetup R x 𝒦} {U : Set (F.X.Var 0)} (G : F.GermDom U) (D : 𝒦) (y : R.S.A.Obj) : BldSpace δ := R.g ((F.germ G).ptb D (F.coord y))

/-- At the centre `cutClass` is the class of the building over the object of the part. -/
theorem UnionSetup.cutClass_center {𝒦 : Type} {F : UnionSetup R x 𝒦} {U : Set (F.X.Var 0)} (G : F.GermDom U) (D : 𝒦) : UnionSetup.cutClass G D (R.S.A.X.PObj.levelVal 1 x) = R.g (R.S.A.X.PObj.levelVal 1 (F.xb D)) :=
  congrArg R.g ((congrArg ((F.germ G).ptb D) F.coord_center).trans (VarGerm.ptb_zero (F.germ G) D))

/-- The class of the building over a part is continuous at `x`. -/
theorem UnionSetup.continuousAt_cutClass {𝒦 : Type} {F : UnionSetup R x 𝒦} {U : Set (F.X.Var 0)} (G : F.GermDom U) (D : 𝒦) : ContinuousAt (UnionSetup.cutClass G D) (R.S.A.X.PObj.levelVal 1 x) := by
  have h1 : ContinuousAt ((F.germ G).ptb D) (0 : F.X.Var 0) := (F.germ G).continuousAt_ptb' D
  have h3 : Tendsto (fun y => (F.germ G).ptb D (F.coord y)) (𝓝 (R.S.A.X.PObj.levelVal 1 x)) (𝓝 ((F.germ G).ptb D (0 : F.X.Var 0))) := Tendsto.comp (g := (F.germ G).ptb D) (y := 𝓝 (0 : F.X.Var 0)) h1 F.tendsto_coord
  have h2 : Tendsto (UnionSetup.cutClass G D) (𝓝 (R.S.A.X.PObj.levelVal 1 x)) (𝓝 (R.g ((F.germ G).ptb D (0 : F.X.Var 0)))) := ((continuous_g R).tendsto _).comp h3
  have e : UnionSetup.cutClass G D (R.S.A.X.PObj.levelVal 1 x) = R.g ((F.germ G).ptb D (0 : F.X.Var 0)) := congrArg (fun u => R.g ((F.germ G).ptb D u)) F.coord_center
  exact (congrArg (fun q => Tendsto (UnionSetup.cutClass G D) (𝓝 (R.S.A.X.PObj.levelVal 1 x)) (𝓝 q)) e).mpr h2

set_option maxHeartbeats 1600000 in
-- the types of the charts are large
/-- The statement of `exists_pieces_setup` for a given trivialization. -/
theorem exists_pieces_setup_aux (hx : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) {α : Building H 3 (δ.δ 0).δ} (h0 : α.data.top = 0) (hcyl : ∀ z, ¬ α.data.IsTrivialCyl z) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (f₀ : Building.Iso α (T.bld (R.S.A.X.PObj.levelVal 1 x))) :
    ∃ (F : UnionSetup R x {D : Set α.dom.PieceIdx // D.Nonempty}) (U : Set (F.X.Var 0)) (G : F.GermDom U) (g : Building.Iso (bld F.hB) α) (j : α.dom.PieceIdx ≃ F.I),
      (∀ D, g.φ.φ '' range (F.e D) = α.dom.pieceOf ⁻¹' D.1) ∧ (∀ D, R.g (R.S.A.X.PObj.levelVal 1 (F.xb D)) = buildingClass δ (Building.part (Building.isPart_pieces h0 hcyl D.2))) ∧
      ∀ᶠ y in 𝓝 (R.S.A.X.PObj.levelVal 1 x), y ∈ F.T.V ∧ ∀ D : {D : Set α.dom.PieceIdx // D.Nonempty}, ∃ hp : (F.T.bld y).data.IsPart {ζ | ζ.1 ∈ j '' D.1} 0 0, buildingClass δ (Building.part hp) = UnionSetup.cutClass G D y := by
  have hW : ∀ D : {D : Set α.dom.PieceIdx // D.Nonempty}, α.data.IsPart (α.dom.pieceOf ⁻¹' D.1) 0 0 := fun D => Building.isPart_pieces h0 hcyl D.2
  have hcov : ∀ z, ∃ D : {D : Set α.dom.PieceIdx // D.Nonempty}, z ∈ α.dom.pieceOf ⁻¹' D.1 := fun z => ⟨⟨{α.dom.pieceOf z}, singleton_nonempty _⟩, mem_singleton (α.dom.pieceOf z)⟩
  have K := exists_unionSetup hx T T.mem f₀ h0 hcyl (𝒦 := {D : Set α.dom.PieceIdx // D.Nonempty}) (W := fun D => α.dom.pieceOf ⁻¹' D.1) hW hcov
  obtain ⟨F, K⟩ := K
  obtain ⟨g, h⟩ := K
  have K2 := F.exists_germDom univ_mem
  obtain ⟨U, K2⟩ := K2
  have G := K2.1
  clear K2
  have K := F.exists_index g
  obtain ⟨j, hj⟩ := K
  have h1 : ∀ D, g.φ.φ '' range (F.e D) = α.dom.pieceOf ⁻¹' D.1 := fun D => by
    obtain ⟨gk, hk⟩ := h D
    rw [← range_comp' g.φ.φ, ← funext hk]
    exact (gk.φ.surjective.range_comp _).trans (α.dom.range_incl (hW D).clopen)
  have hr : ∀ D, range (F.e D) = {z | z.1 ∈ j '' D.1} := fun D => by
    ext z
    refine ⟨fun hz => ⟨_, (h1 D).subset ⟨z, hz, rfl⟩, hj z⟩, ?_⟩
    rintro ⟨i, hi, e⟩
    have h2 : i = α.dom.pieceOf (g.φ.φ z) := j.injective (e.trans (hj z).symm)
    obtain ⟨z', hz', e'⟩ := (h1 D).superset (show α.dom.pieceOf (g.φ.φ z) ∈ D.1 from (congrArg (· ∈ D.1) h2).mp hi)
    exact g.φ.φ.injective e' ▸ hz'
  refine ⟨F, U, G, g, j, ?_⟩
  refine ⟨h1, fun D => ?_, ?_⟩
  · obtain ⟨gk, -⟩ := h D
    obtain ⟨i⟩ := F.nonempty_isoCenterb D
    exact (buildingClass_bld (F.Tb D) (F.Tb D).mem).symm.trans (buildingClass_eq.2 ⟨i.symm.trans gk⟩)
  · filter_upwards [F.tendsto_coord.eventually (G.isOpen.mem_nhds G.zero_mem), F.T.iso.base.isOpen_source.mem_nhds F.T.mem] with y hu hy
    refine ⟨hy, fun D => ?_⟩
    obtain ⟨hp, f, -⟩ := UnionSetup.restrictsToPart_germ G D hu
    have key := exists_isPart_of_eq F.T (UnionSetup.pt_coord G hy) (P := F.partSet D) (S := fun _ => {ζ | ζ.1 ∈ j '' D.1}) (fun y => F.partSet_eq_pieces D (hr D) y) hp ⟨f⟩
    obtain ⟨hp', e⟩ := key
    exact ⟨hp', e.trans (buildingClass_bld (F.Tb D) (UnionSetup.ptb_mem G D hu))⟩

set_option maxHeartbeats 1600000 in
-- the types of the charts are large
/-- **The connected parts of the buildings near `α`.** There are compatible charts at `x` and at the objects over the unions of the connected parts in `D`, for all sets `D ≠ ∅`. For all objects `y` near `x` the connected parts of the building over `y` correspond to those of `α`: the parts `i` of all these buildings have the same index `j(i)` in the chart; and the class of the union of the parts in `D` is `cutClass D y`, which is continuous at `x`. -/
theorem exists_pieces_setup (hx : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) {α : Building H 3 (δ.δ 0).δ} (hα : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (h0 : α.data.top = 0) (hcyl : ∀ z, ¬ α.data.IsTrivialCyl z) :
    ∃ (F : UnionSetup R x {D : Set α.dom.PieceIdx // D.Nonempty}) (U : Set (F.X.Var 0)) (G : F.GermDom U) (g : Building.Iso (bld F.hB) α) (j : α.dom.PieceIdx ≃ F.I),
      (∀ D, g.φ.φ '' range (F.e D) = α.dom.pieceOf ⁻¹' D.1) ∧ (∀ D, R.g (R.S.A.X.PObj.levelVal 1 (F.xb D)) = buildingClass δ (Building.part (Building.isPart_pieces h0 hcyl D.2))) ∧
      ∀ᶠ y in 𝓝 (R.S.A.X.PObj.levelVal 1 x), y ∈ F.T.V ∧ ∀ D : {D : Set α.dom.PieceIdx // D.Nonempty}, ∃ hp : (F.T.bld y).data.IsPart {ζ | ζ.1 ∈ j '' D.1} 0 0, buildingClass δ (Building.part hp) = UnionSetup.cutClass G D y := 
  (ChartTriv.nonempty R (R.S.A.X.PObj.levelVal 1 x)).elim fun T => (buildingClass_eq.1 (hα.symm.trans (buildingClass_bld T T.mem).symm)).elim fun f₀ => exists_pieces_setup_aux hx h0 hcyl T f₀

end Setup

end SFT
