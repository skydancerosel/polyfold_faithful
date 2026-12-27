import SFT.Perturbation.EndBlindCutoffTransport
import SFT.Perturbation.DiscField
import SFT.Building.BuildingInvariants

/-!
# The buildings and the objects of a representative

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 12, §18.1; HWZ, *Polyfold and Fredholm Theory*, §16.3.

Let `(P : W → X, Γ)` be a representative of the bundle `ℰ_J → 𝒮`.  Every building `α` has a point `orb a α` in the orbit space `|X|`.  Two buildings have the same point if and only if they are isomorphic, and `orb a` is
onto and is given in the charts by the trivializations (`ChartTriv.orb_eq`).  So the functions and open sets of `|X|` are the invariant functions and open sets of buildings.

* `clsAt_eq_iff`: the classes of `0_p` and `0_q` for points of two charts.
* `Rep a y α`, `orb a α`; **`orb_eq_iff`**, `surjective_orb`, `ChartTriv.orb_eq`.
* **`isLevelOpen_preimage_orb`**, **`isOpen_image_orb`**: open sets of `|X|` and sets of buildings which are open in the charts.
* **`mem_boundary_iff`**: an object is in the boundary if and only if its building has at least one interface.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor
open Polyfold.GCT.VectorBundle Polyfold.StrongBundle Polyfold.SBLocalization

noncomputable section

namespace SFT

open BuildingDisks NodedSurface ChartData Perturbation

section Family

variable {C : GCT.{1}} {μ : BanachFunctor C.toGroupoidalCategory} {S : C.PolyfoldConstruction} {κ : Type*} {Ψ : κ → S.Unif} {D : ∀ i, BundleChartOver μ (Ψ i).1}

/-- A vector with the class of a zero is a zero. -/
theorem eq_fiberZero_of_zeroCls {i j : κ} {p : (Ψ i).1.O} {k : (D j).K} (h : zeroCls D i p = mapE D j k) : k = fiberZero (D j).p ((D j).p k) := by
  obtain ⟨b, hb, hk⟩ := (BundleChartOver.π_eq_iff (D := D i) (D' := D j) _ _).1 h
  obtain ⟨L, hL⟩ := BundleChartOver.isLinearMap_trans (D := D i) (D' := D j) b
  have hp : p = b.src := (isSection_fiberZero (P := (D i).p) p).symm.trans hb
  subst hp
  have h1 : k = fiberZero (D j).p b.tgt := hk.symm.trans ((hL 0).symm.trans (congrArg Subtype.val (map_zero L)))
  rw [h1, isSection_fiberZero (P := (D j).p) b.tgt]

/-- Points with the same class are connected by a transition. -/
theorem exists_trans_of_zeroCls {i j : κ} {p : (Ψ i).1.O} {q : (Ψ j).1.O} (h : zeroCls D i p = zeroCls D j q) : ∃ b : (Ψ i).1.Trans (Ψ j).1, b.src = p ∧ b.tgt = q := by
  obtain ⟨b, hb, hk⟩ := (BundleChartOver.π_eq_iff (D := D i) (D' := D j) _ _).1 h
  refine ⟨b, hb.symm.trans (isSection_fiberZero (P := (D i).p) p), ?_⟩
  have := BundleChartOver.p_trans (D := D i) (D' := D j) b _ hb
  rw [hk] at this
  exact this.symm.trans (isSection_fiberZero (P := (D j).p) q)

end Family

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  (a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃))

/-! ## 1. The point of a building -/

/-- **The classes of `0_p` and `0_q` are equal if and only if the buildings `Ψ(p)` and `Ψ'(q)` are isomorphic.** -/
theorem clsAt_eq_iff {i j : CRChart δ 𝒞} {p : i.X.Space} {q : j.X.Space} :
    clsAt 𝒬 i p = clsAt 𝒬 j q ↔ Nonempty (Building.Iso (i.X.glued p.down.1 p.down.2) (j.X.glued q.down.1 q.down.2)) := by
  constructor
  · intro h
    obtain ⟨b, rfl, rfl⟩ := exists_trans_of_zeroCls (S := 𝒬.construction) (D := fun i : CRChart δ 𝒞 => i.bundleChart 𝒬) h
    exact (namedBuildings_isomorphic_iff le_rfl (fun o => ((δ.δ 0).pos o).le) (δ.δ 0).lt (ChartData.obj b.src) (ChartData.obj b.tgt)).1 ⟨b.mor, b.src_mor, b.tgt_mor⟩
  · intro h
    obtain ⟨φ, hs, ht⟩ := (namedBuildings_isomorphic_iff le_rfl (fun o => ((δ.δ 0).pos o).le) (δ.δ 0).lt (ChartData.obj p) (ChartData.obj q)).2 h
    let b : (i.X.uniformizer i.full).Trans (j.X.uniformizer j.full) := ⟨p, φ, q, hs, ht⟩
    exact zeroCls_eq_of_trans (S := 𝒬.construction) (D := fun i : CRChart δ 𝒞 => i.bundleChart 𝒬) (i := i) (j := j) b

/-- The object `y` represents the building `α`. -/
def Rep (y : a.S.A.Obj) (α : Building H 3 (δ.δ 0).δ) : Prop := ∃ (i : CRChart δ 𝒞) (p : i.X.Space), zcls a y = clsAt 𝒬 i p ∧ Nonempty (Building.Iso α (i.X.glued p.down.1 p.down.2))

variable {a}

theorem ChartTriv.rep {x y : a.S.A.Obj} (T : ChartTriv a x) (hy : y ∈ T.V) : Rep a y (T.i.X.glued (T.ψ y).down.1 (T.ψ y).down.2) := ⟨T.i, T.ψ y, T.zcls_eq hy, ⟨Building.Iso.refl _⟩⟩

/-- Every object represents a building. -/
theorem exists_building (y : a.S.A.Obj) : ∃ α, Rep a y α := let ⟨T⟩ := ChartTriv.nonempty a y; ⟨_, T.rep T.mem⟩

/-- Two objects which represent isomorphic buildings are in the same orbit, and conversely. -/
theorem Rep.π_eq_iff {y y' : a.S.A.Obj} {α β : Building H 3 (δ.δ 0).δ} (h : Rep a y α) (h' : Rep a y' β) : a.S.A.X.π y = a.S.A.X.π y' ↔ Nonempty (Building.Iso α β) := by
  obtain ⟨i, p, h1, ⟨e⟩⟩ := h
  obtain ⟨j, q, h2, ⟨e'⟩⟩ := h'
  constructor
  · intro h
    obtain ⟨f⟩ := clsAt_eq_iff.1 (h1.symm.trans ((zcls_eq_of_π_eq h).trans h2))
    exact ⟨(e.trans f).trans e'.symm⟩
  · rintro ⟨f⟩
    exact π_eq_of_zcls_eq (h1.trans ((clsAt_eq_iff.2 ⟨(e.symm.trans f).trans e'⟩).trans h2.symm))

variable (a) in
/-- **Every building is represented by an object.** -/
theorem exists_obj (α : Building H 3 (δ.δ 0).δ) : ∃ y, Rep a y α := by
  obtain ⟨X, ⟨hX, h1, ⟨D⟩⟩, -, ⟨e⟩⟩ := (h𝒞.and holdsForSmall_crData).exists_chart α
  obtain ⟨Φ, -⟩ := X.exists_isoCenter
  let i : CRChart δ 𝒞 := ⟨X, hX, h1, D⟩
  obtain ⟨o, ho⟩ := a.S.Γ.surjective (clsAt 𝒬 i i.X.centerPt)
  obtain ⟨w, rfl⟩ := a.S.A.E.toEpGroupoid.surjective_π o
  obtain ⟨T⟩ := ChartTriv.nonempty a (a.S.A.P w)
  have h2 : clsAt 𝒬 i i.X.centerPt = mapE (S := 𝒬.construction) (fun i : CRChart δ 𝒞 => i.bundleChart 𝒬) T.i (T.Φ w) := ho.symm.trans (T.orbit w T.mem)
  have h3 := eq_fiberZero_of_zeroCls (S := 𝒬.construction) (D := fun i : CRChart δ 𝒞 => i.bundleChart 𝒬) h2
  have h4 : ((fun i : CRChart δ 𝒞 => i.bundleChart 𝒬) T.i).p (T.Φ w) = T.ψ (a.S.A.P w) := T.iso.covers T.mem
  rw [h4] at h3
  refine ⟨a.S.A.P w, i, i.X.centerPt, (T.zcls_eq T.mem).trans (Eq.trans ?_ h2.symm), ⟨e.symm.trans Φ⟩⟩
  exact congrArg (mapE (S := 𝒬.construction) (fun i : CRChart δ 𝒞 => i.bundleChart 𝒬) T.i) h3.symm

variable (a) in
/-- **The point of a building in the orbit space.** -/
def orb (α : Building H 3 (δ.δ 0).δ) : a.S.A.X.OrbitSpace := a.S.A.X.π (exists_obj a α).choose

theorem Rep.orb_eq {y : a.S.A.Obj} {α : Building H 3 (δ.δ 0).δ} (h : Rep a y α) : orb a α = a.S.A.X.π y := ((exists_obj a α).choose_spec.π_eq_iff h).2 ⟨Building.Iso.refl _⟩

/-- **Two buildings have the same point if and only if they are isomorphic.** -/
theorem orb_eq_iff {α β : Building H 3 (δ.δ 0).δ} : orb a α = orb a β ↔ Nonempty (Building.Iso α β) := (exists_obj a α).choose_spec.π_eq_iff (exists_obj a β).choose_spec

variable (a) in
theorem surjective_orb : Function.Surjective (orb a) := fun z => by
  obtain ⟨y, rfl⟩ := a.S.A.X.surjective_π z
  obtain ⟨α, h⟩ := exists_building y
  exact ⟨α, h.orb_eq⟩

/-- The point of `Ψ(p)`, in a trivialization. -/
theorem ChartTriv.orb_eq {x : a.S.A.Obj} (T : ChartTriv a x) {p : T.i.X.Space} (hp : p ∈ T.V') : orb a (T.i.X.glued p.down.1 p.down.2) = a.S.A.X.π (T.ψinv p) := by
  have h := T.rep (T.iso.base.mapsTo_inv hp)
  rw [T.iso.base.right_inv _ hp] at h
  exact h.orb_eq

/-- The centre of a chart is fixed by the group of the chart. -/
theorem smul_centerPt (X : ChartData δ) (g : X.Grp) : g • X.centerPt = X.centerPt := by
  obtain ⟨ι, f, -, -, f3, f4, f5⟩ := exists_chartFns X
  exact f5 _ fun k => (f4 k g _).trans (f3 k)

variable (a) in
/-- **Every building is represented by an object with a trivialization centred there.** -/
theorem exists_triv_center (α : Building H 3 (δ.δ 0).δ) : ∃ (y : a.S.A.Obj) (T : ChartTriv a y), Rep a y α ∧ T.ψ y = T.i.X.centerPt := by
  obtain ⟨y, hy⟩ := exists_obj a α
  obtain ⟨X, ⟨hX, h1, ⟨D⟩⟩, -, ⟨e⟩⟩ := (h𝒞.and holdsForSmall_crData).exists_chart α
  obtain ⟨Φ, -⟩ := X.exists_isoCenter
  let i : CRChart δ 𝒞 := ⟨X, hX, h1, D⟩
  have h2 : zcls a y = clsAt 𝒬 i i.X.centerPt := by
    obtain ⟨j, q, h2, ⟨e'⟩⟩ := hy
    exact h2.trans (clsAt_eq_iff.2 ⟨(e'.symm.trans e.symm).trans Φ⟩)
  obtain ⟨T, hT⟩ := exists_triv_of_mem h2
  refine ⟨y, T, hy, ?_⟩
  have h3 := T.zcls_eq T.mem
  revert h3
  generalize T.ψ y = p
  revert p
  rw [hT]
  intro p h3
  obtain ⟨g, hg⟩ := clsAt_eq (h2.symm.trans h3)
  rw [← hg]; exact smul_centerPt _ g

/-! ## 2. Open sets -/

/-- Neighbourhoods in the space of a chart. -/
theorem eventually_space {X : ChartData δ} {x : X.Space} {P : X.Space → Prop} : (∀ᶠ y in 𝓝 x, P y) ↔ ∀ᶠ p in 𝓝 x.down.1, ∀ hp : p ∈ X.O, P (ULift.up ⟨p, hp⟩) := by
  have h1 : 𝓝 x = Filter.comap (fun y : X.Space => y.down.1) (𝓝 x.down.1) := (Topology.IsInducing.subtypeVal.comp Homeomorph.ulift.isInducing).nhds_eq_comap x
  rw [h1, Filter.eventually_comap]
  refine eventually_congr (Eventually.of_forall fun p => ⟨fun h hp => h _ rfl, ?_⟩)
  rintro h ⟨⟨q, hq⟩⟩ rfl
  exact h hq

/-- **The buildings of an open set of the orbit space** are an invariant set which is open in the charts. -/
theorem isLevelOpen_preimage_orb {V : Set a.S.A.X.OrbitSpace} (hV : IsOpen V) : IsLevelOpen (orb a ⁻¹' V) := by
  refine .of_exists (fun α β h hα => ?_) fun α hα => ?_
  · have := orb_eq_iff (a := a).2 h
    rwa [mem_preimage, ← this]
  · obtain ⟨y, hy⟩ := exists_obj a α
    obtain ⟨T⟩ := ChartTriv.nonempty a y
    refine ⟨T.i.X, (T.ψ y).down.1, (T.ψ y).down.2, (hy.π_eq_iff (T.rep T.mem)).1 rfl, ?_⟩
    have hy' : T.ψ y ∈ T.V' := T.iso.base.mapsTo T.mem
    have hc : ContinuousAt (fun p => a.S.A.X.π (T.ψinv p)) (T.ψ y) :=
      a.S.A.X.continuous_π.continuousAt.comp (T.iso.base.isScSmoothOn_inv.continuousOn.continuousAt (T.iso.base.isOpen_target.mem_nhds hy'))
    have hv : a.S.A.X.π (T.ψinv (T.ψ y)) ∈ V := by rw [T.iso.base.left_inv _ T.mem, ← hy.orb_eq]; exact hα
    refine eventually_space (x := T.ψ y) (P := fun p => T.i.X.glued p.down.1 p.down.2 ∈ orb a ⁻¹' V).1 ?_
    filter_upwards [hc.eventually (hV.mem_nhds hv), T.iso.base.isOpen_target.mem_nhds hy'] with p h1 h2
    rw [mem_preimage, T.orb_eq h2]; exact h1

/-- **The points of a set of buildings which is open in the charts form an open set.** -/
theorem isOpen_image_orb {W : Set (Building H 3 (δ.δ 0).δ)} (hW : IsLevelOpen W) : IsOpen (orb a '' W) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨α, hα, rfl⟩
  obtain ⟨y, T, hy, hT⟩ := exists_triv_center a α
  have h0 : T.i.X.glued T.i.X.center T.i.X.center_mem ∈ W := by
    refine hW.invariant _ _ ((hy.π_eq_iff (T.rep T.mem)).1 rfl) hα |> fun h => ?_
    rw [hT] at h; exact h
  have h1 : ∀ᶠ p in 𝓝 (T.ψ y), T.i.X.glued p.down.1 p.down.2 ∈ W := by
    rw [hT]; exact eventually_space (P := fun p => T.i.X.glued p.down.1 p.down.2 ∈ W).2 (hW.near T.i.X h0)
  have h2 : ContinuousAt T.ψ y := T.iso.base.isScSmoothOn.continuousOn.continuousAt (T.iso.base.isOpen_source.mem_nhds T.mem)
  rw [hy.orb_eq, ← (show IsOpenMap a.S.A.X.π from fun s hs => a.S.A.X.proposition_7_1_8 s hs).map_nhds_eq a.S.A.X.continuous_π.continuousAt, mem_map]
  filter_upwards [h2.eventually h1, T.iso.base.isOpen_source.mem_nhds T.mem] with z a1 a2
  exact ⟨_, a1, (T.rep a2).orb_eq⟩

/-- An invariant set of buildings is given by its points. -/
theorem mem_image_orb_iff {W : Set (Building H 3 (δ.δ 0).δ)} (hW : IsoInvariant W) {α : Building H 3 (δ.δ 0).δ} : orb a α ∈ orb a '' W ↔ α ∈ W :=
  ⟨fun ⟨_, hβ, h⟩ => hW _ _ (orb_eq_iff.1 h) hβ, mem_image_of_mem _⟩

/-! ## 3. The boundary -/

/-- **An object is in the boundary if and only if its building has at least one interface.** -/
theorem Rep.mem_boundary_iff {y : a.S.A.Obj} {α : Building H 3 (δ.δ 0).δ} (h : Rep a y α) : y ∈ a.S.A.X.PObj.boundary ↔ 0 < α.data.top := by
  obtain ⟨T⟩ := ChartTriv.nonempty a y
  obtain ⟨e⟩ := (h.π_eq_iff (T.rep T.mem)).1 rfl
  have h1 : T.i.X.polyfold.degIndex (T.ψ y) = α.data.top := (ChartData.degIndex_eq _).trans e.top
  have h2 : a.S.A.X.PObj.degIndex y = T.i.X.polyfold.degIndex (T.ψ y) := proposition_2_4_4 T.iso.base T.mem
  change 1 ≤ a.S.A.X.PObj.degIndex y ↔ _
  rw [h2, h1]; exact Iff.rfl

end SFT
