import SFT.Perturbation.SameShapeThin
import SFT.Perturbation.SameShapeWalk
import SFT.Perturbation.PieceLimitsSurface
import SFT.Perturbation.InductionForms

/-!
# Connected sets near the chains of trivial cylinders

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3.

`X` is a chart at `p`, `X_b` are charts at the pieces. A class `P` of punctures of the centre of `X` is considered which contains with a puncture of a trivial cylinder also the other one, and with a point of an interface pair which is glued also the other one.

* `punctSet`: the trivial cylinders and the discs around the ends of the pieces which belong to `P`.
* **`exists_classNear`**: for `x` near the centre these sets have the properties of `IsClassSet`.
* **`ClassNear.mem_class`**: so a connected set in the building `x` which avoids the thin sets of radius `t₃` and meets one end of the class meets only ends and punctures of the class.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation ChartData BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-! ## 1. Isomorphisms -/

section IsoLemmas

variable {α β : Building H 3 (δ.δ 0).δ} (f : Building.Iso α β)

theorem Building.Iso.isIface_iff (x y : α.dom.S) : β.data.IsIface (f.φ.φ x) (f.φ.φ y) ↔ α.data.IsIface x y := by
  rw [BuildingData.IsIface, BuildingData.IsIface, f.φ.mem_nodes_iff, f.floor, f.floor]

theorem Building.Iso.mem_posAll (x : α.dom.S) : f.φ.φ x ∈ β.data.posAll ↔ x ∈ α.data.posAll :=
  Set.ext_iff.1 ((BuildingData.posAll_pull (B := β.data) (e := f.φ)).symm.trans f.rel.posAll) x

theorem Building.Iso.mem_negAll (x : α.dom.S) : f.φ.φ x ∈ β.data.negAll ↔ x ∈ α.data.negAll :=
  Set.ext_iff.1 ((BuildingData.negAll_pull (B := β.data) (e := f.φ)).symm.trans f.rel.negAll) x

theorem Building.Iso.mem_connectedComponent (x y : α.dom.S) : f.φ.φ y ∈ connectedComponent (f.φ.φ x) ↔ y ∈ connectedComponent x := by
  have key : ∀ {X Y : NodedSurface} (g : X.Iso Y) (x y : X.S), y ∈ connectedComponent x → g.φ y ∈ connectedComponent (g.φ x) := fun g x y h => g.φ.continuous.image_connectedComponent_subset x ⟨y, h, rfl⟩
  refine ⟨fun h => ?_, key f.φ x y⟩
  have h1 := key f.φ.symm _ _ h
  rwa [f.φ.symm_φ_apply, f.φ.symm_φ_apply] at h1

theorem Building.Iso.isCylPair_iff (x y : α.dom.S) : β.data.IsCylPair (f.φ.φ x) (f.φ.φ y) ↔ α.data.IsCylPair x y :=
  and_congr (f.mem_negAll x) (and_congr (f.mem_posAll y) (and_congr (f.mem_connectedComponent x y) (Building.isTrivialCyl_iso f x)))

theorem Building.Iso.cylJoined {x y : α.dom.S} (h : CylJoined α.data x y) : CylJoined β.data (f.φ.φ x) (f.φ.φ y) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (h.imp (Or.imp (f.isIface_iff _ _).2 (f.isIface_iff _ _).2) (Or.imp (f.isCylPair_iff _ _).2 (f.isCylPair_iff _ _).2))

theorem Building.Iso.cylJoined_iff {x y : α.dom.S} : CylJoined β.data (f.φ.φ x) (f.φ.φ y) ↔ CylJoined α.data x y := by
  refine ⟨fun h => ?_, f.cylJoined⟩
  have h1 := f.symm.cylJoined h
  change CylJoined α.data (f.φ.symm.φ (f.φ.φ x)) (f.φ.symm.φ (f.φ.φ y)) at h1
  rwa [f.φ.symm_φ_apply, f.φ.symm_φ_apply] at h1

end IsoLemmas

/-! ## 2. The ends of the pieces in the chart -/

section Class

variable {p : Building H 3 (δ.δ 0).δ} [p.Partition] {X : ChartData δ} {Xb : p.floorPieces → ChartData δ} (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem))

theorem placeOf_not_trivial (e : Σ b, (NodedSurface.sigma (Xb b).Y).S) : ¬ X.B.IsTrivialCyl (placeOf Φ Φb e) := fun h => by
  have h1 := (Building.isTrivialCyl_iso (readIso Φ) (placeOf Φ Φb e)).2 h
  rw [readIso_placeOf] at h1
  exact not_isTrivialCyl_ptAt Φb _ _ h1

theorem placeOf_mem_punct (e : chartEnds Xb) : placeOf Φ Φb e.1 ∈ X.B.punct := by
  have h1 : (readIso Φ).φ.φ (placeOf Φ Φb e.1) ∈ p.data.punct := by
    rw [readIso_placeOf]
    rcases chartEnds_mem e with h | h
    · exact Or.inr ((mem_negAll_ptAt Φb _ _).2 h)
    · exact Or.inl ((mem_posAll_ptAt Φb _ _).2 h)
  exact h1.imp ((readIso Φ).mem_posAll _).1 ((readIso Φ).mem_negAll _).1

/-- Every puncture off the trivial cylinders is an end of a piece. -/
theorem exists_place {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ X.B.punct) (ht : ¬ X.B.IsTrivialCyl z) : ∃ e : chartEnds Xb, placeOf Φ Φb e.1 = z := by
  have h1 : ¬ p.data.IsTrivialCyl ((readIso Φ).φ.φ z) := fun h => ht ((Building.isTrivialCyl_iso (readIso Φ) z).1 h)
  obtain ⟨b, h2⟩ := Building.exists_pieceSet h1
  have h : range (p.pieceIncl b) = Building.pieceSet b := p.dom.range_incl _
  obtain ⟨y, hy⟩ := h.superset h2
  obtain ⟨Ξ, h3⟩ := exists_centreIso Φb b
  obtain ⟨s, rfl⟩ := Ξ.φ.surjective y
  have h4 : ptAt Φb b s = (readIso Φ).φ.φ z := (h3 s).trans hy
  have h5 : s ∈ (Xb b).B.neg ∪ (Xb b).B.pos := by
    rcases hz with hz | hz
    · exact Or.inr ((mem_posAll_ptAt Φb b s).1 (h4 ▸ ((readIso Φ).mem_posAll z).2 hz))
    · exact Or.inl ((mem_negAll_ptAt Φb b s).1 (h4 ▸ ((readIso Φ).mem_negAll z).2 hz))
  exact ⟨⟨⟨b, s⟩, h5⟩, (readIso Φ).φ.injective ((readIso_placeOf Φ Φb ⟨b, s⟩).trans h4)⟩

theorem diskPt_zero (e : chartEnds Xb) : diskPt e 0 = e.1 := Sigma.ext rfl (heq_of_eq (free_symm_zero (chartEnds_mem e)))

omit [T2Space Q] in
/-- Two punctures of a trivial cylinder are equal or a pair. -/
theorem _root_.SFT.BuildingData.IsBuilding.eq_or_cylPair {S : NodedSurface} {B : BuildingData H S} {k : ℕ} {δ₀ : OrbitsStar H → ℝ} (hB : B.IsBuilding k δ₀) {z q : S.S} (ht : B.IsTrivialCyl z) (hz : z ∈ B.punct) (hq : q ∈ B.punct) (h : q ∈ connectedComponent z) :
    q = z ∨ B.IsCylPair z q ∨ B.IsCylPair q z := by
  obtain ⟨z₁, -, z₂, -, -, -, -, -, h1, h2⟩ := IsTrivialCyl.exists_punct hB ht
  have hq' : B.IsTrivialCyl q := ht.of_mem h
  have h3 : z ∈ connectedComponent q := connectedComponent_eq h ▸ mem_connectedComponent
  rcases hz with hz | hz <;> rcases hq with hq | hq
  · exact Or.inl ((h1 q hq h).trans (h1 z hz mem_connectedComponent).symm)
  · exact Or.inr (Or.inr ⟨hq, hz, h3, hq'⟩)
  · exact Or.inr (Or.inl ⟨hz, hq, h, ht⟩)
  · exact Or.inl ((h2 q hq h).trans (h2 z hz mem_connectedComponent).symm)

/-! ## 3. The sets of a class -/

/-- **The trivial cylinders and the discs of radius `t`** around the ends of the pieces which belong to `P`. -/
def punctSet (t : ℝ) (P : (NodedSurface.sigma X.Y).S → Prop) : Set (NodedSurface.sigma X.Y).S :=
  {y | X.B.IsTrivialCyl y ∧ ∃ q ∈ X.B.punct, q ∈ connectedComponent y ∧ P q} ∪ ⋃ e ∈ {e : chartEnds Xb | P (placeOf Φ Φb e.1)}, (fun ζ => placeOf Φ Φb (diskPt e ζ)) '' ball 0 t

/-- The circles of radius `t` around all ends. -/
def punctRim (t : ℝ) : Set (NodedSurface.sigma X.Y).S := ⋃ e : chartEnds Xb, (fun ζ => placeOf Φ Φb (diskPt e ζ)) '' sphere 0 t

/-- **A class of punctures**, which is closed under the pairs of trivial cylinders and under the interface pairs which are glued in `x`. -/
structure IsPunctClass (x : X.Sp 0) (P : (NodedSurface.sigma X.Y).S → Prop) : Prop where
  iface : ∀ z z', X.B.IsIface z z' ∨ X.B.IsIface z' z → (gluePar x.1).at' z ≠ 0 → P z → P z'
  cyl : ∀ z z', X.B.IsCylPair z z' ∨ X.B.IsCylPair z' z → P z → P z'

variable {Φ Φb} {t : ℝ} {P : (NodedSurface.sigma X.Y).S → Prop}

theorem isOpen_component_set : IsOpen {y | X.B.IsTrivialCyl y ∧ ∃ q ∈ X.B.punct, q ∈ connectedComponent y ∧ P q} := by
  have : LocallyConnectedSpace (NodedSurface.sigma X.Y).S := ChartedSpace.locallyConnectedSpace E2 _
  refine isOpen_iff_mem_nhds.2 fun y hy => ?_
  filter_upwards [isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := y))] with w hw
  exact ⟨hy.1.of_mem hw, by rw [← connectedComponent_eq hw]; exact hy.2⟩

theorem isClosed_component_set : IsClosed {y | X.B.IsTrivialCyl y ∧ ∃ q ∈ X.B.punct, q ∈ connectedComponent y ∧ P q} := by
  have : LocallyConnectedSpace (NodedSurface.sigma X.Y).S := ChartedSpace.locallyConnectedSpace E2 _
  refine ⟨isOpen_iff_mem_nhds.2 fun y hy => ?_⟩
  filter_upwards [isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := y))] with w hw h
  exact hy ⟨h.1.of_mem (connectedComponent_eq hw ▸ mem_connectedComponent), by rw [connectedComponent_eq hw]; exact h.2⟩

theorem isOpen_punctSet (h1 : t < 1) : IsOpen (punctSet Φ Φb t P) := by
  refine isOpen_component_set.union (isOpen_biUnion fun e _ => ?_)
  have h2 := (isOpenEmbedding_placeOf Φ Φb).isOpenMap _ (isOpen_diskPt e (ball_subset_closedBall.trans (closedBall_subset_closedBall h1.le)) isOpen_ball)
  rwa [image_image] at h2

theorem continuousOn_place (e : chartEnds Xb) : ContinuousOn (fun ζ => placeOf Φ Φb (diskPt e ζ)) (closedBall 0 1) := (isOpenEmbedding_placeOf Φ Φb).continuous.comp_continuousOn (continuousOn_diskPt e)

theorem isClosed_punctSet (_h0 : 0 < t) (h1 : t < 1) : IsClosed (punctSet Φ Φb t P ∪ punctRim Φ Φb t) := by
  have h2 : punctSet Φ Φb t P ∪ punctRim Φ Φb t = {y | X.B.IsTrivialCyl y ∧ ∃ q ∈ X.B.punct, q ∈ connectedComponent y ∧ P q} ∪ ((⋃ e ∈ {e : chartEnds Xb | P (placeOf Φ Φb e.1)}, (fun ζ => placeOf Φ Φb (diskPt e ζ)) '' closedBall 0 t) ∪ punctRim Φ Φb t) := by
    unfold punctSet
    rw [union_assoc]
    congr 1
    ext y
    constructor
    · rintro (h | h)
      · obtain ⟨e, he, ζ, h3, rfl⟩ := mem_iUnion₂.1 h
        exact Or.inl (mem_iUnion₂.2 ⟨e, he, ζ, ball_subset_closedBall h3, rfl⟩)
      · exact Or.inr h
    · rintro (h | h)
      · obtain ⟨e, he, ζ, h3, rfl⟩ := mem_iUnion₂.1 h
        rcases (mem_closedBall_zero_iff.1 h3).lt_or_eq with h4 | h4
        · exact Or.inl (mem_iUnion₂.2 ⟨e, he, ζ, mem_ball_zero_iff.2 h4, rfl⟩)
        · exact Or.inr (mem_iUnion.2 ⟨e, ζ, mem_sphere_zero_iff_norm.2 h4, rfl⟩)
      · exact Or.inr h
  rw [h2]
  refine isClosed_component_set.union (((toFinite _).isClosed_biUnion fun e _ => ?_).union (isClosed_iUnion_of_finite fun e => ?_))
  · exact ((isCompact_closedBall _ _).image_of_continuousOn ((continuousOn_place e).mono (closedBall_subset_closedBall h1.le))).isClosed
  · exact ((isCompact_sphere _ _).image_of_continuousOn ((continuousOn_place e).mono (sphere_subset_closedBall.trans (closedBall_subset_closedBall h1.le)))).isClosed

/-- **A puncture in the set of a class** belongs to the class. -/
theorem of_mem_punctSet {x : X.Sp 0} (hP : IsPunctClass x P) (h1 : t < 1) {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ X.B.punct) (h : z ∈ punctSet Φ Φb t P) : P z := by
  rcases h with ⟨h2, q, h3, h4, h5⟩ | h
  · rcases X.hB.eq_or_cylPair h2 hz h3 h4 with rfl | h6
    · exact h5
    · exact hP.cyl q z h6.symm h5
  · obtain ⟨e, he, ζ, h2, rfl⟩ := mem_iUnion₂.1 h
    rw [mem_ball_zero_iff] at h2
    by_cases h0 : ζ = 0
    · have h3 : diskPt e ζ = e.1 := by rw [h0, diskPt_zero]
      change P (placeOf Φ Φb (diskPt e ζ))
      rw [h3]; exact he
    · exact absurd (Or.inl hz) (placeOf_notMem Φ Φb (diskPt_notMem e (h2.trans h1) h0))

/-- A point in the disc of an end which lies in the set of a class. -/
theorem of_disk_mem_punctSet {e : chartEnds Xb} (h1 : t < 1) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) (h : placeOf Φ Φb (diskPt e ζ) ∈ punctSet Φ Φb t P) : P (placeOf Φ Φb e.1) := by
  rcases h with h | h
  · exact absurd h.1 (placeOf_not_trivial Φ Φb _)
  · obtain ⟨e', he, ζ', h2, h3⟩ := mem_iUnion₂.1 h
    obtain ⟨rfl, -⟩ := diskPt_injective ((mem_ball_zero_iff.1 h2).trans h1).le hζ (placeOf_injective Φ Φb h3)
    exact he

/-! ## 4. The sets of a class near the centre -/

/-- The end `e` of a piece as an end of the chart `X`. -/
def endOf (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)) (e : chartEnds Xb) : Ends X.B := ⟨placeOf Φ Φb e.1, Or.inl (placeOf_mem_punct Φ Φb e)⟩

/-- The discs of radius `t` around the ends of the pieces lie in the discs of the chart `X`, and contain the discs of radius `ε₀` of the chart `X`. -/
structure IsSeparated (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)) (t ε₀ : ℝ) : Prop where
  t_pos : 0 < t
  t_lt : t < 1
  ε_pos : 0 < ε₀
  ε_le : ε₀ ≤ 1
  sub : ∀ e ζ, ‖ζ‖ ≤ t → placeOf Φ Φb (diskPt e ζ) ∈ X.𝓕.𝔅.ends.D (endOf Φ Φb e)
  sup : ∀ e, ∀ q ∈ X.𝓕.𝔅.ends.D (endOf Φ Φb e), ‖X.𝓕.𝔅.ends.h (endOf Φ Φb e) q‖ < ε₀ → ∃ ζ : ℂ, ‖ζ‖ < t ∧ placeOf Φ Φb (diskPt e ζ) = q

variable {ε₀ : ℝ} (hs : IsSeparated Φ Φb t ε₀)
include hs

theorem isClassSet {x : X.Sp 0} (hP : IsPunctClass x P) :
    IsClassSet X.𝓕.𝔅.ends (endPairs X.B (gluePar x.1) univ) ε₀ (punctSet Φ Φb t P) (punctRim Φ Φb t) fun e => e.1 ∈ X.B.punct ∧ P e.1 where
  isOpen := isOpen_punctSet hs.t_lt
  isClosed := isClosed_punctSet hs.t_pos hs.t_lt
  of_mem e he h0 q hq hC := by
    rcases hC with ⟨h2, w, h3, h4, h5⟩ | h
    · have : LocallyConnectedSpace (NodedSurface.sigma X.Y).S := ChartedSpace.locallyConnectedSpace E2 _
      have h6 : e.1 ∈ connectedComponent q := (mem_disc_iff ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩ hq).1 mem_connectedComponent
      have h7 : e.1 ∈ X.B.punct := by
        obtain ⟨-, z, hz, z', hz', -, h8, -⟩ := h2
        rcases h8.subset ⟨Or.inr he.1, h6⟩ with h9 | h9
        · rw [h9]; exact Or.inl hz
        · rw [h9]; exact Or.inr hz'
      refine ⟨h7, ?_⟩
      have h8 : w ∈ connectedComponent e.1 := by rw [← connectedComponent_eq h6]; exact h4
      rcases X.hB.eq_or_cylPair (h2.of_mem h6) h7 h3 h8 with rfl | h9
      · exact h5
      · exact hP.cyl w _ h9.symm h5
    · obtain ⟨e', he', ζ, h2, rfl⟩ := mem_iUnion₂.1 h
      obtain rfl := (isDiscs_ends (𝔅 := X.𝓕.𝔅) isClopen_univ univ fun _ _ => mem_univ _).disj e trivial _ trivial _ hq (hs.sub e' ζ (mem_ball_zero_iff.1 h2).le)
      exact ⟨placeOf_mem_punct Φ Φb e', he'⟩
  partner e he h0 := by
    rintro ⟨h1, h2⟩
    have hn := endPairs_mem_nodes he
    have h3 : ∀ z', X.B.IsIface e.1 z' ∨ X.B.IsIface z' e.1 → z' = ((endPairs X.B (gluePar x.1) univ).σ e).1 := fun z' h => by
      have h4 : s(e.1, z') ∈ (NodedSurface.sigma X.Y).nodes := h.elim (fun h => h.1) fun h => Sym2.eq_swap ▸ h.1
      exact Sym2.congr_right.1 ((NodedSurface.sigma X.Y).disjoint _ h4 _ hn e.1 (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _))
    have hf := fun h => disjoint_left.1 X.hB.free_nodal h he.1
    have h5 : ∃ z', X.B.IsIface e.1 z' ∨ X.B.IsIface z' e.1 := by
      rcases h1 with (h1 | ⟨z', h1⟩) | (h1 | ⟨z', h1⟩)
      · exact absurd (Or.inr h1) hf
      · exact ⟨z', Or.inl h1⟩
      · exact absurd (Or.inl (Or.inl h1)) hf
      · exact ⟨z', Or.inr h1⟩
    obtain ⟨z', h5⟩ := h5
    rw [← h3 z' h5]
    exact ⟨h5.elim (fun h => Or.inr (Or.inr ⟨_, h⟩)) fun h => Or.inl (Or.inr ⟨_, h⟩), hP.iface e.1 z' h5 he.2.1 h2⟩
  mem e he h0 := by
    rintro ⟨h1, h2⟩ q hq h3
    by_cases ht : X.B.IsTrivialCyl e.1
    · have : LocallyConnectedSpace (NodedSurface.sigma X.Y).S := ChartedSpace.locallyConnectedSpace E2 _
      have h6 : q ∈ connectedComponent e.1 := (mem_disc_iff ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩ hq).2 mem_connectedComponent
      exact Or.inl ⟨ht.of_mem h6, e.1, h1, by rw [← connectedComponent_eq h6]; exact mem_connectedComponent, h2⟩
    · obtain ⟨e', he'⟩ := exists_place Φ Φb h1 ht
      obtain rfl : endOf Φ Φb e' = e := Subtype.ext he'
      obtain ⟨ζ, h4, rfl⟩ := hs.sup e' q hq h3
      exact Or.inr (mem_iUnion₂.2 ⟨e', h2, ζ, mem_ball_zero_iff.2 h4, rfl⟩)

omit hs in
/-- A puncture in the domain of the projection does not lie deep in a neck, and it is not glued. -/
theorem punct_shallow {x : X.Sp 0} {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts) (hd : z ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1)) : z ∈ shallowDom X.𝓕.𝔅.ends (endPairs X.B (gluePar x.1) univ) ε₀ := by
  have h1 : z ∈ (endPairs X.B (gluePar x.1) univ).dom X.𝓕.𝔅.ends 1 univ := by rw [dom_ends X.hB (gluePart_univ _)]; exact ⟨mem_univ z, hd⟩
  refine ⟨h1, fun e he h0 hze => ?_⟩
  have h2 : z ∈ X.𝓕.𝔅.ends.D ⟨z, hz⟩ := mem_ends_symm.2 ⟨0, by rw [norm_zero]; exact one_pos, chart_symm_zero_of hz⟩
  obtain rfl := (isDiscs_ends (𝔅 := X.𝓕.𝔅) isClopen_univ univ fun _ _ => mem_univ _).disj _ trivial _ trivial z h2 hze
  have h3 := h1.2 _ he h0 hze
  have h4 : X.𝓕.𝔅.ends.h ⟨z, hz⟩ z = 0 := by
    have h5 := ends_h_symm (𝔅 := X.𝓕.𝔅) ⟨z, hz⟩ (w := 0) (by rw [norm_zero]; exact zero_le_one)
    rwa [chart_symm_zero_of hz] at h5
  rw [h4, norm_zero, mul_zero] at h3
  exact absurd h3 (norm_nonneg _).not_gt

/-- **Connected sets which avoid the circles of radius `t`** and meet the set of a class lie in the set of this class. -/
theorem subset_punctSet {x : X.Sp 0} (hx : x ∈ X.O) (hc : ∀ e ∈ (endPairs X.B (gluePar x.1) univ).A, ‖(gluePar x.1).at' e.1‖ < ε₀ ^ 2) (hP : IsPunctClass x P) {M : Set (X.glued x hx).dom.S} (hM : IsPreconnected M)
    (hF : ∀ q ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1), q ∈ punctRim Φ Φb t → X.pr x q ∉ M) (h : ∃ q ∈ shallowDom X.𝓕.𝔅.ends (endPairs X.B (gluePar x.1) univ) ε₀, q ∈ punctSet Φ Φb t P ∧ X.pr x q ∈ M) :
    ∀ q ∈ shallowDom X.𝓕.𝔅.ends (endPairs X.B (gluePar x.1) univ) ε₀, X.pr x q ∈ M → q ∈ punctSet Φ Φb t P := by
  have hfin : Finite (Ends X.B) := (X.hB.finite_punct.union (NodedSurface.sigma X.Y).finite_nodalPts).to_subtype
  have hk := X.𝓕.agrees_parO x
  have hG := isEndGluing_proj (𝔅 := X.𝓕.𝔅) X.hB hk (gluePart_univ (gluePar x.1))
  rw [image_proj_univ hk] at hG
  have hd := dom_ends (𝔅 := X.𝓕.𝔅) X.hB (gluePart_univ (gluePar x.1))
  rw [univ_inter] at hd
  refine IsEndGluing.subset_class hG hs.ε_pos (fun e he => ?_) (by rw [hd]; exact MultiDisks.isOpen_dom) (fun U hU ho => MultiDisks.isOpen_image hk ho (by rwa [hd] at hU)) hc (isClassSet hs hP) hM (by rw [hd]; exact hF) h
  have h1 := (isTop_ends (𝔅 := X.𝓕.𝔅) univ).isClosed e trivial (‖(gluePar x.1).at' e.1‖ / ε₀) (by
    rw [div_lt_one hs.ε_pos]
    have := hs.ε_pos; have := hs.ε_le
    exact (hc e he).trans_le (by nlinarith))
  refine (Set.ext fun q => and_congr_right fun _ => ?_ : _ = {p | p ∈ X.𝓕.𝔅.ends.D e ∧ ‖X.𝓕.𝔅.ends.h e p‖ ≤ ‖(gluePar x.1).at' e.1‖ / ε₀}) ▸ h1
  exact (le_div_iff₀ hs.ε_pos).symm

end Class

end SFT
