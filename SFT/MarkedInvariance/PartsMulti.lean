import SFT.Invariance.UnionPieces
import SFT.Invariance.SphereOnto
import SFT.MarkedInvariance.NoCylNear
import SFT.MarkedInvariance.PartsContinuous
import SFT.MarkedInvariance.UnionMeasure

/-!
# The pairs of a component and its complement, as a map with several values

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 8.2 and 11.1.

Let `x` be a building with one floor and with one constant sphere `c` with three marked points. For each connected part `x_i ≠ c` there are the two buildings `x_i ⊔ c` and `(x ∖ x_i) ⊔ c`.

* `Building.pieceClass`: the class of the union of the connected parts in `D`.
* `Building.partPairs`: the finite family of the pairs `([x_i ⊔ c], [(x ∖ x_i) ⊔ c])`, with multiplicities; `partPairs_iso`: it depends on the class of the building only.
* **`exists_pairs_setup`**: the pairs of all buildings near `x`, in one system of compatible charts.
* **`eventually_partPairs`, `isContMultiAt_partPairs`**: the family depends continuously on the building, in the sense of `IsContMultiAt`. Nodes are allowed.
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

local instance pieceIdxFintypeMulti (X : NodedSurface) : Fintype X.PieceIdx := Fintype.ofFinite _

namespace Building

/-- **The class of the union of the connected parts in `D`**; the class of the building itself, if this union is not a part. -/
def pieceClass (α : Building H 3 (δ.δ 0).δ) (D : Set α.dom.PieceIdx) : BldSpace δ := by
  classical
  exact if h : α.data.IsPart (α.dom.pieceOf ⁻¹' D) 0 0 then buildingClass δ (part h) else buildingClass δ α

theorem pieceClass_eq {α : Building H 3 (δ.δ 0).δ} {D : Set α.dom.PieceIdx} (h : α.data.IsPart (α.dom.pieceOf ⁻¹' D) 0 0) : pieceClass α D = buildingClass δ (part h) := dif_pos h

theorem pieceClass_of_not {α : Building H 3 (δ.δ 0).δ} {D : Set α.dom.PieceIdx} (h : ¬ α.data.IsPart (α.dom.pieceOf ⁻¹' D) 0 0) : pieceClass α D = buildingClass δ α := dif_neg h

/-- Isomorphisms preserve the classes of the unions of connected parts. -/
theorem pieceClass_iso {α β : Building H 3 (δ.δ 0).δ} (f : Iso α β) {κ : α.dom.PieceIdx ≃ β.dom.PieceIdx} (hκ : ∀ y, κ (α.dom.pieceOf y) = β.dom.pieceOf (f.φ.φ y)) (D : Set α.dom.PieceIdx) : pieceClass β (κ '' D) = pieceClass α D := by
  have h1 : f.φ.φ '' (α.dom.pieceOf ⁻¹' D) = β.dom.pieceOf ⁻¹' (κ '' D) := by
    ext z
    obtain ⟨y, rfl⟩ := f.φ.φ.surjective z
    constructor
    · rintro ⟨y', hy', e⟩
      exact f.φ.φ.injective e ▸ (⟨_, hy', hκ y'⟩ : β.dom.pieceOf (f.φ.φ y') ∈ κ '' D)
    · rintro ⟨i, hi, e⟩
      exact ⟨y, (congrArg (· ∈ D) (κ.injective (e.trans (hκ y).symm))).mp hi, rfl⟩
  by_cases h : α.data.IsPart (α.dom.pieceOf ⁻¹' D) 0 0
  · have h2 : β.data.IsPart (β.dom.pieceOf ⁻¹' (κ '' D)) 0 0 := h1 ▸ isPart_image f h
    rw [pieceClass_eq h, pieceClass_eq h2]
    exact (buildingClass_eq.2 ⟨restrIso f h h2 h1⟩).symm
  · have h2 : ¬ β.data.IsPart (β.dom.pieceOf ⁻¹' (κ '' D)) 0 0 := fun h2 => h (by
      have h3 := isPart_image f.symm h2
      have e : f.symm.φ.φ '' (β.dom.pieceOf ⁻¹' (κ '' D)) = α.dom.pieceOf ⁻¹' D := (congrArg (f.symm.φ.φ '' ·) h1.symm).trans (image_image_symm f.symm (α.dom.pieceOf ⁻¹' D))
      exact (congrArg (fun S => α.data.IsPart S 0 0) e).mp h3)
    rw [pieceClass_of_not h, pieceClass_of_not h2]
    exact (buildingClass_eq.2 ⟨f⟩).symm

/-- The connected parts with the invariant of a constant sphere with three marked points. -/
def spheres (α : Building H 3 (δ.δ 0).δ) : Set α.dom.PieceIdx := {i | α.connInv i = sphereInv}

open Classical in
/-- The other connected parts. -/
def nonSpheres (α : Building H 3 (δ.δ 0).δ) : Finset α.dom.PieceIdx := Finset.univ.filter fun i => i ∉ α.spheres

theorem mem_nonSpheres {α : Building H 3 (δ.δ 0).δ} {i : α.dom.PieceIdx} : i ∈ α.nonSpheres ↔ i ∉ α.spheres := by simp [nonSpheres]

/-- **The pairs `([x_i ⊔ c], [(x ∖ x_i) ⊔ c])`** for all connected parts `x_i` which are not constant spheres with three marked points, with multiplicities. -/
def partPairs (α : Building H 3 (δ.δ 0).δ) : Multiset (BldSpace δ × BldSpace δ) := α.nonSpheres.val.map fun i => (α.pieceClass (insert i α.spheres), α.pieceClass {i}ᶜ)

theorem mem_spheres_iso {α β : Building H 3 (δ.δ 0).δ} (f : Iso α β) {κ : α.dom.PieceIdx ≃ β.dom.PieceIdx} (hκ : ∀ y, κ (α.dom.pieceOf y) = β.dom.pieceOf (f.φ.φ y)) (i : α.dom.PieceIdx) : κ i ∈ β.spheres ↔ i ∈ α.spheres := by
  obtain ⟨y, rfl⟩ := α.exists_pieceOf i
  rw [hκ]
  exact iff_of_eq (congrArg (· = sphereInv) (connInv_iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt y))

/-- The pairs of a building in terms of the connected parts of another one, for a bijection of the connected parts which preserves the spheres. -/
theorem partPairs_eq_map {α β : Building H 3 (δ.δ 0).δ} (κ : α.dom.PieceIdx ≃ β.dom.PieceIdx) (hs : ∀ i, κ i ∈ β.spheres ↔ i ∈ α.spheres) {f : α.dom.PieceIdx → BldSpace δ × BldSpace δ}
    (h : ∀ i, i ∉ α.spheres → (β.pieceClass (κ '' insert i α.spheres), β.pieceClass (κ '' {i}ᶜ)) = f i) : β.partPairs = α.nonSpheres.val.map f := by
  classical
  have h1 : β.nonSpheres.val = α.nonSpheres.val.map κ := by
    have h2 : β.nonSpheres = α.nonSpheres.map κ.toEmbedding := by
      ext j
      obtain ⟨i, rfl⟩ := κ.surjective j
      simp [mem_nonSpheres, hs]
    rw [h2]; rfl
  have h3 : κ '' α.spheres = β.spheres := by
    ext j
    obtain ⟨i, rfl⟩ := κ.surjective j
    rw [κ.injective.mem_set_image, hs]
  unfold partPairs
  rw [h1, Multiset.map_map]
  refine Multiset.map_congr rfl fun i hi => ?_
  rw [← h i (mem_nonSpheres.1 hi), image_insert_eq, h3, image_compl_eq κ.bijective, image_singleton]
  rfl

/-- **The pairs depend on the class of the building only.** -/
theorem partPairs_iso {α β : Building H 3 (δ.δ 0).δ} (f : Iso α β) : α.partPairs = β.partPairs := by
  obtain ⟨κ, hκ⟩ := exists_pieces_equiv f
  exact (partPairs_eq_map κ (mem_spheres_iso f hκ) fun i _ => by rw [pieceClass_iso f hκ, pieceClass_iso f hκ]).symm

/-- A connected part is a constant sphere with three marked points if and only if the building which it forms has the area `0`, the Euler characteristic `2` and three marked points. -/
theorem mem_spheres_iff_part {α : Building H 3 (δ.δ 0).δ} {i : α.dom.PieceIdx} (h : α.data.IsPart (α.dom.pieceOf ⁻¹' {i}) 0 0) : i ∈ α.spheres ↔ (part h).data.partInv univ = (0, 2, 3) := by
  have h1 : (part h).data.partInv univ = α.data.partInv (α.connSet i) := partInv_restrict α le_rfl (δ.δ 0).pos h
  rw [h1]
  exact connInv_eq_sphereInv_iff le_rfl (δ.δ 0).pos i

end Building

namespace Building

/-- The union of the part `i` and the spheres, as an index of `exists_pieces_setup`. -/
def compIdx (α : Building H 3 (δ.δ 0).δ) (i : α.dom.PieceIdx) : {D : Set α.dom.PieceIdx // D.Nonempty} := ⟨insert i α.spheres, insert_nonempty i _⟩

/-- The union of all parts except `i`, as an index of `exists_pieces_setup`, if there is a sphere. -/
def restIdx {α : Building H 3 (δ.δ 0).δ} (hs : α.spheres.Nonempty) (i : α.dom.PieceIdx) : {D : Set α.dom.PieceIdx // D.Nonempty} := ⟨{i}ᶜ ∪ α.spheres, hs.inr⟩

theorem restIdx_val {α : Building H 3 (δ.δ 0).δ} (hs : α.spheres.Nonempty) {i : α.dom.PieceIdx} (hi : i ∉ α.spheres) : (restIdx hs i).1 = {i}ᶜ := union_eq_left.2 fun _ hj e => hi (e ▸ hj)

end Building

set_option maxHeartbeats 1600000 in
-- the types of the charts are large
/-- **The pairs of the buildings near `α`**: in the charts of `exists_pieces_setup` the pairs of the building over `y` are, with multiplicities, the classes `cutClass y` for the two unions, one pair for each component `i` of `α` which is not a sphere. -/
theorem exists_pairs_setup {R : CRRep δ} {x : R.S.A.X.PObj.Level 1} (hx : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) {α : Building H 3 (δ.δ 0).δ} (hα : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (h0 : α.data.top = 0) (hcyl : ∀ z, ¬ α.data.IsTrivialCyl z) (hs : α.spheres.Nonempty) :
    ∃ (F : UnionSetup R x {D : Set α.dom.PieceIdx // D.Nonempty}) (U : Set (F.X.Var 0)) (G : F.GermDom U) (g : Building.Iso (bld F.hB) α),
      (∀ D, g.φ.φ '' range (F.e D) = α.dom.pieceOf ⁻¹' D.1) ∧ (∀ D, R.g (R.S.A.X.PObj.levelVal 1 (F.xb D)) = buildingClass δ (Building.part (Building.isPart_pieces h0 hcyl D.2))) ∧
      ∀ᶠ y in 𝓝 (R.S.A.X.PObj.levelVal 1 x), y ∈ F.T.V ∧ (F.T.bld y).partPairs = α.nonSpheres.val.map fun i => (UnionSetup.cutClass G (compIdx α i) y, UnionSetup.cutClass G (restIdx hs i) y) := by
  classical
  have K := exists_pieces_setup hx hα h0 hcyl
  obtain ⟨F, K⟩ := K
  obtain ⟨U, K⟩ := K
  obtain ⟨G, K⟩ := K
  obtain ⟨g, K⟩ := K
  obtain ⟨j, K⟩ := K
  obtain ⟨h1, h2, hev⟩ := K
  refine ⟨F, U, G, g, ?_⟩
  refine ⟨h1, h2, ?_⟩
  -- the invariants of the connected parts do not change
  have hinv : ∀ i : α.dom.PieceIdx, ∀ᶠ y in 𝓝 (R.S.A.X.PObj.levelVal 1 x), UnionSetup.cutClass G ⟨{i}, singleton_nonempty i⟩ y ∈ classSet δ (part (isPart_pieces h0 hcyl (singleton_nonempty i))).cls := fun i =>
    (UnionSetup.continuousAt_cutClass G ⟨{i}, singleton_nonempty i⟩).eventually_mem ((isClopen_classSet (δ := δ) (part (isPart_pieces h0 hcyl (singleton_nonempty i))).cls).2.mem_nhds
      ((congrArg (· ∈ classSet δ (part (isPart_pieces h0 hcyl (singleton_nonempty i))).cls) ((UnionSetup.cutClass_center G ⟨{i}, singleton_nonempty i⟩).trans (h2 ⟨{i}, singleton_nonempty i⟩))).mpr (mem_classSet_iff.2 rfl)))
  filter_upwards [hev, eventually_all.2 hinv] with y hy h3
  obtain ⟨hyT, hy⟩ := hy
  refine ⟨hyT, ?_⟩
  have hidx : ∀ ζ : (F.T.bld y).dom.S, ∀ i, (F.T.bld y).dom.pieceOf ζ = idxEquiv (F.T.pt y).2 i ↔ ζ.1 = i := pieceOf_eq_idx (F.T.pt y).2
  let κ : α.dom.PieceIdx ≃ (F.T.bld y).dom.PieceIdx := j.trans (idxEquiv (F.T.pt y).2)
  have hκ : ∀ D : Set α.dom.PieceIdx, (F.T.bld y).dom.pieceOf ⁻¹' (κ '' D) = {ζ | ζ.1 ∈ j '' D} := fun D => by
    ext ζ
    constructor
    · rintro ⟨i, hi, e⟩; exact ⟨i, hi, ((hidx ζ (j i)).1 e.symm).symm⟩
    · rintro ⟨i, hi, e⟩; exact ⟨i, hi, ((hidx ζ (j i)).2 e.symm).symm⟩
  have hcD : ∀ D : {D : Set α.dom.PieceIdx // D.Nonempty}, ∃ hp : (F.T.bld y).data.IsPart ((F.T.bld y).dom.pieceOf ⁻¹' (κ '' D.1)) 0 0, buildingClass δ (part hp) = UnionSetup.cutClass G D y := fun D => by
    rw [hκ D.1]; exact hy D
  have hcD' : ∀ D : {D : Set α.dom.PieceIdx // D.Nonempty}, (F.T.bld y).pieceClass (κ '' D.1) = UnionSetup.cutClass G D y := fun D => by
    obtain ⟨hp, e⟩ := hcD D
    exact (pieceClass_eq hp).trans e
  refine partPairs_eq_map κ (fun i => ?_) fun i hi => ?_
  · obtain ⟨hp, e⟩ := hcD ⟨{i}, singleton_nonempty i⟩
    have h4 := h3 i
    rw [← e] at h4
    have h5 := partInv_eq_of_inv (inv_eq_of_cls (mem_classSet_iff.1 h4))
    have h6 : ∀ S, S = ({κ i} : Set (F.T.bld y).dom.PieceIdx) → ∀ hp : (F.T.bld y).data.IsPart ((F.T.bld y).dom.pieceOf ⁻¹' S) 0 0, κ i ∈ (F.T.bld y).spheres ↔ (part hp).data.partInv univ = (0, 2, 3) := by
      rintro _ rfl hp; exact mem_spheres_iff_part hp
    rw [h6 _ image_singleton hp, h5.1]
    exact (mem_spheres_iff_part _).symm
  · exact Prod.ext (hcD' (compIdx α i)) ((congrArg (fun S => (F.T.bld y).pieceClass (κ '' S)) (restIdx_val hs hi)).symm.trans (hcD' (restIdx hs i)))

/-- **The pairs of a component and its complement depend continuously on the building**: if `α` is a smooth building with one floor, with a sphere and without trivial cylinders, then for neighbourhoods `N` of the values at `α` the values at all buildings `β` near `α` correspond to those at `α`, and lie in these neighbourhoods. -/
theorem eventually_partPairs {R : CRRep δ} {x : R.S.A.X.PObj.Level 1} (hx : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) {α : Building H 3 (δ.δ 0).δ} (hα : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (h0 : α.data.top = 0) (hcyl : ∀ z, ¬ α.data.IsTrivialCyl z) (hs : α.spheres.Nonempty)
    {N : BldSpace δ × BldSpace δ → Set (BldSpace δ × BldSpace δ)} (hN : ∀ y ∈ α.partPairs, N y ∈ 𝓝 y) :
    ∀ᶠ z in @nhds (BldSpace δ) _ (buildingClass δ α), ∀ β : Building H 3 (δ.δ 0).δ, buildingClass δ β = z → Multiset.Rel (fun y₀ y => y ∈ N y₀) α.partPairs β.partPairs := by
  classical
  have K := exists_pairs_setup hx hα h0 hcyl hs
  obtain ⟨F, K⟩ := K
  obtain ⟨U, K⟩ := K
  obtain ⟨G, K⟩ := K
  obtain ⟨g, K⟩ := K
  obtain ⟨-, h2, hev⟩ := K
  have hc : ∀ i ∉ α.spheres, (UnionSetup.cutClass G (compIdx α i) (R.S.A.X.PObj.levelVal 1 x), UnionSetup.cutClass G (restIdx hs i) (R.S.A.X.PObj.levelVal 1 x)) = (α.pieceClass (insert i α.spheres), α.pieceClass {i}ᶜ) := fun i hi => by
    refine Prod.ext ?_ ?_
    · exact (UnionSetup.cutClass_center G _).trans ((h2 _).trans (pieceClass_eq (isPart_pieces h0 hcyl (compIdx α i).2)).symm)
    · exact (UnionSetup.cutClass_center G _).trans ((h2 _).trans ((pieceClass_eq (isPart_pieces h0 hcyl (restIdx hs i).2)).symm.trans (congrArg α.pieceClass (restIdx_val hs hi))))
  have hpair : ∀ i, ∀ᶠ y in 𝓝 (R.S.A.X.PObj.levelVal 1 x), i ∉ α.spheres → (UnionSetup.cutClass G (compIdx α i) y, UnionSetup.cutClass G (restIdx hs i) y) ∈ N (α.pieceClass (insert i α.spheres), α.pieceClass {i}ᶜ) := fun i => by
    by_cases hi : i ∈ α.spheres
    · exact .of_forall fun _ h => absurd hi h
    · have h1 := (UnionSetup.continuousAt_cutClass G (compIdx α i)).prodMk (UnionSetup.continuousAt_cutClass G (restIdx hs i))
      have h3 := h1.eventually_mem (by rw [hc i hi]; exact hN _ (Multiset.mem_map.2 ⟨i, mem_nonSpheres.2 hi, rfl⟩))
      filter_upwards [h3] with y hy _ using hy
  have key : ∀ᶠ y in 𝓝 (R.S.A.X.PObj.levelVal 1 x), y ∈ F.T.V ∧ Multiset.Rel (fun y₀ y => y ∈ N y₀) α.partPairs (F.T.bld y).partPairs := by
    filter_upwards [hev, eventually_all.2 hpair] with y hy h3
    refine ⟨hy.1, ?_⟩
    rw [hy.2]
    unfold partPairs
    rw [Multiset.rel_map]
    exact Multiset.rel_refl_of_refl_on fun i hi => h3 i (mem_nonSpheres.1 hi)
  -- all points near `[α]`
  rw [← hα]
  obtain ⟨W, h1, h4, h5⟩ := _root_.mem_nhds_iff.1 key
  filter_upwards [(isOpen_image_g R h4).mem_nhds ⟨_, h5, rfl⟩] with z hz β hβ
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨f⟩ := buildingClass_eq.1 ((buildingClass_bld F.T (h1 hy).1).trans hβ.symm)
  exact partPairs_iso f ▸ (h1 hy).2

/-- **The pairs of a point of the space of stable buildings.** -/
def classPairs (z : BldSpace δ) : Multiset (BldSpace δ × BldSpace δ) := (exists_buildingClass z).choose.partPairs

theorem classPairs_buildingClass (α : Building H 3 (δ.δ 0).δ) : classPairs (buildingClass δ α) = α.partPairs := by
  obtain ⟨f⟩ := buildingClass_eq.1 (exists_buildingClass (buildingClass δ α)).choose_spec
  exact partPairs_iso f

/-- **The map `z ↦ {([x_i ⊔ c], [(x ∖ x_i) ⊔ c])}` is continuous at every smooth building with one floor and without trivial cylinders**, as a map with several values. -/
theorem isContMultiAt_partPairs {R : CRRep δ} {x : R.S.A.X.PObj.Level 1} (hx : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) {α : Building H 3 (δ.δ 0).δ} (hα : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (h0 : α.data.top = 0) (hcyl : ∀ z, ¬ α.data.IsTrivialCyl z) (hs : α.spheres.Nonempty) :
    IsContMultiAt (X := BldSpace δ) (classPairs (δ := δ)) (buildingClass δ α) := fun N hN => by
  rw [classPairs_buildingClass] at hN ⊢
  filter_upwards [eventually_partPairs hx hα h0 hcyl hs hN] with z hz
  exact hz _ (exists_buildingClass z).choose_spec

end SFT
