import SFT.Building.BuildingFamily
import SFT.Building.DropCylinderGerm

/-!
# Removing trivial cylinders, 4: the domains near a building

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Lecture 8.4.

The domain of a building `B` is the disjoint union of the connected surfaces `Y c`, with all nodal pairs, also those at the interfaces, and `P` is the set of the additional points of a chart. Near `B` the domains are the members of a
`BuildingFamily B P F`.

* `BuildingData.cylPts B P c`: the points of `P` on the trivial cylinders of `Y c`. Only these points are forgotten. The points of `P` on the other components, planes and cylinders of positive area among them, are kept.
* **`three_le_building`**: `2 g + m ≥ 3` for every `Y c` with a component which is not a trivial cylinder, `m` the number of the points which are left.
* **`exists_dropChart_building`**: for every such `c` the surfaces of the family without the additional points on the trivial cylinders have stabilizations which form, with `C^∞` parameters up to `0`, a part of a universal family. The parameters of
  the family are the parameters `(a, v)` of the chart of the building, and those of the universal family are gluing constants.
* `DomainPart B Z`: a connected part `Z` of the domain cut at some of its nodal pairs, for example at the interface pairs which are not glued. The points where the domain was cut are marked points of `Z`.
* **`DomainPart.three_le`**, **`DomainPart.exists_dropGerm`**: the same for the parts, for all discs on `Z` and all almost complex structures and positions of the marked points near the given ones.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
  {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {P : Set (NodedSurface.sigma Y).S}

/-- **The additional points on the trivial cylinders of `Y c`.** -/
def BuildingData.cylPts (B : BuildingData H (NodedSurface.sigma Y)) (P : Set (NodedSurface.sigma Y).S) (c : I) : Set (Y c).S :=
  {x | (⟨c, x⟩ : (NodedSurface.sigma Y).S) ∈ P ∧ B.IsTrivialCyl ⟨c, x⟩}

private theorem trivialCyl_congr {X : NodedSurface} {B : BuildingData H X} {x y : X.S} (h : connectedComponent x = connectedComponent y) :
    B.IsTrivialCyl x ↔ B.IsTrivialCyl y := by
  unfold BuildingData.IsTrivialCyl; rw [h]

/-! ## 1. The connected surfaces of the domain -/

section

variable {k : ℕ} {δ₀ : OrbitsStar H → ℝ} (hB : B.IsBuilding k δ₀) (hP : P.Finite) (hPs : Disjoint P B.special)
include hB hP hPs

/-- **`2 g + m ≥ 3`** for every connected surface of the domain with a component which is not a trivial cylinder; the additional points on the trivial cylinders are not counted. -/
theorem three_le_building (hst : ∀ c, HasStableComponents (Y c) (piecePts (B.special ∪ P) c)) {c : I} {x₀ : (Y c).S} (h0 : ¬ B.IsTrivialCyl ⟨c, x₀⟩) :
    3 ≤ 2 * (Y c).arithGenus + ((markedPieces B P c).marks \ B.cylPts P c).ncard := by
  have hα := admissible_markedPieces hB hP hPs c
  let m : (Y c).S → (NodedSurface.sigma Y).S := fun x => ⟨c, x⟩
  have hmi : Injective m := sigma_mk_injective (β := fun c => (Y c).S) (i := c)
  have hc : ∀ y, connectedComponent (m y) = m '' connectedComponent y := fun y => connectedComponent_sigma (M := fun c => (Y c).S) c y
  set P' : Set (Y c).S := (markedPieces B P c).marks \ B.cylPts P c with hP'
  -- the components which are not trivial cylinders keep all their points
  have h1 : ∀ x, ¬ B.IsTrivialCyl (m x) → ¬ IsUnstableWith (Y c) P' x := fun x hx h => by
    refine hst c x ?_
    have e : (piecePts (B.special ∪ P) c ∪ nodalPts (Y c)) ∩ connectedComponent x = (P' ∪ nodalPts (Y c)) ∩ connectedComponent x := by
      ext y
      refine and_congr_left fun hy => ?_
      have hy' : ¬ B.IsTrivialCyl (m y) := fun h2 => hx ((trivialCyl_congr (by rw [hc, hc, connectedComponent_eq hy])).2 h2)
      constructor
      · rintro (((h2 | h2) | h2) | h2)
        · exact Or.inl ⟨mem_marks_markedPieces.2 (Or.inl h2), fun h3 => hy' h3.2⟩
        · exact Or.inr (mem_nodalPts_sigma.1 h2)
        · exact Or.inl ⟨mem_marks_markedPieces.2 (Or.inr h2), fun h3 => hy' h3.2⟩
        · exact Or.inr h2
      · rintro (h2 | h2)
        · rcases mem_marks_markedPieces.1 h2.1 with h3 | h3
          exacts [Or.inl (Or.inl (Or.inl h3)), Or.inl (Or.inr h3)]
        · exact Or.inr h2
    change (SimplyConnectedSpace (connectedComponent x) ∧ ((piecePts (B.special ∪ P) c ∪ nodalPts (Y c)) ∩ connectedComponent x).ncard ≤ 2) ∨
      ((∀ (y : connectedComponent x) (a b : FundamentalGroup (connectedComponent x) y), a * b = b * a) ∧ (piecePts (B.special ∪ P) c ∪ nodalPts (Y c)) ∩ connectedComponent x = ∅)
    rw [e]; exact h
  refine three_le_of_components (hα.finite.subset sdiff_subset) (hα.off_nodes.mono_left sdiff_subset) (fun x => ?_) (h1 x₀ h0)
  by_cases hx : B.IsTrivialCyl (m x)
  · right
    obtain ⟨-, z, -, z', -, hne, hsp, -⟩ := hx
    rw [← ncard_pair hne, ← hsp, ← ncard_image_of_injective _ hmi]
    refine ncard_le_ncard ?_ ((((hα.finite.subset sdiff_subset).union (finite_nodalPts (Y c))).subset inter_subset_left).image _)
    rintro w ⟨hw, hwc⟩
    rw [hc] at hwc
    obtain ⟨y, hy, rfl⟩ := hwc
    refine ⟨y, ⟨?_, hy⟩, rfl⟩
    rcases hw with hw | hw
    · exact Or.inl ⟨mem_marks_markedPieces.2 (Or.inl hw), fun h3 => disjoint_left.1 hPs h3.1 (Or.inl hw)⟩
    · exact Or.inr (mem_nodalPts_sigma.1 hw)
  · exact Or.inl (h1 x hx)

/-- **The domains near a building without the additional points on its trivial cylinders.** For every family of domains near the building, with any discs and deformations, and every `Y c` with a component which is not a trivial cylinder, there is a
chart for the surfaces without these points: a universal family `F'`, whose parameters are gluing constants and deformation parameters, and a map `μ` from the parameters `(a, v)` of the family, `C^∞` near `0`, up to `a = 0`, such that the stabilization
of the surface with the parameter `o` is the member `μ(o)` of `F'`. -/
theorem exists_dropChart_building {F : Set (NodedSurface.sigma Y).S} (𝓕 : BuildingFamily B P F) (hst : ∀ c, HasStableComponents (Y c) (piecePts (B.special ∪ P) c)) {c : I} {x₀ : (Y c).S}
    (h0 : ¬ B.IsTrivialCyl ⟨c, x₀⟩) : Nonempty (DropChart .exponential (𝓕.T.F c) (B.cylPts P c)) :=
  exists_dropChart_exponential (admissible_markedPieces hB hP hPs c) (isStable_markedPieces hB hP hPs hst c) _ _ (three_le_building hB hP hPs hst h0)

end

/-! ## 2. Parts of the domain which is cut at nodal pairs -/

/-- **A connected part `Z` of the domain cut at some nodal pairs**: an embedding of `Z` onto an open and closed part of the domain, such that nodal pairs of `Z` are nodal pairs of the domain. The nodal pairs of the domain which are not nodal pairs of
`Z` are cut. A piece of a building near `B` lies on a part cut at the interface pairs which are not glued. -/
structure DomainPart (B : BuildingData H (NodedSurface.sigma Y)) (Z : NodalSurface 0) where
  ι : Z.S → (NodedSurface.sigma Y).S
  emb : Topology.IsOpenEmbedding ι
  nodes : ∀ x y, s(x, y) ∈ Z.nodes → s(ι x, ι y) ∈ (NodedSurface.sigma Y).nodes

namespace DomainPart

variable {Z : NodalSurface 0} (W : DomainPart B Z)

/-- **The marked surface**: the marked points are the punctures, the marked points and the additional points on `Z`, and the points where the domain is cut. -/
def surf (P : Set (NodedSurface.sigma Y).S) : MarkedSurface Unit := ⟨Z, fun _ => W.ι ⁻¹' (B.special ∪ P) \ nodalPts Z⟩

/-- The additional points on the trivial cylinders. -/
def cylPts (P : Set (NodedSurface.sigma Y).S) : Set Z.S := {x | W.ι x ∈ P ∧ B.IsTrivialCyl (W.ι x)}

theorem marks_surf : (W.surf P).marks = W.ι ⁻¹' (B.special ∪ P) \ nodalPts Z := iUnion_const _

theorem image_component (x : Z.S) : W.ι '' connectedComponent x = connectedComponent (W.ι x) := by
  refine Subset.antisymm ((isPreconnected_connectedComponent.image _ W.emb.continuous.continuousOn).subset_connectedComponent ⟨x, mem_connectedComponent, rfl⟩) ?_
  have hr : IsClopen (range W.ι) := ⟨(isCompact_range W.emb.continuous).isClosed, W.emb.isOpen_range⟩
  have h1 : connectedComponent (W.ι x) ⊆ range W.ι := hr.connectedComponent_subset ⟨x, rfl⟩
  have h2 : IsPreconnected (W.ι ⁻¹' connectedComponent (W.ι x)) := isPreconnected_connectedComponent.preimage_of_isOpenMap W.emb.injective W.emb.isOpenMap h1
  rw [← image_preimage_eq_of_subset h1]
  exact image_mono (h2.subset_connectedComponent mem_connectedComponent)

theorem mem_nodalPts {x : Z.S} (h : x ∈ nodalPts Z) : W.ι x ∈ (NodedSurface.sigma Y).nodalPts := by
  obtain ⟨e, he, hx⟩ := h
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hx
  exact ⟨_, W.nodes _ _ he, Sym2.mem_mk_left _ _⟩

theorem marks_union : (W.surf P).marks ∪ nodalPts Z = W.ι ⁻¹' (B.special ∪ P) := by
  have h : W.ι ⁻¹' (B.special ∪ P) \ nodalPts Z ∪ nodalPts Z = W.ι ⁻¹' (B.special ∪ P) := by
    rw [sdiff_union_self]
    exact union_eq_left.2 fun x hx => Or.inl (Or.inr (W.mem_nodalPts hx))
  exact (congrArg (· ∪ nodalPts Z) (W.marks_surf (P := P))).trans h

/-- **The components of a part are stable** if the components of the domain are stable. -/
theorem not_isUnstableOn (hst : ∀ c, HasStableComponents (Y c) (piecePts (B.special ∪ P) c)) {M : Set Z.S} {x : Z.S}
    (hM : (M ∪ nodalPts Z) ∩ connectedComponent x = W.ι ⁻¹' (B.special ∪ P) ∩ connectedComponent x) : ¬ IsUnstableWith Z M x := by
  obtain ⟨c, y, hy⟩ : ∃ c, ∃ y : (Y c).S, W.ι x = ⟨c, y⟩ := ⟨_, _, rfl⟩
  let m : (Y c).S → (NodedSurface.sigma Y).S := fun x => ⟨c, x⟩
  have hme : Topology.IsEmbedding m := (Topology.IsClosedEmbedding.sigmaMk (σ := fun c => (Y c).S) (i := c)).isEmbedding
  have hc : W.ι '' connectedComponent x = m '' connectedComponent y := by
    rw [W.image_component, hy]; exact connectedComponent_sigma (M := fun c => (Y c).S) c y
  let e : connectedComponent x ≃ₜ connectedComponent y := (W.emb.isEmbedding.homeomorphImage _).trans ((Homeomorph.setCongr hc).trans (hme.homeomorphImage _).symm)
  have hn : piecePts (B.special ∪ P) c ∪ nodalPts (Y c) = piecePts (B.special ∪ P) c := union_eq_left.2 fun x hx => Or.inl (Or.inr (mem_nodalPts_sigma.2 hx))
  have him : W.ι '' ((M ∪ nodalPts Z) ∩ connectedComponent x) = m '' ((piecePts (B.special ∪ P) c ∪ nodalPts (Y c)) ∩ connectedComponent y) := by
    have h1 : ∀ (A : Type) (f : A → (NodedSurface.sigma Y).S) (S : Set A), f '' (f ⁻¹' (B.special ∪ P) ∩ S) = (B.special ∪ P) ∩ f '' S := fun A f S => by
      rw [inter_comm, image_inter_preimage, inter_comm]
    rw [hM, hn, h1, hc]; exact (h1 _ m _).symm
  intro hx
  refine hst c y ?_
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨e.symm.toHomotopyEquiv.simplyConnectedSpace, ?_⟩
    have h3 := congrArg ncard him
    rw [ncard_image_of_injective _ W.emb.injective, ncard_image_of_injective _ hme.injective] at h3
    exact h3.symm.trans_le h2
  · refine Or.inr ⟨loops_comm e h1, ?_⟩
    have h3 : (M ∪ nodalPts Z) ∩ connectedComponent x = ∅ := h2
    rw [h3, image_empty] at him
    exact image_eq_empty.1 him.symm

section Stable

variable {k : ℕ} {δ₀ : OrbitsStar H → ℝ} (hB : B.IsBuilding k δ₀) (hP : P.Finite)
include hB hP

theorem admissible_surf : (W.surf P).Admissible where
  finite := by
    have h1 : (B.special ∪ P).Finite := (((hB.finite_neg.union hB.finite_mark).union hB.finite_pos).union (NodedSurface.sigma Y).finite_nodalPts).union hP
    rw [marks_surf]
    exact (h1.preimage W.emb.injective.injOn).subset sdiff_subset
  disjoint l l' h := absurd (Subsingleton.elim l l') h
  off_nodes := by rw [marks_surf]; exact disjoint_sdiff_left

theorem isStable_surf (hst : ∀ c, HasStableComponents (Y c) (piecePts (B.special ∪ P) c)) : (W.surf P).IsStable :=
  MarkedSurface.isStable_of_components (W.admissible_surf hB hP) fun x => W.not_isUnstableOn hst (by rw [← W.marks_union]; rfl)

/-- **`2 g + m ≥ 3`** for every part with a component which is not a trivial cylinder; the additional points on the trivial cylinders are not counted. -/
theorem three_le (hPs : Disjoint P B.special) (hst : ∀ c, HasStableComponents (Y c) (piecePts (B.special ∪ P) c)) {x₀ : Z.S} (h0 : ¬ B.IsTrivialCyl (W.ι x₀)) :
    3 ≤ 2 * Z.arithGenus + ((W.surf P).marks \ W.cylPts P).ncard := by
  have hα := W.admissible_surf hB hP
  have h1 : ∀ x, ¬ B.IsTrivialCyl (W.ι x) → ¬ IsUnstableWith Z ((W.surf P).marks \ W.cylPts P) x := fun x hx => by
    refine W.not_isUnstableOn hst ?_
    rw [← W.marks_union]
    ext y
    refine and_congr_left fun hy => ?_
    have hy' : y ∉ W.cylPts P := fun h => hx ((trivialCyl_congr (by rw [← W.image_component, ← W.image_component, connectedComponent_eq hy])).2 h.2)
    exact or_congr_left ⟨fun h => h.1, fun h => ⟨h, hy'⟩⟩
  refine three_le_of_components (hα.finite.subset sdiff_subset) (hα.off_nodes.mono_left sdiff_subset) (fun x => ?_) (h1 x₀ h0)
  by_cases hx : B.IsTrivialCyl (W.ι x)
  · right
    obtain ⟨-, z, -, z', -, hne, hsp, -⟩ := hx
    rw [← ncard_pair hne, ← hsp, ← ncard_image_of_injective _ W.emb.injective]
    refine ncard_le_ncard ?_ ((((hα.finite.subset sdiff_subset).union (finite_nodalPts Z)).subset inter_subset_left).image _)
    rintro w ⟨hw, hwc⟩
    rw [← W.image_component] at hwc
    obtain ⟨y, hy, rfl⟩ := hwc
    refine ⟨y, ⟨?_, hy⟩, rfl⟩
    have h2 : y ∈ (W.surf P).marks ∪ nodalPts Z := by rw [W.marks_union]; exact Or.inl hw
    exact h2.imp_left fun h => ⟨h, fun h3 => disjoint_left.1 hPs h3.1 hw⟩
  · exact Or.inl (h1 x hx)

/-- **The parts of the domains near a building without the additional points on the trivial cylinders.** `Z` is a connected part of the domain cut at some nodal pairs, with a component which is not a trivial cylinder, and `𝒟` are any discs at its nodal
points. The surfaces glued from `Z`, for all gluing parameters, almost complex structures and marked points near the given ones, have without these points stabilizations which are members of one universal family, with gluing constants which are `C^∞`
along smooth families and which converge to `0` at the centre. -/
theorem exists_dropGerm (hPs : Disjoint P B.special) (hst : ∀ c, HasStableComponents (Y c) (piecePts (B.special ∪ P) c)) {x₀ : Z.S} (h0 : ¬ B.IsTrivialCyl (W.ι x₀))
    (𝒟 : SmallDiskStructure Z) : Nonempty (DropGerm (α := W.surf P) .exponential 𝒟 (W.cylPts P)) :=
  exists_dropGerm_exponential (W.admissible_surf hB hP) (W.isStable_surf hB hP hst) 𝒟 _ (W.three_le hB hP hPs hst h0)

end Stable

/-- **The surface `Y c` itself is a part**, without cuts. -/
def ofIndex (B : BuildingData H (NodedSurface.sigma Y)) (c : I) : DomainPart B (Y c) where
  ι := fun x => ⟨c, x⟩
  emb := Topology.IsOpenEmbedding.sigmaMk (σ := fun c => (Y c).S)
  nodes x y h := ⟨c, s(x, y), h, rfl⟩

end DomainPart

end SFT
