import SFT.Perturbation.PieceLimitsTrivial
import SFT.Perturbation.PieceLimitsFamily
import SFT.Building.FiltrationClasses

/-!
# The pieces of a member of a family come from ranges of floors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 2.4, 3.1 and 12.3.

Let `Ψ(p)` be a member of a family at the building `B`, and `c` one of its pieces. The floor `m` of `c` is glued from the floors `l, …, h` of `B`, and `c` is glued from an open and closed set `W` on these floors.

* **`exists_range_of_part`**: `W` is a range of floors (`IsRange`), the interfaces below `l` and above `h` are not glued, and those between are glued.
* **`exists_pieceRange`**: this for the pieces of `Ψ(p)`; `W` does not consist of trivial cylinders only, and every point of `B` off the trivial cylinders lies in the range `W_c` of exactly one piece `c` of `Ψ(p)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace SFT

open BuildingData NodedSurface BuildingDisks SmallDiskStructure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ}
  {𝔅 : BuildingDisks B} {L : BaseLoops B N} {β : ℝ → ℝ} {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) {x : (GSp δ hB N) 0}

/-- **A part with one floor of a glued building comes from a range of floors**, whose inner interfaces are glued and which is separated from the other floors. -/
theorem exists_range_of_part (hx : x ∈ glueDom hB) {W : Set (NodedSurface.sigma Y).S} (hW : IsClopen W) {V : Set (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).S} (hV : V.Nonempty)
    (h : ∀ y ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x), MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y ∈ V ↔ y ∈ W) (hn : ∀ ζ ζ', (glueBuilding β 𝔅 L hk x).IsNode ζ ζ' → ζ ∈ V → ζ' ∈ V)
    {m : ℕ} (hm : ∀ ζ ∈ V, (glueBuilding β 𝔅 L hk x).floor ζ = m) (K : ℕ → Prop) :
    ∃ l h, h ≤ B.top ∧ B.IsRange W l h ∧ GluedNextTo K l h x.1 ∧ floorIndex x.1 l = m ∧ floorIndex x.1 h = m := by
  classical
  have hS := hB.isShape
  have hfl : ∀ y ∈ W, floorIndex x.1 (B.floor y) = m := fun y hy => by
    obtain ⟨q, hq, hqV⟩ := exists_mem_dom (𝒟 := 𝔅.𝒟) (gluePar x) y
    have h1 : q ∈ W := (hqV W hW).2 hy
    have h2 : B.floor q = B.floor y := ((hqV {z | B.floor z = B.floor y} (hB.isClopen_floor fun i => i = B.floor y)).2 rfl)
    rw [← h2, ← glueBuilding_floor hk hx hq]
    exact hm _ ((h q hq).2 h1)
  obtain ⟨ζ, hζ⟩ := hV
  obtain ⟨y₀, hy₀, rfl⟩ := MultiDisks.exists_rep hk ζ
  have hy₀W : y₀ ∈ W := (h y₀ hy₀).1 hζ
  have hex : ∃ i, floorIndex x.1 i = m := ⟨_, hfl y₀ hy₀W⟩
  let l := Nat.find hex
  let h' := Nat.findGreatest (fun i => floorIndex x.1 i = m) B.top
  have hl : floorIndex x.1 l = m := Nat.find_spec hex
  have hh : floorIndex x.1 h' = m := Nat.findGreatest_spec (P := fun i => floorIndex x.1 i = m) (hS.floor_le y₀) (hfl y₀ hy₀W)
  have hhtop : h' ≤ B.top := Nat.findGreatest_le _
  have hl1 : ∀ i, floorIndex x.1 i = m → l ≤ i := fun i hi => Nat.find_min' hex hi
  have hh1 : ∀ i ≤ B.top, floorIndex x.1 i = m → i ≤ h' := fun i hi hi' => Nat.le_findGreatest hi hi'
  have hmono := floorIndex_mono x.1
  -- the glued pairs do not leave `W`
  have hg := fun z z' (hz : s(z, z') ∈ (NodedSurface.sigma Y).nodes) (h0 : (gluePar x).at' z ≠ 0) => mem_iff_of_glued_node hk hW h hz h0
  have hadm := admissible_gluePar hx
  -- an interface between `W` and its complement is not glued
  have hiface : ∀ z z', B.IsIface z z' → ¬ (z ∈ W ↔ z' ∈ W) → floorIndex x.1 (B.floor z') = floorIndex x.1 (B.floor z) + 1 := fun z z' hz hne =>
    hS.floorIndex_iface hadm hz (by by_contra h0; exact hne (hg z z' hz.1 h0))
  refine ⟨l, h', hhtop, ⟨hW, fun z z' hz hzW => ?_, fun z hz => hl1 _ (hfl z hz), fun z hz => hh1 _ (hS.floor_le z) (hfl z hz), fun z hz hz1 hz2 => ?_, fun z hz hz1 hz2 => ?_⟩, ⟨fun i hi => ?_, fun i h1 h2 _ h0 => ?_⟩, hl, hh⟩
  · by_cases h0 : (gluePar x).at' z = 0
    · obtain ⟨h1, h2⟩ := mem_core_of_nodes (𝒟 := 𝔅.𝒟) hz.1 h0
      have h3 := MultiDisks.core_subset_dom h1
      have h4 := MultiDisks.core_subset_dom h2
      refine (h z' h4).1 (hn _ _ ⟨(MultiDisks.mem_nodes_glued hk).2 ⟨z, z', hz.1, h0, rfl, rfl⟩, ?_⟩ ((h z h3).2 hzW))
      rw [glueBuilding_floor hk hx h3, glueBuilding_floor hk hx h4, hz.2]
    · exact (hg z z' hz.1 h0).1 hzW
  · refine le_antisymm ?_ (hl1 _ (hfl z hz))
    rcases hz1 with h1 | ⟨w, h1⟩
    · rw [hS.floor_neg z h1]; exact Nat.zero_le _
    · have h2 := hiface w z h1 fun h3 => hz2 w h1 (h3.2 hz)
      rw [hfl z hz] at h2
      by_contra h3
      have h4 := hmono (show l ≤ B.floor w by have := h1.2; omega)
      omega
  · refine le_antisymm (hh1 _ (hS.floor_le z) (hfl z hz)) ?_
    rcases hz1 with h1 | ⟨w, h1⟩
    · rw [hS.floor_pos z h1]; exact hhtop
    · have h2 := hiface z w h1 fun h3 => hz2 w h1 (h3.1 hz)
      rw [hfl z hz] at h2
      by_contra h3
      have h4 := hmono (show B.floor w ≤ h' by have := h1.2; omega)
      omega
  · by_contra h0
    have h1 := floorIndex_succ_of_ne h0
    rcases hi with hi | hi
    · rw [hi, hl] at h1
      have := hl1 _ h1.symm
      omega
    · rw [hi, hh] at h1
      have := hh1 _ (by have := i.2; omega) h1
      omega
  · have h3 := floorIndex_succ_of_eq h0
    have h4 := hmono h1
    have h5 := hmono (show (i : ℕ) + 1 ≤ h' from h2)
    omega

/-- An open and closed set of a building which contains with a point the points joined to it by nodes inside the floors contains with a point the piece of the point. -/
theorem _root_.SFT.Building.pieceSet_subset {α : Building H 3 (δ.δ 0).δ} {W : Set α.dom.S} (hW : IsClopen W) (hn : ∀ x y, α.data.IsNode x y → x ∈ W → y ∈ W) (b : α.floorPieces) {x : α.dom.S} (hx : x ∈ Building.pieceSet b) (hxW : x ∈ W) :
    Building.pieceSet b ⊆ W := fun _ hy =>
  NodedSurface.mem_of_pieceOf_eq (X := α.data.inner) hW (fun z z' h => hn z z' (BuildingData.mem_inner_nodes.1 h)) ((hx : _ = _).trans (hy : _ = _).symm) hxW

/-- **The parts of a member of a family come from ranges of floors**, which do not consist of trivial cylinders only; every point of the building at the centre which does not lie on a trivial cylinder lies in the range of exactly one of them. -/
theorem exists_pieceRange [CompactSpace Q] {P F : Set (NodedSurface.sigma Y).S} {𝓕 : BuildingFamily B P F} {p : (𝓕.PSp N hB) 0} (hp : IsMember 𝓕 L β p) (ha : SameAreas (𝓕.agrees_parO p) H B.u (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).u) [hp.bld.Partition] :
    ∃ W : hp.bld.floorPieces → Set (NodedSurface.sigma Y).S, (∀ c, (∃ y ∈ W c, ¬ B.IsTrivialCyl y) ∧ Building.pieceSet c = 𝓕.prP p '' (W c ∩ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p.1)) ∧ (∀ y ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p.1), 𝓕.prP p y ∈ Building.pieceSet c ↔ y ∈ W c) ∧
      ∃ l h, h ≤ B.top ∧ B.IsRange (W c) l h ∧ GluedNextTo (B.Kept (W c)) l h p.1.1 ∧ floorIndex p.1.1 l = Building.pieceFloor c ∧ floorIndex p.1.1 h = Building.pieceFloor c) ∧
      ∀ y, ¬ B.IsTrivialCyl y → ∃! c, y ∈ W c := by
  have hk := 𝓕.agrees_parO p
  have hcl : ∀ c : hp.bld.floorPieces, IsClopen (Building.pieceSet c) := fun c => (Building.isPart_pieceSet c).clopen
  choose W hW h using fun c : hp.bld.floorPieces => exists_clopen_lift hk (hcl c)
  have hnt : ∀ c, ∃ y ∈ W c, ¬ B.IsTrivialCyl y := fun c => by
    by_contra h1
    push Not at h1
    exact Building.pieceBase_not c ((trivial_iff_glued hk hp.isBuilding ha (hW c) (hcl c) (h c)).2 h1 _ (Building.pieceBase_mem_pieceSet c))
  have hR : ∀ c, _ := fun c => exists_range_of_part (β := β) (L := L) hk hp.dom (hW c) ⟨_, Building.pieceBase_mem_pieceSet c⟩ (h c) (Building.isPart_pieceSet c).node (fun ζ hζ => Building.floor_of_mem_pieceSet hζ) (B.Kept (W c))
  refine ⟨W, fun c => ⟨hnt c, ?_, h c, hR c⟩, fun y hy => ?_⟩
  · ext ζ
    constructor
    · intro hζ
      obtain ⟨y, hy, rfl⟩ := MultiDisks.exists_rep hk ζ
      exact ⟨y, ⟨(h c y hy).1 hζ, hy⟩, rfl⟩
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      exact (h c y hy2).2 hy1
  · obtain ⟨q, hq, hqV⟩ := exists_mem_dom (𝒟 := 𝓕.𝔅.𝒟) (gluePar p.1) y
    have hζ : ¬ hp.bld.data.IsTrivialCyl (𝓕.prP p q) := fun ht => by
      have : LocallyConnectedSpace hp.bld.dom.S := ChartedSpace.locallyConnectedSpace E2 _
      have hK : IsClopen (connectedComponent (𝓕.prP p q : hp.bld.dom.S)) := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
      obtain ⟨W₁, h1, h2⟩ := exists_clopen_lift hk hK
      have h3 := (trivial_iff_glued hk hp.isBuilding ha h1 hK h2).1 fun ζ hζ => ht.of_mem hζ
      exact hy (h3 _ ((hqV W₁ h1).1 ((h2 q hq).1 mem_connectedComponent)))
    obtain ⟨c, hc⟩ := Building.exists_pieceSet hζ
    refine ⟨c, (hqV _ (hW c)).1 ((h c q hq).1 hc), fun c' hc' => ?_⟩
    by_contra hne
    exact disjoint_left.1 (Building.pieceSet_disjoint hne) ((h c' q hq).2 ((hqV _ (hW c')).2 hc')) hc

end SFT
