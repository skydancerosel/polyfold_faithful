import SFT.Building.CylRegularRep
import SFT.Invariance.ConstSphereIndex
import SFT.Perturbation.InterleaveClasses

/-!
# Buildings with a marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4: the comparison of two choices of the perturbation. The curves in the cobordism are replaced by the buildings `b ⊔ c` in the space of all stable buildings, where `c` is a constant sphere with three marked
points. The floor with `c` is the level which cannot be shifted.

* `Building.connInv α c`: the invariant `((A, χ, m), N, P)` of a connected part `c` of `α`, over all floors.
* **`Building.IsMarked`**: `α` has a connected part with the invariant `sphereInv` of a constant sphere with three marked points, there are no other marked points, and no connected part has the invariant of a trivial cylinder. The last condition is on connected parts over all floors: a single trivial cylinder on a floor of a
  building with several floors is allowed.
* **`Building.IsMarked.exists_sphere`**: in a building with a marked sphere the part with the invariant `sphereInv` is one component of the surface; it is simply connected, and its only special points are the three marked points.
* `Building.IsMarked.not_isTrivialCyl`: a building with a marked sphere and one floor has no trivial cylinders.
* `markedSet δ`: the set of the points of the space of stable buildings with a marked sphere. `exists_mem_markedSet`: the constant spheres belong to it.
* **`Building.exists_sphere_of_inv`**: a building with the invariant `sphereInv` is one sphere with three marked points on one floor.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

/-! ## 1. A part with the numbers of a sphere with three marked points -/

/-- A component of genus zero is simply connected. -/
theorem NodedSurface.simplyConnected_of_compWeight {X : NodedSurface} {p : X.S} (h : compWeight p = 1) : SimplyConnectedSpace (connectedComponent p) := by
  obtain ⟨y, -, ⟨e⟩⟩ := compWeight_comp X p
  have hl : LocallyPathConnectedSpace (X.comp p).S := ChartedSpace.locallyPathConnectedSpace E2 (X.comp p).S
  have h1 : compWeight y = compWeight p := compWeight_eq e
  have h2 : compWeight y = 1 - (NodalSurface.genusOf (connectedComponent y) (compBase (X.comp p) y) : ℤ) := rfl
  have h3 : SimplyConnectedSpace (connectedComponent y) := simplyConnected_of_genusOf_eq_zero (X := X.comp p) (by omega)
  exact e.symm.toHomotopyEquiv.simplyConnectedSpace

theorem NodedSurface.compWeight_le_one {X : NodedSurface} (p : X.S) : compWeight p ≤ 1 := by
  have h : compWeight p = 1 - (NodalSurface.genusOf (connectedComponent p) ⟨p, mem_connectedComponent⟩ : ℤ) := rfl
  omega

namespace BuildingData

variable {X : NodedSurface} {B : BuildingData H X} {κ : ℕ} {δ : OrbitsStar H → ℝ}

/-- **A part with area `0`, `χ = 2` and three marked points** has one component `C` with marked points, which is simply connected and has no special points except the three marked points. The other components of the part are trivial cylinders. -/
theorem IsBuilding.exists_sphere_of_partInv [T2Space Q] (hB : B.IsBuilding κ δ) (hκ : 3 ≤ κ) (hδ : ∀ o, 0 < δ o) {V : Set X.S} (hV : IsClopen V) (h : B.partInv V = (0, 2, 3)) (hm : ∀ x, B.IsTrivialCyl x → x ∉ B.mark) :
    ∃ x ∈ V, x ∈ B.mark ∧ SimplyConnectedSpace (connectedComponent x) ∧ B.special ∩ connectedComponent x = B.mark ∩ V ∧ ∀ y ∈ V, y ∉ connectedComponent x → B.IsTrivialCyl y := by
  classical
  have : Finite (ConnectedComponents X.S) := finite_components
  let _ := Fintype.ofFinite (ConnectedComponents X.S)
  have h0 : B.partArea V = 0 := congrArg (fun t => t.1) h
  have h1 : B.partEuler V = 2 := congrArg (fun t => t.2.1) h
  have h2 : (B.mark ∩ V).ncard = 3 := congrArg (fun t => t.2.2) h
  have h2' : B.partMarks V = 3 := h2
  have ha := (hB.partArea_nonneg hκ hδ hV).2 h0
  obtain ⟨x, hx, hxV⟩ : (B.mark ∩ V).Nonempty := by
    rw [nonempty_iff_ne_empty]; intro h3; rw [h3, ncard_empty] at h2; omega
  have hs := hB.sum_stabNumber hV
  set t : Finset (ConnectedComponents X.S) := Finset.univ.filter fun C => (C.out : X.S) ∈ V with ht
  rw [show {C : ConnectedComponents X.S | (C.out : X.S) ∈ V} = (t : Set (ConnectedComponents X.S)) from by ext C; simp [ht], finsum_mem_coe_finset, h1, h2'] at hs
  have hout : ∀ y ∈ V, ConnectedComponents.mk y ∈ t := fun y hy => Finset.mem_filter.2 ⟨Finset.mem_univ _, component_subset hV hy (out_mem_component y)⟩
  have hst : ∀ y : X.S, B.stabNumber ((ConnectedComponents.mk y).out : X.S) = B.stabNumber y := fun y => by
    rw [stabNumber, stabNumber, compWeight_of_mem (out_mem_component y), ← connectedComponent_eq (out_mem_component y)]
  have hnn : ∀ C ∈ t, 0 ≤ B.stabNumber (C.out : X.S) := fun C hC => (hB.stabNumber_nonneg (ha _ (Finset.mem_filter.1 hC).2)).1
  have hxt : ¬ B.IsTrivialCyl x := fun h3 => hm x h3 hx
  have hx1 : 1 ≤ B.stabNumber x := (hB.stabNumber_nonneg (ha _ hxV)).2 hxt
  -- the other components are trivial cylinders
  have htriv : ∀ y ∈ V, y ∉ connectedComponent x → B.IsTrivialCyl y := fun y hy hyx => by
    by_contra h3
    have h4 : 1 ≤ B.stabNumber y := (hB.stabNumber_nonneg (ha _ hy)).2 h3
    have hne : ConnectedComponents.mk x ≠ ConnectedComponents.mk y := fun h5 => hyx (ConnectedComponents.coe_eq_coe'.1 h5.symm)
    have h5 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun C : ConnectedComponents X.S => B.stabNumber (C.out : X.S))
      (show {ConnectedComponents.mk x, ConnectedComponents.mk y} ⊆ t from by
        intro C hC
        rcases Finset.mem_insert.1 hC with rfl | hC
        · exact hout x hxV
        · rw [Finset.mem_singleton.1 hC]; exact hout y hy) fun C hC _ => hnn C hC
    rw [Finset.sum_pair hne, hst, hst, ← hs] at h5
    push_cast at h5; omega
  have hx2 : B.stabNumber x ≤ 1 := by
    have h5 := Finset.single_le_sum hnn (hout x hxV)
    rw [hst, ← hs] at h5
    push_cast at h5; omega
  have hCV : connectedComponent x ⊆ V := component_subset hV hxV
  have hsub : B.mark ∩ V ⊆ B.special ∩ connectedComponent x := fun y hy => ⟨Or.inl (Or.inl (Or.inr hy.1)), by
    by_contra h3
    exact hm y (htriv y hy.2 h3) hy.1⟩
  have hfin : (B.special ∩ connectedComponent x).Finite := hB.finite_special.subset inter_subset_left
  have h3 : 3 ≤ (B.special ∩ connectedComponent x).ncard := h2 ▸ ncard_le_ncard hsub hfin
  have h4 := compWeight_le_one x
  have h5 : B.stabNumber x = -2 * compWeight x + (B.special ∩ connectedComponent x).ncard := rfl
  refine ⟨x, hxV, hx, simplyConnected_of_compWeight (by omega), (eq_of_subset_of_ncard_le hsub (by omega) hfin).symm, htriv⟩

/-- **The marked points of the spheres**: the marked points on the components with area `0`, `χ = 2` and three marked points. In a building with a marked sphere these are the three marked points of this sphere, `Building.IsMarked.exists_sphere`; there may be marked points on the other components. -/
def sphereMark (B : BuildingData H X) : Set X.S := {x | x ∈ B.mark ∧ B.partInv (connectedComponent x) = (0, 2, 3)}

theorem sphereMark_subset : B.sphereMark ⊆ B.mark := fun _ h => h.1

theorem sphereMark_eq_empty (h : B.mark = ∅) : B.sphereMark = ∅ := subset_empty_iff.1 (h ▸ sphereMark_subset)

end BuildingData

/-! ## 2. The connected parts -/

namespace Building

variable {k : ℕ} {δ : OrbitsStar H → ℝ}

/-- The points of the connected part `c`. -/
def connSet (α : Building H k δ) (c : α.dom.PieceIdx) : Set α.dom.S := α.dom.pieceOf ⁻¹' {c}

theorem isClopen_connSet (α : Building H k δ) (c : α.dom.PieceIdx) : IsClopen (α.connSet c) := α.dom.isClopen_piece c

/-- **The invariant `((A, χ, m), N, P)` of the connected part `c`**, over all floors. -/
def connInv (α : Building H k δ) (c : α.dom.PieceIdx) : Invariants H :=
  (α.data.partInv (α.connSet c), labels (α.data.neg ∩ α.connSet c) α.data.orbit, labels (α.data.pos ∩ α.connSet c) α.data.orbit)

/-- **A building with a marked sphere**: a connected part has the invariant of a constant sphere with three marked points, there is only one such part, so that there are only three marked points on such parts, and no connected part has the invariant of a trivial cylinder. There may be marked points on the other connected parts. See `isMarked_iff_existsUnique`. -/
structure IsMarked (α : Building H k δ) : Prop where
  marks : α.data.sphereMark.ncard = 3
  sphere : ∃ c, α.connInv c = sphereInv
  no_cyl : ∀ c P, α.connInv c ≠ Invariants.cyl {P}

variable {α β : Building H k δ}

/-- Isomorphisms map connected parts to connected parts. -/
theorem pieceOf_iso {X Y : NodedSurface} (f : X.Iso Y) (x y : X.S) : Y.pieceOf (f.φ x) = Y.pieceOf (f.φ y) ↔ X.pieceOf x = X.pieceOf y := by
  have key : ∀ {X Y : NodedSurface} (f : X.Iso Y) (x y : X.S), X.pieceOf x = X.pieceOf y → Y.pieceOf (f.φ x) = Y.pieceOf (f.φ y) := fun {X Y} f x y hxy => by
    have h1 : IsClopen (f.φ ⁻¹' {z | Y.pieceOf z = Y.pieceOf (f.φ x)}) := (Y.isClopen_piece _).preimage f.φ.continuous
    exact (NodedSurface.mem_of_pieceOf_eq (X := X) h1 (fun a b hab ha => (Y.pieceOf_eq ((f.mem_nodes_iff a b).2 hab)).symm.trans ha) hxy rfl).symm
  refine ⟨fun h => ?_, key f x y⟩
  have h1 := key f.symm _ _ h
  rwa [f.symm_φ_apply, f.symm_φ_apply] at h1

/-- The invariants of the connected parts are invariant under isomorphisms. -/
theorem connInv_iso [T2Space Q] (f : Iso α β) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi) (x : α.dom.S) : β.connInv (β.dom.pieceOf (f.φ.φ x)) = α.connInv (α.dom.pieceOf x) := by
  have h1 : f.φ.φ ⁻¹' β.connSet (β.dom.pieceOf (f.φ.φ x)) = α.connSet (α.dom.pieceOf x) := by
    ext y; exact pieceOf_iso f.φ y x
  have h2 : ∀ A : Set α.dom.S, f.φ.φ '' A ∩ β.connSet (β.dom.pieceOf (f.φ.φ x)) = f.φ.φ '' (A ∩ α.connSet (α.dom.pieceOf x)) := fun A => by
    rw [← h1, image_inter_preimage]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact (partInv_iso f hk hδ (β.isClopen_connSet _)).symm.trans (congrArg α.data.partInv h1)
  · change labels (β.data.neg ∩ _) _ = _
    rw [← f.neg, h2]
    exact labels_image f.φ.φ.injective.injOn fun y _ => f.orbit hk hδ hδ' y
  · change labels (β.data.pos ∩ _) _ = _
    rw [← f.pos, h2]
    exact labels_image f.φ.φ.injective.injOn fun y _ => f.orbit hk hδ hδ' y

theorem exists_pieceOf (α : Building H k δ) (c : α.dom.PieceIdx) : ∃ x, α.dom.pieceOf x = c := by
  obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨x, rfl⟩ := Quot.exists_rep q
  exact ⟨x, rfl⟩

/-! ## 3. The marked sphere -/

/-- The marked points are not punctures. -/
theorem notMem_punct_of_mark {x : α.dom.S} (hm : x ∈ α.data.mark) : x ∉ α.data.punct := fun h2 => by
  have hB := α.isBuilding
  have hn : x ∉ α.dom.nodalPts := fun h => disjoint_left.1 hB.free_nodal (Or.inl (Or.inr hm)) h
  rcases h2 with (h2 | ⟨w, h2⟩) | (h2 | ⟨w, h2⟩)
  · exact disjoint_left.1 hB.mark_pos hm h2
  · exact hn h2.mem_nodalPts.1
  · exact disjoint_left.1 hB.neg_mark h2 hm
  · exact hn h2.mem_nodalPts.2

theorem notMem_mark_of_isTrivialCyl {x : α.dom.S} (hx : α.data.IsTrivialCyl x) : x ∉ α.data.mark := fun hm => by
  obtain ⟨-, z, hz, z', hz', -, hsp, -⟩ := hx
  have h1 : x ∈ α.data.special ∩ connectedComponent x := ⟨Or.inl (Or.inl (Or.inr hm)), mem_connectedComponent⟩
  refine notMem_punct_of_mark hm ?_
  rw [hsp] at h1
  rcases h1 with rfl | rfl
  exacts [Or.inl hz, Or.inr hz']

/-- **An open and closed set with area `0`, `χ = 2` and three marked points which is contained in one connected part and closed under the nodal pairs** is one component `C`; it is simply connected, and its only special points are three marked points. -/
theorem exists_sphere_of_partInv [T2Space Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) {c : α.dom.PieceIdx} (h : α.data.partInv (α.connSet c) = (0, 2, 3)) :
    ∃ x ∈ α.data.mark, α.dom.pieceOf x = c ∧ SimplyConnectedSpace (connectedComponent x) ∧ α.data.special ∩ connectedComponent x = α.data.mark ∩ connectedComponent x ∧ α.connSet c = connectedComponent x := by
  obtain ⟨x, hxc, hx, hs, hsp, -⟩ := α.isBuilding.exists_sphere_of_partInv hk hδ (α.isClopen_connSet c) h fun x => notMem_mark_of_isTrivialCyl
  obtain rfl : α.dom.pieceOf x = c := hxc
  have hl : LocallyConnectedSpace α.dom.S := ChartedSpace.locallyConnectedSpace E2 α.dom.S
  have hC : IsClopen (connectedComponent x) := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have he : α.connSet (α.dom.pieceOf x) = connectedComponent x := by
    refine Subset.antisymm (fun y hy => ?_) (component_subset (α.isClopen_connSet _) rfl)
    refine NodedSurface.mem_of_pieceOf_eq hC (fun a b hab ha => ?_) (show α.dom.pieceOf x = α.dom.pieceOf y from (hy : _ = _).symm) mem_connectedComponent
    have h3 : a ∈ α.data.special ∩ connectedComponent x := ⟨Or.inr ⟨_, hab, Sym2.mem_mk_left _ _⟩, ha⟩
    rw [hsp] at h3
    exact (disjoint_left.1 α.isBuilding.free_nodal (Or.inl (Or.inr h3.1)) ⟨_, hab, Sym2.mem_mk_left _ _⟩).elim
  exact ⟨x, hx, rfl, hs, he ▸ hsp, he⟩

/-- A component whose special points are marked points has no punctures. -/
theorem notMem_punct_of_special {x y : α.dom.S} (h : α.data.special ∩ connectedComponent x = α.data.mark ∩ connectedComponent x) (hy : y ∈ connectedComponent x) : y ∉ α.data.punct := fun h1 =>
  notMem_punct_of_mark (h.subset ⟨BuildingData.punct_subset_special h1, hy⟩).1 h1

/-- A component whose special points are marked points has no nodal points. -/
theorem notMem_nodalPts_of_special {x y : α.dom.S} (h : α.data.special ∩ connectedComponent x = α.data.mark ∩ connectedComponent x) (hy : y ∈ connectedComponent x) : y ∉ α.dom.nodalPts := fun h1 =>
  disjoint_left.1 α.isBuilding.free_nodal (Or.inl (Or.inr (h.subset ⟨Or.inr h1, hy⟩).1)) h1

/-- **A connected part has the invariant `sphereInv` if and only if its area is `0`, its Euler characteristic `2` and the number of its marked points `3`.** It then has no ends. -/
theorem connInv_eq_sphereInv_iff [T2Space Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (c : α.dom.PieceIdx) : α.connInv c = sphereInv ↔ α.data.partInv (α.connSet c) = (0, 2, 3) := by
  refine ⟨fun h => congrArg (fun t => t.1) h, fun h => ?_⟩
  obtain ⟨x, -, -, -, hsp, he⟩ := exists_sphere_of_partInv hk hδ h
  have h3 : ∀ A : Set α.dom.S, A ⊆ α.data.punct → labels (A ∩ α.connSet c) α.data.orbit = 0 := fun A hA => by
    rw [he, show A ∩ connectedComponent x = ∅ from eq_empty_of_forall_notMem fun y hy => notMem_punct_of_special hsp hy.2 (hA hy.1)]
    exact labels_empty _
  exact Prod.ext h (Prod.ext (h3 _ fun y hy => Or.inr (Or.inl hy)) (h3 _ fun y hy => Or.inl (Or.inl hy)))

/-- **The same condition on one component of the surface**: the connected part of `x` has the invariant `sphereInv` if and only if the component of `x` has the area `0`, the Euler characteristic `2` and three marked points. -/
theorem connInv_eq_sphereInv_iff_comp [T2Space Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (x : α.dom.S) : α.connInv (α.dom.pieceOf x) = sphereInv ↔ α.data.partInv (connectedComponent x) = (0, 2, 3) := by
  have hl : LocallyConnectedSpace α.dom.S := ChartedSpace.locallyConnectedSpace E2 α.dom.S
  have hC : IsClopen (connectedComponent x) := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  rw [connInv_eq_sphereInv_iff hk hδ]
  constructor
  · intro h
    obtain ⟨y, -, -, -, -, he⟩ := exists_sphere_of_partInv hk hδ h
    have h1 : x ∈ connectedComponent y := he ▸ (rfl : α.dom.pieceOf x = α.dom.pieceOf x)
    rwa [he, connectedComponent_eq h1] at h
  · intro h
    obtain ⟨y, hy, -, -, hsp, -⟩ := α.isBuilding.exists_sphere_of_partInv hk hδ hC h fun x => notMem_mark_of_isTrivialCyl
    rw [← connectedComponent_eq hy] at hsp
    have he : α.connSet (α.dom.pieceOf x) = connectedComponent x := by
      refine Subset.antisymm (fun z hz => ?_) (component_subset (α.isClopen_connSet _) rfl)
      exact NodedSurface.mem_of_pieceOf_eq hC (fun a b hab ha => (notMem_nodalPts_of_special hsp ha ⟨_, hab, Sym2.mem_mk_left _ _⟩).elim) (show α.dom.pieceOf x = α.dom.pieceOf z from (hz : _ = _).symm) mem_connectedComponent
    rwa [he]

/-- The marked points of the spheres are the marked points on the connected parts with the invariant `sphereInv`. -/
theorem mem_sphereMark_iff [T2Space Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) {x : α.dom.S} : x ∈ α.data.sphereMark ↔ x ∈ α.data.mark ∧ α.connInv (α.dom.pieceOf x) = sphereInv :=
  and_congr_right fun _ => (connInv_eq_sphereInv_iff_comp hk hδ x).symm

/-- **Isomorphisms map the marked points of the spheres to the marked points of the spheres.** -/
theorem mem_sphereMark_iso [T2Space Q] (f : Iso α β) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (x : α.dom.S) : f.φ.φ x ∈ β.data.sphereMark ↔ x ∈ α.data.sphereMark := by
  have h1 : f.φ.φ ⁻¹' connectedComponent (f.φ.φ x) = connectedComponent x := by
    have h2 : f.φ.φ '' connectedComponent x = connectedComponent (f.φ.φ x) := by
      have h3 := f.φ.φ.toHomeomorph.image_connectedComponentIn (s := univ) (x := x) (mem_univ x)
      have h4 : f.φ.φ.toHomeomorph '' connectedComponent x = connectedComponent (f.φ.φ.toHomeomorph x) := by
        simpa only [connectedComponentIn_univ, image_univ, Homeomorph.range_coe] using h3
      exact h4
    ext y
    exact (iff_of_eq (congrArg (f.φ.φ y ∈ ·) h2.symm)).trans f.φ.φ.injective.mem_set_image
  have hl : LocallyConnectedSpace β.dom.S := ChartedSpace.locallyConnectedSpace E2 β.dom.S
  refine and_congr ?_ ?_
  · rw [← f.mark]; exact f.φ.φ.injective.mem_set_image
  · rw [← partInv_iso f hk hδ ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩, h1]

theorem image_sphereMark_iso [T2Space Q] (f : Iso α β) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) : f.φ.φ '' α.data.sphereMark = β.data.sphereMark := by
  ext y
  obtain ⟨x, rfl⟩ := f.φ.φ.surjective y
  exact f.φ.φ.injective.mem_set_image.trans (mem_sphereMark_iso f hk hδ x).symm

/-- **Isomorphisms preserve the marked sphere.** -/
theorem IsMarked.iso [T2Space Q] (h : α.IsMarked) (f : Iso α β) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi) : β.IsMarked := by
  refine ⟨?_, ?_, fun c P h1 => ?_⟩
  · rw [← image_sphereMark_iso f hk hδ]; exact (ncard_image_of_injective _ f.φ.φ.injective).trans h.marks
  · obtain ⟨c, hc⟩ := h.sphere
    obtain ⟨x, rfl⟩ := α.exists_pieceOf c
    exact ⟨_, (connInv_iso f hk hδ hδ' x).trans hc⟩
  · obtain ⟨y, rfl⟩ := β.exists_pieceOf c
    obtain ⟨x, rfl⟩ := f.φ.φ.surjective y
    exact h.no_cyl _ P ((connInv_iso f hk hδ hδ' x).symm.trans h1)

/-- **The marked sphere is one component of the surface.** The points of `sphereMark` lie on one component `C`; it is simply connected, it is a connected part of the building, and its only special points are these marked points. -/
theorem IsMarked.exists_sphere [T2Space Q] (h : α.IsMarked) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) :
    ∃ x ∈ α.data.sphereMark, SimplyConnectedSpace (connectedComponent x) ∧ α.data.special ∩ connectedComponent x = α.data.sphereMark ∧ α.connSet (α.dom.pieceOf x) = connectedComponent x ∧ α.connInv (α.dom.pieceOf x) = sphereInv := by
  obtain ⟨c, hc⟩ := h.sphere
  obtain ⟨x, hx, rfl, hs, hsp, he⟩ := exists_sphere_of_partInv hk hδ ((connInv_eq_sphereInv_iff hk hδ c).1 hc)
  have hx' : x ∈ α.data.sphereMark := (mem_sphereMark_iff hk hδ).2 ⟨hx, hc⟩
  have h1 : (α.data.mark ∩ connectedComponent x).ncard = 3 := congrArg (fun t => t.2.2) hx'.2
  have h2 : α.data.mark ∩ connectedComponent x ⊆ α.data.sphereMark := fun y hy => ⟨hy.1, connectedComponent_eq hy.2 ▸ hx'.2⟩
  exact ⟨x, hx', hs, hsp.trans (eq_of_subset_of_ncard_le h2 (by rw [h1, h.marks]) (α.isBuilding.finite_mark.subset BuildingData.sphereMark_subset)), he, hc⟩

/-- **A building has a marked sphere if there are three marked points on the parts with the invariant `sphereInv`**, and no part with the invariant of a trivial cylinder. -/
theorem isMarked_of_ncard [T2Space Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (h : α.data.sphereMark.ncard = 3) (h' : ∀ c P, α.connInv c ≠ Invariants.cyl {P}) : α.IsMarked := by
  obtain ⟨x, hx⟩ := nonempty_of_ncard_ne_zero (s := α.data.sphereMark) (by rw [h]; decide)
  exact ⟨h, ⟨_, ((mem_sphereMark_iff hk hδ).1 hx).2⟩, h'⟩

/-- **A building has a marked sphere if and only if exactly one connected part has the invariant `sphereInv`**, and no connected part has the invariant of a trivial cylinder. -/
theorem isMarked_iff_existsUnique [T2Space Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) : α.IsMarked ↔ (∃! c, α.connInv c = sphereInv) ∧ ∀ c P, α.connInv c ≠ Invariants.cyl {P} := by
  constructor
  · intro h
    obtain ⟨x, -, -, hsp, -, hi⟩ := h.exists_sphere hk hδ
    refine ⟨⟨_, hi, fun d hd => ?_⟩, h.no_cyl⟩
    obtain ⟨y, hy, rfl, -, -, he⟩ := exists_sphere_of_partInv hk hδ ((connInv_eq_sphereInv_iff hk hδ d).1 hd)
    exact (component_subset (α.isClopen_connSet (α.dom.pieceOf x)) (x := x) rfl (hsp.superset ((mem_sphereMark_iff hk hδ).2 ⟨hy, hd⟩)).2)
  · rintro ⟨⟨c, hc, hu⟩, h'⟩
    obtain ⟨x, hx, rfl, -, -, he⟩ := exists_sphere_of_partInv hk hδ ((connInv_eq_sphereInv_iff hk hδ c).1 hc)
    refine ⟨?_, ⟨_, hc⟩, h'⟩
    have h1 : (α.data.mark ∩ α.connSet (α.dom.pieceOf x)).ncard = 3 := congrArg (fun t => t.1.2.2) hc
    rw [← h1]
    exact congrArg ncard (Set.ext fun y => (mem_sphereMark_iff hk hδ).trans (and_congr_right fun _ => ⟨fun h => hu _ h, fun h => (congrArg α.connInv (show α.dom.pieceOf y = α.dom.pieceOf x from h)).trans hc⟩))

/-- **If there are only three marked points, then they are the points of the marked sphere.** -/
theorem IsMarked.sphereMark_eq (h : α.IsMarked) (h3 : α.data.mark.ncard = 3) : α.data.sphereMark = α.data.mark :=
  eq_of_subset_of_ncard_le BuildingData.sphereMark_subset (by rw [h3, h.marks]) α.isBuilding.finite_mark

theorem IsMarked.ncard_eq_iff (h : α.IsMarked) : α.data.mark.ncard = 3 ↔ α.data.mark ⊆ α.data.sphereMark :=
  ⟨fun h3 => (h.sphereMark_eq h3).ge, fun h1 => by rw [← h.marks, (BuildingData.sphereMark_subset).antisymm h1]⟩

/-- **A building with a marked sphere and one floor has no trivial cylinders.** -/
theorem IsMarked.not_isTrivialCyl [T2Space Q] [CompactSpace Q] (h : α.IsMarked) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (ht : α.data.top = 0) (x : α.dom.S) : ¬ α.data.IsTrivialCyl x := fun hx => by
  have hB := α.isBuilding
  have hf : ∀ y, α.data.floor y = 0 := fun y => Nat.le_zero.1 ((hB.floor_le y).trans ht.le)
  have hif : ∀ y z, ¬ α.data.IsIface y z := fun y z h1 => by have h2 := h1.2; rw [hf, hf] at h2; omega
  have hpos : α.data.posAll = α.data.pos := by
    ext y; exact ⟨fun h1 => h1.resolve_right fun ⟨z, hz⟩ => hif _ _ hz, Or.inl⟩
  have hneg : α.data.negAll = α.data.neg := by
    ext y; exact ⟨fun h1 => h1.resolve_right fun ⟨z, hz⟩ => hif _ _ hz, Or.inl⟩
  have hl : LocallyConnectedSpace α.dom.S := ChartedSpace.locallyConnectedSpace E2 α.dom.S
  have hC : IsClopen (connectedComponent x) := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have hc : α.connSet (α.dom.pieceOf x) = connectedComponent x := by
    refine Subset.antisymm (fun y hy => ?_) (component_subset (α.isClopen_connSet _) rfl)
    exact NodedSurface.mem_of_pieceOf_eq hC (fun a b hab ha => (hB.not_isTrivialCyl_of_isNode ⟨hab, (hf a).trans (hf b).symm⟩ (hx.of_mem ha)).elim) (show α.dom.pieceOf x = α.dom.pieceOf y from (hy : _ = _).symm) mem_connectedComponent
  obtain ⟨-, z, hz, z', hz', hne, hsp, ho, P, hP, -⟩ := id hx
  rw [hpos] at hz
  rw [hneg] at hz'
  have hzC : z ∈ connectedComponent x := (hsp.superset (Or.inl rfl)).2
  have hzC' : z' ∈ connectedComponent x := (hsp.superset (Or.inr rfl)).2
  have e1 : α.data.neg ∩ connectedComponent x = {z'} := by
    refine Subset.antisymm (fun y hy => ?_) (singleton_subset_iff.2 ⟨hz', hzC'⟩)
    rcases hsp.subset ⟨Or.inl (Or.inl (Or.inl hy.1)), hy.2⟩ with rfl | h1
    · exact (disjoint_left.1 hB.neg_pos hy.1 hz).elim
    · exact h1
  have e2 : α.data.pos ∩ connectedComponent x = {z} := by
    refine Subset.antisymm (fun y hy => ?_) (singleton_subset_iff.2 ⟨hz, hzC⟩)
    rcases hsp.subset ⟨Or.inl (Or.inr hy.1), hy.2⟩ with h1 | rfl
    · exact h1
    · exact (disjoint_left.1 hB.neg_pos hz' hy.1).elim
  refine h.no_cyl (α.dom.pieceOf x) (some P) ?_
  rw [connInv, hc, e1, e2, labels_singleton, labels_singleton, ← ho, hP, hB.partInv_trivial hk hδ hC fun y hy => hx.of_mem hy]
  rfl

/-- **The marked points of the spheres of a part** are those of the building. -/
theorem mem_sphereMark_agree [T2Space Q] {ι : β.dom.S → α.dom.S} {s : ℕ} (hA : BuildingData.Agree ι β.data α.data s) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (y : β.dom.S) : ι y ∈ α.data.sphereMark ↔ y ∈ β.data.sphereMark := by
  have hl : LocallyConnectedSpace α.dom.S := ChartedSpace.locallyConnectedSpace E2 α.dom.S
  have hC : IsClopen (connectedComponent (ι y)) := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  refine and_congr (hA.mark y) ?_
  rw [← hA.partInv_eq α.isBuilding β.isBuilding hk hδ hC (hA.emb.isClopen_range.connectedComponent_subset ⟨y, rfl⟩), hA.emb.preimage_component]

/-- If the marked points of the spheres of a building lie in a part, then they are the images of those of the part. -/
theorem image_sphereMark_agree [T2Space Q] {ι : β.dom.S → α.dom.S} {s : ℕ} (hA : BuildingData.Agree ι β.data α.data s) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hs : α.data.sphereMark ⊆ range ι) : ι '' β.data.sphereMark = α.data.sphereMark := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩; exact (mem_sphereMark_agree hA hk hδ z).2 hz
  · intro hy
    obtain ⟨z, rfl⟩ := hs hy
    exact ⟨z, (mem_sphereMark_agree hA hk hδ z).1 hy, rfl⟩

section Sequence

variable {J : H.CompatibleJ} {δs : WeightSequence J} {α β : Building H 3 (δs.δ 0).δ}

/-- `image_sphereMark_iso` for the weights of a sequence. -/
theorem Iso.sphereMark [T2Space Q] (f : Iso α β) : f.φ.φ '' α.data.sphereMark = β.data.sphereMark := image_sphereMark_iso f le_rfl (δs.δ 0).pos

/-- `mem_sphereMark_agree` for the weights of a sequence. -/
theorem _root_.SFT.BuildingData.Agree.sphereMark [T2Space Q] {ι : β.dom.S → α.dom.S} {s : ℕ} (hA : BuildingData.Agree ι β.data α.data s) (y : β.dom.S) : ι y ∈ α.data.sphereMark ↔ y ∈ β.data.sphereMark := mem_sphereMark_agree hA le_rfl (δs.δ 0).pos y

/-- `image_sphereMark_agree` for the weights of a sequence. -/
theorem _root_.SFT.BuildingData.Agree.image_sphereMark [T2Space Q] {ι : β.dom.S → α.dom.S} {s : ℕ} (hA : BuildingData.Agree ι β.data α.data s) (hs : α.data.sphereMark ⊆ range ι) : ι '' β.data.sphereMark = α.data.sphereMark := image_sphereMark_agree hA le_rfl (δs.δ 0).pos hs

end Sequence

/-! ## 4. The buildings with the invariant of the sphere -/

/-- **A building with the invariant `sphereInv` is one sphere** with three marked points and no other special points, on one floor. It need not be holomorphic. -/
theorem exists_sphere_of_inv [T2Space Q] [CompactSpace Q] (h : α.inv = sphereInv) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) :
    ∃ x ∈ α.data.mark, SimplyConnectedSpace (connectedComponent x) ∧ connectedComponent x = univ ∧ α.data.special = α.data.mark ∧ α.data.mark.ncard = 3 ∧ α.data.top = 0 := by
  have hB := α.isBuilding
  obtain ⟨x, -, hx, hs, hsp, ht⟩ := hB.exists_sphere_of_partInv hk hδ isClopen_univ (congrArg (fun t => t.1) h) fun x => notMem_mark_of_isTrivialCyl
  rw [inter_univ] at hsp
  have hm : α.data.mark.ncard = 3 := by
    have h1 : (α.data.mark ∩ univ).ncard = 3 := congrArg (fun t => t.1.2.2) h
    rwa [inter_univ] at h1
  have hl : LocallyConnectedSpace α.dom.S := ChartedSpace.locallyConnectedSpace E2 α.dom.S
  have hC : IsClopen (connectedComponent x) := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have hnode : ∀ a b, s(a, b) ∈ α.dom.nodes → a ∈ connectedComponent x → b ∈ connectedComponent x := fun a b hab ha => by
    have h3 : a ∈ α.data.special ∩ connectedComponent x := ⟨Or.inr ⟨_, hab, Sym2.mem_mk_left _ _⟩, ha⟩
    rw [hsp] at h3
    exact (disjoint_left.1 hB.free_nodal (Or.inl (Or.inr h3)) ⟨_, hab, Sym2.mem_mk_left _ _⟩).elim
  have hu : connectedComponent x = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_contra hy
    obtain ⟨z, hz, -⟩ := exists_neg_of_trivial α (α.dom.pieceOf y) fun z hz => ht z trivial fun h1 => hy (NodedSurface.mem_of_pieceOf_eq hC hnode hz h1)
    rw [(no_ends h).1] at hz
    exact hz
  have hf : ∀ y, α.data.floor y = α.data.floor x := fun y => by
    have h1 : IsClopen {z | α.data.floor z = α.data.floor x} := hB.isClopen_floor (· = α.data.floor x)
    exact component_subset h1 (x := x) rfl (hu ▸ mem_univ y)
  refine ⟨x, hx, hs, hu, by rw [hu, inter_univ] at hsp; exact hsp, hm, ?_⟩
  obtain ⟨a, ha, -⟩ := hB.nontrivial 0 (Nat.zero_le _)
  obtain ⟨b, hb, -⟩ := hB.nontrivial α.data.top le_rfl
  rw [← hb, hf b, ← hf a, ha]

theorem cyl_ne_sphereInv (s : Multiset (OrbitsStar H)) : Invariants.cyl s ≠ sphereInv := fun h => by
  have h1 : (0 : ℕ) = 3 := congrArg (fun t => t.1.2.2) h
  omega

/-- **The buildings with the invariant `sphereInv` have a marked sphere.** -/
theorem isMarked_of_inv [T2Space Q] [CompactSpace Q] (h : α.inv = sphereInv) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) : α.IsMarked := by
  obtain ⟨x, -, -, hu, -, hm, -⟩ := exists_sphere_of_inv h hk hδ
  have h1 : ∀ c, α.connInv c = sphereInv := fun c => by
    obtain ⟨y, rfl⟩ := α.exists_pieceOf c
    have h2 : α.connSet (α.dom.pieceOf y) = univ := univ_subset_iff.1 (by
      have h3 : connectedComponent y = univ := (connectedComponent_eq (hu ▸ mem_univ y)).symm.trans hu
      rw [← h3]; exact component_subset (α.isClopen_connSet _) rfl)
    rw [connInv, h2, inter_univ, inter_univ]; exact h
  have h3 : α.data.sphereMark = α.data.mark := Subset.antisymm BuildingData.sphereMark_subset fun y hy => (mem_sphereMark_iff hk hδ).2 ⟨hy, h1 _⟩
  exact ⟨h3 ▸ hm, ⟨α.dom.pieceOf x, h1 _⟩, fun c P h2 => cyl_ne_sphereInv _ (h2.symm.trans (h1 c))⟩

end Building

/-! ## 5. The set of the marked buildings -/

section Set

variable {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] (δ : WeightSequence J)

/-- **The set of the points of the space of stable buildings with a marked sphere.** -/
def markedSet : Set (BldSpace δ) := {z | ∃ α : Building H 3 (δ.δ 0).δ, buildingClass δ α = z ∧ α.IsMarked}

variable {δ}

theorem mem_markedSet {α : Building H 3 (δ.δ 0).δ} : buildingClass δ α ∈ markedSet δ ↔ α.IsMarked := by
  refine ⟨fun ⟨β, h1, h2⟩ => ?_, fun h => ⟨α, rfl, h⟩⟩
  obtain ⟨f⟩ := buildingClass_eq.1 h1
  exact h2.iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt

open Building in
/-- **The constant spheres with three marked points belong to the set**, for every value `q₀`. -/
theorem exists_mem_markedSet (δ : WeightSequence J) (q₀ : Q) : ∃ c₀ : Building H 3 (δ.δ 0).δ, c₀.data.top = 0 ∧ c₀.inv = sphereInv ∧ (∀ x, c₀.data.u x = q₀) ∧ buildingClass δ c₀ ∈ markedSet δ := by
  obtain ⟨c₀, h1, h2, h3⟩ := exists_const (H := H) q₀ (δ.δ 0).δ
  exact ⟨c₀, h1, h2, h3, mem_markedSet.2 (isMarked_of_inv h2 le_rfl (δ.δ 0).pos)⟩

end Set

end SFT
