import SFT.Invariance.MarkedOpen

/-!
# Buildings with one constant sphere and further marked points

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4: the comparison of two choices of the perturbation. The curves in the cobordism are replaced by the buildings `b ⊔ c`, where `c` is a constant sphere with three marked points; the floor with `c` is the level which cannot be
shifted. Here `b` may have marked points itself. So the marked points do not determine `c`, and `c` is described by its invariant `sphereInv = ((0, 2, 3), 0, 0)`.

* **`Building.HasSphere`**: exactly one connected part of the building has the invariant `sphereInv`, and no connected part has the invariant of a trivial cylinder.
* **`Building.isMarked_iff_hasSphere`**: the buildings with a marked sphere, `Building.IsMarked`, are those with this property and exactly three marked points.
* **`Building.connInv_eq_sphereInv_iff`**, `Building.connInv_eq_sphereInv_iff_comp`: a connected part has the invariant `sphereInv` if and only if it has the area `0`, the Euler characteristic `2` and three marked points; this can be read off from one component of the surface.
* `Building.sphereMark α`: the marked points on the connected parts with the invariant `sphereInv`. In a building with the property these are three points, **`Building.HasSphere.ncard_sphereMark`**, on one component, **`Building.HasSphere.exists_sphere`**.
* `Building.HasSphere.iso`: isomorphisms preserve the property. `Building.hasSphere_of_inv`: the constant sphere alone has it.
* `Building.hasSphere_glued`: a glued building of a chart has the property if and only if the building at the centre has it. **`isClopen_hasSphereSet`**: the set of the points of the space of stable buildings with this property is open and closed.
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

namespace Building

variable {k : ℕ} {δ : OrbitsStar H → ℝ} {α β : Building H k δ}

/-! ## 1. The connected parts with the invariant of the sphere -/

section Part

variable [T2Space Q]

/-- **An open and closed set with area `0`, `χ = 2` and three marked points which is contained in one connected part and closed under the nodal pairs** is one component `C`; it is simply connected, and its only special points are three marked points. -/
theorem exists_sphere_of_partInv (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) {c : α.dom.PieceIdx} (h : α.data.partInv (α.connSet c) = (0, 2, 3)) :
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
theorem connInv_eq_sphereInv_iff (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (c : α.dom.PieceIdx) : α.connInv c = sphereInv ↔ α.data.partInv (α.connSet c) = (0, 2, 3) := by
  refine ⟨fun h => congrArg (fun t => t.1) h, fun h => ?_⟩
  obtain ⟨x, -, -, -, hsp, he⟩ := exists_sphere_of_partInv hk hδ h
  have h3 : ∀ A : Set α.dom.S, A ⊆ α.data.punct → labels (A ∩ α.connSet c) α.data.orbit = 0 := fun A hA => by
    rw [he, show A ∩ connectedComponent x = ∅ from eq_empty_of_forall_notMem fun y hy => notMem_punct_of_special hsp hy.2 (hA hy.1)]
    exact labels_empty _
  exact Prod.ext h (Prod.ext (h3 _ fun y hy => Or.inr (Or.inl hy)) (h3 _ fun y hy => Or.inl (Or.inl hy)))

/-- **The same condition on one component of the surface**: the connected part of `x` has the invariant `sphereInv` if and only if the component of `x` has the area `0`, the Euler characteristic `2` and three marked points. -/
theorem connInv_eq_sphereInv_iff_comp (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (x : α.dom.S) : α.connInv (α.dom.pieceOf x) = sphereInv ↔ α.data.partInv (connectedComponent x) = (0, 2, 3) := by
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

end Part

/-! ## 2. The property -/

/-- **A building with one constant sphere**: exactly one connected part has the invariant of a constant sphere with three marked points, and no connected part has the invariant of a trivial cylinder. There may be further marked points on the other parts. -/
structure HasSphere (α : Building H k δ) : Prop where
  sphere : ∃! c, α.connInv c = sphereInv
  no_cyl : ∀ c P, α.connInv c ≠ Invariants.cyl {P}

/-- The marked points on the connected parts with the invariant `sphereInv`. -/
def sphereMark (α : Building H k δ) : Set α.dom.S := {x | x ∈ α.data.mark ∧ α.connInv (α.dom.pieceOf x) = sphereInv}

theorem sphereMark_subset : α.sphereMark ⊆ α.data.mark := fun _ h => h.1

/-- **Isomorphisms map the marked points of the spheres to the marked points of the spheres.** -/
theorem mem_sphereMark_iso [T2Space Q] (f : Iso α β) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi) (x : α.dom.S) : f.φ.φ x ∈ β.sphereMark ↔ x ∈ α.sphereMark := by
  refine and_congr ?_ (by rw [connInv_iso f hk hδ hδ'])
  rw [← f.mark]
  exact f.φ.φ.injective.mem_set_image

/-- **Isomorphisms preserve the property.** -/
theorem HasSphere.iso [T2Space Q] (h : α.HasSphere) (f : Iso α β) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi) : β.HasSphere := by
  refine ⟨?_, fun c P h1 => ?_⟩
  · obtain ⟨c, hc, hu⟩ := h.sphere
    obtain ⟨x, rfl⟩ := α.exists_pieceOf c
    refine ⟨_, (connInv_iso f hk hδ hδ' x).trans hc, fun d hd => ?_⟩
    obtain ⟨y, rfl⟩ := β.exists_pieceOf d
    obtain ⟨z, rfl⟩ := f.φ.φ.surjective y
    exact (pieceOf_iso f.φ z x).2 (hu _ ((connInv_iso f hk hδ hδ' z).symm.trans hd))
  · obtain ⟨y, rfl⟩ := β.exists_pieceOf c
    obtain ⟨x, rfl⟩ := f.φ.φ.surjective y
    exact h.no_cyl _ P ((connInv_iso f hk hδ hδ' x).symm.trans h1)

/-- **The sphere is one component of the surface.** The marked points of `sphereMark` lie on one component `C`; it is simply connected, it is a connected part of the building, and its only special points are these marked points. -/
theorem HasSphere.exists_sphere [T2Space Q] (h : α.HasSphere) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) :
    ∃ x ∈ α.sphereMark, SimplyConnectedSpace (connectedComponent x) ∧ α.data.special ∩ connectedComponent x = α.sphereMark ∧ α.connSet (α.dom.pieceOf x) = connectedComponent x ∧ α.connInv (α.dom.pieceOf x) = sphereInv := by
  obtain ⟨c, hc, hu⟩ := h.sphere
  obtain ⟨x, hx, rfl, hs, hsp, he⟩ := exists_sphere_of_partInv hk hδ ((connInv_eq_sphereInv_iff hk hδ c).1 hc)
  refine ⟨x, ⟨hx, hc⟩, hs, hsp.trans (Set.ext fun y => and_congr_right fun _ => ?_), he, hc⟩
  rw [← he]
  exact ⟨fun h1 => (congrArg α.connInv (show α.dom.pieceOf y = α.dom.pieceOf x from h1)).trans hc, fun h1 => hu _ h1⟩

/-- **There are three marked points on the sphere.** -/
theorem HasSphere.ncard_sphereMark [T2Space Q] (h : α.HasSphere) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) : α.sphereMark.ncard = 3 := by
  obtain ⟨x, -, -, hsp, he, hi⟩ := h.exists_sphere hk hδ
  have h1 : (α.data.mark ∩ α.connSet (α.dom.pieceOf x)).ncard = 3 := congrArg (fun t => t.1.2.2) hi
  rw [← h1]
  refine congrArg ncard (Set.ext fun y => ⟨fun hy => ⟨hy.1, he ▸ (hsp.superset hy).2⟩, fun hy => hsp.subset ⟨Or.inl (Or.inl (Or.inr hy.1)), he ▸ hy.2⟩⟩)

/-- **The buildings with a marked sphere are the buildings with one constant sphere and three marked points.** A second part with the invariant `sphereInv` would have three further marked points. -/
theorem isMarked_iff_hasSphere : α.IsMarked ↔ α.HasSphere ∧ α.data.mark.ncard = 3 := by
  refine ⟨fun h => ⟨⟨?_, h.no_cyl⟩, h.marks⟩, fun h => ⟨h.2, h.1.sphere.exists, h.1.no_cyl⟩⟩
  obtain ⟨c, hc⟩ := h.sphere
  have h1 : ∀ d, α.connInv d = sphereInv → α.data.mark ⊆ α.connSet d := fun d hd => by
    have h2 : (α.data.mark ∩ α.connSet d).ncard = 3 := congrArg (fun t => t.1.2.2) hd
    exact inter_eq_left.1 (eq_of_subset_of_ncard_le inter_subset_left (by rw [h2, h.marks]) α.isBuilding.finite_mark)
  obtain ⟨x, hx⟩ : α.data.mark.Nonempty := nonempty_of_ncard_ne_zero (by rw [h.marks]; decide)
  exact ⟨c, hc, fun d hd => (h1 d hd hx : α.dom.pieceOf x = d).symm.trans (h1 c hc hx)⟩

theorem IsMarked.hasSphere (h : α.IsMarked) : α.HasSphere := (isMarked_iff_hasSphere.1 h).1

/-- In a building with a marked sphere all marked points lie on the sphere. -/
theorem IsMarked.sphereMark_eq (h : α.IsMarked) : α.sphereMark = α.data.mark := by
  refine Subset.antisymm sphereMark_subset fun x hx => ⟨hx, ?_⟩
  obtain ⟨c, hc⟩ := h.sphere
  have h2 : (α.data.mark ∩ α.connSet c).ncard = 3 := congrArg (fun t => t.1.2.2) hc
  have h3 : α.data.mark ⊆ α.connSet c := inter_eq_left.1 (eq_of_subset_of_ncard_le inter_subset_left (by rw [h2, h.marks]) α.isBuilding.finite_mark)
  exact (congrArg α.connInv (show α.dom.pieceOf x = c from h3 hx)).trans hc

/-- **The buildings with the invariant `sphereInv` have the property.** -/
theorem hasSphere_of_inv [T2Space Q] [CompactSpace Q] (h : α.inv = sphereInv) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) : α.HasSphere := (isMarked_of_inv h hk hδ).hasSphere

/-- **A building with one floor and without a connected part with the invariant of a trivial cylinder has no trivial cylinders.** -/
theorem not_isTrivialCyl_of_no_cyl [T2Space Q] [CompactSpace Q] (h : ∀ c P, α.connInv c ≠ Invariants.cyl {P}) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (ht : α.data.top = 0) (x : α.dom.S) : ¬ α.data.IsTrivialCyl x := fun hx => by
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
  refine h (α.dom.pieceOf x) (some P) ?_
  rw [connInv, hc, e1, e2, labels_singleton, labels_singleton, ← ho, hP, hB.partInv_trivial hk hδ hC fun y hy => hx.of_mem hy]
  rfl

theorem HasSphere.not_isTrivialCyl [T2Space Q] [CompactSpace Q] (h : α.HasSphere) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (ht : α.data.top = 0) (x : α.dom.S) : ¬ α.data.IsTrivialCyl x := not_isTrivialCyl_of_no_cyl h.no_cyl hk hδ ht x

end Building

/-! ## 3. Glued buildings -/

variable {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

open Building

namespace ChartData

variable {X : ChartData δ}

/-- **The marked points of the spheres of a glued building** are those of the building at the centre. -/
theorem mem_sphereMark_glued {p : X.Sp 0} (hp : p ∈ X.O) (ha : SameAreas (X.𝓕.agrees_parO p) H X.B.u (glued p hp).data.u) {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ (bld X.hB).sphereMark) : pr p y ∈ (glued p hp).sphereMark :=
  ⟨⟨y, hy.1, rfl⟩, (connInv_glued hp ha _ y rfl).trans hy.2⟩

/-- **A glued building has the property if and only if the building at the centre has it.** -/
theorem hasSphere_glued {p : X.Sp 0} (hp : p ∈ X.O) (ha : SameAreas (X.𝓕.agrees_parO p) H X.B.u (glued p hp).data.u) : (glued p hp).HasSphere ↔ (bld X.hB).HasSphere := by
  -- the connected parts correspond to each other
  have e1 : ∀ ζ ζ' : (glued p hp).dom.S, (glued p hp).dom.pieceOf ζ = (glued p hp).dom.pieceOf ζ' ↔ ζ.1 = ζ'.1 := NodedSurface.pieceOf_sigma
  have e2 : ∀ y y' : (bld X.hB).dom.S, (bld X.hB).dom.pieceOf y = (bld X.hB).dom.pieceOf y' ↔ y.1 = y'.1 := NodedSurface.pieceOf_sigma
  have h2 : ∀ ζ : (glued p hp).dom.S, ∃ y : (bld X.hB).dom.S, ζ.1 = y.1 := fun ζ => by
    obtain ⟨y, -, rfl⟩ := MultiDisks.exists_rep (X.𝓕.agrees_parO p) ζ
    exact ⟨y, rfl⟩
  have h3 : ∀ y : (bld X.hB).dom.S, ∃ ζ : (glued p hp).dom.S, ζ.1 = y.1 := fun y => by
    obtain ⟨z⟩ := (((X.𝓕.𝔅.𝒟 y.1).glueC (gluePar p.1 y.1) _ (X.𝓕.agrees_parO p y.1))).connected.toNonempty
    obtain ⟨z, -⟩ := Quot.exists_rep z
    exact ⟨⟨y.1, z⟩, rfl⟩
  constructor
  · rintro ⟨⟨c, b, hu⟩, d⟩
    refine ⟨?_, fun c P => ?_⟩
    · obtain ⟨ζ, rfl⟩ := (glued p hp).exists_pieceOf c
      obtain ⟨y, hy⟩ := h2 ζ
      refine ⟨_, (connInv_glued hp ha ζ y hy).symm.trans b, fun c' hc' => ?_⟩
      obtain ⟨y', rfl⟩ := (bld X.hB).exists_pieceOf c'
      obtain ⟨ζ', hζ'⟩ := h3 y'
      exact (e2 _ _).2 (hζ'.symm.trans (((e1 _ _).1 (hu _ ((connInv_glued hp ha ζ' y' hζ').trans hc'))).trans hy))
    · obtain ⟨y, rfl⟩ := (bld X.hB).exists_pieceOf c
      obtain ⟨ζ, hζ⟩ := h3 y
      rw [← connInv_glued hp ha ζ y hζ]; exact d _ P
  · rintro ⟨⟨c, b, hu⟩, d⟩
    refine ⟨?_, fun c P => ?_⟩
    · obtain ⟨y, rfl⟩ := (bld X.hB).exists_pieceOf c
      obtain ⟨ζ, hζ⟩ := h3 y
      refine ⟨_, (connInv_glued hp ha ζ y hζ).trans b, fun c' hc' => ?_⟩
      obtain ⟨ζ', rfl⟩ := (glued p hp).exists_pieceOf c'
      obtain ⟨y', hy'⟩ := h2 ζ'
      exact (e1 _ _).2 (hy'.trans (((e2 _ _).1 (hu _ ((connInv_glued hp ha ζ' y' hy').symm.trans hc'))).trans hζ.symm))
    · obtain ⟨ζ, rfl⟩ := (glued p hp).exists_pieceOf c
      obtain ⟨y, hy⟩ := h2 ζ
      rw [connInv_glued hp ha ζ y hy]; exact d _ P

end ChartData

/-! ## 4. The set of the buildings with one constant sphere -/

variable [CompactSpace Q]

/-- **Near `[α]` all buildings are isomorphic to glued buildings of one chart centred at `α`**, whose parts have the areas of the parts of `α`. -/
theorem eventually_exists_glued (α : Building H 3 (δ.δ 0).δ) :
    ∃ X : ChartData δ, Nonempty (Building.Iso (bld X.hB) α) ∧ ∀ᶠ z in @nhds (BldSpace δ) _ (buildingClass δ α), ∀ β : Building H 3 (δ.δ 0).δ, buildingClass δ β = z →
      ∃ (p : X.Sp 0) (hp : p ∈ X.O), SameAreas (X.𝓕.agrees_parO p) H X.B.u (ChartData.glued p hp).data.u ∧ Nonempty (Building.Iso β (ChartData.glued p hp)) := by
  let D := buildingsData δ
  let _ := orbitTop D.compatible D.cover
  let a : (buildings δ).Obj := (α, none)
  obtain ⟨X, hX, hA, ha, Ψ, hΨ⟩ := exists_areaChart a
  obtain ⟨Ψ, hΨ'⟩ := Ψ
  obtain rfl : Ψ = X.uniformizer hX := hΨ
  have ho := isOrbitChart_orbitTop D.compatible D.cover ⟨X.uniformizer hX, hΨ'⟩
  have hiso : ∀ {b b' : (buildings δ).Obj}, (buildings δ).π b = (buildings δ).π b' → Nonempty (Building.Iso b.1 b'.1) := fun h => (namedBuildings_π_eq_iff _ _ _ _ _).1 h
  obtain ⟨f, -⟩ := X.exists_isoCenter
  obtain ⟨g⟩ := hiso ha
  refine ⟨X, ⟨f.trans g⟩, ?_⟩
  change ∀ᶠ z in 𝓝 ((buildings δ).π a), _
  rw [← ha]
  refine (ho.isOpenMap.nhds_le X.centerPt) ?_
  rw [mem_map]
  have hc : Tendsto (fun x : X.Space => x.down.1) (𝓝 X.centerPt) (𝓝 X.center) := (continuous_subtype_val.comp continuous_uliftDown).tendsto X.centerPt
  filter_upwards [hc.eventually hA] with x hx β hβ
  obtain ⟨h⟩ := hiso (b := (β, none)) hβ
  exact ⟨x.down.1, x.down.2, hx x.down.2, ⟨h⟩⟩

variable (δ) in
/-- **The set of the points of the space of stable buildings with one constant sphere.** -/
def hasSphereSet : Set (BldSpace δ) := {z | ∃ α : Building H 3 (δ.δ 0).δ, buildingClass δ α = z ∧ α.HasSphere}

theorem hasSphere_iff_of_iso {α β : Building H 3 (δ.δ 0).δ} (f : Building.Iso α β) : α.HasSphere ↔ β.HasSphere :=
  ⟨fun h => h.iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt, fun h => h.iso f.symm le_rfl (δ.δ 0).pos (δ.δ 0).lt⟩

theorem mem_hasSphereSet {α : Building H 3 (δ.δ 0).δ} : buildingClass δ α ∈ hasSphereSet δ ↔ α.HasSphere := by
  refine ⟨fun ⟨β, h1, h2⟩ => ?_, fun h => ⟨α, rfl, h⟩⟩
  obtain ⟨f⟩ := buildingClass_eq.1 h1
  exact (hasSphere_iff_of_iso f).1 h2

/-- The buildings with a marked sphere belong to the set. -/
theorem markedSet_subset : markedSet δ ⊆ hasSphereSet δ := fun _ ⟨α, h1, h2⟩ => ⟨α, h1, h2.hasSphere⟩

/-- **Near `[α]` all buildings have the property, or none.** -/
theorem eventually_hasSphere_iff (α : Building H 3 (δ.δ 0).δ) : ∀ᶠ z in @nhds (BldSpace δ) _ (buildingClass δ α), ∀ β : Building H 3 (δ.δ 0).δ, buildingClass δ β = z → (β.HasSphere ↔ α.HasSphere) := by
  obtain ⟨X, ⟨e⟩, h⟩ := eventually_exists_glued α
  filter_upwards [h] with z hz β hβ
  obtain ⟨p, hp, ha, ⟨f⟩⟩ := hz β hβ
  exact (hasSphere_iff_of_iso f).trans ((ChartData.hasSphere_glued hp ha).trans (hasSphere_iff_of_iso e))

/-- **The set of the points of the space of stable buildings with one constant sphere is open and closed.** -/
theorem isClopen_hasSphereSet [HasProperEmbedding E Q] : IsClopen (hasSphereSet δ) := by
  refine ⟨⟨isOpen_iff_mem_nhds.2 fun z hz => ?_⟩, isOpen_iff_mem_nhds.2 fun z hz => ?_⟩
  · obtain ⟨α, rfl⟩ := exists_buildingClass z
    filter_upwards [eventually_hasSphere_iff α] with z hz' h
    obtain ⟨β, rfl⟩ := exists_buildingClass z
    exact hz (mem_hasSphereSet.2 ((hz' β rfl).1 (mem_hasSphereSet.1 h)))
  · obtain ⟨α, rfl⟩ := exists_buildingClass z
    filter_upwards [eventually_hasSphere_iff α] with z hz'
    obtain ⟨β, rfl⟩ := exists_buildingClass z
    exact mem_hasSphereSet.2 ((hz' β rfl).2 (mem_hasSphereSet.1 hz))

end SFT
