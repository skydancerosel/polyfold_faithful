import SFT.Orientation.JoinCylinders
import SFT.Orientation.FloorTransfer
import SFT.Orientation.CentreRelated
import SFT.Perturbation.SameShapeClass

/-!
# The points with constraints which are not on trivial cylinders stabilize the glued buildings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.4, 9.2 and 11.1; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.6 and §1.8.

A chart uses additional points, with constraints, such that all components of the building `B` at the centre are stable. On each trivial cylinder there is at least one such point. Let `B` be a building where each trivial cylinder meets, at an interface, a component which is not a trivial cylinder
(`BuildingData.CylSeparated`), and let `C` be a building glued from `B`, with all interfaces glued. The points on the trivial cylinders are then not needed for `C`:

* `ChartData.kept`: the additional points which are not on trivial cylinders. The others are on trivial cylinders, and the anchors are not (`mem_cyl_of_notMem_kept`, `ChartData.anchor_spec`);
* **`ChartData.not_isTrivialCyl_glued`**: `C` has no trivial cylinders, if corresponding parts of `B` and `C` have the same areas;
* **`ChartData.not_isUnstableFor_glued`**: the components of `C` are stable with the special points and the points `kept`: a component which is not stable would be glued from trivial cylinders only;
* **`ChartData.holFields_kept`**: so there are no holomorphic vector fields on `C` which vanish at these points. `ChartData.holFields_kept_iso`, `ChartData.floorLev_cyl_eq_empty`: the same for a chart centred at a building isomorphic to `C`;
* `Building.cylSeparated_join`: the building `join v u M` has the property, if `v` and `u` have no trivial cylinders.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

/-! ## 1. Buildings whose trivial cylinders are separated -/

/-- **Each trivial cylinder meets, at an interface, a component which is not a trivial cylinder.** -/
def BuildingData.CylSeparated {X : NodedSurface} (B : BuildingData H X) : Prop :=
  ∀ y, B.IsTrivialCyl y → ∃ z ∈ connectedComponent y, ∃ z', (B.IsIface z z' ∨ B.IsIface z' z) ∧ ¬ B.IsTrivialCyl z'

variable {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

namespace Building

/-- The property is invariant under isomorphisms. -/
theorem Iso.cylSeparated {α β : Building H 3 (δ.δ 0).δ} (f : Building.Iso α β) (h : β.data.CylSeparated) : α.data.CylSeparated := fun y hy => by
  obtain ⟨z, hz, z', hi, ht⟩ := h _ ((isTrivialCyl_iso f y).2 hy)
  obtain ⟨z, rfl⟩ := f.φ.φ.surjective z
  obtain ⟨z', rfl⟩ := f.φ.φ.surjective z'
  refine ⟨z, ?_, z', hi.imp (f.isIface_iff _ _).1 (f.isIface_iff _ _).1, fun h' => ht ((isTrivialCyl_iso f z').2 h')⟩
  have h1 := f.φ.φ.symm.continuous.image_connectedComponent_subset (f.φ.φ y) ⟨_, hz, rfl⟩
  have e1 : ∀ x, f.φ.φ.symm (f.φ.φ x) = x := f.φ.φ.symm_apply_apply
  exact (congrArg₂ (fun a b => a ∈ connectedComponent b) (e1 z) (e1 y)).mp h1

variable {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (nv : ∀ x, ¬ v.data.IsTrivialCyl x) (nu : ∀ x, ¬ u.data.IsTrivialCyl x) (M : PMatching v u)

include nv nu in
/-- **The trivial cylinders of `join v u M` are separated.** -/
theorem cylSeparated_join : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.CylSeparated := fun _ hx => by
  rcases join_cyl_cases hv hu nv nu M hx with ⟨-, z, hz, y, -, h⟩ | ⟨-, z, hz, y, -, h⟩
  · exact ⟨z, hz, _, Or.inl h, not_isTrivialCyl_joinUpp hv hu nu M y.1⟩
  · exact ⟨z, hz, _, Or.inr h, not_isTrivialCyl_joinLow hv hu nv M y.1⟩

end Building

namespace ChartData

variable (X : ChartData δ)

/-! ## 2. The points -/

/-- **The additional points which are not on trivial cylinders.** -/
def kept : Set X.Srf.S := {z | z ∈ X.P ∧ ¬ X.B.IsTrivialCyl z}

theorem mem_cyl_of_notMem_kept {z : X.Srf.S} (h : z ∈ X.P) (h' : z ∉ X.kept) : X.B.IsTrivialCyl z := by_contra fun h1 => h' ⟨h, h1⟩

theorem finite_kept : X.kept.Finite := (X.pts_eq ▸ X.K.pts.finite_toSet : X.P.Finite).subset fun _ h => h.1

theorem kept_notMem_special {z : X.Srf.S} (h : z ∈ X.kept) : z ∉ X.B.special := (X.con z (Finset.mem_coe.1 (X.pts_eq.symm ▸ h.1))).1

variable {X} {p : X.Sp 0} (hp : p ∈ X.O)

theorem kept_mem_core {z : X.Srf.S} (h : z ∈ X.kept) : z ∈ MultiDisks.core X.𝓕.𝔅.𝒟 (gluePar p.1) := by
  obtain ⟨c, z⟩ := z
  intro x _ hx
  have h1 : (⟨c, z⟩ : (NodedSurface.sigma X.Y).S) ∈ X.𝓕.𝔅.disc ⟨c, x.1⟩ := by rw [disc_eq (hB := X.hB)]; exact ⟨z, hx, rfl⟩
  exact X.𝓕.notMem_disc (Or.inr (mem_nodalPts_sigma.2 x.2 : (⟨c, x.1⟩ : (NodedSurface.sigma X.Y).S) ∈ _)) (Or.inr h.1) (kept_notMem_special X h) h1

/-! ## 3. The components of the glued building -/

include hp in
/-- All interfaces are glued. -/
theorem gluePar_iface_ne_zero (hr : ∀ m, p.1.1 m ≠ 0) {z z' : X.Srf.S} (h : X.B.IsIface z z') : (gluePar p.1).at' z ≠ 0 := by
  rw [gluePar_at_nodes (mem_glueDom hp) h.1, Ne, gluingConst_eq_zero_iff, glPar_iface_eq_zero_iff (mem_glueDom hp) ⟨(z, z'), h⟩]
  exact hr _

include hp in
/-- **A part of the glued building is not glued from trivial cylinders only.** -/
theorem not_all_cyl (hs : X.B.CylSeparated) (hr : ∀ m, p.1.1 m ≠ 0) {W : Set X.Srf.S} (hW : IsClopen W) {W' : Set (X.glued p hp).dom.S} (hne : W.Nonempty)
    (h : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1), pr p y ∈ W' ↔ y ∈ W) (ht : ∀ y ∈ W, X.B.IsTrivialCyl y) : False := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨z, hz, z', hi, h1⟩ := hs y (ht y hy)
  have hzW : z ∈ W := hW.connectedComponent_subset hy hz
  have hn : s(z, z') ∈ (NodedSurface.sigma X.Y).nodes := hi.elim (fun h => h.1) fun h => Sym2.eq_swap ▸ h.1
  have h0 : (gluePar p.1).at' z ≠ 0 := by
    rcases hi with hi | hi
    · exact gluePar_iface_ne_zero hp hr hi
    · have h2 := gluePar_iface_ne_zero hp hr hi
      rwa [gluePar_at_nodes (mem_glueDom hp) hi.1, Sym2.eq_swap, ← gluePar_at_nodes (mem_glueDom hp) hn] at h2
  obtain ⟨q, q', hrel, hq, hq'⟩ := MultiDisks.exists_rel_of_nodes (𝒟 := X.𝓕.𝔅.𝒟) hn h0
  have hd : q ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1) := hrel.mem_dom
  have hd' : q' ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1) := hrel.symm.mem_dom
  have he : pr p q = pr p q' := (MultiDisks.proj_eq_iff (X.𝓕.agrees_parO p) hd hd').2 (Or.inr hrel)
  have h3 : q' ∈ W := (h q' hd').1 (he ▸ (h q hd).2 (hW.connectedComponent_subset hzW hq))
  have h4 : z' ∈ W := hW.connectedComponent_subset h3 (connectedComponent_eq hq' ▸ mem_connectedComponent)
  exact h1 (ht z' h4)

/-- **The glued building has no trivial cylinders.** -/
theorem not_isTrivialCyl_glued [CompactSpace Q] (hs : X.B.CylSeparated) (hr : ∀ m, p.1.1 m ≠ 0) (ha : SameAreas (X.𝓕.agrees_parO p) H X.B.u (X.glued p hp).data.u) (ζ : (X.glued p hp).dom.S) : ¬ (X.glued p hp).data.IsTrivialCyl ζ := fun hζ => by
  have : LocallyConnectedSpace (X.glued p hp).dom.S := ChartedSpace.locallyConnectedSpace E2 _
  have hC : IsClopen (connectedComponent ζ) := isClopen_connectedComponent
  obtain ⟨W, hW, h⟩ := MultiDisks.exists_lift (X.𝓕.agrees_parO p) hC
  obtain ⟨y, hy, hyζ⟩ := X.exists_pr p ζ
  refine not_all_cyl hp hs hr hW (W' := connectedComponent ζ) ⟨y, (h y hy).1 ?_⟩ h ((trivial_iff_glued hp ha hW hC h).1 fun ζ' h' => hζ.of_mem h')
  change pr p y ∈ connectedComponent ζ
  rw [hyζ]; exact mem_connectedComponent

theorem special_glued : (X.glued p hp).data.special = pr p '' (X.B.neg ∪ X.B.mark ∪ X.B.pos) ∪ (X.glued p hp).dom.nodalPts := by
  rw [image_union, image_union]; rfl

/-- **The components of the glued building are stable with the special points and the points `kept`.** -/
theorem not_isUnstableFor_glued (hs : X.B.CylSeparated) (hr : ∀ m, p.1.1 m ≠ 0) (ζ : (X.glued p hp).dom.S) : ¬ (X.glued p hp).dom.IsUnstableFor ((X.glued p hp).data.special ∪ pr p '' X.kept) ζ := fun hζ => by
  have : LocallyConnectedSpace (X.glued p hp).dom.S := ChartedSpace.locallyConnectedSpace E2 _
  have : LocallyConnectedSpace X.Srf.S := ChartedSpace.locallyConnectedSpace E2 X.Srf.S
  let F : Set X.Srf.S := X.B.neg ∪ X.B.mark ∪ X.B.pos ∪ X.kept
  have hF : F.Finite := ((X.hB.finite_neg.union X.hB.finite_mark).union X.hB.finite_pos).union X.finite_kept
  have hFc : F ⊆ MultiDisks.core X.𝓕.𝔅.𝒟 (gluePar p.1) := union_subset (X.𝓕.𝔅.free_subset_core _) fun z hz => kept_mem_core hz
  have e1 : F ∪ (NodedSurface.sigma X.Y).nodalPts = X.B.special ∪ X.kept := union_right_comm _ _ _
  have e2 : (X.glued p hp).data.special ∪ pr p '' X.kept = pr p '' F ∪ (X.glued p hp).dom.nodalPts := by
    rw [special_glued]
    exact (union_right_comm _ _ _).trans (congrArg (· ∪ (X.glued p hp).dom.nodalPts) (image_union _ _ _).symm)
  rw [e2] at hζ
  -- the components of the building at the centre which are not stable are the trivial cylinders
  have key : ∀ y : X.Srf.S, X.Srf.IsUnstableFor (F ∪ (NodedSurface.sigma X.Y).nodalPts) y → X.B.IsTrivialCyl y := fun y hy => by
    by_contra ht
    have h1 : (F ∪ (NodedSurface.sigma X.Y).nodalPts) ∩ connectedComponent y = (X.B.special ∪ X.P) ∩ connectedComponent y := by
      rw [e1]
      ext w
      refine ⟨fun h => ⟨h.1.imp id fun h => h.1, h.2⟩, fun h => ⟨h.1.imp id fun h2 => ⟨h2, fun h3 => ht (h3.of_mem ?_)⟩, h.2⟩⟩
      exact connectedComponent_eq h.2 ▸ mem_connectedComponent
    have h2 : X.Srf.IsUnstableFor (X.B.special ∪ X.P) y := by
      unfold NodedSurface.IsUnstableFor at hy ⊢; rwa [h1] at hy
    obtain ⟨c, y⟩ := y
    have h3 : (NodedSurface.sigma X.Y).IsUnstableFor (X.B.special ∪ X.P ∪ (NodedSurface.sigma X.Y).nodalPts) (inc X.Y c y) := by
      have h4 : X.B.special ∪ X.P ∪ (NodedSurface.sigma X.Y).nodalPts = X.B.special ∪ X.P := union_eq_left.2 fun x hx => Or.inl (Or.inr hx)
      rw [h4]; exact h2
    exact X.stable c y ((isUnstableOn_piece X.Y (X.B.special ∪ X.P) c y).2 h3)
  have h2 : ∀ y : X.Srf.S, X.Srf.IsUnstableFor (F ∪ (NodedSurface.sigma X.Y).nodalPts) y → SimplyConnectedSpace (connectedComponent y) ∧ ((F ∪ (NodedSurface.sigma X.Y).nodalPts) ∩ connectedComponent y).ncard = 2 := fun y hy => by
    have ht := key y hy
    have h1 : (F ∪ (NodedSurface.sigma X.Y).nodalPts) ∩ connectedComponent y = X.B.special ∩ connectedComponent y := by
      rw [e1]
      ext w
      exact ⟨fun h => ⟨h.1.resolve_right fun h2 => h2.2 (ht.of_mem h.2), h.2⟩, fun h => ⟨Or.inl h.1, h.2⟩⟩
    obtain ⟨hsc, z, -, z', -, hne, hsp, -⟩ := ht
    exact ⟨hsc, by rw [h1, hsp, ncard_pair hne]⟩
  have h3 := MultiDisks.constituents_of_unstable (X.𝓕.agrees_parO p) hF hFc (longNecks_gluePar (mem_glueDom hp)) ζ hζ fun y _ _ hy => h2 y hy
  have hC : IsClopen (connectedComponent ζ) := isClopen_connectedComponent
  obtain ⟨W, hW, h⟩ := MultiDisks.exists_lift (X.𝓕.agrees_parO p) hC
  obtain ⟨y, hy, hyζ⟩ := X.exists_pr p ζ
  refine not_all_cyl hp hs hr hW (W' := connectedComponent ζ) ⟨y, (h y hy).1 ?_⟩ h fun w hw => ?_
  · change pr p y ∈ connectedComponent ζ
    rw [hyζ]; exact mem_connectedComponent
  · obtain ⟨q, hq, hqw⟩ := BuildingData.exists_mem_dom (𝒟 := X.𝓕.𝔅.𝒟) (a := gluePar p.1) (connectedComponent_isLocallyConstant w) w
    have hq' : q ∈ connectedComponent w := hqw.mpr mem_connectedComponent
    obtain ⟨h4, h5⟩ := h3 q hq ((h q hq).2 (hW.connectedComponent_subset hw hq'))
    exact (key q (Or.inl ⟨h4, h5.le⟩)).of_mem (connectedComponent_eq hq' ▸ mem_connectedComponent)

/-- **There are no holomorphic vector fields on the glued building which vanish at the special points and at the points `kept`.** -/
theorem holFields_kept (hs : X.B.CylSeparated) (hr : ∀ m, p.1.1 m ≠ 0) : holFields (X.glued p hp).dom.j ((X.glued p hp).data.special ∪ pr p '' X.kept) = ⊥ := by
  have hP : (pr p '' X.kept).Finite := X.finite_kept.image _
  have hd : Disjoint (pr p '' X.kept) (X.glued p hp).data.special := by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ h
    rw [special_glued] at h
    have hz' : z ∈ MultiDisks.core X.𝓕.𝔅.𝒟 (gluePar p.1) := kept_mem_core hz
    rcases h with ⟨w, hw, h1⟩ | ⟨s, h1, h2⟩
    · have h2 : w = z := MultiDisks.injOn_core (X.𝓕.agrees_parO p) (X.𝓕.𝔅.free_subset_core _ hw) hz' h1
      exact kept_notMem_special X hz (h2 ▸ Or.inl hw)
    · obtain ⟨w, hw, h3, h4⟩ : ∃ w, w ∈ (NodedSurface.sigma X.Y).nodalPts ∧ w ∈ MultiDisks.core X.𝓕.𝔅.𝒟 (gluePar p.1) ∧ pr p w = pr p z := by
        obtain ⟨t, rfl⟩ := h2
        obtain ⟨x, x', k1, k2, k3, -⟩ := (MultiDisks.mem_nodes_glued (X.𝓕.agrees_parO p)).1 h1
        have k4 : x ∈ (NodedSurface.sigma X.Y).nodalPts := ⟨_, k1, Sym2.mem_mk_left _ _⟩
        exact ⟨x, k4, MultiDisks.mem_core_of_at k4 k2, k3⟩
      exact kept_notMem_special X hz (MultiDisks.injOn_core (X.𝓕.agrees_parO p) h3 hz' h4 ▸ Or.inr hw)
  refine holFields_sigma (Z' := fun c => (markedPieces (X.glued p hp).data (pr p '' X.kept) c).Z) (fun c x hx => mem_marked_iff.1 hx) fun c => ?_
  have h1 := isStable_markedPieces (X.glued p hp).isBuilding hP hd (hasStableComponents_sigma (fun x hx => Or.inl (Or.inr hx)) (not_isUnstableFor_glued hp hs hr)) c
  exact (Submodule.eq_bot_iff _).2 fun ξ hξ => MarkedSurface.dbar_injective_of_stable h1 hξ.1 hξ.2

/-! ## 4. A chart centred at the glued building -/

variable {X₁ : ChartData δ} (g : Building.Iso (bld X₁.hB) (X.glued p hp))

theorem special_iso : X₁.B.special = g.φ.φ ⁻¹' (X.glued p hp).data.special := by
  ext x
  have h1 : ∀ (A : Set X₁.Srf.S) (A' : Set (X.glued p hp).dom.S), g.φ.φ '' A = A' → (x ∈ A ↔ g.φ.φ x ∈ A') := fun A A' h => h ▸ g.φ.φ.injective.mem_set_image.symm
  exact or_congr (or_congr (or_congr (h1 _ _ g.neg) (h1 _ _ g.mark)) (h1 _ _ g.pos)) (iff_of_eq (congrArg (x ∈ ·) g.φ.preimage_nodalPts)).symm

include g in
/-- **The points `kept` stabilize the surface of a chart centred at the glued building.** -/
theorem holFields_kept_iso (hs : X.B.CylSeparated) (hr : ∀ m, p.1.1 m ≠ 0) : holFields X₁.Srf.j (X₁.B.special ∪ g.φ.φ ⁻¹' (pr p '' X.kept)) = ⊥ := by
  obtain ⟨x₁, -⟩ := X₁.A.nonempty 0
  have : Nonempty X₁.Srf.S := ⟨x₁⟩
  have : Nonempty (X.glued p hp).dom.S := ⟨g.φ.φ x₁⟩
  rw [special_iso hp g]
  exact holFields_pull g.φ (holFields_kept hp hs hr)

include g in
/-- **There are no trivial cylinders at the centre of this chart.** -/
theorem floorLev_cyl_eq_empty [CompactSpace Q] (hs : X.B.CylSeparated) (hr : ∀ m, p.1.1 m ≠ 0) (ha : SameAreas (X.𝓕.agrees_parO p) H X.B.u (X.glued p hp).data.u) : X₁.floorLev.cyl = ∅ :=
  eq_empty_iff_forall_notMem.2 fun x hx => not_isTrivialCyl_glued hp hs hr ha _ ((Building.isTrivialCyl_iso g x).2 hx)

end ChartData

end SFT
