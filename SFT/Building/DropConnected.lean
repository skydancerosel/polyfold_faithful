/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SFT.Building.DropCylinderDrop
import SFT.Building.FiltrationClosed
import SFT.Building.FiltrationClasses

/-!
# Connected parts of a building without their trivial floors

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 12.3; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory* (arXiv math/0308183), Section 7.2.

Let `W` be a part of a building `B` which is connected through nodes and interfaces, and let `C` be `W` without the floors on which `W` consists of trivial cylinders.

* `BuildingData.UpChain`: chains of trivial cylinders on dropped floors, from a puncture upwards to a point of `W`;
* **`IsDrop.pieceOf_eq`**: the surface of `C` is connected as a noded surface.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

namespace BuildingData

variable {X Y : NodedSurface} {B : BuildingData H X} {C : BuildingData H Y} {W : Set X.S} {ε : Y.S → X.S} {l h k : ℕ} {δ : OrbitsStar H → ℝ}

/-- **A chain upwards**: from the positive puncture `p` of a trivial cylinder on a dropped floor through trivial cylinders on dropped floors to the point `w`. -/
inductive UpChain (B : BuildingData H X) (W : Set X.S) (w : X.S) : X.S → Prop
  | base {p : X.S} (hk : ¬ B.Kept W (B.floor p)) (h : B.IsIface p w) : UpChain B W w p
  | step {p q p' : X.S} (hk : ¬ B.Kept W (B.floor p)) (h : B.IsIface p q) (hq : q ∈ W) (hp : B.IsCylPair q p') (hc : UpChain B W w p') : UpChain B W w p

theorem UpChain.exists_iface {w p : X.S} (h : UpChain B W w p) : ¬ B.Kept W (B.floor p) ∧ ∃ q, B.IsIface p q := by
  cases h with
  | base hk h => exact ⟨hk, _, h⟩
  | step hk h _ _ _ => exact ⟨hk, _, h⟩

/-- A chain to a cylinder and a chain upwards from it. -/
theorem Chain.append {z q p w : X.S} {R : Set (E2 × E2)} (hB : B.IsBuilding k δ) (hc : Chain B W z q R) (hp : B.IsCylPair q p) (hw : w ∈ W) (hu : UpChain B W w p) : ∃ R', Chain B W z w R' := by
  induction hu generalizing q R with
  | base hk h => exact ⟨_, hc.step (hp.floor_eq hB ▸ hk) hp h hw⟩
  | step hk h hq hp' _ ih => exact ih (hc.step (hp.floor_eq hB ▸ hk) hp h hq) hp'

/-- A trivial cylinder contains no node of its floor. -/
theorem IsTrivialCyl.not_isNode (hB : B.IsBuilding k δ) {x x' : X.S} (hx : B.IsTrivialCyl x) : ¬ B.IsNode x x' := fun h => by
  obtain ⟨-, z, hz, z', hz', -, hs, -⟩ := hx
  have hn : x ∈ X.nodalPts := ⟨_, h.1, Sym2.mem_mk_left _ _⟩
  have h1 : x ∈ B.punct := by
    rcases hs.subset ⟨Or.inr hn, mem_connectedComponent⟩ with h1 | h1
    · exact h1 ▸ Or.inl hz
    · exact h1 ▸ Or.inr hz'
  rcases h1 with (h1 | ⟨y, h1⟩) | (h1 | ⟨y, h1⟩)
  · exact disjoint_left.1 hB.free_nodal (Or.inr h1) hn
  · have h2 := eq_of_nodes h.1 h1.1
    have h3 := h1.2; have h4 := h.2; rw [h2] at h4; omega
  · exact disjoint_left.1 hB.free_nodal (Or.inl (Or.inl h1)) hn
  · have h2 := eq_of_nodes h.1 (by rw [Sym2.eq_swap]; exact h1.1)
    have h3 := h1.2; have h4 := h.2; rw [h2] at h4; omega

/-- **A connected part without its trivial floors is connected.** Let `W` be a range of floors which is connected through the nodal pairs of `X`, nodes and interfaces. Then the surface of the data without the trivial floors is connected through its nodal pairs. -/
theorem isDrop_pieceOf_eq (D : IsDrop B W h C ε) (hW : B.IsRange W l h) (hB : B.IsBuilding k δ) (hs : ∀ x x', s(x, x') ∈ X.nodes → x ∈ W → x' ∈ W) (hc : ∀ x ∈ W, ∀ x' ∈ W, X.pieceOf x = X.pieceOf x') (y y' : Y.S) : Y.pieceOf y' = Y.pieceOf y := by
  have hεW : ∀ y, ε y ∈ W := fun y => (D.range.subset ⟨y, rfl⟩).1
  have hεk : ∀ y, B.Kept W (B.floor (ε y)) := fun y => (D.range.subset ⟨y, rfl⟩).2.2
  have hεs : ∀ x ∈ W, B.Kept W (B.floor x) → ∃ y, ε y = x := fun x hx hk => D.range.superset ⟨hx, hW.floor_le x hx, hk⟩
  set U : Set Y.S := {z | Y.pieceOf z = Y.pieceOf y} with hU
  have hUc : IsClopen U := Y.isClopen_piece _
  have hUs : ∀ z z', s(z, z') ∈ Y.nodes → z ∈ U → z' ∈ U := fun z z' h hz => (Y.pieceOf_eq h).symm.trans hz
  have hUch : ∀ z z' R, Chain B W (ε z) (ε z') R → (z ∈ U ↔ z' ∈ U) := fun z z' R h => by
    have h1 := ((D.iface z z').2 ⟨R, h⟩).1
    exact ⟨hUs _ _ h1, hUs _ _ (by rw [Sym2.eq_swap]; exact h1)⟩
  -- the points which are reached from `U`
  let G : X.S → Prop := fun x => ∃ z ∈ U, (∃ q ∈ connectedComponent x, ∃ R, Chain B W (ε z) q R) ∨ ∃ p ∈ connectedComponent x, p ∈ B.posAll ∧ UpChain B W (ε z) p
  let V : Set X.S := {x | x ∈ W ∧ ((B.Kept W (B.floor x) ∧ x ∈ ε '' U) ∨ (¬ B.Kept W (B.floor x) ∧ G x))}
  have hVc : ∀ x ∈ V, ∀ x' ∈ connectedComponent x, x' ∈ V := by
    rintro x ⟨hx, h1⟩ x' hx'
    refine ⟨hW.clopen.connectedComponent_subset hx hx', ?_⟩
    rw [hB.floor_component hx']
    refine h1.imp (fun h2 => ⟨h2.1, ?_⟩) fun h2 => ⟨h2.1, ?_⟩
    · have h3 : IsClopen (ε '' U) := ⟨(hUc.1.isCompact.image D.emb.emb.continuous).isClosed, D.emb.emb.isOpenMap _ hUc.2⟩
      exact h3.connectedComponent_subset h2.2 hx'
    · change ∃ z ∈ U, _
      rw [← connectedComponent_eq hx']; exact h2.2
  have hV : IsClopen V := by
    have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 _
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_), isOpen_iff_mem_nhds.2 fun x hx => mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent) (hVc x hx)⟩
    refine mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent) fun x' hx' h' => hx (hVc x' h' x ?_)
    rw [← connectedComponent_eq hx']; exact mem_connectedComponent
  have hVs : ∀ x x', s(x, x') ∈ X.nodes → x ∈ V → x' ∈ V := by
    rintro x x' hn ⟨hx, h1⟩
    have hx' := hs x x' hn hx
    refine ⟨hx', ?_⟩
    have hn' : s(x', x) ∈ X.nodes := by rw [Sym2.eq_swap]; exact hn
    rcases hB.floor_node x x' hn with hf | hf | hf
    · -- a node of the floor
      have h2 : B.IsNode x x' := ⟨hn, hf⟩
      rcases h1 with ⟨hk, z, hz, rfl⟩ | ⟨hk, -⟩
      · obtain ⟨z', rfl⟩ := D.node_mem hW z x' h2
        exact Or.inl ⟨hf ▸ hk, z', hUs _ _ ((D.node z z').2 h2).1 hz, rfl⟩
      · exact absurd h2 (IsTrivialCyl.not_isNode hB (not_kept hx hk))
    · -- `x'` lies above `x`
      have h2 : B.IsIface x x' := hf
      have key : ∀ z ∈ U, ∀ R, Chain B W (ε z) x' R → (B.Kept W (B.floor x') ∧ x' ∈ ε '' U) ∨ (¬ B.Kept W (B.floor x') ∧ G x') := fun z hz R hR => by
        by_cases hk' : B.Kept W (B.floor x')
        · obtain ⟨z', rfl⟩ := hεs x' hx' hk'
          exact Or.inl ⟨hk', z', (hUch z z' R hR).1 hz, rfl⟩
        · exact Or.inr ⟨hk', z, hz, Or.inl ⟨x', mem_connectedComponent, R, hR⟩⟩
      rcases h1 with ⟨hk, z, hz, rfl⟩ | ⟨hk, z, hz, ⟨q, hq, R, hR⟩ | ⟨p, hp, hpp, hu⟩⟩
      · exact key z hz _ (.base hx hk h2 hx')
      · have e := connectedComponent_eq hq
        have ht := not_kept hx hk
        have h3 : B.IsCylPair q x := ⟨hR.mem_right.2, Or.inr ⟨_, h2⟩, e ▸ mem_connectedComponent, (isTrivialCyl_congr e).1 ht⟩
        exact key z hz _ (hR.step (h3.floor_eq hB ▸ hk) h3 h2 hx')
      · obtain ⟨p₀, -, -, -, -, -, -, -, h3, -⟩ := IsTrivialCyl.exists_punct hB (not_kept hx hk)
        obtain rfl : p = x := (h3 p hpp hp).trans (h3 x (Or.inr ⟨_, h2⟩) mem_connectedComponent).symm
        cases hu with
        | base _ h4 =>
          obtain rfl := h4.eq_right h2
          exact Or.inl ⟨hεk z, z, hz, rfl⟩
        | step _ h4 _ h5 h6 =>
          obtain rfl := h4.eq_right h2
          refine Or.inr ⟨?_, z, hz, Or.inr ⟨_, h5.2.2.1, h5.2.1, h6⟩⟩
          rw [← h5.floor_eq hB]; exact h6.exists_iface.1
    · -- `x'` lies below `x`
      have h2 : B.IsIface x' x := hf
      by_cases hk' : B.Kept W (B.floor x')
      · obtain ⟨z', rfl⟩ := hεs x' hx' hk'
        refine Or.inl ⟨hk', z', ?_, rfl⟩
        rcases h1 with ⟨hk, z, hz, rfl⟩ | ⟨hk, z, hz, ⟨q, hq, R, hR⟩ | ⟨p, hp, hpp, hu⟩⟩
        · exact (hUch z' z _ (.base hx' hk' h2 hx)).2 hz
        · obtain ⟨-, -, q₀, -, -, -, -, -, -, h3⟩ := IsTrivialCyl.exists_punct hB (not_kept hx hk)
          obtain rfl : q = x := (h3 q hR.mem_right.2 hq).trans (h3 x (Or.inr ⟨_, h2⟩) mem_connectedComponent).symm
          have h4 := (hR.unique_left hB (.base hx' hk' h2 hx)).1
          exact D.emb.injective h4 ▸ hz
        · have h3 : B.IsCylPair x p := ⟨Or.inr ⟨_, h2⟩, hpp, hp, not_kept hx hk⟩
          obtain ⟨R', h4⟩ := (Chain.base hx' hk' h2 hx).append hB h3 (hεW z) hu
          exact (hUch z' z _ h4).2 hz
      · refine Or.inr ⟨hk', ?_⟩
        rcases h1 with ⟨hk, z, hz, rfl⟩ | ⟨hk, z, hz, ⟨q, hq, R, hR⟩ | ⟨p, hp, hpp, hu⟩⟩
        · exact ⟨z, hz, Or.inr ⟨x', mem_connectedComponent, Or.inr ⟨_, h2⟩, .base hk' h2⟩⟩
        · obtain ⟨-, -, q₀, -, -, -, -, -, -, h3⟩ := IsTrivialCyl.exists_punct hB (not_kept hx hk)
          obtain rfl : q = x := (h3 q hR.mem_right.2 hq).trans (h3 x (Or.inr ⟨_, h2⟩) mem_connectedComponent).symm
          cases hR with
          | base _ hk'' h4 _ => obtain rfl := h4.eq_left h2; exact absurd hk'' hk'
          | step hc' _ hp' h4 _ =>
            obtain rfl := h4.eq_left h2
            exact ⟨z, hz, Or.inl ⟨_, connectedComponent_eq hp'.2.2.1 ▸ mem_connectedComponent, _, hc'⟩⟩
        · have h3 : B.IsCylPair x p := ⟨Or.inr ⟨_, h2⟩, hpp, hp, not_kept hx hk⟩
          exact ⟨z, hz, Or.inr ⟨x', mem_connectedComponent, Or.inr ⟨_, h2⟩, .step hk' h2 hx h3 hu⟩⟩
  have h1 := NodedSurface.mem_of_pieceOf_eq hV hVs (hc (ε y) (hεW y) (ε y') (hεW y')) ⟨hεW y, Or.inl ⟨hεk y, y, rfl, rfl⟩⟩
  rcases h1.2 with ⟨-, z, hz, h2⟩ | ⟨h2, -⟩
  · exact D.emb.injective h2 ▸ hz
  · exact absurd (hεk y') h2

end BuildingData

end SFT
