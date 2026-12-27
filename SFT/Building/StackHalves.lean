/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SFT.Building.StackCut

/-!
# A building which consists of a lower and an upper building

Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4.

* `Building.Halves G a b`: the buildings `α`, `β` lie in `G` by the maps `a`, `b`, the floors of `β` above those of `α`, and `G` is their union.
* **`Halves.exists_matching`**: `G` gives a matching of `α` and `β`.
* **`Halves.nonempty_iso`**: if the pairs and the angles of a matching `M` of `α` and `β` are those of `G`, then `G` is the stacked building of `M`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

/-- The angle classes of two surfaces under embeddings. -/
theorem NodedSurface.preimage_angleClass {X Y Z : NodedSurface} {a : X.S → Z.S} {b : Y.S → Z.S} (ha : NodedSurface.IsEmb (X := Z) (Y := X) a) (hb : NodedSurface.IsEmb (X := Z) (Y := Y) b) (x : X.S) (y : Y.S) (v w : E2) :
    Prod.map (tm X Z a x) (tm Y Z b y) ⁻¹' Z.angleClass (a x) (b y) (tm X Z a x v) (tm Y Z b y w) = crossAngle X Y x y v w := by
  ext z
  constructor
  · rintro ⟨r, r', hr, hr', θ, h⟩
    refine ⟨r, r', hr, hr', θ, Prod.ext (ha.tm_injective x ?_) (hb.tm_injective y ?_)⟩
    · refine (congrArg Prod.fst h).trans ?_
      rw [map_smul, ha.tm_rot]
    · refine (congrArg Prod.snd h).trans ?_
      rw [map_smul, hb.tm_rot]
  · rintro ⟨r, r', hr, hr', θ, rfl⟩
    exact ⟨r, r', hr, hr', θ, by simp only [Prod.map_apply, map_smul, ha.tm_rot, hb.tm_rot]⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
  {k : ℕ} {δ : OrbitsStar H → ℝ}

namespace Building

variable {α β G : Building H k δ}

private theorem eq_of_nodes' {X : NodedSurface} {x y z : X.S} (h : s(y, x) ∈ X.nodes) (h' : s(z, x) ∈ X.nodes) : y = z :=
  BuildingData.eq_of_nodes (x := x) (by rw [Sym2.eq_swap]; exact h) (by rw [Sym2.eq_swap]; exact h')

/-- **`G` consists of the lower building `α` and the upper building `β`.** -/
structure Halves (G : Building H k δ) (a : α.dom.S → G.dom.S) (b : β.dom.S → G.dom.S) : Prop where
  low : BuildingData.Agree a α.data G.data 0
  upp : BuildingData.Agree b β.data G.data (α.data.top + 1)
  top : G.data.top = α.data.top + β.data.top + 1
  cover : ∀ x, (∃ y, a y = x) ∨ ∃ y, b y = x

namespace Halves

variable {a : α.dom.S → G.dom.S} {b : β.dom.S → G.dom.S} (h : Halves G a b)
include h

theorem floor_low (y : α.dom.S) : G.data.floor (a y) ≤ α.data.top := by
  rw [h.low.floor]; exact α.isBuilding.floor_le y

theorem floor_upp (y : β.dom.S) : α.data.top < G.data.floor (b y) := by
  rw [h.upp.floor]; omega

theorem ne (y : α.dom.S) (y' : β.dom.S) : a y ≠ b y' := fun h1 => by
  have h2 := h.floor_low y
  have h3 := h.floor_upp y'
  rw [h1] at h2; omega

theorem not_isIface (y : α.dom.S) (y' : β.dom.S) : ¬ G.data.IsIface (b y') (a y) := fun h1 => by
  have h2 := h.floor_low y
  have h3 := h.floor_upp y'
  have := h1.2; omega

theorem mem_pos {y : α.dom.S} : y ∈ α.data.pos ↔ ∃ y', G.data.IsIface (a y) (b y') := by
  constructor
  · intro h1
    rcases (h.low.pos y).2 (Or.inl h1) with h2 | ⟨w, hw⟩
    · have h3 := G.isBuilding.floor_pos _ h2
      have h4 := h.floor_low y
      rw [h.top] at h3; omega
    · rcases h.cover w with ⟨y', rfl⟩ | ⟨y', rfl⟩
      · have h3 := (h.low.isIface_iff _ _).1 hw
        exact absurd h3.mem_nodalPts.1 (disjoint_left.1 α.isBuilding.free_nodal (Or.inr h1))
      · exact ⟨y', hw⟩
  · rintro ⟨y', h1⟩
    refine ((h.low.pos y).1 (Or.inr ⟨_, h1⟩)).resolve_right ?_
    rintro ⟨w, hw⟩
    exact h.ne w y' (BuildingData.eq_of_nodes ((h.low.isIface_iff _ _).2 hw).1 h1.1)

theorem mem_neg {y' : β.dom.S} : y' ∈ β.data.neg ↔ ∃ y, G.data.IsIface (a y) (b y') := by
  constructor
  · intro h1
    rcases (h.upp.neg y').2 (Or.inl h1) with h2 | ⟨w, hw⟩
    · have h3 := G.isBuilding.floor_neg _ h2
      have h4 := h.floor_upp y'
      omega
    · rcases h.cover w with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · exact ⟨y, hw⟩
      · have h3 := (h.upp.isIface_iff _ _).1 hw
        exact absurd h3.mem_nodalPts.2 (disjoint_left.1 β.isBuilding.free_nodal (Or.inl (Or.inl h1)))
  · rintro ⟨y, h1⟩
    refine ((h.upp.neg y').1 (Or.inr ⟨_, h1⟩)).resolve_right ?_
    rintro ⟨w, hw⟩
    exact h.ne y w (eq_of_nodes' h1.1 ((h.upp.isIface_iff _ _).2 hw).1)

/-- **The matching given by `G`.** -/
theorem exists_matching : ∃ M : Matching α β, (∀ z, G.data.IsIface (a z.1) (b (M.e z).1)) ∧
    ∀ z, M.angle z = Prod.map (tm α.dom G.dom a z.1) (tm β.dom G.dom b (M.e z).1) ⁻¹' G.data.angle (a z.1) (b (M.e z).1) := by
  choose p hp using fun z : α.data.pos => h.mem_pos.1 z.2
  let e : α.data.pos → β.data.neg := fun z => ⟨p z, h.mem_neg.2 ⟨_, hp z⟩⟩
  have he : Bijective e := by
    constructor
    · intro z z' h1
      have h2 := hp z'
      rw [← show p z = p z' from congrArg Subtype.val h1] at h2
      exact Subtype.ext (h.low.emb.injective (eq_of_nodes' (hp z).1 h2.1))
    · intro y'
      obtain ⟨y, hy⟩ := h.mem_neg.1 y'.2
      exact ⟨⟨y, h.mem_pos.2 ⟨_, hy⟩⟩, Subtype.ext (h.upp.emb.injective (BuildingData.eq_of_nodes (hp _).1 hy.1))⟩
  refine ⟨{ e := Equiv.ofBijective e he
            orbit := fun z => ?_
            angle := fun z => Prod.map (tm α.dom G.dom a z.1) (tm β.dom G.dom b (p z)) ⁻¹' G.data.angle (a z.1) (b (p z))
            isAngle := fun z => ?_
            lim := fun z v hv => ?_ }, hp, fun z => rfl⟩
  · rw [h.low.orbit, h.upp.orbit]
    exact G.isBuilding.orbit_iface _ _ (hp z)
  · obtain ⟨v, w, hv, hw, h1⟩ := G.isBuilding.angle_iface _ _ (hp z)
    obtain ⟨v, rfl⟩ := h.low.emb.tm_surjective z.1 v
    obtain ⟨w, rfl⟩ := h.upp.emb.tm_surjective (p z) w
    refine ⟨v, w, fun h2 => hv (by rw [h2, map_zero]), fun h2 => hw (by rw [h2, map_zero]), ?_⟩
    rw [h1]; exact NodedSurface.preimage_angleClass h.low.emb h.upp.emb _ _ _ _
  · obtain ⟨q, h1, h2⟩ := G.isBuilding.angle_match _ _ _ hv
    exact ⟨q, h.low.isDirLimit_iff.2 h1, h.upp.isDirLimit_iff.2 h2⟩

variable {M : Matching α β} (hM : ∀ z, G.data.IsIface (a z.1) (b (M.e z).1))
  (hA : ∀ z, M.angle z = Prod.map (tm α.dom G.dom a z.1) (tm β.dom G.dom b (M.e z).1) ⁻¹' G.data.angle (a z.1) (b (M.e z).1))
include hM

theorem isIface_iff (y : α.dom.S) (y' : β.dom.S) : G.data.IsIface (a y) (b y') ↔ ∃ z : α.data.pos, y = z.1 ∧ y' = (M.e z).1 := by
  constructor
  · intro h1
    have hy := h.mem_pos.2 ⟨_, h1⟩
    exact ⟨⟨y, hy⟩, rfl, h.upp.emb.injective (BuildingData.eq_of_nodes h1.1 (hM ⟨y, hy⟩).1)⟩
  · rintro ⟨z, rfl, rfl⟩
    exact hM z

include hA in
/-- **`G` is the stacked building of `M`.** The isomorphism is `a` on the lower and `b` on the upper building. -/
theorem nonempty_iso [T2Space Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) : Nonempty (Iso (stack hk hδ M) G) := by
  set f : M.dom.S → G.dom.S := glueFun (α := α) (β := β) a b with hf
  have hemb : NodedSurface.IsEmb (X := G.dom) (Y := M.dom) f := M.isEmb_glue h.low.emb h.upp.emb h.ne
  have hs : Surjective f := fun x => by
    rcases h.cover x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨M.low y, rfl⟩
    · exact ⟨M.upp y, rfl⟩
  have tl : ∀ y v, tm M.dom G.dom f (M.low y) v = tm α.dom G.dom a y v := fun y v => by
    have h1 := hemb.tm_comp M.isEmb_low y v
    rw [M.tm_low] at h1
    exact h1.symm
  have tu : ∀ y v, tm M.dom G.dom f (M.upp y) v = tm β.dom G.dom b y v := fun y v => by
    have h1 := hemb.tm_comp M.isEmb_upp y v
    rw [M.tm_upp] at h1
    exact h1.symm
  have hfl : ∀ x, G.data.floor (f x) = M.data.floor x + 0 := fun x => by
    rcases M.cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact h.low.floor y
    · exact h.upp.floor y
  have hn : ∀ x x', s(f x, f x') ∈ G.dom.nodes ↔ s(x, x') ∈ M.dom.nodes := fun x x' => by
    have key : ∀ y y', s(a y, b y') ∈ G.dom.nodes ↔ s(M.low y, M.upp y') ∈ M.dom.nodes := fun y y' => by
      rw [Matching.mem_nodes_cross, ← h.isIface_iff hM]
      refine ⟨fun h0 => ?_, fun h0 => h0.1⟩
      have h1 := h.floor_low y
      have h2 := h.floor_upp y'
      rcases G.isBuilding.floor_node _ _ h0 with h3 | h3 | h3
      · omega
      · exact h3
      · have := h3.2; omega
    rcases M.cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;> rcases M.cases x' with ⟨y', rfl⟩ | ⟨y', rfl⟩
    · exact (h.low.nodes y y').trans M.mem_nodes_low.symm
    · exact key y y'
    · rw [Sym2.eq_swap, Sym2.eq_swap (a := M.upp y)]; exact key y' y
    · exact (h.upp.nodes y y').trans M.mem_nodes_upp.symm
  have key : BuildingData.Agree f (stack hk hδ M).data G.data 0 :=
    { emb := hemb
      floor := hfl
      nodes := hn
      node_mem := fun _ x _ => hs x
      mark := fun x => by
        rcases M.cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
        · exact h.low.mark y
        · exact h.upp.mark y
      pos := fun x => by
        rcases M.cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
        · exact (h.low.pos y).trans (M.agree_low.pos y).symm
        · exact (h.upp.pos y).trans (M.agree_upp.pos y).symm
      neg := fun x => by
        rcases M.cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
        · exact (h.low.neg y).trans (M.agree_low.neg y).symm
        · exact (h.upp.neg y).trans (M.agree_upp.neg y).symm
      orbit := fun x => by
        rcases M.cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
        · exact h.low.orbit y
        · exact h.upp.orbit y
      a := fun x => by
        rcases M.cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
        · exact h.low.a y
        · exact h.upp.a y
      u := fun x => by
        rcases M.cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
        · exact h.low.u y
        · exact h.upp.u y
      angle := fun x x' => by
        rcases M.cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;> rcases M.cases x' with ⟨y', rfl⟩ | ⟨y', rfl⟩
        · refine (h.low.angle y y').trans (Set.ext fun v => ?_)
          rw [mem_preimage, mem_preimage, Prod.map_apply, Prod.map_apply, tl, tl]; rfl
        · change {v | ∃ z, y = z.1 ∧ y' = (M.e z).1 ∧ v ∈ M.angle z} = _
          ext v
          rw [mem_preimage, Prod.map_apply, tl, tu]
          constructor
          · rintro ⟨z, rfl, rfl, hv⟩
            rw [hA] at hv; exact hv
          · intro hv
            have h1 : G.data.IsIface (a y) (b y') := by
              by_contra h2
              have h3 : G.data.angle (f (M.low y)) (f (M.upp y')) = ∅ := G.isBuilding.angle_empty _ _ h2
              rw [h3] at hv; exact hv
            obtain ⟨z, rfl, rfl⟩ := (h.isIface_iff hM y y').1 h1
            exact ⟨z, rfl, rfl, by rw [hA]; exact hv⟩
        · change ∅ = _
          rw [show G.data.angle (f (M.upp y)) (f (M.low y')) = ∅ from G.isBuilding.angle_empty _ _ (h.not_isIface y' y), preimage_empty]
        · refine (h.upp.angle y y').trans (Set.ext fun v => ?_)
          rw [mem_preimage, mem_preimage, Prod.map_apply, Prod.map_apply, tu, tu]; rfl }
  exact ⟨isoOfAgree (β₁ := G) (β₂ := G) key (BuildingData.Agree.refl G.data) (Iso.refl _) (by
    ext x
    refine iff_of_true ?_ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := hs x
    exact ⟨y, trivial, rfl⟩)⟩

end Halves

/-- The two halves of a stacked building. -/
theorem halves_stack [T2Space Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (M : Matching α β) : Halves (stack hk hδ M) M.low M.upp :=
  ⟨M.agree_low, M.agree_upp, top_stack hk hδ M, fun x => (M.cases x).imp (fun ⟨y, h⟩ => ⟨y, h.symm⟩) fun ⟨y, h⟩ => ⟨y, h.symm⟩⟩

end Building

end SFT
