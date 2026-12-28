import SFT.Building.FiltrationUnion
import SFT.Building.StackCount
import SFT.Building.StandardCylinders
import SFT.Invariance.MarkedEmpty
import SFT.Invariance.SphereComp
import SFT.Perturbation.PieceLimitsTrivial

/-!
# Blocks with a common sphere: union, uniqueness, automorphisms

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3. The curves in a cobordism, connected or not, are counted as the solutions `b ⊔ c`, where `c` is a constant sphere with three marked points. For the comparison with an exponential one component `b_i` is taken off: from `β = b ⊔ c` one gets `b_i ⊔ c` and `(b ∖ b_i) ⊔ c`. This file has the geometry, for buildings with one floor. Nodes are allowed, and nothing is assumed to be holomorphic.

* `Building.Iso.IsShift`, `Building.HasLevel`: the shift of the `ℝ`-component by an isomorphism, and its value at the marked points. `Iso.IsShift.eq_sub`: the values at the marked points determine the shift.
* `Building.IsUnion`: `α` is the disjoint union of two parts. `IsUnion.exists_iso`, `IsUnion.card_iso`: the isomorphisms of unions which respect the parts are the pairs of isomorphisms with the same shift.
* `Building.own`, `Building.rest`: the component `b_i`, and the building without `b_i`.
* **`Building.exists_union`**: two blocks `b₁ ⊔ c`, `b₂ ⊔ c` with isomorphic spheres have a union `b₁ ⊔ b₂ ⊔ c`; `b₁` is shifted such that the heights of the spheres agree.
* **`Building.exists_isoAt`**: `b₁ ⊔ b₂ ⊔ c` is determined by `b₁ ⊔ c` and `b₂ ⊔ c`. **`Building.card_isoAt_mul`**: `#Aut(b, b_i) · #Aut(c) = #Aut(b_i ⊔ c) · #Aut((b ∖ b_i) ⊔ c)`.
* `Building.inv_comp_add_rest`, `Building.numParts_rest`, `Building.endsGood_iff_parts`: the invariants, the numbers of the components and the ends.

The hypothesis that the `ℝ`-component is constant at the marked points (`HasLevel`) is used for the shifts: otherwise the isomorphisms of `b₁ ⊔ c` and `b₂ ⊔ c` need not have the same shift on `c`.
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
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n}

namespace Building

section Union

variable {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} {α β γ a b s α' a' b' s' : Building H 3 (δ.δ 0).δ}

/-! ## 1. The shift of an isomorphism -/

/-- The isomorphism `f` shifts the `ℝ`-component by the constant `c`. -/
def Iso.IsShift (f : Iso α β) (c : ℝ) : Prop := ∀ x, x ∉ α.data.punct → β.data.a (f.φ.φ x) = α.data.a x + c

theorem Iso.exists_isShift (f : Iso α β) (ht : α.data.top = 0) : ∃ c, f.IsShift c := by
  obtain ⟨c, hc⟩ := f.comm_a
  refine ⟨c 0, fun x hx => ?_⟩
  rw [hc x hx, Nat.le_zero.1 ((α.isBuilding.floor_le x).trans ht.le)]

theorem Iso.IsShift.symm {f : Iso α β} {c : ℝ} (h : f.IsShift c) : f.symm.IsShift (-c) := fun y hy => by
  obtain ⟨x, rfl⟩ := f.φ.surjective y
  have hx : x ∉ α.data.punct := fun h1 => hy ((f.punct_iff x).2 h1)
  change α.data.a (f.φ.symm.φ (f.φ.φ x)) = _
  rw [f.φ.symm_φ_apply, h x hx]; ring

theorem Iso.IsShift.trans {f : Iso α β} {g : Iso β γ} {c c' : ℝ} (h : f.IsShift c) (h' : g.IsShift c') : (f.trans g).IsShift (c + c') := fun x hx => by
  change γ.data.a (g.φ.φ (f.φ.φ x)) = _
  rw [h' _ fun h1 => hx ((f.punct_iff x).1 h1), h x hx, add_assoc]

/-- There are marked points on the sphere, and the `ℝ`-component has the value `l` there. -/
def HasLevel (α : Building H 3 (δ.δ 0).δ) (l : ℝ) : Prop := α.data.sphereMark.Nonempty ∧ ∀ x ∈ α.data.sphereMark, α.data.a x = l

/-- **The shift is the difference of the levels of the marked points.** -/
theorem Iso.IsShift.eq_sub {f : Iso α β} {c l l' : ℝ} (h : f.IsShift c) (hl : α.HasLevel l) (hl' : β.HasLevel l') : c = l' - l := by
  obtain ⟨⟨x, hx⟩, h1⟩ := hl
  have h2 := h x (notMem_punct_of_mark hx.1)
  rw [hl'.2 _ (f.sphereMark ▸ mem_image_of_mem _ hx), h1 x hx] at h2
  linarith

theorem Iso.isShift_sub (f : Iso α β) (ht : α.data.top = 0) {l l' : ℝ} (hl : α.HasLevel l) (hl' : β.HasLevel l') : f.IsShift (l' - l) := by
  obtain ⟨c, hc⟩ := f.exists_isShift ht
  exact hc.eq_sub hl hl' ▸ hc

/-! ## 2. Unions of two parts on one floor -/

/-- **`α` is the disjoint union of `a` and `b`**, with the inclusions `ι`, `κ`; all three have one floor. -/
structure IsUnion (α a b : Building H 3 (δ.δ 0).δ) (ι : a.dom.S → α.dom.S) (κ : b.dom.S → α.dom.S) : Prop where
  left : BuildingData.Agree ι a.data α.data 0
  right : BuildingData.Agree κ b.data α.data 0
  cover : range ι ∪ range κ = univ
  disj : Disjoint (range ι) (range κ)
  top : α.data.top = 0

namespace IsUnion

variable {ι : a.dom.S → α.dom.S} {κ : b.dom.S → α.dom.S} {ι' : a'.dom.S → α'.dom.S} {κ' : b'.dom.S → α'.dom.S} (h : IsUnion α a b ι κ) (h' : IsUnion α' a' b' ι' κ')

include h in
theorem range_right : range κ = (range ι)ᶜ := (isCompl_iff.2 ⟨h.disj, codisjoint_iff_le_sup.2 h.cover.ge⟩).compl_eq.symm

include h in
theorem isNode {x x' : α.dom.S} (hx : s(x, x') ∈ α.dom.nodes) : α.data.IsNode x x' :=
  ⟨hx, (Nat.le_zero.1 ((α.isBuilding.floor_le x).trans h.top.le)).trans (Nat.le_zero.1 ((α.isBuilding.floor_le x').trans h.top.le)).symm⟩

include h h' in
/-- **Isomorphisms of the two parts with the same shift give an isomorphism.** -/
theorem exists_iso (u : Iso a a') (v : Iso b b') {c : ℝ} (hu : u.IsShift c) (hv : v.IsShift c) : ∃ g : Iso α α', (∀ z, g.φ.φ (ι z) = ι' (u.φ.φ z)) ∧ ∀ z, g.φ.φ (κ z) = κ' (v.φ.φ z) := by
  have key : ∀ {α a b : Building H 3 (δ.δ 0).δ} {ι : a.dom.S → α.dom.S} {κ : b.dom.S → α.dom.S} (h : IsUnion α a b ι κ),
      let γ : Bool → Building H 3 (δ.δ 0).δ := fun j => match j with | true => a | false => b
      let Φ : ∀ j, (γ j).dom.S → α.dom.S := fun j => match j with | true => ι | false => κ
      (∀ j, BuildingData.Agree (Φ j) (γ j).data α.data 0) ∧ (∀ x, ∃ j z, Φ j z = x) ∧ (∀ j j' z z', Φ j z = Φ j' z' → j = j') ∧ ∀ x x', s(x, x') ∈ α.dom.nodes → ∃ j z z', Φ j z = x ∧ Φ j z' = x' := fun {α a b ι κ} h => by
    intro γ Φ
    have hA : ∀ j, BuildingData.Agree (Φ j) (γ j).data α.data 0 := fun j => match j with | true => h.left | false => h.right
    have hc : ∀ x, ∃ j z, Φ j z = x := fun x => by
      rcases h.cover.superset (mem_univ x) with ⟨z, hz⟩ | ⟨z, hz⟩
      exacts [⟨true, z, hz⟩, ⟨false, z, hz⟩]
    refine ⟨hA, hc, fun j j' z z' hz => ?_, fun x x' hx => ?_⟩
    · match j, j' with
      | true, true => rfl
      | false, false => rfl
      | true, false => exact (disjoint_left.1 h.disj ⟨z, hz⟩ ⟨z', rfl⟩).elim
      | false, true => exact (disjoint_left.1 h.disj ⟨z', rfl⟩ ⟨z, hz⟩).elim
    · obtain ⟨j, z, rfl⟩ := hc x
      obtain ⟨z', hz'⟩ := (hA j).node_mem z x' (h.isNode hx)
      exact ⟨j, z, z', rfl, hz'⟩
  obtain ⟨k1, k2, k3, k4⟩ := key h
  obtain ⟨l1, l2, l3, l4⟩ := key h'
  obtain ⟨g, hg⟩ := exists_iso_of_agree (c := fun _ => c) k1 l1 k2 l2 k3 l3 k4 l4 (fun j => match j with | true => u | false => v) (fun j => match j with | true => hu | false => hv)
  exact ⟨g, hg true, hg false⟩

include h h' in
theorem image_right {g : Iso α α'} (hg : g.φ.φ '' range ι = range ι') : g.φ.φ '' range κ = range κ' := by
  rw [h.range_right, h'.range_right, ← hg, show g.φ.φ '' (range ι)ᶜ = (g.φ.φ '' range ι)ᶜ from image_compl_eq (f := g.φ.φ) g.φ.φ.bijective]

private theorem image_comp {X Y Z : Type*} (f : Y → Z) (ι : X → Y) : (fun y => f (ι y)) '' univ = f '' range ι := by
  rw [image_univ, ← range_comp]; rfl

/-- The isomorphism of the first parts. -/
def resL (g : Iso α α') (hg : g.φ.φ '' range ι = range ι') : Iso a a' := isoOfAgree h.left h'.left g ((image_comp g.φ.φ ι).trans hg)

/-- The isomorphism of the second parts. -/
def resR (g : Iso α α') (hg : g.φ.φ '' range ι = range ι') : Iso b b' := isoOfAgree h.right h'.right g ((image_comp g.φ.φ κ).trans (h.image_right h' hg))

theorem resL_apply (g : Iso α α') (hg : g.φ.φ '' range ι = range ι') (y : a.dom.S) : ι' ((h.resL h' g hg).φ.φ y) = g.φ.φ (ι y) := isoOfAgree_apply _ _ _ _ y
theorem resR_apply (g : Iso α α') (hg : g.φ.φ '' range ι = range ι') (y : b.dom.S) : κ' ((h.resR h' g hg).φ.φ y) = g.φ.φ (κ y) := isoOfAgree_apply _ _ _ _ y

theorem resL_isShift (g : Iso α α') (hg : g.φ.φ '' range ι = range ι') {c : ℝ} (hc : g.IsShift c) : (h.resL h' g hg).IsShift c := fun y hy => by
  rw [h'.left.a, h.resL_apply h' g hg, hc _ fun h1 => hy ((h.left.punct y).1 h1), ← h.left.a]

theorem resR_isShift (g : Iso α α') (hg : g.φ.φ '' range ι = range ι') {c : ℝ} (hc : g.IsShift c) : (h.resR h' g hg).IsShift c := fun y hy => by
  rw [h'.right.a, h.resR_apply h' g hg, hc _ fun h1 => hy ((h.right.punct y).1 h1), ← h.right.a]

include h h' in
/-- **The isomorphisms of unions which respect the parts are the pairs of isomorphisms of the parts with the same shift.** -/
theorem card_iso {l l' : ℝ} (hl : b.HasLevel l) (hl' : b'.HasLevel l') :
    Nat.card {g : Iso α α' // g.φ.φ '' range ι = range ι'} = Nat.card {u : Iso a a' // u.IsShift (l' - l)} * Nat.card (Iso b b') := by
  have ht : b.data.top = 0 := by
    obtain ⟨x, hx, -⟩ := b.isBuilding.nontrivial b.data.top le_rfl
    have h1 := h.right.floor x
    have h2 := (α.isBuilding.floor_le (κ x)).trans h.top.le
    omega
  have hs : ∀ (g : Iso α α') (hg : g.φ.φ '' range ι = range ι'), g.IsShift (l' - l) := fun g hg => by
    obtain ⟨c, hc⟩ := g.exists_isShift h.top
    have := (h.resR_isShift h' g hg hc).eq_sub hl hl'
    exact this ▸ hc
  rw [← Nat.card_prod]
  refine Nat.card_congr (Equiv.ofBijective (fun g => (⟨h.resL h' g.1 g.2, h.resL_isShift h' g.1 g.2 (hs g.1 g.2)⟩, h.resR h' g.1 g.2)) ⟨fun g g' he => ?_, fun ⟨⟨u, hu⟩, v⟩ => ?_⟩)
  · have e1 : h.resL h' g.1 g.2 = h.resL h' g'.1 g'.2 := congrArg (fun t => t.1.1) he
    have e2 : h.resR h' g.1 g.2 = h.resR h' g'.1 g'.2 := congrArg (fun t => t.2) he
    refine Subtype.ext (Iso.ext (NodedSurface.Iso.ext fun x => ?_))
    rcases h.cover.superset (mem_univ x) with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · change g.1.φ.φ (ι z) = g'.1.φ.φ (ι z)
      rw [← h.resL_apply h' g.1 g.2, e1, h.resL_apply h' g'.1 g'.2]
    · change g.1.φ.φ (κ z) = g'.1.φ.φ (κ z)
      rw [← h.resR_apply h' g.1 g.2, e2, h.resR_apply h' g'.1 g'.2]
  · obtain ⟨g, h1, h2⟩ := h.exists_iso h' u v hu (v.isShift_sub ht hl hl')
    have hg : g.φ.φ '' range ι = range ι' := by
      rw [← range_comp, show (g.φ.φ ∘ ι) = fun z => ι' (u.φ.φ z) from funext h1, range_comp' ι', u.φ.surjective.range_eq, image_univ]
    refine ⟨⟨g, hg⟩, Prod.ext (Subtype.ext (Iso.ext (NodedSurface.Iso.ext fun z => ?_))) (Iso.ext (NodedSurface.Iso.ext fun z => ?_))⟩
    · exact h'.left.emb.injective ((h.resL_apply h' g hg z).trans (h1 z))
    · exact h'.right.emb.injective ((h.resR_apply h' g hg z).trans (h2 z))

end IsUnion

end Union


/-! ## 3. The connected parts of a part -/

section Conn

variable {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] {δ : WeightSequence J} {α β a b : Building H 3 (δ.δ 0).δ} {ι : a.dom.S → α.dom.S} {κ : b.dom.S → α.dom.S}

theorem floor_eq_zero (ht : α.data.top = 0) (x : α.dom.S) : α.data.floor x = 0 := Nat.le_zero.1 ((α.isBuilding.floor_le x).trans ht.le)

theorem pieceOf_agree_iff (hA : BuildingData.Agree ι a.data α.data 0) (ht : α.data.top = 0) (y y' : a.dom.S) : α.dom.pieceOf (ι y) = α.dom.pieceOf (ι y') ↔ a.dom.pieceOf y = a.dom.pieceOf y' := by
  constructor
  · intro h
    let U : Set α.dom.S := ι '' {z | a.dom.pieceOf z = a.dom.pieceOf y}
    have hc : IsClopen {z | a.dom.pieceOf z = a.dom.pieceOf y} := a.dom.isClopen_piece _
    have hU : IsClopen U := ⟨(IsClosedEmbedding.mk hA.emb.emb.isEmbedding hA.emb.isClopen_range.1).isClosedMap _ hc.1, hA.emb.emb.isOpenMap _ hc.2⟩
    obtain ⟨z, hz, hz'⟩ := NodedSurface.mem_of_pieceOf_eq (X := α.dom) hU (fun x x' hab ha => by
      obtain ⟨z, hz, rfl⟩ := ha
      obtain ⟨w, rfl⟩ := hA.node_mem z x' ⟨hab, by rw [floor_eq_zero ht, floor_eq_zero ht]⟩
      exact ⟨w, (a.dom.pieceOf_eq ((hA.nodes _ _).1 hab)).symm.trans hz, rfl⟩) h ⟨y, rfl, rfl⟩
    exact ((congrArg _ (hA.emb.injective hz')).symm.trans hz).symm
  · intro h
    have hU : IsClopen (ι ⁻¹' {z | α.dom.pieceOf z = α.dom.pieceOf (ι y)}) := (α.dom.isClopen_piece _).preimage hA.emb.emb.continuous
    exact (NodedSurface.mem_of_pieceOf_eq (X := a.dom) hU (fun x x' hab ha => (α.dom.pieceOf_eq ((hA.nodes x x').2 hab)).symm.trans ha) h rfl).symm

/-- A connected part which meets the range of a part lies in it. -/
theorem mem_range_of_pieceOf (hA : BuildingData.Agree ι a.data α.data 0) (ht : α.data.top = 0) {y : a.dom.S} {x : α.dom.S} (h : α.dom.pieceOf (ι y) = α.dom.pieceOf x) : x ∈ range ι :=
  NodedSurface.mem_of_pieceOf_eq (X := α.dom) hA.emb.isClopen_range (fun x x' hab ha => by
    obtain ⟨z, rfl⟩ := ha
    exact hA.node_mem z x' ⟨hab, by rw [floor_eq_zero ht, floor_eq_zero ht]⟩) h ⟨y, rfl⟩

theorem connInv_agree (hA : BuildingData.Agree ι a.data α.data 0) (ht : α.data.top = 0) (y : a.dom.S) : α.connInv (α.dom.pieceOf (ι y)) = a.connInv (a.dom.pieceOf y) := by
  have hs : ι ⁻¹' α.connSet (α.dom.pieceOf (ι y)) = a.connSet (a.dom.pieceOf y) := by
    ext z; exact pieceOf_agree_iff hA ht z y
  have hr : α.connSet (α.dom.pieceOf (ι y)) ⊆ range ι := fun x hx => mem_range_of_pieceOf hA ht (show α.dom.pieceOf x = _ from hx).symm
  have hn : ∀ x x', ¬ α.data.IsIface x x' := fun x x' h1 => by have := h1.2; rw [floor_eq_zero ht, floor_eq_zero ht] at this; omega
  have hn' : ∀ x x', ¬ a.data.IsIface x x' := fun x x' h1 => hn _ _ ((hA.isIface_iff x x').2 h1)
  have key : ∀ (A : Set α.dom.S) (A' : Set a.dom.S), (∀ z, ι z ∈ A ↔ z ∈ A') → A ∩ α.connSet (α.dom.pieceOf (ι y)) = ι '' (A' ∩ a.connSet (a.dom.pieceOf y)) := fun A A' h => by
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨z, rfl⟩ := hr h2
      exact ⟨z, ⟨(h z).1 h1, hs.subset h2⟩, rfl⟩
    · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
      exact ⟨(h z).2 h1, hs.superset h2⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · refine Eq.trans ?_ (congrArg a.data.partInv hs)
    exact (hA.partInv_eq α.isBuilding a.isBuilding le_rfl (δ.δ 0).pos (α.isClopen_connSet _) hr).symm
  · change labels (α.data.neg ∩ _) _ = labels (a.data.neg ∩ _) _
    rw [key α.data.neg a.data.neg fun z => by rw [mem_neg_iff, mem_neg_iff, hA.neg]; exact and_congr_right fun _ => ⟨fun _ _ => hn' _ _, fun _ _ => hn _ _⟩]
    exact labels_image hA.emb.injective.injOn fun z _ => (hA.orbit z).symm
  · change labels (α.data.pos ∩ _) _ = labels (a.data.pos ∩ _) _
    rw [key α.data.pos a.data.pos fun z => by rw [mem_pos_iff, mem_pos_iff, hA.pos]; exact and_congr_right fun _ => ⟨fun _ _ => hn' _ _, fun _ _ => hn _ _⟩]
    exact labels_image hA.emb.injective.injOn fun z _ => (hA.orbit z).symm

theorem isTrivialCyl_agree (hA : BuildingData.Agree ι a.data α.data 0) (y : a.dom.S) : a.data.IsTrivialCyl y ↔ α.data.IsTrivialCyl (ι y) := hA.isTrivialCyl_iff α.isBuilding.floor_node y

namespace IsUnion

variable (h : IsUnion α a b ι κ)
include h

theorem top_left : a.data.top = 0 := by
  obtain ⟨x, hx, -⟩ := a.isBuilding.nontrivial a.data.top le_rfl
  have h1 := h.left.floor x
  have h2 := floor_eq_zero h.top (ι x)
  omega

theorem top_right : b.data.top = 0 := by
  obtain ⟨x, hx, -⟩ := b.isBuilding.nontrivial b.data.top le_rfl
  have h1 := h.right.floor x
  have h2 := floor_eq_zero h.top (κ x)
  omega

/-- **The union of a building without marked points and trivial cylinders with a building with a marked sphere** has a marked sphere. -/
theorem isMarked (hb : b.IsMarked) (ha : a.data.sphereMark = ∅) (hc : ∀ x, ¬ a.data.IsTrivialCyl x) : α.IsMarked := by
  have hnt : ∀ x, ¬ α.data.IsTrivialCyl x := fun x => by
    rcases h.cover.superset (mem_univ x) with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · exact fun h1 => hc z ((isTrivialCyl_agree h.left z).2 h1)
    · exact fun h1 => hb.not_isTrivialCyl le_rfl (δ.δ 0).pos h.top_right z ((isTrivialCyl_agree h.right z).2 h1)
  refine ⟨?_, ?_, fun c P hP => ?_⟩
  · have h1 : α.data.sphereMark = κ '' b.data.sphereMark := by
      ext x
      constructor
      · intro hx
        rcases h.cover.superset (mem_univ x) with ⟨z, rfl⟩ | ⟨z, rfl⟩
        · have := (h.left.sphereMark z).1 hx; rw [ha] at this; exact this.elim
        · exact ⟨z, (h.right.sphereMark z).1 hx, rfl⟩
      · rintro ⟨z, hz, rfl⟩; exact (h.right.sphereMark z).2 hz
    rw [h1, ncard_image_of_injective _ h.right.emb.injective]; exact hb.marks
  · obtain ⟨c, hc⟩ := hb.sphere
    obtain ⟨y, rfl⟩ := b.exists_pieceOf c
    exact ⟨_, (connInv_agree h.right h.top y).trans hc⟩
  · obtain ⟨x, hx⟩ := α.exists_pieceOf c
    exact hnt x ((α.isBuilding.trivial_iff le_rfl (δ.δ 0).pos (α.isClopen_connSet c)).2 (congrArg Prod.fst hP) x hx)

end IsUnion

end Conn


/-! ## 4. One component taken off -/

section Cut

variable {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] {δ : WeightSequence J} {α β β' a b c y y' : Building H 3 (δ.δ 0).δ}

/-- A part in the range of another part is a part of it. -/
theorem exists_agree_of_range {ι : a.dom.S → α.dom.S} {κ : y.dom.S → α.dom.S} (hA : BuildingData.Agree ι a.data α.data 0) (hB : BuildingData.Agree κ y.data α.data 0) (ha : a.data.top = 0) (hy : y.data.top = 0) (hr : range ι ⊆ range κ) :
    ∃ V : a.dom.S → y.dom.S, BuildingData.Agree V a.data y.data 0 ∧ ∀ z, κ (V z) = ι z := by
  choose V hV using fun z => hr ⟨z, rfl⟩
  exact ⟨V, hB.factor hA hV (y.isBuilding.isFlat hy) (a.isBuilding.isFlat ha), hV⟩

/-- Two parts with the same range are isomorphic, without a shift. -/
theorem exists_iso_of_range {ι : a.dom.S → α.dom.S} {κ : y.dom.S → α.dom.S} (hA : BuildingData.Agree ι a.data α.data 0) (hB : BuildingData.Agree κ y.data α.data 0) (hr : range ι = range κ) :
    ∃ f : Iso a y, f.IsShift 0 ∧ ∀ z, κ (f.φ.φ z) = ι z := by
  have h : (fun z => (Iso.refl α).φ.φ (ι z)) '' univ = range κ := by rw [image_univ]; exact hr
  refine ⟨isoOfAgree hA hB (Iso.refl α) h, fun z _ => ?_, isoOfAgree_apply hA hB (Iso.refl α) h⟩
  rw [hB.a, isoOfAgree_apply hA hB (Iso.refl α) h, add_zero, hA.a]; rfl

/-- The level of a part which contains the marked points of the sphere. -/
theorem HasLevel.of_agree {κ : y.dom.S → α.dom.S} (hB : BuildingData.Agree κ y.data α.data 0) (hm : α.data.sphereMark ⊆ range κ) {l : ℝ} : α.HasLevel l ↔ y.HasLevel l := by
  constructor
  · rintro ⟨⟨x, hx⟩, h⟩
    obtain ⟨z, rfl⟩ := hm hx
    exact ⟨⟨z, (hB.sphereMark z).1 hx⟩, fun w hw => by rw [hB.a]; exact h _ ((hB.sphereMark w).2 hw)⟩
  · rintro ⟨⟨x, hx⟩, h⟩
    refine ⟨⟨_, (hB.sphereMark x).2 hx⟩, fun w hw => ?_⟩
    obtain ⟨z, rfl⟩ := hm hw
    rw [← hB.a]; exact h _ ((hB.sphereMark z).1 hw)

theorem HasLevel.iso (f : Iso α β) {l : ℝ} (ht : α.data.top = 0) (h : α.HasLevel l) : ∃ l', β.HasLevel l' := by
  obtain ⟨c, hc⟩ := f.exists_isShift ht
  obtain ⟨⟨x, hx⟩, h1⟩ := h
  refine ⟨l + c, ⟨_, f.sphereMark ▸ mem_image_of_mem _ hx⟩, fun w hw => ?_⟩
  rw [← f.sphereMark] at hw
  obtain ⟨z, hz, rfl⟩ := hw
  rw [hc z (notMem_punct_of_mark hz.1), h1 z hz]

theorem HasLevel.unique {l l' : ℝ} (h : α.HasLevel l) (h' : α.HasLevel l') : l = l' := by
  obtain ⟨⟨x, hx⟩, h1⟩ := h
  exact (h1 x hx).symm.trans (h'.2 x hx)

variable (h : β.IsMarked) (ht : β.data.top = 0) (h' : β'.IsMarked) (ht' : β'.data.top = 0) (i : β.dom.PieceIdx) (i' : β'.dom.PieceIdx)

include h ht in
theorem isPart_connSet : β.data.IsPart (β.connSet i) 0 0 := h.isPart_of_isClopen ht (β.isClopen_connSet i) (fun _ _ hxy hx => (β.dom.pieceOf_eq hxy).symm.trans hx) (β.exists_pieceOf i)

/-- The component `b_i`. -/
abbrev own : Building H 3 (δ.δ 0).δ := part (isPart_connSet h ht i)

/-- The inclusion of `b_i`. -/
abbrev ownIncl : (own h ht i).dom.S → β.dom.S := partIncl (isPart_connSet h ht i)

/-- The marked sphere as a building. -/
abbrev sph : Building H 3 (δ.δ 0).δ := own h ht (sphereIdx h)

theorem range_ownIncl : range (ownIncl h ht i) = β.connSet i := β.dom.range_incl (isPart_connSet h ht i).clopen

theorem mem_mark_sphere {x : β.dom.S} (hx : x ∈ β.data.sphereMark) : β.dom.pieceOf x = sphereIdx h := pieceOf_eq_sphereIdx h hx

include ht in
theorem isPart_rest (hi : i ≠ sphereIdx h) : β.data.IsPart (β.connSet i)ᶜ 0 0 := by
  refine h.isPart_of_isClopen ht (β.isClopen_connSet i).compl (fun _ _ hxy hx hy => hx ((β.dom.pieceOf_eq hxy).trans hy)) ?_
  obtain ⟨x, hx, -⟩ := h.exists_sphere le_rfl (δ.δ 0).pos
  exact ⟨x, fun hc => hi ((show β.dom.pieceOf x = i from hc).symm.trans (mem_mark_sphere h hx))⟩

variable (hi : i ≠ sphereIdx h) (hi' : i' ≠ sphereIdx h')

/-- The building without the component `b_i`. -/
abbrev rest : Building H 3 (δ.δ 0).δ := part (isPart_rest h ht i hi)

/-- The inclusion. -/
abbrev restIncl : (rest h ht i hi).dom.S → β.dom.S := partIncl (isPart_rest h ht i hi)

theorem range_restIncl : range (restIncl h ht i hi) = (β.connSet i)ᶜ := β.dom.range_incl (isPart_rest h ht i hi).clopen

include h hi in
theorem mark_subset_rest : β.data.sphereMark ⊆ (β.connSet i)ᶜ := fun _ hx hc => hi ((show β.dom.pieceOf _ = i from hc).symm.trans (mem_mark_sphere h hx))

theorem rest_isMarked : (rest h ht i hi).IsMarked := h.part _ (mark_subset_rest h i hi) fun x _ => h.not_isTrivialCyl le_rfl (δ.δ 0).pos ht x

theorem isUnion_rest : IsUnion β (own h ht i) (rest h ht i hi) (ownIncl h ht i) (restIncl h ht i hi) where
  left := agree_part _
  right := agree_part _
  cover := by rw [range_ownIncl, range_restIncl, union_compl_self]
  disj := by rw [range_ownIncl, range_restIncl]; exact disjoint_compl_right
  top := ht

include hi in
theorem exists_isUnion_comp : ∃ (ι : (own h ht i).dom.S → (comp h ht i).dom.S) (κ : (sph h ht).dom.S → (comp h ht i).dom.S), IsUnion (comp h ht i) (own h ht i) (sph h ht) ι κ ∧ (∀ z, compIncl h ht i (ι z) = ownIncl h ht i z) ∧ ∀ z, compIncl h ht i (κ z) = ownIncl h ht _ z := by
  have hr := range_compIncl h ht i
  have hC := agree_part (isPart_withSphere h ht i)
  obtain ⟨ι, h1, h2⟩ := exists_agree_of_range (agree_part (isPart_connSet h ht i)) hC (Nat.sub_self _) (Nat.sub_self _) (by rw [hr]; exact (range_ownIncl h ht i).trans_subset subset_union_left)
  obtain ⟨κ, h3, h4⟩ := exists_agree_of_range (agree_part (isPart_connSet h ht (sphereIdx h))) hC (Nat.sub_self _) (Nat.sub_self _) (by rw [hr]; exact (range_ownIncl h ht _).trans_subset subset_union_right)
  refine ⟨ι, κ, ⟨h1, h3, ?_, ?_, Nat.sub_self _⟩, h2, h4⟩
  · refine eq_univ_of_forall fun x => ?_
    rcases hr.subset ⟨x, rfl⟩ with hx | hx
    · obtain ⟨z, hz⟩ := (range_ownIncl h ht i).superset hx
      exact Or.inl ⟨z, hC.emb.injective ((h2 z).trans hz)⟩
    · obtain ⟨z, hz⟩ := (range_ownIncl h ht _).superset hx
      exact Or.inr ⟨z, hC.emb.injective ((h4 z).trans hz)⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    have h5 : ownIncl h ht _ w = ownIncl h ht i z := (h4 w).symm.trans ((congrArg _ hw).trans (h2 z))
    have h6 : β.dom.pieceOf (ownIncl h ht i z) = i := (range_ownIncl h ht i).subset ⟨z, rfl⟩
    have h7 : β.dom.pieceOf (ownIncl h ht _ w) = sphereIdx h := (range_ownIncl h ht _).subset ⟨w, rfl⟩
    exact hi (h6.symm.trans ((congrArg _ h5.symm).trans h7))

/-- The isomorphisms which map `b_i` to `b_{i'}`. -/
abbrev IsoAt := {g : Iso β β' // g.φ.φ '' β.connSet i = β'.connSet i'}

theorem image_connSet_iff (g : Iso β β') : g.φ.φ '' β.connSet i = β'.connSet i' ↔ ∃ x, β.dom.pieceOf x = i ∧ β'.dom.pieceOf (g.φ.φ x) = i' := by
  constructor
  · intro h1
    obtain ⟨x, hx⟩ := β.exists_pieceOf i
    exact ⟨x, hx, h1.subset ⟨x, hx, rfl⟩⟩
  · rintro ⟨x, rfl, rfl⟩
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩; exact (pieceOf_iso g.φ z x).2 hz
    · intro hy
      obtain ⟨z, rfl⟩ := g.φ.surjective y
      exact ⟨z, (pieceOf_iso g.φ z x).1 hy, rfl⟩

variable {l l' : ℝ} (hl : β.HasLevel l) (hl' : β'.HasLevel l')

include hl in
theorem level_rest : (rest h ht i hi).HasLevel l := (HasLevel.of_agree (agree_part _) ((mark_subset_rest h i hi).trans (range_restIncl h ht i hi).superset)).1 hl

include hl in
theorem level_sph : (sph h ht).HasLevel l := (HasLevel.of_agree (agree_part _) ((mark_subset_sphereIdx h).trans (range_ownIncl h ht _).superset)).1 hl

include hl in
theorem level_comp : (comp h ht i).HasLevel l := (HasLevel.of_agree (agree_part _) (((mark_subset_sphereIdx h).trans subset_union_right).trans (range_compIncl h ht i).superset)).1 hl

include hl hl' in
/-- **The isomorphisms which map `b_i` to `b_{i'}`** are the pairs of an isomorphism of `b_i`, with the right shift, and one of the rest. -/
theorem card_isoAt : Nat.card (IsoAt (β := β) (β' := β') i i') = Nat.card {u : Iso (own h ht i) (own h' ht' i') // u.IsShift (l' - l)} * Nat.card (Iso (rest h ht i hi) (rest h' ht' i' hi')) := by
  rw [← (isUnion_rest h ht i hi).card_iso (isUnion_rest h' ht' i' hi') (level_rest h ht i hi hl) (level_rest h' ht' i' hi' hl')]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun g => by rw [range_ownIncl, range_ownIncl])

include hi hi' hl hl' in
theorem card_iso_comp : Nat.card (Iso (comp h ht i) (comp h' ht' i')) = Nat.card {u : Iso (own h ht i) (own h' ht' i') // u.IsShift (l' - l)} * Nat.card (Iso (sph h ht) (sph h' ht')) := by
  obtain ⟨ι, κ, hU, h1, h2⟩ := exists_isUnion_comp h ht i hi
  obtain ⟨ι', κ', hU', h1', h2'⟩ := exists_isUnion_comp h' ht' i' hi'
  rw [← hU.card_iso hU' (level_sph h ht hl) (level_sph h' ht' hl')]
  have key : ∀ {β : Building H 3 (δ.δ 0).δ} (h : β.IsMarked) (ht : β.data.top = 0) (i : β.dom.PieceIdx) {κ : (sph h ht).dom.S → (comp h ht i).dom.S} (_ : ∀ z, compIncl h ht i (κ z) = ownIncl h ht _ z) (y : (comp h ht i).dom.S), y ∈ range κ ↔ (comp h ht i).dom.pieceOf y = sphereIdx (comp_isMarked h ht i) := fun {β} h ht i {κ} h2 y => by
    rw [pieceOf_comp_eq_sphereIdx]
    constructor
    · rintro ⟨z, rfl⟩; rw [h2]; exact (range_ownIncl h ht _).subset ⟨z, rfl⟩
    · intro h3
      obtain ⟨z, hz⟩ := (range_ownIncl h ht _).superset h3
      exact ⟨z, (agree_part (isPart_withSphere h ht i)).emb.injective ((h2 z).trans hz)⟩
  refine Nat.card_congr (Equiv.subtypeUnivEquiv fun g => ?_).symm
  have e : ∀ x, g.φ.φ x ∈ range κ' ↔ x ∈ range κ := fun x => by
    rw [key h' ht' i' h2', key h ht i h2]; exact pieceOf_iso_eq_sphereIdx _ _ g x
  have r1 : range ι = (range κ)ᶜ := by rw [hU.range_right, compl_compl]
  have r1' : range ι' = (range κ')ᶜ := by rw [hU'.range_right, compl_compl]
  rw [r1, r1']
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩; exact fun h3 => hz ((e z).1 h3)
  · intro hx
    obtain ⟨z, rfl⟩ := g.φ.surjective x
    exact ⟨z, fun h3 => hx ((e z).2 h3), rfl⟩

include hl hl' in
/-- **A block is determined by one component with the sphere and the rest.** -/
theorem exists_isoAt (f : Iso (comp h ht i) (comp h' ht' i')) (g : Iso (rest h ht i hi) (rest h' ht' i' hi')) : Nonempty (IsoAt (β := β) (β' := β') i i') := by
  have h1 : 0 < Nat.card (Iso (comp h ht i) (comp h' ht' i')) := by rw [card_iso_eq f]; exact card_aut_pos le_rfl (δ.δ 0).pos (δ.δ 0).lt _
  have h2 : 0 < Nat.card (Iso (rest h ht i hi) (rest h' ht' i' hi')) := by rw [card_iso_eq g]; exact card_aut_pos le_rfl (δ.δ 0).pos (δ.δ 0).lt _
  rw [card_iso_comp h ht h' ht' i i' hi hi' hl hl'] at h1
  have h3 : 0 < Nat.card (IsoAt (β := β) (β' := β') i i') := by
    rw [card_isoAt h ht h' ht' i i' hi hi' hl hl']; exact Nat.mul_pos (Nat.pos_of_mul_pos_right h1) h2
  exact (Nat.card_pos_iff.1 h3).1

include hl hl' in
/-- **Orbit and stabilizer**, for the isomorphisms which map `b_i` to `b_{i'}`. -/
theorem card_isoAt_mul : Nat.card (IsoAt (β := β) (β' := β') i i') * Nat.card (Iso (sph h ht) (sph h' ht')) = Nat.card (Iso (comp h ht i) (comp h' ht' i')) * Nat.card (Iso (rest h ht i hi) (rest h' ht' i' hi')) := by
  rw [card_isoAt h ht h' ht' i i' hi hi' hl hl', card_iso_comp h ht h' ht' i i' hi hi' hl hl']; ring


/-! ## 5. The union of two blocks -/

/-- The spheres of `α` and of a part which contains the marked points of the sphere are isomorphic. -/
theorem nonempty_iso_sph {κ : y.dom.S → β.dom.S} (hB : BuildingData.Agree κ y.data β.data 0) (hy : y.IsMarked) (hty : y.data.top = 0) (hm : β.data.sphereMark ⊆ range κ) : Nonempty (Iso (sph h ht) (sph hy hty)) := by
  obtain ⟨x, hx, -⟩ := h.exists_sphere le_rfl (δ.δ 0).pos
  obtain ⟨z, rfl⟩ := hm hx
  have hz := (hB.sphereMark z).1 hx
  have hA := hB.comp (agree_part (isPart_connSet hy hty (sphereIdx hy)))
  obtain ⟨f, -, -⟩ := exists_iso_of_range (agree_part (isPart_connSet h ht (sphereIdx h))) hA (by
    refine (range_ownIncl h ht _).trans (Subset.antisymm (fun w hw => ?_) ?_)
    · have h1 : β.dom.pieceOf (κ z) = β.dom.pieceOf w := (pieceOf_eq_sphereIdx h hx).trans (show β.dom.pieceOf w = sphereIdx h from hw).symm
      obtain ⟨w, rfl⟩ := mem_range_of_pieceOf hB ht h1
      have h2 := ((pieceOf_agree_iff hB ht z w).1 h1).symm.trans (pieceOf_eq_sphereIdx hy hz)
      obtain ⟨v, hv⟩ := (range_ownIncl hy hty _).superset h2
      exact ⟨v, congrArg κ hv⟩
    · rintro _ ⟨v, rfl⟩
      have h2 : y.dom.pieceOf (ownIncl hy hty _ v) = sphereIdx hy := (range_ownIncl hy hty _).subset ⟨v, rfl⟩
      exact ((pieceOf_agree_iff hB ht _ z).2 (h2.trans (pieceOf_eq_sphereIdx hy hz).symm)).trans (pieceOf_eq_sphereIdx h hx))
  exact ⟨f⟩

/-- **The union `b₁ ⊔ b₂ ⊔ c`** of two blocks `b₁ ⊔ c`, `b₂ ⊔ c` with isomorphic marked spheres on which the `ℝ`-component is constant, where `b₁` is connected: `b₁` is shifted such that the heights of the spheres agree. There may be nodes, and `b₂` may be empty. -/
theorem exists_union {i₁ : β'.dom.PieceIdx} (h1 : i₁ ≠ sphereIdx h') (hone : ∀ j, j = i₁ ∨ j = sphereIdx h') {l l' : ℝ} (hl : β.HasLevel l) (hl' : β'.HasLevel l') (e : Nonempty (Iso (sph h ht) (sph h' ht'))) :
    ∃ (γ : Building H 3 (δ.δ 0).δ) (hγ : γ.IsMarked) (hγt : γ.data.top = 0) (i : γ.dom.PieceIdx) (hi : i ≠ sphereIdx hγ), γ.HasLevel l ∧ Nonempty (Iso (comp hγ hγt i) β') ∧ Nonempty (Iso (rest hγ hγt i hi) β) := by
  -- the shifted component
  let a₀ := own h' ht' i₁
  have hA₀ : BuildingData.Agree (ownIncl h' ht' i₁) a₀.data β'.data 0 := agree_part _
  have ha₀ : a₀.data.top = 0 := Nat.sub_self _
  let a₁ : Building H 3 (δ.δ 0).δ := a₀.change (fun o => ((δ.δ 0).pos o).le) (fun x => a₀.data.a x + (l - l')) a₀.data.u (fun _ => l - l') (fun _ _ => rfl) fun _ _ => rfl
  let f₀ : Iso a₀ a₁ := a₀.changeIso (fun o => ((δ.δ 0).pos o).le) (fun x => a₀.data.a x + (l - l')) a₀.data.u (fun _ => l - l') (fun _ _ => rfl) fun _ _ => rfl
  have hf₀ : f₀.IsShift (l - l') := fun x _ => rfl
  have ha₁ : a₁.data.top = β.data.top := ha₀.trans ht.symm
  -- the union
  let γ := side a₁ β le_rfl (δ.δ 0).pos ha₁
  have hγt : γ.data.top = 0 := ha₀
  have hU : IsUnion γ a₁ β (sideL a₁ β) (sideR a₁ β) := ⟨agree_sideL, agree_sideR, side_union, side_disjoint, hγt⟩
  have hm₀ : a₀.data.sphereMark = ∅ := eq_empty_of_forall_notMem fun x hx => h1 (((range_ownIncl h' ht' i₁).subset ⟨x, rfl⟩ : β'.dom.pieceOf _ = i₁).symm.trans (pieceOf_eq_sphereIdx h' ((hA₀.sphereMark x).2 hx)))
  have hc₁ : ∀ x, ¬ a₁.data.IsTrivialCyl x := fun x => by
    obtain ⟨z, rfl⟩ := f₀.φ.surjective x
    intro h2
    exact h'.not_isTrivialCyl le_rfl (δ.δ 0).pos ht' _ ((isTrivialCyl_agree hA₀ z).1 ((isTrivialCyl_iso f₀ z).1 h2))
  have hγ : γ.IsMarked := hU.isMarked h hm₀ hc₁
  obtain ⟨y₀, hy₀⟩ := (range_ownIncl h' ht' i₁).superset (β'.exists_pieceOf i₁).choose_spec
  let z₀ : a₁.dom.S := f₀.φ.φ y₀
  let i := γ.dom.pieceOf (sideL a₁ β z₀)
  have hconn : ∀ z z' : a₁.dom.S, a₁.dom.pieceOf z = a₁.dom.pieceOf z' := fun z z' => by
    obtain ⟨w, rfl⟩ := f₀.φ.surjective z
    obtain ⟨w', rfl⟩ := f₀.φ.surjective z'
    refine (pieceOf_iso f₀.φ w w').2 ((pieceOf_agree_iff hA₀ ht' w w').1 ?_)
    exact ((range_ownIncl h' ht' i₁).subset ⟨w, rfl⟩ : β'.dom.pieceOf _ = i₁).trans ((range_ownIncl h' ht' i₁).subset ⟨w', rfl⟩ : β'.dom.pieceOf _ = i₁).symm
  have hr : range (sideL a₁ β) = γ.connSet i := by
    refine Subset.antisymm ?_ fun x hx => mem_range_of_pieceOf hU.left hγt (y := z₀) (show γ.dom.pieceOf x = i from hx).symm
    rintro _ ⟨z, rfl⟩
    exact (pieceOf_agree_iff hU.left hγt z z₀).2 (hconn _ _)
  have hmR : γ.data.sphereMark ⊆ range (sideR a₁ β) := fun x hx => by
    rcases hU.cover.superset (mem_univ x) with ⟨z, rfl⟩ | h2
    · have h3 : z ∈ a₀.data.sphereMark := (hU.left.sphereMark z).1 hx
      rw [hm₀] at h3; exact h3.elim
    · exact h2
  have hi : i ≠ sphereIdx hγ := fun h2 => by
    obtain ⟨x, hx, -⟩ := hγ.exists_sphere le_rfl (δ.δ 0).pos
    have h3 : x ∈ range (sideL a₁ β) := hr.superset ((pieceOf_eq_sphereIdx hγ hx).trans h2.symm)
    exact disjoint_left.1 hU.disj h3 (hmR hx)
  have hlγ : γ.HasLevel l := (HasLevel.of_agree hU.right hmR).2 hl
  refine ⟨γ, hγ, hγt, i, hi, hlγ, ?_, ?_⟩
  · -- `b₁ ⊔ c`
    obtain ⟨ι, κ, hV, -, -⟩ := exists_isUnion_comp hγ hγt i hi
    obtain ⟨ι', κ', hV', -, -⟩ := exists_isUnion_comp h' ht' i₁ h1
    obtain ⟨g, hg, -⟩ := exists_iso_of_range (agree_part (isPart_connSet hγ hγt i)) hU.left ((range_ownIncl hγ hγt i).trans hr.symm)
    obtain ⟨s⟩ := nonempty_iso_sph hγ hγt hU.right h ht hmR
    obtain ⟨s'⟩ := e
    have e1 : (g.trans f₀.symm).IsShift (l' - l) := by
      have := hg.trans hf₀.symm
      rwa [zero_add, neg_sub] at this
    have e2 := (s.trans s').isShift_sub (Nat.sub_self _) (level_sph hγ hγt hlγ) (level_sph h' ht' hl')
    obtain ⟨G, -⟩ := hV.exists_iso hV' _ _ e1 e2
    obtain ⟨F, -⟩ := exists_iso_part (isPart_withSphere h' ht' i₁) (withSphere_eq_univ h' hone)
    exact ⟨G.trans F⟩
  · obtain ⟨g, -, -⟩ := exists_iso_of_range (agree_part (isPart_rest hγ hγt i hi)) hU.right ((range_restIncl hγ hγt i hi).trans ((congrArg compl hr.symm).trans hU.range_right.symm))
    exact ⟨g⟩


/-! ## 6. The invariants -/

/-- **The invariant of a union is the sum.** -/
theorem IsUnion.inv_eq {ι : a.dom.S → α.dom.S} {κ : b.dom.S → α.dom.S} (hU : IsUnion α a b ι κ) : α.inv = a.inv + b.inv := by
  have hB := α.isBuilding
  rw [← BuildingData.slab_univ, hU.left.inv_eq hB le_rfl (δ.δ 0).pos, hU.right.inv_eq hB le_rfl (δ.δ 0).pos]
  refine Eq.trans (congrArg (fun W => α.data.slab W 0 α.data.top) hU.cover.symm) ?_
  refine (hB.slab_union le_rfl (δ.δ 0).pos hU.left.emb.isClopen_range hU.right.emb.isClopen_range hU.disj _ _).trans ?_
  rw [hU.top, hU.top_left, hU.top_right]

/-- **The number of the connected parts of a union is the sum.** -/
theorem IsUnion.card_pieces {ι : a.dom.S → α.dom.S} {κ : b.dom.S → α.dom.S} (hU : IsUnion α a b ι κ) : Nat.card α.dom.PieceIdx = Nat.card a.dom.PieceIdx + Nat.card b.dom.PieceIdx := by
  rw [← Nat.card_sum]
  choose p hp using fun j => a.exists_pieceOf j
  choose q hq using fun j => b.exists_pieceOf j
  refine (Nat.card_congr (Equiv.ofBijective (Sum.elim (fun j => α.dom.pieceOf (ι (p j))) fun j => α.dom.pieceOf (κ (q j))) ⟨?_, fun j => ?_⟩)).symm
  · rintro (j | j) (j' | j') h1
    · have h2 := (pieceOf_agree_iff hU.left hU.top _ _).1 h1
      rw [hp, hp] at h2; rw [h2]
    · exact (disjoint_left.1 hU.disj (mem_range_of_pieceOf hU.left hU.top h1) ⟨_, rfl⟩ : False).elim
    · exact (disjoint_left.1 hU.disj ⟨_, rfl⟩ (mem_range_of_pieceOf hU.right hU.top h1) : False).elim
    · have h2 := (pieceOf_agree_iff hU.right hU.top _ _).1 h1
      rw [hq, hq] at h2; rw [h2]
  · obtain ⟨x, rfl⟩ := α.exists_pieceOf j
    rcases hU.cover.superset (mem_univ x) with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · exact ⟨Sum.inl (a.dom.pieceOf z), (pieceOf_agree_iff hU.left hU.top _ _).2 (hp _)⟩
    · exact ⟨Sum.inr (b.dom.pieceOf z), (pieceOf_agree_iff hU.right hU.top _ _).2 (hq _)⟩

theorem card_pieces_own : Nat.card (own h ht i).dom.PieceIdx = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  have hA := agree_part (isPart_connSet h ht i)
  have hp : ∀ z, β.dom.pieceOf (ownIncl h ht i z) = i := fun z => (range_ownIncl h ht i).subset ⟨z, rfl⟩
  refine ⟨⟨fun j j' => ?_⟩, ?_⟩
  · obtain ⟨z, rfl⟩ := (own h ht i).exists_pieceOf j
    obtain ⟨z', rfl⟩ := (own h ht i).exists_pieceOf j'
    exact (pieceOf_agree_iff hA ht z z').1 ((hp z).trans (hp z').symm)
  · obtain ⟨x, hx⟩ := β.exists_pieceOf i
    obtain ⟨z, -⟩ := (range_ownIncl h ht i).superset hx
    exact ⟨(own h ht i).dom.pieceOf z⟩

include hi in
theorem numParts_comp : (comp h ht i).cls.numParts = 2 := by
  obtain ⟨ι, κ, hU, -⟩ := exists_isUnion_comp h ht i hi
  rw [numParts_cls, card_type_eq, hU.card_pieces, card_pieces_own, card_pieces_own]

theorem numParts_rest : β.cls.numParts = (rest h ht i hi).cls.numParts + 1 := by
  rw [numParts_cls, numParts_cls, card_type_eq, card_type_eq, (isUnion_rest h ht i hi).card_pieces, card_pieces_own, add_comm]

theorem inv_sph : (sph h ht).inv = sphereInv := by
  have h1 := connInv_agree (agree_part (isPart_connSet h ht (sphereIdx h))) ht
  obtain ⟨x, hx, -⟩ := h.exists_sphere le_rfl (δ.δ 0).pos
  obtain ⟨z, -⟩ := (range_ownIncl h ht _).superset (pieceOf_eq_sphereIdx h hx)
  have hz : β.dom.pieceOf (ownIncl h ht _ z) = sphereIdx h := (range_ownIncl h ht _).subset ⟨z, rfl⟩
  have h2 := h1 z
  rw [show β.dom.pieceOf (partIncl _ z) = _ from hz, connInv_sphereIdx] at h2
  have hs : (sph h ht).connSet ((sph h ht).dom.pieceOf z) = univ := eq_univ_of_forall fun w =>
    (pieceOf_agree_iff (agree_part (isPart_connSet h ht (sphereIdx h))) ht w z).1 (((range_ownIncl h ht _).subset ⟨w, rfl⟩ : β.dom.pieceOf (ownIncl h ht _ w) = _).trans hz.symm)
  rw [h2]
  change ((sph h ht).data.partInv univ, labels ((sph h ht).data.neg) _, labels ((sph h ht).data.pos) _) = ((sph h ht).data.partInv _, labels ((sph h ht).data.neg ∩ _) _, labels ((sph h ht).data.pos ∩ _) _)
  rw [hs, inter_univ, inter_univ]

/-- **The invariants**: those of `b_i ⊔ c` and of the rest are together that of `b`, and that of the sphere. -/
theorem inv_comp_add_rest : (comp h ht i).inv + (rest h ht i hi).inv = β.inv + sphereInv := by
  obtain ⟨ι, κ, hU, -⟩ := exists_isUnion_comp h ht i hi
  rw [hU.inv_eq, (isUnion_rest h ht i hi).inv_eq, inv_sph]; abel

include hi in
/-- `W₁ = b ∖ b_i ⊔ c`, `W₂ = b_i ⊔ c` is a covering with intersection `c`. -/
theorem rest_union_comp : (β.connSet i)ᶜ ∪ withSphere h i = univ ∧ (β.connSet i)ᶜ ∩ withSphere h i = β.connSet (sphereIdx h) := by
  refine ⟨eq_univ_of_forall fun x => ?_, ?_⟩
  · by_cases hx : x ∈ β.connSet i
    exacts [Or.inr (Or.inl hx), Or.inl hx]
  · ext x
    constructor
    · rintro ⟨h1, h2 | h2⟩
      exacts [(h1 h2).elim, h2]
    · exact fun h2 => ⟨fun h1 => hi ((show β.dom.pieceOf x = i from h1).symm.trans h2), Or.inr h2⟩

theorem endsGood_iff_parts : EndsGood β ↔ EndsGood (comp h ht i) ∧ EndsGood (rest h ht i hi) := by
  have key : ∀ {W : Set β.dom.S} (hp : β.data.IsPart W 0 0) (z : (part hp).dom.S), (z ∈ (part hp).data.pos ↔ partIncl hp z ∈ β.data.pos) ∧ (z ∈ (part hp).data.neg ↔ partIncl hp z ∈ β.data.neg) := fun {W} hp z => by
    have hA := agree_part hp
    have hB : ∀ x x', ¬ β.data.IsIface x x' := (β.isBuilding.isFlat ht).not_isIface
    have hC : ∀ x x', ¬ (part hp).data.IsIface x x' := ((part hp).isBuilding.isFlat (Nat.sub_self _)).not_isIface
    rw [mem_pos_iff, mem_pos_iff, mem_neg_iff, mem_neg_iff, hA.pos, hA.neg]
    exact ⟨and_congr_right fun _ => ⟨fun _ _ => hB _ _, fun _ _ => hC _ _⟩, and_congr_right fun _ => ⟨fun _ _ => hB _ _, fun _ _ => hC _ _⟩⟩
  have key2 : ∀ {W : Set β.dom.S} (hp : β.data.IsPart W 0 0), EndsGood β → EndsGood (part hp) := fun {W} hp hg z hz => by
    obtain ⟨g, hg'⟩ := hg (partIncl hp z) (hz.imp ((key hp z).1).1 ((key hp z).2).1)
    exact ⟨g, ((agree_part hp).orbit z).trans hg'⟩
  refine ⟨fun hg => ⟨key2 _ hg, key2 _ hg⟩, fun ⟨h1, h2⟩ x hx => ?_⟩
  by_cases hxi : x ∈ β.connSet i
  · obtain ⟨z, rfl⟩ := (range_compIncl h ht i).superset (Or.inl hxi)
    obtain ⟨g, hg⟩ := h1 z (hx.imp ((key _ z).1).2 ((key _ z).2).2)
    exact ⟨g, by rw [← hg]; exact ((agree_part (isPart_withSphere h ht i)).orbit z).symm⟩
  · obtain ⟨z, rfl⟩ := (range_restIncl h ht i hi).superset hxi
    obtain ⟨g, hg⟩ := h2 z (hx.imp ((key _ z).1).2 ((key _ z).2).2)
    exact ⟨g, by rw [← hg]; exact ((agree_part (isPart_rest h ht i hi)).orbit z).symm⟩

end Cut

end Building

end SFT
