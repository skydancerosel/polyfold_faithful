import GWMemoir.General.StabilizationMap

/-!
# Removing trivial cylinders, 9: the contraction of several components

Source: Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, 2.1 (stabilization); Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6.

A state is a set of components with nodal pairs and marked points (`NodalState`). If a finite set `𝒟` of components with at most two special points each is contracted, one component after the other, then the result has a description which does not depend on the
order: two points off `𝒟` form a nodal pair if they are joined by a chain of nodal pairs and components in `𝒟`, and a point off `𝒟` is marked if such a chain joins it to a marked point.

* `DropRel N 𝒟`: the equivalence relation of the chains.
* `dropRel_contract`, `exists_mark_contract`: one contraction.
* **`NodalState.exists_steps`**: all contractions.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Relation
open GWMemoir GWMemoir.General GWMemoir.General.NodalState

noncomputable section

namespace SFT

variable {S L : Type}

/-- One link of a chain: a nodal pair, or two points of one component in `𝒟`. -/
def DropEdge (N : Set (Sym2 S)) (𝒟 : Set (Set S)) (x y : S) : Prop := s(x, y) ∈ N ∨ ∃ C ∈ 𝒟, x ∈ C ∧ y ∈ C

/-- **Two points are joined by a chain** of nodal pairs and components in `𝒟`. -/
def DropRel (N : Set (Sym2 S)) (𝒟 : Set (Set S)) : S → S → Prop := EqvGen (DropEdge N 𝒟)

namespace DropRel

variable {N : Set (Sym2 S)} {𝒟 : Set (Set S)} {x y z : S}

theorem refl (x : S) : DropRel N 𝒟 x x := EqvGen.refl x

theorem symm (h : DropRel N 𝒟 x y) : DropRel N 𝒟 y x := EqvGen.symm _ _ h

theorem trans (h : DropRel N 𝒟 x y) (h' : DropRel N 𝒟 y z) : DropRel N 𝒟 x z := EqvGen.trans _ _ _ h h'

theorem node (h : s(x, y) ∈ N) : DropRel N 𝒟 x y := EqvGen.rel _ _ (Or.inl h)

theorem comp {C : Set S} (hC : C ∈ 𝒟) (hx : x ∈ C) (hy : y ∈ C) : DropRel N 𝒟 x y := EqvGen.rel _ _ (Or.inr ⟨C, hC, hx, hy⟩)

/-- A set which contains with a point all points joined to it by one link contains the whole class. -/
theorem mem_of_closed {K : Set S} (hK : ∀ x ∈ K, ∀ y, DropEdge N 𝒟 x y → y ∈ K) (h : DropRel N 𝒟 x y) (hx : x ∈ K) : y ∈ K := by
  have hs : ∀ x y, DropEdge N 𝒟 x y → DropEdge N 𝒟 y x := fun x y h => h.imp (fun h => by rwa [Sym2.eq_swap]) fun ⟨C, hC, h1, h2⟩ => ⟨C, hC, h2, h1⟩
  have key : ∀ x y, DropRel N 𝒟 x y → (x ∈ K ↔ y ∈ K) := fun x y h => by
    induction h with
    | rel x y h => exact ⟨fun hx => hK x hx y h, fun hy => hK y hy x (hs x y h)⟩
    | refl x => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  exact (key x y h).1 hx

end DropRel

variable {s : NodalState S L} {C : Set S} {𝒟 : Set (Set S)}

/-- Chains after the contraction of `C` are chains. -/
theorem dropRel_of_contract {a b : S} (h : DropRel (s.contract C).N 𝒟 a b) : DropRel s.N (insert C 𝒟) a b := by
  induction h with
  | rel x y h =>
    rcases h with h | ⟨D, hD, hx, hy⟩
    · rcases (mem_contract_N.1 h).2.2 with h | ⟨x₁, h1, x₂, h2, -, h3, h4⟩
      · exact .node h
      · exact ((DropRel.node h3).symm.trans (.comp (mem_insert _ _) h1 h2)).trans (.node h4)
    · exact .comp (mem_insert_of_mem _ hD) hx hy
  | refl x => exact .refl x
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

/-- After the contraction of `C` no chain begins on `C`. -/
theorem dropRel_contract_mem (hd : ∀ D ∈ 𝒟, Disjoint C D) {a b : S} (h : DropRel (s.contract C).N 𝒟 a b) (ha : a ∈ C) : b = a := by
  refine h.mem_of_closed (K := {a}) ?_ rfl
  rintro x rfl y (h1 | ⟨D, hD, hx, -⟩)
  · exact absurd ha (mem_contract_N.1 h1).1
  · exact absurd hx (disjoint_left.1 (hd D hD) ha)

/-- **One contraction**: the class of a point of `C` is that of the points which are joined to `C` by a nodal pair. -/
theorem exists_class (hs : s.Adm) (hd : ∀ D ∈ 𝒟, Disjoint C D) (hC : C.Nonempty) : ∃ g : S → Quot (DropEdge (s.contract C).N 𝒟), (∀ x ∉ C, g x = Quot.mk _ x) ∧
    (∀ x y, DropRel s.N (insert C 𝒟) x y → g x = g y) ∧ ∀ a ∉ C, ∀ r ∈ C, g a = g r → ∃ x ∈ C, ∃ b ∉ C, s(x, b) ∈ s.N ∧ DropRel (s.contract C).N 𝒟 a b := by
  classical
  obtain ⟨x₀, hx₀⟩ := hC
  have hw : ∀ x ∈ C, ∀ a ∉ C, ∀ x' ∈ C, ∀ a' ∉ C, s(x, a) ∈ s.N → s(x', a') ∈ s.N → DropRel (s.contract C).N 𝒟 a a' := fun x hx a ha x' hx' a' ha' h h' => by
    by_cases e : x = x'
    · subst e; rw [hs.unique _ _ _ h h']; exact .refl _
    · exact .node (mem_contract_N.2 ⟨ha, ha', Or.inr ⟨x, hx, x', hx', e, h, h'⟩⟩)
  let c₀ : Quot (DropEdge (s.contract C).N 𝒟) := if h : ∃ a, a ∉ C ∧ ∃ x ∈ C, s(x, a) ∈ s.N then Quot.mk _ h.choose else Quot.mk _ x₀
  have hc₀ : ∀ x ∈ C, ∀ a ∉ C, s(x, a) ∈ s.N → c₀ = Quot.mk _ a := fun x hx a ha h => by
    have h1 : ∃ a, a ∉ C ∧ ∃ x ∈ C, s(x, a) ∈ s.N := ⟨a, ha, x, hx, h⟩
    obtain ⟨h2, x', hx', h3⟩ := h1.choose_spec
    exact (dif_pos h1).trans (Quot.eqvGen_sound (hw x' hx' _ h2 x hx a ha h3 h))
  let g : S → Quot (DropEdge (s.contract C).N 𝒟) := fun x => if x ∈ C then c₀ else Quot.mk _ x
  have g1 : ∀ x ∈ C, g x = c₀ := fun x hx => if_pos hx
  have g2 : ∀ x ∉ C, g x = Quot.mk _ x := fun x hx => if_neg hx
  refine ⟨g, g2, fun x y h => ?_, fun a ha r hr h => ?_⟩
  · induction h with
    | rel x y h =>
      rcases h with h | ⟨D, hD, hx, hy⟩
      · by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
        · rw [g1 x hx, g1 y hy]
        · rw [g1 x hx, g2 y hy, hc₀ x hx y hy h]
        · rw [g1 y hy, g2 x hx, hc₀ y hy x hx (swap h)]
        · rw [g2 x hx, g2 y hy]
          exact Quot.sound (Or.inl (mem_contract_N.2 ⟨hx, hy, Or.inl h⟩))
      · rcases hD with rfl | hD
        · rw [g1 x hx, g1 y hy]
        · rw [g2 x fun h => disjoint_left.1 (hd D hD) h hx, g2 y fun h => disjoint_left.1 (hd D hD) h hy]
          exact Quot.sound (Or.inr ⟨D, hD, hx, hy⟩)
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  · rw [g2 a ha, g1 r hr] at h
    by_cases h1 : ∃ a, a ∉ C ∧ ∃ x ∈ C, s(x, a) ∈ s.N
    · obtain ⟨b, hb, x, hx, h2⟩ := h1
      exact ⟨x, hx, b, hb, h2, Quot.eqvGen_exact (h.trans (hc₀ x hx b hb h2))⟩
    · have h2 : DropRel (s.contract C).N 𝒟 x₀ a := (Quot.eqvGen_exact (h.trans (dif_neg h1))).symm
      exact absurd (dropRel_contract_mem hd h2 hx₀ ▸ hx₀) ha

theorem dropRel_contract (hs : s.Adm) (hd : ∀ D ∈ 𝒟, Disjoint C D) (hC : C.Nonempty) {a b : S} (ha : a ∉ C) (hb : b ∉ C) : DropRel (s.contract C).N 𝒟 a b ↔ DropRel s.N (insert C 𝒟) a b := by
  refine ⟨dropRel_of_contract, fun h => ?_⟩
  obtain ⟨g, h1, h2, -⟩ := exists_class hs hd hC
  have h3 := h2 a b h
  rw [h1 a ha, h1 b hb] at h3
  exact Quot.eqvGen_exact h3

theorem exists_mark_contract (hs : s.Adm) (hd : ∀ D ∈ 𝒟, Disjoint C D) (hC : C.Nonempty) {a : S} (ha : a ∉ C) (l : L) :
    (∃ r ∈ (s.contract C).P l, DropRel (s.contract C).N 𝒟 a r) ↔ ∃ r ∈ s.P l, DropRel s.N (insert C 𝒟) a r := by
  constructor
  · rintro ⟨r, hr, h⟩
    have h := dropRel_of_contract h
    rcases (mem_contract_P.1 hr).2 with h1 | ⟨x, hx, h1, r', hr', h2⟩
    · exact ⟨r, h1, h⟩
    · exact ⟨r', h2, h.trans ((DropRel.node h1).symm.trans (.comp (mem_insert _ _) hx hr'))⟩
  · rintro ⟨r, hr, h⟩
    by_cases hrC : r ∈ C
    · obtain ⟨g, -, h2, h3⟩ := exists_class hs hd hC
      obtain ⟨x, hx, b, hb, h4, h5⟩ := h3 a ha r hrC (h2 a r h)
      exact ⟨b, mem_contract_P.2 ⟨hb, Or.inr ⟨x, hx, h4, r, hrC, hr⟩⟩, h5⟩
    · exact ⟨r, mem_contract_P.2 ⟨hrC, Or.inl hr⟩, (dropRel_contract hs hd hC ha hrC).2 h⟩

/-- **The contraction of several components.** -/
theorem exists_steps {𝒞 : Set (Set S)} (𝒟 : Finset (Set S)) : ∀ {s : NodalState S L}, s.Adm → (∀ C ∈ 𝒟, C ∈ 𝒞 ∧ C.Nonempty ∧ C ⊆ s.U ∧ (s.sp ∩ C).ncard ≤ 2) → (𝒟 : Set (Set S)).PairwiseDisjoint id →
    ∃ t : NodalState S L, ReflTransGen (Step 𝒞) s t ∧ t.Adm ∧ t.sp ⊆ s.sp ∧ t.U = s.U \ ⋃₀ (𝒟 : Set (Set S)) ∧ (∀ a b, s(a, b) ∈ t.N ↔ a ∉ ⋃₀ (𝒟 : Set (Set S)) ∧ b ∉ ⋃₀ (𝒟 : Set (Set S)) ∧ a ≠ b ∧ DropRel s.N 𝒟 a b) ∧
      ∀ l a, a ∈ t.P l ↔ a ∉ ⋃₀ (𝒟 : Set (Set S)) ∧ ∃ r ∈ s.P l, DropRel s.N 𝒟 a r := by
  classical
  induction 𝒟 using Finset.induction_on with
  | empty =>
    intro s hs _ _
    have h1 : ∀ a b, DropRel s.N ((∅ : Finset (Set S)) : Set (Set S)) a b → b = a ∨ s(a, b) ∈ s.N := fun a b h => by
      refine h.mem_of_closed (K := {x | x = a ∨ s(a, x) ∈ s.N}) ?_ (Or.inl rfl)
      rintro x (rfl | hx) y (h1 | ⟨D, hD, -⟩)
      · exact Or.inr h1
      · simp at hD
      · exact Or.inl (hs.unique _ _ _ h1 (swap hx))
      · simp at hD
    refine ⟨s, .refl, hs, Subset.rfl, by simp, fun a b => ⟨fun h => ⟨by simp, by simp, ?_, .node h⟩, fun h => (h1 a b h.2.2.2).resolve_left h.2.2.1.symm⟩, fun l a => ⟨fun h => ⟨by simp, a, h, .refl a⟩, fun ⟨_, r, hr, h⟩ => ?_⟩⟩
    · rintro rfl; exact hs.not_diag a h
    · rcases h1 a r h with rfl | h
      · exact hr
      · exact absurd (swap h) (hs.off l r a hr)
  | insert C 𝒟 hC ih =>
    intro s hs h1 hd
    obtain ⟨hC1, hC2, hC3, hC4⟩ := h1 C (Finset.mem_insert_self _ _)
    rw [Finset.coe_insert] at hd ⊢
    have hd' : ∀ D ∈ (𝒟 : Set (Set S)), Disjoint C D := fun D hD => hd (mem_insert _ _) (mem_insert_of_mem _ hD) fun e => hC (e ▸ hD)
    have hs' := hs.contract (few_of_ncard hs.finite hC4)
    obtain ⟨t, t1, t2, t3, t4, t5, t6⟩ := ih (s := s.contract C) hs' (fun D hD => by
      obtain ⟨a1, a2, a3, a4⟩ := h1 D (Finset.mem_insert_of_mem hD)
      refine ⟨a1, a2, fun x hx => ⟨a3 hx, fun h => disjoint_left.1 (hd' D hD) h hx⟩, (ncard_le_ncard ?_ (hs.finite.subset inter_subset_left)).trans a4⟩
      exact fun x hx => ⟨(sp_contract_subset s C hx.1).1, hx.2⟩) (hd.subset (subset_insert _ _))
    have hn : ∀ a, a ∉ ⋃₀ (insert C (𝒟 : Set (Set S))) ↔ a ∉ C ∧ a ∉ ⋃₀ (𝒟 : Set (Set S)) := fun a => by rw [sUnion_insert, mem_union, not_or]
    refine ⟨t, .head ⟨hs, C, hC1, hC3, hC4, rfl⟩ t1, t2, fun x hx => (sp_contract_subset s C (t3 hx)).1, ?_, fun a b => ?_, fun l a => ?_⟩
    · rw [t4, sUnion_insert]; exact sdiff_sdiff
    · rw [t5, hn, hn]
      constructor
      · rintro ⟨a1, a2, a3, a4⟩
        have b1 : a ∉ C := fun h => a3 (dropRel_contract_mem hd' a4 h).symm
        have b2 : b ∉ C := fun h => a3 (dropRel_contract_mem hd' a4.symm h)
        exact ⟨⟨b1, a1⟩, ⟨b2, a2⟩, a3, dropRel_of_contract a4⟩
      · rintro ⟨⟨b1, a1⟩, ⟨b2, a2⟩, a3, a4⟩
        exact ⟨a1, a2, a3, (dropRel_contract hs hd' hC2 b1 b2).2 a4⟩
    · rw [t6, hn]
      constructor
      · rintro ⟨a1, r, hr, a2⟩
        have b1 : a ∉ C := fun h => (mem_contract_P.1 hr).1 (dropRel_contract_mem hd' a2 h ▸ h)
        exact ⟨⟨b1, a1⟩, (exists_mark_contract hs hd' hC2 b1 l).1 ⟨r, hr, a2⟩⟩
      · rintro ⟨⟨b1, a1⟩, h⟩
        exact ⟨a1, (exists_mark_contract hs hd' hC2 b1 l).2 h⟩

end SFT
