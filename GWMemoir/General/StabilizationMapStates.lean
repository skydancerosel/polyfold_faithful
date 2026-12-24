import Mathlib.Logic.Relation
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Set.Card
import Mathlib.Order.Preorder.Finite

/-!
# The order of the contractions: the combinatorial part

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, the discussion of the map
`forget` before Lemma 2.17.  If marked points are forgotten, the components which become unstable are
removed one after the other.  Here the contractions are described on a fixed set `S`: a *state* consists of
the union `U` of the components which are left, the nodal pairs and the labelled marked points.  To contract
`C ⊆ U` means to remove `C`, to join the partners of two nodal points of `C`, and to let the partner of a
nodal point of `C` take the place of a marked point of `C`.

## Main results

* `NodalState`, `NodalState.sp` (the special points), `NodalState.contract`.
* `NodalState.contract_comm`: the contractions of two disjoint sets with at most two special points each
  can be interchanged.
* `NodalState.Step`, **`NodalState.unique_of_steps`**: the final state does not depend on the order of the
  contractions.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function

namespace GWMemoir.General

variable {S L : Type}

/-- The union of the components, the nodal pairs and the labelled marked points. -/
@[ext] structure NodalState (S L : Type) where
  U : Set S
  N : Set (Sym2 S)
  P : L → Set S

namespace NodalState

/-- The special points. -/
def sp (s : NodalState S L) : Set S := (⋃ l, s.P l) ∪ {x | ∃ p ∈ s.N, x ∈ p}

/-- **The contraction of `C`.** -/
def contract (s : NodalState S L) (C : Set S) : NodalState S L where
  U := s.U \ C
  N := {p ∈ s.N | ∀ y ∈ p, y ∉ C} ∪
    {p | ∃ x₁ ∈ C, ∃ x₂ ∈ C, x₁ ≠ x₂ ∧ ∃ y₁ ∉ C, ∃ y₂ ∉ C, s(x₁, y₁) ∈ s.N ∧ s(x₂, y₂) ∈ s.N ∧ p = s(y₁, y₂)}
  P l := (s.P l \ C) ∪ {y | y ∉ C ∧ (∃ x ∈ C, s(x, y) ∈ s.N) ∧ (s.P l ∩ C).Nonempty}

/-- The conditions on the nodal pairs and the marked points. -/
structure Adm (s : NodalState S L) : Prop where
  finite : s.sp.Finite
  not_diag : ∀ a, s(a, a) ∉ s.N
  unique : ∀ a b c, s(a, b) ∈ s.N → s(a, c) ∈ s.N → b = c
  off : ∀ l a b, a ∈ s.P l → s(a, b) ∉ s.N

variable {s : NodalState S L} {C C' : Set S}

lemma mem_sp_of_marked {l : L} {a : S} (h : a ∈ s.P l) : a ∈ s.sp := Or.inl (mem_iUnion.2 ⟨l, h⟩)

lemma mem_sp_left {a b : S} (h : s(a, b) ∈ s.N) : a ∈ s.sp := Or.inr ⟨_, h, Sym2.mem_mk_left _ _⟩

lemma swap {a b : S} (h : s(a, b) ∈ s.N) : s(b, a) ∈ s.N := by rwa [Sym2.eq_swap]

lemma mem_sp {a : S} : a ∈ s.sp ↔ (∃ l, a ∈ s.P l) ∨ ∃ b, s(a, b) ∈ s.N := by
  constructor
  · rintro (h | ⟨p, hp, h⟩)
    · exact Or.inl (mem_iUnion.1 h)
    · obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.1 h; exact Or.inr ⟨b, hp⟩
  · rintro (⟨l, h⟩ | ⟨b, h⟩)
    exacts [mem_sp_of_marked h, mem_sp_left h]

lemma mem_contract_N {a b : S} : s(a, b) ∈ (s.contract C).N ↔ a ∉ C ∧ b ∉ C ∧
    (s(a, b) ∈ s.N ∨ ∃ x₁ ∈ C, ∃ x₂ ∈ C, x₁ ≠ x₂ ∧ s(x₁, a) ∈ s.N ∧ s(x₂, b) ∈ s.N) := by
  constructor
  · rintro (⟨h1, h2⟩ | ⟨x₁, h1, x₂, h2, hne, y₁, h3, y₂, h4, h5, h6, h7⟩)
    · exact ⟨h2 a (Sym2.mem_mk_left _ _), h2 b (Sym2.mem_mk_right _ _), Or.inl h1⟩
    · rcases Sym2.eq_iff.1 h7 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨h3, h4, Or.inr ⟨x₁, h1, x₂, h2, hne, h5, h6⟩⟩
      · exact ⟨h4, h3, Or.inr ⟨x₂, h2, x₁, h1, hne.symm, h6, h5⟩⟩
  · rintro ⟨ha, hb, h | ⟨x₁, h1, x₂, h2, hne, h5, h6⟩⟩
    · refine Or.inl ⟨h, fun y hy => ?_⟩
      rcases Sym2.mem_iff.1 hy with rfl | rfl <;> assumption
    · exact Or.inr ⟨x₁, h1, x₂, h2, hne, a, ha, b, hb, h5, h6, rfl⟩

lemma mem_contract_P {l : L} {a : S} : a ∈ (s.contract C).P l ↔ a ∉ C ∧
    (a ∈ s.P l ∨ ∃ x ∈ C, s(x, a) ∈ s.N ∧ ∃ r ∈ C, r ∈ s.P l) := by
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, ⟨x, h2, h3⟩, r, h4, h5⟩)
    exacts [⟨h2, Or.inl h1⟩, ⟨h1, Or.inr ⟨x, h2, h3, r, h5, h4⟩⟩]
  · rintro ⟨h1, h2 | ⟨x, h2, h3, r, h4, h5⟩⟩
    exacts [Or.inl ⟨h2, h1⟩, Or.inr ⟨h1, ⟨x, h2, h3⟩, r, h5, h4⟩]

/-- At most two special points on `C`. -/
def Few (s : NodalState S L) (C : Set S) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a ∈ s.sp → b ∈ s.sp → c ∈ s.sp → a ≠ b → a ≠ c → b = c

lemma few_of_ncard (h : s.sp.Finite) (hC : (s.sp ∩ C).ncard ≤ 2) : s.Few C := by
  intro a ha b hb c hc ha' hb' hc' hab hac
  by_contra hbc
  have h1 : ({a, b, c} : Set S) ⊆ s.sp ∩ C := by
    rintro x (rfl | rfl | rfl)
    exacts [⟨ha', ha⟩, ⟨hb', hb⟩, ⟨hc', hc⟩]
  have h2 := ncard_le_ncard h1 (h.subset inter_subset_left)
  rw [ncard_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩] at h2
  omega

lemma sp_contract_subset (s : NodalState S L) (C : Set S) : (s.contract C).sp ⊆ s.sp \ C := fun a ha => by
  rcases mem_sp.1 ha with ⟨l, h⟩ | ⟨b, h⟩
  · rw [mem_contract_P] at h
    rcases h with ⟨h1, h2 | ⟨x, -, h3, -⟩⟩
    exacts [⟨mem_sp_of_marked h2, h1⟩, ⟨mem_sp_left (swap h3), h1⟩]
  · rw [mem_contract_N] at h
    rcases h with ⟨h1, -, h2 | ⟨x, -, y, -, -, h3, -⟩⟩
    exacts [⟨mem_sp_left h2, h1⟩, ⟨mem_sp_left (swap h3), h1⟩]

lemma Few.contract (h : s.Few C') : (s.contract C).Few C' := fun a ha b hb c hc ha' hb' hc' =>
  h a ha b hb c hc (sp_contract_subset s C ha').1 (sp_contract_subset s C hb').1 (sp_contract_subset s C hc').1

lemma Adm.unique' (h : s.Adm) {a b c : S} (h1 : s(a, c) ∈ s.N) (h2 : s(b, c) ∈ s.N) : a = b :=
  h.unique c a b (swap h1) (swap h2)

/-- The conditions are preserved. -/
theorem Adm.contract (h : s.Adm) (hC : s.Few C) : (s.contract C).Adm where
  finite := h.finite.subset ((sp_contract_subset s C).trans sdiff_subset)
  not_diag a ha := by
    rw [mem_contract_N] at ha
    rcases ha with ⟨-, -, h1 | ⟨x, -, y, -, hne, h2, h3⟩⟩
    exacts [h.not_diag a h1, hne (h.unique' h2 h3)]
  unique a b c hb hc := by
    rw [mem_contract_N] at hb hc
    rcases hb with ⟨ha, hb, h1 | ⟨x, hx, y, hy, hne, h2, h3⟩⟩ <;>
      rcases hc with ⟨-, hc, h1' | ⟨x', hx', y', hy', hne', h2', h3'⟩⟩
    · exact h.unique a b c h1 h1'
    · exact absurd (h.unique a x' b (swap h2') h1 ▸ hx') hb
    · exact absurd (h.unique a x c (swap h2) h1' ▸ hx) hc
    · obtain rfl := h.unique' h2 h2'
      obtain rfl := hC x hx y hy y' hy' (mem_sp_left h2) (mem_sp_left h3) (mem_sp_left h3') hne hne'
      exact h.unique _ _ _ h3 h3'
  off l a b ha hb := by
    rw [mem_contract_N] at hb
    rw [mem_contract_P] at ha
    rcases ha with ⟨ha, h1 | ⟨x, hx, h2, r, hr, hrl⟩⟩ <;> rcases hb with ⟨-, hb, h3 | ⟨x₁, hx₁, x₂, hx₂, hne, h4, h5⟩⟩
    · exact h.off l a b h1 h3
    · exact h.off l a x₁ h1 (swap h4)
    · exact hb (h.unique a x b (swap h2) h3 ▸ hx)
    · obtain rfl := hC x₁ hx₁ x₂ hx₂ r hr (mem_sp_left h4) (mem_sp_left h5) (mem_sp_of_marked hrl) hne
        (fun e => h.off l r a hrl (e ▸ h4))
      exact h.off l _ _ hrl h5

private lemma comm_N (h : s.Adm) (hC : s.Few C) (hd : Disjoint C C') {a b : S}
    (hab : s(a, b) ∈ ((s.contract C).contract C').N) : s(a, b) ∈ ((s.contract C').contract C).N := by
  have hCC : ∀ x ∈ C, x ∉ C' := fun x hx hx' => disjoint_left.1 hd hx hx'
  have hCC' : ∀ x ∈ C', x ∉ C := fun x hx hx' => disjoint_left.1 hd hx' hx
  rw [mem_contract_N] at hab
  obtain ⟨ha', hb', hab⟩ := hab
  rcases hab with hab | ⟨x, hx, y, hy, hne, hxa, hyb⟩
  · rw [mem_contract_N] at hab
    obtain ⟨ha, hb, hab | ⟨u, hu, v, hv, huv, hua, hvb⟩⟩ := hab
    · exact mem_contract_N.2 ⟨ha, hb, Or.inl (mem_contract_N.2 ⟨ha', hb', Or.inl hab⟩)⟩
    · exact mem_contract_N.2 ⟨ha, hb, Or.inr ⟨u, hu, v, hv, huv,
        mem_contract_N.2 ⟨hCC u hu, ha', Or.inl hua⟩, mem_contract_N.2 ⟨hCC v hv, hb', Or.inl hvb⟩⟩⟩
  · rw [mem_contract_N] at hxa hyb
    obtain ⟨-, ha, hxa⟩ := hxa
    obtain ⟨-, hb, hyb⟩ := hyb
    refine mem_contract_N.2 ⟨ha, hb, ?_⟩
    rcases hxa with hxa | ⟨u₁, hu₁, u₂, hu₂, hu, h1, h2⟩ <;> rcases hyb with hyb | ⟨w₁, hw₁, w₂, hw₂, hw, h3, h4⟩
    · exact Or.inl (mem_contract_N.2 ⟨ha', hb', Or.inr ⟨x, hx, y, hy, hne, hxa, hyb⟩⟩)
    · -- `a` through `x, y`, then `w₁, w₂`
      refine Or.inr ⟨w₁, hw₁, w₂, hw₂, hw, ?_, mem_contract_N.2 ⟨hCC _ hw₂, hb', Or.inl h4⟩⟩
      exact mem_contract_N.2 ⟨hCC _ hw₁, ha', Or.inr ⟨y, hy, x, hx, hne.symm, swap h3, hxa⟩⟩
    · refine Or.inr ⟨u₂, hu₂, u₁, hu₁, hu.symm, mem_contract_N.2 ⟨hCC _ hu₂, ha', Or.inl h2⟩, ?_⟩
      exact mem_contract_N.2 ⟨hCC _ hu₁, hb', Or.inr ⟨x, hx, y, hy, hne, swap h1, hyb⟩⟩
    · exfalso
      have e1 : u₁ ≠ w₁ := fun e => hne (h.unique u₁ x y h1 (e ▸ h3))
      have e2 : u₂ = w₁ := hC u₁ hu₁ u₂ hu₂ w₁ hw₁ (mem_sp_left h1) (mem_sp_left h2) (mem_sp_left h3) hu e1
      exact ha' (h.unique u₂ a y h2 (e2 ▸ h3) ▸ hy)

private lemma comm_P (h : s.Adm) (hC : s.Few C) (hd : Disjoint C C') {l : L} {a : S}
    (ha : a ∈ ((s.contract C).contract C').P l) : a ∈ ((s.contract C').contract C).P l := by
  have hCC : ∀ x ∈ C, x ∉ C' := fun x hx hx' => disjoint_left.1 hd hx hx'
  rw [mem_contract_P] at ha
  obtain ⟨ha', ha⟩ := ha
  rcases ha with ha | ⟨x, hx, hxa, q, hq, hql⟩
  · rw [mem_contract_P] at ha
    obtain ⟨haC, ha | ⟨u, hu, hua, r, hr, hrl⟩⟩ := ha
    · exact mem_contract_P.2 ⟨haC, Or.inl (mem_contract_P.2 ⟨ha', Or.inl ha⟩)⟩
    · exact mem_contract_P.2 ⟨haC, Or.inr ⟨u, hu, mem_contract_N.2 ⟨hCC u hu, ha', Or.inl hua⟩, r, hr,
        mem_contract_P.2 ⟨hCC r hr, Or.inl hrl⟩⟩⟩
  · rw [mem_contract_N] at hxa
    rw [mem_contract_P] at hql
    obtain ⟨-, haC, hxa⟩ := hxa
    obtain ⟨-, hql⟩ := hql
    refine mem_contract_P.2 ⟨haC, ?_⟩
    rcases hxa with hxa | ⟨u₁, hu₁, u₂, hu₂, hu, h1, h2⟩ <;> rcases hql with hql | ⟨u, hu', huq, r, hr, hrl⟩
    · exact Or.inl (mem_contract_P.2 ⟨ha', Or.inr ⟨x, hx, hxa, q, hq, hql⟩⟩)
    · have hne : q ≠ x := fun e => haC (h.unique x u a (swap (e ▸ huq)) hxa ▸ hu')
      exact Or.inr ⟨u, hu', mem_contract_N.2 ⟨hCC u hu', ha', Or.inr ⟨q, hq, x, hx, hne, swap huq, hxa⟩⟩, r, hr,
        mem_contract_P.2 ⟨hCC r hr, Or.inl hrl⟩⟩
    · exact Or.inr ⟨u₂, hu₂, mem_contract_N.2 ⟨hCC _ hu₂, ha', Or.inl h2⟩, u₁, hu₁,
        mem_contract_P.2 ⟨hCC _ hu₁, Or.inr ⟨x, hx, swap h1, q, hq, hql⟩⟩⟩
    · exfalso
      obtain rfl := hC u₁ hu₁ u₂ hu₂ r hr (mem_sp_left h1) (mem_sp_left h2) (mem_sp_of_marked hrl) hu
        (fun e => h.off l r x hrl (e ▸ h1))
      exact h.off l _ _ hrl h2

/-- **Contractions of disjoint sets can be interchanged.** -/
theorem contract_comm (h : s.Adm) (hC : s.Few C) (hC' : s.Few C') (hd : Disjoint C C') :
    (s.contract C).contract C' = (s.contract C').contract C := by
  ext x
  · change (x ∈ s.U ∧ x ∉ C) ∧ x ∉ C' ↔ (x ∈ s.U ∧ x ∉ C') ∧ x ∉ C
    tauto
  · induction x with
    | h a b => exact ⟨comm_N h hC hd, comm_N h hC' hd.symm⟩
  · exact ⟨comm_P h hC hd, comm_P h hC' hd.symm⟩

/-! ## Steps -/

variable (𝒞 : Set (Set S))

/-- **A step**: the contraction of a member of `𝒞` with at most two special points. -/
def Step (s t : NodalState S L) : Prop :=
  s.Adm ∧ ∃ C ∈ 𝒞, C ⊆ s.U ∧ (s.sp ∩ C).ncard ≤ 2 ∧ t = s.contract C

variable {𝒞}

/-- **The final state does not depend on the order of the contractions.** -/
theorem unique_of_steps (hd : 𝒞.PairwiseDisjoint id) {t t' : NodalState S L}
    (h : Relation.ReflTransGen (Step 𝒞) s t) (h' : Relation.ReflTransGen (Step 𝒞) s t')
    (ht : ∀ u, ¬ Step 𝒞 t u) (ht' : ∀ u, ¬ Step 𝒞 t' u) : t = t' := by
  have key : ∀ a b c : NodalState S L, Step 𝒞 a b → Step 𝒞 a c →
      ∃ d, Relation.ReflGen (Step 𝒞) b d ∧ Relation.ReflTransGen (Step 𝒞) c d := by
    rintro a _ _ ⟨ha, C, hC, hCU, hCn, rfl⟩ ⟨-, C', hC', hCU', hCn', rfl⟩
    by_cases e : C = C'
    · subst e; exact ⟨_, .refl, .refl⟩
    have hdis : Disjoint C C' := hd hC hC' e
    have f := few_of_ncard ha.finite hCn
    have f' := few_of_ncard ha.finite hCn'
    have hle : ∀ D D' : Set S, (a.sp ∩ D').ncard ≤ 2 → ((a.contract D).sp ∩ D').ncard ≤ 2 := fun D D' h =>
      (ncard_le_ncard (inter_subset_inter_left _ ((sp_contract_subset a D).trans sdiff_subset))
        (ha.finite.subset inter_subset_left)).trans h
    refine ⟨(a.contract C).contract C', .single ⟨ha.contract f, C', hC', fun x hx =>
      ⟨hCU' hx, fun hx' => disjoint_left.1 hdis hx' hx⟩, hle _ _ hCn', rfl⟩, .single ⟨ha.contract f', C, hC, fun x hx =>
      ⟨hCU hx, fun hx' => disjoint_left.1 hdis hx hx'⟩, hle _ _ hCn, contract_comm ha f f' hdis⟩⟩
  obtain ⟨d, h1, h2⟩ := Relation.church_rosser key h h'
  have e : ∀ {t : NodalState S L}, (∀ u, ¬ Step 𝒞 t u) → Relation.ReflTransGen (Step 𝒞) t d → t = d := by
    intro t ht h1
    rcases Relation.ReflTransGen.cases_head h1 with h | ⟨u, h, -⟩
    exacts [h, absurd h (ht u)]
  rw [e ht h1, e ht' h2]

end NodalState

end GWMemoir.General
