import SFT.Orientation.JoinDeco
import SFT.Hamiltonian.CylinderWords
import SFT.Orientation.CylinderClause
import SFT.Orientation.CentreOr
import SFT.Orientation.DecoSign

/-!
# The words of the floors of a joined building

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 15.

`Building.faceSign_eq_cylinders` computes `faceSign` with words in formal letters: the ends of `v` and `u`, and for every end which is not matched the two ends of a trivial cylinder. Here the letters become the punctures of a building `β` with an isomorphism from `join v u M`.

* **`Building.IsLetters`**: the map `φ` of the letters. An end of `v` or `u` goes to its image; for an end `x` of `v` which is not matched `φ (ifc x)` is the puncture at the interface which belongs to `x` and `φ (fre x)` the free end of the same cylinder; in the same way for `u`.
* **`Building.IsJoinDeco.exists_letters`**: there is such a map for which the free ends of the decoration `e` of `β` are the last part of the word of the glued surface, in the same order.
* `Building.IsLetters.mem_upp`, `Building.IsLetters.mem_low`, `Building.IsLetters.nodup`: the word of each floor contains all punctures of this floor, each of them once. `Building.IsLetters.exists_list_upp`, `Building.IsLetters.exists_list_low` give the words as lists in any type which indexes the punctures of the floor.
* `Building.IsLetters.exists_split_upp`, `Building.IsLetters.exists_split_low`: the words with the cylinders split off, as (ends of the curve, pairs of the ends of the cylinders), if `u` or `v` has no trivial cylinders.
* `Building.IsLetters.exists_ifaceList`: the first part of the word of the glued surface consists of the interface pairs.
* **`Building.IsLetters.faceSign_eq`**: `faceSign` is the product of the three Koszul signs for the words of the punctures of `β`; **`Building.IsLetters.neg_one_pow`**: the same for exponents `m`, `k_u`, `k_v` and lists of punctures of the floors.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open CylEnd NodedSurface

/-! ## 1. Words -/

namespace Weyl

open List

variable {S L Γ : Type*} (π : L → ZMod 2)

/-- The exponent for lists of indices is the one for the letters. -/
theorem koszulExp_lift {pt : Γ → L} (hi : Injective pt) {ϖ : Γ → ZMod 2} (hϖ : ∀ x, ϖ x = π (pt x)) {l l' : List Γ} {a b : List L} (h : l.map pt = a) (h' : l'.map pt = b) (hp : a.Perm b) (hn : a.Nodup) : koszulExp ϖ l l' = koszulExp π a b := by
  subst h h'
  rw [koszulExp_map π pt ((List.map_perm_map_iff hi).1 hp) hn, funext hϖ]

theorem cyl_perm (A C : List (CylLetter S)) (p q : S → CylLetter S) (s : List S) : (A ++ s.map p ++ C ++ s.map q).Perm (A ++ C ++ s.flatMap fun x => [p x, q x]) := by
  have h1 : (s.map p ++ s.map q).Perm (s.flatMap fun x => [p x, q x]) := by
    have := map_append_flatMap_perm s p fun x => [q x]
    simpa [← map_eq_flatMap] using this
  refine Perm.trans ?_ (h1.append_left _)
  simp only [append_assoc]
  refine Perm.append_left _ ?_
  rw [← append_assoc, ← append_assoc]
  exact perm_append_comm.append_right _

end Weyl

namespace BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {X : NodedSurface} {B : BuildingData H X}

theorem not_isIface_of_floor (h : ∀ x, B.floor x = 0) (z z' : X.S) : ¬ B.IsIface z z' := fun h' => by
  have := h'.2
  rw [h, h] at this
  omega

theorem mem_punct_of_floor (h : ∀ x, B.floor x = 0) {x : X.S} : x ∈ B.punct ↔ x ∈ B.pos ∨ x ∈ B.neg :=
  or_congr ⟨fun h' => h'.resolve_right fun ⟨_, h1⟩ => not_isIface_of_floor h _ _ h1, Or.inl⟩ ⟨fun h' => h'.resolve_right fun ⟨_, h1⟩ => not_isIface_of_floor h _ _ h1, Or.inl⟩

end BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

namespace Building

open Weyl

variable {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} {bp : orbits H → Q}
  {v u β : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u}
  {f : Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) β} {d : Deco bp v} {d' : Deco bp u} {e : Deco bp β} {φ : CylLetter (v.dom.S ⊕ u.dom.S) → β.dom.S}

/-! ## 2. The letters are punctures -/

variable (f d d' φ) in
/-- **The map of the letters to the punctures of the joined building.** -/
structure IsLetters : Prop where
  /-- The ends of `v`. -/
  low : ∀ x, φ (own (Sum.inl x)) = f.φ.φ (joinLow hv hu M x)
  /-- The ends of `u`. -/
  upp : ∀ y, φ (own (Sum.inr y)) = f.φ.φ (joinUpp hv hu M y)
  /-- The cylinder of the upper floor at an end of `v` which is not matched. -/
  cylU : ∀ x ∈ freePos M d, β.data.IsCylPair (φ (ifc (Sum.inl x))) (φ (fre (Sum.inl x))) ∧ β.data.IsIface (f.φ.φ (joinLow hv hu M x)) (φ (ifc (Sum.inl x)))
  /-- The cylinder of the lower floor at an end of `u` which is not matched. -/
  cylL : ∀ y ∈ freeNeg M d', β.data.IsCylPair (φ (fre (Sum.inr y))) (φ (ifc (Sum.inr y))) ∧ β.data.IsIface (φ (ifc (Sum.inr y))) (f.φ.φ (joinUpp hv hu M y))

variable (M d d') in
/-- The free ends in the word of the glued surface: `P_u P̂ Ň N_v`. -/
def freeWord : List (CylLetter (v.dom.S ⊕ u.dom.S)) := (d'.P.map Sum.inr).map own ++ ((freePos M d).map Sum.inl).map fre ++ ((freeNeg M d').map Sum.inr).map fre ++ (d.N.map Sum.inl).map own

variable (M d d') in
/-- The interface in the word of the glued surface: the pairs, the end of the upper floor first. -/
def ifaceWord : List (CylLetter (v.dom.S ⊕ u.dom.S)) :=
  (pairList M d).map own ++ (((freePos M d).map Sum.inl).flatMap (fun x => [ifc x, own x]) ++ ((freeNeg M d').map Sum.inr).flatMap (fun y => [own y, ifc y]))

theorem faceWord_eq : faceWord M d d' = ifaceWord M d d' ++ freeWord M d d' := rfl

/-- **The letters exist**, and the free ends of the decoration of the joined building are the free ends in the word of the glued surface, in the same order. -/
theorem IsJoinDeco.exists_letters (h : IsJoinDeco f d d' e) : ∃ φ, IsLetters f d d' φ ∧ (freeWord M d d').map φ = e.ends := by
  classical
  obtain ⟨b, h1, h2⟩ := h.N_eq
  obtain ⟨c, k1, k2⟩ := h.P_eq
  choose! p hp using h2
  choose! q hq using k2
  let φ : CylLetter (v.dom.S ⊕ u.dom.S) → β.dom.S := Sum.elim (Sum.elim (fun x => f.φ.φ (joinLow hv hu M x)) fun y => f.φ.φ (joinUpp hv hu M y))
    fun z => Sum.elim (fun x => if z.2 then c x else q x) (fun y => if z.2 then b y else p y) z.1
  refine ⟨φ, ⟨fun _ => rfl, fun _ => rfl, fun x hx => hq x hx, fun y hy => hp y hy⟩, ?_⟩
  rw [Deco.ends, h1, k1, freeWord]
  simp only [List.map_append, List.map_map, List.append_assoc]
  rfl

/-- The cylinder of the upper floor at an end of `v`. -/
theorem IsLetters.exists_uppCylPt (h : IsLetters f d d' φ) {x : v.dom.S} (hx : x ∈ freePos M d) : ∃ (h' : x ∈ v.data.pos) (s : M.UppS), (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).e (oldP ⟨x, h'⟩) = cylN s ∧
    φ (ifc (Sum.inl x)) = f.φ.φ (uppCylPt hv hu M s pI) ∧ φ (fre (Sum.inl x)) = f.φ.φ (uppCylPt hv hu M s p0) := by
  classical
  obtain ⟨h1, h2⟩ := h.cylU x hx
  have h3 := List.mem_filter.1 hx
  have h4 : (⟨x, (d.memP x).1 h3.1⟩ : v.data.pos) ∉ M.dom := fun hz => (of_decide_eq_true h3.2) ⟨_, hz⟩ rfl
  obtain ⟨s, hs⟩ := (isCore_coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).e_free _ h4
  have hi := isIface_join_e hv hu M (oldP ⟨x, (d.memP x).1 h3.1⟩)
  rw [hs] at hi
  have e1 : φ (ifc (Sum.inl x)) = f.φ.φ (uppCylPt hv hu M s pI) := h2.eq_right ((f.iface_iff _ _).2 hi)
  refine ⟨_, s, hs, e1, ?_⟩
  rw [e1] at h1
  exact h1.unique_right β.isBuilding ((f.isCylPair_iff _ _).2 (isCylPair_uppCylPt hv hu M s))

/-- The cylinder of the lower floor at an end of `u`. -/
theorem IsLetters.exists_lowCylPt (h : IsLetters f d d' φ) {y : u.dom.S} (hy : y ∈ freeNeg M d') : ∃ (h' : y ∈ u.data.neg) (s : M.LowS), (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).e (cylP s) = oldN ⟨y, h'⟩ ∧
    φ (ifc (Sum.inr y)) = f.φ.φ (lowCylPt hv hu M s p0) ∧ φ (fre (Sum.inr y)) = f.φ.φ (lowCylPt hv hu M s pI) := by
  classical
  obtain ⟨h1, h2⟩ := h.cylL y hy
  have h3 := List.mem_filter.1 hy
  have h4 : (⟨y, (d'.memN y).1 h3.1⟩ : u.data.neg) ∉ range M.e := fun ⟨z, hz⟩ => (of_decide_eq_true h3.2) z (congrArg Subtype.val hz)
  obtain ⟨s, hs⟩ := (isCore_coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).exists_cylP h4
  have hi := isIface_join_e hv hu M (cylP s)
  rw [hs] at hi
  have e1 : φ (ifc (Sum.inr y)) = f.φ.φ (lowCylPt hv hu M s p0) := h2.eq_left ((f.iface_iff _ _).2 hi)
  refine ⟨_, s, hs, e1, ?_⟩
  rw [e1] at h1
  exact h1.unique_left β.isBuilding ((f.isCylPair_iff _ _).2 (isCylPair_lowCylPt hv hu M s))

theorem mem_uppWord {z : CylLetter (v.dom.S ⊕ u.dom.S)} : z ∈ uppWord M d d' ↔ (∃ y, (y ∈ u.data.pos ∨ y ∈ u.data.neg) ∧ z = own (Sum.inr y)) ∨ ∃ x ∈ freePos M d, z = fre (Sum.inl x) ∨ z = ifc (Sum.inl x) := by
  simp only [uppWord, List.mem_append, List.mem_map, exists_exists_and_eq_and, d'.memP, d'.memN]
  constructor
  · rintro (((⟨y, h, rfl⟩ | ⟨x, h, rfl⟩) | ⟨y, h, rfl⟩) | ⟨x, h, rfl⟩)
    exacts [Or.inl ⟨y, Or.inl h, rfl⟩, Or.inr ⟨x, h, Or.inl rfl⟩, Or.inl ⟨y, Or.inr h, rfl⟩, Or.inr ⟨x, h, Or.inr rfl⟩]
  · rintro (⟨y, h | h, rfl⟩ | ⟨x, h, rfl | rfl⟩)
    exacts [Or.inl (Or.inl (Or.inl ⟨y, h, rfl⟩)), Or.inl (Or.inr ⟨y, h, rfl⟩), Or.inl (Or.inl (Or.inr ⟨x, h, rfl⟩)), Or.inr ⟨x, h, rfl⟩]

theorem mem_lowWord {z : CylLetter (v.dom.S ⊕ u.dom.S)} : z ∈ lowWord M d d' ↔ (∃ y, (y ∈ v.data.pos ∨ y ∈ v.data.neg) ∧ z = own (Sum.inl y)) ∨ ∃ x ∈ freeNeg M d', z = ifc (Sum.inr x) ∨ z = fre (Sum.inr x) := by
  simp only [lowWord, List.mem_append, List.mem_map, exists_exists_and_eq_and, d.memP, d.memN]
  constructor
  · rintro (((⟨y, h, rfl⟩ | ⟨x, h, rfl⟩) | ⟨y, h, rfl⟩) | ⟨x, h, rfl⟩)
    exacts [Or.inl ⟨y, Or.inl h, rfl⟩, Or.inr ⟨x, h, Or.inl rfl⟩, Or.inl ⟨y, Or.inr h, rfl⟩, Or.inr ⟨x, h, Or.inr rfl⟩]
  · rintro (⟨y, h | h, rfl⟩ | ⟨x, h, rfl | rfl⟩)
    exacts [Or.inl (Or.inl (Or.inl ⟨y, h, rfl⟩)), Or.inl (Or.inr ⟨y, h, rfl⟩), Or.inl (Or.inl (Or.inr ⟨x, h, rfl⟩)), Or.inr ⟨x, h, rfl⟩]

/-- The points of the upper word. -/
theorem IsLetters.upp_cases (h : IsLetters f d d' φ) {z : CylLetter (v.dom.S ⊕ u.dom.S)} (hz : z ∈ uppWord M d d') : (∃ y, (y ∈ u.data.pos ∨ y ∈ u.data.neg) ∧ z = own (Sum.inr y) ∧ φ z = f.φ.φ (joinUpp hv hu M y)) ∨
    ∃ (x : v.data.pos) (s : M.UppS) (b : Bool), (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).e (oldP x) = cylN s ∧ z = Sum.inr (Sum.inl x.1, b) ∧ φ z = f.φ.φ (uppCylPt hv hu M s (if b then p0 else pI)) := by
  rcases mem_uppWord.1 hz with ⟨y, hy, rfl⟩ | ⟨x, hx, h'⟩
  · exact Or.inl ⟨y, hy, rfl, h.upp y⟩
  · obtain ⟨h0, s, hs, h1, h2⟩ := h.exists_uppCylPt hx
    rcases h' with rfl | rfl
    exacts [Or.inr ⟨⟨x, h0⟩, s, true, hs, rfl, h2⟩, Or.inr ⟨⟨x, h0⟩, s, false, hs, rfl, h1⟩]

/-- The points of the lower word. -/
theorem IsLetters.low_cases (h : IsLetters f d d' φ) {z : CylLetter (v.dom.S ⊕ u.dom.S)} (hz : z ∈ lowWord M d d') : (∃ y, (y ∈ v.data.pos ∨ y ∈ v.data.neg) ∧ z = own (Sum.inl y) ∧ φ z = f.φ.φ (joinLow hv hu M y)) ∨
    ∃ (y : u.data.neg) (s : M.LowS) (b : Bool), (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).e (cylP s) = oldN y ∧ z = Sum.inr (Sum.inr y.1, b) ∧ φ z = f.φ.φ (lowCylPt hv hu M s (if b then pI else p0)) := by
  rcases mem_lowWord.1 hz with ⟨y, hy, rfl⟩ | ⟨x, hx, h'⟩
  · exact Or.inl ⟨y, hy, rfl, h.low y⟩
  · obtain ⟨h0, s, hs, h1, h2⟩ := h.exists_lowCylPt hx
    rcases h' with rfl | rfl
    exacts [Or.inr ⟨⟨x, h0⟩, s, false, hs, rfl, h1⟩, Or.inr ⟨⟨x, h0⟩, s, true, hs, rfl, h2⟩]

theorem floor_joinUpp (f : Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) β) (y : u.dom.S) : β.data.floor (f.φ.φ (joinUpp hv hu M y)) = 1 := by
  rw [f.floor, (agree_joinUpp hv hu M).floor, Nat.le_zero.1 ((u.isBuilding.floor_le y).trans_eq hu)]

theorem floor_joinLow (f : Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) β) (y : v.dom.S) : β.data.floor (f.φ.φ (joinLow hv hu M y)) = 0 := by
  rw [f.floor, (agree_joinLow hv hu M).floor, Nat.le_zero.1 ((v.isBuilding.floor_le y).trans_eq hv)]

theorem floor_uppCylPt (f : Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) β) (s : M.UppS) (y : CylEnd.Sp.S) : β.data.floor (f.φ.φ (uppCylPt hv hu M s y)) = 1 := by
  rw [f.floor]; exact (agree_uppCylPt hv hu M s).floor y

theorem floor_lowCylPt (f : Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) β) (s : M.LowS) (y : CylEnd.Sp.S) : β.data.floor (f.φ.φ (lowCylPt hv hu M s y)) = 0 := by
  rw [f.floor]; exact (agree_lowCylPt hv hu M s).floor y

/-- The points of the building. -/
theorem pt_cases (f : Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) β) (p : β.dom.S) : (∃ y, p = f.φ.φ (joinLow hv hu M y)) ∨ (∃ y, p = f.φ.φ (joinUpp hv hu M y)) ∨ (∃ s y, p = f.φ.φ (lowCylPt hv hu M s y)) ∨ ∃ s y, p = f.φ.φ (uppCylPt hv hu M s y) := by
  obtain ⟨x, rfl⟩ := f.φ.φ.surjective p
  rcases join_pt_cases hv hu M x with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨s, y, rfl⟩ | ⟨s, y, rfl⟩
  exacts [Or.inl ⟨y, rfl⟩, Or.inr (Or.inl ⟨y, rfl⟩), Or.inr (Or.inr (Or.inl ⟨s, y, rfl⟩)), Or.inr (Or.inr (Or.inr ⟨s, y, rfl⟩))]

/-- **The word of the upper floor contains exactly the punctures of the upper floor.** -/
theorem IsLetters.mem_upp (h : IsLetters f d d' φ) (p : β.dom.S) : p ∈ (uppWord M d d').map φ ↔ p ∈ β.data.punct ∧ β.data.floor p = 1 := by
  classical
  have hu0 : ∀ y, u.data.floor y = 0 := fun y => Nat.le_zero.1 ((u.isBuilding.floor_le y).trans_eq hu)
  have g1 : ∀ y, f.φ.φ (joinUpp hv hu M y) ∈ β.data.punct ↔ y ∈ u.data.pos ∨ y ∈ u.data.neg := fun y =>
    ((or_congr (f.posAll_iff _) (f.negAll_iff _)).trans (or_congr ((agree_joinUpp hv hu M).pos y) ((agree_joinUpp hv hu M).neg y))).trans (BuildingData.mem_punct_of_floor hu0)
  have g2 : ∀ s y, f.φ.φ (uppCylPt hv hu M s y) ∈ β.data.punct ↔ y = p0 ∨ y = pI := fun s y =>
    ((or_congr (f.posAll_iff _) (f.negAll_iff _)).trans (or_congr ((agree_uppCylPt hv hu M s).pos y) ((agree_uppCylPt hv hu M s).neg y))).trans (BuildingData.mem_punct_of_floor fun _ => rfl)
  rw [List.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases h.upp_cases hz with ⟨y, hy, -, e1⟩ | ⟨x, s, b, -, -, e1⟩ <;> rw [e1]
    · exact ⟨(g1 y).2 hy, floor_joinUpp f y⟩
    · exact ⟨(g2 s _).2 (by cases b <;> simp), floor_uppCylPt f s _⟩
  · rintro ⟨h1, h2⟩
    rcases pt_cases f p with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨s, y, rfl⟩ | ⟨s, y, rfl⟩
    · rw [floor_joinLow] at h2; omega
    · exact ⟨_, mem_uppWord.2 (Or.inl ⟨y, (g1 y).1 h1, rfl⟩), h.upp y⟩
    · rw [floor_lowCylPt] at h2; omega
    · have hM := isCore_coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M
      obtain ⟨z, hz⟩ := hM.exists_oldP s
      have hz' : z.1 ∈ freePos M d := List.mem_filter.2 ⟨(d.memP _).2 z.2, decide_eq_true fun w hw => hM.notMem_dom hz (by rw [← show w.1 = z from Subtype.ext hw]; exact w.2)⟩
      obtain ⟨h0, s', h3, h4, h5⟩ := h.exists_uppCylPt hz'
      obtain rfl := cylN_inj (h3.symm.trans hz)
      rcases (g2 _ y).1 h1 with rfl | rfl
      exacts [⟨_, mem_uppWord.2 (Or.inr ⟨_, hz', Or.inl rfl⟩), h5⟩, ⟨_, mem_uppWord.2 (Or.inr ⟨_, hz', Or.inr rfl⟩), h4⟩]

/-- **The word of the lower floor contains exactly the punctures of the lower floor.** -/
theorem IsLetters.mem_low (h : IsLetters f d d' φ) (p : β.dom.S) : p ∈ (lowWord M d d').map φ ↔ p ∈ β.data.punct ∧ β.data.floor p = 0 := by
  classical
  have hv0 : ∀ y, v.data.floor y = 0 := fun y => Nat.le_zero.1 ((v.isBuilding.floor_le y).trans_eq hv)
  have g1 : ∀ y, f.φ.φ (joinLow hv hu M y) ∈ β.data.punct ↔ y ∈ v.data.pos ∨ y ∈ v.data.neg := fun y =>
    ((or_congr (f.posAll_iff _) (f.negAll_iff _)).trans (or_congr ((agree_joinLow hv hu M).pos y) ((agree_joinLow hv hu M).neg y))).trans (BuildingData.mem_punct_of_floor hv0)
  have g2 : ∀ s y, f.φ.φ (lowCylPt hv hu M s y) ∈ β.data.punct ↔ y = p0 ∨ y = pI := fun s y =>
    ((or_congr (f.posAll_iff _) (f.negAll_iff _)).trans (or_congr ((agree_lowCylPt hv hu M s).pos y) ((agree_lowCylPt hv hu M s).neg y))).trans (BuildingData.mem_punct_of_floor fun _ => rfl)
  rw [List.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases h.low_cases hz with ⟨y, hy, -, e1⟩ | ⟨x, s, b, -, -, e1⟩ <;> rw [e1]
    · exact ⟨(g1 y).2 hy, floor_joinLow f y⟩
    · exact ⟨(g2 s _).2 (by cases b <;> simp), floor_lowCylPt f s _⟩
  · rintro ⟨h1, h2⟩
    rcases pt_cases f p with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨s, y, rfl⟩ | ⟨s, y, rfl⟩
    · exact ⟨_, mem_lowWord.2 (Or.inl ⟨y, (g1 y).1 h1, rfl⟩), h.low y⟩
    · rw [floor_joinUpp] at h2; omega
    · have hM := isCore_coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M
      obtain ⟨z, hz⟩ := hM.e_cyl s
      have hz' : z.1 ∈ freeNeg M d' := List.mem_filter.2 ⟨(d'.memN _).2 z.2, decide_eq_true fun w hw => hM.notMem_range hz ⟨w, Subtype.ext hw⟩⟩
      obtain ⟨h0, s', h3, h4, h5⟩ := h.exists_lowCylPt hz'
      obtain rfl := cylP_inj ((coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).e.injective (h3.trans hz.symm))
      rcases (g2 _ y).1 h1 with rfl | rfl
      exacts [⟨_, mem_lowWord.2 (Or.inr ⟨_, hz', Or.inl rfl⟩), h4⟩, ⟨_, mem_lowWord.2 (Or.inr ⟨_, hz', Or.inr rfl⟩), h5⟩]
    · rw [floor_uppCylPt] at h2; omega

variable (M d d') in
theorem nodup_words : (uppWord M d d' ++ lowWord M d d').Nodup := by
  have dv : ∀ x, x ∈ d.P → x ∉ d.N := fun x h h' => Set.disjoint_left.1 v.isBuilding.isShape.neg_pos ((d.memN x).1 h') ((d.memP x).1 h)
  have du : ∀ x, x ∈ d'.P → x ∉ d'.N := fun x h h' => Set.disjoint_left.1 u.isBuilding.isShape.neg_pos ((d'.memN x).1 h') ((d'.memP x).1 h)
  have n1 : (freePos M d).Nodup := d.nodupP.filter _
  have n2 : (freeNeg M d').Nodup := d'.nodupN.filter _
  have i1 : Injective fun x : v.dom.S => (own (Sum.inl x) : CylLetter (v.dom.S ⊕ u.dom.S)) := fun _ _ h => Sum.inl_injective (Sum.inl_injective h)
  have i2 : Injective fun x : u.dom.S => (own (Sum.inr x) : CylLetter (v.dom.S ⊕ u.dom.S)) := fun _ _ h => Sum.inr_injective (Sum.inl_injective h)
  have i3 : ∀ b, Injective fun x : v.dom.S => (Sum.inr (Sum.inl x, b) : CylLetter (v.dom.S ⊕ u.dom.S)) := fun b _ _ h => Sum.inl_injective (congrArg Prod.fst (Sum.inr_injective h))
  have i4 : ∀ b, Injective fun x : u.dom.S => (Sum.inr (Sum.inr x, b) : CylLetter (v.dom.S ⊕ u.dom.S)) := fun b _ _ h => Sum.inr_injective (congrArg Prod.fst (Sum.inr_injective h))
  have m1 := d.nodupP.map i1
  have m2 := d.nodupN.map i1
  have m3 := d'.nodupP.map i2
  have m4 := d'.nodupN.map i2
  have m5 := fun b => n1.map (i3 b)
  have m6 := fun b => n2.map (i4 b)
  have dv' : ∀ x, x ∈ d.N → x ∉ d.P := fun x h h' => dv x h' h
  have du' : ∀ x, x ∈ d'.N → x ∉ d'.P := fun x h h' => du x h' h
  simp only [uppWord, lowWord, List.map_map, List.nodup_append, List.mem_append, List.mem_map]
  refine ⟨⟨⟨⟨m3, m5 true, ?_⟩, m4, ?_⟩, m5 false, ?_⟩, ⟨⟨⟨m1, m6 false, ?_⟩, m2, ?_⟩, m6 true, ?_⟩, ?_⟩ <;> simp <;> aesop

/-- **Every puncture occurs once** in the words of the two floors. -/
theorem IsLetters.nodup (h : IsLetters f d d' φ) : ((uppWord M d d' ++ lowWord M d d').map φ).Nodup := by
  have hi := f.φ.φ.injective
  have h0p : (p0 : CylEnd.Sp.S) ≠ pI := p0_ne_pI
  obtain ⟨n1, n2, -⟩ := List.nodup_append.1 (nodup_words M d d')
  rw [List.map_append]
  refine List.nodup_append.2 ⟨List.Nodup.map_on (fun z hz z' hz' e => ?_) n1, List.Nodup.map_on (fun z hz z' hz' e => ?_) n2, fun p hp q hq e => ?_⟩
  · rcases h.upp_cases hz with ⟨y, -, rfl, e1⟩ | ⟨x, s, b, k, rfl, e1⟩ <;> rcases h.upp_cases hz' with ⟨y', -, rfl, e2⟩ | ⟨x', s', b', k', rfl, e2⟩ <;> rw [e1, e2] at e <;> have e3 := Matching.upp_injective _ (hi e)
    · rw [old_inj e3]
    · exact (old_ne_cyl _ _ _ e3).elim
    · exact (old_ne_cyl _ _ _ e3.symm).elim
    · obtain rfl := cyl_fst e3
      have e4 := cyl_inj e3
      rw [oldP_inj ((coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).e.injective (k.trans k'.symm))]
      cases b <;> cases b' <;> simp [h0p, h0p.symm] at e4 ⊢
  · rcases h.low_cases hz with ⟨y, -, rfl, e1⟩ | ⟨x, s, b, k, rfl, e1⟩ <;> rcases h.low_cases hz' with ⟨y', -, rfl, e2⟩ | ⟨x', s', b', k', rfl, e2⟩ <;> rw [e1, e2] at e <;> have e3 := Matching.low_injective _ (hi e)
    · rw [old_inj e3]
    · exact (old_ne_cyl _ _ _ e3).elim
    · exact (old_ne_cyl _ _ _ e3.symm).elim
    · obtain rfl := cyl_fst e3
      have e4 := cyl_inj e3
      rw [oldN_inj (k.symm.trans k')]
      cases b <;> cases b' <;> simp [h0p, h0p.symm] at e4 ⊢
  · have h1 := ((h.mem_upp p).1 hp).2
    have h2 := ((h.mem_low q).1 hq).2
    rw [e, h2] at h1
    omega

/-! ## 3. The words in lists of punctures -/

/-- **The word of a floor as a list of indices.** `Γ` indexes the punctures of the floor. -/
theorem exists_list_of_word {S Γ : Type*} {pt : Γ → S} (hi : Injective pt) {w : List S} (hn : w.Nodup) (hw : ∀ p, p ∈ w ↔ p ∈ range pt) : ∃ l : List Γ, l.map pt = w ∧ l.Nodup ∧ ∀ x, x ∈ l := by
  have h1 : w ∈ range (List.map pt) := by
    rw [Set.range_list_map]
    exact fun p hp => (hw p).1 hp
  obtain ⟨l, rfl⟩ := h1
  exact ⟨l, rfl, List.Nodup.of_map _ hn, fun x => (List.mem_map_of_injective hi).1 ((hw _).2 ⟨x, rfl⟩)⟩

/-- An enumeration of pairs in a given order. -/
theorem exists_pairList {α C S : Type} {a b : α → S} {p n' : C → S} : ∀ {s : List α}, (∀ x ∈ s, ∃ c, p c = a x ∧ n' c = b x) → ∃ lC : List C, lC.map p = s.map a ∧ SFT.pairList p n' lC = SFT.pairList a b s
  | [], _ => ⟨[], rfl, rfl⟩
  | x :: s, h => by
    obtain ⟨c, h1, h2⟩ := h x List.mem_cons_self
    obtain ⟨lC, h3, h4⟩ := exists_pairList fun y hy => h y (List.mem_cons_of_mem _ hy)
    refine ⟨c :: lC, by rw [List.map_cons, List.map_cons, h1, h3], ?_⟩
    unfold SFT.pairList at h4 ⊢
    rw [List.flatMap_cons, List.flatMap_cons, h1, h2, h4]

variable (M d d') in
theorem uppWord_perm : (uppWord M d d').Perm (uppSplit M d d') := cyl_perm _ _ _ _ _

variable (M d d') in
theorem lowWord_perm : (lowWord M d d').Perm (lowSplit M d d') := cyl_perm _ _ _ _ _

variable (M d d') in
theorem words_perm : (uppWord M d d' ++ lowWord M d d').Perm (faceWord M d d') := by
  have key : ∀ {a b c e r i j k l m g : Multiset (CylLetter (v.dom.S ⊕ u.dom.S))}, a + b + c + e = r + a + g + k + e → a + i + b + j + (c + l + e + m) = r + (j + g + (k + l)) + (a + i + m + e) := fun {a b c e r i j k l m g} h => by
    calc _ = a + b + c + e + (i + j + l + m) := by abel
      _ = _ := by rw [h]; abel
  have h1 := ((perm_ends M d d').2.map own).trans (List.Perm.refl _)
  have h2 : ∀ (s : List (v.dom.S ⊕ u.dom.S)) (p q : v.dom.S ⊕ u.dom.S → CylLetter (v.dom.S ⊕ u.dom.S)), (s.flatMap fun x => [p x, q x]).Perm (s.map p ++ s.map q) := fun s p q => by
    simpa using (cyl_perm [] [] p q s).symm
  rw [← Multiset.coe_eq_coe] at h1 ⊢
  have h3 := fun s p q => Multiset.coe_eq_coe.2 (h2 s p q)
  simp only [uppWord, lowWord, faceWord, List.map_append, ← Multiset.coe_add, h3] at h1 ⊢
  exact key h1

/-- The parities of the punctures are those of the letters. -/
theorem IsLetters.par (h : IsLetters f d d' φ) (par : orbits H → ZMod 2) {z : CylLetter (v.dom.S ⊕ u.dom.S)} (hz : z ∈ uppWord M d d' ++ lowWord M d d') : ptPar par β (φ z) = cylPar (endPar par v u) z := by
  rcases List.mem_append.1 hz with hz | hz
  · rcases mem_uppWord.1 hz with ⟨y, -, rfl⟩ | ⟨x, hx, h'⟩
    · exact congrArg (opar par) ((congrArg β.data.orbit (h.upp y)).trans (orbit_joinUpp f y))
    · obtain ⟨h1, h2⟩ := h.cylU x hx
      have e1 : β.data.orbit (φ (ifc (Sum.inl x))) = v.data.orbit x := (β.isBuilding.orbit_iface _ _ h2).symm.trans (orbit_joinLow f x)
      rcases h' with rfl | rfl
      exacts [congrArg (opar par) ((h1.orbit_eq β.isBuilding).trans e1), congrArg (opar par) e1]
  · rcases mem_lowWord.1 hz with ⟨y, -, rfl⟩ | ⟨x, hx, h'⟩
    · exact congrArg (opar par) ((congrArg β.data.orbit (h.low y)).trans (orbit_joinLow f y))
    · obtain ⟨h1, h2⟩ := h.cylL x hx
      have e1 : β.data.orbit (φ (ifc (Sum.inr x))) = u.data.orbit x := (β.isBuilding.orbit_iface _ _ h2).trans (orbit_joinUpp f x)
      rcases h' with rfl | rfl
      exacts [congrArg (opar par) e1, congrArg (opar par) ((h1.orbit_eq β.isBuilding).symm.trans e1)]

/-- The exponent for the letters is the one for the punctures, in any type which indexes them. -/
theorem IsLetters.koszulExp_eq (h : IsLetters f d d' φ) (par : orbits H → ZMod 2) {Γ : Type*} {pt : Γ → β.dom.S} (hi : Injective pt) {ϖ : Γ → ZMod 2} (hϖ : ∀ x, ϖ x = ptPar par β (pt x)) {w w' : List (CylLetter (v.dom.S ⊕ u.dom.S))} (hp : w.Perm w')
    (hs : w.Sublist (uppWord M d d' ++ lowWord M d d')) {l l' : List Γ} (hl : l.map pt = w.map φ) (hl' : l'.map pt = w'.map φ) : koszulExp ϖ l l' = koszulExp (cylPar (endPar par v u)) w w' := by
  have hn := h.nodup.sublist (hs.map φ)
  rw [koszulExp_lift (ptPar par β) hi hϖ hl hl' (hp.map φ) hn, koszulExp_map _ φ hp hn]
  exact koszulExp_congr fun z hz => h.par par (hs.subset hz)

/-- **The sign of a joined building in terms of its punctures**: the Koszul sign which brings the punctures of the two floors, the upper floor first, into the order (interface pairs, free ends), times the signs which split off the trivial cylinders. -/
theorem IsLetters.faceSign_eq (h : IsLetters f d d' φ) (par : orbits H → ZMod 2) : faceSign M d d' par =
    χ (koszulExp (ptPar par β) ((uppWord M d d' ++ lowWord M d d').map φ) ((faceWord M d d').map φ)) * χ (koszulExp (ptPar par β) ((uppWord M d d').map φ) ((uppSplit M d d').map φ)) * χ (koszulExp (ptPar par β) ((lowWord M d d').map φ) ((lowSplit M d d').map φ)) := by
  have k : ∀ {w w' : List (CylLetter (v.dom.S ⊕ u.dom.S))}, w.Perm w' → w.Sublist (uppWord M d d' ++ lowWord M d d') → koszulExp (ptPar par β) (w.map φ) (w'.map φ) = koszulExp (cylPar (endPar par v u)) w w' := fun hp hs =>
    h.koszulExp_eq par injective_id (fun _ => rfl) hp hs (List.map_id _) (List.map_id _)
  rw [k (words_perm M d d') (List.Sublist.refl _), k (uppWord_perm M d d') (List.sublist_append_left _ _), k (lowWord_perm M d d') (List.sublist_append_right _ _)]
  exact faceSign_eq_cylinders M d d' par

/-- **The exponents.** `Γ₂`, `Γ₁` index the punctures of the upper and of the lower floor and `Γ` those of the building; `m` is the exponent for the necks, `k_u` and `k_v` split the trivial cylinders from the words of the floors. Then `(-1)^{m + k_u + k_v}` is `faceSign`. -/
theorem IsLetters.neg_one_pow (h : IsLetters f d d' φ) (par : orbits H → ZMod 2) {Γ Γ₂ Γ₁ : Type*} {pt : Γ → β.dom.S} {pt₂ : Γ₂ → β.dom.S} {pt₁ : Γ₁ → β.dom.S} (hi : Injective pt) (hi₂ : Injective pt₂) (hi₁ : Injective pt₁)
    {ϖ : Γ → ZMod 2} {ϖ₂ : Γ₂ → ZMod 2} {ϖ₁ : Γ₁ → ZMod 2} (hϖ : ∀ x, ϖ x = ptPar par β (pt x)) (hϖ₂ : ∀ x, ϖ₂ x = ptPar par β (pt₂ x)) (hϖ₁ : ∀ x, ϖ₁ x = ptPar par β (pt₁ x))
    {l l' : List Γ} {l₂ l₂' : List Γ₂} {l₁ l₁' : List Γ₁} (hl : l.map pt = (uppWord M d d' ++ lowWord M d d').map φ) (hl' : l'.map pt = (faceWord M d d').map φ) (hl₂ : l₂.map pt₂ = (uppWord M d d').map φ) (hl₂' : l₂'.map pt₂ = (uppSplit M d d').map φ)
    (hl₁ : l₁.map pt₁ = (lowWord M d d').map φ) (hl₁' : l₁'.map pt₁ = (lowSplit M d d').map φ) {m ku kv : ℕ} (hm : (m : ZMod 2) = koszulExp ϖ l l') (hku : (ku : ZMod 2) = koszulExp ϖ₂ l₂ l₂') (hkv : (kv : ZMod 2) = koszulExp ϖ₁ l₁ l₁') :
    (-1 : ℚ) ^ (m + (ku + kv)) = faceSign M d d' par := by
  rw [h.koszulExp_eq par hi hϖ (words_perm M d d') (List.Sublist.refl _) hl hl'] at hm
  rw [h.koszulExp_eq par hi₂ hϖ₂ (uppWord_perm M d d') (List.sublist_append_left _ _) hl₂ hl₂'] at hku
  rw [h.koszulExp_eq par hi₁ hϖ₁ (lowWord_perm M d d') (List.sublist_append_right _ _) hl₁ hl₁'] at hkv
  rw [pow_add, pow_add, ← χ_natCast, ← χ_natCast, ← χ_natCast, hm, hku, hkv, ← mul_assoc]
  exact (faceSign_eq_cylinders M d d' par).symm

/-! ## 4. The words read from the decorations -/

/-- The word of the upper floor with the cylinders split off: the ends of `u` in the order of `d'`, then (free end, end at the interface) for each cylinder. -/
theorem IsLetters.map_uppSplit (h : IsLetters f d d' φ) : (uppSplit M d d').map φ = d'.ends.map (fun y => f.φ.φ (joinUpp hv hu M y)) ++ SFT.pairList (fun x => φ (fre (Sum.inl x))) (fun x => φ (ifc (Sum.inl x))) (freePos M d) := by
  simp only [uppSplit, Deco.ends, SFT.pairList, List.map_append, List.map_map, List.map_flatMap, List.flatMap_map]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) rfl <;> exact List.map_congr_left fun y _ => h.upp y

/-- The word of the lower floor with the cylinders split off: the ends of `v` in the order of `d`, then (end at the interface, free end) for each cylinder. -/
theorem IsLetters.map_lowSplit (h : IsLetters f d d' φ) : (lowSplit M d d').map φ = d.ends.map (fun x => f.φ.φ (joinLow hv hu M x)) ++ SFT.pairList (fun y => φ (ifc (Sum.inr y))) (fun y => φ (fre (Sum.inr y))) (freeNeg M d') := by
  simp only [lowSplit, Deco.ends, SFT.pairList, List.map_append, List.map_map, List.map_flatMap, List.flatMap_map]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) rfl <;> exact List.map_congr_left fun y _ => h.low y

/-- The pairs in the word of the glued surface are the pairs at the interface, the puncture of the upper floor first. -/
theorem IsLetters.exists_ifaceList (h : IsLetters f d d' φ) : ∃ s : List (β.dom.S × β.dom.S), (ifaceWord M d d').map φ = s.flatMap (fun z => [z.2, z.1]) ∧ ∀ z ∈ s, β.data.IsIface z.1 z.2 := by
  classical
  have h0 : ∀ z : M.dom, β.data.IsIface (f.φ.φ (joinLow hv hu M z.1.1)) (f.φ.φ (joinUpp hv hu M (M.e z).1)) := fun z => by
    have hi := isIface_join_e hv hu M (oldP z.1)
    rw [(isCore_coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).e_old z] at hi
    exact (f.iface_iff _ _).2 hi
  have h1 : ∀ t : List v.dom.S, ∃ s : List (β.dom.S × β.dom.S), ((t.flatMap fun x => if h : ∃ z : M.dom, z.1.1 = x then [Sum.inr (M.e h.choose).1, Sum.inl x] else [] : List (v.dom.S ⊕ u.dom.S)).map own).map φ = s.flatMap (fun z => [z.2, z.1]) ∧ ∀ z ∈ s, β.data.IsIface z.1 z.2 := fun t => by
    induction t with
    | nil => exact ⟨[], rfl, by simp⟩
    | cons x t ih =>
      obtain ⟨s, h2, h3⟩ := ih
      by_cases hx : ∃ z : M.dom, z.1.1 = x
      · refine ⟨(f.φ.φ (joinLow hv hu M x), f.φ.φ (joinUpp hv hu M (M.e hx.choose).1)) :: s, ?_, List.forall_mem_cons.2 ⟨?_, h3⟩⟩
        · rw [List.flatMap_cons, dif_pos hx, List.map_append, List.map_append, h2, List.flatMap_cons]
          simp [h.low, h.upp]
        · have := h0 hx.choose
          rwa [hx.choose_spec] at this
      · refine ⟨s, ?_, h3⟩
        rw [List.flatMap_cons, dif_neg hx, List.nil_append, h2]
  obtain ⟨s, h2, h3⟩ := h1 d.P
  refine ⟨s ++ ((freePos M d).map (fun x => (f.φ.φ (joinLow hv hu M x), φ (ifc (Sum.inl x)))) ++ (freeNeg M d').map fun y => (φ (ifc (Sum.inr y)), f.φ.φ (joinUpp hv hu M y))), ?_, ?_⟩
  · rw [ifaceWord, List.map_append, List.flatMap_append, ← h2]
    refine congrArg₂ _ rfl ?_
    simp only [List.map_append, List.flatMap_append, List.map_flatMap, List.flatMap_map]
    refine congrArg₂ _ ?_ ?_ <;> refine List.flatMap_congr fun x _ => ?_ <;> simp [h.low, h.upp]
  · intro z hz
    rcases List.mem_append.1 hz with hz | hz
    · exact h3 z hz
    · rcases List.mem_append.1 hz with hz | hz <;> obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
      exacts [(h.cylU x hx).2, (h.cylL x hx).2]

/-- **The cylinders of the upper floor in the order of the word**, if `u` has no trivial cylinders. `C` indexes the cylinders of the floor with the positive end `p` and the negative end `n'`. -/
theorem IsLetters.exists_cylList_upp (h : IsLetters f d d' φ) (nu : ∀ y, ¬ u.data.IsTrivialCyl y) {C : Type} {p n' : C → β.dom.S} (hp : Injective p) (hc : ∀ c, β.data.IsCylPair (n' c) (p c) ∧ β.data.floor (p c) = 1)
    (hs : ∀ q r, β.data.IsCylPair q r → β.data.floor r = 1 → r ∈ range p) : ∃ lC : List C, lC.Nodup ∧ (∀ c, c ∈ lC) ∧ SFT.pairList p n' lC = SFT.pairList (fun x => φ (fre (Sum.inl x))) (fun x => φ (ifc (Sum.inl x))) (freePos M d) := by
  have hl : ∀ x ∈ freePos M d, ∃ c, p c = φ (fre (Sum.inl x)) ∧ n' c = φ (ifc (Sum.inl x)) := fun x hx => by
    obtain ⟨h1, -⟩ := h.cylU x hx
    obtain ⟨c, hc'⟩ := hs _ _ h1 (((h.mem_upp _).1 (List.mem_map_of_mem (mem_uppWord.2 (Or.inr ⟨x, hx, Or.inl rfl⟩)))).2)
    exact ⟨c, hc', ((hc' ▸ (hc c).1 : β.data.IsCylPair (n' c) (φ (fre (Sum.inl x))))).unique_left β.isBuilding h1⟩
  have hn : ((freePos M d).map fun x => φ (fre (Sum.inl x))).Nodup := by
    have := h.nodup.sublist ((List.sublist_append_left (uppWord M d d') (lowWord M d d')).map φ)
    simp only [uppWord, List.map_append, List.map_map] at this
    exact (List.nodup_append.1 (List.nodup_append.1 (List.nodup_append.1 this).1).1).2.1
  obtain ⟨lC, h1, h2⟩ := exists_pairList hl
  refine ⟨lC, List.Nodup.of_map p (h1 ▸ hn), fun q => ?_, h2⟩
  · obtain ⟨g1, g2⟩ := hc q
    have g3 := (h.mem_upp (p q)).2 ⟨Or.inl g1.2.1, g2⟩
    obtain ⟨z, hz, e⟩ := List.mem_map.1 g3
    rcases mem_uppWord.1 hz with ⟨y, -, rfl⟩ | ⟨x, hx, h'⟩
    · refine (nu y (((agree_joinUpp hv hu M).isTrivialCyl_iff (Building.isBuilding _).floor_node y).2 ((isTrivialCyl_iso f _).1 ?_))).elim
      rw [← h.upp y, e]
      exact (BuildingData.isTrivialCyl_congr (connectedComponent_eq g1.2.2.1)).1 g1.2.2.2
    · rcases h' with rfl | rfl
      · exact (List.mem_map_of_injective hp).1 (h1 ▸ e ▸ List.mem_map_of_mem hx)
      · exact (disjoint_left.1 β.isBuilding.disjoint_punct g1.2.1 (e ▸ (h.cylU x hx).1.1)).elim

/-- **The cylinders of the lower floor in the order of the word**, if `v` has no trivial cylinders. -/
theorem IsLetters.exists_cylList_low (h : IsLetters f d d' φ) (nv : ∀ y, ¬ v.data.IsTrivialCyl y) {C : Type} {p n' : C → β.dom.S} (hp : Injective p) (hc : ∀ c, β.data.IsCylPair (n' c) (p c) ∧ β.data.floor (p c) = 0)
    (hs : ∀ q r, β.data.IsCylPair q r → β.data.floor r = 0 → r ∈ range p) : ∃ lC : List C, lC.Nodup ∧ (∀ c, c ∈ lC) ∧ SFT.pairList p n' lC = SFT.pairList (fun y => φ (ifc (Sum.inr y))) (fun y => φ (fre (Sum.inr y))) (freeNeg M d') := by
  have hl : ∀ x ∈ freeNeg M d', ∃ c, p c = φ (ifc (Sum.inr x)) ∧ n' c = φ (fre (Sum.inr x)) := fun x hx => by
    obtain ⟨h1, -⟩ := h.cylL x hx
    obtain ⟨c, hc'⟩ := hs _ _ h1 (((h.mem_low _).1 (List.mem_map_of_mem (mem_lowWord.2 (Or.inr ⟨x, hx, Or.inl rfl⟩)))).2)
    exact ⟨c, hc', ((hc' ▸ (hc c).1 : β.data.IsCylPair (n' c) (φ (ifc (Sum.inr x))))).unique_left β.isBuilding h1⟩
  have hn : ((freeNeg M d').map fun x => φ (ifc (Sum.inr x))).Nodup := by
    have := h.nodup.sublist ((List.sublist_append_right (uppWord M d d') (lowWord M d d')).map φ)
    simp only [lowWord, List.map_append, List.map_map] at this
    exact (List.nodup_append.1 (List.nodup_append.1 (List.nodup_append.1 this).1).1).2.1
  obtain ⟨lC, h1, h2⟩ := exists_pairList hl
  refine ⟨lC, List.Nodup.of_map p (h1 ▸ hn), fun q => ?_, h2⟩
  · obtain ⟨g1, g2⟩ := hc q
    have g3 := (h.mem_low (p q)).2 ⟨Or.inl g1.2.1, g2⟩
    obtain ⟨z, hz, e⟩ := List.mem_map.1 g3
    rcases mem_lowWord.1 hz with ⟨y, -, rfl⟩ | ⟨x, hx, h'⟩
    · refine (nv y (((agree_joinLow hv hu M).isTrivialCyl_iff (Building.isBuilding _).floor_node y).2 ((isTrivialCyl_iso f _).1 ?_))).elim
      rw [← h.low y, e]
      exact (BuildingData.isTrivialCyl_congr (connectedComponent_eq g1.2.2.1)).1 g1.2.2.2
    · rcases h' with rfl | rfl
      · exact (List.mem_map_of_injective hp).1 (h1 ▸ e ▸ List.mem_map_of_mem hx)
      · exact (disjoint_left.1 β.isBuilding.disjoint_punct g1.2.1 (e ▸ (h.cylL x hx).1.1)).elim

/-- **The split word of the upper floor in the form of `glue_floorLevelOr_curveCylinders`.** `Γ` indexes the punctures of the floor; the part `A` belongs to the curve `u`, with the order of `d'`, the part `B` to the cylinders `C`. -/
theorem IsLetters.exists_split_upp (h : IsLetters f d d' φ) (nu : ∀ y, ¬ u.data.IsTrivialCyl y) {Γ A B C : Type} {pt : Γ → β.dom.S} {iA : A → Γ} {iB : B → Γ} {lA : List A} (hA : lA.map (fun x => pt (iA x)) = d'.ends.map fun y => f.φ.φ (joinUpp hv hu M y))
    {pp nn : C → B} (hp : Injective fun c => pt (iB (pp c))) (hc : ∀ c, β.data.IsCylPair (pt (iB (nn c))) (pt (iB (pp c))) ∧ β.data.floor (pt (iB (pp c))) = 1) (hs : ∀ q r, β.data.IsCylPair q r → β.data.floor r = 1 → ∃ c, pt (iB (pp c)) = r) :
    ∃ lC : List C, lC.Nodup ∧ (∀ c, c ∈ lC) ∧ (lA.map iA ++ (SFT.pairList pp nn lC).map iB).map pt = (uppSplit M d d').map φ := by
  obtain ⟨lC, h1, h2, h3⟩ := h.exists_cylList_upp nu hp hc hs
  refine ⟨lC, h1, h2, ?_⟩
  rw [h.map_uppSplit, ← h3, ← hA, List.map_append, List.map_map, List.map_map, SFT.map_pairList]
  rfl

/-- **The split word of the lower floor in the form of `glue_floorLevelOr_curveCylinders`.** -/
theorem IsLetters.exists_split_low (h : IsLetters f d d' φ) (nv : ∀ y, ¬ v.data.IsTrivialCyl y) {Γ A B C : Type} {pt : Γ → β.dom.S} {iA : A → Γ} {iB : B → Γ} {lA : List A} (hA : lA.map (fun x => pt (iA x)) = d.ends.map fun y => f.φ.φ (joinLow hv hu M y))
    {pp nn : C → B} (hp : Injective fun c => pt (iB (pp c))) (hc : ∀ c, β.data.IsCylPair (pt (iB (nn c))) (pt (iB (pp c))) ∧ β.data.floor (pt (iB (pp c))) = 0) (hs : ∀ q r, β.data.IsCylPair q r → β.data.floor r = 0 → ∃ c, pt (iB (pp c)) = r) :
    ∃ lC : List C, lC.Nodup ∧ (∀ c, c ∈ lC) ∧ (lA.map iA ++ (SFT.pairList pp nn lC).map iB).map pt = (lowSplit M d d').map φ := by
  obtain ⟨lC, h1, h2, h3⟩ := h.exists_cylList_low nv hp hc hs
  refine ⟨lC, h1, h2, ?_⟩
  rw [h.map_lowSplit, ← h3, ← hA, List.map_append, List.map_map, List.map_map, SFT.map_pairList]
  rfl

/-- The word of the upper floor as a list of indices of its punctures. -/
theorem IsLetters.exists_list_upp (h : IsLetters f d d' φ) {Γ : Type*} {pt : Γ → β.dom.S} (hi : Injective pt) (hr : ∀ p, p ∈ range pt ↔ p ∈ β.data.punct ∧ β.data.floor p = 1) : ∃ l : List Γ, l.map pt = (uppWord M d d').map φ ∧ l.Nodup ∧ ∀ x, x ∈ l :=
  exists_list_of_word hi (h.nodup.sublist ((List.sublist_append_left _ _).map φ)) fun p => (h.mem_upp p).trans (hr p).symm

/-- The word of the lower floor as a list of indices of its punctures. -/
theorem IsLetters.exists_list_low (h : IsLetters f d d' φ) {Γ : Type*} {pt : Γ → β.dom.S} (hi : Injective pt) (hr : ∀ p, p ∈ range pt ↔ p ∈ β.data.punct ∧ β.data.floor p = 0) : ∃ l : List Γ, l.map pt = (lowWord M d d').map φ ∧ l.Nodup ∧ ∀ x, x ∈ l :=
  exists_list_of_word hi (h.nodup.sublist ((List.sublist_append_right _ _).map φ)) fun p => (h.mem_low p).trans (hr p).symm

end Building

end SFT
