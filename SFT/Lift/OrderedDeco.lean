import SFT.Lift.DecoClass

/-!
# Decorations whose lists of punctures are in a fixed order of the orbits

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Section 15.1; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8.2.

A decoration of a building numbers the negative and the positive punctures. The monomials `q^N p^P` of the Weyl algebra are written with the letters in a fixed order. Here `r` is a total and transitive relation on the periodic
orbits, and a decoration is ordered if the orbits of the punctures of its two lists are in this order. An orbit can occur several times; the order of the punctures over the same orbit is not restricted.

* `Building.NumDeco.IsOrdered`, `Building.DecoClass.IsOrdered`;
* `Building.DecoMap.isOrdered_map_iff`, **`DecoClass.isOrdered_mapIso_iff`**: the maps of decorations, in particular the isomorphisms, preserve and reflect the condition;
* **`Building.exists_isOrdered`**: every building has an ordered decoration;
* `orbitLE`: the order of the orbits given by the order `Weyl.letterLT` of the letters, that is of the good orbits; the bad orbits come after the good ones. **`Building.NumDeco.IsOrdered.ordered_goodWord`**: for this order the words of
  the two lists are ordered in the sense of `Weyl.Ordered`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
  {k : ℕ} {δ : OrbitsStar H → ℝ} {bp : orbits H → Q}

namespace Building

variable {α β : Building H k δ} (r : orbits H → orbits H → Prop)

/-! ## 1. Ordered lists -/

/-- The orbits of the points of the list are in the order `r`. -/
def OrdList (α : Building H k δ) (L : List α.dom.S) : Prop := L.Pairwise fun x y => ∀ P P', α.data.orbit x = some P → α.data.orbit y = some P' → r P P'

variable {r}

/-- A map which preserves the orbits at the points of a list preserves and reflects the order. -/
theorem ordList_map_iff {f : α.dom.S → β.dom.S} {L : List α.dom.S} (hf : ∀ x ∈ L, β.data.orbit (f x) = α.data.orbit x) : OrdList r β (L.map f) ↔ OrdList r α L := by
  rw [OrdList, OrdList, List.pairwise_map]
  exact ⟨fun h => h.imp_of_mem fun hx hy h => by rwa [hf _ hx, hf _ hy] at h, fun h => h.imp_of_mem fun hx hy h => by rwa [hf _ hx, hf _ hy]⟩

/-- Every list can be sorted. -/
theorem exists_perm_ordList [Std.Total r] [IsTrans _ r] (L : List α.dom.S) : ∃ L', L'.Perm L ∧ OrdList r α L' := by
  classical
  let s : OrbitsStar H → OrbitsStar H → Prop := fun o o' => ∀ P, o = some P → ∃ P', o' = some P' ∧ r P P'
  let R : α.dom.S → α.dom.S → Prop := fun x y => s (α.data.orbit x) (α.data.orbit y)
  have : Std.Total R := ⟨fun x y => by
    change s _ _ ∨ s _ _
    generalize α.data.orbit x = o
    generalize α.data.orbit y = o'
    cases o with
    | none => exact Or.inl fun P h => by simp at h
    | some P =>
      cases o' with
      | none => exact Or.inr fun P h => by simp at h
      | some P' => exact (Std.Total.total (r := r) P P').imp (fun h P₁ h1 => ⟨P', rfl, Option.some.inj h1 ▸ h⟩) fun h P₁ h1 => ⟨P, rfl, Option.some.inj h1 ▸ h⟩⟩
  have : IsTrans _ R := ⟨fun x y z h1 h2 P hP => by
    obtain ⟨P', h3, h4⟩ := h1 P hP
    obtain ⟨P'', h5, h6⟩ := h2 P' h3
    exact ⟨P'', h5, trans_of r h4 h6⟩⟩
  refine ⟨L.insertionSort R, List.perm_insertionSort R L, (List.pairwise_insertionSort R L).imp fun {x y} h P P' h1 h2 => ?_⟩
  obtain ⟨P₁, h3, h4⟩ := h P h1
  exact Option.some.inj (h3.symm.trans h2) ▸ h4

/-! ## 2. Ordered decorations -/

variable (r)

/-- **The two lists of punctures are in the order `r` of the orbits.** -/
def NumDeco.IsOrdered (d : NumDeco bp α) : Prop := OrdList r α d.N ∧ OrdList r α d.P

/-- The same for the classes. -/
def DecoClass.IsOrdered (c : DecoClass bp α) : Prop := ∃ d : NumDeco bp α, d.cls = c ∧ d.IsOrdered r

variable {r}

theorem NumDeco.isOrdered_cls_iff {d : NumDeco bp α} : d.cls.IsOrdered r ↔ d.IsOrdered r := by
  refine ⟨fun ⟨d', h1, h2⟩ => ?_, fun h => ⟨d, rfl, h⟩⟩
  have h3 := NumDeco.cls_eq_iff.1 h1
  rw [IsOrdered, h3.1, h3.2.1]
  exact h2

/-- **Maps of decorations preserve and reflect the order**, since they preserve the orbits. -/
theorem DecoMap.isOrdered_map_iff (F : DecoMap bp α β) {c : DecoClass bp α} : (F.map c).IsOrdered r ↔ c.IsOrdered r := by
  obtain ⟨d, rfl⟩ := c.exists_rep
  obtain ⟨d', hd⟩ := F.exists_rel d
  rw [F.map_mk_iff.2 hd, NumDeco.isOrdered_cls_iff, NumDeco.isOrdered_cls_iff, NumDeco.IsOrdered, NumDeco.IsOrdered, hd.1, hd.2.1]
  exact and_congr (ordList_map_iff fun x hx => F.orbit x (Or.inr ((d.memN x).1 hx))) (ordList_map_iff fun x hx => F.orbit x (Or.inl ((d.memP x).1 hx)))

/-- **Isomorphisms preserve and reflect the order.** -/
theorem DecoClass.isOrdered_mapIso_iff [T2Space Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi) (f : Iso α β) {c : DecoClass bp α} :
    (DecoClass.mapIso hk hδ hδ' f c).IsOrdered r ↔ c.IsOrdered r := (DecoMap.ofIso hk hδ hδ' f).isOrdered_map_iff

/-- **Every building has an ordered decoration.** -/
theorem exists_isOrdered [T2Space Q] [Std.Total r] [IsTrans _ r] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi) (hbp : IsBase H bp) (α : Building H k δ) :
    ∃ c : DecoClass bp α, c.IsOrdered r := by
  obtain ⟨d⟩ := nonempty_numDeco hk hδ hδ' hbp α
  obtain ⟨N, h1, h2⟩ := exists_perm_ordList (r := r) d.N
  obtain ⟨P, h3, h4⟩ := exists_perm_ordList (r := r) d.P
  exact ⟨_, { d with N := N, P := P, nodupN := h1.nodup_iff.2 d.nodupN, nodupP := h3.nodup_iff.2 d.nodupP, memN := fun x => h1.mem_iff.trans (d.memN x), memP := fun x => h3.mem_iff.trans (d.memP x) }, rfl, h2, h4⟩

end Building

/-! ## 3. The order of the letters -/

section Letters

variable (H) in
/-- The strict order of the orbits: the good orbits in the order of the letters, then the bad orbits. -/
def orbitLT (P P' : orbits H) : Prop := (∃ h h', Weyl.letterLT (⟨P, h⟩ : Good H) ⟨P', h'⟩) ∨ (¬ IsBad H P.1 ∧ IsBad H P'.1) ∨ IsBad H P.1 ∧ IsBad H P'.1 ∧ WellOrderingRel P P'

variable (H) in
/-- **The order of the orbits.** -/
def orbitLE (P P' : orbits H) : Prop := ¬ orbitLT H P' P

theorem orbitLT_good {g g' : Good H} : orbitLT H g.1 g'.1 ↔ Weyl.letterLT g g' :=
  ⟨fun h => h.elim (fun ⟨_, _, h⟩ => h) fun h => h.elim (fun h => (g'.2 h.2).elim) fun h => (g.2 h.1).elim, fun h => Or.inl ⟨g.2, g'.2, h⟩⟩

theorem orbitLT_trichotomy (P P' : orbits H) : orbitLT H P P' ∨ P = P' ∨ orbitLT H P' P := by
  by_cases h : IsBad H P.1 <;> by_cases h' : IsBad H P'.1
  · exact (trichotomous_of WellOrderingRel P P').imp (fun h1 => Or.inr (Or.inr ⟨h, h', h1⟩)) (Or.imp_right fun h1 => Or.inr (Or.inr ⟨h', h, h1⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h', h⟩)))
  · exact Or.inl (Or.inr (Or.inl ⟨h, h'⟩))
  · exact (Weyl.letterLT_trichotomy (⟨P, h⟩ : Good H) ⟨P', h'⟩).imp (fun h1 => Or.inl ⟨h, h', h1⟩) (Or.imp (congrArg Subtype.val) fun h1 => Or.inl ⟨h', h, h1⟩)

theorem orbitLT_trans {P P' P'' : orbits H} (h1 : orbitLT H P P') (h2 : orbitLT H P' P'') : orbitLT H P P'' := by
  rcases h1 with ⟨a, b, h1⟩ | ⟨a, b⟩ | ⟨a, b, h1⟩ <;> rcases h2 with ⟨a', b', h2⟩ | ⟨a', b'⟩ | ⟨a', b', h2⟩
  · exact Or.inl ⟨a, b', Weyl.letterLT_trans h1 h2⟩
  · exact Or.inr (Or.inl ⟨a, b'⟩)
  · exact (b a').elim
  · exact (a' b).elim
  · exact (a' b).elim
  · exact Or.inr (Or.inl ⟨a, b'⟩)
  · exact (a' b).elim
  · exact (a' b).elim
  · exact Or.inr (Or.inr ⟨a, b', trans_of WellOrderingRel h1 h2⟩)

theorem orbitLT_irrefl (P : orbits H) : ¬ orbitLT H P P := by
  rintro (⟨_, _, h⟩ | ⟨a, b⟩ | ⟨-, -, h⟩)
  · exact Weyl.letterLT_irrefl _ h
  · exact a b
  · exact irrefl_of WellOrderingRel P h

instance : Std.Total (orbitLE H) := ⟨fun P P' => by
  by_contra h
  rw [not_or, orbitLE, orbitLE, not_not, not_not] at h
  exact orbitLT_irrefl _ (orbitLT_trans h.1 h.2)⟩

instance : IsTrans _ (orbitLE H) := ⟨fun P P' P'' h1 h2 h3 => by
  rcases orbitLT_trichotomy P P' with h | h | h
  · exact h2 (orbitLT_trans h3 h)
  · exact h2 (h ▸ h3)
  · exact h1 h⟩

/-- The order is linear. -/
theorem orbitLE_antisymm {P P' : orbits H} (h1 : orbitLE H P P') (h2 : orbitLE H P' P) : P = P' :=
  (orbitLT_trichotomy P P').elim (fun h => (h2 h).elim) fun h => h.elim id fun h => (h1 h).elim

/-- **The word of an ordered list is ordered**, in the sense of the monomials of the Weyl algebra. -/
theorem Building.OrdList.ordered_goodWord {α : Building H k δ} {L : List α.dom.S} (h : OrdList (orbitLE H) α L) : Weyl.Ordered (goodWord α L) := by
  refine List.pairwise_filterMap.2 ?_
  exact h.imp fun {x y} h g hg g' hg' h1 => h g.1 g'.1 (toGood_eq_some.1 hg) (toGood_eq_some.1 hg') (orbitLT_good.2 h1)

theorem Building.NumDeco.IsOrdered.ordered_goodWord {α : Building H k δ} {d : NumDeco bp α} (h : d.IsOrdered (orbitLE H)) : Weyl.Ordered (goodWord α d.N) ∧ Weyl.Ordered (goodWord α d.P) := ⟨h.1.ordered_goodWord, h.2.ordered_goodWord⟩

end Letters

end SFT
