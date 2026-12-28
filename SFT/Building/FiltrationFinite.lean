import SFT.Building.FiltrationLocal
import SFT.Building.FiltrationClosed

/-!
# Finiteness of the invariants, given compactness

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.4 and 13; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory* (arXiv math/0308183), Theorem 10.1.
`Q` is a closed manifold with a stable Hamiltonian structure and with weights `δ`. The hypothesis, which holds for `2 ≤ n` by `moduliCompact` in `SFT/Compactness/CompactnessTheorem.lean`, is

* **`ModuliCompact δ`**: for every type `τ` and every real number `A` the holomorphic stable buildings of type `τ` and area at most `A` are a compact subset of the space of stable buildings.

Results, for an invariant `t = (area, χ, number of marked points, negative orbits, positive orbits)`:

* `ModuliCompact.exists_minArea`: a positive lower bound of the areas of connected closed holomorphic buildings of genus `0` and `1`, below a given area.
* **`ModuliCompact.finite_types`**: only finitely many types of holomorphic buildings with the invariant `t`.
* **`ModuliCompact.maxHeight_lt_top`**: the number of the floors of these buildings is bounded.
* **`ModuliCompact.finite_pieces`**: only finitely many multisets of invariants are the invariants of the non-trivial pieces of a building with invariant `t`, if the invariant of every piece is that of a holomorphic building.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

/-! ## 1. Finite sets of multisets -/

/-- Multisets of bounded cardinality with elements in a finite set. -/
theorem finite_multisets {T : Type*} {F : Set T} (hF : F.Finite) (N : ℕ) : {s : Multiset T | (∀ x ∈ s, x ∈ F) ∧ Multiset.card s ≤ N}.Finite := by
  classical
  refine (finite_Iic (N • hF.toFinset.val)).subset fun s hs => ?_
  rw [mem_Iic, Multiset.le_iff_count]
  intro x
  by_cases h : x ∈ s
  · rw [Multiset.count_nsmul, Multiset.count_eq_one_of_mem hF.toFinset.nodup ((hF.mem_toFinset).2 (hs.1 x h)), mul_one]
    exact (Multiset.count_le_card x s).trans hs.2
  · rw [Multiset.count_eq_zero_of_notMem h]; exact Nat.zero_le _

/-- Multisets of integers `g ≥ 0`, at most `M` of them `≤ 1`, with given sum of the `2 - 2g`. -/
theorem finite_genera (M : ℕ) (e : ℤ) : {s : Multiset ℤ | (∀ g ∈ s, 0 ≤ g) ∧ Multiset.card (s.filter (· ≤ 1)) ≤ M ∧ (s.map fun g => 2 - 2 * g).sum = e}.Finite := by
  have h1 : ∀ s : Multiset ℤ, (∀ g ∈ s, 0 ≤ g) → (s.map fun g => 2 - 2 * g).sum ≤ 4 * (Multiset.card (s.filter (· ≤ 1)) : ℤ) - 2 * Multiset.card s := fun s => by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      intro h
      have h2 := ih fun g hg => h g (Multiset.mem_cons_of_mem hg)
      have h3 := h a (Multiset.mem_cons_self a s)
      by_cases ha : a ≤ 1
      · rw [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons_of_pos (p := (· ≤ 1)) _ ha, Multiset.card_cons, Multiset.card_cons]; push_cast; linarith
      · rw [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons_of_neg (p := (· ≤ 1)) _ ha, Multiset.card_cons]; push_cast; omega
  have h1' : ∀ s : Multiset ℤ, (∀ g ∈ s, 0 ≤ g) → (s.map fun g => 2 - 2 * g).sum ≤ 2 * (Multiset.card s : ℤ) := fun s h => by
    have h2 := Multiset.sum_le_card_nsmul (s.map fun g : ℤ => 2 - 2 * g) (2 : ℤ) fun x hx => by
      obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.1 hx
      have := h g hg; omega
    rw [Multiset.card_map, nsmul_eq_mul] at h2
    linarith
  refine (finite_multisets (finite_Icc (0 : ℤ) (2 * ((4 * M - e).toNat : ℤ) - e + 2)) (4 * M - e).toNat).subset fun s hs => ?_
  obtain ⟨h2, h3, h4⟩ := hs
  have h5 := h1 s h2
  have h6 : (Multiset.card (s.filter (· ≤ 1)) : ℤ) ≤ M := by exact_mod_cast h3
  have h7 : Multiset.card s ≤ (4 * M - e).toNat := by omega
  refine ⟨fun g hg => ⟨h2 g hg, ?_⟩, h7⟩
  obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem hg
  have h8 := h1' s' fun g hg => h2 g (Multiset.mem_cons_of_mem hg)
  rw [Multiset.map_cons, Multiset.sum_cons] at h4
  rw [Multiset.card_cons] at h7
  have h9 : (Multiset.card s' : ℤ) ≤ (4 * M - e).toNat := by exact_mod_cast (Nat.le_succ _).trans h7
  have h10 := h2 g hg
  linarith

/-! ## 2. Compactness -/

section Compact

variable [T2Space Q] [CompactSpace Q] {J : H.CompatibleJ} {δ : WeightSequence J}

variable (δ) in
/-- **Compactness of the spaces of holomorphic buildings** in the space of stable buildings: for every type `τ` and every `A` the classes of the holomorphic stable buildings of type `τ` with `∫ u*ω ≤ A` are a compact set. -/
def ModuliCompact : Prop :=
  ∀ (τ : Multiset ℤ × ℕ × Multiset (OrbitsStar H) × Multiset (OrbitsStar H)) (A : ℝ),
    IsCompact {z : (buildingsData δ).gct.toGroupoidStr.OrbitSpace | ∃ a : (buildings δ).Obj,
      (buildingsData δ).gct.toGroupoidStr.π a = z ∧ a.1.IsHolomorphic ∧ a.1.type = τ ∧ a.1.totalArea ≤ A}

namespace ModuliCompact

/-- **Bounds for one type**: for the holomorphic buildings of a given type with bounded area the number of floors is bounded, and only finitely many invariants occur, for the buildings and for their lower parts. -/
theorem exists_finite (hc : ModuliCompact δ) (τ : Multiset ℤ × ℕ × Multiset (OrbitsStar H) × Multiset (OrbitsStar H)) (A : ℝ) :
    ∃ (F : Set (Invariants H)) (M : ℕ), F.Finite ∧ ∀ α : Building H 3 (δ.δ 0).δ, α.IsHolomorphic → α.type = τ → α.inv.1.1 ≤ A → α.data.top ≤ M ∧ α.inv ∈ F ∧ α.profile ⊆ F := by
  have key : ∃ (F : Set (Invariants H)) (M : ℕ), F.Finite ∧ ∀ b : (buildings δ).Obj, (buildingsData δ).gct.toGroupoidStr.π b ∈ {z : (buildingsData δ).gct.toGroupoidStr.OrbitSpace | ∃ a : (buildings δ).Obj,
      (buildingsData δ).gct.toGroupoidStr.π a = z ∧ a.1.IsHolomorphic ∧ a.1.type = τ ∧ a.1.totalArea ≤ A} → b.1.data.top ≤ M ∧ b.1.inv ∈ F ∧ b.1.profile ⊆ F := by
    refine (hc τ A).induction_on (p := fun S => ∃ (F : Set (Invariants H)) (M : ℕ), F.Finite ∧ ∀ b : (buildings δ).Obj, (buildingsData δ).gct.toGroupoidStr.π b ∈ S →
      b.1.data.top ≤ M ∧ b.1.inv ∈ F ∧ b.1.profile ⊆ F) ⟨∅, 0, finite_empty, fun b hb => hb.elim⟩ ?_ ?_ ?_
    · rintro S S' hS ⟨F, M, h1, h2⟩
      exact ⟨F, M, h1, fun b hb => h2 b (hS hb)⟩
    · rintro S S' ⟨F, M, h1, h2⟩ ⟨F', M', h1', h2'⟩
      refine ⟨F ∪ F', max M M', h1.union h1', fun b hb => hb.elim (fun h => ?_) fun h => ?_⟩
      · obtain ⟨a1, a2, a3⟩ := h2 b h
        exact ⟨a1.trans (le_max_left _ _), Or.inl a2, a3.trans subset_union_left⟩
      · obtain ⟨a1, a2, a3⟩ := h2' b h
        exact ⟨a1.trans (le_max_right _ _), Or.inr a2, a3.trans subset_union_right⟩
    · rintro _ ⟨a, rfl, -⟩
      refine ⟨_, mem_nhdsWithin_of_mem_nhds (eventually_profile a), insert a.1.inv a.1.profile, a.1.data.top, a.1.finite_profile.insert _, fun b hb => ?_⟩
      obtain ⟨h1, h2, -, h3⟩ := hb b rfl
      exact ⟨h1, Or.inl h2, h3.trans (subset_insert _ _)⟩
  obtain ⟨F, M, h1, h2⟩ := key
  exact ⟨F, M, h1, fun α h3 h4 h5 => h2 (α, none) ⟨(α, none), rfl, h3, h4, α.totalArea_eq.trans_le h5⟩⟩

/-- **A minimal area**: the positive areas `≤ A` of connected closed holomorphic buildings of genus `0` or `1` have a positive lower bound. -/
theorem exists_minArea (hc : ModuliCompact δ) (A : ℝ) : ∃ ħ : ℝ, 0 < ħ ∧ ∀ (γ : Building H 3 (δ.δ 0).δ) (g : ℤ), (g = 0 ∨ g = 1) → γ.IsHolomorphic → γ.type = ({g}, 0, 0, 0) → 0 < γ.inv.1.1 →
    γ.inv.1.1 ≤ A → ħ ≤ γ.inv.1.1 := by
  obtain ⟨F, _, hF, h1⟩ := hc.exists_finite ({0}, 0, 0, 0) A
  obtain ⟨F', _, hF', h1'⟩ := hc.exists_finite ({1}, 0, 0, 0) A
  have h2 : ((fun t : Invariants H => t.1.1) '' (F ∪ F') ∩ Ioi 0).Finite := ((hF.union hF').image _).inter_of_left _
  obtain ⟨ħ, h3, h4⟩ : ∃ ħ : ℝ, 0 < ħ ∧ ∀ x ∈ (fun t : Invariants H => t.1.1) '' (F ∪ F') ∩ Ioi 0, ħ ≤ x := by
    rcases ((fun t : Invariants H => t.1.1) '' (F ∪ F') ∩ Ioi 0).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun x hx => by rw [h] at hx; exact hx.elim⟩
    · obtain ⟨x, hx, h3⟩ := h2.exists_minimal h
      exact ⟨x, hx.2, fun y hy => (le_total x y).elim id fun h => h3 hy h⟩
  refine ⟨ħ, h3, fun γ g hg h5 h6 h7 h8 => h4 _ ⟨⟨γ.inv, ?_, rfl⟩, h7⟩⟩
  rcases hg with rfl | rfl
  exacts [Or.inl (h1 γ h5 h6 h8).2.1, Or.inr (h1' γ h5 h6 h8).2.1]

/-- **Finitely many types**: for a given invariant `t` only finitely many types of holomorphic buildings with the invariant `t` occur. -/
theorem finite_types (hc : ModuliCompact δ) (t : Invariants H) : {τ | ∃ α : Building H 3 (δ.δ 0).δ, α.IsHolomorphic ∧ α.inv = t ∧ α.type = τ}.Finite := by
  classical
  obtain ⟨ħ, h0, hħ⟩ := hc.exists_minArea t.1.1
  let M : ℕ := t.1.2.2 + Multiset.card t.2.1 + Multiset.card t.2.2 + ⌊t.1.1 / ħ⌋₊
  let e : ℤ := t.1.2.1 + Multiset.card t.2.1 + Multiset.card t.2.2
  refine ((finite_genera M e).image fun s => ((s, t.1.2.2, t.2.1, t.2.2) : Multiset ℤ × ℕ × Multiset (OrbitsStar H) × Multiset (OrbitsStar H))).subset ?_
  rintro _ ⟨α, hα, rfl, rfl⟩
  have hB := α.isBuilding
  have hδ := (δ.δ 0).pos
  have hmk : α.inv.1.2.2 = α.data.mark.ncard := congrArg ncard (inter_univ _)
  refine ⟨α.dom.genera, ⟨?_, ?_, ?_⟩, Prod.ext rfl (Prod.ext hmk rfl)⟩
  · intro g hg
    obtain ⟨c, rfl⟩ := Building.mem_genera.1 hg
    exact arithGenus_nonneg _
  · let _ := Fintype.ofFinite α.dom.PieceIdx
    let S : Finset α.dom.PieceIdx := Finset.univ.filter fun c => (α.dom.piece c).arithGenus ≤ 1
    have e1 : Multiset.card (α.dom.genera.filter (· ≤ 1)) = S.card := by
      rw [NodedSurface.genera, Multiset.filter_map, Multiset.card_map]
      rfl
    rw [e1]
    -- the pieces with a marked point or a free puncture
    let T : Set α.dom.PieceIdx := α.dom.pieceOf '' (α.data.mark ∪ α.data.neg ∪ α.data.pos)
    have hT : T.toFinset.card ≤ α.inv.1.2.2 + Multiset.card α.inv.2.1 + Multiset.card α.inv.2.2 := by
      rw [← ncard_eq_toFinset_card', hmk, show Multiset.card α.inv.2.1 = _ from card_labels hB.finite_neg _, show Multiset.card α.inv.2.2 = _ from card_labels hB.finite_pos _]
      refine (ncard_image_le ((hB.finite_mark.union hB.finite_neg).union hB.finite_pos)).trans ((ncard_union_le _ _).trans (Nat.add_le_add_right (ncard_union_le _ _) _))
    -- the areas of the pieces
    have hV := fun c => α.dom.isClopen_piece c
    have hsum : ∀ U : Finset α.dom.PieceIdx, IsClopen (⋃ c ∈ U, α.dom.pieceOf ⁻¹' {c}) ∧ α.data.partArea (⋃ c ∈ U, α.dom.pieceOf ⁻¹' {c}) = ∑ c ∈ U, α.data.partArea (α.dom.pieceOf ⁻¹' {c}) := fun U => by
      induction U using Finset.induction_on with
      | empty =>
        refine ⟨by simpa using isClopen_empty, ?_⟩
        have h := hB.partArea_union le_rfl hδ (V := ∅) (W := ∅) isClopen_empty isClopen_empty (empty_disjoint _)
        rw [union_empty] at h
        simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, Finset.sum_empty]
        linarith
      | insert c U hcU ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert hcU, ← ih.2]
        refine ⟨(hV c).union ih.1, hB.partArea_union le_rfl hδ (hV c) ih.1 (disjoint_left.2 fun x hx hx' => ?_)⟩
        obtain ⟨c', hc', h⟩ := mem_iUnion₂.1 hx'
        obtain rfl : c = c' := (show α.dom.pieceOf x = c from hx).symm.trans h
        exact hcU hc'
    have hcl : ∀ c ∈ S \ T.toFinset, ħ ≤ α.data.partArea (α.dom.pieceOf ⁻¹' {c}) := fun c hcS => by
      rw [Finset.mem_sdiff, mem_toFinset, Finset.mem_filter] at hcS
      obtain ⟨γ, g, h1, h2, h3, h4, h5⟩ := Building.exists_closed _ hα c (fun x hx => ⟨fun h => hcS.2 ⟨x, Or.inl (Or.inr h), hx⟩, fun h => hcS.2 ⟨x, Or.inl (Or.inl h), hx⟩, fun h => hcS.2 ⟨x, Or.inr h, hx⟩⟩)
        hcS.1.2 le_rfl
      exact (hħ γ g h1 h2 h3 h4 (h5.trans (hB.partArea_mono le_rfl hδ (hV c) isClopen_univ (subset_univ _)))).trans h5
    have h1 : ((S \ T.toFinset).card : ℝ) * ħ ≤ α.inv.1.1 := by
      have h2 := Finset.card_nsmul_le_sum _ _ _ hcl
      rw [← (hsum _).2, nsmul_eq_mul] at h2
      exact h2.trans (hB.partArea_mono le_rfl hδ (hsum _).1 isClopen_univ (subset_univ _))
    have h2 : (S \ T.toFinset).card ≤ ⌊α.inv.1.1 / ħ⌋₊ := Nat.le_floor ((le_div_iff₀ h0).2 h1)
    have h3 : S.card ≤ (S \ T.toFinset).card + T.toFinset.card := by
      have := Finset.card_le_card_sdiff_add_card (s := S) (t := T.toFinset)
      omega
    change _ ≤ α.inv.1.2.2 + _ + _ + _
    omega
  · have h := α.euler_eq
    change _ = α.inv.1.2.1 + (Multiset.card α.type.2.2.1 : ℤ) + Multiset.card α.type.2.2.2
    rw [h]
    change _ = (α.dom.genera.map _).sum - _ - _ + _ + _
    ring

/-- **Bounds for one invariant.** -/
theorem exists_finite_inv (hc : ModuliCompact δ) (t : Invariants H) :
    ∃ (F : Set (Invariants H)) (M : ℕ), F.Finite ∧ ∀ α : Building H 3 (δ.δ 0).δ, α.IsHolomorphic → α.inv = t → α.data.top ≤ M ∧ α.profile ⊆ F := by
  choose F M h1 h2 using fun τ => hc.exists_finite τ t.1.1
  have hT := hc.finite_types t
  refine ⟨⋃ τ ∈ {τ | ∃ α : Building H 3 (δ.δ 0).δ, α.IsHolomorphic ∧ α.inv = t ∧ α.type = τ}, F τ, hT.toFinset.sup M, hT.biUnion fun τ _ => h1 τ, fun α h3 h4 => ?_⟩
  obtain ⟨h5, -, h6⟩ := h2 α.type α h3 rfl (congrArg (fun t => t.1.1) h4).le
  exact ⟨h5.trans (Finset.le_sup (f := M) (hT.mem_toFinset.2 ⟨α, h3, h4, rfl⟩)), h6.trans (subset_biUnion_of_mem (u := F) (show α.type ∈ _ from ⟨α, h3, h4, rfl⟩))⟩

/-- **The number of the floors is bounded**: `h(t) < ∞`. -/
theorem maxHeight_lt_top (hc : ModuliCompact δ) (t : Invariants H) : SFT.maxHeight δ t < ⊤ := by
  obtain ⟨F, M, -, h⟩ := hc.exists_finite_inv t
  refine lt_of_le_of_lt (iSup_le fun γ => ?_) (ENat.natCast_lt_top (M + 1))
  exact_mod_cast Nat.succ_le_succ (h γ.1 γ.2.1 γ.2.2).1

/-- **Finitely many first parts**: for a given `t` only finitely many `x` have a decomposition `t = x ∘ y` into invariants of holomorphic buildings or of trivial cylinders. -/
theorem finite_split (hc : ModuliCompact δ) (t : Invariants H) :
    {x : Invariants H | ∃ (y : Invariants H) (i j : ℕ), SFT.IsRealized δ x i ∧ SFT.IsRealized δ y j ∧ x.2.2 = y.2.1 ∧ t = x.comp y}.Finite := by
  obtain ⟨F, M, hF, h⟩ := hc.exists_finite_inv t
  refine ((hF.insert t).insert (Invariants.cyl t.2.1)).subset ?_
  rintro x ⟨y, i, j, hx, hy, hm, rfl⟩
  rcases hx with ⟨-, s, hs, rfl⟩ | ⟨γ, h1, rfl, -⟩
  · exact Or.inl rfl
  · rcases hy with ⟨-, s, hs, rfl⟩ | ⟨γ', h2, rfl, -⟩
    · obtain rfl : γ.inv.2.2 = s := hm
      exact Or.inr (Or.inl (Invariants.comp_cyl _).symm)
    · obtain ⟨N⟩ := Building.exists_matching_of_inv le_rfl (δ.δ 0).pos (δ.δ 0).lt hm
      have h3 := (h _ (Building.isHolomorphic_stack N h1 h2) (Building.inv_stack _ _ N)).2
      refine Or.inr (Or.inr (h3 ⟨γ.data.top, (Building.stackObj le_rfl (δ.δ 0).pos N).2, ?_⟩))
      exact (Building.inv_iso (Building.lowerStackIso le_rfl (δ.δ 0).pos N) le_rfl (δ.δ 0).pos (δ.δ 0).lt)

/-- **Finitely many decompositions into pieces**: for a given `t` only finitely many multisets occur as the invariants of the non-trivial pieces on the floors of a building `α`, holomorphic or not, with invariant `t`, if
the invariant of every piece is that of a holomorphic building. -/
theorem finite_pieces (hc : ModuliCompact δ) (t : Invariants H) :
    {m : Multiset (Invariants H) | ∃ α : Building H 3 (δ.δ 0).δ, α.inv = t ∧ (∀ p : α.floorPieces, SFT.maxHeight δ (Building.pieceBuilding le_rfl (δ.δ 0).pos p).inv ≠ 0) ∧
      m = (Finset.univ : Finset α.floorPieces).val.map fun p => (Building.pieceBuilding le_rfl (δ.δ 0).pos p).inv}.Finite := by
  classical
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 (hc.maxHeight_lt_top t).ne
  have hS := hc.finite_split t
  set S := {x : Invariants H | ∃ (y : Invariants H) (i j : ℕ), SFT.IsRealized δ x i ∧ SFT.IsRealized δ y j ∧ x.2.2 = y.2.1 ∧ t = x.comp y} with hSdef
  -- the invariants of single pieces
  have hP : (⋃ x ∈ S, ⋃ z ∈ S, ({z.1 - x.1} : Set (ℝ × ℤ × ℕ)) ×ˢ (Iic x.2.2 ×ˢ Iic z.2.2)).Finite :=
    hS.biUnion fun x _ => hS.biUnion fun z _ => (finite_singleton _).prod ((finite_Iic _).prod (finite_Iic _))
  refine (finite_multisets hP N).subset ?_
  rintro _ ⟨α, rfl, h, rfl⟩
  refine ⟨fun b hb => ?_, ?_⟩
  · obtain ⟨p, -, rfl⟩ := Multiset.mem_map.1 hb
    obtain ⟨x, y, s, hs, ⟨i, hx⟩, ⟨j, hy⟩, h1, h2, h3⟩ := Building.exists_split h p
    set b := (Building.pieceBuilding le_rfl (δ.δ 0).pos p).inv with hbdef
    obtain ⟨γ, h4, h5⟩ := SFT.maxHeight_ne_zero_iff.1 (h p)
    have hb' : SFT.IsRealized δ (b + Invariants.cyl s) (γ.data.top + 1 + 0) := (show SFT.IsRealized δ b _ from hbdef ▸ h5 ▸ SFT.isRealized_inv_of γ h4).add (SFT.isRealized_cyl hs)
    have hxS : x ∈ S := ⟨_, i, _, hx, hb'.comp hy h2.symm, h1, h3⟩
    have hzS : x.comp (b + Invariants.cyl s) ∈ S := ⟨y, _, j, hx.comp hb' h1, hy, h2.symm, by rw [Invariants.comp_assoc]; exact h3⟩
    refine mem_biUnion hxS (mem_biUnion hzS ⟨?_, ?_, ?_⟩)
    · change b.1 = x.1 + (b.1 + 0) - x.1
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change b.1.1 = x.1.1 + (b.1.1 + 0) - x.1.1
        ring
      · change b.1.2.1 = x.1.2.1 + (b.1.2.1 + 0) - x.1.2.1
        ring
      · change b.1.2.2 = x.1.2.2 + (b.1.2.2 + 0) - x.1.2.2
        omega
    · exact (Multiset.le_add_right _ _).trans h1.ge
    · exact Multiset.le_add_right _ _
  · rw [Multiset.card_map]
    have h1 := Building.card_floorPieces_le h
    rw [← hN] at h1
    change Fintype.card α.floorPieces ≤ N
    exact_mod_cast h1

end ModuliCompact

end Compact

end SFT
