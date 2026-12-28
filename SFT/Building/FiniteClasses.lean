import SFT.Building.PeriodBound
import SFT.Perturbation.InductionClasses

/-!
# Finitely many classes with bounded periods, genus and area

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.4 and 3.5; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), Section 2.2: the
Hamiltonian `H` is a formal sum over the classes of curves; here it is shown that below a given bound only finitely many classes occur.

Let `Q` be closed, all periodic orbits non-degenerate, and let the spaces of holomorphic buildings be compact (`ModuliCompact`). The last condition holds for `2 ≤ n` by `moduliCompact` in `SFT/Compactness/CompactnessTheorem.lean`.

* `Building.card_small_genera_le`: the number of the connected pieces of genus `≤ 1` of a holomorphic building of area `≤ A` is at most `m + #N + #P + A/ħ`.
* **`ModuliCompact.finite_types_le`**: for given `χ`, `m`, `N`, `P` and `A` only finitely many types of holomorphic buildings with area `≤ A` occur. (`ModuliCompact.finite_types` is for one area.)
* `ModuliCompact.finite_inv_le`: and only finitely many areas `≤ A`.
* **`ModuliCompact.finite_classes_le`**: for every `C` there are only finitely many classes `a` of genera `≥ 0` with at most `m` marked points, for which there is a holomorphic building with the invariant of `a` and `T(P) + ∑ g + A ≤ C`.
  Neither `a` nor the holomorphic building has to be connected, and the holomorphic building may be of another type.
* **`ModuliCompact.finite_isoClasses_le`**: the same for isomorphism classes of buildings, if in each class of `BClass H` only finitely many are counted.
* `ModuliCompact.finite_pairs`: finitely many pairs of classes with bounded total area and genera, bounded periods at the positive ends of the upper class, and at the lower class a bound by the periods at the negative ends of the upper one.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
  [T2Space Q] [CompactSpace Q] {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. The number of the small pieces -/

/-- **The pieces of genus `≤ 1`**: if the positive areas of the connected closed holomorphic buildings of genus `0` and `1`, below the area of `α`, are at least `ħ`, then `α` has at most `m + #N + #P + A/ħ` pieces of genus `≤ 1`. -/
theorem Building.card_small_genera_le {ħ : ℝ} (h0 : 0 < ħ) {α : Building H 3 (δ.δ 0).δ} (hα : α.IsHolomorphic)
    (hħ : ∀ (γ : Building H 3 (δ.δ 0).δ) (g : ℤ), (g = 0 ∨ g = 1) → γ.IsHolomorphic → γ.type = ({g}, 0, 0, 0) → 0 < γ.inv.1.1 → γ.inv.1.1 ≤ α.inv.1.1 → ħ ≤ γ.inv.1.1) :
    Multiset.card (α.type.1.filter (· ≤ 1)) ≤ α.inv.1.2.2 + Multiset.card α.inv.2.1 + Multiset.card α.inv.2.2 + ⌊α.inv.1.1 / ħ⌋₊ := by
  classical
  have hB := α.isBuilding
  have hδ := (δ.δ 0).pos
  have hmk : α.inv.1.2.2 = α.data.mark.ncard := congrArg ncard (inter_univ _)
  let _ := Fintype.ofFinite α.dom.PieceIdx
  let S : Finset α.dom.PieceIdx := Finset.univ.filter fun c => (α.dom.piece c).arithGenus ≤ 1
  have e1 : Multiset.card (α.dom.genera.filter (· ≤ 1)) = S.card := by
    rw [NodedSurface.genera, Multiset.filter_map, Multiset.card_map]
    rfl
  change Multiset.card (α.dom.genera.filter (· ≤ 1)) ≤ _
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
  omega

theorem Building.genera_nonneg {k : ℕ} {δ : OrbitsStar H → ℝ} (α : Building H k δ) : ∀ g ∈ α.type.1, 0 ≤ g := fun g hg => by
  obtain ⟨c, rfl⟩ := Building.mem_genera.1 hg
  exact arithGenus_nonneg _

theorem Building.area_nonneg (α : Building H 3 (δ.δ 0).δ) : 0 ≤ α.inv.1.1 := (α.isBuilding.partArea_nonneg le_rfl (δ.δ 0).pos isClopen_univ).1

/-! ## 2. Finitely many types for all areas below a bound -/

namespace ModuliCompact

/-- A bound of the number of the pieces of genus `≤ 1`, the same for all holomorphic buildings with area `≤ A` and at most `m` marked points and free punctures. -/
theorem exists_card_small_le (hc : ModuliCompact δ) (A : ℝ) (m : ℕ) : ∃ M : ℕ, ∀ α : Building H 3 (δ.δ 0).δ, α.IsHolomorphic → α.inv.1.1 ≤ A →
    α.inv.1.2.2 + Multiset.card α.inv.2.1 + Multiset.card α.inv.2.2 ≤ m → Multiset.card (α.type.1.filter (· ≤ 1)) ≤ M := by
  obtain ⟨ħ, h0, hħ⟩ := hc.exists_minArea A
  refine ⟨m + ⌊A / ħ⌋₊, fun α hα h1 h2 => (Building.card_small_genera_le h0 hα fun γ g a1 a2 a3 a4 a5 => hħ γ g a1 a2 a3 a4 (a5.trans h1)).trans (add_le_add h2 ?_)⟩
  exact Nat.floor_le_floor (div_le_div_of_nonneg_right h1 h0.le)

/-- **Finitely many types for all areas `≤ A`**: for given Euler characteristic and number of marked points `c = (χ, m)`, and for given free ends `e = (N, P)`. -/
theorem finite_types_le (hc : ModuliCompact δ) (c : ℤ × ℕ) (e : Multiset (OrbitsStar H) × Multiset (OrbitsStar H)) (A : ℝ) :
    {τ | ∃ α : Building H 3 (δ.δ 0).δ, α.IsHolomorphic ∧ α.inv.1.2 = c ∧ α.inv.2 = e ∧ α.inv.1.1 ≤ A ∧ α.type = τ}.Finite := by
  obtain ⟨M, hM⟩ := hc.exists_card_small_le A (c.2 + Multiset.card e.1 + Multiset.card e.2)
  refine ((finite_genera M (c.1 + Multiset.card e.1 + Multiset.card e.2)).image fun s => ((s, c.2, e.1, e.2) : Multiset ℤ × ℕ × Multiset (OrbitsStar H) × Multiset (OrbitsStar H))).subset ?_
  rintro _ ⟨α, hα, rfl, rfl, hA, rfl⟩
  have hmk : α.inv.1.2.2 = α.data.mark.ncard := congrArg ncard (inter_univ _)
  refine ⟨α.type.1, ⟨α.genera_nonneg, hM α hα hA le_rfl, ?_⟩, Prod.ext rfl (Prod.ext hmk rfl)⟩
  rw [α.euler_eq]
  change _ = (α.type.1.map _).sum - _ - _ + (Multiset.card α.type.2.2.1 : ℤ) + Multiset.card α.type.2.2.2
  ring

/-- **Finitely many invariants, so finitely many areas `≤ A`**, for given `(χ, m)` and `(N, P)`. -/
theorem finite_inv_le (hc : ModuliCompact δ) (c : ℤ × ℕ) (e : Multiset (OrbitsStar H) × Multiset (OrbitsStar H)) (A : ℝ) :
    {t : Invariants H | t.1.2 = c ∧ t.2 = e ∧ t.1.1 ≤ A ∧ SFT.maxHeight δ t ≠ 0}.Finite := by
  choose F M h1 h2 using fun τ => hc.exists_finite τ A
  refine ((hc.finite_types_le c e A).biUnion fun τ _ => h1 τ).subset ?_
  rintro t ⟨a1, a2, a3, a4⟩
  obtain ⟨α, hα, rfl⟩ := SFT.maxHeight_ne_zero_iff.1 a4
  exact mem_biUnion (show α.type ∈ _ from ⟨α, hα, a1, a2, a3, rfl⟩) (h2 _ α hα rfl a3).2.1

/-! ## 3. Finitely many classes -/

/-- **Finitely many classes with bounded periods, genus and area.** For every `C` and every `m` there are only finitely many classes `a = (genera, #marked points, N, P, A)` with genera `≥ 0` and at most `m` marked points, for which there
is a holomorphic building with the invariant of `a` and `T(P) + ∑ g + A ≤ C`. The holomorphic building may be of another type, for example not connected. -/
theorem finite_classes_le (hc : ModuliCompact δ) (hN : H.IsNondegenerate) (m : ℕ) (C : ℝ) :
    {a : BClass H | (∀ g ∈ a.1.1, 0 ≤ g) ∧ a.1.2.1 ≤ m ∧ SFT.maxHeight δ a.inv ≠ 0 ∧ totalPeriod a.1.2.2.2 + (a.1.1.sum : ℝ) + a.2 ≤ C}.Finite := by
  classical
  obtain ⟨K, hK0, hK⟩ := exists_period_bound J
  have hP := finite_totalPeriod_le (H := H) hN C
  have hNe := finite_totalPeriod_le (H := H) hN (C + K * C)
  -- the numbers of the ends are bounded
  obtain ⟨p, hp⟩ : ∃ p : ℕ, ∀ s ∈ {s : Multiset (OrbitsStar H) | none ∉ s ∧ totalPeriod s ≤ C}, Multiset.card s ≤ p := by
    obtain ⟨p, hp⟩ := (hP.image Multiset.card).bddAbove
    exact ⟨p, fun s hs => hp ⟨s, hs, rfl⟩⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, ∀ s ∈ {s : Multiset (OrbitsStar H) | none ∉ s ∧ totalPeriod s ≤ C + K * C}, Multiset.card s ≤ q := by
    obtain ⟨q, hq⟩ := (hNe.image Multiset.card).bddAbove
    exact ⟨q, fun s hs => hq ⟨s, hs, rfl⟩⟩
  obtain ⟨M, hM⟩ := hc.exists_card_small_le C (m + q + p)
  -- finitely many types
  have hS := finite_multisets (finite_Icc (0 : ℤ) ⌊C⌋) (M + ⌊C⌋.toNat)
  have hT := hS.prod ((finite_Iic m).prod (hNe.prod hP))
  refine ((hT.biUnion fun τ _ => (hc.finite_inv_le ((τ.1.map fun g => 2 - 2 * g).sum - Multiset.card τ.2.2.1 - Multiset.card τ.2.2.2, τ.2.1) (τ.2.2.1, τ.2.2.2) C).image fun t => ((τ, t.1.1) : BClass H))).subset ?_
  rintro a ⟨a1, a2, a3, a4⟩
  obtain ⟨γ, hγ, h1⟩ := SFT.maxHeight_ne_zero_iff.1 a3
  have eA : γ.inv.1.1 = a.2 := congrArg (fun t => t.1.1) h1
  have eχ : γ.inv.1.2.1 = (a.1.1.map fun g => 2 - 2 * g).sum - Multiset.card a.1.2.2.1 - Multiset.card a.1.2.2.2 := congrArg (fun t => t.1.2.1) h1
  have em : γ.inv.1.2.2 = a.1.2.1 := congrArg (fun t => t.1.2.2) h1
  have eN : γ.inv.2.1 = a.1.2.2.1 := congrArg (fun t => t.2.1) h1
  have eP : γ.inv.2.2 = a.1.2.2.2 := congrArg (fun t => t.2.2) h1
  have hA0 : 0 ≤ a.2 := eA ▸ γ.area_nonneg
  have hs0 : 0 ≤ a.1.1.sum := Multiset.sum_nonneg a1
  have hs0' : (0 : ℝ) ≤ a.1.1.sum := by exact_mod_cast hs0
  have hP0 := totalPeriod_nonneg a.1.2.2.2
  have hAC : a.2 ≤ C := by linarith
  have hPm : a.1.2.2.2 ∈ {s : Multiset (OrbitsStar H) | none ∉ s ∧ totalPeriod s ≤ C} := ⟨eP ▸ γ.none_notMem_pos, by linarith⟩
  have hNm : a.1.2.2.1 ∈ {s : Multiset (OrbitsStar H) | none ∉ s ∧ totalPeriod s ≤ C + K * C} := by
    refine ⟨eN ▸ γ.none_notMem_neg, ?_⟩
    have h2 := (abs_le.1 (hK δ γ hγ)).1
    rw [eN, eP, eA] at h2
    have h3 := mul_le_mul_of_nonneg_left hAC hK0
    linarith
  -- the number of the genera
  have hsC : a.1.1.sum ≤ ⌊C⌋ := Int.le_floor.2 (by linarith)
  have hcard : Multiset.card a.1.1 ≤ M + ⌊C⌋.toNat := by
    have h2 := hM γ hγ (eA ▸ hAC) (by rw [em, eN, eP]; exact add_le_add (add_le_add a2 (hq _ hNm)) (hp _ hPm))
    have h3 : (a.1.1.map fun g => 2 - 2 * g).sum = (γ.type.1.map fun g => 2 - 2 * g).sum := by
      have h4 := γ.euler_eq
      rw [eχ, show γ.type.2.2.1 = a.1.2.2.1 from eN, show γ.type.2.2.2 = a.1.2.2.2 from eP] at h4
      linarith
    have h5 : ∀ s : Multiset ℤ, (s.map fun g => 2 - 2 * g).sum = 2 * (Multiset.card s : ℤ) - 2 * s.sum := fun s => by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons g s ih => rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Multiset.sum_cons, ih]; push_cast; ring
    have h6 : ∀ s : Multiset ℤ, (∀ g ∈ s, 0 ≤ g) → (s.map fun g => 2 - 2 * g).sum ≤ 2 * (Multiset.card (s.filter (· ≤ 1)) : ℤ) := fun s => by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons g s ih =>
        intro h
        have h7 := ih fun g hg => h g (Multiset.mem_cons_of_mem hg)
        have h8 := h g (Multiset.mem_cons_self g s)
        by_cases hg : g ≤ 1
        · rw [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons_of_pos (p := (· ≤ 1)) _ hg, Multiset.card_cons]; push_cast; linarith
        · rw [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons_of_neg (p := (· ≤ 1)) _ hg]; push Not at hg; linarith
    have h9 := h6 _ γ.genera_nonneg
    rw [← h3, h5] at h9
    omega
  have hg : ∀ g ∈ a.1.1, g ∈ Icc (0 : ℤ) ⌊C⌋ := fun g hg => ⟨a1 g hg, (Multiset.single_le_sum a1 g hg).trans hsC⟩
  exact mem_biUnion (show a.1 ∈ _ from ⟨⟨hg, hcard⟩, a2, hNm, hPm⟩) ⟨a.inv, ⟨rfl, rfl, hAC, a3⟩, rfl⟩

/-- **Finitely many isomorphism classes with bounded periods, genus and area**: `S` is a set of isomorphism classes of buildings with at most `m` marked points, such that for the invariant of each of them there is a holomorphic building,
and such that every class `a` of `BClass H` contains only finitely many elements of `S`. -/
theorem finite_isoClasses_le (hc : ModuliCompact δ) (hN : H.IsNondegenerate) (m : ℕ) (S : Set (Quotient (CategoryTheory.isIsomorphicSetoid (Building H 3 (δ.δ 0).δ))))
    (h1 : ∀ z ∈ S, z.out.cls.1.2.1 ≤ m ∧ SFT.maxHeight δ z.out.inv ≠ 0) (h2 : ∀ a : BClass H, {z ∈ S | z.out.cls = a}.Finite) (C : ℝ) :
    {z ∈ S | totalPeriod z.out.cls.1.2.2.2 + (z.out.cls.1.1.sum : ℝ) + z.out.cls.2 ≤ C}.Finite := by
  refine ((hc.finite_classes_le hN m C).biUnion fun a _ => h2 a).subset fun z hz => ?_
  exact mem_biUnion (show z.out.cls ∈ _ from ⟨z.out.genera_nonneg, (h1 z hz.1).1, by rw [z.out.inv_cls]; exact (h1 z hz.1).2, hz.2⟩) ⟨hz.1, rfl⟩

/-- **Finitely many pairs of classes**: `b` below and `c` above, both with genera `≥ 0`, at most `m` marked points and with the invariant of a holomorphic building. The areas together are `≤ A`, the genera `≤ G`, the periods at the positive
ends of `c` are `≤ T`, and the periods at the positive ends of `b` are at most `T` and the periods at the negative ends of `c`. This is so if `b` and `c` are joined at a part of the positive ends of `b` and the negative ends of `c`, and the
class of the joined building is given. -/
theorem finite_pairs (hc : ModuliCompact δ) (hN : H.IsNondegenerate) (m : ℕ) (A G T : ℝ) :
    {x : BClass H × BClass H | ((∀ g ∈ x.1.1.1, 0 ≤ g) ∧ x.1.1.2.1 ≤ m ∧ SFT.maxHeight δ x.1.inv ≠ 0) ∧ ((∀ g ∈ x.2.1.1, 0 ≤ g) ∧ x.2.1.2.1 ≤ m ∧ SFT.maxHeight δ x.2.inv ≠ 0) ∧ x.1.2 + x.2.2 ≤ A ∧
      (x.1.1.1.sum : ℝ) ≤ G ∧ (x.2.1.1.sum : ℝ) ≤ G ∧ totalPeriod x.2.1.2.2.2 ≤ T ∧ totalPeriod x.1.1.2.2.2 ≤ T + totalPeriod x.2.1.2.2.1}.Finite := by
  obtain ⟨K, hK0, hK⟩ := exists_period_bound J
  refine ((hc.finite_classes_le hN m (T + (T + K * A) + G + A)).prod (hc.finite_classes_le hN m (T + G + A))).subset ?_
  rintro ⟨b, c⟩ ⟨⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩, h1, h2, h3, h4, h5⟩
  obtain ⟨γ, hγ, e⟩ := SFT.maxHeight_ne_zero_iff.1 b3
  obtain ⟨γ', hγ', e'⟩ := SFT.maxHeight_ne_zero_iff.1 c3
  have hb : 0 ≤ b.2 := (congrArg (fun t => t.1.1) e : γ.inv.1.1 = b.2) ▸ γ.area_nonneg
  have hc' : 0 ≤ c.2 := (congrArg (fun t => t.1.1) e' : γ'.inv.1.1 = c.2) ▸ γ'.area_nonneg
  have h6 := (abs_le.1 (hK δ γ' hγ')).1
  rw [e'] at h6
  change -(K * c.2) ≤ totalPeriod c.1.2.2.2 - totalPeriod c.1.2.2.1 at h6
  simp only at h1 h2 h3 h4 h5
  have h7 : K * c.2 ≤ K * A := mul_le_mul_of_nonneg_left (by linarith) hK0
  exact ⟨⟨b1, b2, b3, by linarith⟩, ⟨c1, c2, c3, by linarith⟩⟩

end ModuliCompact

end SFT
