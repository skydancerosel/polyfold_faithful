import SFT.Building.FiltrationPeriods
import SFT.Building.FiltrationOrbits
import SFT.Building.FiltrationFinite

/-!
# The bound of the height for contact forms

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.4 and 3.5. Let `ω = dλ`, for example for a contact form `λ`, on a closed manifold, with all periodic orbits non-degenerate.

* `totalPeriod`: the sum of the periods of a family of periodic orbits.
* **`IsBuilding.partArea_eq_periods`**: `∫_W u*dλ = ∑ T(positive punctures in W) - ∑ T(negative punctures in W)` for `W` open and closed.
* `IsBuilding.totalPeriod_le`: on every floor the sum of the periods at the positive punctures is at most the sum at the free positive punctures of the building.
* **`exists_area_quantum`**: for a given bound of the free positive periods, the area of a component of a stable building is `0` or at least `ħ > 0`.
* **`exists_height_bound`**: `(d + 1) ħ ≤ (-χ + m) ħ + 3 A` for all stable buildings with the invariant `t = ((A, χ, m), N, P)`, holomorphic or not; here `d + 1` is the number of the floors.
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

/-! ## 1. Periods -/

/-- The period of a periodic orbit, `0` for the symbol of the nodes. -/
def period : OrbitsStar H → ℝ
  | none => 0
  | some P => P.1.T

theorem period_nonneg (o : OrbitsStar H) : 0 ≤ period o := by
  cases o with
  | none => exact le_rfl
  | some P => exact P.1.T_pos.le

/-- The sum of the periods. -/
def totalPeriod (s : Multiset (OrbitsStar H)) : ℝ := (s.map period).sum

theorem totalPeriod_add (s s' : Multiset (OrbitsStar H)) : totalPeriod (s + s') = totalPeriod s + totalPeriod s' := by
  rw [totalPeriod, Multiset.map_add, Multiset.sum_add]; rfl

theorem totalPeriod_nonneg (s : Multiset (OrbitsStar H)) : 0 ≤ totalPeriod s :=
  Multiset.sum_nonneg fun x hx => by obtain ⟨o, -, rfl⟩ := Multiset.mem_map.1 hx; exact period_nonneg o

theorem totalPeriod_mono {s s' : Multiset (OrbitsStar H)} (h : s ≤ s') : totalPeriod s ≤ totalPeriod s' := by
  obtain ⟨r, rfl⟩ := Multiset.le_iff_exists_add.1 h
  rw [totalPeriod_add]
  linarith [totalPeriod_nonneg r]

theorem totalPeriod_labels {S : Type*} {A : Set S} (hA : A.Finite) (f : S → OrbitsStar H) : totalPeriod (labels A f) = ∑ x ∈ hA.toFinset, period (f x) := by
  classical
  rw [totalPeriod, labels, dif_pos hA, Multiset.map_map]; rfl

theorem totalPeriod_labels_mono {S : Type*} {A A' : Set S} (hA' : A'.Finite) (h : A ⊆ A') (f : S → OrbitsStar H) : totalPeriod (labels A f) ≤ totalPeriod (labels A' f) := by
  rw [totalPeriod_labels (hA'.subset h), totalPeriod_labels hA']
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finite.toFinset_subset_toFinset.2 h) fun x _ _ => period_nonneg _

/-- **Finitely many families of periodic orbits with a bounded sum of the periods.** -/
theorem finite_totalPeriod_le [T2Space Q] [CompactSpace Q] (hN : H.IsNondegenerate) (C : ℝ) : {s : Multiset (OrbitsStar H) | none ∉ s ∧ totalPeriod s ≤ C}.Finite := by
  have hF := finite_orbits_le (H := H) hN C
  obtain ⟨τ, hτ, h1⟩ : ∃ τ : ℝ, 0 < τ ∧ ∀ P ∈ {P : orbits H | P.1.T ≤ C}, τ ≤ P.1.T := by
    rcases ({P : orbits H | P.1.T ≤ C}).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun P hP => absurd hP (h ▸ notMem_empty P)⟩
    · obtain ⟨P, -, h2⟩ := hF.exists_minimalFor (fun P : orbits H => P.1.T) _ h
      exact ⟨P.1.T, P.1.T_pos, fun P' hP' => (le_total P.1.T P'.1.T).elim id fun h3 => h2 hP' h3⟩
  refine (finite_multisets (hF.image some) ⌊C / τ⌋₊).subset fun s hs => ?_
  have h2 : ∀ x ∈ s, ∃ P : orbits H, P.1.T ≤ C ∧ some P = x := fun x hx => by
    cases x with
    | none => exact absurd hx hs.1
    | some P =>
      refine ⟨P, le_trans ?_ hs.2, rfl⟩
      have h3 := totalPeriod_mono (Multiset.singleton_le.2 hx)
      simpa [totalPeriod, period] using h3
  refine ⟨h2, Nat.le_floor ?_⟩
  rw [le_div_iff₀ hτ, ← nsmul_eq_mul]
  refine le_trans ?_ hs.2
  have h3 := Multiset.card_nsmul_le_sum (s := s.map period) (a := τ) fun x hx => by
    obtain ⟨o, ho, rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨P, hP, rfl⟩ := h2 o ho
    exact h1 P hP
  rwa [Multiset.card_map] at h3

namespace BuildingData

variable {X : NodedSurface} {B : BuildingData H X} {k : ℕ} {δ : OrbitsStar H → ℝ}

/-! ## 2. The area in terms of the periods -/

/-- **`∫_W u*dλ` is the sum of the periods at the positive punctures minus the sum at the negative punctures**, for `ω = dλ` and `W` open and closed. -/
theorem IsBuilding.partArea_eq_periods [T2Space Q] [CompactSpace Q] (hom : H.om = dForm H.lam) (hB : B.IsBuilding k δ) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) {W : Set X.S} (hW : IsClopen W) :
    B.partArea W = totalPeriod (labels (B.posAll ∩ W) B.orbit) - totalPeriod (labels (B.negAll ∩ W) B.orbit) := by
  classical
  obtain ⟨x₀, -, -⟩ := hB.nontrivial 0 (Nat.zero_le _)
  have h1 := (hB.isEndMap hk hδ).cutMap (q₀ := B.u x₀) hW
  have hf1 : (B.posAll ∩ W).Finite := hB.finite_punct.subset fun x hx => Or.inl hx.1
  have hf2 : (B.negAll ∩ W).Finite := hB.finite_punct.subset fun x hx => Or.inr hx.1
  have h2 := h1.integral_eq_periods hom hk (ε := fun x => if x ∈ B.posAll then 1 else -1) (T := fun x => period (B.orbit x)) fun x hx => ?_
  · rw [pullOm_cutMap hW] at h2
    refine h2.trans ?_
    have hd : Disjoint hf1.toFinset hf2.toFinset := Finite.disjoint_toFinset.2 (hB.disjoint_punct.mono inter_subset_left inter_subset_left)
    have e : h1.finite_P.toFinset = hf1.toFinset.disjUnion hf2.toFinset hd := by
      ext x; simp only [Finite.mem_toFinset, Finset.mem_disjUnion, punct, mem_inter_iff, mem_union]; tauto
    rw [e, Finset.sum_disjUnion, totalPeriod_labels hf1, totalPeriod_labels hf2, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun x hx => ?_
      rw [if_pos ((Finite.mem_toFinset _).1 hx).1, one_mul]
    · refine Finset.sum_congr rfl fun x hx => ?_
      rw [if_neg fun h => disjoint_left.1 hB.disjoint_punct h ((Finite.mem_toFinset _).1 hx).1, neg_one_mul]
  · have ha : ∀ᶠ y in 𝓝[≠] x, ContinuousAt B.a y := (hB.eventually_punct x).mono fun y hy => (hB.continuousAt hy.1).1
    obtain ⟨R, hR⟩ := hB.exists_orbit hx.1
    have hc : ∀ᶠ y in 𝓝[≠] x, cutMap W (B.u x₀) B.u y = B.u y := nhdsWithin_le_nhds (cutMap_eventuallyEq hW hx.2)
    by_cases hp : x ∈ B.posAll
    · refine ⟨_, R.1, B.a, ?_, hδ (some R), R.2, ha, ?_, by rw [hR]; rfl⟩
      · rw [if_pos hp]; exact Or.inl rfl
      · rw [if_pos hp]; exact (hB.end_pos x hp R hR).congr (hδ _).le (Eventually.of_forall fun _ => rfl) hc
    · refine ⟨_, R.1, B.a, ?_, hδ (some R), R.2, ha, ?_, by rw [hR]; rfl⟩
      · rw [if_neg hp]; exact Or.inr rfl
      · rw [if_neg hp]; exact (hB.end_neg x (hx.1.resolve_left hp) R hR).congr (hδ _).le (Eventually.of_forall fun _ => rfl) hc

/-! ## 3. The periods on the floors -/

/-- The periodic orbits at an interface, read from below and from above. -/
theorem IsBuilding.labels_floor_succ (hB : B.IsBuilding k δ) {i : ℕ} (hi : i < B.top) :
    labels (B.negAll ∩ {x | B.floor x = i + 1}) B.orbit = labels (B.posAll ∩ {x | B.floor x = i}) B.orbit := by
  classical
  have h1 : ∀ z ∈ B.posAll ∩ {x | B.floor x = i}, ∃ z', B.IsIface z z' := fun z hz => hz.1.resolve_left fun h => by
    have h2 := hB.floor_pos z h
    have h3 : B.floor z = i := hz.2
    omega
  choose! g hg using h1
  have hinj : InjOn g (B.posAll ∩ {x | B.floor x = i}) := fun z hz w hw e => by
    have h2 := X.disjoint _ (hg z hz).1 _ (hg w hw).1 (g z) (Sym2.mem_mk_right _ _) (e ▸ Sym2.mem_mk_right _ _)
    have h3 := (hg z hz).2
    have h4 := (hg w hw).2
    rcases Sym2.eq_iff.1 h2 with ⟨e1, -⟩ | ⟨e1, -⟩
    · exact e1
    · rw [← e1] at h4; have h5 : B.floor z = i := hz.2; have h6 : B.floor w = i := hw.2; omega
  have himg : g '' (B.posAll ∩ {x | B.floor x = i}) = B.negAll ∩ {x | B.floor x = i + 1} := by
    ext z'
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨Or.inr ⟨z, hg z hz⟩, by have := (hg z hz).2; have h5 : B.floor z = i := hz.2; change B.floor (g z) = i + 1; omega⟩
    · rintro ⟨h | ⟨z, hz⟩, h2⟩
      · have := hB.floor_neg z' h
        have h2 : B.floor z' = i + 1 := h2
        omega
      · have h2 : B.floor z' = i + 1 := h2
        have h3 := hz.2
        have h4 : z ∈ B.posAll ∩ {x | B.floor x = i} := ⟨Or.inr ⟨z', hz⟩, show B.floor z = i by omega⟩
        refine ⟨z, h4, ?_⟩
        have h5 := X.disjoint _ (hg z h4).1 _ hz.1 z (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
        rcases Sym2.eq_iff.1 h5 with ⟨-, e⟩ | ⟨e1, e2⟩
        · exact e
        · rw [e1] at h3; omega
  rw [← himg]
  exact labels_image hinj fun z hz => (hB.orbit_iface _ _ (hg z hz)).symm

theorem IsBuilding.isClopen_level (hB : B.IsBuilding k δ) (i : ℕ) : IsClopen {x | B.floor x = i} := ⟨⟨hB.floor_const {j | j ≠ i}⟩, hB.floor_const {i}⟩

/-- **On every floor the sum of the periods at the positive punctures is at most the sum at the free positive punctures.** -/
theorem IsBuilding.totalPeriod_le [T2Space Q] [CompactSpace Q] (hom : H.om = dForm H.lam) (hB : B.IsBuilding k δ) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (j : ℕ) :
    ∀ i, i + j = B.top → totalPeriod (labels (B.posAll ∩ {x | B.floor x = i}) B.orbit) ≤ totalPeriod (labels B.pos B.orbit) := by
  induction j with
  | zero =>
    intro i hi
    refine totalPeriod_labels_mono hB.finite_pos ?_ _
    rintro z ⟨h | ⟨z', h⟩, h2⟩
    · exact h
    · have h3 := h.2
      have h4 := hB.floor_le z'
      have h2 : B.floor z = i := h2
      omega
  | succ j ih =>
    intro i hi
    have h1 := ih (i + 1) (by omega)
    have h2 := hB.partArea_eq_periods hom hk hδ (hB.isClopen_level (i + 1))
    have h3 := (hB.partArea_nonneg hk hδ (hB.isClopen_level (i + 1))).1
    rw [hB.labels_floor_succ (by omega : i < B.top)] at h2
    linarith

theorem IsBuilding.none_notMem_labels (hB : B.IsBuilding k δ) {A : Set X.S} (hA : A ⊆ B.punct) : none ∉ labels A B.orbit := fun h => by
  obtain ⟨x, hx, h1⟩ := (mem_labels (hB.finite_punct.subset hA)).1 h
  exact (hB.orbit_none x).1 h1 (hA hx)

/-- `-χ + #(special points) ≥ -2` for a component. -/
theorem neg_two_le_stabNumber (x : X.S) : -2 ≤ B.stabNumber x := by
  rw [stabNumber, compWeight]
  have : (0 : ℤ) ≤ (NodalSurface.genusOf (connectedComponent x) ⟨x, mem_connectedComponent⟩ : ℤ) := Int.natCast_nonneg _
  have h2 : (0 : ℤ) ≤ ((B.special ∩ connectedComponent x).ncard : ℤ) := Int.natCast_nonneg _
  linarith

/-- The area as a sum over the components. -/
theorem IsBuilding.partArea_univ_eq_sum [T2Space Q] [Fintype (ConnectedComponents X.S)] (hB : B.IsBuilding k δ) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) :
    B.partArea univ = ∑ C : ConnectedComponents X.S, B.area (C.out : X.S) := by
  classical
  obtain ⟨x₀, -, -⟩ := hB.nontrivial 0 (Nat.zero_le _)
  have hne : Nonempty X.S := ⟨x₀⟩
  obtain ⟨s, -, s2, s3⟩ := sum_components (hB.integrable hk hδ hne) isClopen_univ
  have h2 : B.partArea univ = ∑ y ∈ s, B.area y := s3
  rw [h2]
  have harea : ∀ {x y : X.S}, y ∈ connectedComponent x → B.area y = B.area x := fun h => by rw [area, area, connectedComponent_eq h]
  refine Finset.sum_bij (fun y _ => ConnectedComponents.mk y) (fun _ _ => Finset.mem_univ _) (fun y hy y' hy' he => ?_) (fun C _ => ?_) fun y _ => ?_
  · obtain ⟨w, -, hw⟩ := s2 y (mem_univ _)
    exact (hw y ⟨hy, mem_connectedComponent⟩).trans (hw y' ⟨hy', ConnectedComponents.coe_eq_coe'.1 he⟩).symm
  · obtain ⟨w, ⟨hw, hw'⟩, -⟩ := s2 (C.out : X.S) (mem_univ _)
    exact ⟨w, hw, (ConnectedComponents.coe_eq_coe'.2 hw').symm.trans (Quotient.out_eq C)⟩
  · exact (harea (out_mem_component y)).symm

end BuildingData

/-! ## 4. The bound -/

section Bound

variable [T2Space Q] [CompactSpace Q] {k : ℕ} {δ : OrbitsStar H → ℝ}

/-- **The areas of the components are `0` or at least `ħ`**, for all stable buildings with a bounded sum of the periods at the free positive punctures. -/
theorem exists_area_quantum (hom : H.om = dForm H.lam) (hN : H.IsNondegenerate) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (C : ℝ) :
    ∃ ħ : ℝ, 0 < ħ ∧ ∀ α : Building H k δ, totalPeriod (labels α.data.pos α.data.orbit) ≤ C → ∀ x, α.data.area x = 0 ∨ ħ ≤ α.data.area x := by
  classical
  have hS := finite_totalPeriod_le (H := H) hN C
  set D : Set ℝ := {d | 0 < d} ∩ image2 (fun s s' => totalPeriod s - totalPeriod s') {s : Multiset (OrbitsStar H) | none ∉ s ∧ totalPeriod s ≤ C} {s : Multiset (OrbitsStar H) | none ∉ s ∧ totalPeriod s ≤ C} with hD
  have hDf : D.Finite := (hS.image2 _ hS).subset inter_subset_right
  obtain ⟨ħ, h0, h1⟩ : ∃ ħ : ℝ, 0 < ħ ∧ ∀ d ∈ D, ħ ≤ d := by
    rcases D.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun d hd => absurd hd (h ▸ notMem_empty d)⟩
    · obtain ⟨d, hd, h2⟩ := hDf.exists_minimalFor id _ h
      exact ⟨d, hd.1, fun d' hd' => (le_total d d').elim id fun h3 => h2 hd' h3⟩
  refine ⟨ħ, h0, fun α hα x => ?_⟩
  have hB := α.isBuilding
  rcases (hB.area_nonneg x).eq_or_lt with h | h
  · exact Or.inl h.symm
  refine Or.inr (h1 _ ⟨h, ?_⟩)
  have : LocallyConnectedSpace α.dom.S := ChartedSpace.locallyConnectedSpace E2 α.dom.S
  have hc : IsClopen (connectedComponent x) := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have h2 : α.data.area x = _ := hB.partArea_eq_periods hom hk hδ hc
  have hfl : connectedComponent x ⊆ {y | α.data.floor y = α.data.floor x} := (hB.isClopen_level _).connectedComponent_subset rfl
  have hle := hB.floor_le x
  have h3 : totalPeriod (labels (α.data.posAll ∩ connectedComponent x) α.data.orbit) ≤ C :=
    (totalPeriod_labels_mono (hB.finite_punct.subset fun y hy => Or.inl hy.1) (inter_subset_inter_right _ hfl) _).trans
      ((hB.totalPeriod_le hom hk hδ (α.data.top - α.data.floor x) _ (by omega)).trans hα)
  exact ⟨_, ⟨hB.none_notMem_labels fun y hy => Or.inl hy.1, h3⟩, _, ⟨hB.none_notMem_labels fun y hy => Or.inr hy.1, by linarith⟩, h2.symm⟩

/-- **The bound of the height**: for `ω = dλ` on a closed manifold with non-degenerate periodic orbits, and for a given invariant `t = ((A, χ, m), N, P)`, there is `ħ > 0` such that `(d + 1) ħ ≤ (-χ + m) ħ + 3 A` for all stable buildings with the invariant `t` and `d + 1` floors. -/
theorem exists_height_bound (hom : H.om = dForm H.lam) (hN : H.IsNondegenerate) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (t : Invariants H) :
    ∃ ħ : ℝ, 0 < ħ ∧ ∀ α : Building H k δ, α.inv = t → ((α.data.top : ℝ) + 1) * ħ ≤ (-(t.1.2.1 : ℝ) + t.1.2.2) * ħ + 3 * t.1.1 := by
  classical
  obtain ⟨ħ, h0, h1⟩ := exists_area_quantum (k := k) (δ := δ) hom hN hk hδ (totalPeriod t.2.2)
  refine ⟨ħ, h0, fun α hα => ?_⟩
  have hB := α.isBuilding
  subst hα
  have h2 := h1 α le_rfl
  have : Finite (ConnectedComponents α.dom.S) := finite_components
  let _ := Fintype.ofFinite (ConnectedComponents α.dom.S)
  set F : ConnectedComponents α.dom.S → ℝ := fun C => 3 * α.data.area (C.out : α.dom.S) + ħ * α.data.stabNumber (C.out : α.dom.S) with hF
  have hterm : ∀ C, 0 ≤ F C ∧ (¬ α.data.IsTrivialCyl (C.out : α.dom.S) → ħ ≤ F C) := fun C => by
    rcases h2 (C.out : α.dom.S) with h | h
    · obtain ⟨a1, a2⟩ := hB.stabNumber_nonneg h
      simp only [hF, h, mul_zero, zero_add]
      refine ⟨mul_nonneg h0.le (by exact_mod_cast a1), fun ht => le_mul_of_one_le_right h0.le (by exact_mod_cast a2 ht)⟩
    · have a1 : (-2 : ℝ) ≤ α.data.stabNumber (C.out : α.dom.S) := by exact_mod_cast BuildingData.neg_two_le_stabNumber (B := α.data) (C.out : α.dom.S)
      have a2 : ħ ≤ F C := by simp only [hF]; nlinarith
      exact ⟨h0.le.trans a2, fun _ => a2⟩
  have hsum : ∑ C, F C = (-(α.inv.1.2.1 : ℝ) + α.inv.1.2.2) * ħ + 3 * α.inv.1.1 := by
    have e1 := hB.partArea_univ_eq_sum hk hδ
    have e2 := hB.sum_stabNumber isClopen_univ
    rw [show {C : ConnectedComponents α.dom.S | (C.out : α.dom.S) ∈ univ} = ((Finset.univ : Finset (ConnectedComponents α.dom.S)) : Set _) from by ext C; simp, finsum_mem_coe_finset] at e2
    have e3 : (-(α.data.partEuler univ : ℝ) + α.data.partMarks univ) = ∑ C : ConnectedComponents α.dom.S, (α.data.stabNumber (C.out : α.dom.S) : ℝ) := by exact_mod_cast e2
    change _ = (-(α.data.partEuler univ : ℝ) + α.data.partMarks univ) * ħ + 3 * α.data.partArea univ
    rw [e1, e3, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [← hsum]
  -- a component on every floor
  choose x hx using fun i : Fin (α.data.top + 1) => hB.nontrivial i (Nat.lt_succ_iff.1 i.2)
  have hfl : ∀ y : α.dom.S, α.data.floor ((ConnectedComponents.mk y).out : α.dom.S) = α.data.floor y := fun y =>
    (hB.isClopen_level (α.data.floor y)).connectedComponent_subset rfl (out_mem_component y)
  have hinj : Injective fun i : Fin (α.data.top + 1) => ConnectedComponents.mk (x i) := fun i j he => by
    have h3 := congrArg (fun C : ConnectedComponents α.dom.S => α.data.floor (C.out : α.dom.S)) he
    simp only [hfl, (hx _).1] at h3
    exact Fin.ext h3
  have hnt : ∀ i, ¬ α.data.IsTrivialCyl ((ConnectedComponents.mk (x i)).out : α.dom.S) := fun i h =>
    (hx i).2 (h.of_mem ((connectedComponent_eq (out_mem_component (x i))) ▸ mem_connectedComponent))
  calc ((α.data.top : ℝ) + 1) * ħ = ∑ _i : Fin (α.data.top + 1), ħ := by simp
    _ ≤ ∑ i : Fin (α.data.top + 1), F (ConnectedComponents.mk (x i)) := Finset.sum_le_sum fun i _ => (hterm _).2 (hnt i)
    _ = ∑ C ∈ Finset.univ.map ⟨_, hinj⟩, F C := by rw [Finset.sum_map]; rfl
    _ ≤ ∑ C, F C := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun C _ _ => (hterm C).1

/-- **The bound for a contact form `l`** on a closed manifold. -/
theorem exists_height_bound_ofContact {l : Form E Q 1} (hl : IsContactForm n l) (hn : 1 ≤ n) (hE : Module.finrank ℝ E = 2 * n - 1) (hN : (StableHamiltonian.ofContact hl hn hE).IsNondegenerate) (hk : 3 ≤ k)
    {δ : OrbitsStar (StableHamiltonian.ofContact hl hn hE) → ℝ} (hδ : ∀ o, 0 < δ o) (t : Invariants (StableHamiltonian.ofContact hl hn hE)) :
    ∃ ħ : ℝ, 0 < ħ ∧ ∀ α : Building (StableHamiltonian.ofContact hl hn hE) k δ, α.inv = t → ((α.data.top : ℝ) + 1) * ħ ≤ (-(t.1.2.1 : ℝ) + t.1.2.2) * ħ + 3 * t.1.1 :=
  exists_height_bound rfl hN hk hδ t

end Bound

end SFT
