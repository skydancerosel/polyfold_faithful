import SFT.Building.FiltrationInvariants
import SFT.Building.GluedCylinder

/-!
# The invariant of a part of the floors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 and 3.4.

Let `V` be an open and closed part of the surface of a stable building, contained in the floors `l, …, h`.

* **`BuildingData.slab V l h`** `= ((A, χ, m), N, P)`: the numbers of `V`, the orbits at the negative punctures of `V` on the floor `l` and at the positive punctures of `V` on the floor `h`. The punctures on interfaces are included.
  `slab_univ`: for the whole building this is `Building.inv`. **`BuildingData.Agree.inv_eq`**: for a part which is a building it is the invariant of this building.
* **`IsBuilding.slab_union`**: disjoint parts are added. **`IsBuilding.slab_comp`**: the floors `l, …, m` and `m + 1, …, h` are composed, and `IsBuilding.slab_match`: the orbits in between are the same.
* **`IsBuilding.slab_trivial`**: `slab V i i = (0, 0, 0, s, s)` if `V` consists of trivial cylinders.
* `IsBuilding.floorInduction`: a property of invariants which is stable under composition and holds for the floors `l, …, h` of a part holds for the part.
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

namespace BuildingData

variable {X : NodedSurface} {B : BuildingData H X} {k : ℕ} {δ : OrbitsStar H → ℝ}

variable (B) in
/-- **The invariant of the part `V`**, read between the lowest floor `l` and the highest floor `h`. -/
def slab (V : Set X.S) (l h : ℕ) : Invariants H :=
  (B.partInv V, labels (B.negAll ∩ {x | B.floor x = l} ∩ V) B.orbit, labels (B.posAll ∩ {x | B.floor x = h} ∩ V) B.orbit)

/-! ## 1. Punctures on the lowest and on the highest floor -/

theorem IsBuilding.mem_neg_iff (hB : B.IsBuilding k δ) {x : X.S} : x ∈ B.neg ↔ x ∈ B.negAll ∧ B.floor x = 0 := by
  refine ⟨fun h => ⟨Or.inl h, hB.floor_neg x h⟩, ?_⟩
  rintro ⟨h | ⟨y, hy⟩, h0⟩
  · exact h
  · have := hy.2; omega

theorem IsBuilding.mem_pos_iff (hB : B.IsBuilding k δ) {x : X.S} : x ∈ B.pos ↔ x ∈ B.posAll ∧ B.floor x = B.top := by
  refine ⟨fun h => ⟨Or.inl h, hB.floor_pos x h⟩, ?_⟩
  rintro ⟨h | ⟨y, hy⟩, h0⟩
  · exact h
  · have := hy.2; have := hB.floor_le y; omega

theorem IsBuilding.isClopen_floor (hB : B.IsBuilding k δ) (p : ℕ → Prop) : IsClopen {x | p (B.floor x)} :=
  ⟨⟨hB.floor_const {i | p i}ᶜ⟩, hB.floor_const {i | p i}⟩

theorem slab_univ (α : Building H k δ) : α.data.slab univ 0 α.data.top = α.inv := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · refine congrArg (fun A => labels A α.data.orbit) (Set.ext fun x => ?_)
    rw [inter_univ, α.isBuilding.mem_neg_iff]; rfl
  · refine congrArg (fun A => labels A α.data.orbit) (Set.ext fun x => ?_)
    rw [inter_univ, α.isBuilding.mem_pos_iff]; rfl

/-- **The invariant of a building on a part of the floors.** -/
theorem Agree.inv_eq [T2Space Q] {α : Building H k δ} {ι : α.dom.S → X.S} {s : ℕ} (h : Agree ι α.data B s) (hB : B.IsBuilding k δ) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) :
    α.inv = B.slab (range ι) s (α.data.top + s) := by
  have h1 := h.partInv_eq hB α.isBuilding hk hδ h.emb.isClopen_range Subset.rfl
  rw [preimage_range] at h1
  refine Prod.ext h1 (Prod.ext ?_ ?_)
  · refine Eq.trans (labels_image (g := ι) h.emb.injective.injOn fun y _ => (h.orbit y).symm).symm (congrArg (fun A => labels A B.orbit) (Set.ext fun x => ?_))
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨h2, h3⟩ := α.isBuilding.mem_neg_iff.1 hy
      exact ⟨⟨(h.neg y).2 h2, by rw [mem_ofPred_eq, h.floor, h3, zero_add]⟩, y, rfl⟩
    · rintro ⟨⟨h2, h3⟩, y, rfl⟩
      rw [mem_ofPred_eq, h.floor] at h3
      exact ⟨y, α.isBuilding.mem_neg_iff.2 ⟨(h.neg y).1 h2, by omega⟩, rfl⟩
  · refine Eq.trans (labels_image (g := ι) h.emb.injective.injOn fun y _ => (h.orbit y).symm).symm (congrArg (fun A => labels A B.orbit) (Set.ext fun x => ?_))
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨h2, h3⟩ := α.isBuilding.mem_pos_iff.1 hy
      exact ⟨⟨(h.pos y).2 h2, by rw [mem_ofPred_eq, h.floor, h3]⟩, y, rfl⟩
    · rintro ⟨⟨h2, h3⟩, y, rfl⟩
      rw [mem_ofPred_eq, h.floor] at h3
      exact ⟨y, α.isBuilding.mem_pos_iff.2 ⟨(h.pos y).1 h2, by omega⟩, rfl⟩

/-- The invariant of the building on a part. -/
theorem inv_restrict [T2Space Q] {α : Building H k δ} {W : Set α.dom.S} {l h : ℕ} (hp : α.data.IsPart W l h) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) :
    (α.restrict hk hδ hp).inv = α.data.slab W l h := by
  have h1 := hp.agree.inv_eq (α := α.restrict hk hδ hp) α.isBuilding hk hδ
  refine h1.trans ?_
  exact congrArg₂ (fun A j => α.data.slab A l j) (α.dom.range_incl hp.clopen) (Nat.sub_add_cancel hp.le)

/-! ## 2. Disjoint parts and consecutive floors -/

section Add

variable [T2Space Q] (hB : B.IsBuilding k δ) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o)
include hB hk hδ

theorem IsBuilding.partInv_union {V W : Set X.S} (hV : IsClopen V) (hW : IsClopen W) (hd : Disjoint V W) : B.partInv (V ∪ W) = B.partInv V + B.partInv W :=
  Prod.ext (hB.partArea_union hk hδ hV hW hd) (Prod.ext (hB.partEuler_union hd) (hB.partMarks_union hd))

/-- **Disjoint parts are added.** -/
theorem IsBuilding.slab_union {V W : Set X.S} (hV : IsClopen V) (hW : IsClopen W) (hd : Disjoint V W) (l h : ℕ) : B.slab (V ∪ W) l h = B.slab V l h + B.slab W l h := by
  have key : ∀ A : Set X.S, A ⊆ B.punct → labels (A ∩ (V ∪ W)) B.orbit = labels (A ∩ V) B.orbit + labels (A ∩ W) B.orbit := fun A hA => by
    rw [inter_union_distrib_left]
    exact labels_union ((hB.finite_punct.subset hA).subset inter_subset_left) ((hB.finite_punct.subset hA).subset inter_subset_left) (hd.mono inter_subset_right inter_subset_right) _
  exact Prod.ext (hB.partInv_union hk hδ hV hW hd) (Prod.ext (key _ fun x hx => Or.inr hx.1) (key _ fun x hx => Or.inl hx.1))

omit hk hδ in
theorem IsBuilding.slab_empty (l h : ℕ) : B.slab ∅ l h = 0 := by
  have h1 : B.partArea ∅ = 0 := by
    obtain ⟨x₀, -, -⟩ := hB.nontrivial 0 (Nat.zero_le _)
    have hne : Nonempty X.S := ⟨x₀⟩
    rw [partArea, indicator_empty]
    exact surfaceIntegral_zero (X := X.conn)
  refine Prod.ext (Prod.ext h1 (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_)
  · simp [slab, partInv, partEuler, NodedSurface.nodalEuler, halfEuler]
  · simp [slab, partInv, partMarks]
  · simp only [slab, inter_empty, labels_empty]; rfl
  · simp only [slab, inter_empty, labels_empty]; rfl

/-- **Finite disjoint unions.** -/
theorem IsBuilding.slab_biUnion {I : Type*} [DecidableEq I] (t : Finset I) (V : I → Set X.S) (hV : ∀ i ∈ t, IsClopen (V i)) (hd : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (V i) (V j)) (l h : ℕ) :
    B.slab (⋃ i ∈ t, V i) l h = ∑ i ∈ t, B.slab (V i) l h := by
  induction t using Finset.induction_on with
  | empty => simpa using hB.slab_empty l h
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.set_biUnion_insert]
    rw [hB.slab_union hk hδ (hV a (Finset.mem_insert_self _ _)) (isClopen_biUnion_finset fun i hi => hV i (Finset.mem_insert_of_mem hi)) ?_, ih (fun i hi => hV i (Finset.mem_insert_of_mem hi))
      fun i hi j hj => hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)]
    refine disjoint_iUnion₂_right.2 fun i hi => hd a (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi) ?_
    rintro rfl; exact ha hi

/-- **Consecutive floors are composed.** -/
theorem IsBuilding.slab_comp {V : Set X.S} (hV : IsClopen V) {l m h : ℕ} (hl : l ≤ m) (hm : m < h) :
    B.slab (V ∩ {x | l ≤ B.floor x ∧ B.floor x ≤ h}) l h = (B.slab (V ∩ {x | l ≤ B.floor x ∧ B.floor x ≤ m}) l m).comp (B.slab (V ∩ {x | m + 1 ≤ B.floor x ∧ B.floor x ≤ h}) (m + 1) h) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · refine Eq.trans ?_ (hB.partInv_union hk hδ (hV.inter (hB.isClopen_floor fun i => l ≤ i ∧ i ≤ m)) (hV.inter (hB.isClopen_floor fun i => m + 1 ≤ i ∧ i ≤ h)) ?_)
    · refine congrArg B.partInv (Set.ext fun x => ?_)
      simp only [mem_inter_iff, mem_union, mem_ofPred_eq, ← and_or_left]
      refine and_congr_right fun _ => ?_
      omega
    · refine disjoint_left.2 fun x h1 h2 => ?_
      have h1 := h1.2.2; have h2 := h2.2.1
      omega
  · refine congrArg (fun A => labels A B.orbit) (Set.ext fun x => ?_)
    simp only [mem_inter_iff, mem_ofPred_eq]
    refine and_congr_right fun h1 => and_congr_right fun _ => ?_
    have := h1.2; omega
  · refine congrArg (fun A => labels A B.orbit) (Set.ext fun x => ?_)
    simp only [mem_inter_iff, mem_ofPred_eq]
    refine and_congr_right fun h1 => and_congr_right fun _ => ?_
    have := h1.2; omega

omit hk hδ [T2Space Q] in
/-- **The orbits on the two sides of an interface are the same.** -/
theorem IsBuilding.slab_match {V : Set X.S} (hV : ∀ x y, B.IsIface x y → (x ∈ V ↔ y ∈ V)) {m : ℕ} (hm : m < B.top) :
    labels (B.posAll ∩ {x | B.floor x = m} ∩ V) B.orbit = labels (B.negAll ∩ {x | B.floor x = m + 1} ∩ V) B.orbit := by
  classical
  have h1 : ∀ x ∈ B.posAll ∩ {x | B.floor x = m} ∩ V, ∃ y, B.IsIface x y := by
    rintro x ⟨⟨h | h, h2⟩, -⟩
    · have := hB.floor_pos x h; rw [mem_ofPred_eq] at h2; omega
    · exact h
  let g : X.S → X.S := fun x => if h : ∃ y, B.IsIface x y then h.choose else x
  have hg : ∀ x ∈ B.posAll ∩ {x | B.floor x = m} ∩ V, B.IsIface x (g x) := fun x hx => by
    have h2 := h1 x hx
    have h3 : g x = h2.choose := dif_pos h2
    rw [h3]; exact h2.choose_spec
  have h2 : g '' (B.posAll ∩ {x | B.floor x = m} ∩ V) = B.negAll ∩ {x | B.floor x = m + 1} ∩ V := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h3 := hg x hx
      have h4 : B.floor x = m := hx.1.2
      exact ⟨⟨Or.inr ⟨x, h3⟩, by rw [mem_ofPred_eq, h3.2, h4]⟩, (hV _ _ h3).1 hx.2⟩
    · rintro ⟨⟨h3 | ⟨x, h3⟩, h4⟩, h5⟩
      · have := hB.floor_neg y h3; rw [mem_ofPred_eq] at h4; omega
      · have hx : x ∈ B.posAll ∩ {x | B.floor x = m} ∩ V := ⟨⟨Or.inr ⟨y, h3⟩, by have := h3.2; rw [mem_ofPred_eq] at h4 ⊢; omega⟩, (hV _ _ h3).2 h5⟩
        exact ⟨x, hx, eq_of_nodes (hg x hx).1 h3.1⟩
  rw [← h2]
  refine (labels_image (fun x hx y hy hxy => ?_) fun x hx => (hB.orbit_iface _ _ (hg x hx)).symm).symm
  have h3 := hg x hx; have h4 := hg y hy
  rw [hxy] at h3
  exact eq_of_nodes (by rw [Sym2.eq_swap]; exact h3.1) (by rw [Sym2.eq_swap]; exact h4.1)

/-! ## 3. Induction over the floors -/

/-- **Induction over the floors.** Let `V` be an open and closed part which contains with one point of an interface pair the other one. A relation between invariants and numbers which holds for the floors `l, …, h` of `V`
and is stable under composition holds for these floors together, with the sum of the numbers. -/
theorem IsBuilding.floorInduction {V : Set X.S} (hV : IsClopen V) (hs : ∀ x y, B.IsIface x y → (x ∈ V ↔ y ∈ V)) (R : Invariants H → ℕ → Prop)
    (hR : ∀ t t' i j, t.2.2 = t'.2.1 → R t i → R t' j → R (t.comp t') (i + j)) (c : ℕ → ℕ) {l h : ℕ} (hl : l ≤ h) (hh : h ≤ B.top)
    (h1 : ∀ i, l ≤ i → i ≤ h → R (B.slab (V ∩ {x | B.floor x = i}) i i) (c i)) :
    R (B.slab (V ∩ {x | l ≤ B.floor x ∧ B.floor x ≤ h}) l h) (∑ i ∈ Finset.Icc l h, c i) := by
  have e : ∀ i, {x | i ≤ B.floor x ∧ B.floor x ≤ i} = {x | B.floor x = i} := fun i => by ext x; simp only [mem_ofPred_eq]; omega
  induction h, hl using Nat.le_induction with
  | base => rw [e, Finset.Icc_self, Finset.sum_singleton]; exact h1 l le_rfl le_rfl
  | succ h hl ih =>
    rw [hB.slab_comp hk hδ hV hl (Nat.lt_succ_self h), Finset.sum_Icc_succ_top (by omega)]
    refine hR _ _ _ _ ?_ (ih (by omega) fun i h2 h3 => h1 i h2 (by omega)) ?_
    · have h2 := hB.slab_match hs (m := h) (by omega)
      refine Eq.trans (congrArg (fun A => labels A B.orbit) (Set.ext fun x => ?_)) (h2.trans (congrArg (fun A => labels A B.orbit) (Set.ext fun x => ?_)))
      · simp only [mem_inter_iff, mem_ofPred_eq]
        refine and_congr_right fun h1 => and_iff_left ?_
        have := h1.2; omega
      · simp only [mem_inter_iff, mem_ofPred_eq]
        refine and_congr_right fun h1 => (and_iff_left ?_).symm
        have := h1.2; omega
    · rw [e]; exact h1 _ (by omega) le_rfl

end Add

/-! ## 4. Trivial cylinders -/

theorem IsBuilding.stabNumber_trivial {x : X.S} (h : B.IsTrivialCyl x) : B.stabNumber x = 0 := by
  obtain ⟨hs, z, -, z', -, hne, hsp, -⟩ := h
  rw [stabNumber, NodedSurface.compWeight_of_simplyConnected hs, hsp, ncard_pair hne]
  norm_num

section Trivial

variable [T2Space Q] [CompactSpace Q] (hB : B.IsBuilding k δ) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o)
include hB hk hδ

/-- The numbers `(A, χ, m)` of a union of trivial cylinders are `0`. -/
theorem IsBuilding.partInv_trivial {V : Set X.S} (hV : IsClopen V) (ht : ∀ x ∈ V, B.IsTrivialCyl x) : B.partInv V = 0 := by
  have h1 : B.partArea V = 0 := by
    obtain ⟨x₀, -, -⟩ := hB.nontrivial 0 (Nat.zero_le _)
    have hne : Nonempty X.S := ⟨x₀⟩
    obtain ⟨s, s1, s2, s3⟩ := sum_components (hB.integrable hk hδ hne) hV
    exact s3.trans (Finset.sum_eq_zero fun y hy => hB.area_eq_zero_of_isTrivialCyl hk hδ (ht y (s1 y hy mem_connectedComponent)))
  have h2 : B.partMarks V = 0 := by
    have h3 : B.mark ∩ V = ∅ := eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨-, z, hz, z', hz', -, hsp, -⟩ := ht x hx.2
      have h4 : x ∈ B.special ∩ connectedComponent x := ⟨Or.inl (Or.inl (Or.inr hx.1)), mem_connectedComponent⟩
      rw [hsp] at h4
      refine disjoint_left.1 hB.disjoint_mark_punct hx.1 ?_
      rcases h4 with rfl | rfl
      exacts [Or.inl hz, Or.inr hz']
    rw [partMarks, h3, ncard_empty]
  have h3 := hB.sum_stabNumber hV
  have h4 : ∑ᶠ C ∈ {C : ConnectedComponents X.S | (C.out : X.S) ∈ V}, B.stabNumber (C.out : X.S) = 0 :=
    finsum_mem_eq_zero_of_forall_eq_zero fun C hC => stabNumber_trivial (ht _ hC)
  rw [h4, h2] at h3
  exact Prod.ext h1 (Prod.ext (by change B.partEuler V = 0; push_cast at h3; omega) h2)

omit hk hδ [T2Space Q] [CompactSpace Q] in
/-- The orbits at the negative and at the positive punctures of trivial cylinders are the same. -/
theorem IsBuilding.labels_trivial {V : Set X.S} (hV : IsClopen V) (ht : ∀ x ∈ V, B.IsTrivialCyl x) : labels (B.negAll ∩ V) B.orbit = labels (B.posAll ∩ V) B.orbit := by
  classical
  have hd := hB.disjoint_punct
  have h1 : ∀ x ∈ B.negAll ∩ V, ∃ z ∈ B.posAll, z ∈ connectedComponent x ∧ B.orbit z = B.orbit x := by
    rintro x ⟨hx, hxV⟩
    obtain ⟨-, z, hz, z', hz', -, hsp, ho, -⟩ := ht x hxV
    have h4 : x ∈ B.special ∩ connectedComponent x := ⟨punct_subset_special (Or.inr hx), mem_connectedComponent⟩
    rw [hsp] at h4
    obtain rfl : x = z' := h4.resolve_left (by rintro rfl; exact disjoint_left.1 hd hz hx)
    exact ⟨z, hz, (hsp.symm.subset (Or.inl rfl)).2, ho⟩
  choose! g hg1 hg2 hg3 using h1
  have key : ∀ x ∈ V, ∀ y ∈ B.special, ∀ y' ∈ B.special, y ∈ connectedComponent x → y' ∈ connectedComponent x → (y ∈ B.posAll ↔ y' ∈ B.posAll) → y = y' := by
    intro x hx y hy y' hy' h2 h3 h4
    obtain ⟨-, z, hz, z', hz', -, hsp, -⟩ := ht x hx
    have h5 : y ∈ ({z, z'} : Set X.S) := hsp ▸ ⟨hy, h2⟩
    have h6 : y' ∈ ({z, z'} : Set X.S) := hsp ▸ ⟨hy', h3⟩
    have h7 : z' ∉ B.posAll := fun h => disjoint_left.1 hd h hz'
    rcases h5 with rfl | rfl <;> rcases h6 with rfl | rfl
    · rfl
    · exact absurd (h4.1 hz) h7
    · exact absurd (h4.2 hz) h7
    · rfl
  have hsub : ∀ x ∈ V, connectedComponent x ⊆ V := fun x hx => hV.connectedComponent_subset hx
  have h2 : g '' (B.negAll ∩ V) = B.posAll ∩ V := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hg1 x hx, hsub x hx.2 (hg2 x hx)⟩
    · rintro ⟨hy, hyV⟩
      obtain ⟨-, z, hz, z', hz', -, hsp, -⟩ := ht y hyV
      have h3 : z' ∈ connectedComponent y := (hsp.symm.subset (Or.inr rfl)).2
      have h4 : z' ∈ B.negAll ∩ V := ⟨hz', hsub y hyV h3⟩
      refine ⟨z', h4, key y hyV _ (punct_subset_special (Or.inl (hg1 _ h4))) _ (punct_subset_special (Or.inl hy)) ?_ mem_connectedComponent (iff_of_true (hg1 _ h4) hy)⟩
      rw [connectedComponent_eq h3]; exact hg2 _ h4
  rw [← h2]
  refine (labels_image (fun x hx y hy hxy => ?_) fun x hx => hg3 x hx).symm
  refine key x hx.2 x (punct_subset_special (Or.inr hx.1)) y (punct_subset_special (Or.inr hy.1)) mem_connectedComponent ?_
    (iff_of_false (fun h => disjoint_left.1 hd h hx.1) fun h => disjoint_left.1 hd h hy.1)
  have h3 := hg2 x hx
  rw [connectedComponent_eq h3, hxy, ← connectedComponent_eq (hg2 y hy)]
  exact mem_connectedComponent

/-- **The invariant of a union of trivial cylinders on one floor.** -/
theorem IsBuilding.slab_trivial {V : Set X.S} (hV : IsClopen V) (ht : ∀ x ∈ V, B.IsTrivialCyl x) {i : ℕ} (hi : ∀ x ∈ V, B.floor x = i) :
    B.slab V i i = Invariants.cyl (labels (B.negAll ∩ V) B.orbit) := by
  have h1 : ∀ A : Set X.S, A ∩ {x | B.floor x = i} ∩ V = A ∩ V := fun A => by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hi x h.2⟩, h.2⟩⟩
  rw [slab, h1, h1, hB.partInv_trivial hk hδ hV ht, ← hB.labels_trivial hV ht]
  rfl

end Trivial

end BuildingData

end SFT
