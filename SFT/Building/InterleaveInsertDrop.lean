import SFT.Building.InterleaveInsertAngles
import SFT.Building.CylPlusIso

/-!
# Insertion of trivial cylinders, 4: the given buildings inside the new one

Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4.

* **`Pattern.bld`**: the new building `p`. Its floors are `0, …, M`.
* `Pattern.W c`: the part of `p` which consists of `y_c` and of the cylinders on its strands. `Pattern.disjoint_W`. **`Pattern.isRange_W`**: it is a range of floors, `0, …, M`.
* `Pattern.isTrivialCyl_cp`, `Pattern.kept_iff`: exactly the floors `f_c(j)` are kept.
* **`Pattern.Consts.isDrop`**: if the other floors of `W_c` are left out, the result is `y_c`. The chains of `p` have the composed angles of `y_c`.
* **`Pattern.Consts.stdCyl`**: if the trivial cylinders of the `y_c` are standard, so are those of `p`.
* `Pattern.one`, `Pattern.two`: examples of distributions: one building with its own floors, and two buildings one above the other.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open NodedSurface CylEnd BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
  {k : ℕ} {δ : OrbitsStar H → ℝ} {K S : Type}

/-- The number of the kept floors below `N`, if these are the values of a strictly increasing function. -/
theorem BuildingData.rank_eq {X : NodedSurface} {B : BuildingData H X} {W : Set X.S} {f : ℕ → ℕ} {N j : ℕ} (hi : ∀ i i', i < j → i' < j → f i = f i' → i = i') (h : ∀ m, m < N ∧ B.Kept W m ↔ ∃ i < j, f i = m) : B.rank W N = j := by
  classical
  have h1 : (Finset.range N).filter (B.Kept W) = (Finset.range j).image f := by
    ext m
    rw [Finset.mem_filter, Finset.mem_range, h, Finset.mem_image]
    exact ⟨fun ⟨i, a, b⟩ => ⟨i, Finset.mem_range.2 a, b⟩, fun ⟨i, a, b⟩ => ⟨i, Finset.mem_range.1 a, b⟩⟩
  rw [rank, h1, Finset.card_image_of_injOn fun i a i' b e => hi i i' (Finset.mem_range.1 a) (Finset.mem_range.1 b) e, Finset.card_range]

namespace Pattern

variable {y : K → Building H k δ}

/-! ## 1. Examples -/

/-- One building with its own floors. -/
def one (α : Building H k δ) (P : S → orbits H) : Pattern (fun _ : Unit => α) S where
  M := α.data.top
  f _ := id
  mono _ _ _ h _ := h
  le _ := le_rfl
  surj m hm := ⟨(), m, hm, rfl⟩
  col := P

/-- **Two buildings of height one, one above the other**, without common pairs: the ends of the lower one are continued upwards, those of the upper one downwards. -/
def two (α β : Building H k δ) (hα : α.data.top = 0) (hβ : β.data.top = 0) (P : S → orbits H) : Pattern (fun b : Bool => if b then β else α) S where
  M := 1
  f b _ := if b then 1 else 0
  mono b i j h hj := by
    have : (if b then β else α).data.top = 0 := by cases b <;> assumption
    omega
  le b := by cases b <;> simp
  surj m hm := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with rfl | rfl
    · exact ⟨false, 0, Nat.zero_le _, rfl⟩
    · exact ⟨true, 0, Nat.zero_le _, rfl⟩
  col := P

variable [Finite K] [Finite S] (T : Pattern y S)

/-! ## 2. The parts -/

/-- The strand `s` belongs to `y_c`. The columns belong to no `y_c`. -/
def Own (s : T.Str) (c : K) : Prop := match s with
  | .inl z => z.1 = c
  | .inr (.inl q) => q.1 = c
  | .inr (.inr _) => False

/-- **The part of the new building which belongs to `y_c`.** -/
def W (c : K) : Set T.dom.S := range (T.pt c) ∪ ⋃ p : {p : T.Cyl // T.Own p.1.1 c}, range (T.cp p.1)

variable {T}

theorem pt_mem_W {c c' : K} {w : (y c').dom.S} : (T.pt c' w : T.dom.S) ∈ T.W c ↔ c' = c := by
  constructor
  · rintro (⟨w', h⟩ | h)
    · exact (T.pt_fst h).symm
    · obtain ⟨p, w', h⟩ := mem_iUnion.1 h
      exact (T.pt_ne_cp h.symm).elim
  · rintro rfl; exact Or.inl ⟨w, rfl⟩

theorem cp_mem_W {c : K} {p : T.Cyl} {w : CylEnd.Sp.S} : (T.cp p w : T.dom.S) ∈ T.W c ↔ T.Own p.1.1 c := by
  constructor
  · rintro (⟨w', h⟩ | h)
    · exact (T.pt_ne_cp h).elim
    · obtain ⟨p', w', h⟩ := mem_iUnion.1 h
      rw [← T.cp_fst h]; exact p'.2
  · exact fun h => Or.inr (mem_iUnion.2 ⟨⟨p, h⟩, w, rfl⟩)

theorem Own.unique {s : T.Str} {c c' : K} (h : T.Own s c) (h' : T.Own s c') : c = c' := by
  match s, h, h' with
  | .inl z, h, h' => exact h.symm.trans h'
  | .inr (.inl q), h, h' => exact h.symm.trans h'

/-- **The parts are disjoint.** -/
theorem disjoint_W {c c' : K} (h : c ≠ c') : Disjoint (T.W c) (T.W c') := disjoint_left.2 fun x h1 h2 => by
  rcases T.pt_cases x with ⟨d, w, rfl⟩ | ⟨p, w, rfl⟩
  · exact h ((pt_mem_W.1 h1).symm.trans (pt_mem_W.1 h2))
  · exact h ((cp_mem_W.1 h1).unique (cp_mem_W.1 h2))

theorem Low.mem_W {s : T.Str} {i : ℕ} {x : T.dom.S} (h : T.Low s i x) (c : K) : x ∈ T.W c ↔ T.Own s c := by
  rcases h with ⟨h, rfl⟩ | ⟨c', z, rfl, rfl, rfl⟩
  · exact cp_mem_W
  · exact pt_mem_W

theorem Upp.mem_W {s : T.Str} {i : ℕ} {x : T.dom.S} (h : T.Upp s i x) (c : K) : x ∈ T.W c ↔ T.Own s c := by
  rcases h with ⟨h, rfl⟩ | ⟨c', z, q, h1, rfl, rfl, rfl⟩ | ⟨c', q, rfl, rfl, rfl⟩
  · exact cp_mem_W
  · exact pt_mem_W
  · exact pt_mem_W

theorem Link.mem_W {x x' : T.dom.S} (h : T.Link x x') (c : K) : x ∈ T.W c ↔ x' ∈ T.W c := by
  obtain ⟨s, i, h1, h2⟩ := h
  exact (h1.mem_W c).trans (h2.mem_W c).symm

theorem isClopen_W (c : K) : IsClopen (T.W c) :=
  (T.isEmb_pt c).isClopen_range.union (isClopen_iUnion_of_finite fun p => (T.isEmb_cp p.1).isClopen_range)

variable {A : T.Str → ℕ → T.Pt → T.Pt → Set (E2 × E2)}

/-- **The part of `y_c` consists of the floors `0, …, M`.** -/
theorem isRange_W (c : K) : (T.data A).IsRange (T.W c) 0 T.M where
  clopen := isClopen_W c
  node x x' h hx := by
    obtain ⟨c', w, w', -, rfl, rfl⟩ := isNode_iff.1 h
    exact pt_mem_W.2 (pt_mem_W.1 hx)
  floor_ge _ _ := Nat.zero_le _
  floor_le x _ := T.fl_le x
  neg z hz h h1 := by
    rcases h with h | ⟨w, h⟩
    · exact h.1
    · exact (h1 w h (((isIface_iff.1 h).mem_W c).2 hz)).elim
  pos z hz h h1 := by
    rcases h with h | ⟨w, h⟩
    · exact h.1
    · exact (h1 w h (((isIface_iff.1 h).mem_W c).1 hz)).elim

/-- The strands of `y_c` have no cylinders on the floors of `y_c`. -/
theorem Own.ne_floor {s : T.Str} {c : K} (h : T.Own s c) {i j : ℕ} (hi : T.lo s ≤ i ∧ i < T.hi s) (hj : j ≤ (y c).data.top) : i ≠ T.f c j := by
  rintro rfl
  match s, h, hi with
  | .inl ⟨c', z⟩, h, hi =>
    obtain rfl : c' = c := h
    have hz := (y c').isBuilding.floor_le z.1
    have h1 : T.f c' ((y c').data.floor z.1) < T.f c' j := hi.1
    have h2 : (y c').data.floor z.1 < j := by
      by_contra h3
      rcases (not_lt.1 h3).lt_or_eq with h3 | h3
      · exact absurd h1 (T.mono c' _ _ h3 hz).not_gt
      · rw [h3] at h1; exact lt_irrefl _ h1
    have h3 : T.f c' j < T.F c' ((y c').data.floor z.1 + 1) := hi.2
    rw [T.F_eq ((Nat.succ_le_of_lt h2).trans hj)] at h3
    rcases (Nat.succ_le_of_lt h2).lt_or_eq with h4 | h4
    · exact absurd h3 (T.mono c' _ _ h4 hj).not_gt
    · rw [← h4] at h3; exact lt_irrefl _ h3
  | .inr (.inl ⟨c', q⟩), h, hi =>
    obtain rfl : c' = c := h
    have h3 : T.f c' j < T.f c' 0 := hi.2
    rcases Nat.eq_zero_or_pos j with rfl | h4
    · exact lt_irrefl _ h3
    · exact absurd h3 (T.mono c' _ _ h4 hj).not_gt

section Bld

variable (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o)
include hk hδ

/-- **The inserted cylinders are trivial cylinders.** -/
theorem isTrivialCyl_cp (p : T.Cyl) (w : CylEnd.Sp.S) : (T.data A).IsTrivialCyl (T.cp p w) := by
  obtain ⟨c, j, hj, h⟩ := T.surj p.1.2 (T.fl_le (T.cp p w))
  have h1 := (agree_part (A := A) (T := T) hk hδ c ⟨j, Nat.lt_succ_of_le hj⟩).isTrivialCyl_iff floor_node
    (NodedSurface.dInj (𝒴 := Building.famS (flr (y := y) hk hδ c ⟨j, Nat.lt_succ_of_le hj⟩).dom CylEnd.Sp (T.CylAt c j)) (some ⟨p, h.symm⟩) w)
  exact h1.1 (Building.isTrivialCyl_cyl' (hk := hk) (hδ := hδ) (hv := top_flr hk hδ c ⟨j, Nat.lt_succ_of_le hj⟩) (P := fun p : T.CylAt c j => T.orb p.1.1.1) ⟨p, h.symm⟩ w)

/-- **Exactly the floors of `y_c` are kept.** -/
theorem kept_iff {c : K} {m : ℕ} : (T.data A).Kept (T.W c) m ↔ ∃ j ≤ (y c).data.top, T.f c j = m := by
  constructor
  · rintro ⟨x, hx, rfl, h⟩
    rcases T.pt_cases x with ⟨c', w, rfl⟩ | ⟨p, w, rfl⟩
    · obtain rfl := pt_mem_W.1 hx
      exact ⟨_, (y c').isBuilding.floor_le w, rfl⟩
    · exact (h (isTrivialCyl_cp hk hδ p w)).elim
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨x, rfl, hx⟩ := (y c).isBuilding.nontrivial j hj
    exact ⟨T.pt c x, pt_mem_W.2 rfl, rfl, fun h => hx ((isTrivialCyl_pt hk hδ).1 h)⟩

theorem rank_f {c : K} {j : ℕ} (hj : j ≤ (y c).data.top) : (T.data A).rank (T.W c) (T.f c j) = j :=
  rank_eq (f := T.f c) (fun i i' h h' e => T.f_inj (h.le.trans hj) (h'.le.trans hj) e) fun m => by
    rw [kept_iff hk hδ]
    constructor
    · rintro ⟨h, i, hi, rfl⟩
      refine ⟨i, ?_, rfl⟩
      by_contra h1
      rcases (not_lt.1 h1).lt_or_eq with h1 | rfl
      · exact absurd h (T.mono c _ _ h1 hi).not_gt
      · exact lt_irrefl _ h
    · rintro ⟨i, hi, rfl⟩
      exact ⟨T.mono c _ _ hi hj, i, hi.le.trans hj, rfl⟩

theorem rank_top (c : K) : (T.data A).rank (T.W c) (T.M + 1) = (y c).data.top + 1 :=
  rank_eq (f := T.f c) (fun i i' h h' e => T.f_inj (Nat.le_of_lt_succ h) (Nat.le_of_lt_succ h') e) fun m => by
    rw [kept_iff hk hδ]
    exact ⟨fun ⟨_, i, hi, h⟩ => ⟨i, Nat.lt_succ_of_le hi, h⟩, fun ⟨i, hi, h⟩ => ⟨h ▸ Nat.lt_succ_of_le (T.f_le (Nat.le_of_lt_succ hi)), i, Nat.le_of_lt_succ hi, h⟩⟩

end Bld

/-! ## 3. Chains -/

/-- The angle at a new pair. -/
theorem angle_eq {s : T.Str} {i : ℕ} {x x' : T.dom.S} (h1 : T.Low s i x) (h2 : T.Upp s (i + 1) x') : (T.data A).angle x x' = A s i x x' := by
  ext v
  refine ⟨fun ⟨s', i', h1', _, h6⟩ => ?_, fun h6 => ⟨s, i, h1, h2, h6⟩⟩
  obtain rfl := h1.strand h1'
  obtain rfl : i = i' := h1.fl_eq.symm.trans h1'.fl_eq
  exact h6

variable {ch : T.dom.S → OpenPartialHomeomorph T.dom.S ℂ} {κ : T.Str → ℕ → ℂ}

theorem angles_eq (s : T.Str) (i : ℕ) (x x' : T.dom.S) : T.angles ch κ s i x x' = T.dom.raySet (ch x) (ch x') x x' (κ s (i + 1) / κ s i) := rfl

/-- The two punctures of an inserted cylinder. -/
theorem cylPair_eq {p : T.Cyl} {w : CylEnd.Sp.S} {x : T.dom.S} (h : (T.data A).IsCylPair (T.cp p w) x) : w = pI ∧ x = T.cp p p0 := by
  refine ⟨T.upp_cp.1 (mem_negAll.1 h.1), ?_⟩
  obtain ⟨w', rfl⟩ : x ∈ range (T.cp p) := (T.isEmb_cp p).isClopen_range.connectedComponent_subset ⟨w, rfl⟩ h.2.2.1
  rw [T.low_cp.1 (mem_posAll.1 h.2.1)]

/-- **A chain which begins at a puncture of `y_c` runs on its strand, and its angle has the cumulative constant.** -/
theorem Consts.chain (h : T.Consts ch κ) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) {c : K} {z : (y c).dom.S} {x' : T.dom.S} {R : Set (E2 × E2)} (hR : Chain (T.data (T.angles ch κ)) (T.W c) (T.pt c z) x' R) :
    ∃ hz : z ∈ (y c).data.posAll, T.Upp (.inl ⟨c, ⟨z, hz⟩⟩) (T.fl x') x' ∧ R = T.dom.raySet (ch (T.pt c z)) (ch x') (T.pt c z) x' (κ (.inl ⟨c, ⟨z, hz⟩⟩) (T.fl x')) := by
  generalize hx : (T.pt c z : T.dom.S) = x at hR
  induction hR with
  | base _ _ h1 _ =>
    subst hx
    obtain ⟨s, i, h2, h3⟩ := isIface_iff.1 h1
    have hz := T.low_pt.1 ⟨s, i, h2⟩
    obtain rfl := h2.strand (Or.inr ⟨c, ⟨z, hz⟩, rfl, rfl, rfl⟩)
    have h4 := h.start c ⟨z, hz⟩
    have h5 : T.f c ((y c).data.floor z) = i := h2.fl_eq
    refine ⟨hz, h3.fl_eq ▸ h3, ?_⟩
    refine (angle_eq h2 h3).trans ((angles_eq _ _ _ _).trans (congrArg (T.dom.raySet (ch _) (ch _) _ _) ?_))
    rw [h3.fl_eq, ← h5, show κ (.inl ⟨c, ⟨z, hz⟩⟩) (T.f c ((y c).data.floor z)) = 1 from h4, div_one]
  | @step q p q' R hc hk' hp h1 _ ih =>
    subst hx
    obtain ⟨hz, h2, rfl⟩ := ih
    refine ⟨hz, ?_⟩
    rcases T.pt_cases q with ⟨c', w, rfl⟩ | ⟨r, w, rfl⟩
    · obtain rfl := pt_mem_W.1 hc.mem_right.1
      exact (hk' ((kept_iff hk hδ).2 ⟨_, (y c').isBuilding.floor_le w, rfl⟩)).elim
    · obtain ⟨rfl, rfl⟩ := cylPair_eq hp
      have hr : T.Low r.1.1 r.1.2 (T.cp r p0) := Or.inl ⟨r.2, rfl⟩
      obtain ⟨s, i, h3, h4⟩ := isIface_iff.1 h1
      obtain rfl := hr.strand h3
      obtain rfl : r.1.2 = i := h3.fl_eq
      have h5 : r.1.1 = .inl ⟨c, ⟨z, hz⟩⟩ := Upp.strand (Or.inl ⟨r.2, rfl⟩) h2
      refine ⟨h5 ▸ h4.fl_eq ▸ h4, ?_⟩
      refine (congrArg (compAngle _ _) ((angle_eq h3 h4).trans (angles_eq _ _ _ _))).trans ((compAngle_raySet (h.cyl r) (h.ne _ _) (div_ne_zero (h.ne _ _) (h.ne _ _))).trans (congrArg (T.dom.raySet (ch _) (ch _) _ _) ?_))
      rw [show T.fl (T.cp r pI) = r.1.2 from rfl, h4.fl_eq, h5, mul_div_cancel₀ _ (h.ne _ _)]

/-! ## 4. The building -/

/-- **The new building**: the `y_c` with their floors distributed to `0, …, M`, and trivial cylinders on all strands. -/
def bld (h : T.Consts ch κ) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) : Building H k δ := ⟨T.dom, T.data (T.angles ch κ), isBuilding hk hδ h.good⟩

/-- **If the inserted cylinders are left out, the part of `y_c` is `y_c`.** -/
theorem Consts.isDrop (h : T.Consts ch κ) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (c : K) : IsDrop (T.data (T.angles ch κ)) (T.W c) T.M (y c).data (T.pt c) where
  emb := T.isEmb_pt c
  range := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨pt_mem_W.2 rfl, T.fl_le (T.pt c w), (kept_iff hk hδ).2 ⟨_, (y c).isBuilding.floor_le w, rfl⟩⟩
    · rintro ⟨h1, -, h2⟩
      rcases T.pt_cases x with ⟨c', w, rfl⟩ | ⟨p, w, rfl⟩
      · obtain rfl := pt_mem_W.1 h1
        exact ⟨w, rfl⟩
      · obtain ⟨j, hj, e⟩ := (kept_iff hk hδ).1 h2
        exact ((cp_mem_W.1 h1).ne_floor p.2 hj e.symm).elim
  top := (rank_top hk hδ c).symm
  floor w := (rank_f hk hδ ((y c).isBuilding.floor_le w)).symm
  a _ := rfl
  u _ := rfl
  orbit _ := rfl
  mark _ := Iff.rfl
  posAll w := mem_posAll.trans T.low_pt
  negAll w := mem_negAll.trans T.upp_pt
  trivial w := (isTrivialCyl_pt hk hδ).symm
  node w w' := by
    refine Iff.trans ⟨fun h1 => ⟨c, w, w', h1, rfl, rfl⟩, ?_⟩ isNode_iff.symm
    rintro ⟨c', a, a', h1, e, e'⟩
    obtain rfl := T.pt_fst e
    rw [T.pt_inj e, T.pt_inj e']; exact h1
  iface w w' := by
    constructor
    · intro h1
      have hz : w ∈ (y c).data.posAll := Or.inr ⟨_, h1⟩
      have hl := (y c).isBuilding.floor_le w'
      have hlt : T.f c ((y c).data.floor w) < T.f c ((y c).data.floor w') := T.mono c _ _ (by rw [h1.2]; exact Nat.lt_succ_self _) hl
      obtain ⟨x, R, hR, hx⟩ := (isRange_W (A := T.angles ch κ) c).exists_chain_up (isBuilding hk hδ h.good) (z := T.pt c w) (pt_mem_W.2 rfl) (mem_posAll.2 (T.low_pt.2 hz)) ((kept_iff hk hδ).2 ⟨_, (y c).isBuilding.floor_le w, rfl⟩)
        hlt (T.f_le hl) fun m h2 h3 h4 => by
          obtain ⟨j, hj, rfl⟩ := (kept_iff hk hδ).1 h4
          have h2' : T.f c ((y c).data.floor w) < T.f c j := h2
          have a1 : (y c).data.floor w < j := by
            by_contra h5
            rcases (not_lt.1 h5).lt_or_eq with h5 | rfl
            · exact absurd h2' (T.mono c _ _ h5 ((y c).isBuilding.floor_le w)).not_gt
            · exact lt_irrefl _ h2'
          have a2 : j < (y c).data.floor w' := by
            by_contra h5
            rcases (not_lt.1 h5).lt_or_eq with h5 | h5
            · exact absurd h3 (T.mono c _ _ h5 hj).not_gt
            · rw [h5] at h3; exact lt_irrefl _ h3
          have := h1.2; omega
      obtain ⟨hz', h5, -⟩ := h.chain hk hδ hR
      have hx' : T.fl x = T.f c ((y c).data.floor w') := hx
      rw [hx'] at h5
      obtain rfl := h5.unique (Or.inr (Or.inl ⟨c, ⟨w, hz'⟩, w', h1, rfl, rfl, rfl⟩))
      exact ⟨R, hR⟩
    · rintro ⟨R, hR⟩
      obtain ⟨hz, h5, -⟩ := h.chain hk hδ hR
      rcases h5 with ⟨h', e⟩ | ⟨c', z, q, h1, es, -, e⟩ | ⟨c', q, es, -, -⟩
      · exact (T.pt_ne_cp e).elim
      · cases es
        rw [T.pt_inj e]; exact h1
      · cases es
  angle w w' R hR := by
    obtain ⟨hz, h5, rfl⟩ := h.chain hk hδ hR
    have h6 : (y c).data.IsIface w w' := by
      rcases h5 with ⟨h', e⟩ | ⟨c', z, q, h1, es, -, e⟩ | ⟨c', q, es, -, -⟩
      · exact (T.pt_ne_cp e).elim
      · cases es
        rw [T.pt_inj e]; exact h1
      · cases es
    rw [map_tm_pt]
    exact h.angle c ⟨w, hz⟩ w' h6

/-- **The trivial cylinders of the new building are standard**, if those of the `y_c` are. -/
theorem Consts.stdCyl (h : T.Consts ch κ) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hy : ∀ c, Building.StdCyl (y c)) : Building.StdCyl (bld h hk hδ) := fun x hx => by
  rcases T.pt_cases x with ⟨c, w, rfl⟩ | ⟨p, w, rfl⟩
  · obtain ⟨P, γ, hγ, b, κ', h1, w₀, rfl⟩ := hy c w ((isTrivialCyl_pt hk hδ).1 hx)
    exact ⟨P, γ, hγ, b, fun v => T.pt c (κ' v), ⟨(T.isEmb_pt c).comp h1.emb, mem_posAll.2 (T.low_pt.2 h1.pos), mem_negAll.2 (T.upp_pt.2 h1.neg), h1.orbit_pos, h1.orbit_neg, h1.a, h1.u⟩, w₀, rfl⟩
  · exact ⟨T.orb p.1.1, par _, par_mem _, 0, T.cp p, ⟨T.isEmb_cp p, mem_posAll.2 (T.low_cp.2 rfl), mem_negAll.2 (T.upp_cp.2 rfl), Low.orbit_eq (Or.inl ⟨p.2, rfl⟩), Upp.orbit_eq (Or.inl ⟨p.2, rfl⟩), fun _ => (add_zero _).symm, fun _ => rfl⟩, w, rfl⟩

end Pattern

end SFT
