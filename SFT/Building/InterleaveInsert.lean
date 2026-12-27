import SFT.Building.InterleaveAngles

/-!
# Insertion of trivial cylinders, 1: the surface

Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, Geom. Topol. 7 (2003), 7.2 and 10; Fish–Hofer, *Lectures on Polyfolds and
Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4.

Let `y_c`, `c ∈ K`, be finitely many buildings. The floors of all `y_c` are distributed to the floors `0, …, M` of a new building: the floor `j` of `y_c` lies on the floor `f_c(j)`, `f_c` is strictly increasing, and every floor `m ≤ M` is some `f_c(j)`. An interface pair of `y_c` between the floors `j`,
`j + 1` is replaced by a chain with one trivial cylinder on every floor `m`, `f_c(j) < m < f_c(j + 1)`; a free positive puncture is continued by trivial cylinders on the floors above, a free negative one on the floors below. In addition there may be columns of trivial cylinders through all floors.

* **`Pattern y S`**: the maps `f_c`, and the orbits of the columns `s ∈ S`.
* `Pattern.Str`: the strands. A strand starts at a positive puncture of some `y_c`, or on the floor `0`. `Pattern.lo`, `Pattern.hi`: it has a cylinder on every floor `m`, `lo ≤ m < hi`.
* `Pattern.Low s i x`, `Pattern.Upp s i x`: `x` is the positive resp. negative puncture on the strand `s` on the floor `i`. `Pattern.Link`: the new interface pairs.
* **`Pattern.dom`**: the surface. **`Pattern.data`**: the building data, for given angles. `Pattern.isIface_iff`, `Pattern.isNode_iff`, `Pattern.mem_posAll`, `Pattern.mem_negAll`.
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

/-! ## 1. Nodes inside the floors -/

/-- A nodal point inside a floor is not a puncture. -/
theorem BuildingData.IsBuilding.node_not_punct {X : NodedSurface} {B : BuildingData H X} (hB : B.IsBuilding k δ) {x x' : X.S} (h : B.IsNode x x') : x ∉ B.punct := by
  have h0 : x ∈ X.nodalPts := ⟨_, h.1, Sym2.mem_mk_left _ _⟩
  rintro ((h1 | ⟨w, h1⟩) | (h1 | ⟨w, h1⟩))
  · exact disjoint_left.1 hB.free_nodal (Or.inr h1) h0
  · obtain rfl := eq_of_nodes h.1 h1.1
    have := h.2; have := h1.2; omega
  · exact disjoint_left.1 hB.free_nodal (Or.inl (Or.inl h1)) h0
  · obtain rfl := eq_of_nodes h.1 (Sym2.eq_swap ▸ h1.1)
    have := h.2; have := h1.2; omega

/-! ## 2. Strands -/

/-- **The distribution of the floors of the buildings `y_c` to the floors `0, …, M`**, and the periodic orbits of the columns. -/
structure Pattern (y : K → Building H k δ) (S : Type) where
  /-- the highest floor -/
  M : ℕ
  /-- the new floor of the floor `j` of `y_c` -/
  f : K → ℕ → ℕ
  mono : ∀ c i j, i < j → j ≤ (y c).data.top → f c i < f c j
  le : ∀ c, f c (y c).data.top ≤ M
  surj : ∀ m ≤ M, ∃ c, ∃ j ≤ (y c).data.top, f c j = m
  /-- the orbits of the columns -/
  col : S → orbits H

namespace Pattern

variable {y : K → Building H k δ} (T : Pattern y S)

/-- `f_c`, with the value `M + 1` above the highest floor. -/
def F (c : K) (j : ℕ) : ℕ := if j ≤ (y c).data.top then T.f c j else T.M + 1

theorem f_le {c : K} {j : ℕ} (hj : j ≤ (y c).data.top) : T.f c j ≤ T.M := by
  rcases hj.lt_or_eq with h | rfl
  · exact (T.mono c _ _ h le_rfl).le.trans (T.le c)
  · exact T.le c

theorem F_eq {c : K} {j : ℕ} (hj : j ≤ (y c).data.top) : T.F c j = T.f c j := if_pos hj

theorem F_le (c : K) (j : ℕ) : T.F c j ≤ T.M + 1 := by
  unfold F; split_ifs with h
  · exact (T.f_le h).trans (Nat.le_succ _)
  · exact le_rfl

theorem f_lt_F {c : K} {j : ℕ} (hj : j ≤ (y c).data.top) : T.f c j < T.F c (j + 1) := by
  unfold F; split_ifs with h
  · exact T.mono c _ _ (Nat.lt_succ_self j) h
  · exact Nat.lt_succ_of_le (T.f_le hj)

theorem f_inj {c : K} {i j : ℕ} (hi : i ≤ (y c).data.top) (hj : j ≤ (y c).data.top) (h : T.f c i = T.f c j) : i = j := by
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact absurd h (T.mono c _ _ h1 hj).ne
  · exact h1
  · exact absurd h (T.mono c _ _ h1 hi).ne'

/-- **The strands**: they start at the positive punctures of the `y_c`, at the free negative punctures (downwards), or are columns. -/
abbrev Str (_ : Pattern y S) : Type := (Σ c, (y c).data.posAll) ⊕ (Σ c, (y c).data.neg) ⊕ S

/-- The lowest floor with a cylinder on the strand. -/
def lo : T.Str → ℕ
  | .inl z => T.f z.1 ((y z.1).data.floor z.2.1) + 1
  | .inr _ => 0

/-- The first floor above the cylinders of the strand. -/
def hi : T.Str → ℕ
  | .inl z => T.F z.1 ((y z.1).data.floor z.2.1 + 1)
  | .inr (.inl q) => T.f q.1 0
  | .inr (.inr _) => T.M + 1

theorem exists_orb (s : T.Str) : ∃ P : orbits H, match s with
    | .inl z => (y z.1).data.orbit z.2.1 = some P
    | .inr (.inl q) => (y q.1).data.orbit q.2.1 = some P
    | .inr (.inr s) => P = T.col s := by
  match s with
  | .inl z => exact (y z.1).isBuilding.exists_orbit (Or.inl z.2.2)
  | .inr (.inl q) => exact (y q.1).isBuilding.exists_orbit (Or.inr (Or.inl q.2.2))
  | .inr (.inr s) => exact ⟨_, rfl⟩

/-- The periodic orbit of the strand. -/
def orb (s : T.Str) : orbits H := (T.exists_orb s).choose

theorem orb_pos (c : K) (z : (y c).data.posAll) : (y c).data.orbit z.1 = some (T.orb (.inl ⟨c, z⟩)) := (T.exists_orb (.inl ⟨c, z⟩)).choose_spec

theorem orb_neg (c : K) (q : (y c).data.neg) : (y c).data.orbit q.1 = some (T.orb (.inr (.inl ⟨c, q⟩))) := (T.exists_orb (.inr (.inl ⟨c, q⟩))).choose_spec

theorem orb_col (s : S) : T.orb (.inr (.inr s)) = T.col s := (T.exists_orb (.inr (.inr s))).choose_spec

theorem hi_le (s : T.Str) : T.hi s ≤ T.M + 1 := by
  match s with
  | .inl z => exact T.F_le _ _
  | .inr (.inl q) => exact (T.f_le (Nat.zero_le _)).trans (Nat.le_succ _)
  | .inr (.inr s) => exact le_rfl

/-- **The inserted cylinders**: one on the strand `s` on every floor `i`, `lo s ≤ i < hi s`. -/
abbrev Cyl : Type := {p : T.Str × ℕ // T.lo p.1 ≤ p.2 ∧ p.2 < T.hi p.1}

section Fin

variable [Finite K] [Finite S]

theorem finite_str : Finite T.Str := by
  have h1 : ∀ c, Finite (y c).data.posAll := fun c => ((y c).isBuilding.finite_punct.subset subset_union_left)
  have h2 : ∀ c, Finite (y c).data.neg := fun c => (y c).isBuilding.finite_neg
  infer_instance

instance : Finite T.Cyl := by
  have := T.finite_str
  refine Finite.of_injective (fun p : T.Cyl => ((p.1.1, ⟨p.1.2, p.2.2.trans_le (T.hi_le _)⟩) : T.Str × Fin (T.M + 1))) fun p q h => ?_
  have h1 := Prod.ext_iff.1 h
  exact Subtype.ext (Prod.ext h1.1 (congrArg Fin.val h1.2))

end Fin

/-- The surfaces: the `y_c` with the nodes inside the floors, and the cylinders. -/
def fam : K ⊕ T.Cyl → NodedSurface
  | .inl c => (y c).data.inner
  | .inr _ => CylEnd.Sp

/-- The points of the new surface. -/
abbrev Pt : Type := Σ i, (T.fam i).S

/-- The points of `y_c`. -/
def pt (c : K) (x : (y c).dom.S) : T.Pt := ⟨.inl c, x⟩

/-- The points of the cylinders. -/
def cp (p : T.Cyl) (w : CylEnd.Sp.S) : T.Pt := ⟨.inr p, w⟩

theorem pt_cases (x : T.Pt) : (∃ c w, x = T.pt c w) ∨ ∃ p w, x = T.cp p w := by
  obtain ⟨(c | p), w⟩ := x
  · exact Or.inl ⟨c, w, rfl⟩
  · exact Or.inr ⟨p, w, rfl⟩

theorem pt_fst {c c' : K} {x : (y c).dom.S} {x' : (y c').dom.S} (h : T.pt c x = T.pt c' x') : c = c' := Sum.inl_injective (congrArg Sigma.fst h)

theorem pt_inj {c : K} {x x' : (y c).dom.S} (h : T.pt c x = T.pt c x') : x = x' := sigma_mk_injective (β := fun i => (T.fam i).S) (i := .inl c) h

theorem cp_fst {p p' : T.Cyl} {w w' : CylEnd.Sp.S} (h : T.cp p w = T.cp p' w') : p = p' := Sum.inr_injective (congrArg Sigma.fst h)

theorem cp_inj {p : T.Cyl} {w w' : CylEnd.Sp.S} (h : T.cp p w = T.cp p w') : w = w' := sigma_mk_injective (β := fun i => (T.fam i).S) (i := .inr p) h

theorem pt_ne_cp {c : K} {x : (y c).dom.S} {p : T.Cyl} {w : CylEnd.Sp.S} : T.pt c x ≠ T.cp p w := fun h => Sum.inl_ne_inr (congrArg Sigma.fst h)

/-- The new floors. -/
def fl : T.Pt → ℕ
  | ⟨.inl c, x⟩ => T.f c ((y c).data.floor x)
  | ⟨.inr p, _⟩ => p.1.2

@[simp] theorem fl_pt (c : K) (x : (y c).dom.S) : T.fl (T.pt c x) = T.f c ((y c).data.floor x) := rfl

@[simp] theorem fl_cp (p : T.Cyl) (w : CylEnd.Sp.S) : T.fl (T.cp p w) = p.1.2 := rfl

theorem fl_le (x : T.Pt) : T.fl x ≤ T.M := by
  rcases T.pt_cases x with ⟨c, w, rfl⟩ | ⟨p, w, rfl⟩
  · exact T.f_le ((y c).isBuilding.floor_le w)
  · exact Nat.le_of_lt_succ (p.2.2.trans_le (T.hi_le _))

/-! ## 3. The punctures on the strands -/

/-- `x` is the positive puncture on the strand `s` on the floor `i`. -/
def Low (s : T.Str) (i : ℕ) (x : T.Pt) : Prop := (∃ h, x = T.cp ⟨(s, i), h⟩ p0) ∨ ∃ c, ∃ z : (y c).data.posAll, s = .inl ⟨c, z⟩ ∧ i = T.f c ((y c).data.floor z.1) ∧ x = T.pt c z.1

/-- `x` is the negative puncture on the strand `s` on the floor `i`. -/
def Upp (s : T.Str) (i : ℕ) (x : T.Pt) : Prop := (∃ h, x = T.cp ⟨(s, i), h⟩ pI) ∨
  (∃ c, ∃ z : (y c).data.posAll, ∃ q, (y c).data.IsIface z.1 q ∧ s = .inl ⟨c, z⟩ ∧ i = T.f c ((y c).data.floor q) ∧ x = T.pt c q) ∨
  ∃ c, ∃ q : (y c).data.neg, s = .inr (.inl ⟨c, q⟩) ∧ i = T.f c 0 ∧ x = T.pt c q.1

variable {T} {s s' : T.Str} {i i' : ℕ} {x x' : T.Pt}

theorem Low.fl_eq (h : T.Low s i x) : T.fl x = i := by
  rcases h with ⟨h, rfl⟩ | ⟨c, z, -, rfl, rfl⟩ <;> rfl

theorem Upp.fl_eq (h : T.Upp s i x) : T.fl x = i := by
  rcases h with ⟨h, rfl⟩ | ⟨c, z, q, -, -, rfl, rfl⟩ | ⟨c, q, -, rfl, rfl⟩
  · rfl
  · rfl
  · rw [fl_pt, (y c).isBuilding.floor_neg _ q.2]

theorem Low.range (h : T.Low s i x) : T.lo s ≤ i + 1 ∧ i < T.hi s := by
  rcases h with ⟨h, rfl⟩ | ⟨c, z, rfl, rfl, rfl⟩
  · exact ⟨h.1.trans (Nat.le_succ _), h.2⟩
  · exact ⟨le_rfl, T.f_lt_F ((y c).isBuilding.floor_le _)⟩

theorem hi_of_iface {c : K} {z : (y c).data.posAll} {q : (y c).dom.S} (h : (y c).data.IsIface z.1 q) : T.hi (.inl ⟨c, z⟩) = T.f c ((y c).data.floor q) := by
  have h1 := (y c).isBuilding.floor_le q
  change T.F c ((y c).data.floor z.1 + 1) = _
  rw [← h.2, T.F_eq h1]

theorem Upp.range (h : T.Upp s i x) : T.lo s ≤ i ∧ i ≤ T.hi s := by
  rcases h with ⟨h, rfl⟩ | ⟨c, z, q, h1, rfl, rfl, rfl⟩ | ⟨c, q, rfl, rfl, rfl⟩
  · exact ⟨h.1, h.2.le⟩
  · exact ⟨T.mono c _ _ (by rw [h1.2]; exact Nat.lt_succ_self _) ((y c).isBuilding.floor_le _), (hi_of_iface h1).ge⟩
  · exact ⟨Nat.zero_le _, le_rfl⟩

theorem Low.unique (h : T.Low s i x) (h' : T.Low s i x') : x = x' := by
  rcases h with ⟨h, rfl⟩ | ⟨c, z, rfl, rfl, rfl⟩ <;> rcases h' with ⟨h', rfl⟩ | ⟨c', z', e, e', rfl⟩
  · rfl
  · subst e e'; exact absurd h.1 (Nat.not_succ_le_self _)
  · exact absurd h'.1 (Nat.not_succ_le_self _)
  · cases e; rfl

theorem Upp.unique (h : T.Upp s i x) (h' : T.Upp s i x') : x = x' := by
  rcases h with ⟨h, rfl⟩ | ⟨c, z, q, h1, rfl, rfl, rfl⟩ | ⟨c, q, rfl, rfl, rfl⟩ <;> rcases h' with ⟨h', rfl⟩ | ⟨c', z', q', h1', e, e', rfl⟩ | ⟨c', q', e, e', rfl⟩
  · rfl
  · subst e e'; exact absurd h.2 (by rw [hi_of_iface h1']; exact lt_irrefl _)
  · subst e e'; exact absurd h.2 (lt_irrefl _)
  · exact absurd h'.2 (by rw [hi_of_iface h1]; exact lt_irrefl _)
  · cases e; rw [eq_of_nodes h1.1 h1'.1]
  · cases e
  · exact absurd h'.2 (lt_irrefl _)
  · cases e
  · cases e; rfl

theorem Low.strand (h : T.Low s i x) (h' : T.Low s' i' x) : s = s' := by
  rcases h with ⟨h, rfl⟩ | ⟨c, z, rfl, rfl, rfl⟩ <;> rcases h' with ⟨h', e⟩ | ⟨c', z', rfl, rfl, e⟩
  · exact congrArg (fun p : T.Cyl => p.1.1) (T.cp_fst e)
  · exact (T.pt_ne_cp e.symm).elim
  · exact (T.pt_ne_cp e).elim
  · obtain rfl := T.pt_fst e
    obtain rfl := Subtype.ext (T.pt_inj e); rfl

theorem iface_not_neg {c : K} {z q : (y c).dom.S} (h : (y c).data.IsIface z q) : q ∉ (y c).data.neg := fun h1 => disjoint_left.1 (y c).isBuilding.free_nodal (Or.inl (Or.inl h1)) h.mem_nodalPts.2

theorem Upp.strand (h : T.Upp s i x) (h' : T.Upp s' i' x) : s = s' := by
  rcases h with ⟨h, rfl⟩ | ⟨c, z, q, h1, rfl, rfl, rfl⟩ | ⟨c, q, rfl, rfl, rfl⟩ <;> rcases h' with ⟨h', e⟩ | ⟨c', z', q', h1', rfl, rfl, e⟩ | ⟨c', q', rfl, rfl, e⟩
  · exact congrArg (fun p : T.Cyl => p.1.1) (T.cp_fst e)
  · exact (T.pt_ne_cp e.symm).elim
  · exact (T.pt_ne_cp e.symm).elim
  · exact (T.pt_ne_cp e).elim
  · obtain rfl := T.pt_fst e
    obtain rfl := T.pt_inj e
    obtain rfl := Subtype.ext (eq_of_nodes (Sym2.eq_swap ▸ h1.1) (Sym2.eq_swap ▸ h1'.1)); rfl
  · obtain rfl := T.pt_fst e
    obtain rfl := T.pt_inj e
    exact (iface_not_neg h1 q'.2).elim
  · exact (T.pt_ne_cp e).elim
  · obtain rfl := T.pt_fst e
    obtain rfl := T.pt_inj e
    exact (iface_not_neg h1' q.2).elim
  · obtain rfl := T.pt_fst e
    obtain rfl := Subtype.ext (T.pt_inj e); rfl

variable (T) in
/-- The positive punctures of the `y_c` are those on the strands. -/
theorem low_pt {c : K} {x : (y c).dom.S} : (∃ s i, T.Low s i (T.pt c x)) ↔ x ∈ (y c).data.posAll := by
  constructor
  · rintro ⟨s, i, ⟨h, e⟩ | ⟨c', z, -, -, e⟩⟩
    · exact (T.pt_ne_cp e).elim
    · obtain rfl := T.pt_fst e
      rw [T.pt_inj e]; exact z.2
  · exact fun h => ⟨_, _, Or.inr ⟨c, ⟨x, h⟩, rfl, rfl, rfl⟩⟩

variable (T) in
theorem upp_pt {c : K} {x : (y c).dom.S} : (∃ s i, T.Upp s i (T.pt c x)) ↔ x ∈ (y c).data.negAll := by
  constructor
  · rintro ⟨s, i, ⟨h, e⟩ | ⟨c', z, q, h1, -, -, e⟩ | ⟨c', q, -, -, e⟩⟩
    · exact (T.pt_ne_cp e).elim
    · obtain rfl := T.pt_fst e
      rw [T.pt_inj e]; exact Or.inr ⟨_, h1⟩
    · obtain rfl := T.pt_fst e
      rw [T.pt_inj e]; exact Or.inl q.2
  · rintro (h | ⟨z, h⟩)
    · exact ⟨_, _, Or.inr (Or.inr ⟨c, ⟨x, h⟩, rfl, rfl, rfl⟩)⟩
    · exact ⟨_, _, Or.inr (Or.inl ⟨c, ⟨z, Or.inr ⟨_, h⟩⟩, x, h, rfl, rfl, rfl⟩)⟩

variable (T) in
theorem low_cp {p : T.Cyl} {w : CylEnd.Sp.S} : (∃ s i, T.Low s i (T.cp p w)) ↔ w = p0 := by
  constructor
  · rintro ⟨s, i, ⟨h, e⟩ | ⟨c', z, -, -, e⟩⟩
    · obtain rfl := T.cp_fst e; exact T.cp_inj e
    · exact (T.pt_ne_cp e.symm).elim
  · rintro rfl; exact ⟨_, _, Or.inl ⟨p.2, rfl⟩⟩

variable (T) in
theorem upp_cp {p : T.Cyl} {w : CylEnd.Sp.S} : (∃ s i, T.Upp s i (T.cp p w)) ↔ w = pI := by
  constructor
  · rintro ⟨s, i, ⟨h, e⟩ | ⟨c', z, q, h1, -, -, e⟩ | ⟨c', q, -, -, e⟩⟩
    · obtain rfl := T.cp_fst e; exact T.cp_inj e
    · exact (T.pt_ne_cp e.symm).elim
    · exact (T.pt_ne_cp e.symm).elim
  · rintro rfl; exact ⟨_, _, Or.inl ⟨p.2, rfl⟩⟩

theorem Low.ne_upp (h : T.Low s i x) (h' : T.Upp s' i' x) : False := by
  rcases T.pt_cases x with ⟨c, w, rfl⟩ | ⟨p, w, rfl⟩
  · exact disjoint_left.1 (y c).isBuilding.disjoint_punct (T.low_pt.1 ⟨_, _, h⟩) (T.upp_pt.1 ⟨_, _, h'⟩)
  · exact p0_ne_pI ((T.low_cp.1 ⟨_, _, h⟩).symm.trans (T.upp_cp.1 ⟨_, _, h'⟩))

/-- **Every positive puncture below the floor `M` has a partner on its strand.** -/
theorem Low.exists_upp (h : T.Low s i x) (hi : i < T.M) : ∃ x', T.Upp s (i + 1) x' := by
  have hr := h.range
  by_cases h1 : i + 1 < T.hi s
  · exact ⟨_, Or.inl ⟨⟨hr.1, h1⟩, rfl⟩⟩
  have h2 : i + 1 = T.hi s := by omega
  match s, h, h2 with
  | .inl ⟨c, z⟩, h, h2 =>
    change i + 1 = T.F c _ at h2
    have h3 : (y c).data.floor z.1 + 1 ≤ (y c).data.top := by
      by_contra h3
      rw [F, if_neg h3] at h2; omega
    rcases z with ⟨z, hz | ⟨q, hq⟩⟩
    · have := (y c).isBuilding.floor_pos z hz
      simp only at h3; omega
    · refine ⟨_, Or.inr (Or.inl ⟨c, ⟨z, Or.inr ⟨q, hq⟩⟩, q, hq, rfl, ?_, rfl⟩)⟩
      rw [h2, T.F_eq h3, hq.2]
  | .inr (.inl ⟨c, q⟩), h, h2 => exact ⟨_, Or.inr (Or.inr ⟨c, q, rfl, h2, rfl⟩)⟩
  | .inr (.inr s), h, h2 =>
    change i + 1 = T.M + 1 at h2; omega

/-- **Every negative puncture above the floor `0` has a partner on its strand.** -/
theorem Upp.exists_low (h : T.Upp s (i + 1) x) : ∃ x', T.Low s i x' := by
  have hr := h.range
  by_cases h1 : T.lo s ≤ i
  · exact ⟨_, Or.inl ⟨⟨h1, by simp only; omega⟩, rfl⟩⟩
  match s, h, hr, h1 with
  | .inl ⟨c, z⟩, h, hr, h1 =>
    change T.f c _ + 1 ≤ i + 1 ∧ _ at hr
    change ¬ T.f c _ + 1 ≤ i at h1
    exact ⟨_, Or.inr ⟨c, z, rfl, by simp only at hr h1; omega, rfl⟩⟩
  | .inr _, h, hr, h1 => exact absurd (Nat.zero_le _) h1

variable (T) in
/-- **The new interface pairs.** -/
def Link (x x' : T.Pt) : Prop := ∃ s i, T.Low s i x ∧ T.Upp s (i + 1) x'

theorem Link.fl_eq (h : T.Link x x') : T.fl x' = T.fl x + 1 := by
  obtain ⟨s, i, h1, h2⟩ := h
  rw [h1.fl_eq, h2.fl_eq]

theorem Link.right {x'' : T.Pt} (h : T.Link x x') (h' : T.Link x x'') : x' = x'' := by
  obtain ⟨s, i, h1, h2⟩ := h
  obtain ⟨s', i', h1', h2'⟩ := h'
  obtain rfl := h1.strand h1'
  obtain rfl : i = i' := h1.fl_eq.symm.trans h1'.fl_eq
  exact h2.unique h2'

theorem Link.left {x'' : T.Pt} (h : T.Link x' x) (h' : T.Link x'' x) : x' = x'' := by
  obtain ⟨s, i, h1, h2⟩ := h
  obtain ⟨s', i', h1', h2'⟩ := h'
  obtain rfl := h2.strand h2'
  obtain rfl : i = i' := Nat.succ_injective (h2.fl_eq.symm.trans h2'.fl_eq)
  exact h1.unique h1'

theorem Link.not_both {x'' : T.Pt} (h : T.Link x' x) (h' : T.Link x x'') : False := by
  obtain ⟨s, i, h1, h2⟩ := h
  obtain ⟨s', i', h1', h2'⟩ := h'
  exact h1'.ne_upp h2

/-- The points of a link are not nodal points inside a floor. -/
theorem Link.not_node {c : K} {w w' : (y c).dom.S} (hw : (y c).data.IsNode w w') : (∀ x, ¬ T.Link (T.pt c w) x) ∧ ∀ x, ¬ T.Link x (T.pt c w) := by
  have h0 := (y c).isBuilding.node_not_punct hw
  exact ⟨fun x ⟨s, i, h, _⟩ => h0 (Or.inl (T.low_pt.1 ⟨_, _, h⟩)), fun x ⟨s, i, _, h⟩ => h0 (Or.inr (T.upp_pt.1 ⟨_, _, h⟩))⟩

/-! ## 4. The surface -/

variable (T)

/-- The new pairs. -/
def pairs : Set (Sym2 T.Pt) := {p | ∃ x x', T.Link x x' ∧ p = s(x, x')}

variable [Finite K] [Finite S]

/-- **The new surface.** -/
def dom : NodedSurface :=
  NodedSurface.disj T.fam T.pairs
    (by
      have := T.finite_str
      refine (finite_iUnion fun a : T.Str × Fin (T.M + 1) => (?_ : {p | ∃ x x', T.Low a.1 a.2 x ∧ T.Upp a.1 (a.2 + 1) x' ∧ p = s(x, x')}.Subsingleton).finite).subset ?_
      · rintro _ ⟨x, x', h1, h2, rfl⟩ _ ⟨w, w', h1', h2', rfl⟩
        rw [h1.unique h1', h2.unique h2']
      · rintro _ ⟨x, x', ⟨s, i, h1, h2⟩, rfl⟩
        exact mem_iUnion.2 ⟨(s, ⟨i, by have := T.fl_le x; rw [h1.fl_eq] at this; omega⟩), x, x', h1, h2, rfl⟩)
    (by
      rintro _ ⟨x, x', h, rfl⟩ h1
      have h2 := h.fl_eq
      rw [Sym2.mk_isDiag_iff.1 h1] at h2; omega)
    (by
      rintro _ ⟨x, x', h, rfl⟩ _ ⟨w, w', h', rfl⟩ v hv hv'
      rcases Sym2.mem_iff.1 hv with rfl | rfl <;> rcases Sym2.mem_iff.1 hv' with rfl | rfl
      · rw [h.right h']
      · exact (h'.not_both h).elim
      · exact (h.not_both h').elim
      · rw [h.left h'])
    (by
      rintro _ ⟨x, x', h, rfl⟩ (c | p) w ⟨q, hq, hw⟩ hx
      · obtain ⟨w', rfl⟩ := Sym2.mem_iff_exists.1 hw
        have h2 := Link.not_node (T := T) (BuildingData.mem_inner_nodes.1 hq)
        rcases Sym2.mem_iff.1 hx with rfl | rfl
        · exact h2.1 _ h
        · exact h2.2 _ h
      · change q ∈ (CylEnd.Sp).nodes at hq
        rw [nodes_spheres] at hq; exact hq)

theorem mem_nodes {x x' : T.dom.S} : s(x, x') ∈ T.dom.nodes ↔ (∃ c w w', (y c).data.IsNode w w' ∧ x = T.pt c w ∧ x' = T.pt c w') ∨ T.Link x x' ∨ T.Link x' x := by
  constructor
  · rintro (⟨(c | p), q, hq, h⟩ | ⟨w, w', h, e⟩)
    · obtain ⟨w, w', rfl, h1⟩ := hq
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨c, w, w', h1, rfl, rfl⟩
      · exact Or.inl ⟨c, w', w, ⟨Sym2.eq_swap ▸ h1.1, h1.2.symm⟩, rfl, rfl⟩
    · change q ∈ (CylEnd.Sp).nodes at hq
      rw [nodes_spheres] at hq; exact hq.elim
    · rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  · rintro (⟨c, w, w', h, rfl, rfl⟩ | h | h)
    · exact Or.inl ⟨.inl c, _, ⟨w, w', rfl, h⟩, rfl⟩
    · exact Or.inr ⟨_, _, h, rfl⟩
    · exact Or.inr ⟨_, _, h, Sym2.eq_swap⟩

/-- The inclusion of `y_c`. -/
theorem isEmb_pt (c : K) : NodedSurface.IsEmb (X := T.dom) (Y := (y c).dom) (T.pt c) :=
  have h : NodedSurface.IsEmb (X := T.dom) (Y := (y c).data.inner) (T.pt c) := NodedSurface.isEmb_inj (𝒴 := T.fam) (.inl c)
  ⟨h.emb, h.smooth, h.inv, h.holo⟩

theorem tm_pt (c : K) (w : (y c).dom.S) : tm (y c).dom T.dom (T.pt c) w = ContinuousLinearMap.id ℝ E2 := NodedSurface.tm_inj (𝒴 := T.fam) (.inl c) w

/-- The inclusion of a cylinder. -/
theorem isEmb_cp (p : T.Cyl) : NodedSurface.IsEmb (X := T.dom) (Y := CylEnd.Sp) (T.cp p) := NodedSurface.isEmb_inj (𝒴 := T.fam) (.inr p)

/-! ## 5. The data -/

/-- **The data of the new building** for given angles. -/
def data (A : T.Str → ℕ → T.Pt → T.Pt → Set (E2 × E2)) : BuildingData H T.dom where
  neg := {x | T.fl x = 0 ∧ ∃ s i, T.Upp s i x}
  mark := {x | match (x : T.Pt) with
    | ⟨.inl c, w⟩ => w ∈ (y c).data.mark
    | ⟨.inr _, _⟩ => False}
  pos := {x | T.fl x = T.M ∧ ∃ s i, T.Low s i x}
  top := T.M
  floor := T.fl
  orbit x := match (x : T.Pt) with
    | ⟨.inl c, w⟩ => (y c).data.orbit w
    | ⟨.inr p, w⟩ => (cylD (T.orb p.1.1)).orbit w
  a x := match (x : T.Pt) with
    | ⟨.inl c, w⟩ => (y c).data.a w
    | ⟨.inr p, w⟩ => (cylD (T.orb p.1.1)).a w
  u x := match (x : T.Pt) with
    | ⟨.inl c, w⟩ => (y c).data.u w
    | ⟨.inr p, w⟩ => (cylD (T.orb p.1.1)).u w
  angle x x' := {v | ∃ s i, T.Low s i x ∧ T.Upp s (i + 1) x' ∧ v ∈ A s i x x'}

variable {T} {A : T.Str → ℕ → T.Pt → T.Pt → Set (E2 × E2)}

theorem isIface_iff {x x' : T.dom.S} : (T.data A).IsIface x x' ↔ T.Link x x' := by
  constructor
  · rintro ⟨h, h1⟩
    change T.fl x' = T.fl x + 1 at h1
    rcases T.mem_nodes.1 h with ⟨c, w, w', h2, rfl, rfl⟩ | h2 | h2
    · rw [fl_pt, fl_pt, h2.2] at h1; omega
    · exact h2
    · have := h2.fl_eq; omega
  · exact fun h => ⟨T.mem_nodes.2 (Or.inr (Or.inl h)), h.fl_eq⟩

theorem isNode_iff {x x' : T.dom.S} : (T.data A).IsNode x x' ↔ ∃ c w w', (y c).data.IsNode w w' ∧ x = T.pt c w ∧ x' = T.pt c w' := by
  constructor
  · rintro ⟨h, h1⟩
    change T.fl x = T.fl x' at h1
    rcases T.mem_nodes.1 h with h2 | h2 | h2
    · exact h2
    · have := h2.fl_eq; omega
    · have := h2.fl_eq; omega
  · rintro ⟨c, w, w', h, rfl, rfl⟩
    exact ⟨T.mem_nodes.2 (Or.inl ⟨c, w, w', h, rfl, rfl⟩), congrArg (T.f c) h.2⟩

theorem mem_posAll {x : T.dom.S} : x ∈ (T.data A).posAll ↔ ∃ s i, T.Low s i x := by
  constructor
  · rintro (h | ⟨x', h⟩)
    · exact h.2
    · obtain ⟨s, i, h1, -⟩ := isIface_iff.1 h
      exact ⟨s, i, h1⟩
  · rintro ⟨s, i, h⟩
    rcases (T.fl_le x).lt_or_eq with h1 | h1
    · obtain ⟨x', h2⟩ := h.exists_upp (h.fl_eq ▸ h1)
      exact Or.inr ⟨x', isIface_iff.2 ⟨s, i, h, h2⟩⟩
    · exact Or.inl ⟨h1, s, i, h⟩

theorem mem_negAll {x : T.dom.S} : x ∈ (T.data A).negAll ↔ ∃ s i, T.Upp s i x := by
  constructor
  · rintro (h | ⟨x', h⟩)
    · exact h.2
    · obtain ⟨s, i, -, h1⟩ := isIface_iff.1 h
      exact ⟨s, _, h1⟩
  · rintro ⟨s, i, h⟩
    match i, h with
    | 0, h => exact Or.inl ⟨h.fl_eq, s, 0, h⟩
    | i + 1, h =>
      obtain ⟨x', h2⟩ := h.exists_low
      exact Or.inr ⟨x', isIface_iff.2 ⟨s, i, h2, h⟩⟩

end Pattern

end SFT
