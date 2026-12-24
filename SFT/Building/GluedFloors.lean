import SFT.Building.BuildingIso
import SFT.Building.FloorSlice
import SFT.Building.MultiGlue

/-!
# The floors of a glued building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 2.4 (Definitions 3.1, 3.2) and
Lecture 8.3 (Definition 8.4): the interface between the floors `i - 1` and `i` has a parameter `r_i ≥ 0` besides the parameters
`a_z` of its pairs.  For `r_i = 0` it stays, and no pair is glued; for `r_i > 0` all its pairs are glued and the two floors become
one.  A building of height `1 + n` becomes one of height `1 + #{i | r_i = 0}`.

The interfaces have the index `m : Fin n`; the interface `m` lies between the floors `m` and `m + 1`.

## Main definitions

* `floorIndex r i = #{m < i | r_m = 0}`: the new number of the floor `i`; `floorBottom r i`: the lowest floor which is glued
  to `i`; **`gluedShift r i = φ(r_{b+1}) + ⋯ + φ(r_i)`**, `b = floorBottom r i`: the shift of the map on the floor `i`.
* `BuildingData.IsShape`: the conditions of a stable building on the domain, the floors, the orbits and the angles, without the maps.
* **`BuildingData.Admissible`**: `a_z = 0` if and only if `r_m = 0`, for the pairs at the interface `m`.
* **`BuildingData.glue`**: the data on the glued surface, for given maps on it.

## Main results

* `floorIndex_eq_iff`, `floorIndex_last`, `exists_floorIndex_eq`: the floors `i ≤ j` become one floor if and only if `r_m ≠ 0` for
  `i ≤ m < j`; the new height; each new floor occurs.
* **`gluedShift_succ`**: `s_{m+1} = s_m + φ(r_m)` if `r_m ≠ 0`, and `s_{m+1} = 0` if `r_m = 0`; **`eq_of_gluedShift_eq`**: the
  shifts and the set `{r_m = 0}` determine `r`.
* `glue_floor`, **`glue_isIface`**, `glue_posAll`, `glue_negAll`, `glue_orbit`: the data at the images of the points of `S`.
* **`IsShape.glue`**: the glued data satisfy all conditions which do not concern the maps; `IsShape.isBuilding`: the conditions on
  the maps which remain.
* `IsShape.exists_admissible`: admissible parameters exist for all `0 ≤ r_m < 1`; **`IsBuilding.exists_glue`**: every stable building
  can be glued with them.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev
open GWMemoir.Neck (expProfile)

noncomputable section

namespace SFT

/-! ## 1. The combinatorics of the floors -/

section Floors

variable {n : ℕ} (r : Fin n → ℝ)

open Classical in
/-- The new number of the floor `i`: the number of the interfaces below `i` with `r_m = 0`. -/
def floorIndex (i : ℕ) : ℕ := (Finset.univ.filter fun m : Fin n => (m : ℕ) < i ∧ r m = 0).card

theorem floorIndex_zero : floorIndex r 0 = 0 := by simp [floorIndex]

theorem floorIndex_mono : Monotone (floorIndex r) := fun _ _ h =>
  Finset.card_le_card fun m hm => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    exact ⟨hm.1.trans_le h, hm.2⟩

variable {r}

theorem floorIndex_succ_of_eq {m : Fin n} (h : r m = 0) : floorIndex r (m + 1) = floorIndex r m + 1 := by
  classical
  have h1 : (Finset.univ.filter fun l : Fin n => (l : ℕ) < m + 1 ∧ r l = 0) =
      insert m (Finset.univ.filter fun l : Fin n => (l : ℕ) < m ∧ r l = 0) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h3 | h3
      · exact Or.inr ⟨h3, h2⟩
      · exact Or.inl h3
    · rintro (h1 | h1)
      · rw [Fin.ext h1]; exact ⟨by omega, h⟩
      · exact ⟨by omega, h1.2⟩
  rw [floorIndex, floorIndex]
  convert Finset.card_insert_of_notMem (a := m) (s := Finset.univ.filter fun l : Fin n => (l : ℕ) < m ∧ r l = 0) (by simp) using 2

theorem floorIndex_succ_of_ne {m : Fin n} (h : r m ≠ 0) : floorIndex r (m + 1) = floorIndex r m := by
  rw [floorIndex, floorIndex]
  congr 1
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_congr_left_iff]
  intro h2
  refine ⟨fun h1 => ?_, fun h1 => by omega⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h3 | h3
  · exact h3
  · exact absurd (Fin.ext h3 ▸ h2) h

/-- **The floors `i ≤ j` become one floor** if and only if `r_m ≠ 0` for all interfaces between them. -/
theorem floorIndex_eq_iff {i j : ℕ} (hij : i ≤ j) :
    floorIndex r i = floorIndex r j ↔ ∀ m : Fin n, i ≤ m → (m : ℕ) < j → r m ≠ 0 := by
  constructor
  · intro h m h1 h2 h0
    have h3 := floorIndex_succ_of_eq h0
    have h4 := floorIndex_mono r h1
    have h5 := floorIndex_mono r (show (m : ℕ) + 1 ≤ j from h2)
    omega
  · intro h
    rw [floorIndex, floorIndex]
    congr 1
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h1 => ⟨h1.1.trans_le hij, h1.2⟩, fun h1 => ⟨not_le.1 fun h2 => h m h2 h1.1 h1.2, h1.2⟩⟩

variable (r) in
open Classical in
/-- The height minus one of the glued building is the number of the interfaces with `r_m = 0`. -/
theorem floorIndex_last : floorIndex r n = (Finset.univ.filter fun m : Fin n => r m = 0).card := by
  rw [floorIndex]
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, m.2]

theorem floorIndex_const_zero {i : ℕ} (hi : i ≤ n) : floorIndex (0 : Fin n → ℝ) i = i := by
  induction i with
  | zero => exact floorIndex_zero _
  | succ i ih => rw [show i + 1 = ((⟨i, hi⟩ : Fin n) : ℕ) + 1 from rfl, floorIndex_succ_of_eq rfl]; exact congrArg (· + 1) (ih (by omega))

/-- Each new floor occurs. -/
theorem exists_floorIndex_eq {i j : ℕ} (hj : j ≤ n) (h : i ≤ floorIndex r j) : ∃ l ≤ j, floorIndex r l = i := by
  induction j with
  | zero => exact ⟨0, le_rfl, by rw [floorIndex_zero] at h ⊢; omega⟩
  | succ j ih =>
    rcases h.eq_or_lt with h1 | h1
    · exact ⟨_, le_rfl, h1.symm⟩
    · have h2 : floorIndex r (j + 1) ≤ floorIndex r j + 1 := by
        by_cases h0 : r ⟨j, hj⟩ = 0
        · exact (floorIndex_succ_of_eq h0).le
        · exact (floorIndex_succ_of_ne h0).le.trans (Nat.le_succ _)
      obtain ⟨l, h3, h4⟩ := ih (by omega) (by omega)
      exact ⟨l, by omega, h4⟩

variable (r) in
/-- The lowest floor which is glued to the floor `i`. -/
def floorBottom (i : Fin (n + 1)) : Fin (n + 1) :=
  ⟨Nat.find (p := fun j => floorIndex r j = floorIndex r i) ⟨i, rfl⟩,
    (Nat.find_min' (p := fun j => floorIndex r j = floorIndex r i) ⟨i, rfl⟩ rfl).trans_lt i.2⟩

theorem floorIndex_bottom (i : Fin (n + 1)) : floorIndex r (floorBottom r i) = floorIndex r i :=
  Nat.find_spec (p := fun j => floorIndex r j = floorIndex r i) ⟨i, rfl⟩

theorem floorBottom_le_of_eq {i j : Fin (n + 1)} (h : floorIndex r j = floorIndex r i) : floorBottom r i ≤ j :=
  Nat.find_min' (p := fun j => floorIndex r j = floorIndex r i) ⟨i, rfl⟩ h

theorem floorBottom_le (i : Fin (n + 1)) : floorBottom r i ≤ i := floorBottom_le_of_eq rfl

theorem floorBottom_congr {i j : Fin (n + 1)} (h : floorIndex r i = floorIndex r j) : floorBottom r i = floorBottom r j :=
  le_antisymm (floorBottom_le_of_eq ((floorIndex_bottom j).trans h.symm)) (floorBottom_le_of_eq ((floorIndex_bottom i).trans h))

/-- The lowest floors are `0` and the floors above the interfaces with `r_m = 0`. -/
theorem floorBottom_succ_of_eq {m : Fin n} (h : r m = 0) : floorBottom r m.succ = m.succ := by
  refine le_antisymm (floorBottom_le _) (Fin.le_def.2 ?_)
  by_contra h1
  have h2 : ((floorBottom r m.succ : Fin (n + 1)) : ℕ) ≤ m := by
    have : ((m.succ : Fin (n + 1)) : ℕ) = m + 1 := Fin.val_succ m
    omega
  have h3 := floorIndex_mono r h2
  have h4 := floorIndex_bottom (r := r) m.succ
  rw [Fin.val_succ, floorIndex_succ_of_eq h] at h4
  omega

variable (r) in
/-- **The shift of the floor `i`** in the glued building, `s_i = φ(r_{b+1}) + ⋯ + φ(r_i)` with the lowest floor `b` glued to `i`. -/
def gluedShift (i : Fin (n + 1)) : ℝ := floorShift r (floorBottom r i) i

theorem floorShift_self (i : Fin (n + 1)) : floorShift r i i = 0 := by
  refine Finset.sum_eq_zero fun m hm => ?_
  have h := (Finset.mem_filter.1 hm).2
  exact absurd (h.1.trans_lt Fin.castSucc_lt_succ) (not_lt.2 h.2)

/-- The lowest floor is not shifted. -/
theorem gluedShift_bottom (i : Fin (n + 1)) : gluedShift r (floorBottom r i) = 0 := by
  rw [gluedShift, floorBottom_congr (floorIndex_bottom i), floorShift_self]

theorem gluedShift_zero : gluedShift r 0 = 0 := by
  rw [gluedShift, le_antisymm (floorBottom_le 0) (Fin.zero_le _), floorShift_self]

/-- **The shifts at an interface**: `s_{m+1} = 0` if `r_m = 0`, and `s_{m+1} = s_m + φ(r_m)` if `r_m ≠ 0`. -/
theorem gluedShift_succ (m : Fin n) : (r m = 0 → gluedShift r m.succ = 0) ∧
    (r m ≠ 0 → gluedShift r m.succ = gluedShift r m.castSucc + expProfile (r m)) := by
  refine ⟨fun h => by rw [gluedShift, floorBottom_succ_of_eq h, floorShift_self], fun h => ?_⟩
  have h1 : floorBottom r m.succ = floorBottom r m.castSucc := floorBottom_congr (by
    rw [Fin.val_succ, Fin.val_castSucc, floorIndex_succ_of_ne h])
  have h2 := floorBottom_le (r := r) m.castSucc
  rw [gluedShift, gluedShift, h1, floorShift, floorShift]
  have h3 : (Finset.univ.filter fun l : Fin n => floorBottom r m.castSucc ≤ l.castSucc ∧ l.succ ≤ m.succ) =
      insert m (Finset.univ.filter fun l : Fin n => floorBottom r m.castSucc ≤ l.castSucc ∧ l.succ ≤ m.castSucc) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def, Fin.val_succ, Fin.val_castSucc,
      Fin.ext_iff] at h2 ⊢
    omega
  have h4 : m ∉ Finset.univ.filter fun l : Fin n => floorBottom r m.castSucc ≤ l.castSucc ∧ l.succ ≤ m.castSucc := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.val_succ, Fin.val_castSucc]
    omega
  rw [h3, Finset.sum_insert h4, add_comm]

/-- **The shifts determine the parameters**: if `r`, `r'` are non-negative, vanish at the same interfaces and have the same shifts,
they are equal. -/
theorem eq_of_gluedShift_eq {r' : Fin n → ℝ} (hr : ∀ m, 0 ≤ r m) (hr' : ∀ m, 0 ≤ r' m) (h0 : ∀ m, r m = 0 ↔ r' m = 0)
    (h : gluedShift r = gluedShift r') : r = r' := by
  funext m
  by_cases h1 : r m = 0
  · rw [h1, (h0 m).1 h1]
  · have h1' : r' m ≠ 0 := fun h => h1 ((h0 m).2 h)
    have h2 := (gluedShift_succ (r := r) m).2 h1
    have h3 := (gluedShift_succ (r := r') m).2 h1'
    rw [h] at h2
    have h4 : expProfile (r m) = expProfile (r' m) := by linarith
    have p1 := (hr m).lt_of_ne' h1
    have p2 := (hr' m).lt_of_ne' h1'
    have h5 : Real.exp (r m)⁻¹ = Real.exp (r' m)⁻¹ := by
      rw [expProfile, expProfile] at h4
      linarith
    exact inv_injective (Real.exp_injective h5)

end Floors

/-! ## 2. The conditions which do not concern the maps -/

section Shape

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

/-- The conditions of `BuildingData.IsBuilding` on the domain, the floors, the orbits and the angles. -/
structure BuildingData.IsShape {X : NodedSurface} (B : BuildingData H X) : Prop where
  finite_neg : B.neg.Finite
  finite_mark : B.mark.Finite
  finite_pos : B.pos.Finite
  neg_mark : Disjoint B.neg B.mark
  neg_pos : Disjoint B.neg B.pos
  mark_pos : Disjoint B.mark B.pos
  free_nodal : Disjoint (B.neg ∪ B.mark ∪ B.pos) X.nodalPts
  floor_const : IsLocallyConstant B.floor
  floor_le : ∀ x, B.floor x ≤ B.top
  floor_surj : ∀ i ≤ B.top, ∃ x, B.floor x = i
  floor_node : ∀ x y, s(x, y) ∈ X.nodes → B.floor x = B.floor y ∨ B.IsIface x y ∨ B.IsIface y x
  floor_neg : ∀ x ∈ B.neg, B.floor x = 0
  floor_pos : ∀ x ∈ B.pos, B.floor x = B.top
  orbit_none : ∀ x, B.orbit x = none ↔ x ∉ B.punct
  orbit_iface : ∀ z z', B.IsIface z z' → B.orbit z = B.orbit z'
  angle_iface : ∀ z z', B.IsIface z z' → X.IsAngle z z' (B.angle z z')
  angle_empty : ∀ z z', ¬ B.IsIface z z' → B.angle z z' = ∅

theorem BuildingData.IsBuilding.isShape {X : NodedSurface} {B : BuildingData H X} {k : ℕ} {δ : OrbitsStar H → ℝ}
    (h : B.IsBuilding k δ) : B.IsShape where
  finite_neg := h.finite_neg
  finite_mark := h.finite_mark
  finite_pos := h.finite_pos
  neg_mark := h.neg_mark
  neg_pos := h.neg_pos
  mark_pos := h.mark_pos
  free_nodal := h.free_nodal
  floor_const := h.floor_const
  floor_le := h.floor_le
  floor_surj i hi := (h.nontrivial i hi).imp fun _ h => h.1
  floor_node := h.floor_node
  floor_neg := h.floor_neg
  floor_pos := h.floor_pos
  orbit_none := h.orbit_none
  orbit_iface := h.orbit_iface
  angle_iface := h.angle_iface
  angle_empty := h.angle_empty

/-- **The conditions on the maps**, for data with the conditions `IsShape`. -/
theorem BuildingData.IsShape.isBuilding {X : NodedSurface} {B : BuildingData H X} {k : ℕ} {δ : OrbitsStar H → ℝ} (h : B.IsShape)
    (ha : ContinuousOn B.a B.punctᶜ) (hu : ContinuousOn B.u B.punctᶜ)
    (regular : ∀ x, x ∉ B.punct → x ∉ X.nodalPts → X.IsHlocNear (F := ℝ) k B.a x ∧ X.IsHlocNear (F := E) k B.u x)
    (nodal : ∀ x y, B.IsNode x y → X.IsClassNear (F := ℝ) k (δ none) B.a x ∧ X.IsClassNear (F := E) k (δ none) B.u x ∧
      B.a x = B.a y ∧ B.u x = B.u y)
    (end_pos : ∀ z ∈ B.posAll, ∀ P, B.orbit z = some P → X.HasEnd k (δ (some P)) 1 P.1 B.a B.u z)
    (end_neg : ∀ z ∈ B.negAll, ∀ P, B.orbit z = some P → X.HasEnd k (δ (some P)) (-1) P.1 B.a B.u z)
    (angle_match : ∀ z z', ∀ v ∈ B.angle z z', ∃ q, X.IsDirLimit B.u z v.1 q ∧ X.IsDirLimit B.u z' v.2 q)
    (area_nonneg : ∀ x, 0 ≤ B.area x) (stable : ∀ x, ¬ B.IsTrivialCyl x → B.IsUnstable x → 0 < B.area x)
    (nontrivial : ∀ i ≤ B.top, ∃ x, B.floor x = i ∧ ¬ B.IsTrivialCyl x) : B.IsBuilding k δ where
  finite_neg := h.finite_neg
  finite_mark := h.finite_mark
  finite_pos := h.finite_pos
  neg_mark := h.neg_mark
  neg_pos := h.neg_pos
  mark_pos := h.mark_pos
  free_nodal := h.free_nodal
  floor_const := h.floor_const
  floor_le := h.floor_le
  floor_node := h.floor_node
  floor_neg := h.floor_neg
  floor_pos := h.floor_pos
  orbit_none := h.orbit_none
  orbit_iface := h.orbit_iface
  continuousOn_a := ha
  continuousOn_u := hu
  regular := regular
  nodal := nodal
  end_pos := end_pos
  end_neg := end_neg
  angle_iface := h.angle_iface
  angle_empty := h.angle_empty
  angle_match := angle_match
  area_nonneg := area_nonneg
  stable := stable
  nontrivial := nontrivial

end Shape

/-! ## 3. The glued building -/

section Glue

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
  {I : Type} [Finite I] {Y : I → NodalSurface 0}

namespace BuildingData

variable (B : BuildingData H (NodedSurface.sigma Y))

/-- **Admissible parameters**: the interface `m` has the parameter `r_m ≥ 0`, and its pairs have parameters `a_z` with
`a_z = 0` if and only if `r_m = 0`.  An interface without pairs has the parameter `r_m` only. -/
structure Admissible (a : MultiPar Y) (r : Fin B.top → ℝ) : Prop where
  nonneg : ∀ m, 0 ≤ r m
  iface : ∀ z z', B.IsIface z z' → ∀ m : Fin B.top, (m : ℕ) = B.floor z → (a.at' z = 0 ↔ r m = 0)

variable {B} {𝒟 : MultiDisks Y} {a : MultiPar Y} {r : Fin B.top → ℝ}

/-- **Admissible parameters exist** for all `0 ≤ r_m < 1`, with arbitrary parameters at the nodes inside the floors. -/
theorem IsShape.exists_admissible (hB : B.IsShape) (h0 : ∀ m, 0 ≤ r m) (h1 : ∀ m, r m < 1) (b : MultiPar Y) :
    ∃ a : MultiPar Y, B.Admissible a r ∧ ∀ z z', B.IsNode z z' → a.at' z = b.at' z := by
  classical
  let g : ℕ → ℂ := fun i => if h : i < B.top then (r ⟨i, h⟩ : ℂ) else 0
  have hg : ∀ i, ‖g i‖ < 1 := fun i => by
    by_cases h : i < B.top
    · simp only [g, dif_pos h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h0 _), h1]
    · simp only [g, dif_neg h, norm_zero, zero_lt_one]
  let f : (NodedSurface.sigma Y).S → ℂ := fun z =>
    if ∃ z', B.IsIface z z' then g (B.floor z) else if ∃ z', B.IsIface z' z then g (B.floor z - 1) else b.at' z
  have hb : ∀ z, ‖b.at' z‖ < 1 := fun z => by
    rw [MultiPar.at']
    split_ifs
    · exact PlumbingPar.norm_lt _ _
    · simp
  -- a point belongs to one pair
  have uniq : ∀ {x y z : (NodedSurface.sigma Y).S}, s(x, y) ∈ (NodedSurface.sigma Y).nodes →
      s(x, z) ∈ (NodedSurface.sigma Y).nodes → y = z := fun {x y z} h h' => by
    have h2 := (NodedSurface.sigma Y).disjoint _ h _ h' x (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
    exact Sym2.congr_right.1 h2
  have swap : ∀ {x y : (NodedSurface.sigma Y).S}, s(x, y) ∈ (NodedSurface.sigma Y).nodes →
      s(y, x) ∈ (NodedSurface.sigma Y).nodes := fun {x y} h => by rwa [Sym2.eq_swap]
  have f1 : ∀ z z', B.IsIface z z' → f z = g (B.floor z) := fun z z' h => if_pos ⟨z', h⟩
  have f2 : ∀ z z', B.IsIface z z' → f z' = g (B.floor z) := fun z z' h => by
    have h3 : ¬ ∃ z'', B.IsIface z' z'' := by
      rintro ⟨z'', h'⟩
      obtain rfl := uniq (swap h.1) h'.1
      have := h.2; have := h'.2; omega
    change (if _ then _ else _) = _
    rw [if_neg h3, if_pos ⟨z, h⟩, h.2, Nat.add_sub_cancel]
  have f3 : ∀ z z', s(z, z') ∈ (NodedSurface.sigma Y).nodes → B.floor z = B.floor z' → f z = b.at' z := fun z z' h h' => by
    have h3 : ¬ ∃ z'', B.IsIface z z'' := by
      rintro ⟨z'', h4⟩
      obtain rfl := uniq h h4.1
      have := h4.2; omega
    have h4 : ¬ ∃ z'', B.IsIface z'' z := by
      rintro ⟨z'', h4⟩
      obtain rfl := uniq h (swap h4.1)
      have := h4.2; omega
    change (if _ then _ else _) = _
    rw [if_neg h3, if_neg h4]
  obtain ⟨a, ha⟩ := MultiPar.exists_of_fun (Y := Y) f (fun z => by
      change ‖if _ then _ else _‖ < 1
      split_ifs
      exacts [hg _, hg _, hb _]) fun z z' h => by
    rcases hB.floor_node z z' h with h2 | h2 | h2
    · rw [f3 z z' h h2, f3 z' z (swap h) h2.symm, b.at_eq_of_mem_nodes h]
    · rw [f1 _ _ h2, f2 _ _ h2]
    · rw [f1 _ _ h2, f2 _ _ h2]
  refine ⟨a, ⟨h0, fun z z' h m hm => ?_⟩, fun z z' h => ?_⟩
  · rw [ha z h.mem_nodalPts.1, f1 z z' h, ← hm]
    simp only [g, dif_pos m.2, Complex.ofReal_eq_zero]
  · rw [ha z ⟨_, h.1, Sym2.mem_mk_left _ _⟩, f3 z z' h.1 h.2]

variable {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝒟 c).AgreesOn (k c))

/-- A representative in `S°` of a point of the glued surface. -/
def rep (ζ : (𝒟.glued a hk).S) : (NodedSurface.sigma Y).S := (MultiDisks.exists_rep hk ζ).choose

theorem rep_mem (ζ : (𝒟.glued a hk).S) : rep hk ζ ∈ 𝒟.dom a := (MultiDisks.exists_rep hk ζ).choose_spec.1

theorem proj_rep (ζ : (𝒟.glued a hk).S) : 𝒟.proj a hk (rep hk ζ) = ζ := (MultiDisks.exists_rep hk ζ).choose_spec.2

variable (B 𝒟 a r) in
/-- **The glued building** for maps `(a', u')` on the glued surface: the free punctures and marked points are the images of the ones
of `S`; the floors are numbered by `floorIndex r`; the orbits and angles are the ones at the interfaces which remain. -/
def glue (a' : (𝒟.glued a hk).S → ℝ) (u' : (𝒟.glued a hk).S → Q) : BuildingData H (𝒟.glued a hk) where
  neg := 𝒟.proj a hk '' B.neg
  mark := 𝒟.proj a hk '' B.mark
  pos := 𝒟.proj a hk '' B.pos
  top := floorIndex r B.top
  floor ζ := floorIndex r (B.floor (rep hk ζ))
  orbit ζ := B.orbit (rep hk ζ)
  a := a'
  u := u'
  angle ζ ζ' := {w | ∃ z z', B.IsIface z z' ∧ a.at' z = 0 ∧ 𝒟.proj a hk z = ζ ∧ 𝒟.proj a hk z' = ζ' ∧
    w ∈ Prod.map (𝒟.D a hk z) (𝒟.D a hk z') '' B.angle z z'}

variable {a' : (𝒟.glued a hk).S → ℝ} {u' : (𝒟.glued a hk).S → Q}

/-- The new floors agree at the two points of a glued pair. -/
theorem IsShape.floorIndex_eq (hB : B.IsShape) (ha : B.Admissible a r) {z z' : (NodedSurface.sigma Y).S}
    (h : s(z, z') ∈ (NodedSurface.sigma Y).nodes) (h0 : a.at' z ≠ 0) : floorIndex r (B.floor z) = floorIndex r (B.floor z') := by
  have key : ∀ z z', B.IsIface z z' → a.at' z ≠ 0 → floorIndex r (B.floor z) = floorIndex r (B.floor z') := fun z z' h h0 => by
    have h1 : B.floor z < B.top := by have := hB.floor_le z'; have := h.2; omega
    rw [h.2]
    exact (floorIndex_succ_of_ne (m := ⟨B.floor z, h1⟩) fun h2 => h0 ((ha.iface z z' h ⟨B.floor z, h1⟩ rfl).2 h2)).symm
  rcases hB.floor_node z z' h with h1 | h1 | h1
  · rw [h1]
  · exact key z z' h1 h0
  · exact (key z' z h1 (by rwa [← a.at_eq_of_mem_nodes h])).symm

theorem IsShape.floorIndex_const (hB : B.IsShape) : IsLocallyConstant fun p => floorIndex r (B.floor p) :=
  hB.floor_const.comp (floorIndex r)

/-- **The floors of the glued building.** -/
theorem IsShape.glue_floor (hB : B.IsShape) (ha : B.Admissible a r) {p : (NodedSurface.sigma Y).S} (hp : p ∈ 𝒟.dom a) :
    (B.glue 𝒟 a r hk a' u').floor (𝒟.proj a hk p) = floorIndex r (B.floor p) := by
  obtain ⟨g, -, hg⟩ := MultiDisks.exists_descend (𝒟 := 𝒟) (a := a) hk (hB.floorIndex_const (r := r)) fun z z' h h0 => hB.floorIndex_eq ha h h0
  have h1 := hg _ (rep_mem hk (𝒟.proj a hk p))
  rw [proj_rep, hg p hp] at h1
  exact h1.symm

theorem IsShape.isLocallyConstant_glue_floor (hB : B.IsShape) (ha : B.Admissible a r) :
    IsLocallyConstant (B.glue 𝒟 a r hk a' u').floor := by
  obtain ⟨g, h1, hg⟩ := MultiDisks.exists_descend (𝒟 := 𝒟) (a := a) hk (hB.floorIndex_const (r := r)) fun z z' h h0 => hB.floorIndex_eq ha h h0
  have : (B.glue 𝒟 a r hk a' u').floor = g := funext fun ζ => by
    have h2 := hg _ (rep_mem hk ζ)
    rw [proj_rep] at h2
    exact h2.symm
  rw [this]; exact h1

/-- An interface pair with parameter `0` belongs to an interface with `r_m = 0`. -/
theorem IsShape.floorIndex_iface (hB : B.IsShape) (ha : B.Admissible a r) {z z' : (NodedSurface.sigma Y).S} (h : B.IsIface z z')
    (h0 : a.at' z = 0) : floorIndex r (B.floor z') = floorIndex r (B.floor z) + 1 := by
  have h1 : B.floor z < B.top := by have := hB.floor_le z'; have := h.2; omega
  rw [h.2]
  exact floorIndex_succ_of_eq (m := ⟨B.floor z, h1⟩) ((ha.iface z z' h ⟨B.floor z, h1⟩ rfl).1 h0)

/-- The points of an unglued pair lie in `S°`. -/
theorem mem_core_of_nodes {z z' : (NodedSurface.sigma Y).S} (h : s(z, z') ∈ (NodedSurface.sigma Y).nodes) (h0 : a.at' z = 0) :
    z ∈ 𝒟.core a ∧ z' ∈ 𝒟.core a :=
  ⟨MultiDisks.mem_core_of_at ⟨_, h, Sym2.mem_mk_left _ _⟩ h0,
    MultiDisks.mem_core_of_at ⟨_, h, Sym2.mem_mk_right _ _⟩ ((a.at_eq_of_mem_nodes h).symm.trans h0)⟩

/-- **The interface pairs of the glued building** are the images of the pairs at the interfaces with `r_m = 0`. -/
theorem IsShape.glue_isIface (hB : B.IsShape) (ha : B.Admissible a r) {ζ ζ' : (𝒟.glued a hk).S} :
    (B.glue 𝒟 a r hk a' u').IsIface ζ ζ' ↔
      ∃ z z', B.IsIface z z' ∧ a.at' z = 0 ∧ 𝒟.proj a hk z = ζ ∧ 𝒟.proj a hk z' = ζ' := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨z, z', h3, h0, rfl, rfl⟩ := (MultiDisks.mem_nodes_glued hk).1 h1
    obtain ⟨h4, h4'⟩ := mem_core_of_nodes (𝒟 := 𝒟) h3 h0
    rw [hB.glue_floor hk ha (MultiDisks.core_subset_dom h4), hB.glue_floor hk ha (MultiDisks.core_subset_dom h4')] at h2
    refine ⟨z, z', ?_, h0, rfl, rfl⟩
    rcases hB.floor_node z z' h3 with h | h | h
    · rw [h] at h2; omega
    · exact h
    · have := floorIndex_mono r (show B.floor z' ≤ B.floor z by have := h.2; omega); omega
  · rintro ⟨z, z', h, h0, rfl, rfl⟩
    obtain ⟨h4, h4'⟩ := mem_core_of_nodes (𝒟 := 𝒟) h.1 h0
    refine ⟨(MultiDisks.mem_nodes_glued hk).2 ⟨z, z', h.1, h0, rfl, rfl⟩, ?_⟩
    rw [hB.glue_floor hk ha (MultiDisks.core_subset_dom h4), hB.glue_floor hk ha (MultiDisks.core_subset_dom h4')]
    exact hB.floorIndex_iface ha h h0

section Punct

variable (hB : B.IsShape) (ha : B.Admissible a r) (hfree : B.neg ∪ B.mark ∪ B.pos ⊆ 𝒟.core a)

include hB ha hfree

theorem IsShape.glue_posAll : (B.glue 𝒟 a r hk a' u').posAll = 𝒟.proj a hk '' (B.posAll ∩ 𝒟.dom a) := by
  ext ζ
  constructor
  · rintro (⟨z, hz, rfl⟩ | ⟨ζ', h⟩)
    · exact ⟨z, ⟨Or.inl hz, MultiDisks.core_subset_dom (hfree (Or.inr hz))⟩, rfl⟩
    · obtain ⟨z, z', h1, h0, rfl, rfl⟩ := (hB.glue_isIface hk ha).1 h
      exact ⟨z, ⟨Or.inr ⟨z', h1⟩, MultiDisks.core_subset_dom (mem_core_of_nodes h1.1 h0).1⟩, rfl⟩
  · rintro ⟨z, ⟨hz | ⟨z', h⟩, hd⟩, rfl⟩
    · exact Or.inl ⟨z, hz, rfl⟩
    · exact Or.inr ⟨_, (hB.glue_isIface hk ha).2 ⟨z, z', h, (MultiDisks.nodal_mem_dom_iff h.mem_nodalPts.1).1 hd, rfl, rfl⟩⟩

theorem IsShape.glue_negAll : (B.glue 𝒟 a r hk a' u').negAll = 𝒟.proj a hk '' (B.negAll ∩ 𝒟.dom a) := by
  ext ζ
  constructor
  · rintro (⟨z, hz, rfl⟩ | ⟨ζ', h⟩)
    · exact ⟨z, ⟨Or.inl hz, MultiDisks.core_subset_dom (hfree (Or.inl (Or.inl hz)))⟩, rfl⟩
    · obtain ⟨z, z', h1, h0, rfl, rfl⟩ := (hB.glue_isIface hk ha).1 h
      exact ⟨z', ⟨Or.inr ⟨z, h1⟩, MultiDisks.core_subset_dom (mem_core_of_nodes h1.1 h0).2⟩, rfl⟩
  · rintro ⟨z, ⟨hz | ⟨z', h⟩, hd⟩, rfl⟩
    · exact Or.inl ⟨z, hz, rfl⟩
    · refine Or.inr ⟨_, (hB.glue_isIface hk ha).2 ⟨z', z, h, ?_, rfl, rfl⟩⟩
      rw [a.at_eq_of_mem_nodes h.1]
      exact (MultiDisks.nodal_mem_dom_iff h.mem_nodalPts.2).1 hd

theorem IsShape.glue_punct : (B.glue 𝒟 a r hk a' u').punct = 𝒟.proj a hk '' (B.punct ∩ 𝒟.dom a) := by
  rw [punct, hB.glue_posAll hk ha hfree, hB.glue_negAll hk ha hfree, ← image_union, ← union_inter_distrib_right, punct]

omit ha in
/-- The punctures in `S°` lie in the core. -/
theorem IsShape.punct_subset_core : B.punct ∩ 𝒟.dom a ⊆ 𝒟.core a := by
  rintro z ⟨hz, hd⟩
  rcases punct_subset_special hz with h | h
  · exact hfree h
  · exact MultiDisks.mem_core_of_at h ((MultiDisks.nodal_mem_dom_iff h).1 hd)

theorem IsShape.proj_mem_glue_punct {p : (NodedSurface.sigma Y).S} (hp : p ∈ 𝒟.dom a) :
    𝒟.proj a hk p ∈ (B.glue 𝒟 a r hk a' u').punct ↔ p ∈ B.punct := by
  rw [hB.glue_punct hk ha hfree]
  constructor
  · rintro ⟨q, hq, h⟩
    rw [← MultiDisks.eq_of_proj_eq hk (hB.punct_subset_core hfree hq) hp h]; exact hq.1
  · exact fun h => ⟨p, ⟨h, hp⟩, rfl⟩

omit ha in
/-- **The orbits of the glued building.** -/
theorem IsShape.glue_orbit {p : (NodedSurface.sigma Y).S} (hp : p ∈ 𝒟.dom a) :
    (B.glue 𝒟 a r hk a' u').orbit (𝒟.proj a hk p) = B.orbit p := by
  change B.orbit (rep hk (𝒟.proj a hk p)) = _
  rcases (MultiDisks.proj_eq_iff hk (rep_mem hk _) hp).1 (proj_rep hk _) with h | h
  · rw [h]
  · have h1 : ∀ {p q}, 𝒟.Rel a p q → B.orbit p = none := fun {p q} h => (hB.orbit_none p).2 fun h2 =>
      h.not_mem_core (hB.punct_subset_core hfree ⟨h2, h.mem_dom⟩)
    rw [h1 h, h1 h.symm]

end Punct

/-- The differential of the projection maps angles at unglued pairs to angles. -/
theorem image_isAngle {z z' : (NodedSurface.sigma Y).S} (hz : z ∈ 𝒟.dom a) (hz' : z' ∈ 𝒟.dom a) {A : Set (E2 × E2)}
    (h : (MultiDisks.withK k).IsAngle z z' A) :
    (𝒟.glued a hk).IsAngle (𝒟.proj a hk z) (𝒟.proj a hk z') (Prod.map (𝒟.D a hk z) (𝒟.D a hk z') '' A) := by
  have hrot : ∀ {p}, p ∈ 𝒟.dom a → ∀ (θ : ℝ) v, 𝒟.D a hk p ((MultiDisks.withK k).rot p θ v) =
      (𝒟.glued a hk).rot (𝒟.proj a hk p) θ (𝒟.D a hk p v) := fun {p} hp θ v => by
    change 𝒟.D a hk p (_ + _) = _
    rw [map_add, map_smul, map_smul, MultiDisks.D_J hk hp]; rfl
  obtain ⟨v, w, hv, hw, rfl⟩ := h
  have hinj : ∀ {p}, p ∈ 𝒟.dom a → ∀ {v}, v ≠ 0 → 𝒟.D a hk p v ≠ 0 := fun {p} hp {v} hv h0 =>
    hv ((MultiDisks.D_bijective hk hp).1 (h0.trans (map_zero _).symm))
  refine ⟨𝒟.D a hk z v, 𝒟.D a hk z' w, hinj hz hv, hinj hz' hw, ?_⟩
  ext p
  constructor
  · rintro ⟨_, ⟨s, s', hs, hs', θ, rfl⟩, rfl⟩
    exact ⟨s, s', hs, hs', θ, by simp only [Prod.map_apply, map_smul, hrot hz, hrot hz']⟩
  · rintro ⟨s, s', hs, hs', θ, rfl⟩
    exact ⟨_, ⟨s, s', hs, hs', θ, rfl⟩, by simp only [Prod.map_apply, map_smul, hrot hz, hrot hz']⟩

/-- The angles at the nodal points do not depend on the structure away from the discs. -/
theorem isAngle_withK {𝒟 : MultiDisks Y} (hk : ∀ c, (𝒟 c).AgreesOn (k c)) {z z' : (NodedSurface.sigma Y).S}
    (h : s(z, z') ∈ (NodedSurface.sigma Y).nodes) {A : Set (E2 × E2)} (hA : (NodedSurface.sigma Y).IsAngle z z' A) :
    (MultiDisks.withK k).IsAngle z z' A := by
  obtain ⟨c, x, rfl, rfl⟩ := mem_nodes_sigma.1 h
  have h1 : ∀ x : nodalPts (Y c), (MultiDisks.withK k).j.J ⟨c, x.1⟩ = (NodedSurface.sigma Y).j.J ⟨c, x.1⟩ := fun x =>
    hk c x _ (SmallDiskStructure.self_mem_cdisk x zero_le_one)
  obtain ⟨v, w, hv, hw, rfl⟩ := hA
  refine ⟨v, w, hv, hw, ?_⟩
  simp only [NodedSurface.angleClass, NodedSurface.rot, h1]

/-- Each component of `S` meets `S°`. -/
theorem exists_mem_dom {R : Type*} {f : (NodedSurface.sigma Y).S → R} (hf : IsLocallyConstant f) (p : (NodedSurface.sigma Y).S) :
    ∃ q ∈ 𝒟.dom a, f q = f p := by
  obtain ⟨c, p⟩ := p
  by_cases h : p ∈ (𝒟 c).dom (a c)
  · exact ⟨⟨c, p⟩, h, rfl⟩
  · simp only [SmallDiskStructure.dom, mem_ofPred_eq, not_forall, not_not] at h
    obtain ⟨x, h0, hx⟩ := h
    have h1 : (𝒟 c).pt x 1 ∈ (𝒟 c).cdisk x 1 := SmallDiskStructure.pt_mem_cdisk (by simp) (by simp)
    refine ⟨⟨c, (𝒟 c).pt x 1⟩, ?_, ?_⟩
    · refine (SmallDiskStructure.mem_dom_iff h1).2 fun _ => ?_
      rw [SmallDiskStructure.chart_pt (by simp), norm_one]; exact (a c).norm_lt x
    · exact hf.apply_eq_of_isPreconnected (MultiDisks.isPreconnected_disc (𝒟 := 𝒟) c x) ⟨_, h1, rfl⟩
        ⟨p, SmallDiskStructure.cdisk_mono ((a c).norm_lt x).le hx, rfl⟩

omit [Finite I] in
theorem disjoint_image_core {α β : Type*} {f : α → β} {s t C : Set α} (hf : InjOn f C) (hs : s ⊆ C) (ht : t ⊆ C) (h : Disjoint s t) :
    Disjoint (f '' s) (f '' t) := by
  rw [Set.disjoint_iff_inter_eq_empty, ← hf.image_inter hs ht, h.inter_eq, image_empty]

/-- **The glued data satisfy all conditions of a stable building which do not concern the maps**: finitely many disjoint free
punctures and marked points away from the nodal points, the floors, the orbits and the angles at the interfaces.  The height is
one plus the number of the interfaces with `r_m = 0`. -/
theorem IsShape.glue (hB : B.IsShape) (ha : B.Admissible a r) (hfree : B.neg ∪ B.mark ∪ B.pos ⊆ 𝒟.core a) :
    (B.glue 𝒟 a r hk a' u').IsShape where
  finite_neg := hB.finite_neg.image _
  finite_mark := hB.finite_mark.image _
  finite_pos := hB.finite_pos.image _
  neg_mark := disjoint_image_core (MultiDisks.injOn_core hk) (fun _ h => hfree (Or.inl (Or.inl h)))
    (fun _ h => hfree (Or.inl (Or.inr h))) hB.neg_mark
  neg_pos := disjoint_image_core (MultiDisks.injOn_core hk) (fun _ h => hfree (Or.inl (Or.inl h)))
    (fun _ h => hfree (Or.inr h)) hB.neg_pos
  mark_pos := disjoint_image_core (MultiDisks.injOn_core hk) (fun _ h => hfree (Or.inl (Or.inr h)))
    (fun _ h => hfree (Or.inr h)) hB.mark_pos
  free_nodal := by
    refine Set.disjoint_left.2 fun ζ hζ hn => ?_
    obtain ⟨z, hz, h0, rfl⟩ := (MultiDisks.mem_nodalPts_glued hk).1 hn
    have h1 : 𝒟.proj a hk z ∈ 𝒟.proj a hk '' (B.neg ∪ B.mark ∪ B.pos) := by rw [image_union, image_union]; exact hζ
    obtain ⟨p, hp, h⟩ := h1
    rw [MultiDisks.injOn_core hk (hfree hp) (MultiDisks.mem_core_of_at hz h0) h] at hp
    exact Set.disjoint_left.1 hB.free_nodal hp hz
  floor_const := hB.isLocallyConstant_glue_floor hk ha
  floor_le ζ := floorIndex_mono r (hB.floor_le _)
  floor_surj i hi := by
    obtain ⟨l, hl, h1⟩ := exists_floorIndex_eq le_rfl hi
    obtain ⟨x, rfl⟩ := hB.floor_surj l hl
    obtain ⟨p, hp, h2⟩ := exists_mem_dom (𝒟 := 𝒟) (a := a) hB.floor_const x
    exact ⟨𝒟.proj a hk p, by rw [hB.glue_floor hk ha hp, h2, h1]⟩
  floor_node ζ ζ' h := by
    obtain ⟨z, z', h3, h0, rfl, rfl⟩ := (MultiDisks.mem_nodes_glued hk).1 h
    obtain ⟨h4, h4'⟩ := mem_core_of_nodes (𝒟 := 𝒟) h3 h0
    rcases hB.floor_node z z' h3 with h | h | h
    · left; rw [hB.glue_floor hk ha (MultiDisks.core_subset_dom h4), hB.glue_floor hk ha (MultiDisks.core_subset_dom h4'), h]
    · exact Or.inr (Or.inl ((hB.glue_isIface hk ha).2 ⟨z, z', h, h0, rfl, rfl⟩))
    · exact Or.inr (Or.inr ((hB.glue_isIface hk ha).2 ⟨z', z, h, (a.at_eq_of_mem_nodes h3).symm.trans h0, rfl, rfl⟩))
  floor_neg := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hB.glue_floor hk ha (MultiDisks.core_subset_dom (hfree (Or.inl (Or.inl hz)))), hB.floor_neg z hz, floorIndex_zero]
  floor_pos := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hB.glue_floor hk ha (MultiDisks.core_subset_dom (hfree (Or.inr hz))), hB.floor_pos z hz]; rfl
  orbit_none ζ := by
    obtain ⟨p, hp, rfl⟩ := MultiDisks.exists_rep hk ζ
    rw [hB.glue_orbit hk hfree hp, hB.proj_mem_glue_punct hk ha hfree hp, hB.orbit_none]
  orbit_iface ζ ζ' h := by
    obtain ⟨z, z', h1, h0, rfl, rfl⟩ := (hB.glue_isIface hk ha).1 h
    obtain ⟨h4, h4'⟩ := mem_core_of_nodes (𝒟 := 𝒟) h1.1 h0
    rw [hB.glue_orbit hk hfree (MultiDisks.core_subset_dom h4), hB.glue_orbit hk hfree (MultiDisks.core_subset_dom h4'),
      hB.orbit_iface z z' h1]
  angle_iface ζ ζ' h := by
    obtain ⟨z, z', h1, h0, rfl, rfl⟩ := (hB.glue_isIface hk ha).1 h
    obtain ⟨h4, h4'⟩ := mem_core_of_nodes (𝒟 := 𝒟) h1.1 h0
    have h5 : (B.glue 𝒟 a r hk a' u').angle (𝒟.proj a hk z) (𝒟.proj a hk z') =
        Prod.map (𝒟.D a hk z) (𝒟.D a hk z') '' B.angle z z' := by
      ext w
      constructor
      · rintro ⟨y, y', h6, h7, h8, h9, hw⟩
        obtain ⟨h10, h10'⟩ := mem_core_of_nodes (𝒟 := 𝒟) h6.1 h7
        obtain rfl := MultiDisks.injOn_core hk h10 h4 h8
        obtain rfl := MultiDisks.injOn_core hk h10' h4' h9
        exact hw
      · exact fun hw => ⟨z, z', h1, h0, rfl, rfl, hw⟩
    rw [h5]
    exact image_isAngle hk (MultiDisks.core_subset_dom h4) (MultiDisks.core_subset_dom h4')
      (isAngle_withK hk h1.1 (hB.angle_iface z z' h1))
  angle_empty ζ ζ' h := by
    refine eq_empty_of_forall_notMem ?_
    rintro w ⟨z, z', h1, h2, h3, h4, -⟩
    exact h ((hB.glue_isIface hk ha).2 ⟨z, z', h1, h2, h3, h4⟩)

/-- Small disk structures exist whose discs avoid the free punctures and the marked points. -/
theorem IsShape.exists_multiDisks (hB : B.IsShape) : ∃ 𝒟 : MultiDisks Y, ∀ a, B.neg ∪ B.mark ∪ B.pos ⊆ 𝒟.core a := by
  have hn : Disjoint (B.neg ∪ B.mark ∪ B.pos) (NodedSurface.sigma Y).nodalPts := hB.free_nodal
  obtain ⟨𝒟, -, -, -, -, -, -, -, h⟩ := exists_disks Y (F := ∅) (M := B.neg ∪ B.mark ∪ B.pos) finite_empty
    ((hB.finite_neg.union hB.finite_mark).union hB.finite_pos) (empty_disjoint _) hn (empty_disjoint _) (N := fun _ => univ)
    fun _ => univ_mem
  exact ⟨𝒟, fun a => MultiDisks.subset_core_of_disjoint fun c x => (h c x).symm⟩

/-- **Every stable building can be glued**: it is isomorphic to data `B` on a disjoint union of connected surfaces, and for all
`0 ≤ r_m < 1` there are discs, admissible parameters and glued data with the conditions `IsShape` and the height
`1 + #{m | r_m = 0}`. -/
theorem IsBuilding.exists_glue [T2Space Q] {X : NodedSurface} {B : BuildingData H X} {k : ℕ} {δ : OrbitsStar H → ℝ}
    (hB : B.IsBuilding k δ) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) {r : Fin B.top → ℝ} (h0 : ∀ m, 0 ≤ r m) (h1 : ∀ m, r m < 1) :
    ∃ (I : Type) (_ : Finite I) (Y : I → NodalSurface 0) (e : (NodedSurface.sigma Y).Iso X) (𝒟 : MultiDisks Y) (a : MultiPar Y),
      (B.pull e).IsBuilding k δ ∧ (B.pull e).Admissible a r ∧ ∀ a' u',
        ((B.pull e).glue 𝒟 a r (fun _ => SmallDiskStructure.agreesOn_j) a' u').IsShape := by
  obtain ⟨I, hI, Y, ⟨e⟩⟩ := NodedSurface.exists_iso_sigma X
  have hB' := hB.pull e hk hδ
  obtain ⟨𝒟, h𝒟⟩ := hB'.isShape.exists_multiDisks
  obtain ⟨a, ha, -⟩ := IsShape.exists_admissible (B := B.pull e) (r := r) hB'.isShape h0 h1 fun _ => 0
  exact ⟨I, hI, Y, e, 𝒟, a, hB', ha, fun a' u' => hB'.isShape.glue _ ha (h𝒟 a)⟩

end BuildingData

end Glue

end SFT
