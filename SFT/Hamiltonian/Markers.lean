import SFT.Building.PartialMatching

/-!
# Asymptotic markers at the punctures

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.1 and 1.5: on every periodic orbit a base point is chosen, and an asymptotic marker at a puncture is a ray in the tangent space along which the curve converges to the base point. At
a puncture over an orbit of multiplicity `κ` there are `κ` markers; they differ by the rotations by `j/κ`.

* `Building.exists_dirForm`: the limits along the rays at a puncture, in terms of the direction of the ray.
* **`Building.exists_rot_eq`**: two rays with the same limit differ by the rotation by `j/κ`, `j < κ`; `Building.rot_unique`: `j` is unique. `Building.isDirLimit_rot`: these rotations preserve the limit.
* `IsBase bp`: the point `bp P` lies on the orbit `P`. **`Building.Deco bp α`**: the negative and the positive punctures in an order, with a marker at each. `Building.Deco.exists_deco`: decorations exist.
* **`Building.exists_matchAngle`**: for a marker at a positive and a marker at a negative puncture over the same orbit, every matching angle is the class of the first marker and the second marker rotated by `j/κ`, for exactly one `j < κ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

/-! ## 1. Rotations by `j/κ` -/

/-- If `κ t = 0` then `t = j/κ` for some `j < κ`. -/
theorem exists_div_eq {κ : ℕ} (hκ : 1 ≤ κ) {t : S¹} (h : κ • t = 0) : ∃ j : Fin κ, t = (((j : ℕ) / κ : ℝ) : S¹) := by
  have hκ0 : (0 : ℝ) < κ := Nat.cast_pos.2 (by omega)
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
  have h1 : ((κ * t : ℝ) : S¹) = 0 := by rw [← nsmul_eq_mul, AddCircle.coe_nsmul]; exact h
  obtain ⟨i, hi⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h1
  rw [zsmul_eq_mul, mul_one] at hi
  have hm := Int.emod_nonneg i (show (κ : ℤ) ≠ 0 by omega)
  have hm' := Int.emod_lt_of_pos i (show (0 : ℤ) < κ by omega)
  refine ⟨⟨(i % κ).toNat, by omega⟩, ?_⟩
  have e1 : (((i % κ).toNat : ℕ) : ℝ) = i - κ * ((i / κ : ℤ) : ℝ) := by
    have h2 : (((i % κ).toNat : ℕ) : ℤ) = i - κ * (i / κ) := by rw [Int.toNat_of_nonneg hm, Int.emod_def]
    exact_mod_cast h2
  change (t : S¹) = _
  refine sub_eq_zero.1 ?_
  rw [← AddCircle.coe_sub]
  refine (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨i / κ, ?_⟩
  simp only [e1]
  rw [zsmul_eq_mul, mul_one, hi.trans rfl |> fun h => (by field_simp; linarith : t = (i : ℝ) / κ)]
  field_simp
  ring

theorem smul_div_eq {κ : ℕ} (hκ : 1 ≤ κ) (j : ℕ) : κ • (((j : ℝ) / κ : ℝ) : S¹) = 0 := by
  have hκ0 : (κ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hκ0]
  exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨j, by simp⟩

theorem div_injective {κ : ℕ} {i j : Fin κ} (h : (((i : ℕ) / κ : ℝ) : S¹) = (((j : ℕ) / κ : ℝ) : S¹)) : i = j := by
  have hκ : 0 < κ := i.pos
  have hκ0 : (0 : ℝ) < κ := Nat.cast_pos.2 hκ
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 ((AddCircle.coe_sub (1 : ℝ) _ _).trans (sub_eq_zero.2 h))
  rw [zsmul_eq_mul, mul_one, div_sub_div_same, eq_div_iff hκ0.ne'] at hm
  have h1 : m * κ = (i : ℤ) - j := by exact_mod_cast hm
  have h2 := i.2
  have h3 := j.2
  have h4 : m = 0 := by
    by_contra h5
    rcases lt_or_gt_of_ne h5 with h6 | h6 <;> nlinarith
  rw [h4, zero_mul] at h1
  exact Fin.ext (by omega)

namespace NodedSurface

variable {X : NodedSurface} {x : X.S} {φ : OpenPartialHomeomorph X.S ℂ}

theorem IsHolChart.rot_add (hφ : X.IsHolChart φ x) (θ θ' : ℝ) (v : E2) : X.rot x θ (X.rot x θ' v) = X.rot x (θ + θ') v := by
  refine hφ.dφ_injective ?_
  rw [hφ.dφ_rot, hφ.dφ_rot, hφ.dφ_rot, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

theorem rot_zero (v : E2) : X.rot x 0 v = v := by simp [rot]

theorem rot_smul (r θ : ℝ) (v : E2) : X.rot x θ (r • v) = r • X.rot x θ v := by
  rw [rot, rot, map_smul, smul_add, smul_comm _ r, smul_comm _ r]

end NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
  {k : ℕ} {δ : OrbitsStar H → ℝ}

variable (H) in
/-- **The base points**: `bp P` is a point of the periodic orbit `P`. -/
def IsBase (bp : orbits H → Q) : Prop := ∀ P : orbits H, ∃ γ ∈ P.1.reps, ∃ t, γ.1 t = bp P

variable (H) in
theorem exists_isBase : ∃ bp : orbits H → Q, IsBase H bp :=
  ⟨fun P => P.1.reps_nonempty.choose.1 0, fun P => ⟨_, P.1.reps_nonempty.choose_spec, 0, rfl⟩⟩

namespace Building

variable [T2Space Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi) {α β : Building H k δ}

include hk hδ hδ' in
/-- **The limits along the rays at a puncture** in terms of the directions: the limit along `v` is `γ(± κ θ(v))`. -/
theorem exists_dirForm {x : α.dom.S} (hx : x ∈ α.data.pos ∨ x ∈ α.data.neg) {P : orbits H} (hP : α.data.orbit x = some P) :
    ∃ φ, α.dom.IsHolChart φ x ∧ ∃ γ ∈ P.1.reps, ∃ ε : ℤˣ, (x ∈ α.data.pos → ε = 1) ∧ (x ∈ α.data.neg → ε = -1) ∧
      ∀ v : E2, v ≠ 0 → ∀ q, α.dom.IsDirLimit α.data.u x v q ↔ q = γ.1 (P.1.k • ((ε : ℤ) • α.dom.dir φ x v)) := by
  have hd : ∀ z, z ∈ α.data.pos → z ∈ α.data.neg → False := fun z h1 h2 => Set.disjoint_left.1 α.isBuilding.isShape.neg_pos h2 h1
  rcases hx with hx | hx
  · obtain ⟨φ, hφ, c, γ, hγ, r1⟩ := α.exists_endRep hδ (Or.inl rfl) (α.isBuilding.end_pos x (Or.inl hx) P hP)
    refine ⟨φ, hφ, γ, hγ, 1, fun _ => rfl, fun h => (hd x hx h).elim, fun v hv q => ?_⟩
    obtain ⟨r, hr, θ, h⟩ := hφ.exists_dir hv
    rw [r1.isDirLimit_iff (Or.inl rfl) hk (hδ' _) hφ hr h, NodedSurface.dir_eq hr h, Units.val_one, one_smul, ← AddCircle.coe_nsmul, nsmul_eq_mul, one_mul]
  · obtain ⟨φ, hφ, c, γ, hγ, r1⟩ := α.exists_endRep hδ (Or.inr rfl) (α.isBuilding.end_neg x (Or.inl hx) P hP)
    refine ⟨φ, hφ, γ, hγ, -1, fun h => (hd x h hx).elim, fun _ => rfl, fun v hv q => ?_⟩
    obtain ⟨r, hr, θ, h⟩ := hφ.exists_dir hv
    rw [r1.isDirLimit_iff (Or.inr rfl) hk (hδ' _) hφ hr h, NodedSurface.dir_eq hr h, Units.val_neg, Units.val_one, neg_one_smul, smul_neg, ← AddCircle.coe_nsmul, nsmul_eq_mul, ← AddCircle.coe_neg,
      neg_one_mul, neg_mul]

theorem unit_smul_eq_zero (ε : ℤˣ) {t : S¹} : (ε : ℤ) • t = 0 ↔ t = 0 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

include hk hδ hδ' in
/-- The rotations by `j/κ` preserve the limit. -/
theorem isDirLimit_rot {x : α.dom.S} (hx : x ∈ α.data.pos ∨ x ∈ α.data.neg) {P : orbits H} (hP : α.data.orbit x = some P) {v : E2} (hv : v ≠ 0) {q : Q} (h : α.dom.IsDirLimit α.data.u x v q) {r : ℝ} (hr : 0 < r) (j : ℕ) :
    r • α.dom.rot x (j / P.1.k) v ≠ 0 ∧ α.dom.IsDirLimit α.data.u x (r • α.dom.rot x (j / P.1.k) v) q := by
  obtain ⟨φ, hφ, γ, -, ε, -, -, h1⟩ := exists_dirForm hk hδ hδ' hx hP
  have h2 := hφ.rot_ne hv hr (j / P.1.k)
  refine ⟨h2, (h1 _ h2 q).2 ?_⟩
  rw [(h1 _ hv q).1 h, hφ.dir_rot hv hr, smul_sub (ε : ℤ), smul_sub P.1.k, smul_comm P.1.k (ε : ℤ) (((j / P.1.k : ℝ)) : S¹), smul_div_eq P.1.one_le, smul_zero, sub_zero]

include hk hδ hδ' in
/-- **Two rays with the same limit differ by a rotation by `j/κ`.** -/
theorem exists_rot_eq {x : α.dom.S} (hx : x ∈ α.data.pos ∨ x ∈ α.data.neg) {P : orbits H} (hP : α.data.orbit x = some P) {v w : E2} (hv : v ≠ 0) (hw : w ≠ 0) {q : Q} (h : α.dom.IsDirLimit α.data.u x v q)
    (h' : α.dom.IsDirLimit α.data.u x w q) : ∃ j : Fin P.1.k, ∃ r : ℝ, 0 < r ∧ w = r • α.dom.rot x ((j : ℕ) / P.1.k) v := by
  obtain ⟨φ, hφ, γ, -, ε, -, -, h1⟩ := exists_dirForm hk hδ hδ' hx hP
  have h2 := γ.2.inj (((h1 _ hv q).1 h).symm.trans ((h1 _ hw q).1 h'))
  have h3 : P.1.k • (α.dom.dir φ x v - α.dom.dir φ x w) = 0 := by
    rw [← sub_eq_zero, ← smul_sub, ← smul_sub, smul_comm, unit_smul_eq_zero] at h2
    exact h2
  obtain ⟨j, hj⟩ := exists_div_eq P.1.one_le h3
  refine ⟨j, ?_⟩
  obtain ⟨r, hr, h4⟩ := hφ.exists_smul_eq (hφ.rot_ne hv one_pos ((j : ℕ) / P.1.k)) hw (by rw [hφ.dir_rot hv one_pos, ← hj]; abel)
  exact ⟨r, hr, by rw [h4, one_smul]⟩

include hk hδ hδ' in
/-- The number `j` is unique. -/
theorem rot_unique {x : α.dom.S} (hx : x ∈ α.data.pos ∨ x ∈ α.data.neg) {P : orbits H} (hP : α.data.orbit x = some P) {v : E2} (hv : v ≠ 0) {i j : Fin P.1.k} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : r • α.dom.rot x ((i : ℕ) / P.1.k) v = s • α.dom.rot x ((j : ℕ) / P.1.k) v) : i = j := by
  obtain ⟨φ, hφ, -⟩ := exists_dirForm hk hδ hδ' hx hP
  have h1 := congrArg (α.dom.dir φ x) h
  rw [hφ.dir_rot hv hr, hφ.dir_rot hv hs] at h1
  exact div_injective (sub_right_injective h1)

include hk hδ hδ' in
/-- At every puncture there is a marker. -/
theorem exists_marker {bp : orbits H → Q} (hbp : IsBase H bp) {x : α.dom.S} (hx : x ∈ α.data.pos ∨ x ∈ α.data.neg) {P : orbits H} (hP : α.data.orbit x = some P) : ∃ v : E2, v ≠ 0 ∧ α.dom.IsDirLimit α.data.u x v (bp P) := by
  obtain ⟨φ, hφ, γ, hγ, ε, -, -, h1⟩ := exists_dirForm hk hδ hδ' hx hP
  obtain ⟨γ', hγ', t, ht⟩ := hbp P
  obtain ⟨c, hc⟩ := (P.1.mem_reps_iff hγ).1 hγ'
  have hκ0 : (P.1.k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := P.1.one_le; omega)
  obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (t + c)
  have hs' : (s : S¹) = t + c := hs
  obtain ⟨v, hv, h2⟩ := hφ.exists_vec (((ε : ℤ) : ℝ) * (s / P.1.k))
  refine ⟨v, hv, (h1 v hv _).2 ?_⟩
  have h4 : α.dom.dir φ x v = ((((ε : ℤ) : ℝ) * (s / P.1.k) : ℝ) : S¹) := NodedSurface.dir_eq one_pos (by rw [h2, Complex.ofReal_one, one_mul])
  rw [h4, ← ht, hc]
  refine congrArg γ.1 (hs'.symm.trans ?_)
  rw [← AddCircle.coe_zsmul, ← AddCircle.coe_nsmul]
  refine congrArg _ ?_
  have h3 : ((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ) = 1 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  rw [zsmul_eq_mul, nsmul_eq_mul, ← mul_assoc ((ε : ℤ) : ℝ), h3, one_mul, mul_div_cancel₀ _ hκ0]

/-! ## 2. Decorations -/

variable (bp : orbits H → Q)

/-- **A decoration of a building**: the negative free punctures `N` and the positive free punctures `P` in an order, and an asymptotic marker `ray x` at each of them, along which the map converges to the base point of the orbit. (The values of `ray` at
the other points play no role.) -/
structure Deco (α : Building H k δ) where
  N : List α.dom.S
  P : List α.dom.S
  nodupN : N.Nodup
  nodupP : P.Nodup
  memN : ∀ x, x ∈ N ↔ x ∈ α.data.neg
  memP : ∀ x, x ∈ P ↔ x ∈ α.data.pos
  ray : α.dom.S → E2
  ray_ne : ∀ x, ray x ≠ 0
  lim : ∀ x, x ∈ α.data.pos ∨ x ∈ α.data.neg → ∀ o, α.data.orbit x = some o → α.dom.IsDirLimit α.data.u x (ray x) (bp o)

variable {bp}

include hk hδ hδ' in
/-- **Decorations exist.** -/
theorem Deco.exists_deco (hbp : IsBase H bp) (α : Building H k δ) : Nonempty (Deco bp α) := by
  classical
  have h : ∀ x, ∃ v : E2, v ≠ 0 ∧ (x ∈ α.data.pos ∨ x ∈ α.data.neg → ∀ o, α.data.orbit x = some o → α.dom.IsDirLimit α.data.u x v (bp o)) := fun x => by
    by_cases hx : (x ∈ α.data.pos ∨ x ∈ α.data.neg) ∧ ∃ o, α.data.orbit x = some o
    · obtain ⟨hx, o, ho⟩ := hx
      obtain ⟨v, hv, h1⟩ := exists_marker hk hδ hδ' hbp hx ho
      exact ⟨v, hv, fun _ o' ho' => by obtain rfl := Option.some.inj (ho.symm.trans ho'); exact h1⟩
    · obtain ⟨v, hv⟩ := exists_ne (0 : E2)
      exact ⟨v, hv, fun h1 o ho => (hx ⟨h1, o, ho⟩).elim⟩
  choose ray h1 h2 using h
  exact ⟨⟨α.isBuilding.finite_neg.toFinset.toList, α.isBuilding.finite_pos.toFinset.toList, Finset.nodup_toList _, Finset.nodup_toList _, fun x => by simp, fun x => by simp, ray, h1, h2⟩⟩

/-- The decoration with another marker at `y`. -/
def Deco.setRay (d : Deco bp α) (r : α.dom.S → E2) (h0 : ∀ x, r x ≠ 0) (h1 : ∀ x, x ∈ α.data.pos ∨ x ∈ α.data.neg → ∀ o, α.data.orbit x = some o → α.dom.IsDirLimit α.data.u x (r x) (bp o)) : Deco bp α :=
  { d with ray := r, ray_ne := h0, lim := h1 }

/-! ## 3. Matching angles and markers -/

/-- The class of a pair with the same limits. -/
theorem crossAngle_eq_of_mem {X Y : NodedSurface} {x : X.S} {y : Y.S} {φ : OpenPartialHomeomorph X.S ℂ} {ψ : OpenPartialHomeomorph Y.S ℂ} (hφ : X.IsHolChart φ x) (hψ : Y.IsHolChart ψ y) {a b v w : E2} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : (v, w) ∈ NodedSurface.crossAngle X Y x y a b) : NodedSurface.crossAngle X Y x y a b = NodedSurface.crossAngle X Y x y v w := by
  obtain ⟨h1, h2, h3⟩ := (NodedSurface.mem_crossAngle_iff hφ hψ ha hb).1 h
  exact (NodedSurface.crossAngle_eq_iff hφ hψ ha hb h1 h2).2 h3.symm

include hk hδ hδ' in
/-- The class of two rays with the same limit is a matching angle. -/
theorem lim_crossAngle {z : α.dom.S} {y : β.dom.S} (hz : z ∈ α.data.pos) (hy : y ∈ β.data.neg) {P : orbits H} (hP : α.data.orbit z = some P) (hP' : β.data.orbit y = some P) {v w : E2} (hv : v ≠ 0) (hw : w ≠ 0) {q : Q}
    (h : α.dom.IsDirLimit α.data.u z v q) (h' : β.dom.IsDirLimit β.data.u y w q) :
    ∀ p ∈ NodedSurface.crossAngle α.dom β.dom z y v w, ∃ q', α.dom.IsDirLimit α.data.u z p.1 q' ∧ β.dom.IsDirLimit β.data.u y p.2 q' := by
  obtain ⟨φ, hφ, γ, hγ, ε, e1, -, h1⟩ := exists_dirForm hk hδ hδ' (Or.inl hz) hP
  obtain ⟨ψ, hψ, γ', hγ', ε', -, e2, h2⟩ := exists_dirForm hk hδ hδ' (Or.inr hy) hP'
  obtain rfl := e1 hz
  obtain rfl := e2 hy
  obtain ⟨c, hc⟩ := (P.1.mem_reps_iff hγ).1 hγ'
  intro p hp
  obtain ⟨p1, p2, p3⟩ := (NodedSurface.mem_crossAngle_iff hφ hψ hv hw).1 hp
  have h3 := γ.2.inj ((((h1 _ hv q).1 h).symm.trans ((h2 _ hw q).1 h')).trans (hc _))
  refine ⟨_, (h1 _ p1 _).2 rfl, (h2 _ p2 _).2 ?_⟩
  rw [hc]
  refine congrArg γ.1 ?_
  simp only [Units.val_one, one_smul, Units.val_neg, neg_smul, smul_neg] at h3 ⊢
  have h4 : P.1.k • α.dom.dir φ z p.1 + P.1.k • β.dom.dir ψ y p.2 = P.1.k • α.dom.dir φ z v + P.1.k • β.dom.dir ψ y w := by rw [← smul_add, p3, smul_add]
  rw [h3] at h4
  rw [eq_sub_of_add_eq h4]; abel

include hk hδ hδ' in
/-- **Every matching angle is the class of the marker at `z` and the marker at `y` rotated by `j/κ`, for exactly one `j`.** -/
theorem exists_matchAngle {z : α.dom.S} {y : β.dom.S} (hz : z ∈ α.data.pos) (hy : y ∈ β.data.neg) {P : orbits H} (hP : α.data.orbit z = some P) (hP' : β.data.orbit y = some P) {v w : E2} (hv : v ≠ 0) (hw : w ≠ 0) {q : Q}
    (h : α.dom.IsDirLimit α.data.u z v q) (h' : β.dom.IsDirLimit β.data.u y w q) {A : Set (E2 × E2)} (hA : ∃ a b, a ≠ 0 ∧ b ≠ 0 ∧ A = NodedSurface.crossAngle α.dom β.dom z y a b)
    (hA' : ∀ p ∈ A, ∃ q', α.dom.IsDirLimit α.data.u z p.1 q' ∧ β.dom.IsDirLimit β.data.u y p.2 q') :
    ∃! j : Fin P.1.k, A = NodedSurface.crossAngle α.dom β.dom z y v (β.dom.rot y ((j : ℕ) / P.1.k) w) := by
  obtain ⟨φ, hφ, -⟩ := exists_dirForm hk hδ hδ' (Or.inl hz) hP
  obtain ⟨ψ, hψ, -⟩ := exists_dirForm hk hδ hδ' (Or.inr hy) hP'
  obtain ⟨a, b, ha, hb, rfl⟩ := hA
  have hr : ∀ θ, β.dom.rot y θ w ≠ 0 := fun θ => by have := hψ.rot_ne hw one_pos θ; rwa [one_smul] at this
  have hd : ∀ θ, β.dom.dir ψ y (β.dom.rot y θ w) = β.dom.dir ψ y w - (θ : S¹) := fun θ => by have := hψ.dir_rot hw one_pos θ; rwa [one_smul] at this
  -- the ray `c` at `y` with `(v, c) ∈ A`
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (α.dom.dir φ z a + β.dom.dir ψ y b - α.dom.dir φ z v)
  have ht' : (t : S¹) = α.dom.dir φ z a + β.dom.dir ψ y b - α.dom.dir φ z v := ht
  obtain ⟨c, hc, h1⟩ := hψ.exists_vec t
  have h2 : β.dom.dir ψ y c = (t : S¹) := NodedSurface.dir_eq one_pos (by rw [h1, Complex.ofReal_one, one_mul])
  have hm : (v, c) ∈ NodedSurface.crossAngle α.dom β.dom z y a b := (NodedSurface.mem_crossAngle_iff hφ hψ ha hb).2 ⟨hv, hc, by simp only; rw [h2, ht']; abel⟩
  obtain ⟨q', h3, h4⟩ := hA' _ hm
  obtain rfl := dirLimit_unique (hk := hk) (hδ := hδ) hδ' α (Or.inl hz) hv h h3
  obtain ⟨j, r, hr0, h5⟩ := exists_rot_eq hk hδ hδ' (Or.inr hy) hP' hw hc h' h4
  refine ⟨j, ?_, fun i hi => ?_⟩
  · refine (crossAngle_eq_of_mem hφ hψ ha hb hm).trans ((NodedSurface.crossAngle_eq_iff hφ hψ hv hc hv (hr _)).2 ?_)
    rw [hd, h5, hψ.dir_rot hw hr0]
  · have h6 := (NodedSurface.crossAngle_eq_iff hφ hψ hv hc hv (hr _)).1 ((crossAngle_eq_of_mem hφ hψ ha hb hm).symm.trans hi)
    rw [hd, h5, hψ.dir_rot hw hr0] at h6
    exact (div_injective (sub_right_injective (add_left_cancel h6))).symm

end Building

end SFT
