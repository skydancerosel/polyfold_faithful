import SFT.Building.StackCut
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# The number of matchings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.2 and 15.1: at a puncture over a periodic orbit `(γ, T, k)` the directional limits of the map run `k` times through the
image of `γ`; so there are `k` angles at a pair of a positive and a negative puncture over the same orbit along which the limits agree.

* `NodedSurface.dir`: the direction `θ ∈ S¹` of a tangent vector `v = r e^{-2πiθ}` in a holomorphic chart; **`mem_crossAngle_iff`**: the class of `(v, w)` is given by `θ(v) + θ(w)`.
* `Building.MatchAngle α β z y`: the angles at `(z, y)` along which the limits agree; **`card_matchAngle`**: there are `k` of them.
* **`Building.card_matching`**: the number of the matchings of `α` and `β` is the number of the bijections which respect the orbits, multiplied by the product of the covering numbers.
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

/-! ## 1. The direction of a tangent vector -/

/-- Polar coordinates in `ℂ`: the angle is determined up to integers. -/
theorem expPolar_unique {r r' θ θ' : ℝ} (hr : 0 < r) (hr' : 0 < r') (h : (r : ℂ) * Complex.exp (-2 * Real.pi * θ * Complex.I) = r' * Complex.exp (-2 * Real.pi * θ' * Complex.I)) :
    r = r' ∧ (θ : S¹) = (θ' : S¹) := by
  have e : ∀ t : ℝ, (-2 * Real.pi * t * Complex.I : ℂ) = ((-2 * Real.pi * t : ℝ) : ℂ) * Complex.I := fun t => by push_cast; ring
  have h1 : r = r' := by
    have h2 := congrArg norm h
    rw [norm_mul, norm_mul, e, e, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hr'.le] at h2
    exact h2
  subst h1
  refine ⟨rfl, ?_⟩
  have h2 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') h
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
  have h3 : (-2 * Real.pi * θ : ℝ) = -2 * Real.pi * θ' + m * (2 * Real.pi) := by
    have h4 : ((-2 * Real.pi * θ : ℝ) : ℂ) * Complex.I = ((-2 * Real.pi * θ' + m * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast; rw [← sub_eq_zero] at hm ⊢; linear_combination hm
    exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h4)
  have h5 : θ = θ' - m := by
    have := Real.pi_pos
    have h6 : (2 * Real.pi) * (θ - (θ' - m)) = 0 := by linarith
    have := (mul_eq_zero.1 h6).resolve_left (by positivity)
    linarith
  rw [h5, AddCircle.coe_sub, sub_eq_self]
  exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨m, by simp⟩

theorem expPolar_congr {r θ θ' : ℝ} (h : (θ : S¹) = (θ' : S¹)) : (r : ℂ) * Complex.exp (-2 * Real.pi * θ * Complex.I) = r * Complex.exp (-2 * Real.pi * θ' * Complex.I) := by
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 ((AddCircle.coe_sub (1 : ℝ) θ θ').trans (sub_eq_zero.2 h))
  have h1 : θ = θ' + m := by rw [zsmul_eq_mul, mul_one] at hm; linarith
  congr 1
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-m, ?_⟩
  rw [h1]; push_cast; ring

namespace NodedSurface

variable {X Y : NodedSurface} {x : X.S} {y : Y.S} {φ : OpenPartialHomeomorph X.S ℂ} {ψ : OpenPartialHomeomorph Y.S ℂ}

/-- The direction `θ` of a vector `v = r e^{-2πiθ}` in the chart `φ`. -/
def dir (X : NodedSurface) (φ : OpenPartialHomeomorph X.S ℂ) (x : X.S) (v : E2) : S¹ := ((-Complex.arg (X.dφ φ x v) / (2 * Real.pi) : ℝ) : S¹)

theorem dir_eq {v : E2} {r θ : ℝ} (hr : 0 < r) (h : X.dφ φ x v = r * Complex.exp (-2 * Real.pi * θ * Complex.I)) : X.dir φ x v = (θ : S¹) := by
  have h0 : X.dφ φ x v ≠ 0 := by rw [h]; exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Complex.exp_ne_zero _)
  refine (expPolar_unique (norm_pos_iff.2 h0) hr (Eq.trans ?_ h)).2
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have e : (-2 * Real.pi * ((-Complex.arg (X.dφ φ x v) / (2 * Real.pi) : ℝ) : ℂ) * Complex.I : ℂ) = Complex.arg (X.dφ φ x v) * Complex.I := by
    push_cast; field_simp
  rw [e]; exact Complex.norm_mul_exp_arg_mul_I _

/-- Every vector `v ≠ 0` is `r e^{-2πiθ}` for each representative `θ` of its direction. -/
theorem _root_.SFT.NodedSurface.IsHolChart.exists_dir_eq (hφ : X.IsHolChart φ x) {v : E2} (hv : v ≠ 0) {θ : ℝ} (h : X.dir φ x v = (θ : S¹)) :
    ∃ r : ℝ, 0 < r ∧ X.dφ φ x v = r * Complex.exp (-2 * Real.pi * θ * Complex.I) := by
  obtain ⟨r, hr, θ', h1⟩ := hφ.exists_dir hv
  exact ⟨r, hr, h1.trans (expPolar_congr ((dir_eq hr h1).symm.trans h))⟩

/-- Every direction occurs. -/
theorem IsHolChart.exists_vec (hφ : X.IsHolChart φ x) (θ : ℝ) : ∃ v : E2, v ≠ 0 ∧ X.dφ φ x v = Complex.exp (-2 * Real.pi * θ * Complex.I) := by
  have hs : Surjective (X.dφ φ x) := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (X.dφ φ x : E2 →ₗ[ℝ] ℂ)) (by rw [Complex.finrank_real_complex]; simp [E2])).1 hφ.dφ_injective
  obtain ⟨v, hv⟩ := hs (Complex.exp (-2 * Real.pi * θ * Complex.I))
  exact ⟨v, fun h => Complex.exp_ne_zero _ (hv.symm.trans (by rw [h, map_zero])), hv⟩

theorem IsHolChart.rot_ne (hφ : X.IsHolChart φ x) {v : E2} (hv : v ≠ 0) {r : ℝ} (hr : 0 < r) (θ : ℝ) : r • X.rot x θ v ≠ 0 := fun h => by
  have h1 := (smul_eq_zero.1 h).resolve_left hr.ne'
  have h2 := hφ.dφ_rot θ v
  rw [h1, map_zero, eq_comm, mul_eq_zero] at h2
  exact h2.elim (Complex.exp_ne_zero _) fun h3 => hv (hφ.dφ_injective (h3.trans (map_zero _).symm))

/-- The direction of `θ ∗ v`. -/
theorem IsHolChart.dir_rot (hφ : X.IsHolChart φ x) {v : E2} (hv : v ≠ 0) {r : ℝ} (hr : 0 < r) (θ : ℝ) : X.dir φ x (r • X.rot x θ v) = X.dir φ x v - (θ : S¹) := by
  obtain ⟨r₀, hr₀, θ₀, h⟩ := hφ.exists_dir hv
  rw [dir_eq hr₀ h, ← AddCircle.coe_sub]
  refine dir_eq (mul_pos hr hr₀) ?_
  rw [map_smul, hφ.dφ_rot, h, Complex.real_smul, mul_left_comm (Complex.exp _), ← Complex.exp_add]
  push_cast
  rw [mul_assoc (r : ℂ)]
  congr 3; ring

/-- Two vectors with the same direction. -/
theorem IsHolChart.exists_smul_eq (hφ : X.IsHolChart φ x) {v w : E2} (hv : v ≠ 0) (hw : w ≠ 0) (h : X.dir φ x v = X.dir φ x w) : ∃ r : ℝ, 0 < r ∧ w = r • v := by
  obtain ⟨r₀, hr₀, θ₀, h1⟩ := hφ.exists_dir hv
  obtain ⟨r₁, hr₁, h2⟩ := hφ.exists_dir_eq hw (h.symm.trans (dir_eq hr₀ h1))
  refine ⟨r₁ / r₀, div_pos hr₁ hr₀, hφ.dφ_injective ?_⟩
  rw [map_smul, h1, h2, Complex.real_smul, ← mul_assoc]
  congr 1
  rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hr₀.ne']

/-- **The class of `(v, w)` consists of the pairs with the same sum of the directions.** -/
theorem mem_crossAngle_iff (hφ : X.IsHolChart φ x) (hψ : Y.IsHolChart ψ y) {v w : E2} (hv : v ≠ 0) (hw : w ≠ 0) {z : E2 × E2} :
    z ∈ crossAngle X Y x y v w ↔ z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ X.dir φ x z.1 + Y.dir ψ y z.2 = X.dir φ x v + Y.dir ψ y w := by
  constructor
  · rintro ⟨r, r', hr, hr', θ, rfl⟩
    refine ⟨hφ.rot_ne hv hr θ, hψ.rot_ne hw hr' _, ?_⟩
    rw [hφ.dir_rot hv hr, hψ.dir_rot hw hr', AddCircle.coe_neg]; abel
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective (X.dir φ x v - X.dir φ x z.1)
    have hθ' : (θ : S¹) = X.dir φ x v - X.dir φ x z.1 := hθ
    obtain ⟨r, hr, e1⟩ := hφ.exists_smul_eq (hφ.rot_ne hv one_pos θ) h1 (by rw [hφ.dir_rot hv one_pos, hθ']; abel)
    obtain ⟨r', hr', e2⟩ := hψ.exists_smul_eq (hψ.rot_ne hw one_pos (-θ)) h2 (by
      rw [hψ.dir_rot hw one_pos, AddCircle.coe_neg, hθ', sub_neg_eq_add, eq_comm, ← sub_eq_zero]
      rw [← sub_eq_zero] at h3
      rw [← h3]; abel)
    rw [one_smul] at e1 e2
    exact ⟨r, r', hr, hr', θ, Prod.ext e1 e2⟩

/-- The class is determined by the sum of the directions. -/
theorem crossAngle_eq_iff (hφ : X.IsHolChart φ x) (hψ : Y.IsHolChart ψ y) {v w v' w' : E2} (hv : v ≠ 0) (hw : w ≠ 0) (hv' : v' ≠ 0) (hw' : w' ≠ 0) :
    crossAngle X Y x y v w = crossAngle X Y x y v' w' ↔ X.dir φ x v + Y.dir ψ y w = X.dir φ x v' + Y.dir ψ y w' := by
  constructor
  · intro h
    have h1 := (mem_crossAngle_iff hφ hψ hv hw (z := (v, w))).2 ⟨hv, hw, rfl⟩
    rw [h] at h1
    exact ((mem_crossAngle_iff hφ hψ hv' hw').1 h1).2.2
  · intro h
    ext z
    rw [mem_crossAngle_iff hφ hψ hv hw, mem_crossAngle_iff hφ hψ hv' hw', h]

end NodedSurface

/-! ## 2. The equation `k t = b` on the circle -/

/-- **The equation `k t = b` has `k` solutions on the circle.** -/
theorem card_smul_eq {m : ℕ} (hm : 1 ≤ m) (b : S¹) : Nat.card {t : S¹ // m • t = b} = m := by
  have : NeZero m := ⟨by omega⟩
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
  have h1 : ∀ j : ZMod m, m • (ZMod.toAddCircle j : S¹) = 0 := fun j => by rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]
  have h2 : m • ((b / m : ℝ) : S¹) = (b : S¹) := by rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hm0]
  let f : ZMod m → {t : S¹ // m • t = (b : S¹)} := fun j => ⟨((b / m : ℝ) : S¹) + ZMod.toAddCircle j, by rw [smul_add, h1, h2, add_zero]⟩
  have hf : Bijective f := by
    constructor
    · intro j j' h
      exact ZMod.toAddCircle_injective m (add_left_cancel (congrArg Subtype.val h))
    · rintro ⟨t, ht⟩
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
      have h3 : ((m * t - b : ℝ) : S¹) = 0 := by
        rw [AddCircle.coe_sub, sub_eq_zero, ← nsmul_eq_mul]; exact ht
      obtain ⟨i, hi⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h3
      refine ⟨(i : ZMod m), Subtype.ext ?_⟩
      change ((b / m : ℝ) : S¹) + ZMod.toAddCircle (i : ZMod m) = (t : S¹)
      rw [ZMod.toAddCircle_intCast, ← AddCircle.coe_add]
      congr 1
      rw [zsmul_eq_mul, mul_one] at hi
      rw [hi]; field_simp; ring
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_zmod]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
  {k : ℕ} {δ : OrbitsStar H → ℝ}

/-- The covering number of a periodic orbit; `1` for `∅`. -/
def mult : OrbitsStar H → ℕ
  | none => 1
  | some P => P.1.k

theorem one_le_mult (o : OrbitsStar H) : 1 ≤ mult o := by
  cases o with
  | none => exact le_rfl
  | some P => exact P.1.one_le

namespace Building

variable {α β : Building H k δ}

/-! ## 3. The angles at one pair -/

variable (α β) in
/-- **The matching angles at a pair of punctures.** -/
def MatchAngle (z : α.dom.S) (y : β.dom.S) : Type :=
  {A : Set (E2 × E2) // (∃ v w, v ≠ 0 ∧ w ≠ 0 ∧ A = NodedSurface.crossAngle α.dom β.dom z y v w) ∧ ∀ v ∈ A, ∃ q, α.dom.IsDirLimit α.data.u z v.1 q ∧ β.dom.IsDirLimit β.data.u y v.2 q}

variable [T2Space Q]

/-- The normal form of a building at a puncture. -/
theorem exists_endRep (hδ : ∀ o, 0 < δ o) (α : Building H k δ) {ε : ℝ} (hε : IsEndSign ε) {P : orbits H} {z : α.dom.S} (h : α.dom.HasEnd k (δ (some P)) ε P.1 α.data.a α.data.u z) :
    ∃ φ, α.dom.IsHolChart φ z ∧ ∃ c, ∃ γ ∈ P.1.reps, α.dom.EndRep k (δ (some P)) ε P.1 α.data.a α.data.u φ c γ :=
  h.exists_rep hε (hδ _).le ((α.isBuilding.eventually_punct z).mono fun _ hy => (α.isBuilding.continuousAt hy.1).1) ((α.isBuilding.eventually_punct z).mono fun _ hy => (α.isBuilding.continuousAt hy.1).2)

/-- **At a pair of a positive and a negative puncture over the same orbit there are `k` matching angles**, `k` the covering number. -/
theorem card_matchAngle (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi) {z : α.dom.S} {y : β.dom.S} (hz : z ∈ α.data.pos) (hy : y ∈ β.data.neg) (ho : α.data.orbit z = β.data.orbit y) :
    Nat.card (MatchAngle α β z y) = mult (α.data.orbit z) := by
  obtain ⟨P, hP⟩ := α.isBuilding.exists_orbit (z := z) (Or.inl (Or.inl hz))
  obtain ⟨φ, hφ, c, γ, hγ, r1⟩ := α.exists_endRep hδ (Or.inl rfl) (α.isBuilding.end_pos z (Or.inl hz) P hP)
  obtain ⟨ψ, hψ, c', γ', hγ', r2⟩ := β.exists_endRep hδ (Or.inr rfl) (β.isBuilding.end_neg y (Or.inl hy) P (by rw [← ho, hP]))
  obtain ⟨b, rfl⟩ := exists_loopRot hγ hγ'
  have hinj : Injective γ.1 := γ.2.inj
  -- the limits in terms of the directions
  have l1 : ∀ {v : E2}, v ≠ 0 → ∀ q, α.dom.IsDirLimit α.data.u z v q ↔ q = γ.1 (P.1.k • α.dom.dir φ z v) := fun {v} hv q => by
    obtain ⟨r, hr, θ, h⟩ := hφ.exists_dir hv
    rw [r1.isDirLimit_iff (Or.inl rfl) hk (hδ' _) hφ hr h, NodedSurface.dir_eq hr h, ← AddCircle.coe_nsmul, nsmul_eq_mul, one_mul]
  have l2 : ∀ {w : E2}, w ≠ 0 → ∀ q, β.dom.IsDirLimit β.data.u y w q ↔ q = γ.1 (-(P.1.k • β.dom.dir ψ y w) + b) := fun {w} hw q => by
    obtain ⟨r, hr, θ, h⟩ := hψ.exists_dir hw
    rw [r2.isDirLimit_iff (Or.inr rfl) hk (hδ' _) hψ hr h, NodedSurface.dir_eq hr h, ← AddCircle.coe_nsmul, nsmul_eq_mul, loopRot_apply, ← AddCircle.coe_neg, neg_one_mul, neg_mul]
  -- an angle matches if and only if `k (θ + θ') = b`
  have key : ∀ {v w : E2}, v ≠ 0 → w ≠ 0 → ((∃ q, α.dom.IsDirLimit α.data.u z v q ∧ β.dom.IsDirLimit β.data.u y w q) ↔ P.1.k • (α.dom.dir φ z v + β.dom.dir ψ y w) = b) := fun {v w} hv hw => by
    have h1 : P.1.k • (α.dom.dir φ z v + β.dom.dir ψ y w) = b ↔ P.1.k • α.dom.dir φ z v = -(P.1.k • β.dom.dir ψ y w) + b := by
      rw [smul_add]
      constructor
      · intro h; rw [← h]; abel
      · intro h; rw [h]; abel
    rw [h1]
    constructor
    · rintro ⟨q, h2, h3⟩
      exact hinj (((l1 hv q).1 h2).symm.trans ((l2 hw q).1 h3))
    · intro h
      exact ⟨_, (l1 hv _).2 rfl, (l2 hw _).2 (congrArg γ.1 h)⟩
  -- the bijection
  choose V W hV hW hVW using fun A : MatchAngle α β z y => A.2.1
  have hd : ∀ A : MatchAngle α β z y, P.1.k • (α.dom.dir φ z (V A) + β.dom.dir ψ y (W A)) = b := fun A => by
    have hm : (V A, W A) ∈ A.1 := by
      rw [hVW A]; exact (NodedSurface.mem_crossAngle_iff hφ hψ (hV A) (hW A) (z := (V A, W A))).2 ⟨hV A, hW A, rfl⟩
    exact (key (hV A) (hW A)).1 (A.2.2 _ hm)
  let g : MatchAngle α β z y → {t : S¹ // P.1.k • t = b} := fun A => ⟨_, hd A⟩
  have hg : Bijective g := by
    constructor
    · intro A A' h
      exact Subtype.ext ((hVW A).trans (((NodedSurface.crossAngle_eq_iff hφ hψ (hV A) (hW A) (hV A') (hW A')).2 (congrArg Subtype.val h)).trans (hVW A').symm))
    · rintro ⟨t, ht⟩
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
      obtain ⟨v, hv, e1⟩ := hφ.exists_vec 0
      obtain ⟨w, hw, e2⟩ := hψ.exists_vec t
      have d1 : α.dom.dir φ z v = ((0 : ℝ) : S¹) := NodedSurface.dir_eq one_pos (by rw [e1, Complex.ofReal_one, one_mul])
      have d2 : β.dom.dir ψ y w = (t : S¹) := NodedSurface.dir_eq one_pos (by rw [e2, Complex.ofReal_one, one_mul])
      have d3 : α.dom.dir φ z v + β.dom.dir ψ y w = (t : S¹) := by rw [d1, d2, AddCircle.coe_zero, zero_add]
      let A : MatchAngle α β z y := ⟨NodedSurface.crossAngle α.dom β.dom z y v w, ⟨v, w, hv, hw, rfl⟩, fun p hp => by
        obtain ⟨h1, h2, h3⟩ := (NodedSurface.mem_crossAngle_iff hφ hψ hv hw).1 hp
        refine (key h1 h2).2 ?_
        rw [h3, d3]; exact ht⟩
      exact ⟨A, Subtype.ext (((NodedSurface.crossAngle_eq_iff hφ hψ (hV A) (hW A) hv hw).1 (hVW A).symm).trans d3)⟩
  rw [Nat.card_congr (Equiv.ofBijective g hg), card_smul_eq P.1.one_le, hP]
  rfl

/-! ## 4. The number of matchings -/

variable (α β) in
/-- The bijections of the punctures which respect the orbits. -/
abbrev OrbitEquiv : Type := {e : α.data.pos ≃ β.data.neg // ∀ z, α.data.orbit z.1 = β.data.orbit (e z).1}

variable (α β) in
/-- A matching is a bijection with a matching angle at every pair. -/
def matchingEquiv : Matching α β ≃ Σ e : OrbitEquiv α β, ∀ z, MatchAngle α β z.1 (e.1 z).1 where
  toFun M := ⟨⟨M.e, M.orbit⟩, fun z => ⟨M.angle z, M.isAngle z, M.lim z⟩⟩
  invFun p := ⟨p.1.1, p.1.2, fun z => (p.2 z).1, fun z => (p.2 z).2.1, fun z => (p.2 z).2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem finite_orbitEquiv : Finite (OrbitEquiv α β) := by
  have : Finite α.data.pos := α.isBuilding.finite_pos
  have : Finite β.data.neg := β.isBuilding.finite_neg
  infer_instance

theorem finite_matchAngle (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi) {z : α.dom.S} {y : β.dom.S} (hz : z ∈ α.data.pos) (hy : y ∈ β.data.neg) (ho : α.data.orbit z = β.data.orbit y) :
    Finite (MatchAngle α β z y) :=
  Nat.finite_of_card_ne_zero (by rw [card_matchAngle hk hδ hδ' hz hy ho]; have := one_le_mult (α.data.orbit z); omega)

/-- **There are only finitely many matchings.** -/
theorem finite_matching (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi) (α β : Building H k δ) : Finite (Matching α β) := by
  have : Finite α.data.pos := α.isBuilding.finite_pos
  have := finite_orbitEquiv (α := α) (β := β)
  have : ∀ (e : OrbitEquiv α β) (z), Finite (MatchAngle α β z.1 (e.1 z).1) := fun e z => finite_matchAngle hk hδ hδ' z.2 (e.1 z).2 (e.2 z)
  exact Finite.of_equiv _ (matchingEquiv α β).symm

/-- **The number of the matchings**: the number of the bijections which respect the orbits, multiplied by the covering numbers of the orbits. -/
theorem card_matching (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi) (α β : Building H k δ) :
    Nat.card (Matching α β) = Nat.card (OrbitEquiv α β) * ∏ᶠ z : α.data.pos, mult (α.data.orbit z.1) := by
  classical
  have : Finite α.data.pos := α.isBuilding.finite_pos
  have := finite_orbitEquiv (α := α) (β := β)
  have : ∀ (e : OrbitEquiv α β) (z), Finite (MatchAngle α β z.1 (e.1 z).1) := fun e z => finite_matchAngle hk hδ hδ' z.2 (e.1 z).2 (e.2 z)
  let _ := Fintype.ofFinite α.data.pos
  let _ := Fintype.ofFinite (OrbitEquiv α β)
  have h : ∀ e : OrbitEquiv α β, Nat.card (∀ z, MatchAngle α β z.1 (e.1 z).1) = ∏ᶠ z : α.data.pos, mult (α.data.orbit z.1) := fun e => by
    rw [Nat.card_pi, finprod_eq_prod_of_fintype]
    exact Finset.prod_congr rfl fun z _ => card_matchAngle hk hδ hδ' z.2 (e.1 z).2 (e.2 z)
  rw [Nat.card_congr (matchingEquiv α β), Nat.card_sigma, Finset.sum_congr rfl fun e _ => h e, Finset.sum_const, smul_eq_mul, Finset.card_univ, Nat.card_eq_fintype_card]

end Building

end SFT
