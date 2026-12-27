import SFT.Hamiltonian.RigidCount

/-!
# The sum over the matching angles

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8 and 2.2: at a matched pair of punctures over an orbit of multiplicity `κ` there are `κ` ways to glue. At a good orbit they have the same sign, which
gives the factor `κ` in the commutation relation of `p_γ` and `q_γ`; at a bad orbit the signs alternate, and the sum is zero.

* `Building.PBij v u`: a matching of a part of the punctures without angles.
* **`Building.angleEquiv`**: a matching with angles is a matching `b` without angles with a number `j_z < κ_z` at every pair: the rotation of the marker of `u`.
* `Building.fitDeco`: the decoration of `u` with the rotated markers; `Building.fits_fitDeco`: it fits.
* `Building.RigidCount.σ_rot`: the change of the weight under rotations at several ends.
* **`Building.RigidCount.sum_angle`**: the sum over the angles.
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

namespace Building

section Angles

variable {k : ℕ} {δ : OrbitsStar H → ℝ}

/-! ## 1. Matchings without angles -/

/-- A matching of a part of the positive punctures of `v` with a part of the negative punctures of `u` over the same orbits, without angles. -/
structure PBij (v u : Building H k δ) where
  dom : Set v.data.pos
  e : dom ↪ u.data.neg
  orbit : ∀ z, v.data.orbit z.1.1 = u.data.orbit (e z).1

variable {v u : Building H k δ}

theorem PBij.ext' {b b' : PBij v u} (h : ∀ z, z ∈ b.dom ↔ z ∈ b'.dom) (he : ∀ z h h', b.e ⟨z, h⟩ = b'.e ⟨z, h'⟩) : b = b' := by
  obtain ⟨D, e, o⟩ := b
  obtain ⟨D', e', o'⟩ := b'
  obtain rfl : D = D' := Set.ext h
  obtain rfl : e = e' := DFunLike.ext _ _ fun z => he z.1 z.2 z.2
  rfl

instance : Finite (PBij v u) := by
  have i1 : Finite v.data.pos := v.isBuilding.finite_pos
  have i2 : Finite u.data.neg := u.isBuilding.finite_neg
  refine Finite.of_injective (fun b : PBij v u => (⟨b.dom, b.e⟩ : Σ D : Set v.data.pos, D ↪ u.data.neg)) fun b b' h => ?_
  obtain ⟨D, e, o⟩ := b
  obtain ⟨D', e', o'⟩ := b'
  simp only [Sigma.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  obtain rfl := eq_of_heq h
  rfl

/-- The numbers of the rotations at the matched pairs. -/
abbrev PBij.Rots (b : PBij v u) : Type := ∀ z : b.dom, Fin (mult (v.data.orbit z.1.1))

instance (b : PBij v u) : Finite b.dom := by
  have : Finite v.data.pos := v.isBuilding.finite_pos
  infer_instance

variable [T2Space Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi) {bp : orbits H → Q}

/-- The marker of `u` at the pair `z`, rotated by `j/κ`. -/
def rotRay (d' : Deco bp u) (b : PBij v u) (j : b.Rots) (z : b.dom) : E2 := u.dom.rot (b.e z).1 ((j z : ℕ) / mult (v.data.orbit z.1.1)) (d'.ray (b.e z).1)

include hk hδ hδ' in
theorem rotRay_spec (d' : Deco bp u) (b : PBij v u) (j : b.Rots) (z : b.dom) : rotRay d' b j z ≠ 0 ∧ ∀ o, u.data.orbit (b.e z).1 = some o → u.dom.IsDirLimit u.data.u (b.e z).1 (rotRay d' b j z) (bp o) := by
  obtain ⟨P, hP⟩ := u.isBuilding.exists_orbit (z := (b.e z).1) (Or.inr (Or.inl (b.e z).2))
  have h := isDirLimit_rot hk hδ hδ' (Or.inr (b.e z).2) hP (d'.ray_ne _) (d'.lim _ (Or.inr (b.e z).2) P hP) one_pos (j z)
  have h1 : mult (v.data.orbit z.1.1) = P.1.k := by rw [b.orbit z, hP]; rfl
  simp only [one_smul] at h
  rw [rotRay]
  generalize ((j z : Fin _) : ℕ) = m at h ⊢
  rw [h1]
  exact ⟨h.1, fun o ho => by obtain rfl := Option.some.inj (hP.symm.trans ho); exact h.2⟩

/-- **The matching with the angles given by the rotations `j`.** -/
def mkAngles (d : Deco bp v) (d' : Deco bp u) (b : PBij v u) (j : b.Rots) : PMatching v u where
  dom := b.dom
  e := b.e
  orbit := b.orbit
  angle z := NodedSurface.crossAngle v.dom u.dom z.1.1 (b.e z).1 (d.ray z.1.1) (rotRay d' b j z)
  isAngle z := ⟨_, _, d.ray_ne _, (rotRay_spec hk hδ hδ' d' b j z).1, rfl⟩
  lim z := by
    obtain ⟨P, hP⟩ := v.isBuilding.exists_orbit (z := z.1.1) (Or.inl (Or.inl z.1.2))
    have hP' := (b.orbit z).symm.trans hP
    have h := rotRay_spec hk hδ hδ' d' b j z
    exact lim_crossAngle hk hδ hδ' z.1.2 (b.e z).2 hP hP' (d.ray_ne _) h.1 (d.lim _ (Or.inl z.1.2) P hP) (h.2 P hP')

include hk hδ hδ' in
theorem mkAngles_bijective (d : Deco bp v) (d' : Deco bp u) : Bijective fun p : Σ b : PBij v u, b.Rots => mkAngles hk hδ hδ' d d' p.1 p.2 := by
  have key : ∀ (b : PBij v u) (z : b.dom) (A : Set (E2 × E2)), (∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ A = NodedSurface.crossAngle v.dom u.dom z.1.1 (b.e z).1 x y) →
      (∀ w ∈ A, ∃ q, v.dom.IsDirLimit v.data.u z.1.1 w.1 q ∧ u.dom.IsDirLimit u.data.u (b.e z).1 w.2 q) →
      ∃! j : Fin (mult (v.data.orbit z.1.1)), A = NodedSurface.crossAngle v.dom u.dom z.1.1 (b.e z).1 (d.ray z.1.1) (u.dom.rot (b.e z).1 ((j : ℕ) / mult (v.data.orbit z.1.1)) (d'.ray (b.e z).1)) := fun b z A h1 h2 => by
    obtain ⟨P, hP⟩ := v.isBuilding.exists_orbit (z := z.1.1) (Or.inl (Or.inl z.1.2))
    have hP' := (b.orbit z).symm.trans hP
    have h := exists_matchAngle hk hδ hδ' z.1.2 (b.e z).2 hP hP' (d.ray_ne _) (d'.ray_ne _) (d.lim _ (Or.inl z.1.2) P hP) (d'.lim _ (Or.inr (b.e z).2) P hP') h1 h2
    rw [hP]
    exact h
  constructor
  · rintro ⟨b, j⟩ ⟨b', j'⟩ h
    have h' : mkAngles hk hδ hδ' d d' b j = mkAngles hk hδ hδ' d d' b' j' := h
    obtain rfl : b = b' := by
      have h1 := congrArg (fun M : PMatching v u => (⟨M.dom, M.e, M.orbit⟩ : PBij v u)) h'
      exact h1
    refine Sigma.ext rfl (heq_of_eq (funext fun z => ?_))
    have h1 : (mkAngles hk hδ hδ' d d' b j).angle z = (mkAngles hk hδ hδ' d d' b j').angle z := by
      have h2 : ∀ (M M' : PMatching v u) (_ : M = M') (z : v.data.pos) (hz : z ∈ M.dom) (hz' : z ∈ M'.dom), M.angle ⟨z, hz⟩ = M'.angle ⟨z, hz'⟩ := by rintro M _ rfl z hz hz'; rfl
      exact h2 _ _ h' z.1 z.2 z.2
    exact (key b z _ ((mkAngles hk hδ hδ' d d' b j).isAngle z) ((mkAngles hk hδ hδ' d d' b j).lim z)).unique rfl h1
  · intro M
    choose j hj using fun z => (key ⟨M.dom, M.e, M.orbit⟩ z (M.angle z) (M.isAngle z) (M.lim z)).exists
    exact ⟨⟨⟨M.dom, M.e, M.orbit⟩, j⟩, PMatching.ext' (fun _ => Iff.rfl) (fun _ _ _ => rfl) fun z h h' => (hj ⟨z, h⟩).symm⟩

/-- **Matchings with angles** are matchings `b` without angles with a rotation number at every pair. -/
def angleEquiv (d : Deco bp v) (d' : Deco bp u) : (Σ b : PBij v u, b.Rots) ≃ PMatching v u := Equiv.ofBijective _ (mkAngles_bijective hk hδ hδ' d d')

/-- The sum over the matchings with angles. -/
theorem sum_angleEquiv {M : Type*} [AddCommMonoid M] (d : Deco bp v) (d' : Deco bp u) (F : PMatching v u → M) : ∑ᶠ N, F N = ∑ᶠ b : PBij v u, ∑ᶠ j : b.Rots, F (mkAngles hk hδ hδ' d d' b j) := by
  classical
  let _ := Fintype.ofFinite (PBij v u)
  let _ : ∀ b : PBij v u, Fintype b.Rots := fun b => Fintype.ofFinite _
  rw [← finsum_comp_equiv (angleEquiv hk hδ hδ' d d'), finsum_eq_sum_of_fintype, Fintype.sum_sigma, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun b _ => (finsum_eq_sum_of_fintype _).symm

/-! ## 2. Markers which fit -/

open Classical in
/-- The rays with the rotated markers at the matched ends. -/
def fitRay (d' : Deco bp u) (b : PBij v u) (j : b.Rots) (y : u.dom.S) : E2 := if h : ∃ z : b.dom, (b.e z).1 = y then rotRay d' b j h.choose else d'.ray y

theorem fitRay_e (d' : Deco bp u) (b : PBij v u) (j : b.Rots) (z : b.dom) : fitRay d' b j (b.e z).1 = rotRay d' b j z := by
  have h : ∃ z' : b.dom, (b.e z').1 = (b.e z).1 := ⟨z, rfl⟩
  rw [fitRay, dif_pos h, b.e.injective (Subtype.ext h.choose_spec)]

theorem fitRay_of_notMem (d' : Deco bp u) (b : PBij v u) (j : b.Rots) {y : u.dom.S} (h : ∀ z : b.dom, (b.e z).1 ≠ y) : fitRay d' b j y = d'.ray y := dif_neg fun ⟨z, hz⟩ => h z hz

include hk hδ hδ' in
theorem fitRay_spec (d' : Deco bp u) (b : PBij v u) (j : b.Rots) (y : u.dom.S) : fitRay d' b j y ≠ 0 ∧ (y ∈ u.data.pos ∨ y ∈ u.data.neg → ∀ o, u.data.orbit y = some o → u.dom.IsDirLimit u.data.u y (fitRay d' b j y) (bp o)) := by
  by_cases h : ∃ z : b.dom, (b.e z).1 = y
  · obtain ⟨z, rfl⟩ := h
    rw [fitRay_e]
    exact ⟨(rotRay_spec hk hδ hδ' d' b j z).1, fun _ => (rotRay_spec hk hδ hδ' d' b j z).2⟩
  · rw [fitRay_of_notMem d' b j fun z hz => h ⟨z, hz⟩]
    exact ⟨d'.ray_ne y, d'.lim y⟩

/-- **The decoration of `u` with the rotated markers at the matched ends.** -/
def fitDeco (d' : Deco bp u) (b : PBij v u) (j : b.Rots) : Deco bp u := d'.setRay (fitRay d' b j) (fun y => (fitRay_spec hk hδ hδ' d' b j y).1) fun y => (fitRay_spec hk hδ hδ' d' b j y).2

theorem fits_fitDeco (d : Deco bp v) (d' : Deco bp u) (b : PBij v u) (j : b.Rots) : Fits (mkAngles hk hδ hδ' d d' b j) d (fitDeco hk hδ hδ' d' b j) := fun (z : b.dom) => by
  change (d.ray z.1.1, fitRay d' b j (b.e z).1) ∈ NodedSurface.crossAngle v.dom u.dom z.1.1 (b.e z).1 (d.ray z.1.1) (rotRay d' b j z)
  rw [fitRay_e]
  exact ⟨1, 1, one_pos, one_pos, 0, by rw [neg_zero, NodedSurface.rot_zero, NodedSurface.rot_zero, one_smul, one_smul]⟩

end Angles

/-! ## 3. The change of the weights -/

variable [T2Space Q] [CompactSpace Q] {J : H.CompatibleJ} {δ : WeightSequence J} {par : orbits H → ZMod 2} {bp : orbits H → Q}

open Classical in
/-- `-1` for a bad orbit, `1` otherwise. -/
def bsgn : OrbitsStar H → ℚ
  | none => 1
  | some P => if IsBad H P.1 then -1 else 1

namespace RigidCount

variable (C : RigidCount δ par bp) {u v : Building H 3 (δ.δ 0).δ}

/-- Positive factors at the markers play no role. -/
theorem σ_scale {d d' : Deco bp u} (hN : d'.N = d.N) (hP : d'.P = d.P) (h : ∀ x, x ∈ u.data.pos ∨ x ∈ u.data.neg → ∃ r : ℝ, 0 < r ∧ d'.ray x = r • d.ray x) : C.σ u d' = C.σ u d := by
  refine C.iso (Iso.refl u) d d' (hN.trans (List.map_id _).symm) (hP.trans (List.map_id _).symm) fun x hx => ?_
  obtain ⟨r, hr, h1⟩ := h x hx
  refine ⟨r, hr, h1.trans (congrArg _ ?_)⟩
  exact (congrArg (fun T : E2 →L[ℝ] E2 => T (d.ray x)) (mfderiv_id (I := 𝓘(ℝ, E2)) (x := x))).symm

/-- The rotation of one marker by `j/κ`. -/
theorem σ_rot_one {x : u.dom.S} (hx : x ∈ u.data.pos ∨ x ∈ u.data.neg) (d : Deco bp u) (j : ℕ) : ∀ d' : Deco bp u, d'.N = d.N → d'.P = d.P → (∀ y, y ≠ x → d'.ray y = d.ray y) →
    d'.ray x = u.dom.rot x (j / mult (u.data.orbit x)) (d.ray x) → C.σ u d' = bsgn (u.data.orbit x) ^ j * C.σ u d := by
  classical
  obtain ⟨P, hP⟩ := u.isBuilding.exists_orbit (z := x) (hx.imp Or.inl Or.inl)
  obtain ⟨φ, hφ, -⟩ := exists_dirForm le_rfl (δ.δ 0).pos (δ.δ 0).lt hx hP
  rw [hP]
  change ∀ d' : Deco bp u, d'.N = d.N → d'.P = d.P → (∀ y, y ≠ x → d'.ray y = d.ray y) → d'.ray x = u.dom.rot x (j / P.1.k) (d.ray x) → C.σ u d' = (if IsBad H P.1 then -1 else 1) ^ j * C.σ u d
  induction j with
  | zero =>
    intro d' hN hP' h1 h2
    rw [pow_zero, one_mul]
    refine C.σ_scale hN hP' fun y _ => ⟨1, one_pos, ?_⟩
    rw [one_smul]
    by_cases hy : y = x
    · subst hy; rw [h2, Nat.cast_zero, zero_div, NodedSurface.rot_zero]
    · exact h1 y hy
  | succ j ih =>
    intro d' hN hP' h1 h2
    have h3 := isDirLimit_rot le_rfl (δ.δ 0).pos (δ.δ 0).lt hx hP (d.ray_ne x) (d.lim x hx P hP) one_pos j
    simp only [one_smul] at h3
    let r : u.dom.S → E2 := update d.ray x (u.dom.rot x (j / P.1.k) (d.ray x))
    have hr : r x = u.dom.rot x (j / P.1.k) (d.ray x) := update_self _ _ _
    have hr' : ∀ y, y ≠ x → r y = d.ray y := fun y hy => update_of_ne hy _ _
    let d₁ : Deco bp u := d.setRay r (fun y => by
        by_cases hy : y = x
        · subst hy; rw [hr]; exact h3.1
        · rw [hr' y hy]; exact d.ray_ne y) fun y hy o ho => by
      by_cases hyx : y = x
      · subst hyx; rw [hr]; obtain rfl := Option.some.inj (hP.symm.trans ho); exact h3.2
      · rw [hr' y hyx]; exact d.lim y hy o ho
    have h4 := ih d₁ rfl rfl hr' hr
    have h5 := C.rotate u d₁ d' x P hN.symm hP'.symm hx hP (fun y hy => (h1 y hy).trans (hr' y hy).symm) (by
      change d'.ray x = u.dom.rot x (1 / P.1.k) (r x)
      rw [h2, hr, hφ.rot_add]
      congr 1; push_cast; ring)
    rw [h4] at h5
    rw [pow_succ, h5]
    split_ifs <;> ring

/-- **The rotation of several markers.** -/
theorem σ_rot (d : Deco bp u) (s : Finset u.dom.S) (hs : ∀ x ∈ s, x ∈ u.data.pos ∨ x ∈ u.data.neg) (j : u.dom.S → ℕ) : ∀ d' : Deco bp u, d'.N = d.N → d'.P = d.P → (∀ y, y ∉ s → d'.ray y = d.ray y) →
    (∀ x ∈ s, d'.ray x = u.dom.rot x (j x / mult (u.data.orbit x)) (d.ray x)) → C.σ u d' = (∏ x ∈ s, bsgn (u.data.orbit x) ^ j x) * C.σ u d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro d' hN hP h1 _
    rw [Finset.prod_empty, one_mul]
    exact C.σ_scale hN hP fun y _ => ⟨1, one_pos, by rw [one_smul, h1 y (Finset.notMem_empty y)]⟩
  | insert x s hxs ih =>
    intro d' hN hP h1 h2
    let r : u.dom.S → E2 := update d'.ray x (d.ray x)
    have hr : r x = d.ray x := update_self _ _ _
    have hr' : ∀ y, y ≠ x → r y = d'.ray y := fun y hy => update_of_ne hy _ _
    let d₁ : Deco bp u := d'.setRay r (fun y => by
        by_cases hy : y = x
        · subst hy; rw [hr]; exact d.ray_ne _
        · rw [hr' y hy]; exact d'.ray_ne y) fun y hy o ho => by
      by_cases hyx : y = x
      · subst hyx; rw [hr]; exact d.lim _ hy o ho
      · rw [hr' y hyx]; exact d'.lim y hy o ho
    have h3 : C.σ u d₁ = (∏ x ∈ s, bsgn (u.data.orbit x) ^ j x) * C.σ u d := by
      refine ih (fun y hy => hs y (Finset.mem_insert_of_mem hy)) d₁ hN hP (fun y hy => ?_) fun y hy => ?_
      · by_cases hyx : y = x
        · subst hyx; exact hr
        · exact (hr' y hyx).trans (h1 y fun h => (Finset.mem_insert.1 h).elim hyx hy)
      · exact (hr' y fun h => hxs (h ▸ hy)).trans (h2 y (Finset.mem_insert_of_mem hy))
    have h4 := C.σ_rot_one (hs x (Finset.mem_insert_self x s)) d₁ (j x) d' rfl rfl (fun y hy => (hr' y hy).symm) ((h2 x (Finset.mem_insert_self x s)).trans (by change _ = u.dom.rot x _ (r x); rw [hr]))
    rw [h4, h3, Finset.prod_insert hxs, mul_assoc]

/-- The weight of `u` with the rotated markers. -/
theorem σ_fitDeco (d' : Deco bp u) (b : PBij v u) (j : b.Rots) [Fintype b.dom] :
    C.σ u (fitDeco le_rfl (δ.δ 0).pos (δ.δ 0).lt d' b j) = (∏ z : b.dom, bsgn (v.data.orbit z.1.1) ^ (j z : ℕ)) * C.σ u d' := by
  classical
  let f : b.dom ↪ u.dom.S := b.e.trans (Embedding.subtype _)
  let i : u.dom.S → ℕ := fun y => if h : ∃ z : b.dom, f z = y then j h.choose else 0
  have hi : ∀ z, i (f z) = j z := fun z => by
    have h : ∃ z', f z' = f z := ⟨z, rfl⟩
    change (if h : ∃ z' : b.dom, f z' = f z then (j h.choose : ℕ) else 0) = _
    rw [dif_pos h, f.injective h.choose_spec]
  have h := C.σ_rot d' (Finset.univ.map f) (fun x hx => by obtain ⟨z, -, rfl⟩ := Finset.mem_map.1 hx; exact Or.inr (b.e z).2) i (fitDeco le_rfl (δ.δ 0).pos (δ.δ 0).lt d' b j) rfl rfl
    (fun y hy => fitRay_of_notMem d' b j fun z hz => hy (Finset.mem_map.2 ⟨z, Finset.mem_univ z, hz⟩)) fun x hx => by
      obtain ⟨z, -, rfl⟩ := Finset.mem_map.1 hx
      rw [hi]
      refine (fitRay_e d' b j z).trans ?_
      rw [rotRay]
      generalize ((j z : Fin _) : ℕ) = m
      rw [b.orbit z]; rfl
  rw [h, Finset.prod_map]
  congr 1
  refine Finset.prod_congr rfl fun z _ => ?_
  rw [hi]
  generalize ((j z : Fin _) : ℕ) = m
  rw [b.orbit z]; rfl

open Classical in
/-- **The sum over the angles**: the factor is `0` if a matched orbit is bad, and the product of the covering numbers if all matched orbits are good. -/
theorem sum_angle (d' : Deco bp u) (b : PBij v u) [Fintype b.dom] :
    ∑ᶠ j : b.Rots, C.σ u (fitDeco le_rfl (δ.δ 0).pos (δ.δ 0).lt d' b j) = (∏ z : b.dom, if (∃ g : Good H, v.data.orbit z.1.1 = some g.1) then (mult (v.data.orbit z.1.1) : ℚ) else 0) * C.σ u d' := by
  have hP : ∀ z : b.dom, ∃ P : orbits H, v.data.orbit z.1.1 = some P := fun z => v.isBuilding.exists_orbit (Or.inl (Or.inl z.1.2))
  have hb : ∀ z : b.dom, (¬ ∃ g : Good H, v.data.orbit z.1.1 = some g.1) → Even (mult (v.data.orbit z.1.1)) ∧ bsgn (v.data.orbit z.1.1) = -1 := fun z h => by
    obtain ⟨P, hP⟩ := hP z
    have h1 : IsBad H P.1 := by by_contra h2; exact h ⟨⟨P, h2⟩, hP⟩
    rw [hP]
    exact ⟨h1.1, if_pos h1⟩
  have hg : ∀ z : b.dom, (∃ g : Good H, v.data.orbit z.1.1 = some g.1) → bsgn (v.data.orbit z.1.1) = 1 := fun z ⟨g, hg⟩ => by rw [hg]; exact if_neg g.2
  have h := Weyl.sum_angles (fun z : b.dom => mult (v.data.orbit z.1.1)) (fun z => ¬ ∃ g : Good H, v.data.orbit z.1.1 = some g.1) fun z h => (hb z h).1
  refine Eq.trans ?_ (congrArg (· * C.σ u d') (h.trans (Finset.prod_congr rfl fun z _ => by by_cases h2 : ∃ g : Good H, v.data.orbit z.1.1 = some g.1 <;> simp [h2])))
  rw [finsum_eq_sum_of_fintype, Finset.sum_mul]
  refine Finset.sum_congr (Finset.ext fun _ => by simp) fun j _ => ?_
  rw [σ_fitDeco]
  congr 1
  refine Finset.prod_congr rfl fun z _ => ?_
  by_cases h1 : ∃ g : Good H, v.data.orbit z.1.1 = some g.1
  · rw [hg z h1, one_pow, if_neg (not_not_intro h1)]
  · rw [(hb z h1).2, if_pos h1]

end RigidCount

end Building

end SFT
