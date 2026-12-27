import SFT.Hamiltonian.Hamiltonian

/-!
# Weights of decorated buildings, and the contribution of a pair

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8 and 2.2, 2.3. In `SFT/Hamiltonian/Angles.lean` and `SFT/Hamiltonian/Hamiltonian.lean` the weights of the rigid curves are summed over the angles at the matched ends. Only their behaviour under isomorphisms, renumbering of the ends and rotation of the markers is used there. This file states the same facts for arbitrary weights with this behaviour, so that they apply to curves which are not connected or which have marked points.

* **`Building.DecoWeight par bp`**: a rational number `σ α d` for every building `α` with a decoration `d`, with the rules `iso`, `renumber`, `rotate`. `Building.RigidCount.deco`: the weights of the rigid curves.
* `Building.DecoWeight.sum_angle`: the sum over the angles; `Building.DecoWeight.smul_word_indep`: weight times word of the ends does not depend on the decoration, if the ends are good.
* `Building.pairInv`: the invariant of a joined building, from a partial matching of the letters.
* **`Building.DecoWeight.pair_sum`**: the sum over the joined buildings of `v` (below) and `u` (above) with a given invariant is the sum over the partial matchings of the letters. The empty matching is included; `v`, `u` and the joined buildings need not be connected.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
  [T2Space Q] [CompactSpace Q] {J : H.CompatibleJ}

namespace Building

/-! ## 1. Weights -/

/-- **Weights of decorated buildings** with the behaviour which comes from coherent orientations (Eliashberg–Givental–Hofer, 1.8): see `RigidCount` for the three rules. -/
structure DecoWeight (δ : WeightSequence J) (par : orbits H → ZMod 2) (bp : orbits H → Q) where
  σ : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α → ℚ
  iso : ∀ {α β : Building H 3 (δ.δ 0).δ} (f : Iso α β) (d : Deco bp α) (d' : Deco bp β), d'.N = d.N.map f.φ.φ → d'.P = d.P.map f.φ.φ →
    (∀ x, x ∈ α.data.pos ∨ x ∈ α.data.neg → ∃ r : ℝ, 0 < r ∧ d'.ray (f.φ.φ x) = r • f.φ.D x (d.ray x)) → σ β d' = σ α d
  renumber : ∀ α (d d' : Deco bp α), d.ray = d'.ray → σ α d' = Weyl.koszul (fun x => ptPar par α x = 1) (d.P ++ d.N) (d'.P ++ d'.N) * σ α d
  rotate : ∀ α (d d' : Deco bp α) (x : α.dom.S) (o : orbits H), d.N = d'.N → d.P = d'.P → x ∈ α.data.pos ∨ x ∈ α.data.neg → α.data.orbit x = some o → (∀ y, y ≠ x → d'.ray y = d.ray y) →
    d'.ray x = α.dom.rot x (1 / o.1.k) (d.ray x) → open Classical in σ α d' = (if IsBad H o.1 then -1 else 1) * σ α d

variable {δ : WeightSequence J} {par : orbits H → ZMod 2} {bp : orbits H → Q}

/-- The weights of the rigid curves. -/
def RigidCount.deco (C : RigidCount δ par bp) : DecoWeight δ par bp := ⟨C.σ, C.iso, C.renumber, C.rotate⟩

namespace DecoWeight

variable (C : DecoWeight δ par bp) {u v : Building H 3 (δ.δ 0).δ}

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

variable (hN : H.IsNondegenerate)

/-- **Weight times word does not depend on the decoration**, if all ends are good. -/
theorem smul_word_indep {α : Building H 3 (δ.δ 0).δ} (hα : EndsGood α) (d d' : Deco bp α) :
    C.σ α d' • Weyl.word (vars hN par) (goodWord α d'.N) (goodWord α d'.P) = C.σ α d • Weyl.word (vars hN par) (goodWord α d.N) (goodWord α d.P) := by
  classical
  have gP : ∀ d : Deco bp α, ∀ x ∈ d.P, ∃ g : Good H, α.data.orbit x = some g.1 := fun d x hx => hα x (Or.inl ((d.memP x).1 hx))
  have gN : ∀ d : Deco bp α, ∀ x ∈ d.N, ∃ g : Good H, α.data.orbit x = some g.1 := fun d x hx => hα x (Or.inr ((d.memN x).1 hx))
  let d₁ : Deco bp α := { d' with ray := d.ray, ray_ne := d.ray_ne, lim := d.lim }
  have h1 : C.σ α d₁ = Weyl.koszul (fun x => ptPar par α x = 1) (d.P ++ d.N) (d'.P ++ d'.N) * C.σ α d := C.renumber α d d₁ rfl
  have h2 : C.σ α d' = C.σ α d₁ := by
    have hr : ∀ x : α.dom.S, ∃ j : ℕ, x ∈ α.data.pos ∨ x ∈ α.data.neg → ∃ r : ℝ, 0 < r ∧ d'.ray x = r • α.dom.rot x (j / mult (α.data.orbit x)) (d.ray x) := fun x => by
      by_cases hx : x ∈ α.data.pos ∨ x ∈ α.data.neg
      · obtain ⟨P, hP⟩ := α.isBuilding.exists_orbit (z := x) (hx.imp Or.inl Or.inl)
        obtain ⟨j, r, hr, h⟩ := exists_rot_eq le_rfl (δ.δ 0).pos (δ.δ 0).lt hx hP (d.ray_ne x) (d'.ray_ne x) (d.lim x hx P hP) (d'.lim x hx P hP)
        exact ⟨j, fun _ => ⟨r, hr, by rw [hP]; exact h⟩⟩
      · exact ⟨0, fun h => (hx h).elim⟩
    choose j hj using hr
    have hf : (α.data.pos ∪ α.data.neg).Finite := α.isBuilding.finite_pos.union α.isBuilding.finite_neg
    let r : α.dom.S → E2 := fun x => if x ∈ hf.toFinset then α.dom.rot x (j x / mult (α.data.orbit x)) (d.ray x) else d.ray x
    have hrr : ∀ x, r x ≠ 0 ∧ (x ∈ α.data.pos ∨ x ∈ α.data.neg → ∀ o, α.data.orbit x = some o → α.dom.IsDirLimit α.data.u x (r x) (bp o)) := fun x => by
      by_cases hx : x ∈ hf.toFinset
      · have hx' := hf.mem_toFinset.1 hx
        obtain ⟨P, hP⟩ := α.isBuilding.exists_orbit (z := x) (Or.imp Or.inl Or.inl hx')
        have h := isDirLimit_rot le_rfl (δ.δ 0).pos (δ.δ 0).lt hx' hP (d.ray_ne x) (d.lim x hx' P hP) one_pos (j x)
        simp only [one_smul] at h
        have e : r x = α.dom.rot x (j x / P.1.k) (d.ray x) := by change (if _ then _ else _) = _; rw [if_pos hx, hP]; rfl
        rw [e]
        exact ⟨h.1, fun _ o ho => by obtain rfl := Option.some.inj (hP.symm.trans ho); exact h.2⟩
      · have e : r x = d.ray x := if_neg hx
        rw [e]; exact ⟨d.ray_ne x, d.lim x⟩
    let d₂ : Deco bp α := d₁.setRay r (fun x => (hrr x).1) fun x => (hrr x).2
    have h3 : C.σ α d₂ = (∏ x ∈ hf.toFinset, bsgn (α.data.orbit x) ^ j x) * C.σ α d₁ :=
      C.σ_rot d₁ hf.toFinset (fun x hx => hf.mem_toFinset.1 hx) j d₂ rfl rfl (fun x hx => if_neg hx) fun x hx => if_pos hx
    have h4 : C.σ α d' = C.σ α d₂ := C.σ_scale rfl rfl fun x hx => by
      obtain ⟨r', hr', h⟩ := hj x hx
      exact ⟨r', hr', h.trans (congrArg _ (if_pos (hf.mem_toFinset.2 hx)).symm)⟩
    rw [h4, h3, Finset.prod_eq_one fun x hx => ?_, one_mul]
    obtain ⟨g, hg⟩ := hα x (hf.mem_toFinset.1 hx)
    have h5 : bsgn (α.data.orbit x) = 1 := by rw [hg]; exact if_neg g.2
    rw [h5, one_pow]
  have pP : d.P.Perm d'.P := (List.perm_ext_iff_of_nodup d.nodupP d'.nodupP).2 fun x => (d.memP x).trans (d'.memP x).symm
  have pN : d.N.Perm d'.N := (List.perm_ext_iff_of_nodup d.nodupN d'.nodupN).2 fun x => (d.memN x).trans (d'.memN x).symm
  have hw : Weyl.word (vars hN par) (goodWord α d.N) (goodWord α d.P) = Weyl.koszul (fun x => ptPar par α x = 1) (d.P ++ d.N) (d'.P ++ d'.N) • Weyl.word (vars hN par) (goodWord α d'.N) (goodWord α d'.P) := by
    rcases isEmpty_or_nonempty (Good H) with he | ⟨⟨g₀⟩⟩
    · have e0 : ∀ L : List α.dom.S, (∀ x ∈ L, ∃ g : Good H, α.data.orbit x = some g.1) → L = [] := fun L h => List.eq_nil_iff_forall_not_mem.2 fun x hx => he.elim (h x hx).choose
      rw [e0 _ (gN d), e0 _ (gN d'), e0 _ (gP d), e0 _ (gP d')]
      simp [Weyl.koszul]
    · let ℓ : α.dom.S → Good H := fun x => (toGood (α.data.orbit x)).getD g₀
      have hℓ : ∀ L : List α.dom.S, (∀ x ∈ L, ∃ g : Good H, α.data.orbit x = some g.1) → goodWord α L = L.map ℓ := fun L h => by
        rw [goodWord, ← List.filterMap_eq_map]
        refine List.filterMap_congr fun x hx => ?_
        obtain ⟨g, hg⟩ := h x hx
        simp only [ℓ, comp_apply, toGood_eq_some.2 hg]; rfl
      rw [hℓ _ (gN d), hℓ _ (gN d'), hℓ _ (gP d), hℓ _ (gP d')]
      have hn : (d.P ++ d.N).Nodup := List.nodup_append.2 ⟨d.nodupP, d.nodupN, fun x hx y hy hxy => Set.disjoint_left.1 α.isBuilding.isShape.neg_pos ((d.memN y).1 hy) (hxy ▸ (d.memP x).1 hx)⟩
      rw [Weyl.word_perm (ℓ := ℓ) pN pP hn]
      have e : ∀ x ∈ d.P ++ d.N, ptPar par α x = par (ℓ x).1 := fun x hx => by
        obtain ⟨g, hg⟩ := (List.mem_append.1 hx).elim (gP d x) (gN d x)
        have h3 : ℓ x = g := congrArg (fun o => Option.getD o g₀) (toGood_eq_some.2 hg)
        rw [h3, ptPar, hg]; rfl
      rw [koszul_congr fun x hx => (show (vars hN par).odd (ℓ x) ↔ ptPar par α x = 1 by rw [e x hx]; rfl)]
  have hk1 : Weyl.koszul (fun x => ptPar par α x = 1) (d.P ++ d.N) (d'.P ++ d'.N) * Weyl.koszul (fun x => ptPar par α x = 1) (d.P ++ d.N) (d'.P ++ d'.N) = 1 := by
    rw [Weyl.koszul, ← mul_pow]; norm_num
  rw [h2, h1, hw, smul_smul, mul_comm]

end DecoWeight

/-! ## 2. The contribution of a pair -/

section Pair

variable {u v : Building H 3 (δ.δ 0).δ}

/-- **The invariant of the joined building** of `v` (below) and `u` (above) along a partial matching `p` of the letters. -/
def pairInv (dv : Deco bp v) (du : Deco bp u) (p : Weyl.PMatch (goodWord v dv.P) (goodWord u du.N)) : Invariants H :=
  (v.inv.1 + u.inv.1, (((p.restN ++ goodWord v dv.N).map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)), (((goodWord u du.P ++ p.restP).map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)))

/-- The invariant of a joined building, from the lists of the free ends. -/
theorem inv_join_eq (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u) (d : Deco bp v) (d' : Deco bp u) :
    (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).inv = (v.inv.1 + u.inv.1, (((freeNeg M d').map u.data.orbit ++ d.N.map v.data.orbit : List (OrbitsStar H)) : Multiset (OrbitsStar H)),
      ((d'.P.map u.data.orbit ++ (freePos M d).map v.data.orbit : List (OrbitsStar H)) : Multiset (OrbitsStar H))) := by
  rw [inv_join, lowOrbits_eq M d', uppOrbits_eq M d, ← Multiset.coe_add, ← Multiset.coe_add, add_comm ((freeNeg M d').map u.data.orbit : Multiset (OrbitsStar H))]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · exact congrArg (· + _) (labels_eq_coe d.nodupN d.memN _)
  · exact congrArg (· + _) (labels_eq_coe d'.nodupP d'.memP _)

open Classical in
/-- **The contribution of a pair**: the sum over all partial matchings `M` of the ends for which the joined building has the invariant `i`, with fitting markers, is the sum over the partial matchings of the letters; it is `0` if an end of `v` or `u` lies over a bad orbit. The empty matching is included. -/
theorem DecoWeight.pair_sum (C₁ C₂ : DecoWeight δ par bp) (hN : H.IsNondegenerate) (dv : Deco bp v) (du : Deco bp u) (hv : v.data.top = 0) (hu : u.data.top = 0) (w : ℚ) (i : Invariants H) (gi : AllGood i.2.1) (gi' : AllGood i.2.2) :
    ∑ᶠ M ∈ {M : PMatching v u | (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).inv = i},
      (w * faceSign M dv (RigidCount.fitTo dv du M) par * C₂.σ _ (RigidCount.fitTo dv du M) * C₁.σ _ dv) • joinWord M dv (RigidCount.fitTo dv du M) (vars hN par) =
    ∑ p : Weyl.PMatch (goodWord v dv.P) (goodWord u du.N) with pairInv dv du p = i,
      ((w * (if EndsGood v then C₁.σ v dv else 0) * (if EndsGood u then C₂.σ u du else 0)) * p.ksign (goodWord v dv.N) (goodWord u du.P) (vars hN par) * ∏ i : p.dom, ((vars hN par).κ ((goodWord v dv.P).get i.1) : ℚ)) •
        Weyl.word (vars hN par) (p.restN ++ goodWord v dv.N) (goodWord u du.P ++ p.restP) := by
  set V := vars hN par with hV
  let B : PBij v u → PMatching v u := RigidCount.baseMatch dv du
  have hinv : ∀ (b : PBij v u) (j : b.Rots), (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu (mkAngles le_rfl (δ.δ 0).pos (δ.δ 0).lt dv du b j)).inv = (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu (B b)).inv := fun b j =>
    (inv_join_eq hv hu _ dv du).trans (inv_join_eq hv hu (B b) dv du).symm
  -- the sum over the angles
  have key : ∑ᶠ M ∈ {M : PMatching v u | (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).inv = i},
      (w * faceSign M dv (RigidCount.fitTo dv du M) par * C₂.σ _ (RigidCount.fitTo dv du M) * C₁.σ _ dv) • joinWord M dv (RigidCount.fitTo dv du M) V =
      ∑ᶠ b : PBij v u, if (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu (B b)).inv = i then
        (w * faceSign (B b) dv du par * ((∏ᶠ z : b.dom, if (∃ g : Good H, v.data.orbit z.1.1 = some g.1) then (mult (v.data.orbit z.1.1) : ℚ) else 0) * C₂.σ _ du) * C₁.σ _ dv) • joinWord (B b) dv du V else 0 := by
    rw [finsum_mem_def, sum_angleEquiv le_rfl (δ.δ 0).pos (δ.δ 0).lt dv du]
    refine finsum_congr fun b => ?_
    let _ := Fintype.ofFinite b.dom
    split_ifs with hb
    · have h1 : ∀ j : b.Rots, indicator {M : PMatching v u | (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).inv = i}
          (fun M => (w * faceSign M dv (RigidCount.fitTo dv du M) par * C₂.σ _ (RigidCount.fitTo dv du M) * C₁.σ _ dv) • joinWord M dv (RigidCount.fitTo dv du M) V) (mkAngles le_rfl (δ.δ 0).pos (δ.δ 0).lt dv du b j) =
          (w * faceSign (B b) dv du par * C₂.σ _ (fitDeco le_rfl (δ.δ 0).pos (δ.δ 0).lt du b j) * C₁.σ _ dv) • joinWord (B b) dv du V := fun j => by
        refine (indicator_of_mem ?_ _).trans ?_
        · exact (hinv b j).trans hb
        · rw [RigidCount.fitTo_mk]; rfl
      rw [finsum_congr h1, finprod_eq_prod_of_fintype, ← C₂.sum_angle du b, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← Finset.sum_smul, ← Finset.sum_mul, ← Finset.mul_sum]
    · exact finsum_eq_zero_of_forall_eq_zero fun j => by
        refine indicator_of_notMem ?_ _
        exact fun h => hb ((hinv b j).symm.trans h)
  refine key.trans ?_
  by_cases hg : EndsGood v ∧ EndsGood u
  · obtain ⟨gv, gu⟩ := hg
    obtain ⟨gP, hP⟩ := exists_enum v dv.P fun y hy => gv y (Or.inl ((dv.memP y).1 hy))
    obtain ⟨gN', hN'⟩ := exists_enum v dv.N fun y hy => gv y (Or.inr ((dv.memN y).1 hy))
    obtain ⟨gP', hP'⟩ := exists_enum u du.P fun y hy => gu y (Or.inl ((du.memP y).1 hy))
    obtain ⟨gN, hNu⟩ := exists_enum u du.N fun y hy => gu y (Or.inr ((du.memN y).1 hy))
    obtain ⟨Ψ, hΨ⟩ := exists_posEquiv hP hNu
    rw [← finsum_comp_equiv Ψ, finsum_eq_sum_of_fintype, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hp : IsPos gP gN p (B (Ψ p)) := ⟨(hΨ p).1, (hΨ p).2⟩
    obtain ⟨e, he⟩ : ∃ e : p.dom ≃ (Ψ p).dom, ∀ i, (e i).1.1 = gP i.1 := hp.exists_domEquiv hP
    have w1 : (freeNeg (B (Ψ p)) du).map u.data.orbit = p.restN.map fun g => some g.1 := by
      rw [hp.freeNeg_eq hP hNu, List.map_map, Weyl.PMatch.restN, List.map_map]
      exact List.map_congr_left fun j _ => hNu.orbit j
    have w2 : (freePos (B (Ψ p)) dv).map v.data.orbit = p.restP.map fun g => some g.1 := by
      rw [hp.freePos_eq hP, List.map_map, Weyl.PMatch.restP, List.map_map]
      exact List.map_congr_left fun j _ => hP.orbit j
    have w3 : dv.N.map v.data.orbit = (goodWord v dv.N).map fun g => some g.1 := map_orbit_goodWord fun y hy => gv y (Or.inr ((dv.memN y).1 hy))
    have w4 : du.P.map u.data.orbit = (goodWord u du.P).map fun g => some g.1 := map_orbit_goodWord fun y hy => gu y (Or.inl ((du.memP y).1 hy))
    have hiff : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu (B (Ψ p))).inv = pairInv dv du p := by
      rw [inv_join_eq hv hu _ dv du, w1, w2, w3, w4, ← List.map_append, ← List.map_append]; rfl
    rw [hiff]
    by_cases hm : pairInv dv du p = i
    swap
    · rw [if_neg hm, if_neg hm]
    rw [if_pos hm, if_pos hm]
    have hprod : (∏ᶠ y : (Ψ p).dom, if (∃ g : Good H, v.data.orbit y.1.1 = some g.1) then (mult (v.data.orbit y.1.1) : ℚ) else 0) = ∏ i : p.dom, (V.κ ((goodWord v dv.P).get i.1) : ℚ) := by
      rw [← finprod_comp_equiv e, finprod_eq_prod_of_fintype]
      refine Finset.prod_congr rfl fun i _ => ?_
      have h1 : v.data.orbit (e i).1.1 = some ((goodWord v dv.P).get i.1).1 := by rw [he i]; exact hP.orbit i.1
      rw [if_pos ⟨_, h1⟩, h1]; rfl
    rw [hprod, hp.faceSign_eq hP hNu hN par hN' hP', hp.joinWord_eq hP hNu rfl rfl, if_pos gv, if_pos gu]
    refine congrArg (· • _) ?_
    rw [← hV]
    generalize (∏ i : p.dom, (V.κ ((goodWord v dv.P).get i.1) : ℚ)) = t
    ring
  · -- a bad end is matched
    have h0 : (w * (if EndsGood v then C₁.σ v dv else 0) * (if EndsGood u then C₂.σ u du else 0)) = 0 := by
      by_cases gv : EndsGood v
      · rw [if_neg fun gu => hg ⟨gv, gu⟩, mul_zero]
      · rw [if_neg gv, mul_zero, zero_mul]
    refine Eq.trans (finsum_eq_zero_of_forall_eq_zero fun b => ?_) (Finset.sum_eq_zero fun p _ => ?_).symm
    swap
    · rw [h0]; simp only [zero_mul, zero_smul]
    split_ifs with hb
    swap
    · rfl
    have h1 := (inv_join_eq hv hu (B b) dv du).symm.trans hb
    have hlow : ∀ o ∈ (freeNeg (B b) du).map u.data.orbit ++ dv.N.map v.data.orbit, ∃ g : Good H, o = some g.1 := fun o ho =>
      gi o (by rw [← show _ = i.2.1 from congrArg (fun a : Invariants H => a.2.1) h1]; exact Multiset.mem_coe.2 ho)
    have hupp : ∀ o ∈ du.P.map u.data.orbit ++ (freePos (B b) dv).map v.data.orbit, ∃ g : Good H, o = some g.1 := fun o ho =>
      gi' o (by rw [← show _ = i.2.2 from congrArg (fun a : Invariants H => a.2.2) h1]; exact Multiset.mem_coe.2 ho)
    have hbad : ∃ y : b.dom, ¬ ∃ g : Good H, v.data.orbit y.1.1 = some g.1 := by
      by_contra hno
      push Not at hno
      refine hg ⟨fun y hy => ?_, fun y hy => ?_⟩
      · rcases hy with hy | hy
        · by_cases h2 : ∃ y' : b.dom, y'.1.1 = y
          · obtain ⟨y', rfl⟩ := h2; exact hno y'
          · exact hupp _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.2 ⟨(dv.memP y).2 hy, decide_eq_true fun y' h3 => h2 ⟨y', h3⟩⟩)))
        · exact hlow _ (List.mem_append_right _ (List.mem_map_of_mem ((dv.memN y).2 hy)))
      · rcases hy with hy | hy
        · exact hupp _ (List.mem_append_left _ (List.mem_map_of_mem ((du.memP y).2 hy)))
        · by_cases h2 : ∃ y' : b.dom, (b.e y').1 = y
          · obtain ⟨y', rfl⟩ := h2; rw [← b.orbit y']; exact hno y'
          · exact hlow _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.2 ⟨(du.memN y).2 hy, decide_eq_true fun y' h3 => h2 ⟨y', h3⟩⟩)))
    obtain ⟨y, hy⟩ := hbad
    have hz : (∏ᶠ y : b.dom, if (∃ g : Good H, v.data.orbit y.1.1 = some g.1) then (mult (v.data.orbit y.1.1) : ℚ) else 0) = 0 := by
      let _ := Fintype.ofFinite b.dom
      rw [finprod_eq_prod_of_fintype]
      exact Finset.prod_eq_zero (Finset.mem_univ y) (if_neg hy)
    rw [hz]; simp only [zero_mul, mul_zero, zero_smul]

end Pair

end Building

end SFT
