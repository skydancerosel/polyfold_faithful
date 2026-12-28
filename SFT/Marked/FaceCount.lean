import SFT.Marked.ClassPieces

/-!
# The count of the joined buildings of two curves with marked points

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, arXiv math/0010059, 1.8 and 2.2. Let `v`, `u` be connected curves of height one, `v` below `u`, with any number of marked points and of any index.

* `Building.cls_join_marks`: the class of a joined building; the numbers of the marked points are added.
* `Building.exists_deco_words`: there are decorations for which the words of the ends are given lists of the orbits.
* `Building.sum_rotations`: the sum over the angles, for a sign which changes at the bad orbits; it is `∏ κ`, and `0` if a matched orbit is bad.
* **`Building.sum_join_faceWeight`**: let `F` be a function of the buildings, invariant under isomorphisms, with
  `F (join M) = faceSign(M) · (sign of the free ends) · g_v · g_u` for the decorations which fit to `M`. Then the sum of `F` with the weights `1/#Aut` over the buildings of the class `b` joined from `v` and `u` is
  `(1/#Aut v) g_v (1/#Aut u) g_u ∑_M faceWeight M`, where `M` runs over the matchings of the positions, without angles. No assumption is made on the index: the sign `(-1)^{ind u}` is a part of `g_v`.
* **`Building.sum_join_eq_zero`**: if `v` or `u` has a bad end, and the free ends are good, the sum is zero.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

namespace Building

variable [T2Space Q] [CompactSpace Q] {J : H.CompatibleJ} {δ : WeightSequence J} {par : orbits H → ZMod 2} {bp : orbits H → Q}

/-! ## 1. Classes and decorations -/

/-- **The class of a joined building** of connected curves: the genus, the number of the marked points, the free ends, the area. -/
theorem cls_join_marks {k : ℕ} {δ : OrbitsStar H → ℝ} {v u : Building H k δ} (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi) (hv : v.data.top = 0) (hu : u.data.top = 0)
    (cv : v.cls.IsConn) (cu : u.cls.IsConn) (M : PMatching v u) (hM : M.dom.Nonempty) (d : Deco bp v) (d' : Deco bp u) :
    (join hk hδ hδ' hv hu M).cls = (({v.cls.1.1.sum + u.cls.1.1.sum + Nat.card M.dom - 1}, v.cls.1.2.1 + u.cls.1.2.1,
      (((freeNeg M d').map u.data.orbit ++ d.N.map v.data.orbit : List (OrbitsStar H)) : Multiset (OrbitsStar H)),
      ((d'.P.map u.data.orbit ++ (freePos M d).map v.data.orbit : List (OrbitsStar H)) : Multiset (OrbitsStar H))), v.cls.2 + u.cls.2) := by
  have hi := inv_join hk hδ hδ' hv hu M
  have c := (isConn_join_iff (hk := hk) (hδ := hδ) hδ' hv hu cv cu M).2 hM
  have mk : ∀ {β : Building H k δ}, β.inv.1.2.2 = β.cls.1.2.1 := fun {β} => by rw [← β.inv_cls]; rfl
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_
  · obtain ⟨g, hg⟩ := Multiset.card_eq_one.1 c
    have h := genus_join hk hδ hδ' hv hu M cv cu c
    rw [hg, Multiset.sum_singleton] at h
    exact hg.trans (congrArg _ h)
  · refine mk.symm.trans ?_
    rw [hi]; exact congrArg₂ (· + ·) mk mk
  · refine (congrArg (fun t => t.2.1) hi).trans ?_
    change v.inv.2.1 + M.lowOrbits = _
    rw [lowOrbits_eq M d', add_comm, ← Multiset.coe_add]
    exact congrArg _ (labels_eq_coe d.nodupN d.memN _)
  · refine (congrArg (fun t => t.2.2) hi).trans ?_
    change u.inv.2.2 + M.uppOrbits = _
    rw [uppOrbits_eq M d, ← Multiset.coe_add]
    exact congrArg (· + _) (labels_eq_coe d'.nodupP d'.memP _)
  · exact congrArg (fun t => t.1.1) hi

/-- **Decorations with given words of the ends.** -/
theorem exists_deco_words {k : ℕ} {δ : OrbitsStar H → ℝ} {α : Building H k δ} (d : Deco bp α) {N P : List (Good H)}
    (hN : ((N.map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = α.cls.1.2.2.1) (hP : ((P.map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = α.cls.1.2.2.2) :
    ∃ d' : Deco bp α, goodWord α d'.N = N ∧ goodWord α d'.P = P := by
  have key : ∀ (L : List α.dom.S) (l : List (Good H)), ((l.map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = (L.map α.data.orbit : List (OrbitsStar H)) → ∃ L', L'.Perm L ∧ goodWord α L' = l := by
    intro L l h
    have h1 : List.Forall₂ (fun (o : OrbitsStar H) x => α.data.orbit x = o) (L.map α.data.orbit) L := by
      induction L with
      | nil => exact .nil
      | cons x L ih => exact .cons rfl (by clear h; exact List.forall₂_map_left_iff.2 (List.forall₂_same.2 fun _ _ => rfl))
    obtain ⟨L', h2, h3⟩ := List.perm_comp_forall₂ (Multiset.coe_eq_coe.1 h) h1
    refine ⟨L', h3, ?_⟩
    have h4 := List.forall₂_map_left_iff.1 h2
    clear h h1 h2 h3
    induction h4 with
    | nil => rfl
    | cons h _ ih => exact (List.filterMap_cons_some (f := fun x => toGood (α.data.orbit x)) (toGood_eq_some.2 h)).trans (congrArg _ ih)
  obtain ⟨N', n1, n2⟩ := key d.N N (hN.trans (labels_eq_coe d.nodupN d.memN _))
  obtain ⟨P', p1, p2⟩ := key d.P P (hP.trans (labels_eq_coe d.nodupP d.memP _))
  exact ⟨{ d with N := N', P := P', nodupN := n1.nodup_iff.2 d.nodupN, nodupP := p1.nodup_iff.2 d.nodupP, memN := fun x => n1.mem_iff.trans (d.memN x), memP := fun x => p1.mem_iff.trans (d.memP x) }, n2, p2⟩

/-! ## 2. The angles -/

section Count

variable {v u : Building H 3 (δ.δ 0).δ}

open Classical in
/-- The factor of the angles at a matched pair: `κ` for a good orbit, `0` for a bad one. -/
def angleFactor (o : OrbitsStar H) : ℚ := if (∃ g : Good H, o = some g.1) then (mult o : ℚ) else 0

/-- **The sum over the rotations** of the sign which changes at the bad orbits. -/
theorem sum_rotations (b : PBij v u) [Fintype b.dom] : ∑ᶠ j : b.Rots, ∏ z : b.dom, bsgn (v.data.orbit z.1.1) ^ (j z : ℕ) = ∏ z : b.dom, angleFactor (v.data.orbit z.1.1) := by
  classical
  have hb : ∀ z : b.dom, (¬ ∃ g : Good H, v.data.orbit z.1.1 = some g.1) → Even (mult (v.data.orbit z.1.1)) ∧ bsgn (v.data.orbit z.1.1) = -1 := fun z h => by
    obtain ⟨P, hP⟩ : ∃ P : orbits H, v.data.orbit z.1.1 = some P := v.isBuilding.exists_orbit (Or.inl (Or.inl z.1.2))
    have h1 : IsBad H P.1 := by by_contra h2; exact h ⟨⟨P, h2⟩, hP⟩
    rw [hP]
    exact ⟨h1.1, if_pos h1⟩
  have hg : ∀ z : b.dom, (∃ g : Good H, v.data.orbit z.1.1 = some g.1) → bsgn (v.data.orbit z.1.1) = 1 := fun z ⟨g, hg⟩ => by rw [hg]; exact if_neg g.2
  have h := Weyl.sum_angles (fun z : b.dom => mult (v.data.orbit z.1.1)) (fun z => ¬ ∃ g : Good H, v.data.orbit z.1.1 = some g.1) fun z h => (hb z h).1
  refine Eq.trans ?_ (h.trans (Finset.prod_congr rfl fun z _ => by by_cases h2 : ∃ g : Good H, v.data.orbit z.1.1 = some g.1 <;> simp [angleFactor, h2]))
  rw [finsum_eq_sum_of_fintype]
  refine Finset.sum_congr (Finset.ext fun _ => by simp) fun j _ => Finset.prod_congr rfl fun z _ => ?_
  by_cases h1 : ∃ g : Good H, v.data.orbit z.1.1 = some g.1
  · rw [hg z h1, one_pow, if_neg (not_not_intro h1)]
  · rw [(hb z h1).2, if_pos h1]

/-! ## 3. The count -/

variable (hN : H.IsNondegenerate) {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- The sign of a face with the word of its free ends. -/
def geomSign (M : PMatching v u) (d : Deco bp v) (d' : Deco bp u) : ℚ :=
  faceSign M d d' par * ClassIntegrals.endSign (vars hN par) (goodWord u (freeNeg M d') ++ goodWord v d.N) (goodWord u d'.P ++ goodWord v (freePos M d))

/-- The product rule at the faces of the class `b`: `F` is the sign of the face times `g_v g_u`, for the decoration of `u` which fits. -/
def IsProductAt (hv : v.data.top = 0) (hu : u.data.top = 0) (dv : Deco bp v) (du : Deco bp u) (b : BClass H) (F : Building H 3 (δ.δ 0).δ → 𝕜) (gv : 𝕜) (gu : Deco bp u → 𝕜) : Prop :=
  ∀ M : PMatching v u, M.dom.Nonempty → (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls = b →
    F (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) = (geomSign (par := par) hN M dv (RigidCount.fitTo dv du M) : 𝕜) * gv * gu (RigidCount.fitTo dv du M)

/-- `g_u` changes its sign if a marker at a bad orbit is rotated by one step. -/
def IsRotated (v : Building H 3 (δ.δ 0).δ) (du : Deco bp u) (gu : Deco bp u → 𝕜) : Prop :=
  ∀ (b : PBij v u) [Fintype b.dom] (j : b.Rots), gu (fitDeco le_rfl (δ.δ 0).pos (δ.δ 0).lt du b j) = ((∏ z : b.dom, bsgn (v.data.orbit z.1.1) ^ (j z : ℕ) : ℚ) : 𝕜) * gu du

variable {hN}

open Classical in
/-- The count with the matchings of the punctures without angles. -/
theorem sum_join_angles (hv : v.data.top = 0) (hu : u.data.top = 0) (cv : v.cls.IsConn) (cu : u.cls.IsConn) (dv : Deco bp v) (du : Deco bp u) (b : BClass H)
    {F : Building H 3 (δ.δ 0).δ → 𝕜} (hF : ∀ γ γ', Nonempty (Iso γ γ') → F γ = F γ') {gv : 𝕜} {gu : Deco bp u → 𝕜} (hp : IsProductAt (par := par) hN hv hu dv du b F gv gu) (hg : IsRotated v du gu) :
    ∑ᶠ z ∈ {z : Cl H 3 (δ.δ 0).δ | ∃ α, α.toCl = z ∧ IsJoin le_rfl (δ.δ 0).pos v u α ∧ α.cls.IsConn}, wt z.out • (if z.out.cls = b then F z.out else 0) =
      (wt v * wt u) • ((∑ᶠ p : PBij v u, if p.dom.Nonempty ∧ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu (RigidCount.baseMatch dv du p)).cls = b then
        geomSign (par := par) hN (RigidCount.baseMatch dv du p) dv du * ∏ᶠ z : p.dom, angleFactor (v.data.orbit z.1.1) else 0 : ℚ) : 𝕜) * (gv * gu du) := by
  rw [sum_isJoin (δ.δ 0).lt hv hu cv cu (fun γ => if γ.cls = b then F γ else 0) fun γ γ' h => by rw [hF γ γ' h, cls_iso h.some le_rfl (δ.δ 0).pos (δ.δ 0).lt]]
  rw [smul_mul_assoc]
  congr 1
  have hfin := PMatching.finite le_rfl (δ.δ 0).pos (δ.δ 0).lt v u
  let _ := Fintype.ofFinite (PBij v u)
  rw [finsum_mem_def, sum_angleEquiv le_rfl (δ.δ 0).pos (δ.δ 0).lt dv du, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Rat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  let _ := Fintype.ofFinite p.dom
  let _ : Fintype p.Rots := Fintype.ofFinite _
  have hcls : p.dom.Nonempty → ∀ j : p.Rots, (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu (mkAngles le_rfl (δ.δ 0).pos (δ.δ 0).lt dv du p j)).cls = (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu (RigidCount.baseMatch dv du p)).cls := fun h j =>
    (cls_join_marks le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu cv cu _ h dv du).trans (cls_join_marks le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu cv cu (RigidCount.baseMatch dv du p) h dv du).symm
  split_ifs with hb
  · have h1 : ∀ j : p.Rots, indicator {M : PMatching v u | M.dom.Nonempty} (fun M => if (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls = b then F (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) else 0) (mkAngles le_rfl (δ.δ 0).pos (δ.δ 0).lt dv du p j) =
        ((∏ z : p.dom, bsgn (v.data.orbit z.1.1) ^ (j z : ℕ) : ℚ) : 𝕜) * ((geomSign (par := par) hN (RigidCount.baseMatch dv du p) dv du : 𝕜) * (gv * gu du)) := fun j => by
      have hj := (hcls hb.1 j).trans hb.2
      refine (indicator_of_mem (show mkAngles le_rfl (δ.δ 0).pos (δ.δ 0).lt dv du p j ∈ {M : PMatching v u | M.dom.Nonempty} from hb.1) _).trans ((if_pos hj).trans ((hp _ hb.1 hj).trans ?_))
      rw [RigidCount.fitTo_mk, hg p j]
      change (geomSign (par := par) hN (RigidCount.baseMatch dv du p) dv du : 𝕜) * gv * _ = _
      ring
    rw [finsum_congr h1, finsum_eq_sum_of_fintype, ← Finset.sum_mul, ← Rat.cast_sum, ← finsum_eq_sum_of_fintype, sum_rotations, finprod_eq_prod_of_fintype]
    push_cast; ring
  · refine Eq.trans ?_ (show (0 : 𝕜) = ((0 : ℚ) : 𝕜) * (gv * gu du) by rw [Rat.cast_zero, zero_mul])
    refine finsum_eq_zero_of_forall_eq_zero fun j => ?_
    by_cases h1 : p.dom.Nonempty
    · exact (indicator_of_mem (show mkAngles le_rfl (δ.δ 0).pos (δ.δ 0).lt dv du p j ∈ {M : PMatching v u | M.dom.Nonempty} from h1) _).trans (if_neg fun h => hb ⟨h1, (hcls h1 j).symm.trans h⟩)
    · exact indicator_of_notMem (s := {M : PMatching v u | M.dom.Nonempty}) h1 _

theorem mem_goodEnds {α : Building H 3 (δ.δ 0).δ} (h : EndsGood α) (d : Deco bp α) : (∀ x ∈ d.P, ∃ g : Good H, α.data.orbit x = some g.1) ∧ ∀ x ∈ d.N, ∃ g : Good H, α.data.orbit x = some g.1 :=
  ⟨fun x hx => h x (Or.inl ((d.memP x).1 hx)), fun x hx => h x (Or.inr ((d.memN x).1 hx))⟩

open Classical in
/-- **The count of the joined buildings of two curves** is the sum of the weights of the faces over the matchings of the positions of the ends, times the contributions of the curves. -/
theorem sum_join_faceWeight {τ : Type*} {odd : τ → Prop} (I : ClassIntegrals hN par odd 𝕜) (hv : v.data.top = 0) (hu : u.data.top = 0) (cv : v.cls.IsConn) (cu : u.cls.IsConn) (ev : EndsGood v) (eu : EndsGood u)
    (dv : Deco bp v) (du : Deco bp u) (vN : goodWord v dv.N = I.LN v.cls) (vP : goodWord v dv.P = I.LP v.cls) (uN : goodWord u du.N = I.LN u.cls) (uP : goodWord u du.P = I.LP u.cls) (b : BClass H)
    {F : Building H 3 (δ.δ 0).δ → 𝕜} (hF : ∀ γ γ', Nonempty (Iso γ γ') → F γ = F γ') {gv : 𝕜} {gu : Deco bp u → 𝕜} (hp : IsProductAt (par := par) hN hv hu dv du b F gv gu) (hg : IsRotated v du gu) :
    ∑ᶠ z ∈ {z : Cl H 3 (δ.δ 0).δ | ∃ α, α.toCl = z ∧ IsJoin le_rfl (δ.δ 0).pos v u α ∧ α.cls.IsConn}, wt z.out • (if z.out.cls = b then F z.out else 0) =
      ((∑ M : Weyl.PMatch (I.LP v.cls) (I.LN u.cls) with M.dom.Nonempty ∧ I.joinCls v.cls u.cls M = b, I.faceWeight v.cls u.cls M : ℚ) : 𝕜) * (((wt v : ℚ) : 𝕜) * gv) * (((wt u : ℚ) : 𝕜) * gu du) := by
  obtain ⟨gP, hP⟩ : ∃ g, IsEnum v dv.P (I.LP v.cls) g := vP ▸ exists_enum v dv.P (mem_goodEnds ev dv).1
  obtain ⟨gN', hN'⟩ : ∃ g, IsEnum v dv.N (I.LN v.cls) g := vN ▸ exists_enum v dv.N (mem_goodEnds ev dv).2
  obtain ⟨gP', hP'⟩ : ∃ g, IsEnum u du.P (I.LP u.cls) g := uP ▸ exists_enum u du.P (mem_goodEnds eu du).1
  obtain ⟨gN, hNu⟩ : ∃ g, IsEnum u du.N (I.LN u.cls) g := uN ▸ exists_enum u du.N (mem_goodEnds eu du).2
  obtain ⟨Ψ, hΨ⟩ := exists_posEquiv hP hNu
  rw [sum_join_angles hv hu cv cu dv du b hF hp hg, ← finsum_comp_equiv Ψ, finsum_eq_sum_of_fintype, Finset.sum_filter]
  have key : ∀ p : Weyl.PMatch (I.LP v.cls) (I.LN u.cls),
      (if (Ψ p).dom.Nonempty ∧ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu (RigidCount.baseMatch dv du (Ψ p))).cls = b then
        geomSign (par := par) hN (RigidCount.baseMatch dv du (Ψ p)) dv du * ∏ᶠ z : (Ψ p).dom, angleFactor (v.data.orbit z.1.1) else 0) =
      if p.dom.Nonempty ∧ I.joinCls v.cls u.cls p = b then I.faceWeight v.cls u.cls p else 0 := fun p => by
    have hp : IsPos gP gN p (RigidCount.baseMatch dv du (Ψ p)) := ⟨(hΨ p).1, (hΨ p).2⟩
    obtain ⟨e, he⟩ : ∃ e : p.dom ≃ (Ψ p).dom, ∀ i, (e i).1.1 = gP i.1 := hp.exists_domEquiv hP
    have hdom : (Ψ p).dom.Nonempty ↔ p.dom.Nonempty := ⟨fun ⟨z, hz⟩ => ⟨_, (e.symm ⟨z, hz⟩).2⟩, fun ⟨i, hi⟩ => ⟨_, (e ⟨i, hi⟩).2⟩⟩
    have hcard : Nat.card (RigidCount.baseMatch dv du (Ψ p)).dom = p.dom.card := (Nat.card_congr e).symm.trans (by simp)
    by_cases hn : p.dom.Nonempty
    swap
    · rw [if_neg fun h => hn (hdom.1 h.1), if_neg fun h => hn h.1]
    -- the class
    have w1 : (freeNeg (RigidCount.baseMatch dv du (Ψ p)) du).map u.data.orbit = p.restN.map fun g => some g.1 := by
      rw [hp.freeNeg_eq hP hNu, List.map_map, Weyl.PMatch.restN, List.map_map]
      exact List.map_congr_left fun j _ => hNu.orbit j
    have w2 : (freePos (RigidCount.baseMatch dv du (Ψ p)) dv).map v.data.orbit = p.restP.map fun g => some g.1 := by
      rw [hp.freePos_eq hP, List.map_map, Weyl.PMatch.restP, List.map_map]
      exact List.map_congr_left fun j _ => hP.orbit j
    have w3 : dv.N.map v.data.orbit = (I.LN v.cls).map fun g => some g.1 := (map_orbit_goodWord (mem_goodEnds ev dv).2).trans (by rw [vN])
    have w4 : du.P.map u.data.orbit = (I.LP u.cls).map fun g => some g.1 := (map_orbit_goodWord (mem_goodEnds eu du).1).trans (by rw [uP])
    have hcl : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu (RigidCount.baseMatch dv du (Ψ p))).cls = I.joinCls v.cls u.cls p := by
      rw [cls_join_marks le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu cv cu _ (hdom.2 hn) dv du, w1, w2, w3, w4, ← List.map_append, ← List.map_append, hcard]; rfl
    refine if_congr (and_congr hdom (by rw [hcl])) ?_ rfl
    -- the weight
    have hprod : (∏ᶠ y : (Ψ p).dom, angleFactor (v.data.orbit y.1.1)) = ∏ i : p.dom, ((vars hN par).κ ((I.LP v.cls).get i.1) : ℚ) := by
      rw [← finprod_comp_equiv e, finprod_eq_prod_of_fintype]
      refine Finset.prod_congr rfl fun i _ => ?_
      have h1 : v.data.orbit (e i).1.1 = some ((I.LP v.cls).get i.1).1 := by rw [he i]; exact hP.orbit i.1
      rw [h1]; exact if_pos ⟨_, rfl⟩
    rw [hprod, geomSign, hp.faceSign_eq hP hNu hN par hN' hP', hp.freeNeg_eq hP hNu, hp.freePos_eq hP, goodWord_map hNu.orbit, goodWord_map hP.orbit, vN, uP, ClassIntegrals.faceWeight]
    change _ * ClassIntegrals.endSign _ (p.restN ++ _) (_ ++ p.restP) * _ = _
    ring
  rw [Finset.sum_congr rfl fun p _ => key p, Rat.smul_def]
  push_cast; ring

/-- The weights of rigid curves satisfy the rule for the rotations. -/
theorem RigidCount.isRotated (C : RigidCount δ par bp) (du : Deco bp u) : IsRotated (𝕜 := 𝕜) v du fun d => (C.σ u d : 𝕜) := fun b _ j => by
  change ((C.σ u _ : ℚ) : 𝕜) = _
  rw [C.σ_fitDeco du b j, Rat.cast_mul]

/-- **Curves with bad ends do not contribute**: if the free ends of the class `b` are good and an end of `v` or `u` is bad, a bad end is matched, and the sum over the angles is zero. -/
theorem sum_join_eq_zero (hN : H.IsNondegenerate) (hv : v.data.top = 0) (hu : u.data.top = 0) (cv : v.cls.IsConn) (cu : u.cls.IsConn) (hbad : ¬ (EndsGood v ∧ EndsGood u)) (dv : Deco bp v) (du : Deco bp u) (b : BClass H) (b1 : AllGood b.1.2.2.1) (b2 : AllGood b.1.2.2.2)
    {F : Building H 3 (δ.δ 0).δ → 𝕜} (hF : ∀ γ γ', Nonempty (Iso γ γ') → F γ = F γ') {gv : 𝕜} {gu : Deco bp u → 𝕜} (hp : IsProductAt (par := par) hN hv hu dv du b F gv gu) (hg : IsRotated v du gu) :
    open Classical in ∑ᶠ z ∈ {z : Cl H 3 (δ.δ 0).δ | ∃ α, α.toCl = z ∧ IsJoin le_rfl (δ.δ 0).pos v u α ∧ α.cls.IsConn}, wt z.out • (if z.out.cls = b then F z.out else 0) = 0 := by
  classical
  rw [sum_join_angles hv hu cv cu dv du b hF hp hg, finsum_eq_zero_of_forall_eq_zero, Rat.cast_zero, smul_zero, zero_mul]
  intro p
  split_ifs with hb
  swap
  · rfl
  have h1 := (cls_join_marks le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu cv cu (RigidCount.baseMatch dv du p) hb.1 dv du).symm.trans hb.2
  have hlow : ∀ o ∈ (freeNeg (RigidCount.baseMatch dv du p) du).map u.data.orbit ++ dv.N.map v.data.orbit, ∃ g : Good H, o = some g.1 := fun o ho =>
    b1 o (by rw [← show _ = b.1.2.2.1 from congrArg (fun a : BClass H => a.1.2.2.1) h1]; exact Multiset.mem_coe.2 ho)
  have hupp : ∀ o ∈ du.P.map u.data.orbit ++ (freePos (RigidCount.baseMatch dv du p) dv).map v.data.orbit, ∃ g : Good H, o = some g.1 := fun o ho =>
    b2 o (by rw [← show _ = b.1.2.2.2 from congrArg (fun a : BClass H => a.1.2.2.2) h1]; exact Multiset.mem_coe.2 ho)
  obtain ⟨y, hy⟩ : ∃ y : p.dom, ¬ ∃ g : Good H, v.data.orbit y.1.1 = some g.1 := by
    by_contra hno
    push Not at hno
    refine hbad ⟨fun y hy => ?_, fun y hy => ?_⟩
    · rcases hy with hy | hy
      · by_cases h2 : ∃ y' : p.dom, y'.1.1 = y
        · obtain ⟨y', rfl⟩ := h2; exact hno y'
        · exact hupp _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.2 ⟨(dv.memP y).2 hy, decide_eq_true fun y' h3 => h2 ⟨y', h3⟩⟩)))
      · exact hlow _ (List.mem_append_right _ (List.mem_map_of_mem ((dv.memN y).2 hy)))
    · rcases hy with hy | hy
      · exact hupp _ (List.mem_append_left _ (List.mem_map_of_mem ((du.memP y).2 hy)))
      · by_cases h2 : ∃ y' : p.dom, (p.e y').1 = y
        · obtain ⟨y', rfl⟩ := h2; rw [← p.orbit y']; exact hno y'
        · exact hlow _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.2 ⟨(du.memN y).2 hy, decide_eq_true fun y' h3 => h2 ⟨y', h3⟩⟩)))
  let _ := Fintype.ofFinite p.dom
  rw [finprod_eq_prod_of_fintype, Finset.prod_eq_zero (Finset.mem_univ y) (if_neg hy), mul_zero]

end Count

end Building

end SFT
