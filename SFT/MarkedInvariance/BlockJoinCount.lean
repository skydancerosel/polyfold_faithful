import SFT.Marked.FaceCount
import SFT.Marked.RepeatedOrbits

/-!
# The count of the joined buildings for floors which are not connected

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8, 2.2 and 2.4. Let `v`, `u` be buildings with one floor and without trivial cylinders, `v` below `u`. They need not be connected, and all partial matchings `M` of the positive ends of `v` with the negative ends of `u` are
taken, the empty one included.

If a floor is not connected, the class of `join v u M` depends on the components on which the matched ends lie, and not only on the classes of `v` and `u` and the positions of the ends. So the buildings are sorted by their invariant (area, Euler characteristic, number of the marked points, ends).

* `ClassIntegrals.joinInv a a' M`: the invariant of the joined buildings for a matching of the positions of the ends.
* **`Building.sum_join_inv`**: let `F (join M) = faceSign(M) · (sign of the free ends) · g_v · g_u` for the decorations which fit to `M`. The sum of `F` with the weights `1/#Aut` over the buildings joined from `v` and `u` with the invariant `i` is `(1/#Aut v) g_v (1/#Aut u) g_u ∑_M faceWeight M`.
* **`Building.sum_join_inv_eq_zero`**: if `v` or `u` has a bad end and the ends of `i` are good, the sum is zero.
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

section Weights

variable [T2Space Q] [CompactSpace Q] {hN : H.IsNondegenerate} {par : orbits H → ZMod 2} {τ : Type*} {odd : τ → Prop} {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- **The invariant of the joined buildings**, for a matching `M` of the positions of the positive ends of `a` and the negative ends of `a'`. The classes need not be connected. -/
def ClassIntegrals.joinInv (I : ClassIntegrals hN par odd 𝕜) (a a' : BClass H) (M : Weyl.PMatch (I.LP a) (I.LN a')) : Invariants H :=
  (a.inv.1 + a'.inv.1, (((M.restN ++ I.LN a).map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)), (((I.LP a' ++ M.restP).map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)))

end Weights

namespace Building

variable [T2Space Q] [CompactSpace Q] {J : H.CompatibleJ} {δ : WeightSequence J} {par : orbits H → ZMod 2} {bp : orbits H → Q} {v u : Building H 3 (δ.δ 0).δ}

/-- **The invariant of a joined building**, with the lists of the free ends. -/
theorem inv_join_marks (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u) (d : Deco bp v) (d' : Deco bp u) :
    (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).inv = (v.cls.inv.1 + u.cls.inv.1, (((freeNeg M d').map u.data.orbit ++ d.N.map v.data.orbit : List (OrbitsStar H)) : Multiset (OrbitsStar H)),
      ((d'.P.map u.data.orbit ++ (freePos M d).map v.data.orbit : List (OrbitsStar H)) : Multiset (OrbitsStar H))) := by
  refine (inv_join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).trans (Prod.ext ?_ (Prod.ext ?_ ?_))
  · rw [inv_cls, inv_cls]
  · change v.inv.2.1 + M.lowOrbits = _
    rw [lowOrbits_eq M d', add_comm, ← Multiset.coe_add]
    exact congrArg _ (labels_eq_coe d.nodupN d.memN _)
  · change u.inv.2.2 + M.uppOrbits = _
    rw [uppOrbits_eq M d, ← Multiset.coe_add]
    exact congrArg (· + _) (labels_eq_coe d'.nodupP d'.memP _)

variable (hN : H.IsNondegenerate) {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- The product rule at the joined buildings with the invariant `i`, for all matchings: `F` is the sign of the face times `g_v g_u`, for the decoration of `u` which fits. -/
def IsProductInv (hv : v.data.top = 0) (hu : u.data.top = 0) (dv : Deco bp v) (du : Deco bp u) (i : Invariants H) (F : Building H 3 (δ.δ 0).δ → 𝕜) (gv : 𝕜) (gu : Deco bp u → 𝕜) : Prop :=
  ∀ M : PMatching v u, (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).inv = i →
    F (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) = (geomSign (par := par) hN M dv (RigidCount.fitTo dv du M) : 𝕜) * gv * gu (RigidCount.fitTo dv du M)

variable {hN}

open Classical in
/-- The count with the matchings of the punctures without angles. -/
theorem sum_join_inv_angles (hv : v.data.top = 0) (hu : u.data.top = 0) (nv : ∀ x, ¬ v.data.IsTrivialCyl x) (nu : ∀ x, ¬ u.data.IsTrivialCyl x) (dv : Deco bp v) (du : Deco bp u) (i : Invariants H)
    {F : Building H 3 (δ.δ 0).δ → 𝕜} (hF : ∀ γ γ', Nonempty (Iso γ γ') → F γ = F γ') {gv : 𝕜} {gu : Deco bp u → 𝕜} (hp : IsProductInv (par := par) hN hv hu dv du i F gv gu) (hg : IsRotated v du gu) :
    ∑ᶠ z ∈ range fun M : PMatching v u => (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).toCl, wt z.out • (if z.out.inv = i then F z.out else 0) =
      (wt v * wt u) • ((∑ᶠ p : PBij v u, if (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu (RigidCount.baseMatch dv du p)).inv = i then
        geomSign (par := par) hN (RigidCount.baseMatch dv du p) dv du * ∏ᶠ z : p.dom, angleFactor (v.data.orbit z.1.1) else 0 : ℚ) : 𝕜) * (gv * gu du) := by
  rw [sum_join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu nv nu (fun γ => if γ.inv = i then F γ else 0) fun γ γ' h => by rw [hF γ γ' h, inv_iso h.some le_rfl (δ.δ 0).pos (δ.δ 0).lt]]
  rw [smul_mul_assoc]
  congr 1
  have hfin := PMatching.finite le_rfl (δ.δ 0).pos (δ.δ 0).lt v u
  let _ := Fintype.ofFinite (PBij v u)
  rw [sum_angleEquiv le_rfl (δ.δ 0).pos (δ.δ 0).lt dv du, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Rat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  let _ := Fintype.ofFinite p.dom
  let _ : Fintype p.Rots := Fintype.ofFinite _
  have hinv : ∀ j : p.Rots, (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu (mkAngles le_rfl (δ.δ 0).pos (δ.δ 0).lt dv du p j)).inv = (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu (RigidCount.baseMatch dv du p)).inv := fun j =>
    (inv_join_marks hv hu _ dv du).trans (inv_join_marks hv hu (RigidCount.baseMatch dv du p) dv du).symm
  split_ifs with hb
  · have h1 : ∀ j : p.Rots, (if (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu (mkAngles le_rfl (δ.δ 0).pos (δ.δ 0).lt dv du p j)).inv = i then F (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu (mkAngles le_rfl (δ.δ 0).pos (δ.δ 0).lt dv du p j)) else 0) =
        ((∏ z : p.dom, bsgn (v.data.orbit z.1.1) ^ (j z : ℕ) : ℚ) : 𝕜) * ((geomSign (par := par) hN (RigidCount.baseMatch dv du p) dv du : 𝕜) * (gv * gu du)) := fun j => by
      have hj := (hinv j).trans hb
      refine (if_pos hj).trans ((hp _ hj).trans ?_)
      rw [RigidCount.fitTo_mk, hg p j]
      change (geomSign (par := par) hN (RigidCount.baseMatch dv du p) dv du : 𝕜) * gv * _ = _
      ring
    rw [finsum_congr h1, finsum_eq_sum_of_fintype, ← Finset.sum_mul, ← Rat.cast_sum, ← finsum_eq_sum_of_fintype, sum_rotations, finprod_eq_prod_of_fintype]
    push_cast; ring
  · refine Eq.trans ?_ (show (0 : 𝕜) = ((0 : ℚ) : 𝕜) * (gv * gu du) by rw [Rat.cast_zero, zero_mul])
    exact finsum_eq_zero_of_forall_eq_zero fun j => if_neg fun h => hb ((hinv j).symm.trans h)

open Classical in
/-- **The count of the joined buildings with the invariant `i`** is the sum of the weights over all matchings of the positions of the ends with this invariant, the empty one included, times the contributions of the two floors. The floors need not be connected. -/
theorem sum_join_inv {τ : Type*} {odd : τ → Prop} (I : ClassIntegrals hN par odd 𝕜) (hv : v.data.top = 0) (hu : u.data.top = 0) (nv : ∀ x, ¬ v.data.IsTrivialCyl x) (nu : ∀ x, ¬ u.data.IsTrivialCyl x) (ev : EndsGood v) (eu : EndsGood u)
    (dv : Deco bp v) (du : Deco bp u) (vN : goodWord v dv.N = I.LN v.cls) (vP : goodWord v dv.P = I.LP v.cls) (uN : goodWord u du.N = I.LN u.cls) (uP : goodWord u du.P = I.LP u.cls) (i : Invariants H)
    {F : Building H 3 (δ.δ 0).δ → 𝕜} (hF : ∀ γ γ', Nonempty (Iso γ γ') → F γ = F γ') {gv : 𝕜} {gu : Deco bp u → 𝕜} (hp : IsProductInv (par := par) hN hv hu dv du i F gv gu) (hg : IsRotated v du gu) :
    ∑ᶠ z ∈ range fun M : PMatching v u => (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).toCl, wt z.out • (if z.out.inv = i then F z.out else 0) =
      ((∑ M : Weyl.PMatch (I.LP v.cls) (I.LN u.cls) with I.joinInv v.cls u.cls M = i, I.faceWeight v.cls u.cls M : ℚ) : 𝕜) * (((wt v : ℚ) : 𝕜) * gv) * (((wt u : ℚ) : 𝕜) * gu du) := by
  obtain ⟨gP, hP⟩ : ∃ g, IsEnum v dv.P (I.LP v.cls) g := vP ▸ exists_enum v dv.P (mem_goodEnds ev dv).1
  obtain ⟨gN', hN'⟩ : ∃ g, IsEnum v dv.N (I.LN v.cls) g := vN ▸ exists_enum v dv.N (mem_goodEnds ev dv).2
  obtain ⟨gP', hP'⟩ : ∃ g, IsEnum u du.P (I.LP u.cls) g := uP ▸ exists_enum u du.P (mem_goodEnds eu du).1
  obtain ⟨gN, hNu⟩ : ∃ g, IsEnum u du.N (I.LN u.cls) g := uN ▸ exists_enum u du.N (mem_goodEnds eu du).2
  obtain ⟨Ψ, hΨ⟩ := exists_posEquiv hP hNu
  rw [sum_join_inv_angles hv hu nv nu dv du i hF hp hg, ← finsum_comp_equiv Ψ, finsum_eq_sum_of_fintype, Finset.sum_filter]
  have key : ∀ p : Weyl.PMatch (I.LP v.cls) (I.LN u.cls),
      (if (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu (RigidCount.baseMatch dv du (Ψ p))).inv = i then
        geomSign (par := par) hN (RigidCount.baseMatch dv du (Ψ p)) dv du * ∏ᶠ z : (Ψ p).dom, angleFactor (v.data.orbit z.1.1) else 0) =
      if I.joinInv v.cls u.cls p = i then I.faceWeight v.cls u.cls p else 0 := fun p => by
    have hp : IsPos gP gN p (RigidCount.baseMatch dv du (Ψ p)) := ⟨(hΨ p).1, (hΨ p).2⟩
    obtain ⟨e, he⟩ : ∃ e : p.dom ≃ (Ψ p).dom, ∀ i, (e i).1.1 = gP i.1 := hp.exists_domEquiv hP
    -- the invariant
    have w1 : (freeNeg (RigidCount.baseMatch dv du (Ψ p)) du).map u.data.orbit = p.restN.map fun g => some g.1 := by
      rw [hp.freeNeg_eq hP hNu, List.map_map, Weyl.PMatch.restN, List.map_map]
      exact List.map_congr_left fun j _ => hNu.orbit j
    have w2 : (freePos (RigidCount.baseMatch dv du (Ψ p)) dv).map v.data.orbit = p.restP.map fun g => some g.1 := by
      rw [hp.freePos_eq hP, List.map_map, Weyl.PMatch.restP, List.map_map]
      exact List.map_congr_left fun j _ => hP.orbit j
    have w3 : dv.N.map v.data.orbit = (I.LN v.cls).map fun g => some g.1 := (map_orbit_goodWord (mem_goodEnds ev dv).2).trans (by rw [vN])
    have w4 : du.P.map u.data.orbit = (I.LP u.cls).map fun g => some g.1 := (map_orbit_goodWord (mem_goodEnds eu du).1).trans (by rw [uP])
    have hcl : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu (RigidCount.baseMatch dv du (Ψ p))).inv = I.joinInv v.cls u.cls p := by
      rw [inv_join_marks hv hu _ dv du, w1, w2, w3, w4, ← List.map_append, ← List.map_append]; rfl
    refine if_congr (by rw [hcl]) ?_ rfl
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

open Classical in
/-- **Floors with bad ends do not contribute**: if the ends of `i` are good and an end of `v` or `u` is bad, a bad end is matched, and the sum over the angles is zero. -/
theorem sum_join_inv_eq_zero (hN : H.IsNondegenerate) (hv : v.data.top = 0) (hu : u.data.top = 0) (nv : ∀ x, ¬ v.data.IsTrivialCyl x) (nu : ∀ x, ¬ u.data.IsTrivialCyl x) (hbad : ¬ (EndsGood v ∧ EndsGood u)) (dv : Deco bp v) (du : Deco bp u) (i : Invariants H) (b1 : AllGood i.2.1) (b2 : AllGood i.2.2)
    {F : Building H 3 (δ.δ 0).δ → 𝕜} (hF : ∀ γ γ', Nonempty (Iso γ γ') → F γ = F γ') {gv : 𝕜} {gu : Deco bp u → 𝕜} (hp : IsProductInv (par := par) hN hv hu dv du i F gv gu) (hg : IsRotated v du gu) :
    ∑ᶠ z ∈ range fun M : PMatching v u => (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).toCl, wt z.out • (if z.out.inv = i then F z.out else 0) = 0 := by
  rw [sum_join_inv_angles hv hu nv nu dv du i hF hp hg, finsum_eq_zero_of_forall_eq_zero, Rat.cast_zero, smul_zero, zero_mul]
  intro p
  split_ifs with hb
  swap
  · rfl
  have h1 := (inv_join_marks hv hu (RigidCount.baseMatch dv du p) dv du).symm.trans hb
  have hlow : ∀ o ∈ (freeNeg (RigidCount.baseMatch dv du p) du).map u.data.orbit ++ dv.N.map v.data.orbit, ∃ g : Good H, o = some g.1 := fun o ho =>
    b1 o (by rw [← show _ = i.2.1 from congrArg (fun a : Invariants H => a.2.1) h1]; exact Multiset.mem_coe.2 ho)
  have hupp : ∀ o ∈ du.P.map u.data.orbit ++ (freePos (RigidCount.baseMatch dv du p) dv).map v.data.orbit, ∃ g : Good H, o = some g.1 := fun o ho =>
    b2 o (by rw [← show _ = i.2.2 from congrArg (fun a : Invariants H => a.2.2) h1]; exact Multiset.mem_coe.2 ho)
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

end Building

end SFT
