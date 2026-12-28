import SFT.Hamiltonian.OrientationSigns
import SFT.Hamiltonian.IndexOneFinite

/-!
# The Hamiltonian of a consistent perturbation, and `H H = 0`

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.7, 1.8 and 2.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 18.

`Λ` is a consistent perturbation of `∂̄_J̃` over `𝒰`, and `S` a system of signs of its linearized branches (`OrientationSigns`).

* `IndOdd R par bp`: the parity of a building with `ind D = 1` is the sum of the parities of its ends;
* **`OrientationSigns.rigidCount`**: the signed counts of the rigid curves, as a `RigidCount`;
* `OrientationSigns.finite_faces`: a class contains finitely many boundary points;
* `OrientationSigns.faceTerm`: the signed count of a boundary point times the word of its ends; **`OrientationSigns.faceTerm_join`**: at a joined building it is `- faceSign` times the product of the signed counts of the two curves, times the word of the free ends;
* **`OrientationSigns.boundaryIdentityAt`**: the boundary identity;
* **`OrientationSigns.hamiltonian_mul_self`**: `H H = 0` for the Hamiltonian of the signed counts.

*Hypotheses.* The structure is nondegenerate; the spaces of stable holomorphic buildings are compact (`ModuliCompact`, proved for `2 ≤ n` in `SFT/Compactness/CompactnessTheorem.lean`); `ConsistentPerturbation`; the index is additive (`IndexAdditive`) and has the parity given by the ends (`IndOdd`); the signs satisfy `OrientationSigns`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle
open ConsistentPerturbation (branchSum)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {par : orbits H → ZMod 2} {bp : orbits H → Q}

variable (R par bp) in
/-- **The parity of the index**: at a building with `ind D = 1` the sum of the parities of the ends is odd. For the parity `CZ(γ) + n - 3` this is a consequence of the index formula (Eliashberg–Givental–Hofer, 1.7). -/
def IndOdd : Prop := ∀ (α : Building H 3 (δ.δ 0).δ) (d : Deco bp α), HasInd R α 1 → Weyl.wpar (Building.ptPar par α) (d.P ++ d.N) = 1

/-- The orbits at the ends, from a decoration. -/
theorem cls_neg {α : Building H 3 (δ.δ 0).δ} (d : Deco bp α) : α.cls.1.2.2.1 = (d.N.map α.data.orbit : Multiset (OrbitsStar H)) := labels_eq_coe d.nodupN d.memN _

theorem cls_pos {α : Building H 3 (δ.δ 0).δ} (d : Deco bp α) : α.cls.1.2.2.2 = (d.P.map α.data.orbit : Multiset (OrbitsStar H)) := labels_eq_coe d.nodupP d.memP _

theorem endsGood_iff {α : Building H 3 (δ.δ 0).δ} (d : Deco bp α) : EndsGood α ↔ AllGood α.cls.1.2.2.1 ∧ AllGood α.cls.1.2.2.2 := by
  rw [cls_neg d, cls_pos d]
  constructor
  · refine fun h => ⟨fun o ho => ?_, fun o ho => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 ho)
      exact h x (Or.inr ((d.memN x).1 hx))
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 ho)
      exact h x (Or.inl ((d.memP x).1 hx))
  · rintro ⟨h1, h2⟩ x (hx | hx)
    · exact h2 _ (Multiset.mem_coe.2 (List.mem_map_of_mem ((d.memP x).2 hx)))
    · exact h1 _ (Multiset.mem_coe.2 (List.mem_map_of_mem ((d.memN x).2 hx)))

/-- The count in a list does not depend on the test of equality. -/
theorem count_lawful {A : Type*} (i j : BEq A) (hi : @LawfulBEq A i) (hj : @LawfulBEq A j) (a : A) (l : List A) : @List.count A i a l = @List.count A j a l := by
  obtain rfl : i = j := lawful_beq_subsingleton i j
  rfl

/-- The number of the letters `g` in the word of good orbits of a list. -/
theorem count_filterMap_toGood [BEq (Good H)] [LawfulBEq (Good H)] [BEq (OrbitsStar H)] [LawfulBEq (OrbitsStar H)] (g : Good H) (L : List (OrbitsStar H)) : (L.filterMap toGood).count g = L.count (some g.1) := by
  induction L with
  | nil => rfl
  | cons o L ih =>
    rw [List.filterMap_cons, List.count_cons, ← ih]
    cases h : toGood o with
    | none =>
      have h1 : o ≠ some g.1 := fun h1 => by rw [toGood_eq_some.2 h1] at h; cases h
      rw [beq_eq_false_iff_ne.2 h1]; rfl
    | some g' =>
      rw [List.count_cons, toGood_eq_some.1 h]
      congr 1
      have h2 : (g' == g) = ((some g'.1 : OrbitsStar H) == some g.1) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Option.some.injEq, Subtype.ext_iff]
      rw [h2]

/-- If no odd letter is repeated in the word, no odd orbit is repeated. -/
theorem oddOnce_of_count [BEq (Good H)] [LawfulBEq (Good H)] {L : List (OrbitsStar H)} (hg : AllGood (L : Multiset (OrbitsStar H))) (h : ∀ g : Good H, par g.1 = 1 → (L.filterMap toGood).count g ≤ 1) : OddOnce par (L : Multiset (OrbitsStar H)) := fun P hP => by
  classical
  by_cases h1 : (some P : OrbitsStar H) ∈ L
  · obtain ⟨g, hgP⟩ := hg _ (Multiset.mem_coe.2 h1)
    obtain rfl := Option.some.inj hgP
    rw [Multiset.coe_count]
    have h2 : ∀ (i : BEq (OrbitsStar H)) (_ : @LawfulBEq (OrbitsStar H) i), @List.count (OrbitsStar H) i (some g.1) L ≤ 1 := fun i hi => (@count_filterMap_toGood _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i hi g L).symm.le.trans (h g hP)
    apply h2
    infer_instance
  · exact (Multiset.count_eq_zero.2 fun h2 => h1 (Multiset.mem_coe.1 h2)).le.trans (Nat.zero_le _)

/-- The number of the marked points in the class. -/
theorem cls_mark {α : Building H 3 (δ.δ 0).δ} : α.cls.1.2.1 = 0 ↔ α.data.mark = ∅ := ncard_eq_zero (α.isBuilding.finite_mark)

/-- A joined building has no marked points if and only if the two curves have none. -/
theorem mark_join {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u) : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.mark = ∅ ↔ v.data.mark = ∅ ∧ u.data.mark = ∅ := by
  have h1 : ∀ β : Building H 3 (δ.δ 0).δ, β.inv.1.2.2 = 0 ↔ β.data.mark = ∅ := fun β => by rw [← β.inv_cls]; exact cls_mark
  rw [← h1, ← h1, ← h1, inv_join]
  exact Nat.add_eq_zero_iff

namespace OrientationSigns

variable (S : OrientationSigns R 𝒰 Λ par bp) (h : ConsistentPerturbation R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F)

/-! ## 1. The rigid curves -/

include h hn hR in
/-- A class contains finitely many rigid curves. -/
theorem finite_rigid (a : BClass H) : {z : Cl H 3 (δ.δ 0).δ | IsRigid R 𝒰 Λ z.out ∧ z.out.cls = a}.Finite := (h.finite_index_one hn hR a).subset fun _ hz => ⟨hz.2, hz.1.1⟩

open Classical in
include hn hR in
/-- **The signed counts of the rigid curves.** -/
def rigidCount (hc : ModuliCompact δ) (hN : H.IsNondegenerate) (hp : IndOdd R par bp) : RigidCount δ par bp where
  σ α d := if IsRigid R 𝒰 Λ α then S.count α d else 0
  rigid α d hd := by
    have h1 : IsRigid R 𝒰 Λ α := by_contra fun h1 => hd (if_neg h1)
    have h2 := (h.of_ind_one hR hF h1.1.1 h1.1.2).1
    exact ⟨h2, h1.2.2, h1.2.1, Building.not_isTrivialCyl_of_isConn h1.2.1 h2⟩
  finite := RigidCount.finite_of_hol hc hN _ (fun α d hd => (by_contra fun h1 => hd (if_neg h1) : IsRigid R 𝒰 Λ α).2.2)
    (fun α d hd => have h1 : IsRigid R 𝒰 Λ α := by_contra fun h1 => hd (if_neg h1); h.maxHeight_ne_zero α h1.1.1.1 h1.1.1.2)
    fun a => (finite_rigid h hn hR a).subset fun z ⟨⟨d, hd⟩, hz⟩ => ⟨by_contra fun h1 => hd (if_neg h1), hz⟩
  odd α d hd := hp α d (by_contra fun h1 => hd (if_neg h1) : IsRigid R 𝒰 Λ α).1.2
  iso {α β} f d d' h1 h2 h3 := by
    by_cases hα : IsRigid R 𝒰 Λ α
    · rw [if_pos hα, if_pos (hα.iso f)]
      exact S.count_iso h hR hF (Or.inl hα) ⟨h1, h2, h3⟩
    · rw [if_neg hα, if_neg fun h => hα (h.iso f.symm)]
  renumber α d d' hr := by
    by_cases hα : IsRigid R 𝒰 Λ α
    · have h1 := (S.weight h hR hF).renumber α d d' hr
      rwa [S.weight_apply h hR hF (Or.inl hα), S.weight_apply h hR hF (Or.inl hα), ← if_pos (c := IsRigid R 𝒰 Λ α) (t := S.count α d') (e := 0) hα, ← if_pos (c := IsRigid R 𝒰 Λ α) (t := S.count α d) (e := 0) hα] at h1
    · rw [if_neg hα, if_neg hα, mul_zero]
  rotate α d d' z o hN hP hz ho hy hr := by
    by_cases hα : IsRigid R 𝒰 Λ α
    · have h1 := (S.weight h hR hF).rotate α d d' z o hN hP hz ho hy hr
      rwa [S.weight_apply h hR hF (Or.inl hα), S.weight_apply h hR hF (Or.inl hα), ← if_pos (c := IsRigid R 𝒰 Λ α) (t := S.count α d') (e := 0) hα, ← if_pos (c := IsRigid R 𝒰 Λ α) (t := S.count α d) (e := 0) hα] at h1
    · rw [if_neg hα, if_neg hα, mul_zero]

theorem rigidCount_apply (hc : ModuliCompact δ) (hN : H.IsNondegenerate) (hp : IndOdd R par bp) {α : Building H 3 (δ.δ 0).δ} (hα : IsRigid R 𝒰 Λ α) (d : Deco bp α) : (S.rigidCount h hn hR hF hc hN hp).σ α d = S.count α d := if_pos hα

theorem rigidCount_zero (hc : ModuliCompact δ) (hN : H.IsNondegenerate) (hp : IndOdd R par bp) {α : Building H 3 (δ.δ 0).δ} (hα : ¬ IsRigid R 𝒰 Λ α) (d : Deco bp α) : (S.rigidCount h hn hR hF hc hN hp).σ α d = 0 := if_neg hα

/-! ## 2. The boundary points -/

include h hR hF in
/-- **A joined building is a boundary point of a solution space of dimension one if and only if the two curves are rigid.** -/
theorem isFace_join_iff (hadd : IndexAdditive R) {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (cv : v.cls.IsConn) (cu : u.cls.IsConn) (M : PMatching v u) (hM : M.dom.Nonempty) :
    IsFace R 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) ↔ IsRigid R 𝒰 Λ v ∧ IsRigid R 𝒰 Λ u := by
  have h1 := h.ind_two_isJoin_iff hR hF hadd (isJoin_join (hk := le_rfl) (hδ := (δ.δ 0).pos) (δ.δ 0).lt hv hu cv cu M)
  have h2 := (isConn_join_iff (hk := le_rfl) (hδ := (δ.δ 0).pos) (δ.δ 0).lt hv hu cv cu M).2 hM
  constructor
  · rintro ⟨⟨h3, h4, -⟩, -, h5⟩
    obtain ⟨h6, h7⟩ := h1.1 ⟨h3, h4⟩
    obtain ⟨h8, h9⟩ := (mark_join hv hu M).1 h5
    exact ⟨⟨h6, cv, h8⟩, h7, cu, h9⟩
  · rintro ⟨h3, h4⟩
    obtain ⟨h5, h6⟩ := h1.2 ⟨h3.1, h4.1⟩
    exact ⟨⟨h5, h6, rfl⟩, h2, (mark_join hv hu M).2 ⟨h3.2.2, h4.2.2⟩⟩

include h hR hF in
/-- **A boundary point is joined from two rigid curves.** -/
theorem exists_isJoin_of_isFace {α : Building H 3 (δ.δ 0).δ} (hα : IsFace R 𝒰 Λ α) : ∃ x : ClOne δ × ClOne δ, IsRigid R 𝒰 Λ x.1.1.out ∧ IsRigid R 𝒰 Λ x.2.1.out ∧ ∃ M : PMatching x.1.1.out x.2.1.out, Nonempty (Building.Iso (joinOut x M) α) := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hα
  obtain ⟨v, u, hj, hv, hu, hv1, hu1⟩ := (h.of_ind_two hR hF h1 h2).2 h3
  obtain ⟨-, hs, p, q, hp, hq, hall, ⟨f⟩, ⟨g⟩⟩ := hj
  obtain ⟨fv⟩ := toCl_eq_iff.1 (toCl_out v.toCl).symm
  obtain ⟨fu⟩ := toCl_eq_iff.1 (toCl_out u.toCl).symm
  have tv := (h.of_ind_one hR hF (hv.iso ⟨fv⟩) (hv1.congr ⟨fv⟩)).1
  have tu := (h.of_ind_one hR hF (hu.iso ⟨fu⟩) (hu1.congr ⟨fu⟩)).1
  have cv : v.toCl.out.cls.IsConn := (isConn_iso (f.trans fv)).2 (cls_pieceBuilding_isConn p)
  have cu : u.toCl.out.cls.IsConn := (isConn_iso (g.trans fu)).2 (cls_pieceBuilding_isConn q)
  obtain ⟨M, ⟨e⟩⟩ := exists_join_iso (hδ' := (δ.δ 0).lt) tv tu (α := α) ⟨h3, hs, p, q, hp, hq, hall, ⟨f.trans fv⟩, ⟨g.trans fu⟩⟩ h4
  obtain ⟨m1, m2⟩ := (mark_join tv tu M).1 ((mark_iso e).1 h5)
  exact ⟨(⟨v.toCl, tv⟩, ⟨u.toCl, tu⟩), ⟨⟨hv.iso ⟨fv⟩, hv1.congr ⟨fv⟩⟩, cv, m1⟩, ⟨⟨hu.iso ⟨fu⟩, hu1.congr ⟨fu⟩⟩, cu, m2⟩, M, ⟨e⟩⟩

include h hn hR hF in
/-- **A class contains finitely many boundary points.** -/
theorem finite_faces (hc : ModuliCompact δ) (hN : H.IsNondegenerate) (a : BClass H) : {z : Cl H 3 (δ.δ 0).δ | z.out.cls = a ∧ IsFace R 𝒰 Λ z.out}.Finite := by
  classical
  by_cases ha : a.IsConn
  swap
  · refine finite_empty.subset fun z hz => ha ?_
    rw [← hz.1]; exact hz.2.2.1
  have ht : ∀ z : Cl H 3 (δ.δ 0).δ, IsRigid R 𝒰 Λ z.out → z.out.data.top = 0 := fun z hz => (h.of_ind_one hR hF hz.1.1 hz.1.2).1
  have h1 := hc.finite_join_support hN {z | IsRigid R 𝒰 Λ z.out} ht (fun z hz => ⟨hz.2.1, h.maxHeight_ne_zero _ hz.1.1.1 hz.1.1.2⟩) (finite_rigid h hn hR) a ha
  have h2 : ∀ x : Cl H 3 (δ.δ 0).δ × Cl H 3 (δ.δ 0).δ, {z : Cl H 3 (δ.δ 0).δ | ∃ (h1 : x.1.out.data.top = 0) (h2 : x.2.out.data.top = 0) (M : PMatching x.1.out x.2.out), z = (join le_rfl (δ.δ 0).pos (δ.δ 0).lt h1 h2 M).toCl}.Finite := fun x => by
    by_cases h3 : x.1.out.data.top = 0 ∧ x.2.out.data.top = 0
    · have := PMatching.finite le_rfl (δ.δ 0).pos (δ.δ 0).lt x.1.out x.2.out
      refine (finite_range fun M : PMatching x.1.out x.2.out => (join le_rfl (δ.δ 0).pos (δ.δ 0).lt h3.1 h3.2 M).toCl).subset ?_
      rintro _ ⟨-, -, M, rfl⟩
      exact ⟨M, rfl⟩
    · exact finite_empty.subset fun z ⟨h4, h5, _⟩ => h3 ⟨h4, h5⟩
  refine (h1.biUnion fun x _ => h2 x).subset fun z hz => ?_
  obtain ⟨x, hv, hu, M, ⟨e⟩⟩ := exists_isJoin_of_isFace h hR hF hz.2
  refine mem_iUnion₂.2 ⟨(x.1.1, x.2.1), ⟨hv, hu, M, ?_⟩, x.1.2, x.2.2, M, ?_⟩
  · exact (cls_iso e le_rfl (δ.δ 0).pos (δ.δ 0).lt).symm.trans hz.1
  · exact ((toCl_out z).symm.trans (toCl_eq_iff.2 ⟨e.symm⟩))

/-! ## 3. The term of a boundary point -/

variable (hN : H.IsNondegenerate) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α)

open Classical in
/-- **The term of a boundary point** `α`: its signed count times the word of its ends, for a decoration of `α`; `0` if `α` is not a boundary point or if an end lies over a bad orbit. -/
def faceTerm (α : Building H 3 (δ.δ 0).δ) : Weyl.W (vars hN par) :=
  if IsFace R 𝒰 Λ α ∧ EndsGood α then S.count α (dec α) • Weyl.word (vars hN par) (goodWord α (dec α).N) (goodWord α (dec α).P) else 0

include h hR hF in
/-- The term does not depend on the decoration. -/
theorem faceTerm_eq {α : Building H 3 (δ.δ 0).δ} (hα : IsFace R 𝒰 Λ α) (hg : EndsGood α) (d : Deco bp α) : S.faceTerm hN dec α = S.count α d • Weyl.word (vars hN par) (goodWord α d.N) (goodWord α d.P) := by
  have h1 := (S.weight h hR hF).smul_word_indep hN hg d (dec α)
  rw [S.weight_apply h hR hF (Or.inr hα), S.weight_apply h hR hF (Or.inr hα)] at h1
  rw [faceTerm, if_pos ⟨hα, hg⟩, h1]

include h hR hF in
/-- **The term at an object over the boundary point.** -/
theorem faceTerm_eq_branchSum {α : Building H 3 (δ.δ 0).δ} (hα : IsFace R 𝒰 Λ α) (hg : EndsGood α) {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} (f : Building.Iso α (T.bld (R.S.A.X.PObj.levelVal 1 x))) (e : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))) :
    S.faceTerm hN dec α = branchSum R Λ (S.sgn x T e) • Weyl.word (vars hN par) (goodWord _ e.N) (goodWord _ e.P) := by
  have h1 : Deco.Along f (e.map f.symm) e := (Deco.Along.map f.symm e).symm
  rw [S.faceTerm_eq h hR hF hN dec hα hg (e.map f.symm), S.count_eq h hF (Or.inr hα) h1, goodWord_congr h1.orbits.1.symm, goodWord_congr h1.orbits.2.symm]

include h hR hF in
theorem faceTerm_iso {α β : Building H 3 (δ.δ 0).δ} (f : Building.Iso α β) : S.faceTerm hN dec α = S.faceTerm hN dec β := by
  have hg : EndsGood β ↔ EndsGood α := by rw [endsGood_iff (dec α), endsGood_iff (dec β), cls_iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt]
  by_cases hα : IsFace R 𝒰 Λ α ∧ EndsGood α
  · have h1 := Deco.Along.map f (dec α)
    rw [S.faceTerm_eq h hR hF hN dec (hα.1.iso f) (hg.2 hα.2) ((dec α).map f), S.faceTerm_eq h hR hF hN dec hα.1 hα.2 (dec α), S.count_iso h hR hF (Or.inr hα.1) h1, goodWord_congr h1.orbits.1, goodWord_congr h1.orbits.2]
  · rw [faceTerm, faceTerm, if_neg hα, if_neg fun h3 => hα ⟨h3.1.iso f.symm, hg.1 h3.2⟩]

include h hR hF in
/-- **The term of a joined building** of two rigid curves `v` (below), `u` (above): `- faceSign` times the product of the signed counts of the curves, times the word of the free ends. -/
theorem faceTerm_join (hadd : IndexAdditive R) {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (rv : IsRigid R 𝒰 Λ v) (ru : IsRigid R 𝒰 Λ u) (M : PMatching v u) (hM : M.dom.Nonempty)
    (hg : EndsGood (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) (d : Deco bp v) (d' : Deco bp u) (hd : Fits M d d') :
    S.faceTerm hN dec (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) = (-1 * faceSign M d d' par * S.count u d' * S.count v d) • joinWord M d d' (vars hN par) := by
  classical
  have hα := (isFace_join_iff h hR hF hadd hv hu rv.2.1 ru.2.1 M hM).2 ⟨rv, ru⟩
  set α := join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M with hαd
  obtain ⟨x, hx⟩ := surjective_g R (buildingClass δ α)
  obtain ⟨x, rfl, -⟩ := h.exists_level hR hF hα.1.1 hx
  obtain ⟨N, φ, hφ⟩ := HasProperEmbedding.exists_emb (E := E) (Q := Q)
  obtain ⟨𝒜⟩ := SFT.Fredholm.exists_ambient J (hφ.linearEquiv_comp (EuclideanSpace.equiv (Fin N) ℝ))
  obtain ⟨𝒥, h𝒥, T, xb, Tb, 𝔤, -, h1, h2, -, -⟩ := h.exists_branch_product hR hF 𝒜 hα.1.1 hx
  obtain ⟨f⟩ := buildingClass_eq.1 (hx.symm.trans (buildingClass_bld T T.mem).symm)
  obtain ⟨bv, bu, fv, fu, e, hne, hall, eN, eP, hs⟩ := S.product hv hu M d d' rv ru hM hd 𝒜 T xb Tb 𝔤 h1 h2 ⟨f⟩
  let Sb : ∀ b, Op R (xb b) → ℚ := update (update (fun _ _ => 0) bv (S.sgn (xb bv) (Tb bv) (d.map fv))) bu (S.sgn (xb bu) (Tb bu) (d'.map fu))
  have hbu : Sb bu = S.sgn (xb bu) (Tb bu) (d'.map fu) := update_self _ _ _
  have hbv : Sb bv = S.sgn (xb bv) (Tb bv) (d.map fv) := (update_of_ne hne _ _).trans (update_self _ _ _)
  have h3 := h.branchSum_mul hR hF h2 h1 hα.1.1 hx hne hall (-1 * faceSign M d d' par) (S.sgn x T e) Sb fun L hL Lb hLb hr => by rw [hbu, hbv]; exact hs L hL Lb hLb hr
  rw [S.faceTerm_eq_branchSum h hR hF hN dec hα hg f e, h3, hbu, hbv, ← S.count_eq h hF (Or.inl rv) (Deco.Along.map fv d), ← S.count_eq h hF (Or.inl ru) (Deco.Along.map fu d')]
  congr 1
  have h4 : ∀ {w : Building H 3 (δ.δ 0).δ} (L : List w.dom.S), goodWord w L = (L.map w.data.orbit).filterMap toGood := fun L => by rw [List.filterMap_map]; rfl
  rw [joinWord, h4 e.N, h4 e.P, eN, eP, List.filterMap_append, List.filterMap_append, ← h4, ← h4, ← h4, ← h4]

/-! ## 4. The boundary identity -/

include h hR hF in
/-- **The sum of the terms of the boundary points of a class is zero.** -/
theorem sum_faceTerm (a : BClass H) (ha : a.IsConn) (g1 : AllGood a.1.2.2.1) (g2 : AllGood a.1.2.2.2) : ∑ᶠ z : {z : Cl H 3 (δ.δ 0).δ // z.out.cls = a ∧ IsFace R 𝒰 Λ z.out}, Building.wt z.1.out • S.faceTerm hN dec z.1.out = 0 := by
  classical
  rcases isEmpty_or_nonempty {z : Cl H 3 (δ.δ 0).δ // z.out.cls = a ∧ IsFace R 𝒰 Λ z.out} with he | ⟨⟨z₀⟩⟩
  · exact finsum_of_isEmpty _
  have hm : a.1.2.1 = 0 := by rw [← z₀.2.1]; exact cls_mark.2 z₀.2.2.2.2
  have hg : ∀ z : {z : Cl H 3 (δ.δ 0).δ // z.out.cls = a ∧ IsFace R 𝒰 Λ z.out}, EndsGood z.1.out := fun z => (endsGood_iff (dec _)).2 (by rw [z.2.1]; exact ⟨g1, g2⟩)
  obtain ⟨LN, hLN⟩ := Quot.exists_rep a.1.2.2.1
  obtain ⟨LP, hLP⟩ := Quot.exists_rep a.1.2.2.2
  choose x T f using fun z : {z : Cl H 3 (δ.δ 0).δ // z.out.cls = a ∧ IsFace R 𝒰 Λ z.out} => h.exists_triv hR hF z.2.2.1.1
  have he : ∀ z, ∃ e : Deco bp ((T z).bld (R.S.A.X.PObj.levelVal 1 (x z))), e.N.map ((T z).bld (R.S.A.X.PObj.levelVal 1 (x z))).data.orbit = LN ∧ e.P.map ((T z).bld (R.S.A.X.PObj.levelVal 1 (x z))).data.orbit = LP := fun z => by
    have h1 : ((T z).bld (R.S.A.X.PObj.levelVal 1 (x z))).cls = a := (cls_iso (f z).some le_rfl (δ.δ 0).pos (δ.δ 0).lt).trans z.2.1
    obtain ⟨d, -, h2, h3⟩ := Deco.exists_order (dec _) (LN := LN) (LP := LP) ((congrArg (fun a : BClass H => a.1.2.2.1) h1).trans hLN.symm) ((congrArg (fun a : BClass H => a.1.2.2.2) h1).trans hLP.symm)
    exact ⟨d, h2, h3⟩
  choose e heN heP using he
  -- all words are the same
  let W : Weyl.W (vars hN par) := Weyl.word (vars hN par) (LN.filterMap toGood) (LP.filterMap toGood)
  have h1 : ∀ z, S.faceTerm hN dec z.1.out = branchSum R Λ (S.sgn (x z) (T z) (e z)) • W := fun z => by
    have h4 : ∀ {w : Building H 3 (δ.δ 0).δ} (L : List w.dom.S), goodWord w L = (L.map w.data.orbit).filterMap toGood := fun L => by rw [List.filterMap_map]; rfl
    rw [S.faceTerm_eq_branchSum h hR hF hN dec z.2.2 (hg z) (f z).some (e z), h4, h4, heN, heP]
  by_cases hodd : OddOnce par a.1.2.2.1 ∧ OddOnce par a.1.2.2.2
  · have h2 := S.stokes a ⟨ha, ⟨g1, hodd.1⟩, g2, hodd.2⟩ hm LN LP x T e fun z => ⟨f z, heN z, heP z⟩
    have h3 : ∀ z : {z : Cl H 3 (δ.δ 0).δ // z.out.cls = a ∧ IsFace R 𝒰 Λ z.out}, Building.wt z.1.out • S.faceTerm hN dec z.1.out = (Building.wt z.1.out * branchSum R Λ (S.sgn (x z) (T z) (e z))) • W := fun z => by rw [h1, smul_smul]
    rw [finsum_congr h3, ← finsum_smul, h2, zero_smul]
  · -- an odd orbit is repeated: the word is zero
    have h2 : W = 0 := by
      by_contra h2
      have h3 := (Weyl.word_ne_zero_iff _ _).1 h2
      have e1 : (LN : Multiset (OrbitsStar H)) = a.1.2.2.1 := hLN
      have e2 : (LP : Multiset (OrbitsStar H)) = a.1.2.2.2 := hLP
      refine hodd ⟨?_, ?_⟩
      · rw [← e1]; exact oddOnce_of_count (e1 ▸ g1) fun g hg => (count_lawful _ _ inferInstance inferInstance _ _).le.trans (h3 g hg).1
      · rw [← e2]; exact oddOnce_of_count (e2 ▸ g2) fun g hg => (count_lawful _ _ inferInstance inferInstance _ _).le.trans (h3 g hg).2
    exact finsum_eq_zero_of_forall_eq_zero fun z => by rw [h1, h2, smul_zero, smul_zero]

/-- **The boundary identity** for the signed counts of the rigid curves. -/
theorem boundaryIdentityAt (hc : ModuliCompact δ) (hp : IndOdd R par bp) (hadd : IndexAdditive R) : BoundaryIdentityAt hN (S.rigidCount h hn hR hF hc hN hp) dec := by
  classical
  have hfs : ∀ a : BClass H, ∀ z : Cl H 3 (δ.δ 0).δ, z ∈ joinClasses δ a → S.faceTerm hN dec z.out ≠ 0 → z.out.cls = a ∧ IsFace R 𝒰 Λ z.out := fun a z hz h1 => ⟨hz.1, (by_contra fun h2 => h1 (if_neg h2) : IsFace R 𝒰 Λ z.out ∧ EndsGood z.out).1⟩
  refine boundaryIdentityAt_of_sum dec (S.faceTerm hN dec) (fun α β ⟨f⟩ => S.faceTerm_iso h hR hF hN dec f) (fun x cv cu M hM g1 g2 => ?_) (fun a _ _ _ => (finite_faces h hn hR hF hc hN a).subset fun z hz => hfs a z hz.1 hz.2) fun a ha g1 g2 => ?_
  · by_cases hr : IsRigid R 𝒰 Λ x.1.1.out ∧ IsRigid R 𝒰 Λ x.2.1.out
    · rw [S.rigidCount_apply h hn hR hF hc hN hp hr.1, S.rigidCount_apply h hn hR hF hc hN hp hr.2]
      exact S.faceTerm_join h hR hF hN dec hadd x.1.2 x.2.2 hr.1 hr.2 M hM ((endsGood_iff (dec _)).2 ⟨g1, g2⟩) _ _ (RigidCount.fits_fitTo _ _ M)
    · have h1 : S.faceTerm hN dec (joinOut x M) = 0 := if_neg fun h2 => hr ((isFace_join_iff h hR hF hadd x.1.2 x.2.2 cv cu M hM).1 h2.1)
      rw [h1]
      rcases not_and_or.1 hr with h2 | h2
      · rw [S.rigidCount_zero h hn hR hF hc hN hp h2, mul_zero, zero_smul]
      · rw [S.rigidCount_zero h hn hR hF hc hN hp h2, mul_zero, zero_mul, zero_smul]
  · rw [← S.sum_faceTerm h hR hF hN dec a ha g1 g2, finsum_subtype_eq_finsum_cond (fun z : Cl H 3 (δ.δ 0).δ => z.out.cls = a ∧ IsFace R 𝒰 Λ z.out) (f := fun z => Building.wt z.out • S.faceTerm hN dec z.out)]
    refine finsum_mem_inter_support_eq' _ (joinClasses δ a) {z | z.out.cls = a ∧ IsFace R 𝒰 Λ z.out} fun z hz => ⟨fun h1 => hfs a z h1 fun h2 => hz ?_, fun h1 => ⟨h1.1, ?_⟩⟩
    · change _ • _ = _
      rw [h2, smul_zero]
    · obtain ⟨x, hv, hu, M, ⟨e⟩⟩ := exists_isJoin_of_isFace h hR hF h1.2
      exact ⟨x, hv.2.1, hu.2.1, (isJoin_join (hk := le_rfl) (hδ := (δ.δ 0).pos) (δ.δ 0).lt x.1.2 x.2.2 hv.2.1 hu.2.1 M).iso e⟩

/-- **`H H = 0`** for the Hamiltonian of a consistent perturbation. The Hamiltonian does not depend on the decorations `dec`. -/
theorem hamiltonian_mul_self (hc : ModuliCompact δ) (hp : IndOdd R par bp) (hadd : IndexAdditive R) : (S.rigidCount h hn hR hF hc hN hp).hamiltonian hN dec * (S.rigidCount h hn hR hF hc hN hp).hamiltonian hN dec = 0 :=
  RigidCount.hamiltonian_mul_self_of_at (S.boundaryIdentityAt h hn hR hF hN dec hc hp hadd) dec

/-- **`D = [H, ·]` is a differential.** -/
theorem D_D (hc : ModuliCompact δ) (hp : IndOdd R par bp) (hadd : IndexAdditive R) (f : Weyl.W (vars hN par)) :
    Weyl.W.D ((S.rigidCount h hn hR hF hc hN hp).hamiltonian hN dec) (Weyl.W.D ((S.rigidCount h hn hR hF hc hN hp).hamiltonian hN dec) f) = 0 :=
  RigidCount.D_D_of_at (S.boundaryIdentityAt h hn hR hF hN dec hc hp hadd) dec f

end OrientationSigns

end SFT
