import SFT.Building.StandardCylinders
import SFT.Perturbation.InductionClasses

/-!
# The connected buildings of height two with one piece on each floor

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.6 and §2.2: the boundary of a one-dimensional moduli space of connected curves consists of the pairs of rigid curves, one above the other, joined at a non-empty
part of their ends and continued by trivial cylinders. Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 3.4.

* **`Building.IsJoin v u α`**: `α` has two floors, its trivial cylinders are standard, and it has exactly two pieces which are not trivial cylinders: `v` on the lower floor and `u` on the upper floor.
* **`Building.isJoin_join`**, **`Building.isConn_join_iff`**: `join M` is of this kind, and it is connected if and only if `M` is not empty.
* **`Building.exists_join_iso`**: every connected building of this kind is isomorphic to `join M` for a partial matching `M`.
* **`Building.sum_isJoin`**: the sum over the isomorphism classes of these buildings, weighted by `1 / #Aut`, is `1 / (#Aut v #Aut u)` times the sum over the non-empty partial matchings.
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
  {k : ℕ} {δ : OrbitsStar H → ℝ}

open CylEnd NodedSurface

/-! ## 1. Connected parts -/

/-- **A connected part of one floor is a piece.** -/
theorem BuildingData.Agree.piece_eq_range {X Y : NodedSurface} {ι : Y.S → X.S} {C : BuildingData H Y} {B : BuildingData H X} {s : ℕ} (h : BuildingData.Agree ι C B s) (hC : C.IsFlat) (hc : ∀ y y', Y.pieceOf y = Y.pieceOf y') (y₀ : Y.S) :
    {x | B.inner.pieceOf x = B.inner.pieceOf (ι y₀)} = range ι := by
  refine Subset.antisymm (fun x hx => ?_) ?_
  · exact NodedSurface.mem_of_pieceOf_eq (X := B.inner) h.emb.isClopen_range (fun a b hab => by
      rintro ⟨a, rfl⟩
      exact h.node_mem a b (BuildingData.mem_inner_nodes.1 hab)) (Eq.symm hx) ⟨y₀, rfl⟩
  · rintro _ ⟨y, rfl⟩
    refine NodedSurface.mem_of_pieceOf_eq (X := Y) ((B.inner.isClopen_piece (B.inner.pieceOf (ι y₀))).preimage h.emb.continuous) (fun a b hab ha => ?_) (hc y₀ y) rfl
    have h1 : B.IsNode (ι a) (ι b) := (h.isNode_iff _ _).2 ⟨hab, by rw [hC.floor, hC.floor]⟩
    exact (B.inner.pieceOf_eq (BuildingData.mem_inner_nodes.2 h1)).symm.trans ha

/-- The points of a connected part lie in one piece of the whole surface. -/
theorem BuildingData.Agree.pieceOf_eq {X Y : NodedSurface} {ι : Y.S → X.S} {C : BuildingData H Y} {B : BuildingData H X} {s : ℕ} (h : BuildingData.Agree ι C B s) (hc : ∀ y y', Y.pieceOf y = Y.pieceOf y') (y y' : Y.S) :
    X.pieceOf (ι y) = X.pieceOf (ι y') :=
  NodedSurface.mem_of_pieceOf_eq (X := Y) (U := ι ⁻¹' (X.pieceOf ⁻¹' {X.pieceOf (ι y')})) ((X.isClopen_piece _).preimage h.emb.continuous) (fun a b hab ha => (X.pieceOf_eq ((h.nodes a b).2 hab)).symm.trans ha) (hc y' y) rfl

theorem pieceOf_Sp (y y' : CylEnd.Sp.S) : CylEnd.Sp.pieceOf y = CylEnd.Sp.pieceOf y' := by
  have := Building.connected_Sp
  have h1 : IsClopen (CylEnd.Sp.pieceOf ⁻¹' {CylEnd.Sp.pieceOf y'}) := CylEnd.Sp.isClopen_piece _
  exact (Set.ext_iff.1 (h1.eq_univ ⟨y', rfl⟩) y).2 (mem_univ y)

namespace Building

theorem isConn_iff {α : Building H k δ} : α.cls.IsConn ↔ ∀ x y, α.dom.pieceOf x = α.dom.pieceOf y := by
  refine ⟨fun h => pieceOf_eq_of_isConn h, fun h => ?_⟩
  obtain ⟨x₀, -, -⟩ := α.isBuilding.nontrivial 0 (Nat.zero_le _)
  exact isConn_of_pieceOf_eq α x₀ fun x => h x x₀

/-- A connected building of height one has no trivial cylinders. -/
theorem not_isTrivialCyl_of_conn {v : Building H k δ} (hv : v.data.top = 0) (hc : v.cls.IsConn) (x : v.dom.S) : ¬ v.data.IsTrivialCyl x := by
  obtain ⟨x₀, -, hx₀⟩ := v.isBuilding.nontrivial 0 (Nat.zero_le _)
  have h1 := (BuildingData.Agree.refl v.data).piece_eq_range (v.isBuilding.isFlat hv) (isConn_iff.1 hc) x₀
  have h2 : v.data.inner.pieceOf x = v.data.inner.pieceOf x₀ := (Set.ext_iff.1 h1 x).2 ⟨x, rfl⟩
  exact fun h => hx₀ ((v.isBuilding.isTrivialCyl_iff_of_pieceOf h2).1 h)

variable [T2Space Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o)

/-- **`α` has two floors, its trivial cylinders are standard, and its pieces which are not trivial cylinders are `v` on the lower and `u` on the upper floor.** -/
def IsJoin (v u α : Building H k δ) : Prop :=
  α.data.top = 1 ∧ StdCyl α ∧ ∃ p q : α.floorPieces, pieceFloor p = 0 ∧ pieceFloor q = 1 ∧ (∀ r, r = p ∨ r = q) ∧ Nonempty (Iso (pieceBuilding hk hδ p) v) ∧ Nonempty (Iso (pieceBuilding hk hδ q) u)

variable {hk hδ} {v u : Building H k δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {S S' : Type} [Finite S] [Finite S'] {P : S → orbits H} {P' : S' → orbits H}
  {N : Matching (plus P hk hδ hv) (plus P' hk hδ hu)} {M : PMatching v u}

/-! ## 2. The stacked buildings -/

/-- The parts of the stacked building. -/
theorem agree_lowOld (N : Matching (plus P hk hδ hv) (plus P' hk hδ hu)) : BuildingData.Agree (fun y => N.low (old P hk hδ hv y)) v.data (stack hk hδ N).data 0 := N.agree_low.comp (agree_old P hk hδ hv)

theorem agree_uppOld (N : Matching (plus P hk hδ hv) (plus P' hk hδ hu)) : BuildingData.Agree (fun y => N.upp (old P' hk hδ hu y)) u.data (stack hk hδ N).data 1 := N.agree_upp.comp (agree_old P' hk hδ hu)

theorem agree_lowCyl (N : Matching (plus P hk hδ hv) (plus P' hk hδ hu)) (s : S) : BuildingData.Agree (fun y => N.low (cyl P hk hδ hv s y)) (cylD (P s)) (stack hk hδ N).data 0 := N.agree_low.comp (agree_cyl P hk hδ hv s)

theorem agree_uppCyl (N : Matching (plus P hk hδ hv) (plus P' hk hδ hu)) (s : S') : BuildingData.Agree (fun y => N.upp (cyl P' hk hδ hu s y)) (cylD (P' s)) (stack hk hδ N).data 1 := N.agree_upp.comp (agree_cyl P' hk hδ hu s)

/-- A nodal pair with one point in the lower and one in the upper floor. -/
theorem node_cross {x : (plus P hk hδ hv).dom.S} {y : (plus P' hk hδ hu).dom.S} (h : s(N.low x, N.upp y) ∈ (stack hk hδ N).dom.nodes) : ∃ z, x = z.1 ∧ y = (N.e z).1 := N.mem_nodes_cross.1 h

theorem node_e (z : (plus P hk hδ hv).data.pos) : s(N.low z.1, N.upp (N.e z).1) ∈ (stack hk hδ N).dom.nodes := N.mem_nodes_cross.2 ⟨z, rfl, rfl⟩

/-- A set which contains with a point its partners is everything, if the surface is connected. -/
theorem eq_univ_of_nodes {X : NodedSurface} (hc : ∀ x y, X.pieceOf x = X.pieceOf y) {U : Set X.S} (hU : IsClopen U) (hne : U.Nonempty) (h : ∀ x y, s(x, y) ∈ X.nodes → x ∈ U → y ∈ U) : U = univ := by
  obtain ⟨x, hx⟩ := hne
  exact eq_univ_of_forall fun y => NodedSurface.mem_of_pieceOf_eq hU h (hc x y) hx

/-- **In a connected building no cylinder of the lower floor is joined to a cylinder of the upper floor.** -/
theorem exists_old_of_conn (hc : ∀ x y, (stack hk hδ N).dom.pieceOf x = (stack hk hδ N).dom.pieceOf y) (s : S) : ∃ y, N.e (cylP s) = oldN y := by
  rcases neg_cases (N.e (cylP s)) with h | ⟨s', hs⟩
  · exact h
  exfalso
  let U : Set (stack hk hδ N).dom.S := range (fun y => N.low (cyl P hk hδ hv s y)) ∪ range fun y => N.upp (cyl P' hk hδ hu s' y)
  have hU : IsClopen U := (agree_lowCyl N s).emb.isClopen_range.union (agree_uppCyl N s').emb.isClopen_range
  have h1 : U = univ := by
    refine eq_univ_of_nodes hc hU ⟨_, Or.inl ⟨p0, rfl⟩⟩ fun x x' hxx hx => ?_
    rcases hx with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rcases N.cases x' with ⟨y', rfl⟩ | ⟨y', rfl⟩
      · exact (not_node_cyl hk hδ hv P (N.mem_nodes_low.1 hxx)).elim
      · obtain ⟨z, h2, rfl⟩ := node_cross hxx
        have h3 : z = cylP s := by
          have h4 : cyl P hk hδ hv s y ∈ (plus P hk hδ hv).data.pos := h2 ▸ z.2
          exact Subtype.ext (h2.symm.trans (congrArg _ ((mem_pos_cyl s y).1 h4)))
        rw [h3, hs]
        exact Or.inr ⟨pI, rfl⟩
    · rcases N.cases x' with ⟨y', rfl⟩ | ⟨y', rfl⟩
      · obtain ⟨z, rfl, h2⟩ := node_cross (N := N) (x := y') (y := cyl P' hk hδ hu s' y) (by rw [Sym2.eq_swap]; exact hxx)
        have h3 : N.e z = cylN s' := by
          have h4 : cyl P' hk hδ hu s' y ∈ (plus P' hk hδ hu).data.neg := h2 ▸ (N.e z).2
          exact Subtype.ext (h2.symm.trans (congrArg _ ((mem_neg_cyl s' y).1 h4)))
        rw [N.e.injective (h3.trans hs.symm)]
        exact Or.inl ⟨p0, rfl⟩
      · exact (not_node_cyl hk hδ hu P' (N.mem_nodes_upp.1 hxx)).elim
  obtain ⟨x₀, -, -⟩ := v.isBuilding.nontrivial 0 (Nat.zero_le _)
  rcases (Set.ext_iff.1 h1 (N.low (old P hk hδ hv x₀))).2 (mem_univ _) with ⟨y, h2⟩ | ⟨y, h2⟩
  · exact old_ne_cyl _ _ _ (N.low_injective h2).symm
  · exact N.low_ne_upp _ _ h2.symm

/-- The partial matching of `v` and `u` which belongs to `N`. -/
theorem exists_isCore_of_old (h : ∀ s, ∃ y, N.e (cylP s) = oldN y) : ∃ M : PMatching v u, IsCore N M := by
  let D : Set v.data.pos := {z | ∃ y, N.e (oldP z) = oldN y}
  have hD : ∀ z : D, ∃ y, N.e (oldP z.1) = oldN y := fun z => z.2
  choose e he using hD
  have hinj : Injective e := fun z z' hz => Subtype.ext (oldP_inj (N.e.injective ((he z).trans ((congrArg oldN hz).trans (he z').symm))))
  refine ⟨⟨D, ⟨e, hinj⟩, fun z => ?_, fun z => N.angle (oldP z.1), fun z => ?_, fun z w hw => ?_⟩, he, h, fun z hz => ?_, fun z => rfl⟩
  · have h1 := N.orbit (oldP z.1)
    rw [he] at h1; exact h1
  · obtain ⟨x, y, hx, hy, h1⟩ := N.isAngle (oldP z.1)
    refine ⟨x, y, hx, hy, h1.trans ?_⟩
    rw [he]
    exact crossAngle_of_emb (agree_old P hk hδ hv).emb (agree_old P' hk hδ hu).emb tm_old tm_old z.1.1 (e z).1 x y
  · obtain ⟨q, h1, h2⟩ := N.lim (oldP z.1) w hw
    rw [he] at h2
    refine ⟨q, (agree_old P hk hδ hv).isDirLimit_iff.2 ?_, (agree_old P' hk hδ hu).isDirLimit_iff.2 ?_⟩
    · rw [tm_old]; exact h1
    · rw [tm_old]; exact h2
  · rcases neg_cases (N.e (oldP z)) with h1 | h1
    · exact (hz h1).elim
    · exact h1

/-- **The stacked building is connected if and only if the partial matching is not empty.** -/
theorem conn_stack_iff (cv : ∀ x y, v.dom.pieceOf x = v.dom.pieceOf y) (cu : ∀ x y, u.dom.pieceOf x = u.dom.pieceOf y) (hM : IsCore N M) :
    (∀ x y, (stack hk hδ N).dom.pieceOf x = (stack hk hδ N).dom.pieceOf y) ↔ M.dom.Nonempty := by
  constructor
  · intro hc
    by_contra hne
    have hz : ∀ z, z ∉ M.dom := fun z hz => hne ⟨z, hz⟩
    let U : Set (stack hk hδ N).dom.S := range (fun y => N.low (old P hk hδ hv y)) ∪ ⋃ s, range fun y => N.upp (cyl P' hk hδ hu s y)
    have hU : IsClopen U := (agree_lowOld N).emb.isClopen_range.union (isClopen_iUnion_of_finite fun s => (agree_uppCyl N s).emb.isClopen_range)
    obtain ⟨x₀, -, -⟩ := v.isBuilding.nontrivial 0 (Nat.zero_le _)
    obtain ⟨y₀, -, -⟩ := u.isBuilding.nontrivial 0 (Nat.zero_le _)
    have h1 : U = univ := by
      refine eq_univ_of_nodes hc hU ⟨_, Or.inl ⟨x₀, rfl⟩⟩ fun x x' hxx hx => ?_
      rcases hx with ⟨y, rfl⟩ | hx
      · rcases N.cases x' with ⟨y', rfl⟩ | ⟨y', rfl⟩
        · obtain ⟨w, rfl⟩ := (agree_old P hk hδ hv).node_mem y y' ⟨N.mem_nodes_low.1 hxx, rfl⟩
          exact Or.inl ⟨w, rfl⟩
        · obtain ⟨z, h2, rfl⟩ := node_cross hxx
          have h4 : old P hk hδ hv y ∈ (plus P hk hδ hv).data.pos := h2 ▸ z.2
          obtain rfl : z = oldP ⟨y, h4⟩ := Subtype.ext h2.symm
          obtain ⟨s, hs⟩ := hM.e_free _ (hz ⟨y, h4⟩)
          rw [hs]
          exact Or.inr (mem_iUnion.2 ⟨s, pI, rfl⟩)
      · obtain ⟨s, y, rfl⟩ := mem_iUnion.1 hx
        rcases N.cases x' with ⟨y', rfl⟩ | ⟨y', rfl⟩
        · obtain ⟨z, rfl, h2⟩ := node_cross (N := N) (x := y') (y := cyl P' hk hδ hu s y) (by rw [Sym2.eq_swap]; exact hxx)
          have h3 : N.e z = cylN s := by
            have h4 : cyl P' hk hδ hu s y ∈ (plus P' hk hδ hu).data.neg := h2 ▸ (N.e z).2
            exact Subtype.ext (h2.symm.trans (congrArg _ ((mem_neg_cyl s y).1 h4)))
          obtain ⟨w, hw⟩ := hM.exists_oldP s
          rw [N.e.injective (h3.trans hw.symm)]
          exact Or.inl ⟨w.1, rfl⟩
        · exact (not_node_cyl hk hδ hu P' (N.mem_nodes_upp.1 hxx)).elim
    rcases (Set.ext_iff.1 h1 (N.upp (old P' hk hδ hu y₀))).2 (mem_univ _) with ⟨y, h2⟩ | h2
    · exact N.low_ne_upp _ _ h2
    · obtain ⟨s, y, h2⟩ := mem_iUnion.1 h2
      exact old_ne_cyl _ _ _ (N.upp_injective h2).symm
  · rintro ⟨z₀, hz₀⟩
    let X := (stack hk hδ N).dom
    have a1 : ∀ y y', X.pieceOf (N.low (old P hk hδ hv y)) = X.pieceOf (N.low (old P hk hδ hv y')) := (agree_lowOld N).pieceOf_eq cv
    have a2 : ∀ y y', X.pieceOf (N.upp (old P' hk hδ hu y)) = X.pieceOf (N.upp (old P' hk hδ hu y')) := (agree_uppOld N).pieceOf_eq cu
    have a3 : ∀ y y', X.pieceOf (N.low (old P hk hδ hv y)) = X.pieceOf (N.upp (old P' hk hδ hu y')) := fun y y' => by
      have h1 := node_e (N := N) (oldP z₀)
      rw [hM.e_old ⟨z₀, hz₀⟩] at h1
      exact (a1 y z₀.1).trans ((X.pieceOf_eq h1).trans (a2 _ y'))
    have key : ∀ x, X.pieceOf x = X.pieceOf (N.low (old P hk hδ hv z₀.1)) := fun x => by
      rcases N.cases x with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rcases plus_cases x with ⟨y, rfl⟩ | ⟨s, y, rfl⟩
      · exact a1 _ _
      · obtain ⟨y', hy'⟩ := hM.e_cyl s
        have h1 := node_e (N := N) (cylP s)
        rw [hy'] at h1
        exact ((agree_lowCyl N s).pieceOf_eq pieceOf_Sp y p0).trans ((X.pieceOf_eq h1).trans (a3 _ _).symm)
      · exact (a3 _ _).symm
      · obtain ⟨z, hz⟩ := hM.exists_oldP s
        have h1 := node_e (N := N) (oldP z)
        rw [hz] at h1
        exact ((agree_uppCyl N s).pieceOf_eq pieceOf_Sp y pI).trans ((X.pieceOf_eq h1).symm.trans (a1 _ _))
    exact fun x y => (key x).trans (key y).symm

/-- The piece which belongs to a connected part of height one. -/
theorem exists_piece_of_agree {α w : Building H k δ} {ι : w.dom.S → α.dom.S} {s : ℕ} (hA : BuildingData.Agree ι w.data α.data s) (hw : w.data.top = 0) (cw : ∀ x y, w.dom.pieceOf x = w.dom.pieceOf y) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) :
    ∃ p : α.floorPieces, pieceFloor p = s ∧ pieceSet p = range ι ∧ Nonempty (Iso (pieceBuilding hk hδ p) w) := by
  obtain ⟨x₀, -, hx₀⟩ := w.isBuilding.nontrivial 0 (Nat.zero_le _)
  have hf := w.isBuilding.isFlat hw
  obtain ⟨p, hp⟩ := exists_pieceSet (α := α) (x := ι x₀) fun h => hx₀ ((hA.isTrivialCyl_iff α.isBuilding.floor_node x₀).2 h)
  have h1 : pieceSet p = range ι := by
    rw [← hA.piece_eq_range hf cw x₀]
    ext x
    exact ⟨fun h => Eq.trans h (Eq.symm hp), fun h => Eq.trans h hp⟩
  have h2 : pieceFloor p = s := by rw [← floor_of_mem_pieceSet hp, hA.floor, hf.floor, zero_add]
  refine ⟨p, h2, h1, ⟨isoOfAgree (isPart_pieceSet p).agree (h2.symm ▸ hA) (Iso.refl α) ?_⟩⟩
  rw [image_univ]
  exact (α.dom.range_incl (isPart_pieceSet p).clopen).trans h1

variable (hδ' : ∀ o, δ o < 2 * Real.pi)

/-- **The joined buildings are of this kind.** -/
theorem isJoin_stack (hv : v.data.top = 0) (hu : u.data.top = 0) (cv : v.cls.IsConn) (cu : u.cls.IsConn) (N : Matching (plus P hk hδ hv) (plus P' hk hδ hu)) : IsJoin hk hδ v u (stack hk hδ N) := by
  have nv := not_isTrivialCyl_of_conn hv cv
  have nu := not_isTrivialCyl_of_conn hu cu
  obtain ⟨p, p1, p2, p3⟩ := exists_piece_of_agree (α := stack hk hδ N) (agree_lowOld N) hv (isConn_iff.1 cv) hk hδ
  obtain ⟨q, q1, q2, q3⟩ := exists_piece_of_agree (α := stack hk hδ N) (agree_uppOld N) hu (isConn_iff.1 cu) hk hδ
  refine ⟨rfl, (stdCyl_plus nv).stack (stdCyl_plus nu) N, p, q, p1, q1, fun r => ?_, p3, q3⟩
  have key : ∀ r', pieceBase r ∈ pieceSet r' → r = r' := fun r' h => by
    by_contra hne
    exact disjoint_left.1 (pieceSet_disjoint hne) (show _ ∈ pieceSet r from rfl) h
  have h1 := pieceBase_not r
  rcases N.cases (pieceBase r) with ⟨x, hx⟩ | ⟨x, hx⟩ <;> rcases plus_cases x with ⟨y, rfl⟩ | ⟨s, y, rfl⟩
  · exact Or.inl (key p (p2 ▸ ⟨y, hx.symm⟩))
  · rw [hx] at h1
    exact (h1 ((N.agree_low.isTrivialCyl_iff N.floor_node _).1 (isTrivialCyl_cyl' s y))).elim
  · exact Or.inr (key q (q2 ▸ ⟨y, hx.symm⟩))
  · rw [hx] at h1
    exact (h1 ((N.agree_upp.isTrivialCyl_iff N.floor_node _).1 (isTrivialCyl_cyl' s y))).elim

theorem isJoin_join (hv : v.data.top = 0) (hu : u.data.top = 0) (cv : v.cls.IsConn) (cu : u.cls.IsConn) (M : PMatching v u) : IsJoin hk hδ v u (join hk hδ hδ' hv hu M) := isJoin_stack hv hu cv cu _

/-- **`join M` is connected if and only if `M` is not empty.** -/
theorem isConn_join_iff (hv : v.data.top = 0) (hu : u.data.top = 0) (cv : v.cls.IsConn) (cu : u.cls.IsConn) (M : PMatching v u) : (join hk hδ hδ' hv hu M).cls.IsConn ↔ M.dom.Nonempty :=
  isConn_iff.trans (conn_stack_iff (isConn_iff.1 cv) (isConn_iff.1 cu) (isCore_coreOf hk hδ hδ' hv hu M))

/-! ## 3. Every connected building of this kind is a joined building -/

include hδ' in
/-- One floor of `α`. -/
theorem exists_plusIso_floor {α β w : Building H k δ} (hs : StdCyl α) {κ : β.dom.S → α.dom.S} {s : ℕ} (hκ : BuildingData.Agree κ β.data α.data s) (hβ : β.data.top = 0) (hr : ∀ x, x ∈ range κ ↔ α.data.floor x = s) {p : α.floorPieces} (hp : pieceFloor p = s)
    (hp' : ∀ r : α.floorPieces, pieceFloor r = s → r = p) (f : Iso (pieceBuilding hk hδ p) w) (hw : w.data.top = 0) : ∃ (S : Type) (_ : Finite S) (P : S → orbits H), Nonempty (Iso β (plus P hk hδ hw)) := by
  have hpt : (pieceBuilding hk hδ p).data.top = 0 := top_pieceBuilding hk hδ p
  have hA := (isPart_pieceSet p).agree
  let ι := α.dom.incl (isPart_pieceSet p).clopen
  have hι : range ι = pieceSet p := α.dom.range_incl _
  have h1 : ∀ y, ∃ x, κ x = ι y := fun y => (hr _).2 ((floor_of_mem_pieceSet (c := p) (hι ▸ ⟨y, rfl⟩ : ι y ∈ pieceSet p)).trans hp)
  choose σ hσ using h1
  have hB : BuildingData.Agree σ (pieceBuilding hk hδ p).data β.data 0 := hκ.factor hA hσ (β.isBuilding.isFlat hβ) ((pieceBuilding hk hδ p).isBuilding.isFlat hpt)
  obtain ⟨S, hS, P, F, -⟩ := exists_plusIso hk hδ hβ (hs.part hκ) hpt hB fun x => by
    rw [hκ.isTrivialCyl_iff α.isBuilding.floor_node]
    constructor
    · rintro ⟨y, rfl⟩
      rw [show κ ((σ y : β.dom.S)) = ι y from hσ y]
      exact not_isTrivialCyl_of_mem_pieceSet (c := p) (hι ▸ ⟨y, rfl⟩ : ι y ∈ pieceSet p)
    · intro hx
      obtain ⟨r, h2⟩ := exists_pieceSet hx
      obtain rfl := hp' r ((floor_of_mem_pieceSet h2).symm.trans ((hr _).1 ⟨x, rfl⟩))
      rw [← hι] at h2
      obtain ⟨y, hy⟩ := h2
      exact ⟨y, hκ.emb.injective ((hσ y).trans hy)⟩
  exact ⟨S, hS, P, ⟨F.symm.trans (plusMap hk hδ hpt hw f (Equiv.refl S) (fun _ => rfl) (fun _ => 0) fun _ => by rw [AddCircle.coe_zero, smul_zero])⟩⟩

include hδ' in
/-- **Every connected building of height two with the pieces `v` below and `u` above is a joined building.** -/
theorem exists_join_iso (hv : v.data.top = 0) (hu : u.data.top = 0) {α : Building H k δ} (h : IsJoin hk hδ v u α) (hc : α.cls.IsConn) : ∃ M : PMatching v u, Nonempty (Iso (join hk hδ hδ' hv hu M) α) := by
  obtain ⟨ht, hs, p, q, hp, hq, hpq, ⟨f⟩, ⟨g⟩⟩ := h
  let γ : WithIface H k δ 0 := ⟨α, by omega⟩
  have hfl : ∀ x, α.data.floor x = 0 ∨ α.data.floor x = 1 := fun x => by have := α.isBuilding.floor_le x; omega
  obtain ⟨S, hS, P, ⟨F⟩⟩ := exists_plusIso_floor hδ' hs (agree_inL hk hδ γ) rfl (fun x => ⟨fun ⟨y, hy⟩ => hy ▸ Nat.le_zero.1 (floor_inL hk hδ γ y), fun h => exists_inL hk hδ γ h.le⟩) hp
    (fun r hr => (hpq r).resolve_right fun h => by rw [h, hq] at hr; omega) f hv
  obtain ⟨S', hS', P', ⟨G⟩⟩ := exists_plusIso_floor hδ' hs (agree_inU hk hδ γ) (by rw [top_upper]; change α.data.top - 1 = 0; omega) (fun x => ⟨fun ⟨y, hy⟩ => by
      have h1 : 0 < α.data.floor x := hy ▸ floor_inU hk hδ γ y
      rcases hfl x with h2 | h2 <;> omega, fun h => exists_inU hk hδ γ (by change 0 < α.data.floor x; omega)⟩) hq
    (fun r hr => (hpq r).resolve_left fun h => by rw [h, hp] at hr; omega) g hu
  let N := (cutMatching hk hδ γ).map hk hδ hδ' F G
  have e1 : Iso (stack hk hδ N) α := (stackMap (Matching.isMap_map hk hδ hδ' F G (cutMatching hk hδ γ)) hk hδ).symm.trans (stackCutIso hk hδ γ)
  have hc' : (stack hk hδ N).cls.IsConn := by rw [← cls_iso e1 hk hδ hδ']; exact hc
  obtain ⟨M, hM⟩ := exists_isCore_of_old (exists_old_of_conn (isConn_iff.1 hc'))
  have hr : IsPMap (Iso.refl v) (Iso.refl u) M M := by
    refine ⟨fun z => Iff.rfl, fun z h h' => rfl, fun z h h' => ?_⟩
    have hd : ∀ (X : NodedSurface) (x : X.S), ⇑((NodedSurface.Iso.refl X).D x) = id := fun X x => congrArg DFunLike.coe (mfderiv_id (I := 𝓘(ℝ, E2)) (M := X.S) (x := x))
    change M.angle ⟨z, h⟩ = Prod.map ⇑((NodedSurface.Iso.refl _).D z.1) ⇑((NodedSurface.Iso.refl _).D (M.e ⟨z, h⟩).1) '' M.angle ⟨z, h⟩
    rw [hd, hd, Prod.map_id, image_id]
  obtain ⟨F', G', h1, -, -⟩ := exists_isMap_of_core hδ' (isCore_coreOf hk hδ hδ' hv hu M) hM hr
  exact ⟨M, ⟨(stackMap h1 hk hδ).trans e1⟩⟩

/-! ## 4. The sum -/

include hδ' in
/-- **The connected buildings of height two with the pieces `v` and `u`**: for each function `F` which is constant on the isomorphism classes, `∑_{[α]} F(α) / #Aut α = 1 / (#Aut v #Aut u) ∑_M F(join M)`. The sum on the left runs over the
isomorphism classes of the connected buildings with `v` below, `u` above and trivial cylinders, the sum on the right over the non-empty partial matchings of the positive punctures of `v` and the negative punctures of `u` with matching angles. -/
theorem sum_isJoin (hv : v.data.top = 0) (hu : u.data.top = 0) (cv : v.cls.IsConn) (cu : u.cls.IsConn) {V : Type*} [AddCommGroup V] [Module ℚ V] (F : Building H k δ → V) (hF : ∀ γ γ', Nonempty (Iso γ γ') → F γ = F γ') :
    ∑ᶠ z ∈ {z : Cl H k δ | ∃ α, α.toCl = z ∧ IsJoin hk hδ v u α ∧ α.cls.IsConn}, wt z.out • F z.out = (wt v * wt u) • ∑ᶠ M ∈ {M : PMatching v u | M.dom.Nonempty}, F (join hk hδ hδ' hv hu M) := by
  classical
  have hci : ∀ {γ γ' : Building H k δ}, Nonempty (Iso γ γ') → (γ.cls.IsConn ↔ γ'.cls.IsConn) := fun ⟨f⟩ => by rw [cls_iso f hk hδ hδ']
  let F' : Building H k δ → V := fun γ => if γ.cls.IsConn then F γ else 0
  have h1 := sum_join hk hδ hδ' hv hu (not_isTrivialCyl_of_conn hv cv) (not_isTrivialCyl_of_conn hu cu) F' fun γ γ' h => if_congr (hci h) (hF γ γ' h) rfl
  have h2 : ∑ᶠ M, F' (join hk hδ hδ' hv hu M) = ∑ᶠ M ∈ {M : PMatching v u | M.dom.Nonempty}, F (join hk hδ hδ' hv hu M) := by
    refine finsum_congr fun M => ?_
    rw [finsum_eq_if]
    exact if_congr (isConn_join_iff hδ' hv hu cv cu M) rfl rfl
  rw [← h2, ← h1]
  refine finsum_congr fun z => ?_
  rw [finsum_eq_if, finsum_eq_if]
  have hz : z.out.toCl = z := toCl_out z
  by_cases hc : z.out.cls.IsConn
  · refine if_congr ⟨?_, ?_⟩ (by rw [show F' z.out = F z.out from if_pos hc]) rfl
    · rintro ⟨α, rfl, h3, h4⟩
      obtain ⟨M, ⟨f⟩⟩ := exists_join_iso hδ' hv hu h3 h4
      exact ⟨M, toCl_eq_iff.2 ⟨f⟩⟩
    · rintro ⟨M, hM⟩
      refine ⟨_, hM, isJoin_join hδ' hv hu cv cu M, (hci (toCl_eq_iff.1 (hz.trans hM.symm))).1 hc⟩
  · rw [show F' z.out = 0 from if_neg hc, smul_zero, ite_self]
    refine if_neg ?_
    rintro ⟨α, h3, -, h4⟩
    exact hc ((hci (toCl_eq_iff.1 (h3.trans hz.symm))).1 h4)

end Building

end SFT
