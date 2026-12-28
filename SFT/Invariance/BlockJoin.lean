import SFT.Invariance.MarkedBlock
import SFT.Perturbation.JoinedCylinders
import SFT.Perturbation.PieceLimitsTrivial
import SFT.Perturbation.InductionForms

/-!
# A curve and a block, one above the other

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.6, 2.2 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 3.4.

The boundary points of the one-dimensional solution spaces with a marked sphere are buildings with two floors: on one floor lies a curve, on the other floor the block. The block need not be connected, and the two floors may be joined at no puncture at all. So the parts of the floors are here `floorBlock 0` and `floorBlock 1`, the components which are not trivial cylinders, and the joined buildings `join v u M` are taken for all partial matchings `M`, also for `M = ∅`.

* `Building.connInv_of_cyl_cyl`: a trivial cylinder of the lower floor which is joined to a trivial cylinder of the upper floor is a connected part with the invariant of a trivial cylinder;
* **`Building.exists_join_iso_floorBlock`**: a building with two floors, with standard trivial cylinders and without such connected parts, is `join v u M`, where `v` and `u` are its floors without the trivial cylinders;
* `Building.floorBlock_join_low`, `Building.floorBlock_join_upp`: the floors of `join v u M`;
* **`Building.isMarked_join_low`**, **`Building.isMarked_join_upp`**: if one of the two parts has a marked sphere and the other one has no marked points, then `join v u M` has a marked sphere; `sphereFloor_join_low`, `sphereFloor_join_upp`: its floor.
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

open CylEnd NodedSurface

namespace Building

/-! ## 1. Two trivial cylinders, one above the other -/

section Stack

variable {k : ℕ} {δ : OrbitsStar H → ℝ} [T2Space Q] [CompactSpace Q] {v u : Building H k δ} {hk : 3 ≤ k} {hδ : ∀ o, 0 < δ o} {S S' : Type} [Finite S] [Finite S'] {P : S → orbits H} {P' : S' → orbits H} {hv : v.data.top = 0} {hu : u.data.top = 0}
  {N : Matching (plus P hk hδ hv) (plus P' hk hδ hu)}

/-- **A trivial cylinder of the lower floor joined to a trivial cylinder of the upper floor** is a connected part with the invariant of a trivial cylinder. -/
theorem connInv_of_cyl_cyl {s : S} {s' : S'} (hs : N.e (cylP s) = cylN s') :
    (stack hk hδ N).connInv ((stack hk hδ N).dom.pieceOf (N.low (cyl P hk hδ hv s pI))) = Invariants.cyl {some (P s)} := by
  set α := stack hk hδ N with hα
  let U : Set α.dom.S := range (fun y => N.low (cyl P hk hδ hv s y)) ∪ range fun y => N.upp (cyl P' hk hδ hu s' y)
  have hU : IsClopen U := (agree_lowCyl N s).emb.isClopen_range.union (agree_uppCyl N s').emb.isClopen_range
  have hn : ∀ x x', s(x, x') ∈ α.dom.nodes → x ∈ U → x' ∈ U := fun x x' hxx hx => by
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
  have hc : α.connSet (α.dom.pieceOf (N.low (cyl P hk hδ hv s pI))) = U := by
    refine Subset.antisymm (fun y hy => mem_of_pieceOf_eq hU hn (show α.dom.pieceOf (N.low (cyl P hk hδ hv s pI)) = α.dom.pieceOf y from (hy : _ = _).symm) (Or.inl ⟨pI, rfl⟩)) ?_
    rintro _ (⟨y, rfl⟩ | ⟨y, rfl⟩)
    · exact (agree_lowCyl N s).pieceOf_eq pieceOf_Sp y pI
    · have h1 := node_e (N := N) (cylP s)
      rw [hs] at h1
      exact ((agree_uppCyl N s').pieceOf_eq pieceOf_Sp y pI).trans ((α.dom.pieceOf_eq h1).symm.trans ((agree_lowCyl N s).pieceOf_eq pieceOf_Sp p0 pI))
  have h1 : α.data.partInv U = 0 := by
    refine (α.isBuilding.trivial_iff hk hδ hU).1 ?_
    rintro _ (⟨y, rfl⟩ | ⟨y, rfl⟩)
    · exact (N.agree_low.isTrivialCyl_iff N.floor_node _).1 (isTrivialCyl_cyl' s y)
    · exact (N.agree_upp.isTrivialCyl_iff N.floor_node _).1 (isTrivialCyl_cyl' s' y)
  have h2 : α.data.neg ∩ U = {N.low (cyl P hk hδ hv s pI)} := by
    ext x
    constructor
    · rintro ⟨h3, ⟨y, rfl⟩ | ⟨y, rfl⟩⟩
      · exact congrArg (fun y => N.low (cyl P hk hδ hv s y)) ((mem_neg_cyl s y).1 h3)
      · exact (h3 : False).elim
    · rintro rfl
      exact ⟨(mem_neg_cyl s pI).2 rfl, Or.inl ⟨pI, rfl⟩⟩
  have h3 : α.data.pos ∩ U = {N.upp (cyl P' hk hδ hu s' p0)} := by
    ext x
    constructor
    · rintro ⟨h3, ⟨y, rfl⟩ | ⟨y, rfl⟩⟩
      · exact (h3 : False).elim
      · exact congrArg (fun y => N.upp (cyl P' hk hδ hu s' y)) ((mem_pos_cyl s' y).1 h3)
    · rintro rfl
      exact ⟨(mem_pos_cyl s' p0).2 rfl, Or.inr ⟨p0, rfl⟩⟩
  have e1 : ∀ y, α.data.orbit (N.low (cyl P hk hδ hv s y)) = (cylD (H := H) (P s)).orbit y := fun y => ((agree_lowCyl N s).orbit y).symm
  have e2 : ∀ y, α.data.orbit (N.upp (cyl P' hk hδ hu s' y)) = (cylD (H := H) (P' s')).orbit y := fun y => ((agree_uppCyl N s').orbit y).symm
  have o1 : ∀ (P₀ : orbits H), (cylD (H := H) P₀).orbit p0 = some P₀ := fun P₀ => if_pos (Or.inl rfl)
  have o2 : ∀ (P₀ : orbits H), (cylD (H := H) P₀).orbit pI = some P₀ := fun P₀ => if_pos (Or.inr rfl)
  have h4 : some (P s) = (some (P' s') : OrbitsStar H) := by
    have h5 := N.orbit (cylP s)
    rw [hs] at h5
    exact (o1 _).symm.trans ((e1 p0).symm.trans ((show α.data.orbit (N.low (cyl P hk hδ hv s p0)) = α.data.orbit (N.upp (cyl P' hk hδ hu s' pI)) from h5).trans ((e2 pI).trans (o2 _))))
  have e3 : labels ({N.low (cyl P hk hδ hv s pI)} : Set α.dom.S) α.data.orbit = {some (P s)} := (labels_singleton _ _).trans (congrArg _ ((e1 pI).trans (o2 _)))
  have e4 : labels ({N.upp (cyl P' hk hδ hu s' p0)} : Set α.dom.S) α.data.orbit = {some (P s)} := (labels_singleton _ _).trans (congrArg _ ((e2 p0).trans ((o1 _).trans h4.symm)))
  change (α.data.partInv (α.connSet _), labels (α.data.neg ∩ α.connSet _) α.data.orbit, labels (α.data.pos ∩ α.connSet _) α.data.orbit) = _
  rw [hc, h1, h2, h3, e3, e4]
  rfl

end Stack

/-! ## 2. The two floors -/

variable {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} {α : Building H 3 (δ.δ 0).δ}

/-- A part which consists of the components of the floor `s` which are not trivial cylinders. -/
theorem nonempty_iso_floorBlock {w : Building H 3 (δ.δ 0).δ} {ι : w.dom.S → α.dom.S} {s : ℕ} (hA : BuildingData.Agree ι w.data α.data s) (hs : s ≤ α.data.top) (hr : range ι = α.floorPart s) : Nonempty (Iso (α.floorBlock hs) w) :=
  ⟨isoOfAgree (agree_part (α.isPart_floorPart hs)) hA (Iso.refl α) (by
    rw [image_univ]
    exact (α.dom.range_incl (α.isPart_floorPart hs).clopen).trans hr.symm)⟩

/-- Isomorphic buildings have isomorphic floors, without the trivial cylinders. -/
theorem nonempty_iso_floorBlock_of_iso [CompactSpace Q] {β : Building H 3 (δ.δ 0).δ} (f : Iso α β) {i : ℕ} (hi : i ≤ α.data.top) (hi' : i ≤ β.data.top) : Nonempty (Iso (α.floorBlock hi) (β.floorBlock hi')) :=
  ⟨isoOfAgree (agree_part (α.isPart_floorPart hi)) (agree_part (β.isPart_floorPart hi')) f (by
    refine image_univ.trans ((range_comp f.φ.φ _).trans ((congrArg (image f.φ.φ) (α.dom.range_incl (α.isPart_floorPart hi).clopen)).trans (Eq.trans ?_ (β.dom.range_incl (β.isPart_floorPart hi').clopen).symm)))
    ext y
    constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      exact ⟨(f.floor x).trans h1, fun h3 => h2 ((isTrivialCyl_iso f x).1 h3)⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨x, rfl⟩ := f.φ.φ.surjective y
      exact ⟨x, ⟨(f.floor x).symm.trans h1, fun h3 => h2 ((isTrivialCyl_iso f x).2 h3)⟩, rfl⟩)⟩

/-- One floor of `α` is its part without trivial cylinders, with trivial cylinders added. -/
theorem exists_plusIso_floorBlock {β w : Building H 3 (δ.δ 0).δ} (hstd : StdCyl α) {κ : β.dom.S → α.dom.S} {s : ℕ} (hκ : BuildingData.Agree κ β.data α.data s) (hβ : β.data.top = 0) (hr : ∀ x, x ∈ range κ ↔ α.data.floor x = s) (hs : s ≤ α.data.top)
    (f : Iso (α.floorBlock hs) w) (hw : w.data.top = 0) : ∃ (S : Type) (_ : Finite S) (P : S → orbits H), Nonempty (Iso β (plus P le_rfl (δ.δ 0).pos hw)) := by
  have hpt : (α.floorBlock hs).data.top = 0 := top_floorBlock hs
  have hA := agree_part (α.isPart_floorPart hs)
  let ι := partIncl (α.isPart_floorPart hs)
  have hι : range ι = α.floorPart s := α.dom.range_incl _
  have h1 : ∀ y, ∃ x, κ x = ι y := fun y => (hr _).2 (hι ▸ ⟨y, rfl⟩ : ι y ∈ α.floorPart s).1
  choose σ hσ using h1
  have hB : BuildingData.Agree σ (α.floorBlock hs).data β.data 0 := hκ.factor hA hσ (β.isBuilding.isFlat hβ) ((α.floorBlock hs).isBuilding.isFlat hpt)
  obtain ⟨S, hS, P, F, -⟩ := exists_plusIso le_rfl (δ.δ 0).pos hβ (hstd.part hκ) hpt hB fun x => by
    rw [hκ.isTrivialCyl_iff α.isBuilding.floor_node]
    constructor
    · rintro ⟨y, rfl⟩
      rw [show κ ((σ y : β.dom.S)) = ι y from hσ y]
      exact (hι ▸ ⟨y, rfl⟩ : ι y ∈ α.floorPart s).2
    · intro hx
      have h2 : κ x ∈ range ι := by rw [hι]; exact ⟨(hr _).1 ⟨x, rfl⟩, hx⟩
      obtain ⟨y, hy⟩ := h2
      exact ⟨y, hκ.emb.injective ((hσ y).trans hy)⟩
  exact ⟨S, hS, P, ⟨F.symm.trans (plusMap le_rfl (δ.δ 0).pos hpt hw f (Equiv.refl S) (fun _ => rfl) (fun _ => 0) fun _ => by rw [AddCircle.coe_zero, smul_zero])⟩⟩

/-- **A building with two floors is joined from its floors**, if its trivial cylinders are standard and no connected part has the invariant of a trivial cylinder. -/
theorem exists_join_iso_floorBlock [CompactSpace Q] {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (ht : α.data.top = 1) (hs : StdCyl α) (hc : ∀ c P, α.connInv c ≠ Invariants.cyl {P})
    (f : Iso (α.floorBlock (Nat.zero_le _)) v) (g : Iso (α.floorBlock ht.ge) u) : ∃ M : PMatching v u, Nonempty (Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) α) := by
  have hk : 3 ≤ 3 := le_rfl
  have hδ := (δ.δ 0).pos
  have hδ' := (δ.δ 0).lt
  let γ : WithIface H 3 (δ.δ 0).δ 0 := ⟨α, by omega⟩
  have hfl : ∀ x, α.data.floor x = 0 ∨ α.data.floor x = 1 := fun x => by have := α.isBuilding.floor_le x; omega
  obtain ⟨S, hS, P, ⟨F⟩⟩ := exists_plusIso_floorBlock hs (agree_inL hk hδ γ) rfl (fun x => ⟨fun ⟨y, hy⟩ => hy ▸ Nat.le_zero.1 (floor_inL hk hδ γ y), fun h => exists_inL hk hδ γ h.le⟩) (Nat.zero_le _) f hv
  obtain ⟨S', hS', P', ⟨G⟩⟩ := exists_plusIso_floorBlock hs (agree_inU hk hδ γ) (by rw [top_upper]; change α.data.top - 1 = 0; omega) (fun x => ⟨fun ⟨y, hy⟩ => by
      have h1 : 0 < α.data.floor x := hy ▸ floor_inU hk hδ γ y
      rcases hfl x with h2 | h2 <;> omega, fun h => exists_inU hk hδ γ (by change 0 < α.data.floor x; omega)⟩) ht.ge g hu
  let N := (cutMatching hk hδ γ).map hk hδ hδ' F G
  have e1 : Iso (stack hk hδ N) α := (stackMap (Matching.isMap_map hk hδ hδ' F G (cutMatching hk hδ γ)) hk hδ).symm.trans (stackCutIso hk hδ γ)
  have hold : ∀ s, ∃ y, N.e (cylP s) = oldN y := fun s => by
    rcases neg_cases (N.e (cylP s)) with h | ⟨s', h⟩
    · exact h
    · exact (hc _ _ ((connInv_iso e1 hk hδ hδ' _).trans (connInv_of_cyl_cyl h))).elim
  obtain ⟨M, hM⟩ := exists_isCore_of_old hold
  have hr : IsPMap (Iso.refl v) (Iso.refl u) M M := by
    refine ⟨fun z => Iff.rfl, fun z h h' => rfl, fun z h h' => ?_⟩
    have hd : ∀ (X : NodedSurface) (x : X.S), ⇑((NodedSurface.Iso.refl X).D x) = id := fun X x => congrArg DFunLike.coe (mfderiv_id (I := 𝓘(ℝ, E2)) (M := X.S) (x := x))
    change M.angle ⟨z, h⟩ = Prod.map ⇑((NodedSurface.Iso.refl _).D z.1) ⇑((NodedSurface.Iso.refl _).D (M.e ⟨z, h⟩).1) '' M.angle ⟨z, h⟩
    rw [hd, hd, Prod.map_id, image_id]
  obtain ⟨F', G', h1, -, -⟩ := exists_isMap_of_core hδ' (isCore_coreOf hk hδ hδ' hv hu M) hM hr
  exact ⟨M, ⟨(stackMap h1 hk hδ).trans e1⟩⟩

/-! ## 3. The floors of a joined building -/

section Join

variable {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (nv : ∀ x, ¬ v.data.IsTrivialCyl x) (nu : ∀ x, ¬ u.data.IsTrivialCyl x) (M : PMatching v u)

include nv nu in
theorem stdCyl_join : StdCyl (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) := (stdCyl_plus nv).stack (stdCyl_plus nu) _

/-- The inclusion of the lower part `v`. -/
abbrev joinLow : v.dom.S → (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).dom.S := fun y => (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).low (old _ le_rfl (δ.δ 0).pos hv y)

/-- The inclusion of the upper part `u`. -/
abbrev joinUpp : u.dom.S → (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).dom.S := fun y => (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).upp (old _ le_rfl (δ.δ 0).pos hu y)

theorem agree_joinLow : BuildingData.Agree (joinLow hv hu M) v.data (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data 0 := agree_lowOld _

theorem agree_joinUpp : BuildingData.Agree (joinUpp hv hu M) u.data (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data 1 := agree_uppOld _

/-- The points of a joined building: points of `v`, points of `u`, or points on trivial cylinders. -/
theorem join_cases (x : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).dom.S) : (∃ y, joinLow hv hu M y = x) ∨ (∃ y, joinUpp hv hu M y = x) ∨ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.IsTrivialCyl x := by
  set N := coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M
  rcases N.cases x with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rcases plus_cases x with ⟨y, rfl⟩ | ⟨s, y, rfl⟩
  · exact Or.inl ⟨y, rfl⟩
  · exact Or.inr (Or.inr ((N.agree_low.isTrivialCyl_iff N.floor_node _).1 (isTrivialCyl_cyl' s y)))
  · exact Or.inr (Or.inl ⟨y, rfl⟩)
  · exact Or.inr (Or.inr ((N.agree_upp.isTrivialCyl_iff N.floor_node _).1 (isTrivialCyl_cyl' s y)))

theorem range_joinLow (nv : ∀ x, ¬ v.data.IsTrivialCyl x) : range (joinLow hv hu M) = (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).floorPart 0 := by
  have hA := agree_joinLow hv hu M
  have hB := agree_joinUpp hv hu M
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨(hA.floor y).trans (Nat.le_zero.1 ((v.isBuilding.floor_le y).trans hv.le)), fun h => nv y ((hA.isTrivialCyl_iff (Building.isBuilding _).floor_node y).2 h)⟩
  · rintro ⟨h1, h2⟩
    rcases join_cases hv hu M x with h | ⟨y, rfl⟩ | h
    · exact h
    · rw [hB.floor] at h1; omega
    · exact (h2 h).elim

theorem range_joinUpp (nu : ∀ x, ¬ u.data.IsTrivialCyl x) : range (joinUpp hv hu M) = (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).floorPart 1 := by
  have hA := agree_joinLow hv hu M
  have hB := agree_joinUpp hv hu M
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨(hB.floor y).trans (congrArg (· + 1) (Nat.le_zero.1 ((u.isBuilding.floor_le y).trans hu.le))), fun h => nu y ((hB.isTrivialCyl_iff (Building.isBuilding _).floor_node y).2 h)⟩
  · rintro ⟨h1, h2⟩
    rcases join_cases hv hu M x with ⟨y, rfl⟩ | h | h
    · rw [hA.floor, Nat.le_zero.1 ((v.isBuilding.floor_le y).trans hv.le)] at h1; omega
    · exact h
    · exact (h2 h).elim

/-- **The lower floor of `join v u M` is `v`**, without the trivial cylinders. -/
theorem floorBlock_join_low (nv : ∀ x, ¬ v.data.IsTrivialCyl x) : Nonempty (Iso ((join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).floorBlock (Nat.zero_le _)) v) := nonempty_iso_floorBlock (agree_joinLow hv hu M) _ (range_joinLow hv hu M nv)

/-- **The upper floor of `join v u M` is `u`**, without the trivial cylinders. -/
theorem floorBlock_join_upp (nu : ∀ x, ¬ u.data.IsTrivialCyl x) : Nonempty (Iso ((join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).floorBlock (i := 1) le_rfl) u) := nonempty_iso_floorBlock (agree_joinUpp hv hu M) _ (range_joinUpp hv hu M nu)

/-- Every connected part of `join v u M` contains a point which does not lie on a trivial cylinder. -/
theorem exists_not_trivial_join (nv : ∀ x, ¬ v.data.IsTrivialCyl x) (nu : ∀ x, ¬ u.data.IsTrivialCyl x) (x : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).dom.S) :
    ∃ y, (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).dom.pieceOf y = (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).dom.pieceOf x ∧ ¬ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.IsTrivialCyl y := by
  have hM := isCore_coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M
  set N := coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M with hN
  have n1 : ∀ y, ¬ (stack le_rfl (δ.δ 0).pos N).data.IsTrivialCyl (N.low (old _ le_rfl (δ.δ 0).pos hv y)) := fun y h => nv y ((isTrivialCyl_old y).1 ((N.agree_low.isTrivialCyl_iff N.floor_node _).2 h))
  have n2 : ∀ y, ¬ (stack le_rfl (δ.δ 0).pos N).data.IsTrivialCyl (N.upp (old _ le_rfl (δ.δ 0).pos hu y)) := fun y h => nu y ((isTrivialCyl_old y).1 ((N.agree_upp.isTrivialCyl_iff N.floor_node _).2 h))
  change ∃ y, (stack le_rfl (δ.δ 0).pos N).dom.pieceOf y = (stack le_rfl (δ.δ 0).pos N).dom.pieceOf x ∧ ¬ (stack le_rfl (δ.δ 0).pos N).data.IsTrivialCyl y
  rcases N.cases x with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rcases plus_cases x with ⟨y, rfl⟩ | ⟨s, y, rfl⟩
  · exact ⟨_, rfl, n1 y⟩
  · obtain ⟨y', hy'⟩ := hM.e_cyl s
    have h1 := node_e (N := N) (cylP s)
    rw [hy'] at h1
    exact ⟨_, (NodedSurface.pieceOf_eq _ h1).symm.trans ((agree_lowCyl N s).pieceOf_eq pieceOf_Sp p0 y), n2 y'⟩
  · exact ⟨_, rfl, n2 y⟩
  · obtain ⟨z, hz⟩ := hM.exists_oldP s
    have h1 := node_e (N := N) (oldP z)
    rw [hz] at h1
    exact ⟨_, (NodedSurface.pieceOf_eq _ h1).trans ((agree_uppCyl N s).pieceOf_eq pieceOf_Sp pI y), n1 z.1⟩

end Join

/-! ## 4. The marked sphere -/

/-- **A building which contains a part with a marked sphere on one floor**, no other connected part with the invariant of the sphere, and a point off the trivial cylinders in every connected part, has a marked sphere. -/
theorem isMarked_of_agree [CompactSpace Q] {w : Building H 3 (δ.δ 0).δ} {ι : w.dom.S → α.dom.S} {s : ℕ} (hA : BuildingData.Agree ι w.data α.data s) (hw : w.IsMarked) (hm : α.data.sphereMark ⊆ range ι)
    (hc : ∀ x, ∃ y, α.dom.pieceOf y = α.dom.pieceOf x ∧ ¬ α.data.IsTrivialCyl y) : α.IsMarked ∧ ∀ x ∈ α.data.sphereMark, α.data.floor x = w.sphereFloor + s := by
  have hB := α.isBuilding
  have hC := w.isBuilding
  obtain ⟨x, hx, -, hsp, hcx, hi⟩ := hw.exists_sphere le_rfl (δ.δ 0).pos
  have him : ι '' w.data.sphereMark = α.data.sphereMark := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩; exact (hA.sphereMark z).2 hz
    · intro hy
      obtain ⟨z, rfl⟩ := hm hy
      exact ⟨z, (hA.sphereMark z).1 hy, rfl⟩
  refine ⟨⟨?_, ?_, fun c P hcP => ?_⟩, fun y hy => ?_⟩
  · rw [← him, ncard_image_of_injective _ hA.emb.injective]; exact hw.marks
  · have hl : LocallyConnectedSpace w.dom.S := ChartedSpace.locallyConnectedSpace E2 w.dom.S
    have hCo : IsClopen (connectedComponent x) := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
    have hCi : IsClopen (ι '' connectedComponent x) := by
      refine ⟨?_, hA.emb.emb.isOpenMap _ hCo.2⟩
      exact (hCo.1.isCompact.image hA.emb.continuous).isClosed
    -- the component contains no punctures and no nodal points
    have h3 : ∀ y ∈ connectedComponent x, y ∉ w.data.punct := fun y hy h4 => by
      have h6 : y ∈ w.data.special ∩ connectedComponent x := ⟨BuildingData.punct_subset_special h4, hy⟩
      rw [hsp] at h6
      exact notMem_punct_of_mark h6.1 h4
    have h4 : ∀ y ∈ connectedComponent x, y ∉ w.dom.nodalPts := fun y hy h5 => by
      have h6 : y ∈ w.data.special ∩ connectedComponent x := ⟨Or.inr h5, hy⟩
      rw [hsp] at h6
      exact disjoint_left.1 hC.free_nodal (Or.inl (Or.inr h6.1)) h5
    have h5 : ∀ a b, s(a, b) ∈ α.dom.nodes → a ∈ ι '' connectedComponent x → b ∈ ι '' connectedComponent x := fun a b hab ha => by
      obtain ⟨y, hy, rfl⟩ := ha
      obtain ⟨-, h7⟩ := hA.mem_nodalPts α.isBuilding (h3 y hy) (h4 y hy)
      exact (h7 ⟨_, hab, Sym2.mem_mk_left _ _⟩).elim
    have h1 : α.connSet (α.dom.pieceOf (ι x)) = ι '' connectedComponent x := by
      refine Subset.antisymm (fun y hy => mem_of_pieceOf_eq hCi h5 (show α.dom.pieceOf (ι x) = α.dom.pieceOf y from (hy : _ = _).symm) ⟨x, mem_connectedComponent, rfl⟩) ?_
      have h6 : ι '' connectedComponent x ⊆ connectedComponent (ι x) := (isPreconnected_connectedComponent.image _ hA.emb.continuous.continuousOn).subset_connectedComponent ⟨x, mem_connectedComponent, rfl⟩
      exact h6.trans (component_subset (α.isClopen_connSet _) rfl)
    refine ⟨α.dom.pieceOf (ι x), Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · change α.data.partInv _ = _
      rw [h1, ← hA.partInv_eq hB hC le_rfl (δ.δ 0).pos hCi (image_subset_range _ _), preimage_image_eq _ hA.emb.injective, ← hcx]
      exact congrArg (fun t => t.1) hi
    · change labels (α.data.neg ∩ _) _ = _
      rw [h1, show α.data.neg ∩ ι '' connectedComponent x = ∅ from eq_empty_of_forall_notMem ?_]
      · exact labels_empty _
      · rintro _ ⟨h6, y, hy, rfl⟩
        exact h3 y hy (Or.inr ((hA.neg y).1 (Or.inl h6)))
    · change labels (α.data.pos ∩ _) _ = _
      rw [h1, show α.data.pos ∩ ι '' connectedComponent x = ∅ from eq_empty_of_forall_notMem ?_]
      · exact labels_empty _
      · rintro _ ⟨h6, y, hy, rfl⟩
        exact h3 y hy (Or.inl ((hA.pos y).1 (Or.inl h6)))
  · obtain ⟨y, rfl⟩ := α.exists_pieceOf c
    obtain ⟨z, h1, h2⟩ := hc y
    exact h2 ((hB.trivial_iff le_rfl (δ.δ 0).pos (α.isClopen_connSet (α.dom.pieceOf y))).2 (congrArg (fun t => t.1) hcP) z h1)
  · obtain ⟨z, hz, rfl⟩ := him ▸ hy
    rw [hA.floor, hw.floor_eq hz]

section Join

variable [CompactSpace Q] {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (nv : ∀ x, ¬ v.data.IsTrivialCyl x) (nu : ∀ x, ¬ u.data.IsTrivialCyl x) (M : PMatching v u)

include nv nu in
/-- **The block below, a curve above.** -/
theorem isMarked_join_low (hw : v.IsMarked) (h0 : u.data.sphereMark = ∅) : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).IsMarked ∧ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).sphereFloor = 0 := by
  obtain ⟨h1, h2⟩ := isMarked_of_agree (agree_joinLow hv hu M) hw (fun x hx => by
    rcases join_cases hv hu M x with h | ⟨y, rfl⟩ | h
    · exact h
    · exact (h0 ▸ (((agree_joinUpp hv hu M).sphereMark y).1 hx) : y ∈ (∅ : Set _)).elim
    · exact (notMem_mark_of_isTrivialCyl h hx.1).elim) (exists_not_trivial_join hv hu M nv nu)
  obtain ⟨x, hx, -⟩ := h1.exists_sphere le_rfl (δ.δ 0).pos
  refine ⟨h1, (h1.floor_eq hx).symm.trans ((h2 x hx).trans ?_)⟩
  exact Nat.le_zero.1 (v.sphereFloor_le.trans hv.le)

include nv nu in
/-- **A curve below, the block above.** -/
theorem isMarked_join_upp (hw : u.IsMarked) (h0 : v.data.sphereMark = ∅) : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).IsMarked ∧ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).sphereFloor = 1 := by
  obtain ⟨h1, h2⟩ := isMarked_of_agree (agree_joinUpp hv hu M) hw (fun x hx => by
    rcases join_cases hv hu M x with ⟨y, rfl⟩ | h | h
    · exact (h0 ▸ (((agree_joinLow hv hu M).sphereMark y).1 hx) : y ∈ (∅ : Set _)).elim
    · exact h
    · exact (notMem_mark_of_isTrivialCyl h hx.1).elim) (exists_not_trivial_join hv hu M nv nu)
  obtain ⟨x, hx, -⟩ := h1.exists_sphere le_rfl (δ.δ 0).pos
  refine ⟨h1, (h1.floor_eq hx).symm.trans ((h2 x hx).trans ?_)⟩
  exact congrArg (· + 1) (Nat.le_zero.1 (u.sphereFloor_le.trans hu.le))

/-- The number of all marked points, if they lie on the lower floor. -/
theorem ncard_mark_join_low (h0 : u.data.mark = ∅) : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.mark.ncard = v.data.mark.ncard := by
  have hA := agree_joinLow hv hu M
  rw [← ncard_image_of_injective _ hA.emb.injective]
  refine congrArg ncard (Subset.antisymm (fun x hx => ?_) (image_subset_iff.2 fun y hy => (hA.mark y).2 hy))
  rcases join_cases hv hu M x with ⟨y, rfl⟩ | ⟨y, rfl⟩ | h
  · exact ⟨y, (hA.mark y).1 hx, rfl⟩
  · exact (h0 ▸ (((agree_joinUpp hv hu M).mark y).1 hx) : y ∈ (∅ : Set _)).elim
  · exact (notMem_mark_of_isTrivialCyl h hx).elim

/-- The number of all marked points, if they lie on the upper floor. -/
theorem ncard_mark_join_upp (h0 : v.data.mark = ∅) : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.mark.ncard = u.data.mark.ncard := by
  have hA := agree_joinUpp hv hu M
  rw [← ncard_image_of_injective _ hA.emb.injective]
  refine congrArg ncard (Subset.antisymm (fun x hx => ?_) (image_subset_iff.2 fun y hy => (hA.mark y).2 hy))
  rcases join_cases hv hu M x with ⟨y, rfl⟩ | ⟨y, rfl⟩ | h
  · exact (h0 ▸ (((agree_joinLow hv hu M).mark y).1 hx) : y ∈ (∅ : Set _)).elim
  · exact ⟨y, (hA.mark y).1 hx, rfl⟩
  · exact (notMem_mark_of_isTrivialCyl h hx).elim

/-- The value of the marked sphere of a joined building is the one of the block. -/
theorem hasMarkValue_join_iff {q : Q} : (∀ x ∈ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.sphereMark, (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.u x = q) ↔ (∀ x ∈ v.data.sphereMark, v.data.u x = q) ∧ ∀ x ∈ u.data.sphereMark, u.data.u x = q := by
  have hA := agree_joinLow hv hu M
  have hB := agree_joinUpp hv hu M
  refine ⟨fun h => ⟨fun x hx => (hA.u x).trans (h _ ((hA.sphereMark x).2 hx)), fun x hx => (hB.u x).trans (h _ ((hB.sphereMark x).2 hx))⟩, fun ⟨h1, h2⟩ x hx => ?_⟩
  rcases join_cases hv hu M x with ⟨y, rfl⟩ | ⟨y, rfl⟩ | h
  · exact (hA.u y).symm.trans (h1 y ((hA.sphereMark y).1 hx))
  · exact (hB.u y).symm.trans (h2 y ((hB.sphereMark y).1 hx))
  · exact (notMem_mark_of_isTrivialCyl h hx.1).elim

end Join

end Building

end SFT
