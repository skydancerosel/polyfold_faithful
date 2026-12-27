import SFT.Invariance.BlockJoin
import SFT.Hamiltonian.RigidCount
import SFT.Orientation.JoinDeco

/-!
# A building with two floors joined from other models of its floors

Eliashberg–Givental–Hofer, Introduction to Symplectic Field Theory (math/0010059), 1.6–1.8; Fish–Hofer, Lectures on Polyfolds and Symplectic Field Theory (arXiv 1808.07147), Lectures 8.1 and 14.

Let `β` be isomorphic to the building which is joined from `v` and `u` by a matching `M`.

* `Building.inLow`, `Building.inUpp`: the inclusions of `v` and `u` in `β`.
* **`Building.matched_iff`**, **`Building.mem_angle_iff`**: the matched pairs are the interface pairs of `β` between the two parts, and the angle of the matching is the angle of `β`.
* **`Building.exists_join_of_iso`**: if `i`, `j` are inclusions with the same images as those of `v`, `u`, and their domains are isomorphic to `v'`, `u'`, then `β` is joined from `v'` and `u'`, compatibly with `i`, `j` and with `M`.
* `Building.NoCylPart`: no connected part consists of trivial cylinders. **`Building.noCylPart_join`**: this holds for a joined building. `Building.NoCylPart.connInv_ne`: then no connected part has the invariant of a trivial cylinder.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace Building

open NodedSurface

variable {v u v' u' β : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {hv' : v'.data.top = 0} {hu' : u'.data.top = 0} {M : PMatching v u}

/-- The inclusion of `v` in a building joined by `M`. -/
abbrev inLow (Φ : Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) β) : v.dom.S → β.dom.S := fun y => Φ.φ.φ (joinLow hv hu M y)

/-- The inclusion of `u`. -/
abbrev inUpp (Φ : Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) β) : u.dom.S → β.dom.S := fun y => Φ.φ.φ (joinUpp hv hu M y)

theorem tm_joinLow (y : v.dom.S) (w : E2) : tm v.dom _ (joinLow hv hu M) y w = w := by
  have h1 := (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).isEmb_low.tm_comp (agree_old M.lowP le_rfl (δ.δ 0).pos hv).emb y w
  rw [Matching.tm_low, tm_old] at h1
  exact h1

theorem tm_joinUpp (y : u.dom.S) (w : E2) : tm u.dom _ (joinUpp hv hu M) y w = w := by
  have h1 := (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).isEmb_upp.tm_comp (agree_old M.uppP le_rfl (δ.δ 0).pos hu).emb y w
  rw [Matching.tm_upp, tm_old] at h1
  exact h1

theorem tm_inLow (Φ : Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) β) (y : v.dom.S) (w : E2) : tm v.dom β.dom (inLow Φ) y w = Φ.φ.D (joinLow hv hu M y) w := by
  have h1 := (NodedSurface.isEmb_iso Φ.φ).tm_comp (agree_joinLow hv hu M).emb y w
  rw [tm_joinLow] at h1
  exact h1

theorem tm_inUpp (Φ : Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) β) (y : u.dom.S) (w : E2) : tm u.dom β.dom (inUpp Φ) y w = Φ.φ.D (joinUpp hv hu M y) w := by
  have h1 := (NodedSurface.isEmb_iso Φ.φ).tm_comp (agree_joinUpp hv hu M).emb y w
  rw [tm_joinUpp] at h1
  exact h1

/-- **The matched pairs are the interface pairs** between the two parts. -/
theorem matched_iff (Φ : Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) β) (z : v.data.pos) (y : u.data.neg) : (∃ h : z ∈ M.dom, M.e ⟨z, h⟩ = y) ↔ β.data.IsIface (inLow Φ z.1) (inUpp Φ y.1) := by
  have hN := isCore_coreOf (k := 3) le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M
  refine Iff.trans ?_ (Φ.iface_iff _ _).symm
  refine Iff.trans ?_ (Matching.isIface_cross _ _ _).symm
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨oldP z, rfl, congrArg Subtype.val (hN.e_old ⟨z, h⟩).symm⟩
  · rintro ⟨w, h1, h2⟩
    obtain rfl : w = oldP z := Subtype.ext h1.symm
    have h3 : (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).e (oldP z) = oldN y := Subtype.ext h2.symm
    have h4 := (hN.mem_dom z).2 ⟨y, h3⟩
    exact ⟨h4, oldN_inj ((hN.e_old ⟨z, h4⟩).symm.trans h3)⟩

/-- **The angle of the matching** is the angle of the building at the interface pair. -/
theorem mem_angle_iff (Φ : Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) β) (z : M.dom) (w₁ w₂ : E2) :
    (w₁, w₂) ∈ M.angle z ↔ (tm v.dom β.dom (inLow Φ) z.1.1 w₁, tm u.dom β.dom (inUpp Φ) (M.e z).1 w₂) ∈ β.data.angle (inLow Φ z.1.1) (inUpp Φ (M.e z).1) := by
  have hN := isCore_coreOf (k := 3) le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M
  have h1 := angle_join (hv := hv) (hu := hu) (M := M) (oldP z.1)
  rw [hN.e_old z, hN.angle] at h1
  rw [tm_inLow, tm_inUpp, ← h1]
  have h2 : β.data.angle (inLow Φ z.1.1) (inUpp Φ (M.e z).1) = _ := Φ.angle (joinLow hv hu M z.1.1) (joinUpp hv hu M (M.e z).1)
  rw [h2]
  refine ⟨fun h => ⟨_, h, rfl⟩, fun ⟨⟨a, b⟩, h, h'⟩ => ?_⟩
  obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h'
  have hinj : ∀ x (a b : E2), Φ.φ.D x a = Φ.φ.D x b → a = b := fun x a b h => by
    by_contra h5
    exact D_ne_zero Φ.φ x (sub_ne_zero.2 h5) ((map_sub _ _ _).trans (sub_eq_zero.2 h))
  have e1 : a = w₁ := hinj _ _ _ h3
  have e2 : b = w₂ := hinj _ _ _ h4
  rw [← e1, ← e2]
  exact h

/-- **The same building joined from other models of its floors.** `i`, `j` are the inclusions of the floors, `φ`, `ψ` isomorphisms of the floors with `v'`, `u'`. -/
theorem exists_join_of_iso (Φ : Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) β) {v₀ u₀ : Building H 3 (δ.δ 0).δ} {i : v₀.dom.S → β.dom.S} {j : u₀.dom.S → β.dom.S} (hi : BuildingData.Agree i v₀.data β.data 0) (hj : BuildingData.Agree j u₀.data β.data 1)
    (ri : range i = range (inLow Φ)) (rj : range j = range (inUpp Φ)) (φ : Iso v₀ v') (ψ : Iso u₀ u') (hv' : v'.data.top = 0) (hu' : u'.data.top = 0) :
    ∃ (f : Iso v v') (g : Iso u u') (M' : PMatching v' u') (Φ' : Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv' hu' M') β), IsPMap f g M M' ∧ (∀ y, inLow Φ' (φ.φ.φ y) = i y) ∧ ∀ y, inUpp Φ' (ψ.φ.φ y) = j y := by
  let f₀ : Iso v v₀ := isoOfAgree (agree_joinLow hv hu M) hi Φ (image_univ.trans ri.symm)
  let g₀ : Iso u u₀ := isoOfAgree (agree_joinUpp hv hu M) hj Φ (image_univ.trans rj.symm)
  let f := f₀.trans φ
  let g := g₀.trans ψ
  obtain ⟨M', hM⟩ := PMatching.exists_isPMap le_rfl (δ.δ 0).pos (δ.δ 0).lt f g M
  obtain ⟨F, G, h, h1, h2⟩ := exists_isMap_of_core (δ.δ 0).lt (isCore_coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (isCore_coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv' hu' M') hM
  let Ψ : Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv' hu' M') := stackMap h le_rfl (δ.δ 0).pos
  have k1 : ∀ y, Ψ.φ.φ (joinLow hv hu M y) = joinLow hv' hu' M' (f.φ.φ y) := fun y => congrArg (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv' hu' M').low (h1 y)
  have k2 : ∀ y, Ψ.φ.φ (joinUpp hv hu M y) = joinUpp hv' hu' M' (g.φ.φ y) := fun y => congrArg (coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv' hu' M').upp (h2 y)
  refine ⟨f, g, M', Ψ.symm.trans Φ, hM, fun y => ?_, fun y => ?_⟩
  · obtain ⟨y, rfl⟩ := f₀.φ.φ.surjective y
    change Φ.φ.φ (Ψ.φ.φ.symm (joinLow hv' hu' M' (f.φ.φ y))) = _
    refine (congrArg (fun z => Φ.φ.φ (Ψ.φ.φ.symm z)) (k1 y).symm).trans ((congrArg Φ.φ.φ (Ψ.φ.φ.symm_apply_apply _)).trans ?_)
    exact (isoOfAgree_apply (agree_joinLow hv hu M) hi Φ (image_univ.trans ri.symm) y).symm
  · obtain ⟨y, rfl⟩ := g₀.φ.φ.surjective y
    change Φ.φ.φ (Ψ.φ.φ.symm (joinUpp hv' hu' M' (g.φ.φ y))) = _
    refine (congrArg (fun z => Φ.φ.φ (Ψ.φ.φ.symm z)) (k2 y).symm).trans ((congrArg Φ.φ.φ (Ψ.φ.φ.symm_apply_apply _)).trans ?_)
    exact (isoOfAgree_apply (agree_joinUpp hv hu M) hj Φ (image_univ.trans rj.symm) y).symm

/-- An isomorphism carries the floors without trivial cylinders to each other. -/
theorem image_floorPart (Φ : Iso v β) (i : ℕ) : Φ.φ.φ '' v.floorPart i = β.floorPart i := by
  ext y
  obtain ⟨x, rfl⟩ := Φ.φ.φ.surjective y
  constructor
  · rintro ⟨x', ⟨h1, h2⟩, h⟩
    obtain rfl := Φ.φ.φ.injective h
    exact ⟨(Φ.floor _).trans h1, fun h3 => h2 ((isTrivialCyl_iso Φ _).1 h3)⟩
  · exact fun ⟨h1, h2⟩ => ⟨x, ⟨(Φ.floor x).symm.trans h1, fun h3 => h2 ((isTrivialCyl_iso Φ x).2 h3)⟩, rfl⟩

theorem range_inLow (nv : ∀ x, ¬ v.data.IsTrivialCyl x) (Φ : Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) β) : range (inLow Φ) = β.floorPart 0 := by
  rw [← image_floorPart Φ, ← range_joinLow hv hu M nv]
  exact range_comp Φ.φ.φ _

theorem range_inUpp (nu : ∀ x, ¬ u.data.IsTrivialCyl x) (Φ : Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) β) : range (inUpp Φ) = β.floorPart 1 := by
  rw [← image_floorPart Φ, ← range_joinUpp hv hu M nu]
  exact range_comp Φ.φ.φ _

/-! ## Connected parts of trivial cylinders -/

/-- **No connected part consists of trivial cylinders only.** -/
def NoCylPart (α : Building H 3 (δ.δ 0).δ) : Prop := ∀ W : Set α.dom.S, IsClopen W → (∀ x x', s(x, x') ∈ α.dom.nodes → x ∈ W → x' ∈ W) → W.Nonempty → ∃ x ∈ W, ¬ α.data.IsTrivialCyl x

theorem NoCylPart.iso (h : NoCylPart v) (Φ : Iso v β) : NoCylPart β := fun W hW hn ⟨y, hy⟩ => by
  obtain ⟨x, hx, h1⟩ := h (Φ.φ.φ ⁻¹' W) (hW.preimage Φ.φ.φ.continuous) (fun x x' hxx hx => hn _ _ ((Φ.φ.mem_nodes_iff _ _).2 hxx) hx) (by
    obtain ⟨x, rfl⟩ := Φ.φ.φ.surjective y
    exact ⟨x, hy⟩)
  exact ⟨_, hx, fun h2 => h1 ((isTrivialCyl_iso Φ x).1 h2)⟩

/-- **A joined building has no connected part of trivial cylinders**: each added cylinder is joined to `v` or `u`. -/
theorem noCylPart_join (nv : ∀ x, ¬ v.data.IsTrivialCyl x) (nu : ∀ x, ¬ u.data.IsTrivialCyl x) (M : PMatching v u) : NoCylPart (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) := by
  have hN := isCore_coreOf (k := 3) le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M
  have tv : ∀ y, ¬ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.IsTrivialCyl (joinLow hv hu M y) := fun y h => nv y (((agree_joinLow hv hu M).isTrivialCyl_iff (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).isBuilding.floor_node y).2 h)
  have tu : ∀ y, ¬ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.IsTrivialCyl (joinUpp hv hu M y) := fun y h => nu y (((agree_joinUpp hv hu M).isTrivialCyl_iff (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).isBuilding.floor_node y).2 h)
  rintro W hW hn ⟨x, hx⟩
  rcases join_pt_cases hv hu M x with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨s, y, rfl⟩ | ⟨s, y, rfl⟩
  · exact ⟨_, hx, tv y⟩
  · exact ⟨_, hx, tu y⟩
  · have hc : range (lowCylPt hv hu M s) ⊆ W := (isPreconnected_range (agree_lowCylPt hv hu M s).emb.continuous).subset_isClopen hW ⟨_, ⟨y, rfl⟩, hx⟩
    obtain ⟨z, hz⟩ := hN.e_cyl s
    have h1 := isIface_join_e (hv := hv) (hu := hu) (M := M) (cylP s)
    rw [hz] at h1
    exact ⟨_, hn _ _ h1.1 (hc ⟨CylEnd.p0, rfl⟩), tu z.1⟩
  · have hc : range (uppCylPt hv hu M s) ⊆ W := (isPreconnected_range (agree_uppCylPt hv hu M s).emb.continuous).subset_isClopen hW ⟨_, ⟨y, rfl⟩, hx⟩
    obtain ⟨z, hz⟩ := hN.exists_oldP s
    have h1 := isIface_join_e (hv := hv) (hu := hu) (M := M) (oldP z)
    rw [hz] at h1
    exact ⟨_, hn _ _ (Sym2.eq_swap ▸ h1.1) (hc ⟨CylEnd.pI, rfl⟩), tv z.1⟩

/-- Then no connected part has the invariant of a trivial cylinder. -/
theorem NoCylPart.connInv_ne (h : NoCylPart β) (c : β.dom.PieceIdx) (P : OrbitsStar H) : β.connInv c ≠ Invariants.cyl {P} := fun h1 => by
  obtain ⟨x, hx⟩ : ∃ x, β.dom.pieceOf x = c := by
    obtain ⟨t, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨x, rfl⟩ := Quot.exists_rep t
    exact ⟨x, rfl⟩
  obtain ⟨y, hy, h2⟩ := h (β.connSet c) (β.isClopen_connSet c) (fun x x' hxx hx => (β.dom.pieceOf_eq hxx).symm.trans hx) ⟨x, hx⟩
  exact h2 ((β.isBuilding.trivial_iff le_rfl (δ.δ 0).pos (β.isClopen_connSet c)).2 (congrArg Prod.fst h1) y hy)

end Building

end SFT
