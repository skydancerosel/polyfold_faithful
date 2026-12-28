import SFT.Marked.FloorOrientation

/-!
# The cut map is injective on the solutions of a face, and connected solutions with two floors

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.6, 1.7, 2.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13, 14, 18; HWZ, *Polyfold and Fredholm Theory* (2021), Definitions 2.3.8, 7.1.1.

Let `x` lie over a solution with two floors, and let the germ of variations at `x` separate the objects by their floors, as the one in `exists_orientedProduct_lists`.

* **`PerturbationOver.exists_injOn_cut`**: near `x`, two solutions `y`, `y'` of the face with `cut_v(y) = cut_v(y')`, `cut_u(y) = cut_u(y')` are equal;
* `PerturbationOver.exists_injOn_cut_join`: the same at a solution `join v u M`, where the condition on the trivial cylinders always holds;
* `Building.nonempty_dom_of_isConn`, **`ConsistentPerturbation.exists_join_of_isConn`**: a connected solution with two floors is `join v u M` with `v`, `u` its floors without trivial cylinders, and `M` is not empty.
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

open SmallDiskStructure BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem.EndBundle Building StrongBundle MPolyfold Polyfold.GroupoidalCategory Polyfold.GCT
open SFT.Fredholm (Ambient)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. Connected buildings with two floors -/

namespace Building

/-- **A connected joined building has a matched end**: if no ends are matched, the lower building with the cylinders over it is a union of pieces. The buildings `v`, `u` may have several pieces. -/
theorem nonempty_dom_of_isConn {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u} (hc' : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls.IsConn) : M.dom.Nonempty := by
  let N := coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M
  have hM : IsCore N M := isCore_coreOf le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M
  have hc : ∀ x y, (stack le_rfl (δ.δ 0).pos N).dom.pieceOf x = (stack le_rfl (δ.δ 0).pos N).dom.pieceOf y := isConn_iff.1 hc'
  by_contra hne
  have hz : ∀ z, z ∉ M.dom := fun z hz => hne ⟨z, hz⟩
  let U : Set (stack le_rfl (δ.δ 0).pos N).dom.S := range (fun y => N.low (old M.lowP le_rfl (δ.δ 0).pos hv y)) ∪ ⋃ s, range fun y => N.upp (cyl M.uppP le_rfl (δ.δ 0).pos hu s y)
  have hU : IsClopen U := (agree_lowOld N).emb.isClopen_range.union (isClopen_iUnion_of_finite fun s => (agree_uppCyl N s).emb.isClopen_range)
  obtain ⟨x₀, -, -⟩ := v.isBuilding.nontrivial 0 (Nat.zero_le _)
  obtain ⟨y₀, -, -⟩ := u.isBuilding.nontrivial 0 (Nat.zero_le _)
  have h1 : U = univ := by
    refine eq_univ_of_nodes hc hU ⟨_, Or.inl ⟨x₀, rfl⟩⟩ fun x x' hxx hx => ?_
    rcases hx with ⟨y, rfl⟩ | hx
    · rcases N.cases x' with ⟨y', rfl⟩ | ⟨y', rfl⟩
      · obtain ⟨w, rfl⟩ := (agree_old M.lowP le_rfl (δ.δ 0).pos hv).node_mem y y' ⟨N.mem_nodes_low.1 hxx, rfl⟩
        exact Or.inl ⟨w, rfl⟩
      · obtain ⟨z, h2, rfl⟩ := node_cross hxx
        have h4 : old M.lowP le_rfl (δ.δ 0).pos hv y ∈ (plus M.lowP le_rfl (δ.δ 0).pos hv).data.pos := h2 ▸ z.2
        obtain rfl : z = oldP ⟨y, h4⟩ := Subtype.ext h2.symm
        obtain ⟨s, hs⟩ := hM.e_free _ (hz ⟨y, h4⟩)
        rw [hs]
        exact Or.inr (mem_iUnion.2 ⟨s, CylEnd.pI, rfl⟩)
    · obtain ⟨s, y, rfl⟩ := mem_iUnion.1 hx
      rcases N.cases x' with ⟨y', rfl⟩ | ⟨y', rfl⟩
      · obtain ⟨z, rfl, h2⟩ := node_cross (N := N) (x := y') (y := cyl M.uppP le_rfl (δ.δ 0).pos hu s y) (by rw [Sym2.eq_swap]; exact hxx)
        have h3 : N.e z = cylN s := by
          have h4 : cyl M.uppP le_rfl (δ.δ 0).pos hu s y ∈ (plus M.uppP le_rfl (δ.δ 0).pos hu).data.neg := h2 ▸ (N.e z).2
          exact Subtype.ext (h2.symm.trans (congrArg _ ((mem_neg_cyl s y).1 h4)))
        obtain ⟨w, hw⟩ := hM.exists_oldP s
        rw [N.e.injective (h3.trans hw.symm)]
        exact Or.inl ⟨w.1, rfl⟩
      · exact (not_node_cyl le_rfl (δ.δ 0).pos hu M.uppP (N.mem_nodes_upp.1 hxx)).elim
  rcases (Set.ext_iff.1 h1 (N.upp (old M.uppP le_rfl (δ.δ 0).pos hu y₀))).2 (mem_univ _) with ⟨y, h2⟩ | h2
  · exact N.low_ne_upp _ _ h2
  · obtain ⟨s, y, h2⟩ := mem_iUnion.1 h2
    exact old_ne_cyl _ _ _ (N.upp_injective h2).symm

variable [CompactSpace Q]

/-- **A connected building with two floors and standard trivial cylinders is joined from its floors along a matching which is not empty.** The floors `v`, `u` are taken without their trivial cylinders. -/
theorem exists_join_of_isConn {α : Building H 3 (δ.δ 0).δ} (ht : α.data.top = 1) (hs : StdCyl α) (hc : α.cls.IsConn) :
    ∃ (hv : (α.floorBlock (Nat.zero_le _)).data.top = 0) (hu : (α.floorBlock ht.ge).data.top = 0) (M : PMatching (α.floorBlock (Nat.zero_le _)) (α.floorBlock ht.ge)), M.dom.Nonempty ∧ Nonempty (Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) α) := by
  obtain ⟨M, ⟨Φ⟩⟩ := exists_join_iso_floorBlock (α := α) (top_floorBlock (Nat.zero_le _)) (top_floorBlock ht.ge) ht hs (noCylPart_of_isConn hc).connInv_ne (Building.Iso.refl _) (Building.Iso.refl _)
  have hc' : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt (top_floorBlock (Nat.zero_le _)) (top_floorBlock ht.ge) M).cls.IsConn := by
    rw [← cls_iso Φ le_rfl (δ.δ 0).pos (δ.δ 0).lt]
    exact hc
  exact ⟨top_floorBlock _, top_floorBlock _, M, nonempty_dom_of_isConn hc', ⟨Φ⟩⟩

end Building

/-! ## 2. The cut map -/

variable [CompactSpace Q] [HasProperEmbedding E Q] {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0}

namespace ConsistentPerturbation

variable (h : ConsistentPerturbation R 𝒰 Λ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hs' : IsSection R.S.A.P R.F)

include h in
/-- **Connected solutions with two floors are joined buildings**: the floors `v`, `u` are solutions without trivial cylinders, and at least one end is matched. So `exists_orientedProduct_lists` applies at all objects over such a solution. -/
theorem exists_join_of_isConn {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) (ht : α.data.top = 1) (hc : α.cls.IsConn) :
    ∃ (v u : Building H 3 (δ.δ 0).δ) (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u), IsSolutionFor 𝒰 Λ v ∧ IsSolutionFor 𝒰 Λ u ∧ (∀ z, ¬ v.data.IsTrivialCyl z) ∧ (∀ z, ¬ u.data.IsTrivialCyl z) ∧ M.dom.Nonempty ∧
      IsSolutionFor 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) ∧ buildingClass δ α = buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) := by
  have hfl := h.isSolutionFor_iff_floors.1 hα
  obtain ⟨hv, hu, M, hM, ⟨Φ⟩⟩ := Building.exists_join_of_isConn ht hfl.1.stdCyl hc
  exact ⟨_, _, hv, hu, M, hfl.2 _ _, hfl.2 _ _, not_isTrivialCyl_floorBlock _, not_isTrivialCyl_floorBlock _, hM, hα.iso ⟨Φ.symm⟩, buildingClass_eq.2 ⟨Φ.symm⟩⟩

end ConsistentPerturbation

/-- **A solution with two floors which splits at its floors and has no connected part of trivial cylinders is a joined building**: the floors `v`, `u` are solutions without trivial cylinders. The building need not be connected, and the matching may be empty. -/
theorem IsFloorSplit.exists_join {α : Building H 3 (δ.δ 0).δ} (hsp : IsFloorSplit 𝒰 Λ α) (hα : IsSolutionFor 𝒰 Λ α) (ht : α.data.top = 1) (hc : NoCylPart α) :
    ∃ (hv : (α.floorBlock (Nat.zero_le _)).data.top = 0) (hu : (α.floorBlock ht.ge).data.top = 0) (M : PMatching (α.floorBlock (Nat.zero_le _)) (α.floorBlock ht.ge)), IsSolutionFor 𝒰 Λ (α.floorBlock (Nat.zero_le _)) ∧ IsSolutionFor 𝒰 Λ (α.floorBlock ht.ge) ∧
      Nonempty (Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) α) := by
  have hfl := hsp.solution_iff.1 hα
  obtain ⟨M, h1⟩ := exists_join_iso_floorBlock (α := α) (top_floorBlock (Nat.zero_le _)) (top_floorBlock ht.ge) ht hfl.1.stdCyl hc.connInv_ne (Building.Iso.refl _) (Building.Iso.refl _)
  exact ⟨top_floorBlock _, top_floorBlock _, M, hfl.2 _ _, hfl.2 _ _, h1⟩

namespace PerturbationOver

variable (h : PerturbationOver R 𝒰 Λ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hs' : IsSection R.S.A.P R.F)

variable {ι : Type} [Fintype ι] {x : R.S.A.X.PObj.Level 1} {𝒥 : Type} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {xb : 𝒥 → R.S.A.X.PObj.Level 1}
  {𝔤 : VarGerm R.S.A x xb fun _ : CylPt (T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι} {S : ScOperator 𝔤.c.φ.model.E 𝔤.V} {bv bu : 𝒥}

include h hR hs' in
/-- **The cut map is injective on the solutions of the face near `x`**: let `x` lie over a solution with two floors which has no connected part of trivial cylinders, and let the germ separate the objects by their floors. Then two solutions of the face near `x` with the same images under `cut_u` and `cut_v` are equal. -/
theorem exists_injOn_cut {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) (hsp : SplitsAtFloors 𝒰 Λ α) (ht : α.data.top = 1) (hc : NoCylPart α) (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (hall : ∀ b, b = bu ∨ b = bv) (hS : 𝔤.IsCut S) (hsep : SeparatesFloors T 𝔤) :
    ∃ W ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 x), InjOn (fun a => (𝔤.cut S bu a, 𝔤.cut S bv a)) {a | a ∈ W ∧ R.S.A.X.PObj.degIndex a = 1 ∧ 0 < pullΛ R Λ (R.F a)} := by
  have hdx : R.S.A.X.PObj.degIndex (R.S.A.X.PObj.levelVal 1 x) = 1 := (degIndex_eq_top hx).trans ht
  obtain ⟨f⟩ := buildingClass_eq.1 (hx.symm.trans (buildingClass_bld T T.mem).symm)
  have hU : ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 x), R.g a ∈ 𝒰 := (R.isOpen_over h.isOpen).mem_nhds (show R.g _ ∈ 𝒰 from hx ▸ hα.1)
  have hV : ∀ᶠ a in 𝓝 (R.S.A.X.PObj.levelVal 1 x), a ∈ T.V := T.iso.base.isOpen_source.mem_nhds T.mem
  refine ⟨_, hS.eventually_pt.and (hU.and (hV.and (hsp.eventually hx))), ?_⟩
  -- the trivial cylinders of a solution are holomorphic
  have key : ∀ a, R.g a ∈ 𝒰 → a ∈ T.V → (∀ γ : Building H 3 (δ.δ 0).δ, R.g a = buildingClass δ γ → γ.data.top = α.data.top → IsFloorSplit 𝒰 Λ γ) → R.S.A.X.PObj.degIndex a = 1 → 0 < pullΛ R Λ (R.F a) → (T.bld a).CylHolomorphic := fun a h1 h2 h5 h6 h3 => by
    have h4 := (buildingClass_bld T h2).symm
    rw [pullΛ_section hR hs' Λ h4] at h3
    exact ((h5 _ h4 ((degIndex_eq_top h4).symm.trans (h6.trans ht.symm))).solution_iff.1 ⟨h4 ▸ h1, h3⟩).1
  rintro a ⟨⟨⟨a1, a2⟩, a3, a4, a7⟩, a5, a6⟩ a' ⟨⟨⟨b1, b2⟩, b3, b4, b7⟩, b5, b6⟩ heq
  have ha := a2 (a5.trans hdx.symm)
  have hb := b2 (b5.trans hdx.symm)
  have heq' := Prod.mk.inj heq
  have h1 := hsep (f.top.trans ht) (hc.iso f) ((hsp.self.solution_iff.1 hα).1.iso f) (𝔤.coord S a) a1.2 (𝔤.coord S a') b1.2 (by rw [ha]; exact key a a3 a4 a7 a5 a6) (by rw [hb]; exact key a' b3 b4 b7 b5 b6) fun b => by
    rcases hall b with rfl | rfl
    exacts [heq'.1, heq'.2]
  rw [← ha, ← hb, h1]

include h hR hs' in
/-- **The cut map is injective on the solutions of the face near an object over a solution `join v u M`**, for the germs of `exists_orientedProduct_lists`. No condition on the cylinders is needed: each cylinder of a joined building is attached to `v` or `u`. -/
theorem exists_injOn_cut_join {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u} (hα : IsSolutionFor 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) (hsp : SplitsAtFloors 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M))
    (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))} (hg : IsFloorGerm hv hu M T Tb 𝔤 bv bu) (hS : 𝔤.IsCut S) (hsep : SeparatesFloors T 𝔤) :
    ∃ W ∈ 𝓝 (R.S.A.X.PObj.levelVal 1 x), InjOn (fun a => (𝔤.cut S bu a, 𝔤.cut S bv a)) {a | a ∈ W ∧ R.S.A.X.PObj.degIndex a = 1 ∧ 0 < pullΛ R Λ (R.F a)} :=
  h.exists_injOn_cut hR hs' hα hsp rfl (noCylPart_join hg.nv hg.nu M) hx hg.all hS hsep

end PerturbationOver

end SFT
