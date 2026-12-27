import SFT.Perturbation.PieceLimitsVisible

/-!
# Buildings near `p` whose interfaces are glued, and an example with a dropped cylinder

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 2.4 and 12.3; blueprint for the consistent perturbations, D1.10.

The hypotheses of the statements on the pieces of the buildings near `p` can be satisfied, with interfaces which are glued and trivial cylinders which are removed.

* **`exists_glued_member_pieceFam`**, **`ChartData.exists_glued_member`**: arbitrarily near the centre there are members for which all interfaces are glued.
* **`isPieceAt_of_glued`**: for such a member and a range `W` of all floors, the points over `W` form a part (`IsPieceAt`).
* **`exists_glued_dropped_example`**: over every periodic orbit there is a building `p` with holomorphic trivial cylinders, and a range `W` of its floors with a trivial cylinder on a floor which is dropped, next to an interface in `W`; near `p` there are buildings for which all interfaces are glued.
* `exists_tendsto_cylGap_example`: on the same building, a case of `tendsto_cylGap`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace SFT

open BuildingData NodedSurface BuildingDisks SmallDiskStructure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-! ## 1. Members with glued interfaces -/

section Members

variable [CompactSpace Q] {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)}

/-- **Arbitrarily near the centre there are members for which all interfaces are glued**, if the discs are small. -/
theorem exists_glued_member_pieceFam (hB : B.IsBuilding 3 (δ.δ 0).δ) : ∃ V : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S, (∀ z, V z ∈ 𝓝 z) ∧
    ∀ A : PieceFam hB, (∀ z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, (A.𝓕.𝔅.chart z).symm '' closedBall 0 1 ⊆ V z) → ∀ U ∈ 𝓝 A.center, ∃ p ∈ U, IsMember A.𝓕 A.L A.β p ∧ ∀ m, p.1.1 m ≠ 0 := by
  obtain ⟨V, hV, h⟩ := exists_isBuilding_values hB
  refine ⟨V, hV, fun A hA U hU => ?_⟩
  have hv : A.v₀ ∈ tgtSet A.𝓕.𝔅 A.L hB (range A.L.emb) := fun y hy => ⟨B.u y, (congrArg Prod.snd (A.h₀.1 y hy)).symm⟩
  have h1 := (h A.𝓕 hA A.L A.R A.hβ A.h₀).and (hU : ∀ᶠ p in 𝓝 A.center, p ∈ U)
  have h2 : ∀ᶠ x in 𝓝 (((0 : Fin B.top → ℝ), (0 : FloorNode B → ℂ), A.v₀) : (GSp δ hB A.N) 0), _ := (Continuous.prodMk_left (0 : A.𝓕.DefPar)).continuousAt.eventually h1
  have h3 := eventually_tgtDom (hβ := A.hβ) (𝔅 := A.𝓕.𝔅) (R := A.R) (hB := hB) hv (h2.and ((isOpen_glueOpen hB).mem_nhds (mem_glueDom_of_zero (hB := hB) rfl rfl).1))
  have h4 : Tendsto (fun t : ℝ => (((fun _ => t : Fin B.top → ℝ), (0 : FloorNode B → ℂ), A.v₀) : (GSp δ hB A.N) 0)) (𝓝[>] 0) (𝓝 (((0 : Fin B.top → ℝ), (0 : FloorNode B → ℂ), A.v₀) : (GSp δ hB A.N) 0)) := by
    have h5 : Continuous fun t : ℝ => (((fun _ => t : Fin B.top → ℝ), (0 : FloorNode B → ℂ), A.v₀) : (GSp δ hB A.N) 0) := (continuous_pi fun _ => continuous_id).prodMk continuous_const
    exact (h5.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, h5, ht⟩ := ((h4.eventually h3).and self_mem_nhdsWithin).exists
  have ht : 0 < t := ht
  obtain ⟨h6, ⟨h7, h8⟩, h9⟩ := h5 fun _ => ht.le
  set y := tgt A.hβ A.𝓕.𝔅 A.R hB (((fun _ => t : Fin B.top → ℝ), (0 : FloorNode B → ℂ), A.v₀) : (GSp δ hB A.N) 0) with hy
  have hr : ∀ m, y.1 m = t := fun _ => rfl
  have h0 : ∀ m, 0 ≤ y.1 m := fun m => (hr m).symm ▸ ht.le
  have hyd : y ∈ glueDom hB := ⟨h9, h0⟩
  let p : (A.𝓕.PSp A.N hB) 0 := (y, 0)
  have hk := A.𝓕.agrees_parO p
  have hval : ∀ q ∈ MultiDisks.dom A.𝓕.𝔅.𝒟 (gluePar p.1), q ∉ B.punct → (glueAt A.β A.𝓕.𝔅 A.L hk p.1 q).2 ∈ range A.L.emb := fun q hq hqp =>
    glueAt_mem_of_tgt_eq (hβ := A.hβ) (R := A.R) hk (tgt_mem hk h6) (tgt_tgt hk h6) hq hqp
  refine ⟨p, h8, ⟨hyd, h7 h0 hval, fun ζ hζ => ?_⟩, fun m => ((hr m).trans_ne ht.ne')⟩
  obtain ⟨q, hq, rfl⟩ := MultiDisks.exists_rep hk ζ
  refine hval q hq fun h1 => hζ ?_
  rw [glueBuilding_punct hk hyd]
  exact ⟨q, ⟨h1, hq⟩, rfl⟩

/-- All floors are glued to one floor. -/
theorem floorIndex_eq_zero {k : ℕ} {r : Fin k → ℝ} (hr : ∀ m, r m ≠ 0) (i : ℕ) : floorIndex r i = 0 :=
  Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun m _ h => hr m h.2)

/-- **The points over a range of all floors**, if all interfaces are glued: they are a part of the member. -/
theorem isPieceAt_of_glued {hB : B.IsBuilding 3 (δ.δ 0).δ} {P F : Set (NodedSurface.sigma Y).S} {𝓕 : BuildingFamily B P F} {N : ℕ} {L : BaseLoops B N} {β : ℝ → ℝ} {p : (𝓕.PSp N hB) 0} (hp : IsMember 𝓕 L β p)
    (ha : SameAreas (𝓕.agrees_parO p) H B.u (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).u) (hr : ∀ m, p.1.1 m ≠ 0) {W : Set (NodedSurface.sigma Y).S} (hW : B.IsRange W 0 B.top) (hne : ∃ y ∈ W, ¬ B.IsTrivialCyl y) :
    IsPieceAt 𝓕 L β W 0 B.top p := by
  classical
  have hk := 𝓕.agrees_parO p
  have hS := hB.isShape
  have key : ∀ z z', s(z, z') ∈ (NodedSurface.sigma Y).nodes → z ∈ W → z' ∈ W := fun z z' hz hzW => by
    rcases hB.floor_node z z' hz with h1 | h1 | h1
    · exact hW.node _ _ ⟨hz, h1⟩ hzW
    · by_contra h2
      have h3 := hW.pos z hzW (.inr ⟨_, h1⟩) fun w hw hwW => h2 (eq_of_nodes h1.1 hw.1 ▸ hwW)
      have h4 := hS.floor_le z'
      have h5 := h1.2
      omega
    · by_contra h2
      have h3 := hW.neg z hzW (.inr ⟨_, h1⟩) fun w hw hwW => h2 (eq_of_nodes hz (Sym2.eq_swap ▸ hw.1) ▸ hwW)
      have h5 := h1.2
      omega
  obtain ⟨g, hg, hgp⟩ := MultiDisks.exists_descend hk (f := fun y => decide (y ∈ W)) ((IsLocallyConstant.iff_isOpen_fiber (f := fun y => decide (y ∈ W))).2 fun b => by
      cases b
      · convert hW.clopen.compl.isOpen using 1; ext y; simp
      · convert hW.clopen.isOpen using 1; ext y; simp) fun z z' hz _ => decide_eq_decide.2 ⟨key z z' hz, key z' z (Sym2.eq_swap ▸ hz)⟩
  have hV : 𝓕.prP p '' (W ∩ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p.1)) = {ζ | g ζ = true} := by
    ext ζ
    constructor
    · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
      exact (hgp y h2).trans (decide_eq_true h1)
    · intro h1
      obtain ⟨y, hy, rfl⟩ := MultiDisks.exists_rep hk ζ
      exact ⟨y, ⟨of_decide_eq_true ((hgp y hy).symm.trans h1), hy⟩, rfl⟩
  have hmem : ∀ y ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p.1), 𝓕.prP p y ∈ 𝓕.prP p '' (W ∩ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p.1)) ↔ y ∈ W := fun y hy => by
    rw [hV]
    exact ⟨fun h1 => of_decide_eq_true ((hgp y hy).symm.trans h1), fun h1 => (hgp y hy).trans (decide_eq_true h1)⟩
  have hcl : IsClopen (𝓕.prP p '' (W ∩ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p.1))) := hV ▸ ⟨hg.isClosed_fiber true, hg.isOpen_fiber true⟩
  have hfl : ∀ ζ, (glueBuilding β 𝓕.𝔅 L hk p.1).floor ζ = 0 := fun ζ => by
    obtain ⟨y, hy, rfl⟩ := MultiDisks.exists_rep hk ζ
    exact (glueBuilding_floor hk hp.dom hy).trans (floorIndex_eq_zero hr _)
  refine ⟨hp.dom.2, ⟨fun m hm => ?_, fun m _ _ _ => hr m⟩, hp.isBuilding, hp.value, ?_⟩
  · have := m.2; omega
  rw [floorIndex_eq_zero hr, floorIndex_eq_zero hr]
  refine ⟨hcl, fun ζ ζ' h1 h2 => ?_, le_rfl, fun _ _ => Nat.zero_le _, fun ζ _ => (hfl ζ).le, fun ζ _ _ _ => hfl ζ, fun ζ _ _ _ => hfl ζ, fun i _ hi => ?_⟩
  · obtain ⟨z, z', hz, h0, rfl, rfl⟩ := (MultiDisks.mem_nodes_glued hk).1 h1.1
    obtain ⟨h3, h4⟩ := mem_core_of_nodes (𝒟 := 𝓕.𝔅.𝒟) hz h0
    exact (hmem z' (MultiDisks.core_subset_dom h4)).2 (key z z' hz ((hmem z (MultiDisks.core_subset_dom h3)).1 h2))
  · by_contra h1
    push Not at h1
    obtain ⟨y, hy, hy0⟩ := hne
    exact hy0 ((trivial_iff_glued hk hp.isBuilding ha hW.clopen hcl hmem).1 (fun ζ hζ => h1 ζ hζ ((hfl ζ).trans (Nat.le_zero.1 hi).symm)) y hy)

end Members

/-- **Arbitrarily near the centre of a chart there are members for which all interfaces are glued.** -/
theorem ChartData.exists_glued_member [CompactSpace Q] (X : ChartData δ) {U : Set (X.Sp 0)} (hU : U ∈ 𝓝 X.center) : ∃ x ∈ U, x ∈ X.O ∧ ∀ m, x.1.1 m ≠ 0 := by
  obtain ⟨V, hV, h⟩ := exists_glued_member_pieceFam X.hB
  obtain ⟨A, hA⟩ := exists_pieceFam X.hB X.hβ hV
  have hT : IsTests (Building.Iso.refl (bld X.hB)) (T := Empty) (fun t => t.elim) (fun t => t.elim) := ⟨fun t => t.elim, fun t => t.elim, fun t => t.elim, fun t => t.elim⟩
  obtain ⟨ℓ, h1⟩ := exists_near_member A.hβ A.h₀ X (Building.Iso.refl _) hU 0 hT
  obtain ⟨p, h2, hp, hr⟩ := h A hA _ h1
  obtain ⟨x, hxU, hx, e, -⟩ := h2 hp
  refine ⟨x, hxU, hx, fun m h0 => ?_⟩
  have h3 : floorIndex x.1.1 X.B.top = floorIndex p.1.1 X.B.top := e.top
  rw [floorIndex_eq_zero hr] at h3
  have h4 := floorIndex_succ_of_eq h0
  have h5 := floorIndex_mono x.1.1 (show (m : ℕ) + 1 ≤ X.B.top from m.2)
  omega

/-! ## 2. The example -/

/-- The tower of three cylinders with two marked points has holomorphic trivial cylinders. -/
theorem cylHolomorphic_exData [CompactSpace Q] {P : orbits H} {γ : EmbeddedLoop E Q} (q₀ : Q) (hγ : γ ∈ P.1.reps) : (⟨_, exData q₀ hγ, isBuilding_exData q₀ hγ le_rfl _⟩ : Building H 3 (δ.δ 0).δ).CylHolomorphic := fun x hx => by
  have ht : (towerData q₀ 2 hγ).IsTrivialCyl x := ((BuildingData.isTrivialCyl_addMarks (disjoint_exMarks q₀ hγ) x).1 hx).1
  by_cases h : x ∈ ((⟨_, exData q₀ hγ, isBuilding_exData q₀ hγ le_rfl _⟩ : Building H 3 (δ.δ 0).δ).ends δ).pts
  · exact crForm_of_mem h
  · have h1 := not_or.1 fun h' => h (Building.mem_pts_ends.2 h')
    refine ContinuousLinearMap.ext fun v => ?_
    refine (Building.crSection_apply h1.1 h1.2 v).trans ?_
    have h2 := Building.isHolomorphicAt_tower (J := J) P hγ q₀ 2 (x := x) h1.1 ht v
    have h3 : ∀ v, J.Jtilde ((towerData q₀ 2 hγ).u x) (J.Jtilde ((towerData q₀ 2 hγ).u x) v) = -v := J.toCylJ.sq _
    change (1 / 2 : ℝ) • ((towerSurface 2).tmap (E := E) (towerData q₀ 2 hγ).a (towerData q₀ 2 hγ).u x v + J.Jtilde ((towerData q₀ 2 hγ).u x) ((towerSurface 2).tmap (E := E) (towerData q₀ 2 hγ).a (towerData q₀ 2 hγ).u x ((towerSurface 2).j.J x v))) = 0
    rw [h2, h3, add_neg_cancel, smul_zero]

/-- **The statements on the pieces near `p` are not empty.** Over every periodic orbit there are a building `p` with holomorphic trivial cylinders and a range `W` of all its floors, not of trivial cylinders only, with a trivial cylinder on a floor which is dropped and an interface in `W` at its negative puncture. For every chart at `p`,
arbitrarily near its centre there are members for which all interfaces are glued; and for all natural families with small discs, arbitrarily near the centre there are members for which all interfaces are glued and the points over `W` are a part (`IsPieceAt`). -/
theorem exists_glued_dropped_example [CompactSpace Q] {P : orbits H} {γ : EmbeddedLoop E Q} (q₀ : Q) (hγ : γ ∈ P.1.reps) :
    ∃ (p : Building H 3 (δ.δ 0).δ) (W : Set p.dom.S), p.CylHolomorphic ∧ p.data.IsRange W 0 p.data.top ∧ (∃ y ∈ W, ¬ p.data.IsTrivialCyl y) ∧ (∃ q z w, q ∈ W ∧ p.data.IsCylPair q z ∧ p.data.IsDropped W (p.data.floor q) ∧ w ∈ W ∧ p.data.IsIface w q) ∧
      ∀ (X : ChartData δ) (Φ : Building.Iso p (X.glued X.center X.center_mem)), (∀ U ∈ 𝓝 X.center, ∃ x ∈ U, x ∈ X.O ∧ ∀ m, x.1.1 m ≠ 0) ∧
        ∃ A : PieceFam (partBase_isBuilding Φ), ∀ U ∈ 𝓝 A.center, ∃ p' ∈ U, IsMember A.𝓕 A.L A.β p' ∧ (∀ m, p'.1.1 m ≠ 0) ∧ IsPieceAt A.𝓕 A.L A.β ((readIso Φ).φ.φ ⁻¹' W) 0 p.data.top p' := by
  let p : Building H 3 (δ.δ 0).δ := ⟨_, exData q₀ hγ, isBuilding_exData q₀ hγ le_rfl _⟩
  have hW : p.data.IsRange (exRange : Set (towerSurface 2).S) 0 p.data.top := isRange_exData q₀ hγ
  have hne : ∃ y ∈ (exRange : Set (towerSurface 2).S), ¬ p.data.IsTrivialCyl y := ⟨cp 0 zeroS, ⟨0, zeroS, rfl⟩, not_isTrivialCyl_exData q₀ hγ 0 (by decide) _⟩
  have hi : p.data.IsIface (cp 0 zeroS) (cp 1 inftyS) := (tower_iface P γ q₀ 2 _ _).2 ⟨0, rfl, rfl⟩
  have hdr : p.data.IsDropped (exRange : Set (towerSurface 2).S) (p.data.floor (cp 1 inftyS)) := not_kept_exData q₀ hγ
  have hcp : p.data.IsCylPair (cp 1 inftyS) (cp 1 zeroS) := by
    have hC : connectedComponent (α := (towerSurface 2).S) (cp 1 inftyS) = range (cp 1) := component_sp (I := TowerIndex 2) (1, false) inftyS
    refine ⟨(tower_negAll P γ q₀ 2).symm.subset ⟨1, rfl⟩, (tower_posAll P γ q₀ 2).symm.subset ⟨1, rfl⟩, hC.superset ⟨_, rfl⟩, ?_⟩
    by_contra h
    exact hdr ⟨cp 1 inftyS, ⟨1, inftyS, rfl⟩, rfl, h⟩
  refine ⟨p, exRange, cylHolomorphic_exData q₀ hγ, hW, hne, ⟨_, _, _, ⟨1, inftyS, rfl⟩, hcp, hdr, ⟨0, zeroS, rfl⟩, hi⟩, fun X Φ => ⟨fun U hU => X.exists_glued_member hU, ?_⟩⟩
  obtain ⟨V, hV, h⟩ := exists_glued_member_pieceFam (partBase_isBuilding Φ)
  obtain ⟨Va, hVa, harea⟩ := exists_areas_near (δ := δ) (partBase_isBuilding Φ)
  obtain ⟨A, hA⟩ := exists_pieceFam (partBase_isBuilding Φ) X.hβ (U := fun z => V z ∩ Va z) fun z => inter_mem (hV z) (hVa z)
  refine ⟨A, fun U hU => ?_⟩
  obtain ⟨p', ⟨h1, h2⟩, h3, h4⟩ := h A (fun z hz => (hA z hz).trans inter_subset_left) _ (inter_mem hU (harea A.𝓕 (fun z hz => (hA z hz).trans inter_subset_right) A.L A.hβ A.h₀))
  obtain ⟨y, hy, hy0⟩ := hne
  refine ⟨p', h1, h3, h4, isPieceAt_of_glued h3 (h2 h3) h4 (isRange_pull _ hW) ⟨(readIso Φ).φ.φ.symm y, ?_, fun h5 => hy0 ?_⟩⟩
  · change (readIso Φ).φ.φ ((readIso Φ).φ.φ.symm y) ∈ (exRange : Set (towerSurface 2).S)
    rw [(readIso Φ).φ.φ.apply_symm_apply]
    exact hy
  · have h6 := (isTrivialCyl_pull _ (readIso Φ).φ _).1 h5
    exact ((readIso Φ).φ.φ.apply_symm_apply y) ▸ h6

/-- **A case of `tendsto_cylGap`**: over every periodic orbit there are a building, a natural family at it, and two pairs of punctures `z`, `z₁` at interfaces which are joined by a trivial cylinder, an orbit cylinder with coordinates `φ`, `φ'`; the differences of the constants and of the phases converge to `0` and to an integer at the centre of the family. -/
theorem exists_tendsto_cylGap_example [CompactSpace Q] (δ : WeightSequence J) {P : orbits H} {γ : EmbeddedLoop E Q} (q₀ : Q) (hγ : γ ∈ P.1.reps) :
    ∃ (I : Type) (_ : Fintype I) (Y : I → NodalSurface 0) (B : BuildingData H (NodedSurface.sigma Y)) (hB : B.IsBuilding 3 (δ.δ 0).δ) (A : PieceFam hB) (z z₁ : IfacePair B) (φ φ' : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ),
      B.IsCylPair z.1.2 z₁.1.1 ∧ B.IsOrbitCyl z₁.1.1 z.1.2 ∧ (NodedSurface.sigma Y).IsCylCoord z₁.1.1 z.1.2 φ φ' ∧ ∃ m : ℤ, Tendsto (fun p : (A.𝓕.PSp A.N hB) 0 => cylGap A.𝓕.𝔅 φ φ' z z₁ (ZSp.par p.1.2.2)) (𝓝 A.center) (𝓝 (0, (m : ℝ))) := by
  let p : Building H 3 (δ.δ 0).δ := ⟨_, exData q₀ hγ, isBuilding_exData q₀ hγ le_rfl _⟩
  obtain ⟨X, -, ⟨Φ⟩⟩ := Perturbation.exists_center p
  obtain ⟨A, -⟩ := exists_pieceFam (partBase_isBuilding Φ) X.hβ (U := fun _ => univ) fun _ => univ_mem
  obtain ⟨a, ha⟩ := (readIso Φ).φ.surjective (cp 0 zeroS)
  obtain ⟨b, hb⟩ := (readIso Φ).φ.surjective (cp 1 inftyS)
  obtain ⟨b', hb'⟩ := (readIso Φ).φ.surjective (cp 1 zeroS)
  obtain ⟨c, hc⟩ := (readIso Φ).φ.surjective (cp 2 inftyS)
  have hz : (partBase Φ).IsIface a b := (isIface_pull _ _ _ _).2 (by rw [ha, hb]; exact (tower_iface P γ q₀ 2 _ _).2 ⟨0, rfl, rfl⟩)
  have hz₁ : (partBase Φ).IsIface b' c := (isIface_pull _ _ _ _).2 (by rw [hb', hc]; exact (tower_iface P γ q₀ 2 _ _).2 ⟨1, rfl, rfl⟩)
  have hcp : (partBase Φ).IsCylPair b b' := (isCylPair_pull _ _ _).2 (by
    rw [hb, hb']
    have hC : connectedComponent (α := (towerSurface 2).S) (cp 1 inftyS) = range (cp 1) := component_sp (I := TowerIndex 2) (1, false) inftyS
    refine ⟨(tower_negAll P γ q₀ 2).symm.subset ⟨1, rfl⟩, (tower_posAll P γ q₀ 2).symm.subset ⟨1, rfl⟩, hC.superset ⟨_, rfl⟩, ?_⟩
    by_contra h
    exact not_kept_exData q₀ hγ ⟨cp 1 inftyS, ⟨1, inftyS, rfl⟩, rfl, h⟩)
  have ho := isOrbitCyl_partBase Φ (cylHolomorphic_exData q₀ hγ) _ _ hcp
  have hO : (partBase Φ).orbit b' = (partBase Φ).orbit b := by
    change p.data.orbit ((readIso Φ).φ.φ b') = p.data.orbit ((readIso Φ).φ.φ b)
    rw [hb, hb']
    exact (tower_orbit P γ q₀ 2 ((tower_punct P γ q₀ 2 _).2 ⟨1, Or.inl rfl⟩)).trans (tower_orbit P γ q₀ 2 ((tower_punct P γ q₀ 2 _).2 ⟨1, Or.inr rfl⟩)).symm
  obtain ⟨φ, φ', hφ, -⟩ := id ho
  refine ⟨X.I, inferInstance, X.Y, partBase Φ, partBase_isBuilding Φ, A, ⟨(a, b), hz⟩, ⟨(b', c), hz₁⟩, φ, φ', hcp, ho, hφ, ?_⟩
  exact tendsto_cylGap A.h₀ A.loops ho hO hφ (((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_fst)) : Continuous fun q : (A.𝓕.PSp A.N (partBase_isBuilding Φ)) 0 => ZSp.par q.1.2.2)).tendsto A.center)

end SFT
