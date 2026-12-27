import SFT.Building.DropCylinderCentre
import SFT.Building.BuildingTower
import SFT.Building.StabilizingPoints

/-!
# Removing trivial cylinders, 11: pieces, additional marked points, and an example

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4.

* **`DomainPart.exists_isPieceOf`**: every point of a range of floors lies on a connected piece of it.
* `BuildingData.addMarks`, **`IsBuilding.addMarks`**: a stable building with more marked points is a stable building; the trivial cylinders with an added point are not trivial cylinders any more.
* `isRange_pull`, `kept_pull`, `isCylPair_pull`, `isOrbitCyl_pull`: isomorphisms of the domains.
* **`exists_dropped_floor`**: for every periodic orbit of every stable Hamiltonian structure there are a stable building `B`, a range `W` of its floors with a floor on which `W` has only trivial cylinders, all of them orbit cylinders, and a connected piece of `W` with a component on this
  floor and a component which is not a trivial cylinder. So the hypotheses of `Building.exists_drop` and `DomainPart.exists_drop_centre` hold in a case where a cylinder is removed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev SFT.NodedSurface

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

/-! ## 1. Every point lies on a piece -/

/-- **Every point of a range of floors lies on a connected piece.** -/
theorem DomainPart.exists_isPieceOf {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {W : Set (NodedSurface.sigma Y).S} (hW : IsClopen W) {x₀ : (NodedSurface.sigma Y).S} (hx₀ : x₀ ∈ W) :
    ∃ (Z : NodalSurface 0) (D : DomainPart B Z), D.IsPieceOf W ∧ x₀ ∈ range D.ι := by
  let U : NodedSurface := (NodedSurface.sigma Y).clopen hW
  let u₀ : U.S := ⟨x₀, hx₀⟩
  let c := U.pieceOf u₀
  have h1 : NodedSurface.IsEmb (X := U) (Y := ofNodal (U.piece c)) (fun z : U.pieceSet c => z.1) := NodedSurface.isEmb_pval (X := U) (U := U.pieceSet c) (U.isClopen_piece c).1
  have h2 := ((NodedSurface.sigma Y).isEmb_incl hW).comp h1
  refine ⟨U.piece c, ⟨fun z => (NodedSurface.sigma Y).incl hW z.1, h2.emb, fun x y h => h⟩, ⟨h2, fun x => (NodedSurface.sigma Y).incl_mem hW x.1, fun x w h3 hw => ?_⟩, ⟨u₀, rfl⟩, rfl⟩
  let w' : U.S := ⟨w, hw⟩
  have h4 : s(x.1, w') ∈ U.nodes := h3
  exact ⟨⟨w', (U.pieceOf_eq h4).symm.trans x.2⟩, rfl, h4⟩

/-! ## 2. More marked points -/

namespace BuildingData

variable {X X' : NodedSurface} {B : BuildingData H X} {M : Set X.S} {k : ℕ} {δ : OrbitsStar H → ℝ}

/-- The data with the additional marked points `M`. -/
def addMarks (B : BuildingData H X) (M : Set X.S) : BuildingData H X := { B with mark := B.mark ∪ M }

theorem special_addMarks : (B.addMarks M).special = B.special ∪ M := by
  ext x; simp only [special, addMarks, mem_union]; tauto

theorem isTrivialCyl_addMarks (hM : Disjoint M B.special) (x : X.S) : (B.addMarks M).IsTrivialCyl x ↔ B.IsTrivialCyl x ∧ Disjoint M (connectedComponent x) := by
  have key : Disjoint M (connectedComponent x) → (B.addMarks M).special ∩ connectedComponent x = B.special ∩ connectedComponent x := fun h => by
    rw [special_addMarks, union_inter_distrib_right, h.inter_eq, union_empty]
  constructor
  · intro h
    obtain ⟨h0, z, hz, z', hz', h1, h2, h3⟩ := h
    have h4 : Disjoint M (connectedComponent x) := disjoint_left.2 fun y hy hyc => by
      have h5 : y ∈ ({z, z'} : Set X.S) := h2.subset ⟨by rw [special_addMarks]; exact Or.inr hy, hyc⟩
      rcases h5 with rfl | rfl
      · exact disjoint_left.1 hM hy (punct_subset_special (Or.inl hz))
      · exact disjoint_left.1 hM hy (punct_subset_special (Or.inr hz'))
    exact ⟨⟨h0, z, hz, z', hz', h1, (key h4).symm.trans h2, h3⟩, h4⟩
  · rintro ⟨⟨h0, z, hz, z', hz', h1, h2, h3⟩, h4⟩
    exact ⟨h0, z, hz, z', hz', h1, (key h4).trans h2, h3⟩

/-- **Additional marked points.** -/
theorem IsBuilding.addMarks (hB : B.IsBuilding k δ) (hf : M.Finite) (hM : Disjoint M B.special) : (B.addMarks M).IsBuilding k δ :=
  { hB with
    finite_mark := hB.finite_mark.union hf
    neg_mark := hB.neg_mark.union_right (disjoint_right.2 fun _ hx h => disjoint_left.1 hM hx (Or.inl (Or.inl (Or.inl h))))
    mark_pos := hB.mark_pos.union_left (disjoint_left.2 fun _ hx h => disjoint_left.1 hM hx (Or.inl (Or.inr h)))
    free_nodal := by
      refine disjoint_left.2 ?_
      rintro x ((h | h | h) | h) hn
      · exact disjoint_left.1 hB.free_nodal (Or.inl (Or.inl h)) hn
      · exact disjoint_left.1 hB.free_nodal (Or.inl (Or.inr h)) hn
      · exact disjoint_left.1 hM h (Or.inr hn)
      · exact disjoint_left.1 hB.free_nodal (Or.inr h) hn
    stable := fun x h1 h2 => by
      have hs : B.special ∩ connectedComponent x ⊆ (B.addMarks M).special ∩ connectedComponent x := by
        rw [special_addMarks]; exact inter_subset_inter_left _ subset_union_left
      have hfin : ((B.addMarks M).special ∩ connectedComponent x).Finite := by
        rw [special_addMarks]; exact (hB.finite_special.union hf).subset inter_subset_left
      by_cases h3 : B.IsTrivialCyl x
      · obtain ⟨y, hy, hyc⟩ := not_disjoint_iff.1 fun h4 => h1 ((isTrivialCyl_addMarks hM x).2 ⟨h3, h4⟩)
        have hy' : y ∈ (B.addMarks M).special ∩ connectedComponent x := ⟨by rw [special_addMarks]; exact Or.inr hy, hyc⟩
        obtain ⟨-, z, hz, z', hz', hne, h5, -⟩ := h3
        rcases h2 with ⟨-, h2⟩ | ⟨-, h2⟩
        · have h6 : insert y ({z, z'} : Set X.S) ⊆ (B.addMarks M).special ∩ connectedComponent x := insert_subset hy' (h5 ▸ hs)
          have h7 : y ∉ ({z, z'} : Set X.S) := fun h => disjoint_left.1 hM hy (h5.superset h).1
          have h8 := ncard_le_ncard h6 hfin
          rw [ncard_insert_of_notMem h7, ncard_pair hne] at h8
          omega
        · exact absurd hy' (h2 ▸ notMem_empty y)
      · refine hB.stable x h3 (Or.imp (fun h => ⟨h.1, (ncard_le_ncard hs hfin).trans h.2⟩) (fun h => ⟨h.1, subset_empty_iff.1 (hs.trans h.2.subset)⟩) h2)
    nontrivial := fun i hi => by
      obtain ⟨x, hx, h1⟩ := hB.nontrivial i hi
      exact ⟨x, hx, fun h => h1 ((isTrivialCyl_addMarks hM x).1 h).1⟩ }

/-! ## 3. Isomorphisms of the domains -/

variable (e : X'.Iso X) {W : Set X.S} {l h : ℕ}

theorem isRange_pull (hW : B.IsRange W l h) : (B.pull e).IsRange (e.φ ⁻¹' W) l h where
  clopen := hW.clopen.preimage e.φ.continuous
  node x y h1 hx := hW.node _ _ ((B.isNode_pull e x y).1 h1) hx
  floor_ge x hx := hW.floor_ge _ hx
  floor_le x hx := hW.floor_le _ hx
  neg z hz hn h1 := hW.neg _ hz (by rwa [negAll_pull] at hn) fun w hw hwW => by
    obtain ⟨w, rfl⟩ := e.surjective w
    exact h1 w ((B.isIface_pull e w z).2 hw) hwW
  pos z hz hn h1 := hW.pos _ hz (by rwa [posAll_pull] at hn) fun w hw hwW => by
    obtain ⟨w, rfl⟩ := e.surjective w
    exact h1 w ((B.isIface_pull e z w).2 hw) hwW

theorem kept_pull (i : ℕ) : (B.pull e).Kept (e.φ ⁻¹' W) i ↔ B.Kept W i := by
  constructor
  · rintro ⟨x, hx, h1, h2⟩
    exact ⟨_, hx, h1, fun h3 => h2 ((B.isTrivialCyl_pull e x).2 h3)⟩
  · rintro ⟨x, hx, h1, h2⟩
    obtain ⟨x, rfl⟩ := e.surjective x
    exact ⟨x, hx, h1, fun h3 => h2 ((B.isTrivialCyl_pull e x).1 h3)⟩

theorem isCylPair_pull (q p : X'.S) : (B.pull e).IsCylPair q p ↔ B.IsCylPair (e.φ q) (e.φ p) := by
  unfold IsCylPair
  rw [negAll_pull, posAll_pull, isTrivialCyl_pull, ← preimage_connectedComponent e q]
  rfl

theorem isOrbitCyl_pull {z z' : X'.S} (h1 : B.IsOrbitCyl (e.φ z) (e.φ z')) : (B.pull e).IsOrbitCyl z z' := by
  obtain ⟨φ, φ', hc, P, hP, γ, hγ, c, h2⟩ := h1
  refine ⟨e.chart φ, e.chart φ', ⟨hc.pos.comp_iso e, hc.neg.comp_iso e, (e.chart_target φ).trans hc.target, (e.chart_target φ').trans hc.target', ?_, fun w hw => ?_⟩, P, hP, γ, hγ, c, fun p => ?_⟩
  · rw [e.chart_source, hc.source, ← preimage_connectedComponent e z]
    ext y
    simp only [mem_preimage, Set.mem_sdiff, mem_singleton_iff, e.injective.eq_iff]
  · refine e.injective ?_
    rw [e.φ_chart_symm, e.φ_chart_symm, hc.inv w hw]
  · have h3 := h2 p
    rw [← e.φ_polar φ p] at h3
    exact h3

end BuildingData

/-! ## 4. The example -/

section Tower

variable [T2Space Q] {P : orbits H} {γ : EmbeddedLoop E Q} (q₀ : Q) (hγ : γ ∈ P.1.reps)

/-- The cylinders of the tower are orbit cylinders. -/
theorem isOrbitCyl_tower (m : ℕ) (i : Fin (m + 1)) : (towerData q₀ m hγ).IsOrbitCyl (cp i zeroS) (cp i inftyS) := by
  have hC : connectedComponent (α := (towerSurface m).S) (cp i zeroS) = range (cp i) := component_sp (I := TowerIndex m) (i, false) zeroS
  refine ⟨liftChart (I := TowerIndex m) (i, false) zetaS, liftChart (I := TowerIndex m) (i, false) etaS, ⟨(isPolar_zeta (I := TowerIndex m) (i, false) 0).1, (isPolar_eta (I := TowerIndex m) (i, false) 0).1,
    (liftChart_target _ _).trans zetaS_target, (liftChart_target _ _).trans etaS_target, ?_, fun w hw => ?_⟩, P,
    tower_orbit P γ q₀ m ((tower_punct P γ q₀ m _).2 ⟨i, Or.inl rfl⟩), γ, hγ, 0, fun p => ⟨?_, ?_⟩⟩
  · rw [hC]
    refine (OpenPartialHomeomorph.lift_openEmbedding_source _ _).trans ?_
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, rfl⟩, fun h => mem_zetaS_source.1 hp (cp_inj.1 h).2⟩
    · rintro ⟨⟨p, rfl⟩, h⟩
      exact ⟨p, mem_zetaS_source.2 fun h1 => h (congrArg (cp i) h1), rfl⟩
  · refine (liftChart_symm _ _ _).trans (Eq.trans ?_ (liftChart_symm _ _ _).symm)
    rw [eta_symm hw]
  · have h1 : (towerData₀ P γ q₀ m).a ((towerSurface m).polar (liftChart (I := TowerIndex m) (i, false) zetaS) p) =
      P.1.T * (cyl (zetaS (zetaS.symm (expPolar p)))).1 := congrArg (towerData₀ P γ q₀ m).a (polar_zeta (I := TowerIndex m) (i, false) p)
    refine h1.trans ?_
    rw [zetaS_symm_apply, cyl_expPolar_fst, add_zero]
  · have h1 : (towerData₀ P γ q₀ m).u ((towerSurface m).polar (liftChart (I := TowerIndex m) (i, false) zetaS) p) =
      coverCurve γ P.1.k (cyl (zetaS (zetaS.symm (expPolar p)))).2 := congrArg (towerData₀ P γ q₀ m).u (polar_zeta (I := TowerIndex m) (i, false) p)
    refine h1.trans ?_
    rw [zetaS_symm_apply, per_cyl (G := fun q => coverCurve γ P.1.k q.2) (fun _ _ => coverCurve_add_one _ _ _), coverCurve]

/-- The point `1` of the sphere. -/
private def oneS : S2 := zetaS.symm 1

private theorem oneS_ne_zero : oneS ≠ zeroS := fun h => by
  have := congrArg zetaS h; rw [zetaS_zeroS, oneS, zetaS_symm_apply] at this; exact one_ne_zero this

private theorem oneS_ne_infty : oneS ≠ inftyS := mem_zetaS_source.1 (zetaS.map_target (mem_univ (1 : ℂ)))

/-- The added marked points: one on the lowest and one on the highest of three cylinders. -/
def exMarks : Set (towerSurface 2).S := {cp 0 oneS, cp 2 oneS}

/-- The tower of three cylinders with these marked points. -/
def exData : BuildingData H (towerSurface 2) := (towerData q₀ 2 hγ).addMarks exMarks

/-- The three cylinders. -/
def exRange : Set (towerSurface 2).S := {x | ∃ i p, x = cp i p}

theorem disjoint_exMarks : Disjoint exMarks (towerData q₀ 2 hγ).special := by
  have key : ∀ i, (cp i oneS : (towerSurface 2).S) ∉ (towerData q₀ 2 hγ).special := fun i h => by
    rcases (tower_special P γ q₀ 2 _).1 h with h | ⟨j, r, -, h⟩
    · obtain ⟨j, h | h⟩ := (tower_punct P γ q₀ 2 _).1 h
      · exact oneS_ne_zero (cp_inj.1 h).2
      · exact oneS_ne_infty (cp_inj.1 h).2
    · exact cp_ne_dp h
  refine disjoint_left.2 ?_
  rintro _ (rfl | rfl)
  exacts [key 0, key 2]

theorem isBuilding_exData {k : ℕ} (hk : 3 ≤ k) (δ : OrbitsStar H → ℝ) : (exData q₀ hγ).IsBuilding k δ :=
  (isBuilding_tower q₀ 2 hγ hk δ).addMarks ((finite_singleton _).insert _) (disjoint_exMarks q₀ hγ)

theorem not_isTrivialCyl_exData (i : Fin 3) (hi : i ≠ 1) (p : S2) : ¬ (exData q₀ hγ).IsTrivialCyl (cp i p) := fun h => by
  have hC : connectedComponent (α := (towerSurface 2).S) (cp i p) = range (cp i) := component_sp (I := TowerIndex 2) (i, false) p
  have h1 := ((BuildingData.isTrivialCyl_addMarks (disjoint_exMarks q₀ hγ) _).1 h).2
  rw [hC] at h1
  have h2 : (cp i oneS : (towerSurface 2).S) ∈ exMarks := by
    fin_cases i
    exacts [Or.inl rfl, absurd rfl hi, Or.inr rfl]
  exact disjoint_left.1 h1 h2 ⟨_, rfl⟩

theorem not_kept_exData : ¬ (exData q₀ hγ).Kept exRange 1 := by
  rintro ⟨_, ⟨i, p, rfl⟩, h1, h2⟩
  have h3 : (i : ℕ) = 1 := h1
  obtain rfl : i = 1 := Fin.ext h3
  refine h2 ((BuildingData.isTrivialCyl_addMarks (disjoint_exMarks q₀ hγ) _).2 ⟨isTrivialCyl_tower q₀ 2 hγ 1 p, ?_⟩)
  have hC : connectedComponent (α := (towerSurface 2).S) (cp 1 p) = range (cp 1) := component_sp (I := TowerIndex 2) (1, false) p
  rw [hC]
  refine disjoint_left.2 ?_
  rintro _ (rfl | rfl) ⟨q, h⟩
  · exact absurd (cp_inj.1 h).1 (by decide)
  · exact absurd (cp_inj.1 h).1 (by decide)

theorem isRange_exData : (exData q₀ hγ).IsRange exRange 0 2 where
  clopen := by
    have h1 : (exRange : Set (towerSurface 2).S) = ⋃ i : Fin 3, connectedComponent (cp i zeroS : (towerSurface 2).S) := by
      ext x
      refine Iff.trans (exists_congr fun i => ?_) mem_iUnion.symm
      have hC : connectedComponent (α := (towerSurface 2).S) (cp i zeroS) = range (cp i) := component_sp (I := TowerIndex 2) (i, false) zeroS
      exact ⟨fun ⟨p, h⟩ => hC.superset ⟨p, h.symm⟩, fun h => (hC.subset h).imp fun _ h => h.symm⟩
    rw [h1]
    exact isClopen_iUnion_of_finite fun i => ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  node := by
    rintro x y ⟨⟨i, hi⟩, -⟩ -
    rcases Sym2.eq_iff.1 hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨_, _, rfl⟩, ⟨_, _, rfl⟩]
  floor_ge _ _ := Nat.zero_le _
  floor_le x _ := Nat.lt_succ_iff.1 x.1.1.2
  neg z _ hz h1 := by
    obtain ⟨i, rfl⟩ := (tower_negAll P γ q₀ 2).subset hz
    refine i.cases (motive := fun i => (∀ w, (exData q₀ hγ).IsIface w (cp i inftyS) → w ∉ exRange) → (exData q₀ hγ).floor (cp i inftyS) = 0) (fun _ => rfl) (fun j h1 => ?_) h1
    exact absurd ⟨_, _, rfl⟩ (h1 (cp j.castSucc zeroS) ((tower_iface P γ q₀ 2 _ _).2 ⟨j, rfl, rfl⟩))
  pos z _ hz h1 := by
    obtain ⟨i, rfl⟩ := (tower_posAll P γ q₀ 2).subset hz
    refine i.lastCases (motive := fun i => (∀ w, (exData q₀ hγ).IsIface (cp i zeroS) w → w ∉ exRange) → (exData q₀ hγ).floor (cp i zeroS) = 2) (fun _ => rfl) (fun j h1 => ?_) h1
    exact absurd ⟨_, _, rfl⟩ (h1 (cp j.succ inftyS) ((tower_iface P γ q₀ 2 _ _).2 ⟨j, rfl, rfl⟩))

theorem isOrbitCyl_exData (q p : (towerSurface 2).S) (h : (exData q₀ hγ).IsCylPair q p) : (exData q₀ hγ).IsOrbitCyl p q := by
  obtain ⟨i, rfl⟩ := (tower_negAll P γ q₀ 2).subset h.1
  obtain ⟨j, rfl⟩ := (tower_posAll P γ q₀ 2).subset h.2.1
  have hC : connectedComponent (α := (towerSurface 2).S) (cp i inftyS) = range (cp i) := component_sp (I := TowerIndex 2) (i, false) inftyS
  obtain ⟨r, hr⟩ := hC.subset h.2.2.1
  obtain rfl := (cp_inj.1 hr).1
  exact isOrbitCyl_tower q₀ hγ 2 i

include hγ q₀ in
/-- **A floor which is dropped.** The hypotheses of `Building.exists_drop` and of `DomainPart.exists_drop_centre` hold for a building over the given periodic orbit, a range `W` of its floors and a connected piece `Z` of `W` with a component on a floor on which `W` has only trivial
cylinders, and a component which is not a trivial cylinder. -/
theorem exists_dropped_floor {k : ℕ} (hk : 3 ≤ k) {δ : OrbitsStar H → ℝ} (hδ : ∀ o, 0 < δ o) :
    ∃ (I : Type) (_ : Finite I) (Y : I → NodalSurface 0) (B : BuildingData H (NodedSurface.sigma Y)) (R W : Set (NodedSurface.sigma Y).S) (Z : NodalSurface 0) (D : DomainPart B Z),
      B.IsBuilding k δ ∧ B.IsRange W 0 2 ∧ D.IsPieceOf W ∧ R.Finite ∧ Disjoint R B.special ∧ (∀ c, HasStableComponents (Y c) (piecePts (B.special ∪ R) c)) ∧
      (∀ q p, q ∈ W → ¬ B.Kept W (B.floor q) → B.IsCylPair q p → B.IsOrbitCyl p q) ∧ (∃ x, ¬ B.IsTrivialCyl (D.ι x)) ∧ ∃ x, ¬ B.Kept W (B.floor (D.ι x)) := by
  obtain ⟨I, hI, Y, ⟨e⟩⟩ := (towerSurface 2).exists_iso_sigma
  let C := exData q₀ hγ
  have hC : C.IsBuilding k δ := isBuilding_exData q₀ hγ hk δ
  have hB := hC.pull e hk hδ
  obtain ⟨R, hR, hst⟩ := hB.exists_stabilizing hk hδ (F := (C.pull e).special) hB.finite_special
  have hW := BuildingData.isRange_pull e (isRange_exData q₀ hγ)
  obtain ⟨x₀, hx₀⟩ := e.surjective (cp 0 zeroS)
  obtain ⟨x₁, hx₁⟩ := e.surjective (cp 1 inftyS)
  obtain ⟨Z, D, hD, z₀, hz₀⟩ := DomainPart.exists_isPieceOf (B := C.pull e) hW.clopen (x₀ := x₀) (show e.φ x₀ ∈ exRange from ⟨0, zeroS, hx₀⟩)
  have hn : s(D.ι z₀, x₁) ∈ (NodedSurface.sigma Y).nodes := by
    rw [hz₀, ← e.mem_nodes_iff, hx₀, hx₁]
    exact ⟨0, rfl⟩
  obtain ⟨z₁, hz₁, -⟩ := hD.node z₀ x₁ hn (show e.φ x₁ ∈ exRange from ⟨1, inftyS, hx₁⟩)
  refine ⟨I, hI, Y, C.pull e, R, e.φ ⁻¹' exRange, Z, D, hB, hW, hD, R.finite_toSet, disjoint_left.2 fun z hz => (hR z hz).1, hasStableComponents_sigma (subset_union_right.trans subset_union_left) hst,
    fun q p _ _ h => BuildingData.isOrbitCyl_pull e (isOrbitCyl_exData q₀ hγ _ _ ((BuildingData.isCylPair_pull e q p).1 h)), ⟨z₀, ?_⟩, z₁, ?_⟩
  · rw [hz₀, BuildingData.isTrivialCyl_pull, hx₀]
    exact not_isTrivialCyl_exData q₀ hγ 0 (by decide) _
  · rw [BuildingData.kept_pull, hz₁]
    have h1 : (C.pull e).floor x₁ = 1 := (congrArg C.floor hx₁).trans rfl
    rw [h1]
    exact not_kept_exData q₀ hγ

end Tower

end SFT
