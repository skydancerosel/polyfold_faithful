import SFT.Invariance.SphereReplace
import SFT.Building.ChartData
import SFT.Filler.SectionMap

/-!
# A chart at a building with a marked sphere, and the map which replaces the sphere

The building is written on the disjoint union of the nodal surfaces `Y c`. Another map `(a', u')` on the same surface, with the same special points, floors, orbits and angles, has the same discs, base loops, anchor sets, families and constraints; the spaces of the parameters are the same.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (expProfile IsCutoff)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}

/-! ## 1. The same choices for another map -/

/-- The building data with other maps `(a', u')`. -/
def BuildingData.withMaps {X : NodedSurface} (B : BuildingData H X) (a' : X.S → ℝ) (u' : X.S → Q) : BuildingData H X := { B with a := a', u := u' }

variable (a' : (NodedSurface.sigma Y).S → ℝ) (u' : (NodedSurface.sigma Y).S → Q)

def BuildingDisks.withMaps (𝔅 : BuildingDisks B) : BuildingDisks (B.withMaps a' u') :=
  ⟨𝔅.𝒟, 𝔅.free, 𝔅.free_hol, 𝔅.free_target, 𝔅.free_disjoint, 𝔅.free_nodal, 𝔅.free_mark, 𝔅.node_mark⟩

def BaseLoops.withMaps (L : BaseLoops B N) : BaseLoops (B.withMaps a' u') N := ⟨L.emb, L.smooth, L.embedding, L.immersion, L.γ, L.mem, L.iface⟩

def Anchors.withMaps (A : Anchors B) : Anchors (B.withMaps a' u') := ⟨A.Υ, A.nonempty, A.floor, A.off⟩

def TargetProj.withMaps {L : BaseLoops B N} (R : TargetProj L) : TargetProj (L.withMaps a' u') := ⟨R.toFun, R.nhd, R.smooth, R.isOpen_nhd, R.range_subset, R.apply_emb, R.mem_range⟩

def Constraints.withMaps {𝔅 : BuildingDisks B} {A : Anchors B} {φ : Q → RN N} {ℛ : RN N → RN N} (K : Constraints (E := E) 𝔅 A φ ℛ) : Constraints (E := E) (𝔅.withMaps a' u') (A.withMaps a' u') φ ℛ :=
  ⟨K.pts, K.type, K.χ, K.smooth, K.one, K.core, K.anchor, K.disj⟩

def BuildingFamily.withMaps {P F : Set (NodedSurface.sigma Y).S} (𝓕 : BuildingFamily B P F) : BuildingFamily (B.withMaps a' u') P F where
  S := 𝓕.S
  T := 𝓕.T
  𝔅 := 𝓕.𝔅.withMaps a' u'
  complex := 𝓕.complex
  discs := 𝓕.discs
  free_agrees := 𝓕.free_agrees
  off := 𝓕.off

/-! ## 2. The map which replaces the values on `C` -/

/-- **An open and closed set without punctures and nodal points.** -/
structure IsFreePart (B : BuildingData H (NodedSurface.sigma Y)) (C : Set (NodedSurface.sigma Y).S) : Prop where
  clopen : IsClopen C
  punct : ∀ x ∈ C, x ∉ B.punct
  nodal : ∀ x ∈ C, x ∉ (NodedSurface.sigma Y).nodalPts

namespace IsFreePart

variable {C : Set (NodedSurface.sigma Y).S} (hC : IsFreePart B C) (hB : B.IsBuilding 3 (δ.δ 0).δ)
include hC

theorem notMem_pts {x : (NodedSurface.sigma Y).S} (hx : x ∈ C) : x ∉ (endSystem δ hB).pts := fun h => ((mem_pts_iff hB).1 h).elim (hC.punct x hx) (hC.nodal x hx)

theorem notMem_of_pts {x : (NodedSurface.sigma Y).S} (hx : x ∈ (endSystem δ hB).pts) : x ∉ C := fun h => hC.notMem_pts hB h hx

/-- The discs do not meet `C`. -/
theorem disjoint_disc (𝔅 : BuildingDisks B) {z : (NodedSurface.sigma Y).S} (hz : z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts) : Disjoint ((𝔅.chart z).symm '' closedBall 0 1) C := by
  have h1 := 𝔅.isHolChart hz
  have h2 : IsPreconnected ((𝔅.chart z).symm '' closedBall 0 1) := (convex_closedBall (0 : ℂ) 1).isPreconnected.image _ ((𝔅.chart z).continuousOn_symm.mono h1.2)
  have h3 : z ∉ C := fun h => hz.elim (hC.punct z h) (hC.nodal z h)
  refine disjoint_left.2 fun x hx hxC => h3 ?_
  exact h2.subset_isClopen hC.clopen ⟨x, hx, hxC⟩ (𝔅.mem_disc hz)

theorem stdMap_eq_zero (𝔅 : BuildingDisks B) (L : BaseLoops B N) (m : NPar B) {x : (NodedSurface.sigma Y).S} (hx : x ∈ C) : stdMap 𝔅 L m x = 0 :=
  stdMap_of_notMem m fun _ hz h => disjoint_left.1 (hC.disjoint_disc 𝔅 (Or.inl hz)) h hx

/-- The function which is `1` off `C` and `0` on `C` is smooth. -/
theorem contMDiff_ind {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (w w' : V) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, V) ∞ (open Classical in fun x => if x ∈ C then w else w') := fun x => by
  classical
  by_cases hx : x ∈ C
  · refine (contMDiffAt_const (c := w)).congr_of_eventuallyEq ?_
    filter_upwards [hC.clopen.isOpen.mem_nhds hx] with y hy using if_pos hy
  · refine (contMDiffAt_const (c := w')).congr_of_eventuallyEq ?_
    filter_upwards [hC.clopen.compl.isOpen.mem_nhds hx] with y hy using if_neg hy

theorem near_pts {V : Type} (w w' : V) {x : (NodedSurface.sigma Y).S} (hx : x ∈ (endSystem δ hB).pts) : open Classical in ∀ᶠ y in 𝓝 x, (if y ∈ C then w else w') = w' := by
  classical
  filter_upwards [hC.clopen.compl.isOpen.mem_nhds (hC.notMem_of_pts hB hx)] with y hy using if_neg hy

open Classical in
/-- **Multiplication with the function which is `0` on `C` and `1` off `C`.** -/
theorem exists_cutOp (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] : ∃ T : ScOperator ((endSystem δ hB).sp V 3 (Nat.le_succ 2)) ((endSystem δ hB).sp V 3 (Nat.le_succ 2)),
    ∀ m v y, (endSystem δ hB).ev V (Nat.le_succ 2) m y (T m v) = (if y ∈ C then (0 : ℝ) else 1) • (endSystem δ hB).ev V (Nat.le_succ 2) m y v := by
  refine (endSystem δ hB).exists_mulOp V (Nat.le_succ 2) (hC.contMDiff_ind (0 : ℝ) 1) (fun x hx => ?_) fun x y hxy => ?_
  · rw [if_neg (hC.notMem_of_pts hB hx)]; exact hC.near_pts hB 0 1 hx
  · rw [if_neg (hC.notMem_of_pts hB (Or.inr ⟨_, hxy, Sym2.mem_mk_left _ _⟩)), if_neg (hC.notMem_of_pts hB (Or.inr ⟨_, hxy, Sym2.mem_mk_right _ _⟩))]

open Classical in
/-- **The function `w` on `C`, `0` off `C`**, is an element of all levels. -/
theorem exists_constVec {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (w : V) : ∃ v ∈ ((endSystem δ hB).sp V 3 (Nat.le_succ 2)).smooth,
    ∀ y, (endSystem δ hB).ev V (Nat.le_succ 2) 0 y v = if y ∈ C then w else 0 := by
  refine Filler.exists_smooth_ev fun m => ?_
  have hs := hC.contMDiff_ind w (0 : V)
  refine EndSystem.mem_maps.2 ⟨hs.continuous, fun x hx => if_neg (hC.notMem_of_pts hB (Or.inl hx)), fun x y hxy => ?_, fun x hx => ?_, fun x hx => hloc_of_contMDiff _ (Eventually.of_forall fun y => hs y)⟩
  · rw [if_neg (hC.notMem_of_pts hB (Or.inr ⟨_, hxy, Sym2.mem_mk_left _ _⟩)), if_neg (hC.notMem_of_pts hB (Or.inr ⟨_, hxy, Sym2.mem_mk_right _ _⟩))]
  · obtain ⟨φ, hφ⟩ := (NodedSurface.sigma Y).exists_isHolChart x
    obtain ⟨s, h1⟩ := hφ.exists_polar_nhds (hC.near_pts hB w 0 hx)
    refine ⟨φ, hφ, ?_⟩
    rw [if_neg (hC.notMem_of_pts hB hx)]
    exact (EndClass.const ((endSystem δ hB).w_nonneg m x) (0 : V)).congr (s₁ := s) fun p hp => (h1 p hp).2.symm

end IsFreePart

section Replace

variable {C : Set (NodedSurface.sigma Y).S} (hC : IsFreePart B C) (hB : B.IsBuilding 3 (δ.δ 0).δ)

/-- **The map `(n, h) ↦ (n, h')`**, `h' = h` off `C` and `h' = w` on `C`. -/
def replV (w : ℝ × RN N) (v : (ZSp δ hB N) 0) : (ZSp δ hB N) 0 :=
  ZSp.mk (ZSp.par v) ((hC.exists_cutOp hB (ℝ × RN N)).choose 0 (ZSp.rest v) + (hC.exists_constVec hB w).choose)

@[simp] theorem par_replV (w : ℝ × RN N) (v : (ZSp δ hB N) 0) : ZSp.par (replV hC hB w v) = ZSp.par v := rfl

theorem angleOf_replV (𝔅 : BuildingDisks B) (w : ℝ × RN N) (v : (ZSp δ hB N) 0) (z z' : (NodedSurface.sigma Y).S) : angleOf δ 𝔅 hB (replV hC hB w v) z z' = angleOf δ 𝔅 hB v z z' := rfl

open Classical in
theorem ev_replV (w : ℝ × RN N) (v : (ZSp δ hB N) 0) (y : (NodedSurface.sigma Y).S) :
    (endSystem δ hB).ev (ℝ × RN N) (Nat.le_succ 2) 0 y (ZSp.rest (replV hC hB w v)) = if y ∈ C then w else (endSystem δ hB).ev (ℝ × RN N) (Nat.le_succ 2) 0 y (ZSp.rest v) := by
  refine (map_add _ _ _).trans ?_
  rw [(hC.exists_cutOp hB (ℝ × RN N)).choose_spec, (hC.exists_constVec hB w).choose_spec.2]
  split_ifs
  · rw [zero_smul, zero_add]
  · rw [one_smul, add_zero]

theorem mapOf_replV_mem (𝔅 : BuildingDisks B) (L : BaseLoops B N) (w : ℝ × RN N) (v : (ZSp δ hB N) 0) {y : (NodedSurface.sigma Y).S} (hy : y ∈ C) : mapOf δ 𝔅 L hB (replV hC hB w v) y = w := by
  classical
  rw [mapOf_eq, ev_replV, if_pos hy, hC.stdMap_eq_zero 𝔅 L _ hy, add_zero]

theorem mapOf_replV_notMem (𝔅 : BuildingDisks B) (L : BaseLoops B N) (w : ℝ × RN N) (v : (ZSp δ hB N) 0) {y : (NodedSurface.sigma Y).S} (hy : y ∉ C) : mapOf δ 𝔅 L hB (replV hC hB w v) y = mapOf δ 𝔅 L hB v y := by
  classical
  rw [mapOf_eq, ev_replV, if_neg hy, mapOf_eq]; rfl

/-- **The map is sc-smooth.** -/
theorem isScSmooth_replV (w : ℝ × RN N) : IsScSmooth (E := ZSp δ hB N) (F := ZSp δ hB N) univ (replV hC hB w) := by
  let _ := hB.fintypeFree
  have hu := isScDomain_univ (ZSp δ hB N)
  set S := (endSystem δ hB).sp (ℝ × RN N) 3 (Nat.le_succ 2)
  have h2 : IsScSmooth (E := ZSp δ hB N) (F := S) univ ZSp.rest := (ScBanach.prodSndOp (ScBanach.const (NPar B)) S).isScSmooth hu
  have h3 : IsScSmooth (E := ZSp δ hB N) (F := ScBanach.const (NPar B)) univ ZSp.par := (ScBanach.prodFstOp (ScBanach.const (NPar B)) S).isScSmooth hu
  have h4 : IsScSmooth (E := ZSp δ hB N) (F := S) univ fun v => (hC.exists_cutOp hB (ℝ × RN N)).choose 0 (ZSp.rest v) :=
    IsScSmooth.comp hu (isScDomain_univ S) ((hC.exists_cutOp hB (ℝ × RN N)).choose.isScSmooth (isScDomain_univ S)) h2 (mapsTo_univ _ _)
  exact IsScSmooth.scPair hu h3 (h4.add hu (Filler.isScSmooth_const' hu (hC.exists_constVec hB w).choose_spec.1))

/-- The map with value `w` does not depend on the values on `C` before it. -/
theorem replV_replV (w w' : ℝ × RN N) (v : (ZSp δ hB N) 0) : replV hC hB w (replV hC hB w' v) = replV hC hB w v := by
  classical
  refine ZSp.ext rfl (EndSystem.ev_injective fun y => ?_)
  rw [ev_replV, ev_replV, ev_replV]
  split_ifs <;> rfl

theorem replV_eq_self (𝔅 : BuildingDisks B) (L : BaseLoops B N) {w : ℝ × RN N} {v : (ZSp δ hB N) 0} (h : ∀ y ∈ C, mapOf δ 𝔅 L hB v y = w) : replV hC hB w v = v := by
  refine Constraints.ext_mapOf (𝔅 := 𝔅) (L := L) rfl fun y _ => ?_
  by_cases hy : y ∈ C
  · rw [mapOf_replV_mem hC hB 𝔅 L w v hy, h y hy]
  · exact mapOf_replV_notMem hC hB 𝔅 L w v hy

/-! ## 3. The retractions -/

variable {𝔅 : BuildingDisks B} {L : BaseLoops B N}

theorem eqOnDiscs_replV (w : ℝ × RN N) (v : (ZSp δ hB N) 0) : EqOnDiscs 𝔅 L hB v (replV hC hB w v) :=
  ⟨rfl, fun q _ hy => mapOf_replV_notMem hC hB 𝔅 L w v fun h => disjoint_left.1 (hC.disjoint_disc 𝔅 (pairPt_mem q)) hy h⟩

/-- **The retraction `τ` commutes with the replacement.** -/
theorem tauV_replV {β : ℝ → ℝ} {hβ : IsCutoff β} (w : ℝ × RN N) (x : (GSp δ hB N) 0) :
    tauV hβ 𝔅 L hB ((x.1, x.2.1, replV hC hB w x.2.2) : (GSp δ hB N) 0) = replV hC hB w (tauV hβ 𝔅 L hB x) := by
  have hD := eqOnDiscs_replV hC hB (𝔅 := 𝔅) (L := L) w x.2.2
  refine Constraints.ext_mapOf (𝔅 := 𝔅) (L := L) (hD.par_tauV (x := x) rfl) fun y _ => ?_
  by_cases hy : y ∈ C
  · refine (mapOf_tau_off fun q h => disjoint_left.1 (hC.disjoint_disc 𝔅 (pairPt_mem q)) h hy).trans ?_
    exact (mapOf_replV_mem hC hB 𝔅 L w _ hy).trans (mapOf_replV_mem hC hB 𝔅 L w _ hy).symm
  · have h1 := hD.mapOf_tauV (hβ := hβ) (x := x) rfl y
    rw [mapOf_replV_notMem hC hB 𝔅 L w _ hy] at h1 ⊢
    exact sub_left_injective h1

theorem pushV_replV {R : TargetProj L} (h : ℝ) (q : Q) (v : (ZSp δ hB N) 0) : pushV 𝔅 R hB (replV hC hB (h, L.emb q) v) = replV hC hB (h, L.emb q) (pushV 𝔅 R hB v) := by
  refine Constraints.ext_mapOf (𝔅 := 𝔅) (L := L) ((par_pushV 𝔅 R hB _).trans (par_pushV 𝔅 R hB v).symm) fun y hy => ?_
  rw [mapOf_pushV 𝔅 R hB _ hy]
  by_cases hyC : y ∈ C
  · rw [mapOf_replV_mem hC hB 𝔅 L _ _ hyC, mapOf_replV_mem hC hB 𝔅 L _ _ hyC, R.apply_emb]
  · rw [mapOf_replV_notMem hC hB 𝔅 L _ _ hyC, mapOf_replV_notMem hC hB 𝔅 L _ _ hyC, mapOf_pushV 𝔅 R hB _ hy]

/-- **The retraction `P` commutes with the replacement by a point of `ℝ × Q`.** -/
theorem tgt_replV {β : ℝ → ℝ} {hβ : IsCutoff β} {R : TargetProj L} (h : ℝ) (q : Q) (x : (GSp δ hB N) 0) :
    tgt hβ 𝔅 R hB ((x.1, x.2.1, replV hC hB (h, L.emb q) x.2.2) : (GSp δ hB N) 0) = (x.1, x.2.1, replV hC hB (h, L.emb q) (tgt hβ 𝔅 R hB x).2.2) := by
  have h3 : pushG 𝔅 R hB (tau hβ 𝔅 L hB ((x.1, x.2.1, replV hC hB (h, L.emb q) x.2.2) : (GSp δ hB N) 0)) =
      ((x.1, x.2.1, replV hC hB (h, L.emb q) (pushG 𝔅 R hB (tau hβ 𝔅 L hB x)).2.2) : (GSp δ hB N) 0) :=
    congrArg (fun v => ((x.1, x.2.1, v) : (GSp δ hB N) 0)) ((congrArg (pushV 𝔅 R hB) (tauV_replV hC hB (hβ := hβ) _ x)).trans (pushV_replV hC hB h q _))
  exact (congrArg (tau hβ 𝔅 L hB) h3).trans (congrArg (fun v => ((x.1, x.2.1, v) : (GSp δ hB N) 0)) (tauV_replV hC hB (hβ := hβ) (L := L) _ (pushG 𝔅 R hB (tau hβ 𝔅 L hB x))))

/-- **The level of a floor whose anchors lie in `C`.** -/
theorem anchorLevel_replV_mem {A : Anchors B} {i : Fin (B.top + 1)} (h : ∀ x ∈ A.Υ i, x ∈ C) (w : ℝ × RN N) (v : (ZSp δ hB N) 0) : anchorLevel 𝔅 L hB A (replV hC hB w v) i = w.1 := by
  have hn : ((A.Υ i).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 (A.nonempty i))
  rw [anchorLevel, Finset.sum_congr rfl fun x hx => by rw [mapOf_replV_mem hC hB 𝔅 L w v (h x hx)], Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hn]

/-- **The level of a floor whose anchors do not lie in `C`.** -/
theorem anchorLevel_replV_notMem {A : Anchors B} {i : Fin (B.top + 1)} (h : ∀ x ∈ A.Υ i, x ∉ C) (w : ℝ × RN N) (v : (ZSp δ hB N) 0) : anchorLevel 𝔅 L hB A (replV hC hB w v) i = anchorLevel 𝔅 L hB A v i := by
  rw [anchorLevel, anchorLevel, Finset.sum_congr rfl fun x hx => by rw [mapOf_replV_notMem hC hB 𝔅 L w v (h x hx)]]

end Replace

/-! ## 4. The spaces and maps for the other map -/

section Same

variable (hB : B.IsBuilding 3 (δ.δ 0).δ) (hB' : (B.withMaps a' u').IsBuilding 3 (δ.δ 0).δ) (𝔅 : BuildingDisks B) (L : BaseLoops B N)

/-! The definitions do not use the maps of the building. -/

theorem ifaceOrb_withMaps (z : IfacePair B) : ifaceOrb δ (L.withMaps a' u') hB' z = ifaceOrb δ L hB z := rfl
theorem ifPar_withMaps (z : IfacePair B) (v : (ZSp δ hB N) 0) : ifPar hB' z v = ifPar hB z v := rfl
theorem ifaceIdx_withMaps (z : IfacePair B) : ifaceIdx hB' z = ifaceIdx hB z := rfl
theorem ifAvg_withMaps (z : IfacePair B) : ifAvg (L.withMaps a' u') hB' z = ifAvg L hB z := rfl
theorem ifRad_withMaps (z : IfacePair B) : ifRad (L.withMaps a' u') hB' z = ifRad L hB z := rfl
theorem ifaceH_withMaps (z : IfacePair B) (v : (ZSp δ hB N) 0) : ifaceH (𝔅.withMaps a' u') (L.withMaps a' u') hB' z v = ifaceH 𝔅 L hB z v := rfl
theorem ifOut_withMaps {β : ℝ → ℝ} (hβ : IsCutoff β) (z : IfacePair B) (x : (GSp δ hB N) 0) : ifOut hβ (𝔅.withMaps a' u') (L.withMaps a' u') hB' z x = ifOut hβ 𝔅 L hB z x := rfl
theorem extIf_withMaps (z : IfacePair B) : extIf (𝔅.withMaps a' u') hB' (L.withMaps a' u') z = extIf 𝔅 hB L z := rfl
theorem extNd_withMaps (e : FloorNode B) : extNd N (𝔅.withMaps a' u') hB' e = extNd N 𝔅 hB e := rfl
theorem ndIn_withMaps (e : FloorNode B) (x : (GSp δ hB N) 0) : ndIn (𝔅.withMaps a' u') (L.withMaps a' u') hB' e x = ndIn 𝔅 L hB e x := rfl
theorem pushV_withMaps (R : TargetProj L) (v : (ZSp δ hB N) 0) : pushV (𝔅.withMaps a' u') (R.withMaps a' u') hB' v = pushV 𝔅 R hB v := rfl
theorem ndOut_withMaps (e : FloorNode B) {β : ℝ → ℝ} (hβ : IsCutoff β) (x : (GSp δ hB N) 0) : ndOut hβ (𝔅.withMaps a' u') (L.withMaps a' u') hB' e x = ndOut hβ 𝔅 L hB e x := congrArg (nodeCo hβ (x.2.1 e)) (ndIn_withMaps a' u' hB hB' 𝔅 L e x)

theorem tauV_withMaps {β : ℝ → ℝ} (hβ : IsCutoff β) (x : (GSp δ hB N) 0) : tauV hβ (𝔅.withMaps a' u') (L.withMaps a' u') hB' x = tauV hβ 𝔅 L hB x := by
  let _ := hB.fintypeFree
  refine ZSp.ext ?_ ?_
  · refine (par_tauV hβ (𝔅.withMaps a' u') (L.withMaps a' u') hB' x).trans ((Prod.ext (funext fun z => ?_) rfl : _ = _).trans (par_tauV hβ 𝔅 L hB x).symm)
    exact congrArg Prod.fst (ifOut_withMaps a' u' hB hB' 𝔅 L hβ z x)
  · refine (rest_tauV hβ (𝔅.withMaps a' u') (L.withMaps a' u') hB' x).trans (Eq.trans ?_ (rest_tauV hβ 𝔅 L hB x).symm)
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun z _ => ?_)) (Finset.sum_congr rfl fun e _ => ?_)
    · exact congrArg (extIf 𝔅 hB L z 0) (congrArg₂ (· - ·) (congrArg Prod.snd (ifOut_withMaps a' u' hB hB' 𝔅 L hβ z x)) (ifaceH_withMaps a' u' hB hB' 𝔅 L z x.2.2))
    · exact congrArg (extNd N 𝔅 hB e 0) (congrArg₂ (· - ·) (ndOut_withMaps a' u' hB hB' 𝔅 L e hβ x) (ndIn_withMaps a' u' hB hB' 𝔅 L e x))

theorem tgt_withMaps {β : ℝ → ℝ} (hβ : IsCutoff β) (R : TargetProj L) (x : (GSp δ hB N) 0) : tgt hβ (𝔅.withMaps a' u') (R.withMaps a' u') hB' x = tgt hβ 𝔅 R hB x := by
  have h1 : tau hβ (𝔅.withMaps a' u') (L.withMaps a' u') hB' x = tau hβ 𝔅 L hB x := congrArg (fun v => ((x.1, x.2.1, v) : (GSp δ hB N) 0)) (tauV_withMaps a' u' hB hB' 𝔅 L hβ x)
  have h2 : pushG (𝔅.withMaps a' u') (R.withMaps a' u') hB' (tau hβ (𝔅.withMaps a' u') (L.withMaps a' u') hB' x) = pushG 𝔅 R hB (tau hβ 𝔅 L hB x) :=
    (congrArg (pushG (𝔅.withMaps a' u') (R.withMaps a' u') hB') h1).trans (congrArg (fun v => ((x.1, x.2.1, v) : (GSp δ hB N) 0)) (pushV_withMaps a' u' hB hB' 𝔅 L R _))
  exact (congrArg (tau hβ (𝔅.withMaps a' u') (L.withMaps a' u') hB') h2).trans (congrArg (fun v => ((x.1, x.2.1, v) : (GSp δ hB N) 0)) (tauV_withMaps a' u' hB hB' 𝔅 L hβ _))

theorem shiftedMap_withMaps (x : (GSp δ hB N) 0) : shiftedMap (hB := hB') (𝔅.withMaps a' u') (L.withMaps a' u') x = shiftedMap 𝔅 L x := by
  have h1 : zShift (𝔅.withMaps a' u') (L.withMaps a' u') hB' (gluedShift x.1) x.2.2 = zShift 𝔅 L hB (gluedShift x.1) x.2.2 := by
    have e1 : ZSp.par (zShift (𝔅.withMaps a' u') (L.withMaps a' u') hB' (gluedShift x.1) x.2.2) = shiftPar hB' (gluedShift x.1) (ZSp.par (hB := hB') x.2.2) := by unfold zShift; exact ZSp.par_mk _ _
    have e2 : ZSp.par (zShift 𝔅 L hB (gluedShift x.1) x.2.2) = shiftPar hB (gluedShift x.1) (ZSp.par x.2.2) := by unfold zShift; exact ZSp.par_mk _ _
    refine Constraints.ext_mapOf (𝔅 := 𝔅) (L := L) (hB := hB) (e1.trans e2.symm) fun y hy => ?_
    exact (mapOf_zShift (𝔅.withMaps a' u') (L.withMaps a' u') hB' _ x.2.2 hy).trans (mapOf_zShift 𝔅 L hB _ x.2.2 hy).symm
  unfold shiftedMap
  exact congrArg (mapOf δ 𝔅 L hB) h1

theorem glueMap_withMaps {β : ℝ → ℝ} {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) (x : (GSp δ hB N) 0) :
    glueMap (hB := hB') β (𝔅.withMaps a' u') (L.withMaps a' u') hk x = glueMap β 𝔅 L hk x := funext fun ζ =>
  congrArg (fun f : (NodedSurface.sigma Y).S → Tgt N => vecGlue (𝔅.𝒟 ζ.1) (gluePar x ζ.1) β (fun p => f ⟨ζ.1, p⟩) ζ.2) (shiftedMap_withMaps a' u' hB hB' 𝔅 L x)

theorem tauOpen_withMaps {β : ℝ → ℝ} (hβ : IsCutoff β) : tauOpen hβ (𝔅.withMaps a' u') (L.withMaps a' u') hB' = tauOpen hβ 𝔅 L hB := rfl

theorem tgtVal_withMaps {β : ℝ → ℝ} (hβ : IsCutoff β) (R : TargetProj L) : tgtVal hβ (𝔅.withMaps a' u') (R.withMaps a' u') hB' = tgtVal hβ 𝔅 R hB := by
  ext x
  have h1 : tauV hβ (𝔅.withMaps a' u') (L.withMaps a' u') hB' x = tauV hβ 𝔅 L hB x := tauV_withMaps a' u' hB hB' 𝔅 L hβ x
  have h2 : pushG (𝔅.withMaps a' u') (R.withMaps a' u') hB' (tau hβ (𝔅.withMaps a' u') (L.withMaps a' u') hB' x) = pushG 𝔅 R hB (tau hβ 𝔅 L hB x) :=
    (congrArg (pushG (𝔅.withMaps a' u') (R.withMaps a' u') hB') (congrArg (fun v => ((x.1, x.2.1, v) : (GSp δ hB N) 0)) h1)).trans (congrArg (fun v => ((x.1, x.2.1, v) : (GSp δ hB N) 0)) (pushV_withMaps a' u' hB hB' 𝔅 L R _))
  constructor
  · rintro ⟨b1, b2, b3⟩
    exact ⟨b1, h1 ▸ b2, h2 ▸ b3⟩
  · rintro ⟨b1, b2, b3⟩
    exact ⟨b1, h1.symm ▸ b2, h2.symm ▸ b3⟩

theorem tgtDom_withMaps {β : ℝ → ℝ} (hβ : IsCutoff β) (R : TargetProj L) : tgtDom hβ (𝔅.withMaps a' u') (R.withMaps a' u') hB' = tgtDom hβ 𝔅 R hB := by
  ext x
  have h := tgtVal_withMaps a' u' hB hB' 𝔅 L hβ R
  have h' := tgt_withMaps a' u' hB hB' 𝔅 L hβ R x
  constructor
  · rintro ⟨b1, b2⟩; exact ⟨h ▸ b1, h ▸ h' ▸ b2⟩
  · rintro ⟨b1, b2⟩; exact ⟨h.symm ▸ b1, by rw [h', h]; exact b2⟩

theorem anchorLevel_withMaps (A : Anchors B) (v : (ZSp δ hB N) 0) : anchorLevel (𝔅.withMaps a' u') (L.withMaps a' u') hB' (A.withMaps a' u') v = anchorLevel 𝔅 L hB A v := rfl

theorem mapOf_withMaps (v : (ZSp δ hB N) 0) : mapOf δ (𝔅.withMaps a' u') (L.withMaps a' u') hB' v = mapOf δ 𝔅 L hB v := rfl

end Same

end SFT
