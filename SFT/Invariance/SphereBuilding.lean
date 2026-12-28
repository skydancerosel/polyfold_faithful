import SFT.Invariance.SphereLevel
import SFT.Invariance.MarkedOpen

/-!
# The glued data with another sphere are a building

Let `X` be the data for a chart at a building `B`, and `C` a component without nodal points and punctures, which contains three marked points. The map on `C` is replaced by a constant. The glued data for the parameters near the new centre are a building: off `C` they are the glued data of `X`, and on `C` the map has values near a point, so that its area is `0`.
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
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

section Swap

variable {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {C : Set (NodedSurface.sigma Y).S} (hC : IsFreePart B C) (hB : B.IsBuilding 3 (δ.δ 0).δ)

/-- The element which is `v` off `C` and `v'` on `C`. -/
def swapV (v' v : (ZSp δ hB N) 0) : (ZSp δ hB N) 0 :=
  ZSp.mk (ZSp.par v) ((hC.exists_cutOp hB (ℝ × RN N)).choose 0 (ZSp.rest v) + (ZSp.rest v' - (hC.exists_cutOp hB (ℝ × RN N)).choose 0 (ZSp.rest v')))

theorem continuous_swapV (v' : (ZSp δ hB N) 0) : Continuous (swapV hC hB v') := by
  have h1 : Continuous fun v : (ZSp δ hB N) 0 => ZSp.par v := continuous_fst
  have h2 : Continuous fun v : (ZSp δ hB N) 0 => ZSp.rest v := continuous_snd
  exact h1.prodMk ((((hC.exists_cutOp hB (ℝ × RN N)).choose 0).continuous.comp h2).add continuous_const)

open Classical in
theorem ev_swapV (v' v : (ZSp δ hB N) 0) (y : (NodedSurface.sigma Y).S) : (endSystem δ hB).ev (ℝ × RN N) (Nat.le_succ 2) 0 y (ZSp.rest (swapV hC hB v' v)) =
    if y ∈ C then (endSystem δ hB).ev (ℝ × RN N) (Nat.le_succ 2) 0 y (ZSp.rest v') else (endSystem δ hB).ev (ℝ × RN N) (Nat.le_succ 2) 0 y (ZSp.rest v) := by
  refine (map_add _ _ _).trans ?_
  rw [map_sub, (hC.exists_cutOp hB (ℝ × RN N)).choose_spec, (hC.exists_cutOp hB (ℝ × RN N)).choose_spec]
  split_ifs
  · rw [zero_smul, zero_add, zero_smul, sub_zero]
  · rw [one_smul, one_smul, sub_self, add_zero]

variable {𝔅 : BuildingDisks B} {L : BaseLoops B N}

theorem mapOf_swapV_mem (v' v : (ZSp δ hB N) 0) {y : (NodedSurface.sigma Y).S} (hy : y ∈ C) : mapOf δ 𝔅 L hB (swapV hC hB v' v) y = mapOf δ 𝔅 L hB v' y := by
  classical
  rw [mapOf_eq, ev_swapV, if_pos hy, mapOf_eq, hC.stdMap_eq_zero 𝔅 L _ hy, hC.stdMap_eq_zero 𝔅 L _ hy]

theorem mapOf_swapV_notMem (v' v : (ZSp δ hB N) 0) {y : (NodedSurface.sigma Y).S} (hy : y ∉ C) : mapOf δ 𝔅 L hB (swapV hC hB v' v) y = mapOf δ 𝔅 L hB v y := by
  classical
  rw [mapOf_eq, ev_swapV, if_neg hy, mapOf_eq]; rfl

theorem eqOnDiscs_swapV (v' v : (ZSp δ hB N) 0) : EqOnDiscs 𝔅 L hB v (swapV hC hB v' v) :=
  ⟨rfl, fun q _ hy => mapOf_swapV_notMem hC hB v' v fun h => disjoint_left.1 (hC.disjoint_disc 𝔅 (pairPt_mem q)) hy h⟩

theorem tauV_swapV {β : ℝ → ℝ} {hβ : IsCutoff β} (v' : (ZSp δ hB N) 0) (x : (GSp δ hB N) 0) :
    tauV hβ 𝔅 L hB ((x.1, x.2.1, swapV hC hB v' x.2.2) : (GSp δ hB N) 0) = swapV hC hB v' (tauV hβ 𝔅 L hB x) := by
  have hD := eqOnDiscs_swapV hC hB (𝔅 := 𝔅) (L := L) v' x.2.2
  refine Constraints.ext_mapOf (𝔅 := 𝔅) (L := L) (hD.par_tauV (x := x) rfl) fun y _ => ?_
  by_cases hy : y ∈ C
  · refine (mapOf_tau_off fun q h => disjoint_left.1 (hC.disjoint_disc 𝔅 (pairPt_mem q)) h hy).trans ?_
    exact (mapOf_swapV_mem hC hB v' _ hy).trans (mapOf_swapV_mem hC hB v' _ hy).symm
  · have h1 := hD.mapOf_tauV (hβ := hβ) (x := x) rfl y
    rw [mapOf_swapV_notMem hC hB v' _ hy] at h1 ⊢
    exact sub_left_injective h1

theorem pushV_swapV {R : TargetProj L} {v' : (ZSp δ hB N) 0} (h : ∀ y ∈ C, (mapOf δ 𝔅 L hB v' y).2 ∈ range L.emb) (v : (ZSp δ hB N) 0) : pushV 𝔅 R hB (swapV hC hB v' v) = swapV hC hB v' (pushV 𝔅 R hB v) := by
  refine Constraints.ext_mapOf (𝔅 := 𝔅) (L := L) ((par_pushV 𝔅 R hB _).trans (par_pushV 𝔅 R hB v).symm) fun y hy => ?_
  rw [mapOf_pushV 𝔅 R hB _ hy]
  by_cases hyC : y ∈ C
  · rw [mapOf_swapV_mem hC hB _ _ hyC, mapOf_swapV_mem hC hB _ _ hyC, R.apply_of_mem (h y hyC)]
  · rw [mapOf_swapV_notMem hC hB _ _ hyC, mapOf_swapV_notMem hC hB _ _ hyC, mapOf_pushV 𝔅 R hB _ hy]

theorem tgt_swapV {β : ℝ → ℝ} {hβ : IsCutoff β} {R : TargetProj L} {v' : (ZSp δ hB N) 0} (h : ∀ y ∈ C, (mapOf δ 𝔅 L hB v' y).2 ∈ range L.emb) (x : (GSp δ hB N) 0) :
    tgt hβ 𝔅 R hB ((x.1, x.2.1, swapV hC hB v' x.2.2) : (GSp δ hB N) 0) = (x.1, x.2.1, swapV hC hB v' (tgt hβ 𝔅 R hB x).2.2) := by
  have h3 : pushG 𝔅 R hB (tau hβ 𝔅 L hB ((x.1, x.2.1, swapV hC hB v' x.2.2) : (GSp δ hB N) 0)) =
      ((x.1, x.2.1, swapV hC hB v' (pushG 𝔅 R hB (tau hβ 𝔅 L hB x)).2.2) : (GSp δ hB N) 0) :=
    congrArg (fun v => ((x.1, x.2.1, v) : (GSp δ hB N) 0)) ((congrArg (pushV 𝔅 R hB) (tauV_swapV hC hB (hβ := hβ) _ x)).trans (pushV_swapV hC hB h _))
  exact (congrArg (tau hβ 𝔅 L hB) h3).trans (congrArg (fun v => ((x.1, x.2.1, v) : (GSp δ hB N) 0)) (tauV_swapV hC hB (hβ := hβ) (L := L) _ (pushG 𝔅 R hB (tau hβ 𝔅 L hB x))))

end Swap

/-! ## The glued data -/

section Glue

variable {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {hB : B.IsBuilding 3 (δ.δ 0).δ} {𝔅 : BuildingDisks B} {L : BaseLoops B N}
  {β : ℝ → ℝ} {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c))

variable {C : Set (NodedSurface.sigma Y).S} (hC : IsFreePart B C)

/-- The shifts of the floors commute with the exchange of the map on `C`. -/
theorem zShift_swapV (c : Fin (B.top + 1) → ℝ) (v' v : (ZSp δ hB N) 0) : zShift 𝔅 L hB c (swapV hC hB v' v) = swapV hC hB (zShift 𝔅 L hB c v') (zShift 𝔅 L hB c v) := by
  have e1 : ∀ w : (ZSp δ hB N) 0, ZSp.par (zShift 𝔅 L hB c w) = shiftPar hB c (ZSp.par w) := fun w => by unfold zShift; exact ZSp.par_mk _ _
  refine Constraints.ext_mapOf (𝔅 := 𝔅) (L := L) ((e1 _).trans (e1 v).symm) fun y hy => ?_
  rw [mapOf_zShift 𝔅 L hB c _ hy]
  by_cases hyC : y ∈ C
  · rw [mapOf_swapV_mem hC hB _ _ hyC, mapOf_swapV_mem hC hB _ _ hyC, mapOf_zShift 𝔅 L hB c _ hy]
  · rw [mapOf_swapV_notMem hC hB _ _ hyC, mapOf_swapV_notMem hC hB _ _ hyC, mapOf_zShift 𝔅 L hB c _ hy]

/-- The glued map does not change on the pieces which do not meet `C`. -/
theorem glueMap_swapV (v' : (ZSp δ hB N) 0) (x : (GSp δ hB N) 0) (ζ : (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).S) (h : ∀ y : (NodedSurface.sigma Y).S, y.1 = ζ.1 → y ∉ C) :
    glueMap β 𝔅 L hk ((x.1, x.2.1, swapV hC hB v' x.2.2) : (GSp δ hB N) 0) ζ = glueMap β 𝔅 L hk x ζ := by
  refine congrArg (fun f => vecGlue (𝔅.𝒟 ζ.1) (gluePar x ζ.1) β f ζ.2) (funext fun p => ?_)
  unfold shiftedMap
  rw [zShift_swapV hC]
  exact mapOf_swapV_notMem hC hB _ _ (h ⟨ζ.1, p⟩ rfl)

/-- The value of the glued map if it does not lie in `Q`. -/
theorem glueQ_of_notMem {x : (GSp δ hB N) 0} {ζ : (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).S} (h : (glueMap β 𝔅 L hk x ζ).2 ∉ range L.emb) : glueQ β 𝔅 L hk x ζ = B.u (BuildingData.rep hk ζ) := dif_neg h

end Glue

/-- Regular data have maps with ends. -/
theorem BuildingData.IsRegular.isEndMap {X : NodedSurface} {B : BuildingData H X} {k : ℕ} {δ : OrbitsStar H → ℝ} (h : B.IsRegular k δ) (hs : B.IsShape) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) :
    IsEndMap H X k B.punct X.nodalPts B.u where
  finite_P := hs.finite_punct
  finite_N := X.finite_nodalPts
  smooth x hx hn := by
    have h1 : IsOpen B.punctᶜ := hs.finite_punct.isClosed.isOpen_compl
    refine NodedSurface.contMDiffAt_of_isHlocNear hk ?_ (h.regular x hx hn).2
    filter_upwards [h1.mem_nhds hx] with y hy using h.continuousOn_u.continuousAt (h1.mem_nhds hy)
  node x hx hn := by
    have h1 : IsOpen B.punctᶜ := hs.finite_punct.isClosed.isOpen_compl
    obtain ⟨p, hp, hxp⟩ := hn
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hxp
    refine ⟨h.continuousOn_u.continuousAt (h1.mem_nhds hx), _, hδ none, ?_⟩
    rcases hs.floor_node x y hp with h2 | h2 | h2
    · exact (h.nodal x y ⟨hp, h2⟩).2.1
    · exact absurd (Or.inl (Or.inr ⟨y, h2⟩)) hx
    · exact absurd (Or.inr (Or.inr ⟨y, h2⟩)) hx
  ends x hx := by
    have h1 : IsOpen B.punctᶜ := hs.finite_punct.isClosed.isOpen_compl
    have ha : ∀ᶠ y in 𝓝[≠] x, ContinuousAt B.a y := (eventually_notMem hs.finite_punct x).mono fun y hy => h.continuousOn_a.continuousAt (h1.mem_nhds hy)
    obtain ⟨R, hR⟩ : ∃ P, B.orbit x = some P := by
      rcases ho : B.orbit x with _ | P
      · exact absurd hx ((hs.orbit_none x).1 ho)
      · exact ⟨P, rfl⟩
    rcases hx with hx | hx
    · exact ⟨1, _, R.1, B.a, Or.inl rfl, hδ _, R.2, ha, h.end_pos x hx R hR⟩
    · exact ⟨-1, _, R.1, B.a, Or.inr rfl, hδ _, R.2, ha, h.end_neg x hx R hR⟩

/-- **Another map on an open and closed set with values in a set on which the area is `0`.** -/
theorem BuildingData.IsBuilding.withMaps_of_values {X : NodedSurface} {D : BuildingData H X} (hD : D.IsBuilding 3 (δ.δ 0).δ) {a' : X.S → ℝ} {u' : X.S → Q} (hr : (D.withMaps a' u').IsRegular 3 (δ.δ 0).δ)
    (hs : (D.withMaps a' u').IsShape) {Z : Set X.S} (hZ : IsClopen Z) (hpu : ∀ ζ ∈ Z, ζ ∉ D.punct) (hoff : ∀ ζ ∉ Z, u' ζ = D.u ζ) {V : Set Q}
    (hV : ∀ {X : NodedSurface} {P N : Set X.S} {u : X.S → Q}, IsEndMap H X 3 P N u → ∀ {C : Set X.S}, IsClopen C → (∀ x ∈ C, x ∉ P) → (∀ x ∈ C, u x ∈ V) → X.surfaceIntegral (C.indicator (pullOm H.om u)) = 0)
    (hval : ∀ ζ ∈ Z, u' ζ ∈ V) (hS : ∀ ζ ∈ Z, 3 ≤ (D.special ∩ connectedComponent ζ).ncard) : (D.withMaps a' u').IsBuilding 3 (δ.δ 0).δ := by
  have hem : IsEndMap H X 3 D.punct X.nodalPts u' := hr.isEndMap hs le_rfl (δ.δ 0).pos
  refine hD.withMaps (C := Z) hr hZ hpu hoff (fun ζ hζ => ?_) fun ζ hζ hun => ?_
  · have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 _
    have h1 : connectedComponent ζ ⊆ Z := hZ.connectedComponent_subset hζ
    exact (hV hem isClopen_connectedComponent (fun y hy => hpu y (h1 hy)) fun y hy => hval y (h1 hy)).ge
  · have h4 := hS ζ hζ
    rcases hun with ⟨-, h5⟩ | ⟨-, h5⟩
    · have h6 : (D.special ∩ connectedComponent ζ).ncard ≤ 2 := h5
      omega
    · have h6 : D.special ∩ connectedComponent ζ = ∅ := h5
      rw [h6, ncard_empty] at h4; omega

section Main

variable [T2Space Q] [CompactSpace Q] {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {hB : B.IsBuilding 3 (δ.δ 0).δ} {𝔅 : BuildingDisks B} {L : BaseLoops B N}
  {β : ℝ → ℝ} {hβ : IsCutoff β} {R : TargetProj L} {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c)) {C : Set (NodedSurface.sigma Y).S} (hC : IsFreePart B C)
  {c : I} (hc : C = {x | x.1 = c}) (hconn : IsPreconnected C) (hm : 3 ≤ (B.mark ∩ C).ncard)

include hC hc in
theorem mem_core_of_free (a : MultiPar Y) {y : (NodedSurface.sigma Y).S} (hy : y ∈ C) : y ∈ MultiDisks.core 𝔅.𝒟 a := fun x _ _ => by
  refine hC.nodal (⟨y.1, x⟩ : (NodedSurface.sigma Y).S) (by rw [hc] at hy ⊢; exact hy) (nodal_piece.2 x.2)

variable {a' : (NodedSurface.sigma Y).S → ℝ} {u' : (NodedSurface.sigma Y).S → Q} (hB' : (B.withMaps a' u').IsBuilding 3 (δ.δ 0).δ) (hu : ∀ y ∉ C, u' y = B.u y)

set_option maxHeartbeats 1000000 in
include hC hc hconn hm hu in
/-- **The glued data with the other map on `C` are a building.** -/
theorem isBuilding_glue_of_swapV (hkf : ∀ z ∈ B.neg ∪ B.pos, ∀ᶠ y : (NodedSurface.sigma Y).S in 𝓝 z, (k y.1).J y.2 = (Y y.1).j.J y.2) {v' : (ZSp δ hB N) 0} {x : (GSp δ hB N) 0}
    (hx : x ∈ tgtDom hβ 𝔅 R hB) (ht : tgt hβ 𝔅 R hB x = x) (hD : (glueBuilding β 𝔅 L hk ((x.1, x.2.1, swapV hC hB v' x.2.2) : (GSp δ hB N) 0)).IsBuilding 3 (δ.δ 0).δ) {V : Set Q}
    (hV : ∀ {X : NodedSurface} {P N : Set X.S} {u : X.S → Q}, IsEndMap H X 3 P N u → ∀ {C : Set X.S}, IsClopen C → (∀ x ∈ C, x ∉ P) → (∀ x ∈ C, u x ∈ V) → X.surfaceIntegral (C.indicator (pullOm H.om u)) = 0)
    (hval : ∀ y ∈ C, ∀ q, (mapOf δ 𝔅 L hB x.2.2 y).2 = L.emb q → q ∈ V) :
    (glueBuilding (hB := hB') β (𝔅.withMaps a' u') (L.withMaps a' u') hk x).IsBuilding 3 (δ.δ 0).δ := by
  have hx' : x ∈ tgtDom hβ (𝔅.withMaps a' u') (R.withMaps a' u') hB' := by rw [tgtDom_withMaps a' u' hB hB' 𝔅 L]; exact hx
  have ht' : tgt hβ (𝔅.withMaps a' u') (R.withMaps a' u') hB' x = x := (tgt_withMaps a' u' hB hB' 𝔅 L hβ R x).trans ht
  have hr := isRegular_glueBuilding (hB := hB') hk hx' ht' hkf
  have hxg := mem_glueDom_of_tauDom hx.1.1
  have hs : (glueBuilding (hB := hB') β (𝔅.withMaps a' u') (L.withMaps a' u') hk x).IsShape := isShape_glueBuilding (hB := hB') hk hxg
  set D := glueBuilding β 𝔅 L hk ((x.1, x.2.1, swapV hC hB v' x.2.2) : (GSp δ hB N) 0) with hDd
  set G := glueBuilding (hB := hB') β (𝔅.withMaps a' u') (L.withMaps a' u') hk x with hG
  have hGD : G = D.withMaps G.a G.u := rfl
  let Z : Set (MultiDisks.glued 𝔅.𝒟 (gluePar x) hk).S := {ζ | ζ.1 = c}
  have hZ : IsClopen Z := NodedSurface.isClopen_fst c
  have hrep : ∀ ζ ∈ Z, ∃ y ∈ C, MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y = ζ := fun ζ hζ => by
    obtain ⟨y, -, rfl⟩ := MultiDisks.exists_rep hk ζ
    exact ⟨y, by rw [hc]; exact hζ, rfl⟩
  have hcore : ∀ y ∈ C, y ∈ MultiDisks.core 𝔅.𝒟 (gluePar x) := fun y hy => mem_core_of_free hC hc _ hy
  have hpu : ∀ ζ ∈ Z, ζ ∉ D.punct := fun ζ hζ h => by
    obtain ⟨y, hy, rfl⟩ := hrep ζ hζ
    exact hC.punct y hy (((isShape_withAngles 𝔅 _).proj_mem_glue_punct hk (admissible_withAngles hxg) (𝔅.free_subset_core _) (MultiDisks.core_subset_dom (hcore y hy))).1 h)
  have hGV : ∀ ζ ∈ Z, G.u ζ ∈ V := fun ζ hζ => by
    obtain ⟨y, hy, rfl⟩ := hrep ζ hζ
    have h1 := ((tgt_eq_iff hk hx.1).1 ht).2 y (MultiDisks.core_subset_dom (hcore y hy)) (hC.punct y hy)
    have h2 := (glueMap_core 𝔅 L hk hβ x (hcore y hy)).trans (shiftedMap_apply 𝔅 L x (hC.punct y hy))
    obtain ⟨q, hq⟩ := h1
    have h3 : (mapOf δ 𝔅 L hB x.2.2 y).2 = L.emb q := (congrArg Prod.snd h2).symm.trans hq.symm
    have h4 : G.u (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk y) = q := (glueQ_core (hB := hB') (𝔅 := 𝔅.withMaps a' u') (L := L.withMaps a' u') hk hβ (hcore y hy) (hC.punct y hy) h3).1
    exact h4.symm ▸ hval y hy q h3
  have key := hD.withMaps_of_values (a' := G.a) (u' := G.u) hr hs hZ hpu (V := V) (hoff := ?_) hV hGV ?_
  · exact key
  · intro ζ hζ
    have h1 : ∀ y : (NodedSurface.sigma Y).S, y.1 = ζ.1 → y ∉ C := fun y hy h => hζ (by rw [hc] at h; exact hy.symm.trans h)
    have h2 := glueMap_swapV hk hC (β := β) (L := L) v' x ζ h1
    have h3 : (BuildingData.rep hk ζ).1 = ζ.1 := congrArg Sigma.fst (BuildingData.proj_rep hk ζ)
    have h4 := congrFun (glueMap_withMaps a' u' hB hB' 𝔅 L hk (β := β) x) ζ
    by_cases h5 : (glueMap β 𝔅 L hk x ζ).2 ∈ range L.emb
    · obtain ⟨q, hq⟩ := h5
      exact (glueQ_eq (hB := hB') (𝔅 := 𝔅.withMaps a' u') (L := L.withMaps a' u') hk ((congrArg Prod.snd h4).trans hq.symm)).trans (glueQ_eq hk ((congrArg Prod.snd h2).trans hq.symm)).symm
    · have h6 : (glueMap β 𝔅 L hk ((x.1, x.2.1, swapV hC hB v' x.2.2) : (GSp δ hB N) 0) ζ).2 ∉ range L.emb := by rw [h2]; exact h5
      have h7 : (glueMap (hB := hB') β (𝔅.withMaps a' u') (L.withMaps a' u') hk x ζ).2 ∉ range L.emb := by rw [h4]; exact h5
      have e1 := glueQ_of_notMem (hB := hB') (𝔅 := 𝔅.withMaps a' u') (L := L.withMaps a' u') hk h7
      have e2 := glueQ_of_notMem hk h6
      exact e1.trans ((hu _ (h1 _ h3)).trans e2.symm)
  · intro ζ hζ
    have h1 : IsPreconnected (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk '' C) := hconn.image _ fun y hy => (MultiDisks.continuousAt_proj hk (MultiDisks.core_subset_dom (hcore y hy))).continuousWithinAt
    obtain ⟨y, hy, hyζ⟩ := hrep ζ hζ
    have h2 : MultiDisks.proj 𝔅.𝒟 (gluePar x) hk '' C ⊆ connectedComponent ζ := h1.subset_connectedComponent ⟨y, hy, hyζ⟩
    have h3 : MultiDisks.proj 𝔅.𝒟 (gluePar x) hk '' (B.mark ∩ C) ⊆ D.special ∩ connectedComponent ζ := by
      rintro _ ⟨z, ⟨hz, hzC⟩, rfl⟩
      exact ⟨Or.inl (Or.inl (Or.inr ⟨z, hz, rfl⟩)), h2 ⟨z, hzC, rfl⟩⟩
    refine hm.trans ?_
    rw [← ((MultiDisks.injOn_core hk).mono fun z hz => hcore z hz.2).ncard_image]
    exact ncard_le_ncard h3 (hD.finite_special.subset inter_subset_left)

end Main

end SFT
