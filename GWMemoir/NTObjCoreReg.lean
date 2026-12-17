import GWMemoir.NTDense
import GWMemoir.NTLinCap
import GWMemoir.NTChartEx
import GWMemoir.P1NZeroReg

/-!
# The maps `M ∘ exp_{c.fold}(η)` on a tree of spheres: regularity

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.1 (p. 3) and
§3.1 (pp. 66–68), for the nodal charts on a tree of round spheres (`SphTree`) at a normalized
centre `c` (`NTCentre`) with the data `C : NTChart T c`; the generalization of
`GWMemoir.P1NZeroReg` §§6–7 from `twoSpheres` to trees.  The map of a section `η` along
`c.fold` is `M ∘ ntExp c L η = M ∘ exp_{c.fold}(η)` for a local addition `L` of `S²` and a smooth
`M : S² → S²`.

## The standard centres

`NTOCStd c`: the map on every main component is the identity, so the ghost components are
constant `e₂` and the main components carry nodal points only at `e₂` (`ntoc_main_sgn`).  It
holds for `NTCentre.std` (`ntocStd_std`).

## Contents

* `ntoc_comp_of_mem_source`: a chart of `NTSph k` at a point of the component `v` stays on `v`;
* `ntoc_hloc_of_chart`, `ntoc_hloc_of_polar`: the class `H³_loc` from the readings in a disc
  chart and in the polar coordinates of a neck (charts `nodeChart`);
* `ntoc_hol_symm`: the neck chart of the node `j` is `ntSgnHol b` on the component `v` of its
  nodal point `endPt (v, b)`;
* `ntoc_fold_symm`, `ntoc_fold_smooth`: for a standard centre, `c.fold` maps every neck chart
  into the chart of `S²` at `e₂`, smoothly;
* **`ntoc_continuous`**, **`ntoc_sobInvHloc_chart`**, **`ntoc_isHlocNear`**: continuity and the
  class `H³_loc` away from the nodal points (any centre);
* **`ntoc_class_chart`**, **`ntoc_isClassNear`**: the class `(3, δ₀)` at every nodal point, both
  ends of every node (standard centres), `0 ≤ δ₀ < 2π`;
* `NTOCReg d u`: continuous, of class `(3, d)` at the nodal points, `H³_loc` elsewhere, matching
  at the nodes (the regularity part of a stable map on `T.X`);
* **`ntoc_reg_of_small`**, **`ntoc_exists_small`**, **`ntoc_exists_reg`**: there is `r₀ > 0`
  such that for every smooth `M` and every continuous matching section `η` represented by
  `v` with `‖v‖ < r₀`, `M ∘ exp_{c.fold}(η)` satisfies `NTOCReg δ₀`; `ntocEta`,
  **`ntoc_exists_reg_eta`**: the same for the points of `E_c`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open S2Q

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. Standard centres -/

section Std

variable {m : ℕ} {T : SphTree m}

/-- **A standard centre**: the identity on every main component. -/
def NTOCStd (c : NTCentre T) : Prop := ∀ v ∈ c.main, c.u v = id

theorem ntocStd_std (main : Finset (Fin (T.k + 1)))
    (h : ∀ v ∈ main, T.endPt (v, false) ∉ T.X.nodalPts) : NTOCStd (NTCentre.std T main h) :=
  fun _ hv => NTCentre.std_u_main hv

theorem ntocStd_ntCentre2 : NTOCStd ntCentre2 := ntocStd_std _ _

theorem ntocStd_ntCentre3 : NTOCStd ntCentre3 := ntocStd_std _ _

/-- **The nodal points of a main component of a standard centre are at `e₂`.** -/
theorem ntoc_main_sgn {c : NTCentre T} (hstd : NTOCStd c) {vb : Fin (T.k + 1) × Bool}
    (hv : vb.1 ∈ c.main) (hn : T.endPt vb ∈ T.X.nodalPts) : vb.2 = true := by
  have h := c.u_endPt vb hn
  rw [hstd _ hv, id] at h
  exact ntSignPt_injective (h.trans rfl)

end Std

/-! ## 2. Charts on a tree -/

section Charts

/-- **A chart of `NTSph k` at a point of the component `v` stays on `v`.** -/
theorem ntoc_comp_of_mem_source {k : ℕ} {v : Fin (k + 1)} {z : S2} {y : NTSph k}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E2) (NTSph.comp k v z)).source) :
    y = NTSph.comp k v ((extChartAt 𝓘(ℝ, E2) z).symm
      (extChartAt 𝓘(ℝ, E2) (NTSph.comp k v z) y)) := by
  have h := (extChartAt 𝓘(ℝ, E2) (NTSph.comp k v z)).left_inv hy
  rw [ntExtChart_symm] at h
  exact h.symm

/-- A point of `S²` in the chart at `c` gives a point of the component `v` in the chart of
`NTSph k` at `comp v c`. -/
theorem ntoc_comp_mem_source {k : ℕ} (v : Fin (k + 1)) {c y : S2}
    (h : y ∈ (extChartAt 𝓘(ℝ, E2) c).source) :
    NTSph.comp k v y ∈ (extChartAt 𝓘(ℝ, E2) (NTSph.comp k v c)).source := by
  have := (extChartAt 𝓘(ℝ, E2) (NTSph.comp k v c)).map_target
    (x := extChartAt 𝓘(ℝ, E2) c y) ((NTSph.target_univ k _).symm ▸ mem_univ _)
  rw [ntExtChart_symm, Function.comp_apply, (extChartAt 𝓘(ℝ, E2) c).left_inv h] at this
  exact this

variable {m : ℕ} {T : SphTree m}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The class `SobInvAt` read in the chart at `c` gives the class `H^k_loc` at the points of
its source. -/
lemma ntoc_hloc_of_chart {k : ℕ} {c y : T.X.S} (hy : y ∈ (chartAt E2 c).source)
    {f : T.X.S → F}
    (h : SobInvAt sobInv_LE2 k (f ∘ (extChartAt 𝓘(ℝ, E2) c).symm) (extChartAt 𝓘(ℝ, E2) c y)) :
    SobInvHloc k f y := by
  have hφ : ∀ x ∈ (chartAt E2 c).source,
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt E2 c) x := fun x hx =>
    (contMDiffOn_chart (I := 𝓘(ℝ, E2)) (x := c)).contMDiffAt
      ((chartAt E2 c).open_source.mem_nhds hx)
  have hφs : ∀ w ∈ (chartAt E2 c).target,
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt E2 c).symm w := fun w hw =>
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, E2)) (x := c)).contMDiffAt
      ((chartAt E2 c).open_target.mem_nhds hw)
  have e1 : (⇑(chartAt E2 c) : T.X.S → E2) = ⇑(extChartAt 𝓘(ℝ, E2) c) := by simp
  have e2 : (⇑(chartAt E2 c).symm : E2 → T.X.S) = ⇑(extChartAt 𝓘(ℝ, E2) c).symm := by simp
  exact (sobInvHloc_iff_chart sobInv_LE2 (chartAt E2 c) hφ hφs hy f).2 (by
    rw [e1, e2]; exact h)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {u : T.X.S → Q} {A : SectionAtlas (E := E) T.X u}

/-- The class `SobInvAt` read in the polar coordinates of a neck with the chart `nodeChart`
gives the class `H³_loc`. -/
lemma ntoc_hloc_of_polar (hA : ∀ j, A.hol j = T.nodeChart (A.node j)) (j : Fin A.nn)
    {f : T.X.S → F} {p₀ : ℝ × ℝ}
    (hS : SobInvAt saGL 3 (fun p => f (T.X.polar (A.hol j) p)) p₀) :
    SobInvHloc 3 f (T.X.polar (A.hol j) p₀) := by
  have hL : SobInvAt sobInv_Lℂ 3 (f ∘ (A.hol j).symm) (expPolar p₀) :=
    saG_sobInvAt_expPolar (F := f ∘ (A.hol j).symm) hS
  have ht : expPolar p₀ ∈ (A.hol j).target := by rw [hA j, SphTree.nodeChart_target]; trivial
  have hy : T.X.polar (A.hol j) p₀ ∈ (A.hol j).source := (A.hol j).map_target ht
  have hφ : ∀ y ∈ (A.hol j).source, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (A.hol j) y := by
    rw [hA j]; exact T.contMDiffAt_nodeChart _
  have hφs : ∀ w ∈ (A.hol j).target, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (A.hol j).symm w := by
    rw [hA j]; exact fun w _ => T.contMDiff_nodeChart_symm _ w
  refine (sobInvHloc_iff_chart sobInv_Lℂ (A.hol j) hφ hφs hy f).2 ?_
  have e : (A.hol j) (T.X.polar (A.hol j) p₀) = expPolar p₀ := (A.hol j).right_inv ht
  rw [e]; exact hL

/-- **The neck chart of the node `j`** is the chart `ntSgnHol b` on the component `v` of its
nodal point `endPt (v, b)`. -/
theorem ntoc_hol_symm (hA : ∀ j, A.hol j = T.nodeChart (A.node j)) (j : Fin A.nn) :
    ∃ vb : Fin (T.k + 1) × Bool, A.node j = T.endPt vb ∧
      ∀ w : ℂ, (A.hol j).symm w = NTSph.comp T.k vb.1 ((ntSgnHol vb.2).symm w) := by
  obtain ⟨q', hq, hj⟩ := A.node_nodal j
  obtain ⟨vb, hvb⟩ := T.exists_endPt_of_nodal ⟨q', hq, hj⟩
  refine ⟨vb, hvb, fun w => ?_⟩
  rw [hA j, hvb, SphTree.nodeChart_endPt, NTSph.liftChart_symm]
  rfl

/-- The polar coordinates of the neck `j`, on the component of its nodal point. -/
theorem ntoc_polar_eq (hA : ∀ j, A.hol j = T.nodeChart (A.node j)) (j : Fin A.nn)
    {vb : Fin (T.k + 1) × Bool} (hvb : A.node j = T.endPt vb) (p : ℝ × ℝ) :
    T.X.polar (A.hol j) p = NTSph.comp T.k vb.1 ((ntSgnHol vb.2).symm (expPolar p)) := by
  rw [NodalSurface.polar_eq, hA j, hvb, SphTree.nodeChart_endPt, NTSph.liftChart_symm]
  rfl

end Charts

/-! ## 3. The centre in the neck charts -/

section Fold

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (hstd : NTOCStd c)

/-- `σ₋₁⁻¹` maps into the chart of `S²` at `e₂`. -/
lemma ntoc_chi_symm_mem (w : ℂ) : (ntSgnHol true).symm w ∈ (φp).source := by
  rw [ntE2_source]
  exact nodeSa_chi_symm_ne w

include hstd in
/-- On a component `v` with a nodal point `endPt (v, b)`, a standard centre maps `ntSgnHol b`
into the chart of `S²` at `e₂`, and this reading is smooth. -/
lemma ntoc_u_hol (vb : Fin (T.k + 1) × Bool) (hn : T.endPt vb ∈ T.X.nodalPts) :
    (∀ w : ℂ, c.u vb.1 ((ntSgnHol vb.2).symm w) ∈ (φp).source) ∧
      ContDiff ℝ ∞ fun w : ℂ => φp (c.u vb.1 ((ntSgnHol vb.2).symm w)) := by
  by_cases hv : vb.1 ∈ c.main
  · have hb := ntoc_main_sgn hstd hv hn
    rw [hstd _ hv]
    obtain ⟨v, b⟩ := vb
    simp only at hb
    subst hb
    refine ⟨fun w => ntoc_chi_symm_mem w, ?_⟩
    refine contMDiff_iff_contDiff.1 fun w => ?_
    exact ContMDiffAt.comp (g := φp) (f := fun w => (ntSgnHol true).symm w) w
      (contMDiffAt_extChartAt' (by
        rw [← extChartAt_source 𝓘(ℝ, E2)]; exact ntoc_chi_symm_mem w))
      (ntSgnHol_contMDiff_symm true w)
  · rw [c.u_ghost hv]
    exact ⟨fun _ => mem_extChartAt_source _, contDiff_const⟩

include hstd in
/-- **A standard centre maps every neck chart into the chart of `S²` at `e₂`.** -/
lemma ntoc_fold_symm (j : Fin C.A.nn) (w : ℂ) :
    c.fold ((C.A.hol j).symm w) ∈ (extChartAt 𝓘(ℝ, E2) (c.fold (C.A.node j))).source := by
  obtain ⟨vb, hvb, hs⟩ := ntoc_hol_symm C.hA j
  rw [C.fold_node j, hs, c.fold_comp_apply]
  exact (ntoc_u_hol hstd vb (hvb ▸ C.node_nodal j)).1 w

include hstd in
/-- **The centre in a neck chart and the chart of `S²` at `e₂` is smooth.** -/
lemma ntoc_fold_smooth (j : Fin C.A.nn) : ContDiff ℝ ∞ fun w : ℂ =>
    extChartAt 𝓘(ℝ, E2) (c.fold (C.A.node j)) (c.fold ((C.A.hol j).symm w)) := by
  obtain ⟨vb, hvb, hs⟩ := ntoc_hol_symm C.hA j
  rw [C.fold_node j]
  have e : (fun w : ℂ => φp (c.fold ((C.A.hol j).symm w))) =
      fun w : ℂ => φp (c.u vb.1 ((ntSgnHol vb.2).symm w)) :=
    funext fun w => by rw [hs, c.fold_comp_apply]
  rw [e]
  exact (ntoc_u_hol hstd vb (hvb ▸ C.node_nodal j)).2

end Fold

/-! ## 4. Continuity, the local class, and the class at the nodal points -/

section Maps

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (L : LocalAddition E2 S2)
  {M : S2 → S2} (hM : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ M) {η : Section E2 T.X}
  {v : (blocks C.A C.δ C.h0 C.hmono) 0} (hc : IsContSection c.fold η)
  (hr : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v)
  (hs : P1nzSmall L C.ntAtlas η)

include hM hc hs in
/-- **`M ∘ exp_{c.fold}(η)` is continuous** for a small continuous section `η`. -/
theorem ntoc_continuous : Continuous fun y => M (ntExp c L η y) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hu := c.contMDiff_fold.continuous
  rcases C.ntAtlas.cover x with ⟨i, p, hp, rfl⟩ | ⟨j, rfl | ⟨p, hp, rfl⟩⟩
  · exact p1nz_continuousAt hu hM.continuous hc
      (nt_discsInCharts C i p (closedDisc_sub_KP (p1sa_core_sub hp))) (hs.1 i p hp)
  · exact p1nz_continuousAt hu hM.continuous hc (mem_extChartAt_source _) (hs.2 j).1
  · exact p1nz_continuousAt hu hM.continuous hc
      (C.ntAtlas.neck_chart j p (by linarith)).2 ((hs.2 j).2 p hp)

include hM hc hr hs in
/-- **`φ_{q'} ∘ M ∘ exp_{c.fold}(η)` is of class `H³_loc` away from the nodal points**, for a
small continuous section `η` represented by a block tuple and every chart `φ_{q'}` of `S²` at
the value. -/
theorem ntoc_sobInvHloc_chart {x : T.X.S} (hx : x ∉ T.X.nodalPts) (q' : S2)
    (hq' : M (ntExp c L η x) ∈ (extChartAt 𝓘(ℝ, E2) q').source) :
    SobInvHloc 3 (fun y => extChartAt 𝓘(ℝ, E2) q' (M (ntExp c L η y))) x := by
  have key : ∀ z y₀ : T.X.S,
      c.fold y₀ ∈ (extChartAt 𝓘(ℝ, E2) (c.fold z)).source →
      SobInvHloc 3 (secAt c.fold z η) y₀ →
      p1nzG c.fold z η y₀ ∈ S2Q.qDom L (c.fold z) →
      M (ntExp c L η y₀) ∈ (extChartAt 𝓘(ℝ, E2) q').source →
      SobInvHloc 3 (fun y => extChartAt 𝓘(ℝ, E2) q' (M (ntExp c L η y))) y₀ :=
    fun z y₀ h1 h2 h3 h4 =>
      p1nz_sobInvHloc_comp (L := L) c.contMDiff_fold hM h1 h2 h3 q' h4
  revert hq'
  rcases C.ntAtlas.cover x with ⟨i, p, hp, rfl⟩ | ⟨j, rfl | ⟨p, hp, rfl⟩⟩
  · refine key (C.A.center i) _
      (nt_discsInCharts C i p (closedDisc_sub_KP (p1sa_core_sub hp))) ?_ (hs.1 i p hp)
    refine ntoc_hloc_of_chart (by
      rw [← extChartAt_source (I := 𝓘(ℝ, E2))]
      exact discPt_mem_source T.chartsOnto _ _ _) ?_
    rw [extChartAt_discPt T.chartsOnto]
    exact p1nz_disc_sobInvAt (A := C.ntAtlas) T.chartsOnto c.contMDiff_fold
      (nt_discsInCharts C) C.δ C.h0 C.hmono hc hr i hp
  · exact absurd (C.node_nodal j) hx
  · exact key (C.A.node j) _ (C.ntAtlas.neck_chart j p (by linarith)).2
      (ntoc_hloc_of_polar (A := C.ntAtlas) C.hA j
        (p1nz_neck_sobInvAt (A := C.ntAtlas) c.contMDiff_fold.continuous hc hr j hp))
      ((hs.2 j).2 p hp)

include hM hc hr hs in
/-- **`M ∘ exp_{c.fold}(η)` is of class `H³_loc` away from the nodal points.** -/
theorem ntoc_isHlocNear {x : T.X.S} (hx : x ∉ T.X.nodalPts) :
    T.X.IsHlocNear (E := E2) 3 (fun y => M (ntExp c L η y)) x :=
  p1sr_isHlocNear_of T.X T.chartsOnto
    (ntoc_continuous C L hM hc hs).continuousAt
    (ntoc_sobInvHloc_chart C L hM hc hr hs hx _ (mem_extChartAt_source _))

variable (hstd : NTOCStd c)

set_option maxHeartbeats 1000000 in -- the elaboration of the chart transports
include hstd hM hc hr hs in
/-- **The class `(3, δ₀)` of `M ∘ exp_{c.fold}(η)` at the nodal point of the neck `j`, read in
a chart `φ_{q'}` of `S²`**, `0 ≤ δ₀ < 2π`, for a standard centre and a small continuous section
`η` represented by a block tuple. -/
theorem ntoc_class_chart (hδ0 : 0 ≤ C.δ 0) (hδ : C.δ 0 < 2 * Real.pi) (j : Fin C.A.nn) (q' : S2)
    (hq' : M (ntExp c L η (C.A.node j)) ∈ (extChartAt 𝓘(ℝ, E2) q').source) :
    ∃ s₁ : ℝ, (∀ p : ℝ × ℝ, s₁ ≤ p.1 →
        M (ntExp c L η (T.X.polar (C.A.hol j) p)) ∈ (extChartAt 𝓘(ℝ, E2) q').source) ∧
      ∀ ℓ : E2 →L[ℝ] ℝ, MemH 3 (C.δ 0) fun p : ℝ × ℝ => Real.smoothTransition (p.1 - s₁) *
        ℓ (extChartAt 𝓘(ℝ, E2) q' (M (ntExp c L η (T.X.polar (C.A.hol j) p))) -
          extChartAt 𝓘(ℝ, E2) q' (M (ntExp c L η (C.A.node j)))) := by
  set x := C.A.node j with hxdef
  set φ := C.A.hol j with hφdef
  have hφ : T.X.IsHolChart φ x := C.A.isHol j
  have hφt : φ.target = univ := by rw [hφdef, C.hA j]; exact T.nodeChart_target _
  have hx0 : φ x = 0 := hφ.2.1
  have hsymm0 : φ.symm 0 = x := by rw [← hx0]; exact φ.left_inv hφ.1
  have hsrc : ∀ w : ℂ, c.fold (φ.symm w) ∈ (extChartAt 𝓘(ℝ, E2) (c.fold x)).source :=
    ntoc_fold_symm C hstd j
  set f : ℂ → E2 := fun w => extChartAt 𝓘(ℝ, E2) (c.fold x) (c.fold (φ.symm w)) with hfdef
  have hf : ContDiff ℝ ∞ f := ntoc_fold_smooth C hstd j
  set b : ℂ → E2 := fun w => secAt c.fold x η (φ.symm w) with hbdef
  have hbc : Continuous b := continuous_iff_continuousAt.2 fun w =>
    ContinuousAt.comp (g := secAt c.fold x η) (f := φ.symm)
      (continuousAt_secAt c.contMDiff_fold.continuous hc (hsrc w))
      (φ.continuousAt_symm (by rw [hφt]; trivial))
  have hb0 : b 0 = η x := by
    simp only [hbdef, hsymm0]
    exact p1nz_secAt_node (A := C.ntAtlas) j η
  set W : ℂ → E2 × E2 := fun w => (f w, b w) with hWdef
  set s' : ℝ := max 0 (C.A.s0 j) + 1 with hs'
  have hH : ∀ ℓ : E2 × E2 →L[ℝ] ℝ, MemH 3 (C.δ 0) fun p : ℝ × ℝ =>
      Real.smoothTransition (p.1 - s') * ℓ (W (expPolar p) - W 0) := by
    intro ℓ
    set ℓ₁ : E2 →L[ℝ] ℝ := ℓ.comp (ContinuousLinearMap.inl ℝ E2 E2) with hℓ₁
    set ℓ₂ : E2 →L[ℝ] ℝ := ℓ.comp (ContinuousLinearMap.inr ℝ E2 E2) with hℓ₂
    have h1 := nodeSec_memH_neck hf ℓ₁ 3 hδ
    have h1' := p1nz_recut_full hδ0 isOpen_univ (mem_univ (0 : ℂ)) (a := 0) (b := s')
      (by rw [hs']; linarith [le_max_left 0 (C.A.s0 j)]) (fun _ _ => mem_univ _)
      (G := fun w => ℓ₁ (f w - f 0))
      (ℓ₁.continuous.comp_continuousOn ((hf.continuous.sub continuous_const).continuousOn))
      (by simpa using h1)
    have h2 := p1nz_neck_memH (A := C.ntAtlas) hr j ℓ₂
    have h2' := p1nz_recut_full hδ0 isOpen_univ (mem_univ (0 : ℂ)) (a := C.A.s0 j) (b := s')
      (by rw [hs']; linarith [le_max_right 0 (C.A.s0 j)]) (fun _ _ => mem_univ _)
      (G := fun w => ℓ₂ (b w - b 0))
      (ℓ₂.continuous.comp_continuousOn ((hbc.sub continuous_const).continuousOn))
      (by rw [hb0]; exact h2)
    refine memH_congr (p1nz_memH_add hδ0 h1'.2 h2'.2 h1'.1 h2'.1)
      (Eventually.of_forall fun p => ?_)
    have e : W (expPolar p) - W 0 =
        ContinuousLinearMap.inl ℝ E2 E2 (f (expPolar p) - f 0) +
          ContinuousLinearMap.inr ℝ E2 E2 (b (expPolar p) - b 0) := by
      simp [hWdef]
    simp only
    rw [e, map_add, mul_add]
    rfl
  have hWc : ContinuousOn W univ := (hf.continuous.prodMk hbc).continuousOn
  have hex : ∀ w : ℂ, ntExp c L η (φ.symm w) = qEx L (c.fold x) (W w) := fun w =>
    p1nz_ex_eq (X := T.X) L c.fold x η (hsrc w)
  have hW0 : W 0 ∈ p1nzU (E' := E2) L (c.fold x) M q' := by
    refine mem_p1nzU (L := L) ?_ ?_
    · have h1 : W 0 = p1nzG c.fold x η x := by
        change p1nzG c.fold x η (φ.symm 0) = _
        rw [hsymm0]
      rw [h1]; exact (hs.2 j).1
    · rw [← hex 0, hsymm0]; exact hq'
  obtain ⟨s₁, hs₁, hmemU, hMem⟩ := p1nz_memH_comp_polar (by norm_num) hδ0 isOpen_univ
    (mem_univ (0 : ℂ)) (s₀ := s') (fun _ _ => mem_univ _) hWc hH
    (isOpen_p1nzU (L := L) (E' := E2) (c.fold x) hM.continuous q') hW0
    (g := p1nzT (E' := E2) L (c.fold x) M q') (fun y hy => contDiffAt_p1nzT hM hy)
  have hval : ∀ w : ℂ, W w ∈ p1nzU (E' := E2) L (c.fold x) M q' →
      extChartAt 𝓘(ℝ, E2) q' (M (ntExp c L η (φ.symm w))) =
        p1nzT (E' := E2) L (c.fold x) M q' (W w) ∧
      M (ntExp c L η (φ.symm w)) ∈ (extChartAt 𝓘(ℝ, E2) q').source := fun w hw =>
    ⟨by rw [hex w, p1nzT_eq M q' hw.1], by rw [hex w]; exact p1nzU_ex hw⟩
  refine ⟨s₁, fun p hp => (hval _ (hmemU p hp)).2, fun ℓ => ?_⟩
  refine memH_congr (hMem ℓ) (Eventually.of_forall fun p => ?_)
  by_cases hp : p.1 ≤ s₁
  · simp only
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]
  · push Not at hp
    have e1 := (hval _ (hmemU p hp.le)).1
    have e0 := (hval 0 hW0).1
    rw [hsymm0] at e0
    simp only
    rw [← e1, ← e0]
    rfl

include hstd hM hc hr hs in
/-- **`M ∘ exp_{c.fold}(η)` is of class `(3, δ₀)` at the nodal point of every neck**,
`0 ≤ δ₀ < 2π`. -/
theorem ntoc_isClassNear (hδ0 : 0 ≤ C.δ 0) (hδ : C.δ 0 < 2 * Real.pi) (j : Fin C.A.nn) :
    T.X.IsClassNear (E := E2) 3 (C.δ 0) (fun y => M (ntExp c L η y)) (C.A.node j) := by
  obtain ⟨s₁, h1, h2⟩ := ntoc_class_chart C L hM hc hr hs hstd hδ0 hδ j
    (M (ntExp c L η (C.A.node j))) (mem_extChartAt_source _)
  have hφt : (C.A.hol j).target = univ := by rw [C.hA j]; exact T.nodeChart_target _
  exact ⟨C.A.hol j, C.A.isHol j, s₁, fun p hp => ⟨by rw [hφt]; trivial, h1 p hp⟩, h2⟩

end Maps

/-! ## 5. The regularity over `a = 0` -/

section Reg

variable {m : ℕ} {T : SphTree m}

/-- **The regularity of a map from a tree of spheres**: continuous, of class `(3, d)` at the
nodal points, `H³_loc` elsewhere, matching at the nodes. -/
structure NTOCReg (d : ℝ) (u : T.X.S → S2) : Prop where
  continuous : Continuous u
  nodal : ∀ x ∈ T.X.nodalPts, T.X.IsClassNear (E := E2) 3 d u x
  regular : ∀ x ∉ T.X.nodalPts, T.X.IsHlocNear (E := E2) 3 u x
  matching : ∀ x y, s(x, y) ∈ T.X.nodes → u x = u y

variable {c : NTCentre T} (C : NTChart T c) (L : LocalAddition E2 S2)

/-- Matching values of `η` give matching values of `M ∘ exp_{c.fold}(η)`. -/
lemma ntoc_matching (M : S2 → S2) {η : Section E2 T.X} (hm : IsMatchingSection T.X η)
    {x y : T.X.S} (h : s(x, y) ∈ T.X.nodes) : M (ntExp c L η x) = M (ntExp c L η y) := by
  change M (L.ex ⟨c.fold x, η x⟩) = M (L.ex ⟨c.fold y, η y⟩)
  have h1 : c.fold x = c.fold y := c.fold_matching h
  have h2 : (η x : E2) = η y := hm x y h
  have key : ∀ (a b : S2) (va vb : E2), a = b → va = vb →
      L.ex ⟨a, va⟩ = L.ex ⟨b, vb⟩ := by
    rintro a b va vb rfl rfl; rfl
  rw [key _ _ _ _ h1 h2]

variable (hstd : NTOCStd c)

include hstd in
/-- **The regularity of the maps over `a = 0`**: for a standard centre, `0 ≤ δ₀ < 2π`, a smooth
`M`, and a continuous section `η` with matching values, represented by `v` and small for the
atlas, `M ∘ exp_{c.fold}(η)` is continuous, of class `(3, δ₀)` at the nodal points, of class
`H³_loc` elsewhere, and has matching values at the nodes. -/
theorem ntoc_reg_of_small (hδ : C.δ 0 < 2 * Real.pi) {M : S2 → S2}
    (hM : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ M) {η : Section E2 T.X}
    {v : (blocks C.A C.δ C.h0 C.hmono) 0} (hc : IsContSection c.fold η)
    (hm : IsMatchingSection T.X η)
    (hr : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v)
    (hs : P1nzSmall L C.ntAtlas η) :
    NTOCReg (C.δ 0) (fun y => M (ntExp c L η y)) := by
  refine ⟨ntoc_continuous C L hM hc hs, fun y hy => ?_, fun y hy =>
    ntoc_isHlocNear C L hM hc hr hs hy, fun x y h => ntoc_matching L M hm h⟩
  obtain ⟨q, hq, hyq⟩ := hy
  obtain ⟨j, rfl⟩ := C.A.nodal_node q hq y hyq
  exact ntoc_isClassNear C L hM hc hr hs hstd C.h0 hδ j

/-- **Sections of small norm are small for the atlas at `c.fold`.** -/
theorem ntoc_exists_small : ∃ r > 0, ∀ (η : Section E2 T.X)
    (v : (blocks C.A C.δ C.h0 C.hmono) 0), IsContSection c.fold η →
    IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v → ‖v‖ < r →
    P1nzSmall L C.ntAtlas η :=
  p1nz_exists_small L (A := C.ntAtlas) T.chartsOnto c.contMDiff_fold (nt_discsInCharts C)
    C.δ C.h0 C.hmono

include hstd in
/-- **`NTOCReg` for small sections**: there is `r₀ > 0` such that for every smooth `M` and every
continuous section `η` along `c.fold` with matching values, represented by `v` with
`‖v‖ < r₀`, `M ∘ exp_{c.fold}(η)` satisfies `NTOCReg δ₀`; standard centre, `δ₀ < 2π`. -/
theorem ntoc_exists_reg (hδ : C.δ 0 < 2 * Real.pi) :
    ∃ r₀ > 0, ∀ (M : S2 → S2), ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ M →
      ∀ (η : Section E2 T.X) (v : (blocks C.A C.δ C.h0 C.hmono) 0),
      IsContSection c.fold η → IsMatchingSection T.X η →
      IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v → ‖v‖ < r₀ →
      NTOCReg (C.δ 0) (fun y => M (ntExp c L η y)) := by
  obtain ⟨r, hr, h⟩ := ntoc_exists_small C L
  exact ⟨r, hr, fun M hM η v hc hm hrep hv =>
    ntoc_reg_of_small C L hstd hδ hM hc hm hrep (h η v hc hrep hv)⟩

/-- **The section `η_x` along `c.fold` of a point `x` of `E_c`.** -/
def ntocEta (x : (ntEuSc C) 0) : Section E2 T.X :=
  ((mem_ntEu_iff C).1 x.2).choose

/-- `η_x` is continuous, matching, represented by `x`, and vanishes at the stabilization
points. -/
theorem ntocEta_spec (x : (ntEuSc C) 0) :
    IsContSection c.fold (ntocEta C x) ∧ IsMatchingSection T.X (ntocEta C x) ∧
      IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (ntocEta C x) x.1 ∧
      ∀ l, ntocEta C x (C.σ l) = 0 :=
  ((mem_ntEu_iff C).1 x.2).choose_spec

include hstd in
/-- **`NTOCReg` for the points of `E_c` of small norm.** -/
theorem ntoc_exists_reg_eta (hδ : C.δ 0 < 2 * Real.pi) :
    ∃ r₀ > 0, ∀ (M : S2 → S2), ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ M →
      ∀ x : (ntEuSc C) 0, ‖x‖ < r₀ →
      NTOCReg (C.δ 0) (fun y => M (ntExp c L (ntocEta C x) y)) := by
  obtain ⟨r, hr, h⟩ := ntoc_exists_reg C L hstd hδ
  refine ⟨r, hr, fun M hM x hx => ?_⟩
  obtain ⟨hc, hm, hrep, -⟩ := ntocEta_spec C x
  exact h M hM _ x.1 hc hm hrep hx

end Reg

end GWMemoir
