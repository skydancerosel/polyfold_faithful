import GWMemoir.NTObjCoreReg
import GWMemoir.P1NZeroArea

/-!
# The maps `M ∘ exp_{c.fold}(η)` on a tree: `C¹`, decay at the nodal points, ghost components

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.1 (p. 3), for
the nodal charts on a tree of round spheres; the generalization of `GWMemoir.P1NZeroArea` from
`twoSpheres` to trees.  Let `η` be a continuous section along `c.fold`, represented by a block
tuple and small for the atlas at `c.fold` (`P1nzSmall`), and `M : S² → S²` smooth.

* `ntoc_isClopen_range`, `ntoc_connectedComponent_sub`: each component `comp v` of the tree is
  clopen, and contains the connected component of each of its points;
* `ntoc_contMDiffAt_of_hloc`: `H³_loc ⊂ C¹` on a tree;
* **`ntoc_contMDiffAt_chart`**, **`ntoc_contMDiffAt`**: `φ_{q'} ∘ w` and `w` are `C¹` away from
  the nodal points, `w = M ∘ exp_{c.fold}(η)`;
* `ntoc_decay_ext`: decay in the holomorphic coordinate `ntSgnHol b` gives decay in the chart of
  `S²` at `ntSignPt b`;
* **`ntoc_decay`**: for a standard centre and `0 < δ₀ < 2π`, `φ_{q'} ∘ w` has power decay
  (`AreaPDecayAt`) at the nodal point of every neck, read in the chart of the tree;
* `ntoc_ghost_mem`: on a ghost component `exp_{c.fold}(η)` takes its values in the chart of `S²`
  at `e₂`;
* **`ntoc_area_ghost`**: for injective `M`, the area of `w` on every ghost component is `0`
  (one or two nodal points on the component); **`ntoc_exists_area_ghost`**: for all sections of
  small norm.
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

/-! ## 1. Components -/

section Comp

/-- **Each component of `NTSph k` is clopen.** -/
theorem ntoc_isClopen_range (k : ℕ) (v : Fin (k + 1)) : IsClopen (range (NTSph.comp k v)) :=
  ⟨(isCompact_range (NTSph.continuous_comp k v)).isClosed,
    (NTSph.isOpenEmbedding_comp k v).isOpen_range⟩

/-- The connected component of a point of the component `v` lies in the component `v`. -/
theorem ntoc_connectedComponent_sub {k : ℕ} (v : Fin (k + 1)) (z : S2) :
    connectedComponent (NTSph.comp k v z) ⊆ range (NTSph.comp k v) :=
  (ntoc_isClopen_range k v).connectedComponent_subset ⟨z, rfl⟩

/-- The point `ntSignPt (!b)` is not in the source of `ntSgnHol b`. -/
theorem ntoc_signPt_not_mem (b : Bool) : ntSignPt (!b) ∉ (ntSgnHol b).source := by
  cases b
  · intro h
    change (1 : ℝ) * ((pt 2 : S2) : E3) 2 ≠ 1 at h
    simp [pt] at h
  · intro h
    exact (nodeSa_mem_chi_source_iff _).1 h rfl

/-- `(ntSgnHol b)⁻¹(0) = ntSignPt b`. -/
theorem ntoc_sgnHol_symm_zero (b : Bool) : (ntSgnHol b).symm 0 = ntSignPt b := by
  rw [← ntSgnHol_signPt b]
  exact (ntSgnHol b).left_inv (ntSgnHol_mem_source b)

/-- `(ntSgnHol b)⁻¹(w)` is not `±e₂` for `w ≠ 0`. -/
theorem ntoc_sgnHol_symm_ne (b : Bool) {w : ℂ} (hw : w ≠ 0) (b' : Bool) :
    (ntSgnHol b).symm w ≠ ntSignPt b' := by
  intro h
  have hm : (ntSgnHol b).symm w ∈ (ntSgnHol b).source :=
    (ntSgnHol b).map_target (by rw [ntSgnHol_target]; trivial)
  by_cases hb : b' = b
  · subst hb
    have := (ntSgnHol b').right_inv (x := w) (by rw [ntSgnHol_target]; trivial)
    rw [h, ntSgnHol_signPt] at this
    exact hw this.symm
  · have hb' : b' = !b := by cases b <;> cases b' <;> simp_all
    rw [h, hb'] at hm
    exact ntoc_signPt_not_mem b hm

/-- The points `comp v ((ntSgnHol b)⁻¹ w)`, `w ≠ 0`, are not nodal. -/
theorem ntoc_not_nodal {m : ℕ} {T : SphTree m} (v : Fin (T.k + 1)) (b : Bool) {w : ℂ}
    (hw : w ≠ 0) : NTSph.comp T.k v ((ntSgnHol b).symm w) ∉ T.X.nodalPts := fun h => by
  rcases T.nodal_on_comp h with h' | h'
  · exact ntoc_sgnHol_symm_ne b hw true h'
  · exact ntoc_sgnHol_symm_ne b hw false h'

end Comp

/-! ## 2. `C¹` away from the nodal points -/

section C1

variable {m : ℕ} {T : SphTree m}

/-- **`H³_loc ⊂ C¹`** on a tree, for a map continuous near the point. -/
lemma ntoc_contMDiffAt_of_hloc {f : T.X.S → E2} {x : T.X.S} {O : Set T.X.S}
    (hO : O ∈ 𝓝 x) (hfO : ContinuousOn f O) (h : SobInvHloc 3 f x) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 f x := by
  set κ := extChartAt 𝓘(ℝ, E2) x with hκ
  have hcs : Continuous κ.symm := by
    have := continuousOn_extChartAt_symm (I := 𝓘(ℝ, E2)) x
    rw [T.chartsOnto] at this
    exact continuousOn_univ.1 this
  have hO' : κ.symm ⁻¹' O ∈ 𝓝 (κ x) :=
    hcs.continuousAt.preimage_mem_nhds (by rw [extChartAt_to_inv]; exact hO)
  have hg := areaH_contDiffAt_of_sobInvAt sobInv_LE2 le_rfl hO'
    (hfO.comp hcs.continuousOn fun y hy => hy) h
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 ((f ∘ κ.symm) ∘ κ) x :=
    hg.contMDiffAt.comp x contMDiffAt_extChartAt
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) x] with y hy
  simp only [Function.comp_apply, hκ, (extChartAt 𝓘(ℝ, E2) x).left_inv hy]

variable {c : NTCentre T} (C : NTChart T c) (L : LocalAddition E2 S2)
  {M : S2 → S2} (hM : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ M) {η : Section E2 T.X}
  {v : (blocks C.A C.δ C.h0 C.hmono) 0} (hc : IsContSection c.fold η)
  (hr : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v)
  (hs : P1nzSmall L C.ntAtlas η)

include hM hc hr hs in
/-- **`φ_{q'} ∘ M ∘ exp_{c.fold}(η)` is `C¹` away from the nodal points.** -/
theorem ntoc_contMDiffAt_chart {x : T.X.S} (hx : x ∉ T.X.nodalPts) (q' : S2)
    (hq' : M (ntExp c L η x) ∈ (extChartAt 𝓘(ℝ, E2) q').source) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (fun y => extChartAt 𝓘(ℝ, E2) q' (M (ntExp c L η y))) x := by
  have hw := ntoc_continuous C L hM hc hs
  refine ntoc_contMDiffAt_of_hloc
    (O := (fun y => M (ntExp c L η y)) ⁻¹' (extChartAt 𝓘(ℝ, E2) q').source)
    (hw.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source q').mem_nhds hq'))
    ((continuousOn_extChartAt q').comp hw.continuousOn fun y hy => hy)
    (ntoc_sobInvHloc_chart C L hM hc hr hs hx q' hq')

include hM hc hr hs in
/-- **`M ∘ exp_{c.fold}(η)` is `C¹` away from the nodal points.** -/
theorem ntoc_contMDiffAt {x : T.X.S} (hx : x ∉ T.X.nodalPts) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (fun y => M (ntExp c L η y)) x := by
  have hw := ntoc_continuous C L hM hc hs
  set q' := M (ntExp c L η x) with hq'
  have h := ntoc_contMDiffAt_chart C L hM hc hr hs hx q' (mem_extChartAt_source _)
  have hsym : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (extChartAt 𝓘(ℝ, E2) q').symm
      (extChartAt 𝓘(ℝ, E2) q' q') :=
    (((contMDiffOn_extChartAt_symm (n := ∞) q').contMDiffAt
      ((isOpen_extChartAt_target q').mem_nhds (mem_extChartAt_target q'))).of_le (by simp))
  have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1
      (fun y => (extChartAt 𝓘(ℝ, E2) q').symm (extChartAt 𝓘(ℝ, E2) q' (M (ntExp c L η y)))) x :=
    ContMDiffAt.comp (g := (extChartAt 𝓘(ℝ, E2) q').symm) x hsym h
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [hw.continuousAt.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) q')] with y hy
  exact ((extChartAt 𝓘(ℝ, E2) q').left_inv hy).symm

end C1

/-! ## 3. Decay at the nodal points -/

section Decay

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **From the coordinate `ntSgnHol b` to the chart of `S²`** at `ntSignPt b`. -/
theorem ntoc_decay_ext (b : Bool) {g : S2 → E} (hdec : AreaPDecayAt (g ∘ (ntSgnHol b).symm) 0) :
    AreaPDecayAt (g ∘ (extChartAt 𝓘(ℝ, E2) (ntSignPt b)).symm)
      (extChartAt 𝓘(ℝ, E2) (ntSignPt b) (ntSignPt b)) := by
  set κ := ntSgnHol b with hκ
  set y₀ := extChartAt 𝓘(ℝ, E2) (ntSignPt b) (ntSignPt b) with hy₀
  set τ : E2 → ℂ := fun y => κ ((extChartAt 𝓘(ℝ, E2) (ntSignPt b)).symm y) with hτdef
  set σ : ℂ → E2 := fun w => extChartAt 𝓘(ℝ, E2) (ntSignPt b) (κ.symm w) with hσdef
  have hsrc : ntSignPt b ∈ κ.source := ntSgnHol_mem_source b
  have hsymm0 : (extChartAt 𝓘(ℝ, E2) (ntSignPt b)).symm y₀ = ntSignPt b := extChartAt_to_inv _
  have hsrc' : (extChartAt 𝓘(ℝ, E2) (ntSignPt b)).symm y₀ ∈ κ.source := by
    rw [hsymm0]; exact hsrc
  have htgt : (extChartAt 𝓘(ℝ, E2) (ntSignPt b)).target ∈ 𝓝 y₀ := by
    rw [S2_target]; exact univ_mem
  have hsymmC : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) (ntSignPt b)).symm y₀ :=
    (contMDiffOn_extChartAt_symm (ntSignPt b)).contMDiffAt htgt
  have hτ : ContDiffAt ℝ 1 τ y₀ :=
    contMDiffAt_iff_contDiffAt.1
      (((ntSgnHol_contMDiffAt b _ hsrc').comp y₀ hsymmC).of_le (by simp))
  have hext : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) (ntSignPt b)) (κ.symm 0) := by
    rw [ntoc_sgnHol_symm_zero]; exact contMDiffAt_extChartAt
  have hσ : ContDiffAt ℝ 1 σ 0 :=
    contMDiffAt_iff_contDiffAt.1
      ((hext.comp 0 (ntSgnHol_contMDiff_symm b).contMDiffAt).of_le (by simp))
  have h0 : τ y₀ = 0 := by
    simp only [τ]; rw [hsymm0]; exact ntSgnHol_signPt b
  have hnear : ∀ᶠ y in 𝓝 y₀, (extChartAt 𝓘(ℝ, E2) (ntSignPt b)).symm y ∈ κ.source :=
    hsymmC.continuousAt.preimage_mem_nhds (κ.open_source.mem_nhds hsrc')
  have hστ : ∀ᶠ y in 𝓝 y₀, σ (τ y) = y := by
    filter_upwards [hnear] with y hy
    simp only [σ, τ]
    rw [κ.left_inv hy]
    exact PartialEquiv.right_inv _ (by rw [S2_target]; trivial)
  refine (hdec.comp hτ hσ h0 hστ).congr ?_
  filter_upwards [hnear] with y hy
  simp only [Function.comp, τ]
  rw [κ.left_inv hy]

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (L : LocalAddition E2 S2)
  {M : S2 → S2} (hM : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ M) {η : Section E2 T.X}
  {v : (blocks C.A C.δ C.h0 C.hmono) 0} (hc : IsContSection c.fold η)
  (hr : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v)
  (hs : P1nzSmall L C.ntAtlas η) (hstd : NTOCStd c)

/-- The chart reading at a point of the component `v` is that of `S²`. -/
lemma ntoc_areaPt_comp {F : Type} (f : T.X.S → F) (v : Fin (T.k + 1)) (z : S2) :
    f ∘ T.X.areaPt (NTSph.comp T.k v z) =
      (fun y : S2 => f (NTSph.comp T.k v y)) ∘ (extChartAt 𝓘(ℝ, E2) z).symm := by
  funext y
  simp only [Function.comp, NodalSurface.areaPt]
  exact congrArg f (congrFun (ntExtChart_symm T.k v z) y)

include hstd hM hc hr hs in
/-- **Decay of `φ_{q'} ∘ M ∘ exp_{c.fold}(η)` at the nodal point of the neck `j`**,
`0 < δ₀ < 2π`, read in the chart of the tree, for a standard centre. -/
theorem ntoc_decay (hδpos : 0 < C.δ 0) (hδ : C.δ 0 < 2 * Real.pi) (j : Fin C.A.nn) (q' : S2)
    (hq' : M (ntExp c L η (C.A.node j)) ∈ (extChartAt 𝓘(ℝ, E2) q').source) :
    AreaPDecayAt ((fun y => extChartAt 𝓘(ℝ, E2) q' (M (ntExp c L η y))) ∘
      T.X.areaPt (C.A.node j)) (extChartAt 𝓘(ℝ, E2) (C.A.node j) (C.A.node j)) := by
  have hw := ntoc_continuous C L hM hc hs
  obtain ⟨vb, hvb, hpol⟩ := ntoc_hol_symm C.hA j
  obtain ⟨s₁, h1, h2⟩ := ntoc_class_chart C L hM hc hr hs hstd hδpos.le hδ j q' hq'
  set ι : S2 → T.X.S := NTSph.comp T.k vb.1 with hι
  set κ := ntSgnHol vb.2 with hκ
  have hj : C.A.node j = ι (κ.symm 0) := by rw [hvb, ntoc_sgnHol_symm_zero]; rfl
  have hχ := ntSgnHol_contMDiff_symm vb.2
  have hιχ : Continuous fun w : ℂ => ι (κ.symm w) :=
    (NTSph.continuous_comp _ _).comp hχ.continuous
  set g : S2 → E2 := fun y => extChartAt 𝓘(ℝ, E2) q' (M (ntExp c L η (ι y))) with hg
  set S : Set ℂ := (fun w : ℂ => M (ntExp c L η (ι (κ.symm w)))) ⁻¹'
    (extChartAt 𝓘(ℝ, E2) q').source with hS
  have hSo : IsOpen S := (isOpen_extChartAt_source q').preimage (hw.comp hιχ)
  have h0S : (0 : ℂ) ∈ S := by
    rw [hS, mem_preimage, ← hj]; exact hq'
  have hball : ∀ p : ℝ × ℝ, s₁ ≤ p.1 → expPolar p ∈ S := fun p hp => by
    rw [hS, mem_preimage, ← hpol]; exact h1 p hp
  obtain ⟨r₁, hr₁, hrS⟩ := Metric.isOpen_iff.1 hSo 0 h0S
  have hfS : ContinuousOn (g ∘ κ.symm) S := fun w hw' =>
    (ContinuousAt.comp (g := extChartAt 𝓘(ℝ, E2) q')
      (f := fun w : ℂ => M (ntExp c L η (ι (κ.symm w))))
      (continuousAt_extChartAt' hw') (hw.comp hιχ).continuousAt).continuousWithinAt
  have hC1 : ∀ w : ℂ, w ≠ 0 → ‖w‖ < r₁ → ContDiffAt ℝ 1 (g ∘ κ.symm) w := by
    intro w hw0 hwr
    have hwS : w ∈ S := hrS (by rwa [mem_ball_zero_iff])
    have hnn : ι (κ.symm w) ∉ T.X.nodalPts := ntoc_not_nodal vb.1 vb.2 hw0
    have hC := ntoc_contMDiffAt_chart C L hM hc hr hs hnn q' hwS
    have hι1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) 1 (fun w : ℂ => ι (κ.symm w)) w :=
      (((NTSph.contMDiff_comp T.k vb.1).comp hχ).of_le (by simp)) w
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp
      (g := fun y => extChartAt 𝓘(ℝ, E2) q' (M (ntExp c L η y))) w hC hι1)
  have hdec : AreaPDecayAt (g ∘ κ.symm) 0 :=
    areaQ_decayAt_of_polar_local hSo hfS h0S hball hr₁ hrS hC1 hδpos hδ.le fun ℓ => by
      refine memH_congr (h2 ℓ) (Eventually.of_forall fun p => ?_)
      simp only [areaPPolar, Function.comp_apply, hg]
      rw [← hj, ← hpol]
      rfl
  have h3 := ntoc_decay_ext vb.2 hdec
  rw [hvb, SphTree.endPt, ntoc_areaPt_comp, ntExtChart_apply]
  exact h3

end Decay

/-! ## 4. The ghost components -/

section Ghost

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (L : LocalAddition E2 S2)
  {η : Section E2 T.X} (hs : P1nzSmall L C.ntAtlas η)

include hs in
/-- **The values of `exp_{c.fold}(η)` on a ghost component lie in the chart of `S²` at `e₂`**,
for a small section `η`. -/
lemma ntoc_ghost_mem {v : Fin (T.k + 1)} (hv : v ∉ c.main) (y : S2) :
    ntExp c L η (NTSph.comp T.k v y) ∈ (φp).source := by
  have key : ∀ z x : T.X.S, c.fold z = pt 2 →
      c.fold x ∈ (extChartAt 𝓘(ℝ, E2) (c.fold z)).source →
      p1nzG c.fold z η x ∈ S2Q.qDom L (c.fold z) → ntExp c L η x ∈ (φp).source := by
    intro z x hz h1 h2
    have e := p1nz_ex_eq (X := T.X) L c.fold z η h1
    have := qDom_ex h2
    rw [← e, hz] at this
    exact this
  obtain ⟨x, hx⟩ : ∃ x : T.X.S, x = NTSph.comp T.k v y := ⟨_, rfl⟩
  rw [← hx]
  rcases C.ntAtlas.cover x with ⟨i, p, hp, rfl⟩ | ⟨j, rfl | ⟨p, hp, rfl⟩⟩
  · refine key (C.A.center i) _ ?_
      (nt_discsInCharts C i p (closedDisc_sub_KP (p1sa_core_sub hp))) (hs.1 i p hp)
    obtain ⟨v', z', hz'⟩ := NTSph.exists_comp (C.A.center i)
    have hm := discPt_mem_source T.chartsOnto (C.A.center i) (C.A.ε i) p
    rw [← hz'] at hm
    have e1 := ntoc_comp_of_mem_source hm
    rw [hz'] at e1
    have hvv : v' = v := (NTSph.comp_inj.1 (e1.symm.trans hx)).1
    rw [← hz', c.fold_comp_apply, hvv, c.u_ghost hv]
  · exact key (C.A.node j) _ (C.fold_node j) (mem_extChartAt_source _) (hs.2 j).1
  · exact key (C.A.node j) _ (C.fold_node j) (C.ntAtlas.neck_chart j p (by linarith)).2
      ((hs.2 j).2 p hp)

variable {M : S2 → S2} (hM : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ M)
  {v : (blocks C.A C.δ C.h0 C.hmono) 0} (hc : IsContSection c.fold η)
  (hr : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v)
  (hstd : NTOCStd c)

include hstd hM hc hr hs in
/-- **The area of `M ∘ exp_{c.fold}(η)` on a ghost component vanishes**, for injective smooth
`M`, a standard centre, a small continuous section `η` represented by a block tuple and
`0 < δ₀ < 2π`: the values on the ghost component lie in one chart of `S²`, and the map decays at
its (one or two) nodal points. -/
theorem ntoc_area_ghost (hMi : Injective M) (hδpos : 0 < C.δ 0) (hδ : C.δ 0 < 2 * Real.pi)
    {w : Fin (T.k + 1)} (hw : w ∉ c.main) (z : S2) :
    T.X.area omS2 (fun y => M (ntExp c L η y)) (NTSph.comp T.k w z) = 0 := by
  classical
  have hwc := ntoc_continuous C L hM hc hs
  set W : T.X.S → S2 := fun y => M (ntExp c L η y) with hWdef
  set q : S2 := -M (-(pt 2 : S2)) with hq
  set R' : Set T.X.S := range (NTSph.comp T.k w) with hR'
  have hRo : IsOpen R' := (ntoc_isClopen_range T.k w).isOpen
  have hRc : IsOpen R'ᶜ := (ntoc_isClopen_range T.k w).isClosed.isOpen_compl
  have hmem : ∀ y : S2, W (NTSph.comp T.k w y) ∈ (extChartAt 𝓘(ℝ, E2) q).source := fun y => by
    rw [p1nza_source, hq, neg_neg]
    intro h
    have h1 := ntoc_ghost_mem C L hs hw y
    rw [p1nza_source] at h1
    exact h1 (hMi h)
  set W' : T.X.S → S2 := fun x => if x ∈ R' then W x else W (NTSph.comp T.k w (pt 2))
    with hW'
  have hW'R : ∀ x ∈ R', W' x = W x := fun x hx => if_pos hx
  have hW'Rc : ∀ x ∉ R', W' x = W (NTSph.comp T.k w (pt 2)) := fun x hx => if_neg hx
  have hev : ∀ x, x ∈ R' → W' =ᶠ[𝓝 x] W := fun x hx => by
    filter_upwards [hRo.mem_nhds hx] with y hy using hW'R y hy
  have hevc : ∀ x, x ∉ R' → W' =ᶠ[𝓝 x] fun _ => W (NTSph.comp T.k w (pt 2)) := fun x hx => by
    filter_upwards [hRc.mem_nhds hx] with y hy using hW'Rc y hy
  have hW'c : Continuous W' := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x ∈ R'
    · exact hwc.continuousAt.congr (hev x hx).symm
    · exact continuousAt_const.congr (hevc x hx).symm
  have hsrc : ∀ x, W' x ∈ (extChartAt 𝓘(ℝ, E2) q).source := fun x => by
    by_cases hx : x ∈ R'
    · obtain ⟨y, rfl⟩ := hx
      rw [hW'R _ ⟨y, rfl⟩]; exact hmem y
    · rw [hW'Rc x hx]; exact hmem _
  set V : T.X.S → E2 := fun x => extChartAt 𝓘(ℝ, E2) q (W' x) with hV
  have hVc : Continuous V := (continuousOn_extChartAt q).comp_continuous hW'c hsrc
  have e1 : T.X.area omS2 W (NTSph.comp T.k w z) = T.X.area omS2 W' (NTSph.comp T.k w z) :=
    p1na_area_congr T.X omS2 _ fun x hx =>
      (hW'R x (ntoc_connectedComponent_sub w z hx)).symm
  have e2 : W' = fun x => (extChartAt 𝓘(ℝ, E2) q).symm (V x) :=
    funext fun x => ((extChartAt 𝓘(ℝ, E2) q).left_inv (hsrc x)).symm
  set P : Finset T.X.S := (Finset.univ.filter fun b : Bool =>
    T.endPt (w, b) ∈ T.X.nodalPts).image fun b => T.endPt (w, b) with hP
  have hPmem : ∀ x, x ∈ P ↔ ∃ b, T.endPt (w, b) ∈ T.X.nodalPts ∧ T.endPt (w, b) = x := by
    intro x; simp [hP]
  have hadm : T.X.AreaPAdm P V := by
    refine ⟨hVc, fun x hx => ?_, fun p hp => ?_⟩
    · by_cases hxR : x ∈ R'
      · obtain ⟨y, rfl⟩ := hxR
        have hnn : NTSph.comp T.k w y ∉ T.X.nodalPts := fun hn => by
          rcases T.nodal_on_comp hn with h' | h'
          · exact hx ((hPmem _).2 ⟨true, by rw [SphTree.endPt, ← h']; exact hn,
              by rw [SphTree.endPt, ← h']⟩)
          · exact hx ((hPmem _).2 ⟨false, by rw [SphTree.endPt, ← h']; exact hn,
              by rw [SphTree.endPt, ← h']⟩)
        refine (ntoc_contMDiffAt_chart C L hM hc hr hs hnn q (hmem y)).congr_of_eventuallyEq ?_
        filter_upwards [hev _ ⟨y, rfl⟩] with x hx
        change extChartAt 𝓘(ℝ, E2) q (W' x) = extChartAt 𝓘(ℝ, E2) q (W x)
        rw [hx]
      · refine (contMDiffAt_const (c := V x)).congr_of_eventuallyEq ?_
        filter_upwards [hevc x hxR] with y hy
        simp only [hV, hy, hW'Rc x hxR]
    · obtain ⟨b, hbn, rfl⟩ := (hPmem p).1 hp
      obtain ⟨j, hj⟩ : ∃ j, C.A.node j = T.endPt (w, b) := by
        obtain ⟨q', hq', hxq⟩ := hbn
        exact C.A.nodal_node q' hq' _ hxq
      have h := ntoc_decay C L hM hc hr hs hstd hδpos hδ j q (by rw [hj]; exact hmem _)
      rw [hj] at h
      have e : V ∘ T.X.areaPt (T.endPt (w, b)) =
          (fun y => extChartAt 𝓘(ℝ, E2) q (M (ntExp c L η y))) ∘ T.X.areaPt (T.endPt (w, b)) := by
        rw [SphTree.endPt, ntoc_areaPt_comp, ntoc_areaPt_comp]
        funext y
        simp only [Function.comp_apply, hV, hW'R _ (mem_range_self _), hWdef]
      rw [e]
      exact h
  obtain ⟨R, hR⟩ := (isCompact_range hVc).isBounded.subset_ball (0 : E2)
  rw [e1, e2]
  exact p1na_area_eq_zero_of_chart T.X omS2 q (c := 0) (R := R)
    (by rw [S2_target]; exact subset_univ _) hadm (fun x => hR ⟨x, rfl⟩) _

end Ghost

section GhostSmall

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (L : LocalAddition E2 S2)
  (hstd : NTOCStd c)

include hstd in
/-- **The ghost components have area `0` for the sections of small norm**: there is `r > 0`
such that for every injective smooth `M` and every continuous section `η` along `c.fold`
represented by `v` with `‖v‖ < r`, the area of `M ∘ exp_{c.fold}(η)` on every ghost component
vanishes; standard centre, `0 < δ₀ < 2π`. -/
theorem ntoc_exists_area_ghost (hδpos : 0 < C.δ 0) (hδ : C.δ 0 < 2 * Real.pi) :
    ∃ r > 0, ∀ (M : S2 → S2), ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ M → Injective M →
      ∀ (η : Section E2 T.X) (v : (blocks C.A C.δ C.h0 C.hmono) 0),
      IsContSection c.fold η →
      IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v → ‖v‖ < r →
      ∀ w ∉ c.main, ∀ z : S2,
        T.X.area omS2 (fun y => M (ntExp c L η y)) (NTSph.comp T.k w z) = 0 := by
  obtain ⟨r, hr, h⟩ := ntoc_exists_small C L
  exact ⟨r, hr, fun M hM hMi η v hc hrep hv w hw z =>
    ntoc_area_ghost C L (h η v hc hrep hv) hM hc hrep hstd hMi hδpos hδ hw z⟩

end GhostSmall

end GWMemoir
