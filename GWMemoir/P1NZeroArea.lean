import GWMemoir.P1NZeroReg
import GWMemoir.P1NAreaCol
import GWMemoir.AreaQDecay

/-!
# `M ∘ exp_{u₀}(η)` over `a = 0`: `C¹`, decay at the nodal points, and the ghost sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.1 (p. 3), for
the ghost-bubble chart of `Z_{0,3}(ℙ¹)` over the gluing parameter `a = 0`
(`GWMemoir.P1NodeGlue`).  Let `η` be a continuous section along `u₀` on `twoSpheres`,
represented by a block tuple and small for the atlas (`P1nzSmall`, `GWMemoir.P1NZeroReg`), and
`M : S² → S²` smooth.  This file gives the inputs of the area comparison for
`w = M ∘ exp_{u₀}(η)` and the area on the ghost sphere.

* `p1nza_source`: the chart of `S²` at `q` is defined off `-q`;
* `p1nza_contMDiffAt_of_hloc`: `H³_loc ⊂ C¹` on `twoSpheres`;
* **`p1nza_contMDiffAt_chart`**, **`p1nza_contMDiffAt`**: `φ_{q'} ∘ w` and `w` are `C¹` away
  from the nodal points;
* **`p1nza_decay`**: for `0 < δ₀ < 2π`, `φ_{q'} ∘ w` has power decay at the nodal points
  (`AreaPDecayAt`), from the class `(3, δ₀)` of `p1nz_class_chart` and
  `areaQ_decayAt_of_polar_local`;
* `p1nza_ghost_mem`: on the ghost sphere `exp_{u₀}(η)` takes its values in the chart of `S²` at
  `e₂`;
* **`p1nza_area_ghost`**: for injective `M`, the area of `w` on the ghost sphere is `0`: there
  `w = φ_q⁻¹ ∘ V` for one chart `φ_q`, `q = -M(-e₂)`, with `V` continuous, `C¹` off the nodal
  point and of power decay there (`p1na_area_eq_zero_of_chart`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open S2Q

/-! ## 1. `C¹` away from the nodal points -/

section C1

/-- The chart of `S²` at `q` is defined off `-q`. -/
lemma p1nza_source (q : S2) : (extChartAt 𝓘(ℝ, E2) q).source = {-q}ᶜ := by
  rw [extChartAt_source]
  exact stereographic'_source (n := 2) (-q)

/-- **`H³_loc ⊂ C¹`** on `twoSpheres`, for a map continuous near the point. -/
lemma p1nza_contMDiffAt_of_hloc {f : twoSpheres.S → E2} {x : twoSpheres.S} {O : Set twoSpheres.S}
    (hO : O ∈ 𝓝 x) (hfO : ContinuousOn f O) (h : SobInvHloc 3 f x) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 f x := by
  set κ := extChartAt 𝓘(ℝ, E2) x with hκ
  have hcs : Continuous κ.symm := by
    have := continuousOn_extChartAt_symm (I := 𝓘(ℝ, E2)) x
    rw [twoSpheres_target] at this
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

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (L : LocalAddition E2 S2)
  {M : S2 → S2} (hM : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ M) {η : Section E2 twoSpheres}
  {v : (blocks A δ h0 hmono) 0} (hc : IsContSection p1NFold η)
  (hr : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v)
  (hs : P1nzSmall L (p1NAtlas A hA) η)

include hA hM hc hr hs in
/-- **`φ_{q'} ∘ M ∘ exp_{u₀}(η)` is `C¹` away from the nodal points.** -/
theorem p1nza_contMDiffAt_chart {x : twoSpheres.S} (hx : x ∉ twoSpheres.nodalPts) (q' : S2)
    (hq' : M (p1NPre L η x) ∈ (extChartAt 𝓘(ℝ, E2) q').source) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (fun y => extChartAt 𝓘(ℝ, E2) q' (M (p1NPre L η y))) x := by
  have hw := p1nz_continuous hA L hM hc hs
  refine p1nza_contMDiffAt_of_hloc
    (O := (fun y => M (p1NPre L η y)) ⁻¹' (extChartAt 𝓘(ℝ, E2) q').source)
    (hw.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source q').mem_nhds hq'))
    ((continuousOn_extChartAt q').comp hw.continuousOn fun y hy => hy)
    (p1nz_sobInvHloc_chart hA L hM hc hr hs hx q' hq')

include hA hM hc hr hs in
/-- **`M ∘ exp_{u₀}(η)` is `C¹` away from the nodal points.** -/
theorem p1nza_contMDiffAt {x : twoSpheres.S} (hx : x ∉ twoSpheres.nodalPts) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (fun y => M (p1NPre L η y)) x := by
  have hw := p1nz_continuous hA L hM hc hs
  set q' := M (p1NPre L η x) with hq'
  have h := p1nza_contMDiffAt_chart hA L hM hc hr hs hx q' (mem_extChartAt_source _)
  have hsym : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (extChartAt 𝓘(ℝ, E2) q').symm
      (extChartAt 𝓘(ℝ, E2) q' q') :=
    (((contMDiffOn_extChartAt_symm (n := ∞) q').contMDiffAt
      ((isOpen_extChartAt_target q').mem_nhds (mem_extChartAt_target q'))).of_le (by simp))
  have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1
      (fun y => (extChartAt 𝓘(ℝ, E2) q').symm (extChartAt 𝓘(ℝ, E2) q' (M (p1NPre L η y)))) x :=
    ContMDiffAt.comp (g := (extChartAt 𝓘(ℝ, E2) q').symm) x hsym h
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [hw.continuousAt.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) q')] with y hy
  exact ((extChartAt 𝓘(ℝ, E2) q').left_inv hy).symm

/-! ## 2. Decay at the nodal points -/

include hA hM hc hr hs in
/-- Decay at the nodal point of one sphere, in the chart of `S²` at `e₂`. -/
lemma p1nza_decay_side {ι : S2 → S22} (hι : AreaQSide ι) (j : Fin A.nn)
    (hj : A.node j = ι (pt 2))
    (hpol : ∀ w : ℂ, (A.hol j).symm w = ι (nodeU_chart.symm w))
    (hδpos : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) (q' : S2)
    (hq' : M (p1NPre L η (A.node j)) ∈ (extChartAt 𝓘(ℝ, E2) q').source) :
    AreaPDecayAt ((fun y : S2 => extChartAt 𝓘(ℝ, E2) q' (M (p1NPre L η (ι y)))) ∘
      (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).symm) (extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (pt 2)) := by
  have hw := p1nz_continuous hA L hM hc hs
  obtain ⟨s₁, h1, h2⟩ := p1nz_class_chart hA L hM hc hr hs hδpos.le hδ j q' hq'
  have hχ := contMDiff_holChart_symm (-1) (by norm_num)
  have hιχ : Continuous fun w : ℂ => ι (nodeU_chart.symm w) :=
    hι.contMDiff.continuous.comp hχ.continuous
  set g : S2 → E2 := fun y => extChartAt 𝓘(ℝ, E2) q' (M (p1NPre L η (ι y))) with hg
  set S : Set ℂ := (fun w : ℂ => M (p1NPre L η (ι (nodeU_chart.symm w)))) ⁻¹'
    (extChartAt 𝓘(ℝ, E2) q').source with hS
  have hSo : IsOpen S := (isOpen_extChartAt_source q').preimage (hw.comp hιχ)
  have h0S : (0 : ℂ) ∈ S := by
    rw [hS, mem_preimage, nodeSa_chi_symm_zero, ← hj]; exact hq'
  have hball : ∀ p : ℝ × ℝ, s₁ ≤ p.1 → expPolar p ∈ S := fun p hp => by
    rw [hS, mem_preimage, ← hpol]; exact h1 p hp
  obtain ⟨r₁, hr₁, hrS⟩ := Metric.isOpen_iff.1 hSo 0 h0S
  have hfS : ContinuousOn (g ∘ nodeU_chart.symm) S := fun w hw' =>
    (ContinuousAt.comp (g := extChartAt 𝓘(ℝ, E2) q')
      (f := fun w : ℂ => M (p1NPre L η (ι (nodeU_chart.symm w))))
      (continuousAt_extChartAt' hw') (hw.comp hιχ).continuousAt).continuousWithinAt
  have hC1 : ∀ w : ℂ, w ≠ 0 → ‖w‖ < r₁ → ContDiffAt ℝ 1 (g ∘ nodeU_chart.symm) w := by
    intro w hw0 hwr
    have hwS : w ∈ S := hrS (by rwa [mem_ball_zero_iff])
    have hne : nodeU_chart.symm w ≠ pt 2 := sobInv_chi_symm_ne_pt2 hw0
    have hnn : ι (nodeU_chart.symm w) ∉ twoSpheres.nodalPts := by
      rintro ⟨q, hq, hx⟩
      rcases hι with rfl | rfl
      · exact sobInv_inl_not_nodal hne q hq hx
      · exact sobInv_inr_not_nodal hne q hq hx
    have hC := p1nza_contMDiffAt_chart hA L hM hc hr hs hnn q' hwS
    have hι1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) 1 (fun w : ℂ => ι (nodeU_chart.symm w)) w :=
      ((hι.contMDiff.comp hχ).of_le (by simp)) w
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp
      (g := fun y => extChartAt 𝓘(ℝ, E2) q' (M (p1NPre L η y))) w hC hι1)
  have hdec : AreaPDecayAt (g ∘ nodeU_chart.symm) 0 :=
    areaQ_decayAt_of_polar_local hSo hfS h0S hball hr₁ hrS hC1 hδpos hδ.le fun ℓ => by
      refine memH_congr (h2 ℓ) (Eventually.of_forall fun p => ?_)
      simp only [areaPPolar, Function.comp_apply, hg]
      rw [nodeSa_chi_symm_zero, ← hj, ← hpol]
      rfl
  exact areaQ_decay_ext hdec

/-- Decay at `inl e₂` in the chart of `twoSpheres`, from the chart of `S²`. -/
lemma p1nza_decay_inl {f : twoSpheres.S → E2}
    (h : AreaPDecayAt ((fun y : S2 => f (Sum.inl y)) ∘ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).symm)
      (extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (pt 2))) :
    AreaPDecayAt (f ∘ twoSpheres.areaPt (Sum.inl (pt 2)))
      (extChartAt 𝓘(ℝ, E2) (Sum.inl (pt 2) : twoSpheres.S) (Sum.inl (pt 2))) := by
  have e1 : f ∘ twoSpheres.areaPt (Sum.inl (pt 2)) =
      (fun y => f (Sum.inl y)) ∘ (extChartAt 𝓘(ℝ, E2) (pt 2)).symm := by
    funext y
    simp only [Function.comp, NodalSurface.areaPt]
    exact congrArg f (congrFun (extChartAt_inl_symm (I := 𝓘(ℝ, E2)) (M' := S2) (pt 2)) y)
  have hpt : extChartAt 𝓘(ℝ, E2) (Sum.inl (pt 2) : twoSpheres.S) (Sum.inl (pt 2)) =
      extChartAt 𝓘(ℝ, E2) (pt 2) (pt 2) := extChartAt_inl_apply
  rw [e1, hpt]
  exact h

/-- Decay at `inr e₂` in the chart of `twoSpheres`, from the chart of `S²`. -/
lemma p1nza_decay_inr {f : twoSpheres.S → E2}
    (h : AreaPDecayAt ((fun y : S2 => f (Sum.inr y)) ∘ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).symm)
      (extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (pt 2))) :
    AreaPDecayAt (f ∘ twoSpheres.areaPt (Sum.inr (pt 2)))
      (extChartAt 𝓘(ℝ, E2) (Sum.inr (pt 2) : twoSpheres.S) (Sum.inr (pt 2))) := by
  have e1 : f ∘ twoSpheres.areaPt (Sum.inr (pt 2)) =
      (fun y => f (Sum.inr y)) ∘ (extChartAt 𝓘(ℝ, E2) (pt 2)).symm := by
    funext y
    simp only [Function.comp, NodalSurface.areaPt]
    exact congrArg f (congrFun (extChartAt_inr_symm (I := 𝓘(ℝ, E2)) (M := S2) (pt 2)) y)
  have hpt : extChartAt 𝓘(ℝ, E2) (Sum.inr (pt 2) : twoSpheres.S) (Sum.inr (pt 2)) =
      extChartAt 𝓘(ℝ, E2) (pt 2) (pt 2) := extChartAt_inr_apply
  rw [e1, hpt]
  exact h

include hA hM hc hr hs in
/-- **Decay of `φ_{q'} ∘ M ∘ exp_{u₀}(η)` at the nodal points**, `0 < δ₀ < 2π`, in the chart of
`twoSpheres`. -/
theorem p1nza_decay (hδpos : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) (j : Fin A.nn) (q' : S2)
    (hq' : M (p1NPre L η (A.node j)) ∈ (extChartAt 𝓘(ℝ, E2) q').source) :
    AreaPDecayAt ((fun y => extChartAt 𝓘(ℝ, E2) q' (M (p1NPre L η y))) ∘
      twoSpheres.areaPt (A.node j))
      (extChartAt 𝓘(ℝ, E2) (A.node j) (A.node j)) := by
  rcases A.node_cases j with hj | hj
  · have h := p1nza_decay_side hA L hM hc hr hs (Or.inl rfl) j hj (fun w => by
      rw [hA j, hj]; exact nodeSec_holChartInl_symm w) hδpos hδ q' hq'
    rw [hj]
    exact p1nza_decay_inl h
  · have h := p1nza_decay_side hA L hM hc hr hs (Or.inr rfl) j hj (fun w => by
      rw [hA j, hj]; exact nodeSec_holChartInr_symm w) hδpos hδ q' hq'
    rw [hj]
    exact p1nza_decay_inr h

/-! ## 3. The ghost sphere -/

/-- A chart of `twoSpheres` which contains a point of the ghost sphere is centred on the ghost
sphere. -/
lemma p1nza_inr_of_source {z : twoSpheres.S} {y : S2}
    (h : (Sum.inr y : twoSpheres.S) ∈ (extChartAt 𝓘(ℝ, E2) z).source) : ∃ c : S2, z = Sum.inr c := by
  rcases z with c | c
  · have h' := (extChartAt 𝓘(ℝ, E2) (Sum.inl c : S22)).left_inv h
    have e := congrFun (extChartAt_inl_symm (I := 𝓘(ℝ, E2)) (M := S2) (M' := S2) c)
      (extChartAt 𝓘(ℝ, E2) (Sum.inl c : S22) (Sum.inr y))
    rw [e] at h'
    exact absurd h' Sum.inl_ne_inr
  · exact ⟨c, rfl⟩

include hA hs in
/-- **The values of `exp_{u₀}(η)` on the ghost sphere lie in the chart of `S²` at `e₂`**, for a
small section `η`. -/
lemma p1nza_ghost_mem (y : S2) :
    p1NPre L η (Sum.inr y) ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source := by
  have key : ∀ z x : twoSpheres.S, (∃ c : S2, z = Sum.inr c) →
      p1NFold x ∈ (extChartAt 𝓘(ℝ, E2) (p1NFold z)).source →
      p1nzG p1NFold z η x ∈ S2Q.qDom L (p1NFold z) →
      p1NPre L η x ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source := by
    rintro z x ⟨c, rfl⟩ h1 h2
    have e := p1nz_ex_eq (X := twoSpheres) L p1NFold (Sum.inr c) η h1
    have := qDom_ex h2
    rw [← e] at this
    exact this
  obtain ⟨x, hx⟩ : ∃ x : twoSpheres.S, x = Sum.inr y := ⟨_, rfl⟩
  rw [← hx]
  rcases (p1NAtlas A hA).cover x with ⟨i, p, hp, rfl⟩ | ⟨j, rfl | ⟨p, hp, rfl⟩⟩
  · refine key (A.center i) _ ?_
      (p1NAtlas_discsInCharts hA i p (closedDisc_sub_KP (p1sa_core_sub hp))) (hs.1 i p hp)
    have hm := discPt_mem_source twoSpheres_target (A.center i) (A.ε i) p
    exact p1nza_inr_of_source (y := y) (hx ▸ hm)
  · exact key (A.node j) _ ⟨y, hx⟩ (mem_extChartAt_source _) (hs.2 j).1
  · refine key (A.node j) _ ?_ ((p1NAtlas A hA).neck_chart j p (by linarith)).2
      ((hs.2 j).2 p hp)
    rcases A.node_cases j with hj | hj
    · exfalso
      have e : twoSpheres.polar (A.hol j) p =
          Sum.inl ((holChart (-1) (by norm_num)).symm (expPolar p)) := by
        rw [hA j, hj]; exact polar_nodeChart_inl p
      exact Sum.inl_ne_inr (e.symm.trans hx)
    · exact ⟨_, hj⟩

include hA hM hc hr hs in
/-- **The area of `M ∘ exp_{u₀}(η)` on the ghost sphere vanishes**, for injective smooth `M`, a
small continuous section `η` represented by a block tuple and `0 < δ₀ < 2π`: the values on the
ghost sphere lie in one chart of `S²`. -/
theorem p1nza_area_ghost (hMi : Injective M) (hδpos : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi)
    (y : S2) : twoSpheres.area omS2 (fun y => M (p1NPre L η y)) (Sum.inr y) = 0 := by
  have hw := p1nz_continuous hA L hM hc hs
  set w : twoSpheres.S → S2 := fun y => M (p1NPre L η y) with hwdef
  set q : S2 := -M (-(pt 2 : S2)) with hq
  have hmem : ∀ c : S2, w (Sum.inr c) ∈ (extChartAt 𝓘(ℝ, E2) q).source := fun c => by
    rw [p1nza_source, hq, neg_neg]
    intro h
    have h1 := p1nza_ghost_mem hA L hs c
    rw [p1nza_source] at h1
    exact h1 (hMi h)
  set w' : twoSpheres.S → S2 := Sum.elim (fun _ => w (Sum.inr (pt 2))) (fun c => w (Sum.inr c))
    with hw'
  have hw'c : Continuous w' := Continuous.sumElim continuous_const (hw.comp continuous_inr)
  have hsrc : ∀ x, w' x ∈ (extChartAt 𝓘(ℝ, E2) q).source := by
    rintro (c | c)
    · exact hmem _
    · exact hmem c
  set V : twoSpheres.S → E2 := fun x => extChartAt 𝓘(ℝ, E2) q (w' x) with hV
  have hVc : Continuous V := (continuousOn_extChartAt q).comp_continuous hw'c hsrc
  have e1 : twoSpheres.area omS2 w (Sum.inr y) = twoSpheres.area omS2 w' (Sum.inr y) :=
    p1na_area_congr twoSpheres omS2 _ fun x hx => by
      obtain ⟨c, rfl⟩ := (connectedComponent_inr y).le hx
      rfl
  have e2 : w' = fun x => (extChartAt 𝓘(ℝ, E2) q).symm (V x) :=
    funext fun x => ((extChartAt 𝓘(ℝ, E2) q).left_inv (hsrc x)).symm
  obtain ⟨j, hj⟩ : ∃ j, A.node j = Sum.inr (pt 2) :=
    A.nodal_node _ rfl _ (Sym2.mem_mk_right _ _)
  have hadm : twoSpheres.AreaPAdm {Sum.inr (pt 2)} V := by
    refine ⟨hVc, fun x hx => ?_, fun p hp => ?_⟩
    · rcases x with c | c
      · refine (contMDiffAt_const (c := V (Sum.inl c))).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_range_inl.mem_nhds ⟨c, rfl⟩] with z hz
        obtain ⟨c', rfl⟩ := hz
        rfl
      · have hc2 : c ≠ pt 2 := fun h => hx (by rw [h]; exact Finset.mem_singleton_self _)
        have hnn : (Sum.inr c : twoSpheres.S) ∉ twoSpheres.nodalPts := by
          rintro ⟨p, hp, hxp⟩
          exact sobInv_inr_not_nodal hc2 p hp hxp
        refine (p1nza_contMDiffAt_chart hA L hM hc hr hs hnn q (hmem c)).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_range_inr.mem_nhds ⟨c, rfl⟩] with z hz
        obtain ⟨c', rfl⟩ := hz
        rfl
    · obtain rfl := Finset.mem_singleton.1 hp
      have h := p1nza_decay hA L hM hc hr hs hδpos hδ j q (by rw [hj]; exact hmem _)
      rw [hj] at h
      have e : V ∘ twoSpheres.areaPt (Sum.inr (pt 2)) =
          (fun y => extChartAt 𝓘(ℝ, E2) q (M (p1NPre L η y))) ∘
            twoSpheres.areaPt (Sum.inr (pt 2)) := by
        funext z
        simp only [Function.comp, NodalSurface.areaPt]
        have := congrFun (extChartAt_inr_symm (I := 𝓘(ℝ, E2)) (M := S2) (M' := S2) (pt 2)) z
        have key : ∀ x : twoSpheres.S, (∃ c : S2, x = Sum.inr c) → w' x = w x := by
          rintro x ⟨c, rfl⟩
          rfl
        exact congrArg (extChartAt 𝓘(ℝ, E2) q) (key _ ⟨_, this⟩)
      rw [e]
      exact h
  obtain ⟨R, hR⟩ := (isCompact_range hVc).isBounded.subset_ball (0 : E2)
  rw [e1, e2]
  exact p1na_area_eq_zero_of_chart twoSpheres omS2 q (c := 0) (R := R)
    (by rw [S2_target]; exact subset_univ _) hadm (fun x => hR ⟨x, rfl⟩) _

end C1

end GWMemoir
