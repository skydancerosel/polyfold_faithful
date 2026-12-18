import GWMemoir.P1CornerRegSph
import GWMemoir.P1NGluArea

/-!
# The area of the glued maps of the corner charts on the ghost spheres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.4 (p. 4: the
condition `∫_C u*ω ≥ 0` on every domain component) and §3.1, for the corner charts of
`M̄₀,₃(ℙ¹, 1)` of types `10` and `01` (`GWMemoir.P1CornerGlue`).  The second sphere of these
domains carries only ghost components of `chain3`: `u_C` for type `10`, and the gluing
`⊕_{a₂}(u_B ∘ r, u_C) ∘ R` for type `01`.  Their values miss `-e₂`, so the values of
`M_κ ∘ (…)` lie in the chart of `S²` at `q = -M_κ(-e₂)`; the map is `C¹` off `e₂` (`H³_loc ⊂ C¹`)
and decays at `e₂` (class `(3, δ₀)`, `0 < δ₀ < 2π`).  Hence its area vanishes
(`p1na_area_eq_zero_of_chart`).

## Main results

* **`P1crSmall.decay`**: power decay at `e₂`, in a chart of `S²`, of a map which near `e₂` is a
  component of `M ∘ exp_{c.fold}(η)` read in the coordinate `ntSgnHol b` at its nodal point;
* `p1cr_gl_ne`: the one-node gluing misses `-e₂` if the first part does;
* **`p1cr_area_inr_zero`**: the area on the second sphere of `S² ⊔ S²` of a map with values in
  one chart, `C¹` off `e₂`, decaying at `e₂`, vanishes;
* **`p1cr_area10_ghost`**, **`p1cr_area01_ghost`**: the area of the maps of types `10` and `01`
  on the second sphere vanishes.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-! ## 1. Decay at `e₂` -/

section Decay

variable {C : NTChart chain3 ntCentre3} {η : Section E2 chain3.X} (hη : P1crSmall C η)

include hη in
/-- **Power decay at `e₂` from a nodal point of the chain**: if `f` is continuous, `C¹` off `e₂`,
and on the unit disc of `χ` it is the component `vb.1` of `M ∘ exp_{c.fold}(η)` read in the
coordinate `ntSgnHol vb.2`, then `φ_q ∘ f` decays at `e₂` in the chart of `S²` at `e₂`, for every
`q` whose chart contains `f(e₂)`. -/
theorem P1crSmall.decay {M : S2 → S2} (hM : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ M)
    {vb : Fin (chain3.k + 1) × Bool} (hn : chain3.endPt vb ∈ chain3.X.nodalPts) (q : S2)
    {f : S2 → S2} (hfc : Continuous f)
    (hf1 : ∀ y : S2, y ≠ pt 2 → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 f y)
    (hfe : ∀ z : ℂ, ‖z‖ < 1 → f (nodeU_chart.symm z) =
      M (ntExp ntCentre3 C.L η (NTSph.comp chain3.k vb.1 ((ntSgnHol vb.2).symm z))))
    (hq : f (pt 2) ∈ (extChartAt 𝓘(ℝ, E2) q).source) :
    AreaPDecayAt ((fun y => extChartAt 𝓘(ℝ, E2) q (f y)) ∘ (extChartAt 𝓘(ℝ, E2) (pt 2)).symm)
      (extChartAt 𝓘(ℝ, E2) (pt 2) (pt 2)) := by
  refine areaQ_decay_ext ?_
  set φq := extChartAt 𝓘(ℝ, E2) q with hφq
  set g : ℂ → S2 := fun z =>
    M (ntExp ntCentre3 C.L η (NTSph.comp chain3.k vb.1 ((ntSgnHol vb.2).symm z))) with hg
  have hχ0 : nodeU_chart.symm 0 = pt 2 := ntoc_sgnHol_symm_zero true
  have hg0 : g 0 = M (ntExp ntCentre3 C.L η (chain3.endPt vb)) := by
    simp only [hg, ntoc_sgnHol_symm_zero]; rfl
  have hf0 : f (pt 2) = g 0 := by
    rw [← hχ0]; exact hfe 0 (by rw [norm_zero]; exact one_pos)
  obtain ⟨v₀, hrep⟩ := hη.rep
  obtain ⟨s₁, h1, h2⟩ := p1cr_class_cmp_at C C.L hM hη.cont hrep hη.small ntocStd_ntCentre3
    (C.hδ 0) hn q (by rw [← hg0, ← hf0]; exact hq)
  have hχc : Continuous nodeU_chart.symm := (ntSgnHol_contMDiff_symm true).continuous
  have hgc : Continuous g :=
    (ntoc_continuous C C.L hM hη.cont hη.small).comp
      ((NTSph.continuous_comp _ _).comp (ntSgnHol_contMDiff_symm vb.2).continuous)
  set F : ℂ → E2 := (fun y => φq (f y)) ∘ nodeU_chart.symm with hF
  set S : Set ℂ := (fun z => f (nodeU_chart.symm z)) ⁻¹' φq.source with hS
  have hSo : IsOpen S := (isOpen_extChartAt_source q).preimage (hfc.comp hχc)
  have h0S : (0 : ℂ) ∈ S := by
    change f (nodeU_chart.symm 0) ∈ φq.source
    rw [hχ0]; exact hq
  obtain ⟨s₃, hs₃⟩ := AreaR.areaR_exists_s_mem (Metric.ball_mem_nhds (0 : ℂ) one_pos)
  set s₀ := max (s₁ + 1) s₃ with hs₀
  have hin : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → f (nodeU_chart.symm (expPolar p)) = g (expPolar p) :=
    fun p hp => hfe _ (mem_ball_zero_iff.1 (hs₃ p ((le_max_right _ _).trans hp)))
  have hball : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → expPolar p ∈ S := fun p hp => by
    change f (nodeU_chart.symm (expPolar p)) ∈ φq.source
    rw [hin p hp]
    exact h1 p (by linarith [le_max_left (s₁ + 1) s₃])
  obtain ⟨r₁, hr₁, hrS⟩ := Metric.isOpen_iff.1 hSo 0 h0S
  have hFS : ContinuousOn F S := fun z hz =>
    (ContinuousAt.comp (g := φq) (f := fun z => f (nodeU_chart.symm z))
      (continuousAt_extChartAt' hz) (hfc.comp hχc).continuousAt).continuousWithinAt
  have hC1 : ∀ w : ℂ, w ≠ 0 → ‖w‖ < r₁ → ContDiffAt ℝ 1 F w := by
    intro w hw0 hwr
    have hwS : f (nodeU_chart.symm w) ∈ (extChartAt 𝓘(ℝ, E2) q).source :=
      hrS (mem_ball_zero_iff.2 hwr)
    have hne : nodeU_chart.symm w ≠ pt 2 := fun h => hw0 (by
      have := congrArg nodeU_chart h
      rwa [nodeSa_chi_chi_symm, p1cd_chi_pt2] at this)
    have h3 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (fun y => φq (f y)) (nodeU_chart.symm w) :=
      ContMDiffAt.comp (g := φq) _ ((contMDiffAt_extChartAt' (by
        rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hwS))) (hf1 _ hne)
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := fun y => φq (f y)) w h3
      (((ntSgnHol_contMDiff_symm true).of_le (by simp)) w))
  refine areaQ_decayAt_of_polar_local hSo hFS h0S hball hr₁ hrS hC1 C.hδ0 (C.hδ 0).le
    fun ℓ => ?_
  -- move the cut-off of the class of `g`
  set Sg : Set ℂ := g ⁻¹' φq.source with hSg
  have hSgo : IsOpen Sg := (isOpen_extChartAt_source q).preimage hgc
  have h0Sg : (0 : ℂ) ∈ Sg := by
    change g 0 ∈ φq.source
    rw [← hf0]; exact hq
  have hGc : ContinuousOn (fun z => ℓ (φq (g z) - φq (g 0))) Sg :=
    ℓ.continuous.comp_continuousOn
      (((continuousOn_extChartAt (I := 𝓘(ℝ, E2)) q).comp hgc.continuousOn
        fun _ h => h).sub continuousOn_const)
  have hr := (p1nz_recut_full C.h0 hSgo h0Sg (le_max_left (s₁ + 1) s₃) h1 hGc
    (by
      refine memH_congr (h2 ℓ) (Eventually.of_forall fun p => ?_)
      simp only [hg0]
      rfl)).1
  refine memH_congr hr (Eventually.of_forall fun p => ?_)
  simp only [areaPPolar, hF, Function.comp_apply]
  by_cases hp : p.1 ≤ s₀
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul]
  · push Not at hp
    rw [hin p hp.le, hχ0, hf0]

end Decay

/-! ## 2. The ghost spheres -/

/-- The one-node gluing misses `-e₂` if its first part does. -/
lemma p1cr_gl_ne (β : ℝ → ℝ) (a : ℂ) {W : twoSpheres.S → S2}
    (hW : ∀ z : S2, W (Sum.inl z) ≠ -pt 2) (y : S2) : p1NGl β a W y ≠ -pt 2 := by
  unfold p1NGl
  split_ifs
  · exact hW y
  · exact p1ng_symm_ne _

/-- Power decay at `inr e₂` in the chart of `S² ⊔ S²` is that of the second sphere at `e₂`. -/
lemma p1cr_decay_inr {V : twoSpheres.S → E2} {g : S2 → E2} (h : ∀ z, V (Sum.inr z) = g z)
    (hdec : AreaPDecayAt (g ∘ (extChartAt 𝓘(ℝ, E2) (pt 2)).symm)
      (extChartAt 𝓘(ℝ, E2) (pt 2) (pt 2))) :
    AreaPDecayAt (V ∘ twoSpheres.areaPt (Sum.inr (pt 2)))
      (extChartAt 𝓘(ℝ, E2) (Sum.inr (pt 2) : twoSpheres.S) (Sum.inr (pt 2))) := by
  have e1 : V ∘ twoSpheres.areaPt (Sum.inr (pt 2)) = g ∘ (extChartAt 𝓘(ℝ, E2) (pt 2)).symm := by
    funext y
    simp only [Function.comp, NodalSurface.areaPt]
    exact (congrArg V (congrFun (extChartAt_inr_symm (I := 𝓘(ℝ, E2)) (M := S2) (pt 2)) y)).trans
      (h _)
  have hpt : extChartAt 𝓘(ℝ, E2) (Sum.inr (pt 2) : twoSpheres.S) (Sum.inr (pt 2)) =
      extChartAt 𝓘(ℝ, E2) (pt 2) (pt 2) := extChartAt_inr_apply
  rw [e1, hpt]
  exact hdec

/-- **A map on the second sphere with values in one chart has area `0`**, if it is `C¹` off `e₂`
and decays at `e₂`. -/
theorem p1cr_area_inr_zero {w : twoSpheres.S → S2} (hwc : Continuous w) (q : S2)
    (hq : ∀ z : S2, w (Sum.inr z) ∈ (extChartAt 𝓘(ℝ, E2) q).source)
    (hw1 : ∀ z : S2, z ≠ pt 2 →
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (fun z => w (Sum.inr z)) z)
    (hdec : AreaPDecayAt ((fun y => extChartAt 𝓘(ℝ, E2) q (w (Sum.inr y))) ∘
      (extChartAt 𝓘(ℝ, E2) (pt 2)).symm) (extChartAt 𝓘(ℝ, E2) (pt 2) (pt 2))) (y : S2) :
    twoSpheres.area omS2 w (Sum.inr y) = 0 := by
  classical
  set W' : twoSpheres.S → S2 := Sum.elim (fun _ => w (Sum.inr (pt 2))) fun z => w (Sum.inr z)
    with hW'
  have hW'c : Continuous W' := continuous_const.sumElim (hwc.comp continuous_inr)
  have hsrc : ∀ x, W' x ∈ (extChartAt 𝓘(ℝ, E2) q).source := fun x => by
    rcases x with z | z
    · exact hq _
    · exact hq z
  set V : twoSpheres.S → E2 := fun x => extChartAt 𝓘(ℝ, E2) q (W' x) with hV
  have hVc : Continuous V := (continuousOn_extChartAt q).comp_continuous hW'c hsrc
  have e1 : twoSpheres.area omS2 w (Sum.inr y) = twoSpheres.area omS2 W' (Sum.inr y) :=
    p1na_area_congr twoSpheres omS2 _ fun x hx => by
      have hx' : x ∈ range Sum.inr := by
        have := connectedComponent_inr y
        change x ∈ connectedComponent (Sum.inr y : S22) at hx
        rwa [this] at hx
      obtain ⟨z, rfl⟩ := hx'
      rfl
  have e2 : W' = fun x => (extChartAt 𝓘(ℝ, E2) q).symm (V x) :=
    funext fun x => ((extChartAt 𝓘(ℝ, E2) q).left_inv (hsrc x)).symm
  have hadm : twoSpheres.AreaPAdm {(Sum.inr (pt 2) : twoSpheres.S)} V := by
    refine ⟨hVc, fun x hx => ?_, fun p hp => ?_⟩
    · rcases x with z | z
      · exact contMDiffAt_inl_iff.2
          ((contMDiffAt_const (c := V (Sum.inl (pt 2)))).congr_of_eventuallyEq
            (Eventually.of_forall fun _ => rfl))
      · have hz : z ≠ pt 2 := fun h => hx (by rw [h]; exact Finset.mem_singleton_self _)
        refine contMDiffAt_inr_iff.2 ?_
        exact ContMDiffAt.comp (g := extChartAt 𝓘(ℝ, E2) q) z
          (contMDiffAt_extChartAt' (by rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hq z))
          (hw1 z hz)
    · have hp' : p = Sum.inr (pt 2) := Finset.mem_singleton.1 hp
      subst hp'
      exact p1cr_decay_inr (fun z => rfl) hdec
  obtain ⟨R, hR⟩ := (isCompact_range hVc).isBounded.subset_ball (0 : E2)
  rw [e1, e2]
  exact p1na_area_eq_zero_of_chart twoSpheres omS2 q (c := 0) (R := R)
    (by rw [S2_target]; exact subset_univ _) hadm (fun x => hR ⟨x, rfl⟩) _

/-! ## 3. Types `10` and `01` -/

/-- The chart of `S²` at `-M_κ(-e₂)` contains `M_κ(z)` for `z ≠ -e₂`. -/
lemma p1cr_mob_mem (κ : p1Conf3) {z : S2} (hz : z ≠ -pt 2) :
    p1Mob κ z ∈ (extChartAt 𝓘(ℝ, E2) (-p1Mob κ (-pt 2))).source := by
  rw [p1nza_source, neg_neg]
  exact fun h => hz (p1Mob_injective κ h)

section Ghost

variable {C : NTChart chain3 ntCentre3} {η : Section E2 chain3.X} (hη : P1crSmall C η)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (κ : p1Conf3) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)

include hη hβ ha0 ha

/-- **The area of type `10` on the second sphere vanishes.** -/
theorem p1cr_area10_ghost (y : S2) :
    twoSpheres.area omS2 (p1CMap10 C.L κ β a η) (Sum.inr y) = 0 := by
  have hc := p1CMap10_continuous hβ C.L κ (a₁ := a) hη.continuous hη.read.avoid
    (p1cr_exp_lt_half' ha0 ha)
  have hq : ∀ z : S2, p1CMap10 C.L κ β a η (Sum.inr z) ∈
      (extChartAt 𝓘(ℝ, E2) (-p1Mob κ (-pt 2))).source := fun z =>
    p1cr_mob_mem κ (hη.read.ghost 2 (by decide) z).1
  have hf1 : ∀ z : S2, z ≠ pt 2 → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1
      (fun z => p1CMap10 C.L κ β a η (Sum.inr z)) z := fun z hz =>
    (hη.loc (contMDiff_p1Mob_left κ) 2 (p1cr_nn2 hz)).contMDiffAt
  refine p1cr_area_inr_zero hc _ hq hf1 ?_ y
  exact hη.decay (contMDiff_p1Mob_left κ) (vb := (2, true)) p1cr_endPt_C _
    (hc.comp continuous_inr) hf1 (fun z _ => rfl) (hq _)

/-- **The area of type `01` on the second sphere vanishes.** -/
theorem p1cr_area01_ghost (y : S2) :
    twoSpheres.area omS2 (p1CMap01 C.L κ β a η) (Sum.inr y) = 0 := by
  have hc := p1CMap01_continuous hβ C.L κ a hη.continuous hη.read.avoid
  have hq : ∀ z : S2, p1CMap01 C.L κ β a η (Sum.inr z) ∈
      (extChartAt 𝓘(ℝ, E2) (-p1Mob κ (-pt 2))).source := fun z =>
    p1cr_mob_mem κ (p1cr_gl_ne β a (fun z' => (hη.read.ghost 1 (by decide) _).1) _)
  have hf1 : ∀ z : S2, z ≠ pt 2 → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1
      (fun z => p1CMap01 C.L κ β a η (Sum.inr z)) z := fun z hz =>
    (p1cr_loc_comp_left (f := fun y => p1cgGl01 (ntExp ntCentre3 C.L η) β a (Sum.inr y))
      (contMDiff_p1Mob_left κ) (p1cr_loc01 hη hβ ha0 ha hz)).contMDiffAt
  refine p1cr_area_inr_zero hc _ hq hf1 ?_ y
  refine hη.decay (contMDiff_p1Mob_left κ) (vb := (1, true)) p1cr_endPt_B _
    (hc.comp continuous_inr) hf1 (fun z hz => ?_) (hq _)
  have h1 : ‖nodeU_chart (nodeU_chart.symm z)‖ ≤ 1 := by rw [nodeSa_chi_chi_symm]; exact hz.le
  change p1Mob κ (p1cgGl01 (ntExp ntCentre3 C.L η) β a (Sum.inr (nodeU_chart.symm z))) = _
  rw [p1cr_gl01_inner _ hβ ha0 ha (nodeSa_chi_symm_ne z) h1]
  rfl

end Ghost

end GWMemoir
