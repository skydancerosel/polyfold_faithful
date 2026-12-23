import GWMemoir.P1Zf1
import GWMemoir.P1Sol9

/-!
# The class of a stable map into `S²` under a uniformly small change

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.1, 1.4, 1.5
(pp. 3–5).  A stable map `u : S → S²` of class `(3, δ)`, `0 < δ ≤ 2π`, is `C¹` off the nodal
points and its chart readings have power decay at the nodal points, for an arbitrary noded surface
`(S, j)` and arbitrary holomorphic polar coordinates; so the comparison of areas of
`GWMemoir.P1Zf1` applies to it.

* `p1zf_holChart_smooth`: a holomorphic chart in the sense of `NodalSurface.IsHolChart` is smooth
  with smooth inverse (`P1soHolChart`).
* `p1zf_decay_postcomp`: power decay is preserved under composition with a `C¹` map on the left.
* **`p1zf_stable_contMDiffAt`**, **`p1zf_stable_decay`**: the two regularity statements.
* **`p1zf_stable_area_eq`**: if `u = Φ ∘ w` with a holomorphic automorphism `Φ` of `S²` and
  `⟨h(y), w(y)⟩ > 0` (for instance `|w(y) - h(y)| < 1`, `p1zf_inner_pos`) with a `C¹` map
  `h : S → S²`, constant on the nodal points of the component `C`, then `∫_C u*ω = ∫_C (Φ ∘ h)*ω`.
* **`p1zf_stable_class_iff`**: then `u` has the class `[ℙ¹]` iff `Φ ∘ h` has.
* `P1zfNear α`: the domain of `α` is a union of `n + 1` standard spheres with `n` nodes, and `α.u`
  is, up to an automorphism of the target, in the hemisphere around an automorphism on the main
  sphere and around a constant on the others.  **`P1zfNear.genus_class`**: then `α` has arithmetic
  genus zero and the class `[ℙ¹]`; `P1zfNear.of_iso`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Complex
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Holomorphic charts are smooth -/

section Hol

variable {m : ℕ} {X : NodalSurface m}

/-- **A holomorphic chart is smooth with smooth inverse.** -/
theorem p1zf_holChart_smooth {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S} (hφ : X.IsHolChart φ x) :
    P1soHolChart X φ := by
  have key : ∀ y ∈ φ.source, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ φ y ∧
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ φ.symm (φ y) := by
    intro y hy
    obtain ⟨ψ, hψ, hyψ, -⟩ := p1so_exists_holChart X y
    set e : OpenPartialHomeomorph ℂ ℂ := ψ.symm.trans φ with he
    have hes : ∀ z, z ∈ e.source ↔ z ∈ ψ.target ∧ ψ.symm z ∈ φ.source := fun z => by
      rw [he, OpenPartialHomeomorph.trans_source]; rfl
    have hea : ∀ z, e z = φ (ψ.symm z) := fun z => rfl
    have hz0 : ψ y ∈ e.source := (hes _).2 ⟨ψ.map_source hyψ, by rw [ψ.left_inv hyψ]; exact hy⟩
    have hd : DifferentiableOn ℂ e e.source := by
      intro z hz
      obtain ⟨hz1, hz2⟩ := (hes z).1 hz
      refine DifferentiableAt.differentiableWithinAt ?_
      have h1 := (hφ.2.2 _ hz2).1
      have h2 := hψ.mdiff_symm hz1
      have h3 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e z := h1.comp z h2
      have h4 : DifferentiableAt ℝ e z := mdifferentiableAt_iff_differentiableAt.1 h3
      have h5 : ∀ v : ℂ, fderiv ℝ e z v =
          X.areaMD φ (ψ.symm z) (P1soHolChart.Dsymm ψ z v) := fun v => by
        rw [← mfderiv_eq_fderiv]
        exact congrArg (fun T : ℂ →L[ℝ] ℂ => T v) (mfderiv_comp z h1 h2)
      refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨h4, ?_⟩
      rw [h5, h5, smul_eq_mul]
      have h6 := hψ.Dsymm_I hz1 1
      rw [mul_one] at h6
      rw [h6]
      exact (hφ.2.2 _ hz2).2 _
    have han : AnalyticAt ℂ e (ψ y) := hd.analyticAt (e.open_source.mem_nhds hz0)
    have hne : deriv e (ψ y) ≠ 0 := areaQ_deriv_ne_zero han (e.open_source.mem_nhds hz0) e.injOn
    have heC : ContDiffAt ℂ ∞ e (ψ y) := han.contDiffAt
    have hey : e (ψ y) = φ y := by rw [hea, ψ.left_inv hyψ]
    have hsymC : ContDiffAt ℂ ∞ e.symm (φ y) := by
      have ht : φ y ∈ e.target := by rw [← hey]; exact e.map_source hz0
      have hs : e.symm (φ y) = ψ y := by rw [← hey, e.left_inv hz0]
      refine e.contDiffAt_symm_deriv (f₀' := deriv e (ψ y)) hne ht ?_ ?_
      · rw [hs]; exact han.differentiableAt.hasDerivAt
      · rw [hs]; exact heC
    constructor
    · have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (fun z => e (ψ z)) y :=
        (heC.restrict_scalars ℝ).contMDiffAt.comp y (hψ.smooth y hyψ)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [ψ.open_source.mem_nhds hyψ] with z hz
      rw [hea, ψ.left_inv hz]
    · have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (fun z => ψ.symm (e.symm z)) (φ y) := by
        refine ContMDiffAt.comp (φ y) ?_ (hsymC.restrict_scalars ℝ).contMDiffAt
        have hs : e.symm (φ y) = ψ y := by rw [← hey, e.left_inv hz0]
        rw [hs]
        exact hψ.smooth_symm _ (ψ.map_source hyψ)
      refine h1.congr_of_eventuallyEq ?_
      have ht : φ y ∈ e.target := by rw [← hey]; exact e.map_source hz0
      filter_upwards [e.open_target.mem_nhds ht] with z hz
      have h2 : e (e.symm z) = z := e.right_inv hz
      have h3 := ((hes _).1 (e.map_target hz)).2
      rw [hea] at h2
      calc φ.symm z = φ.symm (φ (ψ.symm (e.symm z))) := by rw [h2]
        _ = _ := φ.left_inv h3
  refine ⟨fun y hy => (key y hy).1, fun z hz => ?_, fun y hy => (hφ.2.2 y hy).2⟩
  have := (key _ (φ.map_target hz)).2
  rwa [φ.right_inv hz] at this

end Hol

/-! ## 2. Decay and composition on the left -/

/-- **Power decay is preserved under composition with a `C¹` map on the left.** -/
theorem p1zf_decay_postcomp {F E E' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {f : F → E} {y₀ : F} (hf : AreaPDecayAt f y₀) (hfc : ContinuousAt f y₀) {τ : E → E'}
    (hτ : ContDiffAt ℝ 1 τ (f y₀)) : AreaPDecayAt (τ ∘ f) y₀ := by
  obtain ⟨γ, hγ, hγ1, C, r, hC, hr, hf⟩ := hf
  obtain ⟨K, t, ht, hK⟩ := hτ.exists_lipschitzOnWith
  set M : ℝ := ‖fderiv ℝ τ (f y₀)‖ + 1 with hM
  have hM0 : 0 ≤ M := by positivity
  have hd1 : ∀ᶠ w in 𝓝 (f y₀), DifferentiableAt ℝ τ w :=
    (hτ.eventually (by simp)).mono fun w hw => hw.differentiableAt one_ne_zero
  have hd2 : ∀ᶠ w in 𝓝 (f y₀), ‖fderiv ℝ τ w‖ < M :=
    (hτ.fderiv_right (m := 0) (by simp)).continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hfc.eventually ((hd1.and hd2).and ht))
  refine ⟨γ, hγ, hγ1, max (K * C) (M * C), min r ε,
    le_max_of_le_left (mul_nonneg K.2 hC), lt_min hr hε, fun y hy hyr => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hf y hy (hyr.trans_le (min_le_left _ _))
  obtain ⟨⟨g1, g2⟩, g3⟩ := hball y (by
    rw [Metric.mem_ball, dist_eq_norm]; exact hyr.trans_le (min_le_right _ _))
  refine ⟨g1.comp y h1, ?_, ?_⟩
  · calc ‖(τ ∘ f) y - (τ ∘ f) y₀‖ ≤ K * ‖f y - f y₀‖ := hK.norm_sub_le g3 (mem_of_mem_nhds ht)
      _ ≤ K * (C * ‖y - y₀‖ ^ γ) := mul_le_mul_of_nonneg_left h2 K.2
      _ = (K * C) * ‖y - y₀‖ ^ γ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)
  · rw [fderiv_comp y g1 h1]
    calc ‖(fderiv ℝ τ (f y)).comp (fderiv ℝ f y)‖ ≤ ‖fderiv ℝ τ (f y)‖ * ‖fderiv ℝ f y‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M * (C * ‖y - y₀‖ ^ (γ - 1)) := mul_le_mul g2.le h3 (norm_nonneg _) hM0
      _ = (M * C) * ‖y - y₀‖ ^ (γ - 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _)

/-! ## 3. The regularity of a stable map -/

section Stable

variable {m : ℕ} {δ : ℝ} (α : StableMap omS2 m 3 δ)

/-- **A stable map of class `(3, δ)` into `S²` is `C¹` off the nodal points.** -/
theorem p1zf_stable_contMDiffAt {x : α.dom.S} (hx : x ∉ α.dom.nodalPts) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 α.u x :=
  p1so_contMDiffAt_of_isHlocNear α.dom le_rfl α.continuous
    (α.regular x fun p hp hxp => hx ⟨p, hp, hxp⟩)

/-- **The chart readings of a stable map of class `(3, δ)`, `0 < δ ≤ 2π`, have power decay at the
nodal points.** -/
theorem p1zf_stable_decay (hδ : 0 < δ) (hδ' : δ ≤ 2 * Real.pi) {x : α.dom.S}
    (hx : x ∈ α.dom.nodalPts) (q : S2) (hq : α.u x ∈ (extChartAt 𝓘(ℝ, E2) q).source) :
    AreaPDecayAt ((fun z => extChartAt 𝓘(ℝ, E2) q (α.u z)) ∘ α.dom.areaPt x)
      (extChartAt 𝓘(ℝ, E2) x x) := by
  obtain ⟨p, hp, hxp⟩ := hx
  obtain ⟨φ, hφ, s₀, hs, hH⟩ := α.nodal p hp x hxp
  have hφs := p1zf_holChart_smooth hφ
  set q₀ := α.u x with hq₀
  have h0t : (0 : ℂ) ∈ φ.target := by rw [← hφ.2.1]; exact φ.map_source hφ.1
  have hs0 : φ.symm 0 = x := by rw [← hφ.2.1]; exact φ.left_inv hφ.1
  set S : Set ℂ := φ.target ∩ φ.symm ⁻¹' (α.u ⁻¹' (extChartAt 𝓘(ℝ, E2) q₀).source) with hS
  have hSo : IsOpen S := φ.symm.isOpen_inter_preimage
    ((isOpen_extChartAt_source q₀).preimage α.continuous)
  have h0S : (0 : ℂ) ∈ S := ⟨h0t, by
    rw [mem_preimage, mem_preimage, hs0]; exact mem_extChartAt_source _⟩
  set f : ℂ → E2 := fun w => extChartAt 𝓘(ℝ, E2) q₀ (α.u (φ.symm w)) with hf
  have hfS : ContinuousOn f S := (continuousOn_extChartAt q₀).comp
    (α.continuous.comp_continuousOn (φ.continuousOn_symm.mono inter_subset_left)) fun w hw => hw.2
  -- a punctured disc without nodal points
  have hfinN : (α.dom.nodalPts \ {x}).Finite := α.dom.finite_nodalPts.subset sdiff_subset
  have hev : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ S ∧ φ.symm w ∉ α.dom.nodalPts \ {x} := by
    refine (hSo.eventually_mem h0S).and ((φ.continuousAt_symm h0t).preimage_mem_nhds
      (hfinN.isClosed.isOpen_compl.mem_nhds ?_))
    rw [hs0]
    exact fun h => h.2 rfl
  obtain ⟨r₁, hr₁, hrS⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hC1 : ∀ w : ℂ, w ≠ 0 → ‖w‖ < r₁ → ContDiffAt ℝ 1 f w := by
    intro w hw0 hwr
    obtain ⟨hwS, hwN⟩ := hrS w (by rwa [mem_ball_zero_iff])
    have hnn : φ.symm w ∉ α.dom.nodalPts := fun h => hwN ⟨h, fun h' => hw0 (by
      have h'' : φ.symm w = x := h'
      rw [← φ.right_inv hwS.1, h'', hφ.2.1])⟩
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) 1 (fun w => α.u (φ.symm w)) w :=
      (p1zf_stable_contMDiffAt α hnn).comp w ((hφs.smooth_symm w hwS.1).of_le (by simp))
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := extChartAt 𝓘(ℝ, E2) q₀)
      (f := fun w => α.u (φ.symm w)) w
      (contMDiffAt_extChartAt' (n := 1) ((extChartAt_source 𝓘(ℝ, E2) q₀) ▸ hwS.2)) h1)
  have hdec : AreaPDecayAt f 0 :=
    areaQ_decayAt_of_polar_local hSo hfS h0S (fun p hp => ⟨(hs p hp).1, (hs p hp).2⟩) hr₁
      (fun w hw => (hrS w hw).1) hC1 hδ hδ' fun ℓ => by
        have := hH ℓ
        convert this using 1
        funext p
        simp only [areaPPolar, hf, hs0]
        rfl
  -- the coordinates of the surface
  set ψ := extChartAt 𝓘(ℝ, E2) x with hψ
  set τ : E2 → ℂ := fun y => φ (ψ.symm y) with hτ
  set σ : ℂ → E2 := fun w => ψ (φ.symm w) with hσ
  have hψx : ψ.symm (ψ x) = x := extChartAt_to_inv x
  have hsymm : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ ψ.symm (ψ x) :=
    (contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt (extChartAt_target_mem_nhds x)
  have hτs : ContDiffAt ℝ 1 τ (ψ x) := by
    refine contMDiffAt_iff_contDiffAt.1 ((ContMDiffAt.comp (ψ x) ?_ hsymm).of_le (by simp))
    rw [hψx]; exact hφs.smooth x hφ.1
  have hσs : ContDiffAt ℝ 1 σ 0 := by
    refine contMDiffAt_iff_contDiffAt.1 ((ContMDiffAt.comp (0 : ℂ) ?_
      (hφs.smooth_symm 0 h0t)).of_le (by simp))
    rw [hs0]; exact contMDiffAt_extChartAt
  have hτ0 : τ (ψ x) = 0 := by simp only [hτ, hψx]; exact hφ.2.1
  have hsrc : ∀ᶠ y in 𝓝 (ψ x), ψ.symm y ∈ φ.source :=
    hsymm.continuousAt.preimage_mem_nhds (by rw [hψx]; exact φ.open_source.mem_nhds hφ.1)
  have hστ : ∀ᶠ y in 𝓝 (ψ x), σ (τ y) = y := by
    filter_upwards [hsrc, extChartAt_target_mem_nhds (I := 𝓘(ℝ, E2)) x] with y hy hyt
    simp only [hσ, hτ, φ.left_inv hy]
    exact ψ.right_inv hyt
  have h1 : AreaPDecayAt (f ∘ τ) (ψ x) := hdec.comp hτs hσs hτ0 hστ
  -- the chart of the target
  have hf0 : f (τ (ψ x)) = extChartAt 𝓘(ℝ, E2) q₀ q₀ := by
    rw [hτ0]; simp only [hf, hs0]; rfl
  have hfc : ContinuousAt (f ∘ τ) (ψ x) := by
    refine ContinuousAt.comp (g := f) ?_ hτs.continuousAt
    rw [hτ0]
    exact hfS.continuousAt (hSo.mem_nhds h0S)
  set τ' : E2 → E2 := fun v => extChartAt 𝓘(ℝ, E2) q ((extChartAt 𝓘(ℝ, E2) q₀).symm v) with hτ'
  have hτ's : ContDiffAt ℝ 1 τ' ((f ∘ τ) (ψ x)) := by
    rw [comp_apply, hf0]
    refine contMDiffAt_iff_contDiffAt.1 ((ContMDiffAt.comp _ ?_
      ((contMDiffOn_extChartAt_symm (n := ∞) q₀).contMDiffAt
        (extChartAt_target_mem_nhds q₀))).of_le (by simp))
    rw [extChartAt_to_inv]
    exact contMDiffAt_extChartAt' ((extChartAt_source 𝓘(ℝ, E2) q) ▸ hq)
  refine (p1zf_decay_postcomp h1 hfc hτ's).congr ?_
  have hsrc2 : ∀ᶠ y in 𝓝 (ψ x), α.u (ψ.symm y) ∈ (extChartAt 𝓘(ℝ, E2) q₀).source :=
    (α.continuous.continuousAt.comp hsymm.continuousAt).preimage_mem_nhds (by
      rw [comp_apply, hψx]; exact extChartAt_source_mem_nhds q₀)
  filter_upwards [hsrc, hsrc2] with y hy hy2
  simp only [comp_apply, hf, hτ, hτ', φ.left_inv hy]
  rw [(extChartAt 𝓘(ℝ, E2) q₀).left_inv hy2]
  rfl

/-- Points at distance `< 1` lie in one open hemisphere. -/
lemma p1zf_inner_pos {a b : S2} (hab : dist a b < 1) : 0 < inner ℝ (b : E3) (a : E3) := by
  have h1 : ‖(a : E3) - (b : E3)‖ < 1 := by rwa [← dist_eq_norm, ← Subtype.dist_eq]
  have h2 := norm_sub_sq_real (a : E3) (b : E3)
  rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, real_inner_comm] at h2
  nlinarith [norm_nonneg ((a : E3) - (b : E3))]

/-- **The area of a stable map on a component depends on the map up to a uniformly small change
only.**  Let `u = Φ ∘ w` with a holomorphic automorphism `Φ` of `S²`, and `h : S → S²` a
continuous map, `C¹` on the component `C`, with `⟨h(y), w(y)⟩ > 0` on `C` and equal values at the
nodal points of `C`.  Then `∫_C u*ω = ∫_C (Φ ∘ h)*ω`. -/
theorem p1zf_stable_area_eq (hδ : 0 < δ) (hδ' : δ ≤ 2 * Real.pi) (Φ : HolAutS2)
    {h : α.dom.S → S2} (hhc : Continuous h) (x : α.dom.S)
    (hh : ∀ y ∈ connectedComponent x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 h y)
    (hd : ∀ y ∈ connectedComponent x, 0 < inner ℝ ((h y : S2) : E3) ((Φ.ψ (α.u y) : S2) : E3))
    (hn : ∀ y ∈ α.dom.nodalPts ∩ connectedComponent x,
      ∀ z ∈ α.dom.nodalPts ∩ connectedComponent x, h y = h z) :
    α.dom.area omS2 α.u x = α.dom.area omS2 (fun y => Φ.φ (h y)) x := by
  classical
  have hu : (fun z => Φ.φ (Φ.ψ (α.u z))) = α.u := funext fun z => Φ.right _
  have hfin : (α.dom.nodalPts ∩ connectedComponent x).Finite :=
    α.dom.finite_nodalPts.subset inter_subset_left
  set P := hfin.toFinset with hP
  have hPm : ∀ p, p ∈ P ↔ p ∈ α.dom.nodalPts ∩ connectedComponent x := fun p => hfin.mem_toFinset
  have hself : ∀ b : S2, 0 < inner ℝ (b : E3) (b : E3) := fun b => by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]; norm_num
  obtain ⟨b, hb⟩ : ∃ b : S2, ∀ p ∈ P, h p = b := by
    rcases P.eq_empty_or_nonempty with h0 | ⟨p₀, hp₀⟩
    · exact ⟨pt 0, fun p hp => absurd hp (by rw [h0]; exact Finset.notMem_empty p)⟩
    · exact ⟨h p₀, fun p hp => hn p ((hPm p).1 hp) p₀ ((hPm p₀).1 hp₀)⟩
  have := p1zf_area_comp_eq (X := α.dom) (M := Φ.φ) Φ.smooth_φ (LeftInverse.injective Φ.left)
    (w := fun z => Φ.ψ (α.u z)) (h := h) x (Φ.smooth_ψ.continuous.comp α.continuous) hhc (P := P)
    (fun p hp => ((hPm p).1 hp).2)
    (fun y hy hyP => ((Φ.smooth_ψ.of_le (by simp)).contMDiffAt).comp y
      (p1zf_stable_contMDiffAt α fun hN => hyP ((hPm y).2 ⟨hN, hy⟩)))
    (fun p hp q hq => by
      simp only [Φ.right] at hq ⊢
      exact p1zf_stable_decay α hδ hδ' ((hPm p).1 hp).1 q hq) hh
    (fun y hy he => by
      have h1 := hd y hy
      rw [he, coe_neg_sphere, inner_neg_right] at h1
      linarith [hself (h y)])
    (n := (b : E3)) (ne_zero_of_mem_unit_sphere b)
    (fun p hp => ⟨by
      have h1 := hd p ((hPm p).1 hp).2
      rwa [hb p hp] at h1, by rw [hb p hp]; exact hself b⟩)
  rw [← this, hu]

/-- **The class of a stable map depends on the map up to a uniformly small change only.** -/
theorem p1zf_stable_class_iff (hδ : 0 < δ) (hδ' : δ ≤ 2 * Real.pi) (Φ : HolAutS2)
    {h : α.dom.S → S2} (hh : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 h)
    (hd : ∀ y, 0 < inner ℝ ((h y : S2) : E3) ((Φ.ψ (α.u y) : S2) : E3))
    (hn : ∀ y ∈ α.dom.nodalPts, ∀ z ∈ α.dom.nodalPts,
      connectedComponent y = connectedComponent z → h y = h z) :
    P1soClass α.dom α.u ↔ P1soClass α.dom (fun y => Φ.φ (h y)) := by
  unfold P1soClass
  have : ∀ C : ConnectedComponents α.dom.S, α.dom.area omS2 α.u C.out =
      α.dom.area omS2 (fun y => Φ.φ (h y)) C.out := fun C =>
    p1zf_stable_area_eq α hδ hδ' Φ hh.continuous C.out (fun y _ => hh y) (fun y _ => hd y)
      fun y hy z hz => hn y hy.1 z hz.1
        ((connectedComponent_eq hy.2).symm.trans (connectedComponent_eq hz.2))
  simp only [this]

end Stable

/-! ## 4. Maps near a holomorphic normal form -/

section Near

variable {m : ℕ} {δ : ℝ}

/-- **A stable map near a holomorphic map of degree one with constant ghosts**: the domain is a
disjoint union of `n + 1` standard spheres with `n` nodes, at most one nodal point on the main
sphere, and after a holomorphic automorphism `Φ` of the target the values of the map lie in the
open hemisphere around `B(z)`, `B` an automorphism, on the main sphere, and in the open hemisphere
around a constant `c` on the other spheres. -/
def P1zfNear (α : StableMap omS2 m 3 δ) : Prop :=
  ∃ (n : ℕ) (ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) α.dom.S (NTSph n) ∞), P1soPsiHol ψ ∧
    α.dom.nodes.ncard = n ∧
    (∀ z z', p1soG ψ 0 z ∈ α.dom.nodalPts → p1soG ψ 0 z' ∈ α.dom.nodalPts → z = z') ∧
    ∃ (Φ B : HolAutS2) (c : S2),
      (∀ z, 0 < inner ℝ ((B.φ z : S2) : E3) ((Φ.ψ (α.u (p1soG ψ 0 z)) : S2) : E3)) ∧
      ∀ v, v ≠ 0 → ∀ z, 0 < inner ℝ (c : E3) ((Φ.ψ (α.u (p1soG ψ v z)) : S2) : E3)

/-- **A stable map near a normal form has arithmetic genus zero and the class `[ℙ¹]`.** -/
theorem P1zfNear.genus_class {α : StableMap omS2 m 3 δ} (hδ : 0 < δ) (hδ' : δ ≤ 2 * Real.pi)
    (hα : P1zfNear α) : α.dom.arithGenus = 0 ∧ P1soClass α.dom α.u := by
  classical
  obtain ⟨n, ψ, hψ, hn, hmain, Φ, B, c, h0, h1⟩ := hα
  refine ⟨p1soG_genus hψ hn, ?_⟩
  set h : α.dom.S → S2 := fun x =>
    if (NTSph.proj n (ψ x)).1 = 0 then B.φ (NTSph.proj n (ψ x)).2 else c with hh
  have hG : ∀ v z, NTSph.proj n (ψ (p1soG ψ v z)) = (v, z) := fun v z => by
    rw [p1soG_psi, NTSph.proj_comp]
  have hh0 : ∀ z, h (p1soG ψ 0 z) = B.φ z := fun z => by simp only [hh, hG, if_true]
  have hh1 : ∀ v, v ≠ 0 → ∀ z, h (p1soG ψ v z) = c := fun v hv z => by
    simp only [hh, hG, if_neg hv]
  have hhol := p1soG_hol hψ hh0 hh1
  refine (p1zf_stable_class_iff α hδ hδ' Φ (h := h)
    (fun y => (hhol.smooth y).of_le (by simp)) (fun y => ?_) fun y hy z hz hyz => ?_).2 ?_
  · obtain ⟨v, z, rfl⟩ := p1soG_exists ψ y
    by_cases hv : v = 0
    · subst hv; rw [hh0]; exact h0 z
    · rw [hh1 v hv]; exact h1 v hv z
  · obtain ⟨v, a, rfl⟩ := p1soG_exists ψ y
    obtain ⟨w, b, rfl⟩ := p1soG_exists ψ z
    have hvw : v = w := by
      apply p1soG_comp_inj hψ
      rw [← p1soG_comp_mk hψ v a, ← p1soG_comp_mk hψ w b]
      exact ConnectedComponents.coe_eq_coe.2 hyz
    subst hvw
    by_cases hv : v = 0
    · subst hv; rw [hmain a b hy hz]
    · rw [hh1 v hv, hh1 v hv]
  · exact p1soG_class hψ (A := p1MAutComp B Φ) (c := Φ.φ c) (fun z => by rw [hh0]; rfl)
      fun v hv z => by rw [hh1 v hv]

/-- The differential of an isomorphism of surfaces, in the coordinates `E2`. -/
def p1zfDi {X Y : NodalSurface m} (f : X.Iso Y) (y : X.S) : E2 →L[ℝ] E2 :=
  mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f.φ y

/-- The property is carried by isomorphisms of stable maps. -/
theorem P1zfNear.of_iso {α β : StableMap omS2 m 3 δ} (f : α.Iso β) (hβ : P1zfNear β) :
    P1zfNear α := by
  obtain ⟨n, ψ, hψ, hn, hmain, Φ, B, c, h0, h1⟩ := hβ
  have hG : ∀ v z, f.φ.φ (p1soG (f.φ.φ.trans ψ) v z) = p1soG ψ v z := fun v z =>
    f.φ.φ.apply_symm_apply _
  have hN : ∀ x, x ∈ α.dom.nodalPts → f.φ.φ x ∈ β.dom.nodalPts := fun x ⟨p, hp, hx⟩ =>
    ⟨Sym2.map f.φ.φ p, by rw [← f.φ.nodes]; exact mem_image_of_mem _ hp,
      Sym2.mem_map.2 ⟨x, hx, rfl⟩⟩
  refine ⟨n, f.φ.φ.trans ψ, fun y => ?_, (p1so_iso_ncard f.φ).trans hn, fun z z' hz hz' =>
    hmain z z' (hG 0 z ▸ hN _ hz) (hG 0 z' ▸ hN _ hz'), Φ, B, c, fun z => ?_, fun v hv z => ?_⟩
  · have e1 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (f.φ.φ.trans ψ) y : E2 →L[ℝ] E2) =
        (p1soDp ψ (f.φ.φ y)).comp (p1zfDi f.φ y) :=
      mfderiv_comp y ((ψ.contMDiff _).mdifferentiableAt (by simp))
        ((f.φ.φ.contMDiff y).mdifferentiableAt (by simp))
    have e2 := f.φ.holo y
    have e3 := hψ (f.φ.φ y)
    ext1 v
    have e2' := congrArg (fun T : E2 →L[ℝ] E2 => T v) e2
    have e3' := congrArg (fun T : E2 →L[ℝ] E2 => T (p1zfDi f.φ y v)) e3
    have e1' := fun w => congrArg (fun T : E2 →L[ℝ] E2 => T w) e1
    exact (e1' _).trans ((congrArg (p1soDp ψ (f.φ.φ y)) e2').trans (e3'.trans
      (congrArg ((NTSph.ntJ n).J (ψ (f.φ.φ y))) (e1' v).symm)))
  · rw [← f.comm, hG]; exact h0 z
  · rw [← f.comm, hG]; exact h1 v hv z

end Near

end GWMemoir
