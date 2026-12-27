import SFT.Building.MovedGerm

/-!
# The normal form in the necks, with holomorphic remainder

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 and Appendix 5.1; Fish–Hofer, *Polyfold constructions for SFT*.

A core-smooth family `g_w : S_{c(w)} → S'_{c'(w)}` of isomorphisms between glued surfaces is `z ↦ z exp(A(w) + U(w, z, c/z))` in the coordinates of the necks, with smooth `A` and `U`, also at
`c = 0` (`IsoFamilyAt.exists_neck_factor`).  In the construction by the Laurent splitting the function `z ↦ U(w, z, 0)` is holomorphic, for every `w`.  This is the form which is used to continue
the coordinate on the neck to a holomorphic coordinate on the disk.

* `differentiableAt_cauchyC`: the Cauchy integral over a circle is holomorphic inside.
* **`IsoFamilyAt.exists_neck_factor_holo`**: the normal form with this additional property.  The proof is the one of `IsoFamilyAt.exists_neck_factor`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Function
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General SmallDiskStructure

noncomputable section

namespace SFT

/-- **The Cauchy integral over the circle `|ξ| = ρ` is holomorphic for `|z| < ρ`.** -/
theorem differentiableAt_cauchyC {ρ : ℝ} (hρ : 0 < ρ) {L : ℂ → ℂ} (hL : ContinuousOn L (sphere (0 : ℂ) ρ)) {z : ℂ} (hz : ‖z‖ < ρ) :
    DifferentiableAt ℂ (cauchyC ρ L) z := by
  lift ρ to NNReal using hρ.le
  have h1 : CircleIntegrable L 0 ρ := hL.circleIntegrable ρ.2
  have h2 := (hasFPowerSeriesOn_cauchy_integral h1 (by exact_mod_cast hρ)).differentiableOn
  have h3 : z ∈ Metric.eball (0 : ℂ) (ρ : ENNReal) := by rw [Metric.eball_coe]; exact mem_ball_zero_iff.2 hz
  refine ((h2 z h3).differentiableAt (Metric.isOpen_eball.mem_nhds h3)).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  simp only [cauchyC, smul_eq_mul]

section Read

variable {m : ℕ} {X Y : NodalSurface m} {𝒟 : SmallDiskStructure X} {𝒟' : SmallDiskStructure Y} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {c : P → PlumbingPar X} {c' : P → PlumbingPar Y} {g : ∀ t, 𝒟.Glued (c t) → 𝒟'.Glued (c' t)} {f : ∀ t, 𝒟'.Glued (c' t) → 𝒟.Glued (c t)} {w₀ : P}

/-- **The family in the necks**, `z ↦ z exp(A(w) + U(w, z, c_x(w)/z))`, with smooth functions `A`, `U`, `U(w, 0, 0) = 0`, and `U(w, z, 0)` holomorphic in `z`; and
`c'_y(w) = c_x(w) exp(B(w))`. -/
theorem _root_.GWMemoir.General.IsoFamilyAt.exists_neck_factor_holo [FiniteDimensional ℝ P] (h : IsoFamilyAt 𝒟 𝒟' c c' g f w₀)
    (hs : ∀ᶠ w in 𝓝 w₀, CoreSmoothAt 𝒟 𝒟' id c c' g w ∧ SmoothPar id c' w) {x : nodalPts X} {y : nodalPts Y}
    (h0 : (c w₀).at' x = 0) (h0' : (c' w₀).at' y = 0)
    (hxy : g w₀ (𝒟.proj (c w₀) x.1) = 𝒟'.proj (c' w₀) y.1)
    (hxy' : g w₀ (𝒟.proj (c w₀) (partner x).1) = 𝒟'.proj (c' w₀) (partner y).1) :
    ∃ (A B : P → ℂ) (U : P × (ℂ × ℂ) → ℂ) (ρ : ℝ), 0 < ρ ∧ ρ < 1 ∧ (∀ᶠ w in 𝓝 w₀, ContDiffAt ℝ ∞ A w) ∧
      (∀ᶠ w in 𝓝 w₀, ContDiffAt ℝ ∞ B w) ∧ (∀ᶠ z in 𝓝 (w₀, (0 : ℂ × ℂ)), ContDiffAt ℝ ∞ U z) ∧
      (∀ w, U (w, 0) = 0) ∧ (∀ᶠ w in 𝓝 w₀, ∀ z : ℂ, ‖z‖ < ρ → DifferentiableAt ℂ (fun z => U (w, (z, 0))) z) ∧
      ∀ᶠ w in 𝓝 w₀, ((c w).at' x = 0 ↔ (c' w).at' y = 0) ∧
        (c' w).at' y = (c w).at' x * Complex.exp (B w) ∧
        ∀ z : ℂ, ‖z‖ < ρ → ((c w).at' x ≠ 0 → ‖(c w).at' x‖ / ρ < ‖z‖) → 𝒟.pt x z ∈ 𝒟.dom (c w) ∧
          g w (𝒟.proj (c w) (𝒟.pt x z)) ∈ (𝒟'.annulusChart (c' w) y).source ∧
          neckRead 𝒟 𝒟' c c' g x y (w, z) = z * Complex.exp (A w + U (w, (z, (c w).at' x / z))) := by
  have h1' : (c w₀).at' (partner x) = 0 := by rwa [(c w₀).at_partner]
  have h1'' : (c' w₀).at' (partner y) = 0 := by rwa [(c' w₀).at_partner]
  obtain ⟨r₁, hr₁, hL₁⟩ := h.exists_log_read hs h0 h0' hxy
  obtain ⟨r₂, hr₂, hL₂⟩ := h.exists_log_read hs h1' h1'' hxy'
  obtain ⟨r₃, hr₃, hN⟩ := h.exists_neck_image h0 (y := y) (by
    rw [hxy]; exact mem_annulusChart_iff.2 ⟨_, (nodal_mem_dom_iff y).2 h0', self_mem_disk y one_pos, rfl⟩)
  set ρ₁ := min r₁ (min r₂ r₃) / 2 with hρ₁
  have hm : 0 < min r₁ (min r₂ r₃) := by positivity
  have hρ₁0 : 0 < ρ₁ := by positivity
  have hlt : ρ₁ < min r₁ (min r₂ r₃) := by rw [hρ₁]; linarith
  have hlt₁ : ρ₁ < r₁ := hlt.trans_le (min_le_left _ _)
  have hlt₂ : ρ₁ < r₂ := hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hlt₃ : ρ₁ ≤ r₃ := (hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  obtain ⟨hρ₁1, hN'⟩ := hN ρ₁ hρ₁0 hlt₃
  obtain ⟨Lp, hLp⟩ := hL₁ (ρ₁ / 4) ρ₁ (by positivity) hlt₁
  obtain ⟨Lm, hLm⟩ := hL₂ (ρ₁ / 4) ρ₁ (by positivity) hlt₂
  set ρ := ρ₁ / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρρ : ρ < ρ₁ := by rw [hρ]; linarith
  have hρρ₀ : ρ₁ / 4 < ρ := by rw [hρ]; linarith
  -- the Cauchy integrals
  have smooth : ∀ L : P × ℂ → ℂ, (∀ᶠ w in 𝓝 w₀, ∀ z ∈ ann (ρ₁ / 4) ρ₁, ContDiffAt ℝ ∞ L (w, z)) →
      ∀ᶠ w in 𝓝 w₀, ∀ z : ℂ, ‖z‖ < ρ →
        ContDiffAt ℝ ∞ (fun p : P × ℂ => cauchyC ρ (fun ξ => L (p.1, ξ)) p.2) (w, z) := fun L hL => by
    obtain ⟨O, hO, hOo, hw₀⟩ := _root_.eventually_nhds_iff.1 hL
    filter_upwards [hOo.mem_nhds hw₀] with w hw z hz
    refine contDiffAt_cauchyC (hOo.prod (isOpen_ann (ρ₁ / 4) ρ₁))
      (fun p hp => (hO p.1 hp.1 p.2 hp.2).contDiffWithinAt) (fun ξ hξ => ⟨hw, ?_⟩) hz
    rw [mem_sphere_zero_iff_norm] at hξ
    exact ⟨by rw [hξ]; exact hρρ₀, by rw [hξ]; exact hρρ⟩
  have sp := smooth Lp (hLp.mono fun w hw z hz => (hw z hz).1)
  have sm := smooth Lm (hLm.mono fun w hw z hz => (hw z hz).1)
  set Cp : P × ℂ → ℂ := fun p => cauchyC ρ (fun ξ => Lp (p.1, ξ)) p.2 with hCp
  set Cm : P × ℂ → ℂ := fun p => cauchyC ρ (fun ξ => Lm (p.1, ξ)) p.2 with hCm
  have h00 : ‖(0 : ℂ)‖ < ρ := by simpa using hρ0
  have hi : ∀ w : P, ContDiffAt ℝ ∞ (fun w : P => (w, (0 : ℂ))) w := fun w => contDiffAt_id.prodMk contDiffAt_const
  refine ⟨fun w => Cp (w, 0), fun w => Cp (w, 0) + Cm (w, 0),
    fun p => Cp (p.1, p.2.1) - Cp (p.1, 0) - (Cm (p.1, p.2.2) - Cm (p.1, 0)), ρ, hρ0, hρρ.trans hρ₁1, ?_, ?_, ?_,
    fun w => by simp, ?_, ?_⟩
  · filter_upwards [sp] with w a1 using ContDiffAt.comp (g := Cp) w (a1 0 h00) (hi w)
  · filter_upwards [sp, sm] with w a1 a2 using
      (ContDiffAt.comp (g := Cp) w (a1 0 h00) (hi w)).add (ContDiffAt.comp (g := Cm) w (a2 0 h00) (hi w))
  · have k1 : ∀ᶠ p : P × (ℂ × ℂ) in 𝓝 (w₀, (0 : ℂ × ℂ)), ‖p.2.1‖ < ρ ∧ ‖p.2.2‖ < ρ := by
      have a1 : ContinuousAt (fun p : P × (ℂ × ℂ) => ‖p.2.1‖) (w₀, (0 : ℂ × ℂ)) := by fun_prop
      have a2 : ContinuousAt (fun p : P × (ℂ × ℂ) => ‖p.2.2‖) (w₀, (0 : ℂ × ℂ)) := by fun_prop
      exact (a1.eventually (gt_mem_nhds (by simpa using hρ0))).and (a2.eventually (gt_mem_nhds (by simpa using hρ0)))
    have k2 : ContinuousAt (Prod.fst : P × (ℂ × ℂ) → P) (w₀, 0) := continuousAt_fst
    filter_upwards [k1, k2.eventually sp, k2.eventually sm] with p a1 a2 a3
    have b1 : ContDiffAt ℝ ∞ (fun p : P × (ℂ × ℂ) => (p.1, p.2.1)) p :=
      contDiffAt_fst.prodMk (contDiffAt_fst.comp p contDiffAt_snd)
    have b2 : ContDiffAt ℝ ∞ (fun p : P × (ℂ × ℂ) => (p.1, p.2.2)) p :=
      contDiffAt_fst.prodMk (contDiffAt_snd.comp p contDiffAt_snd)
    have b3 : ContDiffAt ℝ ∞ (fun p : P × (ℂ × ℂ) => (p.1, (0 : ℂ))) p := contDiffAt_fst.prodMk contDiffAt_const
    exact ((ContDiffAt.comp (g := Cp) p (a2 _ a1.1) b1).sub (ContDiffAt.comp (g := Cp) p (a2 0 h00) b3)).sub
      ((ContDiffAt.comp (g := Cm) p (a3 _ a1.2) b2).sub (ContDiffAt.comp (g := Cm) p (a3 0 h00) b3))
  · -- the Cauchy integral is holomorphic in `z`
    filter_upwards [hLp] with w a1 z hz
    have b1 : ContinuousOn (fun ξ => Lp (w, ξ)) (sphere (0 : ℂ) ρ) := fun ξ hξ => by
      rw [mem_sphere_zero_iff_norm] at hξ
      exact (ContinuousAt.comp (g := Lp) (a1 ξ ⟨by rw [hξ]; exact hρρ₀, by rw [hξ]; exact hρρ⟩).1.continuousAt
        (by fun_prop : ContinuousAt (fun ξ : ℂ => (w, ξ)) ξ)).continuousWithinAt
    exact (((differentiableAt_cauchyC hρ0 b1 hz).sub_const _).sub_const _)
  -- the formula
  have hcs : ∀ᶠ w in 𝓝 w₀, ‖(c w).at' x‖ < ρ₁ / 4 * (ρ₁ / 4) :=
    (continuousAt_at' h.cont x).norm.eventually (gt_mem_nhds (by simp only [h0, norm_zero]; positivity))
  filter_upwards [hLp, hLm, hN', hcs, h.at_eq_zero_iff h0 h0' hxy, h.iso] with w a1 a2 a3 a4 a5 a6
  have Lpc : ContinuousOn (fun ξ => Lp (w, ξ)) (ann (ρ₁ / 4) ρ₁) := fun z hz =>
    (ContinuousAt.comp (g := Lp) (a1 z hz).1.continuousAt (by fun_prop : ContinuousAt (fun ξ : ℂ => (w, ξ)) z)).continuousWithinAt
  have Lmc : ContinuousOn (fun ξ => Lm (w, ξ)) (ann (ρ₁ / 4) ρ₁) := fun z hz =>
    (ContinuousAt.comp (g := Lm) (a2 z hz).1.continuousAt (by fun_prop : ContinuousAt (fun ξ : ℂ => (w, ξ)) z)).continuousWithinAt
  refine ⟨a5, ?_⟩
  by_cases hc0 : (c w).at' x = 0
  · -- the nodal pair is not glued
    have hc0' := a5.1 hc0
    have b1 : ∀ z : ℂ, ‖z‖ < ρ₁ → 𝒟.pt x z ∈ 𝒟.dom (c w) ∧
        g w (𝒟.proj (c w) (𝒟.pt x z)) ∈ (𝒟'.annulusChart (c' w) y).source := fun z hz =>
      a3 z hz fun h => absurd hc0 h
    have b2 : g w (𝒟.proj (c w) x.1) = 𝒟'.proj (c' w) y.1 := by
      obtain ⟨k, hk, k', hk', φ, hφ⟩ := a6
      have d2 := (b1 0 (by simpa using hρ₁0)).2
      rw [pt_zero] at d2
      have d3 : g w (𝒟.proj (c w) x.1) ∈ nodalPts (𝒟'.glueC (c' w) k' hk') := by
        have := (nodalMap φ ⟨_, (mem_nodalPts_glueC hk).2 ⟨x, hc0, rfl⟩⟩).2
        rwa [nodalMap_coe, hφ] at this
      obtain ⟨y', hy', hy2⟩ := (mem_nodalPts_glueC hk').1 d3
      obtain ⟨p, hp1, hp2, hp3⟩ := mem_annulusChart_iff.1 d2
      have d4 : y'.1 = p := (proj_nodal_eq_iff hy' hp1).1 (hy2.trans hp3.symm)
      rw [← d4] at hp2
      rw [← hy2, eq_of_nodal_mem (disk_subset_cdisk _ _ hp2)]
    obtain ⟨hF0, hF1, hF2, hF3⟩ := neckRead_unglued a6 hc0 hc0' b2 hρ₁1 hρ₁0 b1
    set F₀ : ℂ → ℂ := fun z => neckRead 𝒟 𝒟' c c' g x y (w, z) with hF₀
    have hF0' : F₀ 0 = 0 := hF0
    have hq : DifferentiableOn ℂ (dslope F₀ 0) (ball 0 ρ₁) :=
      (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self hρ₁0))).2 hF1
    have hq1 : ∀ z : ℂ, z ≠ 0 → dslope F₀ 0 z = F₀ z / z := fun z hz => by
      rw [dslope_of_ne _ hz, slope_def_field, hF0', sub_zero, sub_zero]
    refine ⟨by rw [hc0', hc0, zero_mul], fun z hz _ => ⟨(b1 z (hz.trans hρρ)).1, (b1 z (hz.trans hρρ)).2, ?_⟩⟩
    by_cases hz0 : z = 0
    · rw [hz0, zero_mul]; exact hF0
    have key := laurent_split_zero (by positivity) hρρ₀ hρρ hq (fun z hz => by
      by_cases hz0 : z = 0
      · rw [hz0, dslope_same]; exact hF3
      · rw [hq1 z hz0]; exact div_ne_zero (hF2 z hz hz0) hz0) Lpc (fun z hz => by
        rw [(a1 z hz).2, hq1 z (norm_pos_iff.1 ((by positivity : 0 < ρ₁ / 4).trans hz.1))]) hz
    rw [hq1 z hz0, div_eq_iff hz0] at key
    rw [hc0, zero_div]
    change F₀ z = _
    rw [key, mul_comm]
    congr 2
    change Cp (w, z) = Cp (w, 0) + (Cp (w, z) - Cp (w, 0) - (Cm (w, 0) - Cm (w, 0)))
    ring
  · -- the nodal pair is glued
    have hc0' : (c' w).at' y ≠ 0 := fun h => hc0 (a5.2 h)
    have b1 : ∀ z ∈ ann (‖(c w).at' x‖ / ρ₁) ρ₁, ‖z‖ < 1 ∧ 𝒟.pt x z ∈ 𝒟.dom (c w) ∧
        g w (𝒟.proj (c w) (𝒟.pt x z)) ∈ (𝒟'.annulusChart (c' w) y).source := fun z hz =>
      ⟨hz.2.trans hρ₁1, a3 z hz.2 fun _ => hz.1⟩
    have hcp : 0 < ‖(c w).at' x‖ := norm_pos_iff.2 hc0
    have hz0 : ∀ z ∈ ann (‖(c w).at' x‖ / ρ₁) ρ₁, z ≠ 0 := fun z hz =>
      norm_pos_iff.1 ((div_pos hcp hρ₁0).trans hz.1)
    have b2 : ∀ z ∈ ann (‖(c w).at' x‖ / ρ₁) ρ₁, neckRead 𝒟 𝒟' c c' g x y (w, z) ≠ 0 := fun z hz h => by
      have := annulusChart_mul hc0' (b1 z hz).2.2
      rw [show 𝒟'.annulusChart (c' w) y (g w (𝒟.proj (c w) (𝒟.pt x z))) = 0 from h, zero_mul] at this
      exact hc0' this.symm
    have b3 : ∀ ζ ∈ ann (ρ₁ / 4) ρ₁, neckRead 𝒟 𝒟' c c' g x y (w, (c w).at' x / ζ) *
        neckRead 𝒟 𝒟' c c' g (partner x) (partner y) (w, ζ) = (c' w).at' y := fun ζ hζ => by
      have hζ0 : 0 < ‖ζ‖ := (by positivity : 0 < ρ₁ / 4).trans hζ.1
      have d1 : (c w).at' x / ζ ∈ ann (‖(c w).at' x‖ / ρ₁) ρ₁ := by
        simp only [ann, mem_ofPred_eq, norm_div]
        refine ⟨div_lt_div_of_pos_left hcp hζ0 hζ.2, ?_⟩
        rw [div_lt_iff₀ hζ0]; have := hζ.1; nlinarith
      have d2 := relAt_pt (𝒟 := 𝒟) (c := c w) (x := x) hc0 (b1 _ d1).1 (hζ.2.trans hρ₁1)
        (div_mul_cancel₀ _ (norm_pos_iff.1 hζ0))
      have d3 := annulusChart_mul hc0' (b1 _ d1).2.2
      rw [← d3]
      simp only [neckRead]
      rw [d2.proj_eq]
    obtain ⟨e1, e2⟩ := laurent_split (by positivity) hρρ₀ hρρ hc0 a4
      (q := fun z => neckRead 𝒟 𝒟' c c' g x y (w, z) / z) (Lp := fun ξ => Lp (w, ξ)) (Lm := fun ξ => Lm (w, ξ))
      (K := (c' w).at' y / (c w).at' x) (fun z hz => ((differentiableAt_neckRead a6 (isOpen_ann _ _) b1 hz).div
        differentiableAt_id (hz0 z hz)).differentiableWithinAt) (fun z hz => div_ne_zero (b2 z hz) (hz0 z hz))
      Lpc Lmc (fun z hz => (a1 z hz).2) (fun ζ hζ => by
        have hζ0 : ζ ≠ 0 := norm_pos_iff.1 ((by positivity : 0 < ρ₁ / 4).trans hζ.1)
        rw [(a2 ζ hζ).2, ← b3 ζ hζ]; field_simp)
    refine ⟨?_, fun z hz hz' => ?_⟩
    · rw [div_eq_iff hc0] at e1; rw [e1, mul_comm]
    · have hz2 : z ∈ ann (‖(c w).at' x‖ / ρ) ρ := ⟨hz' hc0, hz⟩
      have hz1 : z ∈ ann (‖(c w).at' x‖ / ρ₁) ρ₁ :=
        ⟨(div_lt_div_of_pos_left hcp hρ0 hρρ).trans hz2.1, hz.trans hρρ⟩
      refine ⟨(b1 z hz1).2.1, (b1 z hz1).2.2, ?_⟩
      have e3 := e2 z hz2
      rw [div_eq_iff (hz0 z hz1)] at e3
      rw [e3, mul_comm]
      congr 2
      change Cp (w, z) - Cm (w, (c w).at' x / z) + Cm (w, 0) =
        Cp (w, 0) + (Cp (w, z) - Cp (w, 0) - (Cm (w, (c w).at' x / z) - Cm (w, 0)))
      ring

end Read

end SFT
