import GWMemoir.P1UnA6

/-!
# The existence of dipole potentials

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.2 (p. 3).

Dirichlet's principle gives smooth functions `f_n` on `S` with `D(f_n, g) → ℓ(g)` for all smooth
`g`, a Cauchy sequence for the Dirichlet form; `ℓ` is the functional of the dipole.  By the Poincaré
inequality `f_n - c(f_n)` converges in `L²` near each point of the component `C` of `p`.  By Weyl's
lemma the limit of `f_n - c(f_n) + H`, `H = χ Re(c/z)`, is harmonic near each point of `C \ {p}`,
and the limit of `f_n - c(f_n)` is harmonic near `p`.  The limits agree where two of them are
defined, so they give one function on `C \ {p}`.

* **`p1ua_local`**: the limit near a point is harmonic.
* **`p1ua_main`**: `P1uaMain`, the existence theorem for dipoles.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory InnerProductSpace
open Complex (I)

noncomputable section

namespace GWMemoir

variable {m : ℕ} {X : NodalSurface m}

/-! ## 1. The limit near a point -/

/-- A harmonic function in a chart is harmonic on `S`. -/
lemma p1ua_harm_of_chart {ψ : OpenPartialHomeomorph X.S ℂ} (hψ : P1soHolChart X ψ) {y : X.S}
    (hy : y ∈ ψ.source) {g : ℂ → ℝ} {r : ℝ} (hr : 0 < r) (hg : HarmonicOnNhd g (ball (ψ y) r)) :
    P1uaHarmAt X (fun x => g (ψ x)) y := by
  obtain ⟨F, hF, hFg⟩ := hg.exists_analyticOnNhd_ball_re_eq
  refine ⟨fun x => F (ψ x), ⟨ψ, hψ, hy, (hF _ (mem_ball_self hr)).congr ?_⟩, ?_⟩
  · filter_upwards [ψ.open_target.mem_nhds (ψ.map_source hy)] with z hz
    rw [ψ.right_inv hz]
  · filter_upwards [(ψ.continuousAt hy).preimage_mem_nhds (ball_mem_nhds _ hr)] with x hx
    exact (hFg hx).symm

/-- **The limit near a point.**  Let `f_n` be a Cauchy sequence for the Dirichlet form, and `H` a
function which is smooth on an open set `O` in a chart, such that
`D(f_n, g) → -∫ dH ∧ *dg` for the smooth functions `g` with support in `O`.  Then
`f_n - c(f_n) + H` converges in `L²` near the points of `O` to harmonic functions. -/
theorem p1ua_local {A : P1uaAt X} {c : P1uaV X → ℝ} (hcs : ∀ f g, c (f - g) = c f - c g)
    {f : ℕ → P1uaV X}
    (hf : ∀ n k : ℕ, A.D (f n - f k) (f n - f k) ≤ 2 / (n + 1) + 2 / (k + 1)) {y : X.S}
    (hy : P1uaGood A c y) {ψ : OpenPartialHomeomorph X.S ℂ} (hψ : P1soHolChart X ψ) {O : Set X.S}
    (hO : IsOpen O) (hyO : y ∈ O) (hOψ : O ⊆ ψ.source) {H : X.S → ℝ}
    (hH : ∀ x ∈ O, P1uaSm X H x)
    (hw : ∀ g : P1uaV X, tsupport g ⊆ O → Tendsto (fun n => A.D (f n) g) atTop
      (𝓝 (-∫ z in ψ.target, p1uaG (p1uaRd ψ H) (p1uaRd ψ g) z))) :
    ∃ U, P1uaHarmAt X U y ∧ P1uaL2 (fun n x => f n x - c (f n) + H x) U y := by
  have hyψ := hOψ hyO
  obtain ⟨t, ht, hQt, hQO, K, hK⟩ := hy.read hψ hyψ ((p1ua_ov_open ψ hO).mem_nhds
    (show ψ y ∈ p1uaOv ψ O from ⟨ψ.map_source hyψ, by
      rw [mem_preimage, ψ.left_inv hyψ]; exact hyO⟩))
  set Q := p1uaSq (ψ y) t with hQ
  have hQc : IsCompact Q := p1ua_sq_compact _ _
  have hQm : MeasurableSet Q := p1ua_sq_measurable _ _
  set g : ℕ → ℂ → ℝ := fun n z => p1uaRd ψ (f n) z - c (f n) with hg
  have hgs : ∀ n, ContDiffOn ℝ ∞ (g n) ψ.target := fun n =>
    (p1ua_rd_contDiffOn hψ fun x _ => (f n).sm x).sub contDiffOn_const
  have hgc : ∀ n, ContinuousOn (g n) Q := fun n => (hgs n).continuousOn.mono hQt
  have hHs : ∀ z ∈ p1uaOv ψ O, ContDiffAt ℝ ∞ (p1uaRd ψ H) z := fun z hz =>
    p1ua_rd_smooth hψ hz.1 (hH _ hz.2)
  have hHc : ContinuousOn (p1uaRd ψ H) Q := fun z hz =>
    (hHs z (hQO hz)).continuousAt.continuousWithinAt
  -- the limit
  obtain ⟨v, hv, hvl⟩ := p1ua_L2_lim (K := |K|) hQc hgc fun n k => by
    have h1 := hK (f n - f k)
    have e : (fun z => (p1uaRd ψ (f n - f k : P1uaV X) z - c (f n - f k)) ^ 2) =
        fun z => (g n z - g k z) ^ 2 := by
      funext z
      rw [hcs]
      simp only [hg, p1uaRd, ContMDiffMap.coe_sub, Pi.sub_apply]
      ring
    rw [e] at h1
    have h2 := A.D_nonneg (f n - f k)
    calc _ ≤ K * A.D (f n - f k) (f n - f k) := h1
      _ ≤ |K| * A.D (f n - f k) (f n - f k) := mul_le_mul_of_nonneg_right (le_abs_self K) h2
      _ ≤ _ := mul_le_mul_of_nonneg_left (hf n k) (abs_nonneg K)
  -- the limit is weakly harmonic
  set F : ℂ → ℝ := Q.indicator fun z => v z + p1uaRd ψ H z with hF
  have hvi : IntegrableOn v Q := by
    have : IsFiniteMeasure (volume.restrict Q) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hQc.measure_lt_top⟩
    exact hv.integrable (by norm_num)
  have hFi : Integrable F := by
    rw [hF, integrable_indicator_iff hQm]
    exact hvi.add (hHc.integrableOn_compact hQc)
  have hweak : ∀ θ : ℂ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ ball (ψ y) t →
      ∫ z, F z * p1uaLap θ z = 0 := by
    intro θ hθ hθc hθt
    have hθQ : tsupport θ ⊆ Q := hθt.trans (ball_subset_closedBall.trans (p1ua_ball_sub_sq _ _))
    have hθT : tsupport θ ⊆ ψ.target := hθQ.trans hQt
    let G : P1uaV X := ⟨p1uaPull ψ θ, fun x => p1ua_pull_sm hθc hθT hψ fun _ => hθ.contDiffAt⟩
    have hGO : tsupport G ⊆ O := (p1ua_pull_tsupport hθc hθT).trans (by
      rintro _ ⟨z, hz, rfl⟩; exact (hQO (hθQ hz)).2)
    have hGr : ∀ z ∈ ψ.target, p1uaRd ψ G =ᶠ[𝓝 z] θ := fun z hz => by
      filter_upwards [ψ.open_target.mem_nhds hz] with u hu using p1ua_rd_pull hu
    have hLc := p1ua_continuous_lap hθ
    have hL0 : ∀ z ∉ Q, p1uaLap θ z = 0 := fun z hz => by
      have h0 : ∀ v, z ∉ tsupport fun w => fderiv ℝ θ w v := fun v h =>
        hz (hθQ (p1ua_tsupport_d v h))
      rw [p1uaLap, p1ua_d_zero (h0 1), p1ua_d_zero (h0 I), add_zero]
    -- Green's formula on `Q` and on the chart
    have green : ∀ a : ℂ → ℝ, (∀ z ∈ tsupport θ, ContDiffAt ℝ ∞ a z) →
        ∫ z in Q, a z * p1uaLap θ z = -∫ z in ψ.target, p1uaG a (p1uaRd ψ G) z := fun a ha => by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [hL0 z hz, mul_zero],
        p1ua_green hθ hθc ha]
      congr 1
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ψ.target) fun z hz => by
        rw [p1uaG, p1ua_d_zero fun h => hz (hθT h), p1ua_d_zero fun h => hz (hθT h)]; ring]
      refine setIntegral_congr_fun ψ.open_target.measurableSet fun z hz => ?_
      rw [p1uaG, p1uaG, (hGr z hz).fderiv_eq]
    have h1 : ∀ n, ∫ z in Q, g n z * p1uaLap θ z = -A.D (f n) G := fun n => by
      rw [green _ fun z hz => (hgs n).contDiffAt (ψ.open_target.mem_nhds (hθT hz)),
        A.D_local hψ (f n) G (hGO.trans hOψ)]
      congr 1
      refine setIntegral_congr_fun ψ.open_target.measurableSet fun z _ => ?_
      have e : fderiv ℝ (g n) z = fderiv ℝ (p1uaRd ψ (f n)) z := fderiv_sub_const _
      rw [p1uaG, p1uaG, e]
    have h2 := p1ua_L2_test hQc hgc hv hvl hLc.continuousOn
    have h3 : Tendsto (fun n => ∫ z in Q, g n z * p1uaLap θ z) atTop
        (𝓝 (∫ z in ψ.target, p1uaG (p1uaRd ψ H) (p1uaRd ψ G) z)) := by
      simp only [h1]
      simpa using (hw G hGO).neg
    have h4 := tendsto_nhds_unique h2 h3
    have h5 := green (p1uaRd ψ H) fun z hz => hHs z (hQO (hθQ hz))
    have e : (fun z => F z * p1uaLap θ z) =
        Q.indicator fun z => v z * p1uaLap θ z + p1uaRd ψ H z * p1uaLap θ z := by
      funext z
      by_cases hz : z ∈ Q
      · rw [hF, indicator_of_mem hz, indicator_of_mem hz]; ring
      · rw [hF, indicator_of_notMem hz, indicator_of_notMem hz, zero_mul]
    have i1 : IntegrableOn (fun z => v z * p1uaLap θ z) Q :=
      hvi.mul_continuousOn hLc.continuousOn hQc
    have i2 : IntegrableOn (fun z => p1uaRd ψ H z * p1uaLap θ z) Q :=
      (hHc.mul hLc.continuousOn).integrableOn_compact hQc
    rw [e, integral_indicator hQm, integral_add i1 i2, h4, h5]
    ring
  obtain ⟨u, hus, huh, hua⟩ := p1ua_weyl hFi hweak (a := ψ y) (r := t / 4) (by positivity)
    (closedBall_subset_ball (by linarith))
  refine ⟨fun x => u (ψ x), p1ua_harm_of_chart hψ hyψ (by positivity) huh, ?_⟩
  -- the convergence
  obtain ⟨s, hs, hsb⟩ := p1ua_exists_sq (ball_mem_nhds (ψ y) (show 0 < t / 4 by positivity))
  have hsQ : p1uaSq (ψ y) s ⊆ Q := (hsb.trans (ball_subset_ball (by linarith))).trans
    (ball_subset_closedBall.trans (p1ua_ball_sub_sq _ _))
  have hur : ∀ z ∈ p1uaSq (ψ y) s, p1uaRd ψ (fun x => u (ψ x)) z = u z := fun z hz => by
    simp only [p1uaRd]; rw [ψ.right_inv (hQt (hsQ hz))]
  refine ⟨ψ, hψ, hyψ, s, hs, hsQ.trans hQt,
    hus.continuous.continuousOn.congr hur, fun n => ((hgc n).add hHc).mono hsQ, ?_⟩
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) hvl
  have hsm := p1ua_sq_measurable (ψ y) s
  have hi : IntegrableOn (fun z => (g n z - v z) ^ 2) Q :=
    ((p1ua_memLp hQc (hgc n)).sub hv).integrable_sq
  calc ∫ z in p1uaSq (ψ y) s, (p1uaRd ψ (fun x => f n x - c (f n) + H x) z -
        p1uaRd ψ (fun x => u (ψ x)) z) ^ 2
      = ∫ z in p1uaSq (ψ y) s, (g n z - v z) ^ 2 := by
        refine setIntegral_congr_ae hsm ?_
        filter_upwards [hua] with z hz hzs
        rw [hur z hzs, ← hz (hsb hzs), hF, indicator_of_mem (hsQ hzs)]
        simp only [hg, p1uaRd]
        ring
    _ ≤ ∫ z in Q, (g n z - v z) ^ 2 :=
        setIntegral_mono_set hi (Eventually.of_forall fun _ => sq_nonneg _) hsQ.eventuallyLE

/-! ## 2. The existence theorem -/

/-- **The existence of the potential of a dipole.** -/
theorem P1uaDip.exists_pot (d : P1uaDip X) : ∃ u, P1uaPot X d.p d.φ d.c u := by
  classical
  obtain ⟨A⟩ := p1ua_exists_at X
  obtain ⟨f, hf, hfl⟩ := p1ua_riesz A.D A.D_comm d.ell (d.ell_le A)
  obtain ⟨c, hcs, hgood⟩ := p1ua_exists_mean A d.p
  set C := connectedComponent d.p with hC
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  have hCo : IsOpen C := isOpen_connectedComponent
  set h : ℕ → X.S → ℝ := fun n x => f n x - c (f n) + d.H x with hh
  -- the limits off `p`
  have hoff : ∀ y ∈ C, y ≠ d.p → ∃ U, P1uaHarmAt X U y ∧ P1uaL2 h U y := fun y hy hyp => by
    obtain ⟨ψ, hψ, hyψ, -⟩ := p1so_exists_holChart X y
    refine p1ua_local hcs hf (hgood y hy) hψ (O := ψ.source ∩ {d.p}ᶜ)
      (ψ.open_source.inter isOpen_compl_singleton) ⟨hyψ, hyp⟩ inter_subset_left
      (fun x hx => d.H_smooth hx.2) fun g hg => ?_
    rw [← d.ell_off hψ g (hg.trans inter_subset_left) fun h' => (hg h').2 rfl]
    exact hfl g
  -- the limit at `p`
  obtain ⟨V, ⟨G, hG, hVG⟩, hV⟩ : ∃ V, P1uaHarmAt X V d.p ∧
      P1uaL2 (fun n x => f n x - c (f n) + 0) V d.p := by
    refine p1ua_local hcs hf (hgood _ mem_connectedComponent) d.hol
      (O := d.φ.source ∩ d.φ ⁻¹' ball 0 d.R) (H := fun _ => 0)
      (d.φ.isOpen_inter_preimage isOpen_ball)
      ⟨d.mem, by rw [mem_preimage, d.zero]; exact mem_ball_self d.pos⟩ inter_subset_left
      (fun x _ => contMDiffAt_const) fun g hg => ?_
    have h0 : ∫ z in d.φ.target, p1uaG (p1uaRd d.φ fun _ => 0) (p1uaRd d.φ g) z = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun z hz =>
        p1ua_G_zero hz (Or.inl EventuallyEq.rfl)
    rw [h0, neg_zero, ← d.ell_near g fun x hx => hg hx]
    exact hfl g
  choose! U hUh hUl using hoff
  have huniq : ∀ y ∈ C, y ≠ d.p → ∀ W, P1uaL2 h W y → U y y = W y := fun y hy hyp W hW =>
    (hUl y hy hyp).unique hW
  have hne : ∀ {y}, y ≠ d.p → ∀ᶠ z in 𝓝 y, z ≠ d.p := fun hy =>
    isOpen_compl_singleton.mem_nhds hy
  refine ⟨fun y => U y y, fun y hy hyp => ?_, G, hG, ?_⟩
  · obtain ⟨F, hF, hFe⟩ := hUh y hy hyp
    refine ⟨F, hF, ?_⟩
    filter_upwards [hFe, hCo.mem_nhds hy, hne hyp, (hUl y hy hyp).eventually] with z h1 h2 h3 h4
    rw [huniq z h2 h3 _ h4, h1]
  · filter_upwards [mem_nhdsWithin_of_mem_nhds hVG,
      mem_nhdsWithin_of_mem_nhds (hCo.mem_nhds mem_connectedComponent), self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds hV.eventually, mem_nhdsWithin_of_mem_nhds d.H_near]
      with z h1 h2 h3 h4 h5
    have h6 := h4.add_right (H := d.H) (by
      filter_upwards [hne h3] with w hw using (d.H_smooth hw).continuousAt)
    simp only [add_zero] at h6
    rw [huniq z h2 h3 _ h6, h1, h5, Complex.add_re, add_comm]

/-- **The existence theorem for dipoles.** -/
theorem p1ua_main : P1uaMain := by
  intro m X p φ hφ hp h0 c
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (φ.open_target.mem_nhds (φ.map_source hp))
  rw [h0] at h
  let d : P1uaDip X := ⟨p, φ, hφ, hp, h0, c, r / 2, by positivity, by
    rwa [mul_div_cancel₀ _ two_ne_zero]⟩
  exact d.exists_pot

end GWMemoir
