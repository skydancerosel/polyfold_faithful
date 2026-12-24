import GWMemoir.General.HomologyClass
import SFT.Building.AreaLocal

/-!
# Stokes' theorem for maps with periodic ends

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §3.1: the integral `∫_C u*ω` for `u` asymptotic to periodic
orbits. The target is a vector space `V`, in which `Q` is embedded; a map `g : S → V` need not have a limit at a puncture.

* `PolarEnd X g K x`: near `x`, off `x`, the map `g` is `C¹`, it accumulates at `x` on `K` only, and satisfies `PolBd` in a
  holomorphic coordinate: `∂_s g` decays, `∂_t g` is bounded.
* `norm_lam_le`: for a `1`-form `λ` which vanishes at the points of `K`, `|λ(g)|` decays.
* **`stokes_ends`**: if `ω = dλ` on `V`, `λ = 0` at the points of `K`, and `g` is `C¹` off a finite set with ends `PolarEnd` in
  `K`, then `g*ω` is integrable and `∫_S g*ω = 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

variable {m : ℕ} {X : NodalSurface m} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ## 1. The coordinates at a point -/

/-- The chart at `x` and a holomorphic coordinate `φ` at `x`: the bounds needed for densities. -/
theorem exists_chart_bounds {φ : OpenPartialHomeomorph X.S ℂ} (hφ : P1soHolChart X φ) {x : X.S} (hx : x ∈ φ.source)
    (h0 : φ x = 0) : ∃ C : ℝ, 1 ≤ C ∧ Tendsto (fun y => φ (X.areaPt x y)) (𝓝[≠] (extChartAt 𝓘(ℝ, E2) x x)) (𝓝[≠] 0) ∧
      ∀ᶠ y in 𝓝[≠] (extChartAt 𝓘(ℝ, E2) x x), y ∈ (extChartAt 𝓘(ℝ, E2) x).target ∧ X.areaPt x y ∈ φ.source ∧
        ‖y - extChartAt 𝓘(ℝ, E2) x x‖ ≤ C * ‖φ (X.areaPt x y)‖ ∧
        ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (g : X.S → F) (B : F →L[ℝ] F →L[ℝ] ℝ), (∀ a, B a a = 0) →
          ContDiffAt ℝ 1 (fun w => g (φ.symm w)) (φ (X.areaPt x y)) →
          |B (fderiv ℝ (g ∘ X.areaPt x) y (areaE 0)) (fderiv ℝ (g ∘ X.areaPt x) y (areaE 1))| ≤
            C * |B (fderiv ℝ (fun w => g (φ.symm w)) (φ (X.areaPt x y)) 1)
              (fderiv ℝ (fun w => g (φ.symm w)) (φ (X.areaPt x y)) Complex.I)| := by
  set y₀ := extChartAt 𝓘(ℝ, E2) x x with hy₀
  have h0t : (0 : ℂ) ∈ φ.target := by rw [← h0]; exact φ.map_source hx
  have hs0 : φ.symm 0 = x := by rw [← h0]; exact φ.left_inv hx
  have hy₀t : y₀ ∈ (extChartAt 𝓘(ℝ, E2) x).target := mem_extChartAt_target x
  have hpt : X.areaPt x y₀ = x := extChartAt_to_inv x
  set τ : E2 → ℂ := φ ∘ X.areaPt x with hτ
  have hτ1 : ContDiffAt ℝ 1 τ y₀ := NodalSurface.contDiffAt_comp_areaPt hy₀t (by
    rw [hpt]; exact (hφ.smooth x hx).of_le (by simp))
  have hτ0 : τ y₀ = 0 := by simp only [hτ, comp_apply, hpt, h0]
  set L := ‖fderiv ℝ τ y₀‖ + 1 with hL
  have hL0 : 0 < L := by positivity
  have hLe : ∀ᶠ y in 𝓝 y₀, ‖fderiv ℝ τ y‖ ≤ L :=
    ((hτ1.fderiv_right (m := 0) (by simp)).continuousAt.norm.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le
  set s : ℂ → E2 := fun w => extChartAt 𝓘(ℝ, E2) x (φ.symm w) with hs
  have hs1 : ContDiffAt ℝ 1 s 0 := by
    refine contMDiffAt_iff_contDiffAt.1 ((ContMDiffAt.comp (0 : ℂ) ?_ (hφ.smooth_symm 0 h0t)).of_le (by simp))
    rw [hs0]; exact contMDiffAt_extChartAt
  obtain ⟨K, t, ht, hKt⟩ := hs1.exists_lipschitzOnWith
  have hsrc : ∀ᶠ y in 𝓝 y₀, X.areaPt x y ∈ φ.source :=
    (NodalSurface.continuousAt_areaPt hy₀t).preimage_mem_nhds (by rw [hpt]; exact φ.open_source.mem_nhds hx)
  have hτc : Tendsto τ (𝓝 y₀) (𝓝 0) := by have := hτ1.continuousAt.tendsto; rwa [hτ0] at this
  have hst : ∀ᶠ y in 𝓝 y₀, s (τ y) = y := by
    filter_upwards [hsrc, extChartAt_target_mem_nhds (I := 𝓘(ℝ, E2)) x] with y hy hyt
    simp only [hs, hτ, comp_apply, φ.left_inv hy]
    exact NodalSurface.extChartAt_areaPt hyt
  set C : ℝ := max ((K : ℝ) + 1) (2 * L ^ 2) with hC
  have hK0 : ∀ᶠ y in 𝓝 y₀, ‖y - y₀‖ ≤ C * ‖τ y‖ := by
    filter_upwards [hst, hτc.eventually ht] with y h1 h2
    have h3 := hKt.dist_le_mul _ h2 _ (mem_of_mem_nhds ht)
    rw [h1, show s 0 = y₀ by simp only [hs, hs0]; rfl, dist_eq_norm, dist_zero_right] at h3
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact le_trans (by linarith) (le_max_left _ _)
  have hne : ∀ᶠ y in 𝓝[≠] y₀, τ y ≠ 0 := by
    filter_upwards [nhdsWithin_le_nhds hK0, self_mem_nhdsWithin] with y h1 h2 h3
    rw [h3, norm_zero, mul_zero] at h1
    exact h2 (sub_eq_zero.1 (norm_le_zero_iff.1 h1))
  refine ⟨C, le_trans (by linarith [K.coe_nonneg]) (le_max_left _ _),
    tendsto_nhdsWithin_iff.2 ⟨hτc.mono_left nhdsWithin_le_nhds, hne⟩, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hLe, nhdsWithin_le_nhds hK0,
    nhdsWithin_le_nhds (extChartAt_target_mem_nhds (I := 𝓘(ℝ, E2)) x), nhdsWithin_le_nhds hsrc] with y h4 h5 h6 h7
  refine ⟨h6, h7, h5, fun F _ _ g B hB hg => ?_⟩
  set D := fderiv ℝ (fun w => g (φ.symm w)) (τ y) with hD
  set T := fderiv ℝ τ y with hT
  have hτd : DifferentiableAt ℝ τ y := (NodalSurface.contDiffAt_comp_areaPt h6
    ((hφ.smooth _ h7).of_le (by simp))).differentiableAt one_ne_zero
  have hchain : fderiv ℝ (g ∘ X.areaPt x) y = D.comp T := by
    have e : g ∘ X.areaPt x =ᶠ[𝓝 y] (fun w => g (φ.symm w)) ∘ τ := by
      filter_upwards [(NodalSurface.continuousAt_areaPt h6).preimage_mem_nhds (φ.open_source.mem_nhds h7)] with y' hy'
      simp only [hτ, comp_apply, φ.left_inv hy']
    rw [e.fderiv_eq]
    exact fderiv_comp y (hg.differentiableAt one_ne_zero) hτd
  rw [hchain, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, alt_plane hB, abs_mul]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_right _ _)) (abs_nonneg _)
  have hTe : ∀ i, ‖T (areaE i)‖ ≤ L := fun i => by
    have := T.le_opNorm (areaE i)
    rw [NodalSurface.norm_areaE, mul_one] at this
    exact this.trans h4
  have r0 := (Complex.abs_re_le_norm (T (areaE 0))).trans (hTe 0)
  have r1 := (Complex.abs_re_le_norm (T (areaE 1))).trans (hTe 1)
  have i0 := (Complex.abs_im_le_norm (T (areaE 0))).trans (hTe 0)
  have i1 := (Complex.abs_im_le_norm (T (areaE 1))).trans (hTe 1)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  have e1 := mul_le_mul r0 i1 (abs_nonneg _) hL0.le
  have e2 := mul_le_mul i0 r1 (abs_nonneg _) hL0.le
  nlinarith

/-! ## 2. The density of `g*ω` -/

variable {A : AreaPrim V} {g : X.S → V}

theorem areaDens_hpull {x : X.S} {y : E2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) x).target)
    (hg : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, V) g (X.areaPt x y)) : X.areaDens x (X.areaHPull A g) y =
      X.areaSgn x y * A.om (g (X.areaPt x y)) (fderiv ℝ (g ∘ X.areaPt x) y (areaE 0)) (fderiv ℝ (g ∘ X.areaPt x) y (areaE 1)) := by
  rw [← NodalSurface.fderiv_comp_areaPt hy hg, ← NodalSurface.fderiv_comp_areaPt hy hg]
  rfl

theorem continuousAt_areaDens_hpull {x : X.S} {y : E2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) x).target)
    (hg : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V) 1 g (X.areaPt x y)) : ContinuousAt (X.areaDens x (X.areaHPull A g)) y := by
  have hc1 : ContDiffAt ℝ 1 (g ∘ X.areaPt x) y := NodalSurface.contDiffAt_comp_areaPt hy hg
  have hc2 : ContinuousAt (fderiv ℝ (g ∘ X.areaPt x)) y := (hc1.fderiv_right (m := 0) (by simp)).continuousAt
  have hc0 : ContinuousAt (X.areaPt x) y := NodalSurface.continuousAt_areaPt hy
  have hc3 : ContinuousAt (fun y' => A.om (g (X.areaPt x y'))) y :=
    A.cont_om.continuousAt.comp (ContinuousAt.comp (g := g) hg.continuousAt hc0)
  have hc4 : ContinuousAt (X.areaSgn x) y :=
    (NodalSurface.continuousOn_areaSgn x).continuousAt ((isOpen_extChartAt_target x).mem_nhds hy)
  refine (hc4.mul ((hc3.clm_apply (hc2.clm_apply (continuousAt_const (y := areaE 0)))).clm_apply
    (hc2.clm_apply (continuousAt_const (y := areaE 1))))).congr ?_
  filter_upwards [(isOpen_extChartAt_target x).mem_nhds hy,
    hc0.eventually ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hg)] with y' e1 e2
  exact (areaDens_hpull e1 (e2.mdifferentiableAt one_ne_zero)).symm

theorem densBd_hpull_of_contMDiffAt {x : X.S} (hg : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V) 1 g x) : DensBd X (X.areaHPull A g) x := by
  set y₀ := extChartAt 𝓘(ℝ, E2) x x with hy₀
  have hy₀t : y₀ ∈ (extChartAt 𝓘(ℝ, E2) x).target := mem_extChartAt_target x
  have hpt : X.areaPt x y₀ = x := extChartAt_to_inv x
  have hc := continuousAt_areaDens_hpull (A := A) hy₀t (hpt.symm ▸ hg)
  refine ⟨1, |X.areaDens x (X.areaHPull A g) y₀| + 1, one_pos, by positivity, nhdsWithin_le_nhds ?_⟩
  have hc0 : ContinuousAt (X.areaPt x) y₀ := NodalSurface.continuousAt_areaPt hy₀t
  have h1 : ∀ᶠ y in 𝓝 y₀, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V) 1 g (X.areaPt x y) := hc0.eventually (by
    rw [hpt]; exact (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hg)
  filter_upwards [h1, extChartAt_target_mem_nhds (I := 𝓘(ℝ, E2)) x, hc.abs.eventually_lt_const (lt_add_one _)] with y a1 a2 a3
  refine ⟨continuousAt_areaDens_hpull a2 a1, ?_⟩
  norm_num
  exact a3.le

/-! ## 3. Ends -/

variable (X) in
/-- Near `x`, off `x`, the map `g` is `C¹`, accumulates at `x` on `K` only, and has the bounds `PolBd` in a holomorphic
coordinate. -/
def PolarEnd (g : X.S → V) (K : Set V) (x : X.S) : Prop :=
  ∃ φ : OpenPartialHomeomorph X.S ℂ, P1soHolChart X φ ∧ x ∈ φ.source ∧ φ x = 0 ∧
    (∀ᶠ y in 𝓝[≠] x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V) 1 g y) ∧ (∀ U, IsOpen U → K ⊆ U → ∀ᶠ y in 𝓝[≠] x, g y ∈ U) ∧
    PolBd fun w => g (φ.symm w)

theorem tendsto_symm_punct {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S} (hx : x ∈ φ.source) (h0 : φ x = 0) :
    Tendsto φ.symm (𝓝[≠] 0) (𝓝[≠] x) := by
  have h0t : (0 : ℂ) ∈ φ.target := by rw [← h0]; exact φ.map_source hx
  have hs0 : φ.symm 0 = x := by rw [← h0]; exact φ.left_inv hx
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := (φ.continuousAt_symm h0t).tendsto
    rw [hs0] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (φ.open_target.mem_nhds h0t)] with w hw hwt h
    refine hw ?_
    have h' : φ.symm w = x := h
    rw [mem_singleton_iff, ← φ.right_inv hwt, h', h0]

/-- **`|λ(g)|` decays** if `λ` vanishes at the points on which `g` accumulates. -/
theorem norm_lam_le {f : ℂ → V} (hf : PolBd f) {K : Set V} (hK : IsCompact K) (hKf : ∀ U, IsOpen U → K ⊆ U → ∀ᶠ w in 𝓝[≠] 0, f w ∈ U)
    (h0 : ∀ v ∈ K, A.lam v = 0) : ∃ γ C : ℝ, 0 < γ ∧ γ ≤ 1 ∧ 0 ≤ C ∧ ∀ᶠ w in 𝓝[≠] (0 : ℂ), ContDiffAt ℝ 1 f w ∧
      ‖A.lam (f w)‖ ≤ C * ‖w‖ ^ γ ∧ ‖A.om (f w)‖ ≤ C ∧ ‖fderiv ℝ f w w‖ ≤ C * ‖w‖ ^ γ ∧ ‖fderiv ℝ f w (Complex.I * w)‖ ≤ C := by
  obtain ⟨γ, C, hγ, hγ1, hC, h⟩ := hf.le_one
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn A.cont_lam'.continuousOn
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn A.cont_om.continuousOn
  set M := max (max M₁ M₂) 0 + 1 with hM
  have hM0 : 0 < M := by positivity
  have hU1 := hKf {v | ‖A.lam' v‖ < M} (isOpen_lt A.cont_lam'.norm continuous_const) fun v hv =>
    ((hM₁ v hv).trans ((le_max_left _ _).trans (le_max_left _ _))).trans_lt (lt_add_one _)
  have hU2 := hKf {v | ‖A.om v‖ < M} (isOpen_lt A.cont_om.norm continuous_const) fun v hv =>
    ((hM₂ v hv).trans ((le_max_right _ _).trans (le_max_left _ _))).trans_lt (lt_add_one _)
  have hlc : Continuous A.lam := continuous_iff_continuousAt.2 fun p => (A.hasDeriv p).continuousAt
  -- a ball on which the bounds hold
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 (h.and (hU1.and hU2)))
  refine ⟨γ, max (M * C / γ) (max M C), hγ, hγ1, le_max_of_le_right (le_max_of_le_right hC), ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hr)] with w hw hwr
  have hw0 : w ≠ 0 := hw
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  obtain ⟨⟨a1, a2, a3⟩, -, a5⟩ := hb w hwr hw
  have hle : ∀ {c d : ℝ}, c ≤ d → c * ‖w‖ ^ γ ≤ d * ‖w‖ ^ γ := fun h => mul_le_mul_of_nonneg_right h (by positivity)
  refine ⟨a1, ?_, (le_of_lt a5).trans ((le_max_left _ _).trans (le_max_right _ _)),
    a2.trans (hle ((le_max_right _ _).trans (le_max_right _ _))), a3.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  refine le_trans ?_ (hle (le_max_left _ _))
  -- the path `σ ↦ g(σ w)`
  have hpath : ∀ σ ∈ Ioc (0 : ℝ) 1, HasDerivAt (fun σ : ℝ => A.lam (f ((σ : ℂ) * w)))
      (A.lam' (f ((σ : ℂ) * w)) (fderiv ℝ f ((σ : ℂ) * w) w)) σ ∧
      ‖A.lam' (f ((σ : ℂ) * w)) (fderiv ℝ f ((σ : ℂ) * w) w)‖ ≤ M * C * ‖w‖ ^ γ * σ ^ (γ - 1) := by
    intro σ hσ
    have hσ0 : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hσ.1.ne'
    have hn : ‖(σ : ℂ) * w‖ = σ * ‖w‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ.1.le]
    have hmem : (σ : ℂ) * w ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff] at hwr ⊢
      rw [hn]
      exact (mul_le_of_le_one_left hwn.le hσ.2).trans_lt hwr
    obtain ⟨⟨b1, b2, -⟩, b4, -⟩ := hb _ hmem (mul_ne_zero hσ0 hw0)
    have hl : HasDerivAt (fun σ : ℝ => (σ : ℂ) * w) w σ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := σ)).mul_const w
    refine ⟨(A.hasDeriv _).comp_hasDerivAt σ ((b1.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt σ hl), ?_⟩
    have e1 : fderiv ℝ f ((σ : ℂ) * w) ((σ : ℂ) * w) = σ • fderiv ℝ f ((σ : ℂ) * w) w := by
      rw [← map_smul]; congr 1
    rw [e1, norm_smul, Real.norm_of_nonneg hσ.1.le, hn, Real.mul_rpow hσ.1.le hwn.le] at b2
    have e2 : ‖fderiv ℝ f ((σ : ℂ) * w) w‖ ≤ C * ‖w‖ ^ γ * σ ^ (γ - 1) := by
      rw [Real.rpow_sub_one hσ.1.ne', ← mul_div_assoc, le_div_iff₀ hσ.1]
      linarith
    calc _ ≤ ‖A.lam' (f ((σ : ℂ) * w))‖ * ‖fderiv ℝ f ((σ : ℂ) * w) w‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * (C * ‖w‖ ^ γ * σ ^ (γ - 1)) := mul_le_mul (le_of_lt b4) e2 (norm_nonneg _) hM0.le
      _ = _ := by ring
  have hstep : ∀ ε ∈ Ioo (0 : ℝ) 1, ‖A.lam (f w) - A.lam (f ((ε : ℂ) * w))‖ ≤ M * C / γ * ‖w‖ ^ γ := by
    intro ε hε
    have hsub : ∀ σ ∈ Icc ε 1, σ ∈ Ioc (0 : ℝ) 1 := fun σ hσ => ⟨hε.1.trans_le hσ.1, hσ.2⟩
    have h1 := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := ε) (b := 1)
      (f := fun σ : ℝ => A.lam (f ((σ : ℂ) * w)) - A.lam (f ((ε : ℂ) * w)))
      (f' := fun σ => A.lam' (f ((σ : ℂ) * w)) (fderiv ℝ f ((σ : ℂ) * w) w))
      (B := fun σ => M * C * ‖w‖ ^ γ * (σ ^ γ / γ)) (B' := fun σ => M * C * ‖w‖ ^ γ * σ ^ (γ - 1))
      (fun σ hσ => ((hpath σ (hsub σ hσ)).1.sub_const _).continuousAt.continuousWithinAt)
      (fun σ hσ => ((hpath σ (hsub σ ⟨hσ.1, hσ.2.le⟩)).1.sub_const _).hasDerivWithinAt)
      (by rw [sub_self, norm_zero]; have := hε.1.le; positivity)
      (fun σ hσ => by
        have := (Real.hasDerivAt_rpow_const (x := σ) (p := γ) (Or.inl (hsub σ hσ).1.ne')).div_const γ
        rw [mul_div_cancel_left₀ _ hγ.ne'] at this
        exact (this.const_mul _).continuousAt.continuousWithinAt)
      (fun σ hσ => by
        have := (Real.hasDerivAt_rpow_const (x := σ) (p := γ) (Or.inl (hsub σ ⟨hσ.1, hσ.2.le⟩).1.ne')).div_const γ
        rw [mul_div_cancel_left₀ _ hγ.ne'] at this
        exact (this.const_mul _).hasDerivWithinAt)
      (fun σ hσ => (hpath σ (hsub σ ⟨hσ.1, hσ.2.le⟩)).2) (x := 1) ⟨hε.2.le, le_rfl⟩
    simp only [Complex.ofReal_one, one_mul, Real.one_rpow] at h1
    refine h1.trans (le_of_eq ?_)
    ring
  have hlim : Tendsto (fun ε : ℝ => A.lam (f ((ε : ℂ) * w))) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro e he
    have h1 := hKf {v | dist (A.lam v) 0 < e} (isOpen_lt (hlc.dist continuous_const) continuous_const) fun v hv => by
      change dist (A.lam v) 0 < e
      rw [h0 v hv, dist_self]; exact he
    have h2 : Tendsto (fun ε : ℝ => (ε : ℂ) * w) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun ε : ℝ => (ε : ℂ) * w := by fun_prop
        have := this.tendsto 0
        simp only [Complex.ofReal_zero, zero_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact mul_ne_zero (Complex.ofReal_ne_zero.2 (ne_of_gt hε)) hw0
    exact h2.eventually h1
  have h3 : Tendsto (fun ε : ℝ => ‖A.lam (f w) - A.lam (f ((ε : ℂ) * w))‖) (𝓝[>] 0) (𝓝 ‖A.lam (f w) - 0‖) :=
    (tendsto_const_nhds.sub hlim).norm
  rw [sub_zero] at h3
  exact le_of_tendsto h3 (by filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε using hstep ε hε)

/-- The primitive `r λ` on `ℝ × V` (as `GWMemoir.General.scaledPrim`, for a normed space). -/
def mulPrim (A : AreaPrim V) : AreaPrim (ℝ × V) where
  lam p := p.1 • (A.lam p.2).comp (ContinuousLinearMap.snd ℝ ℝ V)
  lam' p := (ContinuousLinearMap.fst ℝ ℝ V).smulRight ((A.lam p.2).comp (ContinuousLinearMap.snd ℝ ℝ V)) +
    p.1 • ((ContinuousLinearMap.compL ℝ (ℝ × V) V ℝ).flip (ContinuousLinearMap.snd ℝ ℝ V)).comp
      ((A.lam' p.2).comp (ContinuousLinearMap.snd ℝ ℝ V))
  om p := ((ContinuousLinearMap.fst ℝ ℝ V).smulRight ((A.lam p.2).comp (ContinuousLinearMap.snd ℝ ℝ V)) +
    p.1 • ((ContinuousLinearMap.compL ℝ (ℝ × V) V ℝ).flip (ContinuousLinearMap.snd ℝ ℝ V)).comp
      ((A.lam' p.2).comp (ContinuousLinearMap.snd ℝ ℝ V))) -
    ((ContinuousLinearMap.fst ℝ ℝ V).smulRight ((A.lam p.2).comp (ContinuousLinearMap.snd ℝ ℝ V)) +
    p.1 • ((ContinuousLinearMap.compL ℝ (ℝ × V) V ℝ).flip (ContinuousLinearMap.snd ℝ ℝ V)).comp
      ((A.lam' p.2).comp (ContinuousLinearMap.snd ℝ ℝ V))).flip
  hasDeriv p := by
    have h1 : HasFDerivAt (fun p : ℝ × V => (A.lam p.2).comp (ContinuousLinearMap.snd ℝ ℝ V))
        (((ContinuousLinearMap.compL ℝ (ℝ × V) V ℝ).flip (ContinuousLinearMap.snd ℝ ℝ V)).comp
          ((A.lam' p.2).comp (ContinuousLinearMap.snd ℝ ℝ V))) p :=
      ((ContinuousLinearMap.compL ℝ (ℝ × V) V ℝ).flip
        (ContinuousLinearMap.snd ℝ ℝ V)).hasFDerivAt.comp p ((A.hasDeriv p.2).comp p hasFDerivAt_snd)
    exact (hasFDerivAt_fst.smul h1).congr_fderiv (add_comm _ _)
  cont_lam' := by
    have hl := A.continuous_lam
    have hl' := A.cont_lam'
    fun_prop
  cont_om := by
    have hl := A.continuous_lam
    have hl' := A.cont_lam'
    have hc : Continuous fun p : ℝ × V => (ContinuousLinearMap.fst ℝ ℝ V).smulRight
        ((A.lam p.2).comp (ContinuousLinearMap.snd ℝ ℝ V)) +
      p.1 • ((ContinuousLinearMap.compL ℝ (ℝ × V) V ℝ).flip (ContinuousLinearMap.snd ℝ ℝ V)).comp
        ((A.lam' p.2).comp (ContinuousLinearMap.snd ℝ ℝ V)) := by fun_prop
    exact hc.sub ((ContinuousLinearMap.flipₗᵢ ℝ (ℝ × V) (ℝ × V) ℝ).continuous.comp hc)
  d_lam p a b := by simp

theorem mulPrim_om (A : AreaPrim V) (t : ℝ) (p : V) (r s : ℝ) (a b : V) :
    (mulPrim A).om (t, p) (r, a) (s, b) = r * A.lam p b - s * A.lam p a + t * A.om p a b := by
  rw [← A.d_lam p a b, ← (mulPrim A).d_lam]
  simp [mulPrim]
  ring

/-- The bound for `d(ζ λ(f))`, `ζ` a function with `|Dζ| ≤ N/|w|`. -/
theorem scaled_om_le {f : ℂ → V} {ζ : ℂ → ℝ} {w : ℂ} (hw : w ≠ 0) (hw1 : ‖w‖ ≤ 1) {γ C N : ℝ} (hγ : 0 < γ) (hC : 0 ≤ C)
    (hN : 0 ≤ N) (hζ : ContDiffAt ℝ 1 ζ w) (hζ1 : |ζ w| ≤ 1) (hζN : ‖fderiv ℝ ζ w‖ ≤ N / ‖w‖) (hf : ContDiffAt ℝ 1 f w)
    (h1 : ‖A.lam (f w)‖ ≤ C * ‖w‖ ^ γ) (h2 : ‖A.om (f w)‖ ≤ C) (h3 : ‖fderiv ℝ f w w‖ ≤ C * ‖w‖ ^ γ)
    (h4 : ‖fderiv ℝ f w (Complex.I * w)‖ ≤ C) :
    |(mulPrim A).om (ζ w, f w) (fderiv ℝ (fun w => (ζ w, f w)) w 1) (fderiv ℝ (fun w => (ζ w, f w)) w Complex.I)| ≤
      (2 * N * C ^ 2 + C ^ 3) * ‖w‖ ^ (γ - 2) := by
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  set D := fderiv ℝ (fun w => (ζ w, f w)) w with hD
  have hDe : ∀ z, D z = (fderiv ℝ ζ w z, fderiv ℝ f w z) := fun z => by
    rw [hD, ((hζ.differentiableAt one_ne_zero).hasFDerivAt.prodMk (hf.differentiableAt one_ne_zero).hasFDerivAt).fderiv]
    rfl
  have hB : ∀ a, (mulPrim A).om (ζ w, f w) a a = 0 := fun a => (mulPrim A).om_self _ _
  have e1 := alt_plane hB D w (Complex.I * w)
  have e2 : w.re * (Complex.I * w).im - w.im * (Complex.I * w).re = ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp
  rw [e2, hDe, hDe, mulPrim_om] at e1
  have hpw : ‖w‖ ^ γ ≤ 1 := Real.rpow_le_one hwn.le hw1 hγ.le
  have hpw0 : 0 ≤ ‖w‖ ^ γ := by positivity
  have b1 : |fderiv ℝ ζ w w| ≤ N := by
    refine ((fderiv ℝ ζ w).le_opNorm w).trans ?_
    calc _ ≤ N / ‖w‖ * ‖w‖ := by gcongr
      _ = N := div_mul_cancel₀ _ hwn.ne'
  have b2 : |fderiv ℝ ζ w (Complex.I * w)| ≤ N := by
    refine ((fderiv ℝ ζ w).le_opNorm (Complex.I * w)).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul]
    calc _ ≤ N / ‖w‖ * ‖w‖ := by gcongr
      _ = N := div_mul_cancel₀ _ hwn.ne'
  have b3 : |A.lam (f w) (fderiv ℝ f w (Complex.I * w))| ≤ C ^ 2 * ‖w‖ ^ γ :=
    ((A.lam (f w)).le_opNorm _).trans ((mul_le_mul h1 h4 (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring)))
  have b4 : |A.lam (f w) (fderiv ℝ f w w)| ≤ C ^ 2 * ‖w‖ ^ γ :=
    ((A.lam (f w)).le_opNorm _).trans ((mul_le_mul (h1.trans (mul_le_of_le_one_right hC hpw)) h3 (norm_nonneg _) hC).trans
      (le_of_eq (by ring)))
  have b5 : |A.om (f w) (fderiv ℝ f w w) (fderiv ℝ f w (Complex.I * w))| ≤ C ^ 3 * ‖w‖ ^ γ :=
    ((A.om (f w)).le_opNorm₂ _ _).trans ((mul_le_mul (mul_le_mul h2 h3 (norm_nonneg _) hC) h4 (norm_nonneg _)
      (by positivity)).trans (le_of_eq (by ring)))
  have b6 : ‖w‖ ^ 2 * |(mulPrim A).om (ζ w, f w) (D 1) (D Complex.I)| ≤ (2 * N * C ^ 2 + C ^ 3) * ‖w‖ ^ γ := by
    rw [← abs_of_pos (show (0 : ℝ) < ‖w‖ ^ 2 by positivity), ← abs_mul, ← e1]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_sub _ _) le_rfl).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    have c1 := mul_le_mul b1 b3 (abs_nonneg _) hN
    have c2 := mul_le_mul b2 b4 (abs_nonneg _) hN
    have c3 := mul_le_mul hζ1 b5 (abs_nonneg _) zero_le_one
    linarith
  rw [Real.rpow_sub hwn, Real.rpow_two, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith

/-- The change of the exponent. -/
theorem rpow_transfer {C₀ t d γ : ℝ} (hC : 0 < C₀) (hd : 0 < d) (h : d ≤ C₀ * t) (hγ : γ ≤ 1) :
    t ^ (γ - 2) ≤ C₀ ^ (2 - γ) * d ^ (2 * (γ / 2) - 2) := by
  have e3 : d / C₀ ≤ t := by rw [div_le_iff₀ hC]; linarith
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) e3 (by linarith)).trans (le_of_eq ?_)
  rw [Real.div_rpow hd.le hC.le, show (2 - γ) = -(γ - 2) by ring, Real.rpow_neg hC.le,
    show 2 * (γ / 2) - 2 = γ - 2 by ring]
  field_simp

theorem densBd_hpull_of_end {K : Set V} (hK : IsCompact K) (h0 : ∀ v ∈ K, A.lam v = 0) {x : X.S} (hg : PolarEnd X g K x) :
    DensBd X (X.areaHPull A g) x := by
  obtain ⟨φ, hφ, hx, hφ0, h1, h2, h3⟩ := hg
  obtain ⟨γ, C, hγ, hγ1, hC, h4⟩ := norm_lam_le h3 hK
    (fun U hU hKU => (tendsto_symm_punct hx hφ0).eventually (h2 U hU hKU)) h0
  obtain ⟨C₀, hC₀, hτ, h5⟩ := exists_chart_bounds hφ hx hφ0
  have hC₀' : 0 < C₀ := by linarith
  refine ⟨γ / 2, C₀ * (C ^ 3 * C₀ ^ (2 - γ)), by positivity, by positivity, ?_⟩
  filter_upwards [h5, hτ.eventually h4, hτ.eventually ((tendsto_symm_punct hx hφ0).eventually h1),
    hτ.eventually self_mem_nhdsWithin, self_mem_nhdsWithin] with y a1 a2 a3 a4 a5
  obtain ⟨b1, b2, b3, b4⟩ := a1
  rw [φ.left_inv b2] at a3
  refine ⟨continuousAt_areaDens_hpull b1 a3, ?_⟩
  rw [areaDens_hpull b1 (a3.mdifferentiableAt one_ne_zero), abs_mul]
  have hom : ∀ a, A.om (g (X.areaPt x y)) a a = 0 := fun a => A.om_self _ _
  have hw : φ (X.areaPt x y) ≠ 0 := a4
  have hy : 0 < ‖y - extChartAt 𝓘(ℝ, E2) x x‖ := norm_pos_iff.2 (sub_ne_zero.2 a5)
  have c1 := b4 V g (A.om (g (X.areaPt x y))) hom a2.1
  have c2 : |A.om (g (X.areaPt x y)) (fderiv ℝ (fun w => g (φ.symm w)) (φ (X.areaPt x y)) 1)
      (fderiv ℝ (fun w => g (φ.symm w)) (φ (X.areaPt x y)) Complex.I)| ≤ C ^ 3 * ‖φ (X.areaPt x y)‖ ^ (γ - 2) := by
    have h6 := a2.2.2.1
    rw [φ.left_inv b2] at h6
    refine (alt_le hom h6 _ hw a2.2.2.2.1 a2.2.2.2.2).trans (le_of_eq ?_)
    rw [Real.rpow_sub (norm_pos_iff.2 hw), Real.rpow_two]; ring
  calc _ ≤ 1 * (C₀ * (C ^ 3 * (C₀ ^ (2 - γ) * ‖y - extChartAt 𝓘(ℝ, E2) x x‖ ^ (2 * (γ / 2) - 2)))) := by
        refine mul_le_mul (NodalSurface.abs_areaSgn_le x y) (c1.trans ?_) (abs_nonneg _) zero_le_one
        refine mul_le_mul_of_nonneg_left (c2.trans ?_) hC₀'.le
        exact mul_le_mul_of_nonneg_left (rpow_transfer hC₀' hy b3 hγ1) (by positivity)
    _ = _ := by ring

/-! ## 4. Cut-off functions at a puncture -/

/-- Cut-off functions `χ_r = b(φ/r)` with `|Dχ_r| ≤ M/|w|`, `M` independent of `r`. -/
theorem exists_punct_cutoff {φ : OpenPartialHomeomorph X.S ℂ} (hφ : P1soHolChart X φ) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ r > 0, closedBall (0 : ℂ) (2 * r) ⊆ φ.target → ∃ χ : X.S → ℝ, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ ∧
      (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧ (∀ z ∉ φ.symm '' closedBall 0 (2 * r), χ z = 0) ∧
      (∀ z ∈ φ.source, ‖φ z‖ ≤ r → χ z = 1) ∧ ∀ w ∈ φ.target, w ≠ 0 → ContDiffAt ℝ 1 (fun w => χ (φ.symm w)) w ∧
        ‖fderiv ℝ (fun w => χ (φ.symm w)) w‖ ≤ M / ‖w‖ := by
  classical
  let b : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hb : ContDiff ℝ ∞ b := b.contDiff
  obtain ⟨M, hM⟩ := (hb.continuous_fderiv (by simp)).bounded_above_of_compact_support (b.hasCompactSupport.fderiv ℝ)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨2 * M, by positivity, fun r hr ht => ?_⟩
  set ζ : ℂ → ℝ := fun w => b (r⁻¹ • w) with hζ
  have hζs : ContDiff ℝ ∞ ζ := hb.comp (contDiff_const_smul _)
  have hn : ∀ w : ℂ, ‖r⁻¹ • w‖ = ‖w‖ / r := fun w => by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring
  have hζ0 : ∀ w, 2 * r ≤ ‖w‖ → ζ w = 0 := fun w hw => b.zero_of_le_dist (by
    rw [dist_zero_right, hn]; exact (le_div_iff₀ hr).2 hw)
  have hζ1 : ∀ w, ‖w‖ ≤ r → ζ w = 1 := fun w hw => b.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff, hn]; exact (div_le_one hr).2 hw)
  set χ : X.S → ℝ := fun z => if z ∈ φ.source then ζ (φ z) else 0 with hχ
  have hK : IsClosed (φ.symm '' closedBall (0 : ℂ) (2 * r)) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (φ.continuousOn_symm.mono ht)).isClosed
  have hχ0 : ∀ z ∉ φ.symm '' closedBall 0 (2 * r), χ z = 0 := fun z hz => by
    by_cases hs : z ∈ φ.source
    · simp only [hχ, if_pos hs]
      refine hζ0 _ (le_of_lt (not_le.1 fun h => hz ⟨φ z, mem_closedBall_zero_iff.2 h, φ.left_inv hs⟩))
    · simp only [hχ, if_neg hs]
  have hre : ∀ w ∈ φ.target, (fun w => χ (φ.symm w)) =ᶠ[𝓝 w] ζ := fun w hw => by
    filter_upwards [φ.open_target.mem_nhds hw] with w' hw'
    simp only [hχ, if_pos (φ.map_target hw'), φ.right_inv hw']
  refine ⟨χ, fun z => ?_, fun z => ?_, hχ0, fun z hz hzr => ?_, fun w hw hw0 => ?_⟩
  · by_cases hs : z ∈ φ.source
    · refine ((hζs.contMDiff _).comp z (hφ.smooth z hs)).congr_of_eventuallyEq ?_
      filter_upwards [φ.open_source.mem_nhds hs] with z' hz'
      simp only [hχ, if_pos hz', comp_apply]
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have hz : z ∉ φ.symm '' closedBall 0 (2 * r) := fun ⟨w, hw, h⟩ => hs (h ▸ φ.map_target (ht hw))
      filter_upwards [hK.isOpen_compl.mem_nhds hz] with z' hz' using hχ0 z' hz'
  · by_cases hs : z ∈ φ.source
    · simp only [hχ, if_pos hs]; exact ⟨b.nonneg, b.le_one⟩
    · simp only [hχ, if_neg hs]; exact ⟨le_rfl, zero_le_one⟩
  · simp only [hχ, if_pos hz]; exact hζ1 _ hzr
  · refine ⟨((hζs.of_le (by simp)).contDiffAt).congr_of_eventuallyEq (hre w hw), ?_⟩
    rw [(hre w hw).fderiv_eq]
    have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
    by_cases h2 : ‖w‖ ≤ 2 * r
    · have e : fderiv ℝ ζ w = r⁻¹ • fderiv ℝ b (r⁻¹ • w) := by
        have h3 : HasFDerivAt (fun w : ℂ => r⁻¹ • w) (r⁻¹ • ContinuousLinearMap.id ℝ ℂ) w :=
          (r⁻¹ • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt
        have h4 : HasFDerivAt ζ _ w := (hb.differentiable (by simp) _).hasFDerivAt.comp w h3
        rw [h4.fderiv]
        ext z; simp
      rw [e, norm_smul, Real.norm_of_nonneg (by positivity), le_div_iff₀ hwn]
      calc r⁻¹ * ‖fderiv ℝ b (r⁻¹ • w)‖ * ‖w‖ ≤ r⁻¹ * M * (2 * r) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (hM _) (by positivity)) h2 hwn.le (by positivity)
        _ = 2 * M := by field_simp
    · have e : ζ =ᶠ[𝓝 w] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.1 h2)] with w' hw'
        exact hζ0 w' (le_of_lt hw')
      rw [e.fderiv_eq]
      simp only [fderiv_fun_const, Pi.zero_apply, norm_zero]
      positivity

/-! ## 5. Stokes' theorem -/

/-- `d(t λ)` pulled back by `(t, g)`. -/
theorem hpull_mulPrim {χ : X.S → ℝ} {z : X.S} (hχ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) χ z)
    (hg : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, V) g z) (a b : E2) :
    X.areaHPull (mulPrim A) (fun y => (χ y, g y)) z a b =
      X.areaMD χ z a * A.lam (g z) (X.areaMD g z b) - X.areaMD χ z b * A.lam (g z) (X.areaMD g z a) +
        χ z * X.areaHPull A g z a b := by
  have h : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × V) (fun y => (χ y, g y)) z ((X.areaMD χ z).prod (X.areaMD g z)) :=
    ⟨hχ.hasMFDerivAt.1.prodMk hg.hasMFDerivAt.1, hχ.hasMFDerivAt.2.prodMk hg.hasMFDerivAt.2⟩
  have h2 : X.areaMD (fun y => (χ y, g y)) z = (X.areaMD χ z).prod (X.areaMD g z) := h.mfderiv
  simp only [NodalSurface.areaHPull, ContinuousLinearMap.bilinearComp_apply]
  rw [h2]
  exact mulPrim_om A _ _ _ _ _ _

theorem indicator_self' {S : Type} {σ : S → E2 →L[ℝ] E2 →L[ℝ] ℝ} (h : ∀ y a, σ y a a = 0) (W : Set S) (y : S) (a : E2) :
    W.indicator σ y a a = 0 := by
  by_cases hy : y ∈ W
  · rw [indicator_of_mem hy]; exact h y a
  · rw [indicator_of_notMem hy]; rfl

/-- Integrals over small balls. -/
theorem tendsto_ball_integral (C : ℝ) {γ : ℝ} (hγ : 0 < γ) (y₀ : E2) :
    Tendsto (fun ε : ℝ => ∫ y in ball y₀ ε, C * ‖y - y₀‖ ^ (2 * γ - 2)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun ε : ℝ => (volume.restrict (ball y₀ 1)) (ball y₀ ε)) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ Module.finrank ℝ E2) * volume (ball (0 : E2) 1)) (𝓝[>] 0) (𝓝 0) := by
      have h3 : Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ Module.finrank ℝ E2)) (𝓝[>] 0) (𝓝 0) := by
        have h4 : Continuous fun ε : ℝ => ENNReal.ofReal (ε ^ Module.finrank ℝ E2) :=
          ENNReal.continuous_ofReal.comp (continuous_pow _)
        have h5 := h4.tendsto 0
        rw [zero_pow (by simp), ENNReal.ofReal_zero] at h5
        exact h5.mono_left nhdsWithin_le_nhds
      have := ENNReal.Tendsto.mul_const h3 (Or.inr (measure_ball_lt_top (μ := volume) (x := (0 : E2)) (r := 1)).ne)
      rwa [zero_mul] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [← Measure.addHaar_ball volume y₀ (le_of_lt hε)]
    exact Measure.restrict_apply_le _ _
  have h2 := (areaP_integrableOn_rpow hγ C y₀ 1).integrable.tendsto_setIntegral_nhds_zero h1
  refine h2.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
  rw [Measure.restrict_restrict measurableSet_ball, inter_eq_left.2 (ball_subset_ball hε.2.le)]

/-- The integral of a field with support near a point. -/
theorem abs_surfaceIntegral_le {σ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ} (halt : ∀ x a, σ x a a = 0) (hσ : SurfIntegrable X σ) {x : X.S}
    {K : Set X.S} (hK : IsClosed K) (hKs : K ⊆ (extChartAt 𝓘(ℝ, E2) x).source) (h0 : ∀ z ∉ K, σ z = 0) {ε γ C : ℝ} (hγ : 0 < γ)
    (hε : ball (extChartAt 𝓘(ℝ, E2) x x) ε ⊆ (extChartAt 𝓘(ℝ, E2) x).target)
    (hKb : ∀ z ∈ K, extChartAt 𝓘(ℝ, E2) x z ∈ ball (extChartAt 𝓘(ℝ, E2) x x) ε)
    (hb : ∀ y ∈ ball (extChartAt 𝓘(ℝ, E2) x x) ε, y ≠ extChartAt 𝓘(ℝ, E2) x x → X.areaPt x y ∈ K →
      |X.areaDens x σ y| ≤ C * ‖y - extChartAt 𝓘(ℝ, E2) x x‖ ^ (2 * γ - 2)) (hC : 0 ≤ C) :
    |X.surfaceIntegral σ| ≤ ∫ y in ball (extChartAt 𝓘(ℝ, E2) x x) ε, C * ‖y - extChartAt 𝓘(ℝ, E2) x x‖ ^ (2 * γ - 2) := by
  rw [surfaceIntegral_eq_chartIntegral halt hσ hK hKs h0, NodalSurface.chartIntegral_eq_areaDens]
  have hout : ∀ y ∈ (extChartAt 𝓘(ℝ, E2) x).target \ ball (extChartAt 𝓘(ℝ, E2) x x) ε, X.areaDens x σ y = 0 := fun y hy => by
    have h3 : X.areaPt x y ∉ K := fun h => hy.2 (by
      have := hKb _ h
      rwa [NodalSurface.extChartAt_areaPt hy.1] at this)
    simp [NodalSurface.areaDens, h0 _ h3]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (isOpen_extChartAt_target x).measurableSet hε hout]
  refine norm_integral_le_of_norm_le (f := X.areaDens x σ) (areaP_integrableOn_rpow hγ C _ ε) ?_
  have hnull : ∀ᵐ y ∂(volume.restrict (ball (extChartAt 𝓘(ℝ, E2) x x) ε)), y ≠ extChartAt 𝓘(ℝ, E2) x x :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (measure_singleton _))
  filter_upwards [ae_restrict_mem measurableSet_ball, hnull] with y h1 h2
  by_cases h3 : X.areaPt x y ∈ K
  · exact hb y h1 h2 h3
  · simp only [NodalSurface.areaDens, h0 _ h3]
    simp only [zero_apply, mul_zero, norm_zero]
    positivity

theorem PolBd.const_prod {f : ℂ → V} (h : PolBd f) (c : ℝ) : PolBd fun w => (c, f w) := by
  obtain ⟨γ, C, h1, h2, h3⟩ := h
  refine ⟨γ, C, h1, h2, h3.mono fun w hw => ?_⟩
  have e : fderiv ℝ (fun w => (c, f w)) w = (0 : ℂ →L[ℝ] ℝ).prod (fderiv ℝ f w) :=
    ((hasFDerivAt_const c w).prodMk (hw.1.differentiableAt one_ne_zero).hasFDerivAt).fderiv
  refine ⟨contDiffAt_const.prodMk hw.1, ?_, ?_⟩ <;> rw [e] <;>
    simpa [Prod.norm_def] using (by first | exact hw.2.1 | exact hw.2.2)

/-- **Stokes' theorem with ends**: `λ = 0` at the points of `K`, `g` is `C¹` off the finite set `P` and has ends in `K` at the
points of `P`. Then `g*dλ` is integrable and `∫_S g*dλ = 0`. -/
theorem stokes_ends (P : Finset X.S) : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (A : AreaPrim V) {K : Set V}, IsCompact K → (∀ v ∈ K, A.lam v = 0) → ∀ {g : X.S → V}, (∀ p ∈ P, PolarEnd X g K p) →
      (∀ x ∉ P, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V) 1 g x) →
      SurfIntegrable X (X.areaHPull A g) ∧ X.surfaceIntegral (X.areaHPull A g) = 0 := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    intro V _ _ _ A K _ _ g _ hg
    have : CompleteSpace V := FiniteDimensional.complete ℝ V
    exact NodalSurface.areaPConcl_of_C1 A fun x => hg x (Finset.notMem_empty x)
  | insert p P' hp ih =>
    intro V _ _ _ A K hK h0 g hP hg
    have hself : ∀ x a, X.areaHPull A g x a a = 0 := fun x a => A.om_self _ _
    have hint : SurfIntegrable X (X.areaHPull A g) := surfIntegrable_of_density_le hself fun x => by
      by_cases hx : x ∈ insert p P'
      · exact densBd_hpull_of_end hK h0 (hP x hx)
      · exact densBd_hpull_of_contMDiffAt (hg x hx)
    refine ⟨hint, ?_⟩
    obtain ⟨φ, hφ, hpφ, hφ0, h1, h2, h3⟩ := hP p (Finset.mem_insert_self _ _)
    have h0t : (0 : ℂ) ∈ φ.target := by rw [← hφ0]; exact φ.map_source hpφ
    have hs0 : φ.symm 0 = p := by rw [← hφ0]; exact φ.left_inv hpφ
    obtain ⟨M, hM, hcut⟩ := exists_punct_cutoff hφ
    obtain ⟨γ, C, hγ, hγ1, hC, h4⟩ := norm_lam_le h3 hK
      (fun U hU hKU => (tendsto_symm_punct hpφ hφ0).eventually (h2 U hU hKU)) h0
    obtain ⟨C₀, hC₀, hτ, h5⟩ := exists_chart_bounds hφ hpφ hφ0
    have hC₀' : 0 < C₀ := by linarith
    set y₀ := extChartAt 𝓘(ℝ, E2) p p with hy₀
    set C₁ := C₀ * ((2 * M * C ^ 2 + C ^ 3) * C₀ ^ (2 - γ)) with hC₁
    have hC₁0 : 0 ≤ C₁ := by positivity
    have hsmall : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ‖w‖ ≤ 1 := nhdsWithin_le_nhds (by
      filter_upwards [closedBall_mem_nhds (0 : ℂ) one_pos] with w hw using mem_closedBall_zero_iff.1 hw)
    -- the ball on which the bounds hold
    obtain ⟨ε₀, hε₀, hb⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 (h5.and
      ((hτ.eventually h4).and ((hτ.eventually self_mem_nhdsWithin).and (hτ.eventually hsmall)))))
    obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.mem_nhds_iff.1 (extChartAt_target_mem_nhds (I := 𝓘(ℝ, E2)) p)
    -- the estimate
    have key : ∀ ε ∈ Ioo (0 : ℝ) (min ε₀ ε₁), |X.surfaceIntegral (X.areaHPull A g)| ≤
        ∫ y in ball y₀ ε, C₁ * ‖y - y₀‖ ^ (2 * (γ / 2) - 2) := by
      intro ε hε
      have hεt : ball y₀ ε ⊆ (extChartAt 𝓘(ℝ, E2) p).target :=
        (ball_subset_ball (hε.2.le.trans (min_le_right _ _))).trans hb₁
      set N : Set X.S := ((extChartAt 𝓘(ℝ, E2) p).source ∩ extChartAt 𝓘(ℝ, E2) p ⁻¹' ball y₀ ε) ∩ (P' : Set X.S)ᶜ with hN
      have hNo : IsOpen N := ((continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p) isOpen_ball).inter
        P'.finite_toSet.isClosed.isOpen_compl
      have hpN : p ∈ N := ⟨⟨mem_extChartAt_source p, mem_ball_self hε.1⟩, hp⟩
      obtain ⟨R, hR, hRb⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (φ.open_target.mem_nhds h0t)
        ((φ.continuousAt_symm h0t).preimage_mem_nhds (by rw [hs0]; exact hNo.mem_nhds hpN)))
      set r := R / 4 with hr
      have hr0 : 0 < r := by positivity
      have hrb : closedBall (0 : ℂ) (2 * r) ⊆ φ.target ∩ φ.symm ⁻¹' N :=
        (closedBall_subset_ball (by rw [hr]; linarith)).trans hRb
      have hrb' : closedBall (0 : ℂ) (2 * (r / 4)) ⊆ closedBall 0 (2 * r) := closedBall_subset_closedBall (by linarith)
      obtain ⟨χ, c1, c2, c3, c4, c5⟩ := hcut r hr0 (hrb.trans inter_subset_left)
      obtain ⟨χ', d1, d2, d3, d4, -⟩ := hcut (r / 4) (by positivity) ((hrb'.trans hrb).trans inter_subset_left)
      set Kr := φ.symm '' closedBall (0 : ℂ) (2 * r) with hKr
      have hKc : IsClosed Kr := ((isCompact_closedBall _ _).image_of_continuousOn
        (φ.continuousOn_symm.mono (hrb.trans inter_subset_left))).isClosed
      have hKc' : IsClosed (φ.symm '' closedBall (0 : ℂ) (2 * (r / 4))) := ((isCompact_closedBall _ _).image_of_continuousOn
        (φ.continuousOn_symm.mono ((hrb'.trans hrb).trans inter_subset_left))).isClosed
      have hKN : Kr ⊆ N := by rintro _ ⟨w, hw, rfl⟩; exact (hrb hw).2
      -- the map `G = (1 - χ, (1 - χ') g)`
      set G : X.S → ℝ × V := fun z => (1 - χ z, (1 - χ' z) • g z) with hG
      have hG1 : ∀ z ∉ Kr, G =ᶠ[𝓝 z] fun y => ((1 : ℝ), g y) := fun z hz => by
        filter_upwards [hKc.isOpen_compl.mem_nhds hz] with y hy
        have : y ∉ φ.symm '' closedBall (0 : ℂ) (2 * (r / 4)) := fun h => hy (image_mono hrb' h)
        simp only [hG, c3 y hy, d3 y this, sub_zero, one_smul]
      have hPK : ∀ q ∈ P', q ∉ Kr := fun q hq h => (hKN h).2 hq
      have hGC : ∀ z ∉ P', ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × V) 1 G z := fun z hz => by
        refine ContMDiffAt.prodMk_space ((contMDiffAt_const.sub (c1 z)).of_le (by simp)) ?_
        by_cases hzp : z = p
        · refine (contMDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
          have h6 : ∀ᶠ y in 𝓝 z, y ∈ φ.source ∧ ‖φ y‖ < r / 4 := by
            rw [hzp]
            refine Filter.Eventually.and (φ.open_source.mem_nhds hpφ) ?_
            refine (φ.continuousAt hpφ).norm.eventually_lt_const ?_
            simp only [hφ0, norm_zero]; positivity
          filter_upwards [h6] with y hy
          rw [d4 y hy.1 hy.2.le, sub_self, zero_smul]
        · exact ((contMDiffAt_const.sub (d1 z)).of_le (by simp)).smul (hg z fun h => (Finset.mem_insert.1 h).elim hzp hz)
      have hGP : ∀ q ∈ P', PolarEnd X G (({1} : Set ℝ) ×ˢ K) q := fun q hq => by
        obtain ⟨φ', a1, a2, a3, a4, a5, a6⟩ := hP q (Finset.mem_insert_of_mem hq)
        have h7 := hG1 q (hPK q hq)
        have h8 : ∀ᶠ y in 𝓝[≠] q, G =ᶠ[𝓝 y] fun y => ((1 : ℝ), g y) := nhdsWithin_le_nhds h7.eventuallyEq_nhds
        refine ⟨φ', a1, a2, a3, ?_, fun U hU hKU => ?_, ?_⟩
        · filter_upwards [a4, h8] with y b1 b2
          exact (contMDiffAt_const.prodMk_space b1).congr_of_eventuallyEq b2
        · filter_upwards [a5 {v | ((1 : ℝ), v) ∈ U} (hU.preimage (by fun_prop)) fun v hv => hKU ⟨rfl, hv⟩, h8] with y b1 b2
          rw [b2.self_of_nhds]; exact b1
        · refine (a6.const_prod 1).congr ?_
          filter_upwards [(tendsto_symm_punct a2 a3).eventually h8] with w hw
          exact hw.self_of_nhds.symm
      obtain ⟨i1, i2⟩ := ih (mulPrim A) ((isCompact_singleton (x := (1 : ℝ))).prod hK) (by
        rintro ⟨t, v⟩ ⟨-, hv⟩
        simp only [mulPrim, h0 v hv]
        simp) hGP hGC
      -- the difference
      set σ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ := fun z => X.areaHPull A g z + (-1 : ℝ) • X.areaHPull (mulPrim A) G z with hσ
      have hσi : SurfIntegrable X σ := hint.add (i1.const_smul (-1))
      have hσs : X.surfaceIntegral σ = X.surfaceIntegral (X.areaHPull A g) := by
        have := surfaceIntegral_add hint (i1.const_smul (-1))
        rw [surfaceIntegral_smul, i2, mul_zero, add_zero] at this
        exact this
      set σ' : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ := Kr.indicator σ with hσ'
      have hgd : ∀ z ∉ insert p P', MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, V) g z := fun z hz =>
        (hg z hz).mdifferentiableAt one_ne_zero
      have hσσ : ∀ z ∉ ((insert p P' : Finset X.S) : Set X.S), σ z = σ' z := fun z hz => by
        by_cases hzK : z ∈ Kr
        · rw [hσ', indicator_of_mem hzK]
        · rw [hσ', indicator_of_notMem hzK]
          ext a b
          simp only [hσ, add_apply, smul_apply, smul_eq_mul]
          rw [NodalSurface.areaHPull_congr (mulPrim A) (hG1 z hzK),
            hpull_mulPrim mdifferentiableAt_const (hgd z hz)]
          have : X.areaMD (fun _ => (1 : ℝ)) z = 0 := mfderiv_const
          simp [this]
      have hσ'i : SurfIntegrable X σ' := hσi.congr_finite (Finset.finite_toSet _) hσσ
      have hσalt : ∀ z a, σ z a a = 0 := fun z a => by
        have := (mulPrim A).om_self (G z) (X.areaMD G z a)
        simp only [hσ, add_apply, smul_apply, hself, zero_add, smul_eq_mul]
        exact mul_eq_zero_of_right _ this
      rw [← hσs, surfaceIntegral_congr_finite (Finset.finite_toSet _) hσσ]
      refine abs_surfaceIntegral_le (fun z a => indicator_self' hσalt _ _ _) hσ'i hKc (fun z hz => (hKN hz).1.1)
        (fun z hz => indicator_of_notMem hz _) (by positivity) hεt (fun z hz => (hKN hz).1.2) (fun y hy hyy hyK => ?_) hC₁0
      -- the bound of the density
      obtain ⟨⟨b1, b2, b3, b4⟩, a2, a4, a5⟩ := hb y (ball_subset_ball (hε.2.le.trans (min_le_left _ _)) hy) hyy
      set z := X.areaPt p y with hz
      have hw : φ z ≠ 0 := a4
      have hzp : z ≠ p := fun h => hw (by rw [h, hφ0])
      have hzP : z ∉ insert p P' := fun h => (Finset.mem_insert.1 h).elim hzp (hKN hyK).2
      have hχd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) χ z := (c1 z).mdifferentiableAt (by simp)
      have hpd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × V) (fun y => (χ y, g y)) z := hχd.prodMk_space (hgd z hzP)
      have e1 : σ z = X.areaHPull (mulPrim A) (fun y => (χ y, g y)) z := by
        ext a b
        simp only [hσ, add_apply, smul_apply, smul_eq_mul]
        rw [hpull_mulPrim hχd (hgd z hzP)]
        by_cases hzr : ‖φ z‖ < r
        · -- `χ = 1` near `z`
          have hz1 : χ =ᶠ[𝓝 z] fun _ => 1 := by
            filter_upwards [φ.open_source.mem_nhds b2, (φ.continuousAt b2).norm.eventually_lt_const hzr] with y' e1 e2
            exact c4 y' e1 e2.le
          have hG2 : G =ᶠ[𝓝 z] fun y => ((0 : ℝ), (1 - χ' y) • g y) := by
            filter_upwards [hz1] with y' e1
            simp only [hG, e1, sub_self]
          have hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, V) (fun y => (1 - χ' y) • g y) z :=
            (((contMDiffAt_const.sub (d1 z)).of_le (by simp)).smul (hg z hzP)).mdifferentiableAt one_ne_zero
          rw [NodalSurface.areaHPull_congr (mulPrim A) hG2, hpull_mulPrim mdifferentiableAt_const hd]
          have t1 : X.areaMD (fun _ => (0 : ℝ)) z = 0 := mfderiv_const
          have t2 : X.areaMD χ z = 0 := (Filter.EventuallyEq.mfderiv_eq hz1).trans mfderiv_const
          rw [t1, t2, hz1.self_of_nhds]
          simp
        · -- `χ' = 0` near `z`
          have hz1 : z ∉ φ.symm '' closedBall (0 : ℂ) (2 * (r / 4)) := by
            rintro ⟨w, hw', h⟩
            have h6 : φ z = w := by rw [← h, φ.right_inv (hrb (hrb' hw')).1]
            rw [h6] at hzr
            have := mem_closedBall_zero_iff.1 hw'
            exact hzr (by linarith)
          have hG2 : G =ᶠ[𝓝 z] fun y => (1 - χ y, g y) := by
            filter_upwards [hKc'.isOpen_compl.mem_nhds hz1] with y' e1
            simp only [hG, d3 y' e1, sub_zero, one_smul]
          have hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (fun y => 1 - χ y) z := mdifferentiableAt_const.sub hχd
          rw [NodalSurface.areaHPull_congr (mulPrim A) hG2, hpull_mulPrim hd (hgd z hzP)]
          have t1 : X.areaMD (fun y => 1 - χ y) z = -X.areaMD χ z := by
            have h7 := (hasMFDerivAt_const (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, ℝ)) (1 : ℝ) z).sub hχd.hasMFDerivAt
            have h8 : X.areaMD (fun y => 1 - χ y) z = 0 - X.areaMD χ z := h7.mfderiv
            rw [h8, zero_sub]
          rw [t1]
          simp only [_root_.neg_apply]
          ring
      have hwt : φ z ∈ φ.target := φ.map_source b2
      have e2 : X.areaDens p σ' y = X.areaDens p (X.areaHPull (mulPrim A) fun y => (χ y, g y)) y := by
        simp only [NodalSurface.areaDens]
        rw [hσ', indicator_of_mem hyK, e1]
      rw [e2, areaDens_hpull b1 hpd, abs_mul]
      have hom : ∀ a, (mulPrim A).om (χ z, g z) a a = 0 := fun a => (mulPrim A).om_self _ _
      obtain ⟨g1, g2, g3, g4, g5⟩ := a2
      obtain ⟨k1, k2⟩ := c5 _ hwt hw
      have f1 := b4 (ℝ × V) (fun y => (χ y, g y)) ((mulPrim A).om (χ z, g z)) hom (k1.prodMk g1)
      have f2 := scaled_om_le (A := A) (ζ := fun w => χ (φ.symm w)) (f := fun w => g (φ.symm w)) hw a5 hγ hC hM k1 (by
        rw [abs_of_nonneg (c2 _).1]; exact (c2 _).2) k2 g1 g2 g3 g4 g5
      simp only [φ.left_inv b2] at f2
      have hy0 : 0 < ‖y - y₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hyy)
      calc _ ≤ 1 * (C₀ * ((2 * M * C ^ 2 + C ^ 3) * (C₀ ^ (2 - γ) * ‖y - y₀‖ ^ (2 * (γ / 2) - 2)))) := by
            refine mul_le_mul (NodalSurface.abs_areaSgn_le p y) (f1.trans ?_) (abs_nonneg _) zero_le_one
            refine mul_le_mul_of_nonneg_left (f2.trans ?_) hC₀'.le
            exact mul_le_mul_of_nonneg_left (rpow_transfer hC₀' hy0 b3 hγ1) (by positivity)
        _ = _ := by rw [hC₁]; ring
    have hlim := tendsto_ball_integral C₁ (show 0 < γ / 2 by positivity) y₀
    have hle := ge_of_tendsto hlim (b := |X.surfaceIntegral (X.areaHPull A g)|) (by
      filter_upwards [Ioo_mem_nhdsGT (lt_min hε₀ hε₁)] with ε hε using key ε hε)
    exact abs_eq_zero.1 (le_antisymm hle (abs_nonneg _))

end SFT
