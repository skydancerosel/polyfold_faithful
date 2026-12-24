import GWMemoir.General.GluedArea
import SFT.Building.AreaLocal
import SFT.Building.EndClass
import SFT.Building.SurfaceClasses

/-!
# The integrals `∫_C u*ω` converge

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §3.1 and §3.3: for a map `(a, u)` which at the punctures is
asymptotic to periodic orbits of the Reeb vector field, of class `(k, δ)` with `k ≥ 3` and `δ > 0`, the form `u*ω` is
integrable over the punctured surface. Neither `dω = 0` nor `i_R ω = 0` is needed for the convergence.

* `polBd_of_end`: a function `F` with `F(e^{-2π(s+it)}) - g(t)` of class `(k, δ)` satisfies `PolBd`.
* **`densBd_end`**, **`densBd_class`**, `densBd_smooth`: the density of `u*ω` at a puncture, at a point where `u` is of class
  `(k, δ)` (a nodal point), and at a point where `u` is `C¹`.
* `NodedSurface.Integrable`: integrability of a field on a noded surface; `integrable_of_densBd`.
* **`surfaceIntegral_comp_iso`**: the integral of `u*ω` over a component is invariant under isomorphisms;
  `surfaceIntegral_congr`: it does not depend on the values of `u` at finitely many points.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

local notation "β" => Real.smoothTransition

namespace SFT

/-! ## 1. Derivatives at the end of a cylinder -/

/-- **The bounds `|∂_s F| = O(e^{-δs})`, `|∂_t F| = O(1)`** for `F(e^{-2π(s+it)}) = g(t) + h(s, t)`, `h` of class `(k, δ)`. -/
theorem polBd_of_end {k : ℕ} {δ : ℝ} (hk : 3 ≤ k) (hδ : 0 < δ) {F : ℂ → ℝ} (hF : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ContDiffAt ℝ 1 F w)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {M : ℝ} (hgM : ∀ t, |deriv g t| ≤ M)
    (h : P1WiEnd k δ fun p => F (expPolar p) - g p.2) : PolBd F := by
  have hπ := Real.pi_pos
  set H : ℝ × ℝ → ℝ := fun p => F (expPolar p) - g p.2 with hH
  obtain ⟨s₁, hs₁⟩ := eventually_lt_of_end hk h one_pos
  obtain ⟨s₂, hc, -, -⟩ := id h
  obtain ⟨s₃, hs₃⟩ := exists_memH_of_end h
  set s := max s₁ (max s₂ s₃) with hs
  have e1 : s₁ ≤ s := le_max_left _ _
  have e2 : s₂ ≤ s := (le_max_left _ _).trans (le_max_right _ _)
  have e3 : s₃ ≤ s := (le_max_right _ _).trans (le_max_right _ _)
  have hGc : Continuous fun p : ℝ × ℝ => β (p.1 - s) * H p := p1wi_rd_cont hc e2
  have hGb : ∀ p : ℝ × ℝ, |β (p.1 - s) * H p| ≤ 1 := fun p => by
    by_cases hp : p.1 ≤ s
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, abs_zero]; exact zero_le_one
    · push Not at hp
      rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_one₀ (Real.smoothTransition.le_one _) (abs_nonneg _) (hs₁ p (e1.trans hp.le)).le
  obtain ⟨K, g₁₀, g₀₁, hK⟩ := areaP_sobolev_rep hδ.le hGc hGb fun a b hab => hs₃ s e3 a b (hab.trans hk)
  have hK0 : 0 ≤ K := by
    have h1 : ((0 : ℝ), (1 / 2 : ℝ)) ∈ openStrip := ⟨mem_univ _, by norm_num, by norm_num⟩
    have := (abs_nonneg _).trans (hK _ h1).2.1
    simpa using this
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hgM 0)
  refine ⟨δ / (2 * Real.pi), K + M, by positivity, by positivity, ?_⟩
  -- the bounds off the real axis
  have key : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w.im ≠ 0 → |fderiv ℝ F w w| ≤ (K + M) * ‖w‖ ^ (δ / (2 * Real.pi)) ∧
      |fderiv ℝ F w (Complex.I * w)| ≤ K + M := by
    filter_upwards [hF, self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ)
      (Real.exp_pos (-2 * Real.pi * max (s + 1) 0)))] with w hw hw0 hwr him
    rw [mem_ball_zero_iff] at hwr
    set p := areaPPre w with hp
    have hps : max (s + 1) 0 < p.1 := areaPPre_fst_gt hw0 hwr
    have hp1 : s + 1 < p.1 := (le_max_left _ _).trans_lt hps
    have hp0 : 0 < p.1 := (le_max_right _ _).trans_lt hps
    have hwp : expPolar p = w := expPolar_areaPPre hw0
    obtain ⟨d1, -, d2, d3⟩ := hK p (areaPPre_mem him)
    have hHd : HasFDerivAt H (g₁₀ p • ContinuousLinearMap.fst ℝ ℝ ℝ + g₀₁ p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      refine d1.congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hp1)] with q hq
      rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]
    have hFd : HasFDerivAt (fun q => F (expPolar q)) ((fderiv ℝ F w).comp (w • areaPLin)) p := by
      have h1 := areaP_hasFDerivAt_expPolar p
      rw [hwp] at h1
      refine HasFDerivAt.comp (g := F) p ?_ h1
      rw [hwp]; exact (hw.differentiableAt one_ne_zero).hasFDerivAt
    have hgd : HasFDerivAt (fun q : ℝ × ℝ => g q.2) (deriv g p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      ((hg.differentiable one_ne_zero) p.2).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_snd
    have hu := (hFd.sub hgd).unique hHd
    have c1 : fderiv ℝ F w (w * (-2 * Real.pi)) = g₁₀ p := by
      have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0)) hu
      simpa [areaPLin_apply] using this
    have c2 : fderiv ℝ F w (w * (-2 * Real.pi * Complex.I)) - deriv g p.2 = g₀₁ p := by
      have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) hu
      simpa [areaPLin_apply] using this
    have c1' : fderiv ℝ F w (w * (-2 * Real.pi)) = -(2 * Real.pi) * fderiv ℝ F w w := by
      rw [show w * (-2 * Real.pi) = (-(2 * Real.pi)) • w by rw [Complex.real_smul]; push_cast; ring, map_smul, smul_eq_mul]
    have c2' : fderiv ℝ F w (w * (-2 * Real.pi * Complex.I)) = -(2 * Real.pi) * fderiv ℝ F w (Complex.I * w) := by
      rw [show w * (-2 * Real.pi * Complex.I) = (-(2 * Real.pi)) • (Complex.I * w) by
        rw [Complex.real_smul]; push_cast; ring, map_smul, smul_eq_mul]
    have hexp : Real.exp (-(δ * |p.1|)) = ‖w‖ ^ (δ / (2 * Real.pi)) := by
      rw [abs_of_pos hp0, ← hwp, areaP_rpow_eq]
    have hexp1 : Real.exp (-(δ * |p.1|)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := mul_nonneg hδ.le (abs_nonneg p.1); linarith)
    have h2π : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have small : ∀ x : ℝ, |x| ≤ |-(2 * Real.pi) * x| := fun x => by
      rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      exact le_mul_of_one_le_left (abs_nonneg _) h2π
    constructor
    · refine (small _).trans ?_
      rw [← c1', c1, ← hexp]
      exact d2.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
    · refine (small _).trans ?_
      rw [← c2', show fderiv ℝ F w (w * (-2 * Real.pi * Complex.I)) = g₀₁ p + deriv g p.2 by linarith]
      refine (abs_add_le _ _).trans (add_le_add (d3.trans ?_) (hgM _))
      exact mul_le_of_le_one_right hK0 hexp1
  -- all points
  filter_upwards [hF, eventually_punct_nhds key, self_mem_nhdsWithin] with w hw hkey hw0
  have hD : ContinuousAt (fderiv ℝ F) w := (hw.fderiv_right (m := 0) (by simp)).continuousAt
  refine ⟨hw, ?_, ?_⟩
  · refine areaP_le_of_im (φ := fun w => |fderiv ℝ F w w|) (ψ := fun w => (K + M) * ‖w‖ ^ (δ / (2 * Real.pi)))
      (hD.clm_apply continuousAt_id).abs ?_ (hkey.mono fun y h1 h2 => (h1 h2).1)
    exact continuousAt_const.mul (continuous_norm.continuousAt.rpow_const (Or.inr (by positivity)))
  · exact areaP_le_of_im (φ := fun w => |fderiv ℝ F w (Complex.I * w)|) (ψ := fun _ => K + M)
      (hD.clm_apply (continuousAt_const.mul continuousAt_id)).abs continuousAt_const (hkey.mono fun y h1 h2 => (h1 h2).2)

/-- `PolBd` for the composition with a `C¹` map, if `f` has a limit at `0`. -/
theorem PolBd.comp {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℂ → F} (h : PolBd f) {v₀ : F} (hf : Tendsto f (𝓝[≠] 0) (𝓝 v₀)) {T : F → G} (hT : ContDiffAt ℝ 1 T v₀) :
    PolBd fun w => T (f w) := by
  obtain ⟨γ, C, h1, h2, h3⟩ := h
  have hTc : ∀ᶠ v in 𝓝 v₀, ContDiffAt ℝ 1 T v ∧ ‖fderiv ℝ T v‖ < ‖fderiv ℝ T v₀‖ + 1 :=
    (hT.eventually (by simp)).and
      ((hT.fderiv_right (m := 0) (by simp)).continuousAt.norm.eventually_lt_const (lt_add_one _))
  refine ⟨γ, (‖fderiv ℝ T v₀‖ + 1) * C, h1, by positivity, ?_⟩
  filter_upwards [h3, hf.eventually hTc] with w hw hv
  have e : fderiv ℝ (fun w => T (f w)) w = (fderiv ℝ T (f w)).comp (fderiv ℝ f w) :=
    fderiv_comp w (hv.1.differentiableAt one_ne_zero) (hw.1.differentiableAt one_ne_zero)
  refine ⟨ContDiffAt.comp (g := T) w hv.1 hw.1, ?_, ?_⟩
  · rw [e, mul_assoc]
    exact ((fderiv ℝ T (f w)).le_opNorm _).trans (mul_le_mul hv.2.le hw.2.1 (norm_nonneg _) (by positivity))
  · rw [e]
    exact ((fderiv ℝ T (f w)).le_opNorm _).trans (mul_le_mul hv.2.le hw.2.2 (norm_nonneg _) (by positivity))

/-! ## 2. The density of `u*ω` at the points of a noded surface -/

namespace NodedSurface

section Points

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q]
  [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {X : NodedSurface} {k : ℕ} {δ : ℝ} {u : X.S → Q} {x : X.S}

omit [IsManifold 𝓘(ℝ, E) ∞ Q] in
/-- A map of class `H^k_loc`, `k ≥ 3`, continuous near the point, is `C¹`. -/
theorem contMDiffAt_of_isHlocNear (hk : 3 ≤ k) (hu : ∀ᶠ y in 𝓝 x, ContinuousAt u y) (h : X.IsHlocNear (F := E) k u x) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u x := by
  have h1 := h.sobInvHloc hu
  set κ := extChartAt 𝓘(ℝ, E2) x with hκ
  set ψ := extChartAt 𝓘(ℝ, E) (u x) with hψ
  have hκx : κ.symm (κ x) = x := κ.left_inv (mem_extChartAt_source x)
  have hu' : ∀ᶠ y in 𝓝 x, ContinuousAt (fun z => ψ (u z)) y := by
    filter_upwards [hu, hu.self_of_nhds.eventually (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (u x))] with y h2 h3
    exact ContinuousAt.comp (g := ψ) (continuousAt_extChartAt' h3) h2
  have hκc : ContinuousAt κ.symm (κ x) := continuousAt_extChartAt_symm x
  have h2 : ∀ᶠ z in 𝓝 (κ x), ContinuousAt ((fun y => ψ (u y)) ∘ κ.symm) z := by
    have h3 : ∀ᶠ z in 𝓝 (κ x), ContinuousAt (fun z => ψ (u z)) (κ.symm z) := by
      refine hκc.eventually ?_
      rw [hκx]; exact hu'
    filter_upwards [h3, extChartAt_target_mem_nhds (I := 𝓘(ℝ, E2)) x] with z h4 h5
    exact ContinuousAt.comp h4 (continuousAt_extChartAt_symm'' h5)
  have h3 : ContDiffAt ℝ 1 ((fun y => ψ (u y)) ∘ κ.symm) (κ x) :=
    areaH_contDiffAt_of_sobInvAt sobInv_LE2 hk h2 (fun z hz => ContinuousAt.continuousWithinAt hz) h1
  rw [contMDiffAt_iff]
  refine ⟨hu.self_of_nhds, ?_⟩
  rw [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ]
  exact h3

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] in
/-- The coordinate change to a holomorphic chart, off the centre. -/
theorem IsHolChart.tendsto_symm {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) :
    Tendsto φ.symm (𝓝[≠] 0) (𝓝[≠] x) := by
  have h0t : (0 : ℂ) ∈ φ.target := by rw [← hφ.2.1]; exact φ.map_source hφ.1
  have hs0 : φ.symm 0 = x := by rw [← hφ.2.1]; exact φ.left_inv hφ.1
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := (φ.continuousAt_symm h0t).tendsto
    rw [hs0] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (φ.open_target.mem_nhds h0t)] with w hw hwt h
    refine hw ?_
    have h' : φ.symm w = x := h
    rw [mem_singleton_iff, ← φ.right_inv hwt, h', hφ.2.1]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] in
theorem IsHolChart.contDiffAt_read [Nonempty X.S] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x)
    (hu : ∀ᶠ y in 𝓝[≠] x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u y) {f : Q → F} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), ContDiffAt ℝ 1 (fun w => f (u (φ.symm w))) w := by
  have h0t : (0 : ℂ) ∈ φ.target := by rw [← hφ.2.1]; exact φ.map_source hφ.1
  filter_upwards [hφ.tendsto_symm.eventually hu, nhdsWithin_le_nhds (φ.open_target.mem_nhds h0t)] with w h1 h2
  exact contMDiffAt_iff_contDiffAt.1 (((hf.of_le (by simp)) _).comp w
    (h1.comp w ((hφ.holChart.smooth_symm w h2).of_le (by simp))))

variable [T2Space Q] [Nonempty X.S] {om : Form E Q 2}

/-- **The density of `u*ω` at a puncture.** -/
theorem densBd_end {ε : ℝ} {P : PeriodicOrbit E Q} {a : X.S → ℝ} (hom : IsSmoothForm om) (hε : IsEndSign ε) (hk : 3 ≤ k)
    (hδ : 0 < δ) (ha : ∀ᶠ y in 𝓝[≠] x, ContinuousAt a y) (hu : ∀ᶠ y in 𝓝[≠] x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u y)
    (h : X.HasEnd k δ ε P a u x) : DensBd X.conn (pullOm om u) x := by
  obtain ⟨φ, hφ, c, γ, hγ, hr⟩ := h.exists_rep hε hδ.le ha (hu.mono fun y hy => hy.continuousAt)
  refine exists_density_le (X := X.conn) hφ.holChart hφ.1 hφ.2.1 hom hu (isCompact_range γ.2.continuous)
    (fun U hU hγU => ?_) fun f hf => polBd_of_clm fun ℓ => ?_
  · obtain ⟨s, hs⟩ := hr.eventually_mem hk (W := fun _ => U) (hU.preimage continuous_snd) (fun _ => rfl)
      fun t => hγU ⟨_, rfl⟩
    have h1 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), u (φ.symm w) ∈ U := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ)
        (Real.exp_pos (-2 * Real.pi * s)))] with w hw hwr
      rw [mem_ball_zero_iff] at hwr
      have := hs _ (areaPPre_fst_gt hw hwr).le
      rwa [NodedSurface.polar, expPolar_areaPPre hw] at this
    have hφt : Tendsto φ (𝓝[≠] x) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (φ.continuousAt hφ.1).tendsto
        rw [hφ.2.1] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (φ.open_source.mem_nhds hφ.1)] with y hy hys h0
        exact hy (φ.injOn hys hφ.1 (h0.trans hφ.2.1.symm))
    filter_upwards [hφt.eventually h1, nhdsWithin_le_nhds (φ.open_source.mem_nhds hφ.1)] with y h2 h3
    have h4 : u (φ.symm (φ y)) ∈ U := h2
    exact (φ.left_inv h3) ▸ h4
  · have hf' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ fun q => ℓ (f q) := ℓ.contDiff.contMDiff.comp hf
    have hg : ContDiff ℝ ∞ fun t : ℝ => ℓ (f (γ.1 ((ε * P.k * t : ℝ) : AddCircle (1 : ℝ)))) := contDiff_loop γ _ hf'
    -- the derivative of the periodic function is bounded
    have hper : Function.Periodic (deriv fun t : ℝ => ℓ (f (γ.1 ((ε * P.k * t : ℝ) : AddCircle (1 : ℝ))))) 1 := by
      intro t
      rw [← deriv_comp_add_const]
      congr 1
      funext t
      rw [hε.coe_add_one]
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (hg.continuous_deriv (by simp)).continuousOn
    refine polBd_of_end hk hδ (hφ.contDiffAt_read hu hf') (hg.of_le (by simp)) (M := M) (fun t => ?_)
      (hr.u_cls _ hf')
    obtain ⟨t', ht', he⟩ := hper.exists_mem_Ico₀ one_pos t
    rw [he]
    exact hM t' ⟨ht'.1, ht'.2.le⟩

/-- **The density of `u*ω` at a point where `u` is of class `(k, δ)`.** -/
theorem densBd_class (hom : IsSmoothForm om) (hk : 3 ≤ k) (hδ : 0 < δ) (hu0 : ContinuousAt u x)
    (hu : ∀ᶠ y in 𝓝[≠] x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u y) (h : X.IsClassNear (F := E) k δ u x) :
    DensBd X.conn (pullOm om u) x := by
  obtain ⟨φ, s₀, ⟨hφ, hs₀⟩, h1, h2⟩ := h
  set q := u x with hq
  set ψ := extChartAt 𝓘(ℝ, E) q with hψ
  have hut : Tendsto (fun w => u (φ.symm w)) (𝓝[≠] 0) (𝓝 q) :=
    hu0.tendsto.comp (hφ.tendsto_symm.mono_right nhdsWithin_le_nhds)
  have h0t : (0 : ℂ) ∈ φ.target := by rw [← hφ.2.1]; exact φ.map_source hφ.1
  have hsrc : ∀ᶠ w in 𝓝[≠] (0 : ℂ), u (φ.symm w) ∈ ψ.source := hut.eventually (extChartAt_source_mem_nhds q)
  -- the reading in the chart at `u(x)`
  have hv1 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ContDiffAt ℝ 1 (fun w => ψ (u (φ.symm w))) w := by
    filter_upwards [hφ.tendsto_symm.eventually hu, nhdsWithin_le_nhds (φ.open_target.mem_nhds h0t), hsrc]
      with w h3 h4 h5
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := ψ) (f := fun w => u (φ.symm w)) w
      (contMDiffAt_extChartAt' (n := 1) ((extChartAt_source 𝓘(ℝ, E) q) ▸ h5))
      (h3.comp w ((hφ.holChart.smooth_symm w h4).of_le (by simp))))
  have hv : PolBd fun w => ψ (u (φ.symm w)) := by
    refine polBd_of_clm fun ℓ => ?_
    have h3 : PolBd fun w => ℓ (ψ (u (φ.symm w)) - ψ q) := by
      refine polBd_of_end hk hδ (g := fun _ => 0) (M := 0) (hv1.mono fun w hw => ?_) contDiff_const (by simp) ?_
      · exact ℓ.contDiff.contDiffAt.comp w (hw.sub contDiffAt_const)
      · obtain ⟨s₁, hs₁⟩ := hφ.continuousAt_read (hu.mono fun y hy => hy.continuousAt)
        refine end_of_memH hδ.le (s₀ := s₀) (s₁ := max s₀ s₁) ?_ (fun p hp => ?_) fun s t _ => ?_
        · refine (congrArg (MemH k δ) (funext fun p => ?_)).mp (h2 ℓ)
          rw [sub_zero]; rfl
        · refine (ℓ.continuous.continuousAt.comp ((ContinuousAt.comp (g := ψ) ?_ (hs₁ p ((le_max_right _ _).trans hp))).sub
            continuousAt_const)).sub continuousAt_const
          exact continuousAt_extChartAt' (h1 p ((le_max_left _ _).trans hp))
        · simp only [expPolar_add_one]
    obtain ⟨γ, C, a1, a2, a3⟩ := h3
    refine ⟨γ, C, a1, a2, ?_⟩
    have e : (fun w => ℓ (ψ (u (φ.symm w)))) = fun w => ℓ (ψ (u (φ.symm w)) - ψ q) + ℓ (ψ q) := by
      funext w; rw [map_sub, sub_add_cancel]
    filter_upwards [a3] with w hw
    rw [e, fderiv_add_const]
    exact ⟨hw.1.add contDiffAt_const, hw.2⟩
  refine exists_density_le (X := X.conn) hφ.holChart hφ.1 hφ.2.1 hom hu (isCompact_singleton (x := q))
    (fun U hU hqU => nhdsWithin_le_nhds (hu0.eventually (hU.mem_nhds (hqU rfl)))) fun f hf => ?_
  have hT : ContDiffAt ℝ 1 (fun v => f (ψ.symm v)) (ψ q) := by
    refine contMDiffAt_iff_contDiffAt.1 (((hf _).comp _ ((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
      (extChartAt_target_mem_nhds q))).of_le (by simp))
  refine (hv.comp ((continuousAt_extChartAt q).tendsto.comp hut) hT).congr ?_
  filter_upwards [hsrc] with w hw
  exact congrArg f (ψ.left_inv hw)

/-- The density of `u*ω` at a point where `u` is `C¹`. -/
theorem densBd_smooth (hom : IsSmoothForm om) (hu : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u x) :
    DensBd X.conn (pullOm om u) x := by
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
  have h0t : (0 : ℂ) ∈ φ.target := by rw [← hφ.2.1]; exact φ.map_source hφ.1
  have hs0 : φ.symm 0 = x := by rw [← hφ.2.1]; exact φ.left_inv hφ.1
  have hun : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u y := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hu
  refine exists_density_le (X := X.conn) hφ.holChart hφ.1 hφ.2.1 hom (nhdsWithin_le_nhds hun) (isCompact_singleton (x := u x))
    (fun U hU hqU => nhdsWithin_le_nhds (hu.continuousAt.eventually (hU.mem_nhds (hqU rfl)))) fun f hf => ?_
  have hu' : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u (φ.symm 0) := by rw [hs0]; exact hu
  have hs1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) 1 φ.symm 0 := (hφ.holChart.smooth_symm 0 h0t).of_le (by simp)
  have hus : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 (fun w => u (φ.symm w)) 0 := ContMDiffAt.comp 0 hu' hs1
  exact polBd_of_contDiffAt (contMDiffAt_iff_contDiffAt.1 (((hf.of_le (by simp)) _).comp 0 hus))

end Points

end NodedSurface

/-! ## 3. Integrability and invariance -/

section Invariance

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type} [TopologicalSpace Q]
  [ChartedSpace E Q] {X Y : NodedSurface} {om : Form E Q 2}

/-- The densities of `σ` on `X` are integrable. -/
def NodedSurface.Integrable (X : NodedSurface) (σ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ) : Prop :=
  ∀ _ : Nonempty X.S, SurfIntegrable X.conn σ

theorem integrable_of_densBd {u : X.S → Q} (h : ∀ [Nonempty X.S] (x : X.S), DensBd X.conn (pullOm om u) x) :
    X.Integrable (pullOm om u) := fun _ =>
  surfIntegrable_of_density_le (X := X.conn) (fun _ _ => pullOm_self _) fun x => h x

theorem NodedSurface.surfaceIntegral_of_isEmpty (h : IsEmpty X.S) (σ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ) :
    X.surfaceIntegral σ = 0 := by
  rw [surfaceIntegral, finsum_of_isEmpty]

/-- **The integral does not depend on the values at finitely many points.** -/
theorem surfaceIntegral_congr {σ τ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ} {N : Set X.S} (hN : N.Finite)
    (h : ∀ x ∉ N, σ x = τ x) : X.surfaceIntegral σ = X.surfaceIntegral τ := by
  rcases isEmpty_or_nonempty X.S with he | he
  · rw [X.surfaceIntegral_of_isEmpty he, X.surfaceIntegral_of_isEmpty he]
  · exact surfaceIntegral_congr_finite (X := X.conn) hN h

theorem NodedSurface.Integrable.congr {σ τ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ} (hσ : X.Integrable σ) {N : Set X.S} (hN : N.Finite)
    (h : ∀ x ∉ N, σ x = τ x) : X.Integrable τ := fun he => (hσ he).congr_finite (X := X.conn) hN h

/-- The pull-back of `v*ω` under an isomorphism. -/
theorem pullOm_comp_iso (e : X.Iso Y) (v : Y.S → Q) (x : X.S) :
    pullOm om (fun y => v (e.φ y)) x = (pullOm om v (e.φ x)).bilinearComp (e.D x) (e.D x) := by
  have hφ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) e.φ x := e.φ.mdifferentiable (by simp) x
  by_cases hv : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) v (e.φ x)
  · have h := mfderiv_comp x hv hφ
    have key : ∀ (B : E →L[ℝ] E →L[ℝ] ℝ) (T : E2 →L[ℝ] E) (S : E2 →L[ℝ] E2) (R : E2 →L[ℝ] E), R = T.comp S →
        B.bilinearComp R R = (B.bilinearComp T T).bilinearComp S S := by
      rintro B T S _ rfl; rfl
    exact key _ _ _ _ h
  · have hv' : ¬ MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun y => v (e.φ y)) x := fun h => hv (by
      have h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) e.φ.symm (e.φ x) := e.φ.symm.mdifferentiable (by simp) _
      have h2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun y => v (e.φ y)) (e.φ.symm (e.φ x)) := by
        rwa [e.φ.symm_apply_apply]
      have h3 := h2.comp _ h1
      refine h3.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      simp)
    rw [pullOm_eq_zero (mfderiv_zero_of_not_mdifferentiableAt hv'),
      pullOm_eq_zero (mfderiv_zero_of_not_mdifferentiableAt hv)]
    rfl

theorem preimage_connectedComponent (e : X.Iso Y) (x : X.S) :
    e.φ ⁻¹' connectedComponent (e.φ x) = connectedComponent x := by
  have h := e.φ.toHomeomorph.image_connectedComponentIn (s := univ) (x := x) (mem_univ x)
  simp only [image_univ, connectedComponentIn_univ] at h
  have h2 : e.φ '' connectedComponent x = connectedComponent (e.φ x) := by
    refine Eq.trans h ?_
    rw [show range e.φ.toHomeomorph = univ from e.φ.toHomeomorph.range_coe, connectedComponentIn_univ]
    rfl
  rw [← h2]
  exact preimage_image_eq _ e.φ.injective

theorem indicator_self {S : Type} {σ : S → E2 →L[ℝ] E2 →L[ℝ] ℝ} (h : ∀ y a, σ y a a = 0) (W : Set S) (y : S) (a : E2) :
    W.indicator σ y a a = 0 := by
  by_cases hy : y ∈ W
  · rw [indicator_of_mem hy]; exact h y a
  · rw [indicator_of_notMem hy]; rfl

/-- **Invariance of the area of a component under isomorphisms.** -/
theorem surfaceIntegral_comp_iso (e : X.Iso Y) {v : Y.S → Q} (hY : Y.Integrable (pullOm om v))
    (hX : X.Integrable (pullOm om fun y => v (e.φ y))) (x : X.S) :
    X.surfaceIntegral ((connectedComponent x).indicator (pullOm om fun y => v (e.φ y))) =
      Y.surfaceIntegral ((connectedComponent (e.φ x)).indicator (pullOm om v)) := by
  have hxe : Nonempty X.S := ⟨x⟩
  have hye : Nonempty Y.S := ⟨e.φ x⟩
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  have : LocallyConnectedSpace Y.S := ChartedSpace.locallyConnectedSpace E2 Y.S
  have hcX : IsClopen (connectedComponent x) := isClopen_connectedComponent
  have hcY : IsClopen (connectedComponent (e.φ x)) := isClopen_connectedComponent
  have key : ∀ y : X.S, (connectedComponent x).indicator (pullOm om fun y => v (e.φ y)) y =
      ((connectedComponent (e.φ x)).indicator (pullOm om v) (e.φ y)).bilinearComp (e.D y) (e.D y) := fun y => by
    have hiff : y ∈ connectedComponent x ↔ e.φ y ∈ connectedComponent (e.φ x) := by
      rw [← preimage_connectedComponent e x]; rfl
    by_cases hy : y ∈ connectedComponent x
    · rw [indicator_of_mem hy, indicator_of_mem (hiff.1 hy)]
      exact pullOm_comp_iso e v y
    · rw [indicator_of_notMem hy, indicator_of_notMem (fun h => hy (hiff.2 h))]
      rfl
  refine PartialBihol.surfaceIntegral_eq (X := X.conn) (Y := Y.conn)
    (PartialBihol.ofDiffeo (X := X.conn) (Y := Y.conn) e.φ fun x w => congrArg (fun L : E2 →L[ℝ] E2 => L w) (e.holo x))
    (fun y a => ?_) (SurfIntegrable.indicator (X := Y.conn) (hY hye) hcY) (fun y a => ?_)
    (SurfIntegrable.indicator (X := X.conn) (hX hxe) hcX) (fun y _ => ?_) (fun y hy => (hy (mem_univ y)).elim)
    (K := univ) isClosed_univ (subset_univ _) fun y hy => (hy (mem_univ y)).elim
  · exact indicator_self (fun y a => pullOm_self a) _ y a
  · exact indicator_self (fun y a => pullOm_self a) _ y a
  · exact key y

end Invariance

end SFT
