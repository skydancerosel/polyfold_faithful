import GWMemoir.General.IndexProducts

/-!
# A quotient of sections which represents a functional has no poles

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (Theorem 1.11): the
local step of the duality for line bundles used in the index formula.

* **`exists_radial_cut`**: a cut-off function `β(|w|²)`, `w = ctr y`, supported near `y`, with
  `∂̄β = β' w` and `β' ≤ 0`.
* `hol_factor`: a holomorphic function near `y` which is not zero is `w^a u` with `u(y) ≠ 0`.
* **`exists_quotient`**: let `f`, `ω` be holomorphic sections of line bundles and `ℓ` a functional on
  the forms of a line bundle which vanishes on the image of `D`, with `ℓ(f θ) = ∫ ω θ` for all `θ`;
  then `ω / f` is holomorphic near every point at which `f` is not identically zero.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module Polyfold

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m}

/-! ## 1. A radial cut-off function -/

/-- A smooth decreasing function, `1` for `t ≤ ρ` and `0` for `t ≥ 2ρ`. -/
lemma exists_decreasing_step {ρ : ℝ} (hρ : 0 < ρ) : ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧
    (∀ t ≤ ρ, b t = 1) ∧ (∀ t, 2 * ρ ≤ t → b t = 0) ∧ (∀ t, deriv b t ≤ 0) ∧
      ∃ t, ρ < t ∧ t < 2 * ρ ∧ deriv b t < 0 := by
  let b : ℝ → ℝ := fun t => Real.smoothTransition (2 - t / ρ)
  have hb : ContDiff ℝ ∞ b := Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_id.div_const ρ))
  have h1 : ∀ t ≤ ρ, b t = 1 := fun t ht => Real.smoothTransition.one_of_one_le (by
    have : t / ρ ≤ 1 := (div_le_one hρ).2 ht
    linarith)
  have h2 : ∀ t, 2 * ρ ≤ t → b t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos (by
    have : 2 ≤ t / ρ := (le_div_iff₀ hρ).2 ht
    linarith)
  have hm : Antitone b := fun s t hst => Real.smoothTransition.monotone (by
    have : s / ρ ≤ t / ρ := div_le_div_of_nonneg_right hst hρ.le
    linarith)
  refine ⟨b, hb, h1, h2, fun t => hm.deriv_nonpos, ?_⟩
  obtain ⟨t, ht, h3⟩ := exists_deriv_eq_slope b (a := ρ) (b := 2 * ρ) (by linarith)
    hb.continuous.continuousOn (hb.differentiable (by simp)).differentiableOn
  refine ⟨t, ht.1, ht.2, ?_⟩
  rw [h3, h1 ρ le_rfl, h2 _ le_rfl]
  exact div_neg_of_neg_of_pos (by norm_num) (by linarith)

/-- `∂̄ (b(|w|²)) = b'(|w|²) w`. -/
lemma dbarW_radial {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (w : ℂ) :
    dbarW (fun w : ℂ => ((b (Complex.normSq w) : ℝ) : ℂ)) w =
      ((deriv b (Complex.normSq w) : ℝ) : ℂ) * w := by
  have h0 : HasFDerivAt (fun w : ℂ => Complex.normSq w)
      ((2 * w.re) • Complex.reCLM + (2 * w.im) • Complex.imCLM) w := by
    have h1 := (Complex.reCLM.hasFDerivAt (x := w)).mul (Complex.reCLM.hasFDerivAt (x := w))
    have h2 := (Complex.imCLM.hasFDerivAt (x := w)).mul (Complex.imCLM.hasFDerivAt (x := w))
    refine (h1.add h2).congr_fderiv ?_
    ext v
    change w.re * v.re + w.re * v.re + (w.im * v.im + w.im * v.im) =
      2 * w.re * v.re + 2 * w.im * v.im
    ring
  have h1 := ((hb.differentiable (by simp)) (Complex.normSq w)).hasDerivAt.hasFDerivAt.comp w h0
  have h2 := (Complex.ofRealCLM.hasFDerivAt (x := b (Complex.normSq w))).comp w h1
  have h3 : fderiv ℝ (fun w : ℂ => ((b (Complex.normSq w) : ℝ) : ℂ)) w = _ := h2.fderiv
  rw [dbarW_eq, h3]
  have e : ∀ v : ℂ, (Complex.ofRealCLM.comp ((ContinuousLinearMap.toSpanSingleton ℝ
      (deriv b (Complex.normSq w))).comp ((2 * w.re) • Complex.reCLM + (2 * w.im) • Complex.imCLM))) v
      = (((2 * w.re * v.re + 2 * w.im * v.im) * deriv b (Complex.normSq w) : ℝ) : ℂ) := fun v => rfl
  rw [e, e]
  apply Complex.ext
  · simp; ring
  · simp; ring

lemma normSq_lt_of_norm {w : ℂ} {r : ℝ} (hr : 0 < r) (h : Complex.normSq w < r ^ 2) : ‖w‖ < r := by
  rw [Complex.normSq_eq_norm_sq] at h
  exact lt_of_pow_lt_pow_left₀ 2 hr.le h

/-- **A radial cut-off function near `y`.** -/
theorem exists_radial_cut (y : X.S) {P : X.S → Prop} (hP : ∀ᶠ z in 𝓝 y, P z) :
    ∃ (β β' : X.S → ℝ) (N : Set X.S), (∀ z, SmoothNear β z) ∧ (∀ z, SmoothNear β' z) ∧ IsClosed N ∧
      (∀ z ∈ N, P z ∧ z ∈ (ctr y).source) ∧ (∀ z ∉ N, β z = 0 ∧ β' z = 0) ∧
      (∀ᶠ z in 𝓝 y, β z = 1 ∧ β' z = 0) ∧ (∀ z, β' z ≤ 0) ∧ (∃ z ∈ N, β' z < 0) ∧
      ∀ z ∈ N, surfaceDbar (ctr y) (fun x => (β x : ℂ)) z = (β' z : ℂ) * ctr y z := by
  have hP' : ∀ᶠ w in 𝓝 (0 : ℂ), P ((ctr y).symm w) ∧ w ∈ (ctr y).target := by
    have h1 := tendsto_symm (mem_ctr y)
    rw [ctr_self] at h1
    exact (h1.eventually hP).and ((ctr y).open_target.mem_nhds (zero_mem_ctr y))
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 hP'
  obtain ⟨b, hb, h1, h2, h3, t, h4, h5, h6⟩ := exists_decreasing_step (ρ := (r / 2) ^ 2 / 2)
    (by positivity)
  have h2' : ∀ t, (r / 2) ^ 2 ≤ t → b t = 0 := fun t ht => h2 t (by linarith)
  have hd0 : ∀ t, (r / 2) ^ 2 ≤ t → deriv b t = 0 := by
    have h7 : ∀ t, (r / 2) ^ 2 < t → deriv b t = 0 := fun t ht => by
      have : b =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [lt_mem_nhds ht] with s hs using h2' s hs.le
      rw [this.deriv_eq, deriv_const]
    intro t ht
    have h8 : Tendsto (deriv b) (𝓝[>] t) (𝓝 (deriv b t)) :=
      ((hb.continuous_deriv (by simp)).tendsto t).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique h8 (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs using (h7 s (lt_of_le_of_lt ht hs)).symm
  have hd1 : ∀ᶠ t in 𝓝 (0 : ℝ), deriv b t = 0 := by
    have : ∀ᶠ t in 𝓝 (0 : ℝ), t < (r / 2) ^ 2 / 2 := gt_mem_nhds (by positivity)
    filter_upwards [eventually_eventually_nhds.2 this] with t ht
    have : b =ᶠ[𝓝 t] fun _ => 1 := by filter_upwards [ht] with s hs using h1 s hs.le
    rw [this.deriv_eq, deriv_const]
  let K : Set ℂ := Metric.closedBall 0 (r / 2)
  have hKb : K ⊆ Metric.ball 0 r := Metric.closedBall_subset_ball (by linarith)
  have hKt : K ⊆ (ctr y).target := fun w hw => (hr' w (hKb hw)).2
  let N : Set X.S := (ctr y).symm '' K
  have hN : IsClosed N :=
    ((isCompact_closedBall (0 : ℂ) (r / 2)).image_of_continuousOn
      ((ctr y).continuousOn_symm.mono hKt)).isClosed
  have hNs : ∀ z ∈ N, z ∈ (ctr y).source ∧ ctr y z ∈ K := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨(ctr y).map_target (hKt hw), by rwa [(ctr y).right_inv (hKt hw)]⟩
  have hNc : ∀ z ∈ (ctr y).source, z ∉ N → (r / 2) ^ 2 < Complex.normSq (ctr y z) := by
    intro z hz hzN
    by_contra h
    refine hzN ⟨ctr y z, ?_, (ctr y).left_inv hz⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [Complex.normSq_eq_norm_sq] at h
    exact le_of_sq_le_sq (not_lt.1 h) (by positivity)
  classical
  -- extension by zero
  have key : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → (∀ t, (r / 2) ^ 2 ≤ t → g t = 0) →
      (∀ z, SmoothNear (fun z : X.S => if z ∈ N then g (Complex.normSq (ctr y z)) else 0) z) ∧
        ∀ z ∈ (ctr y).source, (if z ∈ N then g (Complex.normSq (ctr y z)) else 0) =
          g (Complex.normSq (ctr y z)) := by
    intro g hg hg0
    have h7 : ∀ z ∈ (ctr y).source, (if z ∈ N then g (Complex.normSq (ctr y z)) else 0) =
        g (Complex.normSq (ctr y z)) := by
      intro z hz
      by_cases h : z ∈ N
      · rw [if_pos h]
      · rw [if_neg h, hg0 _ (hNc z hz h).le]
    refine ⟨fun z => ?_, h7⟩
    by_cases hz : z ∈ (ctr y).source
    · have h8 : ContDiff ℝ ∞ fun w : ℂ => g (Complex.normSq w) := by
        refine hg.comp ?_
        exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
          (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
      refine ((smoothNear_chart (ctr_hol y) hz).comp_contDiff h8).congr_near ?_
      filter_upwards [(ctr y).open_source.mem_nhds hz] with x hx using (h7 x hx).symm
    · have hzN : z ∉ N := fun h => hz (hNs z h).1
      refine (SmoothNear.const (0 : ℝ)).congr_near ?_
      filter_upwards [hN.isOpen_compl.mem_nhds hzN] with x hx using (if_neg hx).symm
  obtain ⟨k1, k2⟩ := key b hb h2'
  obtain ⟨k3, k4⟩ := key (deriv b) (hb.deriv' ) hd0
  refine ⟨_, _, N, k1, k3, hN, fun z hz => ⟨?_, (hNs z hz).1⟩, fun z hz => ⟨if_neg hz, if_neg hz⟩,
    ?_, fun z => ?_, ?_, fun z hz => ?_⟩
  · have := (hr' _ (hKb (hNs z hz).2)).1
    rwa [(ctr y).left_inv (hNs z hz).1] at this
  · have h7 : Tendsto (fun z => Complex.normSq (ctr y z)) (𝓝 y) (𝓝 0) := by
      have := (Complex.continuous_normSq.continuousAt.comp ((ctr y).continuousAt (mem_ctr y))).tendsto
      simp only [comp_apply, ctr_self, map_zero] at this
      exact this
    have h8 : ∀ᶠ t in 𝓝 (0 : ℝ), t < (r / 2) ^ 2 / 2 := gt_mem_nhds (by positivity)
    filter_upwards [eventually_mem_ctr y, h7.eventually h8, h7.eventually hd1] with z h9 h10 h11
    exact ⟨(k2 z h9).trans (h1 _ h10.le), (k4 z h9).trans h11⟩
  · beta_reduce
    split_ifs
    · exact h3 _
    · exact le_rfl
  · have ht0 : 0 ≤ t := le_trans (by positivity) h4.le
    have hw : ((Real.sqrt t : ℝ) : ℂ) ∈ K := by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg t)]
      exact Real.sqrt_le_iff.2 ⟨by positivity, by linarith⟩
    refine ⟨(ctr y).symm (Real.sqrt t : ℝ), ⟨_, hw, rfl⟩, ?_⟩
    rw [k4 _ ((ctr y).map_target (hKt hw)), (ctr y).right_inv (hKt hw), Complex.normSq_ofReal,
      Real.mul_self_sqrt ht0]
    exact h6
  · have hz' := (hNs z hz).1
    have h7 : (fun w : ℂ => ((if (ctr y).symm w ∈ N then
        b (Complex.normSq (ctr y ((ctr y).symm w))) else 0 : ℝ) : ℂ)) =ᶠ[𝓝 (ctr y z)]
          fun w : ℂ => ((b (Complex.normSq w) : ℝ) : ℂ) := by
      filter_upwards [(ctr y).open_target.mem_nhds ((ctr y).map_source hz')] with w hw
      rw [k2 _ ((ctr y).map_target hw), (ctr y).right_inv hw]
    rw [surfaceDbar, dbarW_congr h7, dbarW_radial hb, k4 z hz']

/-! ## 2. Orders of holomorphic functions -/

/-- A holomorphic function which is not identically zero near `y` is `w^a u` with `u(y) ≠ 0`. -/
lemma hol_factor {f : X.S → ℂ} {y : X.S} (hf : HolAtW f y) (h0 : ¬ ∀ᶠ z in 𝓝 y, f z = 0) :
    ∃ (a : ℕ) (u : X.S → ℂ), HolAtW u y ∧ u y ≠ 0 ∧ ∀ᶠ z in 𝓝 y, f z = ctr y z ^ a * u z := by
  have h1 : AnalyticAt ℂ (fun w => f ((ctr y).symm w)) 0 := hf
  have h2 : analyticOrderAt (fun w => f ((ctr y).symm w)) 0 ≠ ⊤ := by
    intro h
    rw [analyticOrderAt_eq_top, ← ctr_self y] at h
    refine h0 ?_
    filter_upwards [(eventually_chart (mem_ctr y)).2 h, eventually_mem_ctr y] with z h3 h4
    rw [(ctr y).left_inv h4, ctr_self] at h3
    exact h3
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 h2
  obtain ⟨g, hg, hg0, h3⟩ := (h1.analyticOrderAt_eq_natCast).1 ha.symm
  have h3' : ∀ᶠ z in 𝓝 y, f ((ctr y).symm (ctr y z)) = (ctr y z - 0) ^ a • g (ctr y z) := by
    refine (eventually_chart (P := fun w => f ((ctr y).symm w) = (w - 0) ^ a • g w) (mem_ctr y)).2 ?_
    rwa [ctr_self]
  refine ⟨a, fun z => g (ctr y z), FrameSystem.holAtW_comp_ctr (mem_ctr y) (by rwa [ctr_self]),
    by beta_reduce; rwa [ctr_self], ?_⟩
  filter_upwards [h3', eventually_mem_ctr y] with z h4 h5
  rwa [(ctr y).left_inv h5, sub_zero, smul_eq_mul] at h4

lemma HolAtW.inv {f : X.S → ℂ} {y : X.S} (hf : HolAtW f y) (h : f y ≠ 0) :
    HolAtW (fun z => (f z)⁻¹) y :=
  AnalyticAt.inv hf (by rwa [ctr_symm_zero])

lemma HolAtW.pow {f : X.S → ℂ} {y : X.S} (hf : HolAtW f y) (n : ℕ) : HolAtW (fun z => f z ^ n) y :=
  AnalyticAt.pow hf n

/-- `h = h(y) + w h₁`. -/
lemma hol_split {h : X.S → ℂ} {y : X.S} (hh : HolAtW h y) :
    ∃ h₁ : X.S → ℂ, HolAtW h₁ y ∧ ∀ᶠ z in 𝓝 y, h z = h y + ctr y z * h₁ z := by
  obtain ⟨h', h1, h2⟩ := exists_div_stepMat (p := (1 : ℂ →L[ℂ] ℂ)) (one_mul 1)
    (h := fun z => h z - h y) (hh.sub (HolAtW.const _)) (by simp)
  refine ⟨h', h1, h2.mono fun z hz => ?_⟩
  have h3 : stepMat (ctr y) (1 : ℂ →L[ℂ] ℂ) z (h' z) = ctr y z * h' z := by
    simp [stepMat]
  rw [h3] at hz
  linear_combination hz

/-! ## 3. The quotient -/

section Quotient

variable {𝔞 𝔟 𝔤 𝔡 : FrameSystem X ℂ} {T : Finset X.S}

lemma surfaceDbar_mul_real {y z : X.S} (hz : z ∈ (ctr y).source) {f : X.S → ℂ} (hf : HolAtW f z)
    {β : X.S → ℝ} (hβ : SmoothNear β z) :
    surfaceDbar (ctr y) (fun x => (β x : ℂ) * f x) z =
      surfaceDbar (ctr y) (fun x => (β x : ℂ)) z * f z := by
  have hβ' : SmoothNear (fun x => (β x : ℂ)) z :=
    hβ.comp_contDiff (T := fun t : ℝ => (t : ℂ)) Complex.ofRealCLM.contDiff
  have h6 : HolAtW (fun x => f x • ContinuousLinearMap.id ℂ ℂ) z := hf.smul (HolAtW.const _)
  have h7 := dbarW_clm_apply (h := fun w => f ((ctr y).symm w) • ContinuousLinearMap.id ℂ ℂ)
    (f := fun w => (β ((ctr y).symm w) : ℂ)) (z := ctr y z)
    (h6.read (ctr_hol y) hz).differentiableAt (hβ'.differentiableAt (ctr_hol y) hz)
  rw [(ctr y).left_inv hz] at h7
  have e : (fun x => (β x : ℂ) * f x) = fun x => f x * (β x : ℂ) := funext fun x => mul_comm _ _
  rw [e, mul_comm]
  exact h7

/-- The cut-off of the section `(g y) c`. -/
lemma cut_frame_sec (𝔥 : FrameSystem X ℂ) {y : X.S} {β : X.S → ℝ} {N : Set X.S}
    (hβ : ∀ z, SmoothNear β z) (hN : IsClosed N) (h0 : ∀ z ∉ N, β z = 0)
    (htr : ∀ z ∈ N, z ∉ 𝔥.T → ∀ f : X.S → ℂ, SmoothNear f z → 𝔥.SecAt (fun x => 𝔥.g y x (f x)) z)
    (hne : ∀ z ∈ N, z ≠ y → z ∉ 𝔥.T) {c : X.S → ℂ} (hc : ∀ z ∈ N, HolAtW c z) :
    FrameSystem.cutOff 𝔥.T (fun z => β z • 𝔥.g y z (c z)) ∈ 𝔥.sec := by
  refine FrameSystem.cut_sec hβ hN h0 fun z hz => ?_
  by_cases hzy : z = y
  · subst hzy
    exact ⟨c, (hc z hz).smoothNear, Eventually.of_forall fun _ _ => rfl⟩
  · exact htr z hz (hne z hz hzy) c (hc z hz).smoothNear

/-- `D (β (g y) c) = β' (g y) (w c)`. -/
lemma dfun_cut_frame (𝔥 : FrameSystem X ℂ) {y : X.S} {β β' : X.S → ℝ} {N : Set X.S}
    (hβ : ∀ z, SmoothNear β z) (hN : IsClosed N) (h0 : ∀ z ∉ N, β z = 0 ∧ β' z = 0)
    (hs : ∀ z ∈ N, z ∈ (ctr y).source)
    (hdβ : ∀ z ∈ N, surfaceDbar (ctr y) (fun x => (β x : ℂ)) z = (β' z : ℂ) * ctr y z)
    (hd : ∀ z ∈ N, z ∉ 𝔥.T → ∀ η f : X.S → ℂ, SmoothNear f z →
      (∀ᶠ x in 𝓝 z, x ∉ 𝔥.T → η x = 𝔥.g y x (f x)) →
        𝔥.dfun η z = cf y z • 𝔥.g y z (surfaceDbar (ctr y) f z))
    {c : X.S → ℂ} (hc : ∀ z ∈ N, HolAtW c z) (z : X.S) :
    𝔥.dfun (FrameSystem.cutOff 𝔥.T fun z => β z • 𝔥.g y z (c z)) z =
      FrameSystem.cutOff 𝔥.T (fun z => β' z • cf y z • 𝔥.g y z (ctr y z * c z)) z := by
  by_cases hzT : z ∈ 𝔥.T
  · rw [FrameSystem.dfun_of_mem hzT, FrameSystem.cutOff_of_mem hzT]
  rw [FrameSystem.cutOff_of_notMem hzT]
  by_cases hz : z ∈ N
  · have h1 := hd z hz hzT (FrameSystem.cutOff 𝔥.T fun z => β z • 𝔥.g y z (c z))
      (fun x => (β x : ℂ) * c x)
      (((hβ z).comp_contDiff (T := fun t : ℝ => (t : ℂ)) Complex.ofRealCLM.contDiff).smulC
        (hc z hz).smoothNear) (Eventually.of_forall fun x hx => by
          rw [FrameSystem.cutOff_of_notMem hx, ← smul_eq_mul, map_smul, Complex.coe_smul])
    rw [h1, surfaceDbar_mul_real (hs z hz) (hc z hz) (hβ z), hdβ z hz, mul_assoc,
      ← smul_eq_mul (a := (β' z : ℂ)), map_smul, Complex.coe_smul, smul_comm]
  · rw [(h0 z hz).2, zero_smul]
    refine FrameSystem.dfun_eq_zero ?_
    filter_upwards [hN.isOpen_compl.mem_nhds hz] with x hx hxT
    rw [FrameSystem.cutOff_of_notMem hxT, (h0 x hx).1, zero_smul]

/-- **The quotient of the holomorphic sections `ω` and `f` has no pole at `y`**, if `ℓ(f θ) = ∫ ω θ`
for a functional `ℓ` which vanishes on the image of `D`. -/
theorem exists_quotient (hab : IsProd 𝔞 𝔟 𝔤) (hdb : IsProd 𝔡 𝔟 (canAt X T)) {f : 𝔞.sec}
    {om : 𝔡.sec} {l : 𝔤.frm →ₗ[ℂ] ℂ}
    (hl : ∀ η, l (𝔤.D η) = 0) (hfl : ∀ θ, l (hab.mulFrm f θ) = intAt T (hdb.mulFrm om θ))
    {y : X.S} {f₁ om₁ : X.S → ℂ} (hf₁ : HolAtW f₁ y) (hom₁ : HolAtW om₁ y)
    (hf : ∀ᶠ z in 𝓝 y, z ∉ 𝔞.T → f.1 z = 𝔞.g y z (f₁ z))
    (hom : ∀ᶠ z in 𝓝 y, z ∉ 𝔡.T → om.1 z = 𝔡.g y z (om₁ z)) (h0 : ¬ ∀ᶠ z in 𝓝 y, f₁ z = 0) :
    ∃ h : X.S → ℂ, HolAtW h y ∧ ∀ᶠ z in 𝓝 y, om₁ z = f₁ z * h z := by
  have hTb : 𝔟.T = T := hdb.right
  have hTg : 𝔤.T = T := hab.right.symm.trans hTb
  have hTa : 𝔞.T = T := hab.left.trans hTg
  have hTd : 𝔡.T = T := hdb.left
  by_cases hom0 : ∀ᶠ z in 𝓝 y, om₁ z = 0
  · exact ⟨fun _ => 0, HolAtW.const 0, hom0.mono fun z hz => by rw [hz, mul_zero]⟩
  obtain ⟨a, u, hu, hu0, hfu⟩ := hol_factor hf₁ h0
  obtain ⟨b, v, hv, hv0, homv⟩ := hol_factor hom₁ hom0
  have hq : HolAtW (fun z => v z * (u z)⁻¹) y := hv.smul (hu.inv hu0)
  by_cases hba : a ≤ b
  · refine ⟨fun z => ctr y z ^ (b - a) * (v z * (u z)⁻¹),
      ((holAtW_chart (ctr_hol y) (mem_ctr y)).pow _).smul hq, ?_⟩
    filter_upwards [hfu, homv, hu.continuousAt.eventually_ne hu0] with z h1 h2 h3
    have e : ctr y z ^ b = ctr y z ^ a * ctr y z ^ (b - a) := by rw [← pow_add, Nat.add_sub_cancel' hba]
    rw [h1, h2, e]; field_simp
  exfalso
  obtain ⟨m, hm⟩ : ∃ m, a = b + (m + 1) := ⟨a - b - 1, by omega⟩
  obtain ⟨q₁, hq₁, hqq⟩ := hol_split hq
  have hq0 : v y * (u y)⁻¹ ≠ 0 := mul_ne_zero hv0 (inv_ne_zero hu0)
  -- a neighbourhood on which everything holds
  have hP : ∀ᶠ z in 𝓝 y, ((z ∉ T → f.1 z = 𝔞.g y z (f₁ z)) ∧ (z ∉ T → om.1 z = 𝔡.g y z (om₁ z))) ∧
      ((z ∉ T → 𝔞.g y z * 𝔟.g y z = 𝔤.g y z) ∧ (z ∉ T → 𝔡.g y z * 𝔟.g y z = (canAt X T).g y z)) ∧
      ((HolAtW f₁ z ∧ HolAtW q₁ z) ∧ u z ≠ 0 ∧ f₁ z = ctr y z ^ a * u z ∧
        om₁ z = ctr y z ^ b * v z ∧ v z * (u z)⁻¹ = v y * (u y)⁻¹ + ctr y z * q₁ z) ∧
      (z ≠ y → z ∉ T) := by
    filter_upwards [hf, hom, hab.eq y, hdb.eq y, hf₁.eventually, hq₁.eventually,
      hu.continuousAt.eventually_ne hu0, hfu, homv, hqq, eventually_notMem_of_ne T y]
      with z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    exact ⟨⟨fun h => h1 (hTa ▸ h), fun h => h2 (hTd ▸ h)⟩, ⟨fun h => h3 (hTg ▸ h), h4⟩,
      ⟨⟨h5, h6⟩, h7, h8, h9, h10⟩, h11⟩
  have hP2 := ((𝔤.secAt_transfer y).and (𝔟.frmAt_transfer y)).and
    ((((canAt X T).secAt_transfer y).and ((canAt X T).frmAt_transfer y)).and
      ((𝔤.dfun_eq_at y).and ((canAt X T).dfun_eq_at y)))
  obtain ⟨β, β', N, hβ, hβ', hN, hNP, hN0, hβy, hβn, ⟨z₀, hz₀N, hz₀⟩, hdβ⟩ :=
    exists_radial_cut y (hP.and hP2)
  have hs : ∀ z ∈ N, z ∈ (ctr y).source := fun z hz => (hNP z hz).2
  have hκ : ∀ z ∈ N, HolAtW (ctr y) z := fun z hz => holAtW_chart (ctr_hol y) (hs z hz)
  have hNT : ∀ z ∈ N, z ≠ y → z ∉ T := fun z hz => (hNP z hz).1.1.2.2.2
  -- `β'` vanishes near `y`
  obtain ⟨O, hO, hOo, hyO⟩ := mem_nhds_iff.1 hβy
  let N' : Set X.S := N \ O
  have hN' : IsClosed N' := hN.sdiff hOo
  have hN'0 : ∀ z ∉ N', β' z = 0 := fun z hz => by
    by_cases h : z ∈ N
    · exact (hO (by_contra fun h' => hz ⟨h, h'⟩)).2
    · exact (hN0 z h).2
  have hN'y : ∀ z ∈ N', z ≠ y := fun z hz h => hz.2 (h ▸ hyO)
  have hN'T : ∀ z ∈ N', z ∉ T := fun z hz => hNT z hz.1 (hN'y z hz)
  have hN'w : ∀ z ∈ N', ctr y z ≠ 0 := fun z hz => ctr_ne_zero (hs z hz.1) (hN'y z hz)
  have hN'f : ∀ z ∈ N', f₁ z ≠ 0 := fun z hz => by
    obtain ⟨-, h1, h2, -⟩ := (hNP z hz.1).1.1.2.2.1
    rw [h2]; exact mul_ne_zero (pow_ne_zero _ (hN'w z hz)) h1
  -- the section `β g w^m` and its image under `D`
  have hc1 : ∀ z ∈ N, HolAtW (fun z => ctr y z ^ m) z := fun z hz => (hκ z hz).pow m
  have hη := cut_frame_sec 𝔤 hβ hN (fun z hz => (hN0 z hz).1)
    (fun z hz => (hNP z hz).1.2.1.1) (fun z hz h => hTg.symm ▸ hNT z hz h) hc1
  have hDη := dfun_cut_frame 𝔤 hβ hN hN0 hs hdβ (fun z hz => (hNP z hz).1.2.2.2.1) hc1
  -- the form `θ` with `f θ = D η`
  have hθ : FrameSystem.cutOff 𝔟.T (fun z => β' z • cf y z • 𝔟.g y z (ctr y z ^ (m + 1) * (f₁ z)⁻¹)) ∈
      𝔟.frm := by
    refine FrameSystem.cut_frm hβ' hN' hN'0 fun z hz => ?_
    exact (hNP z hz.1).1.2.1.2 (hTb.symm ▸ hN'T z hz) _
      (((hκ z hz.1).pow (m + 1)).smul
        ((hNP z hz.1).1.1.2.2.1.1.1.inv (hN'f z hz))).smoothNear
  -- the forms on the canonical bundle
  have hΩ : FrameSystem.cutOff T (fun z => β' z • cf y z • (canAt X T).g y z 1) ∈ (canAt X T).frm :=
    FrameSystem.cut_frm (𝔤 := canAt X T) hβ' hN' hN'0 fun z hz =>
      (hNP z hz.1).1.2.2.1.2 (hN'T z hz) (fun _ => 1) (SmoothNear.const 1)
  have hc2 : ∀ z ∈ N, HolAtW q₁ z := fun z hz => (hNP z hz).1.1.2.2.1.1.2
  have hσ := cut_frame_sec (canAt X T) hβ hN (fun z hz => (hN0 z hz).1)
    (fun z hz => (hNP z hz).1.2.2.1.1) hNT hc2
  have hDσ := dfun_cut_frame (canAt X T) hβ hN hN0 hs hdβ (fun z hz => (hNP z hz).1.2.2.2.2) hc2
  have e1 : hab.mulFrm f ⟨_, hθ⟩ = 𝔤.D ⟨_, hη⟩ := by
    refine Subtype.ext (funext fun z => ?_)
    refine Eq.trans ?_ (hDη z).symm
    change f.1 z * FrameSystem.cutOff 𝔟.T _ z = _
    by_cases hzT : z ∈ T
    · rw [FrameSystem.cutOff_of_mem (hTb.symm ▸ hzT), FrameSystem.cutOff_of_mem (hTg.symm ▸ hzT),
        mul_zero]
    rw [FrameSystem.cutOff_of_notMem (hTb.symm ▸ hzT), FrameSystem.cutOff_of_notMem (hTg.symm ▸ hzT)]
    by_cases hz : z ∈ N'
    · have h1 := (hNP z hz.1).1.1
      rw [h1.1.1 hzT, ← h1.2.1.1 hzT, mul_smul_comm, mul_smul_comm, ← scalar_mul_apply]
      congr 3
      rw [mul_left_comm, mul_inv_cancel₀ (hN'f z hz), mul_one, pow_succ']
    · rw [hN'0 z hz, zero_smul, zero_smul, mul_zero]
  have e2 : hdb.mulFrm om ⟨_, hθ⟩ = (v y * (u y)⁻¹) • (⟨_, hΩ⟩ : (canAt X T).frm) +
      (canAt X T).D ⟨_, hσ⟩ := by
    refine Subtype.ext (funext fun z => ?_)
    have h2 := hDσ z
    change om.1 z * FrameSystem.cutOff 𝔟.T _ z = (v y * (u y)⁻¹) * FrameSystem.cutOff T _ z +
      (canAt X T).dfun _ z
    rw [h2]
    by_cases hzT : z ∈ T
    · rw [FrameSystem.cutOff_of_mem (hTb.symm ▸ hzT), FrameSystem.cutOff_of_mem hzT,
        FrameSystem.cutOff_of_mem (T' := (canAt X T).T) hzT, mul_zero, mul_zero, add_zero]
    rw [FrameSystem.cutOff_of_notMem (hTb.symm ▸ hzT), FrameSystem.cutOff_of_notMem hzT,
      FrameSystem.cutOff_of_notMem (T' := (canAt X T).T) hzT]
    by_cases hz : z ∈ N'
    · obtain ⟨h1, h3, ⟨-, h4, h5, h6, h7⟩, -⟩ := (hNP z hz.1).1.1
      rw [h1.2 hzT, mul_smul_comm, mul_smul_comm, ← scalar_mul_apply, h3.2 hzT, canAt_g, canAt_g,
        canAt_g]
      have h8 : om₁ z * (ctr y z ^ (m + 1) * (f₁ z)⁻¹) = v y * (u y)⁻¹ + ctr y z * q₁ z := by
        rw [← h7, h5, h6, hm]
        have := hN'w z hz
        field_simp
        rw [pow_add]; ring
      rw [h8]
      simp only [Complex.real_smul, smul_eq_mul]; ring
    · rw [hN'0 z hz, zero_smul, zero_smul, zero_smul, mul_zero, mul_zero, add_zero]
  have e3 : intAt T (⟨_, hΩ⟩ : (canAt X T).frm) ≠ 0 := by
    have h1 : ∀ z ∉ T, ((-(⟨_, hΩ⟩ : (canAt X T).frm)).1 z) =
        ((-β' z * Complex.normSq (coDeriv (ctr y) z) : ℝ) : ℂ) := fun z hz => by
      change -FrameSystem.cutOff T _ z = _
      rw [FrameSystem.cutOff_of_notMem hz, canAt_g, mul_one, cf, smul_eq_mul,
        ← Complex.normSq_eq_conj_mul_self, Complex.real_smul]
      push_cast; ring
    have h2 : z₀ ∈ N' := by_contra fun h => by rw [hN'0 z₀ h] at hz₀; exact lt_irrefl _ hz₀
    have h3 : intAt T (-(⟨_, hΩ⟩ : (canAt X T).frm)) ≠ 0 := by
      refine intAt_ne_zero _ (fun z => ?_) (z₀ := z₀) ?_
      · by_cases hz : z ∈ T
        · have h4 : (-(⟨_, hΩ⟩ : (canAt X T).frm)).1 z = 0 :=
            (-(⟨_, hΩ⟩ : (canAt X T).frm)).2.1 z hz
          rw [h4, Complex.zero_re]
        · rw [h1 z hz, Complex.ofReal_re]
          exact mul_nonneg (neg_nonneg.2 (hβn z)) (Complex.normSq_nonneg _)
      · rw [h1 z₀ (hN'T z₀ h2), Complex.ofReal_re]
        exact mul_pos (neg_pos.2 hz₀)
          (Complex.normSq_pos.2 (coDeriv_ne_zero (ctr_hol y) (hs z₀ hz₀N)))
    rw [map_neg] at h3
    exact neg_ne_zero.1 h3
  have e4 := hfl ⟨_, hθ⟩
  rw [e1, hl, e2, map_add, map_smul, intAt_D, add_zero, smul_eq_mul] at e4
  exact (mul_ne_zero hq0 e3) e4.symm

end Quotient

end GWMemoir.General
