import GWMemoir.General.MeanValueInequality
import GWMemoir.General.SmoothLimits

/-!
# `C^∞_loc` compactness of `J`-holomorphic maps with bounded derivative

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Remark 4.10 (p. 104).

* `SmoothLocConv u v O`: the maps `u k` converge to `v` in `C^∞_loc(O)`, read in charts of `Q`.
* `isJHol_of_local`: being `J`-holomorphic is a local property.
* `HolCover.exists_local_limit`: the limit in one chart ball.
* **`exists_convergent_subsequence`**: a sequence of `J`-holomorphic maps, defined on open sets
  which exhaust `O`, with `|du_k|` bounded on compact subsets of `O`, has a subsequence which
  converges in `C^∞_loc(O)` to a `J`-holomorphic map.
* `SmoothLocConv.tendsto`, **`SmoothLocConv.tendsto_energyDensity`**, `SmoothLocConv.energy_le`:
  convergence of the values and of the energy density, semicontinuity of the energy.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold Topology ContDiff ENNReal
open Set Filter MeasureTheory Metric

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q}

/-- Convergence in `C^∞_loc(O)`: near every point of `O` the maps have values in one chart of `Q`,
and there all derivatives converge uniformly. -/
def SmoothLocConv (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q]
    (u : ℕ → ℂ → Q) (v : ℂ → Q) (O : Set ℂ) : Prop :=
  ∀ z ∈ O, ∃ (q : Q) (r : ℝ), 0 < r ∧ ball z r ⊆ O ∧ MapsTo v (ball z r) (chartAt E q).source ∧
    (∀ᶠ k in atTop, MapsTo (u k) (ball z r) (chartAt E q).source) ∧
    ∀ n : ℕ, TendstoUniformlyOn (fun k => iteratedFDeriv ℝ n (chartRead (E := E) q (u k)))
      (iteratedFDeriv ℝ n (chartRead (E := E) q v)) atTop (ball z r)

/-- Being `J`-holomorphic is a local property. -/
lemma isJHol_of_local {u : ℂ → Q} {O : Set ℂ}
    (h : ∀ z ∈ O, ∃ V, IsOpen V ∧ z ∈ V ∧ IsJHol J u V) : IsJHol J u O := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨V, hV, hzV, hu⟩ := h z hz
    exact (hu.smooth.contMDiffAt (hV.mem_nhds hzV)).contMDiffWithinAt
  · obtain ⟨V, -, hzV, hu⟩ := h z hz
    exact hu.holo z hzV

/-- The first derivatives converge if the iterated derivatives of order one do. -/
lemma tendsto_fderiv_apply {f : ℕ → ℂ → E} {g : ℂ → E} {z : ℂ}
    (h : Tendsto (fun k => iteratedFDeriv ℝ 1 (f k) z) atTop (𝓝 (iteratedFDeriv ℝ 1 g z)))
    (w : ℂ) : Tendsto (fun k => fderiv ℝ (f k) z w) atTop (𝓝 (fderiv ℝ g z w)) := by
  have h1 := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => ℂ) E
    (fun _ => w)).continuous.tendsto _).comp h
  simpa [Function.comp_def, iteratedFDeriv_one_apply] using h1

/-- **The limit in one chart ball.** -/
theorem HolCover.exists_local_limit [T2Space Q] (Λ : HolCover om J) {q : Q} (hq : q ∈ Λ.I) {d : ℂ}
    {r r' B : ℝ} (hr : 0 ≤ r) (hr' : r' < r) (hB : r * B ≤ Λ.ρ) {u : ℕ → ℂ → Q}
    {O : ℕ → Set ℂ} (hO : ∀ k, IsOpen (O k)) (hu : ∀ k, IsJHol J (u k) (O k))
    (hsub : ∀ k, closedBall d r ⊆ O k) (hst : ∀ k, u k d ∈ Λ.start q)
    (hb : ∀ k, ∀ z ∈ closedBall d r, Real.sqrt (energyDensity om J (u k) z) ≤ B)
    {D : Set ℂ} (hD : Dense D) (hc : ∀ z ∈ D, ∃ x, Tendsto (fun k => u k z) atTop (𝓝 x)) :
    ∃ f : ℂ → E, IsLocalCurve (chartJ J q) (ball d r') f ∧
      MapsTo f (ball d r') (chartAt E q).target ∧
      (∀ k, MapsTo (u k) (ball d r) (chartAt E q).source) ∧
      (∀ n : ℕ, TendstoUniformlyOn (fun k => iteratedFDeriv ℝ n (chartRead (E := E) q (u k)))
        (iteratedFDeriv ℝ n f) atTop (ball d r')) ∧
      ∀ z ∈ ball d r', Tendsto (fun k => u k z) atTop (𝓝 ((chartAt E q).symm (f z))) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set e := chartAt E q with he
  have hR := (Λ.dom q hq).pos
  have hcap := fun k => HolCover.capture_closedBall hq (hO k) (hu k) hr (hsub k) (hst k) (hb k) hB
  have hin : ∀ k, ∀ z ∈ ball d r, u k z ∈ Λ.inner q := fun k z hz =>
    (hcap k z (ball_subset_closedBall hz)).1
  have hsrc : ∀ k, MapsTo (u k) (ball d r) e.source := fun k z hz => (hin k z hz).1
  have hbO : ∀ k, ball d r ⊆ O k := fun k => ball_subset_closedBall.trans (hsub k)
  have hloc : ∀ k, IsLocalCurve (chartJ J q) (ball d r) (chartRead (E := E) q (u k)) := fun k =>
    ((hu k).mono (hbO k)).isLocalCurve isOpen_ball (hsrc k)
  have hmK : ∀ k, MapsTo (chartRead (E := E) q (u k)) (ball d r)
      (closedBall (chartAt E q q) (Λ.R q / 2)) := fun k z hz => HolCover.mem_half hq (hin k z hz)
  have hv : ∀ k, ∀ z ∈ ball d r,
      ‖frameVec (chartJ J q) (chartAt E q q) (chartRead (E := E) q (u k)) z‖ ≤ Λ.M * B :=
    fun k z hz => ((HolCover.frameVec_compare hq (hO k) (hu k) (hbO k hz) (hsrc k hz)
      (hmK k hz)).1).trans
      (mul_le_mul_of_nonneg_left (hb k z (ball_subset_closedBall hz)) Λ.M_pos.le)
  have hrr : ball d r' ⊆ ball d r := ball_subset_ball hr'.le
  have hbd : ∀ n : ℕ, ∃ C : ℝ, ∀ k, ∀ z ∈ ball d r',
      ‖iteratedFDeriv ℝ n (chartRead (E := E) q (u k)) z‖ ≤ C := fun n => by
    obtain ⟨C, -, hC⟩ := exists_curve_iteratedFDeriv_bound_of_le (Λ.dom q hq).dom
      (isCompact_closedBall _ _) (Λ.dom q hq).half_sub (Λ.M * B) n hr'
    exact ⟨C, fun k => hC _ d (hloc k) (hmK k) (hv k)⟩
  have hsm : ∀ k, ContDiffOn ℝ ∞ (chartRead (E := E) q (u k)) (ball d r') := fun k =>
    (hloc k).smooth.mono hrr
  -- pointwise convergence
  have hptD : ∀ z ∈ ball d r' ∩ D, ∃ a, Tendsto (fun k => chartRead (E := E) q (u k) z) atTop
      (𝓝 a) := by
    rintro z ⟨hz, hzD⟩
    obtain ⟨x, hx⟩ := hc z hzD
    have hxi : x ∈ Λ.inner q := (HolCover.isClosed_inner hq).mem_of_tendsto hx
      (Eventually.of_forall fun k => hin k z (hrr hz))
    exact ⟨e x, (e.continuousAt hxi.1).tendsto.comp hx⟩
  obtain ⟨C₁, hC₁⟩ := hbd 1
  have hlip := fun k => lipschitz_of_fderiv_bound (f := chartRead (E := E) q (u k))
    (f' := fderiv ℝ (chartRead (E := E) q (u k))) (C := C₁)
    (fun z hz => (((hsm k).contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt) fun z hz => by
        have := hC₁ k z hz
        rwa [norm_iteratedFDeriv_one] at this
  have hpt : ∀ z ∈ ball d r', ∃ a, Tendsto (fun k => chartRead (E := E) q (u k) z) atTop (𝓝 a) :=
    fun z hz => exists_tendsto_of_dense (hD.open_subset_closure_inter isOpen_ball) hlip hptD hz
  choose! f hf using hpt
  obtain ⟨hfs, hfu⟩ := smooth_limit hsm hbd hf
  have hfK : MapsTo f (ball d r') (closedBall (e q) (Λ.R q / 4)) := fun z hz =>
    isClosed_closedBall.mem_of_tendsto (hf z hz)
      (Eventually.of_forall fun k => (hin k z (hrr hz)).2)
  have hft : MapsTo f (ball d r') e.target := fun z hz =>
    (Λ.dom q hq).sub (closedBall_subset_ball (by linarith) (hfK hz))
  refine ⟨f, ⟨hfs, fun z hz => ?_⟩, hft, hsrc, hfu, fun z hz => ?_⟩
  · have h1 := (hfu 1).tendsto_at hz
    have h2 := tendsto_fderiv_apply h1 Complex.I
    have h3 := tendsto_fderiv_apply h1 1
    have h4 : Tendsto (fun k => chartJ J q (chartRead (E := E) q (u k) z)) atTop
        (𝓝 (chartJ J q (f z))) :=
      ((contDiffOn_chartJ J q).continuousOn.continuousAt
        (e.open_target.mem_nhds (hft hz))).tendsto.comp (hf z hz)
    have h5 : Tendsto (fun k => chartJ J q (chartRead (E := E) q (u k) z)
        (fderiv ℝ (chartRead (E := E) q (u k)) z 1)) atTop (𝓝 (chartJ J q (f z) (fderiv ℝ f z 1))) :=
      (isBoundedBilinearMap_apply.continuous.tendsto _).comp (h4.prodMk_nhds h3)
    refine tendsto_nhds_unique h2 (h5.congr fun k => ?_)
    exact ((hloc k).holo z (hrr hz)).symm
  · have h1 := (e.continuousAt_symm (hft hz)).tendsto.comp (hf z hz)
    refine h1.congr fun k => ?_
    exact e.left_inv (hsrc k (hrr hz))

lemma eventually_atTop_of_shift {P : ℕ → Prop} (N : ℕ) (h : ∀ᶠ k in atTop, P (k + N)) :
    ∀ᶠ k in atTop, P k := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 h
  refine eventually_atTop.2 ⟨M + N, fun k hk => ?_⟩
  have := hM (k - N) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at this

lemma tendstoUniformlyOn_of_shift {G : Type*} [PseudoMetricSpace G] {g : ℕ → ℂ → G} {g₀ : ℂ → G}
    {S : Set ℂ} (N : ℕ) (h : TendstoUniformlyOn (fun k => g (k + N)) g₀ atTop S) :
    TendstoUniformlyOn g g₀ atTop S := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  exact fun ε hε => eventually_atTop_of_shift N (h ε hε)

/-- **`C^∞_loc` compactness.**  Let `u k` be `J`-holomorphic on open sets `O k` such that every
compact subset of `O` lies in `O k` for large `k`, and suppose that `|du_k|` is bounded on compact
subsets of `O`.  Then a subsequence converges in `C^∞_loc(O)` to a `J`-holomorphic map. -/
theorem exists_convergent_subsequence [CompactSpace Q] [T2Space Q] (ht : IsTame om J)
    {O : Set ℂ} (hO : IsOpen O) {Ok : ℕ → Set ℂ} (hOk : ∀ k, IsOpen (Ok k)) {u : ℕ → ℂ → Q}
    (hu : ∀ k, IsJHol J (u k) (Ok k))
    (hex : ∀ K ⊆ O, IsCompact K → ∀ᶠ k in atTop, K ⊆ Ok k)
    (hb : ∀ K ⊆ O, IsCompact K → ∃ B : ℝ, ∀ᶠ k in atTop, ∀ z ∈ K,
      Real.sqrt (energyDensity om J (u k) z) ≤ B) :
    ∃ (φ : ℕ → ℕ) (v : ℂ → Q), StrictMono φ ∧ IsJHol J v O ∧
      SmoothLocConv E (fun k => u (φ k)) v O := by
  obtain ⟨Λ⟩ := exists_holCover ht
  have : SecondCountableTopology Q := ChartedSpace.secondCountable_of_sigmaCompact E Q
  -- convergence on a countable dense set
  set D := TopologicalSpace.denseSeq ℂ
  obtain ⟨x, -, φ, hφ, hx⟩ := (isCompact_univ (X := ℕ → Q)).tendsto_subseq
    (x := fun k i => u k (D i)) fun _ => mem_univ _
  have hDd : Dense (range D) := TopologicalSpace.denseRange_denseSeq ℂ
  have hDc : ∀ i, Tendsto (fun k => u (φ k) (D i)) atTop (𝓝 (x i)) := fun i =>
    (tendsto_pi_nhds.1 hx) i
  -- the local limits
  have key : ∀ z₀ ∈ O, ∃ (q : Q) (r : ℝ) (f : ℂ → E), 0 < r ∧ ball z₀ r ⊆ O ∧
      IsLocalCurve (chartJ J q) (ball z₀ r) f ∧ MapsTo f (ball z₀ r) (chartAt E q).target ∧
      (∀ᶠ k in atTop, MapsTo (u (φ k)) (ball z₀ r) (chartAt E q).source) ∧
      (∀ n : ℕ, TendstoUniformlyOn
        (fun k => iteratedFDeriv ℝ n (chartRead (E := E) q (u (φ k))))
        (iteratedFDeriv ℝ n f) atTop (ball z₀ r)) ∧
      ∀ z ∈ ball z₀ r, Tendsto (fun k => u (φ k) z) atTop (𝓝 ((chartAt E q).symm (f z))) := by
    intro z₀ hz₀
    obtain ⟨R₁, hR₁, hR₁O⟩ := Metric.isOpen_iff.1 hO z₀ hz₀
    set R₀ := R₁ / 2 with hR₀
    have hR₀0 : 0 < R₀ := by positivity
    have hK : closedBall z₀ R₀ ⊆ O := (closedBall_subset_ball (by linarith)).trans hR₁O
    obtain ⟨B₀, hB₀⟩ := hb _ hK (isCompact_closedBall _ _)
    set B := |B₀| + 1 with hBdef
    have hB0 : 0 < B := by positivity
    have hBB : B₀ ≤ B := by linarith [le_abs_self B₀]
    set r := min (R₀ / 2) (Λ.ρ / B) with hrdef
    have hr0 : 0 < r := lt_min (by positivity) (div_pos Λ.ρ_pos hB0)
    have hrB : r * B ≤ Λ.ρ := by rw [← le_div_iff₀ hB0]; exact min_le_right _ _
    have hrR : r ≤ R₀ / 2 := min_le_left _ _
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hDd.exists_dist_lt z₀ (ε := r / 4) (by positivity)
    have hdist : dist (D i) z₀ < r / 4 := by rwa [dist_comm]
    have hsub : closedBall (D i) r ⊆ closedBall z₀ R₀ :=
      closedBall_subset_closedBall' (by linarith)
    obtain ⟨q, hq, hst⟩ := Λ.exists_start (x i)
    have hso : IsOpen (Λ.start q) := (chartAt E q).isOpen_inter_preimage isOpen_ball
    have hev : ∀ᶠ k in atTop, u (φ k) (D i) ∈ Λ.start q ∧ closedBall (D i) r ⊆ Ok (φ k) ∧
        ∀ z ∈ closedBall (D i) r, Real.sqrt (energyDensity om J (u (φ k)) z) ≤ B := by
      filter_upwards [(hDc i).eventually_mem (hso.mem_nhds hst),
        hφ.tendsto_atTop.eventually (hex _ hK (isCompact_closedBall _ _)),
        hφ.tendsto_atTop.eventually hB₀] with k h1 h2 h3
      exact ⟨h1, hsub.trans h2, fun z hz => (h3 z (hsub hz)).trans hBB⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    have hN' : ∀ k, N ≤ k + N := fun k => Nat.le_add_left _ _
    obtain ⟨f, hf1, hf2, hf3, hf4, hf5⟩ := Λ.exists_local_limit hq (d := D i) (r := r)
      (r' := r / 2) hr0.le (by linarith) hrB (u := fun k => u (φ (k + N)))
      (O := fun k => Ok (φ (k + N))) (fun k => hOk _) (fun k => hu _)
      (fun k => (hN _ (hN' k)).2.1) (fun k => (hN _ (hN' k)).1) (fun k => (hN _ (hN' k)).2.2)
      hDd (by
        rintro _ ⟨j, rfl⟩
        exact ⟨x j, (tendsto_add_atTop_iff_nat (f := fun k => u (φ k) (D j)) N).2 (hDc j)⟩)
    have hs1 : ball z₀ (r / 4) ⊆ ball (D i) (r / 2) :=
      ball_subset_ball' (by rw [dist_comm]; linarith)
    have hs2 : ball (D i) (r / 2) ⊆ ball (D i) r := ball_subset_ball (by linarith)
    refine ⟨q, r / 4, f, by positivity,
      (hs1.trans hs2).trans (ball_subset_closedBall.trans (hsub.trans hK)),
      ⟨hf1.smooth.mono hs1, fun z hz => hf1.holo z (hs1 hz)⟩, hf2.mono_left hs1,
      eventually_atTop_of_shift N (Eventually.of_forall fun k =>
        (hf3 k).mono_left (hs1.trans hs2)),
      fun n => tendstoUniformlyOn_of_shift N ((hf4 n).mono hs1), fun z hz => ?_⟩
    exact (tendsto_add_atTop_iff_nat (f := fun k => u (φ k) z) N).1 (hf5 z (hs1 hz))
  -- the limit
  classical
  have : Nonempty Q := ⟨x 0⟩
  have hlim : ∀ z ∈ O, ∃ a, Tendsto (fun k => u (φ k) z) atTop (𝓝 a) := fun z hz => by
    obtain ⟨q, r, f, hr, -, -, -, -, -, h⟩ := key z hz
    exact ⟨_, h z (mem_ball_self hr)⟩
  choose! v hv using hlim
  have hvf : ∀ {z₀ : ℂ} {q : Q} {r : ℝ} {f : ℂ → E}, ball z₀ r ⊆ O →
      (∀ z ∈ ball z₀ r, Tendsto (fun k => u (φ k) z) atTop (𝓝 ((chartAt E q).symm (f z)))) →
      ∀ z ∈ ball z₀ r, v z = (chartAt E q).symm (f z) := fun hs h z hz =>
    tendsto_nhds_unique (hv z (hs hz)) (h z hz)
  refine ⟨φ, v, hφ, isJHol_of_local fun z₀ hz₀ => ?_, fun z₀ hz₀ => ?_⟩
  · obtain ⟨q, r, f, hr, hrO, h1, h2, -, -, h5⟩ := key z₀ hz₀
    exact ⟨ball z₀ r, isOpen_ball, mem_ball_self hr,
      (isJHol_of_isLocalCurve isOpen_ball h1 h2).congr isOpen_ball (hvf hrO h5)⟩
  · obtain ⟨q, r, f, hr, hrO, h1, h2, h3, h4, h5⟩ := key z₀ hz₀
    have hvf' := hvf hrO h5
    refine ⟨q, r, hr, hrO, fun z hz => ?_, h3, fun n => (h4 n).congr_right fun z hz => ?_⟩
    · rw [hvf' z hz]; exact (chartAt E q).map_target (h2 hz)
    · have h6 : f =ᶠ[𝓝 z] chartRead (E := E) q v := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        rw [chartRead, hvf' w hw, (chartAt E q).right_inv (h2 hw)]
      exact (h6.iteratedFDeriv ℝ n).self_of_nhds

/-! ## Consequences of the convergence -/

namespace SmoothLocConv

variable {u : ℕ → ℂ → Q} {v : ℂ → Q} {O : Set ℂ}

lemma mono (h : SmoothLocConv E u v O) {O' : Set ℂ} (hO' : IsOpen O') (hs : O' ⊆ O) :
    SmoothLocConv E u v O' := by
  intro z hz
  obtain ⟨q, r, hr, -, h1, h2, h3⟩ := h z (hs hz)
  obtain ⟨s, hs0, hsO⟩ := Metric.isOpen_iff.1 hO' z hz
  have h4 : ball z (min r s) ⊆ ball z r := ball_subset_ball (min_le_left _ _)
  exact ⟨q, min r s, lt_min hr hs0, (ball_subset_ball (min_le_right _ _)).trans hsO,
    h1.mono_left h4, h2.mono fun k hk => hk.mono_left h4, fun n => (h3 n).mono h4⟩

lemma tendsto_chartRead {q : Q} {z : ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ n : ℕ, TendstoUniformlyOn (fun k => iteratedFDeriv ℝ n (chartRead (E := E) q (u k)))
      (iteratedFDeriv ℝ n (chartRead (E := E) q v)) atTop (ball z r)) :
    Tendsto (fun k => chartRead (E := E) q (u k) z) atTop (𝓝 (chartRead (E := E) q v z)) := by
  have h1 := (h 0).tendsto_at (mem_ball_self hr)
  have h2 := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℂ) E 0).continuous.tendsto _).comp
    h1
  simpa [Function.comp_def] using h2

/-- The values converge. -/
theorem tendsto (h : SmoothLocConv E u v O) {z : ℂ} (hz : z ∈ O) :
    Tendsto (fun k => u k z) atTop (𝓝 (v z)) := by
  obtain ⟨q, r, hr, -, h1, h2, h3⟩ := h z hz
  have h4 := ((chartAt E q).continuousAt_symm ((chartAt E q).map_source
    (h1 (mem_ball_self hr)))).tendsto.comp (tendsto_chartRead hr h3)
  rw [(chartAt E q).left_inv (h1 (mem_ball_self hr))] at h4
  refine h4.congr' ?_
  filter_upwards [h2] with k hk
  exact (chartAt E q).left_inv (hk (mem_ball_self hr))

/-- **The energy density converges.** -/
theorem tendsto_energyDensity (h : SmoothLocConv E u v O) (hO : IsOpen O) (hv : IsJHol J v O)
    {Ok : ℕ → Set ℂ} (hOk : ∀ k, IsOpen (Ok k)) (hu : ∀ k, IsJHol J (u k) (Ok k)) {z : ℂ}
    (hz : z ∈ O) (hzk : ∀ᶠ k in atTop, z ∈ Ok k) :
    Tendsto (fun k => energyDensity om J (u k) z) atTop (𝓝 (energyDensity om J v z)) := by
  obtain ⟨q, r, hr, -, h1, h2, h3⟩ := h z hz
  have hzr := mem_ball_self (x := z) hr
  have h4 := tendsto_chartRead hr h3
  have h5 := tendsto_fderiv_apply ((h3 1).tendsto_at hzr) 1
  have h6 : ContinuousAt (fun p : E × E => chartSq om J q p.1 p.2)
      (chartRead (E := E) q v z, fderiv ℝ (chartRead (E := E) q v) z 1) :=
    (contDiffOn_chartSq om J q).continuousOn.continuousAt
      (((chartAt E q).open_target.prod isOpen_univ).mem_nhds
        ⟨(chartAt E q).map_source (h1 hzr), mem_univ _⟩)
  have h7 := h6.tendsto.comp (h4.prodMk_nhds h5)
  rw [hv.energyDensity_eq_chartSq hO hz (h1 hzr)]
  refine h7.congr' ?_
  filter_upwards [h2, hzk] with k hk hk'
  exact ((hu k).energyDensity_eq_chartSq (hOk k) hk' (hk hzr)).symm

/-- **Semicontinuity of the energy.** -/
theorem energy_le (h : SmoothLocConv E u v O) (hO : IsOpen O) (hv : IsJHol J v O)
    {Ok : ℕ → Set ℂ} (hOk : ∀ k, IsOpen (Ok k)) (hu : ∀ k, IsJHol J (u k) (Ok k)) {A : Set ℂ}
    (hA : MeasurableSet A) (hAO : A ⊆ O) (hAk : ∀ᶠ k in atTop, A ⊆ Ok k) {C : ℝ≥0∞}
    (hC : ∀ᶠ k in atTop, energy om J (u k) A ≤ C) : energy om J v A ≤ C := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hAk.and hC)
  set F : ℕ → ℂ → ℝ≥0∞ := fun k z => ENNReal.ofReal (energyDensity om J (u (k + N)) z) with hF
  have hN' : ∀ k, N ≤ k + N := fun k => Nat.le_add_left _ _
  have hm : ∀ k, AEMeasurable (F k) (volume.restrict A) := fun k =>
    (((hu (k + N)).continuousOn_energyDensity (hOk _)).mono (hN _ (hN' k)).1).aemeasurable hA
      |>.ennreal_ofReal
  have h1 : energy om J v A = ∫⁻ z in A, liminf (fun k => F k z) atTop := by
    refine setLIntegral_congr_fun hA fun z hz => ?_
    have h2 := h.tendsto_energyDensity (om := om) hO hv hOk hu (hAO hz)
      (hAk.mono fun k hk => hk hz)
    exact ((ENNReal.continuous_ofReal.tendsto _).comp
      ((tendsto_add_atTop_iff_nat N).2 h2)).liminf_eq.symm
  rw [h1]
  refine (lintegral_liminf_le' hm).trans ?_
  refine (liminf_le_liminf (Eventually.of_forall fun k => (hN _ (hN' k)).2)).trans ?_
  simp

end SmoothLocConv

end GWMemoir.General
