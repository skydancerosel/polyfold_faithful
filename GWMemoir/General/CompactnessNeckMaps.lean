import GWMemoir.General.CompactnessNeckGluing
import GWMemoir.General.BubbleTreeCompactness

/-!
# Holomorphic maps on long necks, read in a chart of the target

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.9 and Remark 4.10.

Let `f_n` be `J`-holomorphic maps on the annuli `|c_n| < |z| < 1`, `c_n → 0`, which converge for `z ≠ 0` to a map `f`
continuous at `0`, such that no energy is lost on the necks.  Then the necks are mapped near `f(0)`, and in a chart `ψ` of
`Q` at `f(0)` and in the coordinates `z = e^{-2π(s + it)}` all derivatives decay with every rate `μ < 2π`.

* `norm_iteratedFDeriv_comp_le_linear`: the derivatives of `T ∘ g`, if those of `g` are at most `B e`, `e ≤ 1`.
* `exists_chart_transfer`: the change from the charts of a finite covering to the chart `ψ`.
* `exists_capture`: short displacements in the charts of the covering stay in a neighbourhood of `f(0)`.
* **`exists_neck_values`**, **`exists_neck_derivatives`**: the statement above on `S ≤ s ≤ R_n/2 + 1`, `|c_n| = e^{-2πR_n}`,
  or on `s ≥ S` for `c_n = 0`.
* **`neckReading_of_smooth`**: the case of one map, smooth near `0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter MeasureTheory Metric

noncomputable section

namespace GWMemoir.General

/-! ## 1. Derivatives of compositions -/

section Comp

variable {A F G : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The chain rule estimate at a point. -/
theorem norm_iteratedFDeriv_comp_le_at {g : F → G} {f : A → F} {x : A} (hg : ContDiffAt ℝ ∞ g (f x))
    (hf : ContDiffAt ℝ ∞ f x) (n : ℕ) {C D : ℝ} (hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ n.factorial * C * D ^ n := by
  obtain ⟨T, hT, hTo, hxT⟩ := _root_.mem_nhds_iff.1 ((hg.of_le (leInfty n)).eventually (by simp))
  have h1 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ n f y ∧ f y ∈ T :=
    ((hf.of_le (leInfty n)).eventually (by simp)).and (hf.continuousAt.preimage_mem_nhds (hTo.mem_nhds hxT))
  obtain ⟨S, hS, hSo, hxS⟩ := _root_.mem_nhds_iff.1 h1
  have h2 := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (N := n) (n := n) (g := g) (f := f) (s := S) (t := T) (x := x)
    (C := C) (D := D) (fun y hy => (show ContDiffAt ℝ n g y from hT hy).contDiffWithinAt) (fun y hy => (hS hy).1.contDiffWithinAt) le_rfl
    hTo.uniqueDiffOn hSo.uniqueDiffOn (fun y hy => (hS hy).2) hxS
    (fun i hi => by rw [iteratedFDerivWithin_of_isOpen i hTo hxT]; exact hC i hi)
    (fun i h1 hi => by rw [iteratedFDerivWithin_of_isOpen i hSo hxS]; exact hD i h1 hi)
  rwa [iteratedFDerivWithin_of_isOpen n hSo hxS] at h2

/-- **If the derivatives of order `1, …, n` of `f` are at most `B e` with `e ≤ 1`, so are those of `g ∘ f`**, up to a
constant. -/
theorem norm_iteratedFDeriv_comp_le_linear {g : F → G} {f : A → F} {x : A} (hg : ContDiffAt ℝ ∞ g (f x))
    (hf : ContDiffAt ℝ ∞ f x) {n : ℕ} (hn : 1 ≤ n) {C B e : ℝ} (hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hB : 1 ≤ B) (he : 0 ≤ e) (he1 : e ≤ 1) (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ B * e) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ n.factorial * C * B ^ n * e := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set r := e ^ (1 / (n : ℝ)) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg he _
  have hr1 : r ≤ 1 := Real.rpow_le_one he he1 (by positivity)
  have hrn : r ^ n = e := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul he, one_div, inv_mul_cancel₀ hn0.ne', Real.rpow_one]
  have h := norm_iteratedFDeriv_comp_le_at hg hf n (D := B * r) hC fun i h1 hi => by
    refine (hD i h1 hi).trans ?_
    rw [mul_pow]
    refine mul_le_mul (le_self_pow₀ hB (by omega)) ?_ he (by positivity)
    rw [← hrn]; exact pow_le_pow_of_le_one hr0 hr1 hi
  refine h.trans (le_of_eq ?_)
  rw [mul_pow, hrn]; ring

/-- Composition with a linear map. -/
lemma norm_iteratedFDeriv_comp_clm_le {g : F → G} (T : A →L[ℝ] F) {x : A} (hg : ContDiffAt ℝ ∞ g (T x)) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => g (T y)) x‖ ≤ ‖iteratedFDeriv ℝ n g (T x)‖ * ‖T‖ ^ n := by
  obtain ⟨U, hU, hUo, hxU⟩ := _root_.mem_nhds_iff.1 ((hg.of_le (leInfty n)).eventually (by simp))
  have hVo : IsOpen (T ⁻¹' U) := hUo.preimage T.continuous
  have h := T.iteratedFDerivWithin_comp_right (f := g) (s := U) (n := n)
    (fun y hy => (show ContDiffAt ℝ n g y from hU hy).contDiffWithinAt) hUo.uniqueDiffOn hVo.uniqueDiffOn (x := x) hxU (i := n) le_rfl
  rw [iteratedFDerivWithin_of_isOpen n hVo (show x ∈ T ⁻¹' U from hxU), iteratedFDerivWithin_of_isOpen n hUo hxU] at h
  change ‖iteratedFDeriv ℝ n (g ∘ T) x‖ ≤ _
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (le_of_eq ?_)
  simp

end Comp

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q}

/-! ## 2. The charts of the covering and the chart `ψ` -/

/-- **From the charts of the covering to the chart `ψ`.**  Let `K` be a compact subset of the domain of `ψ`.  If the
derivatives of `f`, read in one of the charts of the covering, are at most `B e` at `ζ`, and `f(ζ) ∈ K`, then those of
`ψ ∘ f` are at most `C e`. -/
theorem exists_chart_transfer [T2Space Q] (Λ : ActionCover om J) {ψ : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {K : Set Q} (hK : IsCompact K) (hKψ : K ⊆ ψ.source) (n : ℕ)
    {B : ℝ} (hB : 1 ≤ B) : ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ Λ.I, ∀ (f : ℂ → Q) (O : Set ℂ) (ζ : ℂ) (e : ℝ), IsOpen O → ζ ∈ O →
      IsJHol J f O → f ζ ∈ Λ.inner q → f ζ ∈ K → 0 ≤ e → e ≤ 1 →
      (∀ i ≤ n, ‖iteratedFDeriv ℝ i (fderiv ℝ (chartRead (E := E) q f)) ζ‖ ≤ B * e) →
      ‖iteratedFDeriv ℝ (n + 1) (fun z => ψ (f z)) ζ‖ ≤ C * e := by
  -- the changes of charts are bounded on compact sets
  have key : ∀ q ∈ Λ.I, ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ closedBall (chartAt E q q) (Λ.R q / 2), (chartAt E q).symm y ∈ K →
      ContDiffAt ℝ ∞ (ψ ∘ (chartAt E q).symm) y ∧
      ∀ i ≤ n + 1, ‖iteratedFDeriv ℝ i (ψ ∘ (chartAt E q).symm) y‖ ≤ C := by
    intro q hq
    have hsub : closedBall (chartAt E q q) (Λ.R q / 2) ⊆ (chartAt E q).target :=
      (Λ.dom q hq).half_sub.trans (Λ.dom q hq).sub
    set K' := closedBall (chartAt E q q) (Λ.R q / 2) ∩ (chartAt E q).symm ⁻¹' K with hK'
    have hK'c : IsCompact K' := by
      refine (isCompact_closedBall _ _).of_isClosed_subset ?_ inter_subset_left
      exact ((chartAt E q).continuousOn_symm.mono hsub).preimage_isClosed_of_isClosed isClosed_closedBall hK.isClosed
    have hsm : ∀ y ∈ K', ContDiffAt ℝ ∞ (ψ ∘ (chartAt E q).symm) y := fun y hy => by
      have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (ψ ∘ (chartAt E q).symm) y :=
        ((contMDiffAt_of_mem_maximalAtlas hψ (hKψ hy.2)).comp y
          (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q) (hsub hy.1)))
      exact h1.contDiffAt
    have hb : ∀ i : ℕ, ∃ C : ℝ, ∀ y ∈ K', ‖iteratedFDeriv ℝ i (ψ ∘ (chartAt E q).symm) y‖ ≤ C := fun i =>
      hK'c.exists_bound_of_continuousOn fun y hy =>
        ((hsm y hy).iteratedFDeriv_right (m := 0) (i := i) (by exact_mod_cast le_top)).continuousAt.continuousWithinAt
    choose C hC using hb
    refine ⟨∑ i ∈ Finset.range (n + 2), |C i|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun y h1 h2 =>
      ⟨hsm y ⟨h1, h2⟩, fun i hi => (hC i y ⟨h1, h2⟩).trans ((le_abs_self _).trans ?_)⟩⟩
    exact Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
  obtain ⟨C, hC, h⟩ := exists_uniform_const Λ.I (P := fun q C => ∀ y ∈ closedBall (chartAt E q q) (Λ.R q / 2),
      (chartAt E q).symm y ∈ K → ContDiffAt ℝ ∞ (ψ ∘ (chartAt E q).symm) y ∧
        ∀ i ≤ n + 1, ‖iteratedFDeriv ℝ i (ψ ∘ (chartAt E q).symm) y‖ ≤ C)
    (fun q C C' hCC h y h1 h2 => ⟨(h y h1 h2).1, fun i hi => ((h y h1 h2).2 i hi).trans hCC⟩) fun q hq =>
      let ⟨C, _, h⟩ := key q hq; ⟨C, h⟩
  refine ⟨(n + 1).factorial * C * B ^ (n + 1), by positivity,
    fun q hq f O ζ e hO hζ hf hin hfK he he1 hd => ?_⟩
  have hcf : ContinuousAt f ζ := (hf.smooth.contMDiffAt (hO.mem_nhds hζ)).continuousAt
  have hO' : IsOpen (O ∩ f ⁻¹' (chartAt E q).source) :=
    hf.smooth.continuousOn.isOpen_inter_preimage hO (chartAt E q).open_source
  have hrd : ContDiffAt ℝ ∞ (chartRead (E := E) q f) ζ :=
    (contDiffOn_chartRead (hf.smooth.mono inter_subset_left) (fun z hz => hz.2)).contDiffAt (hO'.mem_nhds ⟨hζ, hin.1⟩)
  have hy : chartRead (E := E) q f ζ ∈ closedBall (chartAt E q q) (Λ.R q / 2) := HolCover.mem_half hq hin
  have hsy : (chartAt E q).symm (chartRead (E := E) q f ζ) = f ζ := (chartAt E q).left_inv hin.1
  obtain ⟨h1, h2⟩ := h q hq _ hy (by rw [hsy]; exact hfK)
  have h3 := norm_iteratedFDeriv_comp_le_linear h1 hrd (n := n + 1) (by omega) h2 hB he he1 fun i h1 hi => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rw [← norm_iteratedFDeriv_fderiv]
    exact hd j (by omega)
  have h4 : (fun z => ψ (f z)) =ᶠ[𝓝 ζ] (ψ ∘ (chartAt E q).symm) ∘ chartRead (E := E) q f := by
    filter_upwards [hcf.preimage_mem_nhds ((chartAt E q).open_source.mem_nhds hin.1)] with z hz
    exact congrArg ψ ((chartAt E q).left_inv hz).symm
  rw [(h4.iteratedFDeriv ℝ (n + 1)).self_of_nhds]
  exact h3

/-- **Short displacements in the charts of the covering stay near `q₀`.** -/
theorem exists_capture [T2Space Q] (Λ : ActionCover om J) {q₀ : Q} {O : Set Q} (hO : O ∈ 𝓝 q₀) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ N ∈ 𝓝 q₀, ∀ q ∈ Λ.I, ∀ x x' : Q, x ∈ Λ.inner q → x' ∈ Λ.inner q → x ∈ N →
      ‖chartAt E q x' - chartAt E q x‖ ≤ θ → x' ∈ O := by
  have key : ∀ q ∈ Λ.I, ∃ θ : ℝ, 0 < θ ∧ ∃ N ∈ 𝓝 q₀, ∀ x x' : Q, x ∈ Λ.inner q → x' ∈ Λ.inner q → x ∈ N →
      ‖chartAt E q x' - chartAt E q x‖ ≤ θ → x' ∈ O := by
    intro q hq
    by_cases h : q₀ ∈ (chartAt E q).source
    · have h1 : (chartAt E q).symm ⁻¹' O ∈ 𝓝 (chartAt E q q₀) := by
        refine ((chartAt E q).continuousAt_symm ((chartAt E q).map_source h)).preimage_mem_nhds ?_
        rwa [(chartAt E q).left_inv h]
      obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.1 h1
      refine ⟨r / 2, half_pos hr, _, ((chartAt E q).continuousAt h).preimage_mem_nhds
        (ball_mem_nhds _ (half_pos hr)), fun x x' hx hx' hN hd => ?_⟩
      have h2 : chartAt E q x' ∈ ball (chartAt E q q₀) r := by
        rw [mem_ball]
        have h3 : dist (chartAt E q x) (chartAt E q q₀) < r / 2 := hN
        have h4 : dist (chartAt E q x') (chartAt E q x) ≤ r / 2 := by rwa [dist_eq_norm]
        linarith [dist_triangle (chartAt E q x') (chartAt E q x) (chartAt E q q₀)]
      have h3 := hr' h2
      rwa [mem_preimage, (chartAt E q).left_inv hx'.1] at h3
    · -- the closed chart ball does not contain `q₀`
      have hsub : closedBall (chartAt E q q) (Λ.R q / 2) ⊆ (chartAt E q).target :=
        (Λ.dom q hq).half_sub.trans (Λ.dom q hq).sub
      have hc : IsCompact ((chartAt E q).symm '' closedBall (chartAt E q q) (Λ.R q / 2)) :=
        (isCompact_closedBall _ _).image_of_continuousOn ((chartAt E q).continuousOn_symm.mono hsub)
      refine ⟨1, one_pos, _, hc.isClosed.isOpen_compl.mem_nhds ?_, fun x x' hx _ hN _ => ?_⟩
      · rintro ⟨y, hy, rfl⟩
        exact h ((chartAt E q).map_target (hsub hy))
      · exact absurd ⟨_, HolCover.mem_half hq hx, (chartAt E q).left_inv hx.1⟩ hN
  classical
  choose! θ hθ N hN h using key
  rcases Λ.I.eq_empty_or_nonempty with h0 | h0
  · exact ⟨1, one_pos, univ, univ_mem, fun q hq => by simp [h0] at hq⟩
  · refine ⟨Λ.I.inf' h0 θ, (Finset.lt_inf'_iff h0).2 hθ, ⋂ q ∈ Λ.I, N q, (Filter.biInter_finset_mem _).2 hN,
      fun q hq x x' hx hx' hxN hd => h q hq x x' hx hx' (mem_iInter₂.1 hxN q hq) (hd.trans (Finset.inf'_le _ hq))⟩

/-! ## 3. The estimates on the necks -/

/-- `R_n → ∞` for `|c_n| = e^{-2πR_n} → 0`. -/
lemma eventually_lt_radLog {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 0)) (K : ℝ) :
    ∀ᶠ n in atTop, c n ≠ 0 → K < radLog ‖c n‖ := by
  have h1 : Tendsto (fun n => ‖c n‖) atTop (𝓝 0) := by simpa using hc.norm
  filter_upwards [h1.eventually (gt_mem_nhds (Real.exp_pos (-(2 * Real.pi) * K)))] with n hn h0
  have := radLog_lt (norm_pos_iff.2 h0) hn
  rwa [radLog_exp] at this

lemma radLog_mul_exp_div {x ρ : ℝ} (hx : 0 < x) (hρ : 0 < ρ) (s : ℝ) :
    radLog (Real.exp (2 * Real.pi * s) * x / ρ) = radLog x - s - radLog ρ := by
  have hπ := Real.pi_pos
  rw [radLog, Real.log_div (by positivity) hρ.ne', Real.log_mul (by positivity) hx.ne', Real.log_exp, radLog, radLog]
  field_simp; ring

/-- An inner radius which is far from the circle `s`. -/
lemma exists_inner_radius {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 0)) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∀ᶠ n in atTop, ∀ s : ℝ, radLog (ρ / 2) + 4 ≤ s → (c n ≠ 0 → s ≤ radLog ‖c n‖ / 2 + 1) →
      ∃ a' : ℝ, ‖c n‖ / ρ < a' ∧ radLog (ρ / 2) + 2 ≤ radLog a' ∧ s ≤ radLog a' - 1 ∧
        s - (radLog (ρ / 2) + 4) ≤ radLog a' - s := by
  have hs0 : 0 < radLog (ρ / 2) := by
    have := radLog_lt (r := ρ / 2) (r' := 1) (by positivity) (by linarith)
    rwa [radLog, Real.log_one, neg_zero, zero_div] at this
  have hsρ : radLog ρ < radLog (ρ / 2) := radLog_lt (by positivity) (by linarith)
  filter_upwards [eventually_lt_radLog hc (2 * radLog (ρ / 2) + 10)] with n hn s hs hsn
  by_cases h0 : c n = 0
  · refine ⟨Real.exp (-(2 * Real.pi) * (2 * s + 2)), by rw [h0]; simpa using Real.exp_pos _, ?_, ?_, ?_⟩ <;>
      rw [radLog_exp] <;> linarith
  · have hR := hn h0
    have hcn := norm_pos_iff.2 h0
    have h1 := hsn h0
    refine ⟨Real.exp (2 * Real.pi * 1) * ‖c n‖ / ρ, ?_, ?_, ?_, ?_⟩
    · refine div_lt_div_of_pos_right ?_ hρ
      have : 1 < Real.exp (2 * Real.pi * 1) := Real.one_lt_exp_iff.2 (by linarith [Real.pi_pos])
      nlinarith
    all_goals rw [radLog_mul_exp_div hcn hρ]; linarith

section Necks

variable [CompactSpace Q] [T2Space Q] {c : ℕ → ℂ} {f : ℕ → ℂ → Q}

/-- **The estimates in the charts of a finite covering**, in the coordinate `ζ = s + it`. -/
theorem exists_neck_estimates (Λ : ActionCover om J) (hJ : IsCompatible om J) {μ : ℝ} (hμ : 0 < μ)
    (hμ' : μ < 2 * Real.pi) (hc : Tendsto c atTop (𝓝 0)) (hol : ∀ᶠ n in atTop, IsJHol J (f n) (annulus ‖c n‖ 1))
    (mass : LimMass (fun ρ n => energy om J (f n) (annulus (‖c n‖ / ρ) ρ)) 0) :
    ∃ (e₀ : ℝ) (C : ℕ → ℝ), 0 < e₀ ∧ (∀ i, 0 ≤ C i) ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ → ∃ s₀ : ℝ, 0 < s₀ ∧
      ∀ᶠ n in atTop, ∃ q ∈ Λ.I, ∀ ζ : ℂ, s₀ ≤ ζ.re → (c n ≠ 0 → ζ.re ≤ radLog ‖c n‖ / 2 + 1) →
        f n (cylMap ζ) ∈ Λ.inner q ∧ ∀ i, ‖iteratedFDeriv ℝ i (fderiv ℝ (chartRead (E := E) q
          fun ζ => f n (cylMap ζ))) ζ‖ ≤ C i * e * Real.exp (-(μ * (ζ.re - s₀))) := by
  obtain ⟨e₀, C, he₀, hC, key⟩ := exists_annulus_derivatives Λ hJ hμ hμ'
  refine ⟨e₀, C, he₀, hC, fun e he hle => ?_⟩
  obtain ⟨ρ₁, hρ₁, h1⟩ := mass.upper (ENNReal.ofReal (e ^ 2)) (ENNReal.ofReal_pos.2 (by positivity))
  set ρ := min ρ₁ 1 with hρ
  have hρ0 : 0 < ρ := lt_min hρ₁ one_pos
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  have hs0 : 0 < radLog (ρ / 2) := by
    have := radLog_lt (r := ρ / 2) (r' := 1) (by positivity) (by linarith)
    rwa [radLog, Real.log_one, neg_zero, zero_div] at this
  refine ⟨radLog (ρ / 2) + 4, by linarith, ?_⟩
  filter_upwards [h1, hol, exists_inner_radius hc hρ0 hρ1] with n hn h2 h3
  have hn0 := norm_nonneg (c n)
  obtain ⟨q, hq, h4⟩ := key (f n) _ ρ e (div_nonneg hn0 hρ0.le) hρ0
    (h2.mono (annulus_mono (le_div_self hn0 hρ0 hρ1) hρ1)) he hle
    (lt_of_le_of_lt (energy_mono _ (annulus_mono (div_le_div_of_nonneg_left hn0 hρ0 (min_le_left _ _))
      (min_le_left _ _))) hn)
  refine ⟨q, hq, fun ζ hζ hζ' => ?_⟩
  obtain ⟨a', b1, b2, b3, b4⟩ := h3 ζ.re hζ hζ'
  obtain ⟨b5, b6⟩ := h4 a' b1 b2 ζ ⟨by linarith, b3⟩
  refine ⟨b5, fun i => (b6 i).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (mul_nonneg (hC i) he.le))⟩
  have : ζ.re - (radLog (ρ / 2) + 4) ≤ min (ζ.re - radLog (ρ / 2)) (radLog a' - ζ.re) := le_min (by linarith) b4
  nlinarith

/-- A property which holds near `(l, y)` for all points `y` of a compact set holds eventually on the set. -/
lemma eventually_forall_compact {ι Y : Type*} [TopologicalSpace Y] {l : Filter ι} {K : Set Y} (hK : IsCompact K)
    {P : ι → Y → Prop} (h : ∀ y ∈ K, ∀ᶠ p : ι × Y in l ×ˢ 𝓝 y, P p.1 p.2) : ∀ᶠ n in l, ∀ y ∈ K, P n y := by
  have h1 : {p : ι × Y | P p.1 p.2} ∈ l ×ˢ 𝓝ˢ K := hK.mem_prod_nhdsSet_of_forall h
  obtain ⟨pa, ha, pb, hb, hp⟩ := eventually_prod_iff.1 h1
  filter_upwards [ha] with n hn y hy using hp hn (hb.self_of_nhdsSet y hy)

/-- The circle of radius `e^{-2πs}` is mapped near `f(0)` for small `s` and large `n`. -/
lemma eventually_circle {F : ℂ → Q} {q₀ : Q} {N : Set Q} (hN : N ∈ 𝓝 q₀) (h0 : F 0 = q₀) (hF : ContinuousAt F 0)
    (conv : ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → Tendsto (fun p : ℕ × ℂ => f p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (F z))) :
    ∃ S : ℝ, 0 < S ∧ ∀ s ≥ S, ∀ᶠ n in atTop, ∀ ζ : ℂ, ζ.re = s → f n (cylMap ζ) ∈ N := by
  have h1 : F ⁻¹' interior N ∈ 𝓝 (0 : ℂ) := hF.preimage_mem_nhds (by rw [h0]; exact interior_mem_nhds.2 hN)
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.1 h1
  set r' := min r 1 with hr1
  have hr'0 : 0 < r' := lt_min hr one_pos
  refine ⟨max 1 (radLog (r' / 2)), by positivity, fun s hs => ?_⟩
  have hπ := Real.pi_pos
  set R := Real.exp (-(2 * Real.pi) * s) with hR
  have hRr : R < r' := by
    have h2 : Real.exp (-(2 * Real.pi) * s) ≤ Real.exp (-(2 * Real.pi) * radLog (r' / 2)) :=
      Real.exp_le_exp.2 (by nlinarith [(le_max_right 1 (radLog (r' / 2))).trans hs])
    rw [exp_radLog (by positivity)] at h2
    exact h2.trans_lt (by linarith)
  have h3 : ∀ᶠ n in atTop, ∀ z ∈ sphere (0 : ℂ) R, f n z ∈ N := by
    refine eventually_forall_compact (isCompact_sphere (0 : ℂ) R) fun z hz => ?_
    have hzR : ‖z‖ = R := mem_sphere_zero_iff_norm.1 hz
    have h4 := conv z (norm_pos_iff.1 (by rw [hzR]; exact Real.exp_pos _)) (by rw [hzR]; exact hRr.trans_le (min_le_right _ _))
    have h5 : z ∈ ball (0 : ℂ) r := by rw [mem_ball_zero_iff, hzR]; exact hRr.trans_le (min_le_left _ _)
    exact h4.eventually (mem_interior_iff_mem_nhds.1 (hr' h5))
  filter_upwards [h3] with n hn ζ hζ
  exact hn _ (by rw [mem_sphere_zero_iff_norm, norm_cylMap, hζ])

variable {F : ℂ → Q} {q₀ : Q}

/-- **The necks are mapped near `f(0)`.** -/
theorem exists_neck_values (Λ : ActionCover om J) (hJ : IsCompatible om J) (hc : Tendsto c atTop (𝓝 0))
    (hol : ∀ᶠ n in atTop, IsJHol J (f n) (annulus ‖c n‖ 1))
    (mass : LimMass (fun ρ n => energy om J (f n) (annulus (‖c n‖ / ρ) ρ)) 0) (h0 : F 0 = q₀) (hF : ContinuousAt F 0)
    (conv : ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → Tendsto (fun p : ℕ × ℂ => f p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (F z)))
    {O : Set Q} (hO : O ∈ 𝓝 q₀) : ∃ S : ℝ, 0 < S ∧ ∀ᶠ n in atTop, ∀ ζ : ℂ, S ≤ ζ.re →
      (c n ≠ 0 → ζ.re ≤ radLog ‖c n‖ / 2 + 1) → f n (cylMap ζ) ∈ O := by
  have hπ := Real.pi_pos
  obtain ⟨θ, hθ, N, hN, hcap⟩ := exists_capture (E := E) Λ hO
  obtain ⟨e₀, C, he₀, hC, key⟩ := exists_neck_estimates Λ hJ hπ (by linarith) hc hol mass
  set e := min e₀ (θ * Real.pi / (C 0 + 1)) with he
  have hC0 : 0 < C 0 + 1 := by linarith [hC 0]
  have he0 : 0 < e := lt_min he₀ (by positivity)
  obtain ⟨s₀, hs₀, h1⟩ := key e he0 (min_le_left _ _)
  obtain ⟨S₁, hS₁, h2⟩ := eventually_circle hN h0 hF conv
  set S := max s₀ S₁ with hS
  refine ⟨S, lt_max_of_lt_left hs₀, ?_⟩
  filter_upwards [h1, h2 S (le_max_right _ _), hol, eventually_lt_radLog hc (2 * S + 4)] with n ⟨q, hq, h3⟩ h4 h5 h6 ζ hζ hζ'
  have hsS : s₀ ≤ S := le_max_left _ _
  have hrg : ∀ s ∈ Icc S ζ.re, s₀ ≤ (pt s ζ.im).re ∧ (c n ≠ 0 → (pt s ζ.im).re ≤ radLog ‖c n‖ / 2 + 1) :=
    fun s hs => ⟨hsS.trans hs.1, fun h => hs.2.trans (hζ' h)⟩
  -- the reading along the neck
  have hO' : IsOpen (cylMap ⁻¹' annulus ‖c n‖ 1) := (isOpen_annulus _ _).preimage differentiable_cylMap.continuous
  have hhol : IsJHol J (fun ζ => f n (cylMap ζ)) (cylMap ⁻¹' annulus ‖c n‖ 1) :=
    h5.comp_hol (isOpen_annulus _ _) hO' differentiable_cylMap.differentiableOn fun _ h => h
  have hin : ∀ s ∈ Icc S ζ.re, pt s ζ.im ∈ cylMap ⁻¹' annulus ‖c n‖ 1 := by
    intro s hs
    have hs0 : 0 < s := hs₀.trans_le (hsS.trans hs.1)
    rw [mem_preimage, annulus, mem_ofPred_eq, norm_cylMap, pt_re]
    refine ⟨?_, Real.exp_lt_one_iff.2 (by nlinarith)⟩
    by_cases hcn : c n = 0
    · rw [hcn, norm_zero]; exact Real.exp_pos _
    · rw [← exp_radLog (norm_pos_iff.2 hcn)]
      refine Real.exp_lt_exp.2 ?_
      have := h6 hcn; have := (hrg s hs).2 hcn
      simp only [pt_re] at this
      nlinarith
  have hd : ∀ s ∈ Icc S ζ.re, DifferentiableAt ℝ (chartRead (E := E) q fun ζ => f n (cylMap ζ)) (pt s ζ.im) := by
    intro s hs
    have hO'' := hhol.smooth.continuousOn.isOpen_inter_preimage hO' (chartAt E q).open_source
    have := (contDiffOn_chartRead (hhol.smooth.mono inter_subset_left) (fun z hz => hz.2)).contDiffAt
      (hO''.mem_nhds ⟨hin s hs, (h3 _ (hrg s hs).1 (hrg s hs).2).1.1⟩)
    exact this.differentiableAt (by simp)
  have hpt : ∀ s : ℝ, HasDerivAt (fun s : ℝ => pt s ζ.im) 1 s := fun s => by
    have h7 : (fun s : ℝ => pt s ζ.im) = fun s : ℝ => (s : ℂ) + ζ.im * Complex.I := by
      funext s; apply Complex.ext <;> simp
    rw [h7]
    exact ((hasDerivAt_id s).ofReal_comp).add_const _
  have hosc := norm_sub_le_of_decay (f := fun s => chartRead (E := E) q (fun ζ => f n (cylMap ζ)) (pt s ζ.im))
    (f' := fun s => fderiv ℝ (chartRead (E := E) q fun ζ => f n (cylMap ζ)) (pt s ζ.im) 1)
    (ν := Real.pi) (ε := C 0 * e * Real.exp (Real.pi * s₀)) hπ (mul_nonneg (mul_nonneg (hC 0) he0.le) (Real.exp_pos _).le) hζ
    (fun s hs => HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => pt s ζ.im) s (hd s hs).hasFDerivAt (hpt s))
    fun s hs => by
      have h8 := (h3 _ (hrg s hs).1 (hrg s hs).2).2 0
      rw [norm_iteratedFDeriv_zero, pt_re] at h8
      refine ((ContinuousLinearMap.le_opNorm _ _).trans (by rw [norm_one, mul_one])).trans (h8.trans (le_of_eq ?_))
      rw [mul_assoc, mul_assoc, mul_assoc, ← Real.exp_add]; congr 3; ring
  have hζe : pt ζ.re ζ.im = ζ := rfl
  have hle : ‖chartAt E q (f n (cylMap ζ)) - chartAt E q (f n (cylMap (pt S ζ.im)))‖ ≤ θ := by
    refine hosc.trans ?_
    have h9 : C 0 * e * Real.exp (Real.pi * s₀) / Real.pi * Real.exp (-(Real.pi * S)) ≤ C 0 * e / Real.pi := by
      rw [div_mul_eq_mul_div, mul_assoc, ← Real.exp_add]
      refine div_le_div_of_nonneg_right (mul_le_of_le_one_right (mul_nonneg (hC 0) he0.le)
        (Real.exp_le_one_iff.2 (by nlinarith))) hπ.le
    refine h9.trans ?_
    rw [div_le_iff₀ hπ]
    have h10 : e * (C 0 + 1) ≤ θ * Real.pi := (le_div_iff₀ hC0).1 (min_le_right _ _)
    nlinarith
  exact hcap q hq _ _ (h3 _ (hrg S ⟨le_rfl, hζ⟩).1 (hrg S ⟨le_rfl, hζ⟩).2).1 (h3 ζ (hsS.trans hζ) hζ').1 (h4 _ rfl) hle

/-- **Decay of the derivatives in the chart `ψ`**, with every rate `μ < 2π`. -/
theorem exists_neck_derivatives (Λ : ActionCover om J) (hJ : IsCompatible om J) {μ : ℝ} (hμ : 0 < μ)
    (hμ' : μ < 2 * Real.pi) (hc : Tendsto c atTop (𝓝 0)) (hol : ∀ᶠ n in atTop, IsJHol J (f n) (annulus ‖c n‖ 1))
    (mass : LimMass (fun ρ n => energy om J (f n) (annulus (‖c n‖ / ρ) ρ)) 0) (h0 : F 0 = q₀) (hF : ContinuousAt F 0)
    (conv : ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → Tendsto (fun p : ℕ × ℂ => f p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (F z)))
    {ψ : OpenPartialHomeomorph Q E} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (hq₀ : q₀ ∈ ψ.source) (k : ℕ) :
    ∃ C S : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ p : ℝ × ℝ, S ≤ p.1 → (c n ≠ 0 → p.1 ≤ radLog ‖c n‖ / 2 + 1) →
      ‖iteratedFDeriv ℝ (k + 1) (fun p => ψ (f n (cylMap (ptL p)))) p‖ ≤ C * Real.exp (-(μ * p.1)) := by
  have hπ := Real.pi_pos
  obtain ⟨K, hK, hKψ, hKc⟩ := local_compact_nhds (ψ.open_source.mem_nhds hq₀)
  obtain ⟨S₁, hS₁, h1⟩ := exists_neck_values (E := E) Λ hJ hc hol mass h0 hF conv hK
  obtain ⟨e₀, C, he₀, hC, key⟩ := exists_neck_estimates Λ hJ hμ hμ' hc hol mass
  obtain ⟨s₀, hs₀, h2⟩ := key e₀ he₀ le_rfl
  set B := 1 + ∑ i ∈ Finset.range (k + 1), C i * e₀ with hB
  have hB1 : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => mul_nonneg (hC i) he₀.le)
  obtain ⟨C', hC', h3⟩ := exists_chart_transfer Λ hψ hKc hKψ k hB1
  refine ⟨C' * Real.exp (μ * s₀) * ‖ptL‖ ^ (k + 1), max s₀ S₁, by positivity, ?_⟩
  filter_upwards [h1, h2, hol, eventually_lt_radLog hc 4] with n h4 ⟨q, hq, h5⟩ h6 h7 p hp hp'
  set ζ := ptL p with hζ
  have hre : ζ.re = p.1 := by rw [hζ, ptL_apply]; rfl
  have hs : s₀ ≤ ζ.re := by rw [hre]; exact (le_max_left _ _).trans hp
  have hO' : IsOpen (cylMap ⁻¹' annulus ‖c n‖ 1) := (isOpen_annulus _ _).preimage differentiable_cylMap.continuous
  have hhol : IsJHol J (fun ζ => f n (cylMap ζ)) (cylMap ⁻¹' annulus ‖c n‖ 1) :=
    h6.comp_hol (isOpen_annulus _ _) hO' differentiable_cylMap.differentiableOn fun _ h => h
  have hin : ζ ∈ cylMap ⁻¹' annulus ‖c n‖ 1 := by
    rw [mem_preimage, annulus, mem_ofPred_eq, norm_cylMap]
    refine ⟨?_, Real.exp_lt_one_iff.2 (by nlinarith)⟩
    by_cases hcn : c n = 0
    · rw [hcn, norm_zero]; exact Real.exp_pos _
    · rw [← exp_radLog (norm_pos_iff.2 hcn)]
      refine Real.exp_lt_exp.2 ?_
      have := h7 hcn; have := hp' hcn
      nlinarith
  obtain ⟨h8, h9⟩ := h5 ζ hs (by rw [hre]; exact hp')
  have h10 : f n (cylMap ζ) ∈ K := h4 ζ (by rw [hre]; exact (le_max_right _ _).trans hp) (by rw [hre]; exact hp')
  have h11 := h3 q hq _ _ ζ (Real.exp (-(μ * (ζ.re - s₀)))) hO' hin hhol h8 h10 (Real.exp_pos _).le
    (Real.exp_le_one_iff.2 (by nlinarith)) fun i hi => (h9 i).trans (mul_le_mul_of_nonneg_right
      ((Finset.single_le_sum (f := fun i => C i * e₀) (fun i _ => mul_nonneg (hC i) he₀.le)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi))).trans (by rw [hB]; linarith)) (Real.exp_pos _).le)
  have h12 : ContDiffAt ℝ ∞ (fun ζ => ψ (f n (cylMap ζ))) ζ :=
    ((contMDiffAt_of_mem_maximalAtlas hψ (hKψ h10)).comp ζ (hhol.smooth.contMDiffAt (hO'.mem_nhds hin))).contDiffAt
  refine (norm_iteratedFDeriv_comp_clm_le ptL (g := fun ζ => ψ (f n (cylMap ζ))) h12 (k + 1)).trans ?_
  refine (mul_le_mul_of_nonneg_right h11 (by positivity)).trans (le_of_eq ?_)
  rw [hre, show -(μ * (p.1 - s₀)) = μ * s₀ + -(μ * p.1) by ring, Real.exp_add]; ring

end Necks

/-! ## 4. A map which is smooth at the nodal point -/

/-- The derivatives of `z = e^{-2π(s + it)}` are bounded by `K e^{-2πs}`. -/
lemma exists_bound_polar (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ p : ℝ × ℝ,
    ‖iteratedFDeriv ℝ n (fun p => cylMap (ptL p)) p‖ ≤ K * Real.exp (-(2 * Real.pi * p.1)) := by
  have hcyl : ContDiff ℝ ∞ cylMap := by
    unfold cylMap
    exact (Complex.contDiff_exp (𝕜 := ℂ) (n := ∞)).restrict_scalars ℝ |>.comp (contDiff_const.mul contDiff_id)
  have hg : ContDiff ℝ ∞ fun p : ℝ × ℝ => cylMap (ptL p) := hcyl.comp ptL.contDiff
  refine ⟨‖iteratedFDeriv ℝ n (fun p : ℝ × ℝ => cylMap (ptL p)) 0‖, norm_nonneg _, fun p => ?_⟩
  have e : (fun q : ℝ × ℝ => cylMap (ptL q)) = fun q => (cylMap (ptL p) • fun q : ℝ × ℝ => cylMap (ptL q)) (q - p) := by
    funext q
    simp only [Pi.smul_apply, smul_eq_mul, map_sub, cylMap, ← Complex.exp_add]
    congr 1; ring
  have h1 : iteratedFDeriv ℝ n (fun p : ℝ × ℝ => cylMap (ptL p)) p =
      cylMap (ptL p) • iteratedFDeriv ℝ n (fun p : ℝ × ℝ => cylMap (ptL p)) 0 := by
    conv_lhs => rw [e]
    rw [iteratedFDeriv_comp_sub, sub_self]
    exact iteratedFDeriv_const_smul_apply (hg.contDiffAt.of_le (leInfty n))
  rw [h1, norm_smul, norm_cylMap, ptL_apply, pt_re, mul_comm]
  refine le_of_eq ?_
  congr 2; ring

/-- **The reading of a map which is smooth near the unit disc**, in the coordinates `z = e^{-2π(s + it)}`. -/
theorem neckReading_of_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : ℂ → V}
    (hG : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ ∞ G z) {μ : ℝ} (hμ : μ ≤ 2 * Real.pi) :
    NeckReading μ (fun p => G (cylMap (ptL p))) (G 0) := by
  have hπ := Real.pi_pos
  have hnorm : ∀ p : ℝ × ℝ, ‖cylMap (ptL p)‖ = Real.exp (-(2 * Real.pi * p.1)) := fun p => by
    rw [norm_cylMap, ptL_apply, pt_re, neg_mul]
  have hball : ∀ p : ℝ × ℝ, 0 ≤ p.1 → cylMap (ptL p) ∈ closedBall (0 : ℂ) 1 := fun p hp => by
    rw [mem_closedBall_zero_iff, hnorm]
    exact Real.exp_le_one_iff.2 (by nlinarith)
  have hcyl : ContDiff ℝ ∞ fun p : ℝ × ℝ => cylMap (ptL p) := by
    have h1 : ContDiff ℝ ∞ cylMap := by
      unfold cylMap
      exact (Complex.contDiff_exp (𝕜 := ℂ) (n := ∞)).restrict_scalars ℝ |>.comp (contDiff_const.mul contDiff_id)
    exact h1.comp ptL.contDiff
  have hsm : ∀ p : ℝ × ℝ, 0 ≤ p.1 → ContDiffAt ℝ ∞ (fun p => G (cylMap (ptL p))) p := fun p hp =>
    (hG _ (hball p hp)).comp p hcyl.contDiffAt
  have hexp : ∀ p : ℝ × ℝ, 0 ≤ p.1 → Real.exp (-(2 * Real.pi * p.1)) ≤ Real.exp (-(μ * p.1)) := fun p hp =>
    Real.exp_le_exp.2 (by nlinarith)
  have hbd : ∀ i : ℕ, ∃ C : ℝ, ∀ z ∈ closedBall (0 : ℂ) 1, ‖iteratedFDeriv ℝ i G z‖ ≤ C := fun i =>
    (isCompact_closedBall _ _).exists_bound_of_continuousOn fun z hz =>
      ((hG z hz).iteratedFDeriv_right (m := 0) (i := i) (by exact_mod_cast le_top)).continuousAt.continuousWithinAt
  choose C hC using hbd
  refine ⟨hsm, fun s t => ?_, fun k => ?_⟩
  · have : ptL (s, t + 1) = ptL (s, t) + Complex.I := by
      rw [ptL_apply, ptL_apply]; apply Complex.ext <;> simp
    simp only [this, cylMap_add_I]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨|C 1|, 0, abs_nonneg _, fun p hp => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    have h1 := (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := G) (C := |C 1|)
      (fun z hz => (hG z hz).differentiableAt (by simp)) (fun z hz => by
        have := hC 1 z hz
        rw [← zero_add 1, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at this
        exact this.trans (le_abs_self _)) (mem_closedBall_self zero_le_one) (hball p hp)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    rw [sub_zero, hnorm]; exact hexp p hp
  · choose K hK0 hK using exists_bound_polar
    set B := 1 + ∑ i ∈ Finset.range (k + 1), K i with hB
    have hB1 : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hK0 i)
    set C' := ∑ i ∈ Finset.range (k + 1), |C i| with hC'
    have hC'0 : 0 ≤ C' := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨k.factorial * C' * B ^ k, 0, by positivity, fun p hp => ?_⟩
    have e1 : iteratedFDeriv ℝ k (fun p => G (cylMap (ptL p)) - G 0) p =
        iteratedFDeriv ℝ k (G ∘ fun p : ℝ × ℝ => cylMap (ptL p)) p := by
      have := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := k) (f := fun p : ℝ × ℝ => G (cylMap (ptL p)))
        (g := fun _ => G 0) (x := p) ((hsm p hp).of_le (leInfty _)) contDiffAt_const
      rw [show (fun p : ℝ × ℝ => G (cylMap (ptL p)) - G 0) = (fun p : ℝ × ℝ => G (cylMap (ptL p))) - fun _ => G 0 from rfl,
        this, iteratedFDeriv_const_of_ne (by omega)]
      simp only [Pi.zero_apply, sub_zero]; rfl
    rw [e1]
    refine (norm_iteratedFDeriv_comp_le_linear (f := fun p : ℝ × ℝ => cylMap (ptL p)) (hG _ (hball p hp))
      hcyl.contDiffAt hk (C := C') (B := B)
      (e := Real.exp (-(2 * Real.pi * p.1))) (fun i hi => ?_) hB1 (Real.exp_pos _).le
      (Real.exp_le_one_iff.2 (by nlinarith)) fun i _ hi => ?_).trans (mul_le_mul_of_nonneg_left (hexp p hp) (by positivity))
    · exact (hC i _ (hball p hp)).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |C i|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))))
    · refine (hK i p).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      have := Finset.single_le_sum (f := K) (fun i _ => hK0 i) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
      linarith

end GWMemoir.General
