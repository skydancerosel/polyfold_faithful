import SFT.Perturbation.UniqueSurfaces

/-!
# Sets which are open along families contain all nearby maps

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3 and 18; blueprint for the consistent perturbations, D1.C3.

Let `𝒰` be a set of pairs `(b, u)` which is open along `C¹` families and depends on `u|_K` only (`IsDom`), `K` compact. Then it contains all pairs near a given one, where the maps are compared in the `C¹`-norm on finitely many discs which cover `K`.

If this does not hold, then there are pairs `(b_n, u_n)` outside `𝒰` which converge fast to `(b₀, u₀)`. They belong to one family over `ℝ`, `u_t = u₀ + ∑ χ(2ⁿ t) (u_n - u₀)`, with `u_t = u_n` at `t = 2⁻ⁿ`, and this family is of class `C¹` at `t = 0`.

* `exists_bumps`: the function `χ`.
* **`contDiffOn_interpolate`**: the sum `∑ χ(2ⁿ t) w_n(y)` is of class `C¹` if `w_n` and its derivative are at most `4⁻ⁿ`.
* **`isDomC1Open`**: the statement `IsDomC1Open`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open SFT.Perturbation

/-! ## 1. Interpolation of a sequence -/

/-- A smooth function `χ` with `χ(1) = 1` which vanishes at `0` and at all other powers of `2`. -/
theorem exists_bumps : ∃ (χ : ℝ → ℝ) (C : ℝ), ContDiff ℝ 1 χ ∧ 0 ≤ C ∧ (∀ t, ‖χ t‖ ≤ C) ∧ (∀ t, ‖fderiv ℝ χ t‖ ≤ C) ∧ χ 0 = 0 ∧ ∀ n m : ℕ, χ (2 ^ n * (1 / 2) ^ m) = if n = m then 1 else 0 := by
  let f : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hf : ContDiff ℝ 1 f := f.contDiff
  obtain ⟨C, hC⟩ := (hf.continuous_fderiv (by simp)).bounded_above_of_compact_support (f.hasCompactSupport.fderiv (𝕜 := ℝ))
  have hz : ∀ t : ℝ, t ≤ 1 / 2 ∨ 2 ≤ t → f t = 0 := fun t ht => f.zero_of_le_dist (by
    change (1 / 2 : ℝ) ≤ dist t 1
    rw [Real.dist_eq]
    rcases ht with ht | ht
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith)
  refine ⟨f, max C 1, hf, le_max_of_le_right zero_le_one, fun t => ?_, fun t => (hC t).trans (le_max_left _ _), hz 0 (Or.inl (by norm_num)), fun n m => ?_⟩
  · rw [Real.norm_of_nonneg f.nonneg]; exact f.le_one.trans (le_max_right _ _)
  · have h2 : (2 : ℝ) ^ m * (1 / 2) ^ m = 1 := by rw [← mul_pow]; norm_num
    have hp : (0 : ℝ) < (1 / 2) ^ m := by positivity
    split_ifs with h
    · rw [h, h2]; exact f.one_of_mem_closedBall (mem_closedBall_self (by norm_num))
    · refine hz _ ?_
      rcases Nat.lt_or_gt_of_ne h with h | h
      · left
        have h1 : (2 : ℝ) ^ (n + 1) ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) h
        rw [pow_succ] at h1
        nlinarith
      · right
        have h1 : (2 : ℝ) ^ (m + 1) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) h
        rw [pow_succ] at h1
        nlinarith

variable {V M : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup M] [NormedSpace ℝ M] [CompleteSpace M]

/-- **The interpolation** `∑ χ(2ⁿ t) w_n(y)` of maps `w_n` which tend to `0` fast in `C¹`. -/
theorem contDiffOn_interpolate {χ : ℝ → ℝ} {C : ℝ} (hχ : ContDiff ℝ 1 χ) (hC : 0 ≤ C) (h1 : ∀ t, ‖χ t‖ ≤ C) (h2 : ∀ t, ‖fderiv ℝ χ t‖ ≤ C) {Ω : Set V} (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) {w : ℕ → V → M}
    (hw : ∀ n, ContDiffOn ℝ 1 (w n) Ω) (hw0 : ∀ n, ∀ y ∈ Ω, ‖w n y‖ ≤ (1 / 4) ^ n) (hw1 : ∀ n, ∀ y ∈ Ω, ‖fderiv ℝ (w n) y‖ ≤ (1 / 4) ^ n) :
    ContDiffOn ℝ 1 (fun q : ℝ × V => ∑' n, χ (2 ^ n * q.1) • w n q.2) (univ ×ˢ Ω) := by
  have hs : IsOpen ((univ : Set ℝ) ×ˢ Ω) := isOpen_univ.prod hΩ
  set g : ℕ → ℝ × V → M := fun n q => χ (2 ^ n * q.1) • w n q.2 with hg
  have hgd : ∀ n, ContDiffOn ℝ 1 (g n) (univ ×ˢ Ω) := fun n =>
    (hχ.comp (contDiff_const.mul contDiff_fst)).contDiffOn.smul ((hw n).comp contDiff_snd.contDiffOn fun q hq => hq.2)
  have hu : Summable fun n : ℕ => 2 * C * (1 / 2 : ℝ) ^ n := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have h4 : ∀ n : ℕ, (1 / 4 : ℝ) ^ n ≤ (1 / 2) ^ n := fun n => pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have hsum : ∀ y ∈ Ω, ∀ t, Summable fun n => χ (2 ^ n * t) • w n y := fun y hy t => by
    refine Summable.of_norm_bounded hu fun n => ?_
    rw [norm_smul]
    refine (mul_le_mul (h1 _) ((hw0 n y hy).trans (h4 n)) (norm_nonneg _) hC).trans ?_
    have := mul_nonneg hC (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n)
    linarith
  have hb : ∀ n, ∀ q ∈ (univ : Set ℝ) ×ˢ Ω, ‖fderiv ℝ (g n) q‖ ≤ 2 * C * (1 / 2 : ℝ) ^ n := fun n q hq => by
    have a1 : HasFDerivAt (fun q : ℝ × V => χ (2 ^ n * q.1)) ((fderiv ℝ χ (2 ^ n * q.1)).comp ((2 ^ n : ℝ) • ContinuousLinearMap.fst ℝ ℝ V)) q :=
      ((hχ.differentiable (by simp)) _).hasFDerivAt.comp q ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := V) (p := q)).const_mul (2 ^ n : ℝ))
    have a2 : HasFDerivAt (fun q : ℝ × V => w n q.2) ((fderiv ℝ (w n) q.2).comp (ContinuousLinearMap.snd ℝ ℝ V)) q :=
      (((hw n).differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds hq.2)).hasFDerivAt.comp q hasFDerivAt_snd
    have a3 : HasFDerivAt (g n) _ q := a1.smul a2
    rw [a3.fderiv]
    have e1 : ‖(fderiv ℝ (w n) q.2).comp (ContinuousLinearMap.snd ℝ ℝ V)‖ ≤ (1 / 4) ^ n :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul (hw1 n _ hq.2) (ContinuousLinearMap.norm_snd_le _ _ _) (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
    have e2 : ‖(fderiv ℝ χ (2 ^ n * q.1)).comp ((2 ^ n : ℝ) • ContinuousLinearMap.fst ℝ ℝ V)‖ ≤ C * 2 ^ n := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (h2 _) ?_ (norm_nonneg _) hC)
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (ContinuousLinearMap.norm_fst_le _ _ _)
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
    have e3 := mul_le_mul (h1 (2 ^ n * q.1)) (e1.trans (h4 n)) (norm_nonneg _) hC
    have e4 := mul_le_mul e2 (hw0 n _ hq.2) (norm_nonneg _) (by positivity)
    have e5 : C * 2 ^ n * (1 / 4 : ℝ) ^ n = C * (1 / 2) ^ n := by rw [mul_assoc, ← mul_pow]; norm_num
    rw [e5] at e4
    linarith
  rcases Ω.eq_empty_or_nonempty with he | ⟨y₀, hy₀⟩
  · rw [he, prod_empty]; exact fun q hq => hq.elim
  have hd : ∀ q ∈ (univ : Set ℝ) ×ˢ Ω, HasFDerivAt (fun q : ℝ × V => ∑' n, g n q) (∑' n, fderiv ℝ (g n) q) q := fun q hq =>
    hasFDerivAt_tsum_of_isPreconnected hu hs (isPreconnected_univ.prod hc) (fun n q hq => (((hgd n).differentiableOn (by simp)).differentiableAt (hs.mem_nhds hq)).hasFDerivAt) hb (x₀ := (0, y₀)) ⟨mem_univ _, hy₀⟩ (hsum y₀ hy₀ 0) hq
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hs]
  refine ⟨fun q hq => (hd q hq).differentiableAt.differentiableWithinAt, by simp, contDiffOn_zero.2 ?_⟩
  exact (continuousOn_tsum (fun n => ((hgd n).continuousOn_fderiv_of_isOpen hs le_rfl)) hu hb).congr fun q hq => (hd q hq).fderiv

/-! ## 2. The statement -/

/-- **A set which is open along `C¹` families contains all `C¹`-near maps.** -/
theorem isDomC1Open : IsDomC1Open := by
  intro B _ _ _ S _ _ _ _ M _ _ _ K 𝒰 b₀ u₀ hK h𝒰 h0 hu₀ G hG hKG
  have : CompleteSpace M := FiniteDimensional.complete ℝ M
  have : CompleteSpace B := FiniteDimensional.complete ℝ B
  -- a disc around every point of `K`
  have key : ∀ x : S, ∃ r : ℝ, x ∈ K → 0 < r ∧ closedBall (chartAt E2 x x) r ⊆ (chartAt E2 x).target ∧ (chartAt E2 x).symm '' closedBall (chartAt E2 x x) r ⊆ G ∧
      ContDiffOn ℝ 1 (fun w => u₀ ((chartAt E2 x).symm w)) (ball (chartAt E2 x x) r) := fun x => by
    by_cases hx : x ∈ K
    swap
    · exact ⟨0, fun h => absurd h hx⟩
    have hxt : chartAt E2 x x ∈ (chartAt E2 x).target := mem_chart_target E2 x
    have hcs : ContinuousAt (chartAt E2 x).symm (chartAt E2 x x) := (chartAt E2 x).continuousAt_symm hxt
    have hxx : (chartAt E2 x).symm (chartAt E2 x x) = x := (chartAt E2 x).left_inv (mem_chart_source E2 x)
    have a1 : ∀ᶠ w in 𝓝 (chartAt E2 x x), w ∈ (chartAt E2 x).target ∧ (chartAt E2 x).symm w ∈ G :=
      Filter.Eventually.and (IsOpen.mem_nhds (chartAt E2 x).open_target hxt) (hcs.eventually (by rw [hxx]; exact hG.mem_nhds (hKG hx)))
    have a2 : ContDiffAt ℝ 1 (fun w => u₀ ((chartAt E2 x).symm w)) (chartAt E2 x x) := by
      refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := u₀) _ (by rw [hxx]; exact hu₀ x hx) ?_)
      have a4 : ContMDiffOn 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (chartAt E2 x).symm (chartAt E2 x).target := contMDiffOn_chart_symm
      exact a4.contMDiffAt ((chartAt E2 x).open_target.mem_nhds hxt)
    have a3 := a2.eventually (by simp)
    obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1 (a1.and a3)
    have h2 : closedBall (chartAt E2 x x) (ε / 2) ⊆ ball (chartAt E2 x x) ε := closedBall_subset_ball (by linarith)
    exact ⟨ε / 2, fun _ => ⟨by linarith, fun w hw => (h1 w (h2 hw)).1.1, by rintro _ ⟨w, hw, rfl⟩; exact (h1 w (h2 hw)).1.2, fun w hw => (h1 w (h2 (ball_subset_closedBall hw))).2.contDiffWithinAt⟩⟩
  choose r hr using key
  -- finitely many of them cover `K`
  let D : S → Set S := fun x => (chartAt E2 x).source ∩ chartAt E2 x ⁻¹' ball (chartAt E2 x x) (r x)
  have hD : ∀ x ∈ K, D x ∈ 𝓝 x := fun x hx => ((chartAt E2 x).isOpen_inter_preimage isOpen_ball).mem_nhds ⟨mem_chart_source E2 x, mem_ball_self (hr x hx).1⟩
  obtain ⟨T, hT, hTK⟩ := hK.elim_nhds_subcover D hD
  refine ⟨T, r, fun x hx => ⟨(hr x (hT x hx)).1, (hr x (hT x hx)).2.1, (hr x (hT x hx)).2.2.1⟩, ?_⟩
  by_contra hcon
  push Not at hcon
  choose b u hb hu hbu using fun n : ℕ => hcon ((1 / 4) ^ n) (by positivity)
  obtain ⟨χ, C, c1, c2, c3, c4, c5, c6⟩ := exists_bumps
  -- the family over `ℝ`
  let bt : ℝ → B := fun t => b₀ + ∑' n, χ (2 ^ n * t) • (b n - b₀)
  let ut : ℝ → S → M := fun t y => u₀ y + ∑' n, χ (2 ^ n * t) • (u n y - u₀ y)
  have hval : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (v : ℕ → W) (m : ℕ), ∑' n, χ (2 ^ n * (1 / 2) ^ m) • v n = v m := fun v m => by
    rw [tsum_eq_single m fun n hn => by rw [c6, if_neg hn, zero_smul], c6, if_pos rfl, one_smul]
  have b1 : ∀ m : ℕ, bt ((1 / 2) ^ m) = b m := fun m => by simp only [bt, hval, add_sub_cancel]
  have u1 : ∀ m : ℕ, ut ((1 / 2) ^ m) = u m := fun m => funext fun y => by simp only [ut, hval, add_sub_cancel]
  have b2 : bt 0 = b₀ := by simp only [bt, mul_zero, c5, zero_smul, tsum_zero, add_zero]
  have u2 : ut 0 = u₀ := funext fun y => by simp only [ut, mul_zero, c5, zero_smul, tsum_zero, add_zero]
  have hfam : IsFam K 1 bt ut 0 := by
    refine ⟨?_, fun x hx => ?_⟩
    · have a1 := contDiffOn_interpolate (V := ℝ) c1 c2 c3 c4 isOpen_univ isPreconnected_univ (w := fun n _ => b n - b₀) (fun n => contDiffOn_const) (fun n _ _ => (hb n).le)
        fun n _ _ => by rw [fderiv_fun_const]; simp
      have a2 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => ∑' n, χ (2 ^ n * q.1) • (b n - b₀)) ((0 : ℝ), (0 : ℝ)) := a1.contDiffAt (by rw [univ_prod_univ]; exact univ_mem)
      have a3 : ContDiffAt ℝ 1 (fun t : ℝ => ((t, (0 : ℝ)) : ℝ × ℝ)) 0 := contDiffAt_id.prodMk contDiffAt_const
      have a4 : ContDiffAt ℝ 1 (fun t : ℝ => ∑' n, χ (2 ^ n * t) • (b n - b₀)) 0 := ContDiffAt.comp (0 : ℝ) (g := fun q : ℝ × ℝ => ∑' n, χ (2 ^ n * q.1) • (b n - b₀)) (f := fun t : ℝ => ((t, (0 : ℝ)) : ℝ × ℝ)) a2 a3
      exact contDiffAt_const.add a4
    · obtain ⟨z, hz, h1, h2⟩ := mem_iUnion₂.1 (hTK hx)
      have hzK := hT z hz
      have d0 := (hr z hzK).2.2.2
      have hw : ∀ n, ∀ y ∈ ball (chartAt E2 z z) (r z), fderiv ℝ (fun w => u n ((chartAt E2 z).symm w) - u₀ ((chartAt E2 z).symm w)) y =
          fderiv ℝ (fun w => u n ((chartAt E2 z).symm w)) y - fderiv ℝ (fun w => u₀ ((chartAt E2 z).symm w)) y := fun n y hy =>
        fderiv_fun_sub (((hu n z hz).1.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hy)) ((d0.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hy))
      have a1 := contDiffOn_interpolate c1 c2 c3 c4 isOpen_ball (convex_ball _ _).isPreconnected (w := fun n w => u n ((chartAt E2 z).symm w) - u₀ ((chartAt E2 z).symm w))
        (fun n => (hu n z hz).1.sub d0) (fun n y hy => ((hu n z hz).2 y hy).1.le) fun n y hy => by rw [hw n y hy]; exact ((hu n z hz).2 y hy).2.le
      have a2 := a1.contDiffAt (x := ((0 : ℝ), chartAt E2 z x)) ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _, h2⟩)
      have a3 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ × E2) 1 (fun q : ℝ × S => (q.1, chartAt E2 z q.2)) ((0 : ℝ), x) := by
        refine contMDiffAt_fst.prodMk_space ?_
        exact ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := chartAt E2 z) ((0 : ℝ), x) ((contMDiffOn_chart (I := 𝓘(ℝ, E2)) (n := 1) (x := z)).contMDiffAt ((chartAt E2 z).open_source.mem_nhds h1)) contMDiffAt_snd
      have a4 := ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × E2)) ((0 : ℝ), x) a2.contMDiffAt a3
      have a5 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, M) 1 (fun q : ℝ × S => u₀ q.2) ((0 : ℝ), x) := ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := u₀) ((0 : ℝ), x) (hu₀ x hx) contMDiffAt_snd
      refine (a5.add a4).congr_of_eventuallyEq ?_
      have a6 : ∀ᶠ q : ℝ × S in 𝓝 ((0 : ℝ), x), q.2 ∈ (chartAt E2 z).source := continuous_snd.continuousAt.eventually ((chartAt E2 z).open_source.mem_nhds h1)
      filter_upwards [a6] with q hq
      simp only [ut, Function.comp_apply, Pi.add_apply, (chartAt E2 z).left_inv hq]
  have h1 := h𝒰.isOpen hfam (by rw [b2, u2]; exact h0)
  have h2 : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨m, hm⟩ := (h2.eventually h1).exists
  rw [b1, u1] at hm
  exact hbu m hm

end SFT
