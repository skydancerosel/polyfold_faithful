import Mathlib

/-!
# Limits of sequences of smooth maps with bounded derivatives

An elementary form of the `C^∞_loc` compactness used in Remark 4.10 (p. 104) of HWZ,
*Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179.

* `tendstoUniformlyOn_of_lipschitz`: pointwise convergence of maps with a common Lipschitz constant
  on a totally bounded set is uniform.
* `exists_tendsto_fderiv`: if maps on a disc converge uniformly and their derivatives have a common
  Lipschitz constant, the derivatives converge pointwise.
* **`smooth_limit`**: if smooth maps on a disc have bounded derivatives of every order and converge
  pointwise, then the limit is smooth and all derivatives converge uniformly.
* `exists_tendsto_of_dense`: maps with a common Lipschitz constant which converge on a dense set
  converge everywhere.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Topology ContDiff
open Set Filter Metric

noncomputable section

namespace GWMemoir.General

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pointwise convergence with a common Lipschitz constant on a totally bounded set is uniform. -/
lemma tendstoUniformlyOn_of_lipschitz {S : Set ℂ} (hS : TotallyBounded S) {g : ℕ → ℂ → F}
    {g₀ : ℂ → F} {L : ℝ} (hL : ∀ k, ∀ x ∈ S, ∀ y ∈ S, ‖g k x - g k y‖ ≤ L * ‖x - y‖)
    (h : ∀ x ∈ S, Tendsto (fun k => g k x) atTop (𝓝 (g₀ x))) :
    TendstoUniformlyOn g g₀ atTop S := by
  have hL0 : ∀ x ∈ S, ∀ y ∈ S, ‖g₀ x - g₀ y‖ ≤ L * ‖x - y‖ := fun x hx y hy =>
    le_of_tendsto ((h x hx).sub (h y hy)).norm (Eventually.of_forall fun k => hL k x hx y hy)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set δ := ε / (3 * (|L| + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hLδ : ∀ s, 0 ≤ s → s < δ → L * s ≤ ε / 3 := fun s hs hsδ => by
    calc L * s ≤ (|L| + 1) * δ := by
          refine (mul_le_mul_of_nonneg_right (le_abs_self L) hs).trans ?_
          have := abs_nonneg L
          nlinarith
      _ = ε / 3 := by rw [hδ]; field_simp
  obtain ⟨t, htS, htf, hcov⟩ := finite_approx_of_totallyBounded hS δ hδ0
  have h1 : ∀ᶠ k in atTop, ∀ y ∈ t, dist (g k y) (g₀ y) < ε / 3 :=
    (eventually_all_finite htf).2 fun y hy =>
      (Metric.tendsto_nhds.1 (h y (htS hy)) (ε / 3) (by positivity))
  filter_upwards [h1] with k hk x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov hx)
  have hxy' : ‖x - y‖ < δ := by rwa [mem_ball, dist_eq_norm] at hxy
  have h2 : dist (g₀ x) (g₀ y) ≤ ε / 3 := by
    rw [dist_eq_norm]
    exact (hL0 x hx y (htS hy)).trans (hLδ _ (norm_nonneg _) hxy')
  have h3 : dist (g k y) (g k x) ≤ ε / 3 := by
    rw [dist_eq_norm, norm_sub_rev]
    exact (hL k x hx y (htS hy)).trans (hLδ _ (norm_nonneg _) hxy')
  have h4 := hk y hy
  rw [dist_comm] at h4
  calc dist (g₀ x) (g k x) ≤ dist (g₀ x) (g₀ y) + dist (g₀ y) (g k y) + dist (g k y) (g k x) :=
        dist_triangle4 _ _ _ _
    _ < ε := by linarith

/-- Maps with a common Lipschitz constant which converge on a dense set converge everywhere. -/
lemma exists_tendsto_of_dense [CompleteSpace F] {S D : Set ℂ} (hD : S ⊆ closure (S ∩ D))
    {g : ℕ → ℂ → F} {L : ℝ} (hL : ∀ k, ∀ x ∈ S, ∀ y ∈ S, ‖g k x - g k y‖ ≤ L * ‖x - y‖)
    (h : ∀ x ∈ S ∩ D, ∃ a, Tendsto (fun k => g k x) atTop (𝓝 a)) {x : ℂ} (hx : x ∈ S) :
    ∃ a, Tendsto (fun k => g k x) atTop (𝓝 a) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 (hD hx) (ε / (3 * (|L| + 1))) (by positivity)
  obtain ⟨a, ha⟩ := h y hy
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 ha.cauchySeq (ε / 3) (by positivity)
  have h1 : ∀ k, dist (g k x) (g k y) ≤ ε / 3 := fun k => by
    rw [dist_eq_norm]
    rw [dist_eq_norm] at hxy
    calc _ ≤ L * ‖x - y‖ := hL k x hx y hy.1
      _ ≤ (|L| + 1) * (ε / (3 * (|L| + 1))) := by
          refine (mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _)).trans ?_
          have := abs_nonneg L
          have := norm_nonneg (x - y)
          nlinarith
      _ = ε / 3 := by field_simp
  refine ⟨N, fun m hm n hn => ?_⟩
  have h2 := hN m hm n hn
  have h3 := h1 n
  rw [dist_comm] at h3
  calc dist (g m x) (g n x) ≤ dist (g m x) (g m y) + dist (g m y) (g n y) + dist (g n y) (g n x) :=
        dist_triangle4 _ _ _ _
    _ < ε := by linarith [h1 m]

/-- Convergence of the derivatives at a point. -/
lemma exists_tendsto_fderiv [CompleteSpace F] {c : ℂ} {r : ℝ} {g : ℕ → ℂ → F}
    {g' : ℕ → ℂ → ℂ →L[ℝ] F} {g₀ : ℂ → F} {L : ℝ}
    (hg : ∀ k, ∀ z ∈ ball c r, HasFDerivAt (g k) (g' k z) z)
    (hL : ∀ k, ∀ x ∈ ball c r, ∀ y ∈ ball c r, ‖g' k x - g' k y‖ ≤ L * ‖x - y‖)
    (h : TendstoUniformlyOn g g₀ atTop (ball c r)) {z : ℂ} (hz : z ∈ ball c r) :
    ∃ A, Tendsto (fun k => g' k z) atTop (𝓝 A) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
  obtain ⟨h₀, hh₀, hsub⟩ := Metric.isOpen_iff.1 isOpen_ball z hz
  set M := |L| + 1 with hM
  have hM0 : 0 < M := by positivity
  set s := min (h₀ / 2) (ε / (8 * M)) with hs
  have hs0 : 0 < s := lt_min (by positivity) (by positivity)
  have hsM : 2 * M * s ≤ ε / 4 := by
    have h1 : s ≤ ε / (8 * M) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hsub' : closedBall z s ⊆ ball c r :=
    (closedBall_subset_ball (by linarith [min_le_left (h₀ / 2) (ε / (8 * M))])).trans hsub
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (Metric.tendstoUniformlyOn_iff.1 h (s * ε / 16) (by positivity))
  refine ⟨N, fun m hm n hn => ?_⟩
  set G : ℂ → F := fun x => g m x - g n x with hG
  have hGs : ∀ x ∈ ball c r, ‖G x‖ ≤ s * ε / 8 := fun x hx => by
    have h1 := hN m hm x hx
    have h2 := hN n hn x hx
    rw [dist_comm] at h1
    have h3 := dist_triangle (g m x) (g₀ x) (g n x)
    rw [← dist_eq_norm]; linarith
  have hGd : ∀ x ∈ closedBall z s, HasFDerivWithinAt G (g' m x - g' n x) (closedBall z s) x :=
    fun x hx => ((hg m x (hsub' hx)).sub (hg n x (hsub' hx))).hasFDerivWithinAt
  have hbd : ∀ x ∈ closedBall z s, ‖(g' m x - g' n x) - (g' m z - g' n z)‖ ≤ 2 * M * s := by
    intro x hx
    have hx' : ‖x - z‖ ≤ s := by simpa [dist_eq_norm] using hx
    have h1 : ∀ k, ‖g' k x - g' k z‖ ≤ M * s := fun k =>
      (hL k x (hsub' hx) z hz).trans (mul_le_mul (by linarith [le_abs_self L]) hx'
        (norm_nonneg _) hM0.le)
    calc _ = ‖(g' m x - g' m z) - (g' n x - g' n z)‖ := by congr 1; abel
      _ ≤ _ := (norm_sub_le _ _).trans (by linarith [h1 m, h1 n])
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (M := ε / 2) (by positivity)
    fun w => ?_) (by linarith)
  by_cases hw : w = 0
  · subst hw; simp
  have hwn := norm_pos_iff.2 hw
  set w' := (s / ‖w‖) • w with hw'
  have hwn' : ‖w'‖ = s := by
    rw [hw', norm_smul, norm_div, norm_norm, Real.norm_of_nonneg hs0.le]; field_simp
  have hmem : z + w' ∈ closedBall z s := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hwn']
  have h1 := (convex_closedBall z s).norm_image_sub_le_of_norm_hasFDerivWithin_le' hGd hbd
    (mem_closedBall_self hs0.le) hmem
  rw [add_sub_cancel_left, hwn'] at h1
  have h2 : ‖(g' m z - g' n z) w'‖ ≤ s * (ε / 2) := by
    have h3 := hGs _ (hsub' hmem)
    have h4 := hGs z hz
    calc _ = ‖(G (z + w') - G z) - (G (z + w') - G z - (g' m z - g' n z) w')‖ := by
          congr 1; abel
      _ ≤ ‖G (z + w')‖ + ‖G z‖ + 2 * M * s * s :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) h1)
      _ ≤ _ := by nlinarith
  have h5 : w = (‖w‖ / s) • w' := by
    rw [hw', smul_smul, show ‖w‖ / s * (s / ‖w‖) = 1 by field_simp, one_smul]
  calc ‖(g' m z - g' n z) w‖ = ‖w‖ / s * ‖(g' m z - g' n z) w'‖ := by
        conv_lhs => rw [h5]
        rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
    _ ≤ ‖w‖ / s * (s * (ε / 2)) := by gcongr
    _ = ε / 2 * ‖w‖ := by field_simp

lemma lipschitz_of_fderiv_bound {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {c : ℂ} {r C : ℝ} {f : ℂ → G} {f' : ℂ → ℂ →L[ℝ] G}
    (hf : ∀ z ∈ ball c r, HasFDerivAt f (f' z) z) (hC : ∀ z ∈ ball c r, ‖f' z‖ ≤ C) :
    ∀ x ∈ ball c r, ∀ y ∈ ball c r, ‖f x - f y‖ ≤ C * ‖x - y‖ := fun _ hx _ hy =>
  (convex_ball c r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (hf z hz).hasFDerivWithinAt) hC hy hx

/-- **Smooth limits.**  If the derivatives of every order of smooth maps on a disc are bounded and
the maps converge pointwise, then the limit is smooth and all derivatives converge uniformly. -/
theorem smooth_limit [CompleteSpace F] {c : ℂ} {r : ℝ} {g : ℕ → ℂ → F} {g₀ : ℂ → F}
    (hg : ∀ k, ContDiffOn ℝ ∞ (g k) (ball c r))
    (hb : ∀ n : ℕ, ∃ C : ℝ, ∀ k, ∀ z ∈ ball c r, ‖iteratedFDeriv ℝ n (g k) z‖ ≤ C)
    (h : ∀ z ∈ ball c r, Tendsto (fun k => g k z) atTop (𝓝 (g₀ z))) :
    ContDiffOn ℝ ∞ g₀ (ball c r) ∧ ∀ n : ℕ,
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ n (g k)) (iteratedFDeriv ℝ n g₀) atTop
        (ball c r) := by
  choose C hC using hb
  have hO : IsOpen (ball c r) := isOpen_ball
  have hder : ∀ (n k : ℕ), ∀ z ∈ ball c r, HasFDerivAt (iteratedFDeriv ℝ n (g k))
      (iteratedFDeriv ℝ (n + 1) (g k) z).curryLeft z := fun n k z hz => by
    have h1 : DifferentiableAt ℝ (iteratedFDeriv ℝ n (g k)) z :=
      ((hg k).contDiffAt (hO.mem_nhds hz)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast WithTop.coe_lt_top n)
    have h2 := h1.hasFDerivAt
    have h3 : (iteratedFDeriv ℝ (n + 1) (g k) z).curryLeft =
        fderiv ℝ (iteratedFDeriv ℝ n (g k)) z := by
      ext w v
      rfl
    rwa [h3]
  have hbd : ∀ (n k : ℕ), ∀ z ∈ ball c r,
      ‖(iteratedFDeriv ℝ (n + 1) (g k) z).curryLeft‖ ≤ C (n + 1) := fun n k z hz => by
    rw [ContinuousMultilinearMap.curryLeft_norm]; exact hC (n + 1) k z hz
  have htb : TotallyBounded (ball c r) := 
    (isCompact_closedBall c r).totallyBounded.subset ball_subset_closedBall
  have hlip : ∀ n k : ℕ, ∀ x ∈ ball c r, ∀ y ∈ ball c r,
      ‖iteratedFDeriv ℝ n (g k) x - iteratedFDeriv ℝ n (g k) y‖ ≤ C (n + 1) * ‖x - y‖ :=
    fun n k => lipschitz_of_fderiv_bound (hder n k) (hbd n k)
  -- pointwise limits of all derivatives
  have hpt : ∀ n : ℕ, ∀ z ∈ ball c r, ∃ a, Tendsto (fun k => iteratedFDeriv ℝ n (g k) z) atTop
      (𝓝 a) := by
    intro n
    induction n with
    | zero =>
      intro z hz
      refine ⟨(continuousMultilinearCurryFin0 ℝ ℂ F).symm (g₀ z), ?_⟩
      simp only [iteratedFDeriv_zero_eq_comp, Function.comp_def]
      exact ((continuousMultilinearCurryFin0 ℝ ℂ F).symm.continuous.tendsto _).comp (h z hz)
    | succ n ih =>
      intro z hz
      classical
      choose! a ha using ih
      have h1 := tendstoUniformlyOn_of_lipschitz htb (hlip n) ha
      have h2 : ∀ k, ∀ x ∈ ball c r, ∀ y ∈ ball c r,
          ‖(iteratedFDeriv ℝ (n + 1) (g k) x).curryLeft -
            (iteratedFDeriv ℝ (n + 1) (g k) y).curryLeft‖ ≤ C (n + 1 + 1) * ‖x - y‖ := by
        intro k x hx y hy
        have h3 : (iteratedFDeriv ℝ (n + 1) (g k) x).curryLeft -
            (iteratedFDeriv ℝ (n + 1) (g k) y).curryLeft =
            (iteratedFDeriv ℝ (n + 1) (g k) x - iteratedFDeriv ℝ (n + 1) (g k) y).curryLeft := by
          ext w v; rfl
        rw [h3, ContinuousMultilinearMap.curryLeft_norm]
        exact hlip (n + 1) k x hx y hy
      obtain ⟨A, hA⟩ := exists_tendsto_fderiv (hder n) h2 h1 hz
      set Λ := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => ℂ) F).symm
      refine ⟨Λ A, ?_⟩
      have h4 := (Λ.continuous.tendsto _).comp hA
      refine h4.congr fun k => ?_
      exact Λ.apply_symm_apply (iteratedFDeriv ℝ (n + 1) (g k) z)
  classical
  choose! p hp using hpt
  have hunif : ∀ n, TendstoUniformlyOn (fun k => iteratedFDeriv ℝ n (g k)) (p n) atTop
      (ball c r) := fun n => tendstoUniformlyOn_of_lipschitz htb (hlip n) (hp n)
  have hT : HasFTaylorSeriesUpToOn ∞ g₀ (fun z n => p n z) (ball c r) := by
    refine ⟨fun z hz => ?_, fun n _ z hz => ?_, fun n _ => ?_⟩
    · have h1 : Tendsto (fun k => (continuousMultilinearCurryFin0 ℝ ℂ F)
          (iteratedFDeriv ℝ 0 (g k) z)) atTop
          (𝓝 (continuousMultilinearCurryFin0 ℝ ℂ F (p 0 z))) :=
        ((continuousMultilinearCurryFin0 ℝ ℂ F).continuous.tendsto _).comp (hp 0 z hz)
      exact tendsto_nhds_unique (h1.congr fun k => by simp [iteratedFDeriv_zero_eq_comp])
        (h z hz)
    · set Λ := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => ℂ) F
      have h1 : TendstoUniformlyOn (fun k z => Λ (iteratedFDeriv ℝ (n + 1) (g k) z))
          (fun z => Λ (p (n + 1) z)) atTop (ball c r) :=
        Λ.isometry.uniformContinuous.comp_tendstoUniformlyOn (hunif (n + 1))
      exact (hasFDerivAt_of_tendstoUniformlyOn hO h1 (hder n) (hp n) hz).hasFDerivWithinAt
    · refine (hunif n).continuousOn (Frequently.of_forall fun k z hz => ?_)
      exact (hder n k z hz).continuousAt.continuousWithinAt
  refine ⟨hT.contDiffOn, fun n => (hunif n).congr_right fun z hz => ?_⟩
  have h1 := hT.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := n) (by exact_mod_cast le_top)
    hO.uniqueDiffOn hz
  rw [iteratedFDerivWithin_of_isOpen n hO hz] at h1
  exact h1

end GWMemoir.General
