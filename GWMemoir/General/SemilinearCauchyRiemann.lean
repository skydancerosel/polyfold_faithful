import GWMemoir.General.CauchyTransformEstimates
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Semilinear equations `∂̄U = H(U)`: bounds for all derivatives

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Remark 4.10 (p. 104): "gradient bounds imply `C^∞`-bounds".  In a chart of the target and
in a frame adapted to `J`, a `J`-holomorphic map and its derivative solve an equation
`∂̄U = H(U)` with `H` smooth and `∂̄ = ½ (∂_s + J₀ ∂_t)`, `J₀` constant.  This file proves the
bounds for such equations.  For a solution with values in a compact set `K`:

* `IsDbarSolution J₀ H K O U`: `U` is smooth on `O`, `U(O) ⊆ K`, `∂̄U = H(U)` on `O`.
* **`exists_gradient_bound`**: `|DU(c)| ≤ C / r` on a disc of radius `r ≤ 1` around `c`.
* `dbar_fderiv_eq`, `prolongJ`, `prolongH`, **`IsDbarSolution.prolong`**: `(U, DU)` solves an
  equation of the same kind, `∂̄(U, DU) = (H(U), DH(U) ∘ DU)`.
* **`exists_iteratedFDeriv_bound`**: all derivatives of `U` are bounded on a smaller disc, by a
  constant that depends on `J₀`, `H`, `K` and the radii only;
  `exists_iteratedFDeriv_comp_bound`: the same for `P(U)` with `P` smooth.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology ContDiff Real
open Set Filter MeasureTheory Metric

noncomputable section

namespace GWMemoir.General

universe u

lemma two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ :=
  show ((2 : ℕ∞) : WithTop ℕ∞) ≤ _ from WithTop.coe_le_coe.2 le_top

section Defs

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `U` is a smooth solution of `∂̄U = H(U)` on `O` with values in `K`. -/
structure IsDbarSolution (J₀ : F →L[ℝ] F) (H : F → F) (K : Set F) (O : Set ℂ) (U : ℂ → F) :
    Prop where
  smooth : ContDiffOn ℝ ∞ U O
  mem : ∀ z ∈ O, U z ∈ K
  eq : ∀ z ∈ O, dbar J₀ U z = H (U z)

lemma IsDbarSolution.mono {J₀ : F →L[ℝ] F} {H : F → F} {K K' : Set F} {O O' : Set ℂ} {U : ℂ → F}
    (h : IsDbarSolution J₀ H K O U) (hO : O' ⊆ O) (hK : ∀ z ∈ O', U z ∈ K') :
    IsDbarSolution J₀ H K' O' U :=
  ⟨h.smooth.mono hO, hK, fun z hz => h.eq z (hO hz)⟩

/-- The complex structure on `F × Hom(ℂ, F)` for the pair `(U, DU)`. -/
def prolongJ (J₀ : F →L[ℝ] F) : (F × (ℂ →L[ℝ] F)) →L[ℝ] (F × (ℂ →L[ℝ] F)) :=
  J₀.prodMap (ContinuousLinearMap.compL ℝ ℂ F F J₀)

lemma prolongJ_apply (J₀ : F →L[ℝ] F) (p : F × (ℂ →L[ℝ] F)) :
    prolongJ J₀ p = (J₀ p.1, J₀.comp p.2) := rfl

lemma prolongJ_sq {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v) (p : F × (ℂ →L[ℝ] F)) :
    prolongJ J₀ (prolongJ J₀ p) = -p := by
  simp only [prolongJ_apply, hJ]
  refine Prod.ext rfl ?_
  ext
  simp [hJ]

/-- The right-hand side of the equation for `(U, DU)`. -/
def prolongH (H : F → F) (p : F × (ℂ →L[ℝ] F)) : F × (ℂ →L[ℝ] F) :=
  (H p.1, (fderiv ℝ H p.1).comp p.2)

lemma contDiffOn_prolongH {H : F → F} {Ω : Set F} (hΩ : IsOpen Ω) (hH : ContDiffOn ℝ ∞ H Ω) :
    ContDiffOn ℝ ∞ (prolongH H) (Ω ×ˢ univ) := by
  have h1 : MapsTo Prod.fst (Ω ×ˢ (univ : Set (ℂ →L[ℝ] F))) Ω := fun p hp => hp.1
  exact (hH.comp contDiffOn_fst h1).prodMk
    (((hH.fderiv_of_isOpen hΩ (m := ∞) (by simp)).comp contDiffOn_fst h1).clm_comp contDiffOn_snd)

/-- The derivative of a solution of `∂̄U = H(U)` solves the linearized equation. -/
theorem dbar_fderiv_eq {J₀ : F →L[ℝ] F} {H : F → F} {O : Set ℂ} {U : ℂ → F} (hO : IsOpen O)
    (hU : ContDiffOn ℝ ∞ U O) (h : ∀ z ∈ O, dbar J₀ U z = H (U z)) {z : ℂ} (hz : z ∈ O)
    (hHd : DifferentiableAt ℝ H (U z)) :
    dbar (ContinuousLinearMap.compL ℝ ℂ F F J₀) (fderiv ℝ U) z =
      (fderiv ℝ H (U z)).comp (fderiv ℝ U z) := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ U) O := hU.fderiv_of_isOpen hO (by simp)
  have hUz : ContDiffAt ℝ ∞ U z := hU.contDiffAt (hO.mem_nhds hz)
  have hd1 : DifferentiableAt ℝ U z := hUz.differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ U) z :=
    (hD.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  have hsymm : ∀ v w, fderiv ℝ (fderiv ℝ U) z v w = fderiv ℝ (fderiv ℝ U) z w v :=
    fun v w => (hUz.isSymmSndFDerivAt (by simpa using two_le_infty)).eq v w
  have e2 : fderiv ℝ (dbar J₀ U) z = (fderiv ℝ H (U z)).comp (fderiv ℝ U z) := by
    have h1 : dbar J₀ U =ᶠ[𝓝 z] fun w => H (U w) := by
      filter_upwards [hO.mem_nhds hz] with w hw using h w hw
    rw [h1.fderiv_eq]
    exact (hHd.hasFDerivAt.comp z hd1.hasFDerivAt).fderiv
  rw [← e2]
  ext1 v
  have h1 : HasFDerivAt (fun w => fderiv ℝ U w 1) ((fderiv ℝ (fderiv ℝ U) z).flip 1) z := by
    have := hd2.hasFDerivAt.clm_apply (hasFDerivAt_const (1 : ℂ) z)
    exact this.congr_fderiv (by ext; simp)
  have h2 : HasFDerivAt (fun w => fderiv ℝ U w Complex.I)
      ((fderiv ℝ (fderiv ℝ U) z).flip Complex.I) z := by
    have := hd2.hasFDerivAt.clm_apply (hasFDerivAt_const Complex.I z)
    exact this.congr_fderiv (by ext; simp)
  have h3 : HasFDerivAt (dbar J₀ U) ((1 / 2 : ℝ) • ((fderiv ℝ (fderiv ℝ U) z).flip 1 +
      J₀.comp ((fderiv ℝ (fderiv ℝ U) z).flip Complex.I))) z :=
    (h1.add (J₀.hasFDerivAt.comp z h2)).const_smul (1 / 2 : ℝ)
  rw [h3.fderiv]
  simp [dbar, hsymm]

/-- **The prolongation**: `(U, DU)` solves an equation of the same kind. -/
theorem IsDbarSolution.prolong {J₀ : F →L[ℝ] F} {H : F → F} {Ω K : Set F} {O : Set ℂ} {U : ℂ → F}
    (hΩ : IsOpen Ω) (hH : ContDiffOn ℝ ∞ H Ω) (hK : K ⊆ Ω) (hO : IsOpen O)
    (h : IsDbarSolution J₀ H K O U) {C : ℝ} (hC : ∀ z ∈ O, ‖fderiv ℝ U z‖ ≤ C) :
    IsDbarSolution (prolongJ J₀) (prolongH H) (K ×ˢ closedBall 0 C) O
      fun z => (U z, fderiv ℝ U z) := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ U) O := h.smooth.fderiv_of_isOpen hO (by simp)
  refine ⟨h.smooth.prodMk hD, fun z hz => ⟨h.mem z hz, by simpa using hC z hz⟩, fun z hz => ?_⟩
  have hd1 : DifferentiableAt ℝ U z :=
    (h.smooth.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ U) z :=
    (hD.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  have e1 : dbar (prolongJ J₀) (fun z => (U z, fderiv ℝ U z)) z =
      (dbar J₀ U z, dbar (ContinuousLinearMap.compL ℝ ℂ F F J₀) (fderiv ℝ U) z) := by
    rw [dbar, (hd1.hasFDerivAt.prodMk hd2.hasFDerivAt).fderiv]
    rfl
  rw [e1, h.eq z hz, dbar_fderiv_eq hO h.smooth h.eq hz
    ((hH.contDiffAt (hΩ.mem_nhds (hK (h.mem z hz)))).differentiableAt (by simp))]
  rfl

end Defs

/-! ## 2. The bound for the first derivative -/

section Gradient

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

lemma exists_bound_on_compact {X G : Type*} [TopologicalSpace X] [NormedAddCommGroup G] {K : Set X}
    (hK : IsCompact K) {f : X → G} (hf : ContinuousOn f K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  exact ⟨max C 0, le_max_right _ _, fun x hx => (hC x hx).trans (le_max_left _ _)⟩

/-- **The bound for the first derivative** of a bounded solution of `∂̄U = H(U)`. -/
theorem exists_gradient_bound {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v) {H : F → F}
    {Ω K : Set F} (hΩ : IsOpen Ω) (hH : ContDiffOn ℝ ∞ H Ω) (hKc : IsCompact K) (hK : K ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : ℂ) (r : ℝ), 0 < r → r ≤ 1 → ∀ U : ℂ → F,
      IsDbarSolution J₀ H K (ball c r) U → ‖fderiv ℝ U c‖ ≤ C / r := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  obtain ⟨C, hC0, hC⟩ := exists_gradient_estimate hJ
  obtain ⟨A, hA0, hA⟩ := exists_bound_on_compact hKc (continuousOn_id (s := K))
  obtain ⟨B, hB0, hB⟩ := exists_bound_on_compact hKc (hH.continuousOn.mono hK)
  obtain ⟨L, hL0, hL⟩ := exists_bound_on_compact hKc
    ((hH.continuousOn_fderiv_of_isOpen hΩ (by simp)).mono hK)
  set θ : ℝ := 1 / (4 * (C * L + 1)) with hθ
  have hCL : 0 ≤ C * L := mul_nonneg hC0 hL0
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 / 2 := by
    rw [hθ]; apply one_div_le_one_div_of_le <;> linarith
  have hθ2 : 2 * C * θ * L ≤ 1 / 2 := by
    rw [hθ, show 2 * C * (1 / (4 * (C * L + 1))) * L = 2 * (C * L) / (4 * (C * L + 1)) by ring,
      div_le_iff₀ (by positivity)]
    linarith
  refine ⟨2 * C * (A / θ + B), by positivity, fun c r hr hr1 U hU => ?_⟩
  have hUc : ContinuousOn (fderiv ℝ U) (ball c r) :=
    hU.smooth.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)
  have key : ∀ ρ, 0 < ρ → ρ < r → ρ * ‖fderiv ℝ U c‖ ≤ 2 * C * (A / θ + B) := by
    intro ρ hρ hρr
    have hsub : closedBall c ρ ⊆ ball c r := closedBall_subset_ball hρr
    set φ : ℂ → ℝ := fun z => (ρ - ‖z - c‖) * ‖fderiv ℝ U z‖ with hφ
    have hφc : ContinuousOn φ (closedBall c ρ) :=
      (Continuous.continuousOn (by fun_prop)).mul (hUc.mono hsub).norm
    obtain ⟨z₀, hz₀, hmax⟩ := (isCompact_closedBall c ρ).exists_isMaxOn
      ⟨c, mem_closedBall_self hρ.le⟩ hφc
    have hcc : ρ * ‖fderiv ℝ U c‖ ≤ φ z₀ := by
      have := hmax (mem_closedBall_self hρ.le); simpa [hφ] using this
    refine hcc.trans ?_
    set M := φ z₀ with hM
    have hz₀' : ‖z₀ - c‖ ≤ ρ := by simpa [dist_eq_norm] using hz₀
    set d := ρ - ‖z₀ - c‖ with hd
    have hd0 : 0 ≤ d := by linarith
    rcases hd0.eq_or_lt with hd0 | hd0
    · have : M = 0 := by rw [hM, hφ]; simp only; rw [← hd, ← hd0, zero_mul]
      rw [this]; positivity
    have hd1 : d ≤ 1 := by linarith [norm_nonneg (z₀ - c)]
    have hM0 : 0 ≤ M := mul_nonneg hd0.le (norm_nonneg _)
    have hball : ∀ z ∈ closedBall z₀ (θ * d), d / 2 ≤ ρ - ‖z - c‖ := by
      intro z hz
      have h1 : ‖z - z₀‖ ≤ θ * d := by simpa [dist_eq_norm] using hz
      have h2 : ‖z - c‖ ≤ ‖z - z₀‖ + ‖z₀ - c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      have h3 : θ * d ≤ 1 / 2 * d := mul_le_mul_of_nonneg_right hθ1 hd0.le
      linarith
    have hsub2 : closedBall z₀ (θ * d) ⊆ closedBall c ρ := fun z hz => by
      have := hball z hz
      rw [mem_closedBall, dist_eq_norm]; linarith
    have hg : ∀ z ∈ closedBall z₀ (θ * d), ‖fderiv ℝ U z‖ ≤ 2 * M / d := by
      intro z hz
      have h1 : φ z ≤ M := hmax (hsub2 hz)
      have h2 := hball z hz
      rw [le_div_iff₀ hd0]
      have h3 : d / 2 * ‖fderiv ℝ U z‖ ≤ φ z :=
        mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      linarith
    have hKO : MapsTo U (ball c r) Ω := fun z hz => hK (hU.mem z hz)
    have h := hC U (fun z => H (U z)) (ball c r) z₀ (θ * d) (by positivity) isOpen_ball
      (hsub2.trans hsub) (hU.smooth.of_le (by simp)) (hH.comp hU.smooth hKO)
      (fun z hz => hU.eq z (hsub (hsub2 hz))) A B (L * (2 * M / d))
      (fun z hz => hA _ (hU.mem z (hsub (hsub2 hz))))
      (fun z hz => hB _ (hU.mem z (hsub (hsub2 hz)))) fun z hz => by
        have hz' := hsub (hsub2 hz)
        have hHd : DifferentiableAt ℝ H (U z) :=
          (hH.contDiffAt (hΩ.mem_nhds (hKO hz'))).differentiableAt (by simp)
        have hUd : DifferentiableAt ℝ U z :=
          (hU.smooth.contDiffAt (isOpen_ball.mem_nhds hz')).differentiableAt (by simp)
        have e : fderiv ℝ (fun z => H (U z)) z = (fderiv ℝ H (U z)).comp (fderiv ℝ U z) :=
          (hHd.hasFDerivAt.comp z hUd.hasFDerivAt).fderiv
        rw [e]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hL _ (hU.mem z hz')) (hg z hz) (norm_nonneg _) hL0)
    have h1 : M ≤ d * (C * ((θ * d)⁻¹ * A + B + θ * d * (L * (2 * M / d)))) := by
      rw [hM, hφ]; exact mul_le_mul_of_nonneg_left h hd0.le
    have h2 : d * (C * ((θ * d)⁻¹ * A + B + θ * d * (L * (2 * M / d)))) =
        C * (A / θ + d * B) + (2 * C * θ * L) * (d * M) := by field_simp
    rw [h2] at h1
    have h3 : (2 * C * θ * L) * (d * M) ≤ 1 / 2 * M :=
      mul_le_mul hθ2 (mul_le_of_le_one_left hM0 hd1) (by positivity) (by norm_num)
    have h4 : C * (A / θ + d * B) ≤ C * (A / θ + B) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hC0
    linarith
  rw [le_div_iff₀ hr]
  by_contra hcon
  push Not at hcon
  have hn : 0 < ‖fderiv ℝ U c‖ := by
    by_contra h0
    have h1 : ‖fderiv ℝ U c‖ = 0 := le_antisymm (not_lt.1 h0) (norm_nonneg _)
    rw [h1, zero_mul] at hcon
    exact absurd hcon (not_lt.2 (by positivity))
  set N := 2 * C * (A / θ + B) with hN
  have hN0 : 0 ≤ N := by positivity
  have h1 : N / ‖fderiv ℝ U c‖ < r := by rw [div_lt_iff₀ hn]; linarith
  obtain ⟨ρ, h2, h3⟩ := exists_between h1
  have h4 := key ρ (lt_of_le_of_lt (by positivity) h2) h3
  rw [div_lt_iff₀ hn] at h2
  linarith

/-- The first derivative on a smaller disc. -/
theorem exists_gradient_bound_on {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v) {H : F → F}
    {Ω K : Set F} (hΩ : IsOpen Ω) (hH : ContDiffOn ℝ ∞ H Ω) (hKc : IsCompact K) (hK : K ⊆ Ω)
    {r' r : ℝ} (hr : r' < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : ℂ) (U : ℂ → F), IsDbarSolution J₀ H K (ball c r) U →
      ∀ z ∈ ball c r', ‖fderiv ℝ U z‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_gradient_bound hJ hΩ hH hKc hK
  have hm : 0 < min (r - r') 1 := lt_min (by linarith) one_pos
  refine ⟨C / min (r - r') 1, by positivity, fun c U hU z hz => ?_⟩
  refine hC z _ hm (min_le_right _ _) U (hU.mono ?_ fun w hw => hU.mem w ?_) <;>
    [skip; revert w] <;>
    exact ball_subset_ball' (by rw [mem_ball] at hz; linarith [min_le_left (r - r') 1])

end Gradient

/-! ## 3. All derivatives -/

/-- **Bounds for all derivatives** of the solutions of `∂̄U = H(U)` with values in a compact set. -/
theorem exists_iteratedFDeriv_bound (n : ℕ) : ∀ {F : Type u} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : F →L[ℝ] F}, (∀ v, J₀ (J₀ v) = -v) →
    ∀ {H : F → F} {Ω K : Set F}, IsOpen Ω → ContDiffOn ℝ ∞ H Ω → IsCompact K → K ⊆ Ω →
    ∀ {r' r : ℝ}, r' < r → ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : ℂ) (U : ℂ → F),
      IsDbarSolution J₀ H K (ball c r) U → ∀ z ∈ ball c r', ‖iteratedFDeriv ℝ n U z‖ ≤ C := by
  induction n with
  | zero =>
    intro F _ _ _ J₀ hJ H Ω K hΩ hH hKc hK r' r hr
    obtain ⟨A, hA0, hA⟩ := exists_bound_on_compact hKc (continuousOn_id (s := K))
    refine ⟨A, hA0, fun c U hU z hz => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    exact hA _ (hU.mem z (ball_subset_ball hr.le hz))
  | succ n ih =>
    intro F _ _ _ J₀ hJ H Ω K hΩ hH hKc hK r' r hr
    obtain ⟨ρ, h1, h2⟩ := exists_between hr
    obtain ⟨C, hC0, hC⟩ := exists_gradient_bound_on hJ hΩ hH hKc hK h2
    obtain ⟨C', hC'0, hC'⟩ := ih (prolongJ_sq hJ) (hΩ.prod isOpen_univ) (contDiffOn_prolongH hΩ hH)
      (hKc.prod (isCompact_closedBall (0 : ℂ →L[ℝ] F) C))
      (prod_mono hK (subset_univ _)) h1
    refine ⟨C', hC'0, fun c U hU z hz => ?_⟩
    have hU' : IsDbarSolution J₀ H K (ball c ρ) U :=
      hU.mono (ball_subset_ball h2.le) fun w hw => hU.mem w (ball_subset_ball h2.le hw)
    have hp := hU'.prolong hΩ hH hK isOpen_ball (hC c U hU)
    have hz' : z ∈ ball c ρ := ball_subset_ball h1.le hz
    have h3 := hC' c _ hp z hz
    rw [← norm_iteratedFDeriv_fderiv]
    have h4 := (ContinuousLinearMap.snd ℝ F (ℂ →L[ℝ] F)).norm_iteratedFDeriv_comp_left
      (f := fun z => (U z, fderiv ℝ U z)) (x := z) (N := ∞) (n := n)
      (hp.smooth.contDiffAt (isOpen_ball.mem_nhds hz')) (by exact_mod_cast le_top)
    refine (h4.trans (mul_le_of_le_one_left (norm_nonneg _)
      (ContinuousLinearMap.norm_snd_le ℝ F (ℂ →L[ℝ] F)))).trans h3

/-- **Bounds for the derivatives of a smooth function of a solution.** -/
theorem exists_iteratedFDeriv_comp_bound (n : ℕ) {F : Type u} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v) {H : F → F} {Ω K : Set F} (hΩ : IsOpen Ω)
    (hH : ContDiffOn ℝ ∞ H Ω) (hKc : IsCompact K) (hK : K ⊆ Ω) {P : F → G}
    (hP : ContDiffOn ℝ ∞ P Ω) {r' r : ℝ} (hr : r' < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : ℂ) (U : ℂ → F), IsDbarSolution J₀ H K (ball c r) U →
      ∀ z ∈ ball c r', ‖iteratedFDeriv ℝ n (fun z => P (U z)) z‖ ≤ C := by
  choose D hD0 hD using fun i : ℕ => exists_iteratedFDeriv_bound i hJ hΩ hH hKc hK hr
  have h1 : ∀ i : ℕ, ContinuousOn (iteratedFDeriv ℝ i P) Ω := fun i =>
    (hP.continuousOn_iteratedFDerivWithin (m := i) (by exact_mod_cast le_top)
      hΩ.uniqueDiffOn).congr fun x hx => (iteratedFDerivWithin_of_isOpen i hΩ hx).symm
  choose A hA0 hA using fun i : ℕ => exists_bound_on_compact hKc ((h1 i).mono hK)
  set a := ∑ i ∈ Finset.range (n + 1), A i with ha
  set d := 1 + ∑ i ∈ Finset.range (n + 1), D i with hd
  have hAa : ∀ i ≤ n, A i ≤ a := fun i hi =>
    Finset.single_le_sum (fun j _ => hA0 j) (Finset.mem_range.2 (by omega))
  have hDd : ∀ i ≤ n, D i ≤ d := fun i hi =>
    (Finset.single_le_sum (fun j _ => hD0 j) (Finset.mem_range.2 (by omega))).trans
      (le_add_of_nonneg_left zero_le_one)
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun i _ => hA0 i
  have hd1 : 1 ≤ d := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hD0 i)
  refine ⟨n.factorial * a * d ^ n, by positivity, fun c U hU z hz => ?_⟩
  have hzr := ball_subset_ball hr.le hz
  have hm : MapsTo U (ball c r) Ω := fun w hw => hK (hU.mem w hw)
  have h := norm_iteratedFDerivWithin_comp_le hP hU.smooth
    (show ((n : ℕ) : WithTop ℕ∞) ≤ ∞ by exact_mod_cast le_top) hΩ.uniqueDiffOn
    isOpen_ball.uniqueDiffOn hm hzr (C := a) (D := d)
    (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen i hΩ (hm hzr)]
      exact (hA i _ (hU.mem z hzr)).trans (hAa i hi))
    (fun i hi1 hi => by
      rw [iteratedFDerivWithin_of_isOpen i isOpen_ball hzr]
      exact ((hD i c U hU z hz).trans (hDd i hi)).trans (le_self_pow₀ hd1 (by omega)))
  rwa [iteratedFDerivWithin_of_isOpen n isOpen_ball hzr] at h

end GWMemoir.General
