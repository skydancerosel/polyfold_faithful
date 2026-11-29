import GWMemoir.ScSmoothHatAll
import GWMemoir.GluingUniformConst

/-!
# Theorem 2.49(2): the circle average at a moving point, shifted bumps and plateaus

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4, Theorem 2.49, p. 50.

The projection `π_a` of the gluing differs from the hat projection `π̂_a` by a term of rank one,
`r ↦ [r]_a e_a`, where `[r]_a` is the circle average at `s = ±R/2` and `e_a` the class of the
constant on the half-cylinders cut off at `±R/2` (`GWMemoir.ScSmoothGlue249Base`).  This file proves
the analytic facts about the two factors.

* `trH_abs_le`: `|[u]_σ| ≤ K e^{-d(|σ| - 1)} ‖u‖` on `H^{k,d}`, `k ≥ 1`.
* `hasDerivAt_trH`: `σ ↦ [u]_σ` is differentiable from `H^{k+1,d}`, with derivative `[∂_s u]_σ`;
  `continuous_trH_joint`: `(σ, u) ↦ [u]_σ` is continuous.
* `hasDerivAt_bump`: for a test function `φ`, `R ↦ τ_{ρR} φ` is differentiable in every
  `H^{n,d}`, with derivative `-ρ τ_{ρR} ∂_s φ`.
* `plat F ε R`: the plateau `s ↦ ρ(εs) F(β(s - εR/2))` (`ε = ±1`, `ρ` the cut-off `trCut`,
  `F(0) = 0` for `ε = 1` and `F(1) = 0` for `ε = -1`); `plat_bound`: its norm in `H^{n,d}` is
  `≤ K e^{dR/2}` for `R ≥ 2` and `d > 0`; `hasDerivAt_plat`: for `R > 2` its derivative in `R` is
  the shifted bump `-(ε/2) τ_{εR/2} (F∘β)'`.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff
open Polyfold Polyfold.CylinderSobolev

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

namespace Glue249

/-! ## 1. The circle average -/

section Trace

variable {k : ℕ} {d : ℝ} {hd : 0 ≤ d}

/-- **The circle average at `σ`** on `H^{k,d}`: `|[u]_σ| ≤ K e^{-d(|σ| - 1)} ‖u‖`. -/
theorem trH_abs_le (hk : 1 ≤ k) : ∃ K, 0 ≤ K ∧ ∀ (σ : ℝ) (u : H k hd),
    |trH hk σ u| ≤ K * Real.exp (-(d * (|σ| - 1))) * ‖u‖ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 0)).exists_bound_of_continuousOn
    continuous_deriv_trCut.continuousOn
  set B := 2 * (1 + |M|)
  refine ⟨B, by positivity, fun σ u => ?_⟩
  set c := Real.exp (d * (|σ| - 1))
  have hc : 0 < c := Real.exp_pos _
  have hωc : ∀ s ∈ Icc (σ - 1) σ, c ≤ guE d s := fun s hs => by
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hd)
    have h1 := abs_sub_abs_le_abs_sub σ s
    have h2 : |σ - s| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
    linarith
  have hω := measurable_guE d
  have hK1 : ∀ s ∈ Icc (σ - 1) σ, |trCut (s - σ)| ≤ 1 + |M| := fun s _ => by
    have h1 := Real.smoothTransition.le_one (2 * (s - σ) + 2)
    have h2 := Real.smoothTransition.nonneg (2 * (s - σ) + 2)
    rw [trCut, abs_of_nonneg h2]; linarith [abs_nonneg M]
  have hK0 : ∀ s ∈ Icc (σ - 1) σ, |deriv trCut (s - σ)| ≤ 1 + |M| := fun s hs => by
    have := hM (s - σ) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self M]
  have e1 := enorm_pairing_trK_le (contDiff_trCut.continuous.comp (continuous_sub_right σ))
    (by positivity) hc hK1 hω hωc (dvCLM k hd (p10 hk) u)
  have e0 := enorm_pairing_trK_le (continuous_deriv_trCut.comp (continuous_sub_right σ))
    (by positivity) hc hK0 hω hωc (valCLM k hd u)
  have g1 : eLpNorm (fun x : ℝ × ℝ => guE d x.1 * dvCLM k hd (p10 hk) u x) 2 cyl ≤
      ENNReal.ofReal ‖u‖ := by
    have e : eLpNorm (fun x : ℝ × ℝ => guE d x.1 * dvCLM k hd (p10 hk) u x) 2 cyl =
        guDv (guE d) u (p10 hk) := by
      unfold guDv
      refine eLpNorm_congr_ae ?_
      filter_upwards [coeFn_dvCLM (p10 hk) u] with x hx
      rw [hx]
    rw [e, guDv_guE]
    exact ENNReal.ofReal_le_ofReal (norm_wdv_le u _)
  have g0 : eLpNorm (fun x : ℝ × ℝ => guE d x.1 * valCLM k hd u x) 2 cyl ≤
      ENNReal.ofReal ‖u‖ := by
    have e : eLpNorm (fun x : ℝ × ℝ => guE d x.1 * valCLM k hd u x) 2 cyl =
        guDv (guE d) u (idx0 k) := by
      unfold guDv
      refine eLpNorm_congr_ae ?_
      filter_upwards [dv_idx0 (H.toSub u)] with x hx
      rw [hx, valCLM_apply]
    rw [e, guDv_guE]
    exact ENNReal.ofReal_le_ofReal (norm_wdv_le u _)
  have htr : trH hk σ u =
      pairing (trK σ fun s => trCut (s - σ))
          (memLp_trK σ (contDiff_trCut.continuous.comp (continuous_sub_right σ)))
          (dvCLM k hd (p10 hk) u) +
        pairing (trK σ fun s => deriv trCut (s - σ))
          (memLp_trK σ (continuous_deriv_trCut.comp (continuous_sub_right σ)))
          (valCLM k hd u) := rfl
  have hlin : ENNReal.ofReal |trH hk σ u| ≤ ENNReal.ofReal (B / c * ‖u‖) := by
    rw [htr]
    calc _ ≤ ENNReal.ofReal (|pairing (trK σ fun s => trCut (s - σ))
            (memLp_trK σ (contDiff_trCut.continuous.comp (continuous_sub_right σ)))
            (dvCLM k hd (p10 hk) u)| +
          |pairing (trK σ fun s => deriv trCut (s - σ))
            (memLp_trK σ (continuous_deriv_trCut.comp (continuous_sub_right σ)))
            (valCLM k hd u)|) := ENNReal.ofReal_le_ofReal (abs_add_le _ _)
      _ ≤ ENNReal.ofReal ((1 + |M|) / c) * ENNReal.ofReal ‖u‖ +
          ENNReal.ofReal ((1 + |M|) / c) * ENNReal.ofReal ‖u‖ := by
          rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
          exact add_le_add (e1.trans (mul_le_mul_right g1 _)) (e0.trans (mul_le_mul_right g0 _))
      _ = ENNReal.ofReal (B / c * ‖u‖) := by
          rw [← two_mul, ← ENNReal.ofReal_mul (by positivity), show (2 : ℝ≥0∞) = ENNReal.ofReal 2
            by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          rw [show B = 2 * (1 + |M|) from rfl, mul_div_assoc]
          ring
  have h := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hlin
  calc |trH hk σ u| ≤ B / c * ‖u‖ := h
    _ = B * Real.exp (-(d * (|σ| - 1))) * ‖u‖ := by
      rw [Real.exp_neg]; simp only [c, div_eq_mul_inv]

/-- `[u]_σ = [τ_{-σ} u]_0`. -/
lemma trH_eq_shift (hk : 1 ≤ k) (σ : ℝ) (u : H k hd) :
    trH hk σ u = trH hk 0 (shH (-σ) 0 u) := by
  rw [trH_shH, zero_sub, neg_neg]

/-- `(σ, u) ↦ [u]_σ` is continuous. -/
theorem continuous_trH_joint (hk : 1 ≤ k) :
    Continuous fun q : ℝ × H k hd => trH hk q.1 q.2 := by
  have e : (fun q : ℝ × H k hd => trH hk q.1 q.2) =
      fun q => trH hk 0 (shH (-q.1) 0 q.2) := funext fun q => trH_eq_shift hk q.1 q.2
  rw [e]
  have hc : Continuous fun q : ℝ × H k hd => (((-q.1, (0 : ℝ)), q.2) : (ℝ × ℝ) × H k hd) :=
    (continuous_fst.neg.prodMk continuous_const).prodMk continuous_snd
  have h2 := (continuous_shH_joint (k := k) (hd := hd)).comp hc
  have h3 := (trH hk 0).continuous.comp h2
  exact h3

/-- **The derivative of the circle average in the point**: `d/dσ [u]_σ = [∂_s u]_σ`. -/
theorem hasDerivAt_trH (hk : 1 ≤ k) (W : H (k + 1) hd) (σ₀ : ℝ) :
    HasDerivAt (fun σ => trH hk σ (inclH hd hd (Nat.le_succ k) le_rfl W))
      (trH hk σ₀ (GWMemoir.dsH k hd W)) σ₀ := by
  have h1 := (hasDerivAt_shH_s (k := k) (hd := hd) W (-σ₀) 0).scomp σ₀ (hasDerivAt_neg σ₀)
  have h2 := (trH hk 0).hasFDerivAt.comp_hasDerivAt σ₀ h1
  have e : (fun σ => trH hk σ (inclH hd hd (Nat.le_succ k) le_rfl W)) =
      (trH hk 0) ∘ ((fun r => shH r 0 (inclH hd hd (Nat.le_succ k) le_rfl W)) ∘ fun σ => -σ) := by
    funext σ; exact trH_eq_shift hk σ _
  rw [e]
  refine h2.congr_deriv ?_
  simp only [neg_one_smul, neg_neg]
  exact (trH_eq_shift hk σ₀ _).symm

end Trace

/-! ## 2. Shifted bumps -/

section Bump

variable {n : ℕ} {d : ℝ} {hd : 0 ≤ d}

/-- Test functions with the same values give the same element. -/
lemma toH_congr {φ ψ : ℝ × ℝ → ℝ} (hφ : IsTest φ) (hψ : IsTest ψ) (h : φ = ψ) :
    toH n hd hφ = toH n hd hψ := by
  subst h; rfl

variable (n hd) in
/-- The shifted bump `τ_{ρR} φ ∈ H^{n,d}` for a test function `φ`. -/
def bump {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) (ρ R : ℝ) : H n hd :=
  shH (ρ * R) 0 (toH n hd hφ)

/-- **The bumps are differentiable in `R`**: `d/dR τ_{ρR} φ = -ρ τ_{ρR} ∂_s φ`. -/
theorem hasDerivAt_bump {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) (ρ R₀ : ℝ) :
    HasDerivAt (fun R => bump n hd hφ ρ R) (-ρ • bump n hd hφ.ds ρ R₀) R₀ := by
  have h1 := (hasDerivAt_shH_s (k := n) (hd := hd) (toH (n + 1) hd hφ) (ρ * R₀) 0).scomp R₀
    ((hasDerivAt_id R₀).const_mul ρ)
  have e : (fun R => bump n hd hφ ρ R) =
      (fun r => shH r 0 (inclH hd hd (Nat.le_succ n) le_rfl (toH (n + 1) hd hφ))) ∘
        fun R => ρ * id R := by
    funext R; simp only [bump, Function.comp, id, GWMemoir.inclH_toH]
  rw [e]
  refine h1.congr_deriv ?_
  rw [GWMemoir.dsH_toH, mul_one, smul_neg, ← neg_smul]
  rfl

lemma norm_bump_le {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) (ρ R : ℝ) :
    ‖bump n hd hφ ρ R‖ ≤
      Fintype.card (CylinderSobolev.idx n) * Real.exp (d * |ρ * R|) * ‖toH n hd hφ‖ :=
  norm_shH_le _ _ _

lemma continuous_bump {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) (ρ : ℝ) :
    Continuous fun R => bump n hd hφ ρ R :=
  continuous_iff_continuousAt.2 fun R => (hasDerivAt_bump hφ ρ R).continuousAt

end Bump

/-! ## 3. Plateaus -/

section Plat

/-- The plateau `s ↦ ρ(εs) F(β(s - εR/2))`. -/
def plat (β F : ℝ → ℝ) (ε R s : ℝ) : ℝ := trCut (ε * s) * F (β (s - ε / 2 * R))

/-- The data of a plateau: `ε = ±1`, `F` smooth and `F(β(s')) = 0` for `εs' ≥ 1`. -/
structure PlatD (β F : ℝ → ℝ) (ε : ℝ) : Prop where
  hF : ContDiff ℝ ∞ F
  hε : ε = 1 ∨ ε = -1
  hvan : ∀ s', 1 ≤ ε * s' → F (β s') = 0

variable {β F : ℝ → ℝ} {ε : ℝ}

lemma PlatD.sq (h : PlatD β F ε) : ε * ε = 1 := by rcases h.hε with rfl | rfl <;> norm_num

lemma PlatD.abs (h : PlatD β F ε) : |ε| = 1 := by rcases h.hε with rfl | rfl <;> norm_num

lemma trCut_eq_zero {x : ℝ} (hx : x ≤ -1) : trCut x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma trCut_eq_one {x : ℝ} (hx : -1 / 2 ≤ x) : trCut x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma plat_lo (R : ℝ) {s : ℝ} (hs : ε * s ≤ -1) : plat β F ε R s = 0 := by
  rw [plat, trCut_eq_zero hs, zero_mul]

lemma plat_hi (h : PlatD β F ε) {R s : ℝ} (hs : R / 2 + 1 ≤ ε * s) : plat β F ε R s = 0 := by
  rw [plat, h.hvan, mul_zero]
  have := h.sq
  have e : ε * (s - ε / 2 * R) = ε * s - (ε * ε) * R / 2 := by ring
  rw [e, this]; linarith

variable (hβ : IsCutoff β)
include hβ

lemma contDiff_plat (h : PlatD β F ε) (R : ℝ) : ContDiff ℝ ∞ (plat β F ε R) := by
  unfold plat
  exact (contDiff_trCut.comp (contDiff_const.mul contDiff_id)).mul
    (h.hF.comp (hβ.smooth.comp (contDiff_id.sub contDiff_const)))

lemma isTest_plat (h : PlatD β F ε) (R : ℝ) : IsTest fun x : ℝ × ℝ => plat β F ε R x.1 :=
  isTest_of_s (contDiff_plat hβ h R) (R := |R| / 2 + 1) fun s hs => by
    have hab : |ε * s| = |s| := by rw [abs_mul, h.abs, one_mul]
    rcases le_abs'.1 (hab ▸ hs) with h1 | h1
    · exact plat_lo R (by linarith [abs_nonneg R])
    · exact plat_hi h (by linarith [le_abs_self R])

/-! ### The profile `F ∘ β` and the cut-off `ρ(ε ·)` -/

lemma deriv_G_out {s : ℝ} (hs : 1 < |s|) : deriv (fun y => F (β y)) s = 0 := by
  rcases lt_abs.1 hs with h1 | h1
  · have e : (fun y => F (β y)) =ᶠ[𝓝 s] fun _ => F 0 := by
      filter_upwards [Ioi_mem_nhds h1] with y hy
      rw [hβ.zero_of_ge (le_of_lt hy)]
    rw [e.deriv_eq, deriv_const]
  · have e : (fun y => F (β y)) =ᶠ[𝓝 s] fun _ => F 1 := by
      filter_upwards [Iio_mem_nhds (show s < -1 by linarith)] with y hy
      rw [hβ.one_of_le y (le_of_lt hy)]
    rw [e.deriv_eq, deriv_const]

lemma contDiff_G (h : PlatD β F ε) : ContDiff ℝ ∞ fun y => F (β y) := h.hF.comp hβ.smooth

lemma isTest_dG (h : PlatD β F ε) : IsTest fun x : ℝ × ℝ => deriv (fun y => F (β y)) x.1 :=
  isTest_of_s (contDiff_infty_iff_deriv.1 (contDiff_G hβ h)).2 (R := 2) fun s hs =>
    deriv_G_out hβ (by linarith)

omit hβ in
lemma mult_trCut (h : PlatD β F ε) (n : ℕ) : Mult n fun s => trCut (ε * s) :=
  mult_of_deriv (χ := fun s => trCut (ε * s)) (contDiff_trCut.comp (contDiff_const.mul contDiff_id))
    (C := 1)
    (fun s => st_abs_le _)
    (hasCompactSupport_deriv_of_locConst (a := -1) (b := 1) fun s hs => by
      have hs' : 1 < |ε * s| := by
        rw [abs_mul, h.abs, one_mul]
        simp only [mem_Icc, not_and_or, not_le] at hs
        rcases hs with hs | hs
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; exact hs
      have hc : Continuous fun y : ℝ => ε * y := continuous_const.mul continuous_id
      rcases lt_abs.1 hs' with h1 | h1
      · filter_upwards [hc.continuousAt.eventually (Ioi_mem_nhds (show (-1 / 2 : ℝ) < ε * s by
          linarith))] with y hy
        show trCut (ε * y) = trCut (ε * s)
        rw [trCut_eq_one (le_of_lt hy), trCut_eq_one (by linarith)]
      · filter_upwards [hc.continuousAt.eventually (Iio_mem_nhds (show ε * s < -1 by
          linarith))] with y hy
        show trCut (ε * y) = trCut (ε * s)
        rw [trCut_eq_zero (le_of_lt hy), trCut_eq_zero (by linarith)]) n

/-- The derivatives of the plateaus are bounded independently of `R`. -/
lemma plat_iteratedDeriv_le (h : PlatD β F ε) (n : ℕ) : ∃ C, 0 ≤ C ∧ ∀ R s, ∀ i ≤ n,
    |iteratedDeriv i (plat β F ε R) s| ≤ C := by
  obtain ⟨C₁, h₁⟩ := (mult_trCut h n).bdd
  obtain ⟨C₂, h₂⟩ := (multβ hβ 0 h.hF n).bdd
  have hC₁ : 0 ≤ C₁ := (abs_nonneg _).trans (h₁ 0 (Nat.zero_le _) 0)
  have hC₂ : 0 ≤ C₂ := (abs_nonneg _).trans (h₂ 0 (Nat.zero_le _) 0)
  have eG : (fun s => F (βa β 0 s)) = fun y => F (β y) := by
    funext y; simp [βa]
  rw [eG] at h₂
  refine ⟨2 ^ n * (C₁ * C₂), by positivity, fun R s i hi => ?_⟩
  have e : plat β F ε R = (fun s => trCut (ε * s)) * fun s => (fun y => F (β y)) (s - ε / 2 * R) :=
    rfl
  have hf : ContDiff ℝ ∞ fun s => trCut (ε * s) := (mult_trCut h n).smooth
  have hg : ContDiff ℝ ∞ fun s => (fun y => F (β y)) (s - ε / 2 * R) :=
    (contDiff_G hβ h).comp (contDiff_id.sub contDiff_const)
  rw [e, iteratedDeriv_mul (hf.contDiffAt.of_le (by exact_mod_cast le_top))
    (hg.contDiffAt.of_le (by exact_mod_cast le_top))]
  have e2 : ∀ j, iteratedDeriv j (fun s => (fun y => F (β y)) (s - ε / 2 * R)) s =
      iteratedDeriv j (fun y => F (β y)) (s - ε / 2 * R) := fun j =>
    congrFun (iteratedDeriv_comp_sub_const (n := j) (f := fun y => F (β y)) (s := ε / 2 * R)) s
  simp only [e2]
  · calc _ ≤ ∑ j ∈ Finset.range (i + 1),
          |(i.choose j : ℝ) * iteratedDeriv j (fun s => trCut (ε * s)) s *
          iteratedDeriv (i - j) (fun y => F (β y)) (s - ε / 2 * R)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (C₁ * C₂) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj' : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          rw [abs_mul, abs_mul, Nat.abs_cast, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (h₁ j (hj'.trans hi) s)
            (h₂ (i - j) ((Nat.sub_le i j).trans hi) _) (abs_nonneg _) hC₁) (by positivity)
      _ = 2 ^ i * (C₁ * C₂) := by
          rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose i
      _ ≤ 2 ^ n * (C₁ * C₂) := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) hi) (by positivity)

omit hβ in
/-- The support of a plateau: `|s| ≤ R/2 + 2 - |s - εR/2|` for `-1 ≤ εs ≤ R/2 + 1`. -/
lemma plat_region (h : PlatD β F ε) {R s : ℝ} (hR : 0 ≤ R) (h1 : -1 ≤ ε * s)
    (h2 : ε * s ≤ R / 2 + 1) : |s| ≤ R / 2 + 2 - |s - ε / 2 * R| := by
  rcases h.hε with rfl | rfl
  · simp only [one_mul] at h1 h2 ⊢
    rcases abs_cases s with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
      rcases abs_cases (s - 1 / 2 * R) with ⟨e2, _⟩ | ⟨e2, _⟩ <;> linarith
  · simp only [neg_mul, one_mul] at h1 h2 ⊢
    rcases abs_cases s with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
      rcases abs_cases (s - -1 / 2 * R) with ⟨e2, _⟩ | ⟨e2, _⟩ <;> linarith

lemma iteratedDeriv_plat_out (h : PlatD β F ε) {R s : ℝ} (hs : ¬(-1 ≤ ε * s ∧ ε * s ≤ R / 2 + 1))
    (i : ℕ) : iteratedDeriv i (plat β F ε R) s = 0 := by
  have hc : Continuous fun y : ℝ => ε * y := continuous_const.mul continuous_id
  have e : plat β F ε R =ᶠ[𝓝 s] 0 := by
    rcases not_and_or.1 hs with h1 | h1
    · filter_upwards [hc.continuousAt.eventually (Iio_mem_nhds (not_le.1 h1))] with y hy
      exact plat_lo R (le_of_lt hy)
    · filter_upwards [hc.continuousAt.eventually (Ioi_mem_nhds (not_le.1 h1))] with y hy
      exact plat_hi h (le_of_lt hy)
  rw [e.iteratedDeriv_eq i]; simp

/-- **The norm of a plateau**: `‖ρ(εs) F(β(s - εR/2))‖_{H^{n,d}} ≤ K e^{dR/2}` for `d > 0`. -/
theorem plat_bound (h : PlatD β F ε) (n : ℕ) {d : ℝ} (hd : 0 < d) : ∃ K, 0 ≤ K ∧ ∀ R, 0 ≤ R →
    ‖toH n hd.le (isTest_plat hβ h R)‖ ≤ K * Real.exp (d * R / 2) := by
  obtain ⟨C, hC, hb⟩ := plat_iteratedDeriv_le hβ h n
  have hE := memLp_exp_neg_abs hd
  set E0 := eLpNorm (fun x : ℝ × ℝ => Real.exp (-d * |x.1|)) 2 cyl
  have hE0 : E0 ≠ ⊤ := hE.eLpNorm_ne_top
  set N := Fintype.card (CylinderSobolev.idx n)
  refine ⟨N * (C * Real.exp (2 * d) * E0.toReal), by positivity, fun R hR => ?_⟩
  set u := toH n hd.le (isTest_plat hβ h R)
  set B := C * Real.exp (2 * d) * Real.exp (d * R / 2)
  have hB : 0 ≤ B := by positivity
  have hpt : ∀ p : CylinderSobolev.idx n, guDv (guE d) u p ≤ ENNReal.ofReal B * E0 := fun p => by
    unfold guDv
    rw [show E0 = eLpNorm (fun x : ℝ × ℝ => Real.exp (-d * |x.1 - ε / 2 * R|)) 2 cyl from
      (eLpNorm_exp_neg_abs_sub d (ε / 2 * R)).symm, ← Real.enorm_eq_ofReal hB,
      ← eLpNorm_const_smul]
    rw [eLpNorm_congr_ae (g := fun x : ℝ × ℝ =>
      guE d x.1 * pD p.1.1 p.1.2 (fun x : ℝ × ℝ => plat β F ε R x.1) x)]
    swap
    · filter_upwards [dv_toH_fst (isTest_plat hβ h R) p] with x hx
      rw [hx]
    refine eLpNorm_mono fun x => ?_
    simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hB,
      abs_of_pos (Real.exp_pos _), guE]
    rw [pD_fst (contDiff_plat hβ h R)]
    split_ifs with hb0
    swap
    · simp only [Pi.zero_apply, abs_zero, mul_zero]; positivity
    have hi : p.1.1 ≤ n := by have := mem_idx.1 p.2; omega
    beta_reduce
    by_cases hs : -1 ≤ ε * x.1 ∧ ε * x.1 ≤ R / 2 + 1
    · have hz : Real.exp (d * |x.1|) ≤
          Real.exp (2 * d) * Real.exp (d * R / 2) * Real.exp (-d * |x.1 - ε / 2 * R|) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_left (plat_region h hR hs.1 hs.2) hd.le
        nlinarith
      calc Real.exp (d * |x.1|) * |iteratedDeriv p.1.1 (plat β F ε R) x.1|
          ≤ (Real.exp (2 * d) * Real.exp (d * R / 2) * Real.exp (-d * |x.1 - ε / 2 * R|)) * C :=
            mul_le_mul hz (hb R _ _ hi) (abs_nonneg _) (by positivity)
        _ = B * Real.exp (-d * |x.1 - ε / 2 * R|) := by simp only [B]; ring
    · rw [iteratedDeriv_plat_out hβ h hs, abs_zero, mul_zero]; positivity
  have hsum : ENNReal.ofReal ‖u‖ ≤ (N : ℝ≥0∞) * (ENNReal.ofReal B * E0) := by
    refine (ofReal_norm_le_guSum u).trans ?_
    calc guSum (guE d) u ≤ ∑ _p : CylinderSobolev.idx n, ENNReal.ofReal B * E0 :=
          Finset.sum_le_sum fun p _ => hpt p
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hE0' : E0 = ENNReal.ofReal E0.toReal := (ENNReal.ofReal_toReal hE0).symm
  rw [hE0', ← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)] at hsum
  refine ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hsum).trans (le_of_eq ?_)
  simp only [B]; ring

variable {n : ℕ} {d : ℝ} {hd : 0 ≤ d}

/-- **The derivative of a plateau in `R`**: for `R₀ > 2`,
`d/dR [ρ(εs) F(β(s - εR/2))] = -(ε/2) τ_{εR₀/2} (F∘β)'`. -/
theorem hasDerivAt_plat (h : PlatD β F ε) {R₀ : ℝ} (hR₀ : 2 < R₀) :
    HasDerivAt (fun R => toH n hd (isTest_plat hβ h R))
      (-(ε / 2) • bump n hd (isTest_dG hβ h) (ε / 2) R₀) R₀ := by
  set ρ := R₀ / 2 + 3
  obtain ⟨w, hw, hw0, hw1⟩ := exists_win (ρ := ρ) (by positivity)
  set g : ℝ → ℝ := fun y => w y * F (β y)
  have hgs : ContDiff ℝ ∞ g := hw.mul (contDiff_G hβ h)
  have hg : IsTest fun x : ℝ × ℝ => g x.1 :=
    isTest_of_s hgs (R := ρ + 2) fun s hs => by simp only [g, hw0 s hs, zero_mul]
  have hχ := mult_trCut h n
  have hsq := h.sq
  -- near `R₀` the plateau is `ρ(εs) · τ_{εR/2} g`
  have hloc : ∀ R ∈ Ioo (R₀ - 1) (R₀ + 1), toH n hd (isTest_plat hβ h R) =
      mulHL (hδ := hd) _ hχ (bump n hd hg (ε / 2) R) := fun R hR => by
    rw [bump, shH_toH, mulHL_toH]
    refine toH_congr _ _ (funext fun x => ?_)
    simp only [plat, g]
    by_cases h1 : ε * x.1 ≤ -1
    · rw [trCut_eq_zero h1]; ring
    by_cases h2 : F (β (x.1 - ε / 2 * R)) = 0
    · have e : x.1 + -(ε / 2 * R) = x.1 - ε / 2 * R := by ring
      simp only [Prod.fst_add, e, h2]; ring
    have h3 : ε * (x.1 - ε / 2 * R) < 1 := not_le.1 fun h' => h2 (h.hvan _ h')
    have e3 : ε * (x.1 - ε / 2 * R) = ε * x.1 - R / 2 := by linear_combination (-R / 2) * hsq
    have h4 : |x.1 - ε / 2 * R| ≤ ρ := by
      have : |x.1 - ε / 2 * R| = |ε * (x.1 - ε / 2 * R)| := by rw [abs_mul, h.abs, one_mul]
      have h1' := not_le.1 h1
      have hρ : ρ = R₀ / 2 + 3 := rfl
      rw [this, abs_le]; constructor <;> linarith [hR.1, hR.2]
    have e : x.1 + -(ε / 2 * R) = x.1 - ε / 2 * R := by ring
    simp only [Prod.fst_add, e, hw1 _ (abs_le.1 h4 |>.elim fun a b => ⟨a, b⟩)]
    ring
  have hev : (fun R => toH n hd (isTest_plat hβ h R)) =ᶠ[𝓝 R₀]
      fun R => mulHL (hδ := hd) _ hχ (bump n hd hg (ε / 2) R) := by
    filter_upwards [Ioo_mem_nhds (show R₀ - 1 < R₀ by linarith) (show R₀ < R₀ + 1 by linarith)]
      with R hR using hloc R hR
  have hD := (mulHL (hδ := hd) _ hχ).hasFDerivAt.comp_hasDerivAt R₀ (hasDerivAt_bump hg (ε / 2) R₀)
  refine (hD.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [map_smul]
  congr 1
  -- the derivative is the bump of `(F∘β)'`
  change mulHL (hδ := hd) _ hχ (bump n hd hg.ds (ε / 2) R₀) = _
  rw [bump, bump, shH_toH, shH_toH, mulHL_toH]
  refine toH_congr _ _ (funext fun x => ?_)
  rw [Ds_fst (hgs.differentiable (by simp))]
  simp only [Prod.fst_add]
  set y := x.1 + -(ε / 2 * R₀)
  have ey : ε * x.1 = ε * y + R₀ / 2 := by simp only [y]; linear_combination (R₀ / 2) * hsq
  have hay : |ε * y| = |y| := by rw [abs_mul, h.abs, one_mul]
  have hρ : ρ = R₀ / 2 + 3 := rfl
  have hc : Continuous fun z : ℝ => ε * z := continuous_const.mul continuous_id
  by_cases hy : |y| < ρ
  · have hgG : deriv g y = deriv (fun z => F (β z)) y := by
      refine Filter.EventuallyEq.deriv_eq ?_
      have hmem : y ∈ Ioo (-ρ) ρ := ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
      filter_upwards [isOpen_Ioo.mem_nhds hmem] with z hz
      simp only [g, hw1 z ⟨hz.1.le, hz.2.le⟩, one_mul]
    rw [hgG]
    by_cases hy1 : 1 < |y|
    · rw [deriv_G_out hβ hy1, mul_zero]
    · have : -|y| ≤ ε * y := by rw [← hay]; exact neg_abs_le _
      rw [trCut_eq_one (by linarith), one_mul]
  · have hy1 : 1 < |y| := by linarith
    rw [deriv_G_out hβ hy1]
    rcases le_abs'.1 (show ρ ≤ |ε * y| by rw [hay]; linarith) with h5 | h5
    · rw [trCut_eq_zero (by linarith), zero_mul]
    · have hg0 : g =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [hc.continuousAt.eventually (Ioi_mem_nhds (show (1 : ℝ) < ε * y by
          linarith))] with z hz
        simp only [g, h.hvan z (le_of_lt hz), mul_zero]
      rw [hg0.deriv_eq, deriv_const, mul_zero]

end Plat

end Glue249

end GWMemoir.Neck
