import GWMemoir.General.CompactnessNeckNorm
import GWMemoir.General.TotalGluing

/-!
# The section between a glued map and a nearby map on a neck

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the gluing `⊕_a` and the formula (2.10)),
Proposition 4.9.

On a neck `[0, R] × S¹` let `U`, `U'` be the readings of a map `u` in polar coordinates at the two points of a nodal
pair, in a chart of `Q`, and `W_n` those of maps `w_n`.  The glued map is `β_a U(s, t) + (1 - β_a) U'(R - s, ϑ - t)`.
The section `η_n` with `π_a η_n = η_n` and `⊕_a η_n = W_n - ⊕_a(U, U')` is read at `x` as
`(1 - F(β_a)) M_n + F(β_a) (W_n - ⊕_a(U, U'))`, `M_n` the mean over the middle circle.

* `neckBounded_cut`: a function `h(s - r_n)`, `h` constant near `±∞`, has uniformly bounded derivatives.
* **`neckSmall_sub_const`**: if `e^{νs} |D^k f_n| → 0` uniformly for `k ≥ 1`, then also for `k = 0` and `f_n - M_n`, if `M_n`
  is close to the values of `f_n` far in the neck.
* **`neckSmall_unglue`**: if `W_n → U` on bounded parts of the neck and the derivatives decay with a rate `> ν`, then
  `M_n → 0`, and the reading of `η_n`, minus its asymptotic constant `M_n`, is small in the sense of `NeckSmall ν`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology ENNReal
open Set Function Filter MeasureTheory
open GWMemoir.Neck (IsCutoff βa F3 contDiff_F3)

noncomputable section

namespace GWMemoir.General

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ## 1. Cut-off functions -/

/-- A smooth function which is constant near `-∞` and near `∞` has bounded derivatives. -/
lemma exists_bound_of_const_ends {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {a b c₁ c₂ : ℝ} (h1 : ∀ s < a, h s = c₁)
    (h2 : ∀ s > b, h s = c₂) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, ‖iteratedFDeriv ℝ k h s‖ ≤ C := by
  have hc : Continuous (iteratedFDeriv ℝ k h) := hh.continuous_iteratedFDeriv (leInfty k)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hc.continuousOn
  have key : ∀ (c : ℝ) (s : ℝ), h =ᶠ[𝓝 s] (fun _ => c) → ‖iteratedFDeriv ℝ k h s‖ ≤ |c| := by
    intro c s hs
    rw [(hs.iteratedFDeriv ℝ k).self_of_nhds]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    · rw [iteratedFDeriv_const_of_ne hk.ne']; simp
  refine ⟨max |C| (max |c₁| |c₂|), by positivity, fun s => ?_⟩
  rcases lt_or_ge s a with hs | hs
  · exact (key c₁ s ((eventually_lt_nhds hs).mono h1)).trans ((le_max_left _ _).trans (le_max_right _ _))
  rcases lt_or_ge b s with hs' | hs'
  · exact (key c₂ s ((eventually_gt_nhds hs').mono h2)).trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact (hC s ⟨hs, hs'⟩).trans ((le_abs_self _).trans (le_max_left _ _))

/-- **The functions `h(s - r_n)`**, `h` constant near `±∞`, have uniformly bounded derivatives. -/
theorem neckBounded_cut {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {a b c₁ c₂ : ℝ} (h1 : ∀ s < a, h s = c₁)
    (h2 : ∀ s > b, h s = c₂) (r : ℕ → ℝ) (I : ℕ → Set ℝ) : NeckBounded I fun n (p : ℝ × ℝ) => h (p.1 - r n) := by
  refine ⟨Eventually.of_forall fun n p _ => (hh.comp (contDiff_fst.sub contDiff_const)).contDiffAt, fun k => ?_⟩
  obtain ⟨C, hC, hb⟩ := exists_bound_of_const_ends hh h1 h2 k
  refine ⟨C, hC, Eventually.of_forall fun n p _ => ?_⟩
  have hg : ContDiff ℝ ∞ fun s : ℝ => h (s - r n) := hh.comp (contDiff_id.sub contDiff_const)
  have e := (ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDeriv_comp_right hg p (leInfty k)
  have e' : (fun q : ℝ × ℝ => h (q.1 - r n)) = (fun s => h (s - r n)) ∘ (ContinuousLinearMap.fst ℝ ℝ ℝ) := rfl
  rw [e', e, iteratedFDeriv_comp_sub]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
    fun _ _ => ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ)).trans (hb _)

/-- The function `F(β(s - R_n/2))`, `F(b) = b / (b² + (1 - b)²)`. -/
lemma neckBounded_F3 {β : ℝ → ℝ} (hβ : IsCutoff β) (R : ℕ → ℝ) (I : ℕ → Set ℝ) :
    NeckBounded I fun n (p : ℝ × ℝ) => F3 (βa β (R n) p.1) :=
  neckBounded_cut (h := fun s => F3 (β s)) (contDiff_F3.comp hβ.smooth) (a := -1) (b := 1)
    (fun s hs => by rw [hβ.one_of_le s hs.le]) (fun s hs => by rw [hβ.zero_of_ge hs.le]) (fun n => R n / 2) I

/-- The function `1 - β(s - R_n/2)`. -/
lemma neckBounded_one_sub {β : ℝ → ℝ} (hβ : IsCutoff β) (R : ℕ → ℝ) (I : ℕ → Set ℝ) :
    NeckBounded I fun n (p : ℝ × ℝ) => 1 - βa β (R n) p.1 :=
  neckBounded_cut (h := fun s => 1 - β s) (contDiff_const.sub hβ.smooth) (a := -1) (b := 1)
    (fun s hs => by rw [hβ.one_of_le s hs.le]) (fun s hs => by rw [hβ.zero_of_ge hs.le]) (fun n => R n / 2) I

/-- The cut-off `χ(s)` of the neck blocks. -/
lemma neckBounded_transition (I : ℕ → Set ℝ) : NeckBounded I fun _ (p : ℝ × ℝ) => Real.smoothTransition p.1 := by
  simpa using neckBounded_cut Real.smoothTransition.contDiff (a := 0) (b := 1)
    (fun s hs => Real.smoothTransition.zero_of_nonpos hs.le) (fun s hs => Real.smoothTransition.one_of_one_le hs.le)
    (fun _ => 0) I

/-! ## 2. The values from the derivatives -/

/-- The oscillation in the direction of the neck. -/
lemma norm_sub_le_of_decay {f : ℝ → V} {f' : ℝ → V} {ν ε a b : ℝ} (hν : 0 < ν) (hε : 0 ≤ ε) (hab : a ≤ b)
    (hf : ∀ s ∈ Icc a b, HasDerivAt f (f' s) s) (hb : ∀ s ∈ Icc a b, ‖f' s‖ ≤ ε * Real.exp (-(ν * s))) :
    ‖f b - f a‖ ≤ ε / ν * Real.exp (-(ν * a)) := by
  have hB : ∀ x, HasDerivAt (fun s => ε / ν * (Real.exp (-(ν * a)) - Real.exp (-(ν * s)))) (ε * Real.exp (-(ν * x))) x := by
    intro x
    have h1 : HasDerivAt (fun s => -(ν * s)) (-ν) x := by
      have h0 := (hasDerivAt_id x).const_mul (-ν)
      simpa only [neg_mul, mul_one, id_eq] using h0
    have h2 := ((h1.exp).const_sub (Real.exp (-(ν * a)))).const_mul (ε / ν)
    exact h2.congr_deriv (by field_simp)
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun s => f s - f a) (f' := f') (a := a) (b := b)
    (fun s hs => ((hf s hs).sub_const _).continuousAt.continuousWithinAt)
    (fun s hs => ((hf s ⟨hs.1, hs.2.le⟩).sub_const _).hasDerivWithinAt) (by simp) hB
    (fun s hs => hb s ⟨hs.1, hs.2.le⟩) (right_mem_Icc.2 hab)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith [Real.exp_pos (-(ν * b))]

variable {ν : ℝ} {I : ℕ → Set ℝ} {f : ℕ → ℝ × ℝ → V}

/-- **From the derivatives to the values.**  If the derivatives of positive order are small in the weighted sense and
`M_n` is close to a value of `f_n` at a point which is not nearer to the end `s = 0`, then `f_n - M_n` is small. -/
theorem neckSmall_sub_const (hν : 0 < ν) (hI : ∀ n, (I n).OrdConnected)
    (hs : ∀ᶠ n in atTop, ∀ p : ℝ × ℝ, p.1 ∈ I n → ContDiffAt ℝ ∞ (f n) p)
    (h : ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ p : ℝ × ℝ, p.1 ∈ I n →
      ‖iteratedFDeriv ℝ (k + 1) (f n) p‖ ≤ ε * Real.exp (-(ν * p.1))) {M : ℕ → V}
    (hM : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ p : ℝ × ℝ, p.1 ∈ I n → ∃ q : ℝ × ℝ, q.1 ∈ I n ∧ p.1 - 1 ≤ q.1 ∧
      |q.2 - p.2| ≤ 1 ∧ ‖f n q - M n‖ ≤ ε * Real.exp (-(ν * p.1))) : NeckSmall ν I fun n p => f n p - M n := by
  refine ⟨hs.mono fun n h1 p hp => (h1 p hp).sub contDiffAt_const, fun k ε hε => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · set K : ℝ := 1 + Real.exp ν / ν with hK
    have hK0 : 0 < K := by positivity
    filter_upwards [hs, h 0 (ε / (2 * K)) (by positivity), hM (ε / 2) (half_pos hε)] with n h1 h2 h3 p hp
    obtain ⟨q, hq, hpq, hq2, hqM⟩ := h3 p hp
    have hd : ∀ y : ℝ × ℝ, y.1 ∈ I n → HasFDerivAt (f n) (fderiv ℝ (f n) y) y := fun y hy =>
      ((h1 y hy).differentiableAt (by simp)).hasFDerivAt
    have hdb : ∀ y : ℝ × ℝ, y.1 ∈ I n → ‖fderiv ℝ (f n) y‖ ≤ ε / (2 * K) * Real.exp (-(ν * y.1)) := fun y hy => by
      have := h2 y hy
      rwa [zero_add, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at this
    have hε' : 0 ≤ ε / (2 * K) := by positivity
    -- on the circle
    have a1 : ‖f n (p.1, q.2) - f n p‖ ≤ ε / (2 * K) * Real.exp (-(ν * p.1)) := by
      have b1 : ∀ t ∈ (univ : Set ℝ), HasDerivWithinAt (fun t => f n (p.1, t)) (fderiv ℝ (f n) (p.1, t) (0, 1)) univ t :=
        fun t _ => ((hd (p.1, t) hp).comp_hasDerivAt t
          ((hasDerivAt_const t p.1).prodMk (hasDerivAt_id t))).hasDerivWithinAt
      have b2 := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le b1
        (C := ε / (2 * K) * Real.exp (-(ν * p.1))) (fun t _ =>
          ((fderiv ℝ (f n) (p.1, t)).le_opNorm _).trans (by
            rw [show ‖((0 : ℝ), (1 : ℝ))‖ = 1 by simp [Prod.norm_def], mul_one]; exact hdb (p.1, t) hp))
        (mem_univ p.2) (mem_univ q.2)
      refine b2.trans (mul_le_of_le_one_right (by positivity) (by rwa [Real.norm_eq_abs]))
    -- along the neck
    have a2 : ∀ a b : ℝ, a ∈ I n → b ∈ I n → a ≤ b → ‖f n (b, q.2) - f n (a, q.2)‖ ≤
        ε / (2 * K) / ν * Real.exp (-(ν * a)) := fun a b ha hb hab =>
      norm_sub_le_of_decay (f := fun s => f n (s, q.2)) (f' := fun s => fderiv ℝ (f n) (s, q.2) (1, 0)) hν hε' hab
        (fun s hs => (hd (s, q.2) ((hI n).out ha hb hs)).comp_hasDerivAt s
          ((hasDerivAt_id s).prodMk (hasDerivAt_const s q.2))) fun s hs =>
        ((fderiv ℝ (f n) (s, q.2)).le_opNorm _).trans (by
          rw [show ‖((1 : ℝ), (0 : ℝ))‖ = 1 by simp [Prod.norm_def], mul_one]
          exact hdb (s, q.2) ((hI n).out ha hb hs))
    have a3 : ‖f n q - f n (p.1, q.2)‖ ≤ ε / (2 * K) * (Real.exp ν / ν) * Real.exp (-(ν * p.1)) := by
      have e : ε / (2 * K) * (Real.exp ν / ν) * Real.exp (-(ν * p.1)) =
          ε / (2 * K) / ν * Real.exp (-(ν * (p.1 - 1))) := by
        rw [show -(ν * (p.1 - 1)) = ν + -(ν * p.1) by ring, Real.exp_add]; ring
      rw [e]
      rcases le_total p.1 q.1 with h4 | h4
      · refine (a2 p.1 q.1 hp hq h4).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
        nlinarith
      · rw [norm_sub_rev]
        refine (a2 q.1 p.1 hq hp h4).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
        nlinarith
    rw [norm_iteratedFDeriv_zero]
    have a4 : f n p - M n = -(f n (p.1, q.2) - f n p) - (f n q - f n (p.1, q.2)) + (f n q - M n) := by abel
    rw [a4]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_neg _).le.trans a1) a3))
      hqM).trans (le_of_eq ?_))
    rw [← add_mul, ← add_mul]
    congr 1
    have : ε / (2 * K) + ε / (2 * K) * (Real.exp ν / ν) = ε / (2 * K) * K := by rw [hK]; ring
    rw [this]; field_simp; ring
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    filter_upwards [hs, h j ε hε] with n h1 h2 p hp
    have e : iteratedFDeriv ℝ (j + 1) (fun p => f n p - M n) p = iteratedFDeriv ℝ (j + 1) (f n) p := by
      have := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := j + 1) (f := f n) (g := fun _ => M n) (x := p)
        ((h1 p hp).of_le (leInfty _)) contDiffAt_const
      rw [show (fun p => f n p - M n) = f n - fun _ => M n from rfl, this, iteratedFDeriv_const_of_ne (by omega)]
      simp
    exact e ▸ h2 p hp

/-! ## 3. The section between the glued map and a nearby map -/

/-- The part `0 ≤ s ≤ R_n/2 + 1` of the necks which are glued, and the half-cylinder `s ≥ 0` for the others. -/
def neckRange (gl : ℕ → Prop) (R : ℕ → ℝ) (n : ℕ) : Set ℝ := {s | 0 ≤ s ∧ (gl n → s ≤ R n / 2 + 1)}

lemma neckRange_subset (gl : ℕ → Prop) (R : ℕ → ℝ) (n : ℕ) : neckRange gl R n ⊆ Ici 0 := fun _ hs => hs.1

lemma ordConnected_neckRange (gl : ℕ → Prop) (R : ℕ → ℝ) (n : ℕ) : (neckRange gl R n).OrdConnected :=
  ⟨fun _ hx _ hy _ hz => ⟨hx.1.trans hz.1, fun h => hz.2.trans (hy.2 h)⟩⟩

lemma NeckSmall.extend {J : ℕ → Set ℝ} (h : NeckSmall ν J f)
    (h0 : ∀ᶠ n in atTop, ∀ p : ℝ × ℝ, p.1 ∈ I n → p.1 ∉ J n → f n =ᶠ[𝓝 p] fun _ => 0) : NeckSmall ν I f := by
  refine ⟨?_, fun k ε hε => ?_⟩
  · filter_upwards [h.smooth, h0] with n h1 h2 p hp
    by_cases hJ : p.1 ∈ J n
    · exact h1 p hJ
    · exact contDiffAt_const.congr_of_eventuallyEq (h2 p hp hJ)
  · filter_upwards [h.small k ε hε, h0] with n h1 h2 p hp
    by_cases hJ : p.1 ∈ J n
    · exact h1 p hJ
    · rw [((h2 p hp hJ).iteratedFDeriv ℝ k).self_of_nhds]
      have : iteratedFDeriv ℝ k (fun _ : ℝ × ℝ => (0 : V)) p = 0 := by
        rw [iteratedFDeriv_zero_fun]; rfl
      rw [this, norm_zero]; positivity

/-- The reading of a map at a nodal point: smooth for `s ≥ 0`, and its distance to the nodal value decays with the
rate `μ`, together with all derivatives. -/
structure NeckReading (μ : ℝ) (U : ℝ × ℝ → V) (u₀ : V) : Prop where
  smooth : ∀ p : ℝ × ℝ, 0 ≤ p.1 → ContDiffAt ℝ ∞ U p
  periodic : ∀ s t, U (s, t + 1) = U (s, t)
  decay : ∀ k : ℕ, ∃ C S : ℝ, 0 ≤ C ∧ ∀ p : ℝ × ℝ, S ≤ p.1 →
    ‖iteratedFDeriv ℝ k (fun p => U p - u₀) p‖ ≤ C * Real.exp (-(μ * p.1))

section Unglue

variable {β : ℝ → ℝ} {μ : ℝ} {gl : ℕ → Prop} {R ϑ : ℕ → ℝ} {U U' : ℝ × ℝ → V} {u₀ : V}

/-- The norm of the derivatives does not change under `(s, t) ↦ (R - s, ϑ - t)`. -/
lemma norm_iteratedFDeriv_reflect {G : ℝ × ℝ → V} (c p : ℝ × ℝ) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun q => G (c - q)) p‖ = ‖iteratedFDeriv ℝ k G (c - p)‖ := by
  have h1 : (fun q => G (c - q)) = (fun q => G (c + q)) ∘ (LinearIsometryEquiv.neg ℝ : (ℝ × ℝ) ≃ₗᵢ[ℝ] (ℝ × ℝ)) := by
    funext q; simp [sub_eq_add_neg]
  rw [h1, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
  rw [iteratedFDeriv_comp_add_left]
  simp [sub_eq_add_neg]

/-- The difference of the two readings of `u` near the middle of the necks. -/
lemma neckSmall_middle (hν : 0 ≤ ν) (hνμ : ν < μ) (hR : ∀ K : ℝ, ∀ᶠ n in atTop, gl n → K < R n)
    (hU : NeckReading μ U u₀) (hU' : NeckReading μ U' u₀) :
    NeckSmall ν (fun n => {s | gl n ∧ s ∈ Icc (R n / 2 - 1) (R n / 2 + 1)})
      fun n p => U' (R n - p.1, ϑ n - p.2) - U p := by
  have hμ : 0 < μ := hν.trans_lt hνμ
  set J : ℕ → Set ℝ := fun n => {s | gl n ∧ s ∈ Icc (R n / 2 - 1) (R n / 2 + 1)} with hJ
  have far : ∀ S : ℝ, ∀ᶠ n in atTop, ∀ p : ℝ × ℝ, p.1 ∈ J n → S < p.1 ∧ S < R n - p.1 ∧ p.1 - 2 ≤ R n - p.1 := by
    intro S
    filter_upwards [hR (2 * S + 2)] with n h p hp
    have h1 := h hp.1
    exact ⟨by linarith [hp.2.1], by linarith [hp.2.2], by linarith [hp.2.2]⟩
  have a1 : NeckSmall ν J fun _ p => U p - u₀ := by
    refine ⟨?_, fun k ε hε => ?_⟩
    · filter_upwards [far 0] with n h p hp using (hU.smooth p (h p hp).1.le).sub contDiffAt_const
    · obtain ⟨C, S, hC, hb⟩ := hU.decay k
      refine small_of_decay (F := fun _ p => ‖iteratedFDeriv ℝ k (fun p => U p - u₀) p‖) hνμ hν
        (Eventually.of_forall fun n p _ hp => hb p hp) (fun S' ε' _ => ?_) ε hε
      filter_upwards [far S'] with n h p hp hp' using absurd (h p hp).1 (not_lt.2 hp')
  have a2 : NeckSmall ν J fun n p => U' (R n - p.1, ϑ n - p.2) - u₀ := by
    refine ⟨?_, fun k ε hε => ?_⟩
    · filter_upwards [far 0] with n h p hp
      have h1 : ContDiffAt ℝ ∞ U' (R n - p.1, ϑ n - p.2) := hU'.smooth _ (h p hp).2.1.le
      exact (h1.comp p ((contDiffAt_const.sub contDiffAt_fst).prodMk (contDiffAt_const.sub contDiffAt_snd))).sub
        contDiffAt_const
    · obtain ⟨C, S, hC, hb⟩ := hU'.decay k
      refine small_of_decay (F := fun n p => ‖iteratedFDeriv ℝ k (fun p : ℝ × ℝ => U' (R n - p.1, ϑ n - p.2) - u₀) p‖)
        hνμ hν (C := C * Real.exp (2 * μ)) (S := 0) ?_ (fun S' ε' _ => ?_) ε hε
      · filter_upwards [far S] with n h p hp _
        have e := norm_iteratedFDeriv_reflect (G := fun p => U' p - u₀) (R n, ϑ n) p k
        refine (le_of_eq e).trans ((hb _ (h p hp).2.1.le).trans ?_)
        rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
        have := (h p hp).2.2
        change -(μ * (R n - p.1)) ≤ _
        nlinarith
      · filter_upwards [far S'] with n h p hp hp' using absurd (h p hp).1 (not_lt.2 hp')
  refine (a2.sub a1).congr (Eventually.of_forall fun n p _ => Eventually.of_forall fun q => ?_)
  simp

open Classical in
/-- **The reading of the section `η_n` with `⊕_a η_n = W_n - ⊕_a(U, U')`, `π_a η_n = η_n`, is small.**  On the necks
which are not glued it is `W_n - U`. -/
theorem neckSmall_unglue [CompleteSpace V] (hβ : IsCutoff β) (hν : 0 < ν) (hνμ : ν < μ)
    (hR : ∀ K : ℝ, ∀ᶠ n in atTop, gl n → K < R n) (hU : NeckReading μ U u₀) (hU' : NeckReading μ U' u₀)
    {W : ℕ → ℝ × ℝ → V} (hWs : ∀ᶠ n in atTop, ∀ p : ℝ × ℝ, p.1 ∈ neckRange gl R n → ContDiffAt ℝ ∞ (W n) p)
    (hWp : ∀ n s t, W n (s, t + 1) = W n (s, t))
    (hW : ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ p : ℝ × ℝ, p.1 ∈ neckRange gl R n →
      ‖iteratedFDeriv ℝ (k + 1) (fun p => W n p - U p) p‖ ≤ ε * Real.exp (-(ν * p.1))) {M : ℕ → V}
    (hM : ∀ᶠ n in atTop, gl n → M n = ∫ t in Ioc (0 : ℝ) 1, (W n (R n / 2, t) - glueVal β (R n) (ϑ n) U U' (R n / 2, t)))
    (hM' : ∀ᶠ n in atTop, ¬ gl n → ∀ t, Tendsto (fun s => W n (s, t) - U (s, t)) atTop (𝓝 (M n)))
    (h0 : Tendsto (fun n => W n (0, 0) - U (0, 0)) atTop (𝓝 0)) :
    Tendsto M atTop (𝓝 0) ∧ NeckSmall ν (neckRange gl R) fun n p => Real.smoothTransition p.1 •
      (if gl n then unglueVal β (R n) (M n) (fun p => W n p - glueVal β (R n) (ϑ n) U U' p) p - M n
        else W n p - U p - M n) := by
  set f : ℕ → ℝ × ℝ → V := fun n p => W n p - U p with hf
  set B : ℕ → ℝ × ℝ → V := fun n p => U' (R n - p.1, ϑ n - p.2) - U p with hB
  have hmid := neckSmall_middle (ϑ := ϑ) hν.le hνμ hR hU hU'
  have hfs : ∀ᶠ n in atTop, ∀ p : ℝ × ℝ, p.1 ∈ neckRange gl R n → ContDiffAt ℝ ∞ (f n) p := by
    filter_upwards [hWs] with n h1 p hp using (h1 p hp).sub (hU.smooth p hp.1)
  have hfp : ∀ n s t, f n (s, t + 1) = f n (s, t) := fun n s t => by simp only [hf, hWp, hU.periodic]
  have hZ : ∀ n p, W n p - glueVal β (R n) (ϑ n) U U' p = f n p - (1 - βa β (R n) p.1) • B n p := fun n p => by
    simp only [hf, hB, glueVal]; module
  -- the mean is close to the values far in the neck
  have key : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ p : ℝ × ℝ, p.1 ∈ neckRange gl R n → ∃ q : ℝ × ℝ,
      q.1 ∈ neckRange gl R n ∧ p.1 - 1 ≤ q.1 ∧ |q.2 - p.2| ≤ 1 ∧ ‖f n q - M n‖ ≤ ε * Real.exp (-(ν * p.1)) := by
    intro ε hε
    set ε' := ε / 2 * Real.exp (-ν) with hε'
    have hε0 : 0 < ε' := by positivity
    filter_upwards [hfs, hW 0 ε' hε0, hmid.small 0 ε' hε0, hR 4, hWs, hM, hM'] with n h1 h2 h3 h4 h5 hM hM' p hp
    by_cases hg : gl n
    · have hR4 := h4 hg
      have hm : R n / 2 ∈ neckRange gl R n := ⟨by linarith, fun _ => by linarith⟩
      refine ⟨(R n / 2, p.2), hm, by linarith [hp.2 hg], by simp, ?_⟩
      set E' := ε' * Real.exp (-(ν * (R n / 2))) with hE'
      -- the oscillation over the middle circle
      have b1 : ∀ t t' : ℝ, |t - t'| ≤ 1 → ‖f n (R n / 2, t) - f n (R n / 2, t')‖ ≤ E' := by
        intro t t' htt
        have c1 : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt (fun t => f n (R n / 2, t))
            (fderiv ℝ (f n) (R n / 2, x) (0, 1)) univ x := fun x _ =>
          (((h1 (R n / 2, x) hm).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
            ((hasDerivAt_const x (R n / 2)).prodMk (hasDerivAt_id x))).hasDerivWithinAt
        have c2 := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le c1 (C := E') (fun x _ =>
          ((fderiv ℝ (f n) (R n / 2, x)).le_opNorm _).trans (by
            rw [show ‖((0 : ℝ), (1 : ℝ))‖ = 1 by simp [Prod.norm_def], mul_one]
            have := h2 (R n / 2, x) hm
            rwa [zero_add, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at this))
          (mem_univ t') (mem_univ t)
        exact c2.trans (mul_le_of_le_one_right (by positivity) (by rwa [Real.norm_eq_abs]))
      have b2 : ∀ t, ‖(1 - βa β (R n) (R n / 2)) • B n (R n / 2, t)‖ ≤ E' := fun t => by
        have c1 := h3 (R n / 2, t) ⟨hg, by constructor <;> linarith⟩
        rw [norm_iteratedFDeriv_zero] at c1
        have c2 : βa β (R n) (R n / 2) ∈ Icc (0 : ℝ) 1 := hβ.mem _
        rw [norm_smul, Real.norm_of_nonneg (by linarith [c2.2])]
        exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [c2.1])).trans c1
      have b3 : f n (R n / 2, p.2) = f n (R n / 2, Int.fract p.2) := by
        have c1 : Function.Periodic (fun t => f n (R n / 2, t)) 1 := hfp n _
        have := c1.sub_int_mul_eq (x := p.2) ⌊p.2⌋
        rw [mul_one] at this
        exact this.symm
      set v := f n (R n / 2, Int.fract p.2) with hv
      have hcont : Continuous fun t => W n (R n / 2, t) - glueVal β (R n) (ϑ n) U U' (R n / 2, t) := by
        have c1 : Continuous fun t : ℝ => ((R n / 2, t) : ℝ × ℝ) := by fun_prop
        have c2 : Continuous fun t : ℝ => W n (R n / 2, t) := continuous_iff_continuousAt.2 fun t =>
          ContinuousAt.comp (g := W n) (f := fun t : ℝ => ((R n / 2, t) : ℝ × ℝ)) (h5 (R n / 2, t) hm).continuousAt
            c1.continuousAt
        have c3 : Continuous fun t : ℝ => U (R n / 2, t) := continuous_iff_continuousAt.2 fun t =>
          ContinuousAt.comp (g := U) (f := fun t : ℝ => ((R n / 2, t) : ℝ × ℝ))
            (hU.smooth (R n / 2, t) (by change 0 ≤ R n / 2; linarith)).continuousAt c1.continuousAt
        have c4 : Continuous fun t : ℝ => U' (R n - R n / 2, ϑ n - t) := continuous_iff_continuousAt.2 fun t =>
          ContinuousAt.comp (g := U') (f := fun t : ℝ => ((R n - R n / 2, ϑ n - t) : ℝ × ℝ))
            (hU'.smooth (R n - R n / 2, ϑ n - t) (by change 0 ≤ R n - R n / 2; linarith)).continuousAt
            (by fun_prop)
        have c5 : Continuous fun t => βa β (R n) (R n / 2) • U (R n / 2, t) +
            (1 - βa β (R n) (R n / 2)) • U' (R n - R n / 2, ϑ n - t) :=
          Continuous.add (f := fun t => βa β (R n) (R n / 2) • U (R n / 2, t))
            (Continuous.smul (f := fun _ => βa β (R n) (R n / 2)) continuous_const c3)
            (Continuous.smul (f := fun _ => 1 - βa β (R n) (R n / 2)) continuous_const c4)
        exact c2.sub c5
      have hint : IntegrableOn (fun t => W n (R n / 2, t) - glueVal β (R n) (ϑ n) U U' (R n / 2, t)) (Ioc (0 : ℝ) 1) :=
        (hcont.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
      have b4 : M n - v = ∫ t in Ioc (0 : ℝ) 1,
          (W n (R n / 2, t) - glueVal β (R n) (ϑ n) U U' (R n / 2, t) - v) := by
        rw [integral_sub hint (integrableOn_const (by simp)), ← hM hg]
        simp
      have b5 : ‖M n - v‖ ≤ 2 * E' := by
        rw [b4]
        have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (0 : ℝ) 1) (C := 2 * E') (by simp)
          (f := fun t => W n (R n / 2, t) - glueVal β (R n) (ϑ n) U U' (R n / 2, t) - v) (fun t ht => by
            rw [hZ, show f n (R n / 2, t) - (1 - βa β (R n) (R n / 2, t).1) • B n (R n / 2, t) - v =
              (f n (R n / 2, t) - v) - (1 - βa β (R n) (R n / 2)) • B n (R n / 2, t) by abel]
            refine (norm_sub_le _ _).trans ((add_le_add (b1 t _ ?_) (b2 t)).trans (by linarith))
            rw [abs_le]
            constructor <;> linarith [ht.1, ht.2, Int.fract_nonneg p.2, (Int.fract_lt_one p.2).le])
        simpa using this
      rw [b3, norm_sub_rev]
      refine b5.trans ?_
      have : 2 * E' = ε * Real.exp (-(ν * (R n / 2 + 1))) := by
        rw [hE', hε', show -(ν * (R n / 2 + 1)) = -ν + -(ν * (R n / 2)) by ring, Real.exp_add]; ring
      rw [this]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hε.le
      nlinarith [hp.2 hg]
    · have h6 := (hM' hg p.2).eventually (Metric.ball_mem_nhds (M n) (ε := ε * Real.exp (-(ν * p.1))) (by positivity))
      obtain ⟨s, hs1, hs2⟩ := (h6.and (eventually_ge_atTop p.1)).exists
      refine ⟨(s, p.2), ⟨hp.1.trans hs2, fun h => absurd h hg⟩, by simp only; linarith, by simp, ?_⟩
      rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hs1).le
  have hfM := neckSmall_sub_const hν (ordConnected_neckRange gl R) hfs hW key
  refine ⟨?_, ?_⟩
  · -- the constants tend to zero
    have c1 : Tendsto (fun n => f n (0, 0) - M n) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hfM.small 0 (ε / 2) (half_pos hε), hR 0] with n h1 h2
      have := h1 (0, 0) ⟨le_rfl, fun h => by linarith [h2 h]⟩
      rw [norm_iteratedFDeriv_zero] at this
      rw [dist_zero_right]
      refine this.trans_lt ?_
      simp; linarith
    have c2 := (h0.sub c1).congr fun n => show W n (0, 0) - U (0, 0) - (f n (0, 0) - M n) = M n by
      simp only [hf]; abel
    rwa [sub_zero] at c2
  · have d1 : NeckSmall ν (neckRange gl R) fun n p => if gl n then (1 - βa β (R n) p.1) • B n p else 0 := by
      refine NeckSmall.extend (J := fun n => {s | gl n ∧ s ∈ Icc (R n / 2 - 1) (R n / 2 + 1)}) ?_ ?_
      · refine (hmid.smul (neckBounded_one_sub hβ R _)).congr (Eventually.of_forall fun n p hp =>
          Eventually.of_forall fun q => ?_)
        simp only [if_pos hp.1]; rfl
      · refine Eventually.of_forall fun n p hp hJ => ?_
        by_cases hg : gl n
        · have h1 : p.1 < R n / 2 - 1 := by
            by_contra h; exact hJ ⟨hg, not_lt.1 h, hp.2 hg⟩
          have h2 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.1 < R n / 2 - 1 := continuousAt_fst.eventually (gt_mem_nhds h1)
          filter_upwards [h2] with q hq
          rw [if_pos hg, Neck.βa_one hβ hq.le, sub_self, zero_smul]
        · exact Eventually.of_forall fun q => if_neg hg
    have d2 : NeckBounded (neckRange gl R) fun n (p : ℝ × ℝ) => if gl n then F3 (βa β (R n) p.1) else 1 := by
      have e1 := neckBounded_F3 hβ R (neckRange gl R)
      have e2 : NeckBounded (neckRange gl R) fun _ (_ : ℝ × ℝ) => (1 : ℝ) :=
        neckBounded_cut (h := fun _ => 1) contDiff_const (a := 0) (b := 0) (fun _ _ => rfl) (fun _ _ => rfl)
          (fun _ => 0) _
      refine ⟨?_, fun k => ?_⟩
      · filter_upwards [e1.smooth, e2.smooth] with n h1 h2 p hp
        by_cases hg : gl n
        · simpa only [if_pos hg] using h1 p hp
        · simpa only [if_neg hg] using h2 p hp
      · obtain ⟨C, hC, hb⟩ := e1.bound k
        obtain ⟨C', hC', hb'⟩ := e2.bound k
        refine ⟨max C C', le_max_of_le_left hC, ?_⟩
        filter_upwards [hb, hb'] with n h1 h2 p hp
        by_cases hg : gl n
        · simpa only [if_pos hg] using (h1 p hp).trans (le_max_left _ _)
        · simpa only [if_neg hg] using (h2 p hp).trans (le_max_right _ _)
    refine (((hfM.sub d1).smul d2).smul (neckBounded_transition _)).congr (Eventually.of_forall fun n p _ =>
      Eventually.of_forall fun q => ?_)
    by_cases hg : gl n
    · simp only [if_pos hg, unglueVal, hZ]
      congr 1; module
    · simp only [if_neg hg, sub_zero, one_smul]; rfl

end Unglue

end GWMemoir.General
