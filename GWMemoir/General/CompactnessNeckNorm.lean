import GWMemoir.General.StrongSplicing

/-!
# Norms in `H^{k,δ}` of functions with exponentially decaying derivatives

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the necks) and Proposition 4.9: the
`J`-holomorphic maps near a given one are small in the norms of `H^{3,δ₀}`, since on the necks their derivatives
decay with a rate larger than `δ₀`.

* `norm_iteratedFDeriv_pD_le`: `|∂_s^a ∂_t^b F| ≤ |D^{a+b} F|`.
* **`exists_norm_le_of_decay`**: if `|D^i F| ≤ ε e^{-ν|s|}` for `i ≤ k` and `ν > δ`, then the norm of `F` in `H^{k,δ}`
  is at most `C ε`, with `C = C(k, δ, ν)`.
* `NeckSmall ν I g`: the functions `g_n` are smooth over the strips `s ∈ I_n`, and `e^{νs} |D^k g_n| → 0` uniformly
  there, for all `k`; `NeckSmall.add`, `NeckSmall.smul`: sums, and products with functions of bounded derivatives.
* **`NeckSmall.of_decay`**: this holds if `|D^k g_n| ≤ C e^{-μs}` with `μ > ν`, for large `s`, and `D^k g_n → 0` uniformly on
  every bounded part of the strips.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology ENNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

/-! ## 1. The norm of a decaying function -/

/-- `|∂_s^a ∂_t^b F| ≤ |D^{a+b} F|`, also for the derivatives. -/
theorem norm_iteratedFDeriv_pD_le {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (a b n : ℕ) (x : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ n (pD a b F) x‖ ≤ ‖iteratedFDeriv ℝ (n + (a + b)) F x‖ := by
  have key : ∀ (v : ℝ × ℝ), ‖v‖ ≤ 1 → ∀ (G : ℝ × ℝ → ℝ), ContDiff ℝ ∞ G → ∀ n,
      ‖iteratedFDeriv ℝ n (fun y => fderiv ℝ G y v) x‖ ≤ ‖iteratedFDeriv ℝ (n + 1) G x‖ := by
    intro v hv G hG n
    have h1 := norm_iteratedFDeriv_clm_apply_const (𝕜 := ℝ) (f := fderiv ℝ G) (c := v) (x := x) (N := ∞) (n := n)
      ((hG.fderiv_right (m := ∞) le_rfl).contDiffAt) (by exact_mod_cast le_top)
    rw [norm_iteratedFDeriv_fderiv] at h1
    exact h1.trans (mul_le_of_le_one_left (norm_nonneg _) hv)
  induction a generalizing n with
  | succ a ih =>
    have e : pD (a + 1) b F = fun y => fderiv ℝ (pD a b F) y (1, 0) := by
      simp only [pD, Function.iterate_succ_apply']; rfl
    rw [e]
    refine (key _ (by simp [Prod.norm_def]) _ (contDiff_pD hF a b) n).trans ((ih (n + 1)).trans (le_of_eq ?_))
    rw [show n + 1 + (a + b) = n + (a + 1 + b) by ring]
  | zero =>
    induction b generalizing n with
    | zero => exact le_rfl
    | succ b ih =>
      have e : pD 0 (b + 1) F = fun y => fderiv ℝ (pD 0 b F) y (0, 1) := by
        simp only [pD, Function.iterate_zero, id, Function.iterate_succ_apply']; rfl
      rw [e]
      refine (key _ (by simp [Prod.norm_def]) _ (contDiff_pD hF 0 b) n).trans ((ih (n + 1)).trans (le_of_eq ?_))
      rw [show n + 1 + (0 + b) = n + (0 + (b + 1)) by ring]

private lemma memLp_exp_abs {c : ℝ} (hc : 0 < c) :
    MemLp (fun x : ℝ × ℝ => Real.exp (-(c * |x.1|))) 2 cyl := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have h1 : Integrable (fun s : ℝ => Real.exp (-(2 * c) * |s|)) := integrable_exp_abs (by positivity)
  have h2 := h1.comp_fst (volume.restrict (Ioc (0 : ℝ) 1))
  refine h2.congr (Eventually.of_forall fun x => ?_)
  simp only [← Real.exp_nat_mul]
  congr 1; push_cast; ring

/-- **The norm in `H^{k,δ}` of a function with derivatives `≤ ε e^{-ν|s|}`, `ν > δ`, is at most `C ε`.** -/
theorem exists_norm_le_of_decay (k : ℕ) {δ ν : ℝ} (hδ : 0 ≤ δ) (h : δ < ν) : ∃ C : ℝ, 0 < C ∧
    ∀ (F : ℝ × ℝ → ℝ) (ε : ℝ), ContDiff ℝ ∞ F → (∀ a b, HasWeakDeriv a b F (pD a b F)) → 0 ≤ ε →
      (∀ i ≤ k, ∀ x : ℝ × ℝ, ‖iteratedFDeriv ℝ i F x‖ ≤ ε * Real.exp (-(ν * |x.1|))) →
      ∀ u : H k hδ, (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] F → ‖u‖ ≤ C * ε := by
  have hc : 0 < ν - δ := sub_pos.2 h
  set g : ℝ × ℝ → ℝ := fun x => Real.exp (-((ν - δ) * |x.1|)) with hg
  have hgL : MemLp g 2 cyl := memLp_exp_abs hc
  set N : ℝ := (eLpNorm g 2 cyl).toReal with hN
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  refine ⟨(Fintype.card (CylinderSobolev.idx k) : ℝ) * N + 1, by positivity, fun F ε hF hw hε hb u hu => ?_⟩
  have h1 : ∀ p : CylinderSobolev.idx k, ‖wdv (H.toSub u) p‖ ≤ ε * N := by
    intro p
    have b1 : ∀ x, |pD p.1.1 p.1.2 F x| ≤ ε * Real.exp (-(ν * |x.1|)) := fun x => by
      have := norm_iteratedFDeriv_pD_le hF p.1.1 p.1.2 0 x
      rw [zero_add, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
      exact this.trans (hb _ (mem_idx.1 p.2) x)
    have b2 : ∀ x, ‖wt δ x * pD p.1.1 p.1.2 F x‖ ≤ ε * g x := fun x => by
      rw [norm_mul, Real.norm_of_nonneg (wt_pos δ x).le, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left (b1 x) (wt_pos δ x).le).trans (le_of_eq ?_)
      rw [hg, wt, mul_left_comm, ← Real.exp_add]; congr 2; ring
    have hmeas : AEStronglyMeasurable (pD p.1.1 p.1.2 F) cyl :=
      (contDiff_pD hF _ _).continuous.aestronglyMeasurable
    have b3 : MemLp (fun x => wt δ x * pD p.1.1 p.1.2 F x) 2 cyl :=
      (hgL.const_mul ε).of_le ((continuous_wt δ).aestronglyMeasurable.mul hmeas)
        (Eventually.of_forall fun x => (b2 x).trans (le_abs_self _))
    have b4 : dv (H.toSub u) p =ᵐ[cyl] pD p.1.1 p.1.2 F :=
      dv_unique _ p ((hw _ _).congr_ae hu.symm (ae_eq_refl _)) (memLp_of_weighted hδ b3)
    have b5 : (wdv (H.toSub u) p : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => wt δ x * pD p.1.1 p.1.2 F x := by
      filter_upwards [coeFn_wdv (H.toSub u) p, b4] with x h1 h2
      rw [h1, h2]
    rw [Lp.norm_def, eLpNorm_congr_ae b5]
    have b6 : eLpNorm (fun x => wt δ x * pD p.1.1 p.1.2 F x) 2 cyl ≤ ENNReal.ofReal ε * eLpNorm g 2 cyl := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall fun x => ?_) 2
      refine (b2 x).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hε)
    have b7 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgL.eLpNorm_ne_top) b6
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε] at b7
  have h2 : ‖u‖ ≤ ∑ p : CylinderSobolev.idx k, ‖wdv (H.toSub u) p‖ := by
    refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    rw [norm_sq_H]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun p _ => norm_nonneg _
  refine h2.trans ((Finset.sum_le_sum fun p _ => h1 p).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  nlinarith

/-! ## 2. Functions on the necks with small weighted derivatives -/

section Neck

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Convergence to zero on the necks**: the functions `g_n` are smooth over the strips `{(s, t) | s ∈ I_n}`, and
`e^{νs} |D^k g_n(s, t)| → 0` uniformly there, for every `k`. -/
structure NeckSmall (ν : ℝ) (I : ℕ → Set ℝ) (g : ℕ → ℝ × ℝ → V) : Prop where
  smooth : ∀ᶠ n in atTop, ∀ p : ℝ × ℝ, p.1 ∈ I n → ContDiffAt ℝ ∞ (g n) p
  small : ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ p : ℝ × ℝ, p.1 ∈ I n →
    ‖iteratedFDeriv ℝ k (g n) p‖ ≤ ε * Real.exp (-(ν * p.1))

/-- The functions `φ_n` are smooth over the strips, with uniformly bounded derivatives. -/
structure NeckBounded (I : ℕ → Set ℝ) (φ : ℕ → ℝ × ℝ → V) : Prop where
  smooth : ∀ᶠ n in atTop, ∀ p : ℝ × ℝ, p.1 ∈ I n → ContDiffAt ℝ ∞ (φ n) p
  bound : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ p : ℝ × ℝ, p.1 ∈ I n → ‖iteratedFDeriv ℝ k (φ n) p‖ ≤ C

variable {ν : ℝ} {I : ℕ → Set ℝ} {g g' : ℕ → ℝ × ℝ → V}

lemma leInfty (n : ℕ) : ((n : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top

/-- The product rule at a point. -/
theorem norm_iteratedFDeriv_smul_le_at {φ : ℝ × ℝ → ℝ} {f : ℝ × ℝ → V} {p : ℝ × ℝ} (h1 : ContDiffAt ℝ ∞ φ p)
    (h2 : ContDiffAt ℝ ∞ f p) (k : ℕ) : ‖iteratedFDeriv ℝ k (fun y => φ y • f y) p‖ ≤
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i φ p‖ * ‖iteratedFDeriv ℝ (k - i) f p‖ := by
  have h3 : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ k φ y ∧ ContDiffAt ℝ k f y :=
    ((h1.of_le (leInfty k)).eventually (by simp)).and ((h2.of_le (leInfty k)).eventually (by simp))
  obtain ⟨U, hU, hUo, hpU⟩ := _root_.mem_nhds_iff.1 h3
  have h4 := norm_iteratedFDerivWithin_smul_le (𝕜 := ℝ) (N := k) (s := U) (f := φ) (g := f)
    (fun y hy => (hU hy).1.contDiffWithinAt) (fun y hy => (hU hy).2.contDiffWithinAt) hUo.uniqueDiffOn hpU le_rfl
  simpa only [iteratedFDerivWithin_of_isOpen _ hUo hpU] using h4

lemma NeckSmall.mono {I' : ℕ → Set ℝ} (h : NeckSmall ν I g) (hI : ∀ᶠ n in atTop, I' n ⊆ I n) :
    NeckSmall ν I' g := by
  refine ⟨?_, fun k ε hε => ?_⟩
  · filter_upwards [h.smooth, hI] with n h1 h2 p hp using h1 p (h2 hp)
  · filter_upwards [h.small k ε hε, hI] with n h1 h2 p hp using h1 p (h2 hp)

lemma NeckSmall.add (h : NeckSmall ν I g) (h' : NeckSmall ν I g') : NeckSmall ν I fun n p => g n p + g' n p := by
  refine ⟨?_, fun k ε hε => ?_⟩
  · filter_upwards [h.smooth, h'.smooth] with n h1 h2 p hp using (h1 p hp).add (h2 p hp)
  · filter_upwards [h.smooth, h'.smooth, h.small k (ε / 2) (half_pos hε), h'.small k (ε / 2) (half_pos hε)]
      with n h1 h2 h3 h4 p hp
    have e : iteratedFDeriv ℝ k (fun p => g n p + g' n p) p = iteratedFDeriv ℝ k (g n) p + iteratedFDeriv ℝ k (g' n) p :=
      iteratedFDeriv_add_apply ((h1 p hp).of_le (leInfty k)) ((h2 p hp).of_le (leInfty k))
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add (h3 p hp) (h4 p hp)).trans (le_of_eq ?_))
    ring

lemma NeckSmall.neg (h : NeckSmall ν I g) : NeckSmall ν I fun n p => -g n p := by
  refine ⟨?_, fun k ε hε => ?_⟩
  · filter_upwards [h.smooth] with n h1 p hp using (h1 p hp).neg
  · filter_upwards [h.small k ε hε] with n h1 p hp
    rw [show (fun p => -g n p) = -g n from rfl, iteratedFDeriv_neg_apply, norm_neg]
    exact h1 p hp

lemma NeckSmall.sub (h : NeckSmall ν I g) (h' : NeckSmall ν I g') : NeckSmall ν I fun n p => g n p - g' n p := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

lemma NeckSmall.congr (h : NeckSmall ν I g) (h' : ∀ᶠ n in atTop, ∀ p : ℝ × ℝ, p.1 ∈ I n → g' n =ᶠ[𝓝 p] g n) :
    NeckSmall ν I g' := by
  refine ⟨?_, fun k ε hε => ?_⟩
  · filter_upwards [h.smooth, h'] with n h1 h2 p hp using (h1 p hp).congr_of_eventuallyEq (h2 p hp)
  · filter_upwards [h.small k ε hε, h'] with n h1 h2 p hp
    rw [((h2 p hp).iteratedFDeriv ℝ k).self_of_nhds]
    exact h1 p hp

lemma NeckSmall.clm (h : NeckSmall ν I g) (T : V →L[ℝ] W) : NeckSmall ν I fun n p => T (g n p) := by
  refine ⟨?_, fun k ε hε => ?_⟩
  · filter_upwards [h.smooth] with n h1 p hp using T.contDiff.contDiffAt.comp p (h1 p hp)
  · have hT : 0 < ‖T‖ + 1 := by positivity
    filter_upwards [h.smooth, h.small k (ε / (‖T‖ + 1)) (by positivity)] with n h1 h2 p hp
    have e : iteratedFDeriv ℝ k (fun p => T (g n p)) p = T.compContinuousMultilinearMap (iteratedFDeriv ℝ k (g n) p) :=
      T.iteratedFDeriv_comp_left ((h1 p hp).of_le (leInfty k)) le_rfl
    rw [e]
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left (h2 p hp) (norm_nonneg _)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [mul_div_assoc', div_le_iff₀ hT]
    nlinarith [norm_nonneg T]

lemma NeckBounded.mono {I' : ℕ → Set ℝ} (h : NeckBounded I g) (hI : ∀ᶠ n in atTop, I' n ⊆ I n) :
    NeckBounded I' g := by
  refine ⟨?_, fun k => ?_⟩
  · filter_upwards [h.smooth, hI] with n h1 h2 p hp using h1 p (h2 hp)
  · obtain ⟨C, hC, h1⟩ := h.bound k
    exact ⟨C, hC, by filter_upwards [h1, hI] with n h1 h2 p hp using h1 p (h2 hp)⟩

/-- The product with functions of uniformly bounded derivatives. -/
theorem NeckSmall.smul {φ : ℕ → ℝ × ℝ → ℝ} (h : NeckSmall ν I g) (hφ : NeckBounded I φ) :
    NeckSmall ν I fun n p => φ n p • g n p := by
  refine ⟨?_, fun k ε hε => ?_⟩
  · filter_upwards [h.smooth, hφ.smooth] with n h1 h2 p hp using (h2 p hp).smul (h1 p hp)
  · choose C hC hb using hφ.bound
    set D := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * C i with hD
    have hD0 : 0 ≤ D := Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hC i)
    have h3 : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (k + 1), ∀ p : ℝ × ℝ, p.1 ∈ I n →
        ‖iteratedFDeriv ℝ (k - i) (g n) p‖ ≤ ε / (D + 1) * Real.exp (-(ν * p.1)) ∧ ‖iteratedFDeriv ℝ i (φ n) p‖ ≤ C i := by
      refine (Filter.eventually_all_finset _).2 fun i _ => ?_
      filter_upwards [h.small (k - i) (ε / (D + 1)) (by positivity), hb i] with n a b p hp using ⟨a p hp, b p hp⟩
    filter_upwards [h.smooth, hφ.smooth, h3] with n h1 h2 h3 p hp
    refine (norm_iteratedFDeriv_smul_le_at (h2 p hp) (h1 p hp) k).trans ?_
    calc _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * C i * (ε / (D + 1) * Real.exp (-(ν * p.1))) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have := h3 i hi p hp
          exact mul_le_mul (mul_le_mul_of_nonneg_left this.2 (Nat.cast_nonneg _)) this.1 (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (hC i))
      _ = D * ε / (D + 1) * Real.exp (-(ν * p.1)) := by rw [← Finset.sum_mul, ← hD]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          rw [div_le_iff₀ (by positivity)]; nlinarith

/-- **Decay with a larger rate and convergence on bounded parts.** -/
theorem small_of_decay {F : ℕ → ℝ × ℝ → ℝ} {μ : ℝ} (hνμ : ν < μ) (hν : 0 ≤ ν) {C S : ℝ}
    (h1 : ∀ᶠ n in atTop, ∀ p : ℝ × ℝ, p.1 ∈ I n → S ≤ p.1 → F n p ≤ C * Real.exp (-(μ * p.1)))
    (h2 : ∀ (S' ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ p : ℝ × ℝ, p.1 ∈ I n → p.1 ≤ S' → F n p ≤ ε) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p : ℝ × ℝ, p.1 ∈ I n → F n p ≤ ε * Real.exp (-(ν * p.1)) := by
  have h3 : Tendsto (fun s : ℝ => C * Real.exp (-((μ - ν) * s))) atTop (𝓝 (C * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (sub_pos.2 hνμ))).const_mul C
  rw [mul_zero] at h3
  obtain ⟨S₁, hS₁⟩ := eventually_atTop.1 (h3.eventually (gt_mem_nhds hε))
  set S' := max S S₁ with hS'
  filter_upwards [h1, h2 S' (ε * Real.exp (-(ν * S'))) (by positivity)] with n a b p hp
  rcases le_total p.1 S' with h | h
  · refine (b p hp h).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hε.le)
    nlinarith
  · refine (a p hp ((le_max_left _ _).trans h)).trans ?_
    have h4 := (hS₁ p.1 ((le_max_right _ _).trans h)).le
    have h5 : C * Real.exp (-(μ * p.1)) = C * Real.exp (-((μ - ν) * p.1)) * Real.exp (-(ν * p.1)) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [h5]
    exact mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le

/-- **The norm in `H^{k,δ}`** of functions on the cylinder which vanish off the strips and are small on them. -/
theorem NeckSmall.norm_lt {f : ℕ → ℝ × ℝ → ℝ} (h : NeckSmall ν I f) (hI : ∀ n, I n ⊆ Ici 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδν : δ < ν) (hf : ∀ᶠ n in atTop, ContDiff ℝ ∞ (f n)) (hw : ∀ᶠ n in atTop, ∀ a b, HasWeakDeriv a b (f n) (pD a b (f n)))
    (h0 : ∀ᶠ n in atTop, ∀ p : ℝ × ℝ, p.1 ∉ I n → ∀ k : ℕ, iteratedFDeriv ℝ k (f n) p = 0) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u : H k hδ, (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] f n → ‖u‖ < ε := by
  obtain ⟨C, hC, key⟩ := exists_norm_le_of_decay k hδ hδν
  have h1 : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (k + 1), ∀ p : ℝ × ℝ, p.1 ∈ I n →
      ‖iteratedFDeriv ℝ i (f n) p‖ ≤ ε / (2 * C) * Real.exp (-(ν * p.1)) :=
    (Filter.eventually_all_finset _).2 fun i _ => h.small i _ (by positivity)
  filter_upwards [h1, hf, hw, h0] with n h1 h2 h3 h4 u hu
  have h5 := key (f n) (ε / (2 * C)) h2 h3 (by positivity) (fun i hi p => ?_) u hu
  · refine h5.trans_lt ?_
    have : C * (ε / (2 * C)) = ε / 2 := by field_simp
    rw [this]; exact half_lt_self hε
  · by_cases hp : p.1 ∈ I n
    · have := h1 i (Finset.mem_range.2 (Nat.lt_succ_of_le hi)) p hp
      rwa [abs_of_nonneg (hI n hp)]
    · rw [h4 p hp i, norm_zero]; positivity

end Neck

end GWMemoir.General
