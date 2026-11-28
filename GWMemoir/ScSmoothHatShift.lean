import GWMemoir.GluingUniform

/-!
# Continuity of the shift-rotations and of the cut-off multipliers in their parameters

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4, pp. 49–52 (the
operators of the hat gluing).

The projection `π̂_a` of Theorem 2.50 is built from the shift-rotation
`τ u(s,t) = u(s - R, t - ϑ)` (`shH R ϑ`) and the multipliers `F(β_a(s)) = F(β(s - R/2))`
(`mulHL`), with `R = φ(|a|)`.  This file proves that they depend continuously on the parameters,
jointly in the parameter and the vector, on every `H^{k,δ}(ℝ × S¹)`:

* `norm_shH_le`: `‖τ u‖_{k,δ} ≤ N e^{δ|R|} ‖u‖_{k,δ}` (`N` the number of multi-indices);
* `continuous_shH_joint`: `((R, ϑ), u) ↦ u(s - R, t - ϑ)` is continuous;
* `mulHL_eq_conj`: multiplication by `g(s - c)` is `τ_c ∘ (g ·) ∘ τ_{-c}`;
* `continuous_mulβ_joint`: `(R, u) ↦ F(β_a) u` is continuous, for every smooth `F`.

The general principle (`continuousAt_apply_of_dense`): a locally bounded family of bounded
operators which is continuous in the parameter on a dense set of vectors is jointly continuous.
For the shifts the dense set is the test functions, on which the shift is Lipschitz in the
parameter (`test_lip`, `shH_toH_sub_le`).
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff
open Polyfold Polyfold.CylinderSobolev

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

/-! ## 1. Joint continuity from a dense set -/

/-- A family of bounded operators `T p`, bounded near `p₀` and continuous in `p` at `p₀` on a
dense set of vectors, is jointly continuous at `(p₀, x₀)`. -/
theorem continuousAt_apply_of_dense {P X Y : Type*} [TopologicalSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : P → X →L[ℝ] Y) {p₀ : P} {C : ℝ} (hC : ∀ᶠ p in 𝓝 p₀, ‖T p‖ ≤ C)
    {D : Set X} (hD : Dense D) (hT : ∀ x ∈ D, ContinuousAt (fun p => T p x) p₀) (x₀ : X) :
    ContinuousAt (fun q : P × X => T q.1 q.2) (p₀, x₀) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hC.self_of_nhds
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  set η := ε / (6 * (C + 1)) with hη_def
  have hη : 0 < η := by positivity
  obtain ⟨d, hdD, hd⟩ := hD.exists_dist_lt x₀ hη
  have h2 := Metric.tendsto_nhds.1 (hT d hdD) (ε / 3) (by positivity)
  have hP : ∀ᶠ q : P × X in 𝓝 (p₀, x₀), ‖T q.1‖ ≤ C ∧ dist (T q.1 d) (T p₀ d) < ε / 3 :=
    (continuous_fst.tendsto (p₀, x₀)).eventually (hC.and h2)
  have hX : ∀ᶠ q : P × X in 𝓝 (p₀, x₀), dist q.2 x₀ < η :=
    (continuous_snd.tendsto (p₀, x₀)).eventually (Metric.ball_mem_nhds _ hη)
  filter_upwards [hP, hX] with q ⟨hq1, hq2⟩ hq3
  rw [dist_eq_norm] at hd hq2 hq3 ⊢
  have e : T q.1 q.2 - T p₀ x₀ = T q.1 (q.2 - d) + (T q.1 d - T p₀ d) + T p₀ (d - x₀) := by
    simp only [map_sub]; abel
  have h4 : ‖T q.1 (q.2 - d)‖ ≤ C * (2 * η) := by
    refine ((T q.1).le_opNorm _).trans (mul_le_mul hq1 ?_ (norm_nonneg _) hC0)
    have : ‖q.2 - d‖ ≤ ‖q.2 - x₀‖ + ‖x₀ - d‖ := by
      rw [show q.2 - d = (q.2 - x₀) + (x₀ - d) by abel]; exact norm_add_le _ _
    linarith
  have h5 : ‖T p₀ (d - x₀)‖ ≤ C * η := by
    refine ((T p₀).le_opNorm _).trans (mul_le_mul hC.self_of_nhds ?_ (norm_nonneg _) hC0)
    rw [norm_sub_rev]; exact hd.le
  have h6 : C * (3 * η) < ε / 2 := by
    rw [hη_def]
    have : C * (3 * (ε / (6 * (C + 1)))) = ε / 2 * (C / (C + 1)) := by field_simp; ring
    rw [this]
    have : C / (C + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    nlinarith
  calc ‖T q.1 q.2 - T p₀ x₀‖
      ≤ ‖T q.1 (q.2 - d)‖ + ‖T q.1 d - T p₀ d‖ + ‖T p₀ (d - x₀)‖ := by
        rw [e]; exact norm_add₃_le
    _ < ε := by nlinarith

/-! ## 2. The norm of the shift-rotation -/

section Shift

variable {k : ℕ} {d : ℝ} {hd : 0 ≤ d}

/-- `‖u(s - c, t - θ)‖_{k,δ} ≤ N e^{δ|c|} ‖u‖_{k,δ}`. -/
theorem norm_shH_le (c θ : ℝ) (u : H k hd) :
    ‖shH c θ u‖ ≤ Fintype.card (idx k) * Real.exp (d * |c|) * ‖u‖ := by
  have h1 := ofReal_norm_le_guSum (shH c θ u)
  have h2 : guSum (guE d) (shH c θ u) ≤ guSum (fun s => Real.exp (d * |c|) * guE d s) u := by
    have hm : Measurable fun s => Real.exp (d * |c|) * guE d s :=
      measurable_const.mul (measurable_guE d)
    refine guSum_shH hm (fun s => ?_) θ u
    rw [abs_of_pos (guE_pos _ _), abs_of_pos (mul_pos (Real.exp_pos _) (guE_pos _ _))]
    simp only [guE, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : |s| ≤ |c| + |s - c| := by
      have := abs_add_le c (s - c); rwa [add_sub_cancel] at this
    nlinarith
  have h3 : guSum (fun s => Real.exp (d * |c|) * guE d s) u =
      ENNReal.ofReal (Real.exp (d * |c|)) * guSum (guE d) u := by
    rw [guSum, guSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => guDv_const_mul (Real.exp_pos _).le u p
  have h4 := guSum_guE_le u
  have h5 : ENNReal.ofReal ‖shH c θ u‖ ≤
      ENNReal.ofReal (Fintype.card (idx k) * Real.exp (d * |c|) * ‖u‖) := by
    have h4' : ENNReal.ofReal (Real.exp (d * |c|)) * guSum (guE d) u ≤
        ENNReal.ofReal (Real.exp (d * |c|)) * ((Fintype.card (idx k) : ℝ≥0∞) * ENNReal.ofReal ‖u‖) := by
      gcongr
    refine h1.trans (h2.trans (h3.le.trans (h4'.trans (le_of_eq ?_))))
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h5

/-! ## 3. Test functions: the shift is Lipschitz in the parameter -/

/-- A test function is Lipschitz. -/
lemma test_lip {g : ℝ × ℝ → ℝ} (hg : IsTest g) : ∃ L, 0 ≤ L ∧ ∀ x y, |g x - g y| ≤ L * ‖x - y‖ := by
  obtain ⟨C1, hC1⟩ := hg.ds.bounded
  obtain ⟨C2, hC2⟩ := hg.dt.bounded
  have hC1' : 0 ≤ C1 := (abs_nonneg _).trans (hC1 0)
  have hC2' : 0 ≤ C2 := (abs_nonneg _).trans (hC2 0)
  have hdiff : Differentiable ℝ g := hg.smooth.differentiable (by simp)
  have hbd : ∀ z, ‖fderiv ℝ g z‖ ≤ C1 + C2 := fun z => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have ev : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [ev, map_add, map_smul, map_smul]
    change ‖v.1 • Ds g z + v.2 • Dt g z‖ ≤ (C1 + C2) * ‖v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ))‖
    rw [← ev]
    have e1 : |v.1| ≤ ‖v‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le v
    have e2 : |v.2| ≤ ‖v‖ := by rw [← Real.norm_eq_abs]; exact norm_snd_le v
    calc ‖v.1 • Ds g z + v.2 • Dt g z‖ ≤ |v.1| * |Ds g z| + |v.2| * |Dt g z| := by
          refine (norm_add_le _ _).trans ?_
          simp only [smul_eq_mul, Real.norm_eq_abs, abs_mul, le_refl]
      _ ≤ ‖v‖ * C1 + ‖v‖ * C2 := by
          gcongr
          · exact hC1 z
          · exact hC2 z
      _ = (C1 + C2) * ‖v‖ := by ring
  refine ⟨C1 + C2, by positivity, fun x y => ?_⟩
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (f := g) (s := univ)
    (fun z _ => hdiff.differentiableAt) (fun z _ => hbd z) convex_univ (mem_univ y) (mem_univ x)
  rwa [Real.norm_eq_abs] at this

/-- An `L²` bound for a bounded function supported in a slab `|s| ≤ S`. -/
lemma eLpNorm_le_slab (S : ℝ) : ∃ A, 0 ≤ A ∧ ∀ (M : ℝ) (F : ℝ × ℝ → ℝ), 0 ≤ M →
    AEStronglyMeasurable F cyl → (∀ x, |F x| ≤ M) → (∀ x, S < |x.1| → F x = 0) →
    eLpNorm F 2 cyl ≤ ENNReal.ofReal (A * M) := by
  set Sl : Set (ℝ × ℝ) := Icc (-S) S ×ˢ (univ : Set ℝ)
  have hSl : MeasurableSet Sl := measurableSet_Icc.prod MeasurableSet.univ
  set B : ℝ≥0∞ := cyl Sl ^ ((2 : ℝ≥0∞).toReal⁻¹)
  have hB : B ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_
    rw [cyl_slab]; exact ENNReal.ofReal_ne_top
  refine ⟨B.toReal, ENNReal.toReal_nonneg, fun M F hM _ h0 h0' => ?_⟩
  have e : F = Sl.indicator F := by
    funext x
    by_cases hx : x ∈ Sl
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, h0' x]
      simp only [Sl, mem_prod, mem_Icc, mem_univ, and_true, not_and_or, not_le] at hx
      rcases hx with hx | hx
      · have hx' : S < -x.1 := by linarith
        exact hx'.trans_le (neg_le_abs _)
      · exact hx.trans_le (le_abs_self _)
  rw [e, eLpNorm_indicator_eq_eLpNorm_restrict hSl]
  refine (eLpNorm_le_of_ae_bound (C := M) (ae_of_all _ fun x => ?_)).trans ?_
  · rw [Real.norm_eq_abs]; exact h0 x
  · rw [Measure.restrict_apply_univ, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hB]

/-- `∂^p` of a test function, as an element of `H^{k,δ}`. -/
lemma dv_toH_ae {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) (p : idx k) :
    dv (H.toSub (toH k hd hφ)) p =ᵐ[cyl] pD p.1.1 p.1.2 φ :=
  dv_unique _ p ((hφ.smPer.hasWeakDeriv _ _).congr_ae (val_toH (m := k) (hδ := hd) hφ).symm
    (ae_eq_refl _))
    ((hφ.pD _ _).memLp 2)

/-- The weighted `L²` norm of `g(· - c) - g(· - c₀)` is `O(|c - c₀|)` for a test function `g`. -/
lemma eLpNorm_shift_sub_le (hd : 0 ≤ d) {g : ℝ × ℝ → ℝ} (hg : IsTest g) (c₀ : ℝ × ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ c : ℝ × ℝ, ‖c - c₀‖ ≤ 1 →
      eLpNorm (fun x : ℝ × ℝ => guE d x.1 * (g (x + (-c.1, -c.2)) - g (x + (-c₀.1, -c₀.2)))) 2 cyl ≤
        ENNReal.ofReal (K * ‖c - c₀‖) := by
  obtain ⟨S, hS⟩ := hg.bddSupp
  obtain ⟨L, hL0, hL⟩ := test_lip hg
  set S' := |S| + ‖c₀‖ + 1
  obtain ⟨A, hA0, hA⟩ := eLpNorm_le_slab S'
  refine ⟨A * (Real.exp (d * S') * L), by positivity, fun c hc => ?_⟩
  have hcn : ‖c‖ ≤ ‖c₀‖ + 1 := by
    have := norm_le_insert' c c₀; linarith
  have hvan : ∀ (e : ℝ × ℝ), ‖e‖ ≤ ‖c₀‖ + 1 → ∀ x : ℝ × ℝ, S' < |x.1| → g (x + (-e.1, -e.2)) = 0 :=
    fun e he x hx => by
      have h1 : |e.1| ≤ ‖e‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le e
      have h2 : |x.1| ≤ |x.1 - e.1| + |e.1| := by
        have := abs_add_le (x.1 - e.1) e.1; rwa [sub_add_cancel] at this
      have h3 := le_abs_self S
      obtain ⟨s, t⟩ := x
      refine hS _ _ ?_
      simp only [← sub_eq_add_neg] at h2 hx ⊢
      linarith
  rw [show A * (Real.exp (d * S') * L) * ‖c - c₀‖ = A * (Real.exp (d * S') * (L * ‖c - c₀‖)) by
    ring]
  refine hA _ _ (by positivity) ?_ (fun x => ?_) (fun x hx => ?_)
  · exact ((measurable_guE d).comp measurable_fst).aestronglyMeasurable.mul
      ((hg.smooth.continuous.comp (continuous_id.add continuous_const)).sub
        (hg.smooth.continuous.comp (continuous_id.add continuous_const))).aestronglyMeasurable
  · by_cases hx : S' < |x.1|
    · rw [hvan c hcn x hx, hvan c₀ (by linarith [norm_nonneg c₀]) x hx, sub_self, mul_zero,
        abs_zero]
      positivity
    · rw [abs_mul, abs_of_pos (guE_pos _ _)]
      refine mul_le_mul (show guE d x.1 ≤ Real.exp (d * S') from
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (not_lt.1 hx) hd))
        ((hL _ _).trans (le_of_eq ?_)) (abs_nonneg _) (Real.exp_pos _).le
      congr 1
      rw [show x + (-c.1, -c.2) - (x + (-c₀.1, -c₀.2)) = -(c - c₀) by ext <;> simp <;> ring,
        norm_neg]
  · rw [hvan c hcn x hx, hvan c₀ (by linarith [norm_nonneg c₀]) x hx, sub_self, mul_zero]

/-- On a test function, the shift-rotation is Lipschitz in `(R, ϑ)`. -/
theorem shH_toH_sub_le {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) (c₀ : ℝ × ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ c : ℝ × ℝ, ‖c - c₀‖ ≤ 1 →
      ‖shH c.1 c.2 (toH k hd hφ) - shH c₀.1 c₀.2 (toH k hd hφ)‖ ≤ K * ‖c - c₀‖ := by
  have hK : ∀ p : idx k, ∃ K, 0 ≤ K ∧ ∀ c : ℝ × ℝ, ‖c - c₀‖ ≤ 1 →
      eLpNorm (fun x : ℝ × ℝ => guE d x.1 * (pD p.1.1 p.1.2 φ (x + (-c.1, -c.2)) -
        pD p.1.1 p.1.2 φ (x + (-c₀.1, -c₀.2)))) 2 cyl ≤ ENNReal.ofReal (K * ‖c - c₀‖) :=
    fun p => eLpNorm_shift_sub_le hd (hφ.pD _ _) c₀
  choose K hK0 hK using hK
  refine ⟨∑ p, K p, Finset.sum_nonneg fun p _ => hK0 p, fun c hc => ?_⟩
  set w := shH c.1 c.2 (toH k hd hφ) - shH c₀.1 c₀.2 (toH k hd hφ)
  have hw : w = (1 : ℝ) • toH k hd (hφ.add_const (-c.1, -c.2)) +
      (-1 : ℝ) • toH k hd (hφ.add_const (-c₀.1, -c₀.2)) := by
    simp only [w, shH_toH, one_smul, neg_one_smul, ← sub_eq_add_neg]
  have h1 := ofReal_norm_le_guSum w
  have h2 : guSum (guE d) w ≤ ∑ p : idx k, ENNReal.ofReal (K p * ‖c - c₀‖) := by
    refine Finset.sum_le_sum fun p _ => ?_
    refine le_of_eq_of_le ?_ (hK p c hc)
    unfold guDv
    refine eLpNorm_congr_ae ?_
    rw [hw]
    filter_upwards [dv_lin (1 : ℝ) (-1 : ℝ) (toH k hd (hφ.add_const (-c.1, -c.2)))
        (toH k hd (hφ.add_const (-c₀.1, -c₀.2))) p,
      dv_toH_ae (hd := hd) (hφ.add_const (-c.1, -c.2)) p,
      dv_toH_ae (hd := hd) (hφ.add_const (-c₀.1, -c₀.2)) p] with x e1 e2 e3
    rw [e1, e2, e3, pD_add, pD_add]
    ring
  rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => by have := hK0 p; positivity),
    ← Finset.sum_mul] at h2
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Finset.sum_nonneg fun p _ => hK0 p) (norm_nonneg _))).1 (h1.trans h2)

/-- **The shift-rotation is jointly continuous**: `((R, ϑ), u) ↦ u(s - R, t - ϑ)` on
`ℝ² × H^{k,δ}(ℝ × S¹)`. -/
theorem continuous_shH_joint :
    Continuous fun q : (ℝ × ℝ) × H k hd => shH q.1.1 q.1.2 q.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨c₀, u₀⟩ => ?_
  refine continuousAt_apply_of_dense (fun c : ℝ × ℝ => (shH c.1 c.2 : H k hd →L[ℝ] H k hd))
    (C := Fintype.card (idx k) * Real.exp (d * (‖c₀‖ + 1))) ?_ (dense_test k hd) ?_ u₀
  · filter_upwards [Metric.ball_mem_nhds c₀ one_pos] with c hc
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    refine (norm_shH_le c.1 c.2 u).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hd))
        (Nat.cast_nonneg _)) (norm_nonneg _))
    have h1 : |c.1| ≤ ‖c‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le c
    have h2 : ‖c‖ ≤ ‖c₀‖ + ‖c - c₀‖ := norm_le_insert' c c₀
    rw [mem_ball_iff_norm] at hc
    linarith
  · rintro _ ⟨φ, hφ, rfl⟩
    obtain ⟨K, hK0, hK⟩ := shH_toH_sub_le (k := k) (hd := hd) hφ c₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds c₀ (lt_min one_pos (show 0 < ε / (K + 1) by positivity))]
      with c hc
    rw [mem_ball_iff_norm] at hc
    rw [dist_eq_norm]
    refine (hK c (hc.le.trans (min_le_left _ _))).trans_lt ?_
    have h3 : ‖c - c₀‖ < ε / (K + 1) := hc.trans_le (min_le_right _ _)
    calc K * ‖c - c₀‖ ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left h3.le hK0
      _ < ε := by
        rw [mul_div_assoc']
        exact (div_lt_iff₀ (by linarith)).2 (by nlinarith)

/-! ## 4. The multipliers `F(β_a)` -/

/-- Multiplication by `g(s - c)` is the conjugate `τ_c ∘ (g ·) ∘ τ_{-c}` of multiplication by `g`. -/
theorem mulHL_eq_conj {f g : ℝ → ℝ} (hf : Mult k f) (hg : Mult k g) (c : ℝ)
    (hfg : ∀ s, f s = g (s - c)) (u : H k hd) :
    mulHL f hf u = shH c 0 (mulHL g hg (shH (-c) (-0) u)) := by
  apply valCLM_injective
  apply Lp.ext
  have hq := (measurePreserving_shT c 0).quasiMeasurePreserving
  filter_upwards [val_mulHL f hf u, val_shH c 0 (mulHL g hg (shH (-c) (-0) u)),
    hq.ae_eq_comp (val_mulHL g hg (shH (-c) (-0) u)),
    hq.ae_eq_comp (val_shH (-c) (-0) u), ae_snd_mem] with x h1 h2 h3 h4 h5
  simp only [Function.comp] at h3 h4
  rw [h1, h2, h3, h4, shT_shT h5, hfg]
  rfl

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The multipliers are jointly continuous**: `(R, u) ↦ F(β(s - R/2)) u` on
`ℝ × H^{k,δ}(ℝ × S¹)`, for every smooth `F`. -/
theorem continuous_mulβ_joint {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    Continuous fun q : ℝ × H k hd =>
      mulHL (fun s => F (βa β q.1 s)) (multβ hβ q.1 hF k) q.2 := by
  have e : (fun q : ℝ × H k hd => mulHL (fun s => F (βa β q.1 s)) (multβ hβ q.1 hF k) q.2) =
      fun q => shH (q.1 / 2) 0 (mulHL (fun s => F (βa β 0 s)) (multβ hβ 0 hF k)
        (shH (-(q.1 / 2)) (-0) q.2)) := by
    funext q
    refine mulHL_eq_conj _ _ _ (fun s => ?_) q.2
    simp only [βa]; congr 2; ring
  rw [e]
  have h0 : Continuous fun q : ℝ × H k hd => (((-(q.1 / 2), (-0 : ℝ)), q.2) : (ℝ × ℝ) × H k hd) := by
    exact ((continuous_fst.div_const 2).neg.prodMk continuous_const).prodMk continuous_snd
  have h1 : Continuous fun q : ℝ × H k hd => shH (-(q.1 / 2)) (-0) q.2 := by
    have := (continuous_shH_joint (k := k) (hd := hd)).comp h0
    exact this
  have h2 : Continuous fun q : ℝ × H k hd =>
      mulHL (hδ := hd) (fun s => F (βa β 0 s)) (multβ hβ 0 hF k) (shH (-(q.1 / 2)) (-0) q.2) := by
    exact (mulHL (hδ := hd) (fun s => F (βa β 0 s)) (multβ hβ 0 hF k)).continuous.comp h1
  have h3 : Continuous fun q : ℝ × H k hd => (((q.1 / 2, (0 : ℝ)),
      mulHL (hδ := hd) (fun s => F (βa β 0 s)) (multβ hβ 0 hF k) (shH (-(q.1 / 2)) (-0) q.2)) :
        (ℝ × ℝ) × H k hd) := by
    exact ((continuous_fst.div_const 2).prodMk continuous_const).prodMk h2
  have := (continuous_shH_joint (k := k) (hd := hd)).comp h3
  exact this

end Shift

end GWMemoir.Neck
