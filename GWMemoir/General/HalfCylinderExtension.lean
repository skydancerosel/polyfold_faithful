import GWMemoir.Trans257

/-!
# The extension theorem for half-cylinders

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4, p. 49 (the spaces
`H^{k,δ}(ℝ^± × S¹)`), used for the uniform estimates of Appendix 5.1 and of Proposition 2.59.

In the library `H^{k,δ}(ℝ^± × S¹)` is the quotient of `H^{k,δ}(ℝ × S¹)` by the functions vanishing
on the half-cylinder (`GWMemoir.HalfCylinders`).  Here the quotient norm is bounded by the
intrinsic one: a function `w` which is smooth on the half-cylinder `{σ s > 0}`, `σ = ±1`,
`1`-periodic in `t`, zero for large `|s|` and has bounded derivatives up to order `k`, is the
restriction of an element `u ∈ H^{k,δ}(ℝ × S¹)` with

  `‖u‖_{k,δ} ≤ C_k ∑_{|α| ≤ k} ‖e^{δ|s|} ∂^α w‖_{L²({σ s > 0})}`,

`C_k` depending on `k` only.  The extension is the reflection of higher order
`w(s, t) = ∑_{j<k} c_j w(-(j+1) s, t)` for `σ s < 0`, with `∑_j c_j (-(j+1))^a = 1` for `a < k`.

## Main results

* `hasWeakDeriv_s_of_sides`: a bounded function which is differentiable in `s` off the circle
  `s = 0`, with a limit there, has its classical derivative as weak derivative.
* `reflCoeff`, `sum_reflCoeff`: the coefficients.
* `HalfSmooth σ k w`: the class of functions; `reflExt`: the extension and its derivatives.
* **`exists_extension`**: the extension theorem.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

/-! ## 1. Weak derivatives of functions which are smooth off a circle -/

/-- A bounded measurable function times a test function is integrable. -/
lemma integrable_bdd_mul_test {f φ : ℝ × ℝ → ℝ} (hf : AEStronglyMeasurable f cyl) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (hφ : IsTest φ) : Integrable (fun x => f x * φ x) cyl :=
  (memLp_one_iff_integrable.1 (hφ.memLp 1)).bdd_mul hf (ae_of_all _ hC)

/-- **A bounded function `f` which is differentiable in `s` for `s ≠ 0`, with bounded derivative
`f'` and with a limit at `s = 0` for every `t`, has the weak derivative `∂_s f = f'`.** -/
theorem hasWeakDeriv_s_of_sides {f f' : ℝ × ℝ → ℝ} (hfm : Measurable f) (hfm' : Measurable f')
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) (hC' : ∀ x, |f' x| ≤ C)
    (hd : ∀ s ≠ 0, ∀ t, HasDerivAt (fun s => f (s, t)) (f' (s, t)) s)
    (hl : ∀ t, ∃ l, Tendsto (fun s => f (s, t)) (𝓝[≠] 0) (𝓝 l)) : HasWeakDeriv 1 0 f f' := by
  intro φ hφ
  have i1 := integrable_bdd_mul_test hfm.aestronglyMeasurable hC hφ.ds
  have i2 := integrable_bdd_mul_test hfm'.aestronglyMeasurable hC' hφ
  have key : ∫ x, (f x * Ds φ x + f' x * φ x) ∂cyl = 0 := by
    have hi : Integrable (fun x => f x * Ds φ x + f' x * φ x) cyl := i1.add i2
    rw [cyl] at hi ⊢
    rw [integral_prod_symm _ hi]
    obtain ⟨S, hS⟩ := hφ.bddSupp
    refine integral_eq_zero_of_ae ?_
    have hslice := hi.prod_left_ae
    filter_upwards [hslice] with t ht
    simp only [Pi.zero_apply]
    obtain ⟨l, hl⟩ := hl t
    set T : ℝ := |S| + 1 with hT
    have hTp : 0 < T := by positivity
    set F : ℝ → ℝ := Function.update (fun s => f (s, t)) 0 l with hF
    have hFc : Continuous F := by
      rw [continuous_iff_continuousAt]
      intro s
      by_cases hs : s = 0
      · subst hs
        exact continuousAt_update_same.2 hl
      · exact (continuousAt_update_of_ne hs).2 (hd s hs t).continuousAt
    have hz : ∀ s, T ≤ |s| → φ (s, t) = 0 ∧ Ds φ (s, t) = 0 := fun s hs => by
      have h1 : S < |s| := by linarith [le_abs_self S]
      refine ⟨hS s t h1, ?_⟩
      simp only [Ds]
      rw [fderiv_eq_zero_of_bdd hS h1]; simp
    have hG : ∀ s ∈ Ioo (-T) T \ {0}, HasDerivAt (fun s => F s * φ (s, t))
        (f (s, t) * Ds φ (s, t) + f' (s, t) * φ (s, t)) s := by
      rintro s ⟨-, hs⟩
      have hs : s ≠ 0 := hs
      have e : F =ᶠ[𝓝 s] fun s => f (s, t) := by
        filter_upwards [isOpen_ne.mem_nhds hs] with s' hs'
        exact Function.update_of_ne hs' _ _
      have h1 := ((hd s hs t).congr_of_eventuallyEq e).mul
        (hasDerivAt_s (hφ.smooth.differentiable (by simp)) s t)
      have e0 : F s = f (s, t) := e.eq_of_nhds
      rw [e0] at h1
      exact h1.congr_deriv (add_comm _ _)
    have hii : IntegrableOn (fun s => f (s, t) * Ds φ (s, t) + f' (s, t) * φ (s, t)) (Icc (-T) T) :=
      ht.integrableOn
    have hint := MeasureTheory.integral_eq_of_hasDerivAt_off_countable (fun s => F s * φ (s, t))
      (fun s => f (s, t) * Ds φ (s, t) + f' (s, t) * φ (s, t)) (a := -T) (b := T)
      (s := {0}) (countable_singleton _)
      ((hFc.mul (hφ.smooth.continuous.comp (by fun_prop))).continuousOn)
      (by simpa [min_eq_left (by linarith : -T ≤ T), max_eq_right (by linarith : -T ≤ T)] using hG)
      (by rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]; exact hii)
    have h0 : ∫ s, (f (s, t) * Ds φ (s, t) + f' (s, t) * φ (s, t)) =
        ∫ s in (-T)..T, (f (s, t) * Ds φ (s, t) + f' (s, t) * φ (s, t)) := by
      rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := volume) T)] with s hsT
      by_cases hs : s ∈ Ioc (-T) T
      · rw [indicator_of_mem hs]
      · rw [indicator_of_notMem hs]
        have : T ≤ |s| := by
          by_contra hlt
          rw [not_le, abs_lt] at hlt
          exact hs ⟨hlt.1, hlt.2.le⟩
        rw [(hz s this).1, (hz s this).2]; ring
    change ∫ s, (f (s, t) * Ds φ (s, t) + f' (s, t) * φ (s, t)) = 0
    rw [h0, hint, (hz T (by rw [abs_of_pos hTp])).1,
      (hz (-T) (by rw [abs_neg, abs_of_pos hTp])).1]
    ring
  rw [integral_add i1 i2] at key
  simp only [pD, Function.iterate_one, Function.iterate_zero, id, add_zero, pow_one]
  linarith

/-- **A bounded function `f`, `1`-periodic in `t` and differentiable in `t` for `s ≠ 0`, with
bounded derivative `f'` which is continuous in `t`, has the weak derivative `∂_t f = f'`.** -/
theorem hasWeakDeriv_t_of_sides {f f' : ℝ × ℝ → ℝ} (hfm : Measurable f) (hfm' : Measurable f')
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) (hC' : ∀ x, |f' x| ≤ C)
    (hp : ∀ s ≠ 0, ∀ t, f (s, t + 1) = f (s, t))
    (hd : ∀ s ≠ 0, ∀ t, HasDerivAt (fun t => f (s, t)) (f' (s, t)) t) :
    HasWeakDeriv 0 1 f f' := by
  intro φ hφ
  have i1 := integrable_bdd_mul_test hfm.aestronglyMeasurable hC hφ.dt
  have i2 := integrable_bdd_mul_test hfm'.aestronglyMeasurable hC' hφ
  have key : ∫ x, (f x * Dt φ x + f' x * φ x) ∂cyl = 0 := by
    have hi : Integrable (fun x => f x * Dt φ x + f' x * φ x) cyl := i1.add i2
    rw [cyl] at hi ⊢
    rw [integral_prod _ hi]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hi.prod_right_ae, compl_mem_ae_iff.2 (measure_singleton (μ := volume) 0)]
      with s hs hs0
    have hs0 : s ≠ 0 := hs0
    simp only [Pi.zero_apply]
    change ∫ t in Ioc (0 : ℝ) 1, (f (s, t) * Dt φ (s, t) + f' (s, t) * φ (s, t)) = 0
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hG : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => f (s, t) * φ (s, t))
        (f (s, t) * Dt φ (s, t) + f' (s, t) * φ (s, t)) t := fun t _ => by
      have h1 := (hd s hs0 t).mul (hasDerivAt_t (hφ.smooth.differentiable (by simp)) s t)
      exact h1.congr_deriv (add_comm _ _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG]
    · have e1 := hp s hs0 0
      have e2 := hφ.periodic s 0
      rw [zero_add] at e1 e2
      simp only [e1, e2, sub_self]
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact hs
  rw [integral_add i1 i2] at key
  simp only [pD, Function.iterate_one, Function.iterate_zero, id, zero_add, pow_one]
  linarith

/-! ## 2. The coefficients of the reflection -/

/-- The nodes `-(j+1)`. -/
def reflNode (j : ℕ) : ℝ := -((j : ℝ) + 1)

lemma reflNode_neg (j : ℕ) : reflNode j < 0 := by
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  unfold reflNode; linarith

/-- The coefficients `c_j`, `j < k`: the Lagrange basis polynomials at `1`. -/
def reflCoeff (k j : ℕ) : ℝ := (Lagrange.basis (Finset.range k) reflNode j).eval 1

/-- `∑_{j<k} c_j (-(j+1))^a = 1` for `a < k`. -/
theorem sum_reflCoeff {k a : ℕ} (ha : a < k) :
    ∑ j ∈ Finset.range k, reflCoeff k j * reflNode j ^ a = 1 := by
  have hinj : InjOn reflNode (Finset.range k : Set ℕ) := fun i _ j _ h => by
    simp only [reflNode, neg_inj, add_left_inj, Nat.cast_inj] at h; exact h
  have h := Lagrange.eq_interpolate (s := Finset.range k) (f := (Polynomial.X : Polynomial ℝ) ^ a)
    hinj (by rw [Polynomial.degree_X_pow, Finset.card_range]; exact_mod_cast ha)
  have h1 := congrArg (Polynomial.eval 1) h
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at h1
  simp only [Polynomial.eval_pow, Polynomial.eval_X, one_pow, Polynomial.eval_mul,
    Polynomial.eval_C] at h1
  rw [h1]
  exact Finset.sum_congr rfl fun j _ => by rw [reflCoeff]; ring

/-- The sum `1 + ∑_{j<k} |c_j| (j+1)^k`, a constant of the extension theorem. -/
def extConst (k : ℕ) : ℝ := 1 + ∑ j ∈ Finset.range k, |reflCoeff k j| * |reflNode j| ^ k

lemma one_le_abs_reflNode (j : ℕ) : 1 ≤ |reflNode j| := by
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rw [abs_of_neg (reflNode_neg j)]; unfold reflNode; linarith

lemma extConst_nonneg (k : ℕ) : 0 ≤ extConst k := by unfold extConst; positivity

/-! ## 3. The class of functions and the reflection -/

/-- The half-cylinder `{σ s > 0}`, `σ = ±1`. -/
def halfCyl (σ : ℝ) : Set (ℝ × ℝ) := {x | 0 < σ * x.1}

lemma isOpen_halfCyl (σ : ℝ) : IsOpen (halfCyl σ) :=
  isOpen_lt continuous_const (continuous_const.mul continuous_fst)

/-- **The functions to be extended**: smooth on `{σ s > 0}`, `1`-periodic in `t`, zero for large
`|s|`, with bounded derivatives up to order `k`. -/
structure HalfSmooth (σ : ℝ) (k : ℕ) (w : ℝ × ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ w (halfCyl σ)
  periodic : ∀ s t, 0 < σ * s → w (s, t + 1) = w (s, t)
  bddSupp : ∃ S, ∀ x ∈ halfCyl σ, S < |x.1| → w x = 0
  bdd : ∀ a b, a + b ≤ k → ∃ C, ∀ x ∈ halfCyl σ, |pD a b w x| ≤ C

section Local

variable {U : Set (ℝ × ℝ)} {w w' : ℝ × ℝ → ℝ}

lemma contDiffOn_Ds (hU : IsOpen U) (h : ContDiffOn ℝ ∞ w U) : ContDiffOn ℝ ∞ (Ds w) U :=
  (h.fderiv_of_isOpen hU (m := ∞) le_rfl).clm_apply contDiffOn_const

lemma contDiffOn_Dt (hU : IsOpen U) (h : ContDiffOn ℝ ∞ w U) : ContDiffOn ℝ ∞ (Dt w) U :=
  (h.fderiv_of_isOpen hU (m := ∞) le_rfl).clm_apply contDiffOn_const

lemma contDiffOn_iterate_Dt (hU : IsOpen U) (h : ContDiffOn ℝ ∞ w U) :
    ∀ b, ContDiffOn ℝ ∞ (Dt^[b] w) U
  | 0 => h
  | b + 1 => by
    rw [Function.iterate_succ_apply']; exact contDiffOn_Dt hU (contDiffOn_iterate_Dt hU h b)

lemma contDiffOn_pD (hU : IsOpen U) (h : ContDiffOn ℝ ∞ w U) (b : ℕ) :
    ∀ a, ContDiffOn ℝ ∞ (pD a b w) U
  | 0 => contDiffOn_iterate_Dt hU h b
  | a + 1 => by
    simp only [pD]
    rw [Function.iterate_succ_apply']; exact contDiffOn_Ds hU (contDiffOn_pD hU h b a)

lemma pD_succ_left (a b : ℕ) (w : ℝ × ℝ → ℝ) : pD (a + 1) b w = Ds (pD a b w) := by
  simp only [pD]; rw [Function.iterate_succ_apply']

lemma pD_zero_succ (b : ℕ) (w : ℝ × ℝ → ℝ) : pD 0 (b + 1) w = Dt (pD 0 b w) := by
  simp only [pD]; rw [Function.iterate_succ_apply']; rfl

lemma Ds_congr (hU : IsOpen U) (h : EqOn w w' U) : EqOn (Ds w) (Ds w') U := fun x hx => by
  simp only [Ds]; rw [(h.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq]

lemma Dt_congr (hU : IsOpen U) (h : EqOn w w' U) : EqOn (Dt w) (Dt w') U := fun x hx => by
  simp only [Dt]; rw [(h.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq]

lemma pD_congr (hU : IsOpen U) (h : EqOn w w' U) (b : ℕ) : ∀ a, EqOn (pD a b w) (pD a b w') U
  | 0 => by
    induction b with
    | zero => exact h
    | succ b ih => rw [pD_zero_succ, pD_zero_succ]; exact Dt_congr hU ih
  | a + 1 => by
    rw [pD_succ_left, pD_succ_left]; exact Ds_congr hU (pD_congr hU h b a)

lemma hasDerivAt_s_on (hU : IsOpen U) (h : ContDiffOn ℝ ∞ w U) {s t : ℝ} (hx : (s, t) ∈ U) :
    HasDerivAt (fun s => w (s, t)) (Ds w (s, t)) s :=
  ((h.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))

lemma hasDerivAt_t_on (hU : IsOpen U) (h : ContDiffOn ℝ ∞ w U) {s t : ℝ} (hx : (s, t) ∈ U) :
    HasDerivAt (fun t => w (s, t)) (Dt w (s, t)) t :=
  ((h.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))

end Local

namespace HalfSmooth

variable {σ : ℝ} {k : ℕ} {w : ℝ × ℝ → ℝ}

lemma periodic_pD (h : HalfSmooth σ k w) (a b : ℕ) {s : ℝ} (hs : 0 < σ * s) (t : ℝ) :
    pD a b w (s, t + 1) = pD a b w (s, t) := by
  -- the translate `x ↦ w (x + (0, 1))` agrees with `w` on the half-cylinder
  have h1 : pD a b (fun x => w (x + (0, 1))) (s, t) = pD a b w (s, t) :=
    pD_congr (isOpen_halfCyl σ) (fun x hx => by
      have := h.periodic x.1 x.2 hx
      simpa [Prod.add_def] using this) b a (show (s, t) ∈ halfCyl σ from hs)
  rw [← h1, GWMemoir.Neck.pD_add]
  simp

lemma pD_eq_zero (h : HalfSmooth σ k w) : ∃ S, ∀ a b, ∀ x ∈ halfCyl σ, S < |x.1| →
    pD a b w x = 0 := by
  obtain ⟨S, hS⟩ := h.bddSupp
  refine ⟨S, fun a b x hx hxS => ?_⟩
  have hU : IsOpen (halfCyl σ ∩ {x : ℝ × ℝ | S < |x.1|}) :=
    (isOpen_halfCyl σ).inter (isOpen_lt continuous_const (continuous_abs.comp continuous_fst))
  have := pD_congr hU (w := w) (w' := fun _ => 0) (fun y hy => hS y hy.1 hy.2) b a ⟨hx, hxS⟩
  rw [this]
  have h0 : ∀ b, Dt^[b] (fun _ : ℝ × ℝ => (0 : ℝ)) = fun _ => 0 := fun b => by
    induction b with
    | zero => rfl
    | succ b ih => rw [Function.iterate_succ_apply', ih]; funext x; simp [Dt]
  have h1 : ∀ a, Ds^[a] (fun _ : ℝ × ℝ => (0 : ℝ)) = fun _ => 0 := fun a => by
    induction a with
    | zero => rfl
    | succ a ih => rw [Function.iterate_succ_apply', ih]; funext x; simp [Ds]
  simp only [pD]
  rw [h0, h1]

end HalfSmooth

/-- `∂^{(a,b)} w` on the half-cylinder, `0` elsewhere. -/
def cutD (σ : ℝ) (w : ℝ × ℝ → ℝ) (a b : ℕ) : ℝ × ℝ → ℝ := (halfCyl σ).indicator (pD a b w)

/-- **The reflection of higher order** (for `a = b = 0`) and its derivatives. -/
def reflExt (σ : ℝ) (k : ℕ) (w : ℝ × ℝ → ℝ) (a b : ℕ) (x : ℝ × ℝ) : ℝ :=
  cutD σ w a b x + ∑ j ∈ Finset.range k,
    reflCoeff k j * reflNode j ^ a * cutD σ w a b (reflNode j * x.1, x.2)

namespace HalfSmooth

variable {σ : ℝ} {k : ℕ} {w : ℝ × ℝ → ℝ}

lemma measurable_cutD (h : HalfSmooth σ k w) (a b : ℕ) : Measurable (cutD σ w a b) := by
  have hc := (contDiffOn_pD (isOpen_halfCyl σ) h.smooth b a).continuousOn
  classical
  rw [cutD, ← piecewise_eq_indicator]
  exact hc.measurable_piecewise continuousOn_const (isOpen_halfCyl σ).measurableSet

lemma measurable_reflExt (h : HalfSmooth σ k w) (a b : ℕ) : Measurable (reflExt σ k w a b) := by
  unfold reflExt
  refine (h.measurable_cutD a b).add (Finset.measurable_sum _ fun j _ => ?_)
  exact ((h.measurable_cutD a b).comp
    ((measurable_const.mul measurable_fst).prodMk measurable_snd)).const_mul _

lemma bdd_cutD (h : HalfSmooth σ k w) {a b : ℕ} (hab : a + b ≤ k) :
    ∃ C, 0 ≤ C ∧ ∀ x, |cutD σ w a b x| ≤ C := by
  obtain ⟨C, hC⟩ := h.bdd a b hab
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ halfCyl σ
  · rw [cutD, indicator_of_mem hx]; exact (hC x hx).trans (le_max_left _ _)
  · rw [cutD, indicator_of_notMem hx, abs_zero]; exact le_max_right _ _

lemma bdd_reflExt (h : HalfSmooth σ k w) {a b : ℕ} (hab : a + b ≤ k) :
    ∃ C, ∀ x, |reflExt σ k w a b x| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := h.bdd_cutD hab
  refine ⟨C + ∑ j ∈ Finset.range k, |reflCoeff k j * reflNode j ^ a| * C, fun x => ?_⟩
  refine (abs_add_le _ _).trans (add_le_add (hC x) ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => ?_)))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)

/-- On the half-cylinder the extension is `w`. -/
lemma reflExt_of_mem {a b : ℕ} {x : ℝ × ℝ} (hx : x ∈ halfCyl σ) :
    reflExt σ k w a b x = pD a b w x := by
  have hx' : 0 < σ * x.1 := hx
  rw [reflExt, Finset.sum_eq_zero, add_zero, cutD, indicator_of_mem hx]
  intro j _
  rw [cutD, indicator_of_notMem, mul_zero]
  intro h0
  have h1 : 0 < σ * (reflNode j * x.1) := h0
  nlinarith [reflNode_neg j]

/-- On the other half-cylinder it is the reflection. -/
lemma reflExt_of_neg {a b : ℕ} {x : ℝ × ℝ} (hx : σ * x.1 < 0) :
    reflExt σ k w a b x = ∑ j ∈ Finset.range k,
      reflCoeff k j * reflNode j ^ a * pD a b w (reflNode j * x.1, x.2) := by
  have hn : x ∉ halfCyl σ := fun h0 => by
    have : 0 < σ * x.1 := h0
    linarith
  rw [reflExt, cutD, indicator_of_notMem hn, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [indicator_of_mem]
  change 0 < σ * (reflNode j * x.1)
  nlinarith [reflNode_neg j]

lemma mem_refl {s t : ℝ} (hs : σ * s < 0) (j : ℕ) : (reflNode j * s, t) ∈ halfCyl σ := by
  change 0 < σ * (reflNode j * s)
  nlinarith [reflNode_neg j]

lemma hasDerivAt_reflExt_s (h : HalfSmooth σ k w) (hσ : σ ≠ 0) (a b : ℕ) {s : ℝ} (hs : s ≠ 0)
    (t : ℝ) : HasDerivAt (fun s => reflExt σ k w a b (s, t)) (reflExt σ k w (a + 1) b (s, t)) s := by
  have hU := isOpen_halfCyl σ
  rcases lt_or_gt_of_ne (mul_ne_zero hσ hs) with hs' | hs'
  · have e : (fun s => reflExt σ k w a b (s, t)) =ᶠ[𝓝 s] fun s => ∑ j ∈ Finset.range k,
        reflCoeff k j * reflNode j ^ a * pD a b w (reflNode j * s, t) := by
      filter_upwards [(isOpen_lt (continuous_const.mul continuous_id)
        continuous_const).mem_nhds hs'] with s' h1
      exact reflExt_of_neg (x := (s', t)) h1
    rw [reflExt_of_neg (x := (s, t)) hs']
    refine HasDerivAt.congr_of_eventuallyEq ?_ e
    refine HasDerivAt.fun_sum fun j _ => ?_
    have h1 := hasDerivAt_s_on hU (contDiffOn_pD hU h.smooth b a) (mem_refl (t := t) hs' j)
    have h2 : HasDerivAt (fun s => reflNode j * s) (reflNode j) s := by
      simpa using (hasDerivAt_id s).const_mul (reflNode j)
    have h3 := (h1.scomp s h2).const_mul (reflCoeff k j * reflNode j ^ a)
    refine h3.congr_deriv ?_
    rw [pD_succ_left, smul_eq_mul]; ring
  · have e : (fun s => reflExt σ k w a b (s, t)) =ᶠ[𝓝 s] fun s => pD a b w (s, t) := by
      filter_upwards [(isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds
        hs'] with s' h1
      exact reflExt_of_mem (x := (s', t)) h1
    rw [reflExt_of_mem (x := (s, t)) hs', pD_succ_left]
    exact (hasDerivAt_s_on hU (contDiffOn_pD hU h.smooth b a)
      (show (s, t) ∈ halfCyl σ from hs')).congr_of_eventuallyEq e

lemma hasDerivAt_reflExt_t (h : HalfSmooth σ k w) (hσ : σ ≠ 0) (b : ℕ) {s : ℝ} (hs : s ≠ 0)
    (t : ℝ) : HasDerivAt (fun t => reflExt σ k w 0 b (s, t)) (reflExt σ k w 0 (b + 1) (s, t)) t := by
  have hU := isOpen_halfCyl σ
  rcases lt_or_gt_of_ne (mul_ne_zero hσ hs) with hs' | hs'
  · have e : (fun t => reflExt σ k w 0 b (s, t)) = fun t => ∑ j ∈ Finset.range k,
        reflCoeff k j * reflNode j ^ 0 * pD 0 b w (reflNode j * s, t) :=
      funext fun t => reflExt_of_neg (x := (s, t)) hs'
    rw [reflExt_of_neg (x := (s, t)) hs', e]
    refine HasDerivAt.fun_sum fun j _ => ?_
    have h1 := hasDerivAt_t_on hU (contDiffOn_pD hU h.smooth b 0) (mem_refl (t := t) hs' j)
    rw [pD_zero_succ]
    exact h1.const_mul _
  · have e : (fun t => reflExt σ k w 0 b (s, t)) = fun t => pD 0 b w (s, t) :=
      funext fun t => reflExt_of_mem (x := (s, t)) hs'
    rw [reflExt_of_mem (x := (s, t)) hs', pD_zero_succ, e]
    exact hasDerivAt_t_on hU (contDiffOn_pD hU h.smooth b 0) (show (s, t) ∈ halfCyl σ from hs')

/-- The derivatives of order `< k` match at the circle `s = 0`. -/
lemma tendsto_reflExt (h : HalfSmooth σ k w) (hσ : σ ≠ 0) {a b : ℕ} (hab : a + 1 + b ≤ k) (t : ℝ) :
    ∃ l, Tendsto (fun s => reflExt σ k w a b (s, t)) (𝓝[≠] 0) (𝓝 l) := by
  have hU := isOpen_halfCyl σ
  obtain ⟨C, hC⟩ := h.bdd (a + 1) b hab
  have hconv : Convex ℝ {s : ℝ | 0 < σ * s} := by
    intro x hx y hy c d hc hd hcd
    simp only [mem_ofPred_eq, smul_eq_mul] at hx hy ⊢
    rcases hc.eq_or_lt with rfl | hc
    · have : d = 1 := by linarith
      subst this; simpa using hy
    · have := mul_pos hc hx
      have := mul_nonneg hd hy.le
      nlinarith
  have hL : LipschitzOnWith (Real.toNNReal C) (fun s => pD a b w (s, t)) {s : ℝ | 0 < σ * s} := by
    refine hconv.lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (f' := fun s => pD (a + 1) b w (s, t)) (fun s hs => ?_) (fun s hs => ?_)
    · rw [pD_succ_left]
      exact (hasDerivAt_s_on hU (contDiffOn_pD hU h.smooth b a)
        (show (s, t) ∈ halfCyl σ from hs)).hasDerivWithinAt
    · rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
      exact (hC (s, t) hs).trans (Real.le_coe_toNNReal C)
  obtain ⟨g, hg, hge⟩ := hL.extend_real
  refine ⟨g 0, ?_⟩
  have hsplit : (𝓝[≠] (0 : ℝ)) ≤ 𝓝[{s | 0 < σ * s}] 0 ⊔ 𝓝[{s | σ * s < 0}] 0 := by
    rw [← nhdsWithin_union]
    refine nhdsWithin_mono _ fun s hs => ?_
    rcases lt_or_gt_of_ne (mul_ne_zero hσ hs) with h1 | h1
    · exact Or.inr h1
    · exact Or.inl h1
  refine Tendsto.mono_left (tendsto_sup.2 ⟨?_, ?_⟩) hsplit
  · refine ((hg.continuous.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [reflExt_of_mem (x := (s, t)) hs]
    exact (hge hs).symm
  · have h1 : Tendsto (fun s => ∑ j ∈ Finset.range k,
        reflCoeff k j * reflNode j ^ a * g (reflNode j * s)) (𝓝 0) (𝓝 (g 0)) := by
      have h2 : Continuous fun s => ∑ j ∈ Finset.range k,
          reflCoeff k j * reflNode j ^ a * g (reflNode j * s) :=
        continuous_finsetSum _ fun j _ =>
          continuous_const.mul (hg.continuous.comp (continuous_const.mul continuous_id))
      have h3 := h2.tendsto 0
      simp only [mul_zero] at h3
      rwa [← Finset.sum_mul, sum_reflCoeff (by omega), one_mul] at h3
    refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [reflExt_of_neg (x := (s, t)) hs]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h4 : pD a b w (reflNode j * s, t) = g (reflNode j * s) :=
      hge (show 0 < σ * (reflNode j * s) from mem_refl (t := t) hs j)
    exact congrArg _ h4.symm

/-- **The weak derivatives of the reflection**, up to order `k`. -/
theorem hasWeakDeriv_reflExt (h : HalfSmooth σ k w) (hσ : σ ≠ 0) :
    ∀ a b : ℕ, a + b ≤ k → HasWeakDeriv a b (reflExt σ k w 0 0) (reflExt σ k w a b) := by
  have ht : ∀ b, b ≤ k → HasWeakDeriv 0 b (reflExt σ k w 0 0) (reflExt σ k w 0 b) := by
    intro b
    induction b with
    | zero => exact fun _ => hasWeakDeriv_zero _
    | succ b ih =>
      intro hb
      obtain ⟨C, hC⟩ := h.bdd_reflExt (a := 0) (b := b) (by omega)
      obtain ⟨C', hC'⟩ := h.bdd_reflExt (a := 0) (b := b + 1) (by omega)
      refine (ih (by omega)).succ_t (hasWeakDeriv_t_of_sides (h.measurable_reflExt 0 b)
        (h.measurable_reflExt 0 (b + 1)) (fun x => (hC x).trans (le_max_left C C'))
        (fun x => (hC' x).trans (le_max_right C C')) (fun s hs t => ?_)
        fun s hs t => h.hasDerivAt_reflExt_t hσ b hs t)
      rcases lt_or_gt_of_ne (mul_ne_zero hσ hs) with hs' | hs'
      · rw [reflExt_of_neg (x := (s, t + 1)) hs', reflExt_of_neg (x := (s, t)) hs']
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only
        rw [h.periodic_pD 0 b (mem_refl (t := t) hs' j) t]
      · rw [reflExt_of_mem (x := (s, t + 1)) hs', reflExt_of_mem (x := (s, t)) hs',
          h.periodic_pD 0 b hs' t]
  intro a
  induction a with
  | zero => intro b hb; exact ht b (by omega)
  | succ a ih =>
    intro b hb
    obtain ⟨C, hC⟩ := h.bdd_reflExt (a := a) (b := b) (by omega)
    obtain ⟨C', hC'⟩ := h.bdd_reflExt (a := a + 1) (b := b) (by omega)
    exact (ih b (by omega)).succ_s (hasWeakDeriv_s_of_sides (h.measurable_reflExt a b)
      (h.measurable_reflExt (a + 1) b) (fun x => (hC x).trans (le_max_left C C'))
      (fun x => (hC' x).trans (le_max_right C C')) (fun s hs t => h.hasDerivAt_reflExt_s hσ a b hs t)
      fun t => h.tendsto_reflExt hσ hb t)

end HalfSmooth

/-! ## 4. The extension theorem -/

/-- `cyl` pushed forward by `(s, t) ↦ (ν s, t)`, `|ν| ≥ 1`, is at most `cyl`. -/
lemma map_scale_cyl_le {ν : ℝ} (hν : 1 ≤ |ν|) :
    cyl.map (fun x : ℝ × ℝ => (ν * x.1, x.2)) ≤ cyl := by
  have hν0 : ν ≠ 0 := by rintro rfl; norm_num at hν
  have e : (fun x : ℝ × ℝ => (ν * x.1, x.2)) = Prod.map (fun s => ν * s) id := rfl
  have h1 : cyl.map (fun x : ℝ × ℝ => (ν * x.1, x.2)) = ENNReal.ofReal |ν⁻¹| • cyl := by
    rw [e, cyl, ← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id,
      Real.map_volume_mul_left hν0, Measure.prod_smul_left]
  rw [h1]
  have h2 : ENNReal.ofReal |ν⁻¹| ≤ 1 := by
    rw [ENNReal.ofReal_le_one, abs_inv]
    exact inv_le_one_of_one_le₀ hν
  calc ENNReal.ofReal |ν⁻¹| • cyl ≤ (1 : ℝ≥0∞) • cyl := by gcongr
    _ = cyl := one_smul _ _

lemma eLpNorm_comp_scale_le {ν : ℝ} (hν : 1 ≤ |ν|) {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    eLpNorm (fun x : ℝ × ℝ => f (ν * x.1, x.2)) 2 cyl ≤ eLpNorm f 2 cyl := by
  have hm : Measurable (fun x : ℝ × ℝ => (ν * x.1, x.2)) := by fun_prop
  have h1 := eLpNorm_map_measure (p := 2) (μ := cyl) (f := fun x : ℝ × ℝ => (ν * x.1, x.2)) (g := f)
    hf.aestronglyMeasurable hm.aemeasurable
  change eLpNorm (f ∘ fun x : ℝ × ℝ => (ν * x.1, x.2)) 2 cyl ≤ _
  rw [← h1]
  exact eLpNorm_mono_measure _ (map_scale_cyl_le hν)

section Main

variable {σ : ℝ} {k : ℕ} {w : ℝ × ℝ → ℝ} {δ : ℝ}

/-- `‖e^{δ|s|} ∂^{(a,b)} w‖` in `L²` of the half-cylinder. -/
def halfNorm (σ δ : ℝ) (w : ℝ × ℝ → ℝ) (a b : ℕ) : ℝ :=
  (eLpNorm (fun x => wt δ x * cutD σ w a b x) 2 cyl).toReal

lemma halfNorm_nonneg (σ δ : ℝ) (w : ℝ × ℝ → ℝ) (a b : ℕ) : 0 ≤ halfNorm σ δ w a b :=
  ENNReal.toReal_nonneg

lemma HalfSmooth.memLp_wt_cutD (h : HalfSmooth σ k w) (δ : ℝ) {a b : ℕ} (hab : a + b ≤ k) :
    MemLp (fun x => wt δ x * cutD σ w a b x) 2 cyl := by
  obtain ⟨C, hC0, hC⟩ := h.bdd_cutD hab
  obtain ⟨S, hS⟩ := h.pD_eq_zero
  have hm : Measurable (fun x => wt δ x * cutD σ w a b x) :=
    (continuous_wt δ).measurable.mul (h.measurable_cutD a b)
  have hSm : MeasurableSet (Icc (-S) S ×ˢ (univ : Set ℝ)) :=
    measurableSet_Icc.prod MeasurableSet.univ
  have e : (fun x => wt δ x * cutD σ w a b x) =
      (Icc (-S) S ×ˢ (univ : Set ℝ)).indicator (fun x => wt δ x * cutD σ w a b x) := by
    funext x
    by_cases hx : x ∈ Icc (-S) S ×ˢ (univ : Set ℝ)
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      have hx1 : S < |x.1| := by
        by_contra hlt
        rw [not_lt, abs_le] at hlt
        exact hx ⟨hlt, mem_univ _⟩
      by_cases hxU : x ∈ halfCyl σ
      · rw [cutD, indicator_of_mem hxU, hS a b x hxU hx1, mul_zero]
      · rw [cutD, indicator_of_notMem hxU, mul_zero]
  rw [e, memLp_indicator_iff_restrict hSm]
  refine MemLp.of_bound hm.aestronglyMeasurable (Real.exp (|δ| * |S|) * C) ?_
  rw [ae_restrict_iff' hSm]
  refine ae_of_all _ fun x hx => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wt_pos δ x)]
  refine mul_le_mul (Real.exp_le_exp.2 ?_) (hC x) (abs_nonneg _) (Real.exp_pos _).le
  have h1 : |x.1| ≤ |S| := (abs_le.2 hx.1).trans (le_abs_self S)
  calc δ * |x.1| ≤ |δ| * |x.1| := mul_le_mul_of_nonneg_right (le_abs_self δ) (abs_nonneg _)
    _ ≤ |δ| * |S| := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

/-- The weighted `L²` norms of the derivatives of the extension. -/
lemma HalfSmooth.eLpNorm_reflExt_le (h : HalfSmooth σ k w) (hδ : 0 ≤ δ) {a b : ℕ}
    (hab : a + b ≤ k) : eLpNorm (fun x => wt δ x * reflExt σ k w a b x) 2 cyl ≤
      ENNReal.ofReal (extConst k) * eLpNorm (fun x => wt δ x * cutD σ w a b x) 2 cyl := by
  set N := eLpNorm (fun x => wt δ x * cutD σ w a b x) 2 cyl with hN
  have hmW : Measurable (fun x => wt δ x * cutD σ w a b x) :=
    (continuous_wt δ).measurable.mul (h.measurable_cutD a b)
  have hmj : ∀ j : ℕ, Measurable (fun x : ℝ × ℝ => wt δ x *
      (reflCoeff k j * reflNode j ^ a * cutD σ w a b (reflNode j * x.1, x.2))) := fun j =>
    (continuous_wt δ).measurable.mul (((h.measurable_cutD a b).comp
      ((measurable_const.mul measurable_fst).prodMk measurable_snd)).const_mul _)
  have e : (fun x => wt δ x * reflExt σ k w a b x) = (fun x => wt δ x * cutD σ w a b x) +
      ∑ j ∈ Finset.range k, fun x : ℝ × ℝ => wt δ x *
        (reflCoeff k j * reflNode j ^ a * cutD σ w a b (reflNode j * x.1, x.2)) := by
    funext x
    simp only [reflExt, Pi.add_apply, Finset.sum_apply, mul_add, Finset.mul_sum]
  have hj : ∀ j ∈ Finset.range k, eLpNorm (fun x : ℝ × ℝ => wt δ x *
      (reflCoeff k j * reflNode j ^ a * cutD σ w a b (reflNode j * x.1, x.2))) 2 cyl ≤
      ENNReal.ofReal (|reflCoeff k j| * |reflNode j| ^ k) * N := fun j _ => by
    refine le_trans (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (c := |reflCoeff k j| * |reflNode j| ^ k) (g := fun x : ℝ × ℝ => wt δ (reflNode j * x.1, x.2) *
        cutD σ w a b (reflNode j * x.1, x.2)) (ae_of_all _ fun x => ?_) 2) ?_
    · simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (wt_pos _ _)]
      have h1 := one_le_abs_reflNode j
      have h2 : |reflNode j| ^ a ≤ |reflNode j| ^ k := pow_le_pow_right₀ h1 (by omega)
      have h3 : wt δ x ≤ wt δ (reflNode j * x.1, x.2) := by
        refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hδ)
        simp only [abs_mul]
        exact le_mul_of_one_le_left (abs_nonneg _) h1
      calc wt δ x * (|reflCoeff k j| * |reflNode j| ^ a * |cutD σ w a b (reflNode j * x.1, x.2)|)
          ≤ wt δ (reflNode j * x.1, x.2) * (|reflCoeff k j| * |reflNode j| ^ k *
            |cutD σ w a b (reflNode j * x.1, x.2)|) := by
            have := wt_pos δ x
            have := wt_pos δ (reflNode j * x.1, x.2)
            gcongr
        _ = _ := by ring
    · have h1 := eLpNorm_comp_scale_le (one_le_abs_reflNode j) hmW
      exact mul_le_mul' le_rfl h1
  rw [e]
  refine (eLpNorm_add_le hmW.aestronglyMeasurable
    (Finset.aestronglyMeasurable_sum _ fun j _ => (hmj j).aestronglyMeasurable) (by norm_num)).trans ?_
  have hs := (eLpNorm_sum_le (fun j _ => (hmj j).aestronglyMeasurable) (by norm_num)).trans
    (Finset.sum_le_sum hj)
  refine (add_le_add le_rfl hs).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, extConst, ENNReal.ofReal_add zero_le_one (by positivity),
    ENNReal.ofReal_one, add_mul, one_mul,
    ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]

/-- **The extension theorem for half-cylinders**: `w` is the restriction of an element of
`H^{k,δ}(ℝ × S¹)` whose norm is bounded by the intrinsic norm of `w` on `{σ s > 0}`. -/
theorem exists_extension (h : HalfSmooth σ k w) (hσ : σ ≠ 0) (hδ : 0 ≤ δ) :
    ∃ u : H k hδ, (∀ᵐ x ∂cyl, 0 < σ * x.1 → valCLM k hδ u x = w x) ∧
      ‖u‖ ≤ extConst k * ∑ p : CylinderSobolev.idx k, halfNorm σ δ w p.1.1 p.1.2 := by
  have hmem : ∀ a b, a + b ≤ k → MemLp (fun x => wt δ x * reflExt σ k w a b x) 2 cyl :=
    fun a b hab => ⟨((continuous_wt δ).measurable.mul
      (h.measurable_reflExt a b)).aestronglyMeasurable, (h.eLpNorm_reflExt_le hδ hab).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h.memLp_wt_cutD δ hab).2)⟩
  have h0 : MemLp (reflExt σ k w 0 0) 2 cyl := memLp_of_weighted hδ (hmem 0 0 (Nat.zero_le k))
  have hwd : ∀ a b, a + b ≤ k → HasWeakDeriv a b (h0.toLp _) (reflExt σ k w a b) :=
    fun a b hab => (h.hasWeakDeriv_reflExt hσ a b hab).congr_ae h0.coeFn_toLp.symm (ae_eq_refl _)
  have hu : h0.toLp _ ∈ Hsub k hδ := fun a b hab => ⟨_, hwd a b hab, hmem a b hab⟩
  set v : Hsub k hδ := ⟨h0.toLp _, hu⟩ with hv
  refine ⟨Hsub.toH v, ?_, ?_⟩
  · have e : valCLM k hδ (Hsub.toH v) = h0.toLp _ := rfl
    rw [e]
    filter_upwards [h0.coeFn_toLp] with x hx hxs
    rw [hx, HalfSmooth.reflExt_of_mem hxs, pD_zero]
  · refine (norm_H_le_sum _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have hp := mem_idx.1 p.2
    change ‖wdv v p‖ ≤ _
    have e : (wdv v p : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => wt δ x * reflExt σ k w p.1.1 p.1.2 x := by
      filter_upwards [coeFn_wdv v p, dv_unique v p (hwd _ _ hp)
        (memLp_of_weighted hδ (hmem _ _ hp))] with x h1 h2
      rw [h1, h2]
    rw [Lp.norm_def, eLpNorm_congr_ae e, halfNorm,
      ← ENNReal.toReal_ofReal (extConst_nonneg k), ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (h.memLp_wt_cutD δ hp).2.ne) (h.eLpNorm_reflExt_le hδ hp)

end Main

end GWMemoir.General
