import GWMemoir.NcAnyCompH
import GWMemoir.SobolevCompC1

/-!
# Composition with smooth functions of several variables is `C^∞` on `H^{k,δ}(ℝ × S¹)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.3 and Appendix 5.  For a
finite type `ι`, a smooth `G : (ι → ℝ) → ℝ` with `G 0 = 0`, `k ≥ 3`, `δ ≥ 0`, the map
`u ↦ G ∘ u` from `(H^{k,δ})^ι` to `H^{k,δ}` (`compHV` of `GWMemoir.NcAnyCompH`) is `C^∞`, with
derivative `h ↦ ∑_l ∂_l G(u) h_l`.

* `contDiff_integral01`: `x ↦ ∫₀¹ f(x, s) ds` is `C^∞` for `f` smooth on `X × ℝ`, `X`
  finite-dimensional (by differentiation under the integral).
* `hadamard`: `G(a + b) - G(a) = ∑_l b_l ∫₀¹ ∂_l G(a + s b) ds`, and the coefficients
  `Kp G l (a, b) = ∫₀¹ ∂_l G(a + s b) ds - ∂_l G(0)` are smooth functions of `2 |ι|` variables
  vanishing at `0`, with `Kp G l (a, 0) = ∂_l G(a) - ∂_l G(0)`.
* `dCompV G u h = ∑_l (∂_l G(0) h_l + (∂_l G - ∂_l G(0))(u) h_l)` (`val_dCompV`:
  it represents `∑_l ∂_l G(u) h_l`).
* **`remainder_eq`**: `G ∘ (u + h) - G ∘ u - dCompV u h = ∑_l h_l (Kp_l(u, h) - Kp_l(u, 0))`, so
  the Lipschitz estimate of `compHV` for the `Kp_l` (in `2 |ι|` variables) and the product give
  **`norm_remainder_leV`**: `‖G ∘ (u + h) - G ∘ u - dCompV u h‖ ≤ C ‖h‖²` on balls.
* **`hasFDerivAt_compHV`**, **`contDiff_compHV`**: `u ↦ G ∘ u` is `C^∞`.
* `inclH_compHV`, `inclH_dCompV`: both commute with the inclusions `H^{k',δ'} → H^{k,δ}`;
  `contDiff_compHV_incl`: the level-wise form.
* **Coefficients depending on a point of the surface** (`compHVP`): for a fixed tuple
  `a : κ → H^{k,δ}` (in the applications the cut-off coordinates of the smooth centre `u`) and
  `G : (κ ⊕ ι → ℝ) → ℝ` smooth with `G 0 = 0`, the map `v ↦ G(a, v)` is `C^∞`
  (`contDiff_compHVP`), with derivative `h ↦ ∑_l ∂_{(2,l)} G(a, v) h_l`
  (`hasFDerivAt_compHVP`, `val_dCompHVP`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

open scoped ContDiff
open Set Filter Topology MeasureTheory Finset
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.NcAny

open GWMemoir.SobAlg GWMemoir.SobAlg.CompC1

/-! ## 1. Smooth dependence of an integral on a parameter -/

section Param

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- **`x ↦ ∫₀¹ f(x, s) ds` is `C^n`** for `f` smooth on `X × ℝ`. -/
theorem contDiff_integral01 : ∀ (n : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : X → ℝ → F}, ContDiff ℝ ∞ (Function.uncurry f) →
    ContDiff ℝ n (fun x => ∫ s in (0 : ℝ)..1, f x s)
  | 0, F, _, _, _, f, hf => by
    rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiff_zero]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf.continuous 0 1
  | n + 1, F, _, _, _, f, hf => by
    set F' : X → ℝ → X →L[ℝ] F := fun x s =>
      (fderiv ℝ (Function.uncurry f) (x, s)).comp (ContinuousLinearMap.inl ℝ X ℝ)
    have hF' : ContDiff ℝ ∞ (Function.uncurry F') := by
      have : Function.uncurry F' = fun p : X × ℝ =>
          (fderiv ℝ (Function.uncurry f) p).comp (ContinuousLinearMap.inl ℝ X ℝ) := by
        funext p; rfl
      rw [this]
      exact (hf.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const
    have hdf : ∀ x s, HasFDerivAt (fun x => f x s) (F' x s) x := by
      intro x s
      have h1 : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (x, s)) (x, s) :=
        (hf.differentiable (by simp) (x, s)).hasFDerivAt
      have h2 : HasFDerivAt (fun x : X => (x, s)) (ContinuousLinearMap.inl ℝ X ℝ) x :=
        hasFDerivAt_prodMk_left x s
      exact h1.comp x h2
    rw [Nat.cast_succ]
    refine contDiff_succ_iff_hasFDerivAt.2 ⟨fun x => ∫ s in (0 : ℝ)..1, F' x s,
      contDiff_integral01 n hF', fun x₀ => ?_⟩
    have hK : IsCompact (Metric.closedBall x₀ 1 ×ˢ Icc (0 : ℝ) 1) :=
      (isCompact_closedBall x₀ 1).prod isCompact_Icc
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hF'.continuous.continuousOn
    have hcs : ∀ x, Continuous (f x) := fun x =>
      hf.continuous.comp (continuous_const.prodMk continuous_id)
    have hcs' : ∀ x, Continuous (F' x) := fun x =>
      hF'.continuous.comp (continuous_const.prodMk continuous_id)
    refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (bound := fun _ => B) (Metric.ball_mem_nhds x₀ one_pos)
      (Eventually.of_forall fun x => (hcs x).aestronglyMeasurable)
      ((hcs x₀).intervalIntegrable 0 1) (hcs' x₀).aestronglyMeasurable
      (ae_of_all _ fun t ht x hx => ?_) intervalIntegrable_const
      (ae_of_all _ fun t _ x _ => hdf x t)
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      rw [uIoc_of_le zero_le_one] at ht
      exact ⟨ht.1.le, ht.2⟩
    exact hB (x, t) ⟨Metric.ball_subset_closedBall hx, ht'⟩

theorem contDiff_integral01_infty {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : X → ℝ → F} (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (fun x => ∫ s in (0 : ℝ)..1, f x s) :=
  contDiff_infty.2 fun n => contDiff_integral01 n hf

end Param

/-! ## 2. Hadamard's lemma -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Hadamard's lemma**: `G(a + b) - G(a) = ∑_l b_l ∫₀¹ ∂_l G(a + s b) ds`. -/
theorem hadamard {G : (ι → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) (a b : ι → ℝ) :
    G (a + b) - G a = ∑ l, b l * ∫ s in (0 : ℝ)..1, pG G l (a + s • b) := by
  have hdG := hG.differentiable (by simp)
  have hpc : ∀ l, Continuous fun s : ℝ => pG G l (a + s • b) := fun l =>
    (contDiff_pG hG l).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hder : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => G (a + s • b))
      (∑ l, b l * pG G l (a + s • b)) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => a + s • b) b s := by
      simpa using ((hasDerivAt_id s).smul_const b).const_add a
    have h2 := (hdG (a + s • b)).hasFDerivAt.comp_hasDerivAt s h1
    rw [fderiv_apply_eq_sum] at h2
    exact h2
  have hint : IntervalIntegrable (fun s : ℝ => ∑ l, b l * pG G l (a + s • b)) volume 0 1 :=
    (continuous_finsetSum _ fun l _ => continuous_const.mul (hpc l)).intervalIntegrable 0 1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
  simp only [one_smul, zero_smul, add_zero] at h
  rw [← h]
  have hs := intervalIntegral.integral_finset_sum (μ := volume) (a := 0) (b := 1)
    (s := Finset.univ) (f := fun l s => b l * pG G l (a + s • b))
    (fun l _ => (continuous_const.mul (hpc l)).intervalIntegrable 0 1)
  refine hs.trans ?_
  exact Finset.sum_congr rfl fun l _ => intervalIntegral.integral_const_mul _ _

/-- The coefficient `Kp G l (a, b) = ∫₀¹ ∂_l G(a + s b) ds - ∂_l G(0)`, as a function of the
`2 |ι|` variables `c = (a, b)`. -/
def Kp (G : (ι → ℝ) → ℝ) (l : ι) (c : ι ⊕ ι → ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..1, pG G l (fun m => c (Sum.inl m) + s * c (Sum.inr m))) - pG G l 0

lemma contDiff_Kp {G : (ι → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) (l : ι) : ContDiff ℝ ∞ (Kp G l) := by
  refine (contDiff_integral01_infty ?_).sub contDiff_const
  have hlin : ContDiff ℝ ∞ (fun p : (ι ⊕ ι → ℝ) × ℝ =>
      (fun m => p.1 (Sum.inl m) + p.2 * p.1 (Sum.inr m))) := by
    refine contDiff_pi.2 fun m => ?_
    exact ((contDiff_apply ℝ ℝ (Sum.inl m)).comp contDiff_fst).add
      (contDiff_snd.mul ((contDiff_apply ℝ ℝ (Sum.inr m)).comp contDiff_fst))
  exact (contDiff_pG hG l).comp hlin

lemma Kp_zero (G : (ι → ℝ) → ℝ) (l : ι) : Kp G l 0 = 0 := by
  simp only [Kp, Pi.zero_apply, mul_zero, add_zero, intervalIntegral.integral_const, sub_zero,
    one_smul]
  exact sub_self _

lemma Kp_elim_zero (G : (ι → ℝ) → ℝ) (l : ι) (a : ι → ℝ) :
    Kp G l (Sum.elim a 0) = shG G l a := by
  simp [Kp, shG]

/-- **Hadamard's lemma in the form used for the remainder**:
`G(a + b) - G(a) - ∑_l ∂_l G(a) b_l = ∑_l b_l (Kp_l(a, b) - Kp_l(a, 0))`. -/
theorem hadamard_remainder {G : (ι → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) (a b : ι → ℝ) :
    G (a + b) - G a - ∑ l, pG G l a * b l =
      ∑ l, b l * (Kp G l (Sum.elim a b) - Kp G l (Sum.elim a 0)) := by
  rw [hadamard hG a b, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Kp_elim_zero]
  simp only [Kp, shG, Sum.elim_inl, Sum.elim_inr]
  have e : (fun s : ℝ => pG G l (fun m => a m + s * b m)) = fun s => pG G l (a + s • b) := by
    funext s; congr 1
  rw [e]
  ring

/-! ## 3. The derivative -/

section Deriv

variable {δ : ℝ} {k : ℕ} (hk : 3 ≤ k) (hδ : 0 ≤ δ) {G : (ι → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G)

/-- `G_l ∘ u ∈ H^{k,δ}`, `G_l = ∂_l G - ∂_l G(0)`. -/
def dGV (l : ι) (u : ι → H k hδ) : H k hδ :=
  compHV hk hδ (contDiff_shG hG l) (shG_zero G l) u

/-- **The derivative** `dCompV G u h = ∑_l (∂_l G(0) h_l + G_l(u) h_l)`. -/
def dCompV (u : ι → H k hδ) : (ι → H k hδ) →L[ℝ] H k hδ :=
  ∑ l, (pG G l 0 • ContinuousLinearMap.proj l +
    (mulB hk hδ (dGV hk hδ hG l u)).comp (ContinuousLinearMap.proj l))

lemma dCompV_apply (u h : ι → H k hδ) :
    dCompV hk hδ hG u h = ∑ l, (pG G l 0 • h l + mulB hk hδ (dGV hk hδ hG l u) (h l)) := by
  simp only [dCompV, ContinuousLinearMap.sum_apply]
  rfl

lemma val_sumH {κ : Type} [Fintype κ] (w : κ → H k hδ) :
    (H.val (∑ m, w m) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => ∑ m, H.val (w m) x := by
  have e : H.val (∑ m, w m) = ∑ m, H.val (w m) := map_sum (valCLM k hδ) _ _
  rw [e]
  exact Lp.coeFn_fun_finsetSum Finset.univ fun m => H.val (w m)

/-- **`dCompV G u h` represents `∑_l ∂_l G(u) h_l`.** -/
lemma val_dCompV (u h : ι → H k hδ) :
    (H.val (dCompV hk hδ hG u h) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => ∑ l, pG G l (fun m => H.val (u m) x) * H.val (h l) x := by
  rw [dCompV_apply]
  have ht : ∀ l, (H.val (pG G l 0 • h l + mulB hk hδ (dGV hk hδ hG l u) (h l)) :
      ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => pG G l (fun m => H.val (u m) x) * H.val (h l) x := by
    intro l
    filter_upwards [val_add_ae (pG G l 0 • h l) (mulB hk hδ (dGV hk hδ hG l u) (h l)),
      val_smul_ae (pG G l 0) (h l), val_mulB hk hδ (dGV hk hδ hG l u) (h l),
      val_compHV hk hδ (contDiff_shG hG l) (shG_zero G l) u] with x h1 h2 h3 h4
    rw [h1, h2, h3]
    change pG G l 0 • H.val (h l) x +
      H.val (compHV hk hδ (contDiff_shG hG l) (shG_zero G l) u) x * H.val (h l) x = _
    rw [h4, smul_eq_mul, shG]; ring
  filter_upwards [val_sumH hδ fun l => pG G l 0 • h l + mulB hk hδ (dGV hk hδ hG l u) (h l),
    ae_all_iff.2 ht] with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun l _ => h2 l

/-- **The derivative is continuous in `u`**, in the operator norm. -/
theorem continuous_dCompV : Continuous (dCompV hk hδ hG (ι := ι)) := by
  refine continuous_finsetSum _ fun l _ => continuous_const.add ?_
  exact ((mulB hk hδ).continuous.comp
    (continuous_compHV hk hδ (contDiff_shG hG l) (shG_zero G l))).clm_comp continuous_const

variable (hG0 : G 0 = 0)

/-- The pair `(u, h)` as a tuple indexed by `ι ⊕ ι`. -/
lemma val_elim (u h : ι → H k hδ) (x : ℝ × ℝ) :
    (fun m => H.val (Sum.elim u h m) x) =
      Sum.elim (fun l => H.val (u l) x) (fun l => H.val (h l) x) := by
  funext m; cases m <;> rfl

include hG0 in
/-- **The remainder**: `G ∘ (u + h) - G ∘ u - dCompV u h = ∑_l h_l (Kp_l(u, h) - Kp_l(u, 0))`. -/
theorem remainder_eq (u h : ι → H k hδ) :
    compHV hk hδ hG hG0 (u + h) - compHV hk hδ hG hG0 u - dCompV hk hδ hG u h =
      ∑ l, mulB hk hδ (h l) (compHV hk hδ (contDiff_Kp hG l) (Kp_zero G l) (Sum.elim u h) -
        compHV hk hδ (contDiff_Kp hG l) (Kp_zero G l) (Sum.elim u 0)) := by
  apply valCLM_injective
  refine Lp.ext ?_
  change (H.val (compHV hk hδ hG hG0 (u + h) - compHV hk hδ hG hG0 u - dCompV hk hδ hG u h) :
    ℝ × ℝ → ℝ) =ᵐ[cyl] H.val (∑ l, mulB hk hδ (h l) (compHV hk hδ (contDiff_Kp hG l)
      (Kp_zero G l) (Sum.elim u h) - compHV hk hδ (contDiff_Kp hG l) (Kp_zero G l)
        (Sum.elim u 0)))
  have hK : ∀ l, (H.val (mulB hk hδ (h l) (compHV hk hδ (contDiff_Kp hG l) (Kp_zero G l)
      (Sum.elim u h) - compHV hk hδ (contDiff_Kp hG l) (Kp_zero G l) (Sum.elim u 0))) :
        ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => H.val (h l) x *
          (Kp G l (Sum.elim (fun m => H.val (u m) x) fun m => H.val (h m) x) -
            Kp G l (Sum.elim (fun m => H.val (u m) x) 0)) := by
    intro l
    filter_upwards [val_mulB hk hδ (h l) (compHV hk hδ (contDiff_Kp hG l) (Kp_zero G l)
        (Sum.elim u h) - compHV hk hδ (contDiff_Kp hG l) (Kp_zero G l) (Sum.elim u 0)),
      val_sub_ae (compHV hk hδ (contDiff_Kp hG l) (Kp_zero G l) (Sum.elim u h))
        (compHV hk hδ (contDiff_Kp hG l) (Kp_zero G l) (Sum.elim u 0)),
      val_compHV hk hδ (contDiff_Kp hG l) (Kp_zero G l) (Sum.elim u h),
      val_compHV hk hδ (contDiff_Kp hG l) (Kp_zero G l) (Sum.elim u 0),
      val_zero_ae (k := k) (hd := hδ)] with x h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, val_elim, val_elim]
    congr 3
    funext m
    cases m with
    | inl => rfl
    | inr l => exact h5
  filter_upwards [val_sub_ae (compHV hk hδ hG hG0 (u + h) - compHV hk hδ hG hG0 u)
      (dCompV hk hδ hG u h),
    val_sub_ae (compHV hk hδ hG hG0 (u + h)) (compHV hk hδ hG hG0 u),
    val_compHV hk hδ hG hG0 (u + h), val_compHV hk hδ hG hG0 u,
    ae_all_iff.2 fun l => val_add_ae (u l) (h l), val_dCompV hk hδ hG u h,
    val_sumH hδ fun l => mulB hk hδ (h l) (compHV hk hδ (contDiff_Kp hG l) (Kp_zero G l)
      (Sum.elim u h) - compHV hk hδ (contDiff_Kp hG l) (Kp_zero G l) (Sum.elim u 0)),
    ae_all_iff.2 hK] with x h1 h2 h3 h4 h5 h6 h7 h8
  rw [h1, h2, h3, h4, h6, h7]
  have e : (fun l => H.val ((u + h) l) x) =
      (fun l => H.val (u l) x) + fun l => H.val (h l) x := by
    funext l; exact h5 l
  rw [e, hadamard_remainder hG]
  exact Finset.sum_congr rfl fun l _ => (h8 l).symm

lemma norm_elim_le {X : Type} [NormedAddCommGroup X] (u h : ι → X) :
    ‖(Sum.elim u h : ι ⊕ ι → X)‖ ≤ ‖u‖ + ‖h‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun m => ?_
  cases m with
  | inl l => exact (norm_le_pi_norm u l).trans (le_add_of_nonneg_right (norm_nonneg h))
  | inr l => exact (norm_le_pi_norm h l).trans (le_add_of_nonneg_left (norm_nonneg u))

lemma elim_sub_elim {X : Type} [NormedAddCommGroup X] (u h : ι → X) :
    (Sum.elim u h : ι ⊕ ι → X) - Sum.elim u (0 : ι → X) = Sum.elim (0 : ι → X) h := by
  funext m; cases m <;> simp

include hG0 in
/-- **The quadratic remainder estimate**: for every `R` there is `C` with
`‖G ∘ (u + h) - G ∘ u - dCompV u h‖ ≤ C ‖h‖²` for `‖u‖, ‖h‖ ≤ R`. -/
theorem norm_remainder_leV (R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ u h : ι → H k hδ, ‖u‖ ≤ R → ‖h‖ ≤ R →
    ‖compHV hk hδ hG hG0 (u + h) - compHV hk hδ hG hG0 u - dCompV hk hδ hG u h‖ ≤
      C * ‖h‖ ^ 2 := by
  choose L hL0 hL using fun l =>
    lipschitz_compHV hk hδ (contDiff_Kp hG l) (Kp_zero G l) (2 * R)
  refine ⟨∑ l, Cm k δ * L l, Finset.sum_nonneg fun l _ =>
    mul_nonneg (Cm_nonneg k δ) (hL0 l), fun u h hu hh => ?_⟩
  rw [remainder_eq hk hδ hG hG0]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ => ?_
  have hR : 0 ≤ R := (norm_nonneg _).trans hu
  have h1 : ‖(Sum.elim u h : ι ⊕ ι → H k hδ)‖ ≤ 2 * R :=
    (norm_elim_le u h).trans (by linarith)
  have h2 : ‖(Sum.elim u 0 : ι ⊕ ι → H k hδ)‖ ≤ 2 * R :=
    (norm_elim_le u 0).trans (by rw [norm_zero]; linarith)
  have h3 := hL l _ _ h1 h2
  rw [elim_sub_elim] at h3
  have h4 : ‖(Sum.elim 0 h : ι ⊕ ι → H k hδ)‖ ≤ ‖h‖ := by
    refine (norm_elim_le 0 h).trans ?_
    rw [norm_zero, zero_add]
  refine (norm_mulB_le hk hδ _ _).trans ?_
  have h5 := norm_le_pi_norm h l
  have hC := Cm_nonneg k δ
  have h6 := h3.trans (mul_le_mul_of_nonneg_left h4 (hL0 l))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h5 hC) h6 (norm_nonneg _)
    (mul_nonneg hC (norm_nonneg _))).trans (le_of_eq ?_)
  ring

include hG0 in
/-- **`u ↦ G ∘ u` is Fréchet differentiable on `(H^{k,δ})^ι`** (`k ≥ 3`), with derivative
`h ↦ ∑_l ∂_l G(u) h_l`. -/
theorem hasFDerivAt_compHV (u : ι → H k hδ) :
    HasFDerivAt (compHV hk hδ hG hG0) (dCompV hk hδ hG u) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨C, hC0, hC⟩ := norm_remainder_leV hk hδ hG hG0 (max ‖u‖ 1)
  have hball : Metric.ball (0 : ι → H k hδ) (min 1 (c / (C + 1))) ∈ 𝓝 (0 : ι → H k hδ) :=
    Metric.ball_mem_nhds _ (by positivity)
  filter_upwards [hball] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh1 : ‖h‖ ≤ max ‖u‖ 1 := (lt_of_lt_of_le hh (min_le_left _ _)).le.trans (le_max_right _ _)
  have hh2 : ‖h‖ ≤ c / (C + 1) := (lt_of_lt_of_le hh (min_le_right _ _)).le
  refine (hC u h (le_max_left _ _) hh1).trans ?_
  have hCh : C * ‖h‖ ≤ c := by
    calc C * ‖h‖ ≤ C * (c / (C + 1)) := mul_le_mul_of_nonneg_left hh2 hC0
      _ ≤ c := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  calc C * ‖h‖ ^ 2 = (C * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hCh (norm_nonneg h)

include hG0 in
theorem differentiable_compHV : Differentiable ℝ (compHV hk hδ hG hG0 (ι := ι)) := fun u =>
  (hasFDerivAt_compHV hk hδ hG hG0 u).differentiableAt

include hG0 in
theorem fderiv_compHV : fderiv ℝ (compHV hk hδ hG hG0 (ι := ι)) = dCompV hk hδ hG :=
  funext fun u => (hasFDerivAt_compHV hk hδ hG hG0 u).fderiv

end Deriv

/-! ## 4. `C^∞` -/

section Smooth

variable {δ : ℝ} {k : ℕ} (hk : 3 ≤ k) (hδ : 0 ≤ δ)

theorem contDiff_compHV_nat : ∀ n : ℕ, ∀ {G : (ι → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G)
    (hG0 : G 0 = 0), ContDiff ℝ n (compHV hk hδ hG hG0 (ι := ι))
  | 0, G, hG, hG0 => contDiff_zero.2 (continuous_compHV hk hδ hG hG0)
  | n + 1, G, hG, hG0 => by
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨differentiable_compHV hk hδ hG hG0, by simp, ?_⟩
    rw [fderiv_compHV]
    have e : dCompV hk hδ hG (ι := ι) = fun u => ∑ l, (pG G l 0 • ContinuousLinearMap.proj l +
        (mulB hk hδ (dGV hk hδ hG l u)).comp (ContinuousLinearMap.proj l)) := rfl
    rw [e]
    exact ContDiff.sum fun l _ => contDiff_const.add (((mulB hk hδ).contDiff.comp
      (contDiff_compHV_nat n (contDiff_shG hG l) (shG_zero G l))).clm_comp contDiff_const)

/-- **`u ↦ G ∘ u` is `C^∞` on `(H^{k,δ}(ℝ × S¹))^ι`**, `k ≥ 3`, `δ ≥ 0`, for `G` smooth of
several variables with `G 0 = 0`. -/
theorem contDiff_compHV {G : (ι → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) (hG0 : G 0 = 0) :
    ContDiff ℝ ∞ (compHV hk hδ hG hG0 (ι := ι)) :=
  contDiff_infty.2 fun n => contDiff_compHV_nat hk hδ n hG hG0

/-- The derivative `u ↦ dCompV G u` is `C^∞` as well. -/
theorem contDiff_dCompV {G : (ι → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (dCompV hk hδ hG (ι := ι)) := by
  have e : dCompV hk hδ hG (ι := ι) = fun u => ∑ l, (pG G l 0 • ContinuousLinearMap.proj l +
      (mulB hk hδ (dGV hk hδ hG l u)).comp (ContinuousLinearMap.proj l)) := rfl
  rw [e]
  exact ContDiff.sum fun l _ => contDiff_const.add (((mulB hk hδ).contDiff.comp
    (contDiff_compHV hk hδ (contDiff_shG hG l) (shG_zero G l))).clm_comp contDiff_const)

end Smooth

/-! ## 5. Compatibility with the inclusions -/

section Levels

variable {δ δ' : ℝ} {k k' : ℕ} (hk : 3 ≤ k) (hk' : 3 ≤ k') (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ')
  (hkk : k ≤ k') (hδδ : δ ≤ δ') {G : (ι → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) (hG0 : G 0 = 0)

/-- `G ∘ ·` commutes with the inclusions. -/
theorem inclH_compHV (u : ι → H k' hδ') :
    inclH hδ hδ' hkk hδδ (compHV hk' hδ' hG hG0 u) =
      compHV hk hδ hG hG0 (fun l => inclH hδ hδ' hkk hδδ (u l)) :=
  eq_compHV hk hδ hG hG0 (by rw [val_inclH]; exact val_compHV hk' hδ' hG hG0 u)

/-- The derivatives commute with the inclusions. -/
theorem inclH_dCompV (u h : ι → H k' hδ') :
    inclH hδ hδ' hkk hδδ (dCompV hk' hδ' hG u h) =
      dCompV hk hδ hG (fun l => inclH hδ hδ' hkk hδδ (u l))
        (fun l => inclH hδ hδ' hkk hδδ (h l)) := by
  apply valCLM_injective
  refine Lp.ext ?_
  change (H.val (inclH hδ hδ' hkk hδδ (dCompV hk' hδ' hG u h)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
    H.val (dCompV hk hδ hG (fun l => inclH hδ hδ' hkk hδδ (u l))
      (fun l => inclH hδ hδ' hkk hδδ (h l)))
  rw [val_inclH]
  filter_upwards [val_dCompV hk' hδ' hG u h,
    val_dCompV hk hδ hG (fun l => inclH hδ hδ' hkk hδδ (u l))
      (fun l => inclH hδ hδ' hkk hδδ (h l))] with x h1 h2
  rw [h1, h2]
  rfl

/-- The map from level `(k', δ')` into level `(k, δ)` is `C^∞`. -/
theorem contDiff_compHV_incl :
    ContDiff ℝ ∞ (fun v : ι → H k' hδ' =>
      compHV hk hδ hG hG0 (fun l => inclH hδ hδ' hkk hδδ (v l))) :=
  (contDiff_compHV hk hδ hG hG0).comp
    (contDiff_pi.2 fun l => (inclH hδ hδ' hkk hδδ).contDiff.comp (contDiff_apply ℝ _ l))

end Levels

/-! ## 6. Coefficients depending on a point of the surface -/

section Point

variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {δ : ℝ} {k : ℕ} (hk : 3 ≤ k) (hδ : 0 ≤ δ) {G : (κ ⊕ ι → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G)
  (hG0 : G 0 = 0) (a : κ → H k hδ)

/-- The tuple `(0, h)`, linear in `h`. -/
def inrL {k : ℕ} {δ : ℝ} {hδ : 0 ≤ δ} : (ι → H k hδ) →L[ℝ] (κ ⊕ ι → H k hδ) :=
  ContinuousLinearMap.pi fun m => match m with
    | Sum.inl _ => 0
    | Sum.inr l => ContinuousLinearMap.proj l

lemma inrL_apply (h : ι → H k hδ) : inrL (κ := κ) h = Sum.elim (0 : κ → H k hδ) h := by
  funext m; cases m <;> rfl

lemma elim_eq_add (v : ι → H k hδ) :
    (Sum.elim a v : κ ⊕ ι → H k hδ) = Sum.elim a (0 : ι → H k hδ) + inrL v := by
  rw [inrL_apply]; funext m; cases m <;> simp

/-- **`v ↦ G(a, v)`**: the composition with a coefficient depending on the point through the fixed
tuple `a`. -/
def compHVP (v : ι → H k hδ) : H k hδ := compHV hk hδ hG hG0 (Sum.elim a v)

/-- **`compHVP` represents `x ↦ G(a(x), v(x))`.** -/
lemma val_compHVP (v : ι → H k hδ) :
    (H.val (compHVP hk hδ hG hG0 a v) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      G (Sum.elim (fun m => H.val (a m) x) fun l => H.val (v l) x) := by
  filter_upwards [val_compHV hk hδ hG hG0 (Sum.elim a v)] with x h1
  have e : (fun m => H.val (Sum.elim a v m) x) =
      Sum.elim (fun m => H.val (a m) x) fun l => H.val (v l) x := by
    funext m; cases m <;> rfl
  rw [compHVP, h1, e]

/-- **`v ↦ G(a, v)` is `C^∞`.** -/
theorem contDiff_compHVP : ContDiff ℝ ∞ (compHVP hk hδ hG hG0 a (ι := ι)) := by
  have e : compHVP hk hδ hG hG0 a (ι := ι) = fun v => compHV hk hδ hG hG0
      (Sum.elim a (0 : ι → H k hδ) + inrL v) := funext fun v => by rw [compHVP, elim_eq_add]
  rw [e]
  exact (contDiff_compHV hk hδ hG hG0).comp (contDiff_const.add
    (inrL : (ι → H k hδ) →L[ℝ] (κ ⊕ ι → H k hδ)).contDiff)

/-- The derivative of `v ↦ G(a, v)`. -/
def dCompHVP (v : ι → H k hδ) : (ι → H k hδ) →L[ℝ] H k hδ :=
  (dCompV hk hδ hG (Sum.elim a v)).comp inrL

theorem hasFDerivAt_compHVP (v : ι → H k hδ) :
    HasFDerivAt (compHVP hk hδ hG hG0 a) (dCompHVP hk hδ hG a v) v := by
  have e : compHVP hk hδ hG hG0 a (ι := ι) = fun v => compHV hk hδ hG hG0
      (Sum.elim a (0 : ι → H k hδ) + inrL v) := funext fun v => by rw [compHVP, elim_eq_add]
  rw [e]
  have h1 : HasFDerivAt (fun v : ι → H k hδ => Sum.elim a (0 : ι → H k hδ) + inrL v) inrL v :=
    inrL.hasFDerivAt.const_add _
  have h2 : HasFDerivAt (compHV hk hδ hG hG0) (dCompV hk hδ hG (Sum.elim a v))
      (Sum.elim a (0 : ι → H k hδ) + inrL v) := by
    rw [← elim_eq_add hδ a v]; exact hasFDerivAt_compHV hk hδ hG hG0 _
  exact h2.comp v h1

/-- **The derivative represents `x ↦ ∑_l ∂_{(2,l)} G(a(x), v(x)) h_l(x)`.** -/
lemma val_dCompHVP (v h : ι → H k hδ) :
    (H.val (dCompHVP hk hδ hG a v h) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      ∑ l, pG G (Sum.inr l) (Sum.elim (fun m => H.val (a m) x) fun l => H.val (v l) x) *
        H.val (h l) x := by
  filter_upwards [val_dCompV hk hδ hG (Sum.elim a v) (inrL h), val_zero_ae (k := k) (hd := hδ)]
    with x h1 h0
  change H.val (dCompV hk hδ hG (Sum.elim a v) (inrL h)) x = _
  rw [h1, Fintype.sum_sum_type, inrL_apply]
  have e : (fun m => H.val (Sum.elim a v m) x) =
      Sum.elim (fun m => H.val (a m) x) fun l => H.val (v l) x := by
    funext m; cases m <;> rfl
  rw [e]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have z : ∀ m : κ, H.val ((0 : κ → H k hδ) m) x = 0 := fun m => h0
  simp only [z, mul_zero, Finset.sum_const_zero, zero_add]

end Point

end GWMemoir.NcAny
