import GWMemoir.General.TransitionLaurent
import GWMemoir.General.HolomorphicCylinders
import GWMemoir.General.GluingConstantSmooth
import GWMemoir.P1NN54
import GWMemoir.Comp51NF

/-!
# The normal form of the maps in the necks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 and Appendix 5.1, Theorem 5.1,
(5.4), (5.14).  In the coordinates `(s, t)`, `z = e^{-2π(s + it)}`, of a neck the maps
`z ↦ z exp(A(w) + U(w, z, c/z))` with smooth `A`, `U`, `U(w, 0, 0) = 0`, `c = c(a(w))`, are of the form
`(s, t) + d(w) + r(w, (s, t))` with the hypotheses of Theorem 5.1 on `d` and `r`, on the part
`S ≤ s ≤ R/2 + Δ` of the neck.

## Main results

* `StripDec K f`: all derivatives of `f(w, (s, t))` are bounded by `C e^{-|s|}` for `w ∈ K`.
* `normalForm_of_stripDec`: the hypotheses of Theorem 5.1 for `r = R(w, u(w, (s, t)))`.
* `cutZ`, `cutXi`: the cut exponentials `e^{-2π(s + it)}` and `c(a) e^{2π(s + it)}`.
* **`exists_normalForm`**: the normal form.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric
open scoped ContDiff Real
open GWMemoir.Neck (glLength glTwist expProfile)
open GWMemoir.Neck.Trans257
open GWMemoir.Comp51
open GWMemoir.Reparam255 (rp255_contDiff_slice)

noncomputable section

namespace GWMemoir.General

section StripDec

variable {P P' : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P'] [NormedSpace ℝ P']
  {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']

private lemma leInf (n : ℕ) : ((n : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  WithTop.coe_le_coe.2 le_top

private lemma norm_inl_le' : ‖ContinuousLinearMap.inl ℝ P (ℝ × ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp [Prod.norm_def]

private lemma norm_inr_le' {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ‖ContinuousLinearMap.inr ℝ P E‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [ContinuousLinearMap.inr_apply, Prod.norm_mk, norm_zero, one_mul]; exact max_le (norm_nonneg _) le_rfl

private lemma clm_bound {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : E →L[ℝ] F) {i : ℕ} (hi : 1 ≤ i) : ∃ C', ∀ z, ‖iteratedFDeriv ℝ i L z‖ ≤ C' := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact ⟨‖L‖, fun z => by rw [zero_add, norm_iteratedFDeriv_one, L.fderiv]⟩
  · refine ⟨0, fun z => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ L = fun _ => L from funext fun z => L.fderiv,
      iteratedFDeriv_const_of_ne hj.ne']; simp

/-- **All derivatives of `f` decay exponentially** in the strip direction, uniformly for `w ∈ K`. -/
def StripDec (K : Set P) (f : P × (ℝ × ℝ) → V) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ n : ℕ, ∃ C, 0 ≤ C ∧ ∀ w ∈ K, ∀ x : ℝ × ℝ,
    ‖iteratedFDeriv ℝ n f (w, x)‖ ≤ C * Real.exp (-|x.1|)

variable {K : Set P} {f : P × (ℝ × ℝ) → V}

lemma StripDec.upTo (h : StripDec K f) (n : ℕ) : ∃ C, 0 ≤ C ∧ ∀ i ≤ n, ∀ w ∈ K, ∀ x : ℝ × ℝ,
    ‖iteratedFDeriv ℝ i f (w, x)‖ ≤ C * Real.exp (-|x.1|) := by
  choose C h0 hC using h.2
  refine ⟨∑ i ∈ Finset.range (n + 1), C i, Finset.sum_nonneg fun i _ => h0 i, fun i hi w hw x => ?_⟩
  refine (hC i w hw x).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  exact Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))

lemma StripDec.mono {K' : Set P} (h : StripDec K f) (hK : K' ⊆ K) : StripDec K' f :=
  ⟨h.1, fun n => let ⟨C, h0, hC⟩ := h.2 n; ⟨C, h0, fun w hw => hC w (hK hw)⟩⟩

lemma StripDec.prodMk {g : P × (ℝ × ℝ) → V'} (hf : StripDec K f) (hg : StripDec K g) :
    StripDec K fun z => (f z, g z) := by
  refine ⟨hf.1.prodMk hg.1, fun n => ?_⟩
  obtain ⟨C, h0, hC⟩ := hf.2 n
  obtain ⟨C', h0', hC'⟩ := hg.2 n
  refine ⟨max C C', h0.trans (le_max_left _ _), fun w hw x => ?_⟩
  rw [iteratedFDeriv_prodMk (hf.1.contDiffAt.of_le (leInf n)) (hg.1.contDiffAt.of_le (leInf n)) le_rfl]
  refine (ContinuousMultilinearMap.opNorm_prod _ _).le.trans (max_le ?_ ?_)
  · exact (hC w hw x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · exact (hC' w hw x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

lemma StripDec.const_smul (h : StripDec K f) (c : ℝ) : StripDec K fun z => c • f z := by
  refine ⟨h.1.const_smul c, fun n => ?_⟩
  obtain ⟨C, h0, hC⟩ := h.2 n
  refine ⟨|c| * C, by positivity, fun w hw x => ?_⟩
  rw [iteratedFDeriv_const_smul_apply' (h.1.contDiffAt.of_le (leInf n)), norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC w hw x) (abs_nonneg _)

/-- The derivative in `(s, t)` is bounded by the full derivative. -/
lemma norm_fderiv_slice_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : P × E → V} (hf : ContDiff ℝ ∞ f) (w : P) (x : E) :
    ‖fderiv ℝ (fun y => f (w, y)) x‖ ≤ ‖fderiv ℝ f (w, x)‖ := by
  have h1 : HasFDerivAt f (fderiv ℝ f (w, x)) (w, x) := ((hf.differentiable (by simp)) _).hasFDerivAt
  have h2 : HasFDerivAt (fun y => f (w, y)) ((fderiv ℝ f (w, x)).comp (ContinuousLinearMap.inr ℝ P E)) x :=
    h1.comp x (hasFDerivAt_prodMk_right w x)
  rw [h2.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_inr_le')

/-- A family which vanishes for `w = w₀` is small near `w₀`, together with its derivative in `(s, t)`. -/
theorem StripDec.small (h : StripDec K f) (hK : Convex ℝ K) {w₀ : P} (hw₀ : w₀ ∈ K) (h0 : ∀ x, f (w₀, x) = 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ ρ > 0, ∀ w ∈ K, ‖w - w₀‖ ≤ ρ → ∀ x,
      ‖f (w, x)‖ ≤ ε ∧ ‖fderiv ℝ (fun y => f (w, y)) x‖ ≤ ε := by
  obtain ⟨C, hC0, hC⟩ := h.upTo 2
  have hd : Differentiable ℝ f := h.1.differentiable (by simp)
  have hd' : Differentiable ℝ (fderiv ℝ f) := (h.1.fderiv_right (m := ∞) le_rfl).differentiable (by simp)
  have hb : ∀ i ≤ 2, ∀ w ∈ K, ∀ x : ℝ × ℝ, ‖iteratedFDeriv ℝ i f (w, x)‖ ≤ C := fun i hi w hw x =>
    (hC i hi w hw x).trans (mul_le_of_le_one_right hC0 (Real.exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg _))))
  have h1 : ∀ w ∈ K, ∀ x, ‖f (w, x) - f (w₀, x)‖ ≤ C * ‖w - w₀‖ := fun w hw x =>
    hK.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun w => f (w, x))
      (f' := fun w => (fderiv ℝ f (w, x)).comp (ContinuousLinearMap.inl ℝ P (ℝ × ℝ)))
      (fun y _ => ((hd (y, x)).hasFDerivAt.comp y (hasFDerivAt_prodMk_left y x)).hasFDerivWithinAt)
      (fun y hy => (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (norm_inl_le')).trans
          (by rw [← norm_iteratedFDeriv_one]; exact hb 1 (by norm_num) y hy x))) hw₀ hw
  have h2 : ∀ w ∈ K, ∀ x, ‖fderiv ℝ f (w, x) - fderiv ℝ f (w₀, x)‖ ≤ C * ‖w - w₀‖ := fun w hw x =>
    hK.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun w => fderiv ℝ f (w, x))
      (f' := fun w => (fderiv ℝ (fderiv ℝ f) (w, x)).comp (ContinuousLinearMap.inl ℝ P (ℝ × ℝ)))
      (fun y _ => ((hd' (y, x)).hasFDerivAt.comp y (hasFDerivAt_prodMk_left y x)).hasFDerivWithinAt)
      (fun y hy => (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (norm_inl_le')).trans (by
          have e : ‖fderiv ℝ (fderiv ℝ f) (y, x)‖ = ‖iteratedFDeriv ℝ 2 f (y, x)‖ := by
            rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
          rw [e]; exact hb 2 le_rfl y hy x))) hw₀ hw
  refine ⟨ε / (C + 1), by positivity, fun w hw hwρ x => ?_⟩
  have h3 : C * ‖w - w₀‖ ≤ ε := by
    calc C * ‖w - w₀‖ ≤ (C + 1) * (ε / (C + 1)) :=
          mul_le_mul (by linarith) hwρ (norm_nonneg _) (by linarith)
      _ = ε := by field_simp
  refine ⟨by simpa [h0 x] using (h1 w hw x).trans h3, ?_⟩
  have a1 : ∀ v, HasFDerivAt (fun y => f (v, y)) ((fderiv ℝ f (v, x)).comp (ContinuousLinearMap.inr ℝ P (ℝ × ℝ))) x :=
    fun v => (hd (v, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right v x)
  have a2 : (fderiv ℝ f (w₀, x)).comp (ContinuousLinearMap.inr ℝ P (ℝ × ℝ)) = 0 := by
    rw [← (a1 w₀).fderiv, show (fun y => f (w₀, y)) = fun _ => 0 from funext h0]; simp
  have a3 : fderiv ℝ (fun y => f (w, y)) x =
      (fderiv ℝ f (w, x) - fderiv ℝ f (w₀, x)).comp (ContinuousLinearMap.inr ℝ P (ℝ × ℝ)) := by
    rw [(a1 w).fderiv, ContinuousLinearMap.sub_comp, a2, sub_zero]
  rw [a3]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (norm_inr_le')).trans ((h2 w hw x).trans h3))

/-- The composition with a smooth map of the parameters, for functions on the half-cylinder which vanish for
small `Re z`. -/
theorem StripDec.of_dec {S : Set P'} {f : P' × ℂ → ℂ} (hf : p1ncLfDec S 1 f)
    (hz : ∀ p (z : ℂ), z.re ≤ 1 / 4 → f (p, z) = 0) (hK : IsCompact K) {g : P → P'} (hg : ContDiff ℝ ∞ g)
    (hgK : MapsTo g K S) : StripDec K fun q : P × (ℝ × ℝ) => f (g q.1, ptL q.2) := by
  set G : P × (ℝ × ℝ) → P' × ℂ := fun q => (g q.1, ptL q.2) with hG
  have hGs : ContDiff ℝ ∞ G := (hg.comp contDiff_fst).prodMk (ptL.contDiff.comp contDiff_snd)
  refine ⟨hf.1.comp hGs, fun n => ?_⟩
  -- the derivatives of `G`
  have hGb : ∀ i, 1 ≤ i → ∃ D, 0 ≤ D ∧ ∀ w ∈ K, ∀ x, ‖iteratedFDeriv ℝ i G (w, x)‖ ≤ D := fun i hi => by
    -- `G(w, x) = G(w, 0) + L(w, x)` with a linear map `L`
    set L : P × (ℝ × ℝ) →L[ℝ] P' × ℂ :=
      (0 : P × (ℝ × ℝ) →L[ℝ] P').prod (ptL.comp (ContinuousLinearMap.snd ℝ P (ℝ × ℝ))) with hL
    set G₁ : P → P' × ℂ := fun w => (g w, 0) with hG₁
    have hG₁s : ContDiff ℝ ∞ G₁ := hg.prodMk contDiff_const
    have e : G = (G₁ ∘ ContinuousLinearMap.fst ℝ P (ℝ × ℝ)) + L := by
      funext q; apply Prod.ext
      · simp [hG, hG₁, hL]
      · simp [hG, hG₁, hL]
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
      (hG₁s.continuous_iteratedFDeriv (leInf i)).continuousOn
    obtain ⟨C', hC'⟩ := clm_bound L hi
    refine ⟨max C 0 + max C' 0, by positivity, fun w hw x => ?_⟩
    rw [e, iteratedFDeriv_add_apply ((hG₁s.comp (ContinuousLinearMap.contDiff _)).contDiffAt.of_le (leInf i))
      (L.contDiff.contDiffAt)]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((hC' _).trans (le_max_left _ _)))
    exact (glw257_comp_clm_le hG₁s _ (ContinuousLinearMap.norm_fst_le ℝ P (ℝ × ℝ)) _ i).trans
      ((hC w hw).trans (le_max_left _ _))
  have hD : ∃ D, 1 ≤ D ∧ ∀ i, 1 ≤ i → i ≤ n → ∀ w ∈ K, ∀ x, ‖iteratedFDeriv ℝ i G (w, x)‖ ≤ D := by
    choose! D hD0 hD using hGb
    refine ⟨1 + ∑ i ∈ Finset.range (n + 1), |D i|, le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _),
      fun i h1 h2 w hw x => ?_⟩
    have h3 := Finset.single_le_sum (f := fun i => |D i|) (fun i _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le h2))
    have h4 := hD i h1 w hw x
    have h5 := le_abs_self (D i)
    linarith
  obtain ⟨D, hD1, hD⟩ := hD
  obtain ⟨C, hC0, hC⟩ := p1nc_lf_dec_unif hf n
  refine ⟨n.factorial * C * D ^ n, by positivity, fun w hw x => ?_⟩
  have hre : (ptL x).re = x.1 := by rw [ptL_apply]; rfl
  by_cases hx : 0 ≤ x.1
  · have h1 := norm_iteratedFDeriv_comp_le hf.1 hGs (leInf n) (w, x) (C := C * Real.exp (-x.1)) (D := D)
      (fun i hi => by
        have := hC (g w) (hgK hw) (ptL x) (by rw [hre]; exact hx) i hi
        rwa [hre, one_mul] at this)
      (fun i h1 h2 => (hD i h1 h2 w hw x).trans (le_self_pow₀ hD1 (by omega)))
    rw [abs_of_nonneg hx]
    refine h1.trans (le_of_eq ?_); ring
  · have h1 : (f ∘ G) =ᶠ[𝓝 (w, x)] fun _ => 0 := by
      have : ∀ᶠ q : P × (ℝ × ℝ) in 𝓝 (w, x), q.2.1 < 0 :=
        (continuous_fst.comp continuous_snd).continuousAt.eventually (gt_mem_nhds (not_le.1 hx))
      filter_upwards [this] with q hq
      exact hz _ _ (by rw [ptL_apply]; change q.2.1 ≤ _; linarith)
    have h2 := (h1.iteratedFDeriv ℝ n).self_of_nhds
    change ‖iteratedFDeriv ℝ n (f ∘ G) (w, x)‖ ≤ _
    rw [h2]
    have : iteratedFDeriv ℝ n (fun _ : P × (ℝ × ℝ) => (0 : ℂ)) (w, x) = 0 := by
      rw [iteratedFDeriv_fun_zero]; rfl
    rw [this, norm_zero]; positivity

/-! ## 2. The hypotheses of Theorem 5.1 -/

private lemma shift_int {r : ℝ × ℝ → V} (h : ∀ s t, r (s, t + 1) = r (s, t)) (x : ℝ × ℝ) (k : ℤ) :
    r (x + (0, (k : ℝ))) = r x := by
  have h1 : Function.Periodic (fun t => r (x.1, t)) 1 := fun t => h x.1 t
  have := h1.int_mul k x.2
  rw [mul_one] at this
  rw [show x + (0, (k : ℝ)) = (x.1, x.2 + k) by apply Prod.ext <;> simp]
  exact this

/-- **The hypotheses of Theorem 5.1** on `r(w, x) = R(w, u(w, x))` for a family `u` with exponential decay and
small derivative. -/
theorem normalForm_of_stripDec [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] {w₀ : P} {δ : ℝ}
    {u : P × (ℝ × ℝ) → V} (hu : StripDec (closedBall w₀ δ) u) (hper : ∀ w s t, u (w, (s, t + 1)) = u (w, (s, t)))
    {R : P × V → ℝ × ℝ} (hR : ContDiff ℝ ∞ R) {L ε : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ w ∈ closedBall w₀ δ, ∀ v, ‖v‖ ≤ 1 → ‖fderiv ℝ (fun v => R (w, v)) v‖ ≤ L) (hε : L * ε ≤ 1 / 2)
    (hu1 : ∀ w ∈ closedBall w₀ δ, ∀ x, ‖u (w, x)‖ ≤ 1)
    (hu2 : ∀ w ∈ closedBall w₀ δ, ∀ x, ‖fderiv ℝ (fun y => u (w, y)) x‖ ≤ ε)
    {d : P → ℝ × ℝ} (hd : ContDiff ℝ ∞ d) :
    c51_NormalForm (ball w₀ δ) d fun z : P × (ℝ × ℝ) => R (z.1, u z) := by
  have hG : ContDiff ℝ ∞ fun z : P × (ℝ × ℝ) => (z.1, u z) := contDiff_fst.prodMk hu.1
  have hr : ContDiff ℝ ∞ fun z : P × (ℝ × ℝ) => R (z.1, u z) := hR.comp hG
  have hB : ball w₀ δ ⊆ closedBall w₀ δ := ball_subset_closedBall
  have hus : ∀ w, Differentiable ℝ fun y => u (w, y) := fun w =>
    (hu.1.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hRs : ∀ w, Differentiable ℝ fun v => R (w, v) := fun w =>
    (hR.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hrs : ∀ w, Differentiable ℝ fun y => R (w, u (w, y)) := fun w => (hRs w).comp (hus w)
  have key : ∀ w ∈ closedBall w₀ δ, ∀ x, ‖fderiv ℝ (fun y => R (w, u (w, y))) x‖ ≤
      L * ‖fderiv ℝ (fun y => u (w, y)) x‖ := fun w hw x => by
    have h1 := ((hRs w) (u (w, x))).hasFDerivAt.comp x ((hus w) x).hasFDerivAt
    have h2 : fderiv ℝ (fun y => R (w, u (w, y))) x = _ := h1.fderiv
    rw [h2]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hL w hw _ (hu1 w hw x)) (norm_nonneg _))
  have hhalf : ∀ w ∈ closedBall w₀ δ, ∀ x, ‖fderiv ℝ (fun y => R (w, u (w, y))) x‖ ≤ 1 / 2 := fun w hw x =>
    (key w hw x).trans ((mul_le_mul_of_nonneg_left (hu2 w hw x) hL0).trans hε)
  have hper' : ∀ w s t, R (w, u (w, (s, t + 1))) = R (w, u (w, (s, t))) := fun w s t => by rw [hper]
  refine ⟨isOpen_ball, hd, hr, hper', fun n p₀ hp₀ => ?_, fun p₀ hp₀ ε' hε' => ?_, fun p hp x y k hxy => ?_,
    fun p hp x => ?_⟩
  · -- bounded derivatives
    have hK : IsCompact (closedBall w₀ δ ×ˢ closedBall (0 : V) 1) :=
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    have h1 : ∀ i, ∃ C, ∀ z ∈ closedBall w₀ δ ×ˢ closedBall (0 : V) 1, ‖iteratedFDeriv ℝ i R z‖ ≤ C := fun i =>
      hK.exists_bound_of_continuousOn (hR.continuous_iteratedFDeriv (leInf i)).continuousOn
    choose C hC using h1
    have h2 : ∀ i, 1 ≤ i → ∃ D, ∀ w ∈ closedBall w₀ δ, ∀ x,
        ‖iteratedFDeriv ℝ i (fun z : P × (ℝ × ℝ) => (z.1, u z)) (w, x)‖ ≤ D := fun i hi => by
      obtain ⟨C₁, hC₁⟩ := clm_bound (ContinuousLinearMap.fst ℝ P (ℝ × ℝ)) hi
      obtain ⟨C₂, h20, hC₂⟩ := hu.2 i
      refine ⟨max C₁ C₂, fun w hw x => ?_⟩
      rw [iteratedFDeriv_prodMk (n := (i : WithTop ℕ∞)) contDiff_fst.contDiffAt (hu.1.contDiffAt.of_le (leInf i)) le_rfl]
      refine (ContinuousMultilinearMap.opNorm_prod _ _).le.trans (max_le_max (hC₁ _) ((hC₂ w hw x).trans ?_))
      exact mul_le_of_le_one_right h20 (Real.exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg _)))
    choose! D hD using h2
    set C' := ∑ i ∈ Finset.range (n + 1), |C i|
    set D' := 1 + ∑ i ∈ Finset.range (n + 1), |D i|
    have hD1 : 1 ≤ D' := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    refine ⟨n.factorial * C' * D' ^ n, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hp₀] with p hp x
    refine norm_iteratedFDeriv_comp_le hR hG (leInf n) (p, x) (fun i hi => ?_) (fun i h1 h2 => ?_)
    · refine (hC i _ ⟨hB hp, mem_closedBall_zero_iff.2 (hu1 p (hB hp) x)⟩).trans ((le_abs_self _).trans ?_)
      exact Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    · refine le_trans ?_ (le_self_pow₀ hD1 (by omega))
      have h3 := Finset.single_le_sum (f := fun i => |D i|) (fun i _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le h2))
      have h4 := hD i h1 p (hB hp) x
      have h5 := le_abs_self (D i)
      have h6 : |D i| ≤ ∑ i ∈ Finset.range (n + 1), |D i| := h3
      linarith
  · -- decay
    obtain ⟨C, hC0, hC⟩ := hu.2 1
    obtain ⟨R₀, hR₀⟩ : ∃ R₀, ∀ s, R₀ < s → L * (C * Real.exp (-s)) ≤ ε' := by
      have h1 : Tendsto (fun s : ℝ => L * (C * Real.exp (-s))) atTop (𝓝 (L * (C * 0))) :=
        ((Real.tendsto_exp_neg_atTop_nhds_zero).const_mul C).const_mul L
      rw [mul_zero, mul_zero] at h1
      obtain ⟨R₀, h⟩ := eventually_atTop.1 (h1.eventually (ge_mem_nhds hε'))
      exact ⟨R₀, fun s hs => h s hs.le⟩
    refine ⟨R₀, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hp₀] with p hp x hx
    refine (key p (hB hp) x).trans ((mul_le_mul_of_nonneg_left ?_ hL0).trans (hR₀ _ hx))
    refine (norm_fderiv_slice_le hu.1 p x).trans ?_
    rw [← norm_iteratedFDeriv_one]; exact hC p (hB hp) x
  · -- injectivity
    refine ⟨k, ?_⟩
    set z := y + (0, (k : ℝ)) with hz
    have h1 : R (p, u (p, z)) = R (p, u (p, y)) := shift_int (r := fun x => R (p, u (p, x))) (hper' p) y k
    have h2 : x - z = R (p, u (p, z)) - R (p, u (p, x)) := by
      rw [h1, hz]
      have h3 : x + d p + R (p, u (p, x)) = y + d p + R (p, u (p, y)) + (0, (k : ℝ)) := hxy
      have h4 : x = y + d p + R (p, u (p, y)) + (0, (k : ℝ)) - R (p, u (p, x)) - d p := by rw [← h3]; abel
      conv_lhs => rw [h4]
      abel
    have h3 : ‖R (p, u (p, z)) - R (p, u (p, x))‖ ≤ 1 / 2 * ‖z - x‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun y => R (p, u (p, y)))
        (fun y _ => hrs p y) (fun y _ => hhalf p (hB hp) y) (mem_univ _) (mem_univ _)
    rw [← h2, norm_sub_rev z x] at h3
    have : ‖x - z‖ = 0 := by linarith [norm_nonneg (x - z)]
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  · -- the derivative is invertible
    rw [c51_fderiv_nf_slice hr p x]
    set T := fderiv ℝ (fun y => R (p, u (p, y))) x with hT
    have hT2 : ‖T‖ ≤ 1 / 2 := hhalf p (hB hp) x
    intro h0
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.bot_lt_ker_of_det_eq_zero (f := ((ContinuousLinearMap.id ℝ (ℝ × ℝ) + T : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) :
        (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ)) h0).ne'
    have h1 : v + T v = 0 := hv
    have h2 : ‖v‖ ≤ 1 / 2 * ‖v‖ := by
      calc ‖v‖ = ‖T v‖ := by conv_lhs => rw [eq_neg_of_add_eq_zero_left h1, norm_neg]
        _ ≤ ‖T‖ * ‖v‖ := T.le_opNorm v
        _ ≤ _ := mul_le_mul_of_nonneg_right hT2 (norm_nonneg _)
    exact hv0 (norm_eq_zero.1 (by linarith [norm_nonneg v]))

end StripDec

/-! ## 3. The cut exponentials -/

section Cut

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

private lemma ptL_re (x : ℝ × ℝ) : (ptL x).re = x.1 := by rw [ptL_apply]; rfl

private lemma ptL_eq (x : ℝ × ℝ) : ptL x = x.1 + x.2 * Complex.I := by
  rw [ptL_apply]; apply Complex.ext <;> simp

/-- `e^{-2π(s + it)}` for `s ≥ S`, cut off to `0` for `s ≤ S - 3/5`. -/
def cutZ (S : ℝ) (x : ℝ × ℝ) : ℂ := Real.exp (2 * π) • p1ncLfZt S (ptL x)

/-- A cut-off function of the gluing parameter. -/
private def cutA : ContDiffBump (0 : ℂ × ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- `c(a) e^{2π(s + it)}` for `S ≤ s ≤ R/2 + Δ`, cut off to `0` for `s ≤ S - 3/5`. -/
def cutXi (Δ S : ℝ) (a : ℂ) (x : ℝ × ℝ) : ℂ := Real.exp (2 * π) • (p1ncLfChi S (ptL x) *
  p1ncLfXi (W := ℝ) (Real.exp (2 * π * Δ)) (fun p => ((cutA p : ℝ) : ℂ)) ((a, 0), ptL x))

lemma cutZ_eq {S : ℝ} {x : ℝ × ℝ} (h : S ≤ x.1) : cutZ S x = expPolar x := by
  rw [cutZ, p1nc_lf_Zt_eq (by rwa [ptL_re]), p1ncLfEp, Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add,
    expPolar, ptL_eq]
  congr 1; push_cast; ring

lemma cutZ_add_one (S s t : ℝ) : cutZ S (s, t + 1) = cutZ S (s, t) := by
  have h : ptL (s, t + 1) = ptL (s, t) + Complex.I := by simp only [ptL_eq]; push_cast; ring
  rw [cutZ, cutZ, p1ncLfZt, p1ncLfZt, h, p1nc_lf_Ep_add_I, p1ncLfChi, p1ncLfChi]; simp

lemma phase_add_I (z : ℂ) : p1ncLfPhase (z + Complex.I) = p1ncLfPhase z := by
  rw [p1ncLfPhase, p1ncLfPhase, show 2 * (π : ℂ) * Complex.I * ((z + Complex.I).im : ℂ) =
    2 * π * Complex.I * (z.im : ℂ) + 2 * π * Complex.I by simp; ring]
  exact Complex.exp_periodic _

lemma cutXi_add_one (Δ S : ℝ) (a : ℂ) (s t : ℝ) : cutXi Δ S a (s, t + 1) = cutXi Δ S a (s, t) := by
  have h : ptL (s, t + 1) = ptL (s, t) + Complex.I := by simp only [ptL_eq]; push_cast; ring
  have h2 : (ptL (s, t) + Complex.I).re = (ptL (s, t)).re := by simp
  simp only [cutXi, p1ncLfXi, p1ncLfTh, p1ncLfChi, h, phase_add_I, h2]

lemma cutXi_zero (Δ S : ℝ) (x : ℝ × ℝ) : cutXi Δ S 0 x = 0 := by
  rw [cutXi, p1nc_lf_Xi_zero rfl, mul_zero, smul_zero]

lemma cZ_eq_gluingConst (a : ℂ) : Real.exp (4 * π) • sdnl_cZ a = gluingConst a := by
  by_cases ha : a = 0
  · simp [ha, sdnl_cZ_zero]
  have e : Real.exp (4 * π) * Real.exp (-2 * π * (Real.exp ‖a‖⁻¹ - Real.exp 1 + 2)) =
      Real.exp (-2 * π * expProfile ‖a‖) := by
    rw [← Real.exp_add, expProfile]; congr 1; ring
  rw [sdnl_cZ_eq ha, sdnl_c_eq ha, gluingConst, gluingConstOf, ← e, Complex.real_smul]
  push_cast; ring

lemma cutXi_eq {Δ S : ℝ} {a : ℂ} (ha : ‖a‖ ≤ 1) {x : ℝ × ℝ} (h1 : S ≤ x.1)
    (h2 : a ≠ 0 → x.1 ≤ glLength a / 2 + Δ) : cutXi Δ S a x = gluingConst a / expPolar x := by
  by_cases h0 : a = 0
  · rw [h0, cutXi_zero, gluingConst_zero, zero_div]
  have hb : ((cutA (a, 0) : ℝ) : ℂ) = 1 := by
    rw [cutA.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, Prod.norm_mk, norm_zero]; exact max_le ha zero_le_one)]; rfl
  rw [cutXi, p1nc_lf_Xi_val (W := ℝ) (q := ((a, 0), ptL x)) hb h0 (by rw [ptL_re]; exact h2 h0), p1ncLfChi,
    glw257_ψ_one (by rw [ptL_re]; linarith), Complex.ofReal_one, one_mul, ← cZ_eq_gluingConst, div_eq_mul_inv,
    ← expPolar_neg, expPolar, ptL_eq]
  simp only [Complex.real_smul, Complex.ofReal_exp]
  have e : Complex.exp ((2 * π : ℝ) : ℂ) * Complex.exp (2 * π * (x.1 + x.2 * Complex.I + 1)) =
      Complex.exp ((4 * π : ℝ) : ℂ) * Complex.exp (-2 * π * (((-x).1 : ℝ) + ((-x).2 : ℝ) * Complex.I)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; simp only [Prod.fst_neg, Prod.snd_neg, Complex.ofReal_neg]; ring
  linear_combination sdnl_cZ a * e

lemma stripDec_cutZ {S : ℝ} (hS : 1 ≤ S) {K : Set P} (hK : IsCompact K) :
    StripDec K fun q : P × (ℝ × ℝ) => cutZ S q.2 := by
  refine StripDec.const_smul (StripDec.of_dec (P' := P) (g := id) (S := univ)
    (f := fun q : P × ℂ => p1ncLfZt S q.2) ?_ (fun p z hz => ?_) hK contDiff_id (mapsTo_univ _ _)) _
  · exact p1nc_lf_dec_mono (p1nc_lf_dec_Zt univ S) (by linarith [Real.pi_gt_three])
  · rw [p1ncLfZt, p1ncLfChi, glw257_ψ_zero (by linarith)]; simp

lemma stripDec_cutXi {Δ S : ℝ} (hΔ : 0 ≤ Δ) (hS : 1 ≤ S) {K : Set P} (hK : IsCompact K) {a : P → ℂ}
    (ha : ContDiff ℝ ∞ a) (ha1 : ∀ w ∈ K, ‖a w‖ ≤ 1) :
    StripDec K fun q : P × (ℝ × ℝ) => cutXi Δ S (a q.1) q.2 := by
  have h1 : p1ncLfDec (p1ncLfS1 (W := ℝ)) 1 (p1ncLfXi (W := ℝ) (Real.exp (2 * π * Δ))
      (fun p => ((cutA p : ℝ) : ℂ))) :=
    p1nc_lf_dec_Xi (Real.one_le_exp (by positivity)) (Complex.ofRealCLM.contDiff.comp cutA.contDiff)
      (cutA.hasCompactSupport.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero) zero_le_one
      (by linarith [Real.pi_gt_three])
  have h2 : p1ncLfDec (p1ncLfS1 (W := ℝ)) 1 (fun q : (ℂ × ℝ) × ℂ => p1ncLfChi S q.2 *
      p1ncLfXi (W := ℝ) (Real.exp (2 * π * Δ)) (fun p => ((cutA p : ℝ) : ℂ)) q) :=
    p1nc_lf_dec_mul (p1nc_lf_bdd_snd (p1nc_lf_bdd_chi S) _) h1
  have h3 : ∀ (p : ℂ × ℝ) (z : ℂ), z.re ≤ 1 / 4 → p1ncLfChi S z *
      p1ncLfXi (W := ℝ) (Real.exp (2 * π * Δ)) (fun p => ((cutA p : ℝ) : ℂ)) (p, z) = 0 := fun p z hz => by
    have : p1ncLfChi S z = 0 := by
      rw [p1ncLfChi, glw257_ψ_zero (by linarith), Complex.ofReal_zero]
    rw [this, zero_mul]
  have h4 : ContDiff ℝ ∞ fun w => (a w, (0 : ℝ)) := ha.prodMk contDiff_const
  have h5 : MapsTo (fun w => (a w, (0 : ℝ))) K (p1ncLfS1 (W := ℝ)) := fun w hw => by
    rw [p1ncLfS1, mem_ofPred_eq]; exact ha1 w hw
  have h6 := StripDec.of_dec h2 h3 hK h4 h5
  have e : (fun q : P × (ℝ × ℝ) => cutXi Δ S (a q.1) q.2) = fun q : P × (ℝ × ℝ) => Real.exp (2 * π) •
      (p1ncLfChi S (ptL q.2) * p1ncLfXi (W := ℝ) (Real.exp (2 * π * Δ)) (fun p => ((cutA p : ℝ) : ℂ))
        ((a q.1, 0), ptL q.2)) := by
    funext q; rw [cutXi]
  rw [e]
  exact h6.const_smul _

lemma contDiff_cutZ (S : ℝ) : ContDiff ℝ ∞ (cutZ S) := by
  have h1 : ContDiff ℝ ∞ (p1ncLfZt S) := (p1nc_lf_bdd_chi S).1.mul p1nc_lf_contDiff_Ep
  exact (h1.comp ptL.contDiff).const_smul _

/-- The cut exponential is small for large `S`, together with its derivative. -/
lemma cutZ_small {ε : ℝ} (hε : 0 < ε) : ∃ S₁, ∀ S ≥ S₁, ∀ x, ‖cutZ S x‖ ≤ ε ∧ ‖fderiv ℝ (cutZ S) x‖ ≤ ε := by
  have h1 := stripDec_cutZ (P := ℝ) (le_refl (1 : ℝ)) (K := {0}) isCompact_singleton
  obtain ⟨C, hC0, hC⟩ := h1.upTo 1
  have hd := contDiff_cutZ 1
  have h1' : ∀ x, ‖fderiv ℝ (cutZ 1) x‖ ≤ ‖fderiv ℝ (fun q : ℝ × (ℝ × ℝ) => cutZ 1 q.2) (0, x)‖ := fun x =>
    norm_fderiv_slice_le (f := fun q : ℝ × (ℝ × ℝ) => cutZ 1 q.2) h1.1 0 x
  have h2 : ∀ x, ‖cutZ 1 x‖ ≤ C ∧ ‖fderiv ℝ (cutZ 1) x‖ ≤ C := fun x => by
    have a1 : C * Real.exp (-|x.1|) ≤ C :=
      mul_le_of_le_one_right hC0 (Real.exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg _)))
    refine ⟨?_, (h1' x).trans ?_⟩
    · have := (hC 0 (by norm_num) 0 (mem_singleton _) x).trans a1
      rwa [norm_iteratedFDeriv_zero] at this
    · rw [← norm_iteratedFDeriv_one]; exact (hC 1 le_rfl 0 (mem_singleton _) x).trans a1
  -- translation
  have h3 : ∀ S, cutZ S = fun x => Real.exp (-2 * π * (S - 1)) • cutZ 1 (x + (-(S - 1), 0)) := fun S => by
    funext x
    have e : ptL (x + (-(S - 1), 0)) = ptL x - ((S - 1 : ℝ) : ℂ) := by
      simp only [ptL_eq, Prod.fst_add, Prod.snd_add]; push_cast; ring
    simp only [cutZ, p1ncLfZt, p1ncLfChi, p1ncLfEp, e, Complex.real_smul]
    have e2 : (ptL x - ((S - 1 : ℝ) : ℂ)).re - 1 = (ptL x).re - S := by
      rw [Complex.sub_re, Complex.ofReal_re]; ring
    rw [e2]
    have e3 : Complex.exp (-2 * π * (ptL x + 1)) = ((Real.exp (-2 * π * (S - 1)) : ℝ) : ℂ) *
        Complex.exp (-2 * π * (ptL x - ((S - 1 : ℝ) : ℂ) + 1)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [e3]; ring
  obtain ⟨S₁, hS₁⟩ : ∃ S₁, ∀ S ≥ S₁, Real.exp (-2 * π * (S - 1)) * C ≤ ε := by
    have h1 : Tendsto (fun S : ℝ => Real.exp (-2 * π * (S - 1)) * C) atTop (𝓝 (0 * C)) := by
      refine Tendsto.mul_const _ (Real.tendsto_exp_atBot.comp ?_)
      exact (tendsto_atTop_add_const_right _ _ tendsto_id).const_mul_atTop_of_neg (by nlinarith [Real.pi_pos])
    rw [zero_mul] at h1
    exact eventually_atTop.1 (h1.eventually (ge_mem_nhds hε))
  refine ⟨S₁, fun S hS x => ?_⟩
  have hp := Real.exp_pos (-2 * π * (S - 1))
  have h4 : HasFDerivAt (cutZ S) (Real.exp (-2 * π * (S - 1)) • fderiv ℝ (cutZ 1) (x + (-(S - 1), 0))) x := by
    rw [h3 S]
    have a1 : HasFDerivAt (cutZ 1) (fderiv ℝ (cutZ 1) (x + (-(S - 1), 0))) (x + (-(S - 1), 0)) :=
      ((hd.differentiable (by simp)) _).hasFDerivAt
    have a2 : HasFDerivAt (fun x : ℝ × ℝ => cutZ 1 (x + (-(S - 1), 0)))
        (fderiv ℝ (cutZ 1) (x + (-(S - 1), 0))) x := by
      have a3 := a1.comp x ((hasFDerivAt_id x).add_const (-(S - 1), (0 : ℝ)))
      rwa [ContinuousLinearMap.comp_id] at a3
    exact a2.const_smul (Real.exp (-2 * π * (S - 1)))
  refine ⟨?_, ?_⟩
  · rw [h3 S]
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left (h2 _).1 hp.le).trans (hS₁ S hS)
  · rw [h4.fderiv, norm_smul, Real.norm_eq_abs, abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left (h2 _).2 hp.le).trans (hS₁ S hS)

/-! ## 4. The normal form -/

/-- **The normal form** of the maps `z ↦ z exp(A(w) + U(w, z, c(a(w))/z))` in the coordinates `(s, t)` of a neck,
`z = e^{-2π(s + it)}`: they are given by `(s, t) + d(w) + r(w, (s, t))` for `S ≤ s ≤ R(a(w))/2 + Δ`, and
`d`, `r` satisfy the hypotheses of Theorem 5.1. -/
theorem exists_normalForm [FiniteDimensional ℝ P] {w₀ : P} {a A : P → ℂ} {U : P × (ℂ × ℂ) → ℂ}
    (ha : ∀ᶠ w in 𝓝 w₀, ContDiffAt ℝ ∞ a w) (ha0 : a w₀ = 0) (hA : ∀ᶠ w in 𝓝 w₀, ContDiffAt ℝ ∞ A w)
    (hU : ∀ᶠ z in 𝓝 (w₀, (0 : ℂ × ℂ)), ContDiffAt ℝ ∞ U z) (hU0 : ∀ᶠ w in 𝓝 w₀, U (w, 0) = 0) {Δ ρ : ℝ}
    (hΔ : 0 ≤ Δ) (hρ : 0 < ρ) {N : Set P} (hN : N ∈ 𝓝 w₀) :
    ∃ d : P → ℝ × ℝ, ContDiff ℝ ∞ d ∧ ∀ S₀, ∃ S ≥ S₀, ∃ δ > 0, ∃ r : P × (ℝ × ℝ) → ℝ × ℝ, ball w₀ δ ⊆ N ∧
      c51_NormalForm (ball w₀ δ) d r ∧ ∀ w ∈ ball w₀ δ, (∀ x, ‖r (w, x)‖ ≤ 1) ∧ ∀ x : ℝ × ℝ, S ≤ x.1 →
        (a w ≠ 0 → x.1 ≤ glLength (a w) / 2 + Δ) → ‖expPolar x‖ ≤ ρ ∧ ‖gluingConst (a w) / expPolar x‖ ≤ ρ ∧
          expPolar (c51_nf d r (w, x)) =
            expPolar x * Complex.exp (A w + U (w, (expPolar x, gluingConst (a w) / expPolar x))) := by
  obtain ⟨ga, hga, hgae⟩ := exists_contDiff_eventuallyEq ha
  obtain ⟨gA, hgA, hgAe⟩ := exists_contDiff_eventuallyEq hA
  obtain ⟨gU, hgU, hgUe⟩ := exists_contDiff_eventuallyEq hU
  have hga0 : ga w₀ = 0 := hgae.self_of_nhds.trans ha0
  have hpi := Real.pi_pos
  have hpi' : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  set T : ℂ →L[ℝ] ℝ × ℝ := (-(2 * π)⁻¹ : ℝ) • (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) with hT
  have hTp : ∀ z, -2 * π * ptL (T z) = z := fun z => by
    have : ptL (T z) = ((-(2 * π)⁻¹ : ℝ) : ℂ) * z := by
      rw [ptL_eq]; apply Complex.ext <;> simp [hT]
    rw [this]; push_cast; field_simp
  set R : P × (ℂ × ℂ) → ℝ × ℝ := fun z => T (gU z - gU (z.1, 0)) with hR
  have hRs : ContDiff ℝ ∞ R := T.contDiff.comp
    (hgU.sub (hgU.comp (contDiff_fst.prodMk contDiff_const)))
  have hR0 : ∀ w, R (w, 0) = 0 := fun w => by simp [hR]
  -- the bound for the derivative
  obtain ⟨L, hL0, hL⟩ : ∃ L, 0 ≤ L ∧ ∀ w ∈ closedBall w₀ 1, ∀ v, ‖v‖ ≤ 1 → ‖fderiv ℝ (fun v => R (w, v)) v‖ ≤ L := by
    obtain ⟨L, hL⟩ := ((isCompact_closedBall w₀ 1).prod (isCompact_closedBall (0 : ℂ × ℂ) 1)).exists_bound_of_continuousOn
      ((hRs.fderiv_right (m := ∞) le_rfl).continuous).continuousOn
    exact ⟨max L 0, le_max_right _ _, fun w hw v hv => (norm_fderiv_slice_le hRs w v).trans
      ((hL (w, v) ⟨hw, mem_closedBall_zero_iff.2 hv⟩).trans (le_max_left _ _))⟩
  -- the neighbourhood
  have hev : ∀ᶠ w in 𝓝 w₀, ga w = a w ∧ gA w = A w ∧ U (w, 0) = 0 ∧ w ∈ N ∧ ‖ga w‖ ≤ 1 := by
    have h1 : ∀ᶠ w in 𝓝 w₀, ‖ga w‖ < 1 := hga.continuous.norm.continuousAt.eventually (gt_mem_nhds (by simp [hga0]))
    filter_upwards [hgae, hgAe, hU0, hN, h1] with w a1 a2 a3 a4 a5 using ⟨a1, a2, a3, a4, a5.le⟩
  obtain ⟨ρ₁, hρ₁, h1⟩ := Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨ρ₂, hρ₂, h2⟩ := Metric.eventually_nhds_iff_ball.1 hgUe
  set ε := min (1 / (2 * (L + 1))) (min ρ (min (ρ₂ / 2) 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hεL : L * ε ≤ 1 / 2 := by
    calc L * ε ≤ (L + 1) * (1 / (2 * (L + 1))) := mul_le_mul (by linarith) (min_le_left _ _) hε0.le (by linarith)
      _ = 1 / 2 := by field_simp
  have hερ : ε ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
  have hερ₂ : ε < ρ₂ := ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (by linarith)
  have hε1 : ε ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨S₁, hS₁⟩ := cutZ_small hε0
  refine ⟨fun w => T (gA w), T.contDiff.comp hgA, fun S₀ => ?_⟩
  set S := max S₀ (max S₁ 1)
  have hS1 : 1 ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  have hSS : S₁ ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  set δ₀ := min (ρ₁ / 2) (min (ρ₂ / 2) 1)
  have hδ₀ : 0 < δ₀ := by positivity
  have hsub₁ : closedBall w₀ δ₀ ⊆ ball w₀ ρ₁ := closedBall_subset_ball ((min_le_left _ _).trans_lt (by linarith))
  have hsub₂ : closedBall w₀ δ₀ ⊆ ball w₀ ρ₂ := closedBall_subset_ball
    (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith))
  have hsub₃ : closedBall w₀ δ₀ ⊆ closedBall w₀ 1 := closedBall_subset_closedBall
    ((min_le_right _ _).trans (min_le_right _ _))
  have hX := stripDec_cutXi (Δ := Δ) hΔ hS1 (isCompact_closedBall w₀ δ₀) hga fun w hw => (h1 w (hsub₁ hw)).2.2.2.2
  obtain ⟨ρ₃, hρ₃, h3⟩ := hX.small (convex_closedBall _ _) (mem_closedBall_self hδ₀.le)
    (fun x => by change cutXi Δ S (ga w₀) x = 0; rw [hga0, cutXi_zero]) hε0
  set δ := min δ₀ ρ₃
  have hδ : 0 < δ := lt_min hδ₀ hρ₃
  have hsub₄ : closedBall w₀ δ ⊆ closedBall w₀ δ₀ := closedBall_subset_closedBall (min_le_left _ _)
  have hB : ball w₀ δ ⊆ closedBall w₀ δ := ball_subset_closedBall
  have h3' : ∀ w ∈ closedBall w₀ δ, ∀ x, ‖cutXi Δ S (ga w) x‖ ≤ ε ∧
      ‖fderiv ℝ (fun y => cutXi Δ S (ga w) y) x‖ ≤ ε := fun w hw x =>
    h3 w (hsub₄ hw) ((mem_closedBall_iff_norm.1 hw).trans (min_le_right _ _)) x
  set u : P × (ℝ × ℝ) → ℂ × ℂ := fun q => (cutZ S q.2, cutXi Δ S (ga q.1) q.2) with hu
  have hud : StripDec (closedBall w₀ δ) u :=
    (stripDec_cutZ hS1 (isCompact_closedBall _ _)).prodMk (hX.mono hsub₄)
  have hun : ∀ w ∈ closedBall w₀ δ, ∀ x, ‖u (w, x)‖ ≤ ε := fun w hw x =>
    max_le (hS₁ S hSS x).1 (h3' w hw x).1
  have hXs : ∀ w, Differentiable ℝ fun y => cutXi Δ S (ga w) y := fun w => by
    have hi : ContDiff ℝ ∞ fun y : ℝ × ℝ => (w, y) := contDiff_const.prodMk contDiff_id
    exact (ContDiff.comp (g := fun q : P × (ℝ × ℝ) => cutXi Δ S (ga q.1) q.2) hX.1 hi).differentiable (by simp)
  have hud2 : ∀ w ∈ closedBall w₀ δ, ∀ x, ‖fderiv ℝ (fun y => u (w, y)) x‖ ≤ ε := fun w hw x => by
    have a1 := (((contDiff_cutZ S).differentiable (by simp)) x).hasFDerivAt.prodMk ((hXs w) x).hasFDerivAt
    have a2 : fderiv ℝ (fun y => u (w, y)) x = _ := a1.fderiv
    rw [a2]
    exact (ContinuousLinearMap.opNorm_prod _ _).le.trans (max_le (hS₁ S hSS x).2 (h3' w hw x).2)
  have hNF := normalForm_of_stripDec hud (fun w s t => by simp only [hu, cutZ_add_one, cutXi_add_one]) hRs hL0
    (fun w hw => hL w (hsub₃ (hsub₄ hw))) hεL (fun w hw x => (hun w hw x).trans hε1) hud2
    (T.contDiff.comp hgA : ContDiff ℝ ∞ fun w => T (gA w))
  refine ⟨S, le_max_left _ _, δ, hδ, _, fun w hw => (h1 w (hsub₁ (hsub₄ (hB hw)))).2.2.2.1, hNF,
    fun w hw => ⟨fun x => ?_, fun x hx1 hx2 => ?_⟩⟩
  · -- the size of `r`
    have hw' := hB hw
    have a1 : ‖R (w, u (w, x)) - R (w, 0)‖ ≤ L * ‖u (w, x) - 0‖ :=
      (convex_closedBall (0 : ℂ × ℂ) 1).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun v => R (w, v))
        (fun y _ => ((hRs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) y)
        (fun y hy => hL w (hsub₃ (hsub₄ hw')) y (mem_closedBall_zero_iff.1 hy)) (mem_closedBall_self zero_le_one)
        (mem_closedBall_zero_iff.2 ((hun w hw' x).trans hε1))
    rw [hR0, sub_zero, sub_zero] at a1
    exact (a1.trans ((mul_le_mul_of_nonneg_left (hun w hw' x) hL0).trans hεL)).trans (by norm_num)
  · have hw' := hB hw
    obtain ⟨b1, b2, b3, -, b5⟩ := h1 w (hsub₁ (hsub₄ hw'))
    have e1 : cutZ S x = expPolar x := cutZ_eq hx1
    have e2 : cutXi Δ S (ga w) x = gluingConst (a w) / expPolar x := by
      rw [cutXi_eq b5 hx1 (by rw [b1]; exact hx2), b1]
    have e3 : u (w, x) = (expPolar x, gluingConst (a w) / expPolar x) := by simp only [hu, e1, e2]
    refine ⟨by rw [← e1]; exact (hS₁ S hSS x).1.trans hερ, by rw [← e2]; exact (h3' w hw' x).1.trans hερ, ?_⟩
    have e4 : gU (w, u (w, x)) - gU (w, 0) = U (w, u (w, x)) := by
      have c1 : gU (w, u (w, x)) = U (w, u (w, x)) := h2 (w, u (w, x)) (by
        rw [mem_ball, Prod.dist_eq]
        exact max_lt (mem_ball.1 (hsub₂ (hsub₄ hw'))) (by
          rw [dist_zero_right]; exact (hun w hw' x).trans_lt hερ₂))
      have c2 : gU (w, 0) = U (w, 0) := h2 (w, 0) (by
        rw [mem_ball, Prod.dist_eq]
        exact max_lt (mem_ball.1 (hsub₂ (hsub₄ hw'))) (by rw [dist_self]; exact hρ₂))
      rw [c1, c2, b3, sub_zero]
    have e5 : ∀ y : ℝ × ℝ, expPolar y = Complex.exp (-2 * π * ptL y) := fun y => by rw [expPolar, ptL_eq]
    rw [e5, e5 x, ← Complex.exp_add]
    congr 1
    change -2 * π * ptL (x + T (gA w) + T (gU (w, u (w, x)) - gU (w, 0))) = _
    rw [map_add, map_add, mul_add, mul_add, hTp, hTp, e4, b2, e3, ← e5]; ring

end Cut

end GWMemoir.General
