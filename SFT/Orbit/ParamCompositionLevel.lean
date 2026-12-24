import SFT.Orbit.ParamCompositionTower
import SFT.Orbit.ParamCompositionTest
import GWMemoir.SectionSpaces

/-!
# Composition with parameters is `C^∞` on `H^{k,δ}(ℝ × S¹)`

Fish–Hofer, Notes II, Lemma C.1 (there for `f(t, h)` and cited to Eliasson), Lemma 3.50, (3.41);
blueprint 3.11, on the full cylinder.  `P` is a finite-dimensional normed space, `ι` a finite set,
`Ψ : P × ℝ × ℝ^ι → ℝ` is smooth, `1`-periodic in `t`, with `Ψ(p, t, 0) = 0` (`Nem Ψ`), `k ≥ 2`,
`δ ≥ 0`.

* `nem hk hδ hΨ (p, u) ∈ H^{k,δ}` represents `(s, t) ↦ Ψ(p, t, u(s, t))`, for
  `u ∈ (H^{k,δ})^ι` (`val_nem`, `eq_nem`).
* `lipBall_nem`: `(p, u) ↦ Ψ(p, t, u)` is Lipschitz on balls, jointly in `(p, u)`.
* **`contDiff_nem`**: `(p, u) ↦ Ψ(p, t, u)` is `C^∞` on `P × (H^{k,δ})^ι`, jointly.
* `fderiv_nem_val`: the derivative at `(p, u)` in the direction `(q, h)` is represented by
  `∂_pΨ(p, t, u) q + ∂_zΨ(p, t, u) h`.

## The argument

Hadamard's formula with a step size: there is `Q = quotF Ψ`, of the same class with parameters
`(p, q, ε)` and variables `(z, ζ)`, with

  `Ψ(p + εq, t, z + εζ) - Ψ(p, t, z) = ε Q((p, q, ε), t, (z, ζ))`     (`quotF_spec`).

The bound `bddComp` for `Q` gives that `Ψ(p, t, u)` is Lipschitz on balls.  The Lipschitz property
for `Q` then gives the directional derivative of `Ψ(p, t, u)`, which is `Q((p, q, 0), t, (u, h))` and so
again of the same class.  By induction there are directional derivatives of every order, all
Lipschitz on balls, and `Tower.contDiff` applies.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff
open Set Filter Topology MeasureTheory Finset
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg

noncomputable section

namespace SFT.Orbit

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ι : Type} [Fintype ι]

/-! ## 1. Hadamard's formula with a step size -/

/-- `Q((p, q, ε), t, (z, ζ)) = ∫₀¹ DΨ(p + θεq, t, z + θεζ)(q, 0, ζ) dθ`. -/
def quotF (F : P × ℝ × (ι → ℝ) → ℝ) (w : (P × P × ℝ) × ℝ × (ι ⊕ ι → ℝ)) : ℝ :=
  ∫ θ in (0 : ℝ)..1, fderiv ℝ F (w.1.1 + (θ * w.1.2.2) • w.1.2.1, w.2.1,
    fun l => w.2.2 (Sum.inl l) + θ * w.1.2.2 * w.2.2 (Sum.inr l))
      (w.1.2.1, 0, fun l => w.2.2 (Sum.inr l))

lemma Nem.quotF {F : P × ℝ × (ι → ℝ) → ℝ} (hF : Nem F) : Nem (quotF F) where
  smooth := by
    refine paramInt_contDiff (F := fun y : ((P × P × ℝ) × ℝ × (ι ⊕ ι → ℝ)) × ℝ =>
      fderiv ℝ F (y.1.1.1 + (y.2 * y.1.1.2.2) • y.1.1.2.1, y.1.2.1,
        fun l => y.1.2.2 (Sum.inl l) + y.2 * y.1.1.2.2 * y.1.2.2 (Sum.inr l))
          (y.1.1.2.1, 0, fun l => y.1.2.2 (Sum.inr l))) ?_
    exact ((hF.smooth.fderiv_right (m := ∞) le_rfl).comp (by fun_prop)).clm_apply (by fun_prop)
  periodic p t z := by
    unfold SFT.Orbit.quotF
    simp only [periodic_fderiv' hF.periodic]
  zero p t := by
    unfold SFT.Orbit.quotF
    simp only [Pi.zero_apply, mul_zero, add_zero]
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun θ _ => ?_).trans (by simp)
    exact hF.fderiv_zero _ _ _ _

/-- **Hadamard's formula with a step size.** -/
theorem quotF_spec {F : P × ℝ × (ι → ℝ) → ℝ} (hF : Nem F) (p q : P) (ε t : ℝ) (z ζ : ι → ℝ) :
    F (p + ε • q, t, z + ε • ζ) - F (p, t, z) = ε * quotF F ((p, q, ε), t, Sum.elim z ζ) := by
  have hc : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => (p + (θ * ε) • q, t, z + (θ * ε) • ζ))
      (ε • q, (0 : ℝ), ε • ζ) θ := fun θ => by
    have h1 : HasDerivAt (fun θ : ℝ => θ * ε) ε θ := by
      simpa using (hasDerivAt_id θ).mul_const ε
    exact ((h1.smul_const q).const_add p).prodMk ((hasDerivAt_const θ t).prodMk
      ((h1.smul_const ζ).const_add z))
  have hd : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => F (p + (θ * ε) • q, t, z + (θ * ε) • ζ))
      (ε * fderiv ℝ F (p + (θ * ε) • q, t, z + (θ * ε) • ζ) (q, 0, ζ)) θ := fun θ => by
    have h1 := ((hF.smooth.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt θ (hc θ)
    have e : ((ε • q, (0 : ℝ), ε • ζ) : P × ℝ × (ι → ℝ)) = ε • (q, 0, ζ) := by
      rw [Prod.smul_mk, Prod.smul_mk, smul_zero]
    rw [e, map_smul, smul_eq_mul] at h1
    exact h1
  have hcont : Continuous fun θ : ℝ =>
      ε * fderiv ℝ F (p + (θ * ε) • q, t, z + (θ * ε) • ζ) (q, 0, ζ) :=
    continuous_const.mul (((hF.smooth.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply
      continuous_const)
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun θ _ => hd θ)
    (hcont.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at this
  simp only [one_mul, zero_mul, zero_smul, add_zero] at this
  rw [← this]
  rfl

/-- `Q` at step size `0` is the derivative in the direction `(q, 0, ζ)`. -/
lemma quotF_zero (F : P × ℝ × (ι → ℝ) → ℝ) (p q : P) (t : ℝ) (z ζ : ι → ℝ) :
    quotF F ((p, q, 0), t, Sum.elim z ζ) = fderiv ℝ F (p, t, z) (q, 0, ζ) := by
  unfold quotF
  simp

/-! ## 2. Lipschitz estimate for test functions -/

section Level

variable {k : ℕ} {δ : ℝ} (hk : 2 ≤ k) (hδ : 0 ≤ δ) {F : P × ℝ × (ι → ℝ) → ℝ} (hF : Nem F)

lemma sum_Nsq_le {φ : ι → ℝ × ℝ → ℝ} (hφ : ∀ l, IsTest (φ l)) {R : ℝ}
    (h : ‖(fun l => toH k hδ (hφ l))‖ ≤ R) :
    ∑ l, Nsq k δ (φ l) ≤ Fintype.card ι * R ^ 2 := by
  rw [← nsmul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun l _ => ?_
  rw [← norm_sq_toH k hδ (hφ l)]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm (fun l => toH k hδ (hφ l)) l).trans h) 2

lemma toH_const_mul (c : ℝ) {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) :
    toH k hδ (hφ.const_mul c) = c • toH k hδ hφ := by
  apply valCLM_injective
  refine Lp.ext ?_
  change (H.val (toH k hδ (hφ.const_mul c)) : ℝ × ℝ → ℝ) =ᵐ[cyl] H.val (c • toH k hδ hφ)
  filter_upwards [val_toH_ae (k := k) hδ (hφ.const_mul c), val_toH_ae (k := k) hδ hφ,
    val_smul_ae c (toH k hδ hφ)] with x h1 h2 h3
  rw [h1, h3, h2, smul_eq_mul]

include hk hF in
/-- **The Lipschitz estimate on balls** for test functions, jointly in the parameter. -/
theorem lip_test (R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (p p' : P) (φ φ' : ι → ℝ × ℝ → ℝ)
    (hφ : ∀ l, IsTest (φ l)) (hφ' : ∀ l, IsTest (φ' l)),
    ‖(p, fun l => toH k hδ (hφ l))‖ ≤ R → ‖(p', fun l => toH k hδ (hφ' l))‖ ≤ R →
    ‖toH k hδ (isTest_compT hF p hφ) - toH k hδ (isTest_compT hF p' hφ')‖ ≤
      C * ‖(p, fun l => toH k hδ (hφ l)) - (p', fun l => toH k hδ (hφ' l))‖ := by
  set n : ℝ := (Fintype.card ι : ℝ)
  obtain ⟨C, hC0, hC⟩ := bddComp hδ k hk hF.quotF (max R (max 1 (2 * R + 1))) (n * R ^ 2 + n)
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun p p' φ φ' hφ hφ' hR hR' => ?_⟩
  set d := ‖(p, fun l => toH k hδ (hφ l)) - (p', fun l => toH k hδ (hφ' l))‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  have hdR : d ≤ 2 * R := (norm_sub_le _ _).trans (by linarith)
  have hdp : ‖p - p'‖ ≤ d := norm_fst_le ((p, fun l => toH k hδ (hφ l)) -
    (p', fun l => toH k hδ (hφ' l)))
  have hdu : ∀ l, ‖toH k hδ (hφ l) - toH k hδ (hφ' l)‖ ≤ d := fun l =>
    (norm_le_pi_norm ((fun l => toH k hδ (hφ l)) - fun l => toH k hδ (hφ' l)) l).trans
      (norm_snd_le ((p, fun l => toH k hδ (hφ l)) - (p', fun l => toH k hδ (hφ' l))))
  -- the estimate with a step size `ε > d`
  have key : ∀ ε, d < ε → ε ≤ d + 1 →
      ‖toH k hδ (isTest_compT hF p hφ) - toH k hδ (isTest_compT hF p' hφ')‖ ≤ Real.sqrt C * ε := by
    intro ε hε hε1
    have hε0 : 0 < ε := hd0.trans_lt hε
    set ζ : ι → ℝ × ℝ → ℝ := fun l x => ε⁻¹ * (φ l x - φ' l x)
    have hζ : ∀ l, IsTest (ζ l) := fun l => (isTest_sub (hφ l) (hφ' l)).const_mul _
    have hsum : ∀ l, IsTest (Sum.elim φ' ζ l) := by
      rintro (l | l)
      · exact hφ' l
      · exact hζ l
    have hζn : ∀ l, Nsq k δ (ζ l) ≤ 1 := fun l => by
      rw [Nsq_const_mul (isTest_sub (hφ l) (hφ' l)).smooth,
        ← norm_sq_toH k hδ (isTest_sub (hφ l) (hφ' l)),
        toH_sub_eq hδ (hφ l) (hφ' l), ← mul_pow]
      refine pow_le_one₀ (by positivity) ?_
      rw [inv_mul_le_iff₀ hε0, mul_one]
      exact (hdu l).trans hε.le
    have hR'' : ∑ l, Nsq k δ (Sum.elim φ' ζ l) ≤ n * R ^ 2 + n := by
      rw [Fintype.sum_sum_type]
      refine add_le_add (sum_Nsq_le hδ hφ' ((norm_snd_le _).trans hR')) ?_
      refine (Finset.sum_le_card_nsmul _ _ 1 fun l _ => hζn l).trans ?_
      rw [Finset.card_univ, nsmul_eq_mul, mul_one]
    have hpar : ‖(p', ε⁻¹ • (p - p'), ε)‖ ≤ max R (max 1 (2 * R + 1)) := by
      rw [Prod.norm_def, Prod.norm_def]
      refine max_le_max ((norm_fst_le (p', fun l => toH k hδ (hφ' l))).trans hR') (max_le_max ?_ ?_)
      · rw [norm_smul, norm_inv, Real.norm_of_nonneg hε0.le, inv_mul_le_iff₀ hε0, mul_one]
        exact hdp.trans hε.le
      · rw [Real.norm_of_nonneg hε0.le]; linarith
    have h1 := hC _ hpar _ hsum hR''
    have e : (fun x => compT F p φ x - compT F p' φ' x) =
        fun x => ε * compT (quotF F) (p', ε⁻¹ • (p - p'), ε) (Sum.elim φ' ζ) x := by
      funext x
      have h2 := quotF_spec hF p' (ε⁻¹ • (p - p')) ε x.2 (fun l => φ' l x) (fun l => ζ l x)
      have e1 : p' + ε • ε⁻¹ • (p - p') = p := by rw [smul_inv_smul₀ hε0.ne']; abel
      have e2 : ((fun l => φ' l x) + ε • fun l => ζ l x) = fun l => φ l x := by
        funext l
        simp only [ζ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [mul_inv_cancel_left₀ hε0.ne']; ring
      have e3 : (fun l => Sum.elim φ' ζ l x) = Sum.elim (fun l => φ' l x) (fun l => ζ l x) := by
        funext l; rcases l with l | l <;> rfl
      rw [e1, e2] at h2
      simp only [compT, e3]
      exact h2
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [← toH_sub_eq hδ (isTest_compT hF p hφ) (isTest_compT hF p' hφ'), norm_sq_toH, e,
      Nsq_const_mul (isTest_compT hF.quotF _ hsum).smooth, mul_pow, Real.sq_sqrt hC0, mul_comm]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  -- `ε → d`
  have hlim : Tendsto (fun ε => Real.sqrt C * ε) (𝓝[>] d) (𝓝 (Real.sqrt C * d)) :=
    ((continuous_const.mul continuous_id).tendsto d).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioc_mem_nhdsGT (show d < d + 1 by linarith)] with ε hε
  exact key ε hε.1 hε.2

/-! ## 3. The composition on `H^{k,δ}` -/

include hk hF in
lemma exists_lim (p : P) {φ : ℕ → ι → ℝ × ℝ → ℝ} (hφ : ∀ j l, IsTest (φ j l))
    {u : ι → H k hδ} (h : ∀ l, Tendsto (fun j => toH k hδ (hφ j l)) atTop (𝓝 (u l))) :
    ∃ w : H k hδ, Tendsto (fun j => toH k hδ (isTest_compT hF p (hφ j))) atTop (𝓝 w) ∧
      (H.val w : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => F (p, x.2, fun l => H.val (u l) x) := by
  have hlim : Tendsto (fun j => (p, fun l => toH k hδ (hφ j l))) atTop (𝓝 (p, u)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.2 h)
  obtain ⟨A, -, hA⟩ := exists_norm_bound hlim
  obtain ⟨C, hC0, hC⟩ := lip_test hk hδ hF A
  have hP : CauchySeq fun j => toH k hδ (isTest_compT hF p (hφ j)) := by
    refine cauchySeq_of_dist_le hC0 (fun i j => ?_) hlim.cauchySeq hlim.cauchySeq
    rw [dist_eq_norm, dist_eq_norm]
    have := hC p p _ _ (hφ i) (hφ j) (hA i) (hA j)
    nlinarith [mul_nonneg hC0 (norm_nonneg ((p, fun l => toH k hδ (hφ i l)) -
      (p, fun l => toH k hδ (hφ j l))))]
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hP
  refine ⟨w, hw, ?_⟩
  choose g _ hgu hdg _ using fun l =>
    exists_unif_limit (a := 0) (b := 0) (by omega) hδ (fun j => hφ j l) (h l)
  have hL := ae_eq_of_tendsto_Lp (((valCLM k hδ).continuous.tendsto w).comp hw)
    (F := fun j => compT F p (φ j)) (G := fun x => F (p, x.2, fun l => g l x))
    (fun j => val_toH_ae (k := k) hδ (isTest_compT hF p (hφ j)))
    (ae_of_all _ fun x => (hF.smooth.continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.2 fun l => (hgu l).tendsto_at x))))
  have hu : ∀ᵐ x ∂cyl, ∀ l, H.val (u l) x = g l x :=
    ae_all_iff.2 fun l => (dv_idx0 (H.toSub (u l))).symm.trans (hdg l)
  filter_upwards [hL, hu] with x h1 h2
  rw [show H.val w x = (valCLM k hδ w : ℝ × ℝ → ℝ) x from rfl, h1]
  simp only [h2]

include hk hF in
lemma exists_nem (x : P × (ι → H k hδ)) : ∃ w : H k hδ,
    (H.val w : ℝ × ℝ → ℝ) =ᵐ[cyl] fun y => F (x.1, y.2, fun l => H.val (x.2 l) y) := by
  choose φ hφ h using fun l => exists_test_seq hδ (x.2 l)
  obtain ⟨w, -, hw⟩ := exists_lim hk hδ hF x.1 (φ := fun j l => φ l j) (fun j l => hφ l j) h
  exact ⟨w, hw⟩

/-- **The composition `Ψ(p, t, u(s, t))`** in `H^{k,δ}(ℝ × S¹)`, `k ≥ 2`, `δ ≥ 0`. -/
def nem (x : P × (ι → H k hδ)) : H k hδ := (exists_nem hk hδ hF x).choose

lemma val_nem (x : P × (ι → H k hδ)) : (H.val (nem hk hδ hF x) : ℝ × ℝ → ℝ) =ᵐ[cyl]
    fun y => F (x.1, y.2, fun l => H.val (x.2 l) y) := (exists_nem hk hδ hF x).choose_spec

lemma H_ext {k : ℕ} {δ : ℝ} {hδ : 0 ≤ δ} {v w : H k hδ}
    (h : (H.val v : ℝ × ℝ → ℝ) =ᵐ[cyl] H.val w) : v = w :=
  valCLM_injective (Lp.ext h)

lemma eq_nem {x : P × (ι → H k hδ)} {w : H k hδ}
    (hw : (H.val w : ℝ × ℝ → ℝ) =ᵐ[cyl] fun y => F (x.1, y.2, fun l => H.val (x.2 l) y)) :
    w = nem hk hδ hF x := H_ext (hw.trans (val_nem hk hδ hF x).symm)

/-- **`(p, u) ↦ Ψ(p, t, u)` is Lipschitz on balls**, jointly in `(p, u)`. -/
theorem lipBall_nem : LipBall (nem hk hδ hF) := by
  intro R
  obtain ⟨C, hC0, hC⟩ := lip_test hk hδ hF (R + 1)
  refine ⟨C, hC0, fun x y hx hy => ?_⟩
  obtain ⟨p, u⟩ := x
  obtain ⟨q, v⟩ := y
  choose φ hφ hu using fun l => exists_test_seq hδ (u l)
  choose ψ hψ hv using fun l => exists_test_seq hδ (v l)
  obtain ⟨w, hw, hw'⟩ := exists_lim hk hδ hF p (φ := fun j l => φ l j) (fun j l => hφ l j) hu
  obtain ⟨z, hz, hz'⟩ := exists_lim hk hδ hF q (φ := fun j l => ψ l j) (fun j l => hψ l j) hv
  rw [← eq_nem hk hδ hF (x := (p, u)) hw', ← eq_nem hk hδ hF (x := (q, v)) hz']
  have lu : Tendsto (fun j => (p, fun l => toH k hδ (hφ l j))) atTop (𝓝 (p, u)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.2 hu)
  have lv : Tendsto (fun j => (q, fun l => toH k hδ (hψ l j))) atTop (𝓝 (q, v)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.2 hv)
  refine le_of_tendsto_of_tendsto ((hw.sub hz).norm) ((lu.sub lv).norm.const_mul C) ?_
  filter_upwards [lu.norm.eventually (Iic_mem_nhds (show ‖(p, u)‖ < R + 1 by linarith)),
    lv.norm.eventually (Iic_mem_nhds (show ‖(q, v)‖ < R + 1 by linarith))] with j h1 h2
  exact hC p q _ _ (fun l => hφ l j) (fun l => hψ l j) h1 h2

/-! ## 4. The directional derivative -/

/-- `((p, u), (q, h)) ↦ ((p, q, 0), (u, h))`. -/
def dirCLM (P ι : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype ι] (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (P × (ι → E)) × (P × (ι → E)) →L[ℝ] (P × P × ℝ) × (ι ⊕ ι → E) :=
  (((ContinuousLinearMap.fst ℝ P (ι → E)).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    (((ContinuousLinearMap.fst ℝ P (ι → E)).comp (ContinuousLinearMap.snd ℝ _ _)).prod 0)).prod
    (ContinuousLinearMap.pi (Sum.elim
      (fun l => (ContinuousLinearMap.proj l).comp ((ContinuousLinearMap.snd ℝ P (ι → E)).comp
        (ContinuousLinearMap.fst ℝ _ _)))
      (fun l => (ContinuousLinearMap.proj l).comp ((ContinuousLinearMap.snd ℝ P (ι → E)).comp
        (ContinuousLinearMap.snd ℝ _ _)))))

lemma dirCLM_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p q : P) (u h : ι → E) :
    dirCLM P ι E ((p, u), (q, h)) = ((p, q, 0), Sum.elim u h) := by
  refine Prod.ext rfl ?_
  funext l
  rcases l with l | l <;> rfl

lemma sum_elim_val (u h : ι → H k hδ) (y : ℝ × ℝ) :
    (fun l => H.val ((Sum.elim u h : ι ⊕ ι → H k hδ) l) y) =
      Sum.elim (fun l => H.val (u l) y) (fun l => H.val (h l) y) := by
  funext l; rcases l with l | l <;> rfl

/-- `Ψ(p + εq, t, u + εh) - Ψ(p, t, u) = ε Q((p, q, ε), t, (u, h))` in `H^{k,δ}`. -/
lemma nem_add_sub (p q : P) (u h : ι → H k hδ) (ε : ℝ) :
    nem hk hδ hF ((p, u) + ε • (q, h)) - nem hk hδ hF (p, u) =
      ε • nem hk hδ hF.quotF ((p, q, ε), Sum.elim u h) := by
  apply H_ext
  have h1 : ∀ᵐ y ∂cyl, ∀ l, H.val (((p, u) + ε • (q, h)).2 l) y =
      H.val (u l) y + ε * H.val (h l) y := ae_all_iff.2 fun l => by
    filter_upwards [val_add_ae (u l) (ε • h l), val_smul_ae ε (h l)] with y h1 h2
    change H.val (u l + ε • h l) y = _
    rw [h1, h2, smul_eq_mul]
  filter_upwards [val_sub_ae (nem hk hδ hF ((p, u) + ε • (q, h))) (nem hk hδ hF (p, u)),
    val_smul_ae ε (nem hk hδ hF.quotF ((p, q, ε), Sum.elim u h)),
    val_nem hk hδ hF ((p, u) + ε • (q, h)), val_nem hk hδ hF (p, u),
    val_nem hk hδ hF.quotF ((p, q, ε), Sum.elim u h), h1] with y e1 e2 e3 e4 e5 e6
  rw [e1, e2, e3, e4, e5, sum_elim_val, smul_eq_mul, ← quotF_spec hF]
  simp only [e6]
  rfl

/-- The value of the directional derivative. -/
lemma val_nem_dir (p q : P) (u h : ι → H k hδ) :
    (H.val (nem hk hδ hF.quotF (dirCLM P ι (H k hδ) ((p, u), (q, h)))) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun y => fderiv ℝ F (p, y.2, fun l => H.val (u l) y) (q, 0, fun l => H.val (h l) y) := by
  rw [dirCLM_apply]
  filter_upwards [val_nem hk hδ hF.quotF ((p, q, 0), Sum.elim u h)] with y e
  rw [e, sum_elim_val, quotF_zero]

theorem isDirDeriv_nem : IsDirDeriv (nem hk hδ hF)
    fun z => nem hk hδ hF.quotF (dirCLM P ι (H k hδ) z) where
  linear := by
    rintro ⟨p, u⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨q, h⟩ ⟨q', h'⟩
      apply H_ext
      have h1 : ∀ᵐ y ∂cyl, ∀ l, H.val ((h + h') l) y = H.val (h l) y + H.val (h' l) y :=
        ae_all_iff.2 fun l => val_add_ae (h l) (h' l)
      filter_upwards [val_nem_dir hk hδ hF p (q + q') u (h + h'), val_nem_dir hk hδ hF p q u h,
        val_nem_dir hk hδ hF p q' u h', val_add_ae
          (nem hk hδ hF.quotF (dirCLM P ι (H k hδ) ((p, u), (q, h))))
          (nem hk hδ hF.quotF (dirCLM P ι (H k hδ) ((p, u), (q', h')))), h1] with y e1 e2 e3 e4 e5
      rw [e4, e2, e3, ← map_add]
      refine e1.trans ?_
      simp only [e5]
      congr 1
      simp only [Prod.mk_add_mk, add_zero]
      rfl
    · rintro c ⟨q, h⟩
      apply H_ext
      have h1 : ∀ᵐ y ∂cyl, ∀ l, H.val ((c • h) l) y = c • H.val (h l) y :=
        ae_all_iff.2 fun l => val_smul_ae c (h l)
      filter_upwards [val_nem_dir hk hδ hF p (c • q) u (c • h), val_nem_dir hk hδ hF p q u h,
        val_smul_ae c (nem hk hδ hF.quotF (dirCLM P ι (H k hδ) ((p, u), (q, h)))), h1]
        with y e1 e2 e3 e4
      rw [e3, e2, ← map_smul]
      refine e1.trans ?_
      simp only [e4]
      congr 1
      simp only [Prod.smul_mk, smul_zero]
      rfl
  deriv := by
    rintro ⟨p, u⟩ ⟨q, h⟩
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hc : Continuous fun ε : ℝ => nem hk hδ hF.quotF ((p, q, ε), Sum.elim u h) :=
      (lipBall_nem hk hδ hF.quotF).continuous.comp (by fun_prop)
    have h1 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    rw [dirCLM_apply]
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [zero_add, zero_smul, add_zero, nem_add_sub, inv_smul_smul₀ hε]

end Level

/-! ## 5. Smoothness -/

/-- All iterated directional derivatives of `(p, u) ↦ Ψ(p, t, u)` exist and are Lipschitz on
balls. -/
theorem tower_nem {k : ℕ} {δ : ℝ} (hk : 2 ≤ k) (hδ : 0 ≤ δ) : ∀ (n : ℕ) {P : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {ι : Type} [Fintype ι]
    {F : P × ℝ × (ι → ℝ) → ℝ} (hF : Nem F), Tower n (nem hk hδ hF)
  | 0, _, _, _, _, _, _, _, hF => lipBall_nem hk hδ hF
  | n + 1, _, _, _, _, _, _, _, hF => ⟨lipBall_nem hk hδ hF, _, isDirDeriv_nem hk hδ hF,
      (tower_nem hk hδ n hF.quotF).comp_clm _⟩

/-- **Composition with parameters** (blueprint 3.11 on `ℝ × S¹`): for `k ≥ 2`, `δ ≥ 0` and `Ψ` smooth
with `Ψ(p, t, 0) = 0`, the map `(p, u) ↦ Ψ(p, t, u(s, t))` is `C^∞` from `P × (H^{k,δ})^ι` to
`H^{k,δ}`, jointly in `(p, u)`. -/
theorem contDiff_nem {k : ℕ} {δ : ℝ} (hk : 2 ≤ k) (hδ : 0 ≤ δ) {F : P × ℝ × (ι → ℝ) → ℝ}
    (hF : Nem F) : ContDiff ℝ ∞ (nem hk hδ hF) :=
  contDiff_of_tower fun n => tower_nem hk hδ n hF

/-- **The derivative**: `D(p, u)(q, h) = DΨ(p, t, u)(q, 0, h) = ∂_pΨ(p, t, u) q + ∂_zΨ(p, t, u) h`. -/
theorem fderiv_nem_val {k : ℕ} {δ : ℝ} (hk : 2 ≤ k) (hδ : 0 ≤ δ) {F : P × ℝ × (ι → ℝ) → ℝ}
    (hF : Nem F) (p q : P) (u h : ι → H k hδ) :
    (H.val (fderiv ℝ (nem hk hδ hF) (p, u) (q, h)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun y => fderiv ℝ F (p, y.2, fun l => H.val (u l) y) (q, 0, fun l => H.val (h l) y) := by
  have h1 := (contDiff_nem hk hδ hF).differentiable (by simp) (p, u)
  have h2 : HasDerivAt (fun θ : ℝ => (p, u) + θ • (q, h)) (q, h) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (q, h)).const_add (p, u)
  have h3 : HasFDerivAt (nem hk hδ hF) (fderiv ℝ (nem hk hδ hF) (p, u))
      ((p, u) + (0 : ℝ) • (q, h)) := by rw [zero_smul, add_zero]; exact h1.hasFDerivAt
  have h4 : HasDerivAt (fun θ : ℝ => nem hk hδ hF ((p, u) + θ • (q, h)))
    (fderiv ℝ (nem hk hδ hF) (p, u) (q, h)) 0 := by
    have h5 := h3.comp_hasDerivAt (0 : ℝ) h2
    exact h5
  rw [h4.unique ((isDirDeriv_nem hk hδ hF).deriv (p, u) (q, h))]
  exact val_nem_dir hk hδ hF p q u h

/-- The composition commutes with the inclusions `H^{k',δ'} ⊂ H^{k,δ}`. -/
lemma inclH_nem {k k' : ℕ} {δ δ' : ℝ} (hk : 2 ≤ k) (hk' : 2 ≤ k') (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ')
    (hkk : k ≤ k') (hδδ : δ ≤ δ') {F : P × ℝ × (ι → ℝ) → ℝ} (hF : Nem F)
    (x : P × (ι → H k' hδ')) : inclH hδ hδ' hkk hδδ (nem hk' hδ' hF x) =
      nem hk hδ hF (x.1, fun l => inclH hδ hδ' hkk hδδ (x.2 l)) :=
  eq_nem hk hδ hF (val_nem hk' hδ' hF x)

end SFT.Orbit
