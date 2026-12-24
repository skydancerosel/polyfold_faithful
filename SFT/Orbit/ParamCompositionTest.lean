import GWMemoir.SobolevAlgebraCompH
import GWMemoir.ParamIntegralContDiff

/-!
# Composition with parameters: the estimate for test functions

Fish–Hofer, Notes II, Lemma C.1, Lemma 3.50, (3.41); blueprint 3.11.  Let `P` be a
finite-dimensional normed space and `Ψ : P × ℝ × ℝ^ι → ℝ` smooth, `1`-periodic in `t`, with
`Ψ(p, t, 0) = 0` (`Nem Ψ`).  For test functions `φ = (φ_l)` on the cylinder `ℝ × S¹` this file bounds
`x = (s, t) ↦ Ψ(p, t, φ(x))` (`compT Ψ p φ`) in `H^{k,δ}`, for all `k ≥ 2` and `δ ≥ 0`:

* **`bddComp`**: for all `ρ`, `R` there is `C` with `‖Ψ(p, t, φ)‖²_{k,δ} ≤ C` whenever `‖p‖ ≤ ρ` and
  `∑ₗ ‖φₗ‖²_{k,δ} ≤ R`.

The proof is an induction on `k`, for all `Ψ` and all finite `ι` at once.  A first derivative of
`Ψ(p, t, φ)` is again of the form `Ψ'(p, t, (φ, ∂φ))` with `Nem Ψ'` (`dirF`, `Dv_compT_eq_dirF`), and
`(φ, ∂φ)` is bounded in `H^{k,δ}` when `φ` is bounded in `H^{k+1,δ}`; so the step needs no product
estimate.  The start `k = 2` is direct; the only term which is not a bounded function times a
derivative is the product `∂φ_l ∂φ_m`, and it is bounded by the inequality of Ladyzhenskaya
(`En_mul_le_ladyzhenskaya`):
`∫ (e^{δ|s|} f g)² ≤ 6 ‖f‖²_{1,0} ‖g‖²_{1,δ}`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff
open Set Filter Topology MeasureTheory Finset
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg

noncomputable section

namespace SFT.Orbit

/-! ## 1. The inequality of Ladyzhenskaya with a weight -/

lemma wt_fst (δ s t t' : ℝ) : wt δ (s, t) = wt δ (s, t') := rfl

/-- **Ladyzhenskaya's inequality on the cylinder**, with the weight on one factor. -/
theorem En_mul_le_ladyzhenskaya {f g : ℝ × ℝ → ℝ} (hf : IsTest f) (hg : IsTest g) {δ : ℝ}
    (hδ : 0 ≤ δ) : En δ (fun x => f x * g x) ≤ 6 * Nsq 1 0 f * Nsq 1 δ g := by
  have hdf : Differentiable ℝ f := hf.smooth.differentiable (by simp)
  have hdg : Differentiable ℝ g := hg.smooth.differentiable (by simp)
  set F : ℝ × ℝ → ℝ := fun x => f x * f x with hF
  set G : ℝ × ℝ → ℝ := fun x => g x * g x with hG
  have hFT : IsTest F := hf.mul_smPer hf.smPer
  have hGT : IsTest G := hg.mul_smPer hg.smPer
  have hDF : ∀ x, Ds F x = 2 * (f x * Ds f x) := fun x => by rw [hF, Ds_mul hdf hdf]; ring
  have hDG : ∀ x, Dt G x = 2 * (g x * Dt g x) := fun x => by rw [hG, Dt_mul hdg hdg]; ring
  set A : ℝ → ℝ := fun t => ∫ σ, |Ds F (σ, t)|
  set B : ℝ → ℝ := fun s => ∫ τ in Ioc (0 : ℝ) 1, wt δ (s, τ) ^ 2 * (|G (s, τ)| + |Dt G (s, τ)|)
  have hA : ∀ s t, F (s, t) ≤ A t := fun s t => (le_abs_self _).trans (slice_abs_le hFT s t)
  have hB : ∀ s t, wt δ (s, t) ^ 2 * G (s, t) ≤ B s := by
    intro s t
    have h1 := abs_le_integral_periodic (g := fun τ => G (s, τ)) (g' := fun τ => Dt G (s, τ))
      (fun τ => hasDerivAt_t (hGT.smooth.differentiable (by simp)) s τ)
      (hGT.dt.smooth.continuous.comp (by fun_prop))
      (fun τ => hGT.periodic s τ) (fun τ => hGT.dt.periodic s τ) t
    have e : B s = wt δ (s, t) ^ 2 * ∫ τ in Ioc (0 : ℝ) 1, (|G (s, τ)| + |Dt G (s, τ)|) := by
      rw [← integral_const_mul]; rfl
    rw [e]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1) (sq_nonneg _)
  have hF0 : ∀ x, 0 ≤ F x := fun x => mul_self_nonneg _
  have hG0 : ∀ x, 0 ≤ G x := fun x => mul_self_nonneg _
  have hA0 : ∀ t, 0 ≤ A t := fun t => integral_nonneg fun _ => abs_nonneg _
  have hB0 : ∀ s, 0 ≤ B s := fun s => integral_nonneg fun _ => by positivity
  -- integrability
  have i1 := integrable_wsq hf (le_refl (0 : ℝ))
  have i2 := integrable_wsq hf.ds (le_refl (0 : ℝ))
  have j1 := integrable_wsq hg hδ
  have j2 := integrable_wsq hg.dt hδ
  have iA : Integrable (fun x => |Ds F x|) cyl :=
    (memLp_one_iff_integrable.1 (hFT.ds.memLp 1)).abs
  have pB : ∀ x, wt δ x ^ 2 * (|G x| + |Dt G x|) ≤ 2 * (wt δ x * g x) ^ 2 + (wt δ x * Dt g x) ^ 2 := by
    intro x
    have h2 : |Dt G x| ≤ g x ^ 2 + Dt g x ^ 2 := by
      rw [hDG, abs_le]; constructor <;> nlinarith [sq_nonneg (g x + Dt g x), sq_nonneg (g x - Dt g x)]
    have h3 : |G x| = g x ^ 2 := by rw [abs_of_nonneg (hG0 x)]; simp only [hG]; ring
    rw [h3]
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (wt δ x))]
  have iB : Integrable (fun x => wt δ x ^ 2 * (|G x| + |Dt G x|)) cyl := by
    refine ((j1.const_mul 2).add j2).mono' ?_ (ae_of_all _ fun x => ?_)
    · exact ((continuous_wt δ).pow 2 |>.mul (hGT.smooth.continuous.abs.add
        hGT.dt.smooth.continuous.abs)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]; exact pB x
  -- the two one-dimensional integrals
  have hIA : ∫ t in Ioc (0 : ℝ) 1, A t ≤ 2 * Nsq 1 0 f := by
    have e : ∫ t in Ioc (0 : ℝ) 1, A t = ∫ x, |Ds F x| ∂cyl := by
      rw [cyl, integral_prod_symm _ iA]
    rw [e]
    calc ∫ x, |Ds F x| ∂cyl ≤ ∫ x, ((wt 0 x * f x) ^ 2 + (wt 0 x * Ds f x) ^ 2) ∂cyl := by
          refine integral_mono iA (i1.add i2) fun x => ?_
          simp only [wt_zero, one_mul, hDF]
          rw [abs_le]
          constructor <;> nlinarith [sq_nonneg (f x + Ds f x), sq_nonneg (f x - Ds f x)]
      _ = En 0 (pD 0 0 f) + En 0 (pD 1 0 f) := integral_add i1 i2
      _ ≤ 2 * Nsq 1 0 f := by
          linarith [En_le_Nsq (show 0 + 0 ≤ 1 by norm_num) 0 f,
            En_le_Nsq (show 1 + 0 ≤ 1 by norm_num) 0 f]
  have hIB : ∫ s, B s ≤ 3 * Nsq 1 δ g := by
    have e : ∫ s, B s = ∫ x, wt δ x ^ 2 * (|G x| + |Dt G x|) ∂cyl := by
      rw [cyl, integral_prod _ iB]
    rw [e]
    calc ∫ x, wt δ x ^ 2 * (|G x| + |Dt G x|) ∂cyl
        ≤ ∫ x, (2 * (wt δ x * g x) ^ 2 + (wt δ x * Dt g x) ^ 2) ∂cyl :=
          integral_mono iB ((j1.const_mul 2).add j2) pB
      _ = 2 * En δ (pD 0 0 g) + En δ (pD 0 1 g) := by
          rw [integral_add (j1.const_mul 2) j2, integral_const_mul]; rfl
      _ ≤ 3 * Nsq 1 δ g := by
          linarith [En_le_Nsq (show 0 + 0 ≤ 1 by norm_num) δ g,
            En_le_Nsq (show 0 + 1 ≤ 1 by norm_num) δ g]
  have iA' : Integrable A (volume.restrict (Ioc (0 : ℝ) 1)) := iA.integral_prod_right
  have iB' : Integrable B volume := iB.integral_prod_left
  calc En δ (fun x => f x * g x) ≤ ∫ x, B x.1 * A x.2 ∂cyl := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (iB'.mul_prod iA')
          (ae_of_all _ fun x => ?_)
        obtain ⟨s, t⟩ := x
        have e : (wt δ (s, t) * (f (s, t) * g (s, t))) ^ 2 =
            (wt δ (s, t) ^ 2 * G (s, t)) * F (s, t) := by simp only [hF, hG]; ring
        simp only [e]
        exact mul_le_mul (hB s t) (hA s t) (hF0 _) (hB0 s)
    _ = (∫ s, B s) * ∫ t in Ioc (0 : ℝ) 1, A t := by rw [cyl]; exact integral_prod_mul B A
    _ ≤ (3 * Nsq 1 δ g) * (2 * Nsq 1 0 f) :=
        mul_le_mul hIB hIA (integral_nonneg hA0) (by have := Nsq_nonneg 1 δ g; positivity)
    _ = _ := by ring

/-! ## 2. Energies of sums -/

lemma isTest_sum' {κ : Type} (s : Finset κ) {f : κ → ℝ × ℝ → ℝ} (hf : ∀ l, IsTest (f l)) :
    IsTest (fun x => ∑ l ∈ s, f l x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isTest_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a).add ih

lemma En_sum_le {κ : Type} [Fintype κ] {f : κ → ℝ × ℝ → ℝ} (hf : ∀ l, IsTest (f l)) {δ : ℝ}
    (hδ : 0 ≤ δ) {M : ℝ} (hM : ∀ l, En δ (f l) ≤ M) :
    En δ (fun x => ∑ l, f l x) ≤ (Fintype.card κ : ℝ) ^ 2 * M := by
  have hI : ∀ l, Integrable (fun x => (wt δ x * f l x) ^ 2) cyl := fun l => integrable_wsq (hf l) hδ
  calc En δ (fun x => ∑ l, f l x)
      ≤ ∫ x, (Fintype.card κ : ℝ) * ∑ l, (wt δ x * f l x) ^ 2 ∂cyl := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
          ((integrable_finsetSum _ fun l _ => hI l).const_mul _) (ae_of_all _ fun x => ?_)
        simp only [Finset.mul_sum]
        have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset κ))
          (f := fun l => wt δ x * f l x)
        rwa [Finset.card_univ, Finset.mul_sum] at this
    _ = (Fintype.card κ : ℝ) * ∑ l, En δ (f l) := by
        rw [integral_const_mul, integral_finsetSum _ fun l _ => hI l]; rfl
    _ ≤ (Fintype.card κ : ℝ) * ∑ _l : κ, M := by gcongr with l; exact hM l
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

lemma isTest_mul' {F φ : ℝ × ℝ → ℝ} (hF : SmPer F) (hφ : IsTest φ) :
    IsTest (fun x => F x * φ x) := by
  simpa only [mul_comm] using hφ.mul_smPer hF

/-- A bounded factor. -/
lemma En_bdd_mul_le {u v : ℝ × ℝ → ℝ} {δ L : ℝ} (hδ : 0 ≤ δ) (hv : IsTest v)
    (hu : ∀ x, |u x| ≤ L) : En δ (fun x => u x * v x) ≤ L ^ 2 * En δ v := by
  have := En_mul_le_left (u := u) (ν₁ := 0) (A := L ^ 2) hδ hv fun x => by
    rw [wt_zero, one_mul, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hu x) 2
  rwa [zero_add] at this

/-! ## 3. The class of functions `Ψ(p, t, z)` -/

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ι : Type} [Fintype ι]

/-- Smooth functions `G(p, t, z)`, `1`-periodic in `t`. -/
structure SmT (G : P × ℝ × (ι → ℝ) → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ G
  periodic : ∀ p t z, G (p, t + 1, z) = G (p, t, z)

/-- **The hypothesis on `Ψ`** in blueprint 3.11: smooth on `P × S¹ × ℝ^ι` with `Ψ(p, t, 0) = 0`. -/
structure Nem (F : P × ℝ × (ι → ℝ) → ℝ) : Prop extends SmT F where
  zero : ∀ p t, F (p, t, 0) = 0

/-- The function `(s, t) ↦ G(p, t, φ(s, t))`. -/
def compT (G : P × ℝ × (ι → ℝ) → ℝ) (p : P) (φ : ι → ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  G (p, x.2, fun l => φ l x)

lemma periodic_fderiv' {G : P × ℝ × (ι → ℝ) → ℝ} (hG : ∀ p t z, G (p, t + 1, z) = G (p, t, z))
    (p : P) (t : ℝ) (z : ι → ℝ) : fderiv ℝ G (p, t + 1, z) = fderiv ℝ G (p, t, z) := by
  have e : (fun w => G (w + ((0 : P), (1 : ℝ), (0 : ι → ℝ)))) = G := by
    funext ⟨p, t, z⟩; simpa using hG p t z
  have := fderiv_comp_add_right (𝕜 := ℝ) (f := G) (x := (p, t, z)) ((0 : P), (1 : ℝ), (0 : ι → ℝ))
  rw [e] at this
  simpa using this.symm

/-- The derivative of `G` in a fixed direction. -/
lemma SmT.fderiv_const {G : P × ℝ × (ι → ℝ) → ℝ} (hG : SmT G) (v : P × ℝ × (ι → ℝ)) :
    SmT fun w => fderiv ℝ G w v :=
  ⟨(hG.smooth.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const,
    fun p t z => by rw [periodic_fderiv' hG.periodic]⟩

/-- A continuous function of `(p, t, z)`, periodic in `t`, is bounded for bounded `p`, `z`. -/
lemma exists_bound_periodic {E : Type} [NormedAddCommGroup E] {G : P × ℝ × (ι → ℝ) → E}
    (hG : Continuous G) (hp : ∀ p t z, G (p, t + 1, z) = G (p, t, z)) (ρ M : ℝ) :
    ∃ L, 0 ≤ L ∧ ∀ p t z, ‖p‖ ≤ ρ → ‖z‖ ≤ M → ‖G (p, t, z)‖ ≤ L := by
  have : ProperSpace P := FiniteDimensional.proper ℝ P
  obtain ⟨L, hL⟩ := ((isCompact_closedBall (0 : P) ρ).prod ((isCompact_Icc (a := (0 : ℝ))
    (b := 1)).prod (isCompact_closedBall (0 : ι → ℝ) M))).exists_bound_of_continuousOn
      hG.continuousOn
  refine ⟨max L 0, le_max_right _ _, fun p t z hpρ hz => ?_⟩
  have hper : Function.Periodic (fun t => G (p, t, z)) 1 := fun t => hp p t z
  have e : G (p, t, z) = G (p, Int.fract t, z) := by
    have := hper.sub_zsmul_eq (x := t) ⌊t⌋
    simp only [zsmul_eq_mul, mul_one] at this
    exact this.symm
  rw [e]
  exact (hL _ ⟨by simpa using hpρ, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
    by simpa using hz⟩).trans (le_max_left _ _)

lemma sum_sq_ge (z : ι → ℝ) : ‖z‖ ^ 2 ≤ ∑ l, z l ^ 2 := by
  have h0 : 0 ≤ ∑ l, z l ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have : ‖z‖ ≤ Real.sqrt (∑ l, z l ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun l => ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun l => z l ^ 2)
      (fun i _ => sq_nonneg (z i)) (Finset.mem_univ l))
  calc ‖z‖ ^ 2 ≤ (Real.sqrt (∑ l, z l ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = _ := Real.sq_sqrt h0

/-- Hadamard's bound `|F(p, t, z)| ≤ L ‖z‖`. -/
lemma Nem.exists_lin {F : P × ℝ × (ι → ℝ) → ℝ} (hF : Nem F) (ρ M : ℝ) :
    ∃ L, 0 ≤ L ∧ ∀ p t z, ‖p‖ ≤ ρ → ‖z‖ ≤ M → |F (p, t, z)| ≤ L * ‖z‖ := by
  obtain ⟨L, hL0, hL⟩ := exists_bound_periodic (hF.smooth.continuous_fderiv (by simp))
    (periodic_fderiv' hF.periodic) ρ M
  refine ⟨L, hL0, fun p t z hp hz => ?_⟩
  have hd : ∀ y : ι → ℝ, HasFDerivAt (fun y => F (p, t, y)) ((fderiv ℝ F (p, t, y)).comp
      ((0 : (ι → ℝ) →L[ℝ] P).prod ((0 : (ι → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)))) y :=
    fun y => ((hF.smooth.differentiable (by simp)) (p, t, y)).hasFDerivAt.comp y
      ((hasFDerivAt_const p y).prodMk ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y)))
  have hM : 0 ≤ M := (norm_nonneg _).trans hz
  have := (convex_closedBall (0 : ι → ℝ) M).norm_image_sub_le_of_norm_hasFDerivWithin_le (C := L)
    (fun y _ => (hd y).hasFDerivWithinAt) (fun y hy => ?_)
    (show (0 : ι → ℝ) ∈ Metric.closedBall 0 M by simpa using hM)
    (show z ∈ Metric.closedBall 0 M by simpa using hz)
  · simpa only [hF.zero, sub_zero, Real.norm_eq_abs] using this
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_mul (hL p t y hp (by simpa using hy)) ?_ (norm_nonneg _) hL0).trans
      (mul_one L).le
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    simp [Prod.norm_def]

lemma smPer_compT {G : P × ℝ × (ι → ℝ) → ℝ} (hG : SmT G) (p : P) {φ : ι → ℝ × ℝ → ℝ}
    (hφ : ∀ l, IsTest (φ l)) : SmPer (compT G p φ) :=
  ⟨hG.smooth.comp (contDiff_const.prodMk (contDiff_snd.prodMk
      (contDiff_pi.2 fun l => (hφ l).smooth))),
    fun s t => by simp only [compT, (hφ _).periodic, hG.periodic]⟩

lemma isTest_compT {F : P × ℝ × (ι → ℝ) → ℝ} (hF : Nem F) (p : P) {φ : ι → ℝ × ℝ → ℝ}
    (hφ : ∀ l, IsTest (φ l)) : IsTest (compT F p φ) where
  smooth := (smPer_compT hF.toSmT p hφ).smooth
  periodic := (smPer_compT hF.toSmT p hφ).periodic
  bddSupp := by
    choose R hR using fun l => (hφ l).bddSupp
    refine ⟨∑ l, |R l|, fun s t h => ?_⟩
    have : (fun l => φ l (s, t)) = 0 := by
      funext l
      exact hR l s t (lt_of_le_of_lt ((le_abs_self _).trans
        (Finset.single_le_sum (fun i _ => abs_nonneg (R i)) (Finset.mem_univ l))) h)
    change F (p, t, fun l => φ l (s, t)) = 0
    rw [this, hF.zero]

/-! ## 4. The chain rule -/

/-- The chain rule, with the derivative of `G`. -/
lemma Dv_compT_fderiv {G : P × ℝ × (ι → ℝ) → ℝ} (hG : Differentiable ℝ G) (p : P)
    {φ : ι → ℝ × ℝ → ℝ} (hφ : ∀ l, Differentiable ℝ (φ l)) (v x : ℝ × ℝ) :
    Dv v (compT G p φ) x =
      fderiv ℝ G (p, x.2, fun l => φ l x) (0, v.2, fun l => Dv v (φ l) x) := by
  have hΦ : HasFDerivAt (fun x : ℝ × ℝ => (p, x.2, fun l => φ l x))
      ((0 : ℝ × ℝ →L[ℝ] P).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (ContinuousLinearMap.pi fun l => fderiv ℝ (φ l) x))) x :=
    (hasFDerivAt_const p x).prodMk (hasFDerivAt_snd.prodMk
      (hasFDerivAt_pi.2 fun l => (hφ l x).hasFDerivAt))
  change fderiv ℝ (G ∘ fun x : ℝ × ℝ => (p, x.2, fun l => φ l x)) x v = _
  rw [((hG _).hasFDerivAt.comp x hΦ).fderiv]
  rfl

/-- The derivative of `F(p, t + cθ, z + θζ)` at `θ = 0`, as a function of `(z, ζ)`. -/
def dirF (F : P × ℝ × (ι → ℝ) → ℝ) (c : ℝ) (w : P × ℝ × (ι ⊕ ι → ℝ)) : ℝ :=
  fderiv ℝ F (w.1, w.2.1, fun l => w.2.2 (Sum.inl l)) (0, c, fun l => w.2.2 (Sum.inr l))

/-- For `Ψ(p, t, 0) = 0`, all derivatives in directions `(q, c, 0)` vanish at `z = 0`. -/
lemma Nem.fderiv_zero {F : P × ℝ × (ι → ℝ) → ℝ} (hF : Nem F) (p q : P) (t c : ℝ) :
    fderiv ℝ F (p, t, 0) (q, c, 0) = 0 := by
  have h1 : HasFDerivAt (fun y : P × ℝ => F (y.1, y.2, (0 : ι → ℝ))) ((fderiv ℝ F (p, t, 0)).comp
      ((ContinuousLinearMap.fst ℝ P ℝ).prod ((ContinuousLinearMap.snd ℝ P ℝ).prod 0))) (p, t) :=
    ((hF.smooth.differentiable (by simp)) (p, t, 0)).hasFDerivAt.comp (p, t)
      (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const (0 : ι → ℝ) (p, t))))
  have h2 : (fun y : P × ℝ => F (y.1, y.2, (0 : ι → ℝ))) = fun _ => 0 :=
    funext fun y => hF.zero _ _
  rw [h2] at h1
  have := congrArg (fun L : P × ℝ →L[ℝ] ℝ => L (q, c)) (h1.unique (hasFDerivAt_const 0 (p, t)))
  simpa using this

lemma Nem.dirF {F : P × ℝ × (ι → ℝ) → ℝ} (hF : Nem F) (c : ℝ) : Nem (dirF F c) where
  smooth := by
    unfold SFT.Orbit.dirF
    exact ((hF.smooth.fderiv_right (m := ∞) le_rfl).comp (by fun_prop)).clm_apply (by fun_prop)
  periodic p t z := by
    unfold SFT.Orbit.dirF
    simp only [periodic_fderiv' hF.periodic]
  zero p t := hF.fderiv_zero p 0 t c

/-- **A first derivative of `Ψ(p, t, φ)` is a composition of the same kind**, with the functions
`(φ, ∂φ)`. -/
lemma Dv_compT_eq_dirF {F : P × ℝ × (ι → ℝ) → ℝ} (hF : Nem F) (p : P) {φ : ι → ℝ × ℝ → ℝ}
    (hφ : ∀ l, IsTest (φ l)) (v : ℝ × ℝ) :
    Dv v (compT F p φ) = compT (dirF F v.2) p (Sum.elim φ fun l => Dv v (φ l)) := by
  funext x
  rw [Dv_compT_fderiv (hF.smooth.differentiable (by simp)) p
    (fun l => (hφ l).smooth.differentiable (by simp))]
  rfl

section Partials

variable [DecidableEq ι]

/-- `∂_t G`. -/
def dtF (G : P × ℝ × (ι → ℝ) → ℝ) (w : P × ℝ × (ι → ℝ)) : ℝ := fderiv ℝ G w (0, 1, 0)

/-- `∂G/∂z_l`. -/
def dzF (G : P × ℝ × (ι → ℝ) → ℝ) (l : ι) (w : P × ℝ × (ι → ℝ)) : ℝ :=
  fderiv ℝ G w (0, 0, Pi.single l 1)

lemma Nem.dtF {F : P × ℝ × (ι → ℝ) → ℝ} (hF : Nem F) : Nem (dtF F) :=
  ⟨hF.toSmT.fderiv_const _, fun p t => hF.fderiv_zero p 0 t 1⟩

/-- **The chain rule** `∂ᵥ(G(p, t, φ)) = v₂ ∂_tG(p, t, φ) + ∑ₗ ∂ₗG(p, t, φ) ∂ᵥφₗ`. -/
lemma Dv_compT {G : P × ℝ × (ι → ℝ) → ℝ} (hG : SmT G) (p : P) {φ : ι → ℝ × ℝ → ℝ}
    (hφ : ∀ l, IsTest (φ l)) (v : ℝ × ℝ) :
    Dv v (compT G p φ) = fun x => v.2 * compT (dtF G) p φ x +
      ∑ l, compT (dzF G l) p φ x * Dv v (φ l) x := by
  funext x
  rw [Dv_compT_fderiv (hG.smooth.differentiable (by simp)) p
    (fun l => (hφ l).smooth.differentiable (by simp))]
  have e : ((0 : P), v.2, fun l => Dv v (φ l) x) = v.2 • ((0 : P), (1 : ℝ), (0 : ι → ℝ)) +
      ∑ l, Dv v (φ l) x • ((0 : P), (0 : ℝ), (Pi.single l (1 : ℝ) : ι → ℝ)) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, Prod.fst_sum]
    · funext i
      simp [Finset.sum_apply, Pi.single_apply, Prod.snd_sum]
  rw [e, map_add, map_smul, map_sum]
  simp only [map_smul, smul_eq_mul, compT, dtF, dzF]
  congr 1
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

end Partials

/-! ## 5. The start `k = 2` -/

/-- One of the two coordinate directions. -/
def IsCoord (v : ℝ × ℝ) : Prop := v = (1, 0) ∨ v = (0, 1)

lemma IsCoord.abs_le {v : ℝ × ℝ} (hv : IsCoord v) : |v.2| ≤ 1 := by
  rcases hv with rfl | rfl <;> simp

lemma IsCoord.exists_pD {v : ℝ × ℝ} (hv : IsCoord v) :
    ∃ a b, a + b = 1 ∧ ∀ f, Dv v f = pD a b f := by
  rcases hv with rfl | rfl
  · exact ⟨1, 0, rfl, fun f => rfl⟩
  · exact ⟨0, 1, rfl, fun f => rfl⟩

lemma isTest_Dv {v : ℝ × ℝ} (hv : IsCoord v) {f : ℝ × ℝ → ℝ} (hf : IsTest f) :
    IsTest (Dv v f) := by
  obtain ⟨a, b, -, h⟩ := hv.exists_pD
  rw [h]; exact hf.pD a b

lemma Nsq_Dv_le {v : ℝ × ℝ} (hv : IsCoord v) {f : ℝ × ℝ → ℝ} (hf : IsTest f) (k : ℕ) (δ : ℝ) :
    Nsq k δ (Dv v f) ≤ (idx k).card * Nsq (k + 1) δ f := by
  obtain ⟨a, b, hab, h⟩ := hv.exists_pD
  rw [h]; exact Nsq_pD_le hf (by omega) δ

lemma En_le_Nsq0 (k : ℕ) (δ : ℝ) (f : ℝ × ℝ → ℝ) : En δ f ≤ Nsq k δ f :=
  En_le_Nsq (a := 0) (b := 0) (by omega) δ f

lemma En_const_mul (c δ : ℝ) (f : ℝ × ℝ → ℝ) : En δ (fun x => c * f x) = c ^ 2 * En δ f := by
  rw [En, En, ← integral_const_mul]
  congr 1; funext x; ring

lemma single_le {f : ι → ℝ} (hf : ∀ l, 0 ≤ f l) {R : ℝ} (h : ∑ l, f l ≤ R) (l : ι) : f l ≤ R :=
  (Finset.single_le_sum (fun i _ => hf i) (Finset.mem_univ l)).trans h

/-- The sup bound for a tuple. -/
lemma tuple_norm_le {φ : ι → ℝ × ℝ → ℝ} (hφ : ∀ l, IsTest (φ l)) {k : ℕ} (hk : 2 ≤ k) {δ R : ℝ}
    (hδ : 0 ≤ δ) (h : ∑ l, Nsq k δ (φ l) ≤ R) (x : ℝ × ℝ) :
    ‖(fun l => φ l x)‖ ≤ Real.sqrt (K0 * R) :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun l => by
    rw [Real.norm_eq_abs]
    exact abs_le_of_Nsq (hφ l) hk hδ (single_le (fun i => Nsq_nonneg k δ (φ i)) h l) x

/-- Order `0`. -/
lemma En_compT_le {F : P × ℝ × (ι → ℝ) → ℝ} (hF : Nem F) {δ : ℝ} (hδ : 0 ≤ δ) (ρ R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ p : P, ‖p‖ ≤ ρ → ∀ φ : ι → ℝ × ℝ → ℝ, (∀ l, IsTest (φ l)) →
      ∑ l, Nsq 2 δ (φ l) ≤ R → En δ (compT F p φ) ≤ C := by
  obtain ⟨L, hL0, hL⟩ := hF.exists_lin ρ (Real.sqrt (K0 * R))
  refine ⟨L ^ 2 * max R 0, by positivity, fun p hp φ hφ hR => ?_⟩
  have hI : ∀ l, Integrable (fun x => (wt δ x * φ l x) ^ 2) cyl := fun l => integrable_wsq (hφ l) hδ
  calc En δ (compT F p φ) ≤ ∫ x, L ^ 2 * ∑ l, (wt δ x * φ l x) ^ 2 ∂cyl := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
          ((integrable_finsetSum _ fun l _ => hI l).const_mul _) (ae_of_all _ fun x => ?_)
        have h1 := hL p x.2 (fun l => φ l x) hp (tuple_norm_le hφ le_rfl hδ hR x)
        have h2 : (compT F p φ x) ^ 2 ≤ L ^ 2 * ∑ l, φ l x ^ 2 := by
          calc (compT F p φ x) ^ 2 = |compT F p φ x| ^ 2 := (sq_abs _).symm
            _ ≤ (L * ‖(fun l => φ l x)‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
            _ = L ^ 2 * ‖(fun l => φ l x)‖ ^ 2 := mul_pow _ _ _
            _ ≤ _ := mul_le_mul_of_nonneg_left (sum_sq_ge _) (sq_nonneg _)
        calc (wt δ x * compT F p φ x) ^ 2 = wt δ x ^ 2 * (compT F p φ x) ^ 2 := mul_pow _ _ _
          _ ≤ wt δ x ^ 2 * (L ^ 2 * ∑ l, φ l x ^ 2) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
          _ = _ := by
              simp only [Finset.mul_sum]
              exact Finset.sum_congr rfl fun l _ => by ring
    _ = L ^ 2 * ∑ l, En δ (φ l) := by
        rw [integral_const_mul, integral_finsetSum _ fun l _ => hI l]; rfl
    _ ≤ L ^ 2 * max R 0 := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ (hR.trans (le_max_left _ _))) (sq_nonneg _)
        exact Finset.sum_le_sum fun l _ => En_le_Nsq0 2 δ _

/-- Order `1`. -/
lemma En_Dv_compT_le {F : P × ℝ × (ι → ℝ) → ℝ} (hF : Nem F) {δ : ℝ} (hδ : 0 ≤ δ) (ρ R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ p : P, ‖p‖ ≤ ρ → ∀ φ : ι → ℝ × ℝ → ℝ, (∀ l, IsTest (φ l)) →
      ∑ l, Nsq 2 δ (φ l) ≤ R → ∀ v, IsCoord v → En δ (Dv v (compT F p φ)) ≤ C := by
  classical
  obtain ⟨C₀, hC₀, h₀⟩ := En_compT_le hF.dtF hδ ρ R
  choose L hL0 hL using fun l => exists_bound_periodic
    (hF.toSmT.fderiv_const (0, 0, Pi.single l 1)).smooth.continuous
    (hF.toSmT.fderiv_const (0, 0, Pi.single l 1)).periodic ρ (Real.sqrt (K0 * R))
  set S := ∑ l, L l
  have hS : ∀ l, L l ≤ S := single_le hL0 le_rfl
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun l _ => hL0 l
  refine ⟨2 * (C₀ + (Fintype.card ι : ℝ) ^ 2 * (S ^ 2 * ((idx 1).card * max R 0))), by positivity,
    fun p hp φ hφ hR v hv => ?_⟩
  have t1 : IsTest fun x => v.2 * compT (dtF F) p φ x := (isTest_compT hF.dtF p hφ).const_mul _
  have t2 : ∀ l, IsTest fun x => compT (dzF F l) p φ x * Dv v (φ l) x := fun l =>
    isTest_mul' (smPer_compT (hF.toSmT.fderiv_const _) p hφ) (isTest_Dv hv (hφ l))
  rw [Dv_compT hF.toSmT p hφ v]
  refine (En_add_le t1 (isTest_sum' _ t2) hδ).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
  · rw [En_const_mul]
    have h1 := h₀ p hp φ hφ hR
    have h2 : v.2 ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hv.abs_le
    nlinarith [En_nonneg δ (compT (dtF F) p φ)]
  · refine En_sum_le t2 hδ fun l => ?_
    refine (En_bdd_mul_le hδ (isTest_Dv hv (hφ l)) (L := S) fun x =>
      (hL l p x.2 _ hp (tuple_norm_le hφ le_rfl hδ hR x)).trans (hS l)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    refine (En_le_Nsq0 1 δ _).trans ((Nsq_Dv_le hv (hφ l) 1 δ).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact (single_le (fun i => Nsq_nonneg 2 δ (φ i)) hR l).trans (le_max_left _ _)

/-- Order `2`; the products `∂φ_m ∂φ_l` are bounded by Ladyzhenskaya's inequality. -/
lemma En_Dv_Dv_compT_le {F : P × ℝ × (ι → ℝ) → ℝ} (hF : Nem F) {δ : ℝ} (hδ : 0 ≤ δ) (ρ R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ p : P, ‖p‖ ≤ ρ → ∀ φ : ι → ℝ × ℝ → ℝ, (∀ l, IsTest (φ l)) →
      ∑ l, Nsq 2 δ (φ l) ≤ R → ∀ v w, IsCoord v → IsCoord w →
        En δ (Dv w (Dv v (compT F p φ))) ≤ C := by
  classical
  obtain ⟨C₀, hC₀, h₀⟩ := En_Dv_compT_le hF.dtF hδ ρ R
  have hz : ∀ l, SmT (dzF F l) := fun l => hF.toSmT.fderiv_const _
  -- bounds for the coefficients
  choose L hL0 hL using fun l => exists_bound_periodic (hz l).smooth.continuous
    (hz l).periodic ρ (Real.sqrt (K0 * R))
  choose L' hL'0 hL' using fun l => exists_bound_periodic
    ((hz l).fderiv_const (0, 1, 0)).smooth.continuous
    ((hz l).fderiv_const (0, 1, 0)).periodic ρ (Real.sqrt (K0 * R))
  choose L₂ hL₂0 hL₂ using fun q : ι × ι => exists_bound_periodic
    ((hz q.1).fderiv_const (0, 0, Pi.single q.2 1)).smooth.continuous
    ((hz q.1).fderiv_const (0, 0, Pi.single q.2 1)).periodic ρ (Real.sqrt (K0 * R))
  set S := ∑ l, L l + ∑ l, L' l + ∑ q, L₂ q
  have s1 : 0 ≤ ∑ l, L l := Finset.sum_nonneg fun l _ => hL0 l
  have s2 : 0 ≤ ∑ l, L' l := Finset.sum_nonneg fun l _ => hL'0 l
  have s3 : 0 ≤ ∑ q, L₂ q := Finset.sum_nonneg fun l _ => hL₂0 l
  have hS : ∀ l, L l ≤ S := fun l => (single_le hL0 le_rfl l).trans (by linarith)
  have hS' : ∀ l, L' l ≤ S := fun l => (single_le hL'0 le_rfl l).trans (by linarith)
  have hS₂ : ∀ q, L₂ q ≤ S := fun q => (single_le hL₂0 le_rfl q).trans (by linarith)
  have hS0 : 0 ≤ S := by positivity
  set B : ℝ := (idx 1).card * max R 0
  have hB0 : 0 ≤ B := by positivity
  set N : ℝ := (Fintype.card ι : ℝ) ^ 2
  have hN0 : 0 ≤ N := by positivity
  set T : ℝ := 2 * (2 * (S ^ 2 * B + N * (S ^ 2 * (6 * B * B))) + S ^ 2 * ((idx 0).card * B))
  have hT0 : 0 ≤ T := by positivity
  refine ⟨2 * (C₀ + N * T), by positivity, fun p hp φ hφ hR v w hv hw => ?_⟩
  have hsup := fun x => tuple_norm_le hφ le_rfl hδ hR x
  have hNl : ∀ {u}, IsCoord u → ∀ l, Nsq 1 δ (Dv u (φ l)) ≤ B := fun hu l =>
    (Nsq_Dv_le hu (hφ l) 1 δ).trans (mul_le_mul_of_nonneg_left
      ((single_le (fun i => Nsq_nonneg 2 δ (φ i)) hR l).trans (le_max_left _ _))
      (Nat.cast_nonneg _))
  have hg : ∀ l, IsTest (Dv v (φ l)) := fun l => isTest_Dv hv (hφ l)
  have hgw : ∀ l, IsTest (Dv w (φ l)) := fun l => isTest_Dv hw (hφ l)
  have ha : ∀ l, SmPer (compT (dzF F l) p φ) := fun l => smPer_compT (hz l) p hφ
  -- the terms
  have t1 : IsTest (Dv w (compT (dtF F) p φ)) := isTest_Dv hw (isTest_compT hF.dtF p hφ)
  set f1 : ι → ℝ × ℝ → ℝ := fun l x => (w.2 * compT (dtF (dzF F l)) p φ x) * Dv v (φ l) x
  set f2 : ι → ι → ℝ × ℝ → ℝ := fun l m x =>
    compT (dzF (dzF F l) m) p φ x * (Dv w (φ m) x * Dv v (φ l) x)
  set f3 : ι → ℝ × ℝ → ℝ := fun l x => compT (dzF F l) p φ x * Dv w (Dv v (φ l)) x
  have hf1 : ∀ l, IsTest (f1 l) := fun l => by
    have h := (isTest_mul' (smPer_compT ((hz l).fderiv_const (0, 1, 0)) p hφ) (hg l)).const_mul w.2
    refine (funext fun x => ?_ : f1 l = _) ▸ h
    simp only [f1]; rw [mul_assoc]; rfl
  have hf2 : ∀ l m, IsTest (f2 l m) := fun l m =>
    isTest_mul' (smPer_compT ((hz l).fderiv_const _) p hφ) (isTest_mul (hgw m) (hg l))
  have hf3 : ∀ l, IsTest (f3 l) := fun l => isTest_mul' (ha l) (isTest_Dv hw (hg l))
  have e : Dv w (Dv v (compT F p φ)) = fun x => v.2 * Dv w (compT (dtF F) p φ) x +
      ∑ l, ((f1 l x + ∑ m, f2 l m x) + f3 l x) := by
    have t2 : ∀ l, IsTest fun x => compT (dzF F l) p φ x * Dv v (φ l) x := fun l =>
      isTest_mul' (ha l) (hg l)
    have hd1 := (isTest_compT hF.dtF p hφ).smooth.differentiable (by simp)
    have h1 : Dv w (fun x => v.2 * compT (dtF F) p φ x) =
        fun x => v.2 * Dv w (compT (dtF F) p φ) x := by
      have := Dv_sum ({()} : Finset Unit) (fun _ => v.2) (fun _ => compT (dtF F) p φ)
        (fun _ => hd1) w
      simpa only [Finset.sum_singleton] using this
    have h2 : Dv w (fun x => ∑ l, compT (dzF F l) p φ x * Dv v (φ l) x) =
        fun x => ∑ l, Dv w (fun x => compT (dzF F l) p φ x * Dv v (φ l) x) x := by
      have := Dv_sum (Finset.univ : Finset ι) (fun _ => (1 : ℝ))
        (fun l x => compT (dzF F l) p φ x * Dv v (φ l) x)
        (fun l => (t2 l).smooth.differentiable (by simp)) w
      simpa only [one_mul] using this
    rw [Dv_compT hF.toSmT p hφ v, Dv_add (((isTest_compT hF.dtF p hφ).const_mul
      v.2).smooth.differentiable (by simp)) ((isTest_sum' _ t2).smooth.differentiable (by simp)),
      h1, h2]
    funext x
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Dv_mul ((ha l).smooth.differentiable (by simp)) ((hg l).smooth.differentiable (by simp)),
      Dv_compT (hz l) p hφ w]
    simp only [f1, f2, f3, add_mul, Finset.sum_mul]
    congr 2
    exact Finset.sum_congr rfl fun m _ => by ring
  have hs2 : ∀ l, IsTest fun x => ∑ m, f2 l m x := fun l => isTest_sum' _ (hf2 l)
  have hs12 : ∀ l, IsTest fun x => f1 l x + ∑ m, f2 l m x := fun l => (hf1 l).add (hs2 l)
  have hsa : ∀ l, IsTest fun x => (f1 l x + ∑ m, f2 l m x) + f3 l x := fun l =>
    (hs12 l).add (hf3 l)
  -- the bounds
  have b1 : ∀ l, En δ (f1 l) ≤ S ^ 2 * B := fun l => by
    refine (En_bdd_mul_le hδ (hg l) (L := S) fun x => ?_).trans
      (mul_le_mul_of_nonneg_left ((En_le_Nsq0 1 δ _).trans (hNl hv l)) (sq_nonneg _))
    rw [abs_mul]
    have h1 : |compT (dtF (dzF F l)) p φ x| ≤ S := (hL' l p x.2 _ hp (hsup x)).trans (hS' l)
    calc |w.2| * |compT (dtF (dzF F l)) p φ x| ≤ 1 * S :=
          mul_le_mul hw.abs_le h1 (abs_nonneg _) zero_le_one
      _ = S := one_mul S
  have b2 : ∀ l m, En δ (f2 l m) ≤ S ^ 2 * (6 * B * B) := fun l m => by
    refine (En_bdd_mul_le hδ (isTest_mul (hgw m) (hg l)) (L := S) fun x =>
      (hL₂ (l, m) p x.2 _ hp (hsup x)).trans (hS₂ (l, m))).trans
      (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    refine (En_mul_le_ladyzhenskaya (hgw m) (hg l) hδ).trans ?_
    have h1 : Nsq 1 0 (Dv w (φ m)) ≤ B := (Nsq_mono_wt le_rfl hδ 1 (hgw m)).trans (hNl hw m)
    have h2 := hNl hv l
    have := Nsq_nonneg 1 δ (Dv v (φ l))
    gcongr
  have b3 : ∀ l, En δ (f3 l) ≤ S ^ 2 * ((idx 0).card * B) := fun l => by
    refine (En_bdd_mul_le hδ (isTest_Dv hw (hg l)) (L := S) fun x =>
      (hL l p x.2 _ hp (hsup x)).trans (hS l)).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    exact (En_le_Nsq0 0 δ _).trans ((Nsq_Dv_le hw (hg l) 0 δ).trans
      (mul_le_mul_of_nonneg_left (hNl hv l) (Nat.cast_nonneg _)))
  have b : ∀ l, En δ (fun x => (f1 l x + ∑ m, f2 l m x) + f3 l x) ≤ T := fun l => by
    refine (En_add_le (hs12 l) (hf3 l) hδ).trans ?_
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ (b3 l)) (by norm_num)
    refine (En_add_le (hf1 l) (hs2 l) hδ).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add (b1 l) (En_sum_le (hf2 l) hδ (b2 l)))
      (by norm_num)
  rw [e]
  refine (En_add_le (t1.const_mul v.2) (isTest_sum' _ hsa) hδ).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ (En_sum_le hsa hδ b)) (by norm_num)
  rw [En_const_mul]
  have h1 := h₀ p hp φ hφ hR w hw
  have h2 : v.2 ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hv.abs_le
  nlinarith [En_nonneg δ (Dv w (compT (dtF F) p φ))]

/-! ## 6. The estimate -/

/-- The composition is bounded in `H^{k,δ}` on bounded sets of parameters and test functions. -/
def BddComp (k : ℕ) (δ : ℝ) (F : P × ℝ × (ι → ℝ) → ℝ) : Prop :=
  ∀ ρ R : ℝ, ∃ C, 0 ≤ C ∧ ∀ p : P, ‖p‖ ≤ ρ → ∀ φ : ι → ℝ × ℝ → ℝ, (∀ l, IsTest (φ l)) →
    ∑ l, Nsq k δ (φ l) ≤ R → Nsq k δ (compT F p φ) ≤ C

lemma bddComp_two {F : P × ℝ × (ι → ℝ) → ℝ} (hF : Nem F) {δ : ℝ} (hδ : 0 ≤ δ) :
    BddComp 2 δ F := by
  intro ρ R
  obtain ⟨C₀, h₀, H₀⟩ := En_compT_le hF hδ ρ R
  obtain ⟨C₁, h₁, H₁⟩ := En_Dv_compT_le hF hδ ρ R
  obtain ⟨C₂, h₂, H₂⟩ := En_Dv_Dv_compT_le hF hδ ρ R
  set D : ℝ := (idx (0 + 1)).card * (C₁ + (idx 0).card * C₂ + (idx 0).card * C₂)
  refine ⟨(idx (1 + 1)).card * (C₀ + D + D), by positivity, fun p hp φ hφ hR => ?_⟩
  have hT := isTest_compT hF p hφ
  have h1 : ∀ v, IsCoord v → Nsq 1 δ (Dv v (compT F p φ)) ≤ D := fun v hv => by
    refine (Nsq_succ_le (isTest_Dv hv hT).smooth 0 δ).trans ?_
    refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add (H₁ p hp φ hφ hR v hv) ?_) ?_)
      (Nat.cast_nonneg _)
    · exact (Nsq_zero_le _ δ).trans (mul_le_mul_of_nonneg_left
        (H₂ p hp φ hφ hR v (1, 0) hv (Or.inl rfl)) (Nat.cast_nonneg _))
    · exact (Nsq_zero_le _ δ).trans (mul_le_mul_of_nonneg_left
        (H₂ p hp φ hφ hR v (0, 1) hv (Or.inr rfl)) (Nat.cast_nonneg _))
  refine (Nsq_succ_le hT.smooth 1 δ).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (H₀ p hp φ hφ hR)
    (h1 (1, 0) (Or.inl rfl))) (h1 (0, 1) (Or.inr rfl))) (Nat.cast_nonneg _)

/-- **The estimate behind blueprint 3.11**: for `k ≥ 2`, `δ ≥ 0` and `Ψ` smooth with
`Ψ(p, t, 0) = 0`, the function `Ψ(p, t, φ)` is bounded in `H^{k,δ}` for `‖p‖ ≤ ρ` and `φ` in a
bounded set of `H^{k,δ}`. -/
theorem bddComp {δ : ℝ} (hδ : 0 ≤ δ) : ∀ (k : ℕ), 2 ≤ k → ∀ {ι : Type} [Fintype ι]
    {F : P × ℝ × (ι → ℝ) → ℝ}, Nem F → BddComp k δ F := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => intro ι _ F hF; exact bddComp_two hF hδ
  | succ k hk ih =>
    intro ι _ F hF ρ R
    set R' : ℝ := R + (idx k).card * R
    obtain ⟨C₀, h₀, H₀⟩ := ih hF ρ R
    obtain ⟨C₁, h₁, H₁⟩ := ih (hF.dirF 0) ρ R'
    obtain ⟨C₂, h₂, H₂⟩ := ih (hF.dirF 1) ρ R'
    refine ⟨(idx (k + 1)).card * (C₀ + C₁ + C₂), by positivity, fun p hp φ hφ hR => ?_⟩
    have hRk : ∑ l, Nsq k δ (φ l) ≤ R :=
      (Finset.sum_le_sum fun l _ => Nsq_mono k.le_succ δ (φ l)).trans hR
    have key : ∀ v, IsCoord v → (∀ l, IsTest (Sum.elim φ (fun l => Dv v (φ l)) l)) ∧
        ∑ l, Nsq k δ (Sum.elim φ (fun l => Dv v (φ l)) l) ≤ R' := fun v hv => by
      refine ⟨fun l => ?_, ?_⟩
      · rcases l with l | l
        · exact hφ l
        · exact isTest_Dv hv (hφ l)
      · rw [Fintype.sum_sum_type]
        refine add_le_add hRk ?_
        refine (Finset.sum_le_sum fun l _ => Nsq_Dv_le hv (hφ l) k δ).trans ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg _)
    refine (Nsq_succ_le (isTest_compT hF p hφ).smooth k δ).trans
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) (Nat.cast_nonneg _))
    · exact (En_le_Nsq0 k δ _).trans (H₀ p hp φ hφ hRk)
    · rw [Ds_eq_Dv, Dv_compT_eq_dirF hF p hφ]
      exact H₁ p hp _ (key _ (Or.inl rfl)).1 (key _ (Or.inl rfl)).2
    · rw [Dt_eq_Dv, Dv_compT_eq_dirF hF p hφ]
      exact H₂ p hp _ (key _ (Or.inr rfl)).1 (key _ (Or.inr rfl)).2

end SFT.Orbit
