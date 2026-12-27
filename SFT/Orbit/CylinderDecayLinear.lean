import SFT.Fredholm.NegativeWeight
import GWMemoir.General.HolomorphicNormalForm
import GWMemoir.GluingUniformConst

/-!
# `∂_s + J ∂_t + S(t)` on `ℝ × S¹`: a pointwise estimate which allows exponential growth

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.16 and (4.9) (the case `S = 0`); Fish–Hofer, *Lectures
on Polyfolds and Symplectic Field Theory*, §18.3 (the asymptotic operator of a periodic orbit).

`A = -J ∂_t - S(t)`, and `0` is the only possible point of the spectrum of `A` in `[-δ, δ]`; `0 ≤ μ < δ`.

* **`exists_growth_estimate`**: there is a constant `C` such that for every `c` and every smooth `u : ℝ × S¹ → V` with compact support: if
  `|(∂_s + J ∂_t + S) u| ≤ M e^{μ|s - c|}`, then `|u - κ| ≤ C M e^{δ|s - c|}` for some `κ ∈ ker A`.  The constant does not depend on `c` or on the support.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Module MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg GWMemoir.NegWeight SFT.Fredholm
open GWMemoir.General (exists_value_estimate)

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT.CylDecay

/-! ## 1. Balls and the cylinder -/

/-- The integral of a periodic function over a ball of radius `≤ 1` is at most twice the integral over a part of the cylinder. -/
theorem integral_ball_le {g : ℝ × ℝ → ℝ} (hg : Continuous g) (h0 : ∀ x, 0 ≤ g x) (hp : ∀ s t, g (s, t + 1) = g (s, t)) (c : ℂ) {r : ℝ} (hr : r ≤ 1) :
    ∫ z in ball c r, g (z.re, z.im) ≤ 2 * ∫ x in {x : ℝ × ℝ | |x.1 - c.re| ≤ 1}, g x ∂cyl := by
  set I : Set ℝ := Icc (c.re - 1) (c.re + 1) with hI
  set K : Set ℝ := Ioc (c.im - 1) (c.im - 1 + 2) with hK
  have e1 : ball c r ⊆ Complex.measurableEquivRealProd ⁻¹' (I ×ˢ K) := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz
    have h1 := abs_lt.1 ((Complex.abs_re_le_norm (z - c)).trans_lt (hz.trans_le hr))
    have h2 := abs_lt.1 ((Complex.abs_im_le_norm (z - c)).trans_lt (hz.trans_le hr))
    simp only [Complex.sub_re, Complex.sub_im] at h1 h2
    exact ⟨⟨by change c.re - 1 ≤ z.re; linarith, by change z.re ≤ c.re + 1; linarith⟩,
      ⟨by change c.im - 1 < z.im; linarith, by change z.im ≤ c.im - 1 + 2; linarith⟩⟩
  have hint : IntegrableOn g (I ×ˢ K) := (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Subset.rfl Ioc_subset_Icc_self)
  have hmp := Complex.volume_preserving_equiv_real_prod
  have e2 : ∫ z in Complex.measurableEquivRealProd ⁻¹' (I ×ˢ K), g (z.re, z.im) = ∫ x in I ×ˢ K, g x :=
    hmp.setIntegral_preimage_emb Complex.measurableEquivRealProd.measurableEmbedding g _
  have hint' : IntegrableOn (fun z : ℂ => g (z.re, z.im)) (Complex.measurableEquivRealProd ⁻¹' (I ×ˢ K)) :=
    (hmp.integrableOn_comp_preimage Complex.measurableEquivRealProd.measurableEmbedding).2 hint
  refine (setIntegral_mono_set hint' (ae_of_all _ fun z => h0 _) (LE.le.eventuallyLE e1)).trans ?_
  rw [e2]
  have e3 : ∫ x in I ×ˢ K, g x = ∫ s in I, ∫ t in K, g (s, t) := by
    rw [Measure.volume_eq_prod]; exact setIntegral_prod _ (by rwa [Measure.volume_eq_prod] at hint)
  have e4 : {x : ℝ × ℝ | |x.1 - c.re| ≤ 1} = I ×ˢ univ := by
    ext x; simp only [mem_ofPred_eq, mem_prod, mem_univ, and_true, hI, mem_Icc, abs_le]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have e5 : cyl.restrict (I ×ˢ univ) = (volume.restrict I).prod (volume.restrict (Ioc (0 : ℝ) 1)) := by
    rw [cyl, ← Measure.prod_restrict, Measure.restrict_univ]
  have hint3 : Integrable g ((volume.restrict I).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Subset.rfl Ioc_subset_Icc_self)
  rw [e3, e4, e5, integral_prod _ hint3, ← integral_const_mul]
  refine le_of_eq (integral_congr_ae (ae_of_all _ fun s => ?_))
  have hper : Function.Periodic (fun t => g (s, t)) 1 := fun t => hp s t
  have hc : Continuous fun t => g (s, t) := by fun_prop
  change ∫ t in K, g (s, t) = 2 * ∫ t in Ioc (0 : ℝ) 1, g (s, t)
  rw [hK, ← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (b := c.im - 1 + 1) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have a1 := hper.intervalIntegral_add_eq (c.im - 1) 0
  have a2 := hper.intervalIntegral_add_eq (c.im - 1 + 1) 0
  rw [show c.im - 1 + 1 + 1 = c.im - 1 + 2 by ring] at a2
  rw [a1, a2, zero_add]; ring

/-- `∫ e^{-2a|s - c|}` over the cylinder does not depend on `c`. -/
theorem integrable_exp_abs {a : ℝ} (ha : 0 < a) (c : ℝ) : Integrable (fun x : ℝ × ℝ => Real.exp (-(a * |x.1 - c|))) cyl ∧
    ∫ x, Real.exp (-(a * |x.1 - c|)) ∂cyl = ∫ x, Real.exp (-(a * |x.1|)) ∂cyl := by
  have h1 : Integrable (fun s : ℝ => Real.exp (-(a * |s|))) := by
    simpa only [neg_mul] using integrable_exp_neg_abs ha
  have h2 : Integrable (fun s : ℝ => Real.exp (-(a * |s - c|))) := h1.comp_sub_right c
  constructor
  · exact h2.comp_fst (volume.restrict (Ioc (0 : ℝ) 1))
  · have e : ∀ f : ℝ → ℝ, ∫ x, f x.1 ∂cyl = ∫ s, f s := fun f => by
      have := integral_prod_mul (μ := volume) (ν := volume.restrict (Ioc (0 : ℝ) 1)) f (fun _ => (1 : ℝ))
      simpa [cyl] using this
    rw [e fun s => Real.exp (-(a * |s - c|)), e fun s => Real.exp (-(a * |s|))]
    exact integral_sub_right_eq_self (fun s => Real.exp (-(a * |s|))) c

/-! ## 2. The estimate in the weighted norm -/

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J : ComplexStr V} {S : C(S¹, V →L[ℝ] V)}

variable (J S) in
/-- `∂_s u + J ∂_t u + S(t) u`. -/
def lin (u : ℝ × ℝ → V) (p : ℝ × ℝ) : V := fderiv ℝ u p (1, 0) + J.J (fderiv ℝ u p (0, 1)) + S (p.2 : S¹) (u p)

/-- `u` is smooth, `1`-periodic in `t`, with bounded support in `s`. -/
structure IsCpt (u : ℝ × ℝ → V) : Prop where
  smooth : ContDiff ℝ ∞ u
  per : ∀ s t, u (s, t + 1) = u (s, t)
  supp : ∃ R, ∀ s t, R < |s| → u (s, t) = 0

theorem IsCpt.isTest {u : ℝ × ℝ → V} (h : IsCpt u) (v : V) : IsTest fun x => ⟪v, u x⟫ where
  smooth := contDiff_const.inner ℝ h.smooth
  periodic s t := by simp only [h.per]
  bddSupp := h.supp.imp fun R hR s t hs => by rw [hR s t hs, inner_zero_right]

theorem memLp_wt_of_isTest {φ : ℝ × ℝ → ℝ} (h : IsTest φ) (δ c : ℝ) : MemLp (fun x => negW_wt δ c x * φ x) 2 cyl := by
  obtain ⟨B, hB⟩ : ∃ B, ∀ x, |negW_wt δ c x| ≤ B * Real.exp (-δ * |x.1|) := ⟨Real.exp (|δ| * |c|), fun x => by
    rw [abs_of_pos (negW_wt_pos _ _ _), negW_wt, ← Real.exp_add, Real.exp_le_exp]
    have h1 := abs_abs_sub_abs_le_abs_sub x.1 (x.1 - c)
    rw [sub_sub_cancel] at h1
    have h2 : δ * (|x.1| - |x.1 - c|) ≤ |δ| * |c| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
    linarith⟩
  refine (h.memLp_wt (-δ)).of_le_mul (c := B) ((continuous_negW_wt δ c).aestronglyMeasurable.mul (h.memLp 2).1) (ae_of_all _ fun x => ?_)
  rw [norm_mul, norm_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((hB x).trans (le_of_eq ?_)) (norm_nonneg _)
  rw [wt, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- **The estimate in the norm of `H^{1,-δ}_c`**, for smooth maps. -/
theorem exists_weighted_estimate (hS : IsSymm S) (hs : IsLoopSmooth S) {μ δ : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ < δ) (h0 : ∀ ν ∈ specSet (asymOp J S), |ν| ≤ δ → ν = 0) :
    ∃ C, 0 < C ∧ ∀ (c : ℝ) (u : ℝ × ℝ → V) (M : ℝ), IsCpt u → 0 ≤ M → (∀ p, ‖lin J S u p‖ ≤ M * Real.exp (μ * |p.1 - c|)) →
      ∃ κ ∈ kerLoops J S, Integrable (fun x : ℝ × ℝ => ‖u x - κ (x.2 : S¹)‖ ^ 2 * Real.exp (-2 * δ * |x.1 - c|)) cyl ∧
        ∫ x : ℝ × ℝ, ‖u x - κ (x.2 : S¹)‖ ^ 2 * Real.exp (-2 * δ * |x.1 - c|) ∂cyl ≤ (C * M) ^ 2 := by
  classical
  have hδ0 : 0 < δ := hμ0.trans_lt hμ
  set n := finrank ℝ V
  let b : OrthonormalBasis (Fin n) ℝ V := stdOrthonormalBasis ℝ V
  have hβ := isCutoff_stdCutoff
  obtain ⟨C, hC, hU⟩ := dNeg_uniform (b := b) (J := J) (k := 0) hδ0 h0 hS hs hβ
  set K := ∫ x : ℝ × ℝ, Real.exp (-(2 * (δ - μ) * |x.1|)) ∂cyl with hK
  have hK0 : 0 ≤ K := integral_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨(n + 1) * C * (Real.sqrt K + 1), by positivity, fun c u M hu hM h => ?_⟩
  have hT : ∀ j, IsTest fun x => ⟪b j, u x⟫ := fun j => hu.isTest (b j)
  let g : Fin n → CylinderSobolev.idx 1 → ℝ × ℝ → ℝ := fun j p => pD p.1.1 p.1.2 fun x => ⟪b j, u x⟫
  have hgT : ∀ j p, IsTest (g j p) := fun j p => (hT j).pD _ _
  have hwd : ∀ j (p : CylinderSobolev.idx 1), HasWeakDeriv p.1.1 p.1.2 (g j (idx0 1)) (g j p) := fun j p => (hT j).smPer.hasWeakDeriv _ _
  let U : Fin n → NegW 1 δ c := fun j => negW_mk (g j) (hwd j) fun p => memLp_wt_of_isTest (hgT j p) δ c
  have hUD : ∀ j p, negW_D (U j) p =ᵐ[cyl] g j p := fun j p => negW_D_mk _ _ _ p
  set f := dNeg b J 0 δ hs hβ hδ0.le c U with hf
  have hfe : ∀ j, negW_fun (f j) =ᵐ[cyl] fun x => ⟪b j, lin J S u x⟫ := fun j => by
    refine (negW_fun_dNeg hs hβ hδ0.le c U j).trans ?_
    have hall : ∀ᵐ x ∂cyl, ∀ l p, negW_D (U l) p x = g l p x := by
      rw [ae_all_iff]; intro l; rw [ae_all_iff]; exact fun p => hUD l p
    filter_upwards [hall] with x hx
    have d1 : ∀ (l : Fin n) (w : ℝ × ℝ), fderiv ℝ (fun x => ⟪b l, u x⟫) x w = ⟪b l, fderiv ℝ u x w⟫ := fun l w => by
      have := ((innerSL ℝ (b l)).hasFDerivAt.comp x (hu.smooth.differentiable (by simp) x).hasFDerivAt).fderiv
      exact congrArg (fun T : ℝ × ℝ →L[ℝ] ℝ => T w) this
    have e1 : ∀ l, negW_fun (U l) x = ⟪b l, u x⟫ := fun l => hx l (idx0 1)
    have e2 : negW_D (U j) (idxS 0) x = ⟪b j, fderiv ℝ u x (1, 0)⟫ := (hx j _).trans (d1 j _)
    have e3 : ∀ l, negW_D (U l) (idxT 0) x = ⟪b l, fderiv ℝ u x (0, 1)⟫ := fun l => (hx l _).trans (d1 l _)
    have e4 : ∀ (A : V →L[ℝ] V) (w : V), ⟪b j, A w⟫ = ∑ l, ⟪b j, A (b l)⟫ * ⟪b l, w⟫ := fun A w => by
      conv_lhs => rw [← b.sum_repr w]
      simp only [map_sum, map_smul, inner_sum, inner_smul_right, b.repr_apply_apply]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [e2, lin, inner_add_right, inner_add_right, e4 J.J, e4 (S (x.2 : S¹)), add_assoc, ← Finset.sum_add_distrib]
    simp only [e1, e3, matJ, matS]
  have hw : ∀ x : ℝ × ℝ, Real.exp (μ * |x.1 - c|) ^ 2 * Real.exp (-2 * δ * |x.1 - c|) = Real.exp (-(2 * (δ - μ) * |x.1 - c|)) := fun x => by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  obtain ⟨iK, eK⟩ := integrable_exp_abs (a := 2 * (δ - μ)) (by linarith) c
  have hidx : ∀ p : CylinderSobolev.idx 0, p = idx0 0 := fun p => by
    have := mem_idx.1 p.2
    exact Subtype.ext (Prod.ext (by change p.1.1 = 0; omega) (by change p.1.2 = 0; omega))
  have hfn : ∀ j, ‖f j‖ ≤ Real.sqrt K * M := fun j => by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [negW_norm_sq_integral, Finset.sum_eq_single (idx0 0) (fun p _ hp => absurd (hidx p) hp) (fun h => absurd (Finset.mem_univ _) h),
      mul_pow, Real.sq_sqrt hK0, hK, ← eK, ← integral_mul_const]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) (iK.mul_const _) ?_
    filter_upwards [hfe j] with x hx
    change |negW_fun (f j) x| ^ 2 * _ ≤ _
    rw [hx, ← hw, sq_abs]
    have h1 : ⟪b j, lin J S u x⟫ ^ 2 ≤ (M * Real.exp (μ * |x.1 - c|)) ^ 2 := by
      refine sq_le_sq' ?_ ?_
      · have := abs_real_inner_le_norm (b j) (lin J S u x); rw [b.norm_eq_one, one_mul] at this
        linarith [neg_abs_le ⟪b j, lin J S u x⟫, h x]
      · have := abs_real_inner_le_norm (b j) (lin J S u x); rw [b.norm_eq_one, one_mul] at this
        linarith [le_abs_self ⟪b j, lin J S u x⟫, h x]
    calc _ ≤ (M * Real.exp (μ * |x.1 - c|)) ^ 2 * Real.exp (-2 * δ * |x.1 - c|) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = _ := by ring
  obtain ⟨q, hq, hUq⟩ := (hU c).2 U
  obtain ⟨κ, hκ, hqκ⟩ := (dNeg_eq_zero_iff hδ0 h0 hS hs hβ c q).1 hq
  have hUq' : ‖U - q‖ ≤ C * (Real.sqrt K * M) := hUq.trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (by positivity)).2 hfn) hC.le)
  have hsub : ∀ j, negW_D ((U - q) j) (idx0 1) =ᵐ[cyl] fun x => ⟪b j, u x - κ (x.2 : S¹)⟫ := fun j => by
    filter_upwards [hUD j (idx0 1), hqκ j, Lp.coeFn_sub ((U j : negW_Amb 1) (idx0 1)) ((q j : negW_Amb 1) (idx0 1))] with x h1 h2 h3
    have e : negW_D ((U - q) j) (idx0 1) x = negW_D (U j) (idx0 1) x - negW_fun (q j) x := by
      change negW_iwt δ c x * ((U j : negW_Amb 1) (idx0 1) - (q j : negW_Amb 1) (idx0 1) : Lp ℝ 2 cyl) x = negW_iwt δ c x * _ - negW_iwt δ c x * _
      rw [h3, Pi.sub_apply, mul_sub]
    rw [e, h1, h2, inner_sub_right]; rfl
  have hj : ∀ j, Integrable (fun x : ℝ × ℝ => ⟪b j, u x - κ (x.2 : S¹)⟫ ^ 2 * Real.exp (-2 * δ * |x.1 - c|)) cyl ∧
      ∫ x : ℝ × ℝ, ⟪b j, u x - κ (x.2 : S¹)⟫ ^ 2 * Real.exp (-2 * δ * |x.1 - c|) ∂cyl ≤ (C * (Real.sqrt K * M)) ^ 2 := fun j => by
    have hae : (fun x => |negW_D ((U - q) j) (idx0 1) x| ^ 2 * Real.exp (-2 * δ * |x.1 - c|)) =ᵐ[cyl]
        fun x : ℝ × ℝ => ⟪b j, u x - κ (x.2 : S¹)⟫ ^ 2 * Real.exp (-2 * δ * |x.1 - c|) := by
      filter_upwards [hsub j] with x hx
      rw [hx, sq_abs]
    constructor
    · refine Integrable.congr ?_ hae
      refine (negW_memLp_D ((U - q) j) (idx0 1)).integrable_sq.congr (ae_of_all _ fun x => ?_)
      change (negW_wt δ c x * _) ^ 2 = _
      dsimp only
      rw [sq_abs, negW_wt, mul_pow, ← Real.exp_nat_mul, mul_comm]; congr 2; push_cast; ring
    · rw [← integral_congr_ae hae]
      have h1 : ‖(U - q) j‖ ^ 2 ≤ (C * (Real.sqrt K * M)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ j).trans hUq') 2
      rw [negW_norm_sq_integral] at h1
      exact (Finset.single_le_sum (f := fun p => ∫ x, |negW_D ((U - q) j) p x| ^ 2 * Real.exp (-2 * δ * |x.1 - c|) ∂cyl)
        (fun p _ => integral_nonneg fun x => by positivity) (Finset.mem_univ (idx0 1))).trans h1
  have hsum : ∀ x : ℝ × ℝ, ‖u x - κ (x.2 : S¹)‖ ^ 2 * Real.exp (-2 * δ * |x.1 - c|) = ∑ j, ⟪b j, u x - κ (x.2 : S¹)⟫ ^ 2 * Real.exp (-2 * δ * |x.1 - c|) := fun x => by
    rw [← Finset.sum_mul, b.sum_sq_inner_right]
  refine ⟨κ, hκ, ?_, ?_⟩
  · simp only [hsum]; exact integrable_finsetSum _ fun j _ => (hj j).1
  · simp only [hsum]
    rw [integral_finsetSum _ fun j _ => (hj j).1]
    refine (Finset.sum_le_sum fun j _ => (hj j).2).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : (C * (Real.sqrt K * M)) ^ 2 ≤ (C * (Real.sqrt K + 1) * M) ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      rw [← mul_assoc]; gcongr; linarith
    have h2 : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    calc (n : ℝ) * (C * (Real.sqrt K * M)) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * (C * (Real.sqrt K + 1) * M) ^ 2 := by gcongr
      _ = _ := by ring

/-! ## 3. The pointwise estimate -/

theorem hasDerivAt_ker {κ : C(S¹, V)} (hκ : κ ∈ kerLoops J S) (t : ℝ) : HasDerivAt (fun t : ℝ => κ (t : S¹)) (J.J (S (t : S¹) (κ (t : S¹)))) t :=
  (mem_kerLoops.1 hκ t).congr_deriv (by rw [zero_smul, add_zero])

theorem contDiff_ker {κ : C(S¹, V)} (hκ : κ ∈ kerLoops J S) : ContDiff ℝ 1 fun t : ℝ => κ (t : S¹) := by
  refine contDiff_one_iff_deriv.2 ⟨fun t => (hasDerivAt_ker hκ t).differentiableAt, ?_⟩
  rw [show deriv (fun t : ℝ => κ (t : S¹)) = fun t : ℝ => J.J (S (t : S¹) (κ (t : S¹))) from funext fun t => (hasDerivAt_ker hκ t).deriv]
  exact J.J.continuous.comp ((S.continuous.comp (AddCircle.continuous_mk' 1)).clm_apply (κ.continuous.comp (AddCircle.continuous_mk' 1)))

/-- **A pointwise estimate for `∂_s + J ∂_t + S(t)` which allows exponential growth.** -/
theorem exists_growth_estimate (hS : IsSymm S) (hs : IsLoopSmooth S) {μ δ : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ < δ) (h0 : ∀ ν ∈ specSet (asymOp J S), |ν| ≤ δ → ν = 0) :
    ∃ C, 0 < C ∧ ∀ (c : ℝ) (u : ℝ × ℝ → V) (M : ℝ), IsCpt u → 0 < M → (∀ p, ‖lin J S u p‖ ≤ M * Real.exp (μ * |p.1 - c|)) →
      ∃ κ ∈ kerLoops J S, ∀ p : ℝ × ℝ, ‖u p - κ (p.2 : S¹)‖ ≤ C * M * Real.exp (δ * |p.1 - c|) := by
  have hδ0 : 0 < δ := hμ0.trans_lt hμ
  obtain ⟨C, hC, h1⟩ := exists_weighted_estimate hS hs hμ0 hμ h0
  obtain ⟨Cv, hCv, hv⟩ := exists_value_estimate J.sq
  obtain ⟨m, hm0, hm⟩ : ∃ m, 0 ≤ m ∧ ∀ x v, ‖S x v‖ ≤ m * ‖v‖ := ⟨‖S‖, norm_nonneg _, fun x v => (S x).le_of_opNorm_le (S.norm_coe_le_norm x) v⟩
  set e := Real.exp δ with he
  have he0 : 0 < e := Real.exp_pos _
  set r := (1 + Cv * e * (m + 1))⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ (by have : 0 ≤ Cv * e * (m + 1) := by positivity
                                                linarith)
  have hrm : Cv * r * e * m ≤ 1 := by
    have : r * (1 + Cv * e * (m + 1)) = 1 := inv_mul_cancel₀ (by positivity)
    nlinarith [mul_nonneg (mul_nonneg hCv he0.le) hr0.le]
  set D := Cv * (r⁻¹ ^ 2 * (5 * (C * e)) + r * e) with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨2 * D + 1, by positivity, fun c u M hu hM h => ?_⟩
  obtain ⟨κ, hκ, hi, hb⟩ := h1 c u M hu hM.le h
  refine ⟨κ, hκ, ?_⟩
  set w : ℝ × ℝ → V := fun p => u p - κ (p.2 : S¹) with hw
  have hκs : ContDiff ℝ 1 fun p : ℝ × ℝ => κ (p.2 : S¹) := (contDiff_ker hκ).comp contDiff_snd
  have hws : ContDiff ℝ 1 w := (hu.smooth.of_le (by simp)).sub hκs
  have hwp : ∀ s t, w (s, t + 1) = w (s, t) := fun s t => by simp only [hw, hu.per, AddCircle.coe_add, AddCircle.coe_period, add_zero]
  -- the equation for `w`
  have heq : ∀ z : ℂ, GWMemoir.dbar J.J (fun z : ℂ => w (z.re, z.im)) z = (1 / 2 : ℝ) • (lin J S u (z.re, z.im) - S (z.im : S¹) (w (z.re, z.im))) := fun z => by
    have a0 : HasFDerivAt (fun z : ℂ => (z.re, z.im)) (Complex.reCLM.prod Complex.imCLM) z := Complex.reCLM.hasFDerivAt.prodMk Complex.imCLM.hasFDerivAt
    have a1 : HasFDerivAt u (fderiv ℝ u (z.re, z.im)) (z.re, z.im) := (hu.smooth.differentiable (by simp) _).hasFDerivAt
    have a2 : HasFDerivAt (fun p : ℝ × ℝ => κ (p.2 : S¹)) ((ContinuousLinearMap.toSpanSingleton ℝ (J.J (S (z.im : S¹) (κ (z.im : S¹))))).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) (z.re, z.im) :=
      HasFDerivAt.comp (g := fun t : ℝ => κ (t : S¹)) (f := Prod.snd) (z.re, z.im) (hasDerivAt_ker hκ z.im).hasFDerivAt hasFDerivAt_snd
    have a3 := ((a1.sub a2).comp z a0).fderiv
    have a4 : ∀ v, fderiv ℝ (fun z : ℂ => w (z.re, z.im)) z v = fderiv ℝ u (z.re, z.im) (v.re, v.im) - v.im • J.J (S (z.im : S¹) (κ (z.im : S¹))) := fun v => congrArg (fun T : ℂ →L[ℝ] V => T v) a3
    rw [GWMemoir.dbar, a4, a4]
    simp only [Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, zero_smul, sub_zero, one_smul, map_sub, J.sq, lin, hw]
    congr 1; abel
  set A := sSup (range fun p : ℝ × ℝ => ‖w p‖ * Real.exp (-(δ * |p.1 - c|))) with hA
  have hbdd : BddAbove (range fun p : ℝ × ℝ => ‖w p‖ * Real.exp (-(δ * |p.1 - c|))) := by
    let b := stdOrthonormalBasis ℝ V
    choose B hB using fun j => (hu.isTest (b j)).bounded
    refine ⟨∑ j, B j + ‖κ‖, ?_⟩
    rintro _ ⟨p, rfl⟩
    have b1 : ‖u p‖ ≤ ∑ j, B j := by
      conv_lhs => rw [← b.sum_repr (u p)]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_smul, b.norm_eq_one, mul_one, b.repr_apply_apply]; exact hB j p
    have b2 : ‖w p‖ ≤ ∑ j, B j + ‖κ‖ := (norm_sub_le _ _).trans (add_le_add b1 (κ.norm_coe_le_norm _))
    have b3 : Real.exp (-(δ * |p.1 - c|)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    exact (mul_le_of_le_one_right (norm_nonneg _) b3).trans b2
  have hAp : ∀ p : ℝ × ℝ, ‖w p‖ ≤ A * Real.exp (δ * |p.1 - c|) := fun p => by
    have := le_csSup hbdd ⟨p, rfl⟩
    dsimp only at this
    rwa [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at this
  have hA0 : 0 ≤ A := by
    have := (norm_nonneg _).trans (hAp (c, 0)); simpa using this
  have hexp : ∀ (z z' : ℂ), z' ∈ closedBall z 1 → Real.exp (δ * |z'.re - c|) ≤ e * Real.exp (δ * |z.re - c|) := fun z z' hz => by
    rw [he, ← Real.exp_add, Real.exp_le_exp]
    rw [mem_closedBall, dist_eq_norm] at hz
    have b1 := (Complex.abs_re_le_norm (z' - z)).trans hz
    rw [Complex.sub_re] at b1
    have b2 : |z'.re - c| ≤ 1 + |z.re - c| := by
      have := abs_add_le (z'.re - z.re) (z.re - c)
      rw [sub_add_sub_cancel] at this; linarith
    nlinarith
  have key : ∀ p : ℝ × ℝ, ‖w p‖ * Real.exp (-(δ * |p.1 - c|)) ≤ D * M + A / 2 := fun p => by
    set z : ℂ := ⟨p.1, p.2⟩ with hz
    set E := Real.exp (δ * |p.1 - c|) with hE
    have hE0 : 0 < E := Real.exp_pos _
    have hB : ∀ z' ∈ closedBall z r, ‖GWMemoir.dbar J.J (fun z : ℂ => w (z.re, z.im)) z'‖ ≤ (1 / 2) * (M * (e * E) + m * (A * (e * E))) := fun z' hz' => by
      have b0 := hexp z z' (closedBall_subset_closedBall hr1 hz')
      rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num)]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ((h _).trans ?_) ((hm _ _).trans ?_))) (by norm_num)
      · refine mul_le_mul_of_nonneg_left (le_trans ?_ b0) hM.le
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hμ.le (abs_nonneg _))
      · exact mul_le_mul_of_nonneg_left ((hAp _).trans (mul_le_mul_of_nonneg_left b0 hA0)) hm0
    have hv1 := hv (fun z : ℂ => w (z.re, z.im)) univ z r hr0 isOpen_univ (subset_univ _)
      (hws.comp (Complex.reCLM.contDiff.prodMk Complex.imCLM.contDiff)).contDiffOn _ hB
    set a := C * M * (e * E) with ha
    have ha0 : 0 < a := by positivity
    have hL : ∫ z' in ball z r, ‖w (z'.re, z'.im)‖ ≤ 5 * a := by
      have hcw : Continuous fun z' : ℂ => w (z'.re, z'.im) := hws.continuous.comp (Complex.continuous_re.prodMk Complex.continuous_im)
      have c1 : ∀ v : V, ‖v‖ ≤ a / 2 + ‖v‖ ^ 2 / (2 * a) := fun v => by
        rw [div_add_div _ _ two_ne_zero (by positivity), le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (‖v‖ - a)]
      have hfin : volume (ball z r) ≠ ⊤ := measure_ball_lt_top.ne
      have i1 : IntegrableOn (fun z' : ℂ => ‖w (z'.re, z'.im)‖) (ball z r) := (hcw.norm.continuousOn.integrableOn_compact (isCompact_closedBall z r)).mono_set ball_subset_closedBall
      have i2 : IntegrableOn (fun z' : ℂ => ‖w (z'.re, z'.im)‖ ^ 2) (ball z r) := ((hcw.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall z r)).mono_set ball_subset_closedBall
      have i3 : IntegrableOn (fun _ : ℂ => a / 2) (ball z r) := integrableOn_const hfin
      have c2 : ∫ z' in ball z r, ‖w (z'.re, z'.im)‖ ^ 2 ≤ 2 * a ^ 2 := by
        refine (integral_ball_le (g := fun p => ‖w p‖ ^ 2) (by have := hws.continuous; fun_prop) (fun _ => by positivity) (fun s t => by rw [hwp]) z hr1).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ zero_le_two
        have c3 : ∀ x ∈ {x : ℝ × ℝ | |x.1 - z.re| ≤ 1}, ‖w x‖ ^ 2 ≤ (e * E) ^ 2 * (‖w x‖ ^ 2 * Real.exp (-2 * δ * |x.1 - c|)) := fun x hx => by
          have c4 := hexp z ⟨x.1, z.im⟩ (by
            rw [mem_closedBall, dist_eq_norm, Complex.norm_def, Complex.normSq_apply]
            simp only [Complex.sub_re, Complex.sub_im, sub_self, mul_zero, add_zero, Real.sqrt_mul_self_eq_abs]; exact hx)
          have c5 : (1 : ℝ) ≤ (e * E) ^ 2 * Real.exp (-2 * δ * |x.1 - c|) := by
            have := pow_le_pow_left₀ (Real.exp_pos _).le c4 2
            calc (1 : ℝ) = Real.exp (δ * |x.1 - c|) ^ 2 * Real.exp (-2 * δ * |x.1 - c|) := by
                  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_zero]; congr 1; push_cast; ring
              _ ≤ _ := mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
          nlinarith [sq_nonneg ‖w x‖]
        have hms : MeasurableSet {x : ℝ × ℝ | |x.1 - z.re| ≤ 1} := (isClosed_le (by fun_prop) continuous_const).measurableSet
        calc ∫ x in {x : ℝ × ℝ | |x.1 - z.re| ≤ 1}, ‖w x‖ ^ 2 ∂cyl
            ≤ ∫ x in {x : ℝ × ℝ | |x.1 - z.re| ≤ 1}, (e * E) ^ 2 * (‖w x‖ ^ 2 * Real.exp (-2 * δ * |x.1 - c|)) ∂cyl :=
              integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity) (hi.const_mul _).integrableOn ((ae_restrict_iff' hms).2 (ae_of_all _ c3))
          _ ≤ ∫ x, (e * E) ^ 2 * (‖w x‖ ^ 2 * Real.exp (-2 * δ * |x.1 - c|)) ∂cyl :=
              setIntegral_le_integral (hi.const_mul _) (ae_of_all _ fun _ => by positivity)
          _ ≤ (e * E) ^ 2 * (C * M) ^ 2 := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hb (by positivity)
          _ = a ^ 2 := by rw [ha]; ring
      have c6 : ∫ _ in ball z r, a / 2 ≤ 2 * a := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Complex.volume_ball]
        have : (ENNReal.ofReal r ^ 2 * (NNReal.pi : ENNReal)).toReal = r ^ 2 * Real.pi := by simp [hr0.le]
        rw [this]
        have h7 : r ^ 2 * Real.pi ≤ 4 := by nlinarith [Real.pi_le_four, Real.pi_pos, sq_nonneg r]
        nlinarith
      have i4 : IntegrableOn (fun z' : ℂ => ‖w (z'.re, z'.im)‖ ^ 2 / (2 * a)) (ball z r) := i2.div_const _
      have i5 : IntegrableOn (fun z' : ℂ => a / 2 + ‖w (z'.re, z'.im)‖ ^ 2 / (2 * a)) (ball z r) := i3.add i4
      have e6 : ∫ z' in ball z r, ‖w (z'.re, z'.im)‖ ^ 2 / (2 * a) = (∫ z' in ball z r, ‖w (z'.re, z'.im)‖ ^ 2) / (2 * a) := integral_div _ _
      calc ∫ z' in ball z r, ‖w (z'.re, z'.im)‖ ≤ ∫ z' in ball z r, (a / 2 + ‖w (z'.re, z'.im)‖ ^ 2 / (2 * a)) :=
            integral_mono i1 i5 fun z' => c1 _
        _ = (∫ _ in ball z r, a / 2) + (∫ z' in ball z r, ‖w (z'.re, z'.im)‖ ^ 2) / (2 * a) := by
            rw [← e6]; exact integral_add i3 i4
        _ ≤ 2 * a + 2 * a ^ 2 / (2 * a) := by gcongr
        _ ≤ 5 * a := by
            have : 2 * a ^ 2 / (2 * a) = a := by field_simp
            linarith
    have hp : w p = w (z.re, z.im) := rfl
    have h5 : ‖w p‖ ≤ (D * M + A / 2) * E := by
      rw [hp]
      refine hv1.trans ?_
      calc _ ≤ Cv * (r⁻¹ ^ 2 * (5 * a) + r * ((1 / 2) * (M * (e * E) + m * (A * (e * E))))) := by gcongr
        _ = (Cv * (r⁻¹ ^ 2 * (5 * (C * e)) + r * e / 2) * M + (Cv * r * e * m) * A / 2) * E := by rw [ha]; ring
        _ ≤ (D * M + 1 * A / 2) * E := by
            have g1 : Cv * (r⁻¹ ^ 2 * (5 * (C * e)) + r * e / 2) ≤ D := by
              rw [hD]
              have : 0 ≤ r * e := by positivity
              exact mul_le_mul_of_nonneg_left (by linarith) hCv
            exact mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right g1 hM.le)
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hrm hA0) zero_le_two)) hE0.le
        _ = _ := by rw [one_mul]
    rwa [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hE0]
  have hA2 : A ≤ D * M + A / 2 := csSup_le (range_nonempty _) (by rintro _ ⟨p, rfl⟩; exact key p)
  intro p
  refine (hAp p).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  nlinarith

end SFT.CylDecay
