import GWMemoir.SobolevAlgebraH

/-!
# The algebra property of `H²(ℝ × S¹)`

`GWMemoir.SobolevAlgebraH` (`SobAlg.exists_mul`) multiplies `H^{m,δ}` with `H^{k,σ}` for `m ≥ 3`,
using only sup bounds: in every term of the Leibniz rule one factor has order `≤ m - 2`.  At the
borderline order `m = k = 2` the mixed terms `∂φ · ∂ψ` (one derivative on each factor) have no
sup bound; they are controlled by the Ladyzhenskaya inequality on the cylinder.

* `ncFR_lady` (Ladyzhenskaya, bilinear form): for test functions `f, g`,
  `∫ f² g² ≤ (∫ f² + ∫ (∂_s f)²) · (2 ∫ g² + ∫ (∂_t g)²)`.  For each `t`,
  `f(s,t)² ≤ a(t) := ∫ |∂_s (f²)|(σ,t) dσ` (integration in `s`); for each `s`,
  `g(s,t)² ≤ c(s) := ∫₀¹ (g² + |∂_t (g²)|)(s,τ) dτ` (periodicity in `t`); then
  `f² g² ≤ c(s) a(t)` and the integral of `c(s) a(t)` over the cylinder is `(∫ c)(∫ a)`.
* `ncFR_Nsq_mul`: `‖φ ψ‖²_{2,0} ≤ C ‖φ‖²_{2,0} ‖ψ‖²_{2,0}` for test functions.
* **`ncFR_mul2`**: `H²(ℝ × S¹)` (weight `0`) is closed under pointwise products, with
  `‖u v‖_2 ≤ C ‖u‖_2 ‖v‖_2`; the estimate passes to `H 2` by density as in `SobAlg.exists_mul`.
-/

set_option maxSynthPendingDepth 3

open scoped ContDiff Topology
open Polyfold Polyfold.CylinderSobolev
open MeasureTheory Filter Set

noncomputable section

namespace GWMemoir

open SobAlg

/-! ## 1. The Ladyzhenskaya inequality on the cylinder -/

lemma ncFR_En_zero (h : ℝ × ℝ → ℝ) : En 0 h = ∫ x, h x ^ 2 ∂cyl := by
  simp [En, SobAlg.wt_zero]

/-- The circle bound for a test function: `|G(s,t)| ≤ ∫₀¹ (|G(s,τ)| + |∂_t G(s,τ)|) dτ`. -/
lemma ncFR_slice_t {G : ℝ × ℝ → ℝ} (h : IsTest G) (s t : ℝ) :
    |G (s, t)| ≤ ∫ τ in Ioc (0 : ℝ) 1, (|G (s, τ)| + |Dt G (s, τ)|) := by
  have hd : Differentiable ℝ G := h.smooth.differentiable (by simp)
  exact abs_le_integral_periodic (g := fun τ => G (s, τ)) (g' := fun τ => Dt G (s, τ))
    (fun τ => hasDerivAt_t hd s τ) (h.dt.smooth.continuous.comp (by fun_prop))
    (fun τ => h.periodic s τ) (fun τ => h.dt.periodic s τ) t

/-- **Ladyzhenskaya's inequality on the cylinder** (bilinear form): for test functions `f, g`,
`∫ f² g² ≤ (∫ f² + ∫ (∂_s f)²) (2 ∫ g² + ∫ (∂_t g)²)`. -/
theorem ncFR_lady {f g : ℝ × ℝ → ℝ} (hf : IsTest f) (hg : IsTest g) :
    ∫ x, (f x * g x) ^ 2 ∂cyl ≤
      (∫ x, f x ^ 2 ∂cyl + ∫ x, Ds f x ^ 2 ∂cyl) *
        (2 * ∫ x, g x ^ 2 ∂cyl + ∫ x, Dt g x ^ 2 ∂cyl) := by
  set F : ℝ × ℝ → ℝ := fun y => f y * f y with hFdef
  set G : ℝ × ℝ → ℝ := fun y => g y * g y with hGdef
  have hF : IsTest F := hf.mul_smPer hf.smPer
  have hG : IsTest G := hg.mul_smPer hg.smPer
  have hfd : Differentiable ℝ f := hf.smooth.differentiable (by simp)
  have hgd : Differentiable ℝ g := hg.smooth.differentiable (by simp)
  have iA : Integrable (fun y => |Ds F y|) cyl :=
    (memLp_one_iff_integrable.1 (hF.ds.memLp 1)).abs
  have iC : Integrable (fun y => |G y| + |Dt G y|) cyl :=
    (memLp_one_iff_integrable.1 (hG.memLp 1)).abs.add
      (memLp_one_iff_integrable.1 (hG.dt.memLp 1)).abs
  set a : ℝ → ℝ := fun t => ∫ σ, |Ds F (σ, t)| with hadef
  set c : ℝ → ℝ := fun s => ∫ τ in Ioc (0 : ℝ) 1, (|G (s, τ)| + |Dt G (s, τ)|) with hcdef
  have ha : Integrable a (volume.restrict (Ioc (0 : ℝ) 1)) := by
    rw [cyl] at iA; exact iA.integral_prod_right
  have hc : Integrable c volume := by
    rw [cyl] at iC; exact iC.integral_prod_left
  have ha0 : ∀ t, 0 ≤ a t := fun t => integral_nonneg fun _ => abs_nonneg _
  have hpt : ∀ x : ℝ × ℝ, (f x * g x) ^ 2 ≤ c x.1 * a x.2 := by
    rintro ⟨s, t⟩
    have h1 : f (s, t) ^ 2 ≤ a t := by
      have := slice_abs_le hF s t
      have e : |F (s, t)| = f (s, t) ^ 2 := by
        simp only [hFdef]; rw [abs_of_nonneg (mul_self_nonneg _)]; ring
      linarith
    have h2 : g (s, t) ^ 2 ≤ c s := by
      have := ncFR_slice_t hG s t
      have e : |G (s, t)| = g (s, t) ^ 2 := by
        simp only [hGdef]; rw [abs_of_nonneg (mul_self_nonneg _)]; ring
      linarith
    rw [mul_pow, mul_comm (c s)]
    exact mul_le_mul h1 h2 (sq_nonneg _) (ha0 t)
  have hprod : Integrable (fun x : ℝ × ℝ => c x.1 * a x.2) cyl := hc.mul_prod ha
  have step1 : ∫ x, (f x * g x) ^ 2 ∂cyl ≤ (∫ s, c s) * ∫ t in Ioc (0 : ℝ) 1, a t := by
    have e := integral_prod_mul (μ := (volume : Measure ℝ))
      (ν := volume.restrict (Ioc (0 : ℝ) 1)) c a
    rw [← e]
    exact integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hprod (ae_of_all _ hpt)
  have eA : ∫ t in Ioc (0 : ℝ) 1, a t = ∫ y, |Ds F y| ∂cyl := by
    rw [cyl] at iA ⊢; exact (integral_prod_symm _ iA).symm
  have eC : ∫ s, c s = ∫ y, (|G y| + |Dt G y|) ∂cyl := by
    rw [cyl] at iC ⊢; exact (integral_prod _ iC).symm
  have sq : ∀ ψ : ℝ × ℝ → ℝ, IsTest ψ → Integrable (fun y => ψ y ^ 2) cyl :=
    fun ψ hψ => (hψ.memLp 2).integrable_sq
  have bA : ∫ y, |Ds F y| ∂cyl ≤ ∫ x, f x ^ 2 ∂cyl + ∫ x, Ds f x ^ 2 ∂cyl := by
    rw [← integral_add (sq f hf) (sq _ hf.ds)]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
      ((sq f hf).add (sq _ hf.ds)) (ae_of_all _ fun y => ?_)
    simp only [hFdef]
    rw [Ds_mul hfd hfd y]
    rw [abs_le]; constructor <;>
      nlinarith [sq_nonneg (f y - Ds f y), sq_nonneg (f y + Ds f y)]
  have bC : ∫ y, (|G y| + |Dt G y|) ∂cyl ≤ 2 * ∫ x, g x ^ 2 ∂cyl + ∫ x, Dt g x ^ 2 ∂cyl := by
    rw [← integral_const_mul, ← integral_add ((sq g hg).const_mul 2) (sq _ hg.dt)]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity)
      (((sq g hg).const_mul 2).add (sq _ hg.dt)) (ae_of_all _ fun y => ?_)
    simp only [hGdef]
    rw [Dt_mul hgd hgd y, abs_of_nonneg (mul_self_nonneg _)]
    have : |Dt g y * g y + g y * Dt g y| ≤ g y ^ 2 + Dt g y ^ 2 := by
      rw [abs_le]; constructor <;>
        nlinarith [sq_nonneg (g y - Dt g y), sq_nonneg (g y + Dt g y)]
    nlinarith
  have hA0 : 0 ≤ ∫ y, |Ds F y| ∂cyl := integral_nonneg fun _ => abs_nonneg _
  have hf0 : 0 ≤ ∫ x, f x ^ 2 ∂cyl + ∫ x, Ds f x ^ 2 ∂cyl :=
    add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  have hC0 : 0 ≤ ∫ y, (|G y| + |Dt G y|) ∂cyl := integral_nonneg fun _ => by positivity
  rw [eA, eC] at step1
  calc ∫ x, (f x * g x) ^ 2 ∂cyl ≤ (∫ y, (|G y| + |Dt G y|) ∂cyl) * ∫ y, |Ds F y| ∂cyl := step1
    _ ≤ (2 * ∫ x, g x ^ 2 ∂cyl + ∫ x, Dt g x ^ 2 ∂cyl) *
        (∫ x, f x ^ 2 ∂cyl + ∫ x, Ds f x ^ 2 ∂cyl) :=
        mul_le_mul bC bA hA0 (hC0.trans bC)
    _ = _ := mul_comm _ _

/-! ## 2. The product estimate for test functions in `H²` -/

/-- The constant of the product estimate in `H²`. -/
def ncFR_D : ℝ := Csup 0 * (idx 2).card + 6

lemma ncFR_D_nonneg : 0 ≤ ncFR_D := by
  have := Csup_nonneg (le_refl (0 : ℝ))
  unfold ncFR_D; positivity

/-- **The product estimate in `H²`** for test functions:
`‖φ ψ‖²_{2,0} ≤ C ‖φ‖²_{2,0} ‖ψ‖²_{2,0}`. -/
theorem ncFR_Nsq_mul {φ ψ : ℝ × ℝ → ℝ} (hφ : IsTest φ) (hψ : IsTest ψ) :
    Nsq 2 0 (fun x => φ x * ψ x) ≤ KL 2 * ncFR_D * Nsq 2 0 φ * Nsq 2 0 ψ := by
  have hNφ := Nsq_nonneg 2 0 φ
  have hNψ := Nsq_nonneg 2 0 ψ
  have hc := (idx 2).card.cast_nonneg (α := ℝ)
  have hCs := Csup_nonneg (le_refl (0 : ℝ))
  have hK : ∀ a b i j, a + b ≤ 2 → i ≤ a → j ≤ b →
      En 0 (fun x => pD i j φ x * pD (a - i) (b - j) ψ x) ≤
        ncFR_D * Nsq 2 0 φ * Nsq 2 0 ψ := by
    intro a b i j hab hi hj
    by_cases h1 : i + j + 2 ≤ 2
    · have hE := En_mul_le_left (ν₁ := 0) (ν₂ := 0) le_rfl (hψ.pD (a - i) (b - j))
        (fun y => wt_pD_sq_le hφ le_rfl h1 y)
      rw [zero_add] at hE
      refine hE.trans ?_
      have := En_le_Nsq (show a - i + (b - j) ≤ 2 by omega) 0 ψ
      unfold ncFR_D
      calc Csup 0 * (idx 2).card * Nsq 2 0 φ * En 0 (pD (a - i) (b - j) ψ)
          ≤ Csup 0 * (idx 2).card * Nsq 2 0 φ * Nsq 2 0 ψ := by gcongr
        _ ≤ (Csup 0 * (idx 2).card + 6) * Nsq 2 0 φ * Nsq 2 0 ψ := by
            gcongr; linarith
    by_cases h2 : a - i + (b - j) + 2 ≤ 2
    · have hE := En_mul_le_right (ν₁ := 0) (ν₂ := 0) le_rfl (hφ.pD i j)
        (fun y => wt_pD_sq_le hψ le_rfl h2 y)
      rw [zero_add] at hE
      refine hE.trans ?_
      have := En_le_Nsq (show i + j ≤ 2 by omega) 0 φ
      unfold ncFR_D
      calc Csup 0 * (idx 2).card * Nsq 2 0 ψ * En 0 (pD i j φ)
          ≤ Csup 0 * (idx 2).card * Nsq 2 0 ψ * Nsq 2 0 φ := by gcongr
        _ = Csup 0 * (idx 2).card * Nsq 2 0 φ * Nsq 2 0 ψ := by ring
        _ ≤ (Csup 0 * (idx 2).card + 6) * Nsq 2 0 φ * Nsq 2 0 ψ := by
            gcongr; linarith
    -- one derivative on each factor
    have L := ncFR_lady (hφ.pD i j) (hψ.pD (a - i) (b - j))
    rw [Ds_pD, Dt_pD hψ.smooth] at L
    rw [← ncFR_En_zero, ← ncFR_En_zero, ← ncFR_En_zero, ← ncFR_En_zero,
      ← ncFR_En_zero] at L
    have e1 := En_le_Nsq (show i + j ≤ 2 by omega) 0 φ
    have e2 := En_le_Nsq (show i + 1 + j ≤ 2 by omega) 0 φ
    have e3 := En_le_Nsq (show a - i + (b - j) ≤ 2 by omega) 0 ψ
    have e4 := En_le_Nsq (show a - i + (b - j + 1) ≤ 2 by omega) 0 ψ
    have n1 := En_nonneg 0 (pD i j φ)
    have n2 := En_nonneg 0 (pD (i + 1) j φ)
    have n3 := En_nonneg 0 (pD (a - i) (b - j) ψ)
    have n4 := En_nonneg 0 (pD (a - i) (b - j + 1) ψ)
    refine L.trans ?_
    unfold ncFR_D
    calc (En 0 (pD i j φ) + En 0 (pD (i + 1) j φ)) *
          (2 * En 0 (pD (a - i) (b - j) ψ) + En 0 (pD (a - i) (b - j + 1) ψ))
        ≤ (Nsq 2 0 φ + Nsq 2 0 φ) * (2 * Nsq 2 0 ψ + Nsq 2 0 ψ) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      _ = 6 * Nsq 2 0 φ * Nsq 2 0 ψ := by ring
      _ ≤ (Csup 0 * (idx 2).card + 6) * Nsq 2 0 φ * Nsq 2 0 ψ := by
          gcongr; nlinarith
  calc Nsq 2 0 (fun x => φ x * ψ x) ≤ KL 2 * (ncFR_D * Nsq 2 0 φ * Nsq 2 0 ψ) :=
        Nsq_mul_le hφ.smPer hψ le_rfl hK
    _ = KL 2 * ncFR_D * Nsq 2 0 φ * Nsq 2 0 ψ := by ring

/-- The product estimate for test functions in the norm of `H 2`. -/
theorem ncFR_norm_toH_mul_le {φ ψ : ℝ × ℝ → ℝ} (hφ : IsTest φ) (hψ : IsTest ψ) :
    ‖toH 2 (le_refl (0 : ℝ)) (SobAlg.isTest_mul hφ hψ)‖ ≤
      Real.sqrt (KL 2 * ncFR_D) * ‖toH 2 (le_refl (0 : ℝ)) hφ‖ *
        ‖toH 2 (le_refl (0 : ℝ)) hψ‖ := by
  have h := ncFR_Nsq_mul hφ hψ
  rw [← norm_sq_toH 2 (le_refl (0 : ℝ)) (SobAlg.isTest_mul hφ hψ),
    ← norm_sq_toH 2 (le_refl (0 : ℝ)) hφ, ← norm_sq_toH 2 (le_refl (0 : ℝ)) hψ] at h
  have hD : 0 ≤ KL 2 * ncFR_D := mul_nonneg (KL_nonneg 2) ncFR_D_nonneg
  have e : KL 2 * ncFR_D * ‖toH 2 (le_refl (0 : ℝ)) hφ‖ ^ 2 * ‖toH 2 (le_refl (0 : ℝ)) hψ‖ ^ 2 =
      (Real.sqrt (KL 2 * ncFR_D) * ‖toH 2 (le_refl (0 : ℝ)) hφ‖ *
        ‖toH 2 (le_refl (0 : ℝ)) hψ‖) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hD]
  rw [e] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h

/-! ## 3. Passage to `H 2` -/

/-- **`H²(ℝ × S¹)` is an algebra**: the pointwise product of `u, v ∈ H 2` lies in `H 2`, with
`‖u v‖_2 ≤ C ‖u‖_2 ‖v‖_2` and the explicit constant `C = √(KL 2 · ncFR_D)`. -/
theorem ncFR_exists_mul (u v : H 2 (le_refl (0 : ℝ))) : ∃ w : H 2 (le_refl (0 : ℝ)),
    (H.val w : ℝ × ℝ → ℝ) =ᵐ[cyl] (fun x => H.val u x * H.val v x) ∧
      ‖w‖ ≤ Real.sqrt (KL 2 * ncFR_D) * ‖u‖ * ‖v‖ := by
  have h0 : (0 : ℝ) ≤ 0 := le_refl 0
  obtain ⟨φ, hφ, hu⟩ := SobAlg.exists_test_seq h0 u
  obtain ⟨ψ, hψ, hv⟩ := SobAlg.exists_test_seq h0 v
  set C := Real.sqrt (KL 2 * ncFR_D)
  have hC := Real.sqrt_nonneg (KL 2 * ncFR_D)
  set P : ℕ → H 2 h0 := fun n => toH 2 h0 (SobAlg.isTest_mul (hφ n) (hψ n)) with hPdef
  obtain ⟨A, hA0, hA⟩ := SobAlg.exists_norm_bound hu
  obtain ⟨B, hB0, hB⟩ := SobAlg.exists_norm_bound hv
  have hdist : ∀ n l, dist (P n) (P l) ≤
      (C * (A + B)) * dist (toH 2 h0 (hφ n)) (toH 2 h0 (hφ l)) +
      (C * (A + B)) * dist (toH 2 h0 (hψ n)) (toH 2 h0 (hψ l)) := by
    intro n l
    have hT1 := SobAlg.isTest_mul (isTest_sub (hφ n) (hφ l)) (hψ n)
    have hT2 := SobAlg.isTest_mul (hφ l) (isTest_sub (hψ n) (hψ l))
    have e : P n - P l = toH 2 h0 hT1 + toH 2 h0 hT2 := by
      rw [hPdef, ← toH_sub_eq]
      exact toH_eq_add _ _ hT1 hT2 fun x => by ring
    rw [dist_eq_norm, e, dist_eq_norm, dist_eq_norm]
    have b1 := ncFR_norm_toH_mul_le (isTest_sub (hφ n) (hφ l)) (hψ n)
    have b2 := ncFR_norm_toH_mul_le (hφ l) (isTest_sub (hψ n) (hψ l))
    rw [toH_sub_eq h0 (hφ n) (hφ l)] at b1
    rw [toH_sub_eq h0 (hψ n) (hψ l)] at b2
    have hAn := hA l
    have hBn := hB n
    have hd1 := norm_nonneg (toH 2 h0 (hφ n) - toH 2 h0 (hφ l))
    have hd2 := norm_nonneg (toH 2 h0 (hψ n) - toH 2 h0 (hψ l))
    calc ‖toH 2 h0 hT1 + toH 2 h0 hT2‖
        ≤ ‖toH 2 h0 hT1‖ + ‖toH 2 h0 hT2‖ := norm_add_le _ _
      _ ≤ C * ‖toH 2 h0 (hφ n) - toH 2 h0 (hφ l)‖ * ‖toH 2 h0 (hψ n)‖ +
          C * ‖toH 2 h0 (hφ l)‖ * ‖toH 2 h0 (hψ n) - toH 2 h0 (hψ l)‖ := add_le_add b1 b2
      _ ≤ C * (A + B) * ‖toH 2 h0 (hφ n) - toH 2 h0 (hφ l)‖ +
          C * (A + B) * ‖toH 2 h0 (hψ n) - toH 2 h0 (hψ l)‖ := by
          have i1 : ‖toH 2 h0 (hψ n)‖ ≤ A + B := by linarith
          have i2 : ‖toH 2 h0 (hφ l)‖ ≤ A + B := by linarith
          nlinarith [mul_nonneg hC hd1, mul_nonneg hC hd2,
            mul_le_mul_of_nonneg_left i1 (mul_nonneg hC hd1),
            mul_le_mul_of_nonneg_left i2 (mul_nonneg hC hd2)]
  have hP : CauchySeq P := SobAlg.cauchySeq_of_dist_le (mul_nonneg hC (add_nonneg hA0 hB0))
    hdist hu.cauchySeq hv.cauchySeq
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hP
  refine ⟨w, ?_, ?_⟩
  · obtain ⟨gu, -, hgu, hdu, -⟩ :=
      SobAlg.exists_unif_limit (a := 0) (b := 0) (by omega) h0 hφ hu
    obtain ⟨gv, -, hgv, hdv, -⟩ :=
      SobAlg.exists_unif_limit (a := 0) (b := 0) (by omega) h0 hψ hv
    have hL := ae_eq_of_tendsto_Lp (((valCLM 2 h0).continuous.tendsto w).comp hw)
      (F := fun n x => φ n x * ψ n x)
      (fun n => SobAlg.val_toH_ae (k := 2) h0 (SobAlg.isTest_mul (hφ n) (hψ n)))
      (ae_of_all _ fun x => (hgu.tendsto_at x).mul (hgv.tendsto_at x))
    have hu' : (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] gu := (dv_idx0 (H.toSub u)).symm.trans hdu
    have hv' : (H.val v : ℝ × ℝ → ℝ) =ᵐ[cyl] gv := (dv_idx0 (H.toSub v)).symm.trans hdv
    filter_upwards [hL, hu', hv'] with x h1 h2 h3
    rw [show H.val w x = (valCLM 2 h0 w : ℝ × ℝ → ℝ) x from rfl, h1, h2, h3]
  · refine le_of_tendsto_of_tendsto hw.norm ((hu.norm.const_mul C).mul hv.norm)
      (Eventually.of_forall fun n => ?_)
    exact ncFR_norm_toH_mul_le (hφ n) (hψ n)

/-- **The Sobolev algebra property at order 2**: `H²(ℝ × S¹)` (weight `0`) is closed under
pointwise products, with `‖u v‖_2 ≤ C ‖u‖_2 ‖v‖_2`. -/
theorem ncFR_mul2 : ∃ C : ℝ, ∀ a b : H 2 (le_refl (0:ℝ)), ∃ c : H 2 (le_refl (0:ℝ)),
    (H.val c : ℝ × ℝ → ℝ) =ᵐ[cyl] (fun x => H.val a x * H.val b x) ∧ ‖c‖ ≤ C * ‖a‖ * ‖b‖ :=
  ⟨Real.sqrt (KL 2 * ncFR_D), fun a b => ncFR_exists_mul a b⟩

end GWMemoir
