import GWMemoir.ZaNormRefl

/-!
# The intrinsic norm on `Z_a`, part 3: the extension of a test function

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 and §4.3 (p. 107).

For a test function `φ`, `k ∈ ℕ` and `R ≥ 2`, the extension
`E_R φ = G_0 φ + 1_{s > 0} (φ - G_0 φ) + 1_{s > R} (G_R φ - φ)` (`zaN_extF`) is `G_0 φ` for
`s ≤ 0`, `φ` on `(0, R]` and `G_R φ` for `s > R`: the higher-order reflections of `φ|_{[0,R]}`
across both ends, cut off at width `ε = 1/(k+1)`.  Since `G_c φ` agrees with `φ` to order `k - 1`
on `{c} × S¹`, `E_R φ ∈ H^{k,d}(ℝ × S¹)` with the piecewise derivatives (`zaN_hwd_ext`,
`zaN_extH`), it agrees with `φ` on `(0, R) × S¹` (`zaN_van_ext`), and

  `∑_p ‖guZ_R ∂^p E_R φ‖_{L²(ℝ × S¹)} ≤ C ∑_p ‖1_{[0,R]} guZ_R ∂^p φ‖_{L²}`

with `C` depending on `k` and `d` only, not on `R ≥ 2` (`zaN_ext_bound`).  The right side is the
intrinsic norm on `Z_a = [0, R] × S¹`: it only sees `φ` on `[0, R]`.
-/

open Set Filter Topology MeasureTheory Finset
open scoped ENNReal NNReal ContDiff
open Polyfold Polyfold.CylinderSobolev

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

/-! ## 1. The intrinsic weight -/

/-- The weight of the intrinsic norm on `Z_a`: `guZ d R` on `[0, R]`, `0` elsewhere.  On `[0, R]`,
`guZ d R s = e^{dR/2} e^{-d|s - R/2|}` (`guZ_eq_of_mem`), the weight of (4.7) times `e^{dR/2}`. -/
def zaN_wZ (d R : ℝ) (s : ℝ) : ℝ := (Icc 0 R).indicator (guZ d R) s

lemma zaN_measurable_wZ (d R : ℝ) : Measurable (zaN_wZ d R) :=
  (measurable_guZ d R).indicator measurableSet_Icc

lemma zaN_one_le_guZ {d : ℝ} (hd : 0 ≤ d) (R s : ℝ) : 1 ≤ guZ d R s :=
  Real.one_le_exp (mul_nonneg hd (le_min (abs_nonneg _) (abs_nonneg _)))

lemma zaN_guZ_le_left {d : ℝ} (hd : 0 ≤ d) (R s : ℝ) : guZ d R s ≤ Real.exp (d * |s|) :=
  Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (min_le_left _ _) hd)

lemma zaN_guZ_le_right {d : ℝ} (hd : 0 ≤ d) (R s : ℝ) : guZ d R s ≤ Real.exp (d * |s - R|) :=
  Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (min_le_right _ _) hd)

lemma zaN_wZ_le_guZ (d R s : ℝ) : |zaN_wZ d R s| ≤ |guZ d R s| := by
  unfold zaN_wZ
  by_cases hs : s ∈ Icc 0 R
  · rw [indicator_of_mem hs]
  · rw [indicator_of_notMem hs, abs_zero]; exact abs_nonneg _

/-! ## 2. Calculus for differences -/

lemma zaN_isTest_sub {f g : ℝ × ℝ → ℝ} (hf : IsTest f) (hg : IsTest g) : IsTest (f - g) := by
  have e : f - g = f + fun x => (-1) * g x := by funext x; simp [sub_eq_add_neg]
  rw [e]; exact hf.add (hg.const_mul (-1))

lemma zaN_pD_sub {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (a b : ℕ) :
    pD a b (f - g) = pD a b f - pD a b g := by
  have ht : ∀ b, Dt^[b] (f - g) = Dt^[b] f - Dt^[b] g := by
    intro b
    induction b with
    | zero => rfl
    | succ b ih =>
      rw [Function.iterate_succ_apply', ih, Dt_sub_fun
        ((contDiff_iterate_Dt hf b).differentiable (by simp))
        ((contDiff_iterate_Dt hg b).differentiable (by simp)), Function.iterate_succ_apply',
        Function.iterate_succ_apply']
  have hs : ∀ a (f g : ℝ × ℝ → ℝ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      Ds^[a] (f - g) = Ds^[a] f - Ds^[a] g := by
    intro a
    induction a with
    | zero => intros; rfl
    | succ a ih =>
      intro f g hf hg
      rw [Function.iterate_succ_apply', ih f g hf hg, Ds_sub_fun
        ((contDiff_iterate_Ds hf a).differentiable (by simp))
        ((contDiff_iterate_Ds hg a).differentiable (by simp)), Function.iterate_succ_apply',
        Function.iterate_succ_apply']
  simp only [pD]
  rw [ht, hs a _ _ (contDiff_iterate_Dt hf b) (contDiff_iterate_Dt hg b)]

/-! ## 3. The extension -/

/-- **The extension** `E_R φ = G_0 φ + 1_{s > 0} (φ - G_0 φ) + 1_{s > R} (G_R φ - φ)`. -/
def zaN_extF (k : ℕ) (R : ℝ) (φ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  zaN_G k 0 φ + (zaN_hs 0).indicator (φ - zaN_G k 0 φ) + (zaN_hs R).indicator (zaN_G k R φ - φ)

/-- Its derivatives `∂_s^a ∂_t^b`, piecewise. -/
def zaN_extD (k : ℕ) (R : ℝ) (φ : ℝ × ℝ → ℝ) (a b : ℕ) : ℝ × ℝ → ℝ :=
  pD a b (zaN_G k 0 φ) + (zaN_hs 0).indicator (pD a b (φ - zaN_G k 0 φ)) +
    (zaN_hs R).indicator (pD a b (zaN_G k R φ - φ))

variable {k : ℕ} {R : ℝ} {φ : ℝ × ℝ → ℝ}

/-- `E_R φ` has the weak derivatives `zaN_extD`. -/
theorem zaN_hwd_ext (hφ : IsTest φ) {a b : ℕ} (hab : a + b ≤ k) :
    HasWeakDeriv a b (zaN_extF k R φ) (zaN_extD k R φ a b) := by
  have hG0 := zaN_isTest_G (k := k) hφ 0
  have hGR := zaN_isTest_G (k := k) hφ R
  have hD1 := zaN_isTest_sub hφ hG0
  have hD2 := zaN_isTest_sub hGR hφ
  have h1 := hG0.smPer.hasWeakDeriv a b
  have h2 := zaN_hwd_hs hD1 0 b a fun i hi t => by
    rw [zaN_pD_sub hφ.smooth hG0.smooth, Pi.sub_apply,
      zaN_G_match hφ.smooth 0 (by omega : i < k) b t, sub_self]
  have h3 := zaN_hwd_hs hD2 R b a fun i hi t => by
    rw [zaN_pD_sub hGR.smooth hφ.smooth, Pi.sub_apply,
      zaN_G_match hφ.smooth R (by omega : i < k) b t, sub_self]
  have ms0 := zaN_measurableSet_hs 0
  have msR := zaN_measurableSet_hs R
  exact (h1.add h2 (hG0.memLp 2) ((hD1.memLp 2).indicator ms0) ((hG0.pD a b).memLp 2)
    (((hD1.pD a b).memLp 2).indicator ms0)).add h3
    ((hG0.memLp 2).add ((hD1.memLp 2).indicator ms0)) ((hD2.memLp 2).indicator msR)
    (((hG0.pD a b).memLp 2).add (((hD1.pD a b).memLp 2).indicator ms0))
    (((hD2.pD a b).memLp 2).indicator msR)

lemma zaN_memLp_extF (hφ : IsTest φ) : MemLp (zaN_extF k R φ) 2 cyl := by
  have hG0 := zaN_isTest_G (k := k) hφ 0
  have hGR := zaN_isTest_G (k := k) hφ R
  exact ((hG0.memLp 2).add (((zaN_isTest_sub hφ hG0).memLp 2).indicator
    (zaN_measurableSet_hs 0))).add
    (((zaN_isTest_sub hGR hφ).memLp 2).indicator (zaN_measurableSet_hs R))

lemma zaN_memLp_extD (hφ : IsTest φ) (a b : ℕ) : MemLp (zaN_extD k R φ a b) 2 cyl := by
  have hG0 := zaN_isTest_G (k := k) hφ 0
  have hGR := zaN_isTest_G (k := k) hφ R
  exact ((((hG0.pD a b).memLp 2)).add ((((zaN_isTest_sub hφ hG0).pD a b).memLp 2).indicator
    (zaN_measurableSet_hs 0))).add
    ((((zaN_isTest_sub hGR hφ).pD a b).memLp 2).indicator (zaN_measurableSet_hs R))

lemma zaN_memLp_wt_extD (hφ : IsTest φ) (d : ℝ) (a b : ℕ) :
    MemLp (fun x => wt d x * zaN_extD k R φ a b x) 2 cyl := by
  have hG0 := zaN_isTest_G (k := k) hφ 0
  have hGR := zaN_isTest_G (k := k) hφ R
  have e : (fun x => wt d x * zaN_extD k R φ a b x) =
      (fun x => wt d x * pD a b (zaN_G k 0 φ) x) +
        (zaN_hs 0).indicator (fun x => wt d x * pD a b (φ - zaN_G k 0 φ) x) +
        (zaN_hs R).indicator (fun x => wt d x * pD a b (zaN_G k R φ - φ) x) := by
    funext x
    simp only [zaN_extD, Pi.add_apply, mul_add, indicator_mul_right]
  rw [e]
  exact ((hG0.pD a b).memLp_wt d |>.add
    ((((zaN_isTest_sub hφ hG0).pD a b).memLp_wt d).indicator (zaN_measurableSet_hs 0))).add
    ((((zaN_isTest_sub hGR hφ).pD a b).memLp_wt d).indicator (zaN_measurableSet_hs R))

variable (k) in
/-- **`E_R φ` as an element of `H^{k,d}(ℝ × S¹)`.** -/
def zaN_extH {d : ℝ} (hd : 0 ≤ d) (R : ℝ) {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) : H k hd :=
  (⟨(zaN_memLp_extF (k := k) (R := R) hφ).toLp _, fun a b hab =>
    ⟨zaN_extD k R φ a b, (zaN_hwd_ext hφ hab).congr_ae
      (zaN_memLp_extF hφ).coeFn_toLp.symm (ae_eq_refl _), zaN_memLp_wt_extD hφ d a b⟩⟩ :
    Hsub k hd)

lemma zaN_dv_extH {d : ℝ} (hd : 0 ≤ d) (hφ : IsTest φ) (p : CylinderSobolev.idx k) :
    dv (H.toSub (zaN_extH k hd R hφ)) p =ᵐ[cyl] zaN_extD k R φ p.1.1 p.1.2 :=
  dv_unique _ p ((zaN_hwd_ext hφ (mem_idx.1 p.2)).congr_ae
    (zaN_memLp_extF hφ).coeFn_toLp.symm (ae_eq_refl _)) (zaN_memLp_extD hφ _ _)

lemma zaN_extF_eq {x : ℝ × ℝ} (h0 : 0 < x.1) (h1 : x.1 ≤ R) :
    zaN_extF k R φ x = φ x := by
  simp only [zaN_extF, Pi.add_apply, zaN_hs_apply, Pi.sub_apply, if_pos h0,
    if_neg (not_lt.2 h1)]
  ring

/-- `E_R φ = φ` on `(0, R) × S¹`. -/
theorem zaN_van_ext {d : ℝ} (hd : 0 ≤ d) (hφ : IsTest φ) :
    Van (Ioo 0 R) (valCLM k hd (zaN_extH k hd R hφ - toH k hd hφ)) := by
  rw [map_sub]
  have h2 : (valCLM k hd (zaN_extH k hd R hφ) : ℝ × ℝ → ℝ) =ᵐ[cyl] zaN_extF k R φ :=
    (zaN_memLp_extF hφ).coeFn_toLp
  have h3 : (valCLM k hd (toH k hd hφ) : ℝ × ℝ → ℝ) =ᵐ[cyl] φ := (hφ.memLp 2).coeFn_toLp
  filter_upwards [Lp.coeFn_sub (valCLM k hd (zaN_extH k hd R hφ)) (valCLM k hd (toH k hd hφ)),
    h2, h3] with x hx1 hx2 hx3 hx
  rw [hx1, Pi.sub_apply, hx2, hx3, zaN_extF_eq hx.1 hx.2.le, sub_self]

/-! ## 4. The bound -/

/-- The pointwise splitting of `guZ ∂^p E_R φ` into the three pieces. -/
lemma zaN_extD_split {d : ℝ} (hR : 0 < R) (hφ : IsTest φ) (a b : ℕ) (x : ℝ × ℝ) :
    |guZ d R x.1 * zaN_extD k R φ a b x| ≤
      |(Set.Iic 0).indicator (guZ d R) x.1 * pD a b (zaN_G k 0 φ) x| +
        |zaN_wZ d R x.1 * pD a b φ x| +
        |(Set.Ioi R).indicator (guZ d R) x.1 * pD a b (zaN_G k R φ) x| := by
  have hG0 := zaN_isTest_G (k := k) hφ 0
  have hGR := zaN_isTest_G (k := k) hφ R
  have e : zaN_extD k R φ a b x = pD a b (zaN_G k 0 φ) x +
      (if 0 < x.1 then pD a b φ x - pD a b (zaN_G k 0 φ) x else 0) +
      (if R < x.1 then pD a b (zaN_G k R φ) x - pD a b φ x else 0) := by
    simp only [zaN_extD, Pi.add_apply, zaN_hs_apply, zaN_pD_sub hφ.smooth hG0.smooth,
      zaN_pD_sub hGR.smooth hφ.smooth, Pi.sub_apply]
  rw [e]
  rcases le_or_gt x.1 0 with h0 | h0
  · rw [if_neg (not_lt.2 h0), if_neg (not_lt.2 (h0.trans hR.le)),
      indicator_of_mem (show x.1 ∈ Set.Iic 0 from h0), add_zero, add_zero]
    have := abs_nonneg (zaN_wZ d R x.1 * pD a b φ x)
    have := abs_nonneg ((Set.Ioi R).indicator (guZ d R) x.1 * pD a b (zaN_G k R φ) x)
    linarith
  rcases le_or_gt x.1 R with h1 | h1
  · rw [if_pos h0, if_neg (not_lt.2 h1), add_zero, add_sub_cancel,
      show zaN_wZ d R x.1 = guZ d R x.1
        from indicator_of_mem (show x.1 ∈ Icc 0 R from ⟨h0.le, h1⟩) _]
    have := abs_nonneg ((Set.Iic 0).indicator (guZ d R) x.1 * pD a b (zaN_G k 0 φ) x)
    have := abs_nonneg ((Set.Ioi R).indicator (guZ d R) x.1 * pD a b (zaN_G k R φ) x)
    linarith
  · rw [if_pos h0, if_pos h1, indicator_of_mem (show x.1 ∈ Set.Ioi R from h1),
      show pD a b (zaN_G k 0 φ) x + (pD a b φ x - pD a b (zaN_G k 0 φ) x) +
        (pD a b (zaN_G k R φ) x - pD a b φ x) = pD a b (zaN_G k R φ) x by ring]
    have := abs_nonneg ((Set.Iic 0).indicator (guZ d R) x.1 * pD a b (zaN_G k 0 φ) x)
    have := abs_nonneg (zaN_wZ d R x.1 * pD a b φ x)
    linarith

/-- The intrinsic weighted derivatives of a test function, as functions. -/
def zaN_F (d R : ℝ) (φ : ℝ × ℝ → ℝ) (q : CylinderSobolev.idx k) (x : ℝ × ℝ) : ℝ :=
  zaN_wZ d R x.1 * pD q.1.1 q.1.2 φ x

lemma zaN_measurable_F {d R : ℝ} (hφ : IsTest φ) (q : CylinderSobolev.idx k) :
    Measurable (zaN_F (k := k) d R φ q) :=
  ((zaN_measurable_wZ d R).comp measurable_fst).mul
    (hφ.pD q.1.1 q.1.2).smooth.continuous.measurable

lemma zaN_eLpNorm_F {d : ℝ} (hd : 0 ≤ d) (hφ : IsTest φ) (q : CylinderSobolev.idx k) :
    eLpNorm (zaN_F (k := k) d R φ q) 2 cyl = guDv (zaN_wZ d R) (toH k hd hφ) q := by
  unfold guDv zaN_F
  refine eLpNorm_congr_ae ?_
  filter_upwards [dv_toH_ae (k := k) (hd := hd) hφ q] with x hx
  rw [hx]

/-- The piece across `s = c`: bounded by the intrinsic derivatives at the reflected points. -/
lemma zaN_piece_bound {d : ℝ} (hd : 0 ≤ d) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (φ : ℝ × ℝ → ℝ), ContDiff ℝ ∞ φ → ∀ (c : ℝ) (a b : ℕ), a + b ≤ k → ∀ x,
      |pD a b (zaN_G k c φ) x| ≤ M * ∑ l : Fin k, ∑ q : CylinderSobolev.idx k,
        |pD q.1.1 q.1.2 φ (zaN_L (zaN_lam l) ((1 + zaN_lam l) * c) x)|)
    (hφ : IsTest φ) {a b : ℕ} (hab : a + b ≤ k) (c : ℝ) (S : Set ℝ)
    (hS : ∀ s ∈ S, |s - c| ≤ zaN_eps k →
      guZ d R s ≤ Real.exp d ∧ ∀ l : Fin k, c - zaN_lam l * (s - c) ∈ Icc 0 R)
    (x : ℝ × ℝ) :
    |S.indicator (guZ d R) x.1 * pD a b (zaN_G k c φ) x| ≤ M * Real.exp d *
      ∑ l : Fin k, ∑ q, |zaN_F (k := k) d R φ q (zaN_L (zaN_lam l) ((1 + zaN_lam l) * c) x)| := by
  have hpos : 0 ≤ M * Real.exp d *
      ∑ l : Fin k, ∑ q, |zaN_F (k := k) d R φ q (zaN_L (zaN_lam l) ((1 + zaN_lam l) * c) x)| := by
    positivity
  by_cases hxS : x.1 ∈ S
  swap
  · rw [indicator_of_notMem hxS, zero_mul, abs_zero]; exact hpos
  by_cases hx : zaN_eps k < |x.1 - c|
  · rw [zaN_pD_G_zero φ c a b hx, mul_zero, abs_zero]; exact hpos
  push Not at hx
  obtain ⟨hw, hmem⟩ := hS x.1 hxS hx
  rw [indicator_of_mem hxS, abs_mul, abs_of_pos (guZ_pos _ _ _)]
  have hpt : ∀ (l : Fin k) (q : CylinderSobolev.idx k),
      |pD q.1.1 q.1.2 φ (zaN_L (zaN_lam l) ((1 + zaN_lam l) * c) x)| ≤
        |zaN_F (k := k) d R φ q (zaN_L (zaN_lam l) ((1 + zaN_lam l) * c) x)| := by
    intro l q
    have hm : (zaN_L (zaN_lam l) ((1 + zaN_lam l) * c) x).1 ∈ Icc 0 R := by
      rw [zaN_L_fst]; exact hmem l
    unfold zaN_F
    rw [abs_mul, show zaN_wZ d R _ = guZ d R _ from indicator_of_mem hm _,
      abs_of_pos (guZ_pos _ _ _)]
    exact le_mul_of_one_le_left (abs_nonneg _) (zaN_one_le_guZ hd R _)
  calc guZ d R x.1 * |pD a b (zaN_G k c φ) x|
      ≤ Real.exp d * (M * ∑ l : Fin k, ∑ q : CylinderSobolev.idx k,
          |pD q.1.1 q.1.2 φ (zaN_L (zaN_lam l) ((1 + zaN_lam l) * c) x)|) :=
        mul_le_mul hw (hM φ hφ.smooth c a b hab x) (abs_nonneg _) (Real.exp_pos _).le
    _ ≤ Real.exp d * (M * ∑ l : Fin k, ∑ q,
          |zaN_F (k := k) d R φ q (zaN_L (zaN_lam l) ((1 + zaN_lam l) * c) x)|) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun q _ => hpt l q) hM0)
          (Real.exp_pos _).le
    _ = _ := by ring

lemma zaN_left_cond {d : ℝ} (hd : 0 ≤ d) (hR : 2 ≤ R) :
    ∀ s ∈ Set.Iic (0 : ℝ), |s - 0| ≤ zaN_eps k →
      guZ d R s ≤ Real.exp d ∧ ∀ l : Fin k, 0 - zaN_lam l * (s - 0) ∈ Icc 0 R := by
  intro s hs hx
  rw [sub_zero] at hx
  have hε := zaN_eps_le_one k
  refine ⟨(zaN_guZ_le_left hd R s).trans (Real.exp_le_exp.2 (by nlinarith)), fun l => ?_⟩
  have hl := zaN_lam_mul_eps l
  have hl1 := zaN_one_le_lam l
  have hs' : s ≤ 0 := hs
  rw [abs_of_nonpos hs'] at hx
  constructor <;> nlinarith

lemma zaN_right_cond {d : ℝ} (hd : 0 ≤ d) (hR : 2 ≤ R) :
    ∀ s ∈ Set.Ioi R, |s - R| ≤ zaN_eps k →
      guZ d R s ≤ Real.exp d ∧ ∀ l : Fin k, R - zaN_lam l * (s - R) ∈ Icc 0 R := by
  intro s hs hx
  have hε := zaN_eps_le_one k
  refine ⟨(zaN_guZ_le_right hd R s).trans (Real.exp_le_exp.2 (by nlinarith [abs_nonneg (s - R)])),
    fun l => ?_⟩
  have hl := zaN_lam_mul_eps l
  have hl1 := zaN_one_le_lam l
  have hs' : R < s := hs
  rw [abs_of_pos (by linarith)] at hx
  constructor <;> nlinarith

lemma zaN_arith {a : ℝ} (ha : 0 ≤ a) (k : ℕ) (S : ℝ≥0∞) :
    ENNReal.ofReal a * ((k : ℝ≥0∞) * S) + S + ENNReal.ofReal a * ((k : ℝ≥0∞) * S) =
      ENNReal.ofReal (2 * a * k + 1) * S := by
  rw [ENNReal.ofReal_add (by positivity) zero_le_one,
    ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 * a by positivity),
    ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num), ENNReal.ofReal_natCast,
    ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  ring

/-- **The extension bound**, uniform in `R ≥ 2`:
`∑_p ‖guZ_R ∂^p E_R φ‖ ≤ C ∑_p ‖1_{[0,R]} guZ_R ∂^p φ‖`. -/
theorem zaN_ext_bound (k : ℕ) {d : ℝ} (hd : 0 ≤ d) : ∃ C, 0 ≤ C ∧ ∀ R, 2 ≤ R →
    ∀ {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ),
    guSum (guZ d R) (zaN_extH k hd R hφ) ≤
      ENNReal.ofReal C * guSum (zaN_wZ d R) (toH k hd hφ) := by
  obtain ⟨M, hM0, hM⟩ := zaN_G_bound k
  set M' := M * Real.exp d
  have hM' : 0 ≤ M' := by positivity
  set N := Fintype.card (CylinderSobolev.idx k)
  refine ⟨N * (2 * M' * k + 1), by positivity, fun R hR φ hφ => ?_⟩
  have hR0 : 0 < R := by linarith
  set S := guSum (zaN_wZ d R) (toH k hd hφ)
  have hFS : ∑ _l : Fin k, ∑ q : CylinderSobolev.idx k, eLpNorm (zaN_F (k := k) d R φ q) 2 cyl =
      (k : ℝ≥0∞) * S := by
    simp only [zaN_eLpNorm_F hd hφ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rfl
  have hpiece : ∀ (p : CylinderSobolev.idx k), guDv (guZ d R) (zaN_extH k hd R hφ) p ≤
      ENNReal.ofReal (2 * M' * k + 1) * S := by
    intro p
    have hab := mem_idx.1 p.2
    have hT0 := zaN_eLpNorm_le_sum (zaN_F (k := k) d R φ) (zaN_measurable_F hφ)
      (fun l => (1 + zaN_lam l) * 0) hM'
      (zaN_piece_bound (R := R) hd hM0 hM hφ hab 0 (Set.Iic 0) (zaN_left_cond hd hR))
    have hT2 := zaN_eLpNorm_le_sum (zaN_F (k := k) d R φ) (zaN_measurable_F hφ)
      (fun l => (1 + zaN_lam l) * R) hM'
      (zaN_piece_bound (R := R) hd hM0 hM hφ hab R (Set.Ioi R) (zaN_right_cond hd hR))
    rw [hFS] at hT0 hT2
    have hT1 : eLpNorm (fun x => zaN_wZ d R x.1 * pD p.1.1 p.1.2 φ x) 2 cyl ≤ S := by
      rw [show (fun x => zaN_wZ d R x.1 * pD p.1.1 p.1.2 φ x) = zaN_F (k := k) d R φ p from rfl,
        zaN_eLpNorm_F hd hφ]
      exact Finset.single_le_sum (f := fun q => guDv (zaN_wZ d R) (toH k hd hφ) q)
        (fun _ _ => bot_le) (Finset.mem_univ p)
    have hm : ∀ (S' : Set ℝ) (hS' : MeasurableSet S') (c : ℝ), AEStronglyMeasurable
        (fun x : ℝ × ℝ => |S'.indicator (guZ d R) x.1 * pD p.1.1 p.1.2 (zaN_G k c φ) x|) cyl :=
      fun S' hS' c => (continuous_abs.measurable.comp ((((measurable_guZ d R).indicator hS').comp
        measurable_fst).mul ((zaN_isTest_G hφ c).pD _ _).smooth.continuous.measurable))
          |>.aestronglyMeasurable
    have hm1 : AEStronglyMeasurable
        (fun x : ℝ × ℝ => |zaN_wZ d R x.1 * pD p.1.1 p.1.2 φ x|) cyl :=
      (continuous_abs.measurable.comp (zaN_measurable_F (k := k) (d := d) (R := R) hφ p))
        |>.aestronglyMeasurable
    calc guDv (guZ d R) (zaN_extH k hd R hφ) p
        = eLpNorm (fun x => guZ d R x.1 * zaN_extD k R φ p.1.1 p.1.2 x) 2 cyl := by
          unfold guDv
          refine eLpNorm_congr_ae ?_
          filter_upwards [zaN_dv_extH hd hφ p] with x hx
          rw [hx]
      _ ≤ eLpNorm ((fun x => |(Set.Iic 0).indicator (guZ d R) x.1 *
              pD p.1.1 p.1.2 (zaN_G k 0 φ) x|) +
            (fun x => |zaN_wZ d R x.1 * pD p.1.1 p.1.2 φ x|) +
            fun x => |(Set.Ioi R).indicator (guZ d R) x.1 *
              pD p.1.1 p.1.2 (zaN_G k R φ) x|) 2 cyl := by
          refine eLpNorm_mono fun x => ?_
          simp only [Pi.add_apply, Real.norm_eq_abs]
          refine (zaN_extD_split hR0 hφ _ _ x).trans (le_abs_self _)
      _ ≤ eLpNorm (fun x => |(Set.Iic 0).indicator (guZ d R) x.1 * pD p.1.1 p.1.2 (zaN_G k 0 φ) x|)
            2 cyl + eLpNorm (fun x => |zaN_wZ d R x.1 * pD p.1.1 p.1.2 φ x|) 2 cyl +
            eLpNorm (fun x => |(Set.Ioi R).indicator (guZ d R) x.1 *
              pD p.1.1 p.1.2 (zaN_G k R φ) x|) 2 cyl := by
          refine (eLpNorm_add_le ((hm _ measurableSet_Iic 0).add hm1) (hm _ measurableSet_Ioi R)
            (by norm_num)).trans ?_
          gcongr
          exact eLpNorm_add_le (hm _ measurableSet_Iic 0) hm1 (by norm_num)
      _ = eLpNorm (fun x => (Set.Iic 0).indicator (guZ d R) x.1 * pD p.1.1 p.1.2 (zaN_G k 0 φ) x)
            2 cyl + eLpNorm (fun x => zaN_wZ d R x.1 * pD p.1.1 p.1.2 φ x) 2 cyl +
            eLpNorm (fun x => (Set.Ioi R).indicator (guZ d R) x.1 *
              pD p.1.1 p.1.2 (zaN_G k R φ) x) 2 cyl := by
          simp only [← Real.norm_eq_abs, eLpNorm_norm]
      _ ≤ ENNReal.ofReal M' * ((k : ℝ≥0∞) * S) + S + ENNReal.ofReal M' * ((k : ℝ≥0∞) * S) := by
          gcongr
      _ = ENNReal.ofReal (2 * M' * k + 1) * S := zaN_arith hM' k S
  calc guSum (guZ d R) (zaN_extH k hd R hφ)
      ≤ ∑ _p : CylinderSobolev.idx k, ENNReal.ofReal (2 * M' * k + 1) * S :=
        Finset.sum_le_sum fun p _ => hpiece p
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]
        ring

end GWMemoir.Neck
