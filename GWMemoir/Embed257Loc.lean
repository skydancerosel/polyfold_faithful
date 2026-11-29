import GWMemoir.Embed257Reduce
import GWMemoir.Embed257Witness

/-!
# Theorem 2.57: the localized gluing, and the one-sided pull-backs of translation-rotation families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57 (p. 58).

`GWMemoir.Neck.Trans257.memoir_theorem_2_57_of_pull` reduces Theorem 2.57 to the one-sided
pull-backs `em257_PullP`, `em257_PullM`.  This file shows that these hypotheses can be met: they
hold for every translation-rotation family (`em257_pullP_of_transRot`, `em257_pullM_of_transRot`),
in particular for the family with `c ≠ 0` of `GWMemoir.Embed257Witness`.

**The localized gluing.**  For `ζ = (c, [u], [v]) ∈ E` and `0 < |a| < 1/2` put

  `L_a ζ = (c, [u - G⁺(s - R/2) u + G⁺(s - R/2) v(s - R, t - ϑ)],
              [v - G⁻(s + R/2) v + G⁻(s + R/2) u(s + R, t + ϑ)])`,

with `G⁺(x) = (1 - β'(x)) β'(2x - 3)` (equal to `1 - β'(x)` for `x ≤ 1`, carried by `[-1, 2]`) and
`G⁻(x) = β'(x)(1 - β'(2x + 3))` (equal to `β'(x)` for `x ≥ -1`, carried by `[-2, 1]`); `L_0 = id`.
Then `c + (L_a ζ)⁺ = ⊕'_a ζ` on `(0, R/2 + 1) × S¹` and `c + (L_a ζ)⁻(s - R, t - ϑ) = ⊕'_a ζ` on
`(R/2 - 1, R) × S¹`.  The four pieces are order-zero terms (`Term0K`) with multipliers carried by
`|x| < 3`, so `a ↦ L_a` is in the class `IsScFam n` (by descent along `Qrep`, as for `Γ - π` in
`GWMemoir.CutoffChange257Ops`).

For a translation-rotation family `⊕'_b(ξ) ∘ φ = ⊕'_a(T(a,v) ξ)` on `Z_a`, so
`ζ^± = (L_a T(a,v) ξ)^±` are the one-sided pull-backs.

## Main results

* `em257_isScFam_L`: `a ↦ L_a` is in the class `IsScFam n` for every `n`.
* `em257_X_rep`: `L_a - id` on representatives is a sum of four order-zero families.
* `em257_pullP_of_transRot`, `em257_pullM_of_transRot`: the hypotheses of
  `memoir_theorem_2_57_of_pull` hold for every translation-rotation family.
* `em257_shiftData_pull`: Theorem 2.57 for the family with `c ≠ 0`, through the one-sided
  pull-backs.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

namespace Trans257

open Glue249

/-! ## 1. The multipliers -/

section Mult

variable {β' : ℝ → ℝ} (hβ' : IsCutoff β')

/-- `G⁺(x) = (1 - β'(x)) β'(2x - 3)`. -/
def em257_Gp (β' : ℝ → ℝ) (x : ℝ) : ℝ := (1 - β' x) * β' (2 * x - 3)

/-- `G⁻(x) = β'(x) (1 - β'(2x + 3))`. -/
def em257_Gm (β' : ℝ → ℝ) (x : ℝ) : ℝ := β' x * (1 - β' (2 * x + 3))

include hβ' in
lemma em257_Gp_of_le {x : ℝ} (hx : x ≤ 1) : em257_Gp β' x = 1 - β' x := by
  rw [em257_Gp, hβ'.one_of_le (2 * x - 3) (by linarith), mul_one]

include hβ' in
lemma em257_Gp_of_ge {x : ℝ} (hx : 2 ≤ x) : em257_Gp β' x = 0 := by
  rw [em257_Gp, hβ'.zero_of_ge (s := 2 * x - 3) (by linarith), mul_zero]

include hβ' in
lemma em257_Gp_of_le_neg {x : ℝ} (hx : x ≤ -1) : em257_Gp β' x = 0 := by
  rw [em257_Gp, hβ'.one_of_le x hx, sub_self, zero_mul]

include hβ' in
lemma em257_Gm_of_ge {x : ℝ} (hx : -1 ≤ x) : em257_Gm β' x = β' x := by
  rw [em257_Gm, hβ'.zero_of_ge (s := 2 * x + 3) (by linarith), sub_zero, mul_one]

include hβ' in
lemma em257_Gm_of_le {x : ℝ} (hx : x ≤ -2) : em257_Gm β' x = 0 := by
  rw [em257_Gm, hβ'.one_of_le (2 * x + 3) (by linarith), sub_self, mul_zero]

include hβ' in
lemma em257_Gm_of_ge_one {x : ℝ} (hx : 1 ≤ x) : em257_Gm β' x = 0 := by
  rw [em257_Gm, hβ'.zero_of_ge (s := x) hx, zero_mul]

include hβ' in
lemma em257_contDiff_Gp : ContDiff ℝ ∞ (em257_Gp β') :=
  (contDiff_const.sub hβ'.smooth).mul
    (hβ'.smooth.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

include hβ' in
lemma em257_contDiff_Gm : ContDiff ℝ ∞ (em257_Gm β') :=
  hβ'.smooth.mul (contDiff_const.sub
    (hβ'.smooth.comp ((contDiff_const.mul contDiff_id).add contDiff_const)))

include hβ' in
lemma em257_Gp_zero {x : ℝ} (hx : 3 ≤ |x|) : em257_Gp β' x = 0 := by
  rcases le_abs'.1 hx with h | h
  · exact em257_Gp_of_le_neg hβ' (by linarith)
  · exact em257_Gp_of_ge hβ' (by linarith)

include hβ' in
lemma em257_Gm_zero {x : ℝ} (hx : 3 ≤ |x|) : em257_Gm β' x = 0 := by
  rcases le_abs'.1 hx with h | h
  · exact em257_Gm_of_le hβ' (by linarith)
  · exact em257_Gm_of_ge_one hβ' (by linarith)

lemma em257_hcs {G : ℝ → ℝ} (hG : ∀ x, 3 ≤ |x| → G x = 0) : HasCompactSupport G :=
  HasCompactSupport.intro (isCompact_Icc (a := (-3 : ℝ)) (b := 3)) fun x hx => by
    refine hG x ?_
    simp only [mem_Icc, not_and_or, not_le] at hx
    rcases hx with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith

lemma em257_mult {G : ℝ → ℝ} (hs : ContDiff ℝ ∞ G) (hG : ∀ x, 3 ≤ |x| → G x = 0) (n : ℕ) :
    Mult n G := by
  obtain ⟨C, hC⟩ := hs.continuous.bounded_above_of_compact_support (em257_hcs hG)
  exact mult_of_deriv hs (C := C) (fun s => by have := hC s; rwa [Real.norm_eq_abs] at this)
    (em257_hcs hG).deriv n


include hβ' in
lemma em257_multP (n : ℕ) : Mult n (em257_Gp β') :=
  em257_mult (em257_contDiff_Gp hβ') (fun _ h => em257_Gp_zero hβ' h) n

include hβ' in
lemma em257_multM (n : ℕ) : Mult n (em257_Gm β') :=
  em257_mult (em257_contDiff_Gm hβ') (fun _ h => em257_Gm_zero hβ' h) n

/-- Multiplication by `G⁺` as a middle operator. -/
def em257_MP : MidK := mulMidK (em257_Gp β') (em257_multP hβ')

/-- Multiplication by `G⁻` as a middle operator. -/
def em257_MM : MidK := mulMidK (em257_Gm β') (em257_multM hβ')

lemma em257_loc_MP : (em257_MP hβ').Loc := loc_mulMidK _ fun _ h => em257_Gp_zero hβ' h

lemma em257_loc_MM : (em257_MM hβ').Loc := loc_mulMidK _ fun _ h => em257_Gm_zero hβ' h

end Mult

/-! ## 2. The four order-zero terms -/

section Terms

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β' : ℝ → ℝ} (hβ' : IsCutoff β')

local notation "Ep" => scPair δ h0 hmono

/-- `(c, u, v) ↦ -(0, [G⁺(s - R/2) u], 0)`. -/
def em257_tPu : Term0K δ h0 hmono (Erep δ h0 hmono) Ep :=
  cc257_mkT0 δ h0 hmono (em257_MP hβ') (em257_loc_MP hβ') lA lB halfShift_AB (per_AB _) 3
    (smulSc (-1) (cc257_LP δ h0 hmono)) (prU δ h0 hmono)

/-- `(c, u, v) ↦ (0, [G⁺(s - R/2) v(s - R, t - ϑ)], 0)`. -/
def em257_tPv : Term0K δ h0 hmono (Erep δ h0 hmono) Ep :=
  cc257_mkT0 δ h0 hmono (em257_MP hβ') (em257_loc_MP hβ') lA lC halfShift_AC (per_AC _) 3
    (cc257_LP δ h0 hmono) (prV δ h0 hmono)

/-- `(c, u, v) ↦ (0, 0, [G⁻(s + R/2) u(s + R, t + ϑ)])`. -/
def em257_tNu : Term0K δ h0 hmono (Erep δ h0 hmono) Ep :=
  cc257_mkT0 δ h0 hmono (em257_MM hβ') (em257_loc_MM hβ') lD lB halfShift_DB (per_DB _) 3
    (cc257_LN δ h0 hmono) (prU δ h0 hmono)

/-- `(c, u, v) ↦ -(0, 0, [G⁻(s + R/2) v])`. -/
def em257_tNv : Term0K δ h0 hmono (Erep δ h0 hmono) Ep :=
  cc257_mkT0 δ h0 hmono (em257_MM hβ') (em257_loc_MM hβ') lD lC halfShift_DC (per_DC _) 3
    (smulSc (-1) (cc257_LN δ h0 hmono)) (prV δ h0 hmono)

/-- The sum of the four order-zero families. -/
def em257_S (a : ℂ) : ScOperator (Erep δ h0 hmono) Ep :=
  fam0K (em257_tPu δ h0 hmono hβ') a + fam0K (em257_tPv δ h0 hmono hβ') a +
    fam0K (em257_tNu δ h0 hmono hβ') a + fam0K (em257_tNv δ h0 hmono hβ') a

theorem em257_isScFam_S (n : ℕ) :
    IsScFam n ℂ (Erep δ h0 hmono) Ep (ballπ (ContinuousLinearMap.id ℝ ℂ))
      (em257_S δ h0 hmono hβ') :=
  (((isScFam_fam0K _ n).add (isScFam_fam0K _ n)).add (isScFam_fam0K _ n)).add
    (isScFam_fam0K _ n)

end Terms

/-! ## 3. The localized gluing on `E` -/

section Ops

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β' : ℝ → ℝ} (hβ' : IsCutoff β')

local notation "Ep" => scPair δ h0 hmono
local notation "Hp" => scHalfPos δ h0 hmono
local notation "Hn" => scHalfNeg δ h0 hmono
local notation "hdm" m => δ_nonneg δ h0 hmono m

/-- The values of `[u] ↦ [G⁺(s - R/2) u]`. -/
lemma em257_valP (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) (c : ℝ × ℝ) {m : ℕ} (u : H (3 + m) (hdm m)) :
    valCLM (3 + m) (hdm m) (stK (em257_MP hβ') α γ (3 + m) (hdm m) c u) =ᵐ[cyl] fun x =>
      em257_Gp β' (x.1 - (α c).1) * valCLM (3 + m) (hdm m) u
        (shT ((α c).1 + (γ c).1) ((α c).2 + (γ c).2) x) :=
  cc257_val_stK _ (em257_multP hβ') α γ c u

lemma em257_valM (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) (c : ℝ × ℝ) {m : ℕ} (u : H (3 + m) (hdm m)) :
    valCLM (3 + m) (hdm m) (stK (em257_MM hβ') α γ (3 + m) (hdm m) c u) =ᵐ[cyl] fun x =>
      em257_Gm β' (x.1 - (α c).1) * valCLM (3 + m) (hdm m) u
        (shT ((α c).1 + (γ c).1) ((α c).2 + (γ c).2) x) :=
  cc257_val_stK _ (em257_multM hβ') α γ c u

/-- `[u] ↦ [G⁺(s - R/2) u]` on `H(ℝ⁺ × S¹)`. -/
def em257_PG1 (c : ℝ × ℝ) : ScOperator Hp Hp :=
  tr257_qOp δ h0 hmono (Ioi 0) (Ioi 0) measurableSet_Ioi measurableSet_Ioi
    (stScK δ h0 hmono ⟨em257_MP hβ', lA, lB⟩ 3 c) fun m u hu => by
      filter_upwards [em257_valP δ h0 hmono hβ' lA lB c (m := m) u, hu, ae_snd_mem]
        with x h1 h2 h3 hx
      refine h1.trans ?_
      simp only [lA_apply, lB_apply, add_neg_cancel, add_zero]
      rw [cc257_shT_zero h3, h2 hx, mul_zero]

/-- `[v] ↦ [G⁺(s - R/2) v(s - R, t - ϑ)]`, `H(ℝ⁻ × S¹) → H(ℝ⁺ × S¹)`, for `R ≥ 4`. -/
def em257_PG2 (c : ℝ × ℝ) (hc : 4 ≤ c.1) : ScOperator Hn Hp :=
  tr257_qOp δ h0 hmono (Iio 0) (Ioi 0) measurableSet_Iio measurableSet_Ioi
    (stScK δ h0 hmono ⟨em257_MP hβ', lA, lC⟩ 3 c) fun m u hu => by
      have hq := (measurePreserving_shT c.1 c.2).quasiMeasurePreserving
      filter_upwards [em257_valP δ h0 hmono hβ' lA lC c (m := m) u, hq.ae hu] with x h1 h2 hx
      refine h1.trans ?_
      simp only [lA_apply, lC_apply, zero_add]
      rw [show c.1 / 2 + c.1 / 2 = c.1 by ring]
      by_cases hs : x.1 - c.1 < 0
      · rw [h2 (by simpa [shT] using hs), mul_zero]
      · simp only [mem_Ioi] at hx
        rw [em257_Gp_of_ge hβ' (by linarith), zero_mul]

/-- `[v] ↦ [G⁻(s + R/2) v]` on `H(ℝ⁻ × S¹)`. -/
def em257_NG1 (c : ℝ × ℝ) : ScOperator Hn Hn :=
  tr257_qOp δ h0 hmono (Iio 0) (Iio 0) measurableSet_Iio measurableSet_Iio
    (stScK δ h0 hmono ⟨em257_MM hβ', lD, lC⟩ 3 c) fun m u hu => by
      filter_upwards [em257_valM δ h0 hmono hβ' lD lC c (m := m) u, hu, ae_snd_mem]
        with x h1 h2 h3 hx
      refine h1.trans ?_
      simp only [lD_apply, lC_apply, neg_add_cancel]
      rw [cc257_shT_zero h3, h2 hx, mul_zero]

/-- `[u] ↦ [G⁻(s + R/2) u(s + R, t + ϑ)]`, `H(ℝ⁺ × S¹) → H(ℝ⁻ × S¹)`, for `R ≥ 4`. -/
def em257_NG2 (c : ℝ × ℝ) (hc : 4 ≤ c.1) : ScOperator Hp Hn :=
  tr257_qOp δ h0 hmono (Ioi 0) (Iio 0) measurableSet_Ioi measurableSet_Iio
    (stScK δ h0 hmono ⟨em257_MM hβ', lD, lB⟩ 3 c) fun m u hu => by
      have hq := (measurePreserving_shT (-(c.1 / 2) + -(c.1 / 2)) (-c.2 + 0)).quasiMeasurePreserving
      filter_upwards [em257_valM δ h0 hmono hβ' lD lB c (m := m) u, hq.ae hu] with x h1 h2 hx
      refine h1.trans ?_
      simp only [lD_apply, lB_apply]
      simp only [mem_Iio] at hx
      by_cases hs : 0 < x.1 + c.1
      · rw [h2 (by simp only [shT, mem_Ioi]; linarith), mul_zero]
      · rw [em257_Gm_of_le hβ' (by linarith), zero_mul]

/-- The projection `E = ℝ ⊕ H(ℝ⁺) ⊕ H(ℝ⁻) → H(ℝ⁺)`. -/
def em257_πp : ScOperator Ep Hp :=
  (fstSc Hp Hn).comp
    (sndSc (ScBanach.const ℝ) ((scHalfPos δ h0 hmono).prod (scHalfNeg δ h0 hmono)))
/-- The projection `E → H(ℝ⁻)`. -/
def em257_πn : ScOperator Ep Hn :=
  (sndSc Hp Hn).comp
    (sndSc (ScBanach.const ℝ) ((scHalfPos δ h0 hmono).prod (scHalfNeg δ h0 hmono)))
/-- The injection `H(ℝ⁺) → E`. -/
def em257_ιp : ScOperator Hp Ep :=
  (inrSc (ScBanach.const ℝ) ((scHalfPos δ h0 hmono).prod (scHalfNeg δ h0 hmono))).comp
    (inlSc Hp Hn)
/-- The injection `H(ℝ⁻) → E`. -/
def em257_ιn : ScOperator Hn Ep :=
  (inrSc (ScBanach.const ℝ) ((scHalfPos δ h0 hmono).prod (scHalfNeg δ h0 hmono))).comp
    (inrSc Hp Hn)

/-- `L_c - id` on `E`. -/
def em257_Xc (c : ℝ × ℝ) (hc : 4 ≤ c.1) : ScOperator Ep Ep :=
  (em257_ιp δ h0 hmono).comp
      (smulSc (-1) ((em257_PG1 δ h0 hmono hβ' c).comp (em257_πp δ h0 hmono)) +
        (em257_PG2 δ h0 hmono hβ' c hc).comp (em257_πn δ h0 hmono)) +
    (em257_ιn δ h0 hmono).comp
      (smulSc (-1) ((em257_NG1 δ h0 hmono hβ' c).comp (em257_πn δ h0 hmono)) +
        (em257_NG2 δ h0 hmono hβ' c hc).comp (em257_πp δ h0 hmono))

lemma em257_four_le {a : ℂ} (ha : a ∈ omgA) : 4 ≤ (cc a).1 :=
  (four_lt_glLength ha.1 ha.2).le

open scoped Classical in
/-- **`L_a - id`** (`0` for `a ∉ omgA`). -/
def em257_X (a : ℂ) : ScOperator Ep Ep :=
  if h : a ∈ omgA then em257_Xc δ h0 hmono hβ' (cc a) (em257_four_le h)
  else ScOperator.zeroOp Ep Ep

/-- **The localized gluing `L_a`.** -/
def em257_L (a : ℂ) : ScOperator Ep Ep := ScOperator.id Ep + em257_X δ h0 hmono hβ' a

lemma em257_X_of_mem {a : ℂ} (ha : a ∈ omgA) :
    em257_X δ h0 hmono hβ' a = em257_Xc δ h0 hmono hβ' (cc a) (em257_four_le ha) := by
  simp only [em257_X, dif_pos ha]

lemma em257_L_of_not {a : ℂ} (ha : a ∉ omgA) (m : ℕ) (x : Ep m) :
    em257_L δ h0 hmono hβ' a m x = x := by
  have e : em257_X δ h0 hmono hβ' a = ScOperator.zeroOp Ep Ep := by
    simp only [em257_X, dif_neg ha]
  change x + em257_X δ h0 hmono hβ' a m x = x
  rw [e]
  change x + 0 = x
  rw [add_zero]

end Ops

/-! ## 4. The class of `L` -/

section Class

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β' : ℝ → ℝ} (hβ' : IsCutoff β')

local notation "Ep" => scPair δ h0 hmono
local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "B2" => ballπ (ContinuousLinearMap.id ℝ ℂ)

/-- **`L_a - id` on representatives** is the sum of the four order-zero families. -/
theorem em257_X_rep (a : ℂ) (m : ℕ) (x : (Erep δ h0 hmono) m) :
    em257_X δ h0 hmono hβ' a m (Qrep δ h0 hmono m x) = em257_S δ h0 hmono hβ' a m x := by
  obtain ⟨c, u, v⟩ := x
  have eQ : Qrep δ h0 hmono m (c, u, v) = (c, qP δ h0 hmono m u, qN δ h0 hmono m v) :=
    Qrep_apply δ h0 hmono m c _
  rw [eQ]
  change _ = fam0K (em257_tPu δ h0 hmono hβ') a m (c, u, v) +
      fam0K (em257_tPv δ h0 hmono hβ') a m (c, u, v) +
      fam0K (em257_tNu δ h0 hmono hβ') a m (c, u, v) +
      fam0K (em257_tNv δ h0 hmono hβ') a m (c, u, v)
  by_cases hΩ : a ∈ omgA
  · rw [em257_X_of_mem δ h0 hmono hβ' hΩ, fam0K_of_mem _ hΩ, fam0K_of_mem _ hΩ,
      fam0K_of_mem _ hΩ, fam0K_of_mem _ hΩ]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (0 : ℝ) + 0 = (-1 : ℝ) * 0 + 0 + 0 + (-1 : ℝ) * 0
      ring
    · change (-1 : ℝ) • qP δ h0 hmono m (stK (em257_MP hβ') lA lB (3 + m) (hdm m) (cc a) u) +
            qP δ h0 hmono m (stK (em257_MP hβ') lA lC (3 + m) (hdm m) (cc a) v) + 0 =
          (-1 : ℝ) • qP δ h0 hmono m (stK (em257_MP hβ') lA lB (3 + m) (hdm m) (cc a) u) +
            qP δ h0 hmono m (stK (em257_MP hβ') lA lC (3 + m) (hdm m) (cc a) v) + 0 +
            (-1 : ℝ) • 0
      simp only [smul_zero, add_zero]
    · change 0 + ((-1 : ℝ) • qN δ h0 hmono m (stK (em257_MM hβ') lD lC (3 + m) (hdm m) (cc a) v) +
            qN δ h0 hmono m (stK (em257_MM hβ') lD lB (3 + m) (hdm m) (cc a) u)) =
          (-1 : ℝ) • 0 + 0 +
            qN δ h0 hmono m (stK (em257_MM hβ') lD lB (3 + m) (hdm m) (cc a) u) +
            (-1 : ℝ) • qN δ h0 hmono m (stK (em257_MM hβ') lD lC (3 + m) (hdm m) (cc a) v)
      rw [smul_zero]
      abel
  · have e : em257_X δ h0 hmono hβ' a = ScOperator.zeroOp Ep Ep := by
      simp only [em257_X, dif_neg hΩ]
    rw [e, fam0K_of_not _ hΩ, fam0K_of_not _ hΩ, fam0K_of_not _ hΩ, fam0K_of_not _ hΩ]
    simp
    rfl

/-- **`L_a - id` is in the class `IsScFam n`**, by descent along `Qrep`. -/
theorem em257_isScFam_X (n : ℕ) : IsScFam n ℂ Ep Ep B2 (em257_X δ h0 hmono hβ') :=
  IsScFam.descend (isOpen_ballπ _) (Qrep δ h0 hmono) (Qrep_surjective δ h0 hmono)
    (fun a _ m x => em257_X_rep δ h0 hmono hβ' a m x) (em257_isScFam_S δ h0 hmono hβ' n)

/-- **The localized gluing `L` is in the class `IsScFam n`** for every `n`. -/
theorem em257_isScFam_L (n : ℕ) : IsScFam n ℂ Ep Ep B2 (em257_L δ h0 hmono hβ') :=
  (isScFam_const n B2 (ScOperator.id Ep)).add (em257_isScFam_X δ h0 hmono hβ' n)

end Class

/-! ## 5. The one-sided pull-backs of translation-rotation families -/

section Pull

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β' : ℝ → ℝ} (hβ' : IsCutoff β')

local notation "Ep" => scPair δ h0 hmono
local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "vl" u => (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

/-- The `+` component of `L_a(c₀, [u], [v])`. -/
lemma em257_L_fstH {a : ℂ} (ha : a ∈ omgA) (c₀ : ℝ) (u v : H (3 + 0) (hdm 0)) :
    (em257_L δ h0 hmono hβ' a 0 (c₀, qP δ h0 hmono 0 u, qN δ h0 hmono 0 v)).2.1 =
      qP δ h0 hmono 0 (u + (-1 : ℝ) • stK (em257_MP hβ') lA lB (3 + 0) (hdm 0) (cc a) u +
        stK (em257_MP hβ') lA lC (3 + 0) (hdm 0) (cc a) v) := by
  change qP δ h0 hmono 0 u + (em257_X δ h0 hmono hβ' a 0
    (c₀, qP δ h0 hmono 0 u, qN δ h0 hmono 0 v)).2.1 = _
  rw [em257_X_of_mem δ h0 hmono hβ' ha]
  change qP δ h0 hmono 0 u + ((-1 : ℝ) •
      qP δ h0 hmono 0 (stK (em257_MP hβ') lA lB (3 + 0) (hdm 0) (cc a) u) +
      qP δ h0 hmono 0 (stK (em257_MP hβ') lA lC (3 + 0) (hdm 0) (cc a) v) + 0) = _
  rw [map_add, map_add, map_smul]
  abel

/-- The `-` component of `L_a(c₀, [u], [v])`. -/
lemma em257_L_sndH {a : ℂ} (ha : a ∈ omgA) (c₀ : ℝ) (u v : H (3 + 0) (hdm 0)) :
    (em257_L δ h0 hmono hβ' a 0 (c₀, qP δ h0 hmono 0 u, qN δ h0 hmono 0 v)).2.2 =
      qN δ h0 hmono 0 (v + (-1 : ℝ) • stK (em257_MM hβ') lD lC (3 + 0) (hdm 0) (cc a) v +
        stK (em257_MM hβ') lD lB (3 + 0) (hdm 0) (cc a) u) := by
  change qN δ h0 hmono 0 v + (em257_X δ h0 hmono hβ' a 0
    (c₀, qP δ h0 hmono 0 u, qN δ h0 hmono 0 v)).2.2 = _
  rw [em257_X_of_mem δ h0 hmono hβ' ha]
  change qN δ h0 hmono 0 v + (0 + ((-1 : ℝ) •
      qN δ h0 hmono 0 (stK (em257_MM hβ') lD lC (3 + 0) (hdm 0) (cc a) v) +
      qN δ h0 hmono 0 (stK (em257_MM hβ') lD lB (3 + 0) (hdm 0) (cc a) u))) = _
  rw [map_add, map_add, map_smul]
  abel

/-- The values of the `+` component. -/
lemma em257_val_wP (a : ℂ) (u v : H (3 + 0) (hdm 0)) :
    ∀ᵐ x ∂cyl, (vl (u + (-1 : ℝ) • stK (em257_MP hβ') lA lB (3 + 0) (hdm 0) (cc a) u +
        stK (em257_MP hβ') lA lC (3 + 0) (hdm 0) (cc a) v)) x =
      (vl u) x - em257_Gp β' (x.1 - glLength a / 2) * (vl u) x +
        em257_Gp β' (x.1 - glLength a / 2) * (vl v) (shT (glLength a) (glTwist a) x) := by
  rw [map_add, map_add, map_smul]
  filter_upwards [Lp.coeFn_add (valCLM (3 + 0) (hdm 0) u + (-1 : ℝ) •
      valCLM (3 + 0) (hdm 0) (stK (em257_MP hβ') lA lB (3 + 0) (hdm 0) (cc a) u))
      (valCLM (3 + 0) (hdm 0) (stK (em257_MP hβ') lA lC (3 + 0) (hdm 0) (cc a) v)),
    Lp.coeFn_add (valCLM (3 + 0) (hdm 0) u) ((-1 : ℝ) •
      valCLM (3 + 0) (hdm 0) (stK (em257_MP hβ') lA lB (3 + 0) (hdm 0) (cc a) u)),
    Lp.coeFn_smul (-1 : ℝ)
      (valCLM (3 + 0) (hdm 0) (stK (em257_MP hβ') lA lB (3 + 0) (hdm 0) (cc a) u)),
    em257_valP δ h0 hmono hβ' lA lB (cc a) u, em257_valP δ h0 hmono hβ' lA lC (cc a) v,
    ae_snd_mem] with x e1 e2 e3 e4 e5 e6
  rw [e1, Pi.add_apply, e2, Pi.add_apply, e3, Pi.smul_apply, e4, e5]
  simp only [lA_apply, lB_apply, lC_apply, cc, add_neg_cancel, add_zero, zero_add, smul_eq_mul]
  rw [cc257_shT_zero e6, show glLength a / 2 + glLength a / 2 = glLength a by ring]
  ring

/-- The values of the `-` component. -/
lemma em257_val_wM (a : ℂ) (u v : H (3 + 0) (hdm 0)) :
    ∀ᵐ y ∂cyl, (vl (v + (-1 : ℝ) • stK (em257_MM hβ') lD lC (3 + 0) (hdm 0) (cc a) v +
        stK (em257_MM hβ') lD lB (3 + 0) (hdm 0) (cc a) u)) y =
      (vl v) y - em257_Gm β' (y.1 + glLength a / 2) * (vl v) y +
        em257_Gm β' (y.1 + glLength a / 2) * (vl u) (shT (-glLength a) (-glTwist a) y) := by
  rw [map_add, map_add, map_smul]
  filter_upwards [Lp.coeFn_add (valCLM (3 + 0) (hdm 0) v + (-1 : ℝ) •
      valCLM (3 + 0) (hdm 0) (stK (em257_MM hβ') lD lC (3 + 0) (hdm 0) (cc a) v))
      (valCLM (3 + 0) (hdm 0) (stK (em257_MM hβ') lD lB (3 + 0) (hdm 0) (cc a) u)),
    Lp.coeFn_add (valCLM (3 + 0) (hdm 0) v) ((-1 : ℝ) •
      valCLM (3 + 0) (hdm 0) (stK (em257_MM hβ') lD lC (3 + 0) (hdm 0) (cc a) v)),
    Lp.coeFn_smul (-1 : ℝ)
      (valCLM (3 + 0) (hdm 0) (stK (em257_MM hβ') lD lC (3 + 0) (hdm 0) (cc a) v)),
    em257_valM δ h0 hmono hβ' lD lC (cc a) v, em257_valM δ h0 hmono hβ' lD lB (cc a) u,
    ae_snd_mem] with x e1 e2 e3 e4 e5 e6
  rw [e1, Pi.add_apply, e2, Pi.add_apply, e3, Pi.smul_apply, e4, e5]
  simp only [lD_apply, lB_apply, lC_apply, cc, neg_add_cancel, add_zero, smul_eq_mul,
    sub_neg_eq_add]
  rw [cc257_shT_zero e6, show -(glLength a / 2) + -(glLength a / 2) = -glLength a by ring]
  ring

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable {D : tr257_Data W} {c θp θm : ℂ × W → ℝ}

variable {δ h0 hmono} in
/-- **The glued map of a translation-rotation family, pulled back by `φ`**, on `(0, R(a)) × S¹`:
`⊕'_b(ξ) ∘ φ = c + β'_a u(φ⁺) + (1 - β'_a) v(φ⁻ ∘ (s - R, t - ϑ))`. -/
lemma em257_glue_transRot (hT : tr257_IsTransRot D c θp θm) {p : ℂ × W} (hp : p ∈ D.dom)
    (ha : p.1 ≠ 0) {ξ : Ep 0} {u v : H (3 + 0) (hdm 0)} (hu : qP δ h0 hmono 0 u = ξ.2.1)
    (hv : qN δ h0 hmono 0 v = ξ.2.2) {U : H (3 + 0) (hdm 0)}
    (hU : qZ δ h0 hmono (R := glLength (D.b p)) 0 U =
      (Phi δ h0 hmono hβ' (two_le_glLength (D.b_ne p hp ha) (D.b_lt p hp)) (glTwist (D.b p)) 0
        ξ).1) :
    ∀ᵐ x ∂cyl, x.1 ∈ Ioo 0 (glLength p.1) →
      (vl U) (shT (-c p) (-θp p) x) = ξ.1 +
        βa β' (glLength p.1) x.1 * (vl u) (shT (-c p) (-θp p) x) +
        (1 - βa β' (glLength p.1) x.1) *
          (vl v) (shT (c p) (-θm p) (shT (glLength p.1) (glTwist p.1) x)) := by
  have hb := D.b_ne p hp ha
  have hb2 := D.b_lt p hp
  have hq1 := (measurePreserving_shT (-c p) (-θp p)).quasiMeasurePreserving
  have hRb : glLength (D.b p) = glLength p.1 + 2 * c p := tr257_len hT hp ha
  have hc0 := hT.c_nonneg p hp
  have hrepb : (Phi δ h0 hmono hβ' (two_le_glLength hb hb2) (glTwist (D.b p)) 0 ξ).1 =
      qZ δ h0 hmono (R := glLength (D.b p)) 0
        (ξ.1 • toH (3 + 0) (hdm 0) (isTest_chiZ (glLength (D.b p))) +
          mulHL _ (m1 hβ' (glLength (D.b p)) (3 + 0)) u +
          mulHL _ (m2 hβ' (glLength (D.b p)) (3 + 0))
            (shH (glLength (D.b p)) (glTwist (D.b p)) v)) := by
    have := tr257_phi_fst (δ := δ) (h0 := h0) (hmono := hmono) hβ' (two_le_glLength hb hb2)
      (glTwist (D.b p)) ξ.1 u v
    rw [hu, hv] at this
    exact this
  have eU := tr257_ae_of_mk_eq (δ := δ) (h0 := h0) (hmono := hmono)
    (I := Ioo 0 (glLength (D.b p))) (hI := measurableSet_Ioo) (m := 0) (hU.trans hrepb)
  have eU' := hq1.ae eU
  have hg0' := hq1.ae_eq_comp (tr257_val_glue (δ := δ) (h0 := h0) (hmono := hmono) hβ'
    (glLength (D.b p)) (glLength (D.b p)) (glTwist (D.b p)) ξ.1 u v)
  filter_upwards [eU', hg0'] with x x2 x3 hx
  have hxs : (shT (-c p) (-θp p) x).1 ∈ Ioo 0 (glLength (D.b p)) := by
    simp only [shT, mem_Ioo] at hx ⊢
    constructor <;> linarith [hx.1, hx.2]
  simp only [Function.comp] at x3
  rw [x2 hxs, x3, tr257_shT_comm hT hp ha x, chiZ_one ⟨hxs.1.le, hxs.2.le⟩]
  have hβe : βa β' (glLength (D.b p)) (shT (-c p) (-θp p) x).1 = βa β' (glLength p.1) x.1 := by
    simp only [βa, shT, hRb]
    congr 1
    ring
  rw [hβe]
  ring

/-- `L ∘ G` is sc-smooth on `D_ε ⊕ V ⊕ E`, for a translation-rotation family. -/
theorem em257_isScSmooth_LG (hT : tr257_IsTransRot D c θp θm) :
    IsScSmooth (famDom Ep D.dom)
      (famMap (em257_L δ h0 hmono hβ') ∘ tr257_G δ h0 hmono c θp θm) := by
  have hU := isScDomain_famDom (X := Ep) D.isOpen_dom
  have hV : IsScDomain ((ScBanach.const ℂ).prod Ep)
      {q : ((ScBanach.const ℂ).prod Ep) 0 | ‖q.1‖ < 1 / 2} := by
    rw [← Glue249.famDom_ballπ_pair]
    exact isScDomain_famDom (isOpen_ballπ _)
  have hL : IsScSmooth (E := (ScBanach.const ℂ).prod Ep) (F := Ep)
      {q : ((ScBanach.const ℂ).prod Ep) 0 | ‖q.1‖ < 1 / 2}
      (famMap (em257_L δ h0 hmono hβ')) := fun n => by
    rw [← Glue249.famDom_ballπ_pair]
    exact (em257_isScFam_L δ h0 hmono hβ' n).isSck (isOpen_ballπ _)
  have hG := tr257_isScSmooth_G δ h0 hmono D.isOpen_dom hT.c_smooth hT.θp_smooth hT.θm_smooth
    hT.c_nonneg
  exact IsScSmooth.comp hU hV hL hG fun q hq => by
    change ‖(tr257_G δ h0 hmono c θp θm q).1‖ < 1 / 2
    rw [tr257_G_apply]
    exact tr257_lt_half (D := D) (p := q.1) hq

/-- **The `+` pull-back of a translation-rotation family**: `ζ⁺ = (L_a T(a,v) ξ)⁺` satisfies the
hypothesis `em257_PullP` of `memoir_theorem_2_57_of_pull`. -/
theorem em257_pullP_of_transRot (hT : tr257_IsTransRot D c θp θm) :
    em257_PullP δ h0 hmono hβ' D := by
  have hU := isScDomain_famDom (X := Ep) D.isOpen_dom
  refine ⟨⇑(em257_πp δ h0 hmono 0) ∘
      (famMap (em257_L δ h0 hmono hβ') ∘ tr257_G δ h0 hmono c θp θm),
    IsScSmooth.comp hU (isScDomain_univ _) ((em257_πp δ h0 hmono).isScSmooth (isScDomain_univ _))
      (em257_isScSmooth_LG δ h0 hmono hβ' hT) (fun _ _ => trivial), fun q hq => ?_⟩
  have hZ : (⇑(em257_πp δ h0 hmono 0) ∘
      (famMap (em257_L δ h0 hmono hβ') ∘ tr257_G δ h0 hmono c θp θm)) q =
      (em257_L δ h0 hmono hβ' q.1.1 0 (tr257_TOp δ h0 hmono c θp θm q.1 0 q.2)).2.1 := rfl
  rw [hZ]
  unfold em257_PullCondP
  rw [tr257_fp_eq hT hq]
  obtain ⟨v, hv⟩ : ∃ v, qN δ h0 hmono 0 v = q.2.2.2 := Submodule.mkQ_surjective _ _
  by_cases ha : q.1.1 = 0
  · rw [if_pos ha]
    intro u u' hu hu'
    rw [tr257_T_rep hT hq hu hv] at hu'
    erw [em257_L_of_not δ h0 hmono hβ' (fun h => h.1 ha)] at hu'
    have e := tr257_ae_of_mk_eq (δ := δ) (h0 := h0) (hmono := hmono) (I := Ioi 0)
      (hI := measurableSet_Ioi) (m := 0) hu'
    filter_upwards [e, val_shH (-c q.1) (-θp q.1) u] with x x1 x2 hx
    rw [x1 hx, x2]
  · have ha2 := tr257_lt_half hq
    have hb := D.b_ne q.1 hq ha
    have hb2 := D.b_lt q.1 hq
    rw [if_neg ha, dif_pos ⟨ha2, hb, hb2⟩]
    intro U u' hU hu'
    obtain ⟨u, hu⟩ : ∃ u, qP δ h0 hmono 0 u = q.2.2.1 := Submodule.mkQ_surjective _ _
    have hΩ : q.1.1 ∈ omgA := ⟨ha, ha2⟩
    rw [tr257_T_rep hT hq hu hv, em257_L_fstH δ h0 hmono hβ' hΩ] at hu'
    have e := tr257_ae_of_mk_eq (δ := δ) (h0 := h0) (hmono := hmono) (I := Ioi 0)
      (hI := measurableSet_Ioi) (m := 0) hu'
    have hR4 := four_lt_glLength ha ha2
    have hq3 := (measurePreserving_shT (glLength q.1.1) (glTwist q.1.1)).quasiMeasurePreserving
    filter_upwards [e, em257_val_wP δ h0 hmono hβ' q.1.1 (shH (-c q.1) (-θp q.1) u)
        (shH (c q.1) (-θm q.1) v),
      em257_glue_transRot hβ' hT hq ha hu hv hU, val_shH (-c q.1) (-θp q.1) u,
      hq3.ae_eq_comp (val_shH (c q.1) (-θm q.1) v)] with x x1 x2 x3 x4 x5 hx
    simp only [Function.comp] at x5
    rw [x1 hx.1, x2, x3 ⟨hx.1, by linarith [hx.2]⟩, x4, x5,
      em257_Gp_of_le hβ' (by linarith [hx.2])]
    simp only [βa]
    ring

/-- **The `-` pull-back of a translation-rotation family**: `ζ⁻ = (L_a T(a,v) ξ)⁻` satisfies the
hypothesis `em257_PullM` of `memoir_theorem_2_57_of_pull`. -/
theorem em257_pullM_of_transRot (hT : tr257_IsTransRot D c θp θm) :
    em257_PullM δ h0 hmono hβ' D := by
  have hU := isScDomain_famDom (X := Ep) D.isOpen_dom
  refine ⟨⇑(em257_πn δ h0 hmono 0) ∘
      (famMap (em257_L δ h0 hmono hβ') ∘ tr257_G δ h0 hmono c θp θm),
    IsScSmooth.comp hU (isScDomain_univ _) ((em257_πn δ h0 hmono).isScSmooth (isScDomain_univ _))
      (em257_isScSmooth_LG δ h0 hmono hβ' hT) (fun _ _ => trivial), fun q hq => ?_⟩
  have hZ : (⇑(em257_πn δ h0 hmono 0) ∘
      (famMap (em257_L δ h0 hmono hβ') ∘ tr257_G δ h0 hmono c θp θm)) q =
      (em257_L δ h0 hmono hβ' q.1.1 0 (tr257_TOp δ h0 hmono c θp θm q.1 0 q.2)).2.2 := rfl
  rw [hZ]
  unfold em257_PullCondM
  rw [tr257_fp_eq hT hq, tr257_fm_eq hT hq]
  obtain ⟨u, hu⟩ : ∃ u, qP δ h0 hmono 0 u = q.2.2.1 := Submodule.mkQ_surjective _ _
  by_cases ha : q.1.1 = 0
  · rw [if_pos ha]
    intro v v' hv hv'
    rw [tr257_T_rep hT hq hu hv] at hv'
    erw [em257_L_of_not δ h0 hmono hβ' (fun h => h.1 ha)] at hv'
    have e := tr257_ae_of_mk_eq (δ := δ) (h0 := h0) (hmono := hmono) (I := Iio 0)
      (hI := measurableSet_Iio) (m := 0) hv'
    filter_upwards [e, val_shH (c q.1) (-θm q.1) v] with x x1 x2 hx
    rw [x1 hx, x2]
  · have ha2 := tr257_lt_half hq
    have hb := D.b_ne q.1 hq ha
    have hb2 := D.b_lt q.1 hq
    rw [if_neg ha, dif_pos ⟨ha2, hb, hb2⟩]
    intro U v' hU hv'
    obtain ⟨v, hv⟩ : ∃ v, qN δ h0 hmono 0 v = q.2.2.2 := Submodule.mkQ_surjective _ _
    have hΩ : q.1.1 ∈ omgA := ⟨ha, ha2⟩
    rw [tr257_T_rep hT hq hu hv, em257_L_sndH δ h0 hmono hβ' hΩ] at hv'
    have e := tr257_ae_of_mk_eq (δ := δ) (h0 := h0) (hmono := hmono) (I := Iio 0)
      (hI := measurableSet_Iio) (m := 0) hv'
    have hR4 := four_lt_glLength ha ha2
    have hq3 := (measurePreserving_shT (glLength q.1.1) (glTwist q.1.1)).quasiMeasurePreserving
    filter_upwards [hq3.ae e, hq3.ae (em257_val_wM δ h0 hmono hβ' q.1.1
        (shH (-c q.1) (-θp q.1) u) (shH (c q.1) (-θm q.1) v)),
      em257_glue_transRot hβ' hT hq ha hu hv hU, val_shH (-c q.1) (-θp q.1) u,
      hq3.ae_eq_comp (val_shH (c q.1) (-θm q.1) v), ae_snd_mem] with x x1 x2 x3 x4 x5 x6 hx
    simp only [Function.comp] at x5
    have hy : (shT (glLength q.1.1) (glTwist q.1.1) x).1 + glLength q.1.1 / 2 =
        x.1 - glLength q.1.1 / 2 := by
      simp only [shT]; ring
    rw [x1 (by simp only [shT, mem_Iio]; linarith [hx.2]), x2, shT_shT x6, hy,
      x3 ⟨by linarith [hx.1], hx.2⟩, x4, x5, em257_Gm_of_ge hβ' (by linarith [hx.1])]
    simp only [βa]
    ring

end Pull

/-! ## 6. The family with `c ≠ 0` -/

/-- **Theorem 2.57 for the translation family with `c ≠ 0`, through the one-sided pull-backs**
(`δ_m = m + 1`, cut-offs `β = stdCutoff`, `β' = cc257_altCutoff`): the hypotheses of
`memoir_theorem_2_57_of_pull` hold, by `em257_pullP_of_transRot`, `em257_pullM_of_transRot`. -/
theorem em257_shiftData_pull :
    MemoirTheorem257 (fun m : ℕ => (m : ℝ) + 1) (by positivity)
      (fun i j h => by simp only; exact_mod_cast Nat.add_lt_add_right h 1)
      isCutoff_stdCutoff cc257_isCutoff_alt (em257_shiftData 1 one_pos) :=
  memoir_theorem_2_57_of_pull _ _ _ isCutoff_stdCutoff cc257_isCutoff_alt (by norm_num)
    (em257_pullP_of_transRot _ _ _ cc257_isCutoff_alt (em257_shiftData_isTransRot one_pos))
    (em257_pullM_of_transRot _ _ _ cc257_isCutoff_alt (em257_shiftData_isTransRot one_pos))

end Trans257

end GWMemoir.Neck
