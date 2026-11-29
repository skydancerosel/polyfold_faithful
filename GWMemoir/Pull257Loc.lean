import GWMemoir.Embed257Loc

/-!
# A localized gluing with a narrow transition

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57 (p. 58),
and Appendix 5.1 (the cut-offs `β_a`, `γ_a` and the moving windows of (M3), (M4)).

`GWMemoir.Neck.Trans257.em257_L` is the localized gluing built from a cut-off `β'`: for
`ζ = (c, [u], [v])` and `0 < |a| < 1/2`,

  `(L_a ζ)⁺ = u - G⁺(s - R/2) u + G⁺(s - R/2) v(s - R, t - ϑ)`,
  `(L_a ζ)⁻ = v - G⁻(s + R/2) v + G⁻(s + R/2) u(s + R, t + ϑ)`.

Its proof uses only that `G^±` are smooth, carried by `|x| < 3`, `G⁺ = 0` for `x ≥ 2` and
`G⁻ = 0` for `x ≤ -2`.  This file builds the same operator for any such pair of multipliers
(`pull257_LocG`), and records the instance used for Theorem 2.57: with `χ(x) = β'(2x)`, a
transition carried by `|x| ≤ 1/2`,

  `G⁺(x) = (1 - χ(x)) β'(2x - 3)`  (equal to `1 - χ(x)` for `x ≤ 1`),
  `G⁻(x) = χ(x) (1 - β'(2x + 3))`  (equal to `χ(x)` for `x ≥ -1`).

So `c + (L_a ζ)⁺ = c + χ(s - R/2) u + (1 - χ(s - R/2)) v(s - R, t - ϑ)` on `(0, R/2 + 1) × S¹`,
and the same for `(L_a ζ)⁻(s - R, t - ϑ)` on `(R/2 - 1, R) × S¹`.  The narrow transition leaves
room for a map `φ` that moves the middle of the neck a little.

## Main results

* `pull257_LocG`: the conditions on `(G⁺, G⁻)`; `pull257_locG_narrow`: the narrow instance.
* `pull257_L`: the localized gluing; **`pull257_isScFam_L`**: it is in the class `IsScFam n` for
  every `n`.
* `pull257_L_fstH`, `pull257_L_sndH`, `pull257_val_wP`, `pull257_val_wM`: its components and their
  values on representatives.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

namespace Trans257

open Glue249

/-! ## 1. The multipliers -/

/-- **The conditions on the multipliers** of a localized gluing. -/
structure pull257_LocG (Gp Gm : ℝ → ℝ) : Prop where
  smooth_p : ContDiff ℝ ∞ Gp
  smooth_m : ContDiff ℝ ∞ Gm
  zero_p : ∀ x, 3 ≤ |x| → Gp x = 0
  zero_m : ∀ x, 3 ≤ |x| → Gm x = 0
  zero_p2 : ∀ x, 2 ≤ x → Gp x = 0
  zero_m2 : ∀ x, x ≤ -2 → Gm x = 0

section Mult

variable {Gp Gm : ℝ → ℝ} (hG : pull257_LocG Gp Gm)

include hG in
lemma pull257_multP (n : ℕ) : Mult n Gp := em257_mult hG.smooth_p hG.zero_p n
include hG in
lemma pull257_multM (n : ℕ) : Mult n Gm := em257_mult hG.smooth_m hG.zero_m n

/-- Multiplication by `G⁺` as a middle operator. -/
def pull257_MP : MidK := mulMidK Gp (pull257_multP hG)

/-- Multiplication by `G⁻` as a middle operator. -/
def pull257_MM : MidK := mulMidK Gm (pull257_multM hG)

lemma pull257_loc_MP : (pull257_MP hG).Loc := loc_mulMidK _ hG.zero_p
lemma pull257_loc_MM : (pull257_MM hG).Loc := loc_mulMidK _ hG.zero_m

end Mult

section Narrow

variable {β' : ℝ → ℝ} (hβ' : IsCutoff β')

/-- The narrow cut-off `χ(x) = β'(2x)`: `1` for `x ≤ -1/2`, `0` for `x ≥ 1/2`. -/
def pull257_χ (β' : ℝ → ℝ) (x : ℝ) : ℝ := β' (2 * x)

/-- `G⁺(x) = (1 - χ(x)) β'(2x - 3)`. -/
def pull257_Gp (β' : ℝ → ℝ) (x : ℝ) : ℝ := (1 - pull257_χ β' x) * β' (2 * x - 3)

/-- `G⁻(x) = χ(x) (1 - β'(2x + 3))`. -/
def pull257_Gm (β' : ℝ → ℝ) (x : ℝ) : ℝ := pull257_χ β' x * (1 - β' (2 * x + 3))

include hβ' in
lemma pull257_χ_one {x : ℝ} (hx : x ≤ -1 / 2) : pull257_χ β' x = 1 :=
  hβ'.one_of_le _ (by linarith)

include hβ' in
lemma pull257_χ_zero {x : ℝ} (hx : 1 / 2 ≤ x) : pull257_χ β' x = 0 :=
  hβ'.zero_of_ge (by linarith)

include hβ' in
lemma pull257_contDiff_χ : ContDiff ℝ ∞ (pull257_χ β') :=
  hβ'.smooth.comp (contDiff_const.mul contDiff_id)

include hβ' in
lemma pull257_Gp_of_le {x : ℝ} (hx : x ≤ 1) : pull257_Gp β' x = 1 - pull257_χ β' x := by
  rw [pull257_Gp, hβ'.one_of_le (2 * x - 3) (by linarith), mul_one]

include hβ' in
lemma pull257_Gm_of_ge {x : ℝ} (hx : -1 ≤ x) : pull257_Gm β' x = pull257_χ β' x := by
  rw [pull257_Gm, hβ'.zero_of_ge (s := 2 * x + 3) (by linarith), sub_zero, mul_one]

include hβ' in
/-- **The narrow multipliers satisfy the conditions.** -/
theorem pull257_locG_narrow : pull257_LocG (pull257_Gp β') (pull257_Gm β') where
  smooth_p := (contDiff_const.sub (pull257_contDiff_χ hβ')).mul
    (hβ'.smooth.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  smooth_m := (pull257_contDiff_χ hβ').mul (contDiff_const.sub
    (hβ'.smooth.comp ((contDiff_const.mul contDiff_id).add contDiff_const)))
  zero_p x hx := by
    rcases le_abs'.1 hx with h | h
    · rw [pull257_Gp, pull257_χ_one hβ' (by linarith), sub_self, zero_mul]
    · rw [pull257_Gp, hβ'.zero_of_ge (s := 2 * x - 3) (by linarith), mul_zero]
  zero_m x hx := by
    rcases le_abs'.1 hx with h | h
    · rw [pull257_Gm, hβ'.one_of_le (2 * x + 3) (by linarith), sub_self, mul_zero]
    · rw [pull257_Gm, pull257_χ_zero hβ' (by linarith), zero_mul]
  zero_p2 x hx := by rw [pull257_Gp, hβ'.zero_of_ge (s := 2 * x - 3) (by linarith), mul_zero]
  zero_m2 x hx := by rw [pull257_Gm, hβ'.one_of_le (2 * x + 3) (by linarith), sub_self, mul_zero]

end Narrow

/-! ## 2. The four order-zero terms -/

section Terms

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {Gp Gm : ℝ → ℝ} (hG : pull257_LocG Gp Gm)

local notation "Ep" => scPair δ h0 hmono

/-- `(c, u, v) ↦ -(0, [G⁺(s - R/2) u], 0)`. -/
def pull257_tPu : Term0K δ h0 hmono (Erep δ h0 hmono) Ep :=
  cc257_mkT0 δ h0 hmono (pull257_MP hG) (pull257_loc_MP hG) lA lB halfShift_AB (per_AB _) 3
    (smulSc (-1) (cc257_LP δ h0 hmono)) (prU δ h0 hmono)

/-- `(c, u, v) ↦ (0, [G⁺(s - R/2) v(s - R, t - ϑ)], 0)`. -/
def pull257_tPv : Term0K δ h0 hmono (Erep δ h0 hmono) Ep :=
  cc257_mkT0 δ h0 hmono (pull257_MP hG) (pull257_loc_MP hG) lA lC halfShift_AC (per_AC _) 3
    (cc257_LP δ h0 hmono) (prV δ h0 hmono)

/-- `(c, u, v) ↦ (0, 0, [G⁻(s + R/2) u(s + R, t + ϑ)])`. -/
def pull257_tNu : Term0K δ h0 hmono (Erep δ h0 hmono) Ep :=
  cc257_mkT0 δ h0 hmono (pull257_MM hG) (pull257_loc_MM hG) lD lB halfShift_DB (per_DB _) 3
    (cc257_LN δ h0 hmono) (prU δ h0 hmono)

/-- `(c, u, v) ↦ -(0, 0, [G⁻(s + R/2) v])`. -/
def pull257_tNv : Term0K δ h0 hmono (Erep δ h0 hmono) Ep :=
  cc257_mkT0 δ h0 hmono (pull257_MM hG) (pull257_loc_MM hG) lD lC halfShift_DC (per_DC _) 3
    (smulSc (-1) (cc257_LN δ h0 hmono)) (prV δ h0 hmono)

/-- The sum of the four order-zero families. -/
def pull257_S (a : ℂ) : ScOperator (Erep δ h0 hmono) Ep :=
  fam0K (pull257_tPu δ h0 hmono hG) a + fam0K (pull257_tPv δ h0 hmono hG) a +
    fam0K (pull257_tNu δ h0 hmono hG) a + fam0K (pull257_tNv δ h0 hmono hG) a

theorem pull257_isScFam_S (n : ℕ) :
    IsScFam n ℂ (Erep δ h0 hmono) Ep (ballπ (ContinuousLinearMap.id ℝ ℂ))
      (pull257_S δ h0 hmono hG) :=
  (((isScFam_fam0K _ n).add (isScFam_fam0K _ n)).add (isScFam_fam0K _ n)).add
    (isScFam_fam0K _ n)

end Terms

/-! ## 3. The localized gluing on `E` -/

section Ops

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {Gp Gm : ℝ → ℝ} (hG : pull257_LocG Gp Gm)

local notation "Ep" => scPair δ h0 hmono
local notation "Hp" => scHalfPos δ h0 hmono
local notation "Hn" => scHalfNeg δ h0 hmono
local notation "hdm" m => δ_nonneg δ h0 hmono m

lemma pull257_valP (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) (c : ℝ × ℝ) {m : ℕ} (u : H (3 + m) (hdm m)) :
    valCLM (3 + m) (hdm m) (stK (pull257_MP hG) α γ (3 + m) (hdm m) c u) =ᵐ[cyl] fun x =>
      Gp (x.1 - (α c).1) * valCLM (3 + m) (hdm m) u
        (shT ((α c).1 + (γ c).1) ((α c).2 + (γ c).2) x) :=
  cc257_val_stK _ (pull257_multP hG) α γ c u

lemma pull257_valM (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) (c : ℝ × ℝ) {m : ℕ} (u : H (3 + m) (hdm m)) :
    valCLM (3 + m) (hdm m) (stK (pull257_MM hG) α γ (3 + m) (hdm m) c u) =ᵐ[cyl] fun x =>
      Gm (x.1 - (α c).1) * valCLM (3 + m) (hdm m) u
        (shT ((α c).1 + (γ c).1) ((α c).2 + (γ c).2) x) :=
  cc257_val_stK _ (pull257_multM hG) α γ c u

/-- `[u] ↦ [G⁺(s - R/2) u]` on `H(ℝ⁺ × S¹)`. -/
def pull257_PG1 (c : ℝ × ℝ) : ScOperator Hp Hp :=
  tr257_qOp δ h0 hmono (Ioi 0) (Ioi 0) measurableSet_Ioi measurableSet_Ioi
    (stScK δ h0 hmono ⟨pull257_MP hG, lA, lB⟩ 3 c) fun m u hu => by
      filter_upwards [pull257_valP δ h0 hmono hG lA lB c (m := m) u, hu, ae_snd_mem]
        with x h1 h2 h3 hx
      refine h1.trans ?_
      simp only [lA_apply, lB_apply, add_neg_cancel, add_zero]
      rw [cc257_shT_zero h3, h2 hx, mul_zero]

/-- `[v] ↦ [G⁺(s - R/2) v(s - R, t - ϑ)]`, `H(ℝ⁻ × S¹) → H(ℝ⁺ × S¹)`, for `R ≥ 4`. -/
def pull257_PG2 (c : ℝ × ℝ) (hc : 4 ≤ c.1) : ScOperator Hn Hp :=
  tr257_qOp δ h0 hmono (Iio 0) (Ioi 0) measurableSet_Iio measurableSet_Ioi
    (stScK δ h0 hmono ⟨pull257_MP hG, lA, lC⟩ 3 c) fun m u hu => by
      have hq := (measurePreserving_shT c.1 c.2).quasiMeasurePreserving
      filter_upwards [pull257_valP δ h0 hmono hG lA lC c (m := m) u, hq.ae hu] with x h1 h2 hx
      refine h1.trans ?_
      simp only [lA_apply, lC_apply, zero_add]
      rw [show c.1 / 2 + c.1 / 2 = c.1 by ring]
      by_cases hs : x.1 - c.1 < 0
      · rw [h2 (by simpa [shT] using hs), mul_zero]
      · simp only [mem_Ioi] at hx
        rw [hG.zero_p2 _ (by linarith), zero_mul]

/-- `[v] ↦ [G⁻(s + R/2) v]` on `H(ℝ⁻ × S¹)`. -/
def pull257_NG1 (c : ℝ × ℝ) : ScOperator Hn Hn :=
  tr257_qOp δ h0 hmono (Iio 0) (Iio 0) measurableSet_Iio measurableSet_Iio
    (stScK δ h0 hmono ⟨pull257_MM hG, lD, lC⟩ 3 c) fun m u hu => by
      filter_upwards [pull257_valM δ h0 hmono hG lD lC c (m := m) u, hu, ae_snd_mem]
        with x h1 h2 h3 hx
      refine h1.trans ?_
      simp only [lD_apply, lC_apply, neg_add_cancel]
      rw [cc257_shT_zero h3, h2 hx, mul_zero]

/-- `[u] ↦ [G⁻(s + R/2) u(s + R, t + ϑ)]`, `H(ℝ⁺ × S¹) → H(ℝ⁻ × S¹)`, for `R ≥ 4`. -/
def pull257_NG2 (c : ℝ × ℝ) (hc : 4 ≤ c.1) : ScOperator Hp Hn :=
  tr257_qOp δ h0 hmono (Ioi 0) (Iio 0) measurableSet_Ioi measurableSet_Iio
    (stScK δ h0 hmono ⟨pull257_MM hG, lD, lB⟩ 3 c) fun m u hu => by
      have hq := (measurePreserving_shT (-(c.1 / 2) + -(c.1 / 2)) (-c.2 + 0)).quasiMeasurePreserving
      filter_upwards [pull257_valM δ h0 hmono hG lD lB c (m := m) u, hq.ae hu] with x h1 h2 hx
      refine h1.trans ?_
      simp only [lD_apply, lB_apply]
      simp only [mem_Iio] at hx
      by_cases hs : 0 < x.1 + c.1
      · rw [h2 (by simp only [shT, mem_Ioi]; linarith), mul_zero]
      · rw [hG.zero_m2 _ (by linarith), zero_mul]

/-- `L_c - id` on `E`. -/
def pull257_Xc (c : ℝ × ℝ) (hc : 4 ≤ c.1) : ScOperator Ep Ep :=
  (em257_ιp δ h0 hmono).comp
      (smulSc (-1) ((pull257_PG1 δ h0 hmono hG c).comp (em257_πp δ h0 hmono)) +
        (pull257_PG2 δ h0 hmono hG c hc).comp (em257_πn δ h0 hmono)) +
    (em257_ιn δ h0 hmono).comp
      (smulSc (-1) ((pull257_NG1 δ h0 hmono hG c).comp (em257_πn δ h0 hmono)) +
        (pull257_NG2 δ h0 hmono hG c hc).comp (em257_πp δ h0 hmono))

open scoped Classical in
/-- **`L_a - id`** (`0` for `a ∉ omgA`). -/
def pull257_X (a : ℂ) : ScOperator Ep Ep :=
  if h : a ∈ omgA then pull257_Xc δ h0 hmono hG (cc a) (em257_four_le h)
  else ScOperator.zeroOp Ep Ep

/-- **The localized gluing `L_a`** with the multipliers `G^±`. -/
def pull257_L (a : ℂ) : ScOperator Ep Ep := ScOperator.id Ep + pull257_X δ h0 hmono hG a

lemma pull257_X_of_mem {a : ℂ} (ha : a ∈ omgA) :
    pull257_X δ h0 hmono hG a = pull257_Xc δ h0 hmono hG (cc a) (em257_four_le ha) := by
  simp only [pull257_X, dif_pos ha]

lemma pull257_L_of_not {a : ℂ} (ha : a ∉ omgA) (m : ℕ) (x : Ep m) :
    pull257_L δ h0 hmono hG a m x = x := by
  have e : pull257_X δ h0 hmono hG a = ScOperator.zeroOp Ep Ep := by
    simp only [pull257_X, dif_neg ha]
  change x + pull257_X δ h0 hmono hG a m x = x
  rw [e]
  change x + 0 = x
  rw [add_zero]

end Ops

/-! ## 4. The class of `L` -/

section Class

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {Gp Gm : ℝ → ℝ} (hG : pull257_LocG Gp Gm)

local notation "Ep" => scPair δ h0 hmono
local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "B2" => ballπ (ContinuousLinearMap.id ℝ ℂ)

/-- **`L_a - id` on representatives** is the sum of the four order-zero families. -/
theorem pull257_X_rep (a : ℂ) (m : ℕ) (x : (Erep δ h0 hmono) m) :
    pull257_X δ h0 hmono hG a m (Qrep δ h0 hmono m x) = pull257_S δ h0 hmono hG a m x := by
  obtain ⟨c, u, v⟩ := x
  have eQ : Qrep δ h0 hmono m (c, u, v) = (c, qP δ h0 hmono m u, qN δ h0 hmono m v) :=
    Qrep_apply δ h0 hmono m c _
  rw [eQ]
  change _ = fam0K (pull257_tPu δ h0 hmono hG) a m (c, u, v) +
      fam0K (pull257_tPv δ h0 hmono hG) a m (c, u, v) +
      fam0K (pull257_tNu δ h0 hmono hG) a m (c, u, v) +
      fam0K (pull257_tNv δ h0 hmono hG) a m (c, u, v)
  by_cases hΩ : a ∈ omgA
  · rw [pull257_X_of_mem δ h0 hmono hG hΩ, fam0K_of_mem _ hΩ, fam0K_of_mem _ hΩ,
      fam0K_of_mem _ hΩ, fam0K_of_mem _ hΩ]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (0 : ℝ) + 0 = (-1 : ℝ) * 0 + 0 + 0 + (-1 : ℝ) * 0
      ring
    · change (-1 : ℝ) • qP δ h0 hmono m (stK (pull257_MP hG) lA lB (3 + m) (hdm m) (cc a) u) +
            qP δ h0 hmono m (stK (pull257_MP hG) lA lC (3 + m) (hdm m) (cc a) v) + 0 =
          (-1 : ℝ) • qP δ h0 hmono m (stK (pull257_MP hG) lA lB (3 + m) (hdm m) (cc a) u) +
            qP δ h0 hmono m (stK (pull257_MP hG) lA lC (3 + m) (hdm m) (cc a) v) + 0 +
            (-1 : ℝ) • 0
      simp only [smul_zero, add_zero]
    · change 0 + ((-1 : ℝ) • qN δ h0 hmono m (stK (pull257_MM hG) lD lC (3 + m) (hdm m) (cc a) v) +
            qN δ h0 hmono m (stK (pull257_MM hG) lD lB (3 + m) (hdm m) (cc a) u)) =
          (-1 : ℝ) • 0 + 0 +
            qN δ h0 hmono m (stK (pull257_MM hG) lD lB (3 + m) (hdm m) (cc a) u) +
            (-1 : ℝ) • qN δ h0 hmono m (stK (pull257_MM hG) lD lC (3 + m) (hdm m) (cc a) v)
      rw [smul_zero]
      abel
  · have e : pull257_X δ h0 hmono hG a = ScOperator.zeroOp Ep Ep := by
      simp only [pull257_X, dif_neg hΩ]
    rw [e, fam0K_of_not _ hΩ, fam0K_of_not _ hΩ, fam0K_of_not _ hΩ, fam0K_of_not _ hΩ]
    simp
    rfl

/-- **`L_a - id` is in the class `IsScFam n`**, by descent along `Qrep`. -/
theorem pull257_isScFam_X (n : ℕ) : IsScFam n ℂ Ep Ep B2 (pull257_X δ h0 hmono hG) :=
  IsScFam.descend (isOpen_ballπ _) (Qrep δ h0 hmono) (Qrep_surjective δ h0 hmono)
    (fun a _ m x => pull257_X_rep δ h0 hmono hG a m x) (pull257_isScFam_S δ h0 hmono hG n)

/-- **The localized gluing `L` is in the class `IsScFam n`** for every `n`. -/
theorem pull257_isScFam_L (n : ℕ) : IsScFam n ℂ Ep Ep B2 (pull257_L δ h0 hmono hG) :=
  (isScFam_const n B2 (ScOperator.id Ep)).add (pull257_isScFam_X δ h0 hmono hG n)

/-- **`(a, ζ) ↦ L_a ζ` is sc-smooth** on `B_{1/2} ⊕ E`. -/
theorem pull257_isScSmooth_L :
    IsScSmooth (E := (ScBanach.const ℂ).prod Ep) (F := Ep)
      {q : ((ScBanach.const ℂ).prod Ep) 0 | ‖q.1‖ < 1 / 2}
      (famMap (pull257_L δ h0 hmono hG)) := fun n => by
  rw [← Glue249.famDom_ballπ_pair]
  exact (pull257_isScFam_L δ h0 hmono hG n).isSck (isOpen_ballπ _)

end Class

/-! ## 5. The components on representatives -/

section Comp

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {Gp Gm : ℝ → ℝ} (hG : pull257_LocG Gp Gm)

local notation "Ep" => scPair δ h0 hmono
local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "vl" u => (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

/-- The `+` component of `L_a(c₀, [u], [v])`. -/
lemma pull257_L_fstH {a : ℂ} (ha : a ∈ omgA) (c₀ : ℝ) (u v : H (3 + 0) (hdm 0)) :
    (pull257_L δ h0 hmono hG a 0 (c₀, qP δ h0 hmono 0 u, qN δ h0 hmono 0 v)).2.1 =
      qP δ h0 hmono 0 (u + (-1 : ℝ) • stK (pull257_MP hG) lA lB (3 + 0) (hdm 0) (cc a) u +
        stK (pull257_MP hG) lA lC (3 + 0) (hdm 0) (cc a) v) := by
  change qP δ h0 hmono 0 u + (pull257_X δ h0 hmono hG a 0
    (c₀, qP δ h0 hmono 0 u, qN δ h0 hmono 0 v)).2.1 = _
  rw [pull257_X_of_mem δ h0 hmono hG ha]
  change qP δ h0 hmono 0 u + ((-1 : ℝ) •
      qP δ h0 hmono 0 (stK (pull257_MP hG) lA lB (3 + 0) (hdm 0) (cc a) u) +
      qP δ h0 hmono 0 (stK (pull257_MP hG) lA lC (3 + 0) (hdm 0) (cc a) v) + 0) = _
  rw [map_add, map_add, map_smul]
  abel

/-- The `-` component of `L_a(c₀, [u], [v])`. -/
lemma pull257_L_sndH {a : ℂ} (ha : a ∈ omgA) (c₀ : ℝ) (u v : H (3 + 0) (hdm 0)) :
    (pull257_L δ h0 hmono hG a 0 (c₀, qP δ h0 hmono 0 u, qN δ h0 hmono 0 v)).2.2 =
      qN δ h0 hmono 0 (v + (-1 : ℝ) • stK (pull257_MM hG) lD lC (3 + 0) (hdm 0) (cc a) v +
        stK (pull257_MM hG) lD lB (3 + 0) (hdm 0) (cc a) u) := by
  change qN δ h0 hmono 0 v + (pull257_X δ h0 hmono hG a 0
    (c₀, qP δ h0 hmono 0 u, qN δ h0 hmono 0 v)).2.2 = _
  rw [pull257_X_of_mem δ h0 hmono hG ha]
  change qN δ h0 hmono 0 v + (0 + ((-1 : ℝ) •
      qN δ h0 hmono 0 (stK (pull257_MM hG) lD lC (3 + 0) (hdm 0) (cc a) v) +
      qN δ h0 hmono 0 (stK (pull257_MM hG) lD lB (3 + 0) (hdm 0) (cc a) u))) = _
  rw [map_add, map_add, map_smul]
  abel

/-- The values of the `+` component. -/
lemma pull257_val_wP (a : ℂ) (u v : H (3 + 0) (hdm 0)) :
    ∀ᵐ x ∂cyl, (vl (u + (-1 : ℝ) • stK (pull257_MP hG) lA lB (3 + 0) (hdm 0) (cc a) u +
        stK (pull257_MP hG) lA lC (3 + 0) (hdm 0) (cc a) v)) x =
      (vl u) x - Gp (x.1 - glLength a / 2) * (vl u) x +
        Gp (x.1 - glLength a / 2) * (vl v) (shT (glLength a) (glTwist a) x) := by
  rw [map_add, map_add, map_smul]
  filter_upwards [Lp.coeFn_add (valCLM (3 + 0) (hdm 0) u + (-1 : ℝ) •
      valCLM (3 + 0) (hdm 0) (stK (pull257_MP hG) lA lB (3 + 0) (hdm 0) (cc a) u))
      (valCLM (3 + 0) (hdm 0) (stK (pull257_MP hG) lA lC (3 + 0) (hdm 0) (cc a) v)),
    Lp.coeFn_add (valCLM (3 + 0) (hdm 0) u) ((-1 : ℝ) •
      valCLM (3 + 0) (hdm 0) (stK (pull257_MP hG) lA lB (3 + 0) (hdm 0) (cc a) u)),
    Lp.coeFn_smul (-1 : ℝ)
      (valCLM (3 + 0) (hdm 0) (stK (pull257_MP hG) lA lB (3 + 0) (hdm 0) (cc a) u)),
    pull257_valP δ h0 hmono hG lA lB (cc a) u, pull257_valP δ h0 hmono hG lA lC (cc a) v,
    ae_snd_mem] with x e1 e2 e3 e4 e5 e6
  rw [e1, Pi.add_apply, e2, Pi.add_apply, e3, Pi.smul_apply, e4, e5]
  simp only [lA_apply, lB_apply, lC_apply, cc, add_neg_cancel, add_zero, zero_add, smul_eq_mul]
  rw [cc257_shT_zero e6, show glLength a / 2 + glLength a / 2 = glLength a by ring]
  ring

/-- The values of the `-` component. -/
lemma pull257_val_wM (a : ℂ) (u v : H (3 + 0) (hdm 0)) :
    ∀ᵐ y ∂cyl, (vl (v + (-1 : ℝ) • stK (pull257_MM hG) lD lC (3 + 0) (hdm 0) (cc a) v +
        stK (pull257_MM hG) lD lB (3 + 0) (hdm 0) (cc a) u)) y =
      (vl v) y - Gm (y.1 + glLength a / 2) * (vl v) y +
        Gm (y.1 + glLength a / 2) * (vl u) (shT (-glLength a) (-glTwist a) y) := by
  rw [map_add, map_add, map_smul]
  filter_upwards [Lp.coeFn_add (valCLM (3 + 0) (hdm 0) v + (-1 : ℝ) •
      valCLM (3 + 0) (hdm 0) (stK (pull257_MM hG) lD lC (3 + 0) (hdm 0) (cc a) v))
      (valCLM (3 + 0) (hdm 0) (stK (pull257_MM hG) lD lB (3 + 0) (hdm 0) (cc a) u)),
    Lp.coeFn_add (valCLM (3 + 0) (hdm 0) v) ((-1 : ℝ) •
      valCLM (3 + 0) (hdm 0) (stK (pull257_MM hG) lD lC (3 + 0) (hdm 0) (cc a) v)),
    Lp.coeFn_smul (-1 : ℝ)
      (valCLM (3 + 0) (hdm 0) (stK (pull257_MM hG) lD lC (3 + 0) (hdm 0) (cc a) v)),
    pull257_valM δ h0 hmono hG lD lC (cc a) v, pull257_valM δ h0 hmono hG lD lB (cc a) u,
    ae_snd_mem] with x e1 e2 e3 e4 e5 e6
  rw [e1, Pi.add_apply, e2, Pi.add_apply, e3, Pi.smul_apply, e4, e5]
  simp only [lD_apply, lB_apply, lC_apply, cc, neg_add_cancel, add_zero, smul_eq_mul,
    sub_neg_eq_add]
  rw [cc257_shT_zero e6, show -(glLength a / 2) + -(glLength a / 2) = -glLength a by ring]
  ring

end Comp

end Trans257

end GWMemoir.Neck
