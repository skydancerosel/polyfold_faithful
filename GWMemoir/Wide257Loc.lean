import GWMemoir.Wide257Mult

/-!
# A localized gluing with a transition placed anywhere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57 (p. 58),
and Appendix 5.1 (the cut-offs `β_a`, `γ_a` and the moving windows of (M3), (M4)).

`GWMemoir.Neck.Trans257.pull257_L` is the localized gluing for multipliers `G^±` carried by
`|x| < 3`.  Here the multipliers are smooth, vanish for `|x| ≥ N` (any `N`), `G⁺ = 0` for `x ≥ 2`
and `G⁻ = 0` for `x ≤ -2` (`wide257_LocG`); for `ζ = (c, [u], [v])` and `0 < |a| < 1/2`

  `(L_a ζ)⁺ = u - G⁺(s - R/2) u + G⁺(s - R/2) v(s - R, t - ϑ)`,
  `(L_a ζ)⁻ = v - G⁻(s + R/2) v + G⁻(s + R/2) u(s + R, t + ϑ)`,

built from the order-zero families of `GWMemoir.Wide257Mult`.

**The instance for Theorem 2.57** (`wide257_locG_shift`).  With `χ(x) = β'(2x)` and a shift `τ`,

  `G⁺(x) = (1 - χ(x - τ)) β'(2x - 3)`  (equal to `1 - χ(x - τ)` for `x ≤ 1`),
  `G⁻(x) = χ(x - τ) (1 - β'(2x + 3))`  (equal to `χ(x - τ)` for `x ≥ -1`),

so `c + (L_a ζ)⁺ = c + χ(s - R/2 - τ) u + (1 - χ(s - R/2 - τ)) v(s - R, t - ϑ)` on
`(0, R/2 + 1) × S¹`, and the same for `(L_a ζ)⁻(s - R, t - ϑ)` on `(R/2 - 1, R) × S¹`: the
transition sits at `s = R/2 + τ`.  For `τ = 0` this is `pull257_L` with `pull257_locG_narrow`.

## Main results

* `wide257_LocG`, `wide257_locG_shift`: the conditions on the multipliers and the instance.
* `wide257_L`; **`wide257_isScFam_L`**, `wide257_isScSmooth_L`: it is in the class `IsScFam n`
  for every `n`, so `(a, ζ) ↦ L_a ζ` is sc-smooth.
* `wide257_L_fstH`, `wide257_L_sndH`, `wide257_val_wP`, `wide257_val_wM`: its components and
  their values on representatives.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

namespace Trans257

open Glue249

/-! ## 1. The multipliers -/

/-- **The conditions on the multipliers** of a localized gluing with wide support. -/
structure wide257_LocG (Gp Gm : ℝ → ℝ) (N : ℕ) : Prop where
  smooth_p : ContDiff ℝ ∞ Gp
  smooth_m : ContDiff ℝ ∞ Gm
  zero_p : ∀ x, (N : ℝ) ≤ |x| → Gp x = 0
  zero_m : ∀ x, (N : ℝ) ≤ |x| → Gm x = 0
  zero_p2 : ∀ x, 2 ≤ x → Gp x = 0
  zero_m2 : ∀ x, x ≤ -2 → Gm x = 0

section Shift

variable {β' : ℝ → ℝ} (hβ' : IsCutoff β')

/-- `G⁺(x) = (1 - χ(x - τ)) β'(2x - 3)`. -/
def wide257_Gp (β' : ℝ → ℝ) (τ x : ℝ) : ℝ := (1 - pull257_χ β' (x - τ)) * β' (2 * x - 3)

/-- `G⁻(x) = χ(x - τ) (1 - β'(2x + 3))`. -/
def wide257_Gm (β' : ℝ → ℝ) (τ x : ℝ) : ℝ := pull257_χ β' (x - τ) * (1 - β' (2 * x + 3))

/-- The support bound `N(τ) = ⌈|τ|⌉ + 2`. -/
def wide257_N (τ : ℝ) : ℕ := ⌈|τ|⌉₊ + 2

lemma wide257_N_ge (τ : ℝ) : |τ| + 2 ≤ (wide257_N τ : ℝ) := by
  unfold wide257_N; push_cast; linarith [Nat.le_ceil |τ|]

include hβ' in
lemma wide257_Gp_of_le (τ : ℝ) {x : ℝ} (hx : x ≤ 1) :
    wide257_Gp β' τ x = 1 - pull257_χ β' (x - τ) := by
  rw [wide257_Gp, hβ'.one_of_le (2 * x - 3) (by linarith), mul_one]

include hβ' in
lemma wide257_Gm_of_ge (τ : ℝ) {x : ℝ} (hx : -1 ≤ x) :
    wide257_Gm β' τ x = pull257_χ β' (x - τ) := by
  rw [wide257_Gm, hβ'.zero_of_ge (s := 2 * x + 3) (by linarith), sub_zero, mul_one]

include hβ' in
/-- **The shifted multipliers satisfy the conditions**, with `N = N(τ)`. -/
theorem wide257_locG_shift (τ : ℝ) :
    wide257_LocG (wide257_Gp β' τ) (wide257_Gm β' τ) (wide257_N τ) where
  smooth_p := (contDiff_const.sub ((pull257_contDiff_χ hβ').comp
      (contDiff_id.sub contDiff_const))).mul
    (hβ'.smooth.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  smooth_m := ((pull257_contDiff_χ hβ').comp (contDiff_id.sub contDiff_const)).mul
    (contDiff_const.sub (hβ'.smooth.comp ((contDiff_const.mul contDiff_id).add contDiff_const)))
  zero_p x hx := by
    have hN := wide257_N_ge τ
    have hτ := neg_abs_le τ
    have hτ0 := abs_nonneg τ
    rcases le_abs'.1 hx with h | h
    · rw [wide257_Gp, pull257_χ_one hβ' (by linarith), sub_self, zero_mul]
    · rw [wide257_Gp, hβ'.zero_of_ge (s := 2 * x - 3) (by linarith), mul_zero]
  zero_m x hx := by
    have hN := wide257_N_ge τ
    have hτ := le_abs_self τ
    have hτ0 := abs_nonneg τ
    rcases le_abs'.1 hx with h | h
    · rw [wide257_Gm, hβ'.one_of_le (2 * x + 3) (by linarith), sub_self, mul_zero]
    · rw [wide257_Gm, pull257_χ_zero hβ' (by linarith), zero_mul]
  zero_p2 x hx := by rw [wide257_Gp, hβ'.zero_of_ge (s := 2 * x - 3) (by linarith), mul_zero]
  zero_m2 x hx := by
    rw [wide257_Gm, hβ'.one_of_le (2 * x + 3) (by linarith), sub_self, mul_zero]

end Shift

/-! ## 2. The four families -/

section Terms

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β' : ℝ → ℝ} (hβ' : IsCutoff β') {Gp Gm : ℝ → ℝ} {N : ℕ} (hG : wide257_LocG Gp Gm N)

local notation "Ep" => scPair δ h0 hmono

/-- `(c, u, v) ↦ -(0, [G⁺(s - R/2) u], 0)`. -/
def wide257_fPu (a : ℂ) : ScOperator (Erep δ h0 hmono) Ep :=
  wide257_fam δ h0 hmono hβ' hG.smooth_p N lA lB halfShift_AB per_AB
    (smulSc (-1) (cc257_LP δ h0 hmono)) (prU δ h0 hmono) a

/-- `(c, u, v) ↦ (0, [G⁺(s - R/2) v(s - R, t - ϑ)], 0)`. -/
def wide257_fPv (a : ℂ) : ScOperator (Erep δ h0 hmono) Ep :=
  wide257_fam δ h0 hmono hβ' hG.smooth_p N lA lC halfShift_AC per_AC
    (cc257_LP δ h0 hmono) (prV δ h0 hmono) a

/-- `(c, u, v) ↦ (0, 0, [G⁻(s + R/2) u(s + R, t + ϑ)])`. -/
def wide257_fNu (a : ℂ) : ScOperator (Erep δ h0 hmono) Ep :=
  wide257_fam δ h0 hmono hβ' hG.smooth_m N lD lB halfShift_DB per_DB
    (cc257_LN δ h0 hmono) (prU δ h0 hmono) a

/-- `(c, u, v) ↦ -(0, 0, [G⁻(s + R/2) v])`. -/
def wide257_fNv (a : ℂ) : ScOperator (Erep δ h0 hmono) Ep :=
  wide257_fam δ h0 hmono hβ' hG.smooth_m N lD lC halfShift_DC per_DC
    (smulSc (-1) (cc257_LN δ h0 hmono)) (prV δ h0 hmono) a

/-- The sum of the four families. -/
def wide257_S (a : ℂ) : ScOperator (Erep δ h0 hmono) Ep :=
  wide257_fPu δ h0 hmono hβ' hG a + wide257_fPv δ h0 hmono hβ' hG a +
    wide257_fNu δ h0 hmono hβ' hG a + wide257_fNv δ h0 hmono hβ' hG a

theorem wide257_isScFam_S (n : ℕ) :
    IsScFam n ℂ (Erep δ h0 hmono) Ep (ballπ (ContinuousLinearMap.id ℝ ℂ))
      (wide257_S δ h0 hmono hβ' hG) :=
  (((wide257_isScFam_fam _ _ _ _ _ _ _ _ _ _ _ _ n).add
    (wide257_isScFam_fam _ _ _ _ _ _ _ _ _ _ _ _ n)).add
    (wide257_isScFam_fam _ _ _ _ _ _ _ _ _ _ _ _ n)).add
    (wide257_isScFam_fam _ _ _ _ _ _ _ _ _ _ _ _ n)

end Terms

/-! ## 3. The localized gluing on `E` -/

section Ops

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β' : ℝ → ℝ} (hβ' : IsCutoff β') {Gp Gm : ℝ → ℝ} {N : ℕ} (hG : wide257_LocG Gp Gm N)

local notation "Ep" => scPair δ h0 hmono
local notation "Hp" => scHalfPos δ h0 hmono
local notation "Hn" => scHalfNeg δ h0 hmono
local notation "hdm" m => δ_nonneg δ h0 hmono m

/-- The `+` multiplication-and-shift. -/
abbrev wide257_SP (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) (n : ℕ) {d : ℝ} (hd : 0 ≤ d) (c : ℝ × ℝ) :
    H n hd →L[ℝ] H n hd :=
  wide257_stK hβ' hG.smooth_p N α γ n hd c

/-- The `-` multiplication-and-shift. -/
abbrev wide257_SM (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) (n : ℕ) {d : ℝ} (hd : 0 ≤ d) (c : ℝ × ℝ) :
    H n hd →L[ℝ] H n hd :=
  wide257_stK hβ' hG.smooth_m N α γ n hd c

lemma wide257_valP (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) (c : ℝ × ℝ) {m : ℕ} (u : H (3 + m) (hdm m)) :
    valCLM (3 + m) (hdm m) (wide257_SP hβ' hG α γ (3 + m) (hdm m) c u) =ᵐ[cyl] fun x =>
      Gp (x.1 - (α c).1) * valCLM (3 + m) (hdm m) u
        (shT ((α c).1 + (γ c).1) ((α c).2 + (γ c).2) x) :=
  wide257_val_stK hβ' hG.smooth_p N hG.zero_p α γ c u

lemma wide257_valM (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) (c : ℝ × ℝ) {m : ℕ} (u : H (3 + m) (hdm m)) :
    valCLM (3 + m) (hdm m) (wide257_SM hβ' hG α γ (3 + m) (hdm m) c u) =ᵐ[cyl] fun x =>
      Gm (x.1 - (α c).1) * valCLM (3 + m) (hdm m) u
        (shT ((α c).1 + (γ c).1) ((α c).2 + (γ c).2) x) :=
  wide257_val_stK hβ' hG.smooth_m N hG.zero_m α γ c u

/-- `[u] ↦ [G⁺(s - R/2) u]` on `H(ℝ⁺ × S¹)`. -/
def wide257_PG1 (c : ℝ × ℝ) : ScOperator Hp Hp :=
  tr257_qOp δ h0 hmono (Ioi 0) (Ioi 0) measurableSet_Ioi measurableSet_Ioi
    (wide257_stScK δ h0 hmono hβ' hG.smooth_p N lA lB c) fun m u hu => by
      filter_upwards [wide257_valP δ h0 hmono hβ' hG lA lB c (m := m) u, hu, ae_snd_mem]
        with x h1 h2 h3 hx
      refine h1.trans ?_
      simp only [lA_apply, lB_apply, add_neg_cancel, add_zero]
      rw [cc257_shT_zero h3, h2 hx, mul_zero]

/-- `[v] ↦ [G⁺(s - R/2) v(s - R, t - ϑ)]`, `H(ℝ⁻ × S¹) → H(ℝ⁺ × S¹)`, for `R ≥ 4`. -/
def wide257_PG2 (c : ℝ × ℝ) (hc : 4 ≤ c.1) : ScOperator Hn Hp :=
  tr257_qOp δ h0 hmono (Iio 0) (Ioi 0) measurableSet_Iio measurableSet_Ioi
    (wide257_stScK δ h0 hmono hβ' hG.smooth_p N lA lC c) fun m u hu => by
      have hq := (measurePreserving_shT c.1 c.2).quasiMeasurePreserving
      filter_upwards [wide257_valP δ h0 hmono hβ' hG lA lC c (m := m) u, hq.ae hu] with x h1 h2 hx
      refine h1.trans ?_
      simp only [lA_apply, lC_apply, zero_add]
      rw [show c.1 / 2 + c.1 / 2 = c.1 by ring]
      by_cases hs : x.1 - c.1 < 0
      · rw [h2 (by simpa [shT] using hs), mul_zero]
      · simp only [mem_Ioi] at hx
        rw [hG.zero_p2 _ (by linarith), zero_mul]

/-- `[v] ↦ [G⁻(s + R/2) v]` on `H(ℝ⁻ × S¹)`. -/
def wide257_NG1 (c : ℝ × ℝ) : ScOperator Hn Hn :=
  tr257_qOp δ h0 hmono (Iio 0) (Iio 0) measurableSet_Iio measurableSet_Iio
    (wide257_stScK δ h0 hmono hβ' hG.smooth_m N lD lC c) fun m u hu => by
      filter_upwards [wide257_valM δ h0 hmono hβ' hG lD lC c (m := m) u, hu, ae_snd_mem]
        with x h1 h2 h3 hx
      refine h1.trans ?_
      simp only [lD_apply, lC_apply, neg_add_cancel]
      rw [cc257_shT_zero h3, h2 hx, mul_zero]

/-- `[u] ↦ [G⁻(s + R/2) u(s + R, t + ϑ)]`, `H(ℝ⁺ × S¹) → H(ℝ⁻ × S¹)`, for `R ≥ 4`. -/
def wide257_NG2 (c : ℝ × ℝ) (hc : 4 ≤ c.1) : ScOperator Hp Hn :=
  tr257_qOp δ h0 hmono (Ioi 0) (Iio 0) measurableSet_Ioi measurableSet_Iio
    (wide257_stScK δ h0 hmono hβ' hG.smooth_m N lD lB c) fun m u hu => by
      have hq := (measurePreserving_shT (-(c.1 / 2) + -(c.1 / 2)) (-c.2 + 0)).quasiMeasurePreserving
      filter_upwards [wide257_valM δ h0 hmono hβ' hG lD lB c (m := m) u, hq.ae hu] with x h1 h2 hx
      refine h1.trans ?_
      simp only [lD_apply, lB_apply]
      simp only [mem_Iio] at hx
      by_cases hs : 0 < x.1 + c.1
      · rw [h2 (by simp only [shT, mem_Ioi]; linarith), mul_zero]
      · rw [hG.zero_m2 _ (by linarith), zero_mul]

/-- `L_c - id` on `E`. -/
def wide257_Xc (c : ℝ × ℝ) (hc : 4 ≤ c.1) : ScOperator Ep Ep :=
  (em257_ιp δ h0 hmono).comp
      (smulSc (-1) ((wide257_PG1 δ h0 hmono hβ' hG c).comp (em257_πp δ h0 hmono)) +
        (wide257_PG2 δ h0 hmono hβ' hG c hc).comp (em257_πn δ h0 hmono)) +
    (em257_ιn δ h0 hmono).comp
      (smulSc (-1) ((wide257_NG1 δ h0 hmono hβ' hG c).comp (em257_πn δ h0 hmono)) +
        (wide257_NG2 δ h0 hmono hβ' hG c hc).comp (em257_πp δ h0 hmono))

open scoped Classical in
/-- **`L_a - id`** (`0` for `a ∉ omgA`). -/
def wide257_X (a : ℂ) : ScOperator Ep Ep :=
  if h : a ∈ omgA then wide257_Xc δ h0 hmono hβ' hG (cc a) (em257_four_le h)
  else ScOperator.zeroOp Ep Ep

/-- **The localized gluing `L_a`** with the multipliers `G^±`. -/
def wide257_L (a : ℂ) : ScOperator Ep Ep := ScOperator.id Ep + wide257_X δ h0 hmono hβ' hG a

lemma wide257_X_of_mem {a : ℂ} (ha : a ∈ omgA) :
    wide257_X δ h0 hmono hβ' hG a = wide257_Xc δ h0 hmono hβ' hG (cc a) (em257_four_le ha) := by
  simp only [wide257_X, dif_pos ha]

lemma wide257_L_of_not {a : ℂ} (ha : a ∉ omgA) (m : ℕ) (x : Ep m) :
    wide257_L δ h0 hmono hβ' hG a m x = x := by
  have e : wide257_X δ h0 hmono hβ' hG a = ScOperator.zeroOp Ep Ep := by
    simp only [wide257_X, dif_neg ha]
  change x + wide257_X δ h0 hmono hβ' hG a m x = x
  rw [e]
  change x + 0 = x
  rw [add_zero]

end Ops

/-! ## 4. The class of `L` -/

section Class

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β' : ℝ → ℝ} (hβ' : IsCutoff β') {Gp Gm : ℝ → ℝ} {N : ℕ} (hG : wide257_LocG Gp Gm N)

local notation "Ep" => scPair δ h0 hmono
local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "B2" => ballπ (ContinuousLinearMap.id ℝ ℂ)

/-- **`L_a - id` on representatives** is the sum of the four families. -/
theorem wide257_X_rep (a : ℂ) (m : ℕ) (x : (Erep δ h0 hmono) m) :
    wide257_X δ h0 hmono hβ' hG a m (Qrep δ h0 hmono m x) = wide257_S δ h0 hmono hβ' hG a m x := by
  obtain ⟨c, u, v⟩ := x
  have eQ : Qrep δ h0 hmono m (c, u, v) = (c, qP δ h0 hmono m u, qN δ h0 hmono m v) :=
    Qrep_apply δ h0 hmono m c _
  rw [eQ]
  change _ = wide257_fPu δ h0 hmono hβ' hG a m (c, u, v) +
      wide257_fPv δ h0 hmono hβ' hG a m (c, u, v) +
      wide257_fNu δ h0 hmono hβ' hG a m (c, u, v) +
      wide257_fNv δ h0 hmono hβ' hG a m (c, u, v)
  by_cases hΩ : a ∈ omgA
  · rw [wide257_X_of_mem δ h0 hmono hβ' hG hΩ]
    simp only [wide257_fPu, wide257_fPv, wide257_fNu, wide257_fNv, wide257_fam_of_mem _ _ _ _ _ _ _
      _ _ _ _ _ hΩ]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (0 : ℝ) + 0 = (-1 : ℝ) * 0 + 0 + 0 + (-1 : ℝ) * 0
      ring
    · change (-1 : ℝ) • qP δ h0 hmono m (wide257_SP hβ' hG lA lB (3 + m) (hdm m) (cc a) u) +
            qP δ h0 hmono m (wide257_SP hβ' hG lA lC (3 + m) (hdm m) (cc a) v) + 0 =
          (-1 : ℝ) • qP δ h0 hmono m (wide257_SP hβ' hG lA lB (3 + m) (hdm m) (cc a) u) +
            qP δ h0 hmono m (wide257_SP hβ' hG lA lC (3 + m) (hdm m) (cc a) v) + 0 +
            (-1 : ℝ) • 0
      simp only [smul_zero, add_zero]
    · change 0 + ((-1 : ℝ) • qN δ h0 hmono m (wide257_SM hβ' hG lD lC (3 + m) (hdm m) (cc a) v) +
            qN δ h0 hmono m (wide257_SM hβ' hG lD lB (3 + m) (hdm m) (cc a) u)) =
          (-1 : ℝ) • 0 + 0 +
            qN δ h0 hmono m (wide257_SM hβ' hG lD lB (3 + m) (hdm m) (cc a) u) +
            (-1 : ℝ) • qN δ h0 hmono m (wide257_SM hβ' hG lD lC (3 + m) (hdm m) (cc a) v)
      rw [smul_zero]
      abel
  · have e : wide257_X δ h0 hmono hβ' hG a = ScOperator.zeroOp Ep Ep := by
      simp only [wide257_X, dif_neg hΩ]
    rw [e]
    simp only [wide257_fPu, wide257_fPv, wide257_fNu, wide257_fNv, wide257_fam_of_not _ _ _ _ _ _ _
      _ _ _ _ _ hΩ]
    simp
    rfl

/-- **`L_a - id` is in the class `IsScFam n`**, by descent along `Qrep`. -/
theorem wide257_isScFam_X (n : ℕ) : IsScFam n ℂ Ep Ep B2 (wide257_X δ h0 hmono hβ' hG) :=
  IsScFam.descend (isOpen_ballπ _) (Qrep δ h0 hmono) (Qrep_surjective δ h0 hmono)
    (fun a _ m x => wide257_X_rep δ h0 hmono hβ' hG a m x) (wide257_isScFam_S δ h0 hmono hβ' hG n)

/-- **The localized gluing `L` is in the class `IsScFam n`** for every `n`. -/
theorem wide257_isScFam_L (n : ℕ) : IsScFam n ℂ Ep Ep B2 (wide257_L δ h0 hmono hβ' hG) :=
  (isScFam_const n B2 (ScOperator.id Ep)).add (wide257_isScFam_X δ h0 hmono hβ' hG n)

/-- **`(a, ζ) ↦ L_a ζ` is sc-smooth** on `B_{1/2} ⊕ E`. -/
theorem wide257_isScSmooth_L :
    IsScSmooth (E := (ScBanach.const ℂ).prod Ep) (F := Ep)
      {q : ((ScBanach.const ℂ).prod Ep) 0 | ‖q.1‖ < 1 / 2}
      (famMap (wide257_L δ h0 hmono hβ' hG)) := fun n => by
  rw [← Glue249.famDom_ballπ_pair]
  exact (wide257_isScFam_L δ h0 hmono hβ' hG n).isSck (isOpen_ballπ _)

end Class

/-! ## 5. The components on representatives -/

section Comp

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β' : ℝ → ℝ} (hβ' : IsCutoff β') {Gp Gm : ℝ → ℝ} {N : ℕ} (hG : wide257_LocG Gp Gm N)

local notation "Ep" => scPair δ h0 hmono
local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "vl" u => (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

/-- The `+` component of `L_a(c₀, [u], [v])`. -/
lemma wide257_L_fstH {a : ℂ} (ha : a ∈ omgA) (c₀ : ℝ) (u v : H (3 + 0) (hdm 0)) :
    (wide257_L δ h0 hmono hβ' hG a 0 (c₀, qP δ h0 hmono 0 u, qN δ h0 hmono 0 v)).2.1 =
      qP δ h0 hmono 0 (u + (-1 : ℝ) • wide257_SP hβ' hG lA lB (3 + 0) (hdm 0) (cc a) u +
        wide257_SP hβ' hG lA lC (3 + 0) (hdm 0) (cc a) v) := by
  change qP δ h0 hmono 0 u + (wide257_X δ h0 hmono hβ' hG a 0
    (c₀, qP δ h0 hmono 0 u, qN δ h0 hmono 0 v)).2.1 = _
  rw [wide257_X_of_mem δ h0 hmono hβ' hG ha]
  change qP δ h0 hmono 0 u + ((-1 : ℝ) •
      qP δ h0 hmono 0 (wide257_SP hβ' hG lA lB (3 + 0) (hdm 0) (cc a) u) +
      qP δ h0 hmono 0 (wide257_SP hβ' hG lA lC (3 + 0) (hdm 0) (cc a) v) + 0) = _
  rw [map_add, map_add, map_smul]
  abel

/-- The `-` component of `L_a(c₀, [u], [v])`. -/
lemma wide257_L_sndH {a : ℂ} (ha : a ∈ omgA) (c₀ : ℝ) (u v : H (3 + 0) (hdm 0)) :
    (wide257_L δ h0 hmono hβ' hG a 0 (c₀, qP δ h0 hmono 0 u, qN δ h0 hmono 0 v)).2.2 =
      qN δ h0 hmono 0 (v + (-1 : ℝ) • wide257_SM hβ' hG lD lC (3 + 0) (hdm 0) (cc a) v +
        wide257_SM hβ' hG lD lB (3 + 0) (hdm 0) (cc a) u) := by
  change qN δ h0 hmono 0 v + (wide257_X δ h0 hmono hβ' hG a 0
    (c₀, qP δ h0 hmono 0 u, qN δ h0 hmono 0 v)).2.2 = _
  rw [wide257_X_of_mem δ h0 hmono hβ' hG ha]
  change qN δ h0 hmono 0 v + (0 + ((-1 : ℝ) •
      qN δ h0 hmono 0 (wide257_SM hβ' hG lD lC (3 + 0) (hdm 0) (cc a) v) +
      qN δ h0 hmono 0 (wide257_SM hβ' hG lD lB (3 + 0) (hdm 0) (cc a) u))) = _
  rw [map_add, map_add, map_smul]
  abel

/-- The values of the `+` component. -/
lemma wide257_val_wP (a : ℂ) (u v : H (3 + 0) (hdm 0)) :
    ∀ᵐ x ∂cyl, (vl (u + (-1 : ℝ) • wide257_SP hβ' hG lA lB (3 + 0) (hdm 0) (cc a) u +
        wide257_SP hβ' hG lA lC (3 + 0) (hdm 0) (cc a) v)) x =
      (vl u) x - Gp (x.1 - glLength a / 2) * (vl u) x +
        Gp (x.1 - glLength a / 2) * (vl v) (shT (glLength a) (glTwist a) x) := by
  rw [map_add, map_add, map_smul]
  filter_upwards [Lp.coeFn_add (valCLM (3 + 0) (hdm 0) u + (-1 : ℝ) •
      valCLM (3 + 0) (hdm 0) (wide257_SP hβ' hG lA lB (3 + 0) (hdm 0) (cc a) u))
      (valCLM (3 + 0) (hdm 0) (wide257_SP hβ' hG lA lC (3 + 0) (hdm 0) (cc a) v)),
    Lp.coeFn_add (valCLM (3 + 0) (hdm 0) u) ((-1 : ℝ) •
      valCLM (3 + 0) (hdm 0) (wide257_SP hβ' hG lA lB (3 + 0) (hdm 0) (cc a) u)),
    Lp.coeFn_smul (-1 : ℝ)
      (valCLM (3 + 0) (hdm 0) (wide257_SP hβ' hG lA lB (3 + 0) (hdm 0) (cc a) u)),
    wide257_valP δ h0 hmono hβ' hG lA lB (cc a) u, wide257_valP δ h0 hmono hβ' hG lA lC (cc a) v,
    ae_snd_mem] with x e1 e2 e3 e4 e5 e6
  rw [e1, Pi.add_apply, e2, Pi.add_apply, e3, Pi.smul_apply, e4, e5]
  simp only [lA_apply, lB_apply, lC_apply, cc, add_neg_cancel, add_zero, zero_add, smul_eq_mul]
  rw [cc257_shT_zero e6, show glLength a / 2 + glLength a / 2 = glLength a by ring]
  ring

/-- The values of the `-` component. -/
lemma wide257_val_wM (a : ℂ) (u v : H (3 + 0) (hdm 0)) :
    ∀ᵐ y ∂cyl, (vl (v + (-1 : ℝ) • wide257_SM hβ' hG lD lC (3 + 0) (hdm 0) (cc a) v +
        wide257_SM hβ' hG lD lB (3 + 0) (hdm 0) (cc a) u)) y =
      (vl v) y - Gm (y.1 + glLength a / 2) * (vl v) y +
        Gm (y.1 + glLength a / 2) * (vl u) (shT (-glLength a) (-glTwist a) y) := by
  rw [map_add, map_add, map_smul]
  filter_upwards [Lp.coeFn_add (valCLM (3 + 0) (hdm 0) v + (-1 : ℝ) •
      valCLM (3 + 0) (hdm 0) (wide257_SM hβ' hG lD lC (3 + 0) (hdm 0) (cc a) v))
      (valCLM (3 + 0) (hdm 0) (wide257_SM hβ' hG lD lB (3 + 0) (hdm 0) (cc a) u)),
    Lp.coeFn_add (valCLM (3 + 0) (hdm 0) v) ((-1 : ℝ) •
      valCLM (3 + 0) (hdm 0) (wide257_SM hβ' hG lD lC (3 + 0) (hdm 0) (cc a) v)),
    Lp.coeFn_smul (-1 : ℝ)
      (valCLM (3 + 0) (hdm 0) (wide257_SM hβ' hG lD lC (3 + 0) (hdm 0) (cc a) v)),
    wide257_valM δ h0 hmono hβ' hG lD lC (cc a) v, wide257_valM δ h0 hmono hβ' hG lD lB (cc a) u,
    ae_snd_mem] with x e1 e2 e3 e4 e5 e6
  rw [e1, Pi.add_apply, e2, Pi.add_apply, e3, Pi.smul_apply, e4, e5]
  simp only [lD_apply, lB_apply, lC_apply, cc, neg_add_cancel, add_zero, smul_eq_mul,
    sub_neg_eq_add]
  rw [cc257_shT_zero e6, show -(glLength a / 2) + -(glLength a / 2) = -glLength a by ring]
  ring

end Comp

end Trans257

end GWMemoir.Neck
