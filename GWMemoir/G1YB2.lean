import GWMemoir.G1YB1
import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous
import Mathlib.NumberTheory.Modular

/-!
# `SL₂(ℤ)` on the shapes, and the isomorphisms `T_τ → T_{Aτ}`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.2 and
Definition 3.9 (isomorphisms of the domains), for the tori `T_τ = ℂ / (iℤ + τℤ)`, `Re τ > 0`, of
`GWMemoir.G1YB1`.

**Conventions.**  For `A = (p q; r s) ∈ SL₂(ℤ)`:

* on `S¹ × S¹`, `A (x, y) = (p x + q y, r x + s y)` (`g1yb_sl`), where `(x, y)` is the point
  `x τ + y i` of `T_τ`;
* on shapes, `A τ = (s τ - r i) / (p + q i τ)` (`g1yb_act_val`), a left action (`MulAction`);
* the multiplier is `c(A, τ) = (p + q i τ)⁻¹` (`g1yb_c`).  It is characterized by
  `c τ = p τ' + r i` and `c i = q τ' + s i` with `τ' = A τ` (**`g1yb_c_tau`**, **`g1yb_c_I`**), so
  `c Λ_τ = Λ_{τ'}` and the map `A` of `S¹ × S¹` is induced by `ζ ↦ c ζ`
  (**`g1yb_sl_pi`**: `A π_τ(ζ) = π_{Aτ}(c ζ)`).
* **The link with the upper half plane**: `z = i τ` has `Im z = Re τ > 0`, and `i Λ_τ = ℤ + zℤ`
  (`g1yb_toH`, a homeomorphism onto `ℍ`).  Under it `A` acts as Mathlib's `A^σ = (s r; q p)`,
  `i (A τ) = (s z + r) / (q z + p)` (**`g1yb_toH_smul`**), where `A ↦ A^σ` is the automorphism
  "exchange both rows and both columns" of `SL₂(ℤ)` (`g1yb_sw`).

* `g1yb_c_mul`, `g1yb_c_one`, `g1yb_c_inv`, `g1yb_c_neg_one`: `c(BA, τ) = c(B, Aτ) c(A, τ)`;
  **`g1yb_c_continuous`**; `g1yb_act_contDiffOn`, `g1yb_c_contDiffOn`: on the half plane of `ℂ`,
  `A` and `c(A, ·)` are given by rational functions, so they are `C^∞`.
* **`g1yb_iso A h`**: for `A τ = τ'`, the isomorphism `T_τ → T_{τ'}` of noded Riemann surfaces with
  underlying map `A`; `g1yb_iso_trans`, `g1yb_iso_one`, `g1yb_iso_symm`, `g1yb_iso_injective`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology MatrixGroups
open Set Function Filter

noncomputable section

namespace GWMemoir

local notation "SL2" => Matrix.SpecialLinearGroup (Fin 2) ℤ
local notation "ℍ" => UpperHalfPlane

/-! ## 1. The exchange of rows and columns -/

lemma g1yb_det (A : SL2) : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
  rw [← Matrix.det_fin_two]; exact A.2

lemma g1yb_detC (A : SL2) :
    (A.1 0 0 : ℂ) * (A.1 1 1 : ℂ) - (A.1 0 1 : ℂ) * (A.1 1 0 : ℂ) = 1 := by
  exact_mod_cast g1yb_det A

/-- **The automorphism `(p q; r s) ↦ (s r; q p)` of `SL₂(ℤ)`.** -/
def g1yb_sw : SL2 ≃* SL2 where
  toFun A := ⟨!![A.1 1 1, A.1 1 0; A.1 0 1, A.1 0 0], by
    rw [Matrix.det_fin_two_of]; linarith [g1yb_det A]⟩
  invFun A := ⟨!![A.1 1 1, A.1 1 0; A.1 0 1, A.1 0 0], by
    rw [Matrix.det_fin_two_of]; linarith [g1yb_det A]⟩
  left_inv A := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  right_inv A := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  map_mul' A B := by
    apply Subtype.ext
    change !![(A.1 * B.1) 1 1, (A.1 * B.1) 1 0; (A.1 * B.1) 0 1, (A.1 * B.1) 0 0] =
      !![A.1 1 1, A.1 1 0; A.1 0 1, A.1 0 0] * !![B.1 1 1, B.1 1 0; B.1 0 1, B.1 0 0]
    rw [Matrix.mul_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    ext i j
    fin_cases i <;> fin_cases j <;> exact add_comm _ _

lemma g1yb_sw_00 (A : SL2) : (g1yb_sw A).1 0 0 = A.1 1 1 := rfl
lemma g1yb_sw_01 (A : SL2) : (g1yb_sw A).1 0 1 = A.1 1 0 := rfl
lemma g1yb_sw_10 (A : SL2) : (g1yb_sw A).1 1 0 = A.1 0 1 := rfl
lemma g1yb_sw_11 (A : SL2) : (g1yb_sw A).1 1 1 = A.1 0 0 := rfl

/-! ## 2. The shapes and the upper half plane -/

/-- **`τ ↦ z = i τ`**, from the shapes onto the upper half plane. -/
def g1yb_toH : G1ybSh ≃ₜ ℍ where
  toFun τ := ⟨Complex.I * τ.1, by simpa using τ.2⟩
  invFun z := ⟨-Complex.I * (z : ℂ), by simpa using z.im_pos⟩
  left_inv τ := by
    apply G1ybSh.ext
    change -Complex.I * (Complex.I * τ.1) = τ.1
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  right_inv z := by
    apply UpperHalfPlane.ext
    change Complex.I * (-Complex.I * (z : ℂ)) = z
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  continuous_toFun :=
    (show Continuous fun τ : G1ybSh => Complex.I * τ.1 from
      continuous_const.mul g1yb_continuous_val).upperHalfPlaneMk
        (fun τ => by simpa using τ.2)
  continuous_invFun := g1yb_isOpenEmbedding_val.isEmbedding.continuous_iff.2
    (continuous_const.mul UpperHalfPlane.continuous_coe)

lemma g1yb_toH_coe (τ : G1ybSh) : ((g1yb_toH τ : ℍ) : ℂ) = Complex.I * τ.1 := rfl

lemma g1yb_toH_im (τ : G1ybSh) : (g1yb_toH τ).im = τ.1.re := by
  change (Complex.I * τ.1).im = _
  simp

lemma g1yb_toH_re (τ : G1ybSh) : (g1yb_toH τ).re = -τ.1.im := by
  change (Complex.I * τ.1).re = _
  simp

lemma g1yb_toH_symm_val (z : ℍ) : (g1yb_toH.symm z).1 = -Complex.I * (z : ℂ) := rfl

/-- **The left action of `SL₂(ℤ)` on the shapes**, `A τ = (s τ - r i) / (p + q i τ)`; defined
through `ℍ`. -/
instance g1yb_action : MulAction SL2 G1ybSh where
  smul A τ := g1yb_toH.symm (g1yb_sw A • g1yb_toH τ)
  one_smul τ := by
    change g1yb_toH.symm (g1yb_sw 1 • g1yb_toH τ) = τ
    rw [map_one, one_smul, Homeomorph.symm_apply_apply]
  mul_smul A B τ := by
    change g1yb_toH.symm (g1yb_sw (A * B) • g1yb_toH τ) =
      g1yb_toH.symm (g1yb_sw A • g1yb_toH (g1yb_toH.symm (g1yb_sw B • g1yb_toH τ)))
    rw [map_mul, mul_smul, Homeomorph.apply_symm_apply]

/-- **The action is Mathlib's action on `ℍ`**, `i (A τ) = A^σ (i τ)`. -/
theorem g1yb_toH_smul (A : SL2) (τ : G1ybSh) : g1yb_toH (A • τ) = g1yb_sw A • g1yb_toH τ :=
  g1yb_toH.apply_symm_apply _

instance : ContinuousConstSMul SL2 G1ybSh where
  continuous_const_smul A := by
    have h : Continuous fun z : ℍ => (g1yb_sw A) • z :=
      continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ (g1yb_sw A))
    exact g1yb_toH.symm.continuous.comp (h.comp g1yb_toH.continuous)

/-! ## 3. The multiplier -/

/-- The denominator `p + q i τ`. -/
def g1yb_den (A : SL2) (t : ℂ) : ℂ := (A.1 0 0 : ℂ) + (A.1 0 1 : ℂ) * (Complex.I * t)

/-- The rational function `t ↦ (s t - r i) / (p + q i t)`. -/
def g1yb_actC (A : SL2) (t : ℂ) : ℂ :=
  ((A.1 1 1 : ℂ) * t - (A.1 1 0 : ℂ) * Complex.I) / g1yb_den A t

lemma g1yb_den_re (A : SL2) (t : ℂ) :
    (g1yb_den A t).re = A.1 0 0 - A.1 0 1 * t.im := by
  simp [g1yb_den]; ring

lemma g1yb_den_im (A : SL2) (t : ℂ) : (g1yb_den A t).im = A.1 0 1 * t.re := by
  simp [g1yb_den]

lemma g1yb_den_ne' (A : SL2) {t : ℂ} (ht : 0 < t.re) : g1yb_den A t ≠ 0 := by
  intro h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  rw [g1yb_den_re, Complex.zero_re] at h1
  rw [g1yb_den_im, Complex.zero_im] at h2
  have hq : (A.1 0 1 : ℝ) = 0 := (mul_eq_zero.1 h2).resolve_right ht.ne'
  rw [hq, zero_mul, sub_zero] at h1
  have hd : (A.1 0 0 : ℝ) * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by exact_mod_cast g1yb_det A
  rw [hq, h1] at hd
  norm_num at hd

lemma g1yb_den_ne (A : SL2) (τ : G1ybSh) : g1yb_den A τ.1 ≠ 0 := g1yb_den_ne' A τ.2

/-- **`A τ = (s τ - r i) / (p + q i τ)`.** -/
theorem g1yb_act_val (A : SL2) (τ : G1ybSh) : (A • τ).1 = g1yb_actC A τ.1 := by
  change -Complex.I * ((g1yb_sw A • g1yb_toH τ : ℍ) : ℂ) = _
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  have hd := g1yb_den_ne A τ
  have e : ((algebraMap ℤ ℝ (g1yb_sw A 1 0) : ℂ) * (g1yb_toH τ : ℂ) +
      (algebraMap ℤ ℝ (g1yb_sw A 1 1) : ℂ)) = g1yb_den A τ.1 := by
    change ((A.1 0 1 : ℤ) : ℝ) * (Complex.I * τ.1) + (((A.1 0 0 : ℤ) : ℝ) : ℂ) = _
    rw [g1yb_den]; push_cast; ring
  rw [e, g1yb_actC, ← mul_div_assoc]
  congr 1
  change -Complex.I * ((((A.1 1 1 : ℤ) : ℝ) : ℂ) * (Complex.I * τ.1) +
    (((A.1 1 0 : ℤ) : ℝ) : ℂ)) = _
  push_cast
  linear_combination (-(A.1 1 1 : ℂ) * τ.1) * Complex.I_mul_I

/-- **The multiplier** `c(A, τ) = (p + q i τ)⁻¹`. -/
def g1yb_c (A : SL2) (τ : G1ybSh) : ℂ := (g1yb_den A τ.1)⁻¹

lemma g1yb_c_ne (A : SL2) (τ : G1ybSh) : g1yb_c A τ ≠ 0 := inv_ne_zero (g1yb_den_ne A τ)

/-- **`c τ = p (A τ) + r i`.** -/
theorem g1yb_c_tau (A : SL2) (τ : G1ybSh) :
    g1yb_c A τ * τ.1 = (A.1 0 0 : ℂ) * (A • τ).1 + (A.1 1 0 : ℂ) * Complex.I := by
  have hd := g1yb_den_ne A τ
  rw [g1yb_act_val, g1yb_c, g1yb_actC]
  field_simp
  rw [g1yb_den]
  linear_combination (-τ.1) * g1yb_detC A - (A.1 0 1 : ℂ) * (A.1 1 0 : ℂ) * τ.1 * Complex.I_sq

/-- **`c i = q (A τ) + s i`.** -/
theorem g1yb_c_I (A : SL2) (τ : G1ybSh) :
    g1yb_c A τ * Complex.I = (A.1 0 1 : ℂ) * (A • τ).1 + (A.1 1 1 : ℂ) * Complex.I := by
  have hd := g1yb_den_ne A τ
  rw [g1yb_act_val, g1yb_c, g1yb_actC]
  field_simp
  rw [g1yb_den]
  linear_combination (-Complex.I) * g1yb_detC A - (A.1 0 1 : ℂ) * (A.1 1 1 : ℂ) * τ.1 * Complex.I_sq

/-- `τ` and `i` are independent over the reals. -/
lemma g1yb_indep (τ : G1ybSh) {x y x' y' : ℝ}
    (h : (x : ℂ) * τ.1 + (y : ℂ) * Complex.I = (x' : ℂ) * τ.1 + (y' : ℂ) * Complex.I) :
    x = x' ∧ y = y' := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp at h1 h2
  rcases h1 with h1 | h1
  · subst h1; exact ⟨rfl, by linarith⟩
  · exact absurd h1 τ.2.ne'

/-- **`(A, τ)` is determined by `c` and the two shapes.** -/
theorem g1yb_c_injective {A B : SL2} {τ τ' : G1ybSh} (hA : A • τ = τ') (hB : B • τ = τ')
    (h : g1yb_c A τ = g1yb_c B τ) : A = B := by
  have h1 := (g1yb_c_tau A τ).symm.trans ((congrArg (· * τ.1) h).trans (g1yb_c_tau B τ))
  have h2 := (g1yb_c_I A τ).symm.trans ((congrArg (· * Complex.I) h).trans (g1yb_c_I B τ))
  rw [hA, hB] at h1 h2
  obtain ⟨a, b⟩ := g1yb_indep τ' (x := A.1 0 0) (y := A.1 1 0) (x' := B.1 0 0) (y' := B.1 1 0)
    (by push_cast; exact h1)
  obtain ⟨c, d⟩ := g1yb_indep τ' (x := A.1 0 1) (y := A.1 1 1) (x' := B.1 0 1) (y' := B.1 1 1)
    (by push_cast; exact h2)
  ext i j
  fin_cases i <;> fin_cases j
  · exact_mod_cast a
  · exact_mod_cast c
  · exact_mod_cast b
  · exact_mod_cast d

theorem g1yb_c_one (τ : G1ybSh) : g1yb_c 1 τ = 1 := by
  simp [g1yb_c, g1yb_den]

theorem g1yb_c_neg_one (τ : G1ybSh) : g1yb_c (-1) τ = -1 := by
  simp [g1yb_c, g1yb_den]

/-- **The cocycle relation** `c(BA, τ) = c(B, Aτ) c(A, τ)`. -/
theorem g1yb_c_mul (B A : SL2) (τ : G1ybSh) :
    g1yb_c (B * A) τ = g1yb_c B (A • τ) * g1yb_c A τ := by
  refine mul_right_cancel₀ Complex.I_ne_zero ?_
  rw [mul_assoc, g1yb_c_I, g1yb_c_I, mul_add]
  have e1 := g1yb_c_tau B (A • τ)
  have e2 := g1yb_c_I B (A • τ)
  rw [mul_smul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  push_cast
  linear_combination (-(A.1 0 1 : ℂ)) * e1 - (A.1 1 1 : ℂ) * e2

theorem g1yb_c_inv (A : SL2) (τ : G1ybSh) : g1yb_c A⁻¹ (A • τ) = (g1yb_c A τ)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← g1yb_c_mul, inv_mul_cancel, g1yb_c_one]

/-- `Re(A τ) = Re τ / |p + q i τ|² = |c|² Re τ`. -/
theorem g1yb_act_re (A : SL2) (τ : G1ybSh) : (A • τ).1.re = ‖g1yb_c A τ‖ ^ 2 * τ.1.re := by
  have h1 := g1yb_c_tau A τ
  have h2 := g1yb_c_I A τ
  set c := g1yb_c A τ
  set t := (A • τ).1
  have e1 := congrArg Complex.re h1
  have e2 := congrArg Complex.im h1
  have e3 := congrArg Complex.re h2
  have e4 := congrArg Complex.im h2
  simp at e1 e2 e3 e4
  have hd : (A.1 0 0 : ℝ) * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by exact_mod_cast g1yb_det A
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  linear_combination (-t.re) * hd - (A.1 0 0 * t.re) * e4 + (A.1 0 0 * t.im + A.1 1 0) * e3
    - c.re * e1 - c.im * e2

/-- **`c(A, τ)` is continuous in `τ`.** -/
theorem g1yb_c_continuous (A : SL2) : Continuous (g1yb_c A) := by
  refine Continuous.inv₀ ?_ (g1yb_den_ne A)
  unfold g1yb_den
  fun_prop

/-- `A` acts on the half plane of `ℂ` by a `C^∞` (rational) function. -/
theorem g1yb_act_contDiffOn (A : SL2) {n : WithTop ℕ∞} :
    ContDiffOn ℂ n (g1yb_actC A) {t : ℂ | 0 < t.re} := by
  refine ContDiffOn.div ?_ ?_ fun t ht => g1yb_den_ne' A ht
  · exact ((contDiff_const.mul contDiff_id).sub contDiff_const).contDiffOn
  · exact (contDiff_const.add (contDiff_const.mul (contDiff_const.mul contDiff_id))).contDiffOn

theorem g1yb_c_contDiffOn (A : SL2) {n : WithTop ℕ∞} :
    ContDiffOn ℂ n (fun t => (g1yb_den A t)⁻¹) {t : ℂ | 0 < t.re} := by
  refine ContDiffOn.inv ?_ fun t ht => g1yb_den_ne' A ht
  exact (contDiff_const.add (contDiff_const.mul (contDiff_const.mul contDiff_id))).contDiffOn

/-! ## 4. The linear maps of `S¹ × S¹` -/

/-- **The linear map `(x, y) ↦ (p x + q y, r x + s y)` of `S¹ × S¹`.** -/
def g1yb_sl (A : SL2) (t : UnitAddCircle × UnitAddCircle) : UnitAddCircle × UnitAddCircle :=
  (A.1 0 0 • t.1 + A.1 0 1 • t.2, A.1 1 0 • t.1 + A.1 1 1 • t.2)

lemma g1yb_sl_mk (A : SL2) (τ τ' : G1ybSh) (x y : ℝ) :
    g1yb_sl A (g1yb_mk τ x y) =
      g1yb_mk τ' (A.1 0 0 * x + A.1 0 1 * y) (A.1 1 0 * x + A.1 1 1 * y) := by
  refine Prod.ext ?_ ?_ <;>
  · simp only [g1yb_sl, g1yb_mk, AddCircle.coe_add]
    rw [← AddCircle.coe_zsmul, ← AddCircle.coe_zsmul, zsmul_eq_mul, zsmul_eq_mul]

theorem g1yb_sl_one (t : UnitAddCircle × UnitAddCircle) : g1yb_sl 1 t = t := by
  simp [g1yb_sl]

theorem g1yb_sl_mul (A B : SL2) (t : UnitAddCircle × UnitAddCircle) :
    g1yb_sl (A * B) t = g1yb_sl A (g1yb_sl B t) := by
  refine Prod.ext ?_ ?_ <;>
  · simp only [g1yb_sl, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      add_smul, smul_add, mul_smul]
    abel

theorem g1yb_sl_neg_one (t : UnitAddCircle × UnitAddCircle) : g1yb_sl (-1) t = -t := by
  refine Prod.ext ?_ ?_ <;> simp [g1yb_sl]

theorem g1yb_sl_neg (A : SL2) (t : UnitAddCircle × UnitAddCircle) :
    g1yb_sl (-A) t = -g1yb_sl A t := by
  rw [← neg_one_mul, g1yb_sl_mul, g1yb_sl_neg_one]

lemma g1yb_sl_zero (A : SL2) : g1yb_sl A 0 = 0 := by
  refine Prod.ext ?_ ?_ <;> simp [g1yb_sl]

/-- `A` as a bijection of `S¹ × S¹`. -/
def g1yb_slEquiv (A : SL2) :
    (UnitAddCircle × UnitAddCircle) ≃ (UnitAddCircle × UnitAddCircle) where
  toFun := g1yb_sl A
  invFun := g1yb_sl A⁻¹
  left_inv t := by rw [← g1yb_sl_mul, inv_mul_cancel, g1yb_sl_one]
  right_inv t := by rw [← g1yb_sl_mul, mul_inv_cancel, g1yb_sl_one]

/-- **`A π_τ(ζ) = π_{Aτ}(c ζ)`, `c = c(A, τ)`.** -/
theorem g1yb_sl_pi (A : SL2) {τ τ' : G1ybSh} (h : A • τ = τ') (ζ : ℂ) :
    g1yb_sl A (g1yb_pi τ ζ) = g1yb_pi τ' (g1yb_c A τ * ζ) := by
  subst h
  obtain ⟨⟨x, y⟩, rfl⟩ := (g1yb_uvEquiv τ).symm.surjective ζ
  change g1yb_sl A (g1yb_pi τ ((x : ℂ) * τ.1 + (y : ℂ) * Complex.I)) =
    g1yb_pi (A • τ) (g1yb_c A τ * ((x : ℂ) * τ.1 + (y : ℂ) * Complex.I))
  rw [g1yb_pi_xy, g1yb_sl_mk A τ (A • τ), ← g1yb_pi_xy]
  congr 1
  push_cast
  linear_combination (-(x : ℂ)) * g1yb_c_tau A τ - (y : ℂ) * g1yb_c_I A τ

/-! ## 5. The isomorphisms -/

/-- `A` as a diffeomorphism `T_τ → T_{τ'}`, `A τ = τ'`. -/
def g1yb_diffeo (A : SL2) {τ τ' : G1ybSh} (h : A • τ = τ') :
    Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) (G1ybTor τ) (G1ybTor τ') ∞ :=
  (g1yb_cov τ).diffeo (g1yb_cov τ') (g1yb_slEquiv A) (g1yb_sl_pi A h)
    (g1yb_sl_pi A⁻¹ (by rw [← h, inv_smul_smul]))

lemma g1yb_diffeo_mfderiv (A : SL2) {τ τ' : G1ybSh} (h : A • τ = τ') (x : G1ybTor τ) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (g1yb_diffeo A h) x = gwIsoT_mulL (g1yb_c A τ) :=
  (g1yb_cov τ).mfderiv_of (g1yb_cov τ') (F := g1yb_diffeo A h) (g1yb_sl_pi A h) x

/-- **`A ∈ SL₂(ℤ)` with `A τ = τ'` as an isomorphism `(T_τ, 0) → (T_{τ'}, 0)`** of noded Riemann
surfaces. -/
def g1yb_iso (A : SL2) {τ τ' : G1ybSh} (h : A • τ = τ') : (g1yb_surf τ).Iso (g1yb_surf τ') where
  φ := g1yb_diffeo A h
  holo x := by
    refine ContinuousLinearMap.ext fun (v : E2) => ?_
    have e := g1yb_diffeo_mfderiv A h x
    refine (congrArg (fun L : E2 →L[ℝ] E2 => L (gwIsoT_Jc v)) e).trans ?_
    refine Eq.trans ?_ (congrArg (fun L : E2 →L[ℝ] E2 => gwIsoT_Jc (L v)) e).symm
    exact congrArg (fun L : E2 →L[ℝ] E2 => L v) (gwIsoT_mulL_Jc (g1yb_c A τ))
  marked _ := g1yb_sl_zero A
  nodes := by
    change Sym2.map _ '' (∅ : Set (Sym2 (G1ybTor τ))) = ∅
    exact image_empty _

theorem g1yb_iso_apply (A : SL2) {τ τ' : G1ybSh} (h : A • τ = τ')
    (x : UnitAddCircle × UnitAddCircle) :
    (g1yb_iso A h).φ (x : G1ybTor τ) = g1yb_sl A x := rfl

/-- On the lifts, it is `ζ ↦ c(A, τ) ζ`. -/
theorem g1yb_iso_pi (A : SL2) {τ τ' : G1ybSh} (h : A • τ = τ') (ζ : ℂ) :
    (g1yb_iso A h).φ (g1yb_pi τ ζ) = g1yb_pi τ' (g1yb_c A τ * ζ) := g1yb_sl_pi A h ζ

theorem g1yb_iso_trans (A B : SL2) {τ τ' τ'' : G1ybSh} (h : A • τ = τ') (h' : B • τ' = τ'') :
    (g1yb_iso A h).trans (g1yb_iso B h') =
      g1yb_iso (B * A) (by rw [mul_smul, h, h']) :=
  NodalSurface.Iso.ext fun x => (g1yb_sl_mul B A x).symm

theorem g1yb_iso_one (τ : G1ybSh) :
    g1yb_iso 1 (one_smul SL2 τ) = NodalSurface.Iso.refl (g1yb_surf τ) :=
  NodalSurface.Iso.ext fun x => g1yb_sl_one x

theorem g1yb_iso_symm (A : SL2) {τ τ' : G1ybSh} (h : A • τ = τ') :
    (g1yb_iso A h).symm = g1yb_iso A⁻¹ (by rw [← h, inv_smul_smul]) :=
  NodalSurface.Iso.ext fun _ => rfl

theorem g1yb_iso_injective {A B : SL2} {τ τ' : G1ybSh} (hA : A • τ = τ') (hB : B • τ = τ')
    (h : g1yb_iso A hA = g1yb_iso B hB) : A = B := by
  refine g1yb_c_injective hA hB ?_
  have e0 : g1yb_diffeo A hA = g1yb_diffeo B hB := congrArg NodalSurface.Iso.φ h
  have e : gwIsoT_mulL (g1yb_c A τ) = gwIsoT_mulL (g1yb_c B τ) := by
    refine (g1yb_diffeo_mfderiv A hA 0).symm.trans (Eq.trans ?_ (g1yb_diffeo_mfderiv B hB 0))
    rw [e0]
  have e2 := congrArg (fun L : E2 →L[ℝ] E2 => gwIsoT_E.symm (L (gwIsoT_E 1))) e
  simpa [gwIsoT_mulL_apply] using e2

/-- **`-1` acts trivially on the shapes.** -/
theorem g1yb_neg_one_smul (τ : G1ybSh) : (-1 : SL2) • τ = τ := by
  apply G1ybSh.ext
  rw [g1yb_act_val]
  simp [g1yb_actC, g1yb_den]

theorem g1yb_neg_smul (A : SL2) (τ : G1ybSh) : (-A) • τ = A • τ := by
  rw [← neg_one_mul, mul_smul, g1yb_neg_one_smul]

/-- `-1` is the involution `x ↦ -x`, that is `ζ ↦ -ζ`, of `T_τ`. -/
theorem g1yb_iso_neg_one_apply (τ : G1ybSh) (x : UnitAddCircle × UnitAddCircle) :
    (g1yb_iso (-1) (g1yb_neg_one_smul τ)).φ (x : G1ybTor τ) = -x := g1yb_sl_neg_one x

end GWMemoir
