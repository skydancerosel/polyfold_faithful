import GWMemoir.S2GenRot

/-!
# A Möbius map of `S²` that is not an isometry

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4 (pp. 101–104), for
`sphere3` and `Q = S²` with the standard structure `jStd`: a holomorphic diffeomorphism of
degree `1` that is not a rotation, as a centre `u` of the section `f_u` of (4.2).

For `l > 0` the dilation `w ↦ l w` of the stereographic coordinate is, on `S² ⊂ ℝ³`,

  `φ_l(y) = (2 l y₀, 2 l y₁, (l² − 1) + (l² + 1) y₂) / ((l² + 1) + (l² − 1) y₂)`,

the restriction of a projective map of `ℝ³` (`mobF`), with denominator `> 0` on `S²`.

* `mobLin`, `mobNum`, `mobDen`, `mobF`, `mobDen_pos`, `mobF_mem_sphere`;
* `mobS hl : S² → S²` (**`contMDiff_mobS`**), with inverse `φ_{1/l}` (`mobS_mobS`);
* `mobD` (`= mfderiv φ_l`), `incD_mobD`: `ι(φ y) ∘ dφ_y = dF_y ∘ ι(y)`, with `dF_y` explicit
  (`fderiv_mobF_apply`);
* **`jStd_mob`**: `φ_l` is holomorphic, `j(φ y) ∘ dφ_y = dφ_y ∘ j(y)` (from the identity
  `F(y) × dF_y(w) = dF_y(y × w)` for `y ∈ S²`, `w ⊥ y`, `mob_cross`);
* **`mobS_neg_ne`**, **`mobS_ne_rotS`**: for `l ≠ 1`, `φ_l(−e₀) ≠ −φ_l(e₀)`, so `φ_l` is not the
  action `rotS R` of any linear isometry `R` of `ℝ³`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

/-! ## 1. The projective map of `ℝ³` -/

variable (l : ℝ)

/-- The third basis vector `e₂` of `ℝ³`. -/
def mobE : E3 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

/-- The linear part `diag(2l, 2l, l² + 1)` of the numerator. -/
def mobLin : E3 →L[ℝ] E3 :=
  (2 * l) • ContinuousLinearMap.id ℝ E3 +
    ((l ^ 2 + 1 - 2 * l) • (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ)).smulRight mobE

lemma mobLin_apply (w : E3) (i : Fin 3) :
    mobLin l w i = if i = 2 then (l ^ 2 + 1) * w 2 else 2 * l * w i := by
  have hp : (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ) w = w 2 := rfl
  simp only [mobLin, mobE, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, hp]
  split_ifs <;> subst_vars <;> ring

/-- The numerator `N(y) = (2 l y₀, 2 l y₁, (l² − 1) + (l² + 1) y₂)`. -/
def mobNum (y : E3) : E3 := mobLin l y + (l ^ 2 - 1) • mobE

lemma mobNum_apply (y : E3) (i : Fin 3) :
    mobNum l y i = if i = 2 then l ^ 2 - 1 + (l ^ 2 + 1) * y 2 else 2 * l * y i := by
  simp only [mobNum, PiLp.add_apply, PiLp.smul_apply, mobLin_apply, mobE, smul_eq_mul,
    PiLp.single_apply]
  split_ifs <;> ring

/-- The denominator `D(y) = (l² + 1) + (l² − 1) y₂`. -/
def mobDen (y : E3) : ℝ :=
  l ^ 2 + 1 + (l ^ 2 - 1) * (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ) y

lemma mobDen_eq (y : E3) : mobDen l y = l ^ 2 + 1 + (l ^ 2 - 1) * y 2 := rfl

/-- **The projective map** `F = N / D` of `ℝ³`. -/
def mobF (y : E3) : E3 := (mobDen l y)⁻¹ • mobNum l y

lemma S2_abs_le (y : S2) : -1 ≤ (y : E3) 2 ∧ (y : E3) 2 ≤ 1 := by
  have h := S2_sq y
  constructor <;> nlinarith [sq_nonneg ((y : E3) 0), sq_nonneg ((y : E3) 1)]

variable {l}

/-- `D > 0` on `S²`: `D(y) = l² (1 + y₂) + (1 − y₂)`. -/
theorem mobDen_pos (hl : 0 < l) (y : S2) : 0 < mobDen l y := by
  rw [mobDen_eq]
  obtain ⟨h1, h2⟩ := S2_abs_le y
  rcases h2.lt_or_eq with h | h
  · nlinarith [mul_nonneg (sq_nonneg l) (by linarith : (0 : ℝ) ≤ 1 + (y : E3) 2)]
  · rw [h]; nlinarith [sq_pos_of_pos hl]

/-- `‖N(y)‖² = D(y)²` on `S²`. -/
lemma inner_mobNum (y : S2) :
    inner ℝ (mobNum l y) (mobNum l y) = mobDen l y ^ 2 := by
  rw [inner_E3, mobNum_apply, mobNum_apply, mobNum_apply, mobDen_eq]
  simp only [Fin.isValue, Fin.reduceEq, if_false, if_true]
  linear_combination (4 * l ^ 2) * S2_sq y

theorem norm_mobNum (hl : 0 < l) (y : S2) : ‖mobNum l y‖ = mobDen l y := by
  have h := inner_mobNum (l := l) y
  rw [real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (mobDen_pos hl y).le).1 h

theorem mobF_mem_sphere (hl : 0 < l) (y : S2) : mobF l y ∈ Metric.sphere (0 : E3) 1 := by
  rw [mem_sphere_zero_iff_norm, mobF, norm_smul, norm_mobNum hl, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 (mobDen_pos hl y)), inv_mul_cancel₀ (mobDen_pos hl y).ne']

/-! ## 2. The map of `S²` -/

/-- **The Möbius map `φ_l` of `S²`** (`l > 0`), the dilation `w ↦ l w` of the stereographic
coordinate. -/
def mobS (hl : 0 < l) : S2 → S2 := Set.codRestrict (fun y : S2 => mobF l y) _ (mobF_mem_sphere hl)

@[simp] lemma mobS_coe (hl : 0 < l) (y : S2) : ((mobS hl y : S2) : E3) = mobF l y := rfl

lemma contDiffAt_mobF {y : E3} (hy : mobDen l y ≠ 0) : ContDiffAt ℝ ∞ (mobF l) y := by
  have hD : ContDiff ℝ ∞ (mobDen l) :=
    contDiff_const.add (contDiff_const.mul (ContinuousLinearMap.contDiff _))
  have hN : ContDiff ℝ ∞ (mobNum l) := (mobLin l).contDiff.add contDiff_const
  exact (hD.contDiffAt.inv hy).smul hN.contDiffAt

theorem contMDiff_mobS (hl : 0 < l) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (mobS hl) := by
  apply ContMDiff.codRestrict_sphere
  intro y
  exact (contDiffAt_mobF (mobDen_pos hl y).ne').contMDiffAt.comp y
    (contMDiff_coe_sphere (n := 2) y)

/-- `D_{1/l}(F_l(y)) = 4 / D_l(y)`. -/
lemma mobDen_inv_mobF (hl : l ≠ 0) {y : E3} (hy : mobDen l y ≠ 0) :
    mobDen l⁻¹ (mobF l y) = 4 / mobDen l y := by
  rw [mobDen_eq, mobF, PiLp.smul_apply, mobNum_apply, smul_eq_mul]
  rw [mobDen_eq] at hy ⊢
  simp only [Fin.isValue, if_true]
  field_simp
  ring

/-- `F_{1/l} ∘ F_l = id` where `D_l ≠ 0`. -/
lemma mobF_inv_mobF (hl : l ≠ 0) {y : E3} (hy : mobDen l y ≠ 0) :
    mobF l⁻¹ (mobF l y) = y := by
  have h4 := mobDen_inv_mobF hl hy
  change (mobDen l⁻¹ (mobF l y))⁻¹ • mobNum l⁻¹ (mobF l y) = y
  rw [h4]
  rw [mobDen_eq] at hy
  ext i
  simp only [PiLp.smul_apply, mobNum_apply, mobF, smul_eq_mul, mobDen_eq]
  fin_cases i <;> simp <;> field_simp <;> ring

/-- **The inverse**: `φ_m ∘ φ_l = id` for `m = 1/l`. -/
theorem mobS_mobS (hl : 0 < l) {m : ℝ} (hm : 0 < m) (h : m = l⁻¹) (y : S2) :
    mobS hm (mobS hl y) = y := by
  subst h
  exact Subtype.ext (mobF_inv_mobF hl.ne' (mobDen_pos hl y).ne')

/-! ## 3. The tangent map -/

/-- The derivative of `F` at `y`, applied to `w`. -/
theorem fderiv_mobF_apply {y : E3} (hy : mobDen l y ≠ 0) (w : E3) :
    fderiv ℝ (mobF l) y w = (mobDen l y)⁻¹ • mobLin l w +
      (-(mobDen l y ^ 2)⁻¹ * ((l ^ 2 - 1) * w 2)) • mobNum l y := by
  have hD : HasFDerivAt (mobDen l) ((l ^ 2 - 1) • (EuclideanSpace.proj (2 : Fin 3) :
      E3 →L[ℝ] ℝ)) y := by
    have := ((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt (x := y)).const_mul
      (l ^ 2 - 1)
    exact this.const_add (l ^ 2 + 1)
  have hN : HasFDerivAt (mobNum l) (mobLin l) y :=
    (mobLin l).hasFDerivAt.add_const _
  have h : HasFDerivAt (mobF l) _ y := ((hasDerivAt_inv hy).comp_hasFDerivAt y hD).smul hN
  rw [h.fderiv]
  rfl

/-- **The tangent map** `dφ_y : T_y S² → T_{φ y} S²`. -/
def mobD (hl : 0 < l) (y : S2) : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (mobS hl) y

/-- `ι(φ y) ∘ dφ_y = dF_y ∘ ι(y)`. -/
theorem incD_mobD (hl : 0 < l) (y : S2) (v : E2) :
    incD (mobS hl y) (mobD hl y v) = fderiv ℝ (mobF l) y (incD y v) := by
  have e : (Subtype.val : S2 → E3) ∘ mobS hl = mobF l ∘ Subtype.val := rfl
  have hF : DifferentiableAt ℝ (mobF l) (y : E3) :=
    (contDiffAt_mobF (mobDen_pos hl y).ne').differentiableAt (by simp)
  have h1 := mfderiv_comp (I' := 𝓘(ℝ, E2)) y
    ((contMDiff_coe_sphere (n := 2) (m := ∞) _).mdifferentiableAt (by simp))
    ((contMDiff_mobS hl y).mdifferentiableAt (by simp))
  have h2 := mfderiv_comp (I' := 𝓘(ℝ, E3)) y hF.mdifferentiableAt
    ((contMDiff_coe_sphere (n := 2) (m := ∞) y).mdifferentiableAt (by simp))
  rw [e, h2, mfderiv_eq_fderiv] at h1
  exact (congrArg (fun L => L v) h1).symm

/-! ## 4. Holomorphy -/

/-- The polynomial identity `N × L w = D · L(y × w) − (l² − 1)(y × w)₂ N` for `y ∈ S²`, `w ⊥ y`
(`L = mobLin`). -/
lemma mob_cross_num (y : S2) {w : E3} (hw : inner ℝ (y : E3) w = 0) :
    crossL (mobNum l y) (mobLin l w) = mobDen l y • mobLin l (crossL y w) -
      ((l ^ 2 - 1) * crossL y w 2) • mobNum l y := by
  have hy := S2_sq y
  rw [inner_E3] at hw
  ext i
  fin_cases i
  · simp [crossL_apply, cross_apply, mobLin_apply, mobNum_apply, mobDen_eq]
    linear_combination (2 * l * (l ^ 2 - 1) * w 1) * hy - (2 * l * (l ^ 2 - 1) * (y : E3) 1) * hw
  · simp [crossL_apply, cross_apply, mobLin_apply, mobNum_apply, mobDen_eq]
    linear_combination (-2 * l * (l ^ 2 - 1) * w 0) * hy + (2 * l * (l ^ 2 - 1) * (y : E3) 0) * hw
  · simp [crossL_apply, cross_apply, mobLin_apply, mobNum_apply, mobDen_eq]
    ring

/-- **`F(y) × dF_y(w) = dF_y(y × w)`** for `y ∈ S²`, `w ⊥ y`. -/
theorem mob_cross (hl : 0 < l) (y : S2) {w : E3} (hw : inner ℝ (y : E3) w = 0) :
    crossL (mobF l y) (fderiv ℝ (mobF l) y w) = fderiv ℝ (mobF l) y (crossL y w) := by
  have hD := (mobDen_pos hl y).ne'
  rw [fderiv_mobF_apply hD, fderiv_mobF_apply hD, mobF]
  have hNN : crossL (mobNum l y) (mobNum l y) = 0 := by
    rw [crossL_apply, cross_self]; rfl
  simp only [map_smul, map_add, FunLike.coe_smul, Pi.smul_apply,
    mob_cross_num y hw, hNN, smul_zero, add_zero]
  ext i
  simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
  field_simp
  ring

/-- **The Möbius map is holomorphic**: `j(φ y) ∘ dφ_y = dφ_y ∘ j(y)`. -/
theorem jStd_mob (hl : 0 < l) (y : S2) (v : E2) :
    jStdMap (mobS hl y) (mobD hl y v) = mobD hl y (jStdMap y v) := by
  rw [← retrD_incD (mobS hl y) (mobD hl y (jStdMap y v)), incD_mobD]
  change retrD _ (crossL _ (incD _ (mobD hl y v))) = _
  rw [incD_mobD, mobS_coe, mob_cross hl y (inner_incD y v), jStdMap]
  simp only [ContinuousLinearMap.comp_apply]
  rw [incD_retrD_of_perp y (inner_crossL_self _ _)]

/-! ## 5. Not an isometry -/

/-- **`φ_l` does not commute with the antipode** for `l ≠ 1`: `φ_l(−e₀) ≠ −φ_l(e₀)`. -/
theorem mobS_neg_ne (hl : 0 < l) (h1 : l ≠ 1) : mobS hl (-pt 0) ≠ -mobS hl (pt 0) := by
  intro h
  have h2 := congrArg (fun y : S2 => (y : E3) 2) h
  simp only [mobS_coe, coe_neg_sphere, PiLp.neg_apply, mobF, PiLp.smul_apply, mobNum_apply,
    mobDen_eq, pt, smul_eq_mul] at h2
  simp at h2
  have ha : (0 : ℝ) < l ^ 2 + 1 := by positivity
  field_simp at h2
  have hb : l ^ 2 = 1 := by nlinarith
  have : l = 1 := by nlinarith [sq_nonneg (l - 1), sq_nonneg (l + 1)]
  exact h1 this

/-- **`φ_l` is not an isometry** for `l ≠ 1`: it is not the action of any linear isometry of
`ℝ³` (those commute with the antipode, `rotS_neg`). -/
theorem mobS_ne_rotS (hl : 0 < l) (h1 : l ≠ 1) (R : E3 ≃ₗᵢ[ℝ] E3) : mobS hl ≠ rotS R := by
  intro h
  apply mobS_neg_ne hl h1
  rw [h, rotS_neg]

end GWMemoir
