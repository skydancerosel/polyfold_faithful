import GWMemoir.Skeleton

/-!
# Linear algebra on `ℝ²` for the area integral

Two facts about `ℝ² = E2` used by the change of charts for `NodalSurface.chartIntegral`:

* `area_bilin_comp`: an alternating bilinear form `B` transforms by the determinant,
  `B(A e₀, A e₁) = det A · B(e₀, e₁)`.
* `area_sign_conj`: for `J² = -1`, the orientation sign `sign (J e₀)₁` read after the change
  of coordinates `A` (that is, for `A⁻¹ J A`) is `sign (det A) · sign (J e₀)₁`; and
  `(J e₀)₁ ≠ 0` (`area_J_ne`).
-/


open Set Function

noncomputable section

namespace GWMemoir

/-- The standard basis vectors of `E2`. -/
abbrev areaE (i : Fin 2) : E2 := EuclideanSpace.single i 1

lemma area_decomp (w : E2) : w = w 0 • areaE 0 + w 1 • areaE 1 := by
  ext i
  fin_cases i <;> simp [areaE]

lemma area_det (A : E2 →L[ℝ] E2) :
    A.det = A (areaE 0) 0 * A (areaE 1) 1 - A (areaE 1) 0 * A (areaE 0) 1 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, areaE]

/-- **An alternating bilinear form on `ℝ²` transforms by the determinant.** -/
lemma area_bilin_comp (B : E2 →L[ℝ] E2 →L[ℝ] ℝ) (hB : ∀ a, B a a = 0) (A : E2 →L[ℝ] E2) :
    B (A (areaE 0)) (A (areaE 1)) = A.det * B (areaE 0) (areaE 1) := by
  have hanti : B (areaE 1) (areaE 0) = - B (areaE 0) (areaE 1) := by
    have := hB (areaE 0 + areaE 1)
    simp only [map_add, ContinuousLinearMap.add_apply, hB] at this
    linarith
  rw [area_det]
  conv_lhs => rw [area_decomp (A (areaE 0)), area_decomp (A (areaE 1))]
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, hB, hanti]
  ring

/-- The entries of `J` with `J² = -1`: `a² + b c = -1` and `a + d = 0`, `c ≠ 0`. -/
lemma area_J_entries (J : E2 →L[ℝ] E2) (hJ : ∀ w, J (J w) = -w) :
    J (areaE 0) 0 ^ 2 + J (areaE 1) 0 * J (areaE 0) 1 = -1 ∧
      J (areaE 0) 0 + J (areaE 1) 1 = 0 ∧ J (areaE 0) 1 ≠ 0 := by
  have h0 := hJ (areaE 0)
  have h1 := hJ (areaE 1)
  rw [area_decomp (J (areaE 0))] at h0
  rw [area_decomp (J (areaE 1))] at h1
  simp only [map_add, map_smul] at h0 h1
  have e00 := congrArg (fun w : E2 => w 0) h0
  have e01 := congrArg (fun w : E2 => w 1) h0
  have e10 := congrArg (fun w : E2 => w 0) h1
  have e11 := congrArg (fun w : E2 => w 1) h1
  simp [areaE] at e00 e01 e10 e11
  set a := J (areaE 0) 0
  set c := J (areaE 0) 1
  set b := J (areaE 1) 0
  set d := J (areaE 1) 1
  have hc : c ≠ 0 := by
    intro hc
    rw [hc] at e00
    nlinarith [sq_nonneg a]
  refine ⟨by linear_combination e00, ?_, hc⟩
  have : c * (a + d) = 0 := by linear_combination e01
  exact (mul_eq_zero.1 this).resolve_left hc

/-- For `J² = -1` on `ℝ²`, the `e₁`-component of `J e₀` does not vanish. -/
lemma area_J_ne (J : E2 →L[ℝ] E2) (hJ : ∀ w, J (J w) = -w) : J (areaE 0) 1 ≠ 0 :=
  (area_J_entries J hJ).2.2

/-- **The orientation sign after a change of coordinates**: for `J² = -1` and `A' ∘ A = id`,
`sign (A' J A e₀)₁ = sign (det A) · sign (J e₀)₁`. -/
lemma area_sign_conj (J A A' : E2 →L[ℝ] E2) (hJ : ∀ w, J (J w) = -w) (hA : ∀ w, A' (A w) = w) :
    (SignType.sign ((A' (J (A (areaE 0)))) 1) : ℝ) =
      SignType.sign A.det * SignType.sign ((J (areaE 0)) 1) := by
  obtain ⟨hbc, had, hc⟩ := area_J_entries J hJ
  have h0 := hA (areaE 0)
  have h1 := hA (areaE 1)
  rw [area_decomp (A (areaE 0))] at h0
  rw [area_decomp (A (areaE 1))] at h1
  simp only [map_add, map_smul] at h0 h1
  have e00 := congrArg (fun w : E2 => w 0) h0
  have e01 := congrArg (fun w : E2 => w 1) h0
  have e10 := congrArg (fun w : E2 => w 0) h1
  have e11 := congrArg (fun w : E2 => w 1) h1
  simp [areaE] at e00 e01 e10 e11
  have hw : A' (J (A (areaE 0))) 1 =
      (A (areaE 0) 0 * J (areaE 0) 0 + A (areaE 0) 1 * J (areaE 1) 0) * A' (areaE 0) 1 +
        (A (areaE 0) 0 * J (areaE 0) 1 + A (areaE 0) 1 * J (areaE 1) 1) * A' (areaE 1) 1 := by
    conv_lhs => rw [area_decomp (A (areaE 0))]
    simp only [map_add, map_smul]
    conv_lhs => rw [area_decomp (J (areaE 0)), area_decomp (J (areaE 1))]
    simp only [map_add, map_smul]
    simp [areaE]
    ring
  rw [hw, area_det]
  set p := A (areaE 0) 0
  set r := A (areaE 0) 1
  set q := A (areaE 1) 0
  set t := A (areaE 1) 1
  set a := J (areaE 0) 0
  set c := J (areaE 0) 1
  set b := J (areaE 1) 0
  set d := J (areaE 1) 1
  set γ := A' (areaE 0) 1
  set δ := A' (areaE 1) 1
  set x := (p * a + r * b) * γ + (p * c + r * d) * δ
  have hd : d = -a := by linarith
  have hγ : γ * (p * t - q * r) = -r := by linear_combination t * e01 - r * e11
  have hδ : δ * (p * t - q * r) = p := by linear_combination p * e11 - q * e01
  have key : x * (p * t - q * r) = c * p ^ 2 - 2 * a * p * r - b * r ^ 2 := by
    have : x * (p * t - q * r) = (p * a + r * b) * (γ * (p * t - q * r)) +
        (p * c + r * d) * (δ * (p * t - q * r)) := by ring
    rw [this, hγ, hδ, hd]; ring
  have hpr : p ≠ 0 ∨ r ≠ 0 := by
    by_contra h
    push Not at h
    rw [h.1, h.2] at e00
    simp at e00
  have hpos : 0 < c * (c * p ^ 2 - 2 * a * p * r - b * r ^ 2) := by
    have e : c * (c * p ^ 2 - 2 * a * p * r - b * r ^ 2) = (c * p - a * r) ^ 2 + r ^ 2 := by
      linear_combination (-r ^ 2) * hbc
    rw [e]
    rcases hpr with hp | hr
    · by_cases hr : r = 0
      · rw [hr]; simp only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero]; positivity
      · positivity
    · positivity
  set D := p * t - q * r
  set Q := c * p ^ 2 - 2 * a * p * r - b * r ^ 2
  rcases lt_or_gt_of_ne hc with hc' | hc'
  · have hQ : Q < 0 := by
      by_contra h; push Not at h; have := mul_nonpos_of_nonpos_of_nonneg hc'.le h; linarith
    rcases lt_trichotomy D 0 with hD | hD | hD
    · have : 0 < x := by
        by_contra h; push Not at h; have := mul_nonneg_of_nonpos_of_nonpos h hD.le; linarith
      simp [sign_pos this, sign_neg hD, sign_neg hc']
    · rw [hD, mul_zero] at key; linarith
    · have : x < 0 := by
        by_contra h; push Not at h; have := mul_nonneg h hD.le; linarith
      simp [sign_neg this, sign_pos hD, sign_neg hc']
  · have hQ : 0 < Q := by
      by_contra h; push Not at h; have := mul_nonpos_of_nonneg_of_nonpos hc'.le h; linarith
    rcases lt_trichotomy D 0 with hD | hD | hD
    · have : x < 0 := by
        by_contra h; push Not at h; have := mul_nonpos_of_nonneg_of_nonpos h hD.le; linarith
      simp [sign_neg this, sign_neg hD, sign_pos hc']
    · rw [hD, mul_zero] at key; linarith
    · have : 0 < x := by
        by_contra h; push Not at h; have := mul_nonpos_of_nonpos_of_nonneg h hD.le; linarith
      simp [sign_pos this, sign_pos hD, sign_pos hc']

end GWMemoir
