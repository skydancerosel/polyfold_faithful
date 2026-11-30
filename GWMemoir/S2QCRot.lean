import GWMemoir.S2JPullIdx
import GWMemoir.S2GenRot

/-!
# Rotations of `S²` taking any point to any other, and `ρ^* j = j`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4 (pp. 101–104), for
`sphere3` and `Q = S²` with `jStd`.  The rotations of `ℝ³` act transitively on `S²`, and a
rotation `ρ` pulls `jStd` back to itself.

* `rotZ c s`, `rotX c s` (`c² + s² = 1`): the rotations in the planes of the first two and of the
  last two coordinates, `isRot_rotZ`, `isRot_rotX`, `IsRot.trans`;
* **`exists_rot_to_pt0`**, **`exists_rot_to`**: for all `p, q ∈ S²` a rotation `ρ` with
  `ρ p = q`;
* `rotDiffeo R`: `ρ` as a diffeomorphism of `S²`; **`pullJ_rot`**: `ρ^* jStd = jStd`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

namespace S2QC

/-! ## 1. Plane rotations -/

/-- The linear map `(x, y, z) ↦ (c x − s y, s x + c y, z)`. -/
def rotZL (c s : ℝ) : E3 →ₗ[ℝ] E3 where
  toFun v := WithLp.toLp 2 ![c * v 0 - s * v 1, s * v 0 + c * v 1, v 2]
  map_add' v w := by ext i; fin_cases i <;> simp <;> ring
  map_smul' t v := by ext i; fin_cases i <;> simp <;> ring

/-- The linear map `(x, y, z) ↦ (x, c y − s z, s y + c z)`. -/
def rotXL (c s : ℝ) : E3 →ₗ[ℝ] E3 where
  toFun v := WithLp.toLp 2 ![v 0, c * v 1 - s * v 2, s * v 1 + c * v 2]
  map_add' v w := by ext i; fin_cases i <;> simp <;> ring
  map_smul' t v := by ext i; fin_cases i <;> simp <;> ring

lemma rotZL_apply (c s : ℝ) (v : E3) :
    rotZL c s v = WithLp.toLp 2 ![c * v 0 - s * v 1, s * v 0 + c * v 1, v 2] := rfl

lemma rotXL_apply (c s : ℝ) (v : E3) :
    rotXL c s v = WithLp.toLp 2 ![v 0, c * v 1 - s * v 2, s * v 1 + c * v 2] := rfl

lemma norm_sq_E3 (v : E3) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

lemma norm_eq_of_sq {v w : E3} (h : ‖v‖ ^ 2 = ‖w‖ ^ 2) : ‖v‖ = ‖w‖ := by
  have := norm_nonneg v; have := norm_nonneg w; nlinarith [sq_nonneg (‖v‖ - ‖w‖),
    sq_nonneg (‖v‖ + ‖w‖)]

variable {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1)

include h in
lemma norm_rotZL (v : E3) : ‖rotZL c s v‖ = ‖v‖ := by
  refine norm_eq_of_sq ?_
  rw [norm_sq_E3, norm_sq_E3, rotZL_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  linear_combination (v 0 ^ 2 + v 1 ^ 2) * h

include h in
lemma norm_rotXL (v : E3) : ‖rotXL c s v‖ = ‖v‖ := by
  refine norm_eq_of_sq ?_
  rw [norm_sq_E3, norm_sq_E3, rotXL_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  linear_combination (v 1 ^ 2 + v 2 ^ 2) * h

/-- The rotation in the plane of the first two coordinates. -/
def rotZ : E3 ≃ₗᵢ[ℝ] E3 :=
  LinearIsometry.toLinearIsometryEquiv ⟨rotZL c s, norm_rotZL h⟩ rfl

/-- The rotation in the plane of the last two coordinates. -/
def rotX : E3 ≃ₗᵢ[ℝ] E3 :=
  LinearIsometry.toLinearIsometryEquiv ⟨rotXL c s, norm_rotXL h⟩ rfl

lemma rotZ_apply (v : E3) : rotZ h v = rotZL c s v := rfl

lemma rotX_apply (v : E3) : rotX h v = rotXL c s v := rfl

theorem isRot_rotZ : IsRot (rotZ h) := fun a b => by
  ext i
  fin_cases i <;> simp [rotZ_apply, rotZL_apply, crossL_apply, cross_apply]
  · ring
  · ring
  · linear_combination (a 1 * b 0 - a 0 * b 1) * h

theorem isRot_rotX : IsRot (rotX h) := fun a b => by
  ext i
  fin_cases i <;> simp [rotX_apply, rotXL_apply, crossL_apply, cross_apply]
  · linear_combination (-(a 1 * b 2) + a 2 * b 1) * h
  · ring
  · ring

omit h

theorem IsRot.trans {R₁ R₂ : E3 ≃ₗᵢ[ℝ] E3} (h₁ : IsRot R₁) (h₂ : IsRot R₂) :
    IsRot (R₁.trans R₂) := fun a b => by
  simp only [LinearIsometryEquiv.trans_apply]
  rw [h₁, h₂]

lemma rotS_trans (R₁ R₂ : E3 ≃ₗᵢ[ℝ] E3) (y : S2) :
    rotS (R₁.trans R₂) y = rotS R₂ (rotS R₁ y) := rfl

/-! ## 2. Transitivity -/

lemma S2_sq (p : S2) : (p : E3) 0 ^ 2 + (p : E3) 1 ^ 2 + (p : E3) 2 ^ 2 = 1 := by
  rw [← norm_sq_E3, norm_eq_of_mem_sphere p, one_pow]

/-- **Every point of `S²` is taken to `e₀` by a rotation.** -/
theorem exists_rot_to_pt0 (p : S2) : ∃ R : E3 ≃ₗᵢ[ℝ] E3, IsRot R ∧ rotS R p = pt 0 := by
  set x := (p : E3) 0
  set y := (p : E3) 1
  set z := (p : E3) 2
  have hp : x ^ 2 + y ^ 2 + z ^ 2 = 1 := S2_sq p
  set r := Real.sqrt (y ^ 2 + z ^ 2)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = y ^ 2 + z ^ 2 := Real.sq_sqrt (by positivity)
  obtain ⟨c, s, hcs, h1, h2⟩ : ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ c * y - s * z = r ∧
      s * y + c * z = 0 := by
    by_cases h : r = 0
    · have hy : y = 0 := by nlinarith [sq_nonneg y, sq_nonneg z]
      have hz : z = 0 := by nlinarith [sq_nonneg y, sq_nonneg z]
      exact ⟨1, 0, by norm_num, by rw [hy, hz, h]; ring, by rw [hy, hz]; ring⟩
    · refine ⟨y / r, -z / r, ?_, ?_, ?_⟩
      · field_simp; linarith
      · field_simp; linarith
      · field_simp; ring
  have hxr : x ^ 2 + (-r) ^ 2 = 1 := by nlinarith
  refine ⟨(rotX hcs).trans (rotZ hxr), IsRot.trans (isRot_rotX hcs) (isRot_rotZ hxr), ?_⟩
  apply Subtype.ext
  rw [rotS_trans]
  change rotZ hxr (rotX hcs (p : E3)) = EuclideanSpace.single 0 1
  ext i
  fin_cases i <;> simp [rotZ_apply, rotZL_apply, rotX_apply, rotXL_apply]
  · change x * x + r * (c * y - s * z) = 1
    rw [h1]; nlinarith
  · change -(r * x) + x * (c * y - s * z) = 0
    rw [h1]; ring
  · exact h2

/-- **The rotations act transitively on `S²`.** -/
theorem exists_rot_to (p q : S2) : ∃ R : E3 ≃ₗᵢ[ℝ] E3, IsRot R ∧ rotS R p = q := by
  obtain ⟨R₁, h₁, e₁⟩ := exists_rot_to_pt0 p
  obtain ⟨R₂, h₂, e₂⟩ := exists_rot_to_pt0 q
  refine ⟨R₁.trans R₂.symm, IsRot.trans h₁ (IsRot.symm h₂), ?_⟩
  rw [rotS_trans, e₁, ← e₂, rotS_symm_rotS]

/-! ## 3. The pull-back of `jStd` -/

/-- `ρ` as a diffeomorphism of `S²`. -/
def rotDiffeo (R : E3 ≃ₗᵢ[ℝ] E3) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ where
  toFun := rotS R
  invFun := rotS R.symm
  left_inv := rotS_symm_rotS R
  right_inv := rotS_rotS_symm R
  contMDiff_toFun := contMDiff_rotS R
  contMDiff_invFun := contMDiff_rotS R.symm

lemma acs_ext {J₁ J₂ : AlmostComplexStructure E2 S2} (h : J₁.J = J₂.J) : J₁ = J₂ := by
  cases J₁; cases J₂; cases h; rfl

/-- **A rotation pulls `jStd` back to itself.** -/
theorem pullJ_rot {R : E3 ≃ₗᵢ[ℝ] E3} (hR : IsRot R) : nodeKT_pullJ (rotDiffeo R) jStd = jStd := by
  refine acs_ext (funext fun y => ContinuousLinearMap.ext fun v => ?_)
  rw [nodeKT_pullJ_apply]
  change rotD R.symm (rotS R y) (jStdMap (rotS R y) (rotD R y v)) = jStdMap y v
  rw [jStd_rot hR, rotD_symm_rotD]

end S2QC

end GWMemoir
