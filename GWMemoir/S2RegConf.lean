import GWMemoir.S2EtaRep

/-!
# The standard structure in the charts of `S²` and the first-order coefficients of `f_u`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102) and
Proposition 4.7 (p. 102), on `sphere3`, `Q = S²`, `J = jStd`, at the centre `u = id`.  The chart
readings `s2J jStd z w` of the standard structure are skew and square to `-1`, so at every point
they are `b · R`, `b = ±1`, `R` the rotation `e₀ ↦ e₁`, `e₁ ↦ -e₀` (`s2J_eq_rot`).  Since the
domain and the target structure are the same, `b² = 1` cancels in `½ (L + J̃ L j̃)`, and the
coefficients of `ε⁻¹ β ∂_{d'} c_l` in the block `(k, 0)` of `f_u` are, with `C̃ = Γ̃⁻¹ D₂ s2E`,

  `e_k*(s2Qm (x, c) (s2Bm 0 l) e₀) = ½ C̃_{kl}`,
  `e_k*(s2Qm (x, c) (s2Bm 1 l) e₀) = ½ (R C̃)_{kl}`   (`s2Qm_Bm_e0`, `s2_crd_Qm`).

So the block equation is `C̃ ∂_s w + R C̃ ∂_t w = …`, the frozen shape `(1 + G) ∂_s w +
J₀ (1 + G) ∂_t w` with the constant complex matrix `J₀ = R` (`isCxMat_rot`).

* `s2Rot`, `s2Rot_sq`, **`s2J_eq_rot`**;
* `s2Qm_zero_e0`, `s2Ct`, **`s2Qm_Bm_e0`**, `s2_crd_Qm`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology InnerProductSpace
open Set Function Filter Metric MeasureTheory
open Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. The rotation -/

/-- The rotation `e₀ ↦ e₁`, `e₁ ↦ -e₀` of `ℝ²`. -/
def s2Rot : E2 →L[ℝ] E2 :=
  (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 1 1) -
    (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 1)

lemma s2Rot_apply (w : E2) :
    s2Rot w = w 0 • EuclideanSpace.single 1 1 - w 1 • EuclideanSpace.single 0 1 := rfl

lemma s2_vec_eq (w : E2) :
    w = w 0 • EuclideanSpace.single 0 1 + w 1 • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp

lemma s2Rot_e0 : s2Rot (EuclideanSpace.single 0 1) = EuclideanSpace.single 1 1 := by
  rw [s2Rot_apply]; ext i; fin_cases i <;> simp

lemma s2Rot_sq : s2Rot ∘L s2Rot = -ContinuousLinearMap.id ℝ E2 := by
  ext1 w
  rw [ContinuousLinearMap.comp_apply, s2Rot_apply, s2Rot_apply]
  ext i; fin_cases i <;> simp

/-- `J₀ = R` is a complex matrix. -/
lemma isCxMat_rot : IsCxMat fun k l => Jc s2Rot k l := by
  have h := isCxMat_Jc (J₀ := s2Rot) s2Rot_sq (b := 1) (by norm_num)
  simpa only [one_mul] using h

/-! ## 2. The standard structure in a chart -/

/-- **In every chart of `S²` the standard structure is `± R`.** -/
theorem s2J_eq_rot (z : S2) (w : E2) : ∃ b : ℝ, b ^ 2 = 1 ∧ s2J jStd z w = b • s2Rot := by
  obtain ⟨b, hb, he0⟩ := jMat_e0 z w
  obtain ⟨M, hM⟩ : ∃ M, M = jMat (X := sphere3) z ((extChartAt 𝓘(ℝ, E2) z).symm w) :=
    ⟨_, rfl⟩
  have eM : s2J jStd z w = M := by rw [hM]; rfl
  have sk : ∀ a c : E2, ⟪M a, c⟫_ℝ = -⟪a, M c⟫_ℝ := fun a c => by
    rw [hM]; exact jMat_skew z w a c
  replace he0 : M (EuclideanSpace.single 0 1) = b • EuclideanSpace.single 1 1 := by
    rw [hM]; exact he0
  have crd' : ∀ (i : Fin 2) (u : E2), u i = ⟪EuclideanSpace.single i 1, u⟫_ℝ := fun i u => by
    rw [EuclideanSpace.inner_single_left]; simp
  have h11 : M (EuclideanSpace.single 1 1) 1 = 0 := by
    have := sk (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)
    rw [real_inner_comm] at this
    rw [crd']; linarith
  have h10 : M (EuclideanSpace.single 1 1) 0 = -b := by
    have := sk (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)
    rw [real_inner_comm, ← crd', ← crd'] at this
    rw [this, he0]; simp
  have he1 : M (EuclideanSpace.single 1 1) = (-b) • EuclideanSpace.single 0 1 := by
    ext i; fin_cases i
    · simpa using h10
    · simpa using h11
  refine ⟨b, hb, ?_⟩
  rw [eM]
  ext1 u
  rw [s2_vec_eq u, map_add, map_smul, map_smul, he0, he1, smul_apply, s2Rot_apply]
  ext i; fin_cases i <;> simp <;> ring

/-! ## 3. The first-order coefficients -/

/-- **The coefficient at `c = 0` on `e₀`**: `½ (L e₀ + R L e₁)`. -/
theorem s2Qm_zero_e0 (z : S2) (x : E2) (L : E2 →L[ℝ] E2) :
    s2Qm jStd z (x, 0) L (EuclideanSpace.single 0 1) =
      (1 / 2 : ℝ) • (L (EuclideanSpace.single 0 1) + s2Rot (L (EuclideanSpace.single 1 1))) := by
  obtain ⟨b, hb, hJ⟩ := s2J_eq_rot z x
  rw [s2Qm_zero, hJ]
  simp only [smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, s2Rot_e0, map_smul, smul_smul, ← sq, hb, one_smul]

/-- `C̃ = Γ̃⁻¹ D₂ s2E` in the chart at `z`. -/
def s2Ct (z : S2) (xc : E2 × E2) : E2 →L[ℝ] E2 := Ring.inverse (s2Gam jStd z xc) ∘L s2D2 z xc

lemma s2Bm_single (d' d : Fin 2) (l : Fin (Module.finrank ℝ E2)) :
    s2Bm d' l (EuclideanSpace.single d 1) =
      if d' = d then Module.finBasis ℝ E2 l else 0 := by
  simp only [s2Bm, ContinuousLinearMap.smulRight_apply, EuclideanSpace.proj, PiLp.proj_apply]
  by_cases h : d' = d
  · subst h; simp
  · simp [h]

/-- **The coefficients of `ε⁻¹ β ∂_{d'} c_l` in the block `(·, 0)`**: `½ C̃ b_l` for `d' = 0`
and `½ R C̃ b_l` for `d' = 1`. -/
theorem s2Qm_Bm_e0 (z : S2) {x c : E2} (h : (x, c) ∈ s2Good jStd z) (d' : Fin 2)
    (l : Fin (Module.finrank ℝ E2)) :
    s2Qm jStd z (x, c) (s2Bm d' l) (EuclideanSpace.single 0 1) = (1 / 2 : ℝ) •
      (if d' = 0 then s2Ct z (x, c) (Module.finBasis ℝ E2 l)
        else s2Rot (s2Ct z (x, c) (Module.finBasis ℝ E2 l))) := by
  rw [← s2Qm_comp_CT z h, s2Qm_zero_e0]
  simp only [ContinuousLinearMap.comp_apply, s2Bm_single]
  fin_cases d' <;> simp [s2Ct]

/-- The same in coordinates: `2 e_a*(…) = C̃_{al}` for `d' = 0` and `∑_j R_{aj} C̃_{jl}` for
`d' = 1`. -/
theorem s2_crd_Qm (z : S2) {x c : E2} (h : (x, c) ∈ s2Good jStd z) (d' : Fin 2)
    (a l : Fin (Module.finrank ℝ E2)) :
    2 * crd a (s2Qm jStd z (x, c) (s2Bm d' l) (EuclideanSpace.single 0 1)) =
      if d' = 0 then Jc (s2Ct z (x, c)) a l
        else ∑ j, Jc s2Rot a j * Jc (s2Ct z (x, c)) j l := by
  rw [s2Qm_Bm_e0 z h, map_smul, smul_eq_mul, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    one_mul]
  split_ifs
  · rfl
  · rw [← NcJData.ncJ_Jc_comp]; rfl

end GWMemoir
