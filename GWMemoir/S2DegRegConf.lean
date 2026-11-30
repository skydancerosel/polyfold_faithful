import GWMemoir.S2DegEtaProps
import GWMemoir.S2RegMain

/-!
# The standard structure in two charts and the first-order coefficients of `f_u`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102) and
Proposition 4.7 (p. 102), on `sphere3`, `Q = S²`, `J = jStd`, at a smooth centre `u`.  In each
chart of `S²` the reading of the standard structure is `b · R` with one constant `b = ±1` on the
whole chart (`s2J_rot_const`: the chart is onto `ℝ²`, which is connected).  The domain structure
is read in the chart at `z` and the target structure in the chart at `u(z)`, so in
`½ (L + J̃ L j̃)` the product `σ = b(u z) · b(z)` appears (`s2Sgn`, `σ² = 1`).  The charts of
`S²` carry no orientation convention, so `σ = -1` is not excluded, and the frozen shape is

  `C̃ ∂_s w + σ R C̃ ∂_t w`,  `J₀ = σ R` a constant complex matrix (`isCxMat_sgnRot`),

with `C̃ = Γ̃⁻¹ D₂ s2E` read at `(U x, c)` (`s2Qm_Bm_e0`, `s2_crd_Qm`).

* **`s2J_rot_const`**, `s2Sgn`, `s2Sgn_sq`, `isCxMat_sgnRot`;
* `s2Qm_zero_e0`, `s2Ct`, **`s2Qm_Bm_e0`**, `s2_crd_Qm`.

At `u = id` this is `GWMemoir.S2RegConf` (there `σ = b(z)² = 1`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology InnerProductSpace
open Set Function Filter Metric MeasureTheory
open Polyfold

noncomputable section

namespace GWMemoir

namespace S2DegLin

/-! ## 1. One sign per chart -/

/-- **In each chart of `S²` the standard structure is `b · R` with one constant `b = ±1`.** -/
theorem s2J_rot_const (z : S2) : ∃ b : ℝ, b ^ 2 = 1 ∧ ∀ w : E2, s2J jStd z w = b • s2Rot := by
  set f : E2 → ℝ := fun w => s2J jStd z w (EuclideanSpace.single 0 1) 1
  have hf : Continuous f :=
    (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).continuous.comp
      (((contDiff_s2J jStd z).continuous).clm_apply continuous_const)
  have hpt : ∀ w, s2J jStd z w = f w • s2Rot ∧ f w ^ 2 = 1 := by
    intro w
    obtain ⟨b, hb, hJ⟩ := s2J_eq_rot z w
    have hfw : f w = b := by
      simp only [f, hJ, smul_apply, s2Rot_e0]
      simp
    rw [hfw]
    exact ⟨hJ, hb⟩
  rcases isPreconnected_univ.eq_one_or_eq_neg_one_of_sq_eq hf.continuousOn
    (fun w _ => (hpt w).2) with h | h
  · exact ⟨1, one_pow 2, fun w => by rw [(hpt w).1, h (mem_univ w)]; rfl⟩
  · exact ⟨-1, by norm_num, fun w => by rw [(hpt w).1, h (mem_univ w)]; rfl⟩

/-- The sign of the chart at `z`. -/
def s2ChSgn (z : S2) : ℝ := (s2J_rot_const z).choose

lemma s2ChSgn_sq (z : S2) : s2ChSgn z ^ 2 = 1 := (s2J_rot_const z).choose_spec.1

lemma s2J_eq_chSgn (z : S2) (w : E2) : s2J jStd z w = s2ChSgn z • s2Rot :=
  (s2J_rot_const z).choose_spec.2 w

/-- **The sign `σ = b(u z) · b(z)`** of the frozen shape in the disc at `z`. -/
def s2Sgn (u : sphere3.S → S2) (z : S2) : ℝ := s2ChSgn (u z) * s2ChSgn z

lemma s2Sgn_sq (u : sphere3.S → S2) (z : S2) : s2Sgn u z ^ 2 = 1 := by
  rw [s2Sgn, mul_pow, s2ChSgn_sq, s2ChSgn_sq, one_mul]

/-- `J₀ = σ R` is a complex matrix. -/
lemma isCxMat_sgnRot (u : sphere3.S → S2) (z : S2) :
    IsCxMat fun k l => s2Sgn u z * Jc s2Rot k l :=
  isCxMat_Jc s2Rot_sq (s2Sgn_sq u z)

/-! ## 2. The first-order coefficients -/

variable {u : sphere3.S → S2}

/-- **The coefficient at `c = 0` on `e₀`**: `½ (L e₀ + σ R L e₁)`. -/
theorem s2Qm_zero_e0 (z : S2) (x : E2) (L : E2 →L[ℝ] E2) :
    s2Qm jStd u z (x, 0) L (EuclideanSpace.single 0 1) = (1 / 2 : ℝ) •
      (L (EuclideanSpace.single 0 1) + s2Sgn u z • s2Rot (L (EuclideanSpace.single 1 1))) := by
  rw [s2Qm_zero, s2J_eq_chSgn (u z), s2J_eq_chSgn z]
  simp only [smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
    s2Rot_e0, smul_smul, s2Sgn, mul_comm (s2ChSgn z)]

variable (u) in
/-- `C̃ = Γ̃⁻¹ D₂ s2E`, read at `(U x, c)` in the chart at `u(z)`. -/
def s2Ct (z : S2) (xc : E2 × E2) : E2 →L[ℝ] E2 := GWMemoir.s2Ct (u z) (s2Y u z xc)

/-- **The coefficients of `ε⁻¹ β ∂_{d'} c_l` in the block `(·, 0)`**: `½ C̃ b_l` for `d' = 0`
and `½ σ R C̃ b_l` for `d' = 1`. -/
theorem s2Qm_Bm_e0 (z : S2) {x c : E2} (h : (x, c) ∈ s2Good jStd u z) (d' : Fin 2)
    (l : Fin (Module.finrank ℝ E2)) :
    s2Qm jStd u z (x, c) (s2Bm d' l) (EuclideanSpace.single 0 1) = (1 / 2 : ℝ) •
      (if d' = 0 then s2Ct u z (x, c) (Module.finBasis ℝ E2 l)
        else s2Sgn u z • s2Rot (s2Ct u z (x, c) (Module.finBasis ℝ E2 l))) := by
  rw [← s2Qm_comp_CT z h, s2Qm_zero_e0]
  simp only [ContinuousLinearMap.comp_apply, s2Bm_single]
  fin_cases d' <;> simp [s2Ct, GWMemoir.s2Ct]

/-- The same in coordinates: `2 e_a*(…) = C̃_{al}` for `d' = 0` and `∑_j σ R_{aj} C̃_{jl}` for
`d' = 1`. -/
theorem s2_crd_Qm (z : S2) {x c : E2} (h : (x, c) ∈ s2Good jStd u z) (d' : Fin 2)
    (a l : Fin (Module.finrank ℝ E2)) :
    2 * crd a (s2Qm jStd u z (x, c) (s2Bm d' l) (EuclideanSpace.single 0 1)) =
      if d' = 0 then Jc (s2Ct u z (x, c)) a l
        else ∑ j, s2Sgn u z * Jc s2Rot a j * Jc (s2Ct u z (x, c)) j l := by
  rw [s2Qm_Bm_e0 z h, map_smul, smul_eq_mul, ← mul_assoc,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
  split_ifs
  · rfl
  · rw [map_smul, smul_eq_mul]
    change s2Sgn u z * Jc (s2Rot ∘L s2Ct u z (x, c)) a l = _
    rw [NcJData.ncJ_Jc_comp, Finset.mul_sum]
    simp only [mul_assoc]

end S2DegLin

end GWMemoir
