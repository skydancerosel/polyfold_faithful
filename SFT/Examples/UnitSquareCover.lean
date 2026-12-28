import Mathlib

/-!
# Sets whose translates cover the unit square

* **`SFT.UnitSquare.one_le_tsum`**: if the translates by `ℤ[i]` of countably many subsets of `ℂ` cover the unit square, then the sum of their areas is `≥ 1`. The sets do not have to be measurable.
* `SFT.UnitSquare.det_eq`: the determinant of a real linear map of `ℂ`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace SFT.UnitSquare

/-- The squares with corners in `ℤ[i]`. -/
def sq (m : ℤ × ℤ) : Set ℂ := {z | ⌊z.re⌋ = m.1 ∧ ⌊z.im⌋ = m.2}

/-- The squares are measurable. -/
theorem measurableSet_sq (m : ℤ × ℤ) : MeasurableSet (sq m) :=
  ((Int.measurable_floor.comp Complex.measurable_re) (measurableSet_singleton m.1)).inter ((Int.measurable_floor.comp Complex.measurable_im) (measurableSet_singleton m.2))

/-- The unit square has area `1`. -/
theorem volume_sq : volume (sq 0) = 1 := by
  have h1 : sq 0 = Complex.measurableEquivRealProd ⁻¹' (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) := by
    ext z
    simp [sq, Int.floor_eq_zero_iff, Complex.measurableEquivRealProd]
  rw [h1, Complex.volume_preserving_equiv_real_prod.measure_preimage (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod]
  simp

/-- **Sets whose translates by `ℤ[i]` cover the unit square** have together an area `≥ 1`. -/
theorem one_le_tsum {ι : Type*} [Countable ι] (E : ι → Set ℂ) (h : ∀ w ∈ sq 0, ∃ i, ∃ m : ℤ × ℤ, w + (m.1 + m.2 * Complex.I) ∈ E i) : 1 ≤ ∑' i, volume (E i) := by
  have h1 : ∀ i, volume {w ∈ sq 0 | ∃ m : ℤ × ℤ, w + (m.1 + m.2 * Complex.I) ∈ E i} ≤ volume (E i) := fun i => by
    have h2 : {w ∈ sq 0 | ∃ m : ℤ × ℤ, w + (m.1 + m.2 * Complex.I) ∈ E i} ⊆ ⋃ m : ℤ × ℤ, (fun w => w + (m.1 + m.2 * Complex.I)) ⁻¹' (sq m ∩ E i) := by
      rintro w ⟨⟨h3, h3'⟩, m, h4⟩
      refine mem_iUnion.2 ⟨m, ⟨?_, ?_⟩, h4⟩
      · simpa using h3
      · simpa using h3'
    have hd : Pairwise (Function.onFun Disjoint sq) := fun m m' hm => Set.disjoint_left.2 fun z h1 h2 => hm (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
    calc _ ≤ ∑' m : ℤ × ℤ, volume ((fun w : ℂ => w + (m.1 + m.2 * Complex.I)) ⁻¹' (sq m ∩ E i)) := (measure_mono h2).trans (measure_iUnion_le _)
      _ = ∑' m : ℤ × ℤ, volume.restrict (E i) (sq m) := tsum_congr fun m => by rw [measure_preimage_add_right, Measure.restrict_apply (measurableSet_sq m)]
      _ = volume.restrict (E i) (⋃ m, sq m) := (measure_iUnion hd measurableSet_sq).symm
      _ ≤ volume (E i) := (measure_mono (subset_univ _)).trans (by rw [Measure.restrict_apply_univ])
  calc (1 : ℝ≥0∞) = volume (sq 0) := volume_sq.symm
    _ ≤ volume (⋃ i, {w ∈ sq 0 | ∃ m : ℤ × ℤ, w + (m.1 + m.2 * Complex.I) ∈ E i}) := measure_mono fun w hw => mem_iUnion.2 ((h w hw).imp fun i hi => ⟨hw, hi⟩)
    _ ≤ _ := (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum h1)

/-- The determinant of a real linear map of `ℂ`. -/
theorem det_eq (M : ℂ →L[ℝ] ℂ) : M.det = (M 1).re * (M Complex.I).im - (M Complex.I).re * (M 1).im := by
  change LinearMap.det (M : ℂ →ₗ[ℝ] ℂ) = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

end SFT.UnitSquare
