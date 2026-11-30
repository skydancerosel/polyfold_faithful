import GWMemoir.S2DegRegMain

/-!
# A general almost complex structure in two charts: the first-order coefficients of `f_u`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102) and
Proposition 4.7 (p. 102), on `sphere3`, `Q = S²` with a smooth almost complex structure `J`, at
a smooth centre `u`.  The domain structure is the standard one, read in the chart at `z` as
`b R` (`b = s2ChSgn z = ±1`); the target structure is read in the chart at `u(z)` as the smooth
field `J̃ = s2J J (u z)` with `J̃² = -1`.  So the first-order coefficients of the block `(·, 0)`
are, with `C̃ = Γ̃⁻¹ D₂ s2E` at `(U x, c)`,

  `2 e_a*(Q (x, c)(B_{0l}) e₀) = C̃_{al}`,  `2 e_a*(Q (x, c)(B_{1l}) e₀) = b (J̃(U x) C̃)_{al}`

(`s2_crd_Qm`).  The target-chart objects `s2CtT`, `s2RegSetT` are those of `GWMemoir.S2RegCoef`
for a general `J`.

* `s2Qm_comp_CT`, `s2Qm_zero_e0`, `s2Ct`, **`s2Qm_Bm_e0`**, **`s2_crd_Qm`**;
* `s2CtT`, `contDiffOn_s2CtT`, `s2CtT_zero`, `s2RegSetT`, **`exists_s2RegSetT`**.

At `J = jStd` this is `GWMemoir.S2DegLin.S2DegRegConf` (there `J̃ = b(u z) R`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology InnerProductSpace
open Set Function Filter Metric MeasureTheory
open Polyfold

noncomputable section

namespace GWMemoir

namespace S2DegLin

namespace S2J

variable (J : AlmostComplexStructure E2 S2)

/-! ## 1. The target chart -/

section Target

variable (w : S2)

/-- `C̃ = Γ̃⁻¹ D₂ s2E` in the chart at `w`, for `J`. -/
def s2CtT (xc : E2 × E2) : E2 →L[ℝ] E2 := Ring.inverse (s2Gam J w xc) ∘L s2D2 w xc

lemma contDiffOn_s2CtT : ContDiffOn ℝ ∞ (s2CtT J w) (GWMemoir.s2Good J w) :=
  (contDiffOn_s2GamInv J w).clm_comp ((contDiffOn_s2D2 w).mono (s2Good_sub J w))

lemma s2CtT_zero (x : E2) : s2CtT J w (x, 0) = ContinuousLinearMap.id ℝ E2 := by
  simp only [s2CtT, s2Gam_zero, s2_D2_zero, s2_inverse_id, ContinuousLinearMap.id_comp]

/-- Where `C̃` is defined and `‖C̃ − 1‖ < 1/2`. -/
def s2RegSetT : Set (E2 × E2) :=
  GWMemoir.s2Good J w ∩
    (fun xc => ‖s2CtT J w xc - ContinuousLinearMap.id ℝ E2‖) ⁻¹' Iio (1 / 2)

lemma isOpen_s2RegSetT : IsOpen (s2RegSetT J w) :=
  (((contDiffOn_s2CtT J w).continuousOn.sub continuousOn_const).norm).isOpen_inter_preimage
    GWMemoir.isOpen_s2Good isOpen_Iio

lemma zero_mem_s2RegSetT (x : E2) : (x, (0 : E2)) ∈ s2RegSetT J w := by
  refine ⟨(zero_mem_s2Good2 J w x).1, ?_⟩
  rw [mem_preimage, s2CtT_zero, sub_self, norm_zero]
  norm_num

lemma exists_s2RegSetT {K : Set E2} (hK : IsCompact K) :
    ∃ e > 0, ∀ x ∈ K, ∀ c : E2, ‖c‖ ≤ e → (x, c) ∈ s2RegSetT J w := by
  have hKW : K ×ˢ ({0} : Set E2) ⊆ s2RegSetT J w := by
    rintro ⟨x, c⟩ ⟨-, hc⟩
    rw [mem_singleton_iff] at hc
    subst hc
    exact zero_mem_s2RegSetT J w x
  obtain ⟨e, he, hsub⟩ := (hK.prod isCompact_singleton).exists_cthickening_subset_open
    (isOpen_s2RegSetT J w) hKW
  refine ⟨e, he, fun x hx c hc => hsub ?_⟩
  refine mem_cthickening_of_dist_le (x, c) (x, 0) e _ ⟨hx, rfl⟩ ?_
  rw [Prod.dist_eq, dist_self, dist_zero_right]
  exact max_le he.le hc

end Target

/-! ## 2. The first-order coefficients -/

section Coef

variable {u : sphere3.S → S2}

/-- **`Q(x, c)(L) = Q(x, 0)(Γ̃⁻¹ D₂ ∘ L)`** where the transport is invertible. -/
theorem s2Qm_comp_CT (z : S2) {x c : E2} (h : (x, c) ∈ s2Good J u z) (L : E2 →L[ℝ] E2) :
    s2Qm J u z (x, 0) ((Ring.inverse (s2Gam J (u z) (s2Y u z (x, c))) ∘L
      s2D2 (u z) (s2Y u z (x, c))) ∘L L) = s2Qm J u z (x, c) L := by
  set Γ := s2Gam J (u z) (s2Y u z (x, c))
  set Jx := s2J J (u z) (s2U u z x)
  set JE := s2J J (u z) (s2E (u z) (s2Y u z (x, c)))
  have hU : IsUnit Γ := (s2Good_Y h).2
  have hc : Γ ∘L Jx = JE ∘L Γ :=
    complexPart_comp (s2J_sq J (u z) (s2U u z x))
      (s2J_sq J (u z) (s2E (u z) (s2Y u z (x, c))))
  have hc' : Ring.inverse Γ ∘L JE = Jx ∘L Ring.inverse Γ := by
    have e1 : Ring.inverse Γ * Γ = 1 := Ring.inverse_mul_cancel Γ hU
    have e2 : Γ * Ring.inverse Γ = 1 := Ring.mul_inverse_cancel Γ hU
    change Ring.inverse Γ * JE = Jx * Ring.inverse Γ
    have hc2 : Γ * Jx = JE * Γ := hc
    calc Ring.inverse Γ * JE = Ring.inverse Γ * JE * (Γ * Ring.inverse Γ) := by rw [e2, mul_one]
      _ = Ring.inverse Γ * (JE * Γ) * Ring.inverse Γ := by simp only [mul_assoc]
      _ = Ring.inverse Γ * (Γ * Jx) * Ring.inverse Γ := by rw [hc2]
      _ = Jx * Ring.inverse Γ := by rw [← mul_assoc, e1, one_mul]
  rw [s2Qm_zero]
  refine ContinuousLinearMap.ext fun w => ?_
  have e3 := congrArg (fun T : E2 →L[ℝ] E2 =>
    T (s2D2 (u z) (s2Y u z (x, c)) (L (s2J jStd z x w)))) hc'
  simp only [ContinuousLinearMap.comp_apply] at e3
  simp only [s2Qm, ContinuousLinearMap.comp_apply, smul_apply, add_apply, map_add, map_smul]
  rw [e3]

/-- **The coefficient at `c = 0` on `e₀`**: `½ (L e₀ + b J̃(U x) L e₁)`. -/
theorem s2Qm_zero_e0 (z : S2) (x : E2) (L : E2 →L[ℝ] E2) :
    s2Qm J u z (x, 0) L (EuclideanSpace.single 0 1) = (1 / 2 : ℝ) •
      (L (EuclideanSpace.single 0 1) +
        s2ChSgn z • s2J J (u z) (s2U u z x) (L (EuclideanSpace.single 1 1))) := by
  rw [s2Qm_zero, s2J_eq_chSgn z]
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_smul, s2Rot_e0]

variable (u) in
/-- `C̃ = Γ̃⁻¹ D₂ s2E`, read at `(U x, c)` in the chart at `u(z)`. -/
def s2Ct (z : S2) (xc : E2 × E2) : E2 →L[ℝ] E2 := s2CtT J (u z) (s2Y u z xc)

/-- **The coefficients of `ε⁻¹ β ∂_{d'} c_l` in the block `(·, 0)`**: `½ C̃ b_l` for `d' = 0`
and `½ b J̃(U x) C̃ b_l` for `d' = 1`. -/
theorem s2Qm_Bm_e0 (z : S2) {x c : E2} (h : (x, c) ∈ s2Good J u z) (d' : Fin 2)
    (l : Fin (Module.finrank ℝ E2)) :
    s2Qm J u z (x, c) (s2Bm d' l) (EuclideanSpace.single 0 1) = (1 / 2 : ℝ) •
      (if d' = 0 then s2Ct J u z (x, c) (Module.finBasis ℝ E2 l)
        else s2ChSgn z • s2J J (u z) (s2U u z x) (s2Ct J u z (x, c) (Module.finBasis ℝ E2 l))) := by
  rw [← s2Qm_comp_CT J z h, s2Qm_zero_e0]
  simp only [ContinuousLinearMap.comp_apply, s2Bm_single]
  fin_cases d' <;> simp [s2Ct, s2CtT]

/-- The same in coordinates: `2 e_a*(…) = C̃_{al}` for `d' = 0` and `∑_j b J̃_{aj} C̃_{jl}` for
`d' = 1`. -/
theorem s2_crd_Qm (z : S2) {x c : E2} (h : (x, c) ∈ s2Good J u z) (d' : Fin 2)
    (a l : Fin (Module.finrank ℝ E2)) :
    2 * crd a (s2Qm J u z (x, c) (s2Bm d' l) (EuclideanSpace.single 0 1)) =
      if d' = 0 then Jc (s2Ct J u z (x, c)) a l
        else ∑ j, s2ChSgn z * Jc (s2J J (u z) (s2U u z x)) a j * Jc (s2Ct J u z (x, c)) j l := by
  rw [s2Qm_Bm_e0 J z h, map_smul, smul_eq_mul, ← mul_assoc,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
  split_ifs
  · rfl
  · rw [map_smul, smul_eq_mul]
    change s2ChSgn z * Jc (s2J J (u z) (s2U u z x) ∘L s2Ct J u z (x, c)) a l = _
    rw [NcJData.ncJ_Jc_comp, Finset.mul_sum]
    simp only [mul_assoc]

end Coef

end S2J

end S2DegLin

end GWMemoir
