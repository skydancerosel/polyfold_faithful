import GWMemoir.S2JMain
import GWMemoir.LocAddMobIso

/-!
# The frame `Θ = ½ (1 − j J)` and the fibres for `J` and for `j`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118) and Theorem 4.6 (p. 101), on `sphere3`, `Q = S²` with a smooth almost complex structure
`J`, at a smooth centre `u`.  The field `Θ(y) = ½ (1 − j(y) J(y))` on `TS²` satisfies
`j Θ = Θ J` (`s2Th_comm`); where it is invertible it carries `J` to the standard structure `j`.
Read in the chart at `w` it is `Θ̃ = ½ (1 − j̃ J̃)` (`s2ThT`, `s2ThT_eq`), and

  `Θ̃⁻¹ Q_j(x, 0)(Θ̃ M) = Q_J(x, 0)(M)`  (`s2_Th_Qm`),

so the first-order part of the linearization for `J` is the one for `j` conjugated by `Θ`.

* `s2Th`, `s2ThT`, **`s2Th_comm`**, `s2ThT_comm`, **`s2ThT_eq`**, `contDiff_s2ThT`;
* `S2ThUnit J`: `Θ(y)` is invertible at every `y`; `isUnit_s2ThT`;
* **`s2_Th_Qm`**;
* `bunSmoothD_ThInv`, `bunSmoothD_Th`: `Θ⁻¹ ∘ u` and `Θ ∘ u` are smooth bundle maps;
* **`s2ThFib`**: `ξ ↦ Θ⁻¹ ∘ ξ` as an sc-isomorphism from the fibre for `j` to the fibre for `J`
  over `u`, with `s2ThFib_isFormRep`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

namespace S2DegLin

namespace S2J

/-! ## 1. The frame -/

section Th

variable (J : AlmostComplexStructure E2 S2)

/-- **`Θ(y) = ½ (1 − j(y) J(y))`.** -/
def s2Th (y : S2) : E2 →L[ℝ] E2 :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ E2 - jStd.J y ∘L J.J y)

/-- `Θ` read in the chart at `w`: `½ (1 − j̃(x) J̃(x))`. -/
def s2ThT (w : S2) (x : E2) : E2 →L[ℝ] E2 :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ E2 - s2J jStd w x ∘L s2J J w x)

/-- The algebra of `j Θ = Θ J`. -/
lemma s2_th_comm_alg {K L : E2 →L[ℝ] E2} (hK : K ∘L K = -ContinuousLinearMap.id ℝ E2)
    (hL : L ∘L L = -ContinuousLinearMap.id ℝ E2) :
    K ∘L ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ E2 - K ∘L L)) =
      ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ E2 - K ∘L L)) ∘L L := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hK' := congrArg (fun T : E2 →L[ℝ] E2 => T (L v)) hK
  have hL' := congrArg (fun T : E2 →L[ℝ] E2 => T v) hL
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.id_apply] at hK' hL'
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, map_smul, map_sub, hK', hL',
    map_neg]
  module

/-- **`j Θ = Θ J`.** -/
theorem s2Th_comm (y : S2) : jStd.J y ∘L s2Th J y = s2Th J y ∘L J.J y :=
  s2_th_comm_alg (jStd.sq y) (J.sq y)

lemma s2ThT_comm (w : S2) (x : E2) :
    s2J jStd w x ∘L s2ThT J w x = s2ThT J w x ∘L s2J J w x :=
  s2_th_comm_alg (s2J_sq jStd w x) (s2J_sq J w x)

lemma contDiff_s2ThT (w : S2) : ContDiff ℝ ∞ (s2ThT J w) :=
  (contDiff_const.sub ((contDiff_s2J jStd w).clm_comp (contDiff_s2J J w))).const_smul _

/-- **`Θ` read in the chart at `w`**: `Θ̃(ψ_w y) = T_{y → w} ∘ Θ(y) ∘ T_{w → y}`. -/
theorem s2ThT_eq {w y : S2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) w).source) :
    s2ThT J w (extChartAt 𝓘(ℝ, E2) w y) =
      tangentCoordChange 𝓘(ℝ, E2) y w y ∘L s2Th J y ∘L tangentCoordChange 𝓘(ℝ, E2) w y y := by
  have hy' : (extChartAt 𝓘(ℝ, E2) w).symm (extChartAt 𝓘(ℝ, E2) w y) = y :=
    (extChartAt 𝓘(ℝ, E2) w).left_inv hy
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [s2ThT, s2Th, s2J, qJMat, hy', ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
    map_smul, map_sub, s2_tcc_inv w y hy, s2_tcc_inv' w y hy]

variable (u : sphere3.S → S2)

/-- **`Θ` is invertible at every point** (`J(y) ≠ −j(y)` for every `y`). -/
def S2ThUnit : Prop := ∀ y : S2, IsUnit (s2Th J y)

variable {J}

lemma isUnit_s2ThT (hΘ : S2ThUnit J) {w y : S2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) w).source) :
    IsUnit (s2ThT J w (extChartAt 𝓘(ℝ, E2) w y)) := by
  rw [s2ThT_eq J hy]
  set UT := s2TccUnit w y hy
  have h1 : (UT : E2 →L[ℝ] E2) = tangentCoordChange 𝓘(ℝ, E2) y w y := rfl
  have h2 : ((UT⁻¹ : (E2 →L[ℝ] E2)ˣ) : E2 →L[ℝ] E2) = tangentCoordChange 𝓘(ℝ, E2) w y y := rfl
  rw [← h1, ← h2]
  exact (UT.isUnit.mul (hΘ y)).mul (UT⁻¹).isUnit

lemma isUnit_s2ThT_U (hΘ : S2ThUnit J) {z : S2} {x : E2} (hx : x ∈ s2UDom u z) :
    IsUnit (s2ThT J (u z) (s2U u z x)) :=
  isUnit_s2ThT hΘ hx

end Th

/-! ## 2. The first-order part -/

/-- The algebra of `s2_Th_Qm`. -/
lemma s2_th_conj_alg {T K' K M N : E2 →L[ℝ] E2} (hT : IsUnit T) (h : K' ∘L T = T ∘L K) :
    Ring.inverse T ∘L ((1 / 2 : ℝ) • (T ∘L M + K' ∘L (T ∘L M) ∘L N)) =
      (1 / 2 : ℝ) • (M + K ∘L M ∘L N) := by
  have h' : K' * T = T * K := h
  have e1 : Ring.inverse T * T = 1 := Ring.inverse_mul_cancel T hT
  have e2 : Ring.inverse T * (K' * (T * M) * N) = K * M * N := by
    calc Ring.inverse T * (K' * (T * M) * N) = Ring.inverse T * (K' * T) * M * N := by
          simp only [mul_assoc]
      _ = Ring.inverse T * T * K * M * N := by rw [h']; simp only [mul_assoc]
      _ = K * M * N := by rw [e1, one_mul]
  change Ring.inverse T * ((1 / 2 : ℝ) • (T * M + K' * (T * M) * N)) =
    (1 / 2 : ℝ) • (M + K * M * N)
  rw [mul_smul_comm, mul_add, e2, ← mul_assoc, e1, one_mul]

/-- **The first-order part for `J` is the one for `j` conjugated by `Θ`**:
`Θ̃⁻¹ Q_j(x, 0)(Θ̃ M) = Q_J(x, 0)(M)`, `Θ̃ = Θ̃(U x)`. -/
theorem s2_Th_Qm {J : AlmostComplexStructure E2 S2} {u : sphere3.S → S2} (hΘ : S2ThUnit J)
    {z : S2} {x : E2} (hx : x ∈ s2UDom u z) (M : E2 →L[ℝ] E2) :
    Ring.inverse (s2ThT J (u z) (s2U u z x)) ∘L
        s2Qm jStd u z (x, 0) (s2ThT J (u z) (s2U u z x) ∘L M) =
      s2Qm J u z (x, 0) M := by
  rw [s2Qm_zero, s2Qm_zero]
  exact s2_th_conj_alg (isUnit_s2ThT_U u hΘ hx) (s2ThT_comm J (u z) (s2U u z x))

/-! ## 3. The bundle maps `Θ⁻¹ ∘ u`, `Θ ∘ u` -/

section Bun

variable {J : AlmostComplexStructure E2 S2} {u : sphere3.S → S2}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)

/-- `Θ⁻¹ ∘ u`. -/
def s2ThI (J : AlmostComplexStructure E2 S2) (u : sphere3.S → S2) (y : sphere3.S) :
    E2 →L[ℝ] E2 :=
  Ring.inverse (s2Th J (u y))

/-- `Θ ∘ u`. -/
def s2ThU (J : AlmostComplexStructure E2 S2) (u : sphere3.S → S2) (y : sphere3.S) :
    E2 →L[ℝ] E2 :=
  s2Th J (u y)

lemma bunMat_s2ThU {c y : sphere3.S} (hy : u y ∈ (extChartAt 𝓘(ℝ, E2) (u c)).source) :
    bunMat u u (s2ThU J u) c y = s2ThT J (u c) (extChartAt 𝓘(ℝ, E2) (u c) (u y)) := by
  rw [s2ThT_eq J hy]; rfl

lemma bunMat_s2ThI (hΘ : S2ThUnit J) {c y : sphere3.S}
    (hy : u y ∈ (extChartAt 𝓘(ℝ, E2) (u c)).source) :
    bunMat u u (s2ThI J u) c y =
      Ring.inverse (s2ThT J (u c) (extChartAt 𝓘(ℝ, E2) (u c) (u y))) := by
  rw [s2ThT_eq J hy]
  set UT := s2TccUnit (u c) (u y) hy
  have h1 : (UT : E2 →L[ℝ] E2) = tangentCoordChange 𝓘(ℝ, E2) (u y) (u c) (u y) := rfl
  have h2 : ((UT⁻¹ : (E2 →L[ℝ] E2)ˣ) : E2 →L[ℝ] E2) =
      tangentCoordChange 𝓘(ℝ, E2) (u c) (u y) (u y) := rfl
  obtain ⟨T, hT⟩ := hΘ (u y)
  have e : tangentCoordChange 𝓘(ℝ, E2) (u y) (u c) (u y) ∘L s2Th J (u y) ∘L
      tangentCoordChange 𝓘(ℝ, E2) (u c) (u y) (u y) = ((UT * T * UT⁻¹ : (E2 →L[ℝ] E2)ˣ) :
        E2 →L[ℝ] E2) := by
    rw [← h1, ← h2, ← hT]; rfl
  rw [e, Ring.inverse_unit]
  change (UT : E2 →L[ℝ] E2) * (Ring.inverse (s2Th J (u y)) *
    ((UT⁻¹ : (E2 →L[ℝ] E2)ˣ) : E2 →L[ℝ] E2)) = _
  rw [← hT, Ring.inverse_unit]
  simp only [mul_inv_rev, inv_inv, Units.val_mul, mul_assoc]

set_option maxRecDepth 20000 in
include hu in
/-- The chart readings of `Θ` and `Θ⁻¹` are smooth near a point. -/
lemma contMDiffAt_bunTh (hΘ : S2ThUnit J) (c y₁ : sphere3.S)
    (hy : u y₁ ∈ (chartAt E2 (u c)).source) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 →L[ℝ] E2) ∞
      (fun y => s2ThT J (u c) (extChartAt 𝓘(ℝ, E2) (u c) (u y))) y₁ ∧
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 →L[ℝ] E2) ∞
      (fun y => Ring.inverse (s2ThT J (u c) (extChartAt 𝓘(ℝ, E2) (u c) (u y)))) y₁ := by
  have hy' : u y₁ ∈ (extChartAt 𝓘(ℝ, E2) (u c)).source := by rwa [extChartAt_source]
  have hφ : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞
      (fun y => extChartAt 𝓘(ℝ, E2) (u c) (u y)) y₁ :=
    (contMDiffAt_extChartAt' hy).comp y₁ (hu y₁)
  refine ⟨ContMDiffAt.comp (g := s2ThT J (u c)) y₁
    (contDiff_s2ThT J (u c)).contMDiff.contMDiffAt hφ, ?_⟩
  obtain ⟨T, hT⟩ := isUnit_s2ThT hΘ hy'
  have h2 : ContDiffAt ℝ ∞ Ring.inverse (s2ThT J (u c) (extChartAt 𝓘(ℝ, E2) (u c) (u y₁))) := by
    rw [← hT]; exact contDiffAt_ringInverse ℝ (n := ∞) T
  exact ContMDiffAt.comp (g := fun x => Ring.inverse (s2ThT J (u c) x)) y₁
    (h2.comp _ (contDiff_s2ThT J (u c)).contDiffAt).contMDiffAt hφ

include hu in
lemma bunSmoothD_ThU (hΘ : S2ThUnit J) : BunSmoothD u u (s2ThU J u) := by
  intro c y₁ hy _
  refine ((contMDiffAt_bunTh hu hΘ c y₁ hy).1).congr_of_eventuallyEq ?_
  filter_upwards [((chartAt E2 (u c)).open_source.preimage hu.continuous).mem_nhds hy]
    with y hy2
  exact bunMat_s2ThU (by rw [extChartAt_source]; exact hy2)

include hu in
lemma bunSmoothD_ThI (hΘ : S2ThUnit J) : BunSmoothD u u (s2ThI J u) := by
  intro c y₁ hy _
  refine ((contMDiffAt_bunTh hu hΘ c y₁ hy).2).congr_of_eventuallyEq ?_
  filter_upwards [((chartAt E2 (u c)).open_source.preimage hu.continuous).mem_nhds hy]
    with y hy2
  exact bunMat_s2ThI hΘ (by rw [extChartAt_source]; exact hy2)

lemma s2ThI_ThU (hΘ : S2ThUnit J) (y : sphere3.S) (v : E2) :
    s2ThU J u y (s2ThI J u y v) = v := s2_apply_inv (hΘ (u y)) v

lemma s2ThU_ThI (hΘ : S2ThUnit J) (y : sphere3.S) (v : E2) :
    s2ThI J u y (s2ThU J u y v) = v := s2_inv_apply (hΘ (u y)) v

/-- `Θ⁻¹` carries `j` to `J`: `J Θ⁻¹ = Θ⁻¹ j`. -/
lemma s2ThI_comm (hΘ : S2ThUnit J) (y : sphere3.S) (v : E2) :
    J.J (u y) (s2ThI J u y v) = s2ThI J u y (jStd.J (u y) v) := by
  have h := congrArg (fun T : E2 →L[ℝ] E2 => T (s2ThI J u y v)) (s2Th_comm J (u y))
  simp only [ContinuousLinearMap.comp_apply] at h
  change jStd.J (u y) (s2ThU J u y (s2ThI J u y v)) = s2ThU J u y (J.J (u y) (s2ThI J u y v))
    at h
  rw [s2ThI_ThU hΘ] at h
  rw [h, s2ThU_ThI hΘ]

lemma s2ThU_comm (y : sphere3.S) (v : E2) :
    jStd.J (u y) (s2ThU J u y v) = s2ThU J u y (J.J (u y) v) :=
  congrArg (fun T : E2 →L[ℝ] E2 => T v) (s2Th_comm J (u y))

/-- A bundle map carrying `J₁` to `J₂` carries `J₁`-anti-linear forms to `J₂`-anti-linear
forms. -/
theorem isAntiOff_bunJ {J₁ J₂ : AlmostComplexStructure E2 S2} {L : sphere3.S → E2 →L[ℝ] E2}
    (hJ : ∀ y v, J₂.J (u y) (L y v) = L y (J₁.J (u y) v)) {ξ : Form E2 sphere3}
    (h : IsAntiOff J₁ sphere3 u ξ) :
    IsAntiOff J₂ sphere3 u fun y => (L y).comp (ξ y) := fun x hx => by
  have hd := (NodalSurface.mem_antiLinearForms J₁ sphere3).1 (h x hx)
  rw [NodalSurface.mem_antiLinearForms]
  intro v
  change J₂.J (u x) (L x (ξ x v)) = -(L x (ξ x (sphere3.j.J x v)))
  rw [hJ, ← map_neg, ← hd v]

end Bun

/-! ## 4. The fibres -/

section Fib

variable {J : AlmostComplexStructure E2 S2} {u : sphere3.S → S2}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hΘ : S2ThUnit J)

/-- `ξ ↦ Θ⁻¹ ∘ ξ` on the fibre blocks. -/
abbrev s2ThFibOp : ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks A δ h0 hmono) :=
  bunFibOpD (hD := hA) hu hu (bunSmoothD_ThI hu hΘ) hA δ h0 hmono

/-- `ξ ↦ Θ ∘ ξ` on the fibre blocks. -/
abbrev s2ThFibOp' : ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks A δ h0 hmono) :=
  bunFibOpD (hD := hA) hu hu (bunSmoothD_ThU hu hΘ) hA δ h0 hmono

variable {δ h0 hmono}

lemma s2ThFibOp_isFormRep {ξ : Form E2 sphere3} {v : (fibreBlocks A δ h0 hmono) 0}
    (hv : IsFormRep ξ v) :
    IsFormRep (fun y => (s2ThI J u y).comp (ξ y)) (s2ThFibOp hu hA δ h0 hmono hΘ 0 v) :=
  bunFibOpD_isFormRep (hD := hA) hu hu (bunSmoothD_ThI hu hΘ) hA hv

lemma s2ThFibOp'_isFormRep {ξ : Form E2 sphere3} {v : (fibreBlocks A δ h0 hmono) 0}
    (hv : IsFormRep ξ v) :
    IsFormRep (fun y => (s2ThU J u y).comp (ξ y)) (s2ThFibOp' hu hA δ h0 hmono hΘ 0 v) :=
  bunFibOpD_isFormRep (hD := hA) hu hu (bunSmoothD_ThU hu hΘ) hA hv

variable (δ h0 hmono)

/-- **`ξ ↦ Θ⁻¹ ∘ ξ` is an sc-isomorphism from the fibre for `j` to the fibre for `J`.** -/
def s2ThFib : ScIso (s2FibSc jStd hu hA δ h0 hmono) (s2FibSc J hu hA δ h0 hmono) :=
  ScIso.ofInverse (formsDense_of_discsInCharts rfl sphere3_chartsOnto hu jStd A hA δ h0 hmono)
    (formsDense_of_discsInCharts rfl sphere3_chartsOnto hu J A hA δ h0 hmono)
    (s2ThFibOp hu hA δ h0 hmono hΘ) (s2ThFibOp' hu hA δ h0 hmono hΘ)
    (fun x hx => by
      rw [fibreSpace_eq_formsSub] at hx ⊢
      obtain ⟨ξ, ha, hr⟩ := hx
      exact ⟨_, isAntiOff_bunJ (s2ThI_comm hΘ) ha, s2ThFibOp_isFormRep hu hA hΘ hr⟩)
    (fun y hy => by
      rw [fibreSpace_eq_formsSub] at hy ⊢
      obtain ⟨ζ, ha, hr⟩ := hy
      exact ⟨_, isAntiOff_bunJ (fun y v => s2ThU_comm y v) ha,
        s2ThFibOp'_isFormRep hu hA hΘ hr⟩)
    (fun x hx => by
      rw [fibreSpace_eq_formsSub] at hx
      obtain ⟨ξ, -, hr⟩ := hx
      have h := s2ThFibOp'_isFormRep hu hA hΘ (s2ThFibOp_isFormRep hu hA hΘ hr)
      have e : (fun y => (s2ThU J u y).comp ((s2ThI J u y).comp (ξ y))) = ξ :=
        funext fun y => ContinuousLinearMap.ext fun v => s2ThI_ThU hΘ y _
      rw [e] at h
      exact h.unique hr)
    (fun y hy => by
      rw [fibreSpace_eq_formsSub] at hy
      obtain ⟨ζ, -, hr⟩ := hy
      have h := s2ThFibOp_isFormRep hu hA hΘ (s2ThFibOp'_isFormRep hu hA hΘ hr)
      have e : (fun y => (s2ThI J u y).comp ((s2ThU J u y).comp (ζ y))) = ζ :=
        funext fun y => ContinuousLinearMap.ext fun v => s2ThU_ThI hΘ y _
      rw [e] at h
      exact h.unique hr)

/-- **`s2ThFib` maps the representatives of `ξ` to those of `Θ⁻¹ ∘ ξ`.** -/
theorem s2ThFib_isFormRep {ξ : Form E2 sphere3} {v : (s2FibSc jStd hu hA δ h0 hmono) 0}
    (hv : IsFormRep ξ v.1) :
    IsFormRep (fun y => (s2ThI J u y).comp (ξ y)) (s2ThFib hu hA δ h0 hmono hΘ 0 v).1 :=
  s2ThFibOp_isFormRep hu hA hΘ hv

end Fib

end S2J

end S2DegLin

end GWMemoir
