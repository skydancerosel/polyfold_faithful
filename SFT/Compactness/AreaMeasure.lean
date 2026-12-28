import SFT.Building.AreaStrip
import SFT.Building.OrderedCompactness
import SFT.Building.PeriodBound
import SFT.Compactness.SurfaceDiscs

/-!
# The `ω`-area of a building as a measure on its surface

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 5.3 (the `ω`-energy) and 10.2.1.  The `ω`-area of the parts of a curve is a measure on the surface; all levels of a building are counted.

* `formMeasure σ`: the measure of a field `σ` of alternating forms, by the partition of unity of `surfaceIntegral`.
* `formMeasure_image`: in a holomorphic chart `φ` its density is `σ(∂_s φ⁻¹, ∂_t φ⁻¹)`; `formMeasure_univ`: the total mass is `∫ σ`; points have mass zero.
* `BuildingData.areaMeasure`: the measure of `u^*ω`, for a building.
* **`BuildingData.IsCurveBuilding.areaMeasure_image`**: `ν(φ⁻¹(A)) = ∫_A ω(∂_s (u ∘ φ⁻¹), ∂_t (u ∘ φ⁻¹))` for a holomorphic chart `φ`.
* **`BuildingData.IsCurveBuilding.areaMeasure_univ_le`**: `ν(S) ≤ Λ` if the energy is at most `Λ`.
* **`exists_points_meeting_large_discs_building`**: for a building of energy at most `Λ` there are at most `K(ħ, Λ)` points, none of them special, such that every holomorphic disc which avoids the special points and has `ω`-area at least `ħ` on `D(1/2)` contains one of them.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff ENNReal
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT.Compactness

/-! ## 1. The measure of a field of forms -/

/-- The isometry of `ℝ²` and `ℂ`. -/
private def planeIso : E2 ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

private theorem planeIso_zero : planeIso (areaE 0) = 1 := by simp [planeIso, areaE]

private theorem planeIso_one : planeIso (areaE 1) = Complex.I := by simp [planeIso, areaE]

section Field

variable {m : ℕ} {X : NodalSurface m} [MeasurableSpace X.S]

variable (X) in
/-- The measure of a field `σ` of forms on a surface: the sum of the densities of `ρ_i σ` in the charts of the partition of unity `ρ`. -/
def formMeasure (σ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ) : Measure X.S :=
  ∑ i ∈ (p1na_surfaceIntegral_eq_sum X).choose_spec.choose, ((volume.restrict (extChartAt 𝓘(ℝ, E2) i).target).withDensity
    fun y => ENNReal.ofReal (X.areaDens i (fun x => (p1na_surfaceIntegral_eq_sum X).choose i x • σ x) y)).map (X.areaPt i)

variable [BorelSpace X.S] {σ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ}

theorem formMeasure_apply (σ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ) {A : Set X.S} (hA : MeasurableSet A) :
    formMeasure X σ A = ∑ i ∈ (p1na_surfaceIntegral_eq_sum X).choose_spec.choose, ∫⁻ y in X.areaPt i ⁻¹' A ∩ (extChartAt 𝓘(ℝ, E2) i).target,
      ENNReal.ofReal (X.areaDens i (fun x => (p1na_surfaceIntegral_eq_sum X).choose i x • σ x) y) := by
  rw [formMeasure, Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hTm := (isOpen_extChartAt_target (I := 𝓘(ℝ, E2)) i).measurableSet
  have hc : ContinuousOn (X.areaPt i) (extChartAt 𝓘(ℝ, E2) i).target := continuousOn_extChartAt_symm i
  rw [Measure.map_apply_of_aemeasurable ((hc.aemeasurable hTm).mono_ac (withDensity_absolutelyContinuous _ _)) hA, withDensity_apply', Measure.restrict_restrict' hTm]

/-- Points have measure zero. -/
instance (σ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ) : NullSingletonClass (formMeasure X σ) := ⟨fun x => by
  rw [formMeasure_apply σ (measurableSet_singleton x)]
  refine Finset.sum_eq_zero fun i _ => setLIntegral_measure_zero _ _ (Set.Subsingleton.measure_zero (fun y hy y' hy' => ?_) volume)
  rw [← NodalSurface.extChartAt_areaPt hy.2, ← NodalSurface.extChartAt_areaPt hy'.2, show X.areaPt i y = x from hy.1, show X.areaPt i y' = x from hy'.1]⟩

variable (halt : ∀ x a, σ x a a = 0) {N : Set X.S} (hN : N.Finite) (hpos : ∀ z ∉ N, ∀ v, 0 ≤ σ z v (X.j.J z v))
include halt hN hpos

theorem ae_areaDens_nonneg {j : X.S} {ρ : X.S → ℝ} (h0 : ∀ x, 0 ≤ ρ x) : 0 ≤ᵐ[volume.restrict (extChartAt 𝓘(ℝ, E2) j).target] X.areaDens j fun x => ρ x • σ x := by
  have h2 : ∀ᵐ y ∂(volume.restrict (extChartAt 𝓘(ℝ, E2) j).target), y ∉ (extChartAt 𝓘(ℝ, E2) j) '' N :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 ((hN.image _).measure_zero _))
  filter_upwards [h2, ae_restrict_mem (isOpen_extChartAt_target j).measurableSet] with y hy hyt
  exact areaDens_nonneg (fun x a => by simp [halt]) hyt fun v => mul_nonneg (h0 _) (hpos _ (fun h3 => hy ⟨_, h3, (extChartAt 𝓘(ℝ, E2) j).right_inv hyt⟩) v)

/-- **The total mass** is the integral of the field. -/
theorem formMeasure_univ (hint : SurfIntegrable X σ) : formMeasure X σ univ = ENNReal.ofReal (X.surfaceIntegral σ) := by
  obtain ⟨hsupp, -, hsum⟩ := (p1na_surfaceIntegral_eq_sum X).choose_spec.choose_spec
  rw [formMeasure_apply σ MeasurableSet.univ, hsum]
  have hnn := fun i => ae_areaDens_nonneg halt hN hpos (j := i) ((p1na_surfaceIntegral_eq_sum X).choose.nonneg i)
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by rw [NodalSurface.chartIntegral_eq_areaDens]; exact integral_nonneg_of_ae (hnn i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [preimage_univ, univ_inter, NodalSurface.chartIntegral_eq_areaDens, ofReal_integral_eq_lintegral_ofReal (hint i _ ((p1na_surfaceIntegral_eq_sum X).choose i).contMDiff (hsupp i)) (hnn i)]

/-- The derivative of the inverse of a chart `φ` with values in `ℂ`. -/
def dInv {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] (φ : OpenPartialHomeomorph S ℂ) (z : ℂ) : ℂ →L[ℝ] E2 := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm z

/-- **The density of a field of forms in a chart `φ`**: its value on `∂_s φ⁻¹` and `∂_t φ⁻¹`. -/
def dens {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] (σ : S → E2 →L[ℝ] E2 →L[ℝ] ℝ) (φ : OpenPartialHomeomorph S ℂ) (z : ℂ) : ℝ :=
  σ (φ.symm z) (dInv φ z 1) (dInv φ z Complex.I)

omit [MeasurableSpace X.S] [BorelSpace X.S] hN hpos in
/-- The densities in a holomorphic chart and in a chart of the atlas. -/
theorem exists_dens_change {φ : OpenPartialHomeomorph X.S ℂ} (hφ : HolChart X.j φ) {j : X.S} {y : E2} (hy : planeIso y ∈ φ.target) (hj : φ.symm (planeIso y) ∈ (extChartAt 𝓘(ℝ, E2) j).source) :
    ∃ G : E2 →L[ℝ] E2, HasFDerivAt (fun y => extChartAt 𝓘(ℝ, E2) j (φ.symm (planeIso y))) G y ∧
      |X.areaDens j σ (extChartAt 𝓘(ℝ, E2) j (φ.symm (planeIso y)))| * |G.det| = |dens σ φ (planeIso y)| := by
  set p := φ.symm (planeIso y) with hp
  have hjc : p ∈ (chartAt E2 j).source := by rwa [extChartAt_source] at hj
  have hpp : p ∈ (extChartAt 𝓘(ℝ, E2) p).source := mem_extChartAt_source p
  let K : ℂ →L[ℝ] E2 := dInv φ (planeIso y)
  let T : E2 →L[ℝ] E2 := tangentCoordChange 𝓘(ℝ, E2) j p p
  let D : E2 →L[ℝ] E2 := tangentCoordChange 𝓘(ℝ, E2) p j p
  have hTD : ∀ w, T (D w) = w := fun w => by
    change tangentCoordChange 𝓘(ℝ, E2) j p p (tangentCoordChange 𝓘(ℝ, E2) p j p w) = w
    rw [tangentCoordChange_comp ⟨⟨hpp, hj⟩, hpp⟩, tangentCoordChange_self hpp]
  have d1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm (planeIso y) := (hφ.smooth_symm _ hy).mdifferentiableAt (by simp)
  have d2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) j) p := (contMDiffAt_extChartAt' (n := ∞) hjc).mdifferentiableAt (by simp)
  have hD : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) j) p : E2 →L[ℝ] E2) = D := mfderiv_chartAt_eq_tangentCoordChange hjc
  have h1 : HasFDerivAt (fun z => extChartAt 𝓘(ℝ, E2) j (φ.symm z)) (D.comp K) (planeIso y) := by
    have h2 := (HasMFDerivAt.comp (planeIso y) d2.hasMFDerivAt d1.hasMFDerivAt).hasFDerivAt
    rw [← hD]; exact h2
  let L : E2 →L[ℝ] ℂ := planeIso.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨(D.comp K).comp L, h1.comp y L.hasFDerivAt, ?_⟩
  set G : E2 →L[ℝ] E2 := (D.comp K).comp L with hG
  have hG0 : T (G (areaE 0)) = K 1 := by
    have : G (areaE 0) = D (K (planeIso (areaE 0))) := rfl
    rw [this, hTD, planeIso_zero]
  have hG1 : T (G (areaE 1)) = K Complex.I := by
    have : G (areaE 1) = D (K (planeIso (areaE 1))) := rfl
    rw [this, hTD, planeIso_one]
  have h4 : dens σ φ (planeIso y) = G.det * σ p (T (areaE 0)) (T (areaE 1)) := by
    change σ p (K 1) (K Complex.I) = _
    rw [← hG0, ← hG1]
    exact alt_det ((σ p).bilinearComp T T) (fun a => halt _ _) G
  have hy' : extChartAt 𝓘(ℝ, E2) j p ∈ (extChartAt 𝓘(ℝ, E2) j).target := (extChartAt 𝓘(ℝ, E2) j).map_source hj
  have h5 : |X.areaSgn j (extChartAt 𝓘(ℝ, E2) j p)| = 1 := by
    rw [NodalSurface.areaSgn]
    rcases lt_or_gt_of_ne (NodalSurface.areaJ_ne (X := X) hy') with h | h
    · rw [sign_neg h]; simp
    · rw [sign_pos h]; simp
  have h6 : X.areaDens j σ (extChartAt 𝓘(ℝ, E2) j p) = X.areaSgn j (extChartAt 𝓘(ℝ, E2) j p) * σ p (T (areaE 0)) (T (areaE 1)) := by
    rw [NodalSurface.areaDens, NodalSurface.areaT, NodalSurface.areaPt_extChartAt hj]
  rw [h4, h6, abs_mul, abs_mul, h5, one_mul, mul_comm]

/-- **The measure in a holomorphic chart.** -/
theorem formMeasure_image {φ : OpenPartialHomeomorph X.S ℂ} (hφ : HolChart X.j φ) {A : Set ℂ} (hA : MeasurableSet A) (hAt : A ⊆ φ.target) (hm : AEMeasurable (dens σ φ) (volume.restrict A)) :
    formMeasure X σ (φ.symm '' A) = ∫⁻ z in A, ENNReal.ofReal |dens σ φ z| := by
  classical
  obtain ⟨hsupp, h1, -⟩ := (p1na_surfaceIntegral_eq_sum X).choose_spec.choose_spec
  set ρ := (p1na_surfaceIntegral_eq_sum X).choose with hρ
  set s := (p1na_surfaceIntegral_eq_sum X).choose_spec.choose with hs
  have hBe : φ.symm '' A = φ.source ∩ φ ⁻¹' A := φ.symm_image_eq_source_inter_preimage hAt
  have hB : MeasurableSet (φ.symm '' A) := by
    rw [← over_eq_image hAt]
    have h2 := (continuousOn_iff_continuous_domRestrict.1 φ.continuousOn).measurable hA
    have h3 := φ.open_source.measurableSet.subtype_image h2
    convert h3 using 1
    ext x
    exact ⟨fun h => ⟨⟨x, h.1⟩, h.2, rfl⟩, by rintro ⟨⟨x, h⟩, h', rfl⟩; exact ⟨h, h'⟩⟩
  rw [formMeasure_apply σ hB]
  -- one term
  have key : ∀ i ∈ s, ∫⁻ y in X.areaPt i ⁻¹' (φ.symm '' A) ∩ (extChartAt 𝓘(ℝ, E2) i).target, ENNReal.ofReal (X.areaDens i (fun x => ρ i x • σ x) y) = ∫⁻ z in A, ENNReal.ofReal (ρ i (φ.symm z) * |dens σ φ z|) := fun i _ => by
    set ψ := extChartAt 𝓘(ℝ, E2) i with hψ
    set C : Set ℂ := A ∩ φ.symm ⁻¹' ψ.source with hC
    have hCe : C = A ∩ (φ.target ∩ φ.symm ⁻¹' ψ.source) := by
      ext z; exact ⟨fun h => ⟨h.1, hAt h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    have hCm : MeasurableSet C := by
      rw [hCe]; exact hA.inter (φ.continuousOn_symm.isOpen_inter_preimage φ.open_target (isOpen_extChartAt_source i)).measurableSet
    set C' : Set E2 := planeIso ⁻¹' C with hC'
    have hCm' : MeasurableSet C' := planeIso.continuous.measurable hCm
    choose! G hG hdet using fun y (hy : y ∈ C') => exists_dens_change (σ := σ) halt hφ (j := i) (y := y) (hAt hy.1) hy.2
    set g : E2 → E2 := fun y => ψ (φ.symm (planeIso y)) with hg
    have hinj : InjOn g C' := fun y hy y' hy' he => planeIso.injective (φ.symm.injOn (hAt hy.1) (hAt hy'.1) (ψ.injOn hy.2 hy'.2 he))
    have himg : g '' C' = X.areaPt i ⁻¹' (φ.symm '' A) ∩ ψ.target := by
      ext w
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨?_, ψ.map_source hy.2⟩
        rw [mem_preimage, NodalSurface.areaPt_extChartAt hy.2]
        exact mem_image_of_mem _ hy.1
      · rintro ⟨⟨z, hz, hzw⟩, hw⟩
        have hzs : φ.symm z ∈ ψ.source := hzw ▸ ψ.map_target hw
        refine ⟨planeIso.symm z, ⟨by simpa using hz, by simpa using hzs⟩, ?_⟩
        simp only [hg, LinearIsometryEquiv.apply_symm_apply]
        rw [hzw]; exact NodalSurface.extChartAt_areaPt hw
    have hnn := ae_areaDens_nonneg halt hN hpos (j := i) (ρ.nonneg i)
    calc ∫⁻ y in X.areaPt i ⁻¹' (φ.symm '' A) ∩ ψ.target, ENNReal.ofReal (X.areaDens i (fun x => ρ i x • σ x) y)
        = ∫⁻ y in g '' C', ENNReal.ofReal |X.areaDens i (fun x => ρ i x • σ x) y| := by
          rw [himg]
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right hnn] with y hy
          rw [abs_of_nonneg hy]
      _ = ∫⁻ y in C', ENNReal.ofReal (ρ i (φ.symm (planeIso y)) * |dens σ φ (planeIso y)|) := by
          rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hCm' (fun y hy => (hG y hy).hasFDerivWithinAt) hinj]
          refine setLIntegral_congr_fun hCm' fun y hy => ?_
          have e2 : X.areaDens i (fun x => ρ i x • σ x) (g y) = ρ i (φ.symm (planeIso y)) * X.areaDens i σ (g y) := by
            simp only [NodalSurface.areaDens, hg]
            rw [NodalSurface.areaPt_extChartAt hy.2]
            simp only [_root_.smul_apply, smul_eq_mul]; ring
          change ENNReal.ofReal _ * ENNReal.ofReal _ = _
          rw [← ENNReal.ofReal_mul (abs_nonneg _), e2, abs_mul, abs_of_nonneg (ρ.nonneg i _), mul_left_comm, mul_comm |(G y).det|, hdet y hy]
      _ = ∫⁻ z in C, ENNReal.ofReal (ρ i (φ.symm z) * |dens σ φ z|) :=
          planeIso.measurePreserving.setLIntegral_comp_preimage_emb planeIso.toHomeomorph.measurableEmbedding (fun z => ENNReal.ofReal (ρ i (φ.symm z) * |dens σ φ z|)) C
      _ = _ := by
          rw [← lintegral_indicator hCm, ← lintegral_indicator hA]
          refine lintegral_congr fun z => ?_
          by_cases hz : z ∈ A
          · by_cases hz' : φ.symm z ∈ ψ.source
            · rw [indicator_of_mem hz, indicator_of_mem (show z ∈ C from ⟨hz, hz'⟩)]
            · rw [indicator_of_mem hz, indicator_of_notMem fun h2 : z ∈ C => hz' h2.2, image_eq_zero_of_notMem_tsupport fun h2 => hz' (hsupp i h2), zero_mul, ENNReal.ofReal_zero]
          · rw [indicator_of_notMem hz, indicator_of_notMem fun h2 : z ∈ C => hz h2.1]
  rw [Finset.sum_congr rfl key, ← lintegral_finsetSum' s fun i _ => ?_]
  · refine lintegral_congr fun z => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (ρ.nonneg i _) (abs_nonneg _), ← Finset.sum_mul, h1, one_mul]
  · exact ((((ρ i).contMDiff.continuous.comp_continuousOn (φ.continuousOn_symm.mono hAt)).aemeasurable hA).mul hm.abs).ennreal_ofReal

end Field

/-! ## 2. The density of the area of a map -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- **The density `ω(w_s, w_t)`** of a map `w` of the plane. -/
def planeOm (om : Form E Q 2) (w : ℂ → Q) (z : ℂ) : ℝ := om (w z) ![(mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) w z : ℂ →L[ℝ] E) (1 : ℂ), (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) w z : ℂ →L[ℝ] E) Complex.I]

/-- The density of the area is continuous where the map is smooth. -/
theorem continuousAt_planeOm [FiniteDimensional ℝ E] {om : Form E Q 2} (hom : IsSmoothForm om) {w : ℂ → Q} {z₀ : ℂ} (hw : ∀ᶠ z in 𝓝 z₀, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ w z) : ContinuousAt (planeOm om w) z₀ := by
  set q := w z₀ with hq
  have hs : ∀ᶠ z in 𝓝 z₀, w z ∈ (chartAt E q).source := hw.self_of_nhds.continuousAt.eventually ((chartAt E q).open_source.mem_nhds (mem_chart_source E q))
  let f : ℂ → E := fun z => extChartAt 𝓘(ℝ, E) q (w z)
  have hf : ∀ z, w z ∈ (chartAt E q).source → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ w z → ContDiffAt ℝ ∞ f z := fun z h1 h2 =>
    contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞) h1).comp z h2)
  have e : planeOm om w =ᶠ[𝓝 z₀] fun z => twoL E (formChart om q (f z)) (fderiv ℝ f z 1) (fderiv ℝ f z Complex.I) := by
    filter_upwards [hs, hw] with z h1 h2
    have h3 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q) (w z) (coframeAt (E := E) q (w z)) := by
      rw [← mfderiv_extChartAt_eq h1]; exact (mdifferentiableAt_extChartAt h1).hasMFDerivAt
    let W : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) w z
    have h4 : HasFDerivAt f ((coframeAt (E := E) q (w z)).comp W) z := (h3.comp z (h2.mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
    have h5 : ∀ v : ℂ, frameAt q (w z) (fderiv ℝ f z v) = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) w z : ℂ →L[ℝ] E) v := fun v => by
      have h6 := h4.fderiv
      exact (congrArg (fun T : ℂ →L[ℝ] E => frameAt q (w z) (T v)) h6).trans (frameAt_coframeAt h1 _)
    rw [twoL_apply, chartForm_two_at om h1, h5, h5]
    rfl
  refine ContinuousAt.congr ?_ e.symm
  have hf0 := hf z₀ hs.self_of_nhds hw.self_of_nhds
  have hd : ContinuousAt (fderiv ℝ f) z₀ := (hf0.fderiv_right (m := 0) (by simp)).continuousAt
  have h1 : ContinuousAt (fun z => twoL E (formChart om q (f z))) z₀ :=
    (twoL E).continuous.continuousAt.comp (ContinuousAt.comp (g := formChart om q) (hom.contDiffAt q (mem_extChartAt_target q)).continuousAt hf0.continuousAt)
  exact (h1.clm_apply (hd.clm_apply continuousAt_const)).clm_apply (hd.clm_apply continuousAt_const)

/-- The density of `u^*ω` in a chart is that of `u ∘ φ⁻¹`. -/
theorem dens_pullOm {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] {om : Form E Q 2} {u : S → Q} {φ : OpenPartialHomeomorph S ℂ} {z : ℂ} (h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm z)
    (h2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) u (φ.symm z)) : dens (pullOm om u) φ z = planeOm om (fun z => u (φ.symm z)) z := by
  have h3 := mfderiv_comp z h2 h1
  have h4 : ∀ v : ℂ, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u (φ.symm z) : E2 →L[ℝ] E) (dInv φ z v) = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun z => u (φ.symm z)) z : ℂ →L[ℝ] E) v := fun v => (congrArg (fun T : ℂ →L[ℝ] E => T v) h3).symm
  exact ((pullOm_apply _ _).trans (twoL_apply _ _ _)).trans (congrArg₂ (fun x y : E => om (u (φ.symm z)) ![x, y]) (h4 1) (h4 Complex.I))

/-- The derivative of the inverse of a holomorphic chart is complex linear. -/
theorem dInv_I {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold 𝓘(ℝ, E2) ∞ S] {k : AlmostComplexStructure E2 S} {φ : OpenPartialHomeomorph S ℂ} (hφ : HolChart k φ) {z : ℂ} (hz : z ∈ φ.target) :
    dInv φ z Complex.I = k.J (φ.symm z) (dInv φ z 1) := by
  have h1 := hφ.dci_I (φ.map_target hz) 1
  have e : dci φ (φ.symm z) = dInv φ z := by change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm (φ (φ.symm z)) = _; rw [φ.right_inv hz]; rfl
  rwa [mul_one, e] at h1

/-! ## 3. Buildings -/

variable [FiniteDimensional ℝ E] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-- **The `λ`-energy density is not negative** on complex lines, [BEHWZ], Lemma 5.4. -/
theorem lamDens_nonneg {X : NodedSurface} {φ : ℝ → ℝ} (hφ : ∀ s, 0 ≤ φ s) {a : X.S → ℝ} {u : X.S → Q} {y : X.S} {v : E2} (h : X.tmap a u y (X.j.J y v) = J.Jtilde (u y) (X.tmap a u y v)) :
    0 ≤ lamDens H.lam φ a u y v (X.j.J y v) := by
  rw [J.Jtilde_apply] at h
  have h1 : dReal a y (X.j.J y v) = -pullLam H.lam u y v := by
    refine (congrArg Prod.fst h).trans (congrArg Neg.neg ?_)
    exact (oneL_apply (H.lam (u y)) _).symm
  have h2 : pullLam H.lam u y (X.j.J y v) = dReal a y v := by
    have h3 : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y : E2 →L[ℝ] E) (X.j.J y v) = X.d a y v • H.reeb (u y) + J.J (u y) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y : E2 →L[ℝ] E) v) := congrArg Prod.snd h
    have h4 : oneL E (H.lam (u y)) (H.reeb (u y)) = 1 := (oneL_apply _ _).trans (H.lam_reeb _)
    have h5 : ∀ w, oneL E (H.lam (u y)) (J.J (u y) w) = 0 := fun w => J.mem_xi (u y) w
    refine (congrArg (oneL E (H.lam (u y))) h3).trans ?_
    rw [map_add, map_smul, h4, smul_eq_mul, mul_one]
    exact (congrArg (X.d a y v + ·) (h5 _)).trans (add_zero _)
  rw [lamDens_apply, h1, h2]
  exact mul_nonneg (hφ _) (by nlinarith [sq_nonneg (dReal a y v), sq_nonneg (pullLam H.lam u y v)])

/-- There are densities as in 5.3. -/
theorem exists_isEnergyDensity : ∃ φ, IsEnergyDensity φ := by
  let f : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  exact ⟨f.normed volume, f.contDiff_normed, f.hasCompactSupport_normed, fun s => f.nonneg_normed s, f.integral_normed⟩

end SFT.Compactness

namespace SFT.BuildingData

open SFT.Compactness

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {X : NodedSurface} [MeasurableSpace X.S]

instance [Nonempty X.S] : MeasurableSpace X.conn.S := inferInstanceAs (MeasurableSpace X.S)

instance [Nonempty X.S] [BorelSpace X.S] : BorelSpace X.conn.S := inferInstanceAs (BorelSpace X.S)

open Classical in
/-- **The `ω`-area as a measure**: the measure of `u^*ω` on the surface of a building, over all levels. -/
def areaMeasure (B : BuildingData H X) : Measure X.S := if _ : Nonempty X.S then formMeasure (X := X.conn) (pullOm H.om B.u) else 0

variable {B : BuildingData H X}

theorem areaMeasure_apply (h : Nonempty X.S) (A : Set X.S) : B.areaMeasure A = formMeasure (X := X.conn) (pullOm H.om B.u) A := by
  unfold areaMeasure
  exact congrArg (fun μ : Measure X.S => μ A) (dif_pos h)

variable [BorelSpace X.S]

instance : NullSingletonClass B.areaMeasure := ⟨fun x => by
  have h : Nonempty X.S := ⟨x⟩
  exact (areaMeasure_apply h _).trans (measure_singleton (μ := formMeasure (X := X.conn) (pullOm H.om B.u)) x)⟩

variable [T2Space Q] [CompactSpace Q] {J : H.CompatibleJ} (h : B.IsCurveBuilding J)
include h

/-- **The area measure in a holomorphic chart**: `ν(φ⁻¹(A)) = ∫_A ω(∂_s (u ∘ φ⁻¹), ∂_t (u ∘ φ⁻¹))`. -/
theorem IsCurveBuilding.areaMeasure_image {φ : OpenPartialHomeomorph X.S ℂ} (hφ : HolChart X.j φ) {A : Set ℂ} (hA : MeasurableSet A) (hAt : A ⊆ φ.target) :
    B.areaMeasure (φ.symm '' A) = ∫⁻ z in A, ENNReal.ofReal (planeOm H.om (fun z => B.u (φ.symm z)) z) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp
  have hne : Nonempty X.S := ⟨φ.symm z₀⟩
  -- the points over the punctures
  set N : Set ℂ := φ '' (B.punct ∩ φ.source) with hN
  have hNf : N.Finite := (h.finite_punct.subset inter_subset_left).image _
  have hoff : ∀ z ∈ φ.target, z ∉ N → φ.symm z ∉ B.punct := fun z hz hzN h1 => hzN ⟨φ.symm z, ⟨h1, φ.map_target hz⟩, φ.right_inv hz⟩
  have hd : ∀ z ∈ φ.target, z ∉ N → dens (pullOm H.om B.u) φ z = planeOm H.om (fun z => B.u (φ.symm z)) z := fun z hz hzN =>
    dens_pullOm ((hφ.smooth_symm z hz).mdifferentiableAt (by simp)) ((h.smooth_u _ (hoff z hz hzN)).mdifferentiableAt (by simp))
  have hO : IsOpen (φ.target \ N) := φ.open_target.sdiff hNf.isClosed
  have hc : ContinuousOn (planeOm H.om fun z => B.u (φ.symm z)) (φ.target \ N) := fun z hz => by
    refine (continuousAt_planeOm H.smooth_om ?_).continuousWithinAt
    filter_upwards [hO.mem_nhds hz] with z' hz'
    exact (h.smooth_u _ (hoff z' hz'.1 hz'.2)).comp z' (hφ.smooth_symm z' hz'.1)
  have hae : ∀ᵐ z ∂(volume.restrict A), z ∈ φ.target \ N := by
    filter_upwards [ae_restrict_mem hA, ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (hNf.measure_zero volume))] with z h1 h2 using ⟨hAt h1, h2⟩
  have hde : dens (pullOm H.om B.u) φ =ᵐ[volume.restrict A] planeOm H.om fun z => B.u (φ.symm z) := by
    filter_upwards [hae] with z hz using hd z hz.1 hz.2
  have hm : AEMeasurable (dens (pullOm H.om B.u) φ) (volume.restrict A) := by
    refine AEMeasurable.congr ?_ hde.symm
    refine (hc.aemeasurable (μ := volume) hO.measurableSet).mono_measure ?_
    rw [← Measure.restrict_eq_self_of_ae_mem hae, Measure.restrict_restrict hO.measurableSet]
    exact Measure.restrict_mono_set _ inter_subset_left
  have hpos : ∀ z ∉ B.punct, ∀ v, 0 ≤ pullOm H.om B.u z v (X.j.J z v) := fun z hz v => om_nonneg_of_hol (h.hol z hz v)
  refine (areaMeasure_apply hne _).trans ?_
  refine (formMeasure_image (X := X.conn) (σ := pullOm H.om B.u) (fun _ a => pullOm_self a) h.finite_punct hpos hφ hA hAt hm).trans (lintegral_congr_ae ?_)
  filter_upwards [hae, hde] with z hz h1
  have h2 : 0 ≤ dens (pullOm H.om B.u) φ z := by
    have h3 := hpos _ (hoff z hz.1 hz.2) (dInv φ z 1)
    rwa [← dInv_I hφ hz.1] at h3
  exact congrArg ENNReal.ofReal ((abs_of_nonneg h2).trans h1)

/-- **The total mass is the `ω`-area** of the building. -/
theorem IsCurveBuilding.areaMeasure_univ (hn : 2 ≤ n) (hH : H.IsNondegenerate) : B.areaMeasure univ = ENNReal.ofReal (X.surfaceIntegral (pullOm H.om B.u)) := by
  by_cases hne : Nonempty X.S
  · obtain ⟨δ⟩ := exists_weightSequence J hH
    refine (areaMeasure_apply hne _).trans ?_
    exact formMeasure_univ (X := X.conn) (fun _ a => pullOm_self a) h.finite_punct (fun z hz v => om_nonneg_of_hol (h.hol z hz v)) ((h.isEndMap hn δ).integrable le_rfl hne)
  · have he := not_nonempty_iff.1 hne
    rw [NodedSurface.surfaceIntegral_of_isEmpty he, univ_eq_empty_iff.2 he, measure_empty, ENNReal.ofReal_zero]

omit [MeasurableSpace X.S] [BorelSpace X.S] in
/-- The `ω`-area is at most the energy. -/
theorem IsCurveBuilding.surfaceIntegral_le_of_energyLE {Λ : ℝ} (hΛ : B.EnergyLE Λ) : X.surfaceIntegral (pullOm H.om B.u) ≤ Λ := by
  obtain ⟨φ, hφ⟩ := exists_isEnergyDensity
  have h1 := hΛ 0 (Nat.zero_le _) φ hφ
  by_cases hne : Nonempty X.S
  · have e1 : ∀ (x : X.S) (a : E2), ({x | B.floor x = 0}.indicator (lamDens H.lam φ B.a B.u)) x a a = 0 := fun x a => by
      by_cases hx : x ∈ {x | B.floor x = 0}
      · rw [indicator_of_mem hx, lamDens_apply]; ring
      · rw [indicator_of_notMem hx]; rfl
    have e2 : ∀ z ∉ B.punct, ∀ v : E2, 0 ≤ ({x | B.floor x = 0}.indicator (lamDens H.lam φ B.a B.u)) z v (X.j.J z v) := fun z hz v => by
      by_cases hx : z ∈ {x | B.floor x = 0}
      · rw [indicator_of_mem hx]; exact lamDens_nonneg hφ.nonneg (h.hol z hz v)
      · rw [indicator_of_notMem hx]; exact le_rfl
    have h2 : 0 ≤ X.surfaceIntegral ({x | B.floor x = 0}.indicator (lamDens H.lam φ B.a B.u)) :=
      surfaceIntegral_nonneg (X := X.conn) (N := B.punct) e1 h.finite_punct e2
    linarith
  · have he := not_nonempty_iff.1 hne
    rw [NodedSurface.surfaceIntegral_of_isEmpty he, NodedSurface.surfaceIntegral_of_isEmpty he] at h1
    rw [NodedSurface.surfaceIntegral_of_isEmpty he]; linarith

/-- **The total mass is at most the energy.** -/
theorem IsCurveBuilding.areaMeasure_univ_le (hn : 2 ≤ n) (hH : H.IsNondegenerate) {Λ : ℝ} (hΛ : B.EnergyLE Λ) : B.areaMeasure univ ≤ ENNReal.ofReal Λ := by
  rw [h.areaMeasure_univ hn hH]
  exact ENNReal.ofReal_le_ofReal (h.surfaceIntegral_le_of_energyLE hΛ)

end SFT.BuildingData

namespace SFT.Compactness

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n}

/-- **Finitely many points which meet all discs of large area in a building.**  For `ħ > 0` and `Λ` there is `K` such that in each holomorphic building of energy at most `Λ`, of any height, there are at most `K` points, none of them special, with the property: every
holomorphic disc `φ⁻¹ : 𝔻 → S` which avoids the special points and these points has `ω`-area less than `ħ` on `D(1/2)`.  The condition `2 ≤ n` excludes only `dim Q = 1`; it is used for the convergence of the integral of `u^*ω` at the punctures. -/
theorem exists_points_meeting_large_discs_building (hn : 2 ≤ n) (hH : H.IsNondegenerate) {ħ : ℝ} (hħ : 0 < ħ) (Λ : ℝ) : ∃ K : ℕ, ∀ (J : H.CompatibleJ) (X : NodedSurface) (B : BuildingData H X), B.IsCurveBuilding J → B.EnergyLE Λ →
    ∃ T : Finset X.S, T.card ≤ K ∧ (∀ x ∈ T, x ∉ B.special) ∧ ∀ φ : OpenPartialHomeomorph X.S ℂ, HolChart X.j φ → ball 0 1 ⊆ φ.target → (∀ z ∈ ball (0 : ℂ) 1, φ.symm z ∉ B.special ∧ φ.symm z ∉ T) →
      ∫⁻ z in ball 0 (1 / 2), ENNReal.ofReal (planeOm H.om (fun z => B.u (φ.symm z)) z) < ENNReal.ofReal ħ := by
  obtain ⟨K, hK⟩ := exists_points_meeting_large_holDiscs hħ Λ
  refine ⟨K, fun J X B hB hΛ => ?_⟩
  let _ : MeasurableSpace X.S := borel X.S
  have _ : BorelSpace X.S := ⟨rfl⟩
  obtain ⟨T, hT, hTs, h⟩ := hK X B.areaMeasure (hB.areaMeasure_univ_le hn hH hΛ) B.special
  refine ⟨T, hT, hTs, fun φ hφ ht hav => ?_⟩
  rw [← hB.areaMeasure_image hφ measurableSet_ball ((ball_subset_ball (by norm_num)).trans ht)]
  by_contra hcon
  obtain ⟨x, hx, z, hz, rfl⟩ := h φ hφ ht (by rintro x hx ⟨z, hz, rfl⟩; exact (hav z hz).1 hx) (not_lt.1 hcon)
  exact (hav z hz).2 hx

end SFT.Compactness
