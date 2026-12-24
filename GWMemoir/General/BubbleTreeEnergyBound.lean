import GWMemoir.General.BubbleTreeEnergy

/-!
# The energy in a holomorphic chart is at most the area

Memoir Section 4.1, Proposition 4.9.  For a `J`-holomorphic map `u : S → Q` on a closed surface and a
holomorphic chart `φ` of `S` the energy of `u ∘ φ⁻¹` is at most `∫_S u*ω`, which depends on the class of `u` only.
Hence `J`-holomorphic stable maps of a fixed class `A` have energy at most `ω(A)` in every holomorphic chart;
this is the energy bound in `IsHolSeq`.

## Main results

* `abs_areaDens_mul_det`: the density of `u*ω` under the change from an atlas chart to a holomorphic chart.
* **`IsJHolMap.energy_chart_le`**: the energy in a holomorphic chart is at most `∫_S u*ω`.
* **`isHolSeq_of_represents`**: `J`-holomorphic stable maps of a fixed class `A` form an `IsHolSeq` with the bound
  `ω(A)`.
* **`exists_geometricConvergence_of_represents`**: compactness for stable maps of a fixed class `A`, on domains
  glued from a fixed nodal surface with stable components.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold Topology ContDiff ENNReal
open Set Filter MeasureTheory Metric Function

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q} {m : ℕ} {X : NodalSurface m}
  {V : X.S → Q}

/-! ## 1. The plane -/

/-- The isometry of `ℝ²` and `ℂ`. -/
private def planeIso : E2 ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

private lemma measurePreserving_planeIso : MeasurePreserving planeIso :=
  planeIso.measurePreserving

private lemma planeIso_symm (w : ℂ) : planeIso.symm w = w.re • areaE 0 + w.im • areaE 1 := by
  ext i
  fin_cases i <;> simp [planeIso, areaE, Complex.orthonormalBasisOneI]

private lemma det_complex (G : ℂ →L[ℝ] ℂ) :
    G.det = (G 1).re * (G Complex.I).im - (G 1).im * (G Complex.I).re := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]
  ring

/-- An alternating form on the images of two vectors. -/
private lemma alternating_apply (σ : E2 →L[ℝ] E2 →L[ℝ] ℝ) (halt : ∀ a, σ a a = 0) (T : E2 →L[ℝ] E2)
    (a b c d : ℝ) : σ (T (a • areaE 0 + b • areaE 1)) (T (c • areaE 0 + d • areaE 1)) =
      (a * d - b * c) * σ (T (areaE 0)) (T (areaE 1)) := by
  have h : σ (T (areaE 1)) (T (areaE 0)) = -σ (T (areaE 0)) (T (areaE 1)) := by
    have := halt (T (areaE 0) + T (areaE 1))
    simp only [map_add, add_apply, halt] at this
    linarith
  simp only [map_add, map_smul, add_apply, smul_apply, halt, h,
    smul_eq_mul]
  ring

/-! ## 2. The density -/

/-- The change from the holomorphic chart `φ` to the chart of the atlas at `j`, read in `ℂ`. -/
private def toAtlas (φ : OpenPartialHomeomorph X.S ℂ) (j : X.S) (z : ℂ) : ℂ :=
  planeIso (extChartAt 𝓘(ℝ, E2) j (φ.symm z))

/-- **The density of `u*ω`** in the chart at `j` and in the holomorphic chart `φ`. -/
theorem abs_areaDens_mul_det (hV : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ V) {φ : OpenPartialHomeomorph X.S ℂ}
    (hφ : P1soHolChart X φ) {j : X.S} {z : ℂ} (hz : z ∈ φ.target)
    (hj : φ.symm z ∈ (extChartAt 𝓘(ℝ, E2) j).source) :
    ∃ G : ℂ →L[ℝ] ℂ, HasFDerivAt (toAtlas φ j) G z ∧
      |X.areaDens j (p1naPull X om V) (extChartAt 𝓘(ℝ, E2) j (φ.symm z))| * |G.det| =
        |pullArea om (fun z => V (φ.symm z)) z| := by
  set p := φ.symm z with hp
  have hjc : p ∈ (chartAt E2 j).source := by rwa [extChartAt_source] at hj
  have hpp : p ∈ (extChartAt 𝓘(ℝ, E2) p).source := mem_extChartAt_source p
  let B : ℂ →L[ℝ] E2 := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm z
  let T : E2 →L[ℝ] E2 := tangentCoordChange 𝓘(ℝ, E2) j p p
  let D : E2 →L[ℝ] E2 := tangentCoordChange 𝓘(ℝ, E2) p j p
  have hTD : ∀ w, T (D w) = w := fun w => by
    change tangentCoordChange 𝓘(ℝ, E2) j p p (tangentCoordChange 𝓘(ℝ, E2) p j p w) = w
    rw [tangentCoordChange_comp ⟨⟨hpp, hj⟩, hpp⟩, tangentCoordChange_self hpp]
  have d1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm z :=
    (hφ.smooth_symm z hz).mdifferentiableAt (by simp)
  have d2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) j) p :=
    (contMDiffAt_extChartAt' (n := ∞) hjc).mdifferentiableAt (by simp)
  have hD : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) j) p : E2 →L[ℝ] E2) = D :=
    mfderiv_chartAt_eq_tangentCoordChange hjc
  have h1 : HasFDerivAt (fun z => extChartAt 𝓘(ℝ, E2) j (φ.symm z)) (D.comp B) z := by
    have h2 := (HasMFDerivAt.comp z d2.hasMFDerivAt d1.hasMFDerivAt).hasFDerivAt
    rw [← hD]; exact h2
  let L : E2 →L[ℝ] ℂ := planeIso.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨L.comp (D.comp B), L.hasFDerivAt.comp z h1, ?_⟩
  set σ := p1naPull X om V p with hσ
  have halt : ∀ a, σ a a = 0 := fun a => by
    have h2 : ∀ w : E, om.form (V p) w w = 0 := fun w => by linarith [om.antisymm (V p) w w]
    exact h2 _
  have hB : ∀ v : ℂ, B v = T ((L (D (B v))).re • areaE 0 + (L (D (B v))).im • areaE 1) := fun v => by
    rw [← planeIso_symm]
    have : planeIso.symm (L (D (B v))) = D (B v) := planeIso.symm_apply_apply _
    rw [this, hTD]
  have hdu : ∀ v : ℂ, du E (fun z => V (φ.symm z)) z v = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) V p (B v) := fun v => by
    have h2 := mfderiv_comp z (hV.mdifferentiable (by simp) (φ.symm z)) d1
    exact congrArg (fun T : ℂ →L[ℝ] E => T v) h2
  have h3 : pullArea om (fun z => V (φ.symm z)) z = σ (B 1) (B Complex.I) := by
    rw [pullArea, hdu, hdu]; rfl
  have h4 : pullArea om (fun z => V (φ.symm z)) z =
      (L.comp (D.comp B)).det * σ (T (areaE 0)) (T (areaE 1)) := by
    rw [h3, hB 1, hB Complex.I, alternating_apply σ halt, det_complex]; rfl
  have hy : extChartAt 𝓘(ℝ, E2) j p ∈ (extChartAt 𝓘(ℝ, E2) j).target := (extChartAt 𝓘(ℝ, E2) j).map_source hj
  have h5 : |X.areaSgn j (extChartAt 𝓘(ℝ, E2) j p)| = 1 := by
    rw [NodalSurface.areaSgn]
    rcases lt_or_gt_of_ne (NodalSurface.areaJ_ne (X := X) hy) with h | h
    · rw [sign_neg h]; simp
    · rw [sign_pos h]; simp
  have h6 : X.areaDens j (p1naPull X om V) (extChartAt 𝓘(ℝ, E2) j p) =
      X.areaSgn j (extChartAt 𝓘(ℝ, E2) j p) * σ (T (areaE 0)) (T (areaE 1)) := by
    rw [NodalSurface.areaDens, NodalSurface.areaT, NodalSurface.areaPt_extChartAt hj]
  rw [h4, h6, abs_mul, abs_mul, h5, one_mul, mul_comm]

/-! ## 3. The energy -/

/-- One term of the partition of unity. -/
private lemma lintegral_chart_le (hJ : IsTame om J) (h : IsJHolMap J X V) {φ : OpenPartialHomeomorph X.S ℂ}
    (hφ : P1soHolChart X φ) {j : X.S} {ρ : X.S → ℝ} (hρ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (hs : tsupport ρ ⊆ (extChartAt 𝓘(ℝ, E2) j).source) :
    ∫⁻ z in φ.target, ENNReal.ofReal (ρ (φ.symm z) * energyDensity om J (fun z => V (φ.symm z)) z) ≤
      ENNReal.ofReal (X.chartIntegral j fun x => ρ x • p1naPull X om V x) := by
  set ψ := extChartAt 𝓘(ℝ, E2) j with hψ
  set A : Set ℂ := φ.target ∩ φ.symm ⁻¹' ψ.source with hA
  have hAo : IsOpen A := φ.continuousOn_symm.isOpen_inter_preimage φ.open_target (isOpen_extChartAt_source j)
  set F : E2 → ℝ := X.areaDens j fun x => ρ x • p1naPull X om V x with hF
  have hF0 : ∀ y ∈ ψ.target, 0 ≤ F y := fun y hy => by
    have := p1na_dens_nonneg X om V (C := univ) (ρ := ρ) (fun y _ v =>
      (hJ.sqNorm_nonneg _ _).trans_eq (h.form_j y v).symm) j h0 hy
    simpa only [indicator_univ] using this
  have hint : IntegrableOn F ψ.target :=
    (punctAdm_of_contMDiff h.contMDiff_one ∅).surfIntegrable om.toClosed j ρ hρ hs
  choose! G hG hdet using fun z (hz : z ∈ A) => abs_areaDens_mul_det (om := om) h.contMDiff hφ hz.1 hz.2
  have hinj : InjOn (toAtlas φ j) A := fun z hz z' hz' he =>
    φ.symm.injOn hz.1 hz'.1 (ψ.injOn hz.2 hz'.2 (planeIso.injective he))
  have h1 : ∫⁻ z in φ.target, ENNReal.ofReal (ρ (φ.symm z) * energyDensity om J (fun z => V (φ.symm z)) z) =
      ∫⁻ z in A, ENNReal.ofReal (ρ (φ.symm z) * energyDensity om J (fun z => V (φ.symm z)) z) := by
    rw [← lintegral_indicator φ.open_target.measurableSet, ← lintegral_indicator hAo.measurableSet]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ φ.target
    · by_cases hz' : φ.symm z ∈ ψ.source
      · rw [indicator_of_mem hz, indicator_of_mem (show z ∈ A from ⟨hz, hz'⟩)]
      · have : φ.symm z ∉ tsupport ρ := fun h2 => hz' (hs h2)
        rw [indicator_of_mem hz, indicator_of_notMem fun h2 : z ∈ A => hz' h2.2,
          image_eq_zero_of_notMem_tsupport this, zero_mul, ENNReal.ofReal_zero]
    · rw [indicator_of_notMem hz, indicator_of_notMem fun h2 : z ∈ A => hz h2.1]
  have h2 : ∫⁻ z in A, ENNReal.ofReal (ρ (φ.symm z) * energyDensity om J (fun z => V (φ.symm z)) z) =
      ∫⁻ z in A, ENNReal.ofReal |(G z).det| * ENNReal.ofReal (F (planeIso.symm (toAtlas φ j z))) := by
    refine setLIntegral_congr_fun hAo.measurableSet fun z hz => ?_
    have e1 : planeIso.symm (toAtlas φ j z) = ψ (φ.symm z) := planeIso.symm_apply_apply _
    have e2 : F (ψ (φ.symm z)) = ρ (φ.symm z) * X.areaDens j (p1naPull X om V) (ψ (φ.symm z)) := by
      simp only [hF, NodalSurface.areaDens]
      rw [NodalSurface.areaPt_extChartAt hz.2]
      simp only [smul_apply, smul_eq_mul]; ring
    have e3 : 0 ≤ energyDensity om J (fun z => V (φ.symm z)) z := hJ.energyDensity_nonneg _ _
    have e4 : F (ψ (φ.symm z)) = |F (ψ (φ.symm z))| := (abs_of_nonneg (hF0 _ (ψ.map_source hz.2))).symm
    change ENNReal.ofReal _ = _
    rw [e1, ← ENNReal.ofReal_mul (abs_nonneg _), e4, e2, abs_mul, abs_of_nonneg (h0 _), mul_left_comm,
      mul_comm |(G z).det|, hdet z hz, ← (h φ hφ).energyDensity_eq_pull hz.1, abs_of_nonneg e3]
  rw [h1, h2, ← lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hAo.measurableSet
    (fun z hz => (hG z hz).hasFDerivWithinAt) hinj fun w => ENNReal.ofReal (F (planeIso.symm w))]
  have h3 : toAtlas φ j '' A ⊆ planeIso.symm ⁻¹' ψ.target := by
    rintro _ ⟨z, hz, rfl⟩
    have e1 : planeIso.symm (toAtlas φ j z) = ψ (φ.symm z) := planeIso.symm_apply_apply _
    rw [mem_preimage, e1]; exact ψ.map_source hz.2
  refine (lintegral_mono_set h3).trans ?_
  rw [planeIso.symm.measurePreserving.setLIntegral_comp_preimage_emb
    planeIso.symm.toHomeomorph.measurableEmbedding (fun y => ENNReal.ofReal (F y)) ψ.target]
  rw [NodalSurface.chartIntegral_eq_areaDens, ofReal_integral_eq_lintegral_ofReal hint]
  exact (ae_restrict_iff' (isOpen_extChartAt_target j).measurableSet).2 (.of_forall hF0)

/-- **The energy in a holomorphic chart is at most the area.** -/
theorem IsJHolMap.energy_chart_le (hJ : IsTame om J) (h : IsJHolMap J X V) {φ : OpenPartialHomeomorph X.S ℂ}
    (hφ : P1soHolChart X φ) :
    energy om J (fun z => V (φ.symm z)) φ.target ≤ ENNReal.ofReal (areaOn X om V univ) := by
  obtain ⟨ρ, s, hsupp, h1, hsum⟩ := p1na_surfaceIntegral_eq_sum X
  have hO := φ.open_target
  have hden : ContinuousOn (energyDensity om J fun z => V (φ.symm z)) φ.target :=
    (h φ hφ).continuousOn_energyDensity hO
  have e1 : energy om J (fun z => V (φ.symm z)) φ.target = ∑ i ∈ s, ∫⁻ z in φ.target,
      ENNReal.ofReal (ρ i (φ.symm z) * energyDensity om J (fun z => V (φ.symm z)) z) := by
    rw [energy, ← lintegral_finsetSum' s fun i _ => ?_]
    · refine lintegral_congr fun z => ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ =>
        mul_nonneg (ρ.nonneg i _) (hJ.energyDensity_nonneg _ _), ← Finset.sum_mul, h1, one_mul]
    · exact (ContinuousOn.aemeasurable (((ρ i).contMDiff.continuous.comp_continuousOn φ.continuousOn_symm).mul
        hden) hO.measurableSet).ennreal_ofReal
  have hnn : ∀ i ∈ s, 0 ≤ X.chartIntegral i fun x => ρ i x • p1naPull X om V x := fun i _ => by
    rw [NodalSurface.chartIntegral_eq_areaDens]
    refine setIntegral_nonneg (isOpen_extChartAt_target i).measurableSet fun y hy => ?_
    have := p1na_dens_nonneg X om V (C := univ) (ρ := ρ i) (fun y _ v =>
      (hJ.sqNorm_nonneg _ _).trans_eq (h.form_j y v).symm) i (fun z => ρ.nonneg i z) hy
    simpa only [indicator_univ] using this
  rw [e1, areaOn, indicator_univ, hsum, ENNReal.ofReal_sum_of_nonneg hnn]
  exact Finset.sum_le_sum fun i _ => lintegral_chart_le hJ h hφ (ρ i).contMDiff (ρ.nonneg i) (hsupp i)

/-- **`J`-holomorphic stable maps of a fixed class `A`** have energy at most `ω(A)` in every holomorphic chart. -/
theorem isHolSeq_of_represents (hJ : IsTame om J) {k : ℕ} (hk : 3 ≤ k) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ ≤ 2 * Real.pi) {αs : ℕ → StableMap om m k δ} (hα : ∀ n, IsJHolMap J (αs n).dom (αs n).u)
    {A : Module.Dual ℝ (DeRhamH2 E Q)} (hA : ∀ n, StableMap.Represents hk hδ hδ' A (αs n)) :
    IsHolSeq om J (fun n => (αs n).u) (ENNReal.ofReal (A (deRhamClass om.toClosed))) where
  ne_top := ENNReal.ofReal_ne_top
  hol n φ hφ := hα n φ hφ
  energy_le n φ hφ := by
    refine ((hα n).energy_chart_le hJ hφ).trans_eq ?_
    rw [areaOn_univ_eq (StableMap.punctAdm hk hδ hδ' (αs n)), ← hA n]; rfl
  matching n y := (αs n).matching _ _ (pair_mem y)

/-- **Compactness for the class `A`.**  If the domains of `J`-holomorphic stable maps `α_n` of class `A` are glued
from a fixed nodal surface with stable components, with structures `k_n → j` and parameters `c_n → 0`, then a
subsequence converges geometrically to a `J`-holomorphic stable map of class `A`. -/
theorem exists_geometricConvergence_of_represents [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J) {k : ℕ}
    (hk : 3 ≤ k) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 2 * Real.pi) {αs : ℕ → StableMap om m k δ}
    (hα : ∀ n, IsJHolMap J (αs n).dom (αs n).u) {A : Module.Dual ℝ (DeRhamH2 E Q)}
    (hA : ∀ n, StableMap.Represents hk hδ hδ'.le A (αs n)) (D : GluedSeq fun n => (αs n).dom)
    (hst : ∀ x, ¬ D.X.IsUnstableComponent x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ α : StableMap om m k δ, IsJHolMap J α.dom α.u ∧
      StableMap.Represents hk hδ hδ'.le A α ∧ Nonempty (GeometricConvergence J (fun n => αs (φ n)) α) := by
  have hU := isHolSeq_of_represents hJ.isTame hk hδ hδ'.le hα hA
  obtain ⟨φ, hφ, α, h1, ⟨G⟩⟩ := exists_geometricConvergence hJ hk hδ.le hδ' hU D hst
  exact ⟨φ, hφ, α, h1, G.represents hJ hk hδ hδ'.le (hU.comp φ) h1 fun n => hA (φ n), ⟨G⟩⟩

end GWMemoir.General
