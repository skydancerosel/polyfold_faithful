import SFT.Building.CylRegularRepBuilding
import SFT.Building.NeckEnergy
import SFT.Building.FacesInvariants
import SFT.Building.ConvergesHolomorphic

/-!
# The `ω`-area of a strip in a building is at most the `ω`-area of the building

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, Geom. Topol. 7 (2003), 5.3 and 5.4 (the `ω`-energy); Fish–Hofer, *Lectures on Polyfolds and Symplectic
Field Theory* (arXiv 1808.07147), Lecture 3.

* `setIntegral_cylOm_le`: let `u^*ω` be integrable over a closed surface, and not negative on complex lines off a finite set `N`. Let `κ : K → S` be differentiable and injective on an open set `K ⊆ ℝ²`,
  with values off `N`, and let `ω((u ∘ κ)_s, (u ∘ κ)_t) ≥ 0` on `K`. Then `∫_K (u ∘ κ)^*ω ≤ ∫_S u^*ω`.
* **`BuildingData.IsBuilding.setIntegral_cylOm_le`**: the statement for a holomorphic building and a holomorphic strip.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff ENNReal
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open BuildingDisks NodedSurface

/-! ## 1. The plane -/

/-- The plane as a product. -/
def prodE : E2 ≃L[ℝ] ℝ × ℝ := (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

theorem prodE_apply (y : E2) : prodE y = (y 0, y 1) := rfl

theorem prodE_zero : prodE (areaE 0) = (1, 0) := by rw [prodE_apply]; simp [areaE]

theorem prodE_one : prodE (areaE 1) = (0, 1) := by rw [prodE_apply]; simp [areaE]

theorem measurePreserving_prodE : MeasurePreserving prodE :=
  (volume_preserving_finTwoArrow ℝ).comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

/-- An alternating form on the images of the basis. -/
theorem alt_det (σ : E2 →L[ℝ] E2 →L[ℝ] ℝ) (halt : ∀ a, σ a a = 0) (G : E2 →L[ℝ] E2) : σ (G (areaE 0)) (G (areaE 1)) = G.det * σ (areaE 0) (areaE 1) := by
  have h : σ (areaE 1) (areaE 0) = -σ (areaE 0) (areaE 1) := by
    have := halt (areaE 0 + areaE 1)
    simp only [map_add, _root_.add_apply, halt] at this
    linarith
  have e : ∀ v : E2, v = v 0 • areaE 0 + v 1 • areaE 1 := fun v => by
    ext i; fin_cases i <;> simp [areaE]
  have hd : G.det = (G (areaE 0)) 0 * (G (areaE 1)) 1 - (G (areaE 1)) 0 * (G (areaE 0)) 1 := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, areaE]
  rw [e (G (areaE 0)), e (G (areaE 1)), hd]
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, halt, h, smul_eq_mul]
  simp [areaE]
  ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n}

/-! ## 2. The density of a strip -/

section Dens

variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {κ : ℝ × ℝ → X.S}

/-- **The density of `u^*ω`** in a chart of the surface and along a strip `κ`. -/
theorem exists_dens_strip {j : X.S} {y : E2} (hj : κ (prodE y) ∈ (extChartAt 𝓘(ℝ, E2) j).source) (hκ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) κ (prodE y))
    (hu : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) u (κ (prodE y))) :
    ∃ G : E2 →L[ℝ] E2, HasFDerivAt (fun y => extChartAt 𝓘(ℝ, E2) j (κ (prodE y))) G y ∧
      |X.areaDens j (pullOm H.om u) (extChartAt 𝓘(ℝ, E2) j (κ (prodE y)))| * |G.det| = |cylOm H (fun p => u (κ p)) (prodE y)| := by
  set p := κ (prodE y) with hp
  have hjc : p ∈ (chartAt E2 j).source := by rwa [extChartAt_source] at hj
  have hpp : p ∈ (extChartAt 𝓘(ℝ, E2) p).source := mem_extChartAt_source p
  let K : ℝ × ℝ →L[ℝ] E2 := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) κ (prodE y)
  let T : E2 →L[ℝ] E2 := tangentCoordChange 𝓘(ℝ, E2) j p p
  let D : E2 →L[ℝ] E2 := tangentCoordChange 𝓘(ℝ, E2) p j p
  have hTD : ∀ w, T (D w) = w := fun w => by
    change tangentCoordChange 𝓘(ℝ, E2) j p p (tangentCoordChange 𝓘(ℝ, E2) p j p w) = w
    rw [tangentCoordChange_comp ⟨⟨hpp, hj⟩, hpp⟩, tangentCoordChange_self hpp]
  have d2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) j) p := (contMDiffAt_extChartAt' (n := ∞) hjc).mdifferentiableAt (by simp)
  have hD : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) j) p : E2 →L[ℝ] E2) = D := mfderiv_chartAt_eq_tangentCoordChange hjc
  have h1 : HasFDerivAt (fun q => extChartAt 𝓘(ℝ, E2) j (κ q)) (D.comp K) (prodE y) := by
    have h2 := (HasMFDerivAt.comp (prodE y) d2.hasMFDerivAt hκ.hasMFDerivAt).hasFDerivAt
    rw [← hD]; exact h2
  refine ⟨(D.comp K).comp (prodE : E2 →L[ℝ] ℝ × ℝ), h1.comp y (prodE : E2 →L[ℝ] ℝ × ℝ).hasFDerivAt, ?_⟩
  set G : E2 →L[ℝ] E2 := (D.comp K).comp (prodE : E2 →L[ℝ] ℝ × ℝ) with hG
  set σ := pullOm H.om u p with hσ
  have halt : ∀ a, σ a a = 0 := fun a => pullOm_self a
  have hG0 : T (G (areaE 0)) = K (1, 0) := by
    have : G (areaE 0) = D (K (prodE (areaE 0))) := rfl
    rw [this, hTD, prodE_zero]
  have hG1 : T (G (areaE 1)) = K (0, 1) := by
    have : G (areaE 1) = D (K (prodE (areaE 1))) := rfl
    rw [this, hTD, prodE_one]
  have hdu : ∀ v : ℝ × ℝ, dPl (E := E) (fun p => u (κ p)) (prodE y) v = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u p : E2 →L[ℝ] E) (K v) := fun v => by
    have h2 := mfderiv_comp (prodE y) hu hκ
    exact congrArg (fun T : ℝ × ℝ →L[ℝ] E => T v) h2
  have h3 : cylOm H (fun p => u (κ p)) (prodE y) = σ (K (1, 0)) (K (0, 1)) := by
    rw [cylOm, hdu, hdu]; exact (twoL_apply _ _ _).symm
  have h4 : cylOm H (fun p => u (κ p)) (prodE y) = G.det * σ (T (areaE 0)) (T (areaE 1)) := by
    rw [h3, ← hG0, ← hG1]
    exact alt_det (σ.bilinearComp T T) (fun a => halt _) G
  have hy : extChartAt 𝓘(ℝ, E2) j p ∈ (extChartAt 𝓘(ℝ, E2) j).target := (extChartAt 𝓘(ℝ, E2) j).map_source hj
  have h5 : |X.areaSgn j (extChartAt 𝓘(ℝ, E2) j p)| = 1 := by
    rw [NodalSurface.areaSgn]
    rcases lt_or_gt_of_ne (NodalSurface.areaJ_ne (X := X) hy) with h | h
    · rw [sign_neg h]; simp
    · rw [sign_pos h]; simp
  have h6 : X.areaDens j (pullOm H.om u) (extChartAt 𝓘(ℝ, E2) j p) = X.areaSgn j (extChartAt 𝓘(ℝ, E2) j p) * σ (T (areaE 0)) (T (areaE 1)) := by
    rw [NodalSurface.areaDens, NodalSurface.areaT, NodalSurface.areaPt_extChartAt hj]
  rw [h4, h6, abs_mul, abs_mul, h5, one_mul, mul_comm]

variable {N : Set X.S} (hN : N.Finite) (hu : ∀ z ∉ N, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) u z) (hpos : ∀ z ∉ N, ∀ v, 0 ≤ pullOm H.om u z v (X.j.J z v))
  {K : Set (ℝ × ℝ)} (hK : IsOpen K) (hκ : ∀ p ∈ K, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) κ p) (hinj : InjOn κ K) (hKN : ∀ p ∈ K, κ p ∉ N) (hc : ∀ p ∈ K, 0 ≤ cylOm H (fun p => u (κ p)) p)
include hN hpos

theorem ae_dens_nonneg {j : X.S} {ρ : X.S → ℝ} (h0 : ∀ x, 0 ≤ ρ x) : 0 ≤ᵐ[volume.restrict (extChartAt 𝓘(ℝ, E2) j).target] X.areaDens j fun x => ρ x • pullOm H.om u x := by
  have h2 : ∀ᵐ y ∂(volume.restrict (extChartAt 𝓘(ℝ, E2) j).target), y ∉ (extChartAt 𝓘(ℝ, E2) j) '' N :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 ((hN.image _).measure_zero _))
  filter_upwards [h2, ae_restrict_mem (isOpen_extChartAt_target j).measurableSet] with y hy hyt
  have e : X.areaDens j (fun x => ρ x • pullOm H.om u x) y = ρ (X.areaPt j y) * X.areaDens j (pullOm H.om u) y := by
    simp only [NodalSurface.areaDens, _root_.smul_apply, smul_eq_mul]; ring
  rw [e]
  exact mul_nonneg (h0 _) (dens_nonneg hyt (hpos _ fun h3 => hy ⟨_, h3, (extChartAt 𝓘(ℝ, E2) j).right_inv hyt⟩))

include hu hK hκ hinj hKN hc

/-- One term of the partition of unity. -/
theorem lintegral_strip_le (hint : SurfIntegrable X (pullOm H.om u)) {j : X.S} {ρ : X.S → ℝ} (hρ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ ρ) (h0 : ∀ x, 0 ≤ ρ x) (hs : tsupport ρ ⊆ (extChartAt 𝓘(ℝ, E2) j).source) :
    ∫⁻ p in K, ENNReal.ofReal (ρ (κ p) * cylOm H (fun p => u (κ p)) p) ≤ ENNReal.ofReal (X.chartIntegral j fun x => ρ x • pullOm H.om u x) := by
  set ψ := extChartAt 𝓘(ℝ, E2) j with hψ
  have hκc : ContinuousOn κ K := fun p hp => (hκ p hp).continuousAt.continuousWithinAt
  set A : Set (ℝ × ℝ) := K ∩ κ ⁻¹' ψ.source with hA
  have hAo : IsOpen A := hκc.isOpen_inter_preimage hK (isOpen_extChartAt_source j)
  set A' : Set E2 := prodE ⁻¹' A with hA'
  have hAo' : IsOpen A' := hAo.preimage prodE.continuous
  set F : E2 → ℝ := X.areaDens j fun x => ρ x • pullOm H.om u x with hF
  choose! G hG hdet using fun y (hy : y ∈ A') => exists_dens_strip (H := H) (u := u) (κ := κ) (j := j) (y := y) hy.2 (hκ _ hy.1) (hu _ (hKN _ hy.1))
  have hinj' : InjOn (fun y => ψ (κ (prodE y))) A' := fun y hy y' hy' he => prodE.injective (hinj hy.1 hy'.1 (ψ.injOn hy.2 hy'.2 he))
  have h1 : ∫⁻ p in K, ENNReal.ofReal (ρ (κ p) * cylOm H (fun p => u (κ p)) p) = ∫⁻ p in A, ENNReal.ofReal (ρ (κ p) * cylOm H (fun p => u (κ p)) p) := by
    rw [← lintegral_indicator hK.measurableSet, ← lintegral_indicator hAo.measurableSet]
    refine lintegral_congr fun p => ?_
    by_cases hp : p ∈ K
    · by_cases hp' : κ p ∈ ψ.source
      · rw [indicator_of_mem hp, indicator_of_mem (show p ∈ A from ⟨hp, hp'⟩)]
      · rw [indicator_of_mem hp, indicator_of_notMem fun h2 : p ∈ A => hp' h2.2, image_eq_zero_of_notMem_tsupport fun h2 => hp' (hs h2), zero_mul, ENNReal.ofReal_zero]
    · rw [indicator_of_notMem hp, indicator_of_notMem fun h2 : p ∈ A => hp h2.1]
  have h1' : ∫⁻ p in A, ENNReal.ofReal (ρ (κ p) * cylOm H (fun p => u (κ p)) p) = ∫⁻ y in A', ENNReal.ofReal (ρ (κ (prodE y)) * cylOm H (fun p => u (κ p)) (prodE y)) :=
    (measurePreserving_prodE.setLIntegral_comp_preimage_emb prodE.toHomeomorph.measurableEmbedding (fun p => ENNReal.ofReal (ρ (κ p) * cylOm H (fun p => u (κ p)) p)) A).symm
  have h2 : ∫⁻ y in A', ENNReal.ofReal (ρ (κ (prodE y)) * cylOm H (fun p => u (κ p)) (prodE y)) = ∫⁻ y in A', ENNReal.ofReal |(G y).det| * ENNReal.ofReal |F (ψ (κ (prodE y)))| := by
    refine setLIntegral_congr_fun hAo'.measurableSet fun y hy => ?_
    have e2 : F (ψ (κ (prodE y))) = ρ (κ (prodE y)) * X.areaDens j (pullOm H.om u) (ψ (κ (prodE y))) := by
      simp only [hF, NodalSurface.areaDens]
      rw [NodalSurface.areaPt_extChartAt hy.2]
      simp only [_root_.smul_apply, smul_eq_mul]; ring
    change ENNReal.ofReal _ = _
    rw [← ENNReal.ofReal_mul (abs_nonneg _), e2, abs_mul, abs_of_nonneg (h0 _), mul_left_comm, mul_comm |(G y).det|, hdet y hy, abs_of_nonneg (hc _ hy.1)]
  rw [h1, h1', h2, ← lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hAo'.measurableSet (fun y hy => (hG y hy).hasFDerivWithinAt) hinj' fun w => ENNReal.ofReal |F w|]
  have h3 : (fun y => ψ (κ (prodE y))) '' A' ⊆ ψ.target := by
    rintro _ ⟨y, hy, rfl⟩; exact ψ.map_source hy.2
  refine (lintegral_mono_set h3).trans ?_
  have hnn := ae_dens_nonneg (H := H) hN hpos (j := j) h0
  rw [NodalSurface.chartIntegral_eq_areaDens, ofReal_integral_eq_lintegral_ofReal (hint j ρ hρ hs) hnn]
  refine le_of_eq (lintegral_congr_ae ?_)
  filter_upwards [hnn] with y hy
  rw [abs_of_nonneg hy]

/-- **The area of a strip is at most the area of the surface.** -/
theorem setIntegral_cylOm_le (hint : SurfIntegrable X (pullOm H.om u)) : ∫ p in K, cylOm H (fun p => u (κ p)) p ≤ X.surfaceIntegral (pullOm H.om u) := by
  obtain ⟨ρ, s, hsupp, h1, hsum⟩ := p1na_surfaceIntegral_eq_sum X
  have hnn : ∀ i ∈ s, 0 ≤ X.chartIntegral i fun x => ρ i x • pullOm H.om u x := fun i _ => by
    rw [NodalSurface.chartIntegral_eq_areaDens]; exact integral_nonneg_of_ae (ae_dens_nonneg (H := H) hN hpos (ρ.nonneg i))
  rw [hsum]
  by_cases hi : IntegrableOn (cylOm H fun p => u (κ p)) K
  swap
  · rw [integral_undef hi]; exact Finset.sum_nonneg hnn
  have hκc : ContinuousOn κ K := fun p hp => (hκ p hp).continuousAt.continuousWithinAt
  have hnK : 0 ≤ᵐ[volume.restrict K] cylOm H fun p => u (κ p) := (ae_restrict_iff' hK.measurableSet).2 (.of_forall hc)
  refine (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg hnn)).1 ?_
  rw [ofReal_integral_eq_lintegral_ofReal hi hnK, ENNReal.ofReal_sum_of_nonneg hnn]
  have e1 : ∫⁻ p in K, ENNReal.ofReal (cylOm H (fun p => u (κ p)) p) = ∑ i ∈ s, ∫⁻ p in K, ENNReal.ofReal (ρ i (κ p) * cylOm H (fun p => u (κ p)) p) := by
    rw [← lintegral_finsetSum' s fun i _ => ?_]
    · refine setLIntegral_congr_fun hK.measurableSet fun p hp => ?_
      change _ = ∑ i ∈ s, _
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (ρ.nonneg i _) (hc p hp), ← Finset.sum_mul, h1, one_mul]
    · exact (((((ρ i).contMDiff.continuous.comp_continuousOn hκc).aemeasurable hK.measurableSet)).mul hi.aemeasurable).ennreal_ofReal
  rw [e1]
  exact Finset.sum_le_sum fun i _ => lintegral_strip_le hN hu hpos hK hκ hinj hKN hc hint (ρ i).contMDiff (ρ.nonneg i) (hsupp i)

end Dens

/-! ## 3. Buildings -/

namespace BuildingData

variable {X : NodedSurface} {B : BuildingData H X} {δ : OrbitsStar H → ℝ}

/-- **The `ω`-area of a holomorphic strip in a holomorphic building** is at most the `ω`-area of the building. -/
theorem IsBuilding.setIntegral_cylOm_le (hB : B.IsBuilding 3 δ) (hδ : ∀ o, 0 < δ o) (J : H.CompatibleJ)
    (hh : ∀ x ∉ B.punct, x ∉ X.nodalPts → ∀ v, X.tmap B.a B.u x (X.j.J x v) = J.Jtilde (B.u x) (X.tmap B.a B.u x v)) {κ : ℝ × ℝ → X.S} {K : Set (ℝ × ℝ)} (hK : IsOpen K)
    (hκ : ∀ p ∈ K, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) κ p) (hinj : InjOn κ K) (hKN : ∀ p ∈ K, κ p ∉ B.punct ∧ κ p ∉ X.nodalPts) (hc : ∀ p ∈ K, 0 ≤ cylOm H (fun p => B.u (κ p)) p) :
    ∫ p in K, cylOm H (fun p => B.u (κ p)) p ≤ X.surfaceIntegral (pullOm H.om B.u) := by
  obtain ⟨x₀, -, -⟩ := hB.nontrivial 0 (Nat.zero_le _)
  have hne : Nonempty X.S := ⟨x₀⟩
  refine SFT.setIntegral_cylOm_le (X := X.conn) (N := B.punct ∪ X.nodalPts) (hB.finite_punct.union X.finite_nodalPts) (fun z hz => ?_) (fun z hz v => ?_) hK hκ hinj (fun p hp h => h.elim (hKN p hp).1 (hKN p hp).2) hc
    (hB.integrable le_rfl hδ hne)
  · exact (hB.cylHol J hh (fun h => hz (.inl h)) fun h => hz (.inr h)).smooth_u.mdifferentiableAt (by simp)
  · exact om_nonneg_of_hol (hh z (fun h => hz (.inl h)) (fun h => hz (.inr h)) v)

end BuildingData

end SFT
