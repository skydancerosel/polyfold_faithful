import GWMemoir.P1Sol4

/-!
# The area of a holomorphic map `S → S²` counts the points of `S²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.4, 1.5 and
§1.3 (pp. 7–8): the area `∫_C u*ω` of a domain component, and the solutions of `∂̄ u = 0`.

For a holomorphic map `u : S → S²` the density of `u*ω` in a chart is `|det Df| · |W ∘ f|`, `f` the
map read in the stereographic chart of `S²` and `W` the density of `ω` there.  With the partition
of unity of the area integral this gives a measure `ν = u*ω` on `S`, whose value on a component is
the area, with `ν(U ∩ u⁻¹(B)) = σ(u(U) ∩ B)` for open sets `U` on which `u` is injective, `σ` the
area measure of `S²`.  Covering a component by countably many such sets (off the finitely many
critical points) gives `ν(O ∩ u⁻¹(B)) ≥ σ(u(O) ∩ B)` for open sets `O`.

* `p1soTau`, `p1soW`, `p1soSig`: the stereographic chart, the density, the area measure of `S²`;
  `p1so_sig_finite`, `p1so_sig_pos`, `p1so_sig_univ`: finite sets have measure `0`, non-empty open
  sets have positive measure, the total mass is `p1soA`, the area of `id : S² → S²`.
* `p1soP`, `p1so_P_eq`: the density of `u*ω`.
* `p1soNu`, `p1so_Nu_component`, `p1so_Nu_inj`, `p1so_Nu_ge`: the measure `ν` and its properties.
* **`p1so_area_ge`**: on a component where `u` is not constant the area is at least that of `S²`;
  **`p1so_injOn`**: if it is at most that of `S²`, then `u` is injective there;
  `p1so_area_const`: a map constant on a component has area `0` there.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter Metric MeasureTheory
open Complex (I)

noncomputable section

namespace GWMemoir

/-! ## 1. The area measure of `S²` in the stereographic chart -/

/-- The isometry `ℂ ≃ ℝ²`. -/
def p1soC : ℂ ≃ₗᵢ[ℝ] E2 := Complex.orthonormalBasisOneI.repr

/-- The inverse stereographic projection `ℝ² → S²`. -/
def p1soTau (y : E2) : S2 := (holChart 1 (by norm_num)).symm (p1soC.symm y)

/-- The stereographic projection `S² → ℝ²`. -/
def p1soPsi (q : S2) : E2 := p1soC (holChart 1 (by norm_num) q)

/-- `Dτ(y)`. -/
def p1soDTau (y : E2) : E2 →L[ℝ] E2 :=
  (DtauS 1 (by norm_num) (p1soC.symm y)).comp (p1soC.symm.toContinuousLinearEquiv : E2 →L[ℝ] ℂ)

/-- The density of the area form of `S²` in the stereographic chart. -/
def p1soW (y : E2) : ℝ := omS2.form (p1soTau y) (p1soDTau y (areaE 0)) (p1soDTau y (areaE 1))

lemma p1so_tau_mem (y : E2) : p1soTau y ∈ (holChart 1 (by norm_num)).source :=
  holChart_symm_mem 1 _ _

lemma p1so_psi_tau (y : E2) : p1soPsi (p1soTau y) = y := by
  rw [p1soPsi, p1soTau, holChart_holChart_symm, LinearIsometryEquiv.apply_symm_apply]

lemma p1so_tau_psi {q : S2} (hq : q ∈ (holChart 1 (by norm_num)).source) :
    p1soTau (p1soPsi q) = q := by
  rw [p1soPsi, p1soTau, LinearIsometryEquiv.symm_apply_apply]
  exact (holChart 1 (by norm_num)).left_inv hq

lemma p1so_tau_inj : Injective p1soTau := fun a b h => by
  rw [← p1so_psi_tau a, h, p1so_psi_tau]

lemma p1so_contMDiff_tau : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ p1soTau :=
  (contMDiff_holChart_symm 1 (by norm_num)).comp
    (p1soC.symm.toContinuousLinearEquiv.contDiff (n := ∞)).contMDiff

lemma p1so_continuous_tau : Continuous p1soTau := p1so_contMDiff_tau.continuous

lemma p1so_mfderiv_tau (y : E2) :
    HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) p1soTau y (p1soDTau y) := by
  have h1 := (mdifferentiable_holChart_symm 1 (by norm_num) (p1soC.symm y)).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (fun y : E2 => p1soC.symm y) y
      (p1soC.symm.toContinuousLinearEquiv : E2 →L[ℝ] ℂ) :=
    (p1soC.symm.toContinuousLinearEquiv.hasFDerivAt (x := y)).hasMFDerivAt
  exact HasMFDerivAt.comp y h1 h2

lemma p1so_continuous_W : Continuous p1soW := by
  set T : E2 → E3 := fun y => (p1soTau y : E3) with hT
  have hTs : ContDiff ℝ ∞ T :=
    ((contMDiff_coe_sphere (n := 2)).comp p1so_contMDiff_tau).contDiff
  have hd : ∀ y v, fderiv ℝ T y v = incD (p1soTau y) (p1soDTau y v) := by
    intro y v
    have h0 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (p1soTau y)
        (incD (p1soTau y)) :=
      MDifferentiableAt.hasMFDerivAt
        ((contMDiff_coe_sphere (E := E3) (n := 2) (m := 1)).mdifferentiable one_ne_zero _)
    have h1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) ((Subtype.val : S2 → E3) ∘ p1soTau) y
        ((incD (p1soTau y)).comp (p1soDTau y)) := HasMFDerivAt.comp y h0 (p1so_mfderiv_tau y)
    have h2 : HasFDerivAt T ((incD (p1soTau y)).comp (p1soDTau y)) y :=
      hasMFDerivAt_iff_hasFDerivAt.1 h1
    rw [h2.fderiv, ContinuousLinearMap.comp_apply]
  have e : p1soW = fun y => inner ℝ (crossL (T y) (fderiv ℝ T y (areaE 0)))
      (fderiv ℝ T y (areaE 1)) := by
    funext y
    rw [hd, hd]; rfl
  rw [e]
  have hf : Continuous (fderiv ℝ T) := hTs.continuous_fderiv (by simp)
  exact ((crossL.continuous.comp hTs.continuous).clm_apply (hf.clm_apply continuous_const)).inner
    (hf.clm_apply continuous_const)

/-- **The area measure of `S²`.** -/
def p1soSig : Measure S2 :=
  (volume.withDensity fun y => ENNReal.ofReal |p1soW y|).map p1soTau

lemma p1so_sig_apply {B : Set S2} (hB : MeasurableSet B) :
    p1soSig B = ∫⁻ y in p1soTau ⁻¹' B, ENNReal.ofReal |p1soW y| := by
  rw [p1soSig, Measure.map_apply p1so_continuous_tau.measurable hB,
    withDensity_apply _ (p1so_continuous_tau.measurable hB)]

lemma p1so_sig_finite {B : Set S2} (hB : B.Finite) : p1soSig B = 0 := by
  rw [p1so_sig_apply hB.measurableSet]
  have : (p1soTau ⁻¹' B).Finite := hB.preimage p1so_tau_inj.injOn
  exact setLIntegral_measure_zero _ _ (this.measure_zero volume)

lemma p1so_W_ne (y : E2) : p1soW y ≠ 0 := by
  intro h
  have hsurj : ∀ w, ∃ v, p1soDTau y v = w := fun w => by
    refine ⟨p1soC (DsigS 1 (by norm_num) (p1soTau y) w), ?_⟩
    change DtauS 1 _ (p1soC.symm y) (p1soC.symm (p1soC _)) = w
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact DtauS_DsigS 1 (by norm_num) _ w
  have hinj : Injective (p1soDTau y) :=
    (LinearMap.injective_iff_surjective (f := (p1soDTau y : E2 →ₗ[ℝ] E2))).2 hsurj
  have h0 : p1soDTau y (areaE 0) = 0 := by
    refine omS2.nondeg (p1soTau y) _ fun w => ?_
    obtain ⟨v, rfl⟩ := hsurj w
    have hv : v = v 0 • areaE 0 + v 1 • areaE 1 := by
      ext i; fin_cases i <;> simp [areaE]
    have haa := omS2.antisymm (p1soTau y) (p1soDTau y (areaE 0)) (p1soDTau y (areaE 0))
    rw [hv, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
    change v 0 • _ + v 1 • p1soW y = 0
    rw [h, smul_zero, add_zero, smul_eq_mul]
    have : omS2.form (p1soTau y) (p1soDTau y (areaE 0)) (p1soDTau y (areaE 0)) = 0 := by linarith
    rw [this, mul_zero]
  have h1 := congrArg (fun w : E2 => w 0) (hinj (h0.trans (map_zero _).symm))
  simp [areaE] at h1

/-- The chart `σ₁` misses at most one point. -/
lemma p1so_pole {q q' : S2} (hq : q ∉ (holChart 1 (by norm_num)).source)
    (hq' : q' ∉ (holChart 1 (by norm_num)).source) : q = q' := by
  rw [p1cls_mem_source, not_not, one_mul] at hq hq'
  have key : ∀ p : S2, (p : E3) 2 = 1 → (p : E3) 0 = 0 ∧ (p : E3) 1 = 0 := fun p hp => by
    have h1 : ‖(p : E3)‖ = 1 := by simp
    have h2 := EuclideanSpace.norm_sq_eq (p : E3)
    rw [h1, Fin.sum_univ_three] at h2
    simp only [Real.norm_eq_abs, sq_abs, hp] at h2
    constructor <;> nlinarith [sq_nonneg ((p : E3) 0), sq_nonneg ((p : E3) 1)]
  apply Subtype.ext
  ext i
  fin_cases i
  · exact (key q hq).1.trans (key q' hq').1.symm
  · exact (key q hq).2.trans (key q' hq').2.symm
  · exact hq.trans hq'.symm

/-- The area measure of a non-empty open set is positive. -/
lemma p1so_sig_pos {B : Set S2} (hB : IsOpen B) (hne : B.Nonempty) : 0 < p1soSig B := by
  have hne' : (p1soTau ⁻¹' B).Nonempty := by
    obtain ⟨q, hq⟩ := hne
    by_cases h : q ∈ (holChart 1 (by norm_num)).source
    · exact ⟨p1soPsi q, by rw [mem_preimage, p1so_tau_psi h]; exact hq⟩
    · have : (𝓝[≠] q).NeBot := p1so_neBot sphere3 q
      obtain ⟨q', h1, h2⟩ := (Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds
        (hB.mem_nhds hq)) (self_mem_nhdsWithin (a := q) (s := {q}ᶜ))).exists
      have h' : q' ∈ (holChart 1 (by norm_num)).source := by
        by_contra h'; exact h2 (p1so_pole h' h)
      exact ⟨p1soPsi q', by rw [mem_preimage, p1so_tau_psi h']; exact h1⟩
  have hWm : Measurable fun y => ENNReal.ofReal |p1soW y| :=
    ENNReal.measurable_ofReal.comp p1so_continuous_W.abs.measurable
  rw [p1so_sig_apply hB.measurableSet, setLIntegral_pos_iff hWm]
  have : support (fun y => ENNReal.ofReal |p1soW y|) = univ := by
    refine eq_univ_of_forall fun y => ?_
    rw [mem_support, Ne, ENNReal.ofReal_eq_zero, not_le]
    exact abs_pos.2 (p1so_W_ne y)
  rw [this, univ_inter]
  exact (hB.preimage p1so_continuous_tau).measure_pos volume hne'

/-! ## 2. The density of `u*ω` -/

section Dens

variable {m : ℕ} {X : NodalSurface m} {u : X.S → S2}

/-- The density of `u*ω` in the chart at `i`. -/
def p1soP (X : NodalSurface m) (u : X.S → S2) (i : X.S) (y : E2) : ℝ :=
  X.areaSgn i y * omS2.form (u (X.areaPt i y)) (p1soDu X u (X.areaPt i y) (X.areaT i y (areaE 0)))
    (p1soDu X u (X.areaPt i y) (X.areaT i y (areaE 1)))

lemma p1so_P_nonneg (hu : P1soHol X u) {i : X.S} {y : E2}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E2) i).target) : 0 ≤ p1soP X u i y := by
  have h := p1na_dens_nonneg X omS2 u (C := univ)
    (fun y _ v => (p1na_omS2_holo X (hu.holo y) v).1) i (ρ := fun _ => 1)
    (fun _ => zero_le_one) hy
  rw [p1na_dens_eq X omS2 u i _ (mem_univ _), one_mul] at h
  exact h

/-- **The density of `u*ω` for a holomorphic map** is `|det Df| · |W ∘ f|`, `f` the map read in the
chart at `i` and the stereographic chart. -/
lemma p1so_P_eq (hu : P1soHol X u) {i : X.S} {y : E2}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E2) i).target)
    (hm : u (X.areaPt i y) ∈ (holChart 1 (by norm_num)).source) :
    ∃ A : E2 →L[ℝ] E2, HasFDerivAt (fun y => p1soPsi (u (X.areaPt i y))) A y ∧
      p1soP X u i y = |A.det| * |p1soW (p1soPsi (u (X.areaPt i y)))| := by
  set x := X.areaPt i y with hx
  have h1s : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hσ := (holChart_holo 1 h1s _ hm).1
  have hux := (hu.smooth x).mdifferentiableAt (by simp)
  let A : E2 →L[ℝ] E2 := (p1soC.toContinuousLinearEquiv : ℂ →L[ℝ] E2).comp
    ((DsigS 1 h1s (u x)).comp ((p1soDu X u x).comp (X.areaT i y)))
  have hA : HasFDerivAt (fun y => p1soPsi (u (X.areaPt i y))) A y := by
    have h2 := NodalSurface.hasFDerivAt_comp_areaPt (X := X) (g := holChart 1 h1s ∘ u) hy
      (hσ.comp x hux)
    have h3 : X.areaMD (holChart 1 h1s ∘ u) x = (DsigS 1 h1s (u x)).comp (p1soDu X u x) := by
      rw [NodalSurface.areaMD, mfderiv_comp x hσ hux]; rfl
    rw [← hx, h3] at h2
    exact (p1soC.toContinuousLinearEquiv.hasFDerivAt (x := (holChart 1 h1s ∘ u) x)).comp y h2
  refine ⟨A, hA, ?_⟩
  have hτ : p1soTau (p1soPsi (u x)) = u x := p1so_tau_psi hm
  have hDA : ∀ v, p1soDTau (p1soPsi (u x)) (A v) = p1soDu X u x (X.areaT i y v) := fun v => by
    change DtauS 1 h1s (p1soC.symm (p1soC (holChart 1 h1s (u x)))) (p1soC.symm (p1soC
      (DsigS 1 h1s (u x) (p1soDu X u x (X.areaT i y v))))) = _
    rw [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
    have := DtauS_DsigS 1 h1s (holChart 1 h1s (u x)) (p1soDu X u x (X.areaT i y v))
    rwa [(holChart 1 h1s).left_inv hm] at this
  have hB := area_bilin_comp ((omS2.form (u x)).bilinearComp (p1soDTau (p1soPsi (u x)))
    (p1soDTau (p1soPsi (u x)))) (fun a => by
      have := omS2.antisymm (u x) (p1soDTau (p1soPsi (u x)) a) (p1soDTau (p1soPsi (u x)) a)
      rw [ContinuousLinearMap.bilinearComp_apply]; linarith) A
  simp only [ContinuousLinearMap.bilinearComp_apply, hDA] at hB
  have hW : omS2.form (u x) (p1soDTau (p1soPsi (u x)) (areaE 0))
      (p1soDTau (p1soPsi (u x)) (areaE 1)) = p1soW (p1soPsi (u x)) := by
    rw [p1soW, hτ]
  rw [hW] at hB
  have hP : p1soP X u i y = X.areaSgn i y * (A.det * p1soW (p1soPsi (u x))) := by
    rw [p1soP, ← hx, hB]
  have hs : |X.areaSgn i y| = 1 := by
    have := NodalSurface.areaJ_ne (X := X) hy
    rcases lt_or_gt_of_ne this with h | h
    · simp [NodalSurface.areaSgn, sign_neg h]
    · simp [NodalSurface.areaSgn, sign_pos h]
  rw [← abs_of_nonneg (p1so_P_nonneg hu hy), hP, abs_mul, hs, one_mul, abs_mul]

/-! ## 3. The measure `u*ω` on `S` -/

variable [MeasurableSpace X.S] [BorelSpace X.S]

lemma p1so_measurableSet_pre (i : X.S) {A : Set X.S} (hA : MeasurableSet A) :
    MeasurableSet (X.areaPt i ⁻¹' A ∩ (extChartAt 𝓘(ℝ, E2) i).target) := by
  have hc : ContinuousOn (X.areaPt i) (extChartAt 𝓘(ℝ, E2) i).target :=
    continuousOn_extChartAt_symm i
  have h1 := (continuousOn_iff_continuous_domRestrict.1 hc).measurable hA
  have h2 := (isOpen_extChartAt_target (I := 𝓘(ℝ, E2)) i).measurableSet.subtype_image h1
  convert h2 using 1
  ext y
  constructor
  · rintro ⟨h, h'⟩; exact ⟨⟨y, h'⟩, h, rfl⟩
  · rintro ⟨⟨z, h'⟩, h, rfl⟩; exact ⟨h, h'⟩

/-- The measure `∑ᵢ ρᵢ u*ω`. -/
def p1soNu (X : NodalSurface m) (u : X.S → S2) [MeasurableSpace X.S]
    (ρ : SmoothPartitionOfUnity X.S 𝓘(ℝ, E2) X.S univ) (s : Finset X.S) : Measure X.S :=
  ∑ i ∈ s, ((volume.restrict (extChartAt 𝓘(ℝ, E2) i).target).withDensity
    fun y => ENNReal.ofReal (ρ i (X.areaPt i y) * p1soP X u i y)).map (X.areaPt i)

lemma p1so_Nu_apply (ρ : SmoothPartitionOfUnity X.S 𝓘(ℝ, E2) X.S univ) (s : Finset X.S)
    {A : Set X.S} (hA : MeasurableSet A) :
    p1soNu X u ρ s A = ∑ i ∈ s, ∫⁻ y in X.areaPt i ⁻¹' A ∩ (extChartAt 𝓘(ℝ, E2) i).target,
      ENNReal.ofReal (ρ i (X.areaPt i y) * p1soP X u i y) := by
  rw [p1soNu, Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hTm := (isOpen_extChartAt_target (I := 𝓘(ℝ, E2)) i).measurableSet
  have hc : ContinuousOn (X.areaPt i) (extChartAt 𝓘(ℝ, E2) i).target :=
    continuousOn_extChartAt_symm i
  rw [Measure.map_apply_of_aemeasurable ((hc.aemeasurable hTm).mono_ac
    (withDensity_absolutelyContinuous _ _)) hA, withDensity_apply', Measure.restrict_restrict' hTm]

/-- The value on a component is the area. -/
lemma p1so_Nu_component (hu : P1soHol X u) (ρ : SmoothPartitionOfUnity X.S 𝓘(ℝ, E2) X.S univ)
    (s : Finset X.S) (hsupp : ∀ i, tsupport (ρ i) ⊆ (extChartAt 𝓘(ℝ, E2) i).source)
    (hsum : ∀ σ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ,
      X.surfaceIntegral σ = ∑ i ∈ s, X.chartIntegral i fun y => ρ i y • σ y) (x : X.S) :
    p1soNu X u ρ s (connectedComponent x) = ENNReal.ofReal (X.area omS2 u x) := by
  classical
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  set C := connectedComponent x with hC
  have hCo : IsOpen C := isOpen_connectedComponent
  rw [p1so_Nu_apply ρ s hCo.measurableSet, p1na_area_eq, hsum]
  have hnn : ∀ i, ∀ y ∈ (extChartAt 𝓘(ℝ, E2) i).target,
      0 ≤ X.areaDens i (fun z => ρ i z • C.indicator (p1naPull X omS2 u) z) y := fun i y hy =>
    p1na_dens_nonneg X omS2 u (fun y _ v => (p1na_omS2_holo X (hu.holo y) v).1) i
      (fun z => ρ.nonneg i z) hy
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by
    rw [NodalSurface.chartIntegral_eq_areaDens]
    exact setIntegral_nonneg (isOpen_extChartAt_target i).measurableSet (hnn i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hTm := (isOpen_extChartAt_target (I := 𝓘(ℝ, E2)) i).measurableSet
  have hint := p1na_integrableOn_dens X omS2 hCo isClosed_connectedComponent
    (fun y _ => (hu.smooth y).of_le (by simp)) i (ρ i).contMDiff.continuous (hsupp i)
  rw [NodalSurface.chartIntegral_eq_areaDens, ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' hTm).2 (Eventually.of_forall (hnn i)))]
  have hd : ∀ y, ENNReal.ofReal
      (X.areaDens i (fun z => ρ i z • C.indicator (p1naPull X omS2 u) z) y) =
        (X.areaPt i ⁻¹' C).indicator
        (fun y => ENNReal.ofReal (ρ i (X.areaPt i y) * p1soP X u i y)) y := fun y => by
    by_cases hy : X.areaPt i y ∈ C
    · rw [indicator_of_mem (show y ∈ X.areaPt i ⁻¹' C from hy), p1na_dens_eq X omS2 u i _ hy]; rfl
    · rw [indicator_of_notMem (show y ∉ X.areaPt i ⁻¹' C from hy),
        p1na_dens_eq_zero X omS2 u i _ hy, ENNReal.ofReal_zero]
  simp only [hd]
  rw [← lintegral_indicator hTm, ← lintegral_indicator (p1so_measurableSet_pre i hCo.measurableSet)]
  refine lintegral_congr fun y => ?_
  by_cases h1 : y ∈ (extChartAt 𝓘(ℝ, E2) i).target
  · rw [indicator_of_mem h1]
    by_cases h2 : y ∈ X.areaPt i ⁻¹' C
    · rw [indicator_of_mem h2, indicator_of_mem (show y ∈ X.areaPt i ⁻¹' C ∩ _ from ⟨h2, h1⟩)]
    · rw [indicator_of_notMem h2, indicator_of_notMem fun h => h2 h.1]
  · rw [indicator_of_notMem h1, indicator_of_notMem fun h => h1 h.2]

/-- Points have measure zero. -/
lemma p1so_Nu_subsingleton (ρ : SmoothPartitionOfUnity X.S 𝓘(ℝ, E2) X.S univ) (s : Finset X.S)
    {A : Set X.S} (hA : A.Subsingleton) : p1soNu X u ρ s A = 0 := by
  rw [p1so_Nu_apply ρ s hA.measurableSet]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 : (X.areaPt i ⁻¹' A ∩ (extChartAt 𝓘(ℝ, E2) i).target).Subsingleton := by
    intro y hy y' hy'
    rw [← NodalSurface.extChartAt_areaPt hy.2, ← NodalSurface.extChartAt_areaPt hy'.2,
      hA hy.1 hy'.1]
  exact setLIntegral_measure_zero _ _ (h1.measure_zero volume)

/-- **On an open set where `u` is injective the measure is the area of the image.** -/
theorem p1so_Nu_inj (hu : P1soHol X u) (ρ : SmoothPartitionOfUnity X.S 𝓘(ℝ, E2) X.S univ)
    (s : Finset X.S) (hsupp : ∀ i, tsupport (ρ i) ⊆ (extChartAt 𝓘(ℝ, E2) i).source)
    (h1 : ∀ z, ∑ i ∈ s, ρ i z = 1) {U : Set X.S} (hU : IsOpen U) (hi : InjOn u U)
    (hN : ∀ y ∈ U, P1soNC X u y) {B : Set S2} (hB : MeasurableSet B) :
    p1soNu X u ρ s (U ∩ u ⁻¹' B) = p1soSig (u '' U ∩ B) := by
  classical
  set R := (holChart 1 (by norm_num)).source with hR
  have hRo : IsOpen R := (holChart 1 _).open_source
  have hUi : IsOpen (u '' U) := p1so_isOpen_image hN hU le_rfl
  -- the pole
  have e1 : p1soNu X u ρ s (U ∩ u ⁻¹' B) = p1soNu X u ρ s (U ∩ u ⁻¹' (B ∩ R)) := by
    refine le_antisymm ?_ (measure_mono (inter_subset_inter_right _
      (preimage_mono inter_subset_left)))
    have hs : (U ∩ u ⁻¹' Rᶜ).Subsingleton := fun y hy y' hy' =>
      hi hy.1 hy'.1 (p1so_pole hy.2 hy'.2)
    calc p1soNu X u ρ s (U ∩ u ⁻¹' B)
        ≤ p1soNu X u ρ s (U ∩ u ⁻¹' (B ∩ R) ∪ U ∩ u ⁻¹' Rᶜ) := measure_mono fun y hy => by
          by_cases h : u y ∈ R
          · exact Or.inl ⟨hy.1, hy.2, h⟩
          · exact Or.inr ⟨hy.1, h⟩
      _ ≤ _ := measure_union_le _ _
      _ = _ := by rw [p1so_Nu_subsingleton ρ s hs, add_zero]
  have hBR : MeasurableSet (B ∩ R) := hB.inter hRo.measurableSet
  have hAm : MeasurableSet (U ∩ u ⁻¹' (B ∩ R)) :=
    hU.measurableSet.inter (hu.continuous.measurable hBR)
  rw [e1, p1so_Nu_apply ρ s hAm, p1so_sig_apply (hUi.measurableSet.inter hB)]
  -- the inverse of `u` on `U`
  by_cases hne : U.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty] at hne
    simp [hne]
  have : Nonempty X.S := ⟨hne.some⟩
  set k : S2 → X.S := invFunOn u U with hk
  have hku : ∀ y ∈ U, k (u y) = y := fun y hy => hi.leftInvOn_invFunOn hy
  have hkc : ContinuousOn k (u '' U) := by
    rintro _ ⟨y, hy, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, hku y hy]
    refine tendsto_iff_forall_eventually_mem.2 fun V hV => ?_
    have h2 := (hN y hy).opn (image_mem_map (inter_mem hV (hU.mem_nhds hy)))
    filter_upwards [h2] with q hq
    obtain ⟨y', hy', rfl⟩ := hq
    rw [hku y' hy'.2]; exact hy'.1
  set G : Set E2 := p1soTau ⁻¹' (u '' U ∩ B) with hG
  have hGm : MeasurableSet G := p1so_continuous_tau.measurable (hUi.measurableSet.inter hB)
  set F : X.S → E2 → ℝ≥0∞ := fun i z => ENNReal.ofReal (ρ i (k (p1soTau z)) * |p1soW z|) with hF
  have hterm : ∀ i ∈ s, ∫⁻ y in X.areaPt i ⁻¹' (U ∩ u ⁻¹' (B ∩ R)) ∩
      (extChartAt 𝓘(ℝ, E2) i).target, ENNReal.ofReal (ρ i (X.areaPt i y) * p1soP X u i y) =
        ∫⁻ z in G, F i z := by
    intro i _
    set S := X.areaPt i ⁻¹' (U ∩ u ⁻¹' (B ∩ R)) ∩ (extChartAt 𝓘(ℝ, E2) i).target with hS
    set f : E2 → E2 := fun y => p1soPsi (u (X.areaPt i y)) with hf
    have hSm : MeasurableSet S := p1so_measurableSet_pre i hAm
    choose! A hA hPA using fun y (hy : y ∈ S) => p1so_P_eq hu hy.2 hy.1.2.2
    have hinj : InjOn f S := fun y hy y' hy' h => by
      have h2 := congrArg p1soTau h
      simp only [hf] at h2
      rw [p1so_tau_psi hy.1.2.2, p1so_tau_psi hy'.1.2.2] at h2
      have h3 := hi hy.1.1 hy'.1.1 h2
      rw [← NodalSurface.extChartAt_areaPt hy.2, ← NodalSurface.extChartAt_areaPt hy'.2, h3]
    have himg : f '' S ⊆ G := by
      rintro _ ⟨y, hy, rfl⟩
      simp only [hG, hf, mem_preimage]
      rw [p1so_tau_psi hy.1.2.2]
      exact ⟨⟨_, hy.1.1, rfl⟩, hy.1.2.1⟩
    have hzero : ∀ z ∈ G \ f '' S, F i z = 0 := by
      rintro z ⟨⟨⟨y, hy, hyz⟩, hzB⟩, hz⟩
      have h2 : k (p1soTau z) = y := by rw [← hyz, hku y hy]
      have h3 : y ∉ (extChartAt 𝓘(ℝ, E2) i).source := fun hys => by
        refine hz ⟨extChartAt 𝓘(ℝ, E2) i y, ⟨?_, (extChartAt 𝓘(ℝ, E2) i).map_source hys⟩, ?_⟩
        · rw [mem_preimage, NodalSurface.areaPt_extChartAt hys]
          exact ⟨hy, by rw [mem_preimage, hyz]; exact ⟨hzB, p1so_tau_mem z⟩⟩
        · simp only [hf]
          rw [NodalSurface.areaPt_extChartAt hys, hyz, p1so_psi_tau]
      have h4 : ρ i y = 0 := image_eq_zero_of_notMem_tsupport fun h => h3 (hsupp i h)
      simp only [hF, h2, h4, zero_mul, ENNReal.ofReal_zero]
    have hfm : MeasurableSet (f '' S) :=
      measurable_image_of_fderivWithin hSm (fun y hy => (hA y hy).hasFDerivWithinAt) hinj
    have hG0 : ∫⁻ z in G, F i z = ∫⁻ z in f '' S, F i z := by
      rw [← lintegral_inter_add_sdiff (F i) G hfm, inter_eq_self_of_subset_right himg,
        setLIntegral_congr_fun (hGm.diff hfm) hzero, lintegral_zero, add_zero]
    rw [hG0, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hSm
        (fun y hy => (hA y hy).hasFDerivWithinAt) hinj]
    refine setLIntegral_congr_fun hSm fun y hy => ?_
    have h5 : k (p1soTau (f y)) = X.areaPt i y := by
      simp only [hf]; rw [p1so_tau_psi hy.1.2.2, hku _ hy.1.1]
    simp only [hF]
    rw [h5, ← ENNReal.ofReal_mul (abs_nonneg _), hPA y hy]
    congr 1; ring
  rw [Finset.sum_congr rfl hterm, ← lintegral_finsetSum']
  · refine setLIntegral_congr_fun hGm fun z _ => ?_
    simp only [hF]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (ρ.nonneg i _) (abs_nonneg _),
      ← Finset.sum_mul, h1, one_mul]
  · intro i _
    have hO : IsOpen (p1soTau ⁻¹' (u '' U)) := hUi.preimage p1so_continuous_tau
    have hc : ContinuousOn (fun z => ρ i (k (p1soTau z)) * |p1soW z|) (p1soTau ⁻¹' (u '' U)) :=
      ((ρ i).contMDiff.continuous.comp_continuousOn (hkc.comp p1so_continuous_tau.continuousOn
        fun z hz => hz)).mul p1so_continuous_W.abs.continuousOn
    exact ENNReal.measurable_ofReal.comp_aemeasurable ((hc.aemeasurable hO.measurableSet).mono_set
      (preimage_mono inter_subset_left))

/-- The class of open sets is large enough: on an open set with finitely many critical points the
measure of `u⁻¹(B)` is at least the area of `B` in the image. -/
theorem p1so_Nu_ge (hu : P1soHol X u) (ρ : SmoothPartitionOfUnity X.S 𝓘(ℝ, E2) X.S univ)
    (s : Finset X.S) (hsupp : ∀ i, tsupport (ρ i) ⊆ (extChartAt 𝓘(ℝ, E2) i).source)
    (h1 : ∀ z, ∑ i ∈ s, ρ i z = 1) {O : Set X.S} (hO : IsOpen O)
    (hN : ∀ y ∈ O, P1soNC X u y) (hcr : (O ∩ {y | ¬Injective (p1soDu X u y)}).Finite)
    {B : Set S2} (hB : MeasurableSet B) :
    p1soSig (u '' O ∩ B) ≤ p1soNu X u ρ s (O ∩ u ⁻¹' B) := by
  classical
  have : SecondCountableTopology X.S := ChartedSpace.secondCountable_of_sigmaCompact E2 X.S
  rcases O.eq_empty_or_nonempty with hO0 | ⟨o, -⟩
  · simp [hO0]
  set Cr := O ∩ {y | ¬Injective (p1soDu X u y)} with hCr
  set O' := O \ Cr with hO'
  have hO'o : IsOpen O' := hO.sdiff hcr.isClosed
  -- open sets where `u` is injective
  have hW : ∀ y : X.S, ∃ W : Set X.S, IsOpen W ∧ W ⊆ O' ∧ InjOn u W ∧ (y ∈ O' → y ∈ W) := by
    intro y
    by_cases hy : y ∈ O'
    · have hi : Injective (p1soDu X u y) := by
        by_contra h; exact hy.2 ⟨hy.1, h⟩
      obtain ⟨W, hWo, hyW, hWi⟩ := p1so_local_inj hu hi
      exact ⟨W ∩ O', hWo.inter hO'o, inter_subset_right, hWi.mono inter_subset_left,
        fun _ => ⟨hyW, hy⟩⟩
    · exact ⟨∅, isOpen_empty, empty_subset _, injOn_empty _, fun h => absurd h hy⟩
  choose W hWo hWO hWi hWm using hW
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable W hWo
  obtain ⟨e, he⟩ := (hTc.insert o).exists_eq_range (insert_nonempty o T)
  have hcov : O' ⊆ ⋃ n, W (e n) := fun y hy => by
    have h2 : y ∈ ⋃ i ∈ T, W i := by rw [hTU]; exact mem_iUnion.2 ⟨y, hWm y hy⟩
    simp only [mem_iUnion, exists_prop] at h2
    obtain ⟨i, hi, hyi⟩ := h2
    obtain ⟨n, rfl⟩ : i ∈ range e := by rw [← he]; exact Or.inr hi
    exact mem_iUnion.2 ⟨n, hyi⟩
  -- the disjoint pieces
  set V : ℕ → Set S2 := fun n => u '' W (e n) with hV
  have hVo : ∀ n, IsOpen (V n) := fun n =>
    p1so_isOpen_image (fun y hy => hN y (hWO _ hy).1) (hWo _) le_rfl
  have hDm : ∀ n, MeasurableSet (disjointed V n) := fun n =>
    MeasurableSet.disjointed (fun n => (hVo n).measurableSet) n
  have hpiece : ∀ n, p1soNu X u ρ s (W (e n) ∩ u ⁻¹' (disjointed V n ∩ B)) =
      p1soSig (disjointed V n ∩ B) := fun n => by
    rw [p1so_Nu_inj hu ρ s hsupp h1 (hWo _) (hWi _) (fun y hy => hN y (hWO _ hy).1)
      ((hDm n).inter hB), ← inter_assoc, inter_eq_self_of_subset_right (disjointed_subset V n)]
  have hdis : Pairwise (Function.onFun Disjoint fun n => W (e n) ∩ u ⁻¹' (disjointed V n ∩ B)) := by
    intro a b hab
    refine disjoint_left.2 fun y hy hy' => ?_
    exact disjoint_left.1 (disjoint_disjointed V hab) hy.2.1 hy'.2.1
  have hmeas : ∀ n, MeasurableSet (W (e n) ∩ u ⁻¹' (disjointed V n ∩ B)) := fun n =>
    (hWo _).measurableSet.inter (hu.continuous.measurable ((hDm n).inter hB))
  have hsub : u '' O ∩ B ⊆ (⋃ n, disjointed V n ∩ B) ∪ u '' Cr := by
    rintro q ⟨⟨y, hy, rfl⟩, hqB⟩
    by_cases hyc : y ∈ Cr
    · exact Or.inr ⟨y, hyc, rfl⟩
    · left
      rw [← iUnion_inter, iUnion_disjointed]
      obtain ⟨n, hn⟩ := mem_iUnion.1 (hcov ⟨hy, hyc⟩)
      exact ⟨mem_iUnion.2 ⟨n, y, hn, rfl⟩, hqB⟩
  calc p1soSig (u '' O ∩ B) ≤ p1soSig ((⋃ n, disjointed V n ∩ B) ∪ u '' Cr) := measure_mono hsub
    _ ≤ p1soSig (⋃ n, disjointed V n ∩ B) + p1soSig (u '' Cr) := measure_union_le _ _
    _ = p1soSig (⋃ n, disjointed V n ∩ B) := by rw [p1so_sig_finite (hcr.image u), add_zero]
    _ ≤ ∑' n, p1soSig (disjointed V n ∩ B) := measure_iUnion_le _
    _ = ∑' n, p1soNu X u ρ s (W (e n) ∩ u ⁻¹' (disjointed V n ∩ B)) := by simp only [hpiece]
    _ = p1soNu X u ρ s (⋃ n, W (e n) ∩ u ⁻¹' (disjointed V n ∩ B)) :=
        (measure_iUnion hdis hmeas).symm
    _ ≤ p1soNu X u ρ s (O ∩ u ⁻¹' B) := measure_mono (iUnion_subset fun n y hy =>
        ⟨(hWO _ hy.1).1, hy.2.2⟩)

end Dens

/-! ## 4. The area of a non-constant component -/

/-- The identity of `S²` is holomorphic. -/
lemma p1so_hol_id : P1soHol sphere3 (id : S2 → S2) where
  smooth := fun (x : S2) => contMDiffAt_id
  holo := fun (y : S2) v => by
    have e : p1soDu sphere3 (id : S2 → S2) y = ContinuousLinearMap.id ℝ E2 := mfderiv_id
    rw [e]; rfl

lemma p1so_NC_id (y : S2) : P1soNC sphere3 (id : S2 → S2) y :=
  (p1so_local p1so_hol_id y).resolve_left fun h => p1so_not_inj_of_LC h (by
    have e : p1soDu sphere3 (id : S2 → S2) y = ContinuousLinearMap.id ℝ E2 := mfderiv_id
    rw [e]; exact injective_id)

/-- The area of `S²`: the area of the class `[ℙ¹]`. -/
def p1soA : ℝ := sphere3.area omS2 (id : S2 → S2) (pt 0)

lemma p1soA_pos : 0 < p1soA := p1na_sphere3_id_area_pos (pt 0)

/-- The total mass of the area measure is the area of `S²`. -/
theorem p1so_sig_univ : p1soSig univ = ENNReal.ofReal p1soA := by
  let _ : MeasurableSpace sphere3.S := (inferInstance : MeasurableSpace S2)
  have : BorelSpace sphere3.S := (inferInstance : BorelSpace S2)
  obtain ⟨ρ, s, hsupp, h1, hsum⟩ := p1na_surfaceIntegral_eq_sum sphere3
  have e1 := p1so_Nu_component p1so_hol_id ρ s hsupp hsum (pt 0)
  have e2 := p1so_Nu_inj p1so_hol_id ρ s hsupp h1 (U := (univ : Set S2)) isOpen_univ
    injective_id.injOn (fun y _ => p1so_NC_id y) (B := univ) MeasurableSet.univ
  have h3 : @connectedComponent sphere3.S _ (pt 0) = univ :=
    PreconnectedSpace.connectedComponent_eq_univ (X := S2) (pt 0)
  rw [h3] at e1
  have e3 : p1soNu sphere3 (id : S2 → S2) ρ s univ = p1soSig univ := by
    have h4 : (id : S2 → S2) '' univ ∩ univ = univ := by simp
    rw [← h4]
    refine Eq.trans (congrArg _ ?_) e2
    exact (inter_self _).symm
  exact e3.symm.trans e1

section Comp

variable {m : ℕ} {X : NodalSurface m} {u : X.S → S2}

/-- **The area of a holomorphic map on a component where it is not constant is at least the area
of `S²`.** -/
theorem p1so_area_ge (hu : P1soHol X u) (x : X.S)
    (hN : ∀ y ∈ connectedComponent x, P1soNC X u y) : p1soA ≤ X.area omS2 u x := by
  let _ : MeasurableSpace X.S := borel X.S
  have : BorelSpace X.S := ⟨rfl⟩
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  obtain ⟨ρ, s, hsupp, h1, hsum⟩ := p1na_surfaceIntegral_eq_sum X
  have h := p1so_Nu_ge hu ρ s hsupp h1 isOpen_connectedComponent hN
    (p1so_crit_finite isClosed_connectedComponent.isCompact hN) MeasurableSet.univ
  rw [p1so_surj hu x hN, univ_inter, preimage_univ, inter_univ, p1so_sig_univ,
    p1so_Nu_component hu ρ s hsupp hsum] at h
  exact (ENNReal.ofReal_le_ofReal_iff (p1na_area_nonneg_of_holo_on X u x
    fun y _ v => hu.holo y v)).1 h

/-- **Degree one.**  If the area is at most the area of `S²`, the map is injective on the
component. -/
theorem p1so_injOn (hu : P1soHol X u) (x : X.S)
    (hN : ∀ y ∈ connectedComponent x, P1soNC X u y) (hA : X.area omS2 u x ≤ p1soA) :
    InjOn u (connectedComponent x) := by
  let _ : MeasurableSpace X.S := borel X.S
  have : BorelSpace X.S := ⟨rfl⟩
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  obtain ⟨ρ, s, hsupp, h1, hsum⟩ := p1na_surfaceIntegral_eq_sum X
  set C := connectedComponent x with hC
  have hCo : IsOpen C := isOpen_connectedComponent
  have hfin := p1so_crit_finite isClosed_connectedComponent.isCompact hN
  intro a ha b hb hab
  by_contra hne
  obtain ⟨Va, Vb, hVa, hVb, haV, hbV, hdis⟩ := t2_separation hne
  have hUa : IsOpen (Va ∩ C) := hVa.inter hCo
  have hUb : IsOpen (Vb ∩ C) := hVb.inter hCo
  have hNa : ∀ y ∈ Va ∩ C, P1soNC X u y := fun y hy => hN y hy.2
  have hNb : ∀ y ∈ Vb ∩ C, P1soNC X u y := fun y hy => hN y hy.2
  set W := u '' (Va ∩ C) ∩ u '' (Vb ∩ C) with hW
  have hWo : IsOpen W :=
    (p1so_isOpen_image hNa hUa le_rfl).inter (p1so_isOpen_image hNb hUb le_rfl)
  have hWne : W.Nonempty := ⟨u a, ⟨a, ⟨haV, ha⟩, rfl⟩, ⟨b, ⟨hbV, hb⟩, hab.symm⟩⟩
  have hWm := hWo.measurableSet
  set ν := p1soNu X u ρ s with hν
  have hfa : (Va ∩ C ∩ {y | ¬Injective (p1soDu X u y)}).Finite :=
    hfin.subset (inter_subset_inter_left _ inter_subset_right)
  have hfb : (Vb ∩ C ∩ {y | ¬Injective (p1soDu X u y)}).Finite :=
    hfin.subset (inter_subset_inter_left _ inter_subset_right)
  have ea := p1so_Nu_ge hu ρ s hsupp h1 hUa hNa hfa hWm
  have eb := p1so_Nu_ge hu ρ s hsupp h1 hUb hNb hfb hWm
  have ec := p1so_Nu_ge hu ρ s hsupp h1 hCo hN hfin hWm.compl
  rw [inter_eq_self_of_subset_right inter_subset_left] at ea
  rw [inter_eq_self_of_subset_right inter_subset_right] at eb
  rw [p1so_surj hu x hN, univ_inter] at ec
  have hpre : ∀ {B : Set S2}, MeasurableSet B → MeasurableSet (u ⁻¹' B) := fun hB =>
    hu.continuous.measurable hB
  have hsum1 : ν (Va ∩ C ∩ u ⁻¹' W) + ν (Vb ∩ C ∩ u ⁻¹' W) + ν (C ∩ u ⁻¹' Wᶜ) ≤ ν C := by
    rw [← measure_union (disjoint_left.2 fun y hy hy' => disjoint_left.1 hdis hy.1.1 hy'.1.1)
      (hUb.measurableSet.inter (hpre hWm)),
      ← measure_union (disjoint_left.2 fun y hy hy' => hy'.2 (hy.elim (·.2) (·.2)))
      (hCo.measurableSet.inter (hpre hWm.compl))]
    refine measure_mono ?_
    rintro y ((hy | hy) | hy)
    exacts [hy.1.2, hy.1.2, hy.1]
  have htot : p1soSig W + p1soSig Wᶜ = ENNReal.ofReal p1soA := by
    rw [measure_add_measure_compl hWm, p1so_sig_univ]
  have hνC : ν C = ENNReal.ofReal (X.area omS2 u x) := p1so_Nu_component hu ρ s hsupp hsum x
  have hle : p1soSig W + (p1soSig W + p1soSig Wᶜ) ≤ ENNReal.ofReal p1soA := by
    calc p1soSig W + (p1soSig W + p1soSig Wᶜ) = p1soSig W + p1soSig W + p1soSig Wᶜ := by
          rw [add_assoc]
      _ ≤ _ := add_le_add (add_le_add ea eb) ec
      _ ≤ ν C := hsum1
      _ ≤ _ := by rw [hνC]; exact ENNReal.ofReal_le_ofReal hA
  rw [htot] at hle
  have hpos := p1so_sig_pos hWo hWne
  have h2 : ENNReal.ofReal p1soA < p1soSig W + ENNReal.ofReal p1soA := by
    rw [add_comm]
    exact ENNReal.lt_add_right ENNReal.ofReal_ne_top hpos.ne'
  exact absurd hle (not_le.2 h2)

/-- A constant map has area zero. -/
theorem p1so_area_const (x : X.S) (h : ∀ y ∈ connectedComponent x, u y = u x) :
    X.area omS2 u x = 0 := by
  classical
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  rw [p1na_area_congr X omS2 (w' := fun _ => u x) x h, p1na_area_eq]
  have e : (connectedComponent x).indicator (p1naPull X omS2 fun _ => u x) = fun _ => 0 := by
    funext y
    by_cases hy : y ∈ connectedComponent x
    · rw [indicator_of_mem hy]
      ext v w
      have h2 : p1soDu X (fun _ => u x) y = 0 := mfderiv_const
      change omS2.form (u x) (p1soDu X (fun _ => u x) y v) (p1soDu X (fun _ => u x) y w) = 0
      rw [h2]; simp
    · rw [indicator_of_notMem hy]
  obtain ⟨ρ, s, -, -, hsum⟩ := p1na_surfaceIntegral_eq_sum X
  rw [e, hsum]
  simp [NodalSurface.chartIntegral_zero]

end Comp

end GWMemoir
