import GWMemoir.General.CRSectionLocalModel
import GWMemoir.General.DeformationReading

/-!
# The Cauchy–Riemann section over the glued surfaces: continuity and the equations (4.4)

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.2–§4.5.

`X` is an arbitrary nodal surface, `u : S → Q` smooth, `η` a section of class `(3, δ)` along `u`,
`j'` an almost complex structure on `S`, `a` the gluing parameters at all the nodes.

* `contDiffAt_secRead`, `contDiffAt_mapRead`: the readings of `η` and `u` are `C¹` off the nodes.
* **`contDiffAt_strRead`**: for a smooth family `j(v)` the map `δ(v)⁻¹` of (3.7), read in a
  holomorphic coordinate, is smooth in `(v, z)`.
* **`continuousAt_crSection`**: the section `Γ⁻¹ ∘ ∂̄_{J,j'}(exp_u η) ∘ δ⁻¹` is continuous off the
  nodes.
* **`HolAtlas.formVal_crSection`**: its value on `∂_s` in positive polar coordinates at a nodal
  point, near which `j' = j`.
* `HolAtlas.CRAdmissible`: the domain of the formulas: `Γ` and `δ` are invertible, `j' = j` on the
  coordinate discs at the nodes, and `exp` of the glued sections stays in the charts of `Q` there.
* **`HolAtlas.isGluedForm_gluedCR`**: the Cauchy–Riemann section over `S_a` is a continuous
  `(0,1)`-form over `S_a`.
* **`HolAtlas.hatTotalGlue_filledCR`**, **`HolAtlas.hatAntiGlue_filledCR`**,
  **`HolAtlas.hatTotalGlue_localCR`**, **`HolAtlas.hatAntiGlue_localCR`**: the equations (4.3) and
  (4.4); `HolAtlas.isForm_localCR`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open Neck (IsCutoff βa F3 glLength glTwist)
open HolAtlas (rd rdInv) 
open P1soHolChart LocalAddition

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

/-! ## 1. The readings of `u`, `η` and `δ⁻¹` -/

section Readings

variable {κ : OpenPartialHomeomorph X.S ℂ} (hκ : P1soHolChart X κ) {ψ : OpenPartialHomeomorph Q E}
  (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {y : X.S} (hy : y ∈ κ.source)

include hκ hψ hy

/-- The reading of `η` is `C¹` off the nodal points. -/
theorem contDiffAt_secRead (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ' : δ < 2 * Real.pi) {η : Section E X} (hη : SecClass 3 δ u η) (hyn : y ∉ nodalPts X)
    (huy : u y ∈ ψ.source) :
    ContDiffAt ℝ 1 (fun z => secRead u ψ η (κ.symm z)) (κ y) := by
  have hm : MapClass (E := E) 3 δ u := MapClass.of_contMDiff hu le_rfl hδ hδ'
  have ht : Tendsto κ.symm (𝓝 (κ y)) (𝓝 y) := by
    have := κ.continuousAt_symm (κ.map_source hy)
    rwa [ContinuousAt, κ.left_inv hy] at this
  set O : Set ℂ := {z | z ∈ κ.target ∧ κ.symm z ∉ nodalPts X ∧ u (κ.symm z) ∈ ψ.source}
  have hO : O ∈ 𝓝 (κ y) := by
    filter_upwards [κ.open_target.mem_nhds (κ.map_source hy), ht.eventually (eventually_off hyn),
      ht.eventually (hu.continuous.continuousAt.preimage_mem_nhds
        (ψ.open_source.mem_nhds huy))] with z h1 h2 h3 using ⟨h1, h2, h3⟩
  have h1 : ∀ z ∈ O, SobInvAt sobInv_Lℂ 3 (fun z => secRead u ψ η (κ.symm z)) z := fun z hz =>
    (hloc_iff_chart hκ hz.1 (secRead u ψ η)).1 ((hη.read le_rfl hm hψ hz.2.2).off hz.2.1)
  exact areaH_contDiffAt_of_sobInvAt sobInv_Lℂ le_rfl hO
    (fun z hz => (h1 z hz).1.continuousWithinAt) (h1 _ (mem_of_mem_nhds hO))

/-- The reading of `u` is smooth. -/
lemma contDiffAt_mapRead (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (huy : u y ∈ ψ.source) :
    ContDiffAt ℝ ∞ (fun z => ψ (u (κ.symm z))) (κ y) := by
  rw [← contMDiffAt_iff_contDiffAt]
  have h1 := hκ.smooth_symm _ (κ.map_source hy)
  have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ (u (κ.symm (κ y))) := by
    rw [κ.left_inv hy]; exact (isSmoothChart_of_mem_maximalAtlas hψ).contMDiffAt huy
  exact h2.comp (κ y) (hu.contMDiffAt.comp (κ y) h1)

end Readings

section Structure

variable {κ : OpenPartialHomeomorph X.S ℂ}

lemma P1soHolChart.smoothChart' (hκ : P1soHolChart X κ) : SmoothChart κ :=
  ⟨hκ.smooth, hκ.smooth_symm⟩

/-- The reading of an invertible endomorphism is invertible, with the reading of the inverse. -/
private lemma readE_inverse (hκ : P1soHolChart X κ) {B : X.S → E2 →L[ℝ] E2} {y : X.S}
    (hy : y ∈ κ.source) : (IsUnit (readE κ B (κ y)) ↔ IsUnit (B y)) ∧
      (IsUnit (B y) → Ring.inverse (readE κ B (κ y)) =
        (dc κ y).comp ((Ring.inverse (B y)).comp (dci κ y))) := by
  have hs := P1soHolChart.smoothChart' hκ
  have h12 : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {T : V →L[ℝ] V}, IsUnit T →
      (∀ b, T (Ring.inverse T b) = b) ∧ ∀ b, Ring.inverse T (T b) = b := fun {V} _ _ {T} h =>
    ⟨fun b => congrArg (fun T : V →L[ℝ] V => T b) (Ring.mul_inverse_cancel _ h),
      fun b => congrArg (fun T : V →L[ℝ] V => T b) (Ring.inverse_mul_cancel _ h)⟩
  have key : IsUnit (B y) → ∃ U : (ℂ →L[ℝ] ℂ)ˣ, (U : ℂ →L[ℝ] ℂ) = readE κ B (κ y) ∧
      (↑U⁻¹ : ℂ →L[ℝ] ℂ) = (dc κ y).comp ((Ring.inverse (B y)).comp (dci κ y)) := fun h => by
    refine ⟨⟨readE κ B (κ y), (dc κ y).comp ((Ring.inverse (B y)).comp (dci κ y)),
      ContinuousLinearMap.ext fun w => ?_, ContinuousLinearMap.ext fun w => ?_⟩, rfl, rfl⟩
    · change readE κ B (κ y) (dc κ y (Ring.inverse (B y) (dci κ y w))) = w
      rw [readE_apply hy, hs.dci_dc hy, (h12 h).1, hs.dc_dci hy]
    · change dc κ y (Ring.inverse (B y) (dci κ y (readE κ B (κ y) w))) = w
      rw [readE_apply hy, hs.dci_dc hy, (h12 h).2, hs.dc_dci hy]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · refine ⟨⟨B y, (dci κ y).comp ((Ring.inverse (readE κ B (κ y))).comp (dc κ y)),
      ContinuousLinearMap.ext fun w => ?_, ContinuousLinearMap.ext fun w => ?_⟩, rfl⟩
    · change B y (dci κ y (Ring.inverse (readE κ B (κ y)) (dc κ y w))) = w
      have := (h12 h).1 (dc κ y w)
      rw [readE_apply hy] at this
      rw [← hs.dci_dc hy (B y _), this, hs.dci_dc hy]
    · change dci κ y (Ring.inverse (readE κ B (κ y)) (dc κ y (B y w))) = w
      have := (h12 h).2 (dc κ y w)
      rw [readE_apply hy, hs.dci_dc hy] at this
      rw [this, hs.dci_dc hy]
  · obtain ⟨U, hU, -⟩ := key h
    exact ⟨U, hU⟩
  · obtain ⟨U, hU, hU'⟩ := key h
    rw [← hU, Ring.inverse_unit, hU']

/-- `δ⁻¹` in the coordinate is the inverse of the reading of `δ`. -/
lemma strRead_eq_inverse (hκ : P1soHolChart X κ) {j' : AlmostComplexStructure E2 X.S} {y : X.S}
    (hy : y ∈ κ.source) (h : IsUnit (deltaMap X j' y)) :
    strRead κ j' y = Ring.inverse (readE κ (deltaMap X j') (κ y)) :=
  ((readE_inverse hκ hy).2 h).symm

/-- A smooth family of fields of endomorphisms has smooth readings. -/
theorem SmoothFamilyAt.read {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {B : W → X.S → E2 →L[ℝ] E2} {v₀ : W} (h : SmoothFamilyAt B v₀) (hκ : P1soHolChart X κ) {y : X.S}
    (hy : y ∈ κ.source) :
    ContDiffAt ℝ ∞ (fun p : W × ℂ => readE κ (B p.1) p.2) (v₀, κ y) := by
  have hs := P1soHolChart.smoothChart' hκ
  have hc := smoothChart_chartAt y
  have hyc := mem_chart_source E2 y
  have h1 : ContDiffAt ℝ ∞ (fun p : W × ℂ =>
      inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id (B p.1) y (κ.symm p.2)) (v₀, κ y) := by
    rw [← contMDiffAt_iff_contDiffAt]
    have h2 := h y
    have h3 : ContMDiffAt 𝓘(ℝ, W × ℂ) (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) ∞
        (fun p : W × ℂ => (p.1, κ.symm p.2)) (v₀, κ y) := by
      refine ContMDiffAt.prodMk contDiff_fst.contMDiff.contMDiffAt ?_
      exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (v₀, κ y) (hs.smooth_symm _ (κ.map_source hy))
        contDiff_snd.contMDiff.contMDiffAt
    refine ContMDiffAt.comp (v₀, κ y) (g := fun z : W × X.S =>
      inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id (B z.1) y z.2) ?_ h3
    simpa only [κ.left_inv hy] using h2
  have h4 := (hc.contDiffAt_change hs hyc hy).fderiv_right (m := ∞) (by simp)
  have h5 := (hs.contDiffAt_change hc hy hyc)
  have h6 := h5.fderiv_right (m := ∞) (by simp)
  have h7 : ContDiffAt ℝ ∞ (fun p : W × ℂ => (chartAt E2 y) (κ.symm p.2)) (v₀, κ y) :=
    ContDiffAt.comp (v₀, κ y) (g := fun z => (chartAt E2 y) (κ.symm z)) (f := Prod.snd) h5
      contDiffAt_snd
  have h8 : ContDiffAt ℝ ∞ (fun p : W × ℂ => fderiv ℝ (fun z => κ ((chartAt E2 y).symm z))
      ((chartAt E2 y) (κ.symm p.2))) (v₀, κ y) := by
    refine ContDiffAt.comp (v₀, κ y) (g := fderiv ℝ fun z => κ ((chartAt E2 y).symm z)) ?_ h7
    simpa only [κ.left_inv hy] using h4
  have h9 : ContDiffAt ℝ ∞ (fun p : W × ℂ => fderiv ℝ (fun z => (chartAt E2 y) (κ.symm z)) p.2)
      (v₀, κ y) := ContDiffAt.comp (v₀, κ y) h6 contDiffAt_snd
  refine (h8.clm_comp (h1.clm_comp h9)).congr_of_eventuallyEq ?_
  have h10 := (continuousAt_snd (p := (v₀, κ y))).eventually
    (SmoothChart.eventually_symm hy ((chartAt E2 y).open_source.mem_nhds hyc))
  have h11 := (continuousAt_snd (p := (v₀, κ y))).eventually
    (SmoothChart.eventually_symm hy (κ.open_source.mem_nhds hy))
  filter_upwards [h10, h11] with p hp hp'
  have := readE_change hc hs (B p.1) hp.2 hp'.2
  rw [κ.right_inv hp.1] at this
  rw [this, inTC_eq_readE (B p.1) hp.2]

/-- **`δ(v)⁻¹` is smooth in `(v, z)`** for a smooth family `j(v)`. -/
theorem contDiffAt_strRead {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {j : W → AlmostComplexStructure E2 X.S} {v₀ : W} (h : SmoothFamilyAt (fun v => (j v).J) v₀)
    (hκ : P1soHolChart X κ) {y : X.S} (hy : y ∈ κ.source) (hu : IsUnit (deltaMap X (j v₀) y)) :
    ContDiffAt ℝ ∞ (fun p : W × ℂ => strRead κ (j p.1) (κ.symm p.2)) (v₀, κ y) := by
  have hs := P1soHolChart.smoothChart' hκ
  have h1 := h.read hκ hy
  have h2 : ContDiffAt ℝ ∞ (fun p : W × ℂ => readE κ X.j.J p.2) (v₀, κ y) :=
    ContDiffAt.comp (v₀, κ y) ((smoothField_J X.j).read hs hy) contDiffAt_snd
  set M : W × ℂ → ℂ →L[ℝ] ℂ := fun p =>
    (1 / 2 : ℝ) • (1 - (readE κ X.j.J p.2).comp (readE κ (j p.1).J p.2))
  have hM : ContDiffAt ℝ ∞ M (v₀, κ y) := (contDiffAt_const.sub (h2.clm_comp h1)).const_smul _
  have hMe : ∀ (v : W) (z : X.S), z ∈ κ.source → M (v, κ z) = readE κ (deltaMap X (j v)) (κ z) := by
    intro v z hz
    refine ContinuousLinearMap.ext fun w => ?_
    change (1 / 2 : ℝ) • (w - readE κ X.j.J (κ z) (readE κ (j v).J (κ z) w)) = _
    rw [readE_apply hz, readE_apply hz, readE_apply hz, hs.dci_dc hz, deltaMap_apply, map_smul,
      map_sub, hs.dc_dci hz]
  have hMu : IsUnit (M (v₀, κ y)) := by rw [hMe _ _ hy]; exact (readE_inverse hκ hy).1.2 hu
  obtain ⟨U, hU⟩ := hMu
  have hi : ContDiffAt ℝ ∞ (fun p => Ring.inverse (M p)) (v₀, κ y) := by
    have := contDiffAt_ringInverse ℝ (n := ∞) U
    rw [hU] at this
    exact ContDiffAt.comp (v₀, κ y) (g := Ring.inverse) this hM
  refine hi.congr_of_eventuallyEq ?_
  have hUn : ∀ᶠ p in 𝓝 (v₀, κ y), IsUnit (M p) := by
    have h3 : {T : ℂ →L[ℝ] ℂ | IsUnit T} ∈ 𝓝 (M (v₀, κ y)) := by
      rw [← hU]; exact Units.isOpen.mem_nhds U.isUnit
    exact hM.continuousAt.eventually h3
  have h11 := (continuousAt_snd (p := (v₀, κ y))).eventually
    (SmoothChart.eventually_symm hy (κ.open_source.mem_nhds hy))
  filter_upwards [hUn, h11] with p hp hp'
  have h4 : (p.1, κ (κ.symm p.2)) = p := Prod.ext rfl (κ.right_inv hp'.1)
  have h5 := hMe p.1 _ hp'.2
  rw [strRead_eq_inverse hκ hp'.2 ((readE_inverse hκ hp'.2).1.1 (by rw [← h5, h4]; exact hp)),
    ← h5, h4]

/-- For one structure `δ⁻¹` is smooth in the coordinate. -/
lemma contDiffAt_strRead_const {j' : AlmostComplexStructure E2 X.S} (hκ : P1soHolChart X κ) {y : X.S}
    (hy : y ∈ κ.source) (hu : IsUnit (deltaMap X j' y)) :
    ContDiffAt ℝ ∞ (fun z => strRead κ j' (κ.symm z)) (κ y) := by
  have h := contDiffAt_strRead (W := ℝ) (j := fun _ => j') (v₀ := 0)
    (smoothFamilyAt_const (smoothField_J j') 0) hκ hy hu
  exact ContDiffAt.comp (κ y) (f := fun z => ((0 : ℝ), z)) h (contDiffAt_const.prodMk contDiffAt_id)

end Structure

/-! ## 2. The section is continuous -/

section Cont

variable {J : AlmostComplexStructure E Q} {L : LocalAddition E Q}
  {j' : AlmostComplexStructure E2 X.S} {η : Section E X} {δ : ℝ}

/-- The points at which `Γ` is invertible at `(u, η)` form a neighbourhood. -/
lemma eventually_transportUnits (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hη : IsContSection u η)
    {y : X.S} (hO : vecAt u η y ∈ transportUnits L J) :
    ∀ᶠ z in 𝓝 y, vecAt u η z ∈ transportUnits L J :=
  (continuous_vecAt hu.continuous hη).continuousAt.preimage_mem_nhds
    ((isOpen_transportUnits L J).mem_nhds hO)

/-- **The Cauchy–Riemann section over `S` is continuous off the nodal points.** -/
theorem continuousAt_crSection (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hδ : 0 ≤ δ)
    (hδ' : δ < 2 * Real.pi) (hη : SecClass 3 δ u η) {κ : OpenPartialHomeomorph X.S ℂ}
    (hκ : P1soHolChart X κ) {ψ : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {y : X.S} (hy : y ∈ κ.source)
    (hyn : y ∉ nodalPts X) (huy : u y ∈ ψ.source) (hO : vecAt u η y ∈ transportUnits L J)
    (hs : IsUnit (deltaMap X j' y)) :
    ContinuousAt (formRead u κ ψ (crSection u J L j' η)) y := by
  have hcs : IsContSection u η := hη.isContSection le_rfl hu.continuous
  have h1 := contDiffAt_secRead hκ hψ hy hu hδ hδ' hη hyn huy
  have h2 := contDiffAt_mapRead hκ hψ hy hu huy
  have hP : ContinuousAt (fun z => strRead κ j' z) y := by
    have h3 := (contDiffAt_strRead_const hκ hy hs).continuousAt
    refine (ContinuousAt.comp (f := κ) (g := fun z => strRead κ j' (κ.symm z)) h3
      (κ.continuousAt hy)).congr ?_
    filter_upwards [κ.open_source.mem_nhds hy] with z hz
    simp only [comp_apply, κ.left_inv hz]
  have hD1 : ContinuousAt (fun z => fderiv ℝ (fun z => ψ (u (κ.symm z))) (κ z)) y :=
    ContinuousAt.comp (f := κ) (g := fderiv ℝ fun z => ψ (u (κ.symm z)))
      (h2.continuousAt_fderiv (by simp)) (κ.continuousAt hy)
  have hD2 : ContinuousAt (fun z => fderiv ℝ (fun z => secRead u ψ η (κ.symm z)) (κ z)) y :=
    ContinuousAt.comp (f := κ) (g := fderiv ℝ fun z => secRead u ψ η (κ.symm z))
      (h1.continuousAt_fderiv (by simp)) (κ.continuousAt hy)
  have hp : ContinuousAt (fun z => (ψ (u z), secRead u ψ η z)) y :=
    (ContinuousAt.comp (f := u) (g := ψ) (ψ.continuousAt huy) hu.continuous.continuousAt).prodMk
      (hcs.continuousAt_rd hu.continuous hψ huy)
  have hd : (ψ (u y), secRead u ψ η y) ∈ crDom J L ψ := mem_crDom_of hψ huy hO
  have hF : ContinuousAt (fun z => crFst J L ψ (ψ (u z), secRead u ψ η z)) y :=
    ContinuousAt.comp (f := fun z => (ψ (u z), secRead u ψ η z)) (g := crFst J L ψ)
      (contDiffAt_crFst hψ hd).continuousAt hp
  have hG : ContinuousAt (fun z => crSnd J L ψ (ψ (u z), secRead u ψ η z)) y :=
    ContinuousAt.comp (f := fun z => (ψ (u z), secRead u ψ η z)) (g := crSnd J L ψ)
      (contDiffAt_crSnd hψ hd).continuousAt hp
  have hP1 := hP.clm_apply (continuousAt_const (y := (1 : ℂ)))
  have hP2 := hP.clm_apply (continuousAt_const (y := Complex.I * 1))
  have hmain := (hF.clm_apply ((hD1.clm_apply hP1).prodMk (hD2.clm_apply hP1))).add
    (hG.clm_apply ((hD1.clm_apply hP2).prodMk (hD2.clm_apply hP2)))
  refine hmain.congr ?_
  have h3 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ (fun z => secRead u ψ η (κ.symm z)) (κ z) :=
    (κ.continuousAt hy).eventually ((h1.eventually (by simp)).mono fun z hz =>
      hz.differentiableAt (by simp))
  filter_upwards [κ.open_source.mem_nhds hy, eventually_off hyn, h3,
    hu.continuous.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds huy),
    eventually_transportUnits hu hcs hO] with z hz hzn hz3 huz hzO
  exact (crSection_read hu hκ hψ hz hzn huz hz3 hzO.1 1).symm

end Cont

/-! ## 3. The values on the necks -/

namespace HolAtlas

variable {A : HolAtlas (E := E) X u} {J : AlmostComplexStructure E Q} {L : LocalAddition E Q}
  {β : ℝ → ℝ} {a : X.nodes → ℂ} {j' : AlmostComplexStructure E2 X.S} {η : Section E X} {δ : ℝ}

section Values

variable (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hδ : 0 ≤ δ) (hδ' : δ < 2 * Real.pi)
  (hη : SecClass 3 δ u η) (hS : A.IsSeparated)

include hu in
/-- The reading of `u` on a neck and its derivatives. -/
lemma hasFDerivAt_neckU (x : nodalPts X) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    ContDiffAt ℝ ∞ (A.neckU x) p ∧ ∀ v, fderiv ℝ (A.neckU x) p v =
      fderiv ℝ (fun z => A.neckQ x (u ((A.neck x).symm z))) (expPolar p)
        ((expPolar p • areaPLin) v) := by
  have ht := A.mem_neck_target (x := x) hp
  have hy := A.neckPt_mem (x := x) hp
  have h : A.neck x (A.neckPt x p) = expPolar p := (A.neck x).right_inv ht
  have h1 := contDiffAt_mapRead (A.neck_hol x) (A.neckQ_mem x) hy hu (A.neck_image x _ hy)
  rw [h] at h1
  refine ⟨ContDiffAt.comp p (g := fun z => A.neckQ x (u ((A.neck x).symm z))) h1
    contDiff_expPolar.contDiffAt, fun v => ?_⟩
  have h2 := ((h1.differentiableAt (by simp)).hasFDerivAt).comp p (areaP_hasFDerivAt_expPolar p)
  exact congrArg (fun T : ℝ × ℝ →L[ℝ] E => T v) h2.fderiv

include hu hδ hδ' hη hS in
/-- The reading of `η` on a neck and its derivatives. -/
lemma hasFDerivAt_nv (x : nodalPts X) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    ContDiffAt ℝ 1 (A.nv η x) p ∧ ∀ v, fderiv ℝ (A.nv η x) p v =
      fderiv ℝ (fun z => secRead u (A.neckQ x) η ((A.neck x).symm z)) (expPolar p)
        ((expPolar p • areaPLin) v) := by
  have ht := A.mem_neck_target (x := x) hp
  have hy := A.neckPt_mem (x := x) hp
  have h : A.neck x (A.neckPt x p) = expPolar p := (A.neck x).right_inv ht
  have h1 := contDiffAt_secRead (A.neck_hol x) (A.neckQ_mem x) hy hu hδ hδ' hη
    (neckPt_off hS hp) (A.neck_image x _ hy)
  rw [h] at h1
  refine ⟨ContDiffAt.comp p (g := fun z => secRead u (A.neckQ x) η ((A.neck x).symm z)) h1
    (contDiff_expPolar.contDiffAt.of_le (by simp)), fun v => ?_⟩
  have h2 := ((h1.differentiableAt (by simp)).hasFDerivAt).comp p (areaP_hasFDerivAt_expPolar p)
  exact congrArg (fun T : ℝ × ℝ →L[ℝ] E => T v) h2.fderiv

include hu hδ hδ' hη hS in
/-- **The value of the section over `S` on `∂_s`** in polar coordinates at a nodal point, where
`j' = j`. -/
theorem formVal_crSection (x : nodalPts X) {p : ℝ × ℝ} (hp : 0 ≤ p.1)
    (hO : vecAt u η (A.neckPt x p) ∈ L.O)
    (hj : j'.J (A.neckPt x p) = X.j.J (A.neckPt x p)) :
    A.formVal (crSection u J L j' η) x p =
      crTot J L (A.neckQ x) ((A.neckU x p, A.nv η x p),
        (fderiv ℝ (A.neckU x) p (1, 0), fderiv ℝ (A.nv η x) p (1, 0)),
        (fderiv ℝ (A.neckU x) p (0, 1), fderiv ℝ (A.nv η x) p (0, 1))) := by
  have ht := A.mem_neck_target (x := x) hp
  have hy := A.neckPt_mem (x := x) hp
  have h : A.neck x (A.neckPt x p) = expPolar p := (A.neck x).right_inv ht
  have h1 := contDiffAt_secRead (A.neck_hol x) (A.neckQ_mem x) hy hu hδ hδ' hη
    (neckPt_off hS hp) (A.neck_image x _ hy)
  have h2 := crSection_read (J := J) (j' := j') hu (A.neck_hol x) (A.neckQ_mem x) hy
    (neckPt_off hS hp) (A.neck_image x _ hy) (h1.differentiableAt (by simp)) hO (dPolar p)
  rw [strRead_of_eq (A.neck_hol x) hy hj, strRead_of_eq (A.neck_hol x) hy hj, h] at h2
  have e1 : dPolar p = (expPolar p • areaPLin) (1, 0) := by
    simp [dPolar, areaPLin_apply]; ring
  have e2 : Complex.I * dPolar p = (expPolar p • areaPLin) (0, 1) := by
    simp [dPolar, areaPLin_apply]; ring
  rw [formVal_apply, h2, e2, e1, (hasFDerivAt_neckU hu x hp).2, (hasFDerivAt_neckU hu x hp).2,
    (hasFDerivAt_nv hu hδ hδ' hη hS x hp).2, (hasFDerivAt_nv hu hδ hδ' hη hS x hp).2]
  rfl

end Values

/-! ## 4. The section over `S_a` -/

variable (A J L β a j' η) in
/-- **The domain of the local formulas.**  `Γ(exp_u η, u)` and `δ` are invertible, `j' = j` on the
coordinate discs at the nodal points, and for the glued sections on the necks `exp_{⊕u}(⊕η)` is defined and
stays in the chart of `Q` at the node, with `Γ` invertible. -/
structure CRAdmissible : Prop where
  transport : ∀ z, vecAt u η z ∈ transportUnits L J
  str : ∀ z, IsUnit (deltaMap X j' z)
  str_neck : ∀ x, ∀ z ∈ A.deep x 0, j'.J z = X.j.J z
  neck : ∀ x, a (nodeOf x) ≠ 0 → ∀ p : ℝ × ℝ, p.1 ∈ Icc 0 (lenAt a x) →
    (A.glueU β a x p, A.glueH β a η x p) ∈ General.exDom L (A.neckQ x) ∩ crDom J L (A.neckQ x)

lemma contDiffAt_glueVal (hβ : ContDiff ℝ ∞ β) {R ϑ : ℝ} {f g : ℝ × ℝ → E} {n : ℕ∞} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ n f p) (hg : ContDiffAt ℝ n g (R - p.1, ϑ - p.2)) :
    ContDiffAt ℝ n (glueVal β R ϑ f g) p := by
  have h1 : ContDiffAt ℝ n (fun p : ℝ × ℝ => βa β R p.1) p := by
    have : ContDiff ℝ ∞ (fun p : ℝ × ℝ => βa β R p.1) := by
      unfold Neck.βa; exact hβ.comp (contDiff_fst.sub contDiff_const)
    exact (this.of_le (by exact_mod_cast le_top)).contDiffAt
  have h2 : ContDiffAt ℝ n (fun p : ℝ × ℝ => g (R - p.1, ϑ - p.2)) p :=
    ContDiffAt.comp p (f := fun p : ℝ × ℝ => (R - p.1, ϑ - p.2)) hg
      ((contDiffAt_const.sub contDiffAt_fst).prodMk (contDiffAt_const.sub contDiffAt_snd))
  exact (h1.smul hf).add ((contDiffAt_const.sub h1).smul h2)

lemma lenAt_partner_sub {x : nodalPts X} {p : ℝ × ℝ} (hp : p.1 ∈ Icc 0 (lenAt a x)) :
    0 ≤ (lenAt a x - p.1, glTwist (a (nodeOf x)) - p.2).1 := sub_nonneg.2 hp.2

lemma glueVal_eventuallyEq (hβ : IsCutoff β) {R ϑ : ℝ} {f g : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hp : p.1 < R / 2 - 1) : glueVal β R ϑ f g =ᶠ[𝓝 p] f := by
  have : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.1 < R / 2 - 1 :=
    continuousAt_fst.eventually_lt continuousAt_const hp
  filter_upwards [this] with q hq
  rw [glueVal, Neck.βa_one hβ hq.le, one_smul, sub_self, zero_smul, add_zero]

section Glued

variable (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hm : ∀ x y, s(x, y) ∈ X.nodes → u x = u y)
  (hδ : 0 ≤ δ) (hδ' : δ < 2 * Real.pi) (hη : SecClass 3 δ u η) (hS : A.IsSeparated)
  (hA : A.DisjointNecks) (hβ : IsCutoff β) (hβ' : ContDiff ℝ ∞ β) (ha : ∀ n, ‖a n‖ < 1 / 2)

include hu hβ' in
lemma contDiffAt_glueU {x : nodalPts X} {p : ℝ × ℝ} (hp : p.1 ∈ Icc 0 (lenAt a x)) :
    ContDiffAt ℝ 1 (A.glueU β a x) p :=
  contDiffAt_glueVal (n := 1) hβ' ((hasFDerivAt_neckU hu x hp.1).1.of_le (by simp))
    ((hasFDerivAt_neckU hu (partner x) (lenAt_partner_sub hp)).1.of_le (by simp))

include hu hδ hδ' hη hS hβ' in
lemma contDiffAt_glueH {x : nodalPts X} {p : ℝ × ℝ} (hp : p.1 ∈ Icc 0 (lenAt a x)) :
    ContDiffAt ℝ 1 (A.glueH β a η x) p :=
  contDiffAt_glueVal (n := 1) hβ' (hasFDerivAt_nv hu hδ hδ' hη hS x hp.1).1
    (hasFDerivAt_nv hu hδ hδ' hη hS (partner x) (lenAt_partner_sub hp)).1

/-- On the neck the section is given by the coefficients `crFst`, `crSnd`. -/
lemma crNeck_eq_crTot (h : A.CRAdmissible J L β a j' η) {x : nodalPts X} (hx : a (nodeOf x) ≠ 0)
    {p : ℝ × ℝ} (hp : p.1 ∈ Icc 0 (lenAt a x)) : A.crNeck J L β a η x p =
      crTot J L (A.neckQ x) ((A.glueU β a x p, A.glueH β a η x p),
        (fderiv ℝ (A.glueU β a x) p (1, 0), fderiv ℝ (A.glueH β a η x) p (1, 0)),
        (fderiv ℝ (A.glueU β a x) p (0, 1), fderiv ℝ (A.glueH β a η x) p (0, 1))) :=
  (crTot_eq_crModel (A.neckQ_mem x) (h.neck x hx p hp).1).symm

include hu hδ hδ' hη hS hβ' in
/-- The section on a neck is continuous. -/
theorem continuousAt_crNeck (h : A.CRAdmissible J L β a j' η) {x : nodalPts X}
    (hx : a (nodeOf x) ≠ 0) {p : ℝ × ℝ} (hp : p.1 ∈ Icc 0 (lenAt a x)) :
    ContinuousWithinAt (A.crNeck J L β a η x) (Icc 0 (lenAt a x) ×ˢ univ) p := by
  have h1 := contDiffAt_glueU (A := A) (a := a) (x := x) hu hβ' hp
  have h2 := contDiffAt_glueH (A := A) (a := a) (x := x) hu hδ hδ' hη hS hβ' hp
  have hd := (h.neck x hx p hp).2
  have hz : ContinuousAt (fun p => (A.glueU β a x p, A.glueH β a η x p)) p :=
    h1.continuousAt.prodMk h2.continuousAt
  have hF : ContinuousAt (fun p => crFst J L (A.neckQ x) (A.glueU β a x p, A.glueH β a η x p)) p :=
    ContinuousAt.comp (g := crFst J L (A.neckQ x))
      (contDiffAt_crFst (A.neckQ_mem x) hd).continuousAt hz
  have hG : ContinuousAt (fun p => crSnd J L (A.neckQ x) (A.glueU β a x p, A.glueH β a η x p)) p :=
    ContinuousAt.comp (g := crSnd J L (A.neckQ x))
      (contDiffAt_crSnd (A.neckQ_mem x) hd).continuousAt hz
  have d1 := h1.continuousAt_fderiv (by simp)
  have d2 := h2.continuousAt_fderiv (by simp)
  have hmain := (hF.clm_apply ((d1.clm_apply (continuousAt_const (y := ((1 : ℝ), (0 : ℝ))))).prodMk
    (d2.clm_apply (continuousAt_const (y := ((1 : ℝ), (0 : ℝ))))))).add
    (hG.clm_apply ((d1.clm_apply (continuousAt_const (y := ((0 : ℝ), (1 : ℝ))))).prodMk
    (d2.clm_apply (continuousAt_const (y := ((0 : ℝ), (1 : ℝ)))))))
  exact hmain.continuousWithinAt.congr (fun q hq => crNeck_eq_crTot h hx hq.1)
    (crNeck_eq_crTot h hx hp)

include hu hδ hδ' hη hS hβ in
/-- **Near the boundary of the core the value on the neck is that of the section over `S`.** -/
theorem crNeck_eq_formVal (h : A.CRAdmissible J L β a j' η) {x : nodalPts X}
    (hx : a (nodeOf x) ≠ 0) {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hp' : p.1 < lenAt a x / 2 - 1) :
    A.crNeck J L β a η x p = A.formVal (crSection u J L j' η) x p := by
  have e1 : A.glueU β a x =ᶠ[𝓝 p] A.neckU x := glueVal_eventuallyEq hβ hp'
  have e2 : A.glueH β a η x =ᶠ[𝓝 p] A.nv η x := glueVal_eventuallyEq hβ hp'
  rw [crNeck_eq_crTot h hx ⟨hp, by linarith⟩, e1.fderiv_eq, e2.fderiv_eq, e1.eq_of_nhds,
    e2.eq_of_nhds]
  refine (formVal_crSection hu hδ hδ' hη hS x hp (h.transport _).1 (h.str_neck x _ ?_)).symm
  exact (neckPt_mem_deep hp).2 hp

include hu hm hδ hδ' hη hS hA hβ hβ' ha in
/-- **The Cauchy–Riemann section over `S_a` is a continuous `(0,1)`-form over `S_a`.** -/
theorem isGluedForm_gluedCR (h : A.CRAdmissible J L β a j' η) :
    A.IsGluedForm (ComplexAlong.of J hu) a (A.gluedCR J L β a j' η) := by
  have e : ∀ z ∈ A.glueCore a, (A.gluedCR J L β a j' η).1 z = crSection u J L j' η z :=
    fun z hz => if_pos hz
  have e2 : ∀ x, a (nodeOf x) ≠ 0 → ∀ p : ℝ × ℝ, p.1 ∈ Icc 0 (lenAt a x) →
      (A.gluedCR J L β a j' η).2 x p = A.crNeck J L β a η x p := fun x hx p hp => if_pos ⟨hx, hp⟩
  refine ⟨fun z hz _ v => ?_, fun z hz hzn κ hκ hzκ ψ hψ huz => ?_, fun z hz => ?_, fun x s t => ?_,
    fun x hx => ?_, fun x hx p hp => ?_, fun x hx t => ?_, fun z hz => if_neg hz,
    fun x p hp => if_neg hp⟩
  · rw [e z hz]; exact crSection_anti j' η z v
  · refine (continuousAt_crSection (J := J) (L := L) (j' := j') hu hδ hδ' hη hκ hψ hzκ hzn huz
      (h.transport z) (h.str z)).continuousWithinAt.congr (fun w hw => ?_) ?_
    · rw [formRead, formRead, e w hw]
    · rw [formRead, formRead, e z hz]
  · simp only [gluedCR, crSection_node hz, ite_self]
  · simp only [gluedCR, crNeck_periodic]
  · exact fun p hp => (continuousAt_crNeck hu hδ hδ' hη hS hβ' h hx hp.1).congr
      (fun q hq => e2 x hx q hq.1) (e2 x hx p hp.1)
  · rw [e2 x hx p hp, e2 (partner x) (by rwa [nodeOf_partner]) _
      (by rw [lenAt_partner]; exact ⟨sub_nonneg.2 hp.2, sub_le_self _ hp.1⟩)]
    exact crNeck_partner hβ hm η x p
  · have hR := four_lt_lenAt ha hx
    have hc := neckPt_zero_mem_glueCore (a := a) hA x t
    rw [e2 x hx _ ⟨le_rfl, by simp only; linarith⟩, crNeck_eq_formVal hu hδ hδ' hη hS hβ h hx le_rfl
      (by simp only; linarith), formVal_apply, formVal_apply, e _ hc]

include hu hm hδ hδ' hη hS hA hβ hβ' ha in
/-- **The first equation of (4.4)**: `⊕̂_a f̂ = Γ(⊕ exp_u η, ⊕u)⁻¹ ∘ ∂̄_J(⊕ exp_u η) ∘ δ⁻¹`. -/
theorem hatTotalGlue_filledCR (h : A.CRAdmissible J L β a j' η) :
    A.hatTotalGlue β a (A.filledCR J L β a (ComplexAlong.of J hu) j' η) =
      A.gluedCR J L β a j' η :=
  hatTotalGlue_filledCR_of hA ha hβ hm
    (isGluedForm_gluedCR hu hm hδ hδ' hη hS hA hβ hβ' ha h)

include hu hm hδ hδ' hη hS hA hβ hβ' ha in
/-- **The first equation of (4.3)** for the principal part `f` of the section. -/
theorem hatTotalGlue_localCR (h : A.CRAdmissible J L β a j' η) :
    A.hatTotalGlue β a (A.localCR J L β a (ComplexAlong.of J hu) j' η) =
      A.gluedCR J L β a j' η :=
  hatTotalGlue_hatUnglue hA ha hβ
    (isGluedForm_gluedCR hu hm hδ hδ' hη hS hA hβ hβ' ha h)

include hu hm hδ hδ' hη hS hA hβ hβ' ha in
/-- The principal part `f` is a continuous `(0,1)`-form. -/
theorem isForm_localCR (h : A.CRAdmissible J L β a j' η) :
    IsForm (ComplexAlong.of J hu) (A.localCR J L β a (ComplexAlong.of J hu) j' η) :=
  isForm_hatUnglue hA ha hβ (isGluedForm_gluedCR hu hm hδ hδ' hη hS hA hβ hβ' ha h)
    hu.continuous

variable {σ : ℝ} {T : Set X.S}

include hu hm hδ hδ' hη hS hA hβ hβ' in
/-- **The second equation of (4.4)**: `⊖̂_a f̂ (∂_s) = (∂_s + J(u(x)) ∂_t) ⊖_a η`. -/
theorem hatAntiGlue_filledCR (hD : A.DeepNecks σ T) (hs : SmallFor σ a)
    (h : A.CRAdmissible J L β a j' η) {x : nodalPts X} (hx : a (nodeOf x) ≠ 0) (p : ℝ × ℝ) :
    A.hatAntiGlue β a (A.filledCR J L β a (ComplexAlong.of J hu) j' η) x p =
      A.antiCR J β a η x p :=
  hatAntiGlue_filledCR_of hD hs hA hβ hu.continuous hm
    (isGluedForm_gluedCR hu hm hδ hδ' hη hS hA hβ hβ' (fun n => (hs n).1) h) hx p

include hu hm hδ hδ' hη hS hA hβ hβ' in
/-- **The second equation of (4.3)**: `⊖̂_a f = 0`. -/
theorem hatAntiGlue_localCR (hD : A.DeepNecks σ T) (hs : SmallFor σ a)
    (h : A.CRAdmissible J L β a j' η) {x : nodalPts X} (hx : a (nodeOf x) ≠ 0) (p : ℝ × ℝ) :
    A.hatAntiGlue β a (A.localCR J L β a (ComplexAlong.of J hu) j' η) x p = 0 := by
  have ha : ∀ n, ‖a n‖ < 1 / 2 := fun n => (hs n).1
  have h1 := isGluedForm_gluedCR hu hm hδ hδ' hη hS hA hβ hβ' ha h
  exact (projForm_eq_self_iff_antiGlue hA hβ hD hs
    (isForm_localCR hu hm hδ hδ' hη hS hA hβ hβ' ha h)).1
    (projForm_hatUnglue hA hβ h1 hD hs hu.continuous) x hx p

end Glued

end HolAtlas

end GWMemoir.General
