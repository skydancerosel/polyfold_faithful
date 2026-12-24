import GWMemoir.General.PatchForms

/-!
# Covers by patches in which the complex structure is nearly constant

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.3 (pp. 105–117): finitely
many patches with a smooth partition of unity.  On every patch the complex structure `𝒥` along `u`,
read in the chart of `Q`, is conjugate to a constant one by a smooth gauge.

* `exists_patch`: patches around every point, as small as one likes.
* `CRPatch 𝒥`: a patch with a constant structure `J₀` for which the gauge
  `Φ(y) = ½ (1 - 𝒥(y) J₀)` is invertible, and `𝒥 = J₀` at the nodal point;
  `CRPatch.mat_gauge`: `𝒥 Φ = Φ J₀`; `CRPatch.gauge_node`: `Φ = 1` at the nodal point.
* `CRCover 𝒥`, **`exists_crCover`**: finite covers with a partition of unity and cut-offs.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open HolAtlas P1soHolChart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

/-- The translate of a holomorphic coordinate. -/
def shiftChart (κ : OpenPartialHomeomorph X.S ℂ) (c : ℂ) : OpenPartialHomeomorph X.S ℂ :=
  κ.trans (Homeomorph.addRight c).toOpenPartialHomeomorph

lemma shiftChart_apply (κ : OpenPartialHomeomorph X.S ℂ) (c : ℂ) (y : X.S) :
    shiftChart κ c y = κ y + c := rfl

lemma shiftChart_source (κ : OpenPartialHomeomorph X.S ℂ) (c : ℂ) :
    (shiftChart κ c).source = κ.source := by simp [shiftChart]

lemma shiftChart_symm (κ : OpenPartialHomeomorph X.S ℂ) (c z : ℂ) :
    (shiftChart κ c).symm z = κ.symm (z - c) := by
  rw [sub_eq_add_neg]; rfl

lemma shiftChart_target (κ : OpenPartialHomeomorph X.S ℂ) (c z : ℂ) :
    z ∈ (shiftChart κ c).target ↔ z - c ∈ κ.target := by
  have h : (Homeomorph.addRight c).symm z = z - c := by rw [sub_eq_add_neg]; rfl
  simp [shiftChart, h]

lemma isHol_shiftChart {κ : OpenPartialHomeomorph X.S ℂ} (hκ : P1soHolChart X κ) (c : ℂ) :
    P1soHolChart X (shiftChart κ c) := by
  have hsm : ∀ y ∈ κ.source, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ (shiftChart κ c) y := fun y hy =>
    (hκ.smooth y hy).add contMDiffAt_const
  refine ⟨fun y hy => hsm y (by rwa [shiftChart_source] at hy), fun z hz => ?_, fun y hy v => ?_⟩
  · have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ => z - c) z :=
      (contDiffAt_id.sub contDiffAt_const).contMDiffAt
    refine (ContMDiffAt.comp z (hκ.smooth_symm _ ((shiftChart_target κ c z).1 hz))
      h1).congr_of_eventuallyEq (Eventually.of_forall fun w => shiftChart_symm κ c w)
  · rw [shiftChart_source] at hy
    have h1 : X.areaMD (shiftChart κ c) y = X.areaMD κ y := by
      have h2 := (hκ.mdiff hy).hasMFDerivAt
      have h3 : HasFDerivAt (fun z : ℂ => z + c) (ContinuousLinearMap.id ℝ ℂ) (κ y) :=
        (hasFDerivAt_id _).add_const c
      have h4 := HasMFDerivAt.comp y h3.hasMFDerivAt h2
      exact h4.mfderiv.trans (ContinuousLinearMap.id_comp _)
    rw [h1]; exact hκ.holo y hy v

/-- **Patches around every point**, as small as one likes. -/
theorem exists_patch (hu : Continuous u) (y : X.S) {U : Set X.S} (hU : U ∈ 𝓝 y) :
    ∃ a : Patch E u, y ∈ a.κ.source ∧ a.κ.source ⊆ U ∧ a.ψ = chartAt E (u y) ∧
      ∀ x ∈ a.κ.source, x ∈ nodalPts X → x = y := by
  obtain ⟨κ, hκ, hy, h0⟩ := p1so_exists_holChart X y
  set S : Set X.S := interior (U ∩ (u ⁻¹' (chartAt E (u y)).source ∩ (nodalPts X \ {y})ᶜ)) ∩
    (κ.source ∩ κ ⁻¹' Metric.ball 0 1)
  have hS : IsOpen S := isOpen_interior.inter (κ.isOpen_inter_preimage Metric.isOpen_ball)
  have hyS : y ∈ S := by
    refine ⟨mem_interior_iff_mem_nhds.2 (inter_mem hU (inter_mem (hu.continuousAt.preimage_mem_nhds
      ((chartAt E (u y)).open_source.mem_nhds (mem_chart_source E (u y)))) ?_)), hy, ?_⟩
    · exact ((finite_nodalPts X).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
        fun h => h.2 rfl
    · rw [mem_preimage, h0]; exact Metric.mem_ball_self one_pos
  have hSs : ∀ z ∈ S, z ∈ U ∧ u z ∈ (chartAt E (u y)).source ∧ (z ∈ nodalPts X → z = y) ∧
      ‖κ z‖ < 1 := fun z hz => by
    obtain ⟨h1, h2, h3⟩ := interior_subset hz.1
    exact ⟨h1, h2, fun h => by_contra fun hne => h3 ⟨h, hne⟩, mem_ball_zero_iff.1 hz.2.2⟩
  set κ' := scaledChart κ 1 one_pos S hS
  have hκ' : P1soHolChart X κ' := isHol_scaledChart hκ
  have hs : κ'.source = κ.source ∩ S := scaledChart_source
  have hv : ∀ z, κ' z = κ z := fun z => by rw [scaledChart_apply]; simp
  by_cases hyn : y ∈ nodalPts X
  · refine ⟨⟨κ', hκ', chartAt E (u y), HolAtlas.chartAt_mem _, fun z hz => ?_, fun z hz => ?_⟩,
      ?_, fun z hz => ?_, rfl, fun z hz => ?_⟩
    · rw [hs] at hz; exact (hSs z hz.2).2.1
    · rw [hs] at hz
      rw [hv]
      refine ⟨fun h => ?_, fun h => by rw [(hSs z hz.2).2.2.1 h, h0]⟩
      rwa [κ.injOn hz.1 hy (h.trans h0.symm)]
    · change y ∈ κ'.source; rw [hs]; exact ⟨hy, hyS⟩
    · change z ∈ κ'.source at hz; rw [hs] at hz; exact (hSs z hz.2).1
    · change z ∈ κ'.source at hz; rw [hs] at hz; exact (hSs z hz.2).2.2.1
  · have hno : ∀ z ∈ S, z ∉ nodalPts X := fun z hz h => hyn ((hSs z hz).2.2.1 h ▸ h)
    refine ⟨⟨shiftChart κ' 2, isHol_shiftChart hκ' 2, chartAt E (u y), HolAtlas.chartAt_mem _,
      fun z hz => ?_, fun z hz => ?_⟩, ?_, fun z hz => ?_, rfl, fun z hz hzn => ?_⟩
    · rw [shiftChart_source, hs] at hz; exact (hSs z hz.2).2.1
    · rw [shiftChart_source, hs] at hz
      refine ⟨fun h => ?_, fun h => absurd h (hno z hz.2)⟩
      rw [shiftChart_apply, hv] at h
      have h1 := (hSs z hz.2).2.2.2
      rw [eq_neg_of_add_eq_zero_left h] at h1
      norm_num at h1
    · change y ∈ (shiftChart κ' 2).source; rw [shiftChart_source, hs]; exact ⟨hy, hyS⟩
    · change z ∈ (shiftChart κ' 2).source at hz; rw [shiftChart_source, hs] at hz
      exact (hSs z hz.2).1
    · change z ∈ (shiftChart κ' 2).source at hz; rw [shiftChart_source, hs] at hz
      exact absurd hzn (hno z hz.2)

/-! ## The gauge -/

/-- `Φ = ½ (1 - M J₀)`. -/
def gaugeMap (M J₀ : E →L[ℝ] E) : E →L[ℝ] E :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ E - M.comp J₀)

lemma gaugeMap_apply (M J₀ : E →L[ℝ] E) (v : E) :
    gaugeMap M J₀ v = (1 / 2 : ℝ) • (v - M (J₀ v)) := rfl

lemma gaugeMap_comm {M J₀ : E →L[ℝ] E} (hM : ∀ v, M (M v) = -v) (hJ : ∀ v, J₀ (J₀ v) = -v)
    (v : E) : M (gaugeMap M J₀ v) = gaugeMap M J₀ (J₀ v) := by
  rw [gaugeMap_apply, gaugeMap_apply, hJ, map_smul, map_sub, hM, map_neg]
  congr 1; abel

lemma gaugeMap_self {J₀ : E →L[ℝ] E} (hJ : ∀ v, J₀ (J₀ v) = -v) :
    gaugeMap J₀ J₀ = ContinuousLinearMap.id ℝ E := by
  ext v
  rw [gaugeMap_apply, hJ, ContinuousLinearMap.id_apply, sub_neg_eq_add, ← two_smul ℝ v, smul_smul]
  norm_num

lemma contDiff_gaugeMap (J₀ : E →L[ℝ] E) : ContDiff ℝ ∞ fun M => gaugeMap M J₀ := by
  have h : ContDiff ℝ ∞ fun M : E →L[ℝ] E => ContinuousLinearMap.id ℝ E - M.comp J₀ :=
    contDiff_const.sub (contDiff_id.clm_comp contDiff_const)
  exact h.const_smul (1 / 2 : ℝ)

variable (JJ : ComplexAlong (E := E) u)

/-- **A patch with a gauge**: `Φ = ½ (1 - 𝒥 J₀)` is invertible for a constant structure `J₀`. -/
structure CRPatch extends Patch E u where
  /-- The constant complex structure. -/
  J₀ : E →L[ℝ] E
  sq : ∀ v, J₀ (J₀ v) = -v
  unit : ∀ y ∈ κ.source, IsUnit (gaugeMap (JJ.mat ψ y) J₀)
  node_J : ∀ y ∈ κ.source, y ∈ nodalPts X → JJ.mat ψ y = J₀

variable {JJ}

namespace CRPatch

variable (a : CRPatch JJ)

/-- `𝒥` read in the chart of `Q`. -/
def M (y : X.S) : E →L[ℝ] E := JJ.mat a.ψ y

/-- The gauge `Φ`. -/
def Φ (y : X.S) : E →L[ℝ] E := gaugeMap (a.M y) a.J₀

/-- The inverse `Φ⁻¹` of the gauge. -/
def Φi (y : X.S) : E →L[ℝ] E := Ring.inverse (a.Φ y)

variable {a} {y : X.S}

lemma M_sq (hy : y ∈ a.κ.source) (v : E) : a.M y (a.M y v) = -v :=
  JJ.mat_sq a.mem (a.image y hy) v

/-- `𝒥 Φ = Φ J₀`. -/
lemma mat_gauge (hy : y ∈ a.κ.source) (v : E) : a.M y (a.Φ y v) = a.Φ y (a.J₀ v) :=
  gaugeMap_comm (M_sq hy) a.sq v

lemma Φ_Φi (hy : y ∈ a.κ.source) (v : E) : a.Φ y (a.Φi y v) = v := by
  have := congrArg (fun L : E →L[ℝ] E => L v) (Ring.mul_inverse_cancel _ (a.unit y hy))
  exact this

lemma Φi_Φ (hy : y ∈ a.κ.source) (v : E) : a.Φi y (a.Φ y v) = v := by
  have := congrArg (fun L : E →L[ℝ] E => L v) (Ring.inverse_mul_cancel _ (a.unit y hy))
  exact this

lemma gauge_node (hy : y ∈ a.κ.source) (hyn : y ∈ nodalPts X) :
    a.Φ y = ContinuousLinearMap.id ℝ E := by
  rw [Φ, M, a.node_J y hy hyn, gaugeMap_self a.sq]

lemma Φi_node (hy : y ∈ a.κ.source) (hyn : y ∈ nodalPts X) :
    a.Φi y = ContinuousLinearMap.id ℝ E := by
  rw [Φi, gauge_node hy hyn]; exact Ring.inverse_one _

/-- `J₀ Φ⁻¹ = Φ⁻¹ 𝒥`. -/
lemma gauge_mat (hy : y ∈ a.κ.source) (v : E) : a.J₀ (a.Φi y v) = a.Φi y (a.M y v) := by
  have h1 := mat_gauge hy (a.Φi y v)
  rw [Φ_Φi hy] at h1
  rw [h1, Φi_Φ hy]

lemma smoothNear_M (hu : Continuous u) (hy : y ∈ a.κ.source) : SmoothNear a.M y :=
  Patch.smoothNear_mat (a := a.toPatch) hu hy

lemma smoothNear_Φ (hu : Continuous u) (hy : y ∈ a.κ.source) : SmoothNear a.Φ y :=
  (smoothNear_M hu hy).mono fun z hz =>
    ((contDiff_gaugeMap a.J₀).contMDiff.contMDiffAt (x := a.M z)).comp z hz

lemma smoothNear_Φi (hu : Continuous u) (hy : y ∈ a.κ.source) : SmoothNear a.Φi y := by
  filter_upwards [smoothNear_Φ hu hy, a.κ.open_source.mem_nhds hy] with z hz hzs
  obtain ⟨w, hw⟩ := a.unit z hzs
  have h1 : ContDiffAt ℝ ∞ Ring.inverse (a.Φ z) := by
    have := contDiffAt_ringInverse ℝ (n := ∞) w
    rwa [hw] at this
  exact h1.contMDiffAt.comp z hz

end CRPatch

/-- **Patches with a gauge around every point.** -/
theorem exists_crPatch (hu : Continuous u) (JJ : ComplexAlong (E := E) u) (y : X.S) :
    ∃ a : CRPatch JJ, y ∈ a.κ.source := by
  set ψ := chartAt E (u y)
  set J₀ := JJ.mat ψ y
  have hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q := HolAtlas.chartAt_mem _
  have hy : u y ∈ ψ.source := mem_chart_source E _
  have hJ : ∀ v, J₀ (J₀ v) = -v := JJ.mat_sq hψ hy
  have h1 : ContinuousAt (fun z => gaugeMap (JJ.mat ψ z) J₀) y :=
    (contDiff_gaugeMap J₀).continuous.continuousAt.comp (JJ.smoothNear_mat hu hψ hy).continuousAt
  have h2 : {z | IsUnit (gaugeMap (JJ.mat ψ z) J₀)} ∈ 𝓝 y := by
    refine h1.preimage_mem_nhds (Units.isOpen.mem_nhds ?_)
    change IsUnit (gaugeMap J₀ J₀)
    rw [gaugeMap_self hJ]; exact isUnit_one
  obtain ⟨a, h3, h4, h5, h6⟩ := exists_patch (E := E) hu y h2
  refine ⟨⟨a, J₀, hJ, fun z hz => ?_, fun z hz hzn => ?_⟩, h3⟩
  · rw [h5]; exact h4 hz
  · rw [h5, h6 z hz hzn]

variable (JJ) in
/-- **A finite cover by patches with gauges**, with a partition of unity `ρ` and cut-offs `χ = 1` on
the support of `ρ`. -/
structure CRCover where
  ι : Type
  [fin : Fintype ι]
  /-- The patches. -/
  a : ι → CRPatch JJ
  /-- The partition of unity. -/
  ρ : ι → X.S → ℝ
  /-- The cut-offs. -/
  χ : ι → X.S → ℝ
  smooth_ρ : ∀ i, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (ρ i)
  smooth_χ : ∀ i, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (χ i)
  sum_ρ : ∀ y, ∑ i, ρ i y = 1
  supp_ρ : ∀ i, tsupport (ρ i) ⊆ (a i).κ.source
  supp_χ : ∀ i, tsupport (χ i) ⊆ (a i).κ.source
  χ_one : ∀ i, ∀ y ∈ tsupport (ρ i), ∀ᶠ z in 𝓝 y, χ i z = 1

attribute [instance] CRCover.fin

/-- **There are such covers.** -/
theorem exists_crCover (hu : Continuous u) (JJ : ComplexAlong (E := E) u) :
    Nonempty (CRCover JJ) := by
  classical
  choose a ha using exists_crPatch hu JJ
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y => (a y).κ.source)
    (fun y => (a y).κ.open_source) (fun y _ => mem_iUnion.2 ⟨y, ha y⟩)
  have ht' : (univ : Set X.S) ⊆ ⋃ i : t, (a i.1).κ.source := fun y hy => by
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (ht hy)
    exact mem_iUnion.2 ⟨⟨z, hz⟩, hyz⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E2) isClosed_univ
    (fun i : t => (a i.1).κ.source) (fun i => (a i.1).κ.open_source) ht'
  choose χ h1 h2 h3 using fun i : t => exists_cut (X := X) (isClosed_tsupport (ρ i))
    (a i.1).κ.open_source (hρ i)
  refine ⟨⟨t, fun i => a i.1, fun i => ρ i, χ, fun i => (ρ i).contMDiff, h1, fun y => ?_, hρ, h3,
    h2⟩⟩
  have := ρ.sum_eq_one (mem_univ y)
  rwa [finsum_eq_sum_of_fintype] at this

end GWMemoir.General
