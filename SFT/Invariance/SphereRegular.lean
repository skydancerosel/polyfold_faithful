import SFT.Invariance.SheetSurj
import SFT.Invariance.RegularValue
import SFT.Invariance.SphereSolutions

/-!
# Regular values of the marked sphere for the solutions with one floor

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 15; Milnor, *Topology from the Differentiable Viewpoint*, §3.

Let `Λ` be a multisection over a set `𝒰` of buildings with a marked sphere, in general position. The value of the marked sphere is a smooth map from the space of the solutions to `Q`; here the solutions of all indices are considered.

* **`IsSphereRegular`**: `q` is a regular value of this map on the solutions with one floor: at every such solution over `q` the derivative of the value maps the kernel of every operator of the linearization onto `T_qQ`;
* **`dense_isSphereRegular`**, `exists_isSphereRegular`: if the solutions form a compact set, then the regular values are dense, by Sard's theorem.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace MeasureTheory Module
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation Polyfold.MPolyfold

noncomputable section

namespace SFT

open Building ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-- **A regular value `q` of the marked sphere on the solutions with one floor.** In a chart `Φ` of `Q` at `q`: over every solution with one floor and the value `q` there is an object at which the derivative of `Φ(value)` maps the kernel of every operator of the linearization `T(∂̄_J̃, Λ)` onto `E`. -/
def IsSphereRegular (R : CRRep δ) (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) (q : Q) : Prop :=
  ∃ (q₁ : Q) (Φ : Q → E) (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ), q ∈ (chartAt E q₁).source ∧ (∀ᶠ q' in 𝓝 q, Φ q' = extChartAt 𝓘(ℝ, E) q₁ q') ∧
    ∀ α : Building H 3 (δ.δ 0).δ, α.IsMarked → IsSolutionFor 𝒰 Λ α → α.data.top = 0 → α.HasMarkValue q → ∃ x : R.S.A.X.PObj.Level 1, R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α ∧ ∀ L ∈ branchOps R Λ x, dMark R hΦ '' kerCarrier L = univ

variable {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hΛ : (ebClass R).IsOver (R.over 𝒰) (pullΛ R Λ))
  (hgp : ∀ x, R.g x ∈ 𝒰 → 0 < pullΛ R Λ (R.F x) → IsInGeneralPositionAt R.F (pullΛ R Λ) x)

include hn hR hΛ hgp in
/-- **Regular values near a solution.** -/
theorem exists_null_sphereRegular_near [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {Φ : Q → E} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ) {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) :
    ∃ O ∈ @nhds (BldSpace δ) _ (buildingClass δ α), ∃ Z : Set E, μ Z = 0 ∧ ∀ γ : Building H 3 (δ.δ 0).δ, buildingClass δ γ ∈ O → γ.IsMarked → IsSolutionFor 𝒰 Λ γ → γ.data.top = 0 → ∀ q : Q, γ.HasMarkValue q → Φ q ∉ Z →
      ∃ x : R.S.A.X.PObj.Level 1, R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ γ ∧ ∀ L ∈ branchOps R Λ x, dMark R hΦ '' kerCarrier L = univ := by
  classical
  obtain ⟨hF, hft⟩ := isTameFredholm_rep hn hR
  obtain ⟨x, hx⟩ := surjective_g R (buildingClass δ α)
  have hpos : 0 < pullΛ R Λ (R.F x) := by rw [pullΛ_section hR hF.1.1.1 Λ hx]; exact hα.2
  have hxU : R.g x ∈ 𝒰 := hx ▸ hα.1
  obtain ⟨K⟩ := exists_kernelBranching hF hft (isGoodPositionAt_of_hasRepNear hF hft ((ebClass R).hasRepNear (hΛ.2 x hxU)) hpos (hgp x hxU hpos))
  have key : ∀ a : K.ι, ∃ O : Set R.S.A.Obj, IsOpen O ∧ x ∈ O ∧ ∃ Z : Set E, μ Z = 0 ∧ ∀ y ∈ K.M a, y ∈ O → R.S.A.X.PObj.degIndex y = 0 → (markVal R Φ y).down ∉ Z → dMark R hΦ '' R.S.A.X.PObj.submanifoldTangent (K.M a) y = univ := fun a => by
    let _ := R.S.A.X.PObj.paracompactSpace_subtype (K.M a)
    have hd := K.isSubmanifoldOfDim a
    exact exists_null_surjOn (hd.hasCornerStructureOfDim_of_hasTameInducedStructure (K.hasTameInducedStructure a)) (isScSmoothMap_markVal (R := R) hΦ) μ hd.1 (K.mem_M a)
  choose O hO hxO Z hZ0 hZ using key
  refine ⟨R.g '' (K.U ∩ ⋂ a, O a), (isOpen_image_g R (K.isOpen_U.inter (isOpen_iInter_of_finite hO))).mem_nhds ⟨x, ⟨K.mem_U, mem_iInter.2 hxO⟩, hx⟩, ⋃ a, Z a, measure_iUnion_null hZ0, ?_⟩
  rintro γ ⟨y, ⟨hyU, hyO⟩, hy⟩ hm hγ h0 q hq hqZ
  have hypos : 0 < pullΛ R Λ (R.F y) := by rw [pullΛ_section hR hF.1.1.1 Λ hy]; exact hγ.2
  have hyrep := (ebClass R).hasRepNear (hΛ.2 y (show R.g y ∈ 𝒰 from hy ▸ hγ.1))
  have hys : y ∈ R.S.A.X.PObj.smoothSet := mem_smoothSet_of_mem_scaledSol hF.2 hyrep (Θ := {1}) ((mem_scaledSol_one hF.1.1.1).2 hypos)
  have hy1 : y ∈ R.S.A.X.PObj.levelSet 1 := mem_iInter.1 hys 1
  have hval : (markVal R Φ y).down = Φ q := by
    change markMeanC Φ (R.g y) = _
    rw [hy, markMeanC_buildingClass]
    exact hq.markMean_eq hm.marks Φ
  have h3 := R.S.A.X.PObj.levelVal_levelMk 1 y hy1
  refine ⟨R.S.A.X.PObj.levelMk 1 y hy1, by rw [h3, hy], fun L hL => ?_⟩
  obtain ⟨a, ha, hLt⟩ := exists_sheet_of_mem_support hF K (by rw [h3]; exact hyU) (by rw [h3]; exact hys) hL
  rw [← hLt]
  rw [h3] at ha ⊢
  exact hZ a y ha (mem_iInter.1 hyO a) ((degIndex_eq_top hy).trans h0) (by rw [hval]; exact fun h2 => hqZ (mem_iUnion.2 ⟨a, h2⟩))

/-- A set of solutions, if all solutions form a compact set, is a Lindelöf space. -/
theorem isLindelof_of_isCompact {K S : Set (BldSpace δ)} (hK : IsCompact K) (hS : S ⊆ K) : IsLindelof S := by
  have : MetrizableSpace (BldSpace δ) := (buildingsData δ).metrizable
  let _ := metrizableSpaceMetric (BldSpace δ)
  have h1 : SecondCountableTopology S := (hK.isSeparable.mono hS).secondCountableTopology
  exact isLindelof_iff_lindelofSpace.2 inferInstance

include hn hR hΛ hgp in
/-- **The regular values are dense.** -/
theorem dense_isSphereRegular {d : DiscFam δ} (hK : IsCompact (ClassData.sols ⟨𝒰, 𝒰, Λ, d⟩)) : Dense {q : Q | IsSphereRegular R 𝒰 Λ q} := by
  classical
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  refine dense_iff_inter_open.2 fun O hO ⟨q₁, hq₁⟩ => ?_
  obtain ⟨Φ, hΦ, hΦq⟩ := exists_contMDiff_eq_extChartAt (E := E) q₁
  let μ : Measure E := Measure.addHaar
  let 𝒮 : Set (BldSpace δ) := {z | ∃ α : Building H 3 (δ.δ 0).δ, buildingClass δ α = z ∧ IsSolutionFor 𝒰 Λ α}
  have h𝒮 : IsLindelof 𝒮 := isLindelof_of_isCompact (hK.image continuous_fst) fun z ⟨α, h1, h2⟩ => ⟨(z, 1), h1 ▸ ClassData.mem_sols_one.2 h2, rfl⟩
  have key : ∀ z : 𝒮, _ := fun z => exists_null_sphereRegular_near hn hR hΛ hgp μ hΦ z.2.choose_spec.2
  choose O' hO' Z hZ0 hZ using key
  obtain ⟨t, ht, hts, hcov⟩ := h𝒮.elim_nhds_subcover (fun z => if hz : z ∈ 𝒮 then O' ⟨z, hz⟩ else univ) fun z hz => by
    rw [dif_pos hz]
    have h1 := hO' ⟨z, hz⟩
    rwa [hz.choose_spec.1] at h1
  have hnull : μ (⋃ z ∈ t, if hz : z ∈ 𝒮 then Z ⟨z, hz⟩ else ∅) = 0 := (measure_biUnion_null_iff ht).2 fun z hz => by
    rw [dif_pos (hts z hz)]; exact hZ0 _
  obtain ⟨W, hW, hWo, hq₁W⟩ := eventually_nhds_iff.1 hΦq
  have h3 : extChartAt 𝓘(ℝ, E) q₁ '' (O ∩ (W ∩ (chartAt E q₁).source)) ∈ 𝓝 (extChartAt 𝓘(ℝ, E) q₁ q₁) :=
    extChartAt_image_nhds_mem_nhds_of_boundaryless (I := 𝓘(ℝ, E)) (x := q₁) (inter_mem (hO.mem_nhds hq₁) (inter_mem (hWo.mem_nhds hq₁W) ((chartAt E q₁).open_source.mem_nhds (mem_chart_source E q₁))))
  by_contra hno
  refine (Measure.measure_pos_of_mem_nhds μ h3).ne' (measure_mono_null ?_ hnull)
  rintro _ ⟨q, ⟨hqO, hqW, hqs⟩, rfl⟩
  by_contra h5
  refine hno ⟨q, hqO, q₁, Φ, hΦ, hqs, eventually_nhds_iff.2 ⟨W, hW, hWo, hqW⟩, fun γ hm hγ h0 hq => ?_⟩
  obtain ⟨z, hz, h1⟩ := mem_iUnion₂.1 (hcov ⟨γ, rfl, hγ⟩)
  rw [dif_pos (hts z hz)] at h1
  refine hZ ⟨z, hts z hz⟩ γ h1 hm hγ h0 q hq fun h2 => h5 (mem_iUnion₂.2 ⟨z, hz, ?_⟩)
  rw [dif_pos (hts z hz), ← hW q hqW]
  exact h2

include hn hR hΛ hgp in
/-- **There is a regular value.** -/
theorem exists_isSphereRegular [Nonempty Q] {d : DiscFam δ} (hK : IsCompact (ClassData.sols ⟨𝒰, 𝒰, Λ, d⟩)) : ∃ q : Q, IsSphereRegular R 𝒰 Λ q := (dense_isSphereRegular hn hR hΛ hgp hK).nonempty

end SFT
