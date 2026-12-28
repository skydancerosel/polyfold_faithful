import SFT.MarkedInvariance.SphereSheets
import SFT.MarkedInvariance.SphereParam
import SFT.MarkedInvariance.SheetSlice

/-!
# Products of sets of values and of normalized classes, in the coordinates

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §9.5.

* `measurableSet_valueChart_image`: the image of a Borel set of values under the chart of `Q` is a Borel set.
* `SphereCoords.mem_valueSet_iff`, `mem_normalSet_iff`: the conditions `q(y) ∈ V`, `y° ∈ S` in the coordinates (value of the sphere, rest).
* **`SphereCoords.exists_box`**: near `x₀` the set `{y | q(y) ∈ V, y° ∈ S}` is a product `V × S'` in the coordinates, on the solutions.
* `partInteg_congr`: the integral over a sheet depends only on the part of the set on the sheet.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15 Polyfold.MPolyfold
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

universe u

namespace SFT

open NodedSurface Building

theorem borel_inter_preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {D : Set X} (hD : MeasurableSet[borel X] D) {f : X → Y} (hf : ContinuousOn f D) {S : Set Y} (hS : MeasurableSet[borel Y] S) : MeasurableSet[borel X] (D ∩ f ⁻¹' S) := by
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  let _ : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have h1 : MeasurableSet (D.restrict f ⁻¹' S) := (continuousOn_iff_continuous_restrict.1 hf).measurable hS
  have h2 : D ∩ f ⁻¹' S = Subtype.val '' (D.restrict f ⁻¹' S) := by
    ext x
    exact ⟨fun ⟨a, b⟩ => ⟨⟨x, a⟩, b, rfl⟩, fun ⟨y, hy, hyx⟩ => hyx ▸ ⟨y.2, hy⟩⟩
  rw [h2]
  exact MeasurableSet.subtype_image hD h1

theorem partInteg_congr {A : EP.{u}} {n : ℕ} (hn : n ≠ 0) {N : Set A.Obj} (o : A.X.PObj.SubmanifoldOrientation N n) (α : A.X.epForms n) (y₀ y₁ : A.X.PObj.Level 1) {D D' : Set A.Obj} (h : ∀ a ∈ N, a ∈ D ↔ a ∈ D') : partInteg N o α y₀ D = partInteg N o α y₁ D' := by
  rw [partInteg, partInteg, if_neg hn, if_neg hn, show D ∩ N = D' ∩ N from ext fun a => ⟨fun ha => ⟨(h a ha.2).1 ha.1, ha.2⟩, fun ha => ⟨(h a ha.2).2 ha.1, ha.2⟩⟩]

section Chart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] {k : ℕ}

theorem continuousOn_valueChart (e : E ≃L[ℝ] Par k) (q₁ : Q) : ContinuousOn (valueChart e q₁) (chartAt E q₁).source := by
  have h := continuousOn_extChartAt (I := 𝓘(ℝ, E)) q₁
  rw [extChartAt_source] at h
  exact e.continuous.comp_continuousOn h

theorem measurableSet_valueChart_image (e : E ≃L[ℝ] Par k) (q₁ : Q) {V : Set Q} (hV : V ⊆ (chartAt E q₁).source) (mV : MeasurableSet[borel Q] V) : MeasurableSet (valueChart e q₁ '' V) := by
  have hO : IsOpen (e.symm ⁻¹' (extChartAt 𝓘(ℝ, E) q₁).target) := (isOpen_extChartAt_target q₁).preimage e.symm.continuous
  have h1 : ContinuousOn (fun t => (extChartAt 𝓘(ℝ, E) q₁).symm (e.symm t)) (e.symm ⁻¹' (extChartAt 𝓘(ℝ, E) q₁).target) := (continuousOn_extChartAt_symm q₁).comp e.symm.continuous.continuousOn fun _ ht => ht
  have h2 := borel_inter_preimage (X := Par k) (by rw [← BorelSpace.measurable_eq]; exact hO.measurableSet) h1 mV
  rw [← BorelSpace.measurable_eq] at h2
  convert h2 using 1
  ext t
  constructor
  · rintro ⟨q, hq, rfl⟩
    have h3 : q ∈ (extChartAt 𝓘(ℝ, E) q₁).source := by rw [extChartAt_source]; exact hV hq
    refine ⟨?_, ?_⟩
    · change e.symm (e _) ∈ (extChartAt 𝓘(ℝ, E) q₁).target
      rw [e.symm_apply_apply]; exact (extChartAt 𝓘(ℝ, E) q₁).map_source h3
    · change (extChartAt 𝓘(ℝ, E) q₁).symm (e.symm (e _)) ∈ V
      rw [e.symm_apply_apply, (extChartAt 𝓘(ℝ, E) q₁).left_inv h3]; exact hq
  · rintro ⟨h3, h4⟩
    refine ⟨_, h4, ?_⟩
    change e (extChartAt 𝓘(ℝ, E) q₁ ((extChartAt 𝓘(ℝ, E) q₁).symm (e.symm t))) = t
    rw [(extChartAt 𝓘(ℝ, E) q₁).right_inv h3, e.apply_symm_apply]

end Chart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {k : ℕ}

variable (hs : 𝒰 ⊆ markedSet δ) (hz : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → SphereZero γ.cr)
  {e : E ≃L[ℝ] Par k} {q₁ q₀ : Q} {x₀ : R.S.A.X.PObj.Level 1} (K : SphereCoords R 𝒰 Λ e q₁ q₀ x₀)

include hs hz in
/-- The condition on the value of the sphere in the coordinates. -/
theorem SphereCoords.mem_valueSet_iff {a : R.S.A.Obj} (haV : a ∈ K.V) (ha : IsOneSol R 𝒰 Λ a) {V : Set Q} (hV : V ⊆ (chartAt E q₁).source) : R.g a ∈ valueSet δ V ↔ (K.F a).1 ∈ valueChart e q₁ '' V := by
  obtain ⟨γ, hm, q, h1, h2, h3, h4, -⟩ := ha.exists_value hs hz
  obtain ⟨h5, h6⟩ := K.value a haV.1 haV.2 γ h1 h3 h2 q h4
  constructor
  · rintro ⟨γ', q', h7, -, h8, h9⟩
    obtain ⟨f⟩ := buildingClass_eq.1 (h7.symm.trans h1)
    exact ⟨q', h9, (K.value a haV.1 haV.2 γ h1 h3 h2 q' (h8.iso f)).2.symm⟩
  · rintro ⟨q', h7, h8⟩
    have h9 : q' = q := valueChart_injOn e q₁ (hV h7) h5 (h8.trans h6)
    exact ⟨γ, q, h1, hm, h4, h9 ▸ h7⟩

/-- The condition on the normalized class in the coordinates. -/
theorem SphereCoords.mem_normalSet_iff {a : R.S.A.Obj} (haV : a ∈ K.V) (ha : IsOneSol R 𝒰 Λ a) (S : Set (BldSpace δ)) : R.g a ∈ normalSet q₀ S ↔ (K.F a).2 ∈ K.D ∩ K.cls ⁻¹' S := by
  obtain ⟨h1, h2⟩ := K.cls_eq a haV.1 haV.2 ha
  change setSphereClass (R.g a) q₀ ∈ S ↔ (K.F a).2 ∈ K.D ∧ K.cls (K.F a).2 ∈ S
  rw [show K.cls (K.F a).2 = _ from h2]
  exact ⟨fun h => ⟨h1, h⟩, fun h => h.2⟩

theorem SphereCoords.continuousOn_F : ContinuousOn K.F K.V := K.contDiffOn.continuousOn.comp (K.ψ.continuousOn_toFun.mono inter_subset_left) fun _ ha => ha.2

include hs hz in
/-- **The sets `{y | q(y) ∈ V, y° ∈ S}` are products in the coordinates**, near `x₀` and on the solutions. -/
theorem SphereCoords.exists_box (hx₀ : IsOneSol R 𝒰 Λ (R.S.A.X.PObj.levelVal 1 x₀)) {q : Q} (hq : R.g (R.S.A.X.PObj.levelVal 1 x₀) ∈ valueSet δ {q}) {O : Set R.S.A.Obj} (hO : IsOpen O) (hxO : R.S.A.X.PObj.levelVal 1 x₀ ∈ O) (hOK : O ⊆ K.V)
    {A : Set (Par k)} (hA : A ∈ 𝓝 (K.F (R.S.A.X.PObj.levelVal 1 x₀)).1) {B : Set K.G} (hB : B ∈ 𝓝 (K.F (R.S.A.X.PObj.levelVal 1 x₀)).2) :
    ∃ Y, IsOpen Y ∧ R.S.A.X.PObj.levelVal 1 x₀ ∈ Y ∧ Y ⊆ O ∧ (∀ a ∈ Y, (K.F a).1 ∈ A ∧ (K.F a).2 ∈ B) ∧ ∃ 𝒜 ∈ 𝓝 q, ∀ S, @MeasurableSet _ (borel (BldSpace δ)) S →
      ∃ S' ⊆ B, @MeasurableSet K.G (borel K.G) S' ∧ (setSphereClass (R.g (R.S.A.X.PObj.levelVal 1 x₀)) q₀ ∈ S → (K.F (R.S.A.X.PObj.levelVal 1 x₀)).2 ∈ S') ∧ ∀ V ⊆ 𝒜, @MeasurableSet Q (borel Q) V → valueChart e q₁ '' V ⊆ A ∧ MeasurableSet (valueChart e q₁ '' V) ∧ ∃ D, MeasurableSet[borel R.S.A.Obj] D ∧ D ⊆ O ∧ (∀ a ∈ O, a ∈ D ↔ K.F a ∈ (valueChart e q₁ '' V) ×ˢ S') ∧
        ∀ a, (a ∈ O → IsOneSol R 𝒰 Λ a) → (a ∈ D ↔ a ∈ Y ∧ R.g a ∈ valueSet δ V ∧ R.g a ∈ normalSet q₀ S) := by
  have hFc : ContinuousOn K.F O := K.continuousOn_F.mono hOK
  have hA' : (K.F (R.S.A.X.PObj.levelVal 1 x₀)).1 ∈ interior A := mem_interior_iff_mem_nhds.2 hA
  have hB' : (K.F (R.S.A.X.PObj.levelVal 1 x₀)).2 ∈ interior B := mem_interior_iff_mem_nhds.2 hB
  obtain ⟨γ, q', h1, hm, h2, rfl⟩ := hq
  have hx₀' := hx₀
  obtain ⟨γ', h3, h4, h5⟩ := hx₀'
  obtain ⟨f⟩ := buildingClass_eq.1 (h1.symm.trans h3)
  obtain ⟨h6, h7⟩ := K.value _ K.mem_source K.mem_O γ' h3 h4 h5 q' (h2.iso f)
  have h8 : q' ∈ (chartAt E q₁).source ∩ valueChart e q₁ ⁻¹' interior A := ⟨h6, by rw [mem_preimage, ← h7]; exact hA'⟩
  refine ⟨O ∩ K.F ⁻¹' (interior A ×ˢ interior B), hFc.isOpen_inter_preimage hO (isOpen_interior.prod isOpen_interior), ⟨hxO, hA', hB'⟩, inter_subset_left, fun a ha => ⟨interior_subset ha.2.1, interior_subset ha.2.2⟩,
    _, ((continuousOn_valueChart e q₁).isOpen_inter_preimage (chartAt E q₁).open_source isOpen_interior).mem_nhds h8, fun S mS => ?_⟩
  let S' : Set K.G := interior B ∩ (K.D ∩ K.cls ⁻¹' S)
  have mS' : @MeasurableSet K.G (borel K.G) S' := by
    have h9 := borel_inter_preimage K.measurable_D K.continuousOn_cls mS
    let _ : MeasurableSpace K.G := borel K.G
    have : BorelSpace K.G := ⟨rfl⟩
    exact isOpen_interior.measurableSet.inter h9
  obtain ⟨h10, h11⟩ := K.cls_eq _ K.mem_source K.mem_O hx₀
  refine ⟨S', inter_subset_left.trans interior_subset, mS', fun h9 => ⟨hB', h10, ?_⟩, fun V hV mV => ?_⟩
  · rw [mem_preimage, show K.cls (K.F _).2 = _ from h11]; exact h9
  have hVA : valueChart e q₁ '' V ⊆ interior A := image_subset_iff.2 fun p hp => (hV hp).2
  have hVs : V ⊆ (chartAt E q₁).source := fun p hp => (hV hp).1
  have mV' := measurableSet_valueChart_image e q₁ hVs mV
  have mP : MeasurableSet[borel (Par k × K.G)] ((valueChart e q₁ '' V) ×ˢ S') := by
    let _ : MeasurableSpace (Par k × K.G) := borel _
    have : BorelSpace (Par k × K.G) := ⟨rfl⟩
    exact Sheet.measurableSet_prod_borel mV' mS'
  have mO : MeasurableSet[borel R.S.A.Obj] O := MeasurableSpace.measurableSet_generateFrom hO
  refine ⟨hVA.trans interior_subset, mV', O ∩ K.F ⁻¹' ((valueChart e q₁ '' V) ×ˢ S'), borel_inter_preimage mO hFc mP, inter_subset_left, fun a ha => ⟨fun h9 => h9.2, fun h9 => ⟨ha, h9⟩⟩, fun a ha => ?_⟩
  by_cases haO : a ∈ O
  · have h9 := K.mem_valueSet_iff hs hz (hOK haO) (ha haO) hVs
    have h10 := K.mem_normalSet_iff (hOK haO) (ha haO) S
    constructor
    · rintro ⟨-, h11, h12, h13⟩
      exact ⟨⟨haO, hVA h11, h12⟩, h9.2 h11, h10.2 h13⟩
    · rintro ⟨⟨-, -, h12⟩, h13, h14⟩
      exact ⟨haO, h9.1 h13, h12, h10.1 h14⟩
  · exact iff_of_false (fun h9 => haO h9.1) fun h9 => haO h9.1.1

end SFT
