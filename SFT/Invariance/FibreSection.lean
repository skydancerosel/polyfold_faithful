import SFT.Invariance.FormsRestrGam
import SFT.Orientation.FaceStab

/-!
# Sections given by families of forms on the surface before gluing

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.2 and 14, §18.3.

Let `γ` be a path in the domain of a trivialization at `x`, and let `e(q)`, `q ∈ ℝ`, be an sc-smooth family of forms on the surface before gluing.

* **`ChartTriv.exists_fibreSection`**: there is an sc⁺-section `S` over `ℝ × X` whose value at a point `y` near the path is `-Γ(y) e(q)`, the projection of `-e(q)` onto the fibre over `y`.

The restrictions of these values to a part of the building over `y` are the values of the section over the part given by the restrictions of `e(q)`; see `PreChart.Part.resF_gam`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData Building Filler RetractBundle SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x : a.S.A.Obj}

namespace ChartTriv

variable (T : ChartTriv a x)

/-- **The projection of a form onto the fibre over a point of the chart**, for the projection `Pr` onto the image of `T(ℝ × Q) ⊗ ℂ`. -/
def proj {Pr : RN T.i.X.N → Cx (RN T.i.X.N) →L[ℝ] Cx (RN T.i.X.N)} (hP : IsCxProj J.Jtilde T.i.X.L.emb Pr) (w : T.i.X.Sp 0) : T.i.X.Fm 0 →L[ℝ] T.i.X.Fm 0 := (T.i.D.toFormData.withPr Pr hP).model.gam w

variable {Pr : RN T.i.X.N → Cx (RN T.i.X.N) →L[ℝ] Cx (RN T.i.X.N)} (hP : IsCxProj J.Jtilde T.i.X.L.emb Pr)

theorem proj_mem_fib {w : T.i.X.Sp 0} (hw : w ∈ T.i.X.O) (η : T.i.X.Fm 0) : T.proj hP w η ∈ T.i.D.model.fib ⟨w, hw⟩ := by
  have h1 := (T.i.D.toFormData.withPr Pr hP).gam_mem' hw η
  rwa [T.i.D.toFormData.fib_withPr hP ⟨w, hw⟩] at h1

theorem proj_mem_K {w : T.i.X.Sp 0} (hw : w ∈ T.chart.φ.model.O) (η : T.i.X.Fm 0) : ((w, T.proj hP w η) : T.i.X.Sp 0 × T.i.X.Fm 0) ∈ T.chart.K := by
  have hwU : w ∈ T.chart.U := StrongRetr.mem_U_of_mem_O T.chart.isRetraction (T.chart.r_image ▸ hw)
  have h1 := T.proj_mem_fib hP (T.mem_chart_O.1 hw).choose η
  refine ⟨(w, T.proj hP w η), ⟨hwU, mem_univ _⟩, Prod.ext ?_ (T.i.D.model.mem_fib.1 h1)⟩
  exact (T.chart.isRetraction.apply_fst hwU _).trans (StrongRetr.r_eq_self T.chart.isRetraction (T.chart.r_image ▸ hw))

theorem scFibMap_proj : ScFibMap (E := T.i.X.Sp) (F := T.i.X.Fm) (F' := T.i.X.Fm) T.chart.U fun w => T.proj hP (r T.chart.R w) := by
  have hr : IsScSmooth (E := T.i.X.Sp) (F := T.i.X.Sp) T.chart.U (r T.chart.R) := r_isScSmooth T.chart.relOpen T.chart.isRetraction
  have hg : MapsTo (r T.chart.R) T.chart.U (T.i.D.toFormData.withPr Pr hP).model.U := fun w hw => by
    have h1 : r T.chart.R w ∈ T.chart.φ.model.O := T.chart.r_image ▸ mem_image_of_mem _ hw
    exact (T.i.D.toFormData.withPr Pr hP).model.mem_U (T.mem_chart_O.1 h1).choose
  exact (ScFibMap.comp T.chart.relOpen (T.i.D.toFormData.withPr Pr hP).model.relOpen hr hg (T.i.D.toFormData.withPr Pr hP).model.scFibMap_gam (ScFibMap.const T.chart.relOpen (ScOperator.id _))).congr T.chart.relOpen
    fun _ _ => ContinuousLinearMap.ext fun _ => rfl

variable [ParacompactSpace ((Fin 1 → ℝ) × a.S.A.Obj)] [ParacompactSpace (pullbackSpace a.S.A.P (Prod.snd : (Fin 1 → ℝ) × a.S.A.Obj → a.S.A.Obj))]

/-- **The section given by a family of forms.** -/
theorem exists_fibreSection (hbump : a.S.A.X.PObj.AdmitsBumpFunctions) (hfs : IsSection a.S.A.P a.F) {γ : (Fin 1 → ℝ) → a.S.A.Obj} (hγ : Continuous γ) (hγV : ∀ q, γ q ∈ T.V)
    {e : (Fin 1 → ℝ) → T.i.X.Fm 0} (he : IsScSmooth (E := rnSc 1) (F := T.i.X.Fm) univ e) :
    ∃ S : (Fin 1 → ℝ) × a.S.A.Obj → pullbackSpace a.S.A.P (Prod.snd : (Fin 1 → ℝ) × a.S.A.Obj → a.S.A.Obj), (a.S.A.B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) a.S.A.X.PObj)).IsScPlusSection S ∧
      ∀ᶠ y in 𝓝ˢ (γ '' Icc (0 : Fin 1 → ℝ) 1), y ∈ T.V ∧ ∀ q, T.chart.principal (Polyfold.pullbackSlice S q) (T.chart.φ y) = -(T.proj hP (T.chart.φ y) (e q)) := by
  have hK : IsCompact (γ '' Icc (0 : Fin 1 → ℝ) 1) := isCompact_Icc.image hγ
  have hKs : γ '' Icc (0 : Fin 1 → ℝ) 1 ⊆ T.chart.φ.source := by rintro _ ⟨q, -, rfl⟩; exact T.chart_source.symm.subset (hγV q)
  obtain ⟨β, hβ, hβs, hβ1⟩ := exists_isScSmoothMap_eq_one_nhdsSet hbump hK T.chart.φ.isOpen_source hKs
  obtain ⟨S, hS, hp⟩ := exists_isScPlusSection_fibre hfs x T.isChart_chart (Λ := fun w => T.proj hP w) (T.scFibMap_proj hP) (fun w hw η => T.proj_mem_K hP hw η) he hβ hβs
  refine ⟨S, hS, ?_⟩
  filter_upwards [hβ1, T.chart.φ.isOpen_source.mem_nhdsSet.2 hKs] with y hy hys
  exact ⟨T.chart_source.subset hys, fun q => hp q y hys hy⟩

end ChartTriv

end SFT
