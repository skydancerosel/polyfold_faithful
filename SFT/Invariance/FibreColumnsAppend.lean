import SFT.Invariance.FibreColumns
import SFT.Invariance.PathSameRead

/-!
# Independent columns along a path, and columns which extend given ones

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Section 6.6, Lemma 6.6.4 and Theorem 6.6.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14 and 18.

* **`ChartTriv.exists_indep_columns`**: data along a path in a chart whose columns are projections of smooth forms, with a selection which is independent at the parameter `0`.
* **`ChartTriv.exists_columns_append`**: data along a path whose first columns are the projections of given smooth forms.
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

variable (T : ChartTriv a x) {Pr : RN T.i.X.N → Cx (RN T.i.X.N) →L[ℝ] Cx (RN T.i.X.N)} (hP : IsCxProj J.Jtilde T.i.X.L.emb Pr)

variable [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × a.S.A.Obj)] [∀ n : ℕ, ParacompactSpace (pullbackSpace a.S.A.P (Prod.snd : (Fin n → ℝ) × a.S.A.Obj → a.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × a.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj a.S.A.P (Prod.snd : (Fin n → ℝ) × a.S.A.Obj → a.S.A.Obj)) (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × a.S.A.Obj) → (Fin n → ℝ) × a.S.A.Obj))]
  {γ : (Fin 1 → ℝ) → a.S.A.Obj} (hγV : ∀ q, γ q ∈ T.V) (hγs : ∀ q, γ q ∈ a.S.A.X.PObj.smoothSet)
  {S : (Fin 1 → ℝ) × a.S.A.Obj → pullbackSpace a.S.A.P (Prod.snd : (Fin 1 → ℝ) × a.S.A.Obj → a.S.A.Obj)} (hS : (a.S.A.B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) a.S.A.X.PObj)).IsScPlusSection S)

  (hbump : a.S.A.X.PObj.AdmitsBumpFunctions) (hγ : (rnPolyfold 1).IsScSmoothMap a.S.A.X.PObj γ) (hX : a.S.A.X.PObj.IsTame) (hft : a.S.A.B.IsScFredholmSectionTame a.F)
  (hz : ∀ᶠ q in 𝓝ˢ (Icc (0 : Fin 1 → ℝ) 1), IsZeroAt a.S.A.P (sectionAdd a.S.A.P a.F (Polyfold.pullbackSlice S q)) (γ q))

include hbump hγ hX hz hS hγs in
/-- **Independent columns** along a path, projections of smooth forms. -/
theorem exists_indep_columns (hsec : a.S.A.B.HasScPlusSectionsThrough) : ∃ D : PathData hft.toIsScFredholmSection T.chart T.isChart_chart γ fun q => T.chart_source.symm.subset (hγV q), D.S = S ∧ ∃ (m : ℕ) (j : Fin m → Fin D.k) (e : Fin m → T.i.X.Fm 0), (∀ i, e i ∈ T.i.X.Fm.smooth) ∧
    (∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, ∀ i, T.chart.principal (Polyfold.pullbackSlice (D.s (j i)) q) (T.chart.φ (γ q)) = T.proj hP (T.pt (γ q)).1 (e i)) ∧ Injective (D.phiSub hγs j par0) ∧ Surjective ((D.op hγs par0).1.coprod (D.phiSub hγs j par0)) := by
  have h1 := T.exists_fibreOnto hP hγV hγs hS hbump hγ hX hft hz
  have h2 := T.exists_pathData_fibre hP hγV hγs hS hbump hγ hX hft hz h1.choose_spec.choose_spec.1 h1.choose_spec.choose_spec.2
  have h3 := h2.choose.exists_independent_par0 hX hbump hft hsec hγs (continuousOn_univ.1 hγ.continuousOn)
  exact ⟨h2.choose, h2.choose_spec.choose_spec.1, h3.choose, h3.choose_spec.choose, fun i => h1.choose_spec.choose (Fin.cast h2.choose_spec.choose (h3.choose_spec.choose i)), fun i => h1.choose_spec.choose_spec.1 _,
    fun q hq i => (h2.choose_spec.choose_spec.2 (Fin.cast h2.choose_spec.choose (h3.choose_spec.choose i))).self_of_nhdsSet _ (mem_image_of_mem _ hq) q, h3.choose_spec.choose_spec⟩

/-- A combination of the last vectors of a family. -/
theorem sum_append_zero {W : Type*} [AddCommGroup W] [Module ℝ W] {m k : ℕ} (μ : Fin k → ℝ) (f : Fin (m + k) → W) : ∑ i, (Fin.append (0 : Fin m → ℝ) μ) i • f i = ∑ i, μ i • f (Fin.natAdd m i) := by
  rw [Fin.sum_univ_add, Finset.sum_eq_zero fun i _ => by rw [Fin.append_left, Pi.zero_apply, zero_smul], zero_add]
  exact Finset.sum_congr rfl fun i _ => by rw [Fin.append_right]

set_option maxHeartbeats 1000000 in
/-- More forms still span. -/
theorem FibreSpanAt.append (hF : a.S.A.B.IsScFredholmSection a.F) {m k : ℕ} (e₁ : Fin m → T.i.X.Fm 0) {e : Fin k → T.i.X.Fm 0} {q : Fin 1 → ℝ} (h : T.FibreSpanAt hP hF hγV hγs hS e q) : T.FibreSpanAt hP hF hγV hγs hS (Fin.append e₁ e) q := by
  refine (T.fibreSpanAt_iff hP hF hγV hγs hS _ q).2 fun h0 η => ?_
  obtain ⟨v, μ, hv⟩ := (T.fibreSpanAt_iff hP hF hγV hγs hS _ q).1 h h0 η
  refine ⟨v, Fin.append 0 μ, (congrArg _ ?_).trans hv⟩
  exact (sum_append_zero (W := T.i.X.Fm 0) μ fun i => T.proj hP (T.pt (γ q)).1 (Fin.append e₁ e i)).trans (Finset.sum_congr rfl fun i _ => by rw [Fin.append_right])

set_option maxHeartbeats 1000000 in
include hbump hγ hX hz hS hγs in
/-- **Data whose first columns are the projections of given smooth forms.** -/
theorem exists_columns_append {m : ℕ} {e₁ : Fin m → T.i.X.Fm 0} (he₁ : ∀ i, e₁ i ∈ T.i.X.Fm.smooth) : ∃ D : PathData hft.toIsScFredholmSection T.chart T.isChart_chart γ fun q => T.chart_source.symm.subset (hγV q), D.S = S ∧ ∃ j : Fin m → Fin D.k,
    ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, ∀ i, T.chart.principal (Polyfold.pullbackSlice (D.s (j i)) q) (T.chart.φ (γ q)) = T.proj hP (T.pt (γ q)).1 (e₁ i) := by
  have h1 := T.exists_fibreOnto hP hγV hγs hS hbump hγ hX hft hz
  have hf : ∀ i, Fin.append e₁ h1.choose_spec.choose i ∈ T.i.X.Fm.smooth := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact he₁ i
    · rw [Fin.append_right]; exact h1.choose_spec.choose_spec.1 i
  have h2 := T.exists_pathData_fibre_of_span hP hγV hγs hS hbump hγ hX hft hz hf fun q hq => FibreSpanAt.append T hP hγV hγs hS hft.toIsScFredholmSection e₁ (h1.choose_spec.choose_spec.2 q hq).fibreSpanAt
  refine ⟨h2.choose, h2.choose_spec.choose_spec.1, fun l => Fin.cast h2.choose_spec.choose.symm (Fin.castAdd _ l), fun q hq i => ((h2.choose_spec.choose_spec.2 (Fin.castAdd _ i)).self_of_nhdsSet _ (mem_image_of_mem _ hq) q).trans ?_⟩
  rw [Fin.append_left]

end ChartTriv

end SFT
