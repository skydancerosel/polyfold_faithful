import SFT.Invariance.FibreSection
import SFT.Orientation.PathColumns
import SFT.Orientation.FacePoint
import SFT.Orientation.FaceCentre

/-!
# Smooth forms which span the fibres along a path, and the data with these columns

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 14, §18.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Lemmas 6.6.4 and 6.6.5.

Let `γ` be a path of smooth points in the domain of a trivialization, `S` an sc⁺-section over `ℝ × X` with `(∂̄_J̃ + S_q)(γ(q)) = 0`, and `T_q` the linearization at `γ(q)`. A form `e` on the surface before gluing has the projection `Γ(y) e` in the fibre over `y`.

* `ChartTriv.FibreOntoAt`: the values of `T_q` on the vectors with `ṙ = 0` and the projections of the forms `e₁, …, e_k` span the fibre over `γ(q)`.
* **`ChartTriv.exists_fibreOnto`**: there are finitely many smooth forms with this property for all `q ∈ [0, 1]`.
* **`ChartTriv.exists_pathData_fibre`**: for given smooth forms with this property there are the data along `γ` with the section `S`, whose further sections have the values `Γ(y) e_i` near the path. For this the property may be stated with all tangent vectors: `exists_pathData_fibre_of_span`.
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

/-! ## 1. The fibre and the tangent space at a point of the chart -/

section Point

variable {T} {y : a.S.A.Obj} (hy : y ∈ T.V) (hys : y ∈ a.S.A.X.PObj.smoothSet)

/-- The projection has values in the fibre. -/
theorem proj_mem (η : T.i.X.Fm 0) : T.proj hP (T.pt y).1 η ∈ (T.centrePt hy hys).K := (mem_centrePt_K hy hys).2 (T.i.D.model.mem_fib.1 (T.proj_mem_fib hP (T.pt y).2 η))

/-- The projection is the identity on the fibre. -/
theorem proj_eq_self {η : T.i.X.Fm 0} (h : η ∈ (T.centrePt hy hys).K) : T.proj hP (T.pt y).1 η = η := by
  refine (T.i.D.toFormData.withPr Pr hP).model.gam_fib (u := T.pt y) ?_
  rw [T.i.D.toFormData.fib_withPr hP (T.pt y)]
  exact T.i.D.model.mem_fib.2 ((mem_centrePt_K hy hys).1 h)

variable (T) in
/-- The coordinate `ṙ`. -/
def rCoord : T.i.X.Sp 0 →L[ℝ] (Fin T.i.X.B.top → ℝ) := (ContinuousLinearMap.fst ℝ (Fin T.i.X.B.top → ℝ) ((FloorNode T.i.X.B → ℂ) × (ZSp δ T.i.X.hB T.i.X.N) 0)) ∘L (.fst ℝ _ T.i.X.𝓕.DefPar)

theorem rCoord_apply (v : T.i.X.Sp 0) : T.rCoord v = v.1.1 := rfl

/-- **The gluing parameters of the interfaces are free**: `ṙ` is onto on the tangent space. -/
theorem exists_rCoord_eq (r₀ : Fin T.i.X.B.top → ℝ) : ∃ v : (T.centrePt hy hys).T, T.rCoord v.1 = r₀ := by
  let q : T.i.X.Sp 0 := ((r₀, 0), 0)
  have h1 := scDeriv_push (T.centrePt hy hys).c.relOpen (r_isScSmooth (T.centrePt hy hys).c.relOpen (T.centrePt hy hys).c.isRetraction).isSc1 (T.centrePt hy hys).mem_U T.rCoord T.rCoord (fun u _ => rfl) q
  exact ⟨⟨_, ⟨q, rfl⟩⟩, h1⟩

/-- The projection as a map to the fibre. -/
def projK' : T.i.X.Fm 0 →L[ℝ] (T.centrePt hy hys).K := (T.proj hP (T.pt y).1).codRestrict (T.centrePt hy hys).K fun η => proj_mem hP hy hys η

theorem dense_projK : Dense (((T.i.X.Fm.smooth).map (projK' hP hy hys : T.i.X.Fm 0 →ₗ[ℝ] (T.centrePt hy hys).K) : Submodule ℝ (T.centrePt hy hys).K) : Set (T.centrePt hy hys).K) := by
  have h1 : Surjective (projK' hP hy hys) := fun η => ⟨η.1, Subtype.ext (proj_eq_self hP hy hys η.2)⟩
  rw [Submodule.map_coe]
  exact h1.denseRange.dense_image (projK' hP hy hys).continuous (T.i.X.Fm.dense_smooth 0)

end Point

/-! ## 2. Forms which span the fibres -/

variable [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × a.S.A.Obj)] [∀ n : ℕ, ParacompactSpace (pullbackSpace a.S.A.P (Prod.snd : (Fin n → ℝ) × a.S.A.Obj → a.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × a.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj a.S.A.P (Prod.snd : (Fin n → ℝ) × a.S.A.Obj → a.S.A.Obj)) (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × a.S.A.Obj) → (Fin n → ℝ) × a.S.A.Obj))]
  (hF : a.S.A.B.IsScFredholmSection a.F) {γ : (Fin 1 → ℝ) → a.S.A.Obj} (hγV : ∀ q, γ q ∈ T.V) (hγs : ∀ q, γ q ∈ a.S.A.X.PObj.smoothSet)
  {S : (Fin 1 → ℝ) × a.S.A.Obj → pullbackSpace a.S.A.P (Prod.snd : (Fin 1 → ℝ) × a.S.A.Obj → a.S.A.Obj)} (hS : (a.S.A.B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) a.S.A.X.PObj)).IsScPlusSection S)

/-- **The values of `T_q` on the tangent vectors with `ṙ = 0` and the projections of the forms `e₁, …, e_k` span the fibre over `γ(q)`.** Here `T_q` is the linearization of `f + S_q` at `γ(q)`, `f` the section of `a`. -/
def FibreOntoAt {k : ℕ} (e : Fin k → T.i.X.Fm 0) (q : Fin 1 → ℝ) : Prop :=
  SpanAt T.isChart_chart (fun q => T.chart_source.symm.subset (hγV q)) hS hF hγs (show T.chart.φ.model.E 0 →L[ℝ] (Fin T.i.X.B.top → ℝ) from T.rCoord) (fun i => T.proj hP (T.pt (γ q)).1 (e i)) q

theorem fibreOntoAt_iff {k : ℕ} (e : Fin k → T.i.X.Fm 0) (q : Fin 1 → ℝ) : T.FibreOntoAt hP hF hγV hγs hS e q ↔
    ∀ (h0 : IsZeroAt a.S.A.P (sectionAdd a.S.A.P a.F (Polyfold.pullbackSlice S q)) (γ q)) (η : (T.centrePt (hγV q) (hγs q)).K),
      ∃ v : (T.centrePt (hγV q) (hγs q)).T, (show T.i.X.Sp 0 from v.1).1.1 = 0 ∧ ∃ μ : Fin k → ℝ, (show T.i.X.Fm 0 from ((T.centrePt (hγV q) (hγs q)).stabT hF (hS.pullbackSlice q) h0 v).1) + ∑ i, μ i • T.proj hP (T.pt (γ q)).1 (e i) = η.1 := Iff.rfl

/-- **`T_q`, on all tangent vectors, and the projections of the forms span the fibre over `γ(q)`.** -/
def FibreSpanAt {k : ℕ} (e : Fin k → T.i.X.Fm 0) (q : Fin 1 → ℝ) : Prop :=
  SpanAt T.isChart_chart (fun q => T.chart_source.symm.subset (hγV q)) hS hF hγs (0 : T.chart.φ.model.E 0 →L[ℝ] (Fin 0 → ℝ)) (fun i => T.proj hP (T.pt (γ q)).1 (e i)) q

theorem fibreSpanAt_iff {k : ℕ} (e : Fin k → T.i.X.Fm 0) (q : Fin 1 → ℝ) : T.FibreSpanAt hP hF hγV hγs hS e q ↔
    ∀ (h0 : IsZeroAt a.S.A.P (sectionAdd a.S.A.P a.F (Polyfold.pullbackSlice S q)) (γ q)) (η : (T.centrePt (hγV q) (hγs q)).K),
      ∃ (v : (T.centrePt (hγV q) (hγs q)).T) (μ : Fin k → ℝ), (show T.i.X.Fm 0 from ((T.centrePt (hγV q) (hγs q)).stabT hF (hS.pullbackSlice q) h0 v).1) + ∑ i, μ i • T.proj hP (T.pt (γ q)).1 (e i) = η.1 :=
  forall_congr' fun _ => forall_congr' fun _ => exists_congr fun _ => and_iff_right rfl

variable {T hP hF hγV hγs hS} in
theorem FibreOntoAt.fibreSpanAt {k : ℕ} {e : Fin k → T.i.X.Fm 0} {q : Fin 1 → ℝ} (h : T.FibreOntoAt hP hF hγV hγs hS e q) : T.FibreSpanAt hP hF hγV hγs hS e q := SpanAt.zero _ _ _ h

variable (hbump : a.S.A.X.PObj.AdmitsBumpFunctions) (hγ : (rnPolyfold 1).IsScSmoothMap a.S.A.X.PObj γ)

include hbump hγ hF hγV in
/-- The sections with the values `Γ(y) e_i` near the path. -/
theorem exists_columns {k : ℕ} {e : Fin k → T.i.X.Fm 0} (he : ∀ i, e i ∈ T.i.X.Fm.smooth) :
    ∃ t : Fin k → (Fin 1 → ℝ) × a.S.A.Obj → pullbackSpace a.S.A.P (Prod.snd : (Fin 1 → ℝ) × a.S.A.Obj → a.S.A.Obj), (∀ i, (a.S.A.B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) a.S.A.X.PObj)).IsScPlusSection (t i)) ∧
      ∀ i, ∀ᶠ y in 𝓝ˢ (γ '' Icc (0 : Fin 1 → ℝ) 1), ∀ q, T.chart.principal (Polyfold.pullbackSlice (t i) q) (T.chart.φ y) = T.proj hP (T.pt y).1 (e i) := by
  have h1 := fun i => T.exists_fibreSection hP hbump hF.isScSmooth.1 (continuousOn_univ.1 hγ.continuousOn) hγV (e := fun _ => -e i) (isScSmooth_const_of_mem_smooth (isScDomain_univ _) (neg_mem (he i)))
  choose t ht ht' using h1
  refine ⟨t, ht, fun i => (ht' i).mono fun y hy q => (hy.2 q).trans ?_⟩
  rw [map_neg, neg_neg]; rfl

variable (hX : a.S.A.X.PObj.IsTame) (hft : a.S.A.B.IsScFredholmSectionTame a.F)
  (hz : ∀ᶠ q in 𝓝ˢ (Icc (0 : Fin 1 → ℝ) 1), IsZeroAt a.S.A.P (sectionAdd a.S.A.P a.F (Polyfold.pullbackSlice S q)) (γ q))

include hbump hγ hX hz in
/-- **There are finitely many smooth forms whose projections, with the values of `T_q` on the vectors with `ṙ = 0`, span the fibre over `γ(q)` for all `q ∈ [0, 1]`.** -/
theorem exists_fibreOnto : ∃ (k : ℕ) (e : Fin k → T.i.X.Fm 0), (∀ i, e i ∈ T.i.X.Fm.smooth) ∧ ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, T.FibreOntoAt hP hft.toIsScFredholmSection hγV hγs hS e q := by
  have hW : ∀ e : {e : T.i.X.Fm 0 // e ∈ T.i.X.Fm.smooth}, ∃ t : (Fin 1 → ℝ) × a.S.A.Obj → pullbackSpace a.S.A.P (Prod.snd : (Fin 1 → ℝ) × a.S.A.Obj → a.S.A.Obj), (a.S.A.B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) a.S.A.X.PObj)).IsScPlusSection t ∧
      ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, T.chart.principal (Polyfold.pullbackSlice t q) (T.chart.φ (γ q)) = T.proj hP (T.pt (γ q)).1 e.1 := fun e => by
    obtain ⟨t, ht, ht'⟩ := T.exists_columns hP hft.toIsScFredholmSection hγV hbump hγ (k := 1) (e := fun _ => e.1) fun _ => e.2
    exact ⟨t 0, ht 0, fun q hq => (ht' 0).self_of_nhdsSet _ (mem_image_of_mem γ hq) q⟩
  obtain ⟨k, e, h⟩ := exists_spanAt_Icc hX hbump hft T.isChart_chart hγ (fun q => T.chart_source.symm.subset (hγV q)) hS hγs hz (show T.chart.φ.model.E 0 →L[ℝ] (Fin T.i.X.B.top → ℝ) from T.rCoord) (fun q r => exists_rCoord_eq (hγV q) (hγs q) r)
    (fun (e : {e : T.i.X.Fm 0 // e ∈ T.i.X.Fm.smooth}) q => T.proj hP (T.pt (γ q)).1 e.1) hW fun q _ => ⟨_, dense_projK hP (hγV q) (hγs q), by rintro _ ⟨e, he, rfl⟩; exact ⟨⟨e, he⟩, rfl⟩⟩
  exact ⟨k, fun i => (e i).1, fun i => (e i).2, h⟩

/-! ## 3. The data with given columns -/

include hbump hγ hX hz in
/-- **The data along `γ` with the section `S` and the columns `Γ(y) e_i`**, when `T_q`, on all tangent vectors, and the columns span the fibre for all `q ∈ [0, 1]`. -/
theorem exists_pathData_fibre_of_span {k : ℕ} {e : Fin k → T.i.X.Fm 0} (he : ∀ i, e i ∈ T.i.X.Fm.smooth) (h : ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, T.FibreSpanAt hP hft.toIsScFredholmSection hγV hγs hS e q) :
    ∃ (D : PathData hft.toIsScFredholmSection T.chart T.isChart_chart γ fun q => T.chart_source.symm.subset (hγV q)) (h : D.k = k), D.S = S ∧
      ∀ i, ∀ᶠ y in 𝓝ˢ (γ '' Icc (0 : Fin 1 → ℝ) 1), ∀ q, T.chart.principal (Polyfold.pullbackSlice (D.s (Fin.cast h.symm i)) q) (T.chart.φ y) = T.proj hP (T.pt y).1 (e i) := by
  obtain ⟨t, ht, ht'⟩ := T.exists_columns hP hft.toIsScFredholmSection hγV hbump hγ he
  obtain ⟨D, hk, hDS, hDs⟩ := exists_pathData_of_spanAt hX hbump hft T.isChart_chart hγ (fun q => T.chart_source.symm.subset (hγV q)) hS hγs hz ht (w := fun q i => T.proj hP (T.pt (γ q)).1 (e i))
    (fun i q hq => (ht' i).self_of_nhdsSet _ (mem_image_of_mem γ hq) q) h
  exact ⟨D, hk, hDS, fun i => by rw [hDs i]; exact ht' i⟩

include hbump hγ hX hz in
/-- **The data along `γ` with the section `S` and the columns `Γ(y) e_i`**, for forms with the property of `exists_fibreOnto`. -/
theorem exists_pathData_fibre {k : ℕ} {e : Fin k → T.i.X.Fm 0} (he : ∀ i, e i ∈ T.i.X.Fm.smooth) (h : ∀ q ∈ Icc (0 : Fin 1 → ℝ) 1, T.FibreOntoAt hP hft.toIsScFredholmSection hγV hγs hS e q) :
    ∃ (D : PathData hft.toIsScFredholmSection T.chart T.isChart_chart γ fun q => T.chart_source.symm.subset (hγV q)) (h : D.k = k), D.S = S ∧
      ∀ i, ∀ᶠ y in 𝓝ˢ (γ '' Icc (0 : Fin 1 → ℝ) 1), ∀ q, T.chart.principal (Polyfold.pullbackSlice (D.s (Fin.cast h.symm i)) q) (T.chart.φ y) = T.proj hP (T.pt y).1 (e i) :=
  T.exists_pathData_fibre_of_span hP hγV hγs hS hbump hγ hX hft hz he fun q hq => (h q hq).fibreSpanAt

end ChartTriv

end SFT
