import SFT.Orientation.PathFibre
import SFT.Invariance.FibreSection

/-!
# sc⁺-sections given by a family of forms which depends on the point

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Proposition 6.6.3 (3).

* **`exists_isScPlusSection_fibre_var`**: as `exists_isScPlusSection_fibre`, for a family `e(t, w)` of vectors of level `1` which depends on the parameter `t` and on the point `w` of the chart: there is an sc⁺-section with the principal part `w ↦ -Λ(w) e(t, w)` where the cut-off function is `1`.
* **`ChartTriv.exists_fibreSection_var`**: the section with the principal part `-proj(y) e(q, y)` near a path, for forms `e(q, y)` of level `1` which are defined near the path.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint GWMemoir

noncomputable section

namespace SFT.Orientation

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y} {n : ℕ} [ParacompactSpace ((Fin n → ℝ) × X)]
  [ParacompactSpace (pullbackSpace P (Prod.snd : (Fin n → ℝ) × X → X))]

theorem univ_prod_isScDomain {E : ScBanach} {C U : Set (E 0)} (h : IsRelOpenInQuadrant E C U) : IsScDomain (E := (rnSc n).prod E) (univ ×ˢ U) :=
  (IsRelOpenInQuadrant.prod (E := rnSc n) (E' := E) (C := univ) ⟨isPartialQuadrant_univ _, univ, isOpen_univ, by rw [inter_univ]⟩ h).isScDomain

/-- A product with a function which vanishes where the other factor is not sc-smooth. -/
theorem isScSmooth_smul_of_cover {E F : ScBanach} {U N Z : Set (E 0)} (hU : IsScDomain E U) {b : E 0 → ℝ} {v : E 0 → F 0} (hb : IsScSmooth (E := E) (F := ScBanach.const ℝ) U b) (hN : IsOpen N) (hZ : IsOpen Z) (hv : IsScSmooth (U ∩ N) v) (h0 : ∀ w ∈ U ∩ Z, b w = 0) (hc : U ⊆ N ∪ Z) :
    IsScSmooth U fun w => b w • v w := by
  refine IsScSmooth.of_locally hU fun w hw => ?_
  rcases hc hw with h | h
  · exact ⟨N, hN, h, IsScSmooth.smul (hU.inter_isOpen hN) (hb.of_subset (hU.inter_isOpen hN) inter_subset_left) hv⟩
  · refine ⟨Z, hZ, h, ?_⟩
    let O : ScOperator E F := { lvl := fun _ => 0, incl_comm := fun _ _ => by simp }
    refine (O.isScSmooth (hU.inter_isOpen hZ)).congr (hU.inter_isOpen hZ) fun w hw => ?_
    rw [h0 w hw, zero_smul]; rfl

/-- **The sc⁺-section `-Λ(w) e(t, w)`** in the chart `c`, where the cut-off function `β₂` is `1`. -/
theorem exists_isScPlusSection_fibre_var (hfs : IsSection P f) (x₀ : X) {c : StrongBundleChart PX P} (hc : B.IsChart c) {F' : ScBanach} {Λ : c.φ.model.E 0 → F' 0 →L[ℝ] c.F 0} (hΛ : ScFibMap (E := c.φ.model.E) (F := F') (F' := c.F) c.U fun w => Λ (r c.R w))
    (hK : ∀ w ∈ c.φ.model.O, ∀ η, (w, Λ w η) ∈ c.K) {e : (Fin n → ℝ) × c.φ.model.E 0 → F' 1} (he : IsScSmooth (E := (rnSc n).prod c.φ.model.E) (F := F'.shift) (univ ×ˢ c.U) e) {β₂ : X → ℝ} (hβ₂ : PX.IsScSmoothMap realPolyfold β₂) (hβ₂s : tsupport β₂ ⊆ c.φ.source) :
    ∃ S : (Fin n → ℝ) × X → pullbackSpace P (Prod.snd : (Fin n → ℝ) × X → X), (B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold n) PX)).IsScPlusSection S ∧
      ∀ t, ∀ y ∈ c.φ.source, β₂ y = 1 → c.principal (Polyfold.pullbackSlice S t) (c.φ y) = -(Λ (c.φ y) (F'.toBase 1 (e (t, c.φ y)))) := by
  classical
  obtain ⟨Λ₁, hΛ₁, hΛb⟩ := hΛ.one
  -- the product chart at `0` over `c`
  set d := PullbackChartData.ofProd c (0 : Fin n → ℝ) with hd
  set q₀ : pullbackSpace P (Prod.snd : (Fin n → ℝ) × X → X) := paramLift f hfs ((0 : Fin n → ℝ), x₀) with hq₀
  set pc := d.toChart q₀ with hpc
  have hpcC : (B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold n) PX)).IsChart pc := d.isChart_toChart B _ hc q₀
  -- the local section `τ(a, u) = -Λ₁(u, ê₁(a))`
  set τ : ((rnSc n).prod c.φ.model.E) 0 → c.F 1 := fun z => -(Λ₁ (z.2, e z)) with hτdef
  have hOU : ∀ {u}, u ∈ c.φ.model.O → u ∈ c.U := fun hu => StrongRetr.mem_U_of_mem_O c.isRetraction (c.r_image ▸ hu)
  have hτbase : ∀ z : ((rnSc n).prod c.φ.model.E) 0, z.2 ∈ c.φ.model.O → c.F.toBase 1 (τ z) = -(Λ z.2 (F'.toBase 1 (e z))) := fun z hz => by
    simp only [hτdef, map_neg]
    rw [hΛb _ (hOU hz), StrongRetr.r_eq_self c.isRetraction (c.r_image ▸ hz)]
  -- `(z, τ(z)) ∈ K[1]` for `z ∈ ℝⁿ × O`
  have hτK : ∀ z : ((rnSc n).prod c.φ.model.E) 0, z ∈ univ ×ˢ c.φ.model.O → (z, c.F.toBase 1 (τ z)) ∈ pc.K := fun z hz => by
    have hz2 : z.2 ∈ c.φ.model.O := hz.2
    change _ ∈ pullbackRetraction d.c.R d.RZ d.g '' (d.RZ.U ×ˢ univ)
    rw [d.image_eq_Kg]
    refine ⟨by rw [d.RZ_retract]; exact hz, ?_⟩
    have hgz : d.g z = z.2 := by
      change c.φ (c.φ.symm z.2) = z.2
      exact c.φ.apply_symm_apply hz2
    rw [hgz, hτbase z hz2]
    have := c.smul_mem_K (hK z.2 hz2 (F'.toBase 1 (e z))) (-1)
    rwa [neg_one_smul] at this
  have hτ : IsScSmoothRetractMap pc.φ.model.E pc.φ.model.C pc.φ.model.O (pc.φ.model.E.prod pc.F.shift) (pc.φ.model.C ×ˢ univ) (strongShiftOne pc.K) (fun z => (z, τ z)) := by
    refine ⟨fun z hz => hτK z hz, fun R hR => ?_⟩
    have hU := R.isScDomain
    set R' : pc.φ.model.E 0 → ((rnSc n).prod c.φ.model.E) 0 := fun w => R w with hR'def
    have hRO : ∀ w ∈ R.U, R' w ∈ univ ×ˢ c.φ.model.O := fun w hw => by
      change R w ∈ pc.φ.model.O
      rw [← hR]; exact R.apply_mem_retract hw
    have hRsm : IsScSmooth (E := pc.φ.model.E) (F := (rnSc n).prod c.φ.model.E) R.U R' := R.isScSmooth
    have hpair : IsScSmooth (E := pc.φ.model.E) (F := c.φ.model.E.prod F'.shift) R.U (fun w => ((R' w).2, e (R' w))) :=
      IsScSmooth.scPair hU (hRsm.snd hU) (IsScSmooth.comp hU (univ_prod_isScDomain c.relOpen) he hRsm fun w hw => ⟨mem_univ _, hOU (hRO w hw).2⟩)
    have hmaps : MapsTo (fun w => ((R' w).2, e (R' w))) R.U (c.U ×ˢ univ) := fun w hw => ⟨hOU (hRO w hw).2, mem_univ _⟩
    have hsf := IsScSmooth.comp hU (c.relOpen.prod_univ F'.shift).isScDomain hΛ₁ hpair hmaps
    have hτR : IsScSmooth (E := pc.φ.model.E) (F := c.F.shift) R.U (τ ∘ R) := (hsf.neg hU).congr hU fun _ _ => rfl
    exact (R.isScSmooth.scPair hU hτR).congr hU fun _ _ => rfl
  -- the bump `β(t, x) = β₂(x)`
  set β : (Fin n → ℝ) × X → ℝ := fun p => β₂ p.2 with hβdef
  have hβ : ((rnPolyfold n).prod PX).IsScSmoothMap realPolyfold β := hβ₂.comp (MPolyfold.isScSmoothMap_snd (rnPolyfold n) PX)
  have hβs : tsupport β ⊆ pc.φ.source := by
    have : tsupport β ⊆ Prod.snd ⁻¹' tsupport β₂ := closure_minimal (fun p hp => subset_closure (show β₂ p.2 ≠ 0 from hp)) (isClosed_closure.preimage continuous_snd)
    exact fun p hp => ⟨mem_univ _, hβ₂s (this hp)⟩
  set S := StrongBundle.cutoffSection pc β τ with hSdef
  have hS : (B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold n) PX)).IsScPlusSection S := StrongBundle.isScPlusSection_cutoffSection_of_isChart hpcC hβ hβs hτ
  refine ⟨S, hS, fun t y hy hβy => ?_⟩
  change (c (Polyfold.pullbackSlice S t (c.φ.symm (c.φ y)))).2 = _
  rw [c.φ.symm_apply_apply hy]
  have hty : (t, y) ∈ pc.φ.source := ⟨mem_univ _, hy⟩
  have hSval : (c (Polyfold.pullbackSlice S t y)).2 = c.F.toBase 1 (β (t, y) • τ (pc.φ (t, y))) := congrArg Prod.snd (StrongBundle.apply_cutoffSection hτ.mapsTo hty)
  rw [hSval, show β (t, y) = 1 from hβy, one_smul]
  have hpcφ : pc.φ (t, y) = (t - 0, c.φ y) := rfl
  rw [hpcφ, hτbase _ (c.φ.mapsTo_model _ hy)]
  change -(Λ (c.φ y) (F'.toBase 1 (e (t - 0, c.φ y)))) = _
  rw [sub_zero]

end SFT.Orientation

namespace SFT

open scoped Manifold ContDiff
open GWMemoir.General MarkedSurface Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.MPolyfold
open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData Building Filler RetractBundle SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x : a.S.A.Obj}

namespace ChartTriv

variable (T : ChartTriv a x) {Pr : RN T.i.X.N → Cx (RN T.i.X.N) →L[ℝ] Cx (RN T.i.X.N)} (hP : IsCxProj J.Jtilde T.i.X.L.emb Pr)

variable [ParacompactSpace ((Fin 1 → ℝ) × a.S.A.Obj)] [ParacompactSpace (pullbackSpace a.S.A.P (Prod.snd : (Fin 1 → ℝ) × a.S.A.Obj → a.S.A.Obj))]

/-- **The section given by a family of forms which depends on the point.** -/
theorem exists_fibreSection_var (hbump : a.S.A.X.PObj.AdmitsBumpFunctions) (hfs : IsSection a.S.A.P a.F) {γ : (Fin 1 → ℝ) → a.S.A.Obj} (hγ : Continuous γ) (hγV : ∀ q, γ q ∈ T.V)
    {W : Set (T.i.X.Sp 0)} (hW : IsOpen W) (hγW : ∀ q, T.chart.φ (γ q) ∈ W) {e : (Fin 1 → ℝ) × T.i.X.Sp 0 → T.i.X.Fm 1} (he : IsScSmooth (E := (rnSc 1).prod T.i.X.Sp) (F := T.i.X.Fm.shift) (univ ×ˢ (T.chart.U ∩ W)) e) :
    ∃ S : (Fin 1 → ℝ) × a.S.A.Obj → pullbackSpace a.S.A.P (Prod.snd : (Fin 1 → ℝ) × a.S.A.Obj → a.S.A.Obj), (a.S.A.B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) a.S.A.X.PObj)).IsScPlusSection S ∧
      ∀ᶠ y in 𝓝ˢ (γ '' Icc (0 : Fin 1 → ℝ) 1), y ∈ T.V ∧ ∀ q, T.chart.principal (Polyfold.pullbackSlice S q) (T.chart.φ y) = -(T.proj hP (T.chart.φ y) (T.i.X.Fm.toBase 1 (e (q, T.chart.φ y)))) := by
  classical
  have hK : IsCompact (γ '' Icc (0 : Fin 1 → ℝ) 1) := isCompact_Icc.image hγ
  let V : Set a.S.A.Obj := T.chart.φ.source ∩ T.chart.φ ⁻¹' W
  have hV : IsOpen V := T.chart.φ.continuousOn_toFun.isOpen_inter_preimage T.chart.φ.isOpen_source hW
  have hKV : γ '' Icc (0 : Fin 1 → ℝ) 1 ⊆ V := by rintro _ ⟨q, -, rfl⟩; exact ⟨T.chart_source.symm.subset (hγV q), hγW q⟩
  obtain ⟨β, hβ, hβs, hβ1⟩ := exists_isScSmoothMap_eq_one_nhdsSet hbump hK hV hKV
  let R := T.chart.isRetraction.baseRetraction T.chart.relOpen
  have hR : R.retract = T.chart.φ.model.O := T.chart.base_retract
  let b : T.i.X.Sp 0 → ℝ := fun w => β (T.chart.φ.symm (r T.chart.R w))
  have hb : IsScSmooth (E := T.i.X.Sp) (F := ScBanach.const ℝ) T.chart.U b := (hβ.real_chart T.chart.isChart).comp_isScSmooth R hR
  have hrO : ∀ w ∈ T.chart.U, r T.chart.R w ∈ T.chart.φ.model.O := fun w hw => T.chart.r_image ▸ mem_image_of_mem _ hw
  have hrsm : IsScSmooth (E := T.i.X.Sp) (F := T.i.X.Sp) T.chart.U (r T.chart.R) := r_isScSmooth T.chart.relOpen T.chart.isRetraction
  let e' : (Fin 1 → ℝ) × T.i.X.Sp 0 → T.i.X.Fm 1 := fun p => b p.2 • e (p.1, r T.chart.R p.2)
  have hD := SFT.Orientation.univ_prod_isScDomain (n := 1) T.chart.relOpen
  have he' : IsScSmooth (E := (rnSc 1).prod T.i.X.Sp) (F := T.i.X.Fm.shift) (univ ×ˢ T.chart.U) e' := by
    have hrc : ContinuousOn (r T.chart.R) T.chart.U := hrsm.isSc1.isSc0.continuousOn_base
    obtain ⟨N, hN, hN1⟩ := continuousOn_iff'.1 hrc W hW
    have hsc : ContinuousOn (fun w => T.chart.φ.symm (r T.chart.R w)) T.chart.U := T.chart.φ.continuousOn_invFun.comp hrc hrO
    obtain ⟨Z, hZ, hZ1⟩ := continuousOn_iff'.1 hsc (tsupport β)ᶜ (isClosed_tsupport β).isOpen_compl
    have hNW : ∀ w ∈ T.chart.U, w ∈ N → r T.chart.R w ∈ W := fun w hw h => (hN1.superset ⟨h, hw⟩).1
    have hs2 : IsScSmooth (E := (rnSc 1).prod T.i.X.Sp) (F := T.i.X.Sp) (univ ×ˢ T.chart.U) Prod.snd := (ScBanach.prodSndOp (rnSc 1) T.i.X.Sp).isScSmooth hD
    have hDN := hD.inter_isOpen (isOpen_univ.prod hN)
    refine SFT.Orientation.isScSmooth_smul_of_cover (F := T.i.X.Fm.shift) (N := univ ×ˢ N) (Z := univ ×ˢ Z) (v := fun p => e (p.1, r T.chart.R p.2)) hD (IsScSmooth.comp (F := T.i.X.Sp) hD T.chart.relOpen.isScDomain hb hs2 fun p hp => hp.2) (isOpen_univ.prod hN) (isOpen_univ.prod hZ) ?_ ?_ ?_
    · have h3 : IsScSmooth (E := (rnSc 1).prod T.i.X.Sp) (F := (rnSc 1).prod T.i.X.Sp) ((univ ×ˢ T.chart.U) ∩ (univ ×ˢ N)) fun p => (p.1, r T.chart.R p.2) :=
        IsScSmooth.scPair (F := rnSc 1) (G := T.i.X.Sp) hDN (((ScBanach.prodFstOp (rnSc 1) T.i.X.Sp).isScSmooth hD).of_subset hDN inter_subset_left) (IsScSmooth.comp (F := T.i.X.Sp) hDN T.chart.relOpen.isScDomain hrsm (hs2.of_subset hDN inter_subset_left) fun p hp => hp.1.2)
      have h4 : IsScDomain ((rnSc 1).prod T.i.X.Sp) (univ ×ˢ (T.chart.U ∩ W)) := by
        have h := hD.inter_isOpen (isOpen_univ.prod hW)
        have h5 : (univ ×ˢ (T.chart.U ∩ W) : Set ((Fin 1 → ℝ) × T.i.X.Sp 0)) = (univ ×ˢ T.chart.U) ∩ (univ ×ˢ W) := Set.ext fun p => ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩
        exact h5 ▸ h
      refine IsScSmooth.comp hDN h4 he h3 ?_
      rintro ⟨t, w⟩ ⟨⟨-, hw⟩, -, hw'⟩
      exact ⟨mem_univ _, StrongRetr.mem_U_of_mem_O T.chart.isRetraction (T.chart.r_image ▸ hrO w hw), hNW w hw hw'⟩
    · rintro ⟨t, w⟩ ⟨⟨-, hw⟩, -, hw'⟩
      exact image_eq_zero_of_notMem_tsupport (f := β) (hZ1.superset ⟨hw', hw⟩).1
    · rintro ⟨t, w⟩ ⟨-, hw⟩
      by_cases h : r T.chart.R w ∈ W
      · exact Or.inl ⟨mem_univ _, (hN1.subset ⟨h, hw⟩).1⟩
      · refine Or.inr ⟨mem_univ _, (hZ1.subset ⟨fun h1 => h ?_, hw⟩).1⟩
        have h2 := (hβs h1).2
        exact (T.chart.φ.apply_symm_apply (hrO w hw)) ▸ h2
  obtain ⟨S, hS, hp⟩ := SFT.Orientation.exists_isScPlusSection_fibre_var hfs x T.isChart_chart (Λ := fun w => T.proj hP w) (T.scFibMap_proj hP) (fun w hw η => T.proj_mem_K hP hw η) he' hβ (hβs.trans inter_subset_left)
  refine ⟨S, hS, ?_⟩
  filter_upwards [hβ1, hV.mem_nhdsSet.2 hKV] with y hy hyV
  refine ⟨T.chart_source.subset hyV.1, fun q => (hp q y hyV.1 hy).trans ?_⟩
  have h1 : r T.chart.R (T.chart.φ y) = T.chart.φ y := StrongRetr.r_eq_self T.chart.isRetraction (T.chart.r_image ▸ T.chart.φ.mapsTo_model y hyV.1)
  have h2 : b (T.chart.φ y) = 1 := (congrArg (fun w => β (T.chart.φ.symm w)) h1).trans ((congrArg β (T.chart.φ.symm_apply_apply hyV.1)).trans hy)
  have h3 : e' (q, T.chart.φ y) = e (q, T.chart.φ y) := by
    exact (congrArg₂ (fun (t : ℝ) (w : T.i.X.Sp 0) => t • e (q, w)) h2 h1).trans (one_smul ℝ _)
  exact congrArg (fun η => -(T.proj hP (T.chart.φ y) (T.i.X.Fm.toBase 1 η))) h3

end ChartTriv

end SFT
