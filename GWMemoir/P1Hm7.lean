import GWMemoir.P1Hm6
import GWMemoir.P1FinalBd
import GWMemoir.Index46FBridge
import Polyfold.Chapter11.FaceIntersectionCounterexample

/-!
# The conditions on a section and on the domain pass to open subsets

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7, 4.23, 4.25
(pp. 102–121) and Theorem 4.6 (p. 101).

The Fredholm property and the index of `∂̄_J` on the bundle glued from charts follow from conditions
on each chart (`mb_crProps`, `mb_index_4_6`).  Here these conditions are restricted to a nonempty
open subset of a chart.

* `p1hm_prop_4_7`, `p1hm_prop_4_23`, `p1hm_prop_4_25`: the three propositions for a map on an open
  set hold on every smaller relatively open set;
* **`p1hm_47_section`**, **`p1hm_chartProps`**, **`p1hm_fillerIndex`**: `Prop_4_7_section`,
  `ChartProps` and `Index46FFillerIndex` for the restricted section;
* `p1hm_chartGood`: `P1ChartGood` (degeneracy index `0` and charts with a Hilbert norm; with it bump
  functions and empty boundary) for an open subset;
* **`p1hmDat_chart`**: all of these for the restricted bundle data `p1hmDat` and the section
  `v ↦ lift_v(g(v))`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongRetr Polyfold.StrongBundle

noncomputable section

namespace GWMemoir

universe u

/-! ## 1. Smaller domains -/

section Dom

variable {E F : ScBanach} {C U U₀ : Set (E 0)} {f : E 0 → F 0} {A H : Submodule ℝ (E 0)}

theorem p1hm_scDeriv (hU₀ : IsRelOpenInQuadrant E C U₀) (hs : U₀ ⊆ U) (hf : IsScSmooth U f)
    (hf₀ : IsScSmooth U₀ f) {x : E 1} (hx : x ∈ E.lvlSet U₀ 1) :
    scDeriv U₀ f x = scDeriv U f x :=
  scDeriv_eq_of_eqOn_relOpen hU₀ hf₀.isSc1 hf.isSc1 subset_rfl hs (fun _ _ => rfl) hx

theorem p1hm_lvl {m : ℕ} {x : E (m + 1)} (hx : x ∈ E.lvlSet U (m + 1)) :
    E.shift.toBase m x ∈ E.lvlSet U 1 := by
  rw [ScBanach.mem_lvlSet] at hx ⊢
  rw [← E.shift_toBase m x]
  exact hx

theorem p1hm_levelDeriv {D D' : E 1 → E 0 →L[ℝ] F 0} {m : ℕ} {x : E (m + 1)}
    (h : D (E.shift.toBase m x) = D' (E.shift.toBase m x)) :
    levelDeriv D m x = levelDeriv D' m x := by
  classical
  have e := congrArg (fun A : E 0 →L[ℝ] F 0 =>
    if h : ∃ T : E m →L[ℝ] F m, ∀ v, F.toBase m (T v) = A (E.toBase m v) then h.choose else 0) h
  unfold levelDeriv
  convert e

theorem p1hm_toScOperator {T T' : E 0 →L[ℝ] F 0} (h : IsScOperator T) (h' : IsScOperator T')
    (e : T = T') : h.toScOperator = h'.toScOperator := by
  subst e; rfl

theorem p1hm_prop_4_7 (hU₀ : IsRelOpenInQuadrant E C U₀) (hs : U₀ ⊆ U) (h : Prop_4_7 U f) :
    Prop_4_7 U₀ f :=
  ⟨h.1.of_subset hU₀.isScDomain hs, fun m x hx hr => h.2 m x (E.lvlSet_mono hs m hx) hr⟩

theorem p1hm_prop_4_23 (hU₀ : IsRelOpenInQuadrant E C U₀) (hs : U₀ ⊆ U) (hf : IsScSmooth U f)
    (hf₀ : IsScSmooth U₀ f) (h : Prop_4_23 U f A H hf) : Prop_4_23 U₀ f A H hf₀ := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have hd : ∀ (x : E 1) (hx : x ∈ E.lvlSet U₀ 1) (hsm : x ∈ E.smoothLvl 1),
      derivOpAt hf₀ hx hsm = derivOpAt hf (E.lvlSet_mono hs 1 hx) hsm := fun x hx hsm =>
    p1hm_toScOperator _ _ (p1hm_scDeriv hU₀ hs hf hf₀ hx)
  refine ⟨⟨fun x hx hsm => ?_, fun x hx hsm x' hx' hsm' => ?_⟩, fun m => ?_, ?_⟩
  · rw [hd]; exact h1 _ _ _
  · rw [hd, hd]; exact h2 _ _ _ _ _ _
  · obtain ⟨r, hr, h⟩ := h3 m
    exact ⟨r, hr, fun a ha har => (h a ha har).mono fun η hη => E.lvlSet_mono hs m hη⟩
  · intro K hK hKH hKs m p p₀ h y z hp hp₀ hlim hh hM he hy hz
    refine h4 K hK hKH hKs m p p₀ h y z (fun j => ⟨(hp j).1, E.lvlSet_mono hs _ (hp j).2⟩)
      (hs hp₀) hlim hh hM (fun j => ?_) hy hz
    rw [← he j]
    exact congrArg (fun T => T (h j)) (p1hm_levelDeriv (p1hm_scDeriv hU₀ hs hf hf₀
      (p1hm_lvl (hp j).2))).symm

theorem p1hm_prop_4_25 (hU₀ : IsRelOpenInQuadrant E C U₀) (hs : U₀ ⊆ U) (hf : IsScSmooth U f)
    (hf₀ : IsScSmooth U₀ f) (h : Prop_4_25 U f A H) : Prop_4_25 U₀ f A H := by
  intro m lam hl
  obtain ⟨r, hr, h⟩ := h m lam hl
  refine ⟨r, hr, fun a ha har haU η hη hηr hU w hw => ?_⟩
  rw [p1hm_levelDeriv (p1hm_scDeriv hU₀ hs hf hf₀ (p1hm_lvl haU)),
    p1hm_levelDeriv (p1hm_scDeriv hU₀ hs hf hf₀ (p1hm_lvl hU))]
  exact h a ha har (E.lvlSet_mono hs _ haU) η hη hηr (E.lvlSet_mono hs _ hU) w hw

end Dom

/-! ## 2. The restricted section -/

section Sec

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {V : Set X} [Nonempty V] [ParacompactSpace V]
  [ParacompactSpace (pullbackSpace P (Subtype.val : V → X))] (hV : IsOpen V) {f : X → Y}

theorem p1hm_restrictInter_isOpen {c : StrongBundleChart PX P} (hU : IsOpen c.U) :
    IsOpen (c.restrictInter hV).U := by
  have hr : ContinuousOn (r c.R) c.U :=
    (c.isRetraction.baseRetraction c.relOpen).isSc1.isSc0.continuousOn_base
  exact hr.isOpen_inter_preimage hU (c.isOpen_restrictOpen (s := c.φ.source ∩ V)
    inter_subset_left (c.φ.isOpen_source.inter hV))

/-- The filling of a section in a chart at `x ∈ V` is one of the restricted section. -/
theorem p1hm_filling (hf : IsSection P f) {c : StrongBundleChart PX P} {x : X}
    (hxc : x ∈ c.φ.source) (hφ0 : c.φ x = 0) (hxV : x ∈ V) (h0 : (0 : c.φ.model.E 0) ∈ c.U)
    {g : c.φ.model.E 0 → c.F 0}
    (hfill : IsFilling2021 c.relOpen c.isRetraction h0 (c.principal f) g)
    (q₀ : pullbackSpace P (Subtype.val : V → X)) :
    IsFilling2021 ((c.restrictInter hV).restrictTo B.continuous hV
        (c.restrictInter_source_subset hV) q₀).relOpen
      ((c.restrictInter hV).restrictTo B.continuous hV
        (c.restrictInter_source_subset hV) q₀).isRetraction
      (c.zero_mem_restrictInter_U hV hxc hφ0 hxV)
      (((c.restrictInter hV).restrictTo B.continuous hV
        (c.restrictInter_source_subset hV) q₀).principal (restrictSection P V f hf)) g := by
  have h0' := c.zero_mem_restrictInter_U hV hxc hφ0 hxV
  have hfill' := hfill.isFillingGerm.of_subset c.relOpen c.isRetraction (c.restrictInter hV).relOpen
    (c.restrictInter hV).isRetraction (c.restrictInter_U_subset hV) h0 h0'
  have key : IsFillingGerm (c.restrictInter hV).relOpen (c.restrictInter hV).isRetraction h0'
      (((c.restrictInter hV).restrictTo B.continuous hV
        (c.restrictInter_source_subset hV) q₀).principal (restrictSection P V f hf)) g := by
    refine { hfill' with eq_on := ?_ }
    filter_upwards [hfill'.eq_on] with z hz hzO
    rw [← hz hzO]
    exact StrongBundleChart.principal_restrictTo hV B.continuous _ q₀ hf
      (((c.restrictInter hV).r_image) ▸ hzO)
  exact key.isFilling2021 (zero_mem_O_of_chart (c := c.restrictInter hV)
    (c.mem_restrictInter_source hV hxc hxV) hφ0)

/-- **Proposition 4.7 for the restricted section.** -/
theorem p1hm_47_section (h : Prop_4_7_section B f) :
    Prop_4_7_section (B.restrictOpen hV) (restrictSection P V f h.1.1) := by
  refine ⟨h.1.restrictOpen hV, fun m v hv hdl => ?_⟩
  rw [MPolyfold.mem_levelSet_restrictOpen_iff] at hv ⊢
  refine h.2 m v.1 hv fun c hc hmem => ?_
  have hvV : v.1 ∈ c.φ.source := by
    rw [c.source_eq, mem_preimage, h.1.1 v.1] at hmem; exact hmem
  have hv' : v.1 ∈ (c.restrictInter hV).φ.source := c.mem_restrictInter_source hV hvV v.2
  exact hdl _ (StrongBundle.restrictInter_restrictTo_mem hV (B.isChart_of_mem hc)
    (restrictSection P V f h.1.1 v)) hv'

/-- **`ChartProps` for the restricted section.** -/
theorem p1hm_chartProps (hf : IsSection P f) {x : X} (hxV : x ∈ V)
    (h : ChartProps (B := B) f x) :
    ChartProps (B := B.restrictOpen hV) (restrictSection P V f hf) ⟨x, hxV⟩ := by
  obtain ⟨c, hc, hxc, hφ0, h0, hUo, g, hfill, A, H, h47, h423, h425, hAH, hA, B', X', hBX, hB',
    hAB, hXH, hker, hint⟩ := h
  set q₀ : pullbackSpace P (Subtype.val : V → X) := restrictSection P V f hf ⟨x, hxV⟩
  have h0' := c.zero_mem_restrictInter_U hV hxc hφ0 hxV
  have hs := c.restrictInter_U_subset hV
  have hU₀ := (c.restrictInter hV).relOpen
  have h47' := p1hm_prop_4_7 hU₀ hs h47
  have hd : scDeriv (c.restrictInter hV).U g 0 = scDeriv c.U g 0 :=
    p1hm_scDeriv hU₀ hs h47.1 h47'.1 (by rw [ScBanach.mem_lvlSet, map_zero]; exact h0')
  refine ⟨(c.restrictInter hV).restrictTo B.continuous hV (c.restrictInter_source_subset hV) q₀,
    StrongBundle.restrictOpen_isChart_restrictTo hV (hc.restrictInter hV) _ q₀,
    c.mem_restrictInter_source hV hxc hxV, hφ0, h0', p1hm_restrictInter_isOpen hV hUo, g,
    p1hm_filling (B := B) hV hf hxc hφ0 hxV h0 hfill q₀, A, H, h47',
    p1hm_prop_4_23 hU₀ hs h47.1 h47'.1 h423, p1hm_prop_4_25 hU₀ hs h47.1 h47'.1 h425, hAH, hA,
    B', X', hBX, hB', hAB, hXH, ?_, hint⟩
  have hk : ∀ T T' : c.φ.model.E 0 →L[ℝ] c.F 0, T = T' →
      LinearMap.ker (T' : c.φ.model.E 0 →ₗ[ℝ] c.F 0) ≤ B' →
      LinearMap.ker (T : c.φ.model.E 0 →ₗ[ℝ] c.F 0) ≤ B' := by
    rintro T _ rfl h
    exact h
  exact hk _ _ hd hker

/-- **The filling index of the restricted section.** -/
theorem p1hm_fillerIndex (hf : IsSection P f) {x : X} (hxV : x ∈ V) {i : ℤ}
    (h : Index46FFillerIndex B f x i) :
    Index46FFillerIndex (B.restrictOpen hV) (restrictSection P V f hf) ⟨x, hxV⟩ i := by
  obtain ⟨c, hc, hxc, hφ0, h0, g, hfill, hg, hF, hi⟩ := h
  set q₀ : pullbackSpace P (Subtype.val : V → X) := restrictSection P V f hf ⟨x, hxV⟩
  have h0' := c.zero_mem_restrictInter_U hV hxc hφ0 hxV
  have hs := c.restrictInter_U_subset hV
  have hU₀ := (c.restrictInter hV).relOpen
  have hg' : IsScSmooth (c.restrictInter hV).U g := hg.of_subset hU₀.isScDomain hs
  have hd : scDeriv (c.restrictInter hV).U g 0 = scDeriv c.U g 0 :=
    p1hm_scDeriv hU₀ hs hg hg' (by rw [ScBanach.mem_lvlSet, map_zero]; exact h0')
  refine ⟨(c.restrictInter hV).restrictTo B.continuous hV (c.restrictInter_source_subset hV) q₀,
    StrongBundle.restrictOpen_isChart_restrictTo hV (hc.restrictInter hV) _ q₀,
    c.mem_restrictInter_source hV hxc hxV, hφ0, h0', g,
    p1hm_filling (B := B) hV hf hxc hφ0 hxV h0 hfill q₀, hg', ?_⟩
  change (scDeriv (c.restrictInter hV).U g 0).IsFredholm ∧
    fredholmIndex (scDeriv (c.restrictInter hV).U g 0) = i
  rw [hd]
  exact ⟨hF, hi⟩

omit [T2Space Y] [ParacompactSpace Y] [∀ x, AddCommGroup (P ⁻¹' {x})]
  [∀ x, Module ℝ (P ⁻¹' {x})] [ParacompactSpace (pullbackSpace P (Subtype.val : V → X))] in
/-- **`P1ChartGood` for an open subset.** -/
theorem p1hm_chartGood (h : P1ChartGood PX) : P1ChartGood (PX.restrictOpen hV) := fun v => by
  obtain ⟨h0, φ, hφ, hx, hq⟩ := h v.1
  refine ⟨(MPolyfold.degIndex_restrictOpen PX hV v).trans h0,
    (φ.restrict (s := φ.source ∩ V) inter_subset_left (φ.isOpen_source.inter hV)).restrictTo
      inter_subset_right,
    MPolyfold.isChart_restrictTo hV (MPolyfold.IsChart.restrict PX hφ _ _) _, ⟨hx, v.2⟩, hq⟩

end Sec

/-! ## 3. The restricted bundle data -/

section Dat

variable {C : GroupoidalCategory.{u}} {Ψ : C.Uniformizer} {F : Type u} [NormedAddCommGroup F]
  [NormedSpace ℝ F] (D : GwIsoBunData Ψ F) (V : Set Ψ.O) [Nonempty V] (hV : IsOpen V)
  (hs : Subsingleton Ψ.G) (g : ∀ x, D.rep.L x)

/-- **The conditions of `mb_crProps` and `mb_index_4_6` on a chart pass to a nonempty open
subset**, for the restricted bundle data and the section `v ↦ lift_v(g(v))`. -/
theorem p1hmDat_chart {i : ℤ} (h47 : Prop_4_7_section D.B fun x => D.lift x (g x))
    (hch : ∀ x ∈ Ψ.P.smoothSet, ChartProps (B := D.B) (fun x => D.lift x (g x)) x)
    (hfi : ∀ x ∈ Ψ.P.smoothSet, Index46FFillerIndex D.B (fun x => D.lift x (g x)) x i) :
    Prop_4_7_section (p1hmDat D V hV hs).B (fun v : V => (p1hmDat D V hV hs).lift v (g v.1)) ∧
    (∀ v ∈ (p1hmRestr Ψ V hV hs).P.smoothSet, ChartProps (B := (p1hmDat D V hV hs).B)
      (fun v : V => (p1hmDat D V hV hs).lift v (g v.1)) v) ∧
    ∀ v ∈ (p1hmRestr Ψ V hV hs).P.smoothSet, Index46FFillerIndex (p1hmDat D V hV hs).B
      (fun v : V => (p1hmDat D V hV hs).lift v (g v.1)) v i := by
  have hp : ParacompactSpace V := Ψ.P.paracompactSpace_subtype V
  have hK : ParacompactSpace (pullbackSpace D.p (Subtype.val : V → Ψ.O)) :=
    paracompactSpace_pullbackSpace (Ψ.P.restrictOpen hV) D.B
  have hsm : ∀ v : V, v ∈ (p1hmRestr Ψ V hV hs).P.smoothSet → v.1 ∈ Ψ.P.smoothSet := fun v hv =>
    (MPolyfold.mem_smoothSet_restrictOpen_iff hV v).1 hv
  exact ⟨p1hm_47_section hV h47,
    fun v hv => p1hm_chartProps hV h47.1.1 v.2 (hch v.1 (hsm v hv)),
    fun v hv => p1hm_fillerIndex hV h47.1.1 v.2 (hfi v.1 (hsm v hv))⟩

end Dat

end GWMemoir
