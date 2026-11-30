import GWMemoir.S2GenProps
import GWMemoir.LocAddCmpS2

/-!
# The section spaces at `u = id` and at the Möbius centre `φ_l`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66) and pp. 7, 51,
on `sphere3`, `Q = S²`.  The bundle map `dφ_l : TS² → φ_l*TS²` gives sc-isomorphisms of the
section spaces and of the fibres at `u = id` and at `u = φ_l`, as `dρ` does for a rotation `ρ`
(`GWMemoir.S2GenIso`).  The charts of `S²` at `c` and at `φ_l(c)` do not correspond globally
(`φ_l(−c) ≠ −φ_l(c)`, `GWMemoir.mobS_neg_ne`), so here only the discs of the atlas are asked to
lie in both charts:

* `DiscsInChartsAt u' A`: `u'` maps every disc `r² ≤ 3/16` of `A` into the chart at `u'` of its
  centre; `reAtlasD u' A hD`: `A` as an atlas of `u'`;
* `BunSmoothD u u' L`: `L` is smooth in the charts wherever both `u(y)` and `u'(y)` lie in the
  charts at `u(c)` and `u'(c)`;
* `bunSecOpD`, `bunFibOpD`, **`bunSecOpD_isRep`**, **`bunFibOpD_isFormRep`**: the block
  multipliers, which represent `η ↦ L η` and `ξ ↦ L ∘ ξ`;
* **`exists_bunSecIsoD`**, **`exists_bunFibIsoD`**: the sc-isomorphisms;
* **`exists_atlas_two`**: for continuous `u, u'` an atlas whose discs lie in the charts for both;
* `mobAtlas`, `mobSecSc`, `mobFibSc`, **`exists_mobSecIso`**, **`exists_mobFibIso`**: at `φ_l`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Discs in the charts at a second centre -/

section Bundle

variable {u u' : sphere3.S → S2}

variable (u') in
/-- **`u'` maps the discs of `A` into the charts at `u'` of their centres.** -/
def DiscsInChartsAt (A : SectionAtlas (E := E2) sphere3 u) : Prop :=
  ∀ i, ∀ p ∈ KP, u' (sphere3.discPt (A.center i) (A.ε i) p) ∈
    (extChartAt 𝓘(ℝ, E2) (u' (A.center i))).source

lemma mem_KP_of_lt {p : ℝ × ℝ} (hp : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 8) : p ∈ KP := by
  simp only [KP, mem_ofPred_eq]; linarith

variable (u') in
/-- `A`, with the same disc charts, as an atlas of `u'` (there are no neck charts). -/
abbrev reAtlasD (A : SectionAtlas (E := E2) sphere3 u) (hD : DiscsInChartsAt u' A) :
    SectionAtlas (E := E2) sphere3 u' where
  nd := A.nd
  center := A.center
  ε := A.ε
  ε_pos := A.ε_pos
  disc_chart i p hp := ⟨(A.disc_chart i p hp).1, hD i p (mem_KP_of_lt hp)⟩
  disc_avoid := A.disc_avoid
  nn := A.nn
  node := A.node
  hol := A.hol
  s0 := A.s0
  isHol := A.isHol
  neck_chart j _ _ := (isEmpty_neck_of_nodes_empty rfl A).elim j
  node_nodal := A.node_nodal
  nodal_node := A.nodal_node
  cover := A.cover

lemma discsInCharts_reAtlasD {A : SectionAtlas (E := E2) sphere3 u}
    {hD : DiscsInChartsAt u' A} : DiscsInCharts (reAtlasD u' A hD) := hD

lemma discsInChartsAt_reAtlasD {A : SectionAtlas (E := E2) sphere3 u}
    {hD : DiscsInChartsAt u' A} (hA : DiscsInCharts A) : DiscsInChartsAt u (reAtlasD u' A hD) :=
  hA

variable (u u') in
/-- **The bundle map is smooth in the charts** where `u(y)` and `u'(y)` lie in the charts at
`u(c)` and `u'(c)`. -/
def BunSmoothD (L : sphere3.S → E2 →L[ℝ] E2) : Prop :=
  ∀ c y₁ : sphere3.S, u y₁ ∈ (chartAt E2 (u c)).source → u' y₁ ∈ (chartAt E2 (u' c)).source →
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 →L[ℝ] E2) ∞ (bunMat u u' L c) y₁

/-- **`L` maps continuous sections of `u*TS²` to continuous sections of `u'*TS²`.** -/
theorem isCont_bunD (hu : Continuous u) {L : sphere3.S → E2 →L[ℝ] E2} (hN : BunSmoothD u u' L)
    {η : Section E2 sphere3} (hc : IsContSection u η) :
    IsContSection u' fun y => L y (η y) := fun x => by
  have hev : (fun y => tangentCoordChange 𝓘(ℝ, E2) (u' y) (u' x) (u' y) (L y (η y))) =ᶠ[𝓝 x]
      fun y => bunMat u u' L x y (tangentCoordChange 𝓘(ℝ, E2) (u y) (u x) (u y) (η y)) := by
    filter_upwards [((chartAt E2 (u x)).open_source.preimage hu).mem_nhds
      (mem_chart_source E2 (u x))] with y hy
    exact (bunMat_tcc u' L (by rw [extChartAt_source]; exact hy) _).symm
  refine ContinuousAt.congr ?_ hev.symm
  exact (hN x x (mem_chart_source E2 (u x)) (mem_chart_source E2 (u' x))).continuousAt.clm_apply
    (hc x)

/-! ## 2. The coefficients -/

variable (A : SectionAtlas (E := E2) sphere3 u) (u') (L : sphere3.S → E2 →L[ℝ] E2)
  (hD : DiscsInChartsAt u' A)

/-- The coefficient `(i, k), (j, l)` on the section blocks: `δ_{ij} χ · e_k*(N_{zᵢ}(z_p) e_l)`. -/
def bunCoefD (o t : SIx (reAtlasD u' A hD)) : ℝ × ℝ → ℝ :=
  if o.1 = t.1 then fun p => chiP p * crd o.2 (bunMat u u' L (A.center o.1)
    (sphere3.discPt (A.center o.1) (A.ε o.1) p) (Module.finBasis ℝ E2 t.2)) else 0

/-- The coefficient `(i, d, k), (j, d', l)` on the fibre blocks. -/
def fbunCoefD (o t : Ix (reAtlasD u' A hD)) : ℝ × ℝ → ℝ :=
  if o.1 = t.1 ∧ o.2.1 = t.2.1 then fun p => chiP p * crd o.2.2 (bunMat u u' L (A.center o.1)
    (sphere3.discPt (A.center o.1) (A.ε o.1) p) (Module.finBasis ℝ E2 t.2.2)) else 0

variable {A u' L hD}

lemma contDiff_bunEntryD (hA : DiscsInCharts A) (hD : DiscsInChartsAt u' A) (hu : Continuous u)
    (hu' : Continuous u') (hN : BunSmoothD u u' L) (i : Fin A.nd)
    (k l : Fin (Module.finrank ℝ E2)) :
    ContDiff ℝ ∞ fun p => chiP p * crd k (bunMat u u' L (A.center i)
      (sphere3.discPt (A.center i) (A.ε i) p) (Module.finBasis ℝ E2 l)) := by
  refine contDiff_mul_of_compact contDiff_chiP
    (fun p hp => image_eq_zero_of_notMem_tsupport fun h => hp (tsupport_chiP h)) isClosed_KP
    (U := {p | u (sphere3.discPt (A.center i) (A.ε i) p) ∈ (chartAt E2 (u (A.center i))).source}
      ∩ {p | u' (sphere3.discPt (A.center i) (A.ε i) p) ∈ (chartAt E2 (u' (A.center i))).source})
    (((chartAt E2 (u (A.center i))).open_source.preimage
      (hu.comp (continuous_discPt sphere3_chartsOnto _ _))).inter
      ((chartAt E2 (u' (A.center i))).open_source.preimage
        (hu'.comp (continuous_discPt sphere3_chartsOnto _ _))))
    (fun p hp => ⟨by have h := hA i p hp; rwa [extChartAt_source] at h,
      by have h := hD i p hp; rwa [extChartAt_source] at h⟩) fun p hp => ?_
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2 →L[ℝ] E2) ∞ (fun p => bunMat u u' L (A.center i)
      (sphere3.discPt (A.center i) (A.ε i) p)) p :=
    (hN _ _ hp.1 hp.2).comp p (contMDiff_discPt sphere3_chartsOnto _ _ p)
  exact ((contDiff_crd k).contDiffAt.comp p
    ((contMDiffAt_iff_contDiffAt.1 h1).clm_apply contDiffAt_const)).contDiffWithinAt

lemma contDiff_bunCoefD (hA : DiscsInCharts A) (hu : Continuous u) (hu' : Continuous u')
    (hN : BunSmoothD u u' L) (o t : SIx (reAtlasD u' A hD)) :
    ContDiff ℝ ∞ (bunCoefD u' A L hD o t) := by
  unfold bunCoefD
  split_ifs
  · exact contDiff_bunEntryD hA hD hu hu' hN o.1 o.2 t.2
  · exact contDiff_const

lemma tsupport_bunCoefD (o t : SIx (reAtlasD u' A hD)) :
    tsupport (bunCoefD u' A L hD o t) ⊆ idCC.K := by
  unfold bunCoefD
  split_ifs
  · exact (tsupport_mul_subset_left).trans tsupport_chiP
  · rw [tsupport_zero]; exact empty_subset _

lemma contDiff_fbunCoefD (hA : DiscsInCharts A) (hu : Continuous u) (hu' : Continuous u')
    (hN : BunSmoothD u u' L) (o t : Ix (reAtlasD u' A hD)) :
    ContDiff ℝ ∞ (fbunCoefD u' A L hD o t) := by
  unfold fbunCoefD
  split_ifs
  · exact contDiff_bunEntryD hA hD hu hu' hN o.1 o.2.2 t.2.2
  · exact contDiff_const

lemma tsupport_fbunCoefD (o t : Ix (reAtlasD u' A hD)) :
    tsupport (fbunCoefD u' A L hD o t) ⊆ idCC.K := by
  unfold fbunCoefD
  split_ifs
  · exact (tsupport_mul_subset_left).trans tsupport_chiP
  · rw [tsupport_zero]; exact empty_subset _

/-- **The coefficients represent `η ↦ L η`.** -/
lemma sum_bunCoefD_rep (η : Section E2 sphere3) (o : SIx (reAtlasD u' A hD)) (x : ℝ × ℝ) :
    ∑ t : SIx (reAtlasD u' A hD), bunCoefD u' A L hD o t x * discRep A t.1 t.2 η x =
      discRep (reAtlasD u' A hD) o.1 o.2 (fun y => L y (η y)) x := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single o.1 (fun j _ hj => by
      refine Finset.sum_eq_zero fun l _ => ?_
      simp [bunCoefD, Ne.symm hj]) (by simp)]
  simp only [bunCoefD, discRep, ↓reduceIte]
  rw [sum_bunEntry]
  by_cases hc : discCut x = 0
  · simp [hc]
  · have hy := (A.disc_chart o.1 x (discD_of_discCut_ne hc)).2
    rw [bunMat_tcc u' L hy]

/-- **The fibre coefficients represent `ξ ↦ L ∘ ξ`.** -/
lemma sum_fbunCoefD_rep (ξ : Form E2 sphere3) (o : Ix (reAtlasD u' A hD)) (x : ℝ × ℝ) :
    ∑ t : Ix (reAtlasD u' A hD), fbunCoefD u' A L hD o t x * formDiscRep A t.1 t.2.1 t.2.2 ξ x =
      formDiscRep (reAtlasD u' A hD) o.1 o.2.1 o.2.2 (fun y => (L y).comp (ξ y)) x := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single o.1 (fun j _ hj => by
      refine Finset.sum_eq_zero fun t _ => ?_
      simp [fbunCoefD, Ne.symm hj]) (by simp)]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single o.2.1 (fun d _ hd => by
      refine Finset.sum_eq_zero fun l _ => ?_
      simp [fbunCoefD, Ne.symm hd]) (by simp)]
  simp only [fbunCoefD, formDiscRep, and_self, ↓reduceIte]
  rw [sum_bunEntry]
  by_cases hc : discCut x = 0
  · simp [hc]
  · have hy := (A.disc_chart o.1 x (discD_of_discCut_ne hc)).2
    simp only [formAt, ContinuousLinearMap.comp_apply]
    rw [bunMat_tcc u' L hy]

end Bundle

/-! ## 3. The block operators -/

section Op

variable {u u' : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  (hu' : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u')
  {L : sphere3.S → E2 →L[ℝ] E2} (hN : BunSmoothD u u' L)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) {hD : DiscsInChartsAt u' A}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The bundle map on the section blocks.** -/
def bunSecOpD : ScOperator (blocks A δ h0 hmono) (blocks (reAtlasD u' A hD) δ h0 hmono) :=
  tSc (A := reAtlasD u' A hD) (B := reAtlasD u' A hD) δ h0 hmono (fun _ _ => idCC)
    (bunCoefD u' A L hD) (contDiff_bunCoefD hA hu.continuous hu'.continuous hN)
    tsupport_bunCoefD (isEmpty_neck_of_nodes_empty rfl _)

/-- **The bundle map on the fibre blocks.** -/
def bunFibOpD :
    ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks (reAtlasD u' A hD) δ h0 hmono) :=
  fTSc (A := reAtlasD u' A hD) (B := reAtlasD u' A hD) δ h0 hmono (fun _ _ => idCC)
    (fbunCoefD u' A L hD) (contDiff_fbunCoefD hA hu.continuous hu'.continuous hN)
    tsupport_fbunCoefD (isEmpty_neck_of_nodes_empty rfl _)

variable {δ h0 hmono}

/-- **`T` represents `η ↦ L η`.** -/
theorem bunSecOpD_isRep {η : Section E2 sphere3} {v : (blocks A δ h0 hmono) 0}
    (hv : IsRep η v) :
    IsRep (A := reAtlasD u' A hD) (fun y => L y (η y)) (bunSecOpD hu hu' hN hA δ h0 hmono 0 v) := by
  refine ⟨fun i k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl (reAtlasD u' A hD)).elim j⟩
  have e : bunSecOpD hu hu' hN hA δ h0 hmono 0 v = tOp (A := reAtlasD u' A hD)
      (B := reAtlasD u' A hD) δ h0 hmono (fun _ _ => idCC) (bunCoefD u' A L hD)
      (contDiff_bunCoefD hA hu.continuous hu'.continuous hN) tsupport_bunCoefD 0 v := by
    unfold bunSecOpD; rw [tSc_zero]; rfl
  rw [e]
  filter_upwards [coeFn_tOp (A := reAtlasD u' A hD) (B := reAtlasD u' A hD) (fun _ _ => idCC)
      (bunCoefD u' A L hD) (contDiff_bunCoefD hA hu.continuous hu'.continuous hN)
      tsupport_bunCoefD v (i, k),
    ae_all_iff.2 fun t : SIx (reAtlasD u' A hD) => hv.1 t.1 t.2] with x h1 h2
  refine h1.trans ((Finset.sum_congr rfl fun t _ => ?_).trans (sum_bunCoefD_rep η (i, k) x))
  rw [← h2 t]; rfl

/-- **`T` represents `ξ ↦ L ∘ ξ` on the fibre blocks.** -/
theorem bunFibOpD_isFormRep {ξ : Form E2 sphere3} {v : (fibreBlocks A δ h0 hmono) 0}
    (hv : IsFormRep ξ v) :
    IsFormRep (A := reAtlasD u' A hD) (fun y => (L y).comp (ξ y))
      (bunFibOpD hu hu' hN hA δ h0 hmono 0 v) := by
  refine ⟨fun i d k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl (reAtlasD u' A hD)).elim j⟩
  have e : bunFibOpD hu hu' hN hA δ h0 hmono 0 v = fTOp (A := reAtlasD u' A hD)
      (B := reAtlasD u' A hD) δ h0 hmono (fun _ _ => idCC) (fbunCoefD u' A L hD)
      (contDiff_fbunCoefD hA hu.continuous hu'.continuous hN) tsupport_fbunCoefD 0 v := by
    unfold bunFibOpD; rw [fTSc_zero]; rfl
  rw [e]
  filter_upwards [coeFn_fTOp (A := reAtlasD u' A hD) (B := reAtlasD u' A hD) (fun _ _ => idCC)
      (fbunCoefD u' A L hD) (contDiff_fbunCoefD hA hu.continuous hu'.continuous hN)
      tsupport_fbunCoefD v (i, d, k),
    ae_all_iff.2 fun t : Ix (reAtlasD u' A hD) => hv.1 t.1 t.2.1 t.2.2] with x h1 h2
  refine h1.trans ((Finset.sum_congr rfl fun t _ => ?_).trans
    (sum_fbunCoefD_rep ξ (i, d, k) x))
  rw [← h2 t]; rfl

end Op

/-! ## 4. The sc-isomorphisms -/

section Iso

variable {u u' : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
  (hu' : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u')
  {L L' : sphere3.S → E2 →L[ℝ] E2} (hN : BunSmoothD u u' L) (hN' : BunSmoothD u' u L')
  (hLL : ∀ y v, L' y (L y v) = v) (hLL' : ∀ y v, L y (L' y v) = v)
  {A : SectionAtlas (E := E2) sphere3 u} (hA : DiscsInCharts A) {hD : DiscsInChartsAt u' A}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

include hu hu' hN hN' hLL hLL' hA in
/-- **The section spaces at `u` and at `u'` are sc-isomorphic** by `η ↦ L η`. -/
theorem exists_bunSecIsoD (hdA : SectionsDense A δ h0 hmono)
    (hdA' : SectionsDense (reAtlasD u' A hD) δ h0 hmono) :
    ∃ I : ScIso (sectionSc A δ h0 hmono hdA) (sectionSc (reAtlasD u' A hD) δ h0 hmono hdA'),
      ∀ (η : Section E2 sphere3) (v : (sectionSc A δ h0 hmono hdA) 0),
        IsRep η v.1 → IsRep (A := reAtlasD u' A hD) (fun y => L y (η y)) (I 0 v).1 := by
  set T := bunSecOpD hu hu' hN hA δ h0 hmono
  let S : ScOperator (blocks (reAtlasD u' A hD) δ h0 hmono) (blocks A δ h0 hmono) :=
    bunSecOpD (hD := discsInChartsAt_reAtlasD hA) hu' hu hN' discsInCharts_reAtlasD δ h0 hmono
  have hS : ∀ {ζ : Section E2 sphere3} {w : (blocks (reAtlasD u' A hD) δ h0 hmono) 0},
      IsRep ζ w → IsRep (A := A) (fun y => L' y (ζ y)) (S 0 w) := fun hw =>
    bunSecOpD_isRep (hD := discsInChartsAt_reAtlasD hA) hu' hu hN' discsInCharts_reAtlasD hw
  have eA := sectionSpace_eq_of_nodes_empty hu.continuous rfl A δ h0 hmono
  have eA' := sectionSpace_eq_of_nodes_empty hu'.continuous rfl (reAtlasD u' A hD) δ h0 hmono
  have hm : ∀ {x y : sphere3.S}, s(x, y) ∉ sphere3.nodes := fun h => notMem_empty _ h
  refine ⟨ScIso.ofInverse hdA hdA' T S (fun x hx => ?_) (fun y hy => ?_) (fun x hx => ?_)
    (fun y hy => ?_), fun η v hv => bunSecOpD_isRep hu hu' hN hA hv⟩
  · rw [eA] at hx; rw [eA']
    obtain ⟨η, hc, -, hr⟩ := hx
    exact ⟨_, isCont_bunD hu.continuous hN hc, fun x y h => absurd h hm,
      bunSecOpD_isRep hu hu' hN hA hr⟩
  · rw [eA'] at hy; rw [eA]
    obtain ⟨ζ, hc, -, hr⟩ := hy
    exact ⟨_, isCont_bunD hu'.continuous hN' hc, fun x y h => absurd h hm, hS hr⟩
  · rw [eA] at hx
    obtain ⟨η, -, -, hr⟩ := hx
    have h := hS (bunSecOpD_isRep hu hu' hN hA hr)
    have e : (fun y => L' y (L y (η y))) = η := funext fun y => hLL y (η y)
    rw [e] at h
    exact secRep_unique h hr
  · rw [eA'] at hy
    obtain ⟨ζ, -, -, hr⟩ := hy
    have h := bunSecOpD_isRep (hD := hD) hu hu' hN hA (hS hr)
    have e : (fun y => L y (L' y (ζ y))) = ζ := funext fun y => hLL' y (ζ y)
    rw [e] at h
    exact secRep_unique h hr

variable (hJ : ∀ y v, jStdMap (u' y) (L y v) = L y (jStdMap (u y) v))
  (hJ' : ∀ y v, jStdMap (u y) (L' y v) = L' y (jStdMap (u' y) v))

include hu hu' hN hN' hLL hLL' hA hJ hJ' in
/-- **The fibres of `W` over `u` and over `u'` are sc-isomorphic** by `ξ ↦ L ∘ ξ`. -/
theorem exists_bunFibIsoD (hfA : FormsDense jStd A δ h0 hmono)
    (hfA' : FormsDense jStd (reAtlasD u' A hD) δ h0 hmono) :
    ∃ K : ScIso (fibreSc jStd A δ h0 hmono hfA)
      (fibreSc jStd (reAtlasD u' A hD) δ h0 hmono hfA'),
      ∀ (ξ : Form E2 sphere3) (v : (fibreSc jStd A δ h0 hmono hfA) 0),
        IsFormRep ξ v.1 → IsFormRep (A := reAtlasD u' A hD) (fun y => (L y).comp (ξ y))
          (K 0 v).1 := by
  set T := bunFibOpD hu hu' hN hA δ h0 hmono
  let S : ScOperator (fibreBlocks (reAtlasD u' A hD) δ h0 hmono) (fibreBlocks A δ h0 hmono) :=
    bunFibOpD (hD := discsInChartsAt_reAtlasD hA) hu' hu hN' discsInCharts_reAtlasD δ h0 hmono
  have hS : ∀ {ζ : Form E2 sphere3} {w : (fibreBlocks (reAtlasD u' A hD) δ h0 hmono) 0},
      IsFormRep ζ w → IsFormRep (A := A) (fun y => (L' y).comp (ζ y)) (S 0 w) := fun hw =>
    bunFibOpD_isFormRep (hD := discsInChartsAt_reAtlasD hA) hu' hu hN' discsInCharts_reAtlasD hw
  have eA := fibreSpace_eq_formsSub jStd A δ h0 hmono
  have eA' := fibreSpace_eq_formsSub jStd (reAtlasD u' A hD) δ h0 hmono
  refine ⟨ScIso.ofInverse hfA hfA' T S (fun x hx => ?_) (fun y hy => ?_) (fun x hx => ?_)
    (fun y hy => ?_), fun ξ v hv => bunFibOpD_isFormRep hu hu' hN hA hv⟩
  · rw [eA] at hx; rw [eA']
    obtain ⟨ξ, ha, hr⟩ := hx
    exact ⟨_, isAntiOff_bun hJ ha, bunFibOpD_isFormRep hu hu' hN hA hr⟩
  · rw [eA'] at hy; rw [eA]
    obtain ⟨ζ, ha, hr⟩ := hy
    exact ⟨_, isAntiOff_bun hJ' ha, hS hr⟩
  · rw [eA] at hx
    obtain ⟨ξ, -, hr⟩ := hx
    have h := hS (bunFibOpD_isFormRep hu hu' hN hA hr)
    have e : (fun y => (L' y).comp ((L y).comp (ξ y))) = ξ :=
      funext fun y => ContinuousLinearMap.ext fun v => hLL y _
    rw [e] at h
    exact h.unique hr
  · rw [eA'] at hy
    obtain ⟨ζ, -, hr⟩ := hy
    have h := bunFibOpD_isFormRep (hD := hD) hu hu' hN hA (hS hr)
    have e : (fun y => (L y).comp ((L' y).comp (ζ y))) = ζ :=
      funext fun y => ContinuousLinearMap.ext fun v => hLL' y _
    rw [e] at h
    exact h.unique hr

end Iso

/-! ## 5. An atlas whose discs lie in the charts for two centres -/

/-- **For continuous `u, u'` there is an atlas of `u` whose discs lie in the charts for `u` and
for `u'`.** -/
theorem exists_atlas_two {u u' : sphere3.S → S2} (hu : Continuous u) (hu' : Continuous u') :
    ∃ A : SectionAtlas (E := E2) sphere3 u, DiscsInCharts A ∧ DiscsInChartsAt u' A := by
  have hW : ∀ z : sphere3.S, ∃ ε > 0, ∀ w ∈ Metric.ball (extChartAt 𝓘(ℝ, E2) z z) ε,
      w ∈ (extChartAt 𝓘(ℝ, E2) z).target ∧
        u ((extChartAt 𝓘(ℝ, E2) z).symm w) ∈ (extChartAt 𝓘(ℝ, E2) (u z)).source ∧
        u' ((extChartAt 𝓘(ℝ, E2) z).symm w) ∈ (extChartAt 𝓘(ℝ, E2) (u' z)).source := by
    intro z
    have h1 : (extChartAt 𝓘(ℝ, E2) z).target ∈ 𝓝 (extChartAt 𝓘(ℝ, E2) z z) :=
      extChartAt_target_mem_nhds z
    have h2 : ∀ v : sphere3.S → S2, Continuous v →
        (fun w => v ((extChartAt 𝓘(ℝ, E2) z).symm w)) ⁻¹' (extChartAt 𝓘(ℝ, E2) (v z)).source
          ∈ 𝓝 (extChartAt 𝓘(ℝ, E2) z z) := fun v hv => by
      have hc : ContinuousAt (fun w => v ((extChartAt 𝓘(ℝ, E2) z).symm w))
          (extChartAt 𝓘(ℝ, E2) z z) :=
        hv.continuousAt.comp (continuousAt_extChartAt_symm z)
      refine hc.preimage_mem_nhds ?_
      rw [extChartAt_to_inv]
      exact extChartAt_source_mem_nhds (v z)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      (Filter.inter_mem h1 (Filter.inter_mem (h2 u hu) (h2 u' hu')))
    exact ⟨ε, hε, fun w hw => hball hw⟩
  choose ε hε hball using hW
  set U : sphere3.S → Set sphere3.S := fun z => (extChartAt 𝓘(ℝ, E2) z).source ∩
    (extChartAt 𝓘(ℝ, E2) z) ⁻¹' Metric.ball (extChartAt 𝓘(ℝ, E2) z z) (ε z / 4) with hU
  have hUo : ∀ z, IsOpen (U z) := fun z =>
    (continuousOn_extChartAt z).isOpen_inter_preimage (isOpen_extChartAt_source z)
      Metric.isOpen_ball
  have hUz : ∀ z, z ∈ U z := fun z =>
    ⟨mem_extChartAt_source z, Metric.mem_ball_self (by linarith [hε z])⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo
    (fun y _ => mem_iUnion.2 ⟨y, hUz y⟩)
  have hplace : ∀ z (p : ℝ × ℝ), p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 →
      sphere3.place z (ε z) p ∈ Metric.ball (extChartAt 𝓘(ℝ, E2) z z) (ε z) := by
    intro z p hp
    rw [Metric.mem_ball, NodalSurface.place, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (hε z).le]
    have hn :
        ‖EuclideanSpace.single (0 : Fin 2) p.1 + EuclideanSpace.single 1 (p.2 - 1 / 2)‖ < 1 := by
      have := norm_sq_single_add_single p.1 (p.2 - 1 / 2)
      nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin 2) p.1 +
        EuclideanSpace.single 1 (p.2 - 1 / 2))]
    have := hε z
    nlinarith
  have hKP : ∀ p ∈ KP, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 := fun p hp => by
    simp only [KP, mem_ofPred_eq] at hp; linarith
  refine ⟨{
    nd := t.card
    center := fun i => (t.equivFin.symm i).1
    ε := fun i => ε (t.equivFin.symm i).1
    ε_pos := fun i => hε _
    disc_chart := fun i p hp => ⟨(hball _ _ (hplace _ p (by linarith))).1,
      (hball _ _ (hplace _ p (by linarith))).2.1⟩
    disc_avoid := fun i p _ q hq => absurd hq (notMem_empty q)
    nn := 0
    node := Fin.elim0
    hol := Fin.elim0
    s0 := Fin.elim0
    isHol := fun j => j.elim0
    neck_chart := fun j => j.elim0
    node_nodal := fun j => j.elim0
    nodal_node := fun q hq => absurd hq (notMem_empty q)
    cover := fun y => Or.inl ?_ }, fun i p hp => (hball _ _ (hplace _ p (hKP p hp))).2.1,
      fun i p hp => (hball _ _ (hplace _ p (hKP p hp))).2.2⟩
  obtain ⟨z, hzt, hyz⟩ := mem_iUnion₂.1 (ht (mem_univ y))
  obtain ⟨hys, hyb⟩ := hyz
  refine ⟨t.equivFin ⟨z, hzt⟩, ?_⟩
  simp only [Equiv.symm_apply_apply]
  set w : E2 := (ε z)⁻¹ • (extChartAt 𝓘(ℝ, E2) z y - extChartAt 𝓘(ℝ, E2) z z) with hw
  have hεz := hε z
  have hwn : ‖w‖ < 1 / 4 := by
    rw [hw, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hεz.le), ← dist_eq_norm]
    rw [mem_preimage, Metric.mem_ball] at hyb
    rw [inv_mul_lt_iff₀ hεz]; linarith
  refine ⟨(w 0, w 1 + 1 / 2), ?_, ?_⟩
  · have h := norm_sq_single_add_single (w 0) (w 1)
    rw [single_add_single_eq] at h
    simp only [add_sub_cancel_right]
    nlinarith [norm_nonneg w]
  · have hpl : sphere3.place z (ε z) (w 0, w 1 + 1 / 2) = extChartAt 𝓘(ℝ, E2) z y := by
      rw [NodalSurface.place]
      simp only [add_sub_cancel_right]
      rw [single_add_single_eq, hw, smul_smul, mul_inv_cancel₀ hεz.ne', one_smul,
        add_sub_cancel]
    rw [NodalSurface.discPt, hpl, (extChartAt 𝓘(ℝ, E2) z).left_inv hys]

end GWMemoir
