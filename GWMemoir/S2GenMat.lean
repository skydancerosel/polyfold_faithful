import GWMemoir.S2GenRot
import GWMemoir.AtlasIndForm
import GWMemoir.CompletenessForms

/-!
# A bundle map between two centres on `S²`, read in the charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66), on `sphere3`,
`Q = S²`.  For two smooth centres `u, u' : S² → S²` and a family of linear maps
`L_y : T_{u(y)}S² → T_{u'(y)}S²`, the map `η ↦ L η` of the sections of `u*TS²` into those of
`u'*TS²` is read in the charts at `u(c)` and `u'(c)` as the matrix

  `N_c(y) = Γ_{u'(y) → u'(c)} ∘ L_y ∘ Γ_{u(c) → u(y)}`  (`bunMat`).

When `N_c` is smooth wherever `u(y)` lies in the chart at `u(c)` (`BunSmooth`), and the charts
correspond (`BunCharts`), the disc blocks of `L η` are those of `η` multiplied by smooth matrices.

* `s2_contMDiffAt_tcc`: the tangent coordinate change `x ↦ Γ_{a → b}(x)` of `S²` is smooth;
* `tcMat`, **`contMDiffAt_tcMat`**: for smooth `f : S² → S²`, `Γ_{f q → f c} ∘ df_q ∘ Γ_{c → q}`
  is smooth in `q` on the chart at `c` (where `f q` lies in the chart at `f c`);
* `s2_mem_chart_iff`, `rotS_mem_chart_iff`: the chart at `c` is `S² ∖ {−c}`, and a rotation maps
  the chart at `c` onto the chart at `ρ c`;
* `reAtlas`, `discsInCharts_reAtlas`: an atlas of `u` with the same disc charts, as an atlas of
  `u'`;
* `bunCoef`, `contDiff_bunCoef`, `tsupport_bunCoef`, `sum_bunCoef_rep`, `isCont_bun`: the
  coefficients on the section blocks; `fbunCoef`, `contDiff_fbunCoef`, `tsupport_fbunCoef`,
  `sum_fbunCoef_rep`, `isAntiOff_bun`: the same on the fibre blocks.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Tangent coordinate changes of `S²` -/

/-- **The tangent coordinate change of `S²` is smooth in the base point** on the overlap of the
two charts. -/
theorem s2_contMDiffAt_tcc {a b x₁ : S2} (ha : x₁ ∈ (chartAt E2 a).source)
    (hb : x₁ ∈ (chartAt E2 b).source) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 →L[ℝ] E2) ∞ (tangentCoordChange 𝓘(ℝ, E2) a b) x₁ := by
  have hinst : IsManifold 𝓘(ℝ, E2) (∞ + 1) S2 := by
    have e : ((∞ : ℕ∞ω) + 1) = ∞ := by simp
    rw [e]; infer_instance
  have hF := contDiffOn_fderiv_coord_change (I := 𝓘(ℝ, E2)) (n := ∞)
    ⟨chartAt E2 a, chart_mem_atlas E2 a⟩ ⟨chartAt E2 b, chart_mem_atlas E2 b⟩
  set U : Set S2 := (chartAt E2 a).source ∩ (chartAt E2 b).source
  have hU : IsOpen U := (chartAt E2 a).open_source.inter (chartAt E2 b).open_source
  have hmaps : MapsTo (extChartAt 𝓘(ℝ, E2) a) U
      (((chartAt E2 a).extend 𝓘(ℝ, E2)).symm ≫ (chartAt E2 b).extend 𝓘(ℝ, E2)).source := by
    intro x hx
    have hxa : x ∈ (extChartAt 𝓘(ℝ, E2) a).source := by rw [extChartAt_source]; exact hx.1
    refine ⟨(extChartAt 𝓘(ℝ, E2) a).map_source hxa, ?_⟩
    change (extChartAt 𝓘(ℝ, E2) a).symm (extChartAt 𝓘(ℝ, E2) a x) ∈
      (extChartAt 𝓘(ℝ, E2) b).source
    rw [(extChartAt 𝓘(ℝ, E2) a).left_inv hxa, extChartAt_source]
    exact hx.2
  have hg : ContMDiffOn 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) a) U :=
    (contMDiffOn_extChartAt (I := 𝓘(ℝ, E2)) (n := ∞) (x := a)).mono fun x hx => hx.1
  have h := (hF.contMDiffOn.comp hg hmaps).contMDiffAt (hU.mem_nhds ⟨ha, hb⟩)
  exact h

/-- `Γ_{f q → f c} ∘ df_q ∘ Γ_{c → q}`: the tangent map of `f` read in the charts at `c` and
`f c`. -/
def tcMat (f : S2 → S2) (c q : S2) : E2 →L[ℝ] E2 :=
  (tangentCoordChange 𝓘(ℝ, E2) (f q) (f c) (f q)).comp
    ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f q).comp (tangentCoordChange 𝓘(ℝ, E2) c q q))

/-- **The tangent map of a smooth `f : S² → S²` in the charts is smooth**, on the chart at
`c` where `f q` lies in the chart at `f c`. -/
theorem contMDiffAt_tcMat {f : S2 → S2} (hf : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ f) {c q₁ : S2}
    (h1 : q₁ ∈ (chartAt E2 c).source) (h2 : f q₁ ∈ (chartAt E2 (f c)).source) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 →L[ℝ] E2) ∞ (tcMat f c) q₁ := by
  have P1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 →L[ℝ] E2) ∞
      (fun q => tangentCoordChange 𝓘(ℝ, E2) (f q₁) (f c) (f q)) q₁ :=
    (s2_contMDiffAt_tcc (mem_chart_source E2 (f q₁)) h2).comp q₁ (hf q₁)
  have P2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 →L[ℝ] E2) ∞
      (inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id f (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f) q₁) q₁ :=
    (hf q₁).mfderiv_const top_add_one_le
  have P3 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 →L[ℝ] E2) ∞
      (fun q => tangentCoordChange 𝓘(ℝ, E2) c q₁ q) q₁ :=
    s2_contMDiffAt_tcc h1 (mem_chart_source E2 q₁)
  have hP := P1.clm_comp (P2.clm_comp P3)
  have hV : (chartAt E2 c).source ∩ (chartAt E2 q₁).source ∩
      f ⁻¹' ((chartAt E2 (f c)).source ∩ (chartAt E2 (f q₁)).source) ∈ 𝓝 q₁ :=
    (((chartAt E2 c).open_source.inter (chartAt E2 q₁).open_source).inter
      (((chartAt E2 (f c)).open_source.inter (chartAt E2 (f q₁)).open_source).preimage
        hf.continuous)).mem_nhds ⟨⟨h1, mem_chart_source E2 q₁⟩, h2, mem_chart_source E2 _⟩
  refine hP.congr_of_eventuallyEq ?_
  filter_upwards [hV] with q hq
  erw [inTangentCoordinates_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) id f
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f) hq.1.2 hq.2.2]
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [tcMat, ContinuousLinearMap.comp_apply, id]
  change tangentCoordChange 𝓘(ℝ, E2) (f q) (f c) (f q) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f q
      (tangentCoordChange 𝓘(ℝ, E2) c q q v)) =
    tangentCoordChange 𝓘(ℝ, E2) (f q₁) (f c) (f q) (tangentCoordChange 𝓘(ℝ, E2) (f q) (f q₁)
      (f q) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f q (tangentCoordChange 𝓘(ℝ, E2) q₁ q q
        (tangentCoordChange 𝓘(ℝ, E2) c q₁ q v))))
  rw [tangentCoordChange_comp (I := 𝓘(ℝ, E2)) (w := c) (x := q₁) (y := q) (z := q)
      ⟨⟨by rw [extChartAt_source]; exact hq.1.1, by rw [extChartAt_source]; exact hq.1.2⟩,
        mem_extChartAt_source _⟩]
  exact (tangentCoordChange_comp (I := 𝓘(ℝ, E2)) (w := f q) (x := f q₁) (y := f c) (z := f q)
    ⟨⟨mem_extChartAt_source _, by rw [extChartAt_source]; exact hq.2.2⟩,
      by rw [extChartAt_source]; exact hq.2.1⟩).symm

/-! ## 2. The charts of `S²` and rotations -/

/-- The chart of `S²` at `c` is `S² ∖ {−c}`. -/
lemma s2_mem_chart_iff {c y : S2} : y ∈ (chartAt E2 c).source ↔ y ≠ -c := by
  have h : (chartAt E2 c).source = {-c}ᶜ := stereographic'_source (n := 2) (-c)
  rw [h]
  rfl

/-- **A rotation maps the chart at `c` onto the chart at `ρ c`.** -/
lemma rotS_mem_chart_iff (R : E3 ≃ₗᵢ[ℝ] E3) {c y : S2} :
    rotS R y ∈ (chartAt E2 (rotS R c)).source ↔ y ∈ (chartAt E2 c).source := by
  rw [s2_mem_chart_iff, s2_mem_chart_iff, ← rotS_neg, (rotS_injective R).ne_iff]

/-! ## 3. The atlas at a second centre -/

section Bundle

variable {u u' : sphere3.S → S2}

variable (u u') in
/-- **The charts at `u` and at `u'` correspond**: `u(y)` in the chart at `u(c)` puts `u'(y)` in
the chart at `u'(c)`. -/
def BunCharts : Prop :=
  ∀ c y : sphere3.S, u y ∈ (chartAt E2 (u c)).source → u' y ∈ (chartAt E2 (u' c)).source

variable (u') in
/-- An atlas of `u` with the same disc and neck charts, as an atlas of `u'`. -/
abbrev reAtlas (A : SectionAtlas (E := E2) sphere3 u) (hch : BunCharts u u') :
    SectionAtlas (E := E2) sphere3 u' where
  nd := A.nd
  center := A.center
  ε := A.ε
  ε_pos := A.ε_pos
  disc_chart i p hp := ⟨(A.disc_chart i p hp).1, by
    have h := (A.disc_chart i p hp).2
    rw [extChartAt_source] at h ⊢
    exact hch _ _ h⟩
  disc_avoid := A.disc_avoid
  nn := A.nn
  node := A.node
  hol := A.hol
  s0 := A.s0
  isHol := A.isHol
  neck_chart j p hp := ⟨(A.neck_chart j p hp).1, by
    have h := (A.neck_chart j p hp).2
    rw [extChartAt_source] at h ⊢
    exact hch _ _ h⟩
  node_nodal := A.node_nodal
  nodal_node := A.nodal_node
  cover := A.cover

lemma discsInCharts_reAtlas {A : SectionAtlas (E := E2) sphere3 u} {hch : BunCharts u u'}
    (hA : DiscsInCharts A) : DiscsInCharts (reAtlas u' A hch) := fun i p hp => by
  have h := hA i p hp
  rw [extChartAt_source] at h ⊢
  exact hch _ _ h

/-! ## 4. The bundle map in the charts -/

variable (u u') in
/-- `N_c(y) = Γ_{u'(y) → u'(c)} ∘ L_y ∘ Γ_{u(c) → u(y)}`: the bundle map `L` read in the charts
at `u(c)` and `u'(c)`. -/
def bunMat (L : sphere3.S → E2 →L[ℝ] E2) (c y : sphere3.S) : E2 →L[ℝ] E2 :=
  (tangentCoordChange 𝓘(ℝ, E2) (u' y) (u' c) (u' y)).comp
    ((L y).comp (tangentCoordChange 𝓘(ℝ, E2) (u c) (u y) (u y)))

variable (u u') in
/-- The bundle map is smooth in the charts. -/
def BunSmooth (L : sphere3.S → E2 →L[ℝ] E2) : Prop :=
  ∀ c y₁ : sphere3.S, u y₁ ∈ (chartAt E2 (u c)).source →
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 →L[ℝ] E2) ∞ (bunMat u u' L c) y₁

variable (u') in
lemma bunMat_tcc (L : sphere3.S → E2 →L[ℝ] E2) {c y : sphere3.S}
    (hy : u y ∈ (extChartAt 𝓘(ℝ, E2) (u c)).source) (w : E2) :
    bunMat u u' L c y (tangentCoordChange 𝓘(ℝ, E2) (u y) (u c) (u y) w) =
      tangentCoordChange 𝓘(ℝ, E2) (u' y) (u' c) (u' y) (L y w) := by
  simp only [bunMat, ContinuousLinearMap.comp_apply]
  rw [tangentCoordChange_comp (I := 𝓘(ℝ, E2)) ⟨⟨mem_extChartAt_source _, hy⟩,
    mem_extChartAt_source _⟩, tangentCoordChange_self (mem_extChartAt_source _)]

/-- **`L` maps continuous sections of `u*TS²` to continuous sections of `u'*TS²`.** -/
theorem isCont_bun (hu : Continuous u) {L : sphere3.S → E2 →L[ℝ] E2} (hN : BunSmooth u u' L)
    {η : Section E2 sphere3} (hc : IsContSection u η) :
    IsContSection u' fun y => L y (η y) := fun x => by
  have hev : (fun y => tangentCoordChange 𝓘(ℝ, E2) (u' y) (u' x) (u' y) (L y (η y))) =ᶠ[𝓝 x]
      fun y => bunMat u u' L x y (tangentCoordChange 𝓘(ℝ, E2) (u y) (u x) (u y) (η y)) := by
    filter_upwards [((chartAt E2 (u x)).open_source.preimage hu).mem_nhds
      (mem_chart_source E2 (u x))] with y hy
    exact (bunMat_tcc u' L (by rw [extChartAt_source]; exact hy) _).symm
  refine ContinuousAt.congr ?_ hev.symm
  exact (hN x x (mem_chart_source E2 (u x))).continuousAt.clm_apply (hc x)

/-- **`L` maps the forms anti-linear along `u` to forms anti-linear along `u'`** when it
intertwines `jStd`. -/
theorem isAntiOff_bun {L : sphere3.S → E2 →L[ℝ] E2}
    (hJ : ∀ y v, jStdMap (u' y) (L y v) = L y (jStdMap (u y) v)) {ξ : Form E2 sphere3}
    (h : IsAntiOff jStd sphere3 u ξ) :
    IsAntiOff jStd sphere3 u' fun y => (L y).comp (ξ y) := fun x hx => by
  have hd := (NodalSurface.mem_antiLinearForms jStd sphere3).1 (h x hx)
  rw [NodalSurface.mem_antiLinearForms]
  intro v
  change jStdMap (u' x) (L x (ξ x v)) = -(L x (ξ x (sphere3.j.J x v)))
  rw [hJ, ← map_neg, ← hd v]
  rfl

/-! ## 5. The coefficients -/

variable (A : SectionAtlas (E := E2) sphere3 u) (u') (L : sphere3.S → E2 →L[ℝ] E2)
  (hch : BunCharts u u')

/-- The coefficient `(i, k), (j, l)` on the section blocks: `δ_{ij} χ · e_k*(N_{zᵢ}(z_p) e_l)`. -/
def bunCoef (o t : SIx (reAtlas u' A hch)) : ℝ × ℝ → ℝ :=
  if o.1 = t.1 then fun p => chiP p * crd o.2 (bunMat u u' L (A.center o.1)
    (sphere3.discPt (A.center o.1) (A.ε o.1) p) (Module.finBasis ℝ E2 t.2)) else 0

/-- The coefficient `(i, d, k), (j, d', l)` on the fibre blocks:
`δ_{ij} δ_{dd'} χ · e_k*(N_{zᵢ}(z_p) e_l)`. -/
def fbunCoef (o t : Ix (reAtlas u' A hch)) : ℝ × ℝ → ℝ :=
  if o.1 = t.1 ∧ o.2.1 = t.2.1 then fun p => chiP p * crd o.2.2 (bunMat u u' L (A.center o.1)
    (sphere3.discPt (A.center o.1) (A.ε o.1) p) (Module.finBasis ℝ E2 t.2.2)) else 0

variable {A u' L hch}

lemma contDiff_bunEntry (hA : DiscsInCharts A) (hu : Continuous u) (hN : BunSmooth u u' L)
    (i : Fin A.nd) (k l : Fin (Module.finrank ℝ E2)) :
    ContDiff ℝ ∞ fun p => chiP p * crd k (bunMat u u' L (A.center i)
      (sphere3.discPt (A.center i) (A.ε i) p) (Module.finBasis ℝ E2 l)) := by
  refine contDiff_mul_of_compact contDiff_chiP
    (fun p hp => image_eq_zero_of_notMem_tsupport fun h => hp (tsupport_chiP h)) isClosed_KP
    (U := {p | u (sphere3.discPt (A.center i) (A.ε i) p) ∈ (chartAt E2 (u (A.center i))).source})
    ((chartAt E2 (u (A.center i))).open_source.preimage
      (hu.comp (continuous_discPt sphere3_chartsOnto _ _)))
    (fun p hp => by have h := hA i p hp; rwa [extChartAt_source] at h) fun p hp => ?_
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2 →L[ℝ] E2) ∞ (fun p => bunMat u u' L (A.center i)
      (sphere3.discPt (A.center i) (A.ε i) p)) p :=
    (hN _ _ hp).comp p (contMDiff_discPt sphere3_chartsOnto _ _ p)
  exact ((contDiff_crd k).contDiffAt.comp p
    ((contMDiffAt_iff_contDiffAt.1 h1).clm_apply contDiffAt_const)).contDiffWithinAt

lemma contDiff_bunCoef (hA : DiscsInCharts A) (hu : Continuous u) (hN : BunSmooth u u' L)
    (o t : SIx (reAtlas u' A hch)) : ContDiff ℝ ∞ (bunCoef u' A L hch o t) := by
  unfold bunCoef
  split_ifs
  · exact contDiff_bunEntry hA hu hN o.1 o.2 t.2
  · exact contDiff_const

lemma tsupport_bunCoef (o t : SIx (reAtlas u' A hch)) :
    tsupport (bunCoef u' A L hch o t) ⊆ idCC.K := by
  unfold bunCoef
  split_ifs
  · exact (tsupport_mul_subset_left).trans tsupport_chiP
  · rw [tsupport_zero]; exact empty_subset _

lemma contDiff_fbunCoef (hA : DiscsInCharts A) (hu : Continuous u) (hN : BunSmooth u u' L)
    (o t : Ix (reAtlas u' A hch)) : ContDiff ℝ ∞ (fbunCoef u' A L hch o t) := by
  unfold fbunCoef
  split_ifs
  · exact contDiff_bunEntry hA hu hN o.1 o.2.2 t.2.2
  · exact contDiff_const

lemma tsupport_fbunCoef (o t : Ix (reAtlas u' A hch)) :
    tsupport (fbunCoef u' A L hch o t) ⊆ idCC.K := by
  unfold fbunCoef
  split_ifs
  · exact (tsupport_mul_subset_left).trans tsupport_chiP
  · rw [tsupport_zero]; exact empty_subset _

/-- `∑_l χ e_k*(N e_l) · β e_l*(w) = β e_k*(N w)`. -/
lemma sum_bunEntry (i : Fin A.nd) (k : Fin (Module.finrank ℝ E2)) (w : E2) (x : ℝ × ℝ) :
    ∑ l, chiP x * crd k (bunMat u u' L (A.center i) (sphere3.discPt (A.center i) (A.ε i) x)
      (Module.finBasis ℝ E2 l)) * (discCut x * crd l w) =
      discCut x * crd k (bunMat u u' L (A.center i)
        (sphere3.discPt (A.center i) (A.ε i) x) w) := by
  rw [← sum_crd_basis _ k w, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have := discCut_mul_chiP x
  linear_combination (crd k (bunMat u u' L (A.center i) (sphere3.discPt (A.center i) (A.ε i) x)
    (Module.finBasis ℝ E2 l)) * crd l w) * this

/-- **The coefficients represent `η ↦ L η`**: summed against the representatives of `η` in `A`,
they give the representatives of `L η` in the atlas at `u'`. -/
lemma sum_bunCoef_rep (η : Section E2 sphere3) (o : SIx (reAtlas u' A hch)) (x : ℝ × ℝ) :
    ∑ t : SIx (reAtlas u' A hch), bunCoef u' A L hch o t x * discRep A t.1 t.2 η x =
      discRep (reAtlas u' A hch) o.1 o.2 (fun y => L y (η y)) x := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single o.1 (fun j _ hj => by
      refine Finset.sum_eq_zero fun l _ => ?_
      simp [bunCoef, Ne.symm hj]) (by simp)]
  simp only [bunCoef, discRep, ↓reduceIte]
  rw [sum_bunEntry]
  by_cases hc : discCut x = 0
  · simp [hc]
  · have hy := (A.disc_chart o.1 x (discD_of_discCut_ne hc)).2
    rw [bunMat_tcc u' L hy]

/-- **The fibre coefficients represent `ξ ↦ L ∘ ξ`.** -/
lemma sum_fbunCoef_rep (ξ : Form E2 sphere3) (o : Ix (reAtlas u' A hch)) (x : ℝ × ℝ) :
    ∑ t : Ix (reAtlas u' A hch), fbunCoef u' A L hch o t x * formDiscRep A t.1 t.2.1 t.2.2 ξ x =
      formDiscRep (reAtlas u' A hch) o.1 o.2.1 o.2.2 (fun y => (L y).comp (ξ y)) x := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single o.1 (fun j _ hj => by
      refine Finset.sum_eq_zero fun t _ => ?_
      simp [fbunCoef, Ne.symm hj]) (by simp)]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single o.2.1 (fun d _ hd => by
      refine Finset.sum_eq_zero fun l _ => ?_
      simp [fbunCoef, Ne.symm hd]) (by simp)]
  simp only [fbunCoef, formDiscRep, and_self, ↓reduceIte]
  rw [sum_bunEntry]
  by_cases hc : discCut x = 0
  · simp [hc]
  · have hy := (A.disc_chart o.1 x (discD_of_discCut_ne hc)).2
    simp only [formAt, ContinuousLinearMap.comp_apply]
    rw [bunMat_tcc u' L hy]

end Bundle

end GWMemoir
