import GWMemoir.TorusSheetKernel

/-!
# Memoir Theorem 1.12 on `Z_{0,3}(T^{2n})`: a graph chart along the constant maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9); in the
book, the graph charts of the sheets of §9.5 (2021 pp. 435–439) and Theorem 15.4.1 (p. 702).

* `torusCoord`: the coordinates `E ≅ ℝⁿ` of the basis `b = torusBasis`; they carry `μ_b` to the
  Lebesgue measure (`map_torusCoord_addHaar`).
* `torusGraphChart`: on `{[ξ_e]} ∩ U` inside a restricted model chart, the graph chart with
  `p = coordinates ∘ ev_{z₀}`, `q(u) = [ξ_{b⁻¹ u}]` and `L y = ξ_{b⁻¹(·)}`.
* `torusGraphChart_tvec`: its frame at `[ξ_e]` is the coordinate frame `α e`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace MeasureTheory

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization
open GroupoidalCategory GroupoidalCategory.BasicConstruction
  GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q : TorusQ L} (A : SectionAtlas (E := E) sphere3 (fun _ => q)) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (d : ℝ) (k' : ℕ) (δ' : ℝ)
  (hδ : 0 < δ 0)

local notation "J'" => torusJ L J₀ hsq
local notation "FbT" => torusFb L hsq hskew J' A δ h0 hmono d
local notation "h339T" => torusFb_proposition_3_39 L hsq hskew J' A δ h0 hmono d
local notation "cT" => torusCover L hsq hskew J' A δ h0 hmono d
local notation "SEPT" => torusSEP L hsq hskew A δ h0 hmono d
local notation "E₀" => secSc A δ h0 hmono
local notation "ιT" => torusFibRep L hsq hskew A δ h0 hmono d k' δ'
local notation "hdT" => torusFibRep_dbarInDom (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d) G k' δ'
local notation "FT" => dbarFunctor (FbT) (h339T) (ιT) (hdT) (cT)
local notation "hz0" => zero_mem_secSc_smooth A δ h0 hmono
local notation "hfT" => memoir_theorem_1_11_torus L hsq hskew A G δ h0 hmono d k' δ' hδ
local notation "hTs" => crSc_surjective J' G δ h0 hmono hδ 0
local notation "KT" => AffOrient.kerOp (crSc J' G δ h0 hmono)
local notation "cstT" => torusCstObj L hsq hskew A δ h0 hmono d
local notation "hTFT" => torusU_tangentFaithful (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d)
local notation "hLFT" => torusU_locallyFaithful (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d)
local notation "hCR" => torus_crProps L hsq hskew A G δ h0 hmono d k' δ' hδ
local notation "sT" => dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)
local notation "ψT" => torusψ L hsq hskew A δ h0 hmono d
local notation "RT" => torusR L hsq hskew A G δ h0 hmono d k' δ' hδ

open TorusModelOrient MPolyfold AffOrient StrongBundle StrongRetr

/-! ### Coordinates and the graph chart -/

section Coord

variable {m' : ℕ} (hm : m' + 1 = Module.finrank ℝ E)

/-- The coordinates `E ≅ ℝⁿ`, `v = ∑ uᵢ bᵢ ↦ u`, of the basis `b = torusBasis`. -/
abbrev torusCoord : E ≃L[ℝ] EuclideanSpace ℝ (Fin (m' + 1)) :=
  (torusBasis hm).equivFunL.trans (EuclideanSpace.equiv (Fin (m' + 1)) ℝ).symm

/-- The coordinates send `bⱼ` to `eⱼ`. -/
theorem torusCoord_symm_single (j : Fin (m' + 1)) :
    (torusCoord hm).symm (EuclideanSpace.single j 1) = torusBasis hm j := by
  rw [ContinuousLinearEquiv.symm_apply_eq]
  ext k
  simp [Finsupp.single_apply, eq_comm]

/-- **The change of variables `u ↦ ∑ uᵢ bᵢ`**: the coordinates carry `μ_b` to Lebesgue measure. -/
theorem map_torusCoord_addHaar :
    Measure.map (torusCoord hm) (torusBasis hm).addHaar = volume := by
  rw [Module.Basis.map_addHaar, ← (EuclideanSpace.basisFun (Fin (m' + 1)) ℝ).addHaar_eq_volume]
  congr 1
  refine Module.Basis.eq_of_apply_eq fun j => ?_
  rw [Module.Basis.map_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    ← torusCoord_symm_single hm j]
  exact ContinuousLinearEquiv.apply_symm_apply _ _

end Coord

/-- The value of `ξ_v` at the first marked point is `v`. -/
theorem etaEv_cstSc0 (v : E) :
    etaEv A δ h0 hmono (sphere3.marked 0) (cstSc0 (A := A) δ h0 hmono v) = v := by
  change torusEta (cstSc0 (A := A) δ h0 hmono v) (sphere3.marked 0) = v
  rw [torusEta_cst]

/-- **`ker D₀` is the set of constants `ξ_v`.** -/
theorem kerOp_eq_range_cstSc0 :
    (KT : Set ((E₀) 0)) = range (cstSc0 (A := A) δ h0 hmono) := by
  ext v
  refine ⟨fun hv => ⟨(kerCrScEquiv J' G δ h0 hmono).symm ⟨v, hv⟩,
    congrArg Subtype.val ((kerCrScEquiv J' G δ h0 hmono).apply_symm_apply ⟨v, hv⟩)⟩, ?_⟩
  rintro ⟨e, rfl⟩
  exact crSc_cstSc0 J' G δ h0 hmono e

section Graph

variable {m' : ℕ} (hm : m' + 1 = Module.finrank ℝ E) (a : TorusE A δ h0 hmono)
  {V : Set (torusSEP L hsq hskew A δ h0 hmono d).Obj} (hV : IsOpen V) {e₀ l₀ : E} (hl₀ : l₀ ∈ L.Λ) {r : ℝ}
  (hr : ∀ e ∈ Metric.ball e₀ r, cstPt L A δ h0 hmono (e + l₀) ∈ tV L A δ h0 hmono a)
  {U : Set (torusSEP L hsq hskew A δ h0 hmono d).Obj} (hU : IsOpen U)
  (hUs : U ⊆ ((mChart L hsq hskew A δ h0 hmono d PUnit.unit a).restrictInter hV).φ.source)
  (hUb : ∀ y ∈ U, y ∈ range (torusCstObj L hsq hskew A δ h0 hmono d) → ∃ e ∈ Metric.ball e₀ r, torusCstObj L hsq hskew A δ h0 hmono d e = y)
  (hT : ∀ y ∈ range (torusCstObj L hsq hskew A δ h0 hmono d) ∩ U,
    chartVec ((mChart L hsq hskew A δ h0 hmono d PUnit.unit a).restrictInter hV).isChart ''
      (torusSEP L hsq hskew A δ h0 hmono d).X.PObj.submanifoldTangent
        (range (torusCstObj L hsq hskew A δ h0 hmono d) ∩ U) y =
      range (cstSc0 (A := A) δ h0 hmono))

include hr in
/-- The restricted model chart at a lift `ξ_{e₀ + l₀}` reads `[ξ_{e + l₀}]` as `ξ_{e + l₀}`. -/
theorem phi_cst_add {e : E} (he : e ∈ Metric.ball e₀ r) :
    ((mChart L hsq hskew A δ h0 hmono d PUnit.unit a).restrictInter hV).φ (cstT (e + l₀)) =
      cstSc0 (A := A) δ h0 hmono (e + l₀) :=
  (mem_mChart_cst L hsq hskew A δ h0 hmono d (hr e he)).2

include hl₀ hr in
/-- The restricted model chart at a lift `ξ_{e₀ + l₀}` reads `[ξ_e]` as `ξ_{e + l₀}`. -/
theorem phi_cst {e : E} (he : e ∈ Metric.ball e₀ r) :
    ((mChart L hsq hskew A δ h0 hmono d PUnit.unit a).restrictInter hV).φ (cstT e) =
      cstSc0 (A := A) δ h0 hmono (e + l₀) := by
  have : cstT e = cstT (e + l₀) := torusCstObj_eq L hsq hskew A δ h0 hmono d (by
    rw [sub_add_cancel_left]; exact L.Λ.neg_mem hl₀)
  rw [this]
  exact phi_cst_add L hsq hskew A δ h0 hmono d a hV hr he

include hl₀ hr in
/-- The coordinate of `[ξ_e]`, `e ∈ B(e₀, r)`, is that of `e + l₀`. -/
theorem coord_cst {e : E} (he : e ∈ Metric.ball e₀ r) :
    ((torusCoord hm).toContinuousLinearMap.comp (etaEv A δ h0 hmono (sphere3.marked 0)))
      (((mChart L hsq hskew A δ h0 hmono d PUnit.unit a).restrictInter hV).φ (cstT e)) =
      torusCoord hm (e + l₀) := by
  change torusCoord hm (etaEv A δ h0 hmono (sphere3.marked 0)
    (((mChart L hsq hskew A δ h0 hmono d PUnit.unit a).restrictInter hV).φ (cstT e))) = _
  rw [phi_cst L hsq hskew A δ h0 hmono d a hV hl₀ hr he, etaEv_cstSc0]

include hl₀ hr hUb in
/-- The coordinate image of `{[ξ_e]} ∩ U`. -/
theorem image_coord_eq :
    (fun y => ((torusCoord hm).toContinuousLinearMap.comp
        (etaEv A δ h0 hmono (sphere3.marked 0)))
      (((mChart L hsq hskew A δ h0 hmono d PUnit.unit a).restrictInter hV).φ y)) ''
        (range cstT ∩ U) =
      (fun e => torusCoord hm (e + l₀)) '' (Metric.ball e₀ r ∩ cstT ⁻¹' U) := by
  ext u
  constructor
  · rintro ⟨y, ⟨⟨e', rfl⟩, hyU⟩, rfl⟩
    obtain ⟨e, he, hee⟩ := hUb _ hyU ⟨e', rfl⟩
    refine ⟨e, ⟨he, by rw [mem_preimage, hee]; exact hyU⟩, ?_⟩
    simp only
    rw [← hee, coord_cst L hsq hskew A δ h0 hmono d hm a hV hl₀ hr he]
  · rintro ⟨e, ⟨he, heU⟩, rfl⟩
    refine ⟨cstT e, ⟨mem_range_self e, heU⟩, ?_⟩
    simp only
    rw [coord_cst L hsq hskew A δ h0 hmono d hm a hV hl₀ hr he]

include hU in
/-- The constants of `B(e₀, r)` with `[ξ_e] ∈ U` form an open set. -/
theorem isOpen_ball_inter_preimage :
    IsOpen (Metric.ball e₀ r ∩ cstT ⁻¹' U) :=
  Metric.isOpen_ball.inter (hU.preimage (continuous_torusCstObj L hsq hskew A δ h0 hmono d))

include hl₀ hr hUb hU in
/-- The coordinate image of `{[ξ_e]} ∩ U` is open, hence measurable. -/
theorem measurableSet_image_coord :
    MeasurableSet ((fun y => ((torusCoord hm).toContinuousLinearMap.comp
        (etaEv A δ h0 hmono (sphere3.marked 0)))
      (((mChart L hsq hskew A δ h0 hmono d PUnit.unit a).restrictInter hV).φ y)) ''
        (range cstT ∩ U)) := by
  rw [image_coord_eq L hsq hskew A δ h0 hmono d hm a hV hl₀ hr hUb]
  have h : (fun e => torusCoord hm (e + l₀)) =
      ((Homeomorph.addRight l₀).trans (torusCoord hm).toHomeomorph) := rfl
  rw [h]
  exact (((Homeomorph.addRight l₀).trans (torusCoord hm).toHomeomorph).isOpenMap _
    (isOpen_ball_inter_preimage L hsq hskew A δ h0 hmono d hU)).measurableSet

/-- **A graph chart of the constant maps** (2021 §9.5, pp. 435–439): on `{[ξ_e]} ∩ U`, for `U` inside
the model chart at the lift `ξ_{e₀ + l₀}` (restricted to `V`), whose constant maps are those of
`B(e₀, r)`, and whose tangent spaces read `ker D₀` in the chart, `p = coordinates ∘ ev_{z₀}`,
`q(u) = [ξ_{b⁻¹ u}]` and `L y = ξ_{b⁻¹(·)}`. -/
def torusGraphChart : (SEPT).X.PObj.GraphChart (m' + 1) (range cstT ∩ U) where
  φ := ((mChart L hsq hskew A δ h0 hmono d PUnit.unit a).restrictInter hV).φ
  isChart := ((mChart L hsq hskew A δ h0 hmono d PUnit.unit a).restrictInter hV).isChart
  subset_source := fun _ hy => hUs hy.2
  p := (torusCoord hm).toContinuousLinearMap.comp (etaEv A δ h0 hmono (sphere3.marked 0))
  q u := cstT ((torusCoord hm).symm u)
  q_coord := by
    rintro y ⟨⟨e', rfl⟩, hyU⟩
    obtain ⟨e, he, hee⟩ := hUb _ hyU ⟨e', rfl⟩
    rw [← hee]
    change cstT ((torusCoord hm).symm (torusCoord hm (etaEv A δ h0 hmono (sphere3.marked 0)
      (((mChart L hsq hskew A δ h0 hmono d PUnit.unit a).restrictInter hV).φ (cstT e))))) = cstT e
    rw [phi_cst L hsq hskew A δ h0 hmono d a hV hl₀ hr he, etaEv_cstSc0,
      ContinuousLinearEquiv.symm_apply_apply]
    exact torusCstObj_eq L hsq hskew A δ h0 hmono d (by
      rw [add_sub_cancel_left]; exact hl₀)
  L _ := (LinearMap.toContinuousLinearMap (cstSc0 (A := A) δ h0 hmono)).comp
    (torusCoord hm).symm.toContinuousLinearMap
  measurableSet_dom := measurableSet_image_coord L hsq hskew A δ h0 hmono d hm a hV hl₀ hr hU hUb
  p_L := fun _ _ v => by
    change torusCoord hm (etaEv A δ h0 hmono (sphere3.marked 0)
      (cstSc0 (A := A) δ h0 hmono ((torusCoord hm).symm v))) = v
    rw [etaEv_cstSc0, ContinuousLinearEquiv.apply_symm_apply]
  range_L := fun y hy => by
    change range (fun v => cstSc0 (A := A) δ h0 hmono ((torusCoord hm).symm v)) =
      chartVec ((mChart L hsq hskew A δ h0 hmono d PUnit.unit a).restrictInter hV).isChart ''
        (SEPT).X.PObj.submanifoldTangent (range cstT ∩ U) y
    rw [hT y hy]
    exact (torusCoord hm).symm.surjective.range_comp _
  hasFDerivWithinAt := fun y hy => by
    have key : ∀ e ∈ Metric.ball e₀ r,
        ((mChart L hsq hskew A δ h0 hmono d PUnit.unit a).restrictInter hV).φ
          (cstT ((torusCoord hm).symm (torusCoord hm (etaEv A δ h0 hmono (sphere3.marked 0)
            (((mChart L hsq hskew A δ h0 hmono d PUnit.unit a).restrictInter hV).φ (cstT e)))))) =
        cstSc0 (A := A) δ h0 hmono ((torusCoord hm).symm (torusCoord hm
          (etaEv A δ h0 hmono (sphere3.marked 0)
            (((mChart L hsq hskew A δ h0 hmono d PUnit.unit a).restrictInter hV).φ (cstT e))))) := by
      intro e he
      rw [phi_cst L hsq hskew A δ h0 hmono d a hV hl₀ hr he, etaEv_cstSc0,
        ContinuousLinearEquiv.symm_apply_apply]
      exact phi_cst_add L hsq hskew A δ h0 hmono d a hV hr he
    refine ((LinearMap.toContinuousLinearMap (cstSc0 (A := A) δ h0 hmono)).comp
      (torusCoord hm).symm.toContinuousLinearMap).hasFDerivAt.hasFDerivWithinAt.congr
      (fun u hu => ?_) ?_
    · obtain ⟨_, ⟨⟨e', rfl⟩, hyU⟩, rfl⟩ := hu
      obtain ⟨e, he, hee⟩ := hUb _ hyU ⟨e', rfl⟩
      rw [← hee]
      exact key e he
    · obtain ⟨⟨e', rfl⟩, hyU⟩ := hy
      obtain ⟨e, he, hee⟩ := hUb _ hyU ⟨e', rfl⟩
      rw [← hee]
      exact key e he
  continuousOn_L := continuousOn_const

local notation "cG" => torusGraphChart L hsq hskew A δ h0 hmono d hm a hV hl₀ hr hU hUs hUb hT

/-- The coordinate of `[ξ_e]` in the graph chart. -/
theorem torusGraphChart_coord {e : E} (he : e ∈ Metric.ball e₀ r) :
    (cG).coord (cstT e) = torusCoord hm (e + l₀) :=
  coord_cst L hsq hskew A δ h0 hmono d hm a hV hl₀ hr he

/-- The parametrization of the graph chart. -/
theorem torusGraphChart_q (u : EuclideanSpace ℝ (Fin (m' + 1))) :
    (cG).q u = cstT ((torusCoord hm).symm u) := rfl

/-- The coordinate domain of the graph chart. -/
theorem torusGraphChart_dom :
    (cG).dom = (fun e => torusCoord hm (e + l₀)) '' (Metric.ball e₀ r ∩ cstT ⁻¹' U) :=
  image_coord_eq L hsq hskew A δ h0 hmono d hm a hV hl₀ hr hUb

/-- The chart vectors of the frame of the graph chart are `ξ_{b₁}, …, ξ_{bₙ}`. -/
theorem torusGraphChart_chartVec_tvec {y : (SEPT).Obj} (hy : y ∈ range cstT ∩ U)
    (j : Fin (m' + 1)) :
    chartVec ((mChart L hsq hskew A δ h0 hmono d PUnit.unit a).restrictInter hV).isChart
      ((cG).tvec y j) = cstSc0 (A := A) δ h0 hmono (torusBasis hm j) := by
  have h := (cG).chartVec_tvec hy j
  refine h.trans ?_
  change cstSc0 (A := A) δ h0 hmono ((torusCoord hm).symm (EuclideanSpace.single j 1)) = _
  rw [torusCoord_symm_single]

include G k' δ' in
/-- **The frame of the graph chart at `[ξ_e]` is the coordinate frame `α e`** (`chartVec_injOn`). -/
theorem torusGraphChart_tvec {α : E → Fin (m' + 1) → (SEPT).X.PObj.TangentSpace}
    (hα : IsTorusFrame L hsq hskew A δ h0 hmono d (torusBasis hm) α) {e : E}
    (hy : cstT e ∈ range cstT ∩ U) (j : Fin (m' + 1)) : (cG).tvec (cstT e) j = α e j := by
  have hyc : cstT e ∈ ((mChart L hsq hskew A δ h0 hmono d PUnit.unit a).restrictInter hV).φ.source :=
    hUs hy.2
  have hyc' : (⟨PUnit.unit, torusP L A δ h0 hmono
      (lift L hsq hskew A δ h0 hmono d (cstT e))⟩ : (SEPT).Obj) ∈
      ((mChart L hsq hskew A δ h0 hmono d PUnit.unit a).restrictInter hV).φ.source := by
    rw [torusP_lift]; exact hyc
  have hαe : (SEPT).X.PObj.levelVal 1 ((SEPT).X.PObj.tangentProj (α e j)) =
      ⟨PUnit.unit, torusP L A δ h0 hmono (lift L hsq hskew A δ h0 hmono d (cstT e))⟩ := by
    rw [torusP_lift]; exact (hα e j).1
  have h1 := chartVec_restrictInter L hsq hskew A G δ h0 hmono d k' δ' PUnit.unit a
    (lift L hsq hskew A δ h0 hmono d (cstT e)) hV hyc' hαe
  refine chartVec_injOn ((mChart L hsq hskew A δ h0 hmono d PUnit.unit a).restrictInter hV).isChart
    hyc ((cG).tvec_mem hy j).1 (hα e j).1 ?_
  rw [torusGraphChart_chartVec_tvec L hsq hskew A δ h0 hmono d hm a hV hl₀ hr hU hUs hUb hT hy j,
    h1]
  exact ((hα e j).2).symm

end Graph
end GWMemoir
