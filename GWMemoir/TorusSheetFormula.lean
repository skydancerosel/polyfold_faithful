import GWMemoir.TorusSheetGraph

/-!
# Memoir Theorem 1.12 on `Z_{0,3}(T^{2n})`: the integral formula along the constant maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9); in the
book, Definition 9.3.5 (2021 p. 426), the sheet integrals of §9.5 and (9.20) (p. 437), Theorem
9.5.4 (p. 438), Definition 9.5.6 (p. 439), Theorem 15.4.1 and Definition 15.4.2 (pp. 701–702).

* `integ_cst_eq`: on a sheet `{[ξ_e]} ∩ U` with a positive graph-chart frame, the sheet integral
  of `ω` over `[ξ_{A'}]` is `∫_{A'} ω(α e) dμ_b(e)` (change of variables `u ↦ ∑ uᵢ bᵢ`).
* `exists_integrableOn_ball`: `e ↦ ω(α e)` is integrable near `e₀`.
* **`torusLocalFormula`**: `TorusLocalFormula hm`. The oriented tame structure is the restriction
  of a structure described by kernels for the canonical orientation; the frames of the graph
  chart are positive for it (`torus_mem_frames`).
* **`torus_integralFormula`**: `TorusIntegralFormula hm` for cocompact `Λ`, `0 < δ₀`.

The local formula is stated for `A' ⊆ B(e₀, r)`, where `e ↦ [ξ_e]` is injective; this is the
form in which `torus_integralFormula_of_local` uses it.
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

section Sheet

variable {m' : ℕ} (hm : m' + 1 = Module.finrank ℝ E) (a : TorusE A δ h0 hmono)
  {V : Set (torusSEP L hsq hskew A δ h0 hmono d).Obj} (hV : IsOpen V) {e₀ l₀ : E}
  (hl₀ : l₀ ∈ L.Λ) {r : ℝ}
  (hr : ∀ e ∈ Metric.ball e₀ r, cstPt L A δ h0 hmono (e + l₀) ∈ tV L A δ h0 hmono a)
  {U : Set (torusSEP L hsq hskew A δ h0 hmono d).Obj} (hU : IsOpen U)
  (hUs : U ⊆ ((mChart L hsq hskew A δ h0 hmono d PUnit.unit a).restrictInter hV).φ.source)
  (hUb : ∀ y ∈ U, y ∈ range (torusCstObj L hsq hskew A δ h0 hmono d) →
    ∃ e ∈ Metric.ball e₀ r, torusCstObj L hsq hskew A δ h0 hmono d e = y)
  (hT : ∀ y ∈ range (torusCstObj L hsq hskew A δ h0 hmono d) ∩ U,
    chartVec ((mChart L hsq hskew A δ h0 hmono d PUnit.unit a).restrictInter hV).isChart ''
      (torusSEP L hsq hskew A δ h0 hmono d).X.PObj.submanifoldTangent
        (range (torusCstObj L hsq hskew A δ h0 hmono d) ∩ U) y =
      range (cstSc0 (A := A) δ h0 hmono))
  {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω] (F : (torusSEP L hsq hskew A δ h0 hmono d).X.FormEval (m' + 1) Ω)

local notation "cG" => torusGraphChart L hsq hskew A δ h0 hmono d hm a hV hl₀ hr hU hUs hUb hT

/-- The coordinate map `e ↦ b⁻¹(e + l₀)`. -/
abbrev torusShiftCoord (l₀ : E) : E ≃ₜ EuclideanSpace ℝ (Fin (m' + 1)) :=
  (Homeomorph.addRight l₀).trans (torusCoord hm).toHomeomorph

/-- `e ↦ b⁻¹(e + l₀)` carries `μ_b` to Lebesgue measure. -/
theorem measurePreserving_torusShiftCoord (l₀ : E) :
    MeasurePreserving (torusShiftCoord hm l₀) (torusBasis hm).addHaar volume := by
  have h1 : MeasurePreserving (fun e : E => e + l₀) (torusBasis hm).addHaar
      (torusBasis hm).addHaar := measurePreserving_add_right _ l₀
  have h2 : MeasurePreserving (torusCoord hm) (torusBasis hm).addHaar volume :=
    ⟨(torusCoord hm).continuous.measurable, map_torusCoord_addHaar hm⟩
  exact h2.comp h1

/-- The graph-chart coordinates of `[ξ_{A'}]`, `A' ⊆ B(e₀, r)`. -/
theorem image_coord_cst_image {A' : Set E} (hA' : A' ⊆ Metric.ball e₀ r ∩ cstT ⁻¹' U) :
    (cG).coord '' (cstT '' A') = torusShiftCoord hm l₀ '' A' := by
  rw [image_image]
  exact image_congr fun e he =>
    torusGraphChart_coord L hsq hskew A δ h0 hmono d hm a hV hl₀ hr hU hUs hUb hT (hA' he).1

include G k' δ' in
/-- **The sheet integral along the constant maps** (2021 §9.5, pp. 435–439): on the sheet
`N = {[ξ_e]} ∩ U` with an orientation for which the frames of the graph chart are positive, for
measurable `A' ⊆ B(e₀, r)` with `[ξ_{A'}] ⊆ U`, `∫_{[ξ_{A'}] ∩ N} ω|(N, o) = ∫_{A'} ω(α e) dμ_b(e)`. -/
theorem integ_cst_eq {N : Set (SEPT).Obj} (hN : N = range cstT ∩ U) (hNs : N ∈ F.sheets)
    (o : (SEPT).X.PObj.SubmanifoldOrientation N (m' + 1))
    (hpos : ∀ y ∈ N, (o.tangent y).IsPos ((cG).tvec y))
    {α : E → Fin (m' + 1) → (SEPT).X.PObj.TangentSpace}
    (hα : IsTorusFrame L hsq hskew A δ h0 hmono d (torusBasis hm) α) (w : Ω) {A' : Set E}
    (hA' : A' ⊆ Metric.ball e₀ r ∩ cstT ⁻¹' U) (hA'm : MeasurableSet A') :
    F.integ w N o.tangent (cstT '' A' ∩ N) = ∫ e in A', F.ev w (α e) ∂(torusBasis hm).addHaar := by
  subst hN
  have hAN : cstT '' A' ⊆ range cstT ∩ U := by
    rintro _ ⟨e, he, rfl⟩; exact ⟨mem_range_self e, (hA' he).2⟩
  have hA : cstT '' A' ∩ (range cstT ∩ U) = cstT '' A' := inter_eq_left.2 hAN
  have hemb := (torusShiftCoord hm l₀).measurableEmbedding
  have him := image_coord_cst_image L hsq hskew A δ h0 hmono d hm a hV hl₀ hr hU hUs hUb hT hA'
  rw [EpGroupoid.FormEval.integ_eq hNs o, ← F.chartInteg_congr hNs.1 hNs.1 (cG) (EpGroupoid.FormEval.chart hNs) o o w
    (by rw [hA]; exact fun y hy => ⟨hAN hy, hAN hy⟩)
    (by rw [hA, him]; exact (hemb.measurableSet_image' hA'm).nullMeasurableSet) (fun _ _ => rfl)]
  unfold EpGroupoid.FormEval.chartInteg
  rw [hA, inter_eq_left.2 hAN, him,
    (measurePreserving_torusShiftCoord hm l₀).setIntegral_image_emb hemb]
  refine setIntegral_congr_fun hA'm fun e he => ?_
  have hq : (cG).q (torusShiftCoord hm l₀ e) = cstT e := by
    rw [torusGraphChart_q]
    change cstT ((torusCoord hm).symm (torusCoord hm (e + l₀))) = cstT e
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact torusCstObj_eq L hsq hskew A δ h0 hmono d (by rw [add_sub_cancel_left]; exact hl₀)
  have hy : cstT e ∈ range cstT ∩ U := ⟨mem_range_self e, (hA' he).2⟩
  rw [hq]
  unfold EpGroupoid.FormEval.density
  rw [MPolyfold.GraphChart.frameSgn, if_pos (hpos _ hy), one_mul]
  congr 1
  funext j
  exact torusGraphChart_tvec L hsq hskew A G δ h0 hmono d k' δ' hm a hV hl₀ hr hU hUs hUb hT hα hy j

include G k' δ' a hV hl₀ hr hU hUs hUb hT in
/-- **`e ↦ ω(α e)` is integrable on a ball around `e₀`**: it is continuous along the sheet
(`ev_continuousOn`, the chart vectors of the frame are constant). -/
theorem exists_integrableOn_ball {N : Set (SEPT).Obj} (hN : N = range cstT ∩ U)
    (hNs : (SEPT).X.PObj.IsSmoothSubmanifold N)
    {α : E → Fin (m' + 1) → (SEPT).X.PObj.TangentSpace}
    (hα : IsTorusFrame L hsq hskew A δ h0 hmono d (torusBasis hm) α) (w : Ω) (hr0 : 0 < r)
    (he₀U : cstT e₀ ∈ U) :
    ∃ r' > 0, IntegrableOn (fun e => F.ev w (α e)) (Metric.ball e₀ r') (torusBasis hm).addHaar := by
  subst hN
  have hcont : ContinuousOn (fun z => F.ev w ((cG).tvec z)) (range cstT ∩ U) :=
    F.ev_continuousOn w hNs (cG).isChart (fun y hy => ⟨hy, hUs hy.2⟩) (cG).tvec
      (fun z hz j => (cG).tvec_mem hz j)
      (continuousOn_const.congr fun z hz => funext fun j =>
        torusGraphChart_chartVec_tvec L hsq hskew A δ h0 hmono d hm a hV hl₀ hr hU hUs hUb hT hz j)
  have hSo := isOpen_ball_inter_preimage L hsq hskew A δ h0 hmono d (e₀ := e₀) (r := r) hU
  have h2 : ContinuousOn (fun e => F.ev w (α e)) (Metric.ball e₀ r ∩ cstT ⁻¹' U) := by
    refine (hcont.comp (continuous_torusCstObj L hsq hskew A δ h0 hmono d).continuousOn
      fun e he => ⟨mem_range_self e, he.2⟩).congr fun e he => ?_
    have hy : cstT e ∈ range cstT ∩ U := ⟨mem_range_self e, he.2⟩
    change F.ev w (α e) = F.ev w ((cG).tvec (cstT e))
    congr 1
    funext j
    exact (torusGraphChart_tvec L hsq hskew A G δ h0 hmono d k' δ' hm a hV hl₀ hr hU hUs hUb hT hα
      hy j).symm
  obtain ⟨ε, hε, hεS⟩ := Metric.isOpen_iff.1 hSo e₀ ⟨Metric.mem_ball_self hr0, he₀U⟩
  refine ⟨ε / 2, half_pos hε, ?_⟩
  refine ((h2.mono ((Metric.closedBall_subset_ball (half_lt_self hε)).trans hεS)).integrableOn_compact
    (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall

end Sheet

/-- **The local measure from the sheet integrals** ((9.20), 2021 p. 437): the isotropy groups are
trivial, `π⁻¹(|[ξ_{A'}]|) = [ξ_{A'}]`, and the weights sum to `1`. -/
theorem torus_localMeasure_eq {m' : ℕ} {Θ' : (SEPT).Obj → ℚ} {x : (SEPT).Obj}
    (C : (SEPT).X.OrientedTameStructure (m' + 1) Θ' x) (hσ : ∑ i, (C.σ i : ℝ) = 1)
    (w : (SEPT).baseEP.epFormsInfty (m' + 1)) {A' : Set E} {I : ℝ}
    (hform : ∀ i, ((SEPT).baseEP.epFormsInftyEval (m' + 1)).integ w (C.M i) (C.orient i).tangent
      (cstT '' A' ∩ C.M i) = I) :
    C.localMeasure (((SEPT).baseEP.epFormsInftyEval (m' + 1)).sheetIntegration (Nat.succ_pos m'))
      w (ψT '' A') = I := by
  have hpre : (SEPT).X.π ⁻¹' (ψT '' A') = cstT '' A' := by
    rw [show ψT '' A' = (SEPT).X.π '' (cstT '' A') from
      (image_image (SEPT).X.π cstT A').symm]
    exact preimage_image_eq _ (torusSEP_π_injective L hsq hskew A δ h0 hmono d)
  unfold EpGroupoid.OrientedTameStructure.localMeasure EpGroupoid.OrientedTameStructure.sheetSum
  rw [card_isotropy_torusSEP, hpre, Nat.cast_one, inv_one, one_mul]
  change ∑ i, (C.σ i : ℝ) * ((SEPT).baseEP.epFormsInftyEval (m' + 1)).integ w (C.M i)
    (C.orient i).tangent (cstT '' A' ∩ C.M i) = _
  rw [Finset.sum_congr rfl fun i _ => by rw [hform i], ← Finset.sum_mul, hσ, one_mul]

set_option maxHeartbeats 1000000 in
-- the structure described by kernels unfolds the trivial perturbation
/-- **The local formula along the constant maps** (Memoir Theorem 1.12, p. 9; Definition 9.3.5,
2021 p. 426, (9.20), p. 437, Theorem 15.4.1, p. 702): `TorusLocalFormula hm`. -/
theorem torusLocalFormula {m' : ℕ} (hm : m' + 1 = Module.finrank ℝ E) :
    TorusLocalFormula L hsq hskew A G δ h0 hmono d k' δ' hδ hm := by
  intro n U' hcc w α hα e₀
  obtain ⟨K, hc, hn, hR⟩ :=
    torus_exists_kernelBranching L hsq hskew A G δ h0 hmono d k' δ' hδ hcc hm e₀
  obtain ⟨l₀, hl₀, ha₀⟩ := exists_lift_cst L hsq hskew A δ h0 hmono d e₀
  obtain ⟨r, hr0, hr2, hr⟩ := exists_radius_cst L A δ h0 hmono e₀ l₀ _ ha₀
  set a₀ := lift L hsq hskew A δ h0 hmono d (cstT e₀) with ha₀def
  set W' := ((mChart L hsq hskew A δ h0 hmono d PUnit.unit a₀).restrictInter K.isOpen_O).φ.source ∩
    torusCls L hsq hskew A δ h0 hmono d ⁻¹' ((QuotientAddGroup.mk : E → E ⧸ L.Λ) ''
      Metric.ball e₀ r) with hW'
  have hW'o : IsOpen W' :=
    ((mChart L hsq hskew A δ h0 hmono d PUnit.unit a₀).restrictInter K.isOpen_O).φ.isOpen_source.inter
      ((QuotientAddGroup.isOpenMap_coe _ Metric.isOpen_ball).preimage
        (continuous_torusCls L hsq hskew A δ h0 hmono d))
  have hx : cstT e₀ ∈ W' := by
    refine ⟨⟨mem_lift L hsq hskew A δ h0 hmono d (cstT e₀), K.U_subset K.mem_U⟩, ?_⟩
    rw [mem_preimage, torusCls_cst]
    exact mem_image_of_mem _ (Metric.mem_ball_self hr0)
  obtain ⟨C, hS, hCT, hCW, -, hsh⟩ := EpLocal.exists_restrict_mem_sheets_subset_sheet
    ((SEPT).baseEP.epFormsInftyEval (m' + 1)) (EpGroupoid.FormEval.tameOpen _)
    (K.toOrientedTame hc hn) hR hW'o hx
  have hUs : C.U ⊆ ((mChart L hsq hskew A δ h0 hmono d PUnit.unit a₀).restrictInter
      K.isOpen_O).φ.source := fun y hy => (hCW hy).1
  have hUb : ∀ y ∈ C.U, y ∈ range cstT → ∃ e ∈ Metric.ball e₀ r, cstT e = y := by
    rintro y hy ⟨e', rfl⟩
    have h := (hCW hy).2
    rw [mem_preimage, torusCls_cst] at h
    obtain ⟨e, he, hee⟩ := h
    refine ⟨e, he, torusCstObj_eq L hsq hskew A δ h0 hmono d ?_⟩
    have := L.Λ.neg_mem (QuotientAddGroup.eq.1 hee)
    rwa [neg_add_eq_sub, neg_sub] at this
  have hΘ := torus_theta_eq L hsq hskew A G δ h0 hmono d k' δ' hδ
  obtain ⟨hM, hσ⟩ := EpLocal.M_eq_of_indicator hΘ C.toLocalBranchingStructure (mem_range_self e₀)
  have hne : Nonempty C.ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hσ
    exact zero_ne_one hσ
  obtain ⟨i₀⟩ := hne
  have hK : ∀ i, ∀ y ∈ C.M i, ∃ j, y ∈ K.M j ∧ C.M i = K.M j ∩ C.U ∧
      (C.orient i).tangent y = K.orTangent (RT).hF.2 (RT).hsec (RT).o j y := by
    intro i y hy
    obtain ⟨j, hMj, htj⟩ := hsh i
    have ht : (C.orient i).tangent y = K.orTangent (RT).hF.2 (RT).hsec (RT).o j y := by
      rw [htj y hy]
      exact KernelBranching.tangent_cast_aux (hn j) (K.orient hc j) y
    exact ⟨j, (hMj ▸ hy).1, hMj, ht⟩
  have hT : ∀ y ∈ range cstT ∩ C.U,
      chartVec ((mChart L hsq hskew A δ h0 hmono d PUnit.unit a₀).restrictInter K.isOpen_O).isChart ''
        (SEPT).X.PObj.submanifoldTangent (range cstT ∩ C.U) y =
      range (cstSc0 (A := A) δ h0 hmono) := by
    intro y hy
    have hy' : y ∈ C.M i₀ := by rw [hM i₀]; exact hy
    obtain ⟨j, hyK, hMj, -⟩ := hK i₀ y hy'
    rw [← hM i₀, hMj, MPolyfold.submanifoldTangent_inter_isOpen C.isOpen_U hy.2,
      torus_chartVec_tangent L hsq hskew A G δ h0 hmono d k' δ' hδ K hyK a₀ ⟨hUs hy.2 |>.1, (hUs hy.2).2⟩,
      kerOp_eq_range_cstSc0]
  have hpos : ∀ i, ∀ y ∈ C.M i, ((C.orient i).tangent y).IsPos
      ((torusGraphChart L hsq hskew A δ h0 hmono d hm a₀ K.isOpen_O hl₀ hr C.isOpen_U hUs hUb
        hT).tvec y) := by
    intro i y hy
    obtain ⟨j, hyK, hMj, ht⟩ := hK i y hy
    have hyN : y ∈ range cstT ∩ C.U := by rw [← hM i]; exact hy
    rw [ht]
    refine ⟨hn j, torus_mem_frames L hsq hskew A G δ h0 hmono d k' δ' hδ K hyK a₀ (hUs hyN.2)
      ((hn j).trans hm) _ (fun k => ?_) (fun k => ?_)⟩
    · have h := (torusGraphChart L hsq hskew A δ h0 hmono d hm a₀ K.isOpen_O hl₀ hr C.isOpen_U hUs
        hUb hT).tvec_mem hyN (Fin.cast (hn j) k)
      have hTy : (SEPT).X.PObj.submanifoldTangent (range cstT ∩ C.U) y =
          (SEPT).X.PObj.submanifoldTangent (K.M j) y := by
        rw [← hM i, hMj, MPolyfold.submanifoldTangent_inter_isOpen C.isOpen_U hyN.2]
      exact hTy ▸ h
    · rw [torusGraphChart_chartVec_tvec L hsq hskew A δ h0 hmono d hm a₀ K.isOpen_O hl₀ hr
        C.isOpen_U hUs hUb hT hyN, Module.Basis.reindex_apply]
      rfl
  refine ⟨r, hr0, hr2, C, hS, hCT, fun y hy hyr => hUb y hy hyr,
    exists_integrableOn_ball L hsq hskew A G δ h0 hmono d k' δ' hm a₀ K.isOpen_O hl₀ hr C.isOpen_U
      hUs hUb hT _ (hM i₀) (C.isSubmanifoldOfDim i₀).1 hα w hr0 C.mem_U, fun A' hA' hA'm => ?_⟩
  exact torus_localMeasure_eq L hsq hskew A δ h0 hmono d C (by exact_mod_cast hσ) w fun i =>
    integ_cst_eq L hsq hskew A G δ h0 hmono d k' δ' hm a₀ K.isOpen_O hl₀ hr C.isOpen_U
      hUs hUb hT ((SEPT).baseEP.epFormsInftyEval (m' + 1)) (hM i) (hS i) (C.orient i) (hpos i) hα
      w hA' hA'm


/-- **The integral formula on `Z_{0,3}(T^{2n})`** (Memoir Theorem 1.12, p. 9; Theorem 9.5.4, 2021
p. 438, Definition 9.5.6, p. 439): for cocompact `Λ`, `0 < δ₀` and `m' + 1 = dim E`, the integral
over the trivial perturbation with the canonical orientation is `∫_{K₀} ω(α e) dμ_b(e)` for every
fundamental domain `K₀` of `Λ`. -/
theorem torus_integralFormula (hL : L.Cocompact) {m' : ℕ} (hm : m' + 1 = Module.finrank ℝ E) :
    TorusIntegralFormula L hsq hskew A G δ h0 hmono d k' δ' hδ hm :=
  torus_integralFormula_of_local L hsq hskew A G δ h0 hmono d k' δ' hδ hL hm
    (torusLocalFormula L hsq hskew A G δ h0 hmono d k' δ' hδ hm)


local notation "SZ" => gwBundle (hTFT) (hLFT) (FbT) (h339T) (cT)

/-- **The invariant of Memoir Theorem 1.12 on `Z_{0,3}(T^{2n})` is the covolume of `Λ`** (p. 9;
2021 Theorem 16.6.6, Definition 9.5.6, p. 439), for cocompact `Λ`, `0 < δ₀`, `m' + 1 = dim E`, any
sc-smooth `ev : Z → W'`, any coordinate frame `α` of `e ↦ [ξ_e]` and any fundamental domain
`K₀`: for a closed `τ` whose representative of `ev^*τ` on the model takes the value `1` on the
frames, `∫_θ̂ ev^*τ = μ_b(K₀) ≠ 0` for every admissible `θ̂` with the orientation inherited from
`R` (`torus_invariant_ne_zero_of_formula` with `torus_integralFormula`). -/
theorem torus_invariant_eq_covolume (hL : L.Cocompact) {m' : ℕ}
    (hm : m' + 1 = Module.finrank ℝ E)
    {W' : Type 1} [TopologicalSpace W'] {dW : PolyfoldClass W'} (ev : ScMap (SZ).polyfold dW)
    (α : E → Fin (m' + 1) → (SEPT).X.PObj.TangentSpace)
    (hα : IsTorusFrame L hsq hskew A δ h0 hmono d (torusBasis hm) α) (K₀ : Set E)
    (hK₀ : IsAddFundamentalDomain L.Λ K₀ (torusBasis hm).addHaar)
    (τ : ScForm dW (m' + 1)) (hτ : ScForm.d τ = 0)
    (hτ1 : ∀ e, ((SEPT).baseEP.epFormsInftyEval (m' + 1)).ev
      (ScForm.toStructure (RT).a.S.toPolyfoldStructure
        (toPolyfoldStructure_mem (RT).a.hS)
        (ScMap.pullback ev (m' + 1) τ)) (α e) = 1) :
    ∃ (n : (torusV L hsq hskew J' A δ h0 hmono d).groupoid.OrbitSpace → ℝ)
      (U' : Set (torusCat L hsq hskew A δ h0 hmono d).OrbitSpace),
      (sT).1.ControlsCompactness n U' ∧
      ∀ P : OrientedPerturbation (sT).1 m', P.IsAdmissible n U' →
        IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) (RT) P →
        P.integral (ScMap.pullback ev (m' + 1) τ) = ((torusBasis hm).addHaar K₀).toReal ∧
          P.integral (ScMap.pullback ev (m' + 1) τ) ≠ 0 :=
  torus_invariant_ne_zero_of_formula L hsq hskew A G δ h0 hmono d k' δ' hδ hL hm
    (torus_integralFormula L hsq hskew A G δ h0 hmono d k' δ' hδ hL hm) ev α hα K₀ hK₀ τ hτ hτ1

end GWMemoir
