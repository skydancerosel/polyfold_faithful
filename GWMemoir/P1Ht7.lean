import GWMemoir.P1Ht6
import GWMemoir.P1Ho2
import GWMemoir.P1BunG13
import GWMemoir.P1Hf7

/-!
# The Cauchy–Riemann section in a chart at a twisted nodal centre: the Fredholm part

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 4 (Propositions 4.7,
4.23, 4.25 and Theorem 4.6, pp. 101–121), for the charts `(a, η) ↦ M_{A(y)}(⊕_a exp_{u₀}(η))`,
`GWMemoir.P1Hf3`.

In the fibre coordinate `dM_{A(y)} Γ(u₀, η)` the Cauchy–Riemann section of the chart is `g + s_A`, `g`
the section of the untwisted chart and `s_A` the term of order zero `p1htOp C A` of
`GWMemoir.P1Ht5`.

* `P1htFit`: a tree chart `C` fitting the atlas, the weights and the radius of the chart;
* `p1htDB`: the base retraction, over `|a| < s`; `p1htG₀`, `p1htTw`,
  `p1htSec`: the maps `g`, `s_A` and `g + s_A`;
* `p1htTw_plus`, **`p1htTw_fix`**: `s_A` is of order zero, and `P_a s_A = s_A` in the chart;
* `p1htG₀_prop_4_7`, `p1htG₀_point`, `p1htG₀_idx`: the hypotheses of `GWMemoir.P1Ho2`
  for `g`, with the index `6`;
* **`p1ht_exists_fit`**: there are an atlas and weights with a fitting chart, for all small radii.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- **A tree chart fitting the chart** at a twisted centre with atlas `A`, weights `δ` and radius
`r`: `A = ntA2 C`, `δ = C.δ`, necks `s₀ = 1`, local addition `p1NLoc`, `E_c = E_{u₀}`, `r` at most
the radii of `C`, and the conclusions of step 7 with the index `6` at every smooth point. -/
structure P1htFit {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
    (δ : ℕ → ℝ) (r : ℝ) where
  C : NTChart sphTree2 ntCentre2
  hAe : A = ntA2 C
  hδe : δ = C.δ
  hs0 : ∀ o, C.A.s0 o = 1
  hL : C.L = p1NLoc
  hE : ntEu C = p1NEu (p1nb_isStdNeck C) C.δ C.h0 C.hmono
  hrR : r ≤ ntIdxRad C ntNodeDiscs_centre2
  hrz : r ≤ p1bzRad C hL hs0
  hmain : ∀ {e : Fin sphTree2.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0},
    (∀ j, e j ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth) →
    NTFinMainOf C ntNodeDiscs_centre2 (ntFillG C ntNodeDiscs_centre2 e) 6 6 4

section Fred

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {D : P1hfDat}
  (F : P1htFit (A := A) δ D.r)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ΦN" => p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam F.C)
local notation "OO" => p1hfO hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff D

variable (hA h0 hmono hD) in
/-- `ι : E_{u₀} ≃ E_c`. -/
def p1htι : ScIso (EU) (ntEuSc F.C) := p1gb10ιG F.C F.hE hA h0 hmono hD F.hAe F.hδe

variable (hA h0 hmono hD) in
/-- `L = ℓ ⊕ ι`. -/
abbrev p1htL := p1gtPar p1gb8ℓ (p1htι hA h0 hmono hD F) 0

variable (hG hσ hδ0) in
theorem p1ht_mem_iff (y : (parDom ℂ (EU)) 0) :
    y ∈ p1NO hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff D.r ↔
      p1htL hA h0 hmono hD F y ∈ p1b3O F.C D.r :=
  p1gb10_mem_iffG F.C F.hE hA h0 hmono hD F.hAe F.hδe hG hσ hδ0 D.r y

variable (hG hσ hδ0) in
/-- The base retraction of the untwisted chart. -/
abbrev p1htDB0 : P1BgBase (p1NO hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff D.r) (ΦN) :=
  p1gb7Base p1gb8ℓ (p1htι hA h0 hmono hD F) p1gb8ℓ_norm (p1ht_mem_iff hG hσ hδ0 F)
    (p1b3DB F.C ntNodeDiscs_centre2 F.hrR)

variable (hG hσ hδ0) in
/-- **The base retraction of the chart**, on the part `|a| < s`. -/
def p1htDB : P1BgBase (OO) (ΦN) := p1gb6Res (p1htDB0 hG hσ hδ0 F) D.s

variable (hA h0 hmono hD) in
/-- **The Cauchy–Riemann section of the untwisted chart**: `f′ ∘ L`. -/
def p1htG₀ : (parDom ℂ (EU)) 0 → (ΦN).X 0 :=
  ntFillG F.C ntNodeDiscs_centre2 (fun _ => ntcE F.C) ∘ p1htL hA h0 hmono hD F

variable (hA h0 hmono hD) in
/-- **The twist term** `(a, η) ↦ s_A(η)`. -/
def p1htTw (y : (parDom ℂ (EU)) 0) : (ΦN).X 0 :=
  p1htOp F.C D.A (p1htι hA h0 hmono hD F 0 y.2)

lemma p1ht_capBall : NTCapBall F.C (ntPtdRad F.C ntNodeDiscs_centre2) :=
  ntCapBall_p1NLoc F.C F.hL _

lemma p1htDB_a {y : (parDom ℂ (EU)) 0} (hy : y ∈ (p1htDB hG hσ hδ0 F).r.U) : ‖y.1‖ < D.s := hy.2

/-- **The twist term is `C^∞` into the next level.** -/
theorem p1htTw_lvl : P1hoLvl univ (p1htTw hA h0 hmono hD F) :=
  (p1htOp_lvl F.C D.A).comp_op
    ((p1htι hA h0 hmono hD F).toScOperator.comp ((ScBanach.const ℂ).prodSndOp (EU)))
    (ScOperator.id _)

theorem p1htTw_plus : P1hoPlus (p1htDB hG hσ hδ0 F).r.U (p1htTw hA h0 hmono hD F) := by
  refine P1hoLvl.plus (p1htDB hG hσ hδ0 F).isOpen fun m => ?_
  obtain ⟨S, hS, hSb⟩ := p1htTw_lvl (hA := hA) (h0 := h0) (hmono := hmono) (hD := hD) F m
  exact ⟨S, hS.mono fun _ _ => mem_univ _, fun x _ => hSb x (mem_univ _)⟩

variable (hO : P1hfOK hA δ h0 hmono hD D)

include hO in
/-- **`P_a s_A = s_A` over the chart**: the necks are longer than the part on which `A` varies. -/
theorem p1htTw_fix : ∀ y ∈ (p1htDB hG hσ hδ0 F).r.U,
    (ΦN).P y.1 0 (p1htTw hA h0 hmono hD F y) = p1htTw hA h0 hmono hD F y := fun y hy => by
  obtain ⟨κ, e, ε, hR⟩ := hO
  exact p1htOp_rho F.C hR.flat (p1gb8ℓ y.1) (fun j hj => hR.thin y.1 hj (p1htDB_a F hy)) _

/-- The untwisted section lies in the fibres. -/
theorem p1htG₀_fix : ∀ x ∈ OO, (ΦN).P x.1 0 (p1htG₀ hA h0 hmono hD F x) =
    p1htG₀ hA h0 hmono hD F x := fun x hx =>
  p1gb7_hgK p1gb8ℓ (ι := p1htι hA h0 hmono hD F) (hℓ := p1gb8ℓ_norm)
    (hO := p1ht_mem_iff hG hσ hδ0 F)
    (p1b3_hgK F.C (p1b4_inFib F.C ntNodeDiscs_centre2 (p1ht_capBall F)
      (ntDeNear_ntcE F.C (ntCentreUp_two F.C) 1) F.hrR)) x hx.1

/-- Proposition 4.7 for the untwisted section on the domain of the base retraction. -/
theorem p1htG₀_prop_4_7 : Prop_4_7 (p1htDB hG hσ hδ0 F).r.U (p1htG₀ hA h0 hmono hD F) :=
  p1gb6_prop_4_7_res (DB := p1htDB0 hG hσ hδ0 F)
    (p1gb7_prop_4_7 p1gb8ℓ (p1b3DB F.C ntNodeDiscs_centre2 F.hrR)
      (p1b3_h47 F.C F.hrR (F.hmain fun _ => ntcE_smooth F.C)))

/-- `P1BgPoint` for the untwisted section at every smooth point. -/
theorem p1htG₀_point : ∀ y ∈ OO, y ∈ (parDom ℂ (EU)).smooth →
    P1BgPoint (p1htDB hG hσ hδ0 F) (p1htG₀ hA h0 hmono hD F) y := by
  have he : ∀ _ : Fin sphTree2.k, ntcE F.C ∈
      (sectionSc F.C.A F.C.δ F.C.h0 F.C.hmono (ntPart_secDense F.C)).smooth :=
    fun _ => ntcE_smooth F.C
  have hmain := F.hmain he
  have h47 := p1b3_h47 F.C F.hrR hmain
  have hin := p1b4_inputs F.C ntNodeDiscs_centre2 F.hrR (p1ht_capBall F)
    (ntDeNear_ntcE F.C (ntCentreUp_two F.C) 1)
    (p1b4_tree_inputs F.C ntNodeDiscs_centre2 F.hrR (p1ht_capBall F) he hmain)
  intro y hy hys
  have h := p1gb7_point p1gb8ℓ (hℓ := p1gb8ℓ_norm) (hO := p1ht_mem_iff hG hσ hδ0 F)
    (p1b3DB F.C ntNodeDiscs_centre2 F.hrR) h47.1 hys hy.1
    (p1b3_tree_point F.C F.hrR hmain hin _ ((p1ht_mem_iff hG hσ hδ0 F y).1 hy.1)
      ((p1gt_mem_smooth (p1gtPar p1gb8ℓ (p1htι hA h0 hmono hD F))).1 hys))
  exact p1gb6_point_res (DB := p1htDB0 hG hσ hδ0 F)
    (p1gb7_prop_4_7 p1gb8ℓ (p1b3DB F.C ntNodeDiscs_centre2 F.hrR) h47).1 hys
    (p1bg_mem_O_U (p1htDB hG hσ hδ0 F) hy) h

/-- The linearizations of the translates of the untwisted section have index `6`. -/
theorem p1htG₀_idx : ∀ e ∈ OO, e ∈ (parDom ℂ (EU)).smooth →
    (scDeriv ((fun v => v + e) ⁻¹' (p1htDB (hA := hA) (h0 := h0) (hmono := hmono) (hD := hD) hG hσ hδ0 F).r.U)
        (fun v => p1htG₀ hA h0 hmono hD F (v + e)) 0).IsFredholm ∧
      fredholmIndex (scDeriv ((fun v => v + e) ⁻¹' (p1htDB (hA := hA) (h0 := h0) (hmono := hmono) (hD := hD) hG hσ hδ0 F).r.U)
        (fun v => p1htG₀ hA h0 hmono hD F (v + e)) 0) = 6 := by
  intro e heO he
  set L := p1gtPar p1gb8ℓ (p1htι hA h0 hmono hD F) with hLdef
  set DB := p1b3DB F.C ntNodeDiscs_centre2 F.hrR with hDBdef
  set f := ntFillG F.C ntNodeDiscs_centre2 (fun _ => ntcE F.C) with hfdef
  obtain ⟨-, ⟨hgs, -, -, -, -, hidx⟩, -⟩ := F.hmain fun _ => ntcE_smooth F.C
  have hU : IsOpen DB.r.U := DB.isOpen
  have hU' : IsOpen (L 0 ⁻¹' DB.r.U) := p1gt_isOpen L hU
  have hV' : IsOpen (p1htDB (hA := hA) (h0 := h0) (hmono := hmono) (hD := hD) hG hσ hδ0 F).r.U := (p1htDB (hA := hA) (h0 := h0) (hmono := hmono) (hD := hD) hG hσ hδ0 F).isOpen
  have hVU : (p1htDB (hA := hA) (h0 := h0) (hmono := hmono) (hD := hD) hG hσ hδ0 F).r.U ⊆ L 0 ⁻¹' DB.r.U :=
    p1gb6_res_U_sub (p1htDB0 hG hσ hδ0 F) D.s
  have hsubPP := p1b3_U_sub F.C ntNodeDiscs_centre2 F.hrR
  have hfU : IsScSmooth DB.r.U f := hgs.of_subset DB.r.isScDomain hsubPP
  have hg' : IsScSmooth (L 0 ⁻¹' DB.r.U) (f ∘ L 0) := p1gt_isScSmooth L hU hfU
  have hgt : IsScSmooth ((fun v => v + e) ⁻¹' (p1htDB (hA := hA) (h0 := h0) (hmono := hmono) (hD := hD) hG hσ hδ0 F).r.U)
      fun v => (f ∘ L 0) (v + e) :=
    p1b4_isScSmooth_transl hV' he
      (hg'.of_subset (p1htDB (hA := hA) (h0 := h0) (hmono := hmono) (hD := hD) hG hσ hδ0 F).r.isScDomain hVU)
  have hx0 : (0 : (parDom ℂ (EU)) 1) ∈
      (parDom ℂ (EU)).lvlSet ((fun v => v + e) ⁻¹' (p1htDB (hA := hA) (h0 := h0) (hmono := hmono) (hD := hD) hG hσ hδ0 F).r.U) 1 := by
    rw [ScBanach.mem_lvlSet, map_zero]
    change 0 + e ∈ (p1htDB (hA := hA) (h0 := h0) (hmono := hmono) (hD := hD) hG hσ hδ0 F).r.U
    rw [zero_add]; exact p1bg_mem_O_U (p1htDB (hA := hA) (h0 := h0) (hmono := hmono) (hD := hD) hG hσ hδ0 F) heO
  have e1 := p1b4_scDeriv_transl hU' hV' hVU he hg'.isSc1 hgt.isSc1 hx0
  have hy' := p1b4_mem_transl hVU he hx0
  have e2 := p1gt_scDeriv L hU hfU.isSc1 hy'
  have hyU := (p1gt_mem_lvlSet L).1 hy'
  have e3 := scDeriv_eqOn_of_subset DB.r.isScDomain hsubPP hgs.isSc1 hyU
  have hyPP : L 1 (0 + ncMap_lift he 1) ∈
      (parDom (Fin sphTree2.k → ℂ) (ntEuSc F.C)).lvlSet
        (ppDom (Fin sphTree2.k → ℂ) (ntEuSc F.C) (ntA0 F.C)
          {x | ‖x‖ < ntIdxRad F.C ntNodeDiscs_centre2}) 1 :=
    (ScBanach.mem_lvlSet ..).2 (hsubPP ((ScBanach.mem_lvlSet ..).1 hyU))
  have hys : L 1 (0 + ncMap_lift he 1) ∈ (parDom (Fin sphTree2.k → ℂ) (ntEuSc F.C)).smoothLvl 1 :=
    (p1gt_mem_smoothLvl L).1
      (ncMap_smoothLvl_add he (parDom ℂ _).zero_mem_smoothLvl_one)
  obtain ⟨hT, hTi⟩ := hidx _ hyPP hys
  obtain ⟨hT', hTi'⟩ := p1gt_isScFredholm_comp L hT
  have key : scDeriv ((fun v => v + e) ⁻¹' (p1htDB (hA := hA) (h0 := h0) (hmono := hmono) (hD := hD) hG hσ hδ0 F).r.U)
      (fun v => p1htG₀ hA h0 hmono hD F (v + e)) 0 =
      ((derivOpAt hgs hyPP hys).comp L.toScOperator) 0 := by
    change scDeriv ((fun v => v + e) ⁻¹' (p1htDB (hA := hA) (h0 := h0) (hmono := hmono) (hD := hD) hG hσ hδ0 F).r.U)
      (fun v => (f ∘ L 0) (v + e)) 0 = _
    rw [e1, e2, e3, ← derivOpAt_zero hgs hyPP hys]
    rfl
  rw [key]
  refine ⟨(isScFredholm_iff.1 hT').1, ?_⟩
  change scIndex ((derivOpAt hgs hyPP hys).comp L.toScOperator) = 6
  rw [hTi', hTi]

variable (hA h0 hmono hD) in
/-- **The Cauchy–Riemann section of the chart** in the fibre coordinate: `g + s_A`. -/
def p1htSec (y : (parDom ℂ (EU)) 0) : (ΦN).X 0 :=
  p1htG₀ hA h0 hmono hD F y + p1htTw hA h0 hmono hD F y

include hO in
/-- **The section lies in the fibres.** -/
theorem p1htSec_fix : ∀ x ∈ OO, (ΦN).P x.1 0 (p1htSec hA h0 hmono hD F x) =
    p1htSec hA h0 hmono hD F x :=
  p1ho_hgK (p1htDB hG hσ hδ0 F) (p1htG₀_fix F) (p1htTw_fix F hO)

end Fred

/-! ## Witness -/

/-- **There are an atlas with a fitting chart**, with necks `s₀ = 1`, the weights `nodeWeights`, for
every radius at most some `r₀ > 0`. -/
theorem p1ht_exists_fit : ∃ (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2)))
    (_ : IsStdNeck A) (_ : GlueCharts A), P1NSigDisc A ∧ (∀ j, A.s0 j = 1) ∧
      ∃ r₀ > 0, ∀ r ≤ r₀, Nonempty (P1htFit (A := A) nodeWeights r) := by
  obtain ⟨C, h1, h1', -, hL, hδ, hE, -, hmain⟩ := p1gb10_chart
  exact ⟨ntA2 C, p1nb_isStdNeck C, p1nb_glueCharts C, p1nb_sigDisc C, h1',
    min (ntIdxRad C ntNodeDiscs_centre2) (p1bzRad C hL h1),
    lt_min (ntIdxRad_pos C ntNodeDiscs_centre2) (p1bzRad_pos C hL h1), fun r hr =>
    ⟨{ C := C, hAe := rfl, hδe := hδ.symm, hs0 := h1, hL := hL, hE := hE,
       hrR := hr.trans (min_le_left _ _), hrz := hr.trans (min_le_right _ _),
       hmain := fun he => hmain he }⟩⟩

/-- **A chart at every twisted centre with a fitting tree chart**: the conditions on the radii and
the fit hold together, at every centre with the areas of the class `[ℙ¹]`. -/
theorem p1ht_exists_all (T : P1hdTw twoSpheres) (lab : Fin 3)
    (hm : twoSpheres.area omS2 (p1hfV T) (Sum.inl (pt 0)) = p1soA)
    (hg : twoSpheres.area omS2 (p1hfV T) (Sum.inr (pt 0)) = 0) :
    ∃ (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) (hA : IsStdNeck A)
      (hG : GlueCharts A), P1NSigDisc A ∧ (∀ j, A.s0 j = 1) ∧
      ∃ (D : P1hfDat) (f : (p1NDom0 lab).Iso (p1NDom0 lab)), D.lab = lab ∧
        P1hfOK hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1) D ∧
        (∀ y : S22, p1hfV D.A y = p1hfV T (f.φ y)) ∧
        Nonempty (P1htFit (A := A) nodeWeights D.r) := by
  obtain ⟨A, hA, hG, hσ, h1, r₀, hr₀, hF⟩ := p1ht_exists_fit
  obtain ⟨D, f, hD, hl, hr, -, hV⟩ := p1hf_exists_chart_at hA nodeWeights nodeWeights_spec.1.le
    nodeWeights_spec.2.1 (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1)
    (fun j => (h1 j).ge) nodeWeights_spec.1 (nodeWeights_spec.2.2 0) T lab hm hg hr₀
  exact ⟨A, hA, hG, hσ, h1, D, f, hl, hD, hV, hF D.r hr⟩

end GWMemoir
