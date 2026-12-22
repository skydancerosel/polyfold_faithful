import GWMemoir.P1NCa2
import GWMemoir.P1NN92

/-!
# The gluing at the first node as an sc-smooth map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the gluing `⊕_a`),
Proposition 4.12 and Lemmas 3.14–3.17, for the corner charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near a point
with `a₁ ≠ 0`, `a₂ = 0`.

Over `a₁ ≠ 0` the spheres `A`, `B` of the chain `A – B – C` form one sphere, with the coordinate of
`A`, on which the node with `C` lies at `e₂`.  For a section `ξ` of the chain the glued map
`⊕_{a₁}(u_A, u_B)` and `u_C` are a map of the nodal sphere with one node; here its section along
`u₀` is an sc-smooth function of `(a₁, ξ)`:

* `p1nc1Gs a Φ χ η`: the section `(χ F + (1 − χ) ΘB, η_C)`, with `F = p1nc1F a Φ η` the field of the
  glued map and `ΘB` the section of `B` at the second node (`p1ccZB`);
* **`p1nc1_exists_gs`**: near every `a⁰ ∈ t4kΛ`, a map `G : (a, ξ) ↦ E₂`, sc-smooth, with section
  `p1nc1Gs a Φ χ η_ξ`;
* **`p1nc1_exists_glue`**: for `H < 1`, near every `a⁰ ∈ t4kΛ` an sc-smooth map `G` with
  `exp(G(a, ξ)) = ⊕_a(u_A, u_B)` on the first sphere at height `≤ H` and `exp(G(a, ξ)) = u_C` on the
  second.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-- A cut-off on `ℂ` near a point of an open set. -/
lemma p1nc1_exists_bump {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {U : Set W} (hU : IsOpen U) {p : W} (hp : p ∈ U) :
    ∃ ρ : W → ℝ, ContDiff ℝ ∞ ρ ∧ tsupport ρ ⊆ U ∧ ∃ B, IsOpen B ∧ p ∈ B ∧ B ⊆ U ∧
      ∀ l ∈ B, ρ l = 1 := by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hU p hp
  let f : ContDiffBump p := ⟨R / 4, R / 2, by positivity, by linarith⟩
  refine ⟨f, f.contDiff, ?_, Metric.ball p (R / 4), Metric.isOpen_ball,
    Metric.mem_ball_self (by positivity),
    (Metric.ball_subset_ball (by linarith)).trans hball, fun l hl => ?_⟩
  · rw [f.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change R / 2 < R; linarith)).trans hball
  · exact f.one_of_mem_closedBall (Metric.ball_subset_closedBall hl)

lemma p1nc1_isRep_sub {As : SectionAtlas (E := E2) sphere3 ncMU} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0}
    {hmono : StrictMono δ} {F G : S2 → E2} {v w : (blocks As δ h0 hmono) 0}
    (hv : IsRep (A := As) F v) (hw : IsRep (A := As) G w) : IsRep (A := As) (F - G) (v - w) := by
  have h := IsRep.add hv (IsRep.smul hw (-1))
  have e1 : v - w = v + (-1 : ℝ) • w := by rw [neg_one_smul, sub_eq_add_neg]
  have e2 : F - G = F + (-1 : ℝ) • G := by rw [neg_one_smul, sub_eq_add_neg]
  rw [e1, e2]; exact h

/-! ## 1. The section -/

section Sec

variable (a : ℂ) (Φ χ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (η : Section E2 chain3.X)

/-- **The section of the glued map** on the nodal sphere with one node. -/
def p1nc1Gs : Section E2 twoSpheres :=
  p1ccZB η + p1nseF0 fun y => χ y • (p1nc1F a Φ η y - p1ccZB η (Sum.inl y))

lemma p1nc1Gs_inl (y : S2) : p1nc1Gs a Φ χ η (Sum.inl y) =
    p1ccZB η (Sum.inl y) + χ y • (p1nc1F a Φ η y - p1ccZB η (Sum.inl y)) := rfl

lemma p1nc1Gs_inr (y : S2) : p1nc1Gs a Φ χ η (Sum.inr y) = η (NTSph.comp chain3.k 2 y) := by
  change p1ccZB η (Sum.inr y) + 0 = _
  rw [add_zero, p1ccZB_inr]

lemma p1nc1Gs_one {y : S2} (h : χ y = 1) :
    p1nc1Gs a Φ χ η (Sum.inl y) = p1nc1F a Φ η y := by
  rw [p1nc1Gs_inl, h, one_smul, add_sub_cancel]

end Sec

/-! ## 2. Continuity -/

section Cont

/-- A vector field is continuous at `y₀` in the charts if it is continuous in `ℝ³`. -/
lemma p1nc1_contAt_of_incD {F : S2 → E2} {y₀ : S2}
    (h : ContinuousAt (fun y : S2 => incD y (F y)) y₀) :
    ContinuousAt (fun y : S2 => tangentCoordChange 𝓘(ℝ, E2) y y₀ y (F y)) y₀ := by
  have hs := (isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) y₀).mem_nhds
    (mem_extChartAt_source (I := 𝓘(ℝ, E2)) y₀)
  have h1 : ContinuousAt (fun y : S2 => lbM y₀ (extChartAt 𝓘(ℝ, E2) y₀ y)) y₀ :=
    (contDiff_lbM y₀).continuous.continuousAt.comp (continuousAt_extChartAt y₀)
  refine (h1.clm_apply h).congr ?_
  filter_upwards [hs] with y hy
  have e : lbq y₀ (extChartAt 𝓘(ℝ, E2) y₀ y) = y := (extChartAt 𝓘(ℝ, E2) y₀).left_inv hy
  have := lbM_incD y₀ (extChartAt 𝓘(ℝ, E2) y₀ y) (F y)
  rw [show (extChartAt 𝓘(ℝ, E2) y₀).symm (extChartAt 𝓘(ℝ, E2) y₀ y) = y from e] at this
  exact this

lemma p1nc1_contSection_F0 {F : S2 → E2} (h : Continuous fun y : S2 => incD y (F y)) :
    IsContSection p1NFold (p1nseF0 F) := by
  intro p
  rcases p with y₀ | y₀
  · refine (Topology.IsOpenEmbedding.inl.continuousAt_iff).1 ?_
    exact p1nc1_contAt_of_incD h.continuousAt
  · refine (Topology.IsOpenEmbedding.inr.continuousAt_iff).1 ?_
    refine (continuousAt_const (y := (0 : E2))).congr (Eventually.of_forall fun y => ?_)
    exact (map_zero (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2))).symm

/-- A section of `twoSpheres` with equal values at the two nodal points is matching. -/
lemma p1nc1_matching {ζ : Section E2 twoSpheres}
    (e : ζ (Sum.inl (pt 2)) = ζ (Sum.inr (pt 2))) : IsMatchingSection twoSpheres ζ := by
  intro x y hxy
  have hxy' : s(x, y) = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hxy
  rcases Sym2.eq_iff.1 hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [e, e.symm]

/-- `y ↦ ι (θ Γ_{e₂ → y} ζ)(y)` is continuous for a continuous `ζ` and a continuous `θ` vanishing at
height `≤ 1/2`. -/
lemma p1nc1_cont_tcc {θ : S2 → ℝ} (hθ : Continuous θ) (h0 : ∀ y, p1nsHt y ≤ 1 / 2 → θ y = 0)
    {ζ : S2 → E2} (hζ : ∀ y, y ≠ -pt 2 → ContinuousAt ζ y) :
    Continuous fun y : S2 => incD y (θ y • tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) y y (ζ y)) := by
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  by_cases hy : p1nsHt y₀ < 1 / 2
  · refine (continuousAt_const (y := (0 : E3))).congr ?_
    filter_upwards [contMDiff_p1nsHt.continuous.continuousAt.eventually (gt_mem_nhds hy)] with y hy'
    rw [h0 y (le_of_lt hy'), zero_smul, map_zero]
  · have hy' : -1 < p1nsHt y₀ := by linarith [not_lt.1 hy]
    have hne : y₀ ≠ -pt 2 := p1ns_ne_neg_of_ht hy'
    have h1 : ContinuousAt (fun y : S2 => θ y • p1nc1Dv y (ζ y)) y₀ :=
      hθ.continuousAt.smul ((contMDiffAt_p1nc1Dv hne).continuousAt.clm_apply (hζ y₀ hne))
    refine h1.congr ?_
    filter_upwards [contMDiff_p1nsHt.continuous.continuousAt.eventually
      (lt_mem_nhds hy')] with y hy2
    rw [map_smul, p1nc1Dv_eq (p1ns_mem_source_pt2 hy2)]

variable {a : ℂ} {Φ χ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯} {η : Section E2 chain3.X}

/-- `y ↦ nodeSec_G a ζ y` is continuous for `ζ` continuous. -/
lemma p1nc1_continuous_G (ha : a ∈ t4kΛ) {ζ : Section E2 twoSpheres} (hc : Continuous ζ) :
    Continuous (nodeSec_G stdCutoff a ζ) :=
  p1ns_continuous_nodeSec_G isCutoff_stdCutoff ha.1 ha.2 (hc.comp continuous_inl)
    (hc.comp continuous_inr)

lemma p1nc1_continuous_Zc (hc : IsContSection ntCentre3.fold η) : Continuous (p1nc1Zc Φ η) := by
  have h := (p1csZ2_continuous hc).comp continuous_inl
  exact (Φ.contMDiff.continuous.smul h).add
    ((continuous_const.sub Φ.contMDiff.continuous).smul continuous_const)

lemma p1nc1_continuous_Wf (ha : a ∈ t4kΛ) (hc : IsContSection ntCentre3.fold η) :
    Continuous (p1nc1Wf a Φ η) := by
  have hS : Continuous fun y : S2 => ((p1tsS a).symm y : S2) := (p1tsS a).symm.continuous
  have hω : Continuous fun y : S2 => p1nc1Om ((p1tsS a).symm y) :=
    (contMDiff_p1nsCut _ _).continuous.comp hS
  exact ((continuous_const.sub hω).smul (p1nc1_continuous_G ha (p1csZ1_continuous hc))).add
    (hω.smul ((p1nc1_continuous_Zc hc).comp hS))

lemma p1nc1_continuousAt_bphi (ha : a ∈ t4kΛ) {y : S2} (hy : y ≠ -pt 2) :
    ContinuousAt (fun y : S2 => nodeSec_b stdCutoff (glLength a) (nodeU_chart y) • φp y) y := by
  have h := (contMDiffAt_p1ns_bphi isCutoff_stdCutoff ha.1 hy).continuousAt
  exact ContinuousAt.comp (g := fun q : ℂ × S2 =>
    nodeSec_b stdCutoff (glLength q.1) (nodeU_chart q.2) • φp q.2) (f := fun y : S2 => (a, y)) h
    (continuousAt_const.prodMk continuousAt_id)

lemma p1nc1_continuousAt_phi {y : S2} (hy : y ≠ -pt 2) : ContinuousAt (fun y : S2 => φp y) y :=
  continuousAt_extChartAt' (p1ng_mem_source hy)

/-- **The field of the glued map is continuous.** -/
theorem p1nc1_continuous_F (ha : a ∈ t4kΛ) (hc : IsContSection ntCentre3.fold η) :
    Continuous fun y : S2 => incD y (p1nc1F a Φ η y) := by
  have h1 : Continuous fun y : S2 => (1 - p1neTh y) • incD y (η (NTSph.comp chain3.k 0 y)) :=
    (continuous_const.sub (contMDiff_p1nsCut _ _).continuous).smul (p1cs_continuous_incD hc)
  have h2 := p1nc1_cont_tcc (θ := p1neTh) (contMDiff_p1nsCut _ _).continuous
    (fun y hy => p1nc1Th_zero (by linarith)) (ζ := fun y => p1nc1Wf a Φ η y - φp y +
      nodeSec_b stdCutoff (glLength a) (nodeU_chart y) • φp y) fun y hy =>
    ((p1nc1_continuous_Wf ha hc).continuousAt.sub (p1nc1_continuousAt_phi hy)).add
      (p1nc1_continuousAt_bphi ha hy)
  refine (h1.add h2).congr fun y => ?_
  rw [p1nc1F, map_add (incD y), map_smul (incD y)]
  rfl

lemma p1nc1_continuous_ZB (hc : IsContSection ntCentre3.fold η) :
    Continuous fun y : S2 => incD y (p1ccZB η (Sum.inl y)) :=
  p1nc1_cont_tcc (θ := p1ccTh) (contMDiff_p1nsCut _ _).continuous (fun _ hy => p1ccTh_zero hy)
    (ζ := fun y => p1csZ2 η (Sum.inl y)) fun _ _ =>
      ((p1csZ2_continuous hc).comp continuous_inl).continuousAt

theorem p1nc1Gs_cont (ha : a ∈ t4kΛ) (hc : IsContSection ntCentre3.fold η) :
    IsContSection p1NFold (p1nc1Gs a Φ χ η) := by
  refine (p1cc_zinv_cont (p1csZ2_continuous hc)).add (p1nc1_contSection_F0 ?_)
  refine (χ.contMDiff.continuous.smul ((p1nc1_continuous_F (Φ := Φ) ha hc).sub
    (p1nc1_continuous_ZB hc))).congr fun y => ?_
  rw [map_smul (incD y), map_sub (incD y)]
  rfl

theorem p1nc1Gs_matching (hχ : χ (pt 2) = 0) (hm : IsMatchingSection chain3.X η) :
    IsMatchingSection twoSpheres (p1nc1Gs a Φ χ η) := by
  refine p1nc1_matching ?_
  rw [p1nc1Gs_inl, hχ, zero_smul, add_zero]
  have := p1cc_zinv_matching (p1csZ2_matching hm) (Sum.inl (pt 2)) (Sum.inr (pt 2))
    (mem_singleton _)
  rw [p1nc1Gs_inr]
  exact this

end Cont

/-! ## 3. The operators -/

section Op

variable (C : NTChart chain3 ntCentre3) (As : SectionAtlas (E := E2) sphere3 ncMU)
  (Φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (hΦ : ∀ᶠ y in 𝓝 (pt 2), Φ y = 0)

local notation "δc" => C.δ

/-- The transfer of the section of `A`. -/
theorem p1nc1_exists_opA : ∃ T : ScOperator (ntEuSc C) (blocks (p1nsCst E3 As) C.δ C.h0 C.hmono),
    ∀ x, IsRep (A := p1nsCst E3 As) (p1csAf (ntocEta C x)) (T 0 x) := by
  obtain ⟨T, hT⟩ := t4kk_transOut_side (p1nsCst E3 As) C.δ C.h0 C.hmono (p1csA0E C) C.δ C.h0 C.hmono
    (p1nsCst_isStdNeck (p1csA1_isStdNeck C)) (p1nsCst_glueCharts (p1csA1_glueCharts C)) true
    p1nsPhi p1nsPhi_near
  refine ⟨T.comp ((p1csOp0 C).comp (p1ccIn C)), fun x => ?_⟩
  have h := hT _ _ (p1csOp0_isRep (ntocEta_spec C x).2.2.1)
  refine p1ns_isRep_congr (funext fun y => ?_) h
  have e : p1csZ0 (ntocEta C x) (Sum.inl (pt 2)) = 0 := p1csZ0_node _ 0
  change p1nsPhi y • p1csZ0 (ntocEta C x) (Sum.inl y) +
    (1 - p1nsPhi y) • p1csZ0 (ntocEta C x) (Sum.inl (pt 2)) = _
  rw [e, smul_zero, add_zero]
  rfl

include hΦ in
/-- The transfer of the section of `B` near the second node. -/
theorem p1nc1_exists_opZ : ∃ T : ScOperator (ntEuSc C) (blocks (p1nsCst E2 As) C.δ C.h0 C.hmono),
    ∀ x, IsRep (A := p1nsCst E2 As) (p1nc1Zc Φ (ntocEta C x)) (T 0 x) := by
  obtain ⟨T, hT⟩ := t4kk_transOut_side (p1nsCst E2 As) C.δ C.h0 C.hmono (p1csA2E C) C.δ C.h0 C.hmono
    (p1nsCst_isStdNeck (p1csA2_isStdNeck C)) (p1nsCst_glueCharts (p1csA2_glueCharts C)) true Φ hΦ
  exact ⟨T.comp ((p1csOp2 C).comp (p1ccIn C)), fun x =>
    hT _ _ (p1csOp2_isRep (ntocEta_spec C x).2.2.1)⟩

include hΦ in
/-- **The inputs of the glued section** as one sc-smooth map near `a⁰`. -/
theorem p1nc1_exists_in {a₀ : ℂ} (ha₀ : a₀ ∈ t4kΛ) :
    ∃ B : Set ℂ, IsOpen B ∧ a₀ ∈ B ∧ B ⊆ t4kΛ ∧
      ∃ X : ((ScBanach.const ℂ).prod (ntEuSc C)) 0 →
          (p1nsX (Module.finrank ℝ ℂ) As C.δ C.h0 C.hmono) 0,
        IsScSmooth (famDom (ntEuSc C) B) X ∧
        ∀ q : ((ScBanach.const ℂ).prod (ntEuSc C)) 0, q.1 ∈ B →
          ((X q).1 : Fin (Module.finrank ℝ ℂ) → ℝ) = p1nf4Enc (q.1 : ℂ) ∧
          ∀ r, IsRep (A := p1nsCst E3 As) (p1nc1In q.1 Φ (ntocEta C q.2) r) (p1nsV (X q) r) := by
  obtain ⟨T₀, hT₀⟩ := p1nc1_exists_opA C As
  obtain ⟨T₂, hT₂⟩ := p1nc1_exists_opZ C As Φ hΦ
  obtain ⟨B₁, hB₁o, ha₁, hB₁Λ, Z, hZ, hZr⟩ := p1nc1_exists_gFam (p1nsCst E2 As) C.δ C.h0 C.hmono
    (p1csA1E C) C.δ C.h0 C.hmono (p1nsCst_isStdNeck (p1csA1_isStdNeck C))
    (p1nsCst_glueCharts (p1csA1_glueCharts C)) ha₀
  obtain ⟨B₂, hB₂o, ha₂, -, U, hU, hUr⟩ := p1ts_exists_siFam (p1nsCst E2 As) C.δ C.h0 C.hmono ha₀
  have hBo : IsOpen (B₁ ∩ B₂) := hB₁o.inter hB₂o
  have hd := isScDomain_famDom (X := ntEuSc C) hBo
  set J := p1nsJ (As := As) C.δ C.h0 C.hmono
  set F₁ : ℂ → ScOperator (ntEuSc C) (blocks (p1nsCst E3 As) C.δ C.h0 C.hmono) :=
    fun a => J.comp ((Z a).comp ((p1csOp1 C).comp (p1ccIn C)))
  set F₂ : ℂ → ScOperator (ntEuSc C) (blocks (p1nsCst E3 As) C.δ C.h0 C.hmono) :=
    fun a => J.comp ((U a).comp T₂)
  have h1 : IsScSmooth (famDom (ntEuSc C) (B₁ ∩ B₂)) (famMap F₁) := fun n =>
    (((hZ n).mono inter_subset_left).sandwich J _).isSck hBo
  have h2 : IsScSmooth (famDom (ntEuSc C) (B₁ ∩ B₂)) (famMap F₂) := fun n =>
    (((hU n).mono inter_subset_right).sandwich J _).isSck hBo
  have h0 : IsScSmooth (famDom (ntEuSc C) (B₁ ∩ B₂)) (famMap fun _ : ℂ => T₀) := fun n =>
    (isScFam_const n (B₁ ∩ B₂) T₀).isSck hBo
  have hl : IsScSmooth (E := (ScBanach.const ℂ).prod (ntEuSc C))
      (F := ScBanach.const (Fin (Module.finrank ℝ ℂ) → ℝ)) (famDom (ntEuSc C) (B₁ ∩ B₂))
      (fun q => p1nf4Enc (q.1 : ℂ)) :=
    ((ScOperator.ofConst (p1nf4Enc (Pa := ℂ) : ℂ →L[ℝ] (Fin (Module.finrank ℝ ℂ) → ℝ))).comp
      (ScBanach.fstOp (ScBanach.const ℂ) (ntEuSc C))).isScSmooth hd
  refine ⟨B₁ ∩ B₂, hBo, ⟨ha₁, ha₂⟩, fun a ha => hB₁Λ ha.1,
    fun q => (p1nf4Enc (q.1 : ℂ), (famMap (fun _ : ℂ => T₀) q, (famMap F₁ q, famMap F₂ q))),
    hl.scPair hd (h0.scPair hd (h1.scPair hd h2)), fun q hq => ⟨rfl, fun r => ?_⟩⟩
  have hs := ntocEta_spec C q.2
  fin_cases r
  · exact hT₀ q.2
  · exact p1nsJ_isRep (hZr q.1 hq.1 _ _ (p1csOp1_isRep hs.2.2.1)
      (p1csZ1_continuous hs.1) (p1csZ1_matching hs.2.1))
  · exact p1nsJ_isRep (hUr q.1 hq.2 _ _ (hT₂ q.2))

end Op

/-! ## 4. The section of `B` as a vector field on the first sphere -/

section Th

/-- The value function of the section of `B`. -/
def p1nc1ThH (z : S2) (q : ℂ × E2 × (Fin 3 → E3)) : E2 :=
  lbM z q.2.1 (p1ccTh (lbq z q.2.1) • p1nc1Dv (lbq z q.2.1) (p1nsP32 (q.2.2 0)))

theorem contDiff_p1nc1ThH (z : S2) : ContDiff ℝ ∞ (p1nc1ThH z) := by
  have hx : ContDiff ℝ ∞ fun q : ℂ × E2 × (Fin 3 → E3) => q.2.1 := contDiff_fst.comp contDiff_snd
  have hw : ContDiff ℝ ∞ fun q : ℂ × E2 × (Fin 3 → E3) => p1nsP32 (q.2.2 0) :=
    p1nsP32.contDiff.comp ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 3 => E3) 0).contDiff.comp (contDiff_snd.comp contDiff_snd))
  refine ((contDiff_lbM z).comp hx).clm_apply (contDiff_iff_contDiffAt.2 fun q => ?_)
  have hy : ContMDiff 𝓘(ℝ, ℂ × E2 × (Fin 3 → E3)) 𝓘(ℝ, E2) ∞
      fun q : ℂ × E2 × (Fin 3 → E3) => lbq z q.2.1 := (contMDiff_s2_symm z).comp hx.contMDiff
  by_cases hlow : p1nsHt (lbq z q.2.1) < 1 / 2
  · refine (contDiffAt_const (c := (0 : E3))).congr_of_eventuallyEq ?_
    filter_upwards [(contMDiff_p1nsHt.continuous.comp hy.continuous).continuousAt.eventually
      (gt_mem_nhds hlow)] with q' hq'
    rw [p1ccTh_zero (le_of_lt hq'), zero_smul]
  · have hne : lbq z q.2.1 ≠ -pt 2 := p1ns_ne_neg_of_ht (by linarith [not_lt.1 hlow])
    have h1 : ContDiffAt ℝ ∞ (fun q : ℂ × E2 × (Fin 3 → E3) => p1ccTh (lbq z q.2.1)) q :=
      contMDiffAt_iff_contDiffAt.1 ((contMDiff_p1nsCut _ _).contMDiffAt.comp q hy.contMDiffAt)
    have h2 : ContDiffAt ℝ ∞ (fun q : ℂ × E2 × (Fin 3 → E3) => p1nc1Dv (lbq z q.2.1)) q :=
      contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := p1nc1Dv) q (contMDiffAt_p1nc1Dv hne)
        hy.contMDiffAt)
    exact h1.smul (h2.clm_apply hw.contDiffAt)

variable (C : NTChart chain3 ntCentre3) (As : SectionAtlas (E := E2) sphere3 ncMU)
  (Φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (hΦ : ∀ᶠ y in 𝓝 (pt 2), Φ y = 0)

/-- The field `θ Γ_{e₂ → y} ζ` of a function `ζ`. -/
abbrev p1nc1ThF (ζ : S2 → E2) (y : S2) : E2 :=
  p1ccTh y • tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) y y (ζ y)

lemma p1nc1ThH_eq (ζ : S2 → E2) (z : S2) (x : E2) :
    p1nc1ThH z (0, x, fun _ => p1nsI23 (ζ (lbq z x))) =
      tangentCoordChange 𝓘(ℝ, E2) (lbq z x) z (lbq z x) (p1nc1ThF ζ (lbq z x)) := by
  rw [← lbM_incD]
  change lbM z x (p1ccTh (lbq z x) • p1nc1Dv (lbq z x) (p1nsP32 (p1nsI23 (ζ (lbq z x))))) = _
  congr 1
  rw [p1nsP32_I23, map_smul]
  by_cases h : p1nsHt (lbq z x) ≤ 1 / 2
  · rw [p1ccTh_zero h, zero_smul, zero_smul]
  · rw [p1nc1Dv_eq (p1ns_mem_source_pt2 (by linarith [not_le.1 h]))]

include hΦ in
/-- **The section of `B` near the second node as a vector field**, sc-smoothly in `ξ`. -/
theorem p1nc1_exists_th : ∃ T : (ntEuSc C) 0 → (blocks As C.δ C.h0 C.hmono) 0,
    IsScSmooth univ T ∧
      ∀ x, IsRep (A := As) (p1nc1ThF (p1nc1Zc Φ (ntocEta C x))) (T x) := by
  obtain ⟨T₂, hT₂⟩ := p1nc1_exists_opZ C As Φ hΦ
  obtain ⟨GB⟩ := exists_glueData (E := E3) sphere3_chartsOnto (p1nsCst E3 As) rfl
  set J := (p1nsJ (As := As) C.δ C.h0 C.hmono).comp T₂
  have hu := isScDomain_univ (ntEuSc C)
  have hJ := J.isScSmooth hu
  have h0 : IsScSmooth (E := ntEuSc C) (F := ScBanach.const (Fin (Module.finrank ℝ ℂ) → ℝ)) univ
      (fun _ => (0 : Fin (Module.finrank ℝ ℂ) → ℝ)) :=
    (ScOperator.zeroOp (ntEuSc C)
      (ScBanach.const (Fin (Module.finrank ℝ ℂ) → ℝ))).isScSmooth hu
  have hX := h0.scPair hu (hJ.scPair hu (hJ.scPair hu hJ))
  refine ⟨fun x => p1nsSB GB C.δ C.h0 C.hmono (p1nc1Coef As p1nc1ThH contDiff_p1nc1ThH) 0
    ((0 : Fin (Module.finrank ℝ ℂ) → ℝ), (J 0 x, (J 0 x, J 0 x))),
    IsScSmooth.comp hu (isScDomain_univ _)
      (p1nsSB_isScSmooth GB C.δ C.h0 C.hmono (p1nc1Coef As p1nc1ThH contDiff_p1nc1ThH) isOpen_univ)
      hX (mapsTo_univ _ _), fun x => ?_⟩
  refine p1nc1_SB_tan (κ := (0 : ℂ)) (V := fun _ y => p1nsI23 (p1nc1Zc Φ (ntocEta C x) y))
    contDiff_p1nc1ThH GB ?_ (fun r => ?_) fun z y => p1nc1ThH_eq _ z y
  · exact (map_zero p1nf4Enc).symm
  · have h := p1nsJ_isRep (hT₂ x)
    fin_cases r <;> exact h

end Th

/-! ## 5. The gluing as an sc-smooth map -/

section Glue

variable (C : NTChart chain3 ntCentre3) (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (h1 : ∀ j, C.A.s0 j = 1) (Φ χ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯)
  (hΦ : ∀ᶠ y in 𝓝 (pt 2), Φ y = 0) (hΦ1 : ∀ y, p1nsHt y ≤ 4 / 5 → Φ y = 1)
  (hχ : ∀ᶠ y in 𝓝 (pt 2), χ y = 0) (hχ1 : ∀ y, p1nsHt y < 19 / 20 → χ y = 1)
  (hχΦ : ∀ y, χ y ≠ 0 → Φ y = 1)

include hσ h1 hΦ hΦ1 hχ hχ1 hχΦ in
/-- **The gluing at the first node is sc-smooth**: near every `a⁰ ∈ t4kΛ`, an sc-smooth map
`G : (a, ξ) ↦ E₂` whose section is `p1nc1Gs a Φ χ η_ξ`. -/
theorem p1nc1_exists_gs {a₀ : ℂ} (ha₀ : a₀ ∈ t4kΛ) :
    ∃ B : Set ℂ, IsOpen B ∧ a₀ ∈ B ∧ B ⊆ t4kΛ ∧
      ∃ G : ((ScBanach.const ℂ).prod (ntEuSc C)) 0 → (p1ccE2 C) 0,
        IsScSmooth (famDom (ntEuSc C) B) G ∧
        ∀ q : ((ScBanach.const ℂ).prod (ntEuSc C)) 0, q.1 ∈ B →
          p1ccEt2 C (G q) = p1nc1Gs q.1 Φ χ (ntocEta C q.2) := by
  obtain ⟨As⟩ := ncM_sectionAtlas
  obtain ⟨GB⟩ := exists_glueData (E := E3) sphere3_chartsOnto (p1nsCst E3 As) rfl
  obtain ⟨ρ, hρ, hρs, B₂, hB₂o, ha₂, hB₂Λ, hρ1⟩ := p1nc1_exists_bump isOpen_t4kΛ ha₀
  obtain ⟨B₁, hB₁o, ha₁, -, X, hX, hXr⟩ := p1nc1_exists_in C As Φ hΦ ha₀
  obtain ⟨T, hT, hTr⟩ := p1nc1_exists_th C As Φ hΦ
  have hBo : IsOpen (B₁ ∩ B₂) := hB₁o.inter hB₂o
  have hd := isScDomain_famDom (X := ntEuSc C) hBo
  have hopen : IsOpen (famDom (ntEuSc C) (B₁ ∩ B₂)) := hBo.preimage continuous_fst
  have hsub : famDom (ntEuSc C) (B₁ ∩ B₂) ⊆ famDom (ntEuSc C) B₁ := fun q hq => hq.1
  have hu := fun E : ScBanach => isScDomain_univ E
  set gF := p1nc1Coef As (p1nc1GlH ρ) (contDiff_p1nc1GlH hρ hρs)
  set M := p1nnMain (p1csA2_isStdNeck C) C.δ C.h0 C.hmono As C.δ C.h0 C.hmono χ hχ
  set f : ((ScBanach.const ℂ).prod (ntEuSc C)) 0 →
      (blocks (p1NAtlas (p1csA2 C) (p1csA2_isStdNeck C)) C.δ C.h0 C.hmono) 0 := fun q =>
    p1ccIn2 C 0 (p1ccOB h1 0 q.2) +
      M 0 (p1nsSB GB C.δ C.h0 C.hmono gF 0 (X q) - T q.2) with hf
  have hsn := (ScBanach.sndOp (ScBanach.const ℂ) (ntEuSc C)).isScSmooth hd
  have s1 : IsScSmooth (famDom (ntEuSc C) (B₁ ∩ B₂)) fun q => p1ccIn2 C 0 (p1ccOB h1 0 q.2) :=
    (((p1ccIn2 C).comp (p1ccOB h1)).comp
      (ScBanach.sndOp (ScBanach.const ℂ) (ntEuSc C))).isScSmooth hd
  have s2 : IsScSmooth (famDom (ntEuSc C) (B₁ ∩ B₂)) fun q =>
      p1nsSB GB C.δ C.h0 C.hmono gF 0 (X q) :=
    IsScSmooth.comp hd (hu _) (p1nsSB_isScSmooth GB C.δ C.h0 C.hmono gF isOpen_univ)
      (hX.of_subset hd hsub) (mapsTo_univ _ _)
  have s3 : IsScSmooth (famDom (ntEuSc C) (B₁ ∩ B₂)) fun q => T q.2 :=
    IsScSmooth.comp hd (hu _) hT hsn (mapsTo_univ _ _)
  have s4 : IsScSmooth (famDom (ntEuSc C) (B₁ ∩ B₂)) fun q =>
      M 0 (p1nsSB GB C.δ C.h0 C.hmono gF 0 (X q) - T q.2) :=
    IsScSmooth.comp hd (hu _) (M.isScSmooth (hu _)) (s2.sub hd s3) (mapsTo_univ _ _)
  have hfs : IsScSmooth (famDom (ntEuSc C) (B₁ ∩ B₂)) f := s1.add hd s4
  have hfr : ∀ q ∈ famDom (ntEuSc C) (B₁ ∩ B₂),
      IsRep (A := p1NAtlas (p1csA2 C) (p1csA2_isStdNeck C)) (p1nc1Gs q.1 Φ χ (ntocEta C q.2))
        (f q) := fun q hq => by
    have ha : (q.1 : ℂ) ∈ t4kΛ := hB₂Λ hq.2
    obtain ⟨hl, hr⟩ := hXr q hq.1
    have r1 : IsRep (A := As) (p1nc1F q.1 Φ (ntocEta C q.2))
        (p1nsSB GB C.δ C.h0 C.hmono gF 0 (X q)) :=
      p1nc1_SB_tan (contDiff_p1nc1GlH hρ hρs) GB hl hr fun z x =>
        p1nc1GlH_eq Φ _ ha (hρ1 _ hq.2) z x
    have r2 : IsRep (A := As) (p1nc1F q.1 Φ (ntocEta C q.2) -
        p1nc1ThF (p1nc1Zc Φ (ntocEta C q.2)))
        (p1nsSB GB C.δ C.h0 C.hmono gF 0 (X q) - T q.2) := p1nc1_isRep_sub r1 (hTr q.2)
    have r3 := p1nnMain_isRep (p1csA2_isStdNeck C) C.δ C.h0 C.hmono As C.δ C.h0 C.hmono χ hχ
      (p1cc_s0A2 h1) hχ1 r2
    have r4 := p1ccTrB_isRep h1 (ntocEta_spec C q.2).2.2.1
    refine p1ns_isRep_congr ?_ (r4.add r3)
    refine congrArg (p1ccZB (ntocEta C q.2) + ·) (congrArg p1nseF0 (funext fun y => ?_))
    change χ y • (p1nc1F q.1 Φ (ntocEta C q.2) y -
      p1nc1ThF (p1nc1Zc Φ (ntocEta C q.2)) y) = _
    by_cases h0 : χ y = 0
    · rw [h0, zero_smul, zero_smul]
    · congr 2
      rw [p1nc1ThF, p1nc1Zc, hχΦ y h0, one_smul, sub_self, zero_smul, add_zero]
      rfl
  have hE : ∀ q ∈ famDom (ntEuSc C) (B₁ ∩ B₂),
      f q ∈ p1NEu (p1csA2_isStdNeck C) C.δ C.h0 C.hmono := fun q hq => by
    have ha : (q.1 : ℂ) ∈ t4kΛ := hB₂Λ hq.2
    have hs := ntocEta_spec C q.2
    refine (mem_p1NEu_iff _ _ _ _).2 ⟨_, p1nc1Gs_cont ha hs.1,
      p1nc1Gs_matching hχ.self_of_nhds hs.2.1, hfr q hq, ?_⟩
    rw [p1nc1Gs_one _ _ _ _ (hχ1 _ (by rw [p1nsHt_pt1]; norm_num)),
      p1nc1F_low ha (by rw [p1nsHt_pt1]; norm_num) (hΦ1 _ ((p1nc1_ht_symm ha _).trans
        (by rw [p1nsHt_pt1]; norm_num)))]
    exact (p1cc_eta_sig hσ q.2).2
  refine ⟨B₁ ∩ B₂, hBo, ⟨ha₁, ha₂⟩, fun a ha => hB₂Λ ha.2,
    scCod (p1n_isScSubspace_Eu (p1csA2_isStdNeck C) C.δ C.h0 C.hmono (p1ccD2 C)) f,
    isScSmooth_scCod _ hopen hfs hE, fun q hq => ?_⟩
  refine p1NEta_eq _ _ _ _ _ (p1nc1Gs_cont (hB₂Λ hq.2) (ntocEta_spec C q.2).1) ?_
  rw [scCod_val _ (hE q hq)]
  exact hfr q hq

include hσ h1 in
/-- **The gluing at the first node.**  For `H < 1` and `a⁰ ∈ t4kΛ`, near `a⁰` an sc-smooth map
`G : (a, ξ) ↦ E₂` with `exp(G(a, ξ)) = ⊕_a(u_A, u_B)` on the first sphere at height `≤ H`, and
`exp(G(a, ξ)) = u_C` on the second, `u = exp(η_ξ)`. -/
theorem p1nc1_exists_glue {H : ℝ} (hH : H < 1) {a₀ : ℂ} (ha₀ : a₀ ∈ t4kΛ) :
    ∃ B : Set ℂ, IsOpen B ∧ a₀ ∈ B ∧ B ⊆ t4kΛ ∧
      ∃ G : ((ScBanach.const ℂ).prod (ntEuSc C)) 0 → (p1ccE2 C) 0,
        IsScSmooth (famDom (ntEuSc C) B) G ∧
        ∀ q : ((ScBanach.const ℂ).prod (ntEuSc C)) 0, q.1 ∈ B →
          (∀ y : S2, p1nsHt y ≤ H → p1NPre p1NLoc (p1ccEt2 C (G q)) (Sum.inl y) =
            p1NGl stdCutoff q.1 (p1cgW1 (p1ccUx q.2)) y) ∧
          (∀ y : S2, p1ccEt2 C (G q) (Sum.inr y) = ntocEta C q.2 (NTSph.comp chain3.k 2 y)) ∧
          ∀ y : S2, p1NPre p1NLoc (p1ccEt2 C (G q)) (Sum.inr y) =
            p1ccUx q.2 (NTSph.comp chain3.k 2 y) := by
  set H₁ := max H (19 / 20) with hH₁
  have h11 : H₁ < 1 := max_lt hH (by norm_num)
  have h12 : (1 + H₁) / 2 < 1 := by linarith
  have h13 : H₁ ≤ (1 + H₁) / 2 := by linarith
  have h14 : 19 / 20 ≤ H₁ := le_max_right _ _
  obtain ⟨B, hBo, haB, hBΛ, G, hG, hGr⟩ := p1nc1_exists_gs C hσ h1 (p1ng1Phi ((1 + H₁) / 2))
    (p1ng1Phi H₁) (p1ng1Phi_near h12) (fun y hy => p1ng1Phi_eq_one h12 (by linarith))
    (p1ng1Phi_near h11) (fun y hy => p1ng1Phi_eq_one h11 (by linarith))
    (fun y hy => p1ng1Phi_eq_one h12 (by
      by_contra hc
      refine hy ?_
      change 1 - p1nsCut H₁ ((1 + H₁) / 2) y = 0
      rw [p1nsCut_eq_one (by linarith) (le_of_lt (not_le.1 hc)), sub_self])) ha₀
  refine ⟨B, hBo, haB, hBΛ, G, hG, fun q hq => ?_⟩
  have e := hGr q hq
  have hC : ∀ y : S2, p1ccEt2 C (G q) (Sum.inr y) = ntocEta C q.2 (NTSph.comp chain3.k 2 y) :=
    fun y => by rw [e, p1nc1Gs_inr]
  refine ⟨fun y hy => ?_, hC, fun y => ?_⟩
  · have ha := hBΛ hq
    have hy' : p1nsHt y ≤ H₁ := hy.trans (le_max_left _ _)
    change p1NLoc.ex ⟨y, p1ccEt2 C (G q) (Sum.inl y)⟩ = _
    rw [e, p1nc1Gs_one _ _ _ _ (p1ng1Phi_eq_one h11 hy')]
    exact p1nc1_ex_F ha (p1ng1Phi_eq_one h12 ((p1nc1_ht_symm ha y).trans (hy'.trans h13)))
  · change p1NLoc.ex ⟨pt 2, p1ccEt2 C (G q) (Sum.inr y)⟩ = _
    rw [hC, p1ccUx_gh _ (by decide), p1cc_ex_pt2]

end Glue

end GWMemoir
