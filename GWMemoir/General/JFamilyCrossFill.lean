import GWMemoir.General.JFamilyCrossJets
import GWMemoir.General.CRSectionLifted

/-!
# The derivative of the filled section in the direction of an anti-linear field, for good data

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.1–4.3, (3.9), (4.4), Propositions 4.12, 4.20, 4.21, and
Theorem 1.12 with the paragraph after Remark 1.13.

Let `D` be good data, `J` an almost complex structure and `S` a smooth field with `S J = -J S`.

## Main results

* **`SmallDiskStructure.liftedForm_gluedCross`**: if `⊕̂_a ξ` is the form `HolAtlas.gluedCross`, then
  `Ξ(a, v, η, ξ) = S ∘ ∂̄_{-J, j(a,v)}(⊕_a exp_u(η))` off the nodal points;
* **`GoodData.crossFill`**: the map `ĝ_S : (a, v, η) ↦ ĝ_S(a, v, η) ∈ F`; `GoodData.formOf_crossFill`: its form is
  `HolAtlas.filledCross`;
* **`GoodData.isScSmooth_crossFill`**: it is sc-smooth on `fillDom`;
* `GoodData.crossFill_mem_hatTotal`: it takes values in `K̂` over `O`;
* **`GoodData.liftForm_crossFill`**: `Ξ(q, ĝ_S(q)) = ½ (S ∘ Tw + J ∘ S ∘ Tw ∘ j)` for the map `w` of the stable map `α_q`, `q ∈ O`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff βa glTwist)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. The form over the glued surface -/

namespace SmallDiskStructure

open HolAtlas (rd rdInv rd_rdInv rdInv_rd)
open GWMemoir.P1soHolChart

variable {n : ℕ} {X : NodalSurface n} {u : X.S → Q} {𝒟 : SmallDiskStructure X} {A : HolAtlas (E := E) X u}
  {β : ℝ → ℝ} {a : GluingPar X} {κ : AlmostComplexStructure E2 X.S} {J : AlmostComplexStructure E Q}
  {S : AntiField J} {L : LocalAddition E Q} {η : Section E X} {ξ : Form E X} {p : X.S}
  (h : 𝒟.IsGluingData A) (hβ : IsCutoff β)
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hun : ∀ x y, s(x, y) ∈ X.nodes → u x = u y)
  {d : ℝ} (hd : 0 < d) (hd' : d < 2 * π) (hη : SecClass 3 d u η) (hm : IsMatchingSection X η)
  (hS : A.IsSeparated) (hκ : 𝒟.AgreesOn κ) (hL : 𝒟.SmallOnDisks L A.neckQ u η)
  (hO : InDomain L u η) (hadm : A.CRAdmissible J L β a.1 κ η)

include hun hd hd' hη hm hS hL hO hadm in
/-- **The form in the lifted family**: if `⊕̂_a ξ` is the form `Γ⁻¹ ∘ ½ (S Tw + J S Tw j') ∘ δ⁻¹` over `S_a`, then
`Ξ(a, v, η, ξ) = S ∘ ∂̄_{-J, j(a,v)}(w)`, `w = ⊕_a exp_u(η)`, off the nodal points. -/
theorem liftedForm_gluedCross (hξ : A.hatTotalGlue β a.1 ξ = A.gluedCross S L β a.1 κ η)
    (hp : p ∈ 𝒟.dom a.toPlumbing) (hn : p ∉ nodalPts X) (v : E2) :
    liftedForm J L h hβ hu hκ η ξ (𝒟.proj a.toPlumbing p) v =
      S.map (𝒟.gluedMap a.toPlumbing β A.neckQ (expMap L u η) (𝒟.proj a.toPlumbing p))
        (dbarStr (X := 𝒟.glue a κ hκ) (conjStr J) (gluedJ hκ)
          (𝒟.gluedMap a.toPlumbing β A.neckQ (expMap L u η)) (𝒟.proj a.toPlumbing p) v) := by
  have ha : ∀ n, ‖a.1 n‖ < 1 / 2 := a.2
  have hcs : IsContSection u η := hη.isContSection le_rfl hu.continuous
  have hadm' := crAdmissible_conj hadm
  have hg := HolAtlas.isGluedForm_gluedCross (S := S) hu hun hd.le hd' hη hS h.disjointNecks hβ ha hadm
  have hg' := HolAtlas.isGluedForm_gluedCR hu hun hd.le hd' hη hS h.disjointNecks hβ hβ.smooth ha hadm'
  have hξ' := HolAtlas.hatTotalGlue_filledCR (J := conjStr J) (L := L) hu hun hd.le hd' hη hS h.disjointNecks hβ
    hβ.smooth ha hadm'
  have key := liftedForm_eq_dbarStr h hβ hu hun hd hd' hη hm hS hκ hL hO hadm' hξ' hp hn
  rw [← key]
  obtain ⟨v, rfl⟩ := (GluingRel.mfderiv_proj_bijective (G := 𝒟.plumb a.toPlumbing) hp).2 v
  refine (liftedForm_proj h hβ hu hκ hp v).trans
    (Eq.trans ?_ (congrArg _ (liftedForm_proj (J := conjStr J) (L := L) h hβ hu hκ hp v)).symm)
  have e1 : 𝒟.pullForm a.toPlumbing (glueForm (ComplexAlong.of (X := 𝒟.glue a X.j agreesOn_j) J
      (contMDiff_gluedMap_of h hβ hu)) ξ) p = preForm (ComplexAlong.of (X := 𝒟.glue a X.j agreesOn_j) J
      (contMDiff_gluedMap_of h hβ hu)) (A.gluedCross S L β a.1 κ η) p := by
    rw [glueForm, hξ]; exact pullForm_descForm hg hp
  have e2 : 𝒟.pullForm a.toPlumbing (glueForm (ComplexAlong.of (X := 𝒟.glue a X.j agreesOn_j) (conjStr J)
      (contMDiff_gluedMap_of h hβ hu)) (A.filledCR (conjStr J) L β a.1 (ComplexAlong.of (conjStr J) hu) κ η)) p =
      preForm (ComplexAlong.of (X := 𝒟.glue a X.j agreesOn_j) (conjStr J)
      (contMDiff_gluedMap_of h hβ hu)) (A.gluedCR (conjStr J) L β a.1 κ η) p := by
    rw [glueForm, hξ']; exact pullForm_descForm hg' hp
  rw [e1, e2, gluedMap_expMap_eq h hβ hu.continuous hcs hm hL, transport_conj]
  set y := 𝒟.gluedMap a.toPlumbing β A.neckQ u (𝒟.proj a.toPlumbing p) with hy
  set b : E := 𝒟.glueSection (E := E) A β a η (𝒟.proj a.toPlumbing p) with hb
  -- the two forms differ by `Γ⁻¹ S Γ`
  suffices H : (⟨y, b⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ transportUnits L J ∧
      preForm (ComplexAlong.of (X := 𝒟.glue a X.j agreesOn_j) J (contMDiff_gluedMap_of h hβ hu))
        (A.gluedCross S L β a.1 κ η) p (shiftJ X.j κ p v) =
      S.crossMap L (⟨y, b⟩ : TangentBundle 𝓘(ℝ, E) Q)
        (preForm (ComplexAlong.of (X := 𝒟.glue a X.j agreesOn_j) (conjStr J) (contMDiff_gluedMap_of h hβ hu))
          (A.gluedCR (conjStr J) L β a.1 κ η) p (shiftJ X.j κ p v)) by
    rw [H.2, AntiField.crossMap_apply]
    exact congrArg (fun T : E →L[ℝ] E => T _) (Ring.mul_inverse_cancel _ H.1.2)
  rcases core_or_disk (a := a) h p with hc | ⟨x, h0, hx⟩
  · have hv : (⟨y, b⟩ : TangentBundle 𝓘(ℝ, E) Q) = vecAt u η p := vec_glueSection_core h hβ hu hcs hm hc
    rw [hv]
    refine ⟨hadm.transport p, ?_⟩
    rw [preForm_core h hc, preForm_core h hc]
    have k1 : (A.gluedCross S L β a.1 κ η).1 p = S.crossSection u L κ η p := if_pos hc
    have k2 : (A.gluedCR (conjStr J) L β a.1 κ η).1 p = crSection u (conjStr J) L κ η p := if_pos hc
    rw [k1, k2]; rfl
  · have hr := relAt_of_mem_dom hp h0 hx
    have hne := hr.chart_ne_zero
    have h1 := hr.logE_pos
    have h2 := hr.logE_lt
    set q := logE (𝒟.chart x p) with hq
    have hpq : A.neckPt x q = p := by rw [h.neckPt_eq, expPolar_logE hne, pt_chart hx.1]
    have hx0 : a.1 (nodeOf x) ≠ 0 := at_ne_zero_iff.1 h0
    have hsrc : y ∈ (A.neckQ x).source := gluedMap_mem_source h hβ h0 hp hx
    have hyU : A.neckQ x y = A.glueU β a.1 x q := by
      have := chart_gluedMap_neckPt (u := u) h hβ h0 h1 h2; rwa [hpq] at this
    have hbH : rd (A.neckQ x) y b = A.glueH β a.1 η x q := by
      have := rd_glueSection_neckPt h hβ hu.continuous hcs hm h0 h1 h2; rwa [hpq] at this
    obtain ⟨-, hcr⟩ := hadm.neck x hx0 q ⟨h1.le, h2.le⟩
    have hyb : (⟨y, b⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ transportUnits L J := by
      have := hcr.2
      rwa [← hyU, ← hbH, tvec_read (A.neckQ_mem x) hsrc] at this
    refine ⟨hyb, ?_⟩
    have k1 : (A.gluedCross S L β a.1 κ η).2 x q = A.crossNeck S L β a.1 η x q := if_pos ⟨hx0, h1.le, h2.le⟩
    have k2 : (A.gluedCR (conjStr J) L β a.1 κ η).2 x q = A.crNeck (conjStr J) L β a.1 η x q :=
      if_pos ⟨hx0, h1.le, h2.le⟩
    set e := rdInv (A.neckQ x) y (A.crNeck (conjStr J) L β a.1 η x q) with he
    have k3 : rdInv (A.neckQ x) y (A.crossNeck S L β a.1 η x q) =
        S.crossMap L (⟨y, b⟩ : TangentBundle 𝓘(ℝ, E) Q) e := by
      have k4 := S.crossRead_apply (L := L) (A.neckQ_mem x) hsrc b e
      rw [hyU, hbH, he, rd_rdInv (A.neckQ_mem x) hsrc] at k4
      rw [HolAtlas.crossNeck, k4, rdInv_rd (A.neckQ_mem x) hsrc]
    rw [preForm_of_mem h0 hx, preForm_of_mem h0 hx, antiExt_apply, antiExt_apply, cmat_apply, cmat_apply, ← hq, k1, k2]
    have k5 : ∀ r s : ℝ, r • S.crossMap L (⟨y, b⟩ : TangentBundle 𝓘(ℝ, E) Q) e -
        s • J.J y (S.crossMap L (⟨y, b⟩ : TangentBundle 𝓘(ℝ, E) Q) e) =
          S.crossMap L (⟨y, b⟩ : TangentBundle 𝓘(ℝ, E) Q) (r • e - s • (conjStr J).J y e) := fun r s => by
      rw [map_sub, map_smul, map_smul, S.crossMap_conj]
    rw [k3]
    exact k5 _ _

end SmallDiskStructure

/-! ## 2. The section for good data -/

namespace GoodData

open HolAtlas (rd)

variable {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)} {D : GoodData α}
  {J : AlmostComplexStructure E Q} {β : ℝ → ℝ} (hβ : IsCutoff β) (hU : D.IsShort J) (S : AntiField J)

/-- The coefficients near a point of the domain. -/
theorem exists_crossJet {p₀ : D.ParSp 0} (hp₀ : p₀ ∈ D.fillDom) :
    ∃ F : (D.fillData hβ hU (D.secMem hp₀)).parTwo 0 → D.Fu J 0,
      IsScSmooth ((D.fillData hβ hU (D.secMem hp₀)).dom ×ˢ univ) F ∧
      ∀ y ∈ (D.fillData hβ hU (D.secMem hp₀)).dom ×ˢ (univ : Set (D.centre.sections 0)),
        D.formOf J (F y) = (D.fillData hβ hU (D.secMem hp₀)).crossForm S y.1 := by
  obtain ⟨Φ₁, Φ₂, H⟩ := (D.fillData hβ hU (D.secMem hp₀)).exists_isJet_cross S
  exact H.exists_family

/-- The form of the data at the parameter `(a, v, η)`. -/
lemma crossForm_parInc {p₀ : D.ParSp 0} (hp₀ : p₀ ∈ D.fillDom) (p : D.ParSp 0) :
    (D.fillData hβ hU (D.secMem hp₀)).crossForm S (D.parInc 0 p) =
      D.A.filledCross S D.L β p.1 (D.JJ J) (D.strAt p) (D.secOf p) := by
  have e : D.secOf p = D.centre.sec (D.incOp 0 p.2.2) := by rw [incOp_zero]; rfl
  rw [e]; rfl

open Classical in
/-- **The map `ĝ_S : (a, v, η) ↦ ĝ_S(a, v, η) ∈ F`**, the derivative of the filled section in the direction of the field `S`. -/
def crossFill (p : D.ParSp 0) : D.Fu J 0 :=
  if hp : p ∈ D.fillDom then (exists_crossJet hβ hU S hp).choose (D.parInc 0 p, 0) else 0

/-- **The form of `ĝ_S(a, v, η)`.** -/
theorem formOf_crossFill {p : D.ParSp 0} (hp : p ∈ D.fillDom) : D.formOf J (crossFill hβ hU S p) =
    D.A.filledCross S D.L β p.1 (D.JJ J) (D.strAt p) (D.secOf p) := by
  rw [crossFill, dif_pos hp]
  exact ((exists_crossJet hβ hU S hp).choose_spec.2 (D.parInc 0 p, 0)
    ⟨parInc_mem_dom hβ hU hp (mem_fillNear hβ hU hp), mem_univ _⟩).trans (crossForm_parInc hβ hU S hp p)

variable (D) in
/-- The inclusion of the parameters as an sc-operator into the pairs `(p, ζ)`, with `ζ = 0`. -/
def parIncOp : ScOperator D.ParSp (((ScBanach.const (α.dom.nodes → ℂ)).prod
    ((ScBanach.const D.family.𝔡.E).prod D.centre.sections)).prod D.centre.sections) :=
  ⟨fun n => (D.parInc n).prod 0, fun n p =>
    Prod.ext (Prod.ext rfl (Prod.ext rfl ((D.incOp).incl_comm n p.2.2))) (map_zero (D.centre.sections.incl n))⟩

/-- **`ĝ_S` is sc-smooth** on the domain of the filled section. -/
theorem isScSmooth_crossFill : IsScSmooth D.fillDom (crossFill hβ hU S) := by
  refine IsScSmooth.of_locally D.isScDomain_fillDom fun p₀ hp₀ => ?_
  obtain ⟨F, hF, hF'⟩ := exists_crossJet hβ hU S hp₀
  have hd : IsScDomain D.ParSp (D.fillDom ∩ D.fillNear hβ hU hp₀) :=
    D.isScDomain_fillDom.inter_isOpen (isOpen_fillNear hβ hU hp₀)
  have hd2 : IsScDomain (D.fillData hβ hU (D.secMem hp₀)).parTwo
      ((D.fillData hβ hU (D.secMem hp₀)).dom ×ˢ (univ : Set (D.centre.sections 0))) := by
    have := (isScDomain_univ (D.fillData hβ hU (D.secMem hp₀)).parTwo).inter_isOpen
      (FillData.isOpen_dom.prod isOpen_univ)
    rwa [univ_inter] at this
  have hm : MapsTo (D.parIncOp 0) (D.fillDom ∩ D.fillNear hβ hU hp₀)
      ((D.fillData hβ hU (D.secMem hp₀)).dom ×ˢ (univ : Set (D.centre.sections 0))) :=
    fun p hp => ⟨parInc_mem_dom hβ hU hp₀ hp.2, mem_univ _⟩
  have h1 : IsScSmooth (D.fillDom ∩ D.fillNear hβ hU hp₀) (F ∘ D.parIncOp 0) :=
    IsScSmooth.comp hd hd2 hF (D.parIncOp.isScSmooth hd) hm
  have h2 : EqOn (F ∘ D.parIncOp 0) (crossFill hβ hU S) (D.fillDom ∩ D.fillNear hβ hU hp₀) := fun p hp => by
    have h3 : D.formOf J (F (D.parIncOp 0 p)) = D.formOf J (crossFill hβ hU S p) := by
      rw [formOf_crossFill hβ hU S hp.1, hF' _ (hm hp)]
      exact crossForm_parInc hβ hU S hp₀ p
    exact D.centre.form_injective (JJ := D.JJ J) h3
  exact ⟨D.fillNear hβ hU hp₀, isOpen_fillNear hβ hU hp₀, mem_fillNear hβ hU hp₀, IsScSmooth.congr hd h2 h1⟩

variable {o : NodeOrder α.dom} {hβ}

/-- **`ĝ_S` takes values in `K̂` over `O`.** -/
theorem crossFill_mem_hatTotal {p : D.ParSp 0} (hp : p ∈ D.params o hβ) :
    (p, crossFill hβ hU S p) ∈ D.hatTotal J o hβ := by
  obtain ⟨h1, h2⟩ := (D.mem_params_iff_fillDom o hβ).1 hp
  refine D.mem_hatTotal_iff.2 ⟨hp, ?_⟩
  change D.A.projForm (D.JJ J) β p.1 (D.formOf J (crossFill hβ hU S p)) = D.formOf J (crossFill hβ hU S p)
  rw [formOf_crossFill hβ hU S h1]
  exact HolAtlas.projForm_filledCross D.centre.smooth D.centre.matching (D.centre.nonneg 0)
    (D.centre.lt 0) (D.centre.secClass_sec _) D.centre.sep D.isGluingData.disjointNecks hβ
    D.deep (crAdmissible hβ hU h1).1 (crAdmissible hβ hU h1).2
    ((HolAtlas.projSec_eq_self_iff_antiGlue hβ D.deep (HolAtlas.smallFor_of_lt h1.2) α.continuous
      (D.isContSection_sec _)).1 h2)

/-- **The section `½ (S ∘ Tw + J ∘ S ∘ Tw ∘ j)` in the lifted family**: over the set `O` of the parameters
`Ξ(q, ĝ_S(q)) = ½ (S ∘ Tw + J ∘ S ∘ Tw ∘ j)`, where `w` is the map and `j` the complex structure of the stable map `α_q`. -/
theorem liftForm_crossFill (hT : SmallDiskStructure.TorusConstituents α.dom) (q : D.params o hβ) :
    liftForm hT q (crossFill hβ hU S q.1) = stableCRField J S.map (fam hT q) := by
  obtain ⟨h1, -⟩ := (D.mem_params_iff_fillDom o hβ).1 q.2
  have hw : crossFill hβ hU S q.1 ∈ hatFibre J q 0 := mem_hatFibre_zero.2 (crossFill_mem_hatTotal hU S q.2)
  funext z
  by_cases hz : z ∈ nodalPts (fam hT q).dom
  · refine Eq.trans ?_ (stableCRField_node J S.map _ hz).symm
    exact (liftFibre hT hU q ⟨_, hw⟩).2.2.1 z hz
  · ext1 v
    refine Eq.trans ?_ (stableCRField_apply J S.map _ hz v).symm
    obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := D.𝒟.plumb (gl q).toPlumbing) z
    have hn : p ∉ nodalPts α.dom := fun hn => hz
      ((SmallDiskStructure.mem_nodalPts_glueC (agreesOn_str q)).2 ⟨⟨p, hn⟩, (SmallDiskStructure.nodal_mem_dom_iff ⟨p, hn⟩).1 hp, rfl⟩)
    have hξ : D.A.hatTotalGlue β (gl q).1 (D.formOf J (crossFill hβ hU S q.1)) =
        D.A.gluedCross S D.L β (gl q).1 (str q) (D.secOf q.1) := by
      rw [formOf_crossFill hβ hU S h1]
      exact HolAtlas.hatTotalGlue_filledCross D.centre.smooth D.centre.matching (D.centre.nonneg 0)
        (D.centre.lt 0) (D.centre.secClass_sec _) D.centre.sep D.isGluingData.disjointNecks hβ
        (gl q).2 (crAdmissible hβ hU h1).2
    have key := SmallDiskStructure.liftedForm_gluedCross D.isGluingData hβ D.centre.smooth
      D.centre.matching D.centre.pos (D.centre.lt 0) (D.centre.secClass_sec _) (D.isMatching_sec _)
      D.centre.sep (agreesOn_str q) (D.ψ_eq ▸ small_secOf q) (inDomain_secOf q)
      (crAdmissible hβ hU h1).2 hξ hp hn v
    refine key.trans ?_
    have hu : (fam hT q).u = D.𝒟.gluedMap (gl q).toPlumbing β D.A.neckQ
        (expMap D.L α.u (D.secOf q.1)) := by
      funext ζ; exact (fam_u hT q ζ).trans (by rw [D.ψ_eq])
    have k := S.map_dbarStr_conj (X := (fam hT q).dom) (j' := (fam hT q).dom.j) (fam hT q).u
      (D.𝒟.proj (gl q).toPlumbing p) v
    refine Eq.trans ?_ k
    rw [hu]; rfl

end GoodData

end GWMemoir.General
