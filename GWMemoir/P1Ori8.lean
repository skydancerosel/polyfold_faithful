import GWMemoir.P1Ori7

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`: `P1OriModel` from the topology of the
objects isomorphic to the smooth chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for the
polyfold of a family `D : P1GData2` with `P1GBNodal` and `P1GBTrans`; read through the 2021 book,
Definitions 6.6.16 (p. 225) and 12.5.4 (p. 594).

`S ⊆ X_Ψ` is the set of objects of the model isomorphic to a point of the summand `O_sm` of the
smooth chart (`p1ori8S`).  It is closed under isomorphism (`p1ori8_sat`, `p1ori8_fwd`), and every
morphism between two points of `O_sm` is a unit (`p1ori8_AA`, `p1inp_mor_eq_unit`), so a morphism
from `O_sm` is determined by its target.

* `P1Ori8Top`: `S ∩ X_∞` is dense in `X_∞`, and on every nodal summand `O_i` the smooth part of
  `S ∩ O_i` is preconnected.  This is a statement on the objects of the family and its
  isomorphisms only (no orientations); for the glued points (gluing parameter `a ≠ 0`) of the
  nodal charts it asks that they be isomorphic to points of `O_sm`, which are dense in the charts
  and form a connected set there (the complement of the nodal locus).
* **`p1ori8_model`**: `P1OriModel` (an orientation of the model functor, invariant under the
  morphisms, equal on `O_sm` to the one carried from `o_sm` with `o_sm(p, 0) = p1OrMz p`) from
  `P1Ori8Top` and the star shape of the sets `Λ_j` of the cut charts.  On `O_sm` the orientation
  is carried from `o_sm`; on a nodal summand `O_i` it is carried from an orientation of the chart
  (its contraction, `p1ori7_chartOr`), with the sign which makes it agree, at one point of `S`, with
  the orientation carried from `O_sm` by the morphism; the agreement spreads over `S ∩ O_i`
  (`p1ori6_good_of_preconnected`), gives invariance under the morphisms with source in `S`
  (`p1ori6_inv_of_good`), and invariance under all morphisms by density
  (`p1ori6_isOrInvariant`).
* `p1ori8Top_nil`: `P1Ori8Top` holds on a family with no nodal chart.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization GWMemoir.Neck

noncomputable section

namespace GWMemoir

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

section Model

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)

local notation "C0" => p1gbAll_chartCR N
local notation "FB" => p1gbFb D In h322 hT
local notation "H39" => p1gb_proposition_3_39 D In h322 hT
local notation "IV" => p1gbFibRep D In h322 hT (C0) k' δ'
local notation "HD" => p1gbFibRep_dbarInDom D In h322 hT (C0) k' δ'
local notation "CV" => p1gbCover D In h322 hT
local notation "CR" => p1gb_crProps D In h322 hT (C0) k' δ'
local notation "FF" => dbarFunctor (FB) (H39) (IV) (HD) (CV)
set_option quotPrecheck false in
local notation "MX" => (ofProposition_3_39 (FB) (H39)).modelSEP (CV).Ψ
local notation "LM" => p1onL (p1ori_isTame D In h322 N hT) (p1ori_bump D In h322 N hT)
  (p1ori_fredholmTame D In h322 N hT k' δ')
local notation "OT" => p1Or_fredholmTame D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d
  D.hδs D.rSm_le_reg
local notation "OBu" => p1Or_bump D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d

/-- **The objects of the model isomorphic to a point of the summand of `Ψ_sm`.** -/
def p1ori8S : Set (MX).Obj :=
  {y | ∃ ψ : (MX).Mor, (MX).X.src ψ ∈ (range (Sigma.mk (ULift.up P1GIdx.sm)) : Set (MX).Obj) ∧
    (MX).X.tgt ψ = y}

/-- **The topology of `S`**: `S ∩ X_∞` is dense in `X_∞`, and for every nodal summand `O_i` the
smooth part of `S ∩ O_i` is preconnected. -/
def P1Ori8Top : Prop :=
  Dense {y : (MX).X.PObj.SmoothLevel | (MX).X.PObj.smoothVal y ∈ p1ori8S D In h322 N hT} ∧
    ∀ i : (CV).ι, i ≠ ULift.up P1GIdx.sm →
      IsPreconnected {y : (MX).X.PObj.SmoothLevel |
        (MX).X.PObj.smoothVal y ∈ p1ori8S D In h322 N hT ∩ range (Sigma.mk i)}

theorem p1ori8_fst {i : (CV).ι} {x : (MX).Obj} (hx : x ∈ range (Sigma.mk i)) : x.1 = i := by
  obtain ⟨z, rfl⟩ := hx
  rfl

/-- **A morphism between two points of the summand of `Ψ_sm` is a unit.** -/
theorem p1ori8_AA (σ : (MX).Mor)
    (h1 : (MX).X.src σ ∈ (range (Sigma.mk (ULift.up P1GIdx.sm)) : Set (MX).Obj))
    (h2 : (MX).X.tgt σ ∈ (range (Sigma.mk (ULift.up P1GIdx.sm)) : Set (MX).Obj)) :
    σ = (MX).X.unit ((MX).X.src σ) :=
  p1inp_mor_eq_unit D In h322 N hT σ
    ((p1ori8_fst D In h322 N hT h1).trans (p1ori8_fst D In h322 N hT h2).symm)

/-- `S` is closed under isomorphism: sources. -/
theorem p1ori8_sat (φ : (MX).Mor) (h : (MX).X.tgt φ ∈ p1ori8S D In h322 N hT) :
    (MX).X.src φ ∈ p1ori8S D In h322 N hT := by
  obtain ⟨ψ, hψA, hψ⟩ := h
  have hc : (MX).X.src ((MX).X.inv φ) = (MX).X.tgt ψ := ((MX).X.src_inv φ).trans hψ.symm
  refine ⟨(MX).X.comp ((MX).X.inv φ) ψ, ?_, ((MX).X.tgt_comp _ _ hc).trans ((MX).X.tgt_inv φ)⟩
  rw [(MX).X.src_comp _ _ hc]
  exact hψA

/-- `S` is closed under isomorphism: targets. -/
theorem p1ori8_fwd (φ : (MX).Mor) {x x' : (MX).Obj} (hx : (MX).X.src φ = x)
    (hx' : (MX).X.tgt φ = x') (h : x ∈ p1ori8S D In h322 N hT) : x' ∈ p1ori8S D In h322 N hT := by
  obtain ⟨ψ, hψA, hψ⟩ := h
  have hc : (MX).X.src φ = (MX).X.tgt ψ := hx.trans hψ.symm
  refine ⟨(MX).X.comp φ ψ, ?_, ((MX).X.tgt_comp _ _ hc).trans hx'⟩
  rw [(MX).X.src_comp _ _ hc]
  exact hψA

open Classical in
/-- `O₁` on the summand of `Ψ_sm`, `O₂` elsewhere. -/
def p1ori8Pick (O₁ O₂ : P1Ori7Or D In h322 N hT k' δ') : P1Ori7Or D In h322 N hT k' δ' :=
  fun x hs => if x.1 = ULift.up P1GIdx.sm then O₁ x hs else O₂ x hs

theorem p1ori8Pick_sm (O₁ O₂ : P1Ori7Or D In h322 N hT k' δ') {x : (MX).Obj}
    (hx : x ∈ (range (Sigma.mk (ULift.up P1GIdx.sm)) : Set (MX).Obj))
    (hs : x ∈ (MX).X.PObj.smoothSet) : p1ori8Pick D In h322 N hT k' δ' O₁ O₂ x hs = O₁ x hs :=
  if_pos (p1ori8_fst D In h322 N hT hx)

theorem p1ori8Pick_ne (O₁ O₂ : P1Ori7Or D In h322 N hT k' δ') {i : (CV).ι}
    (hi : i ≠ ULift.up P1GIdx.sm) {x : (MX).Obj} (hx : x ∈ range (Sigma.mk i))
    (hs : x ∈ (MX).X.PObj.smoothSet) : p1ori8Pick D In h322 N hT k' δ' O₁ O₂ x hs = O₂ x hs :=
  if_neg (by rw [p1ori8_fst D In h322 N hT hx]; exact hi)

/-- **`O` carries `Osm` along the morphisms from `O_sm` to the points of `S ∩ O_i`.** -/
def P1Ori8Carries (Osm O : P1Ori7Or D In h322 N hT k' δ') (i : (CV).ι) : Prop :=
  ∀ y, y ∈ p1ori8S D In h322 N hT → y ∈ range (Sigma.mk i) →
    ∀ (hs : y ∈ (MX).X.PObj.smoothSet) (ψ : (MX).Mor) {z : (MX).Obj}
      (hz : (MX).X.src ψ = z) (hy : (MX).X.tgt ψ = y) (hzs : z ∈ (MX).X.PObj.smoothSet),
      z ∈ (range (Sigma.mk (ULift.up P1GIdx.sm)) : Set (MX).Obj) →
      (MX).E.orMor (dbarFunctor_mem_fredholm (CR))
        (p1ori_bump D In h322 N hT).hasScPlusSectionsThrough ψ hz hy hzs hs (Osm z hzs) = O y hs

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **On `O_sm`**: every morphism between two points of `O_sm` is a unit, so any `Osm` carries
itself. -/
theorem p1ori8_carries_sm (Osm : P1Ori7Or D In h322 N hT k' δ') :
    P1Ori8Carries D In h322 N hT k' δ' Osm Osm (ULift.up P1GIdx.sm) := by
  intro y _ hyA hs ψ z hz hy hzs hzA
  have hu := p1ori8_AA D In h322 N hT ψ (hz ▸ hzA) (hy ▸ hyA)
  have hzy : z = y := hz.symm.trans
    (((congrArg (MX).X.tgt hu).trans ((MX).X.tgt_unit _)).symm.trans hy)
  subst hzy
  rw [(MX).E.orMor_unit (dbarFunctor_mem_fredholm (CR))
    (p1ori_bump D In h322 N hT).hasScPlusSectionsThrough (hu.trans (congrArg _ hz)) hz hy hzs]
  rfl

set_option maxHeartbeats 2000000 in -- the model bundle over all charts is large
/-- **On a nodal summand `O_i`**: if `O_i` carries a continuous orientation and the smooth part
of `S ∩ O_i` is preconnected, there is a continuous orientation over `O_i` which carries a
continuous orientation `Osm` over `O_sm` (the sign is chosen at one point of `S ∩ O_i`, and the
agreement spreads by `p1ori6_good_of_preconnected`). -/
theorem p1ori8_carries_nodal (Osm : P1Ori7Or D In h322 N hT k' δ')
    (hcsm : IsContOrOn (LM) (range (Sigma.mk (ULift.up P1GIdx.sm))) Osm) (i : (CV).ι)
    (hi : i ≠ ULift.up P1GIdx.sm) (O₀ : P1Ori7Or D In h322 N hT k' δ')
    (hO₀ : IsContOrOn (LM) (range (Sigma.mk i)) O₀)
    (hpre : IsPreconnected {y : (MX).X.PObj.SmoothLevel |
      (MX).X.PObj.smoothVal y ∈ p1ori8S D In h322 N hT ∩ range (Sigma.mk i)}) :
    ∃ Oi : P1Ori7Or D In h322 N hT k' δ', IsContOrOn (LM) (range (Sigma.mk i)) Oi ∧
      P1Ori8Carries D In h322 N hT k' δ' Osm Oi i := by
  have := paracompactSpace_rn_prod (MX).X.PObj
  have := paracompactSpace_rn_pullback (MX).B
  have := paracompactSpace_rn_rn_prod (MX).X.PObj
  have := paracompactSpace_rn_rn_pullback (MX).B
  have hX := p1ori_isTame D In h322 N hT
  have hb := p1ori_bump D In h322 N hT
  have hft := p1ori_fredholmTame D In h322 N hT k' δ'
  have hF := dbarFunctor_mem_fredholm (CR)
  have h2 := p1on_twoPointed hb hft
  have huniq := p1ori6_uniq (p1ori8_AA D In h322 N hT)
  by_cases hne : ∃ y₀ : (MX).X.PObj.SmoothLevel,
      (MX).X.PObj.smoothVal y₀ ∈ p1ori8S D In h322 N hT ∩ range (Sigma.mk i)
  swap
  · exact ⟨O₀, hO₀, fun y hyS hyi hs _ _ _ _ _ _ =>
      (hne ⟨(MX).X.PObj.smoothMk y hs, hyS, hyi⟩).elim⟩
  obtain ⟨y₀, hy₀⟩ := hne
  have hy₀i : (MX).X.PObj.smoothVal y₀ ∈ range (Sigma.mk i) := hy₀.2
  obtain ⟨ψ₀, hψ₀A, hψ₀⟩ : ∃ ψ : (MX).Mor,
      (MX).X.src ψ ∈ (range (Sigma.mk (ULift.up P1GIdx.sm)) : Set (MX).Obj) ∧
        (MX).X.tgt ψ = (MX).X.PObj.smoothVal y₀ := hy₀.1
  have hz₀s := p1ori6_src_smooth hψ₀ ((MX).X.PObj.smoothVal_mem y₀)
  obtain ⟨Oi, hOi, hOiv⟩ : ∃ Oi : P1Ori7Or D In h322 N hT k' δ',
      IsContOrOn (LM) (range (Sigma.mk i)) Oi ∧
      Oi _ ((MX).X.PObj.smoothVal_mem y₀) =
        (MX).E.orMor hF hb.hasScPlusSectionsThrough ψ₀ rfl hψ₀ hz₀s
          ((MX).X.PObj.smoothVal_mem y₀) (Osm _ hz₀s) := by
    by_cases h : O₀ _ ((MX).X.PObj.smoothVal_mem y₀) =
        (MX).E.orMor hF hb.hasScPlusSectionsThrough ψ₀ rfl hψ₀ hz₀s
          ((MX).X.PObj.smoothVal_mem y₀) (Osm _ hz₀s)
    · exact ⟨O₀, hO₀, h⟩
    · exact ⟨_, hO₀.other (LM) h2, ((eq_orOther_iff h2 _ _).2 (Ne.symm h)).symm⟩
  have ho'A : IsContOrOn (LM) (range (Sigma.mk (ULift.up P1GIdx.sm)))
      (p1ori8Pick D In h322 N hT k' δ' Osm Oi) :=
    hcsm.congr_or fun y hy hs => (p1ori8Pick_sm D In h322 N hT k' δ' Osm Oi hy hs).symm
  have ho'V : IsContOrOn (LM) (range (Sigma.mk i)) (p1ori8Pick D In h322 N hT k' δ' Osm Oi) :=
    hOi.congr_or fun y hy hs => (p1ori8Pick_ne D In h322 N hT k' δ' Osm Oi hi hy hs).symm
  have hg₀ : P1Ori6Good (MX).E hF hb.hasScPlusSectionsThrough
      (range (Sigma.mk (ULift.up P1GIdx.sm))) (p1ori8Pick D In h322 N hT k' δ' Osm Oi)
      ((MX).X.PObj.smoothVal y₀) := by
    refine p1ori6_good_of_one (MX).E hF hb.hasScPlusSectionsThrough huniq ψ₀ hψ₀A hψ₀ hz₀s
      ((MX).X.PObj.smoothVal_mem y₀) ?_
    exact (congrArg ((MX).E.orMor hF hb.hasScPlusSectionsThrough ψ₀ rfl hψ₀ hz₀s
        ((MX).X.PObj.smoothVal_mem y₀))
        (p1ori8Pick_sm D In h322 N hT k' δ' Osm Oi hψ₀A hz₀s)).trans
      (hOiv.symm.trans (p1ori8Pick_ne D In h322 N hT k' δ' Osm Oi hi hy₀i _).symm)
  refine ⟨Oi, hOi, fun y hyS hyi hs ψ z hz hy hzs hzA => ?_⟩
  have hg := p1ori6_good_of_preconnected (MX).E hF hb.hasScPlusSectionsThrough hX hb hft
    huniq ho'A ho'V hpre (fun y hy => hy.2) (fun y hy => hy.1) hy₀
    (y₁ := (MX).X.PObj.smoothMk y hs) ⟨hyS, hyi⟩ hg₀
  exact (congrArg ((MX).E.orMor hF hb.hasScPlusSectionsThrough ψ hz hy hzs hs)
      (p1ori8Pick_sm D In h322 N hT k' δ' Osm Oi hzA hzs).symm).trans
    ((hg ψ hz hy hzs hs hzA).trans (p1ori8Pick_ne D In h322 N hT k' δ' Osm Oi hi hyi hs))

set_option maxHeartbeats 2000000 in -- the model bundle over all charts is large
/-- **`P1OriModel` from the topology of `S`** (and the star shape of the sets `Λ_j`): the
orientation of `F` carried from `o_sm` on `O_sm` and from the contraction of each nodal chart,
with the sign chosen at one point of `S`, is an orientation of the model functor (continuous and
invariant). -/
theorem p1ori8_model (hst : ∀ j, StarConvex ℝ (D.κT j) (D.ΛT j))
    (htop : P1Ori8Top D In h322 N hT) : P1OriModel D In h322 N hT k' δ' := by
  have := paracompactSpace_rn_prod (MX).X.PObj
  have := paracompactSpace_rn_pullback (MX).B
  have := paracompactSpace_rn_rn_prod (MX).X.PObj
  have := paracompactSpace_rn_rn_pullback (MX).B
  have hX := p1ori_isTame D In h322 N hT
  have hb := p1ori_bump D In h322 N hT
  have hft := p1ori_fredholmTame D In h322 N hT k' δ'
  have hF := dbarFunctor_mem_fredholm (CR)
  obtain ⟨osm, hor, hmz⟩ := p1_sm_sectionOr_exists D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos
    D.rSm_le D.d D.hδs D.rSm_le_reg
  obtain ⟨Osm, hOsmdef⟩ : ∃ O : P1Ori7Or D In h322 N hT k' δ',
      O = (p1oriL D In h322 N hT).pullOrx hft.toIsScFredholmSection
        (OT).toIsScFredholmSection (p1ori_hfL D In h322 N hT k' δ')
        hb.hasScPlusSectionsThrough (OBu).hasScPlusSectionsThrough osm := ⟨_, rfl⟩
  have hcsm : IsContOrOn (LM) (range (Sigma.mk (ULift.up P1GIdx.sm))) Osm := by
    rw [hOsmdef]
    exact p1ori7_contOr_sm D In h322 N hT k' δ' hor
  have key : ∀ i : (CV).ι, ∃ Oi : P1Ori7Or D In h322 N hT k' δ',
      IsContOrOn (LM) (range (Sigma.mk i)) Oi ∧ (i = ULift.up P1GIdx.sm → Oi = Osm) ∧
        P1Ori8Carries D In h322 N hT k' δ' Osm Oi i := by
    intro i
    by_cases hi : i = ULift.up P1GIdx.sm
    · subst hi
      exact ⟨Osm, hcsm, fun _ => rfl, p1ori8_carries_sm D In h322 N hT k' δ' Osm⟩
    · obtain ⟨O₀, hO₀⟩ := p1ori7_contOr_nodal D In h322 N hT k' δ' i
        (p1ori7_chartOr D In h322 N hT k' δ' hst i hi)
      obtain ⟨Oi, hOi, hc⟩ := p1ori8_carries_nodal D In h322 N hT k' δ' Osm hcsm i hi O₀ hO₀
        (htop.2 i hi)
      exact ⟨Oi, hOi, fun h => (hi h).elim, hc⟩
  choose O hO hOsm hOgood using key
  have hcont := p1ori7_isContOrOn_glue D In h322 N hT k' δ' O hO
  have hoA : ∀ x, x ∈ (range (Sigma.mk (ULift.up P1GIdx.sm)) : Set (MX).Obj) →
      ∀ hs, p1ori7Glue D In h322 N hT k' δ' O x hs = Osm x hs := by
    rintro _ ⟨z, rfl⟩ hs
    change O (ULift.up P1GIdx.sm) _ hs = Osm _ hs
    rw [hOsm _ rfl]
  have hgood : ∀ y ∈ p1ori8S D In h322 N hT, P1Ori6Good (MX).E hF hb.hasScPlusSectionsThrough
      (range (Sigma.mk (ULift.up P1GIdx.sm))) (p1ori7Glue D In h322 N hT k' δ' O) y := by
    intro y hyS ψ z hz hy hzs hs hzA
    rw [hoA z hzA hzs]
    exact hOgood y.1 y hyS ⟨y.2, rfl⟩ hs ψ hz hy hzs hzA
  refine ⟨p1ori7Glue D In h322 N hT k' δ' O, (p1on_isSectionOr_iff hX hb hft _).2 hcont, ?_,
    osm, fun p => hmz p _, fun x hx hs => ?_⟩
  · refine p1ori6_isOrInvariant (MX).E hF hb.hasScPlusSectionsThrough hX hb hft hcont
      (p1ori8S D In h322 N hT) (p1ori8_sat D In h322 N hT) htop.1
      fun φ x x' hx hx' hs hs' hxS => ?_
    have hxS' : ∃ ψ : (MX).Mor,
        (MX).X.src ψ ∈ (range (Sigma.mk (ULift.up P1GIdx.sm)) : Set (MX).Obj) ∧
          (MX).X.tgt ψ = x := hxS
    obtain ⟨ψ, hψA, hψ⟩ := hxS'
    exact p1ori6_inv_of_good (MX).E hF hb.hasScPlusSectionsThrough φ hx hx' hs hs' ψ hψA hψ
      (hgood x hxS) (hgood x' (p1ori8_fwd D In h322 N hT φ hx hx' hxS))
  · rw [hoA x hx hs, hOsmdef]
    exact dif_pos hx

end Model

/-! ## A witness: the family with the smooth chart alone -/

section Nil

variable (D : P1GData2 0 0 0) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N))

local notation "FB" => p1gbFb D In h322 hT
local notation "H39" => p1gb_proposition_3_39 D In h322 hT
local notation "CV" => p1gbCover D In h322 hT
set_option quotPrecheck false in
local notation "MX" => (ofProposition_3_39 (FB) (H39)).modelSEP (CV).Ψ

/-- **`P1Ori8Top` can be met**: with no nodal chart every object lies in the summand of
`Ψ_sm`. -/
theorem p1ori8Top_nil : P1Ori8Top D In h322 N hT := by
  refine ⟨?_, fun i hi => (hi (p1ori_idx_nil i)).elim⟩
  have h : ∀ y, y ∈ p1ori8S D In h322 N hT := fun y =>
    ⟨(MX).X.unit y, by rw [(MX).X.src_unit]; exact p1ori_mem_range_nil D In h322 N hT y,
      (MX).X.tgt_unit y⟩
  convert dense_univ
  exact eq_univ_of_forall fun y => h _

/-- The sets `Λ_j` of the cut charts are star-shaped when there is no cut chart. -/
theorem p1ori8_hst_nil : ∀ j, StarConvex ℝ (D.κT j) (D.ΛT j) := fun j => j.elim0

end Nil

end GWMemoir
