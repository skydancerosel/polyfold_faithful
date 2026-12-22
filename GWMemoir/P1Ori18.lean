import GWMemoir.P1Ori7
import GWMemoir.P1Ori17

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`: the orientation of `∂̄_J` from the maps on
smooth spheres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(p. 101: the natural orientation) and Theorem 1.12 (p. 9), for the polyfold of a family
`D : P1GData2` with `P1GBNodal` and `P1GBTrans`; read through the 2021 book, Definitions 6.6.16
(p. 225) and 12.5.4 (p. 594).

The model is `X_Ψ = Σ_i O_i`.  A point of a nodal chart is **glued** when none of its gluing
parameters vanishes; every point of the smooth chart is glued (`p1ohGlue`, `p1ohR`).  The glued
points are the stable maps of the family defined on one smooth sphere.  The nodal maps, the other
points, have complex codimension one in each chart, so the complement of `p1ohR` is thin
(`p1oh_thin`, from `GWMemoir.P1Ori17`).

* `P1ohGlued`: an orientation of `∂̄_J` over the glued points: continuous there, preserved by the
  morphisms between glued points, and equal at the unperturbed holomorphic maps `(p, 0) ∈ O_sm`
  to the complex orientation `p1OrMz p`.  Nodal maps do not enter this statement.
* **`p1oh_model_of_glued`**: `P1ohGlued` gives `P1OriModel`, the orientation of `∂̄_J` on the
  model.  No condition is asked on the parameter regions `Λ_j` of the cut charts.
* **`p1oh_glued_iff`**: the two are equivalent.  In particular `P1ohGlued` can be met whenever
  `P1OriModel` can (`p1ohGlued_nil`: the family with the smooth chart alone).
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

/-! ## 1. The glued points -/

/-- A summand of a topological sum carries connected open sets to connected open sets. -/
theorem p1oh_sigma_image {ι : Type*} {O : ι → Type*} [∀ i, TopologicalSpace (O i)] (i : ι)
    {V : Set (O i)} (hV : IsOpen V) (hc : IsConnected V) :
    IsOpen (Sigma.mk i '' V) ∧ IsConnected (Sigma.mk i '' V) :=
  ⟨isOpenMap_sigmaMk _ hV, hc.image _ continuous_sigmaMk.continuousOn⟩

section Glue

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- **The glued points of the charts**: all points of the smooth chart; `a ≠ 0` in `N_{s,j}` and
`T_j`; `a₁ ≠ 0` and `a₂ ≠ 0` in `C_{s,j}`. -/
def p1ohGlue : ∀ i : P1GIdx nN nT nC, Set (p1g2Psi D i).O
  | .sm => univ
  | .N s j => {q : ULift.{1} (p1NO D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
      isCutoff_stdCutoff (D.rN s j)) | q.down.1.1 ≠ 0}
  | .T j => {q : ULift.{1} (p1t1O D.CT isCutoff_stdCutoff (D.ΛT j) (D.κT j) (D.rT j) (D.ρT j)) |
      ∀ k, q.down.1.1.2 k ≠ 0}
  | .C s j => {q : ULift.{1} (p1cuO D.CC isCutoff_stdCutoff (D.rC s j)) |
      q.down.1.1.1 ≠ 0 ∧ q.down.1.1.2 ≠ 0}

/-- **The nodal points of every chart are thin.** -/
theorem p1ohGlue_thin : ∀ i : P1GIdx nN nT nC, P1ohThin (p1ohGlue D i)
  | .sm => p1ohThin_univ (p1g2Psi D .sm).P
  | .N s j => p1ohThin_N isCutoff_stdCutoff D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ
      D.CT.hδ0 (D.rN s j)
  | .T j => p1ohThin_T isCutoff_stdCutoff D.CT (D.hΛo j) (D.κT j) (D.rT j) (D.ρT j)
  | .C s j => p1ohThin_C isCutoff_stdCutoff D.CC (D.rC s j)

/-- In the smooth chart `(p, 0)` and `(p, ξ)` lie in a connected open set. -/
theorem p1oh_sm_conn (p : p1Conf3) (ξ : ULift.{1} (p1SmB D.hAs D.δs D.h0s D.hmonos D.rSm)) :
    ∃ V : Set (p1SmO D.hAs D.δs D.h0s D.hmonos D.rSm), IsOpen V ∧ IsConnected V ∧
      p1Mz D.hAs D.δs D.h0s D.hmonos D.rSm_pos p ∈ V ∧ (p, ξ) ∈ V := by
  set P := p1SmPoly D.hAs D.δs D.h0s D.hmonos D.rSm_pos
  set z := p1Mz D.hAs D.δs D.h0s D.hmonos D.rSm_pos p with hz
  refine ⟨connectedComponentIn univ z, P.isOpen_connectedComponentIn isOpen_univ z,
    isConnected_connectedComponentIn_iff.2 (mem_univ z), mem_connectedComponentIn (mem_univ z), ?_⟩
  have hB : IsPreconnected (p1SmB D.hAs D.δs D.h0s D.hmonos D.rSm) :=
    (convex_ball (0 : (p1H0 D.hAs D.δs D.h0s D.hmonos) 0) D.rSm).isPreconnected
  have : PreconnectedSpace (p1SmB D.hAs D.δs D.h0s D.hmonos D.rSm) :=
    Subtype.preconnectedSpace hB
  let g : p1SmB D.hAs D.δs D.h0s D.hmonos D.rSm → p1SmO D.hAs D.δs D.h0s D.hmonos D.rSm :=
    fun b => (p, ULift.up b)
  have hg : Continuous g := continuous_const.prodMk continuous_uliftUp
  exact (isPreconnected_range hg).subset_connectedComponentIn ⟨⟨0, mem_ball_self D.rSm_pos⟩, rfl⟩
    (subset_univ _) ⟨ξ.down, rfl⟩

end Glue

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

/-- **The glued points of the model.** -/
def p1ohR : Set (MX).Obj := {x | x.2 ∈ p1ohGlue D x.1.down}

/-- **The nodal maps are thin in the model.** -/
theorem p1oh_thin : P1ohThin (p1ohR D In h322 N hT) :=
  P1ohThin.sigma fun i => p1ohGlue_thin D i.down

/-- The summand of the smooth chart consists of glued points. -/
theorem p1oh_sm_subset :
    (range (Sigma.mk (ULift.up P1GIdx.sm)) : Set (MX).Obj) ⊆ p1ohR D In h322 N hT := by
  rintro _ ⟨z, rfl⟩
  exact mem_univ z

/-- The unperturbed holomorphic map `(p, 0) ∈ O_sm` in the model. -/
def p1ohMz (p : p1Conf3) : (MX).Obj :=
  ⟨ULift.up P1GIdx.sm, p1Mz D.hAs D.δs D.h0s D.hmonos D.rSm_pos p⟩

theorem p1ohMz_mem (p : p1Conf3) :
    p1ohMz D In h322 N hT p ∈ (range (Sigma.mk (ULift.up P1GIdx.sm)) : Set (MX).Obj) :=
  ⟨_, rfl⟩

/-- **The orientation of `∂̄_J` over the glued points**: `x ↦ o_x ∈ Or_x^F`, continuous over the
glued points, preserved by every morphism between two glued points, with the value `p1OrMz p` at
the unperturbed holomorphic maps `(p, 0) ∈ O_sm` (carried to the model by `p1oriL`). -/
def P1ohGlued : Prop :=
  ∃ o : P1Ori7Or D In h322 N hT k' δ',
    IsContOrOn (LM) (p1ohR D In h322 N hT) o ∧
    (∀ (φ : (MX).Mor) {x x' : (MX).Obj} (hx : (MX).X.src φ = x) (hx' : (MX).X.tgt φ = x')
      (hs : x ∈ (MX).X.PObj.smoothSet) (hs' : x' ∈ (MX).X.PObj.smoothSet),
      x ∈ p1ohR D In h322 N hT → x' ∈ p1ohR D In h322 N hT →
        (MX).E.orMor (dbarFunctor_mem_fredholm (CR))
          (p1ori_bump D In h322 N hT).hasScPlusSectionsThrough φ hx hx' hs hs' (o x hs) =
            o x' hs') ∧
    ∀ osm : ∀ y (hy : y ∈ (p1SmUnif D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d).P.smoothSet),
        Orx (p1OrSec D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d)
          (OT).toIsScFredholmSection y hy,
      (∀ p, osm (p1Mz D.hAs D.δs D.h0s D.hmonos D.rSm_pos p)
          (p1Mz_mem_smoothSet D.hAs D.δs D.h0s D.hmonos D.rSm_pos p) =
        p1OrMz D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d D.hδs D.rSm_le_reg p) →
      ∀ p (hs : p1ohMz D In h322 N hT p ∈ (MX).X.PObj.smoothSet),
        o (p1ohMz D In h322 N hT p) hs = (p1oriL D In h322 N hT).orxVia
          (p1ori_fredholmTame D In h322 N hT k' δ').toIsScFredholmSection
          (OT).toIsScFredholmSection (p1ori_hfL D In h322 N hT k' δ')
          (p1ori_bump D In h322 N hT).hasScPlusSectionsThrough (OBu).hasScPlusSectionsThrough
          (p1ohMz_mem D In h322 N hT p) hs (osm ((p1oriL D In h322 N hT).ϕ _)
            (((p1oriL D In h322 N hT).mem_smoothSet_iff (p1ohMz_mem D In h322 N hT p)).1 hs))

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **Agreement on `O_sm`**: two continuous orientations over the summand of the smooth chart
which agree at the points `(p, 0)` agree on it (along `t ↦ (p, t ξ)`, `p1SmHtpy`). -/
theorem p1oh_sm_eq {o o' : P1Ori7Or D In h322 N hT k' δ'}
    (ho : IsContOrOn (LM) (range (Sigma.mk (ULift.up P1GIdx.sm))) o)
    (ho' : IsContOrOn (LM) (range (Sigma.mk (ULift.up P1GIdx.sm))) o')
    (h : ∀ p hs, o (p1ohMz D In h322 N hT p) hs = o' (p1ohMz D In h322 N hT p) hs)
    (x : (MX).Obj) (hx : x ∈ (range (Sigma.mk (ULift.up P1GIdx.sm)) : Set (MX).Obj))
    (hs : x ∈ (MX).X.PObj.smoothSet) : o x hs = o' x hs := by
  obtain ⟨⟨p, ξ⟩, rfl⟩ := hx
  obtain ⟨V, hVo, hVc, hpV, hξV⟩ := p1oh_sm_conn D p ξ
  have hV' : IsOpen ((Sigma.mk (ULift.up P1GIdx.sm)) '' V : Set (MX).Obj) ∧
      IsConnected ((Sigma.mk (ULift.up P1GIdx.sm)) '' V : Set (MX).Obj) :=
    p1oh_sigma_image _ hVo hVc
  have hsub : ((Sigma.mk (ULift.up P1GIdx.sm)) '' V : Set (MX).Obj) ⊆
      range (Sigma.mk (ULift.up P1GIdx.sm)) := image_subset_range _ _
  have hs₀ : p1ohMz D In h322 N hT p ∈ (MX).X.PObj.smoothSet :=
    ((p1oriL D In h322 N hT).mem_smoothSet_iff (p1ohMz_mem D In h322 N hT p)).2
      ((p1oriL_ϕ D In h322 N hT (p1Mz D.hAs D.δs D.h0s D.hmonos D.rSm_pos p)).symm ▸
        p1Mz_mem_smoothSet D.hAs D.δs D.h0s D.hmonos D.rSm_pos p)
  exact p1oh_or_eq_of_eq (LM) ho ho' hV'.1 hV'.2 hsub hsub ⟨_, hpV, rfl⟩ ⟨_, hξV, rfl⟩ hs₀ hs
    (h p hs₀)

set_option maxHeartbeats 2000000 in -- the model bundle over all charts is large
/-- **`P1OriModel` from the orientation over the glued points**: the orientation extends over the
nodal maps, which are thin (`p1oh_extend`), and the extension is invariant (`p1oh_isOrInvariant`);
on `O_sm` it is the one carried from `o_sm` (`p1oh_sm_eq`). -/
theorem p1oh_model_of_glued (H : P1ohGlued D In h322 N hT k' δ') :
    P1OriModel D In h322 N hT k' δ' := by
  have := paracompactSpace_rn_prod (MX).X.PObj
  have := paracompactSpace_rn_pullback (MX).B
  have := paracompactSpace_rn_rn_prod (MX).X.PObj
  have := paracompactSpace_rn_rn_pullback (MX).B
  have hX := p1ori_isTame D In h322 N hT
  have hb := p1ori_bump D In h322 N hT
  have hft := p1ori_fredholmTame D In h322 N hT k' δ'
  have hR := p1oh_thin D In h322 N hT
  obtain ⟨oR, hc, hinv, hmz⟩ := H
  obtain ⟨o, ho, hoR⟩ := p1oh_extend (LM) hR (p1on_twoPointed hb hft) hc
  obtain ⟨osm, hor, hosm⟩ := p1_sm_sectionOr_exists D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos
    D.rSm_le D.d D.hδs D.rSm_le_reg
  refine ⟨o, (p1on_isSectionOr_iff hX hb hft o).2 ho, ?_, osm, fun p => hosm p _, ?_⟩
  · refine p1oh_isOrInvariant (MX).E (dbarFunctor_mem_fredholm (CR)) hb.hasScPlusSectionsThrough
      hX hb hft ho hR fun φ x x' hx hx' hs hs' hxR hx'R => ?_
    exact (congrArg _ (hoR x hxR hs)).trans
      ((hinv φ hx hx' hs hs' hxR hx'R).trans (hoR x' hx'R hs').symm)
  · intro x hx hs
    have hcsm := p1ori7_contOr_sm D In h322 N hT k' δ' hor
    have hoS : IsContOrOn (LM) (range (Sigma.mk (ULift.up P1GIdx.sm))) o :=
      ho.mono_or hcsm.1 (subset_univ _)
    refine (p1oh_sm_eq D In h322 N hT k' δ' hoS hcsm (fun p hps => ?_) x hx hs).trans (dif_pos hx)
    refine (hoR _ (p1oh_sm_subset D In h322 N hT (p1ohMz_mem D In h322 N hT p)) hps).trans ?_
    refine (hmz osm (fun p => hosm p _) p hps).trans (Eq.symm ?_)
    exact dif_pos (p1ohMz_mem D In h322 N hT p)

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **The orientation over the glued points is the restriction of `P1OriModel`.** -/
theorem p1oh_glued_of_model (H : P1OriModel D In h322 N hT k' δ') :
    P1ohGlued D In h322 N hT k' δ' := by
  have := paracompactSpace_rn_prod (MX).X.PObj
  have := paracompactSpace_rn_pullback (MX).B
  obtain ⟨o, ho, hinv, osm, hosm, hsm⟩ := H
  have hc := (p1on_isSectionOr_iff (p1ori_isTame D In h322 N hT) (p1ori_bump D In h322 N hT)
    (p1ori_fredholmTame D In h322 N hT k' δ') o).1 ho
  refine ⟨o, hc.mono_or (p1oh_thin D In h322 N hT).isOpen (subset_univ _),
    fun φ x x' hx hx' hs hs' _ _ => hinv φ hx hx' hs hs', fun osm' hosm' p hs => ?_⟩
  refine (hsm _ (p1ohMz_mem D In h322 N hT p) hs).trans (congrArg _ ?_)
  have e : (p1oriL D In h322 N hT).ϕ (p1ohMz D In h322 N hT p) =
      p1Mz D.hAs D.δs D.h0s D.hmonos D.rSm_pos p := p1oriL_ϕ D In h322 N hT _
  have key : ∀ (y : (p1g2Psi D .sm).O) (hy : y ∈ (p1SmUnif D.hAs D.δs D.h0s D.hmonos D.rSm_pos
      D.rSm_le D.d).P.smoothSet), y = p1Mz D.hAs D.δs D.h0s D.hmonos D.rSm_pos p →
      osm y hy = osm' y hy := by
    rintro y hy rfl
    exact (hosm p).trans (hosm' p).symm
  exact key _ _ e

/-- **The orientation of `∂̄_J` on the model is an orientation over the glued points**, the stable
maps on smooth spheres. -/
theorem p1oh_glued_iff : P1ohGlued D In h322 N hT k' δ' ↔ P1OriModel D In h322 N hT k' δ' :=
  ⟨p1oh_model_of_glued D In h322 N hT k' δ', p1oh_glued_of_model D In h322 N hT k' δ'⟩

end Model

/-- **`P1ohGlued` can be met**: on the family with the smooth chart alone. -/
theorem p1ohGlued_nil (D : P1GData2 0 0 0) (In : P1G2TransIn D)
    (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
    (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ) :
    P1ohGlued D In h322 N hT k' δ' :=
  p1oh_glued_of_model D In h322 N hT k' δ' (p1oriModel_nil D In h322 N hT k' δ')

end GWMemoir
