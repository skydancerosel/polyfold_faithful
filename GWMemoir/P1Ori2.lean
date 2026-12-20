import GWMemoir.P1Ori1
import GWMemoir.TorusOrientRep
import GWMemoir.P1OrSm4
import GWMemoir.P1OrNCon

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`: the orientation of `∂̄_J` on the model and its
agreement with the orientation of the smooth chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
the polyfold of a family `D : P1GData2` with `P1GBNodal` and `P1GBTrans`; read through the 2021
book, Definitions 6.6.16 (p. 225), 12.5.4 (p. 594) and 16.6.5 (p. 739).

The model is `X_Ψ = Σ_i O_i`; its summand at the smooth chart is the bundle `O_sm × F₀` of
`GWMemoir.P1OrSmCov` with the section `(p, ξ) ↦ s2F ξ`.

* `p1oriL`: the inclusion of the summand of `Ψ_sm` read backwards, a local strong bundle
  isomorphism `W_Ψ̄|_{O_sm} ≅ O_sm × F₀` (`StrongBundle.sigmaMkLocalIso`), along which
  `∂̄_J = Ψ ∘ (p, ξ) ↦ s2F ξ ∘ ϕ` (`p1ori_hfL`) and `ev = ev_sm ∘ ϕ` (`p1ori_hev`).
* `P1OriModel`: an orientation of the model functor in the sense of Definition 6.6.16, invariant
  under the morphisms of `X_Ψ` (Definition 12.5.4), which on the summand of `Ψ_sm` is the one
  carried by `p1oriL` from an orientation `o_sm` of the smooth chart with
  `o_sm(p, 0) = p1OrMz p` (the orientation of `ker S` from the complex orientation of `(S²)³`).
  The orientations on the nodal charts and their invariance under the transitions between the
  charts are what this asks beyond the smooth chart; on each nodal chart an orientation agreeing
  with `o_sm` on a preconnected overlap exists and is unique (`p1on_N_sectionOr_eq_sm`,
  `p1on_T_sectionOr_eq_sm`, `p1on_C_sectionOr_eq_sm`), but the bundle transitions on the
  overlaps are those of `P1GBTrans`, which do not describe them.
* **`p1oriRep`**: the orientation of `∂̄_J` (Definition 16.6.5) from `P1OriModel`, with
  `p1oriRep_a` (the input `ho` of Theorem 1.12, by `rfl`) and **`p1ori_carried`** (the input
  `hcar`, `P1OrCarried`, for the family `p1inpObj`).
* **`p1oriModel_nil`**: `P1OriModel` holds on a family with no nodal chart (`o` the orientation
  carried from `o_sm`, every morphism a unit).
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
local notation "SS" => p1inpS hT
local notation "FF" => dbarFunctor (FB) (H39) (IV) (HD) (CV)
local notation "OB" => p1OrBun D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d
local notation "OS" => p1OrSec D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d
local notation "OT" => p1Or_fredholmTame D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d
  D.hδs D.rSm_le_reg
local notation "OBu" => p1Or_bump D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d

/-! ## 1. The object M-polyfold of the model and the section -/

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **The object M-polyfold of the model is tame**: its degeneracy index vanishes (`∂Z = ∅`,
`p1g2_boundary`). -/
theorem p1ori_isTame : ((ofProposition_3_39 (FB) (H39)).modelSEP (CV).Ψ).X.PObj.IsTame :=
  ((ofProposition_3_39 (FB) (H39)).modelSEP (CV).Ψ).X.isTame_of_degIndex_eq_zero
    (degIndex_eq_zero_of_boundary_eq_empty (p1g2_boundary D In h322 (c := CV)) (S := SS) rfl)

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **The object M-polyfold of the model has sc-smooth bump functions** (2021 Definition 16.1.5
(1), `p1g2_admitsBumpFunctions`). -/
theorem p1ori_bump : ((ofProposition_3_39 (FB) (H39)).modelSEP (CV).Ψ).X.PObj.AdmitsBumpFunctions :=
  ((gwBundle (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).polyfold.definition_16_1_5_one).1
    (p1g2_admitsBumpFunctions D In h322 (c := CV)) (SS).toPolyfoldStructure
    (toPolyfoldStructure_mem rfl)

/-- **`∂̄_J` is an sc-Fredholm section with tame germs on the model** (memoir Theorem 1.11). -/
theorem p1ori_fredholmTame :
    ((ofProposition_3_39 (FB) (H39)).modelSEP (CV).Ψ).B.IsScFredholmSectionTame (FF) :=
  (memoir_theorem_1_11 (p1g2TF D) (p1g2LF D) (FB) (H39) (IV) (HD) (CV) (CR)).1

/-! ## 2. The summand of the smooth chart -/

/-- **The summand of `Ψ_sm` as a local strong bundle isomorphism** `W_Ψ̄|_{O_sm} ≅ O_sm × F₀`
(the inverse of the inclusion `StrongBundle.sigmaMkLocalIso`). -/
def p1oriL :
    StrongBundle.LocalIso ((ofProposition_3_39 (FB) (H39)).modelSEP (CV).Ψ).B (OB)
    (range (Sigma.mk (ULift.up P1GIdx.sm)))
    (univ : Set (p1SmUnif D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d).O) :=
  (StrongBundle.sigmaMkLocalIso (fun i => ((CV).Ψ i).1.B) (ULift.up P1GIdx.sm)
    (p1gbPt D .sm)).symm

theorem p1oriL_ϕ (z : (p1g2Psi D .sm).O) :
    (p1oriL D In h322 N hT).ϕ
      (⟨ULift.up .sm, z⟩ : ((ofProposition_3_39 (FB) (H39)).modelSEP (CV).Ψ).Obj) = z :=
  StrongBundle.sigmaMkLocalIso_g_mk (fun i => ((CV).Ψ i).1.B) (ULift.up P1GIdx.sm)
    (p1gbPt D .sm) z

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **`∂̄_J = Ψ ∘ s2F ∘ ϕ` on the summand of `Ψ_sm`.** -/
theorem p1ori_hfL :
    EqOn (FF) ((p1oriL D In h322 N hT).Ψ ∘ (OS) ∘ (p1oriL D In h322 N hT).ϕ)
      (range (Sigma.mk (ULift.up P1GIdx.sm))) := by
  rintro _ ⟨z, rfl⟩
  have e1 : (FF) (⟨ULift.up .sm, z⟩ : ((ofProposition_3_39 (FB) (H39)).modelSEP (CV).Ψ).Obj) =
      (⟨ULift.up .sm, (p1gbAllB N .sm).lift z (p1gbAllG N .sm z)⟩ :
        ((ofProposition_3_39 (FB) (H39)).modelSEP (CV).Ψ).W) := by
    rw [p1ori_F_eq D In h322 N hT k' δ']
    exact congrArg
      (fun w => (⟨ULift.up P1GIdx.sm, w⟩ : ((ofProposition_3_39 (FB) (H39)).modelSEP (CV).Ψ).W))
      (congrFun (p1ori_piece_eq D In h322 N hT k' δ' (ULift.up .sm)) z)
  refine e1.trans ?_
  exact congrArg (fun w => (p1oriL D In h322 N hT).Ψ ((OS) w)) (p1oriL_ϕ D In h322 N hT z).symm

/-- **`ev = ev_sm ∘ ϕ` on the summand of `Ψ_sm`.** -/
theorem p1ori_hev :
    ∀ y ∈ range (Sigma.mk (ULift.up P1GIdx.sm)),
      p1EvF (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (CV) y =
        p1SmEv D.hAs D.δs D.h0s D.hmonos D.rSm (((p1oriL D In h322 N hT)).ϕ y) := by
  rintro _ ⟨z, rfl⟩
  exact (ULift.ext _ _ (p1inp_ev_sm D In h322 N hT z)).trans
    (congrArg (p1SmEv D.hAs D.δs D.h0s D.hmonos D.rSm) (p1oriL_ϕ D In h322 N hT z)).symm

/-! ## 3. The orientation of the model -/

/-- **An orientation of the model functor agreeing with the smooth chart** (2021 Definitions
6.6.16 and 12.5.4): a map `x ↦ o_x ∈ Or_x^F` on the smooth points of `X_Ψ = Σ_i O_i` which is an
orientation of the section `F = ∂̄_J`, invariant under every morphism of `X_Ψ`, and which on the
summand of `Ψ_sm` is carried by `p1oriL` from an orientation `o_sm` of the section of `O_sm` with
`o_sm(p, 0) = p1OrMz p` for every `p ∈ Conf₃`. -/
def P1OriModel : Prop :=
  haveI := paracompactSpace_rn_prod ((ofProposition_3_39 (FB) (H39)).modelSEP (CV).Ψ).X.PObj
  haveI := paracompactSpace_rn_pullback ((ofProposition_3_39 (FB) (H39)).modelSEP (CV).Ψ).B
  ∃ o : ∀ x (hs : x ∈ ((ofProposition_3_39 (FB) (H39)).modelSEP (CV).Ψ).X.PObj.smoothSet),
      Orx (FF) (p1ori_fredholmTame D In h322 N hT k' δ').toIsScFredholmSection x hs,
    IsSectionOrientation (FF) (p1ori_fredholmTame D In h322 N hT k' δ').toIsScFredholmSection o ∧
    ((ofProposition_3_39 (FB) (H39)).modelSEP (CV).Ψ).E.IsOrInvariant
      (dbarFunctor_mem_fredholm (CR))
      (p1ori_bump D In h322 N hT).hasScPlusSectionsThrough o ∧
    ∃ osm : ∀ y (hy : y ∈ (p1SmUnif D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d).P.smoothSet),
        Orx (OS) (OT).toIsScFredholmSection y hy,
      (∀ p, osm (p1Mz D.hAs D.δs D.h0s D.hmonos D.rSm_pos p)
          (p1Mz_mem_smoothSet D.hAs D.δs D.h0s D.hmonos D.rSm_pos p) =
        p1OrMz D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d D.hδs D.rSm_le_reg p) ∧
      ∀ x (hx : x ∈ range (Sigma.mk (ULift.up P1GIdx.sm)))
          (hs : x ∈ ((ofProposition_3_39 (FB) (H39)).modelSEP (CV).Ψ).X.PObj.smoothSet),
        o x hs = (p1oriL D In h322 N hT).orxVia
          (p1ori_fredholmTame D In h322 N hT k' δ').toIsScFredholmSection
          (OT).toIsScFredholmSection (p1ori_hfL D In h322 N hT k' δ')
          (p1ori_bump D In h322 N hT).hasScPlusSectionsThrough (OBu).hasScPlusSectionsThrough
          hx hs (osm ((p1oriL D In h322 N hT).ϕ x)
            (((p1oriL D In h322 N hT).mem_smoothSet_iff hx).1 hs))

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **The orientation of `∂̄_J`** (2021 Definition 16.6.5, p. 739) from `P1OriModel`: the model
representative, the topology of `O_F` of Theorem 6.6.17 (`orientationRepOfSectionOrientation`). -/
def p1oriRep (hor : P1OriModel D In h322 N hT k' δ') :
    OrientationRep (dbarSection (p1g2TF D) (p1g2LF D) (FB) (H39) (IV) (HD) (CV) (CR)) :=
  orientationRepOfSectionOrientation
    (sectionRepOfFunctor (SS) rfl _ (dbarFunctor_mem_fredholm (CR)).1) rfl
    (dbarFunctor_mem_fredholm (CR)) (p1ori_isTame D In h322 N hT) (p1ori_bump D In h322 N hT)
    (p1ori_fredholmTame D In h322 N hT k' δ') hor.choose hor.choose_spec.1 hor.choose_spec.2.1

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **The representative of `p1oriRep` is the model one** (the input `ho` of Theorem 1.12). -/
theorem p1oriRep_a (hor : P1OriModel D In h322 N hT k' δ') :
    (p1oriRep D In h322 N hT k' δ' hor).a =
      sectionRepOfFunctor (SS) rfl _ (dbarFunctor_mem_fredholm (CR)).1 :=
  rfl

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **`p1oriRep` is carried from the smooth chart along `p1inpObj`** (the input `hcar` of
Theorem 1.12, `P1OrCarried`): at `obj y₀ = (sm, (χ̂⁻¹ ∘ y₀, 0))` the local strong bundle
isomorphism is `p1oriL`, and `o_{obj y₀}` is `o_sm(p₀, 0) = p1OrMz p₀` carried by it. -/
theorem p1ori_carried (hor : P1OriModel D In h322 N hT k' δ') :
    P1OrCarried D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d D.hδs D.rSm_le_reg (CR)
      (p1oriRep D In h322 N hT k' δ' hor) (p1inpObj D In h322 N hT) := by
  obtain ⟨-, -, osm, hosm, heq⟩ := hor.choose_spec
  intro hfF hsec oo hoo y₀ _
  have e : oo = hor.choose := eq_of_heq hoo
  subst e
  have hx : p1inpObj D In h322 N hT y₀ ∈ range (Sigma.mk (ULift.up P1GIdx.sm)) := ⟨_, rfl⟩
  refine ⟨_, _, p1oriL D In h322 N hT, p1ori_hfL D In h322 N hT k' δ', hx, osm,
    p1inpConf y₀, p1ori_hev D In h322 N hT, p1oriL_ϕ D In h322 N hT _, hosm _, fun hs => ?_⟩
  exact heq _ hx hs

end Model

/-! ## 4. A witness: the family with the smooth chart alone -/

section Nil

variable (D : P1GData2 0 0 0) (In : P1G2TransIn D)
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

/-- With no nodal chart the only chart is `Ψ_sm`. -/
theorem p1ori_idx_nil (a : ULift.{1} (P1GIdx 0 0 0)) : a = ULift.up P1GIdx.sm := by
  obtain ⟨i⟩ := a
  cases i with
  | sm => rfl
  | N s j => exact j.elim0
  | T j => exact j.elim0
  | C s j => exact j.elim0

/-- With no nodal chart the summand of `Ψ_sm` is the whole model. -/
theorem p1ori_mem_range_nil (x : ((ofProposition_3_39 (FB) (H39)).modelSEP (CV).Ψ).Obj) :
    x ∈ range (Sigma.mk (ULift.up P1GIdx.sm)) := by
  obtain ⟨⟨i⟩, z⟩ := x
  cases i with
  | sm => exact ⟨z, rfl⟩
  | N s j => exact j.elim0
  | T j => exact j.elim0
  | C s j => exact j.elim0

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **`P1OriModel` can be met**: on a family with no nodal chart, the orientation carried by
`p1oriL` from the orientation `o_sm` of `p1_sm_sectionOr_exists` is an orientation of the section
(`p1on_isContOrOn_pullOrx`), invariant since every morphism is a unit (`p1inp_mor_eq_unit`). -/
theorem p1oriModel_nil : P1OriModel D In h322 N hT k' δ' := by
  have hX := p1ori_isTame D In h322 N hT
  have hb := p1ori_bump D In h322 N hT
  have hft := p1ori_fredholmTame D In h322 N hT k' δ'
  have hfL := p1ori_hfL D In h322 N hT k' δ'
  obtain ⟨osm, hor, hmz⟩ := p1_sm_sectionOr_exists D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos
    D.rSm_le D.d D.hδs D.rSm_le_reg
  set o := (p1oriL D In h322 N hT).pullOrx hft.toIsScFredholmSection
    (p1Or_fredholmTame D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d D.hδs
      D.rSm_le_reg).toIsScFredholmSection hfL hb.hasScPlusSectionsThrough
    (p1Or_bump D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d).hasScPlusSectionsThrough osm
  have hcont := p1on_isContOrOn_pullOrx hX hb hft
    (p1Or_isTame D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d)
    (p1Or_bump D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d)
    (p1Or_fredholmTame D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d D.hδs
      D.rSm_le_reg) (p1oriL D In h322 N hT) hfL hor
  have hcont' : IsContOrOn (p1onL hX hb hft) univ o :=
    ⟨isOpen_univ, fun γ hγ _ => hcont.2 γ hγ fun _ _ => p1ori_mem_range_nil D In h322 N hT _⟩
  refine ⟨o, (p1on_isSectionOr_iff hX hb hft o).2 hcont', ?_, osm, fun p => hmz p _,
    fun x hx hs => ?_⟩
  · intro φ x x' hx hx' hs hs'
    have hφ := p1inp_mor_eq_unit D In h322 N hT φ
      ((p1ori_idx_nil _).trans (p1ori_idx_nil _).symm)
    have ht : ((ofProposition_3_39 (FB) (H39)).modelSEP (CV).Ψ).X.tgt φ =
        ((ofProposition_3_39 (FB) (H39)).modelSEP (CV).Ψ).X.src φ := by
      conv_lhs => rw [hφ]
      exact ((ofProposition_3_39 (FB) (H39)).modelSEP (CV).Ψ).X.tgt_unit _
    have hxx : x = x' := hx.symm.trans (ht.symm.trans hx')
    subst hxx
    rw [((ofProposition_3_39 (FB) (H39)).modelSEP (CV).Ψ).E.orMor_unit
      (dbarFunctor_mem_fredholm (CR)) hb.hasScPlusSectionsThrough
      (hφ.trans (congrArg _ hx)) hx hx' hs]
    rfl
  · exact dif_pos hx

end Nil

end GWMemoir
