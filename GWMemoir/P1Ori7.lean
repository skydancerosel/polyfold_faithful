import GWMemoir.P1Ori2
import GWMemoir.P1Ori6

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`: the summands of the model and orientations
over the nodal charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for the
polyfold of a family `D : P1GData2` with `P1GBNodal` and `P1GBTrans`; read through the 2021 book,
Definitions 6.6.16 (p. 225), 12.5.4 (p. 594) and Remark 18.1.2 (a).

The model is `X_Ψ = Σ_i O_i` with the section `F = ∂̄_J = Σ_i F_i`, `F_i` the piece on `O_i`
(`dbarPiece`).

* `p1ori7L i`: the inclusion of the summand `O_i` read backwards, a local strong bundle
  isomorphism `W_Ψ̄|_{O_i} ≅ K_i` (`StrongBundle.sigmaMkLocalIso`), with `F = Ψ ∘ F_i ∘ ϕ` on the
  summand (`p1ori7_hfL`).
* `p1ori7_pieceTame`: every piece `F_i` is a tame sc-Fredholm section (from Theorem 1.11 on the
  model, `StrongBundle.isScFredholmSectionTame_sigma_iff`).
* **`p1ori7_chartOr`**: on every nodal chart (`N_{s,j}`, `T_j` with `Λ_j` star-shaped about `κ_j`,
  `C_{s,j}`) the chart is tame with bump functions and `F_i` has an orientation in the sense of
  Definition 6.6.16 (the contraction of the chart, `p1on_N_exists_sectionOr`,
  `p1on_T_exists_sectionOr`, `p1on_C_exists_sectionOr`).
* **`p1ori7_exists_contOr`**: on the model, for every summand `O_i` a continuous orientation of
  `F` over `O_i` (on `O_sm` the one carried from an orientation `o_sm` of the smooth chart with
  `o_sm(p, 0) = p1OrMz p`; on a nodal chart the one carried from `p1ori7_chartOr`).
* `p1ori7Glue`, **`p1ori7_isContOrOn_glue`**: a family of continuous orientations over the
  summands is one continuous orientation over `X_Ψ` (locality, `isContOrOn_of_local_or`).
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
local notation "FP" => dbarPiece (FB) (H39) (IV) (HD) (CV)
local notation "LM" => p1onL (p1ori_isTame D In h322 N hT) (p1ori_bump D In h322 N hT)
  (p1ori_fredholmTame D In h322 N hT k' δ')

/-- **The summand `O_i` as a local strong bundle isomorphism** `W_Ψ̄|_{O_i} ≅ K_i` (the inverse
of the inclusion `StrongBundle.sigmaMkLocalIso`). -/
def p1ori7L (i : (CV).ι) :
    StrongBundle.LocalIso (MX).B ((CV).Ψ i).1.B (range (Sigma.mk i)) univ :=
  (StrongBundle.sigmaMkLocalIso (fun i => ((CV).Ψ i).1.B) i (p1gbPt D i.down)).symm

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **`F = Ψ ∘ F_i ∘ ϕ` on the summand `O_i`.** -/
theorem p1ori7_hfL (i : (CV).ι) :
    EqOn (FF) ((p1ori7L D In h322 N hT i).Ψ ∘ (FP) i ∘ (p1ori7L D In h322 N hT i).ϕ)
      (range (Sigma.mk i)) := by
  rw [p1ori_F_eq D In h322 N hT k' δ']
  exact StrongBundle.eqOn_sigmaSection (fun i => ((CV).Ψ i).1.B) _ i _

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **Every piece `F_i` is a tame sc-Fredholm section** (Theorem 1.11 on the model). -/
theorem p1ori7_pieceTame (i : (CV).ι) : ((CV).Ψ i).1.B.IsScFredholmSectionTame ((FP) i) := by
  have h := p1ori_fredholmTame D In h322 N hT k' δ'
  change (StrongBundle.sigma fun i => ((CV).Ψ i).1.B).IsScFredholmSectionTame (FF) at h
  rw [p1ori_F_eq D In h322 N hT k' δ'] at h
  exact (StrongBundle.isScFredholmSectionTame_sigma_iff (fun i => ((CV).Ψ i).1.B) _).1 h i

/-- **A nodal chart carries an orientation of its piece**: the chart `O_i` is tame with bump
functions, and `F_i` has an orientation in the sense of Definition 6.6.16. -/
def P1Ori7ChartOr (i : (CV).ι) : Prop :=
  ((CV).Ψ i).1.base.P.IsTame ∧ ((CV).Ψ i).1.base.P.AdmitsBumpFunctions ∧
    ∃ o : ∀ y (hy : y ∈ ((CV).Ψ i).1.base.P.smoothSet),
        Orx ((FP) i) (p1ori7_pieceTame D In h322 N hT k' δ' i).toIsScFredholmSection y hy,
      P1onIsSectionOr (p1ori7_pieceTame D In h322 N hT k' δ' i) o

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **`P1Ori7ChartOr` on `N_{s,j}`** (the contraction of `N_s`, `p1on_N_contr`). -/
theorem p1ori7_chartOr_N (s : Fin 3) (j : Fin nN) :
    P1Ori7ChartOr D In h322 N hT k' δ' (ULift.up (.N s j)) := by
  have hX : ((CV).Ψ (ULift.up (.N s j))).1.base.P.IsTame :=
    p1on_retract_isTame (p1n_isScRetract D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG
    D.hσ D.CT.hδ0 isCutoff_stdCutoff (D.rN s j)) (p1NO0 D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN
    D.hG D.hσ D.CT.hδ0 isCutoff_stdCutoff (D.hRN s j).pos)
    (quadDominated_p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN)
  have hb : ((CV).Ψ (ULift.up (.N s j))).1.base.P.AdmitsBumpFunctions :=
    p1on_retract_bump (p1n_isScRetract D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG
    D.hσ D.CT.hδ0 isCutoff_stdCutoff (D.rN s j)) (p1NO0 D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN
    D.hG D.hσ D.CT.hδ0 isCutoff_stdCutoff (D.hRN s j).pos)
    (quadDominated_p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN)
  have K : P1onContr ((CV).Ψ (ULift.up (.N s j))).1.base.P :=
    p1on_N_contr D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0 isCutoff_stdCutoff
      (D.hRN s j).pos
  have hf := p1ori7_pieceTame D In h322 N hT k' δ' (ULift.up (.N s j))
  obtain ⟨a, -, -, -⟩ := p1on_twoPointed hb hf _ (((CV).Ψ _).1.base.P.smoothVal_mem K.x₀)
  obtain ⟨o, ho, -⟩ := p1on_exists_sectionOr hX hb hf K a
  exact ⟨hX, hb, o, ho⟩

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **`P1Ori7ChartOr` on `T_j`** for `Λ_j` star-shaped about `κ_j` (the contraction of the cut
chart, `p1on_scale_T`). -/
theorem p1ori7_chartOr_T (j : Fin nT) (hst : StarConvex ℝ (D.κT j) (D.ΛT j)) :
    P1Ori7ChartOr D In h322 N hT k' δ' (ULift.up (.T j)) := by
  have hX : ((CV).Ψ (ULift.up (.T j))).1.base.P.IsTame :=
    p1on_retract_isTame (p1t1_isScRetract D.CT isCutoff_stdCutoff (D.hΛo j) (D.κT j)
    (D.rT j) (D.ρT j)) (p1t1O0 D.CT isCutoff_stdCutoff (D.hκT j) (D.hRT j).pos (D.hρT j))
    (quadDominated_ntEuSc D.CT)
  have hb : ((CV).Ψ (ULift.up (.T j))).1.base.P.AdmitsBumpFunctions :=
    p1on_retract_bump (p1t1_isScRetract D.CT isCutoff_stdCutoff (D.hΛo j) (D.κT j)
    (D.rT j) (D.ρT j)) (p1t1O0 D.CT isCutoff_stdCutoff (D.hκT j) (D.hRT j).pos (D.hρT j))
    (quadDominated_ntEuSc D.CT)
  have K : P1onContr ((CV).Ψ (ULift.up (.T j))).1.base.P :=
    p1onContr (p1t1_isScRetract D.CT isCutoff_stdCutoff (D.hΛo j) (D.κT j) (D.rT j) (D.ρT j))
      (p1t1O0 D.CT isCutoff_stdCutoff (D.hκT j) (D.hRT j).pos (D.hρT j))
      (p1on_scale_T isCutoff_stdCutoff D.CT hst (D.rT j) (D.ρT j)) rfl
  have hf := p1ori7_pieceTame D In h322 N hT k' δ' (ULift.up (.T j))
  obtain ⟨a, -, -, -⟩ := p1on_twoPointed hb hf _ (((CV).Ψ _).1.base.P.smoothVal_mem K.x₀)
  obtain ⟨o, ho, -⟩ := p1on_exists_sectionOr hX hb hf K a
  exact ⟨hX, hb, o, ho⟩

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **`P1Ori7ChartOr` on `C_{s,j}`** (the contraction of the corner chart,
`p1on_scale_corner`). -/
theorem p1ori7_chartOr_C (s : Fin 3) (j : Fin nC) :
    P1Ori7ChartOr D In h322 N hT k' δ' (ULift.up (.C s j)) := by
  have hX : ((CV).Ψ (ULift.up (.C s j))).1.base.P.IsTame :=
    p1on_retract_isTame (p1cu_isScRetract D.CC isCutoff_stdCutoff (D.rC s j))
    (p1cuO0 D.CC isCutoff_stdCutoff (D.hRC s j).pos) (quadDominated_ntEuSc D.CC)
  have hb : ((CV).Ψ (ULift.up (.C s j))).1.base.P.AdmitsBumpFunctions :=
    p1on_retract_bump (p1cu_isScRetract D.CC isCutoff_stdCutoff (D.rC s j))
    (p1cuO0 D.CC isCutoff_stdCutoff (D.hRC s j).pos) (quadDominated_ntEuSc D.CC)
  have K : P1onContr ((CV).Ψ (ULift.up (.C s j))).1.base.P :=
    p1onContr (p1cu_isScRetract D.CC isCutoff_stdCutoff (D.rC s j))
      (p1cuO0 D.CC isCutoff_stdCutoff (D.hRC s j).pos)
      (p1on_scale_corner isCutoff_stdCutoff D.CC (D.rC s j)) rfl
  have hf := p1ori7_pieceTame D In h322 N hT k' δ' (ULift.up (.C s j))
  obtain ⟨a, -, -, -⟩ := p1on_twoPointed hb hf _ (((CV).Ψ _).1.base.P.smoothVal_mem K.x₀)
  obtain ⟨o, ho, -⟩ := p1on_exists_sectionOr hX hb hf K a
  exact ⟨hX, hb, o, ho⟩

/-- **`P1Ori7ChartOr` on every nodal chart**, for `Λ_j` star-shaped about `κ_j`. -/
theorem p1ori7_chartOr (hst : ∀ j, StarConvex ℝ (D.κT j) (D.ΛT j)) (i : (CV).ι)
    (hi : i ≠ ULift.up .sm) : P1Ori7ChartOr D In h322 N hT k' δ' i := by
  obtain ⟨i⟩ := i
  cases i with
  | sm => exact (hi rfl).elim
  | N s j => exact p1ori7_chartOr_N D In h322 N hT k' δ' s j
  | T j => exact p1ori7_chartOr_T D In h322 N hT k' δ' j (hst j)
  | C s j => exact p1ori7_chartOr_C D In h322 N hT k' δ' s j

/-! ## Continuous orientations over the summands -/

/-- An orientation datum of `F = ∂̄_J` on the model: `x ↦ o_x ∈ Or_x^F` on the smooth points. -/
abbrev P1Ori7Or : Type _ :=
  ∀ x (hs : x ∈ (MX).X.PObj.smoothSet),
    Orx (FF) (p1ori_fredholmTame D In h322 N hT k' δ').toIsScFredholmSection x hs

/-- **A continuous orientation of `F` over a nodal summand**: the one carried by `p1ori7L` from
the orientation of `P1Ori7ChartOr` (the last sentence of Theorem 12.5.3). -/
theorem p1ori7_contOr_nodal (i : (CV).ι) (hi : P1Ori7ChartOr D In h322 N hT k' δ' i) :
    ∃ O : P1Ori7Or D In h322 N hT k' δ', IsContOrOn (LM) (range (Sigma.mk i)) O := by
  obtain ⟨hX', hb', o', ho'⟩ := hi
  exact ⟨_, p1on_isContOrOn_pullOrx (p1ori_isTame D In h322 N hT) (p1ori_bump D In h322 N hT)
    (p1ori_fredholmTame D In h322 N hT k' δ') hX' hb' (p1ori7_pieceTame D In h322 N hT k' δ' i)
    (p1ori7L D In h322 N hT i) (p1ori7_hfL D In h322 N hT k' δ' i) ho'⟩

/-- **The continuous orientation of `F` over the summand of `Ψ_sm`** carried by `p1oriL` from an
orientation `o_sm` of the smooth chart. -/
theorem p1ori7_contOr_sm
    {osm : ∀ y (hy : y ∈ (p1SmUnif D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d).P.smoothSet),
      Orx (p1OrSec D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d)
        (p1Or_fredholmTame D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d D.hδs
          D.rSm_le_reg).toIsScFredholmSection y hy}
    (hor : P1SmIsSectionOr D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d D.hδs
      D.rSm_le_reg osm) :
    IsContOrOn (LM) (range (Sigma.mk (ULift.up P1GIdx.sm)))
      ((p1oriL D In h322 N hT).pullOrx
        (p1ori_fredholmTame D In h322 N hT k' δ').toIsScFredholmSection
        (p1Or_fredholmTame D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d D.hδs
          D.rSm_le_reg).toIsScFredholmSection (p1ori_hfL D In h322 N hT k' δ')
        (p1ori_bump D In h322 N hT).hasScPlusSectionsThrough
        (p1Or_bump D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d).hasScPlusSectionsThrough
        osm) :=
  p1on_isContOrOn_pullOrx (p1ori_isTame D In h322 N hT) (p1ori_bump D In h322 N hT)
    (p1ori_fredholmTame D In h322 N hT k' δ')
    (p1Or_isTame D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d)
    (p1Or_bump D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d)
    (p1Or_fredholmTame D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d D.hδs
      D.rSm_le_reg) (p1oriL D In h322 N hT) (p1ori_hfL D In h322 N hT k' δ') hor

/-- **One orientation from a family over the summands**: `o_x = O_i(x)` for `x ∈ O_i`. -/
def p1ori7Glue (O : (CV).ι → P1Ori7Or D In h322 N hT k' δ') : P1Ori7Or D In h322 N hT k' δ' :=
  fun x hs => O x.1 x hs

/-- **A family of continuous orientations over the summands is a continuous orientation over
`X_Ψ`** (the summands are open, `isContOrOn_of_local_or`). -/
theorem p1ori7_isContOrOn_glue (O : (CV).ι → P1Ori7Or D In h322 N hT k' δ')
    (hO : ∀ i, IsContOrOn (LM) (range (Sigma.mk i)) (O i)) :
    IsContOrOn (LM) univ (p1ori7Glue D In h322 N hT k' δ' O) :=
  isContOrOn_of_local_or isOpen_univ fun x _ _ => ⟨range (Sigma.mk x.1), ⟨x.2, rfl⟩,
    (hO x.1).congr_or fun y hy hs => by
      obtain ⟨z, rfl⟩ := hy
      rfl⟩

end Model

end GWMemoir
