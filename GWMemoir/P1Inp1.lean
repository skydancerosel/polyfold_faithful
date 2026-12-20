import GWMemoir.P1Glob2Fin
import GWMemoir.P1TSmTo2
import GWMemoir.P1NSmTo3
import GWMemoir.P1CornerEv

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`: the evaluation maps on the family `P1GData2`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9: the
evaluation maps `ev_i(S, j, M, D, u) = u(z_i)` are sc-smooth), for the families `P1GData2`.

The uniformizers of the polyfold construction of a family `D : P1GData2` are the charts
`Ψ_sm`, `N_{s,j}`, `T_j`, `C_{s,j}` (`t4gUC`), and on each of them `o ↦ ev(Ψ(o))` is sc-smooth:

* on `Ψ_sm`, the projection `(p, ξ) ↦ p` (`p1SmUnif_ev_isScSmoothMap`);
* on `N_{s,j}`, `(a, η) ↦ (M_c(ex(u₀(zᵢ), η(zᵢ))))ᵢ` (`p1nfObj_ev`, `p1nst_ev_isScSmooth`);
* on `T_j`, the values at the three marked points of the ghost (`p1tst_obj_ev`,
  `p1tst_ev_isScSmooth`);
* on `C_{s,j}`, `p1cEv` (`p1CornerUnif_ev_isScSmoothMap`).

## Main results

* **`p1inp_evaluation`**: the input `hev : Evaluation_ScSmooth …` of
  `memoir_theorem_1_12_p1_of_nodal` holds for every family `D`, transition inputs and Theorem 3.22;
* **`memoir_theorem_1_12_p1_inp1`**: `memoir_theorem_1_12_p1_fin` without the input `hev`.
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

/-! ## 1. The evaluation maps -/

section Ev

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

/-- **The evaluation maps are sc-smooth on the polyfold of the family `D`** (memoir p. 9; the
named `Evaluation_ScSmooth` for the label `p1gbLabel D`): every uniformizer is a chart
`Ψ_sm`, `N_{s,j}`, `T_j` or `C_{s,j}`, and on each `o ↦ ev(Ψ(o))` is sc-smooth into `(S²)³`. -/
theorem p1inp_evaluation :
    Evaluation_ScSmooth E2 S2 (p1g2_hasClassUniformizers D) (p1g2_theorem_3_13 D In)
      t4g_csClosed t4g_pointFinite h322 (p1g2_theorem_1_6_sc D _) (p1gbLabel D) := by
  rintro ⟨⟨Ψ, hΨ⟩, α, i, e, -⟩
  change Ψ = _ at e
  subst e
  cases i with
  | sm => exact p1SmUnif_ev_isScSmoothMap D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d
  | C s j =>
    exact p1CornerUnif_ev_isScSmoothMap D.CC D.hC1 D.hL isCutoff_stdCutoff (D.hRC s j)
      (D.hDC s j) (p1cdTau s)
  | N s j =>
    refine (p1nst_ev_isScSmooth D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
      isCutoff_stdCutoff s (D.cN s j) (D.hRN s j).pos).congr fun z _ => ?_
    exact congrArg ULift.up (funext fun k => (p1nfObj_ev s (D.hRN s j) z.down k).symm)
  | T j =>
    refine (p1tst_ev_isScSmooth D.CT D.hle isCutoff_stdCutoff (D.hΛo j) (D.hΛT j) (D.hκT j)
      (D.cT j) (D.hRT j).pos (D.hρT j)).congr fun z _ => ?_
    refine congrArg ULift.up (funext fun k => ?_)
    exact (p1tst_obj_ev (l := D.lT j) (κ := D.κT j + z.down.1.1.1) (c := D.cT j)
      (p1tuLam (D.hΛT j) (p1t1In z.down)) (D.hRT j)
      (p1toPt D.CT D.hle isCutoff_stdCutoff (p1tuPt (p1t1In z.down))
        (p1tuPt_lt (p1t1In z.down))) k).symm

end Ev

/-! ## 2. Theorem 1.12 without the input `hev` -/

section Final

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)
  (hσ : ∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e)
  (hmid : ∀ s j, D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0))
  (offNN : ∀ s j j', j < j' →
    P1gScLocOff (p1g2Psi D (.N s j)) (p1g2Psi D (.N s j')) (p1g2V D (.N s j)))
  (offNC : ∀ s j s' j',
    P1gScLocOff (p1g2Psi D (.N s j)) (p1g2Psi D (.C s' j')) (p1g2V D (.N s j)))
  (offTT : ∀ j j', j < j' →
    P1gScLocOff (p1g2Psi D (.T j)) (p1g2Psi D (.T j')) (p1g2V D (.T j)))
  (offTC : ∀ j s j', P1gScLocOff (p1g2Psi D (.T j)) (p1g2Psi D (.C s j')) (p1g2V D (.T j)))
  (offCC : ∀ s j s' j', P1g2CLt s j s' j' →
    P1gScLocOff (p1g2Psi D (.C s j)) (p1g2Psi D (.C s' j')) (p1g2V D (.C s j)))
  (smAt : ∀ i, i ≠ .sm → ∀ o : (p1g2Psi D i).O, o ∉ p1g2V D i → ∃ U : Set (p1g2Psi D i).O,
    IsOpen U ∧ o ∈ U ∧ T4gClosedAt (p1g2Psi D i) (p1g2Psi D .sm) U)
  (nodal : ∀ i i', P1gMeet2 i i' → ∀ o : (p1g2Psi D i).O, o ∉ p1g2V D i →
    ∃ U : Set (p1g2Psi D i).O, IsOpen U ∧ o ∈ U ∧
      T4gClosedOff (p1g2Psi D i) (p1g2Psi D i') (p1g2V D i') U)

local notation "IN" => p1g2fin_transIn D hσ offNN offNC offTT offTC offCC
local notation "H322" => p1g2_theorem_3_22 D (IN) (p1g2fin_proper D hmid smAt nodal)

variable
  (N : P1GBNodal D (p1g2fin_transIn D hσ offNN offNC offTT offTC offCC)
    (p1g2_theorem_3_22 D (p1g2fin_transIn D hσ offNN offNC offTT offTC offCC)
      (p1g2fin_proper D hmid smAt nodal)))
  (hT : P1GBTrans D (p1g2fin_transIn D hσ offNN offNC offTT offTC offCC)
    (p1g2_theorem_3_22 D (p1g2fin_transIn D hσ offNN offNC offTT offTC offCC)
      (p1g2fin_proper D hmid smAt nodal)) (p1gbAllB N) (p1gbAllG N))
  (k' : ℕ) (δ' : ℝ)

local notation "C0" => p1gbAll_chartCR N
local notation "FB" => p1gbFb D (IN) (H322) hT
local notation "H39" => p1gb_proposition_3_39 D (IN) (H322) hT
local notation "IV" => p1gbFibRep D (IN) (H322) hT (C0) k' δ'
local notation "HD" => p1gbFibRep_dbarInDom D (IN) (H322) hT (C0) k' δ'
local notation "CV" => p1gbCover D (IN) (H322) hT
local notation "CR" => p1gb_crProps D (IN) (H322) hT (C0) k' δ'
local notation "EV" => p1inp_evaluation D (IN) (H322)

/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`, with the value `1`** (p. 9):
`memoir_theorem_1_12_p1_fin` with the evaluation maps sc-smooth by `p1inp_evaluation`, so that
the input `hev` is no longer an input.  The remaining inputs besides the transitions, `nodal`,
`P1GBNodal` and `P1GBTrans` are `hcs`, `o`, `ho`, `htr`, `hgp`, `obj`, `ha`, `hb`, `hcar`. -/
theorem memoir_theorem_1_12_p1_inp1 (τD : P1DiscData)
    (hcs : GromovCompactness (p1g2TF D) (p1g2LF D) (FB) (H39) (IV) (HD) (CV) (CR))
    (o : OrientationRep (dbarSection (p1g2TF D) (p1g2LF D) (FB) (H39) (IV) (HD) (CV) (CR)))
    (ho : o.a = sectionRepOfFunctor (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)) rfl _
      (dbarFunctor_mem_fredholm (CR)).1)
    (htr : IsTransversal (A := (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).A)
      (dbarFunctor (FB) (H39) (IV) (HD) (CV))
      (zeroMultisection (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).A))
    (hgp : IsInGeneralPosition (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).A
      (dbarFunctor (FB) (H39) (IV) (HD) (CV))
      (zeroMultisection (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).A))
    (obj : (Fin 3 → E2) → (gwStructure (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).A.Obj)
    (ha : P1SmFamily (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (IV) (HD) (CV) (EV) obj)
    (hb : P1SolCover (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (IV) (HD) (CV) obj)
    (hcar : P1OrCarried D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d D.hδs
      D.rSm_le_reg (CR) o obj) :
    (gwBundle (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).polyfold.boundary = ∅ ∧
    P1Value (CR) o (gwEv (EV) (CV)) τD 1 ∧ (1 : ℝ) ≠ 0 :=
  memoir_theorem_1_12_p1_fin D hσ hmid offNN offNC offTT offTC offCC smAt nodal N hT k' δ' τD
    hcs o ho (EV) htr hgp obj ha hb hcar

end Final

end GWMemoir
