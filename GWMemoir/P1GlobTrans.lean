import GWMemoir.P1GlobData

/-!
# The transitions of the global model of `Z̄_{0,3}(ℙ¹, [ℙ¹])` and its polyfold structure

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17, Theorem 3.13
(p. 70), Theorem 3.22 and Theorem 1.6 (p. 7), for the family of charts `P1GData`
(`GWMemoir.P1GlobData`): Theorem 3.13 for the family is the local transition property of every
pair of charts (`t4g_theorem_3_13`).

## The pairs of charts

For `i ≠ i'` the local transition property `T4gLocalTrans (Ψ_i) (Ψ_i')` holds:

| pair | source |
|---|---|
| `N_{s,j}` and `Ψ_sm` | proved: `p1nst_scLoc` (`P1NSmScLoc`), with `P1OpenCores` |
| `T_j` and `Ψ_sm` | `p1tst_localTrans_of_inv` from the input `P1TSmInvLoc` |
| `C_{s,j}` and `Ψ_sm` | `p1cst_localTrans_of_fwd_inv` from the inputs: openness of the overlap, `P1CSmFwdLoc`, `P1CSmInvLoc` |
| `N_{s,j}`, `N_{s',j'}`, `s ≠ s'` | empty: `p1crs_N_N2_localTrans` (`P1crsFarV`) |
| `N_{s,j}`, `T_{j'}` | empty: `p1crs_N_T_localTrans` (`P1crsFarV`, `P1crsGhostFar`) |
| `N_{s,j}`, `C_{s',j'}`, `s' ≠ p1NMain s` | empty: `p1crs_N_C_localTrans` (`P1crsFarV`) |
| `C_{s,j}`, `C_{s',j'}`, `s ≠ s'` | empty: `p1crs_C_C_localTrans` (`P1crsFar`) |
| `N_{s,j}`, `N_{s,j'}`, `j < j'` | through `Ψ_sm` (`p1g_localTrans_pair_of_off`) and the input `P1gScLocOff` off the overlap with `Ψ_sm` (the form of `P1NNScLocNear`) |
| `N_{s,j}`, `C_{p1NMain s, j'}` | the same, input `P1gScLocOff` |
| `T_j`, `T_{j'}`, `j < j'` | the same, input `P1gScLocOff` |
| `T_j`, `C_{s,j'}` | the same, input `P1gScLocOff` |
| `C_{s,j}`, `C_{s,j'}`, `j < j'` | the same, input `P1gScLocOff` |

Over the overlap with the smooth chart the transition of two nodal charts is the composition of
their chart maps into `Ψ_sm`; the input `P1gScLocOff Ψ_i Ψ_i' V_i` asks the local form only at
the points of the overlap of `Ψ_i` and `Ψ_i'` whose objects are not isomorphic to objects of the
smooth chart (in particular at all points over the nodal strata).

## Main results

* `P1GTransIn D`: the named inputs above;
* `p1g_chartTo`: the chart map of every nodal chart into `Ψ_sm` on its overlap;
* **`p1g_hL`**: the local transition property of every pair `i ≠ i'`;
* **`p1g_theorem_3_13`**, `p1gTD`, `p1gGCT`, `p1gSZ`, `p1gTF`, `p1gLF`;
* **`memoir_polyfold_structure_p1_glob`**: with Theorem 3.22 for the resulting transition data
  (equivalently: `Z` is `T₃`, `p1g_theorem_3_22_iff`), `Z` is metrizable, with (ZHOU), effective,
  with its polyfold class;
* witnesses (`GWMemoir.P1GlobFinal`): `p1g_transIn_nil` (the inputs hold for the family of the
  smooth chart alone), and the forms of the inputs at a chart with itself (`p1tst_invLoc_self`,
  `p1cst_fwd_inv_self`, `p1g_scLocOff_self`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Trans

variable {nN nT nC : ℕ} (D : P1GData nN nT nC)

/-- The inclusion of the image of a chart into the union. -/
abbrev p1gSub (i : P1GIdx nN nT nC) : p1gOb D i ⊆ ⋃ i, p1gOb D i := subset_iUnion (p1gOb D) i

instance p1gPsi_subsingleton (i : P1GIdx nN nT nC) : Subsingleton (p1gPsi D i).G := p1g_hG D i

instance p1gPsi_nonempty : ∀ i : P1GIdx nN nT nC, Nonempty (p1gPsi D i).O
  | .sm => ⟨(p1Std, ULift.up ⟨0, Metric.mem_ball_self D.rSm_pos⟩)⟩
  | .N s j => ⟨ULift.up (p1NO0 D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
      isCutoff_stdCutoff (D.hRN s j).pos)⟩
  | .T j => ⟨ULift.up (p1t1O0 D.CT isCutoff_stdCutoff (D.hκT j) (D.hRT j).pos (D.hρT j))⟩
  | .C s j => ⟨ULift.up (p1cuO0 D.CC isCutoff_stdCutoff (D.hRC s j).pos)⟩

/-- The overlap of a chart with the smooth chart. -/
abbrev p1gV (i : P1GIdx nN nT nC) : Set (p1gPsi D i).O := p1nstV (p1gPsi D i) (p1gPsi D .sm)

/-- **The named transition inputs.**

* `tsm j`: the inverse local form of the chart map `T_j → Ψ_sm` (`P1TSmInvLoc`);
* `csmOpen s j`, `csmFwd s j`, `csmInv s j`: the openness of the overlap of `C_{s,j}` with
  `Ψ_sm` and the forward and inverse local forms of the chart map (`P1CSmFwdLoc`,
  `P1CSmInvLoc`);
* `offNN`, `offNC`, `offTT`, `offTC`, `offCC`: the local form of the transition off the overlap
  with the smooth chart (`P1gScLocOff`) for the pairs `(N_{s,j}, N_{s,j'})`, `j < j'`,
  `(N_{s,j}, C_{p1NMain s, j'})`, `(T_j, T_{j'})`, `j < j'`, `(T_j, C_{s,j'})` and
  `(C_{s,j}, C_{s,j'})`, `j < j'`. -/
structure P1GTransIn : Prop where
  tsm : ∀ j, P1TSmInvLoc D.CT D.hle isCutoff_stdCutoff (D.hΛT j) (D.hRT j) (D.hST j) D.hE D.hT1
    (D.hΛo j) (D.hκT j) (D.hρT j) (p1gSub D (.T j)) D.rSm_pos D.rSm_le (p1gSub D .sm)
    (haut := p1g_haut D)
  csmOpen : ∀ s j, IsOpen (p1gV D (.C s j))
  csmFwd : ∀ s j, P1CSmFwdLoc D.CC D.hC1 D.hL isCutoff_stdCutoff (D.hRC s j) (D.hDC s j)
    (p1cdTau s) (p1gSub D (.C s j)) D.rSm_pos D.rSm_le (p1gSub D .sm) (haut := p1g_haut D)
  csmInv : ∀ s j, P1CSmInvLoc D.CC D.hC1 D.hL isCutoff_stdCutoff (D.hRC s j) (D.hDC s j)
    (p1cdTau s) (p1gSub D (.C s j)) D.rSm_pos D.rSm_le (p1gSub D .sm) (haut := p1g_haut D)
  offNN : ∀ s j j', j < j' →
    P1gScLocOff (p1gPsi D (.N s j)) (p1gPsi D (.N s j')) (p1gV D (.N s j))
  offNC : ∀ s j j',
    P1gScLocOff (p1gPsi D (.N s j)) (p1gPsi D (.C (p1NMain s) j')) (p1gV D (.N s j))
  offTT : ∀ j j', j < j' → P1gScLocOff (p1gPsi D (.T j)) (p1gPsi D (.T j')) (p1gV D (.T j))
  offTC : ∀ j s j', P1gScLocOff (p1gPsi D (.T j)) (p1gPsi D (.C s j')) (p1gV D (.T j))
  offCC : ∀ s j j', j < j' →
    P1gScLocOff (p1gPsi D (.C s j)) (p1gPsi D (.C s j')) (p1gV D (.C s j))

/-- A chart map of `Ψ_i` into the smooth chart on its overlap. -/
def P1gChartTo (i : P1GIdx nN nT nC) : Prop :=
  ∃ g, T4gChartTo (p1gPsi D i) (p1gPsi D .sm) (p1gV D i) (p1nstTau (p1gPsi D i) (p1gPsi D .sm)) g

/-- **The chart map of `N_{s,j}` into the smooth chart** (`p1nst_scLoc`, no input). -/
theorem p1g_chartTo_N (s : Fin 3) (j : Fin nN) : P1gChartTo D (.N s j) :=
  p1nst_chartTo (hG := D.hG) (hσ := D.hσ) (hδ0 := D.CT.hδ0) (hβ := isCutoff_stdCutoff)
    (haut := p1g_haut D) s (D.hRN s j) (D.hSN s j) D.h1 (p1gSub D (.N s j)) D.rSm_pos D.rSm_le
    (p1gSub D .sm)
    (p1nst_scLoc (hG := D.hG) (hσ := D.hσ) (hδ0 := D.CT.hδ0) (hβ := isCutoff_stdCutoff)
      (haut := p1g_haut D) s (D.hRN s j) (D.hSN s j) D.h1 (p1gSub D (.N s j)) D.rSm_pos
      D.rSm_le (p1gSub D .sm) D.rSm_le_nsi D.hcov)

/-- **The chart map of `T_j` into the smooth chart** from `P1TSmInvLoc`. -/
theorem p1g_chartTo_T (In : P1GTransIn D) (j : Fin nT) : P1gChartTo D (.T j) :=
  (p1tst_localTrans_of_inv (hT := p1gSub D (.T j)) (haut := p1g_haut D) D.rSm_pos D.rSm_le
    (p1gSub D .sm) (In.tsm j)).1

/-- **The chart map of `C_{s,j}` into the smooth chart** from the corner inputs. -/
theorem p1g_chartTo_C (In : P1GTransIn D) (s : Fin 3) (j : Fin nC) : P1gChartTo D (.C s j) :=
  (p1cst_localTrans_of_fwd_inv (hC := p1gSub D (.C s j)) (haut := p1g_haut D) D.rSm_pos D.rSm_le
    (p1gSub D .sm) (In.csmOpen s j) (In.csmFwd s j) (In.csmInv s j)).1

/-- **The chart map of every chart other than `Ψ_sm` into the smooth chart.** -/
theorem p1g_chartTo (In : P1GTransIn D) : ∀ i, i ≠ .sm → P1gChartTo D i
  | .sm, h => absurd rfl h
  | .N s j, _ => p1g_chartTo_N D s j
  | .T j, _ => p1g_chartTo_T D In j
  | .C s j, _ => p1g_chartTo_C D In s j

/-- Both orders of a pair through the smooth chart and one local form off it. -/
theorem p1g_pair_of_off {i i' : P1GIdx nN nT nC} (h : P1gChartTo D i) (h' : P1gChartTo D i')
    (H : P1gScLocOff (p1gPsi D i) (p1gPsi D i') (p1gV D i)) :
    T4gLocalTrans (p1gOb D) (p1g_haut D) (p1gPsi D i) (p1gPsi D i') ∧
      T4gLocalTrans (p1gOb D) (p1g_haut D) (p1gPsi D i') (p1gPsi D i) := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨g', hg'⟩ := h'
  exact p1g_localTrans_pair_of_off hg hg' H

/-- `(N_{s,j}, N_{s',j'})`, `s ≠ s'`: no isomorphic objects. -/
theorem p1g_NN_ne {s s' : Fin 3} (hss : s ≠ s') (j j' : Fin nN) :
    T4gLocalTrans (p1gOb D) (p1g_haut D) (p1gPsi D (.N s j)) (p1gPsi D (.N s' j')) :=
  (p1crs_N_N2_localTrans (hA := D.hA) (δ := D.CT.δ) (h0 := D.CT.h0) (hmono := D.CT.hmono)
    (hD := D.hDN) (hG := D.hG) (hσ := D.hσ) (hδ0 := D.CT.hδ0) (hβ := isCutoff_stdCutoff)
    (hβ' := isCutoff_stdCutoff) (h := D.hRN s j) (h' := D.hRN s' j') (hF := D.hFNN s s' j j' hss)
    (h1 := D.h1) (hS := D.hSN s j) (hS' := D.hSN s' j') hss (haut := p1g_haut D)
    (p1gSub D (.N s j)) (p1gSub D (.N s' j'))).1

/-- `(N_{s,j}, T_{j'})` and `(T_{j'}, N_{s,j})`: no isomorphic objects. -/
theorem p1g_NT (s : Fin 3) (j : Fin nN) (j' : Fin nT) :
    T4gLocalTrans (p1gOb D) (p1g_haut D) (p1gPsi D (.N s j)) (p1gPsi D (.T j')) ∧
      T4gLocalTrans (p1gOb D) (p1g_haut D) (p1gPsi D (.T j')) (p1gPsi D (.N s j)) :=
  p1crs_N_T_localTrans (C := D.CT) (hle := D.hle) (hβ' := isCutoff_stdCutoff) (hΛ := D.hΛT j')
    (hΛK := D.hΛK j') (hR' := D.hRT j') (hS' := D.hST j') (hE := D.hE) (hT1 := D.hT1)
    (hΛo := D.hΛo j') (hκ := D.hκT j') (hρ := D.hρT j') (hA := D.hA) (hD := D.hDN) (hG := D.hG)
    (hσ := D.hσ) (hδ0 := D.CT.hδ0) (hβ := isCutoff_stdCutoff) (h1 := D.h1) (s := s)
    (h := D.hRN s j) (hS := D.hSN s j) (hF := D.hFNT s j j') (haut := p1g_haut D)
    (p1gSub D (.N s j)) (p1gSub D (.T j'))

/-- `(N_{s,j}, C_{s',j'})` and `(C_{s',j'}, N_{s,j})`, `s' ≠ p1NMain s`: no isomorphic
objects. -/
theorem p1g_NC_ne {s s' : Fin 3} (hm : p1NMain s ≠ s') (j : Fin nN) (j' : Fin nC) :
    T4gLocalTrans (p1gOb D) (p1g_haut D) (p1gPsi D (.N s j)) (p1gPsi D (.C s' j')) ∧
      T4gLocalTrans (p1gOb D) (p1g_haut D) (p1gPsi D (.C s' j')) (p1gPsi D (.N s j)) :=
  p1crs_N_C_localTrans (C := D.CC) (hβ' := isCutoff_stdCutoff) (hR := D.hRC s' j')
    (hDC := D.hDC s' j') (hA := D.hA) (hD := D.hDN) (hG := D.hG) (hσ := D.hσ)
    (hδ0 := D.CT.hδ0) (hβ := isCutoff_stdCutoff) (s := s) (h := D.hRN s j)
    (hF := D.hFNC s j s' j' hm) (hC1 := D.hC1) (hL := D.hL) (h1 := D.h1) (hS := D.hSN s j) hm
    (haut := p1g_haut D) (p1gSub D (.N s j)) (p1gSub D (.C s' j'))

/-- `(C_{s,j}, C_{s',j'})`, `s ≠ s'`: no isomorphic objects. -/
theorem p1g_CC_ne {s s' : Fin 3} (hss : s ≠ s') (j j' : Fin nC) :
    T4gLocalTrans (p1gOb D) (p1g_haut D) (p1gPsi D (.C s j)) (p1gPsi D (.C s' j')) :=
  (p1crs_C_C_localTrans (C := D.CC) (h1 := D.hC1) (hL := D.hL) (hR := D.hRC s j)
    (hR' := D.hRC s' j') (hD := D.hDC s j) (hD' := D.hDC s' j') (hβ := isCutoff_stdCutoff)
    (hβ' := isCutoff_stdCutoff) (hF := D.hFCC s s' j j' hss) hss (haut := p1g_haut D)
    (p1gSub D (.C s j)) (p1gSub D (.C s' j'))).1

/-- Two charts of one kind, `j ≠ j'`, from the input on the pair in increasing order. -/
theorem p1g_same_of_lt {n : ℕ} (f : Fin n → P1GIdx nN nT nC) (hc : ∀ j, P1gChartTo D (f j))
    (H : ∀ j j', j < j' → P1gScLocOff (p1gPsi D (f j)) (p1gPsi D (f j')) (p1gV D (f j)))
    {j j' : Fin n} (hjj : j ≠ j') :
    T4gLocalTrans (p1gOb D) (p1g_haut D) (p1gPsi D (f j)) (p1gPsi D (f j')) := by
  rcases lt_or_gt_of_ne hjj with h | h
  · exact (p1g_pair_of_off D (hc j) (hc j') (H j j' h)).1
  · exact (p1g_pair_of_off D (hc j') (hc j) (H j' j h)).2

variable {D} in
/-- **The local transition property of every pair of distinct charts** (the input `hL` of
Theorem 3.13), from the named inputs. -/
theorem p1g_hL (In : P1GTransIn D) :
    ∀ i i', i ≠ i' → T4gLocalTrans (p1gOb D) (p1g_haut D) (p1gPsi D i) (p1gPsi D i') := by
  have hc := p1g_chartTo D In
  have hsm : ∀ i, i ≠ .sm →
      T4gLocalTrans (p1gOb D) (p1g_haut D) (p1gPsi D i) (p1gPsi D .sm) ∧
        T4gLocalTrans (p1gOb D) (p1g_haut D) (p1gPsi D .sm) (p1gPsi D i) := fun i hi => by
    obtain ⟨g, hg⟩ := hc i hi
    exact ⟨hg.localTrans, hg.localTrans_inv⟩
  intro i i' hii
  cases i with
  | sm =>
    cases i' with
    | sm => exact absurd rfl hii
    | _ => exact (hsm _ (by simp)).2
  | N s j =>
    cases i' with
    | sm => exact (hsm _ (by simp)).1
    | N s' j' =>
      by_cases hss : s = s'
      · subst hss
        have hjj : j ≠ j' := fun e => hii (by rw [e])
        exact p1g_same_of_lt D (fun j => .N s j) (fun j => hc _ (by simp)) (In.offNN s) hjj
      · exact p1g_NN_ne D hss j j'
    | T j' => exact (p1g_NT D s j j').1
    | C s' j' =>
      by_cases hm : p1NMain s = s'
      · subst hm
        exact (p1g_pair_of_off D (hc _ (by simp)) (hc _ (by simp)) (In.offNC s j j')).1
      · exact (p1g_NC_ne D hm j j').1
  | T j =>
    cases i' with
    | sm => exact (hsm _ (by simp)).1
    | N s' j' => exact (p1g_NT D s' j' j).2
    | T j' =>
      have hjj : j ≠ j' := fun e => hii (by rw [e])
      exact p1g_same_of_lt D (fun j => .T j) (fun j => hc _ (by simp)) In.offTT hjj
    | C s' j' => exact (p1g_pair_of_off D (hc _ (by simp)) (hc _ (by simp)) (In.offTC j s' j')).1
  | C s j =>
    cases i' with
    | sm => exact (hsm _ (by simp)).1
    | N s' j' =>
      by_cases hm : p1NMain s' = s
      · subst hm
        exact (p1g_pair_of_off D (hc _ (by simp)) (hc _ (by simp)) (In.offNC s' j' j)).2
      · exact (p1g_NC_ne D hm j' j).2
    | T j' => exact (p1g_pair_of_off D (hc _ (by simp)) (hc _ (by simp)) (In.offTC j' s j)).2
    | C s' j' =>
      by_cases hss : s = s'
      · subst hss
        have hjj : j ≠ j' := fun e => hii (by rw [e])
        exact p1g_same_of_lt D (fun j => .C s j) (fun j => hc _ (by simp)) (In.offCC s) hjj
      · exact p1g_CC_ne D hss j j'

end Trans

/-! ## Theorem 3.13 and the polyfold structure -/

section Struct

variable {nN nT nC : ℕ} (D : P1GData nN nT nC)

/-- **Memoir Theorem 3.13 for the family**, from the named transition inputs. -/
theorem p1g_theorem_3_13 (In : P1GTransIn D) : Theorem_3_13 (p1gUC D) (p1gCS D) :=
  t4g_theorem_3_13 (p1g_hG D) (p1g_hL In)

/-- **The transition data of the family** (Theorem 3.13, `CSClosed`, point-finiteness). -/
abbrev p1gTD (In : P1GTransIn D) : (p1gUC D).TransitionData :=
  gwTransitionData (p1g_theorem_3_13 D In) t4g_csClosed t4g_pointFinite

/-- **Theorem 3.22 for the family is the metrizability of `Z`, and its being `T₃`.** -/
theorem p1g_theorem_3_22_iff (In : P1GTransIn D) :
    (Theorem_3_22 (p1gUC D) (p1gTD D In) ↔
      @MetrizableSpace _ ((basicOf _ (p1gTD D In)).natTop (p1g_hasClassUniformizers D))) ∧
    (Theorem_3_22 (p1gUC D) (p1gTD D In) ↔
      @T3Space _ ((basicOf _ (p1gTD D In)).natTop (p1g_hasClassUniformizers D))) :=
  t4g_theorem_3_22_iff (p1g_hsurj D) (p1g_hSC D) _

/-- Tangent faithfulness (every isotropy group is trivial). -/
theorem p1gTF : ∀ (α : (p1gCat D).Obj), ∀ Ψ ∈ (p1gUC D).F α, ∀ y : Ψ.P.SmoothLevel,
    IsTangentFaithfulAt Ψ y :=
  t4g_tangentFaithful (p1g_hG D)

/-- Local faithfulness. -/
theorem p1gLF : ∀ (α : (p1gCat D).Obj), ∀ Ψ ∈ (p1gUC D).F α, IsLocallyFaithful Ψ :=
  t4g_locallyFaithful (p1g_hG D)

/-- **The GCT `Z̄_{0,3}(ℙ¹, [ℙ¹])`** (memoir Theorem 1.6 through `gwGCT`) of the family. -/
abbrev p1gGCT (In : P1GTransIn D) (h322 : Theorem_3_22 (p1gUC D) (p1gTD D In)) : GCT.{1} :=
  gwGCT (p1g_hasClassUniformizers D) (p1g_theorem_3_13 D In) t4g_csClosed t4g_pointFinite h322
    (p1g_theorem_1_6_sc D _)

/-- **The polyfold construction of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.** -/
abbrev p1gSZ (In : P1GTransIn D) (h322 : Theorem_3_22 (p1gUC D) (p1gTD D In)) :
    (p1gGCT D In h322).PolyfoldConstruction :=
  gwPolyfoldConstruction (p1g_hasClassUniformizers D) (p1g_theorem_3_13 D In) t4g_csClosed
    t4g_pointFinite h322 (p1g_theorem_1_6_sc D _)

/-- **The polyfold structure on `Z̄_{0,3}(ℙ¹, [ℙ¹])`** (memoir Theorem 1.6 through
`memoir_polyfold_structure`), for the family of charts `D`, from the named transition inputs and
Theorem 3.22 for the resulting transition data: `Z` is metrizable, with (ZHOU), effective, with
its polyfold class. -/
theorem memoir_polyfold_structure_p1_glob (In : P1GTransIn D)
    (h322 : Theorem_3_22 (p1gUC D) (p1gTD D In)) :
    ∃ (hm : @MetrizableSpace (p1gCat D).OrbitSpace
        ((basicOf (p1gUC D) (p1gTD D In)).natTop (p1g_hasClassUniformizers D))),
      (basicOf (p1gUC D) (p1gTD D In)).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
      Nonempty (PolyfoldClass ((basicOf (p1gUC D) (p1gTD D In)).toGCTOfMetrizable
        (p1g_hasClassUniformizers D) hm).toGroupoidStr.OrbitSpace) :=
  t4g_polyfold_structure (p1g_hsurj D) (p1g_hSC D) (p1g_hG D) (p1g_hL In) h322

end Struct

end GWMemoir
