import GWMemoir.P1Glob2Data

/-!
# The transitions of the family `P1GData2` and its polyfold structure

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17, Theorem 3.13
(p. 70), Theorem 3.22 and Theorem 1.6 (p. 7), for the family of charts `P1GData2`
(`GWMemoir.P1Glob2Data`): Theorem 3.13 for the family is the local transition property of every
pair of charts (`t4g_theorem_3_13`).

## The pairs of charts

For `i ≠ i'` the local transition property `T4gLocalTrans (Ψ_i) (Ψ_i')` holds:

| pair | source |
|---|---|
| `N_{s,j}` and `Ψ_sm` | proved: `p1nst_scLoc`, with `P1OpenCores` |
| `T_j` and `Ψ_sm` | proved: `p1tst_localTrans'`, with `P1TripEc CT` and `P1OpenCores` |
| `C_{s,j}` and `Ψ_sm` | `p1cst_localTrans_of_inv` from the input `P1CSmInvLoc` |
| `N_{s,j}`, `N_{s',j'}`, `s ≠ s'` | empty: `p1es_N_N_empty` (`2εN + 2εN ≤ d(c₀, c₂)`) |
| `N_{s,j}`, `T_{j'}` | empty: `p1es_N_T_empty` (`2εN + 2εT ≤ d(c₀, c₂)`) |
| `N_{s,j}`, `N_{s,j'}`, `j < j'` | through `Ψ_sm` and the input `P1gScLocOff` off `V_{N_{s,j}}` |
| `N_{s,j}`, `C_{s',j'}` (every `s'`) | the same, input `P1gScLocOff` |
| `T_j`, `T_{j'}`, `j < j'` | the same |
| `T_j`, `C_{s,j'}` | the same |
| `C_{s,j}`, `C_{s',j'}`, `(s, j) < (s', j')` lexicographically | the same |

Through `Ψ_sm` means `p1g_localTrans_pair_of_off`; `V_i` is the overlap of `Ψ_i` with `Ψ_sm`.
For the corner charts the overlap with `Ψ_sm` is open and the forward half holds
(`GWMemoir.P1CSmTo17`).

Compared with `P1GTransIn` (`GWMemoir.P1GlobTrans`): the input `tsm` is proved
(`p1tst_localTrans'`), the openness and the forward half of the corner charts are proved
(`isOpen_p1cstV`, `p1cst_fwd`), and the pairs `(N_{s,j}, C_{s',j'})` with `s' ≠ p1NMain s` and
`(C_{s,j}, C_{s',j'})` with `s ≠ s'` are among the pairs that may meet: the evaluation does not
keep them apart in a covering family (`GWMemoir.P1Glob2Cover`, `p1es_C_C_centre_ev`).

## Main results

* `P1G2TransIn D`: the named inputs (`csmInv`, `offNN`, `offNC`, `offTT`, `offTC`, `offCC`);
* `p1g2_chartTo_N`, **`p1g2_chartTo_T`** (no input), `p1g2_chartTo_C`;
* `p1g2_isEmpty_NN`, `p1g2_isEmpty_NT`: no isomorphic objects;
* **`p1g2_hL`**: the local transition property of every pair `i ≠ i'`;
* **`p1g2_theorem_3_13`**, `p1g2TD`, `p1g2GCT`, `p1g2SZ`, `p1g2TF`, `p1g2LF`,
  `p1g2_theorem_3_22_iff`, **`memoir_polyfold_structure_p1_glob2`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Trans

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- The inclusion of the image of a chart into the union. -/
abbrev p1g2Sub (i : P1GIdx nN nT nC) : p1g2Ob D i ⊆ ⋃ i, p1g2Ob D i :=
  subset_iUnion (p1g2Ob D) i

instance p1g2Psi_subsingleton (i : P1GIdx nN nT nC) : Subsingleton (p1g2Psi D i).G :=
  p1g2_hG D i

instance p1g2Psi_nonempty : ∀ i : P1GIdx nN nT nC, Nonempty (p1g2Psi D i).O
  | .sm => ⟨(p1Std, ULift.up ⟨0, Metric.mem_ball_self D.rSm_pos⟩)⟩
  | .N s j => ⟨ULift.up (p1NO0 D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
      isCutoff_stdCutoff (D.hRN s j).pos)⟩
  | .T j => ⟨ULift.up (p1t1O0 D.CT isCutoff_stdCutoff (D.hκT j) (D.hRT j).pos (D.hρT j))⟩
  | .C s j => ⟨ULift.up (p1cuO0 D.CC isCutoff_stdCutoff (D.hRC s j).pos)⟩

/-- The overlap of a chart with the smooth chart. -/
abbrev p1g2V (i : P1GIdx nN nT nC) : Set (p1g2Psi D i).O := p1nstV (p1g2Psi D i) (p1g2Psi D .sm)

/-- **The lexicographic order on the corner charts**: `(s, j) < (s', j')`. -/
def P1g2CLt (s : Fin 3) (j : Fin nC) (s' : Fin 3) (j' : Fin nC) : Prop :=
  s < s' ∨ (s = s' ∧ j < j')

lemma p1g2CLt_or {s s' : Fin 3} {j j' : Fin nC} (h : ¬ (s = s' ∧ j = j')) :
    P1g2CLt s j s' j' ∨ P1g2CLt s' j' s j := by
  rcases lt_trichotomy s s' with hs | rfl | hs
  · exact Or.inl (Or.inl hs)
  · rcases lt_trichotomy j j' with hj | rfl | hj
    · exact Or.inl (Or.inr ⟨rfl, hj⟩)
    · exact absurd ⟨rfl, rfl⟩ h
    · exact Or.inr (Or.inr ⟨rfl, hj⟩)
  · exact Or.inr (Or.inl hs)

/-- **The named transition inputs.**

* `csmInv s j`: the inverse local form of the chart map `C_{s,j} → Ψ_sm` (`P1CSmInvLoc`);
* `offNN`, `offNC`, `offTT`, `offTC`, `offCC`: the local form of the transition off the overlap
  with the smooth chart (`P1gScLocOff`) for the pairs `(N_{s,j}, N_{s,j'})`, `j < j'`,
  `(N_{s,j}, C_{s',j'})` (every `s'`), `(T_j, T_{j'})`, `j < j'`, `(T_j, C_{s,j'})` and
  `(C_{s,j}, C_{s',j'})`, `(s, j) < (s', j')`. -/
structure P1G2TransIn : Prop where
  csmInv : ∀ s j, P1CSmInvLoc D.CC D.hC1 D.hL isCutoff_stdCutoff (D.hRC s j) (D.hDC s j)
    (p1cdTau s) (p1g2Sub D (.C s j)) D.rSm_pos D.rSm_le (p1g2Sub D .sm) (haut := p1g2_haut D)
  offNN : ∀ s j j', j < j' →
    P1gScLocOff (p1g2Psi D (.N s j)) (p1g2Psi D (.N s j')) (p1g2V D (.N s j))
  offNC : ∀ s j s' j',
    P1gScLocOff (p1g2Psi D (.N s j)) (p1g2Psi D (.C s' j')) (p1g2V D (.N s j))
  offTT : ∀ j j', j < j' →
    P1gScLocOff (p1g2Psi D (.T j)) (p1g2Psi D (.T j')) (p1g2V D (.T j))
  offTC : ∀ j s j', P1gScLocOff (p1g2Psi D (.T j)) (p1g2Psi D (.C s j')) (p1g2V D (.T j))
  offCC : ∀ s j s' j', P1g2CLt s j s' j' →
    P1gScLocOff (p1g2Psi D (.C s j)) (p1g2Psi D (.C s' j')) (p1g2V D (.C s j))

/-- A chart map of `Ψ_i` into the smooth chart on its overlap. -/
def P1g2ChartTo (i : P1GIdx nN nT nC) : Prop :=
  ∃ g, T4gChartTo (p1g2Psi D i) (p1g2Psi D .sm) (p1g2V D i)
    (p1nstTau (p1g2Psi D i) (p1g2Psi D .sm)) g

/-- **The chart map of `N_{s,j}` into the smooth chart** (`p1nst_scLoc`, no input). -/
theorem p1g2_chartTo_N (s : Fin 3) (j : Fin nN) : P1g2ChartTo D (.N s j) :=
  p1nst_chartTo (hG := D.hG) (hσ := D.hσ) (hδ0 := D.CT.hδ0) (hβ := isCutoff_stdCutoff)
    (haut := p1g2_haut D) s (D.hRN s j) (D.hSN s j) D.h1 (p1g2Sub D (.N s j)) D.rSm_pos D.rSm_le
    (p1g2Sub D .sm)
    (p1nst_scLoc (hG := D.hG) (hσ := D.hσ) (hδ0 := D.CT.hδ0) (hβ := isCutoff_stdCutoff)
      (haut := p1g2_haut D) s (D.hRN s j) (D.hSN s j) D.h1 (p1g2Sub D (.N s j)) D.rSm_pos
      D.rSm_le (p1g2Sub D .sm) D.rSm_le_nsi D.hcov)

/-- **The chart map of `T_j` into the smooth chart** (`p1tst_localTrans'`, no input: `P1TripEc`
is part of the data). -/
theorem p1g2_chartTo_T (j : Fin nT) : P1g2ChartTo D (.T j) :=
  (p1tst_localTrans' (hT := p1g2Sub D (.T j)) (haut := p1g2_haut D) D.rSm_pos D.rSm_le
    (p1g2Sub D .sm) D.hEc D.rSm_le_nsi D.hcov).1

/-- **The chart map of `C_{s,j}` into the smooth chart** from the inverse half
(`p1cst_localTrans_of_inv`). -/
theorem p1g2_chartTo_C (In : P1G2TransIn D) (s : Fin 3) (j : Fin nC) : P1g2ChartTo D (.C s j) :=
  (p1cst_localTrans_of_inv (hC := p1g2Sub D (.C s j)) (haut := p1g2_haut D) D.rSm_pos D.rSm_le
    (p1g2Sub D .sm) (In.csmInv s j)).1

/-- **The chart map of every chart other than `Ψ_sm` into the smooth chart.** -/
theorem p1g2_chartTo (In : P1G2TransIn D) : ∀ i, i ≠ .sm → P1g2ChartTo D i
  | .sm, h => absurd rfl h
  | .N s j, _ => p1g2_chartTo_N D s j
  | .T j, _ => p1g2_chartTo_T D j
  | .C s j, _ => p1g2_chartTo_C D In s j

/-- Both orders of a pair through the smooth chart and one local form off it. -/
theorem p1g2_pair_of_off {i i' : P1GIdx nN nT nC} (h : P1g2ChartTo D i) (h' : P1g2ChartTo D i')
    (H : P1gScLocOff (p1g2Psi D i) (p1g2Psi D i') (p1g2V D i)) :
    T4gLocalTrans (p1g2Ob D) (p1g2_haut D) (p1g2Psi D i) (p1g2Psi D i') ∧
      T4gLocalTrans (p1g2Ob D) (p1g2_haut D) (p1g2Psi D i') (p1g2Psi D i) := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨g', hg'⟩ := h'
  exact p1g_localTrans_pair_of_off hg hg' H

/-- `(N_{s,j}, N_{s',j'})`, `s ≠ s'`: no isomorphic objects (`p1es_N_N_empty`: the values at the
main label of `N_s` and at the third label are `> 2εN` apart on `N_s` and `< 2εN` apart on
`N_{s'}`). -/
theorem p1g2_isEmpty_NN {s s' : Fin 3} (hss : s ≠ s') (j j' : Fin nN)
    (z : (p1g2Psi D (.N s j)).O) (z' : (p1g2Psi D (.N s' j')).O) :
    IsEmpty (StableMap.Iso ((p1g2Psi D (.N s j)).obj z).1 ((p1g2Psi D (.N s' j')).obj z').1) :=
  p1es_N_N_empty D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0 isCutoff_stdCutoff D.h1
    (D.hRN s j) (D.hSN s j) (D.hRN s' j') (D.hSN s' j') hss (D.hEN s j) (D.hEN s' j')
    (D.hdNN s j) z z'

/-- `(N_{s,j}, T_{j'})`: no isomorphic objects (`p1es_N_T_empty`: on `T_{j'}` all three values
are within `εT` of a point). -/
theorem p1g2_isEmpty_NT (s : Fin 3) (j : Fin nN) (j' : Fin nT)
    (z : (p1g2Psi D (.N s j)).O) (z' : (p1g2Psi D (.T j')).O) :
    IsEmpty (StableMap.Iso ((p1g2Psi D (.N s j)).obj z).1 ((p1g2Psi D (.T j')).obj z').1) :=
  p1es_N_T_empty D.CT D.hle isCutoff_stdCutoff (D.hΛT j') (D.hRT j') (D.hST j') D.hE D.hT1
    (D.hΛo j') (D.hκT j') (D.hρT j') D.hA D.hDN D.hG D.hσ D.CT.hδ0 isCutoff_stdCutoff D.h1 s
    (D.hRN s j) (D.hSN s j) (D.hEN s j) (D.hET j') (D.hdNT s j) z z'

lemma p1g2_isEmpty_symm {i i' : P1GIdx nN nT nC}
    (h : ∀ z z', IsEmpty (StableMap.Iso ((p1g2Psi D i).obj z).1 ((p1g2Psi D i').obj z').1)) :
    ∀ z z', IsEmpty (StableMap.Iso ((p1g2Psi D i').obj z).1 ((p1g2Psi D i).obj z').1) :=
  fun z z' => ⟨fun f => (h z' z).false f.symm⟩

/-- Two charts of one kind, `j ≠ j'`, from the input on the pair in increasing order. -/
theorem p1g2_same_of_lt {n : ℕ} (f : Fin n → P1GIdx nN nT nC) (hc : ∀ j, P1g2ChartTo D (f j))
    (H : ∀ j j', j < j' → P1gScLocOff (p1g2Psi D (f j)) (p1g2Psi D (f j')) (p1g2V D (f j)))
    {j j' : Fin n} (hjj : j ≠ j') :
    T4gLocalTrans (p1g2Ob D) (p1g2_haut D) (p1g2Psi D (f j)) (p1g2Psi D (f j')) := by
  rcases lt_or_gt_of_ne hjj with h | h
  · exact (p1g2_pair_of_off D (hc j) (hc j') (H j j' h)).1
  · exact (p1g2_pair_of_off D (hc j') (hc j) (H j' j h)).2

variable {D} in
/-- **The local transition property of every pair of distinct charts** (the input `hL` of
Theorem 3.13), from the named inputs. -/
theorem p1g2_hL (In : P1G2TransIn D) :
    ∀ i i', i ≠ i' → T4gLocalTrans (p1g2Ob D) (p1g2_haut D) (p1g2Psi D i) (p1g2Psi D i') := by
  have hc := p1g2_chartTo D In
  have hsm : ∀ i, i ≠ .sm →
      T4gLocalTrans (p1g2Ob D) (p1g2_haut D) (p1g2Psi D i) (p1g2Psi D .sm) ∧
        T4gLocalTrans (p1g2Ob D) (p1g2_haut D) (p1g2Psi D .sm) (p1g2Psi D i) := fun i hi => by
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
        exact p1g2_same_of_lt D (fun j => .N s j) (fun j => hc _ (by simp)) (In.offNN s) hjj
      · exact p1es_localTrans_of_isEmpty (p1g2_isEmpty_NN D hss j j')
    | T j' => exact p1es_localTrans_of_isEmpty (p1g2_isEmpty_NT D s j j')
    | C s' j' => exact (p1g2_pair_of_off D (hc _ (by simp)) (hc _ (by simp))
        (In.offNC s j s' j')).1
  | T j =>
    cases i' with
    | sm => exact (hsm _ (by simp)).1
    | N s' j' =>
      exact p1es_localTrans_of_isEmpty (p1g2_isEmpty_symm D (p1g2_isEmpty_NT D s' j' j))
    | T j' =>
      have hjj : j ≠ j' := fun e => hii (by rw [e])
      exact p1g2_same_of_lt D (fun j => .T j) (fun j => hc _ (by simp)) In.offTT hjj
    | C s' j' => exact (p1g2_pair_of_off D (hc _ (by simp)) (hc _ (by simp))
        (In.offTC j s' j')).1
  | C s j =>
    cases i' with
    | sm => exact (hsm _ (by simp)).1
    | N s' j' => exact (p1g2_pair_of_off D (hc _ (by simp)) (hc _ (by simp))
        (In.offNC s' j' s j)).2
    | T j' => exact (p1g2_pair_of_off D (hc _ (by simp)) (hc _ (by simp))
        (In.offTC j' s j)).2
    | C s' j' =>
      have hne : ¬ (s = s' ∧ j = j') := fun ⟨e, e'⟩ => hii (by rw [e, e'])
      rcases p1g2CLt_or hne with h | h
      · exact (p1g2_pair_of_off D (hc _ (by simp)) (hc _ (by simp)) (In.offCC s j s' j' h)).1
      · exact (p1g2_pair_of_off D (hc _ (by simp)) (hc _ (by simp)) (In.offCC s' j' s j h)).2

end Trans

/-! ## Theorem 3.13 and the polyfold structure -/

section Struct

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- **Memoir Theorem 3.13 for the family**, from the named transition inputs. -/
theorem p1g2_theorem_3_13 (In : P1G2TransIn D) : Theorem_3_13 (p1g2UC D) (p1g2CS D) :=
  t4g_theorem_3_13 (p1g2_hG D) (p1g2_hL In)

/-- **The transition data of the family** (Theorem 3.13, `CSClosed`, point-finiteness). -/
abbrev p1g2TD (In : P1G2TransIn D) : (p1g2UC D).TransitionData :=
  gwTransitionData (p1g2_theorem_3_13 D In) t4g_csClosed t4g_pointFinite

/-- **Theorem 3.22 for the family is the metrizability of `Z`, and its being `T₃`.** -/
theorem p1g2_theorem_3_22_iff (In : P1G2TransIn D) :
    (Theorem_3_22 (p1g2UC D) (p1g2TD D In) ↔
      @MetrizableSpace _ ((basicOf _ (p1g2TD D In)).natTop (p1g2_hasClassUniformizers D))) ∧
    (Theorem_3_22 (p1g2UC D) (p1g2TD D In) ↔
      @T3Space _ ((basicOf _ (p1g2TD D In)).natTop (p1g2_hasClassUniformizers D))) :=
  t4g_theorem_3_22_iff (p1g2_hsurj D) (p1g2_hSC D) _

/-- Tangent faithfulness (every isotropy group is trivial). -/
theorem p1g2TF : ∀ (α : (p1g2Cat D).Obj), ∀ Ψ ∈ (p1g2UC D).F α, ∀ y : Ψ.P.SmoothLevel,
    IsTangentFaithfulAt Ψ y :=
  t4g_tangentFaithful (p1g2_hG D)

/-- Local faithfulness. -/
theorem p1g2LF : ∀ (α : (p1g2Cat D).Obj), ∀ Ψ ∈ (p1g2UC D).F α, IsLocallyFaithful Ψ :=
  t4g_locallyFaithful (p1g2_hG D)

/-- **The GCT `Z̄_{0,3}(ℙ¹, [ℙ¹])`** (memoir Theorem 1.6 through `gwGCT`) of the family. -/
abbrev p1g2GCT (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) : GCT.{1} :=
  gwGCT (p1g2_hasClassUniformizers D) (p1g2_theorem_3_13 D In) t4g_csClosed t4g_pointFinite h322
    (p1g2_theorem_1_6_sc D _)

/-- **The polyfold construction of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.** -/
abbrev p1g2SZ (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) :
    (p1g2GCT D In h322).PolyfoldConstruction :=
  gwPolyfoldConstruction (p1g2_hasClassUniformizers D) (p1g2_theorem_3_13 D In) t4g_csClosed
    t4g_pointFinite h322 (p1g2_theorem_1_6_sc D _)

/-- **The polyfold structure on `Z̄_{0,3}(ℙ¹, [ℙ¹])`** (memoir Theorem 1.6 through
`memoir_polyfold_structure`), for the family of charts `D`, from the named transition inputs and
Theorem 3.22 for the resulting transition data. -/
theorem memoir_polyfold_structure_p1_glob2 (In : P1G2TransIn D)
    (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) :
    ∃ (hm : @MetrizableSpace (p1g2Cat D).OrbitSpace
        ((basicOf (p1g2UC D) (p1g2TD D In)).natTop (p1g2_hasClassUniformizers D))),
      (basicOf (p1g2UC D) (p1g2TD D In)).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
      Nonempty (PolyfoldClass ((basicOf (p1g2UC D) (p1g2TD D In)).toGCTOfMetrizable
        (p1g2_hasClassUniformizers D) hm).toGroupoidStr.OrbitSpace) :=
  t4g_polyfold_structure (p1g2_hsurj D) (p1g2_hSC D) (p1g2_hG D) (p1g2_hL In) h322

end Struct

end GWMemoir
