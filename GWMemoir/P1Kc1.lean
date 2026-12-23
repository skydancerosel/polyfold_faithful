import GWMemoir.P1Hi16
import GWMemoir.P1Hw11

/-!
# The transitions of the charts of all stable maps of the class `[ℙ¹]`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12 and
Theorem 3.13 (pp. 69–75), for genus `0`, three marked points and `Q = ℙ¹ = S²`: the charts of the
family `p1hiFam` of `GWMemoir.P1Hi16`, at smooth centres and at twisted centres with one node
(types `N`, `T`) and on the chain of three spheres (type `C`), have the local transition property
for all ordered pairs of types.

* `P1kcNk Q`: the further conditions `Q` contain the bound `P1hwNkB` of the radius at the second
  node of the chain; it holds for all small radii, **`p1kcExt B`**; `p1kcNk_ext`, `P1kcNk.and_left`,
  `P1kcNk.and_right`;
* `P1kcNk.rad`: the bound `P1hwRad` follows;
* **`p1kc_CN`**, **`p1kc_CT`**: a chart on the chain and a chart of type `N`, `T` at all pairs of
  isomorphic objects;
* `p1kc_cmp`: the charts of the types `N` and `T` are locally comparable with every chart on the
  chain at the objects with one node (`P1hvCmp`);
* **`p1kc_loc₂`**: the local transition property between the family for `Q` and the family for `Q'`,
  for all pairs of charts;
* **`p1kc_loc`**: `P1hmLoc (p1hiFam B Q)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff stdCutoff isCutoff_stdCutoff)

/-! ## 1. The bound at the second node of the chain -/

section Ext

variable {B : P1hiBase}

/-- **The further conditions contain the bound of the radius at the second node of the chain.** -/
def P1kcNk (Q : P1hiExt B) : Prop := ∀ D, Q.QC D → P1hwNkB B.CC B.C_h1 D.r

variable (B) in
/-- **The bound of the radius at the second node of the chain** as a further condition. -/
def p1kcExt : P1hiExt B where
  QN _ := True
  QT _ := True
  QC D := P1hwNkB B.CC B.C_h1 D.r
  smN := (p1hiExt0 B).smN
  smT := (p1hiExt0 B).smT
  smC := by
    obtain ⟨r, hr, h⟩ := p1hw_exists_nkB B.CC B.C_h1 B.C_hσ
    exact p1hiSmC_of_rad B.CC (Q := P1hwNkB B.CC B.C_h1) hr fun r' _ h' => h.mono h'

lemma p1kcNk_ext : P1kcNk (p1kcExt B) := fun _ h => h

lemma P1kcNk.and_left {Q Q' : P1hiExt B} (h : P1kcNk Q) : P1kcNk (Q.and Q') := fun D h' => h D h'.1

lemma P1kcNk.and_right {Q Q' : P1hiExt B} (h : P1kcNk Q') : P1kcNk (Q.and Q') :=
  fun D h' => h D h'.2

end Ext

/-! ## 2. The chain and the charts with one node -/

section Pair

variable {B : P1hiBase} {Q Q' : P1hiExt B}

/-- The bound of the radius of a chart on the chain for the transitions to the charts with one
node. -/
lemma P1kcNk.rad (hQ : P1kcNk Q) {D : P1hhDat} (hc : P1hiCc B D.r) (hq : Q.QC D) :
    P1hwRad B.CC B.C_h1 D.r := ⟨hc.bd.rad, hc.nk, hQ D hq⟩

/-- **A chart on the chain and a chart of type `N`** are locally comparable at all pairs of
isomorphic objects. -/
theorem p1kc_CN (hQ : P1kcNk Q) {D : P1hhDat} (h : P1hhOK B.CC D) (hl : ∃ m, D.lab = p1cdTau m)
    (hc : P1hiCc B D.r) (hq : Q.QC D) {D' : P1hfDat} (h' : P1hiNok B D') (hc' : P1hiNc B D'.r)
    (hq' : Q'.QN D') : P1hmLocT (p1hiFam (Q := Q) (.C D h hl hc hq))
      (p1hiFam (Q := Q') (.N D' h' hc' hq')) :=
  p1hw_CN_locT h B.C_hσ (hQ.rad hc hq) B.N_h1 h' hc'.rad p1mob8CT.hδ p1hi_ndtWt (p1hi_sub_C B h)
    (p1hi_sub_N B h')

/-- **A chart on the chain and a chart of type `T`** are locally comparable at all pairs of
isomorphic objects. -/
theorem p1kc_CT (hQ : P1kcNk Q) {D : P1hhDat} (h : P1hhOK B.CC D) (hl : ∃ m, D.lab = p1cdTau m)
    (hc : P1hiCc B D.r) (hq : Q.QC D) {D' : P1hgDat} (h' : P1hiTok B D') (hc' : P1hiTc B D'.r D'.t)
    (hq' : Q'.QT D') : P1hmLocT (p1hiFam (Q := Q) (.C D h hl hc hq))
      (p1hiFam (Q := Q') (.T D' h' hc' hq')) :=
  p1hw_CT_locT h B.C_hσ (hQ.rad hc hq) B.T_hEc h' hc'.rad p1mob8CT.hδ p1hi_ndtWt (p1hi_sub_C B h)
    (p1hi_sub_T B h')

/-- **The charts of the types `N` and `T` are locally comparable with every chart on the chain** at
the objects with exactly one node. -/
theorem p1kc_cmp (hQ : P1kcNk Q) {D : P1hhDat} (h : P1hhOK B.CC D) (hl : ∃ m, D.lab = p1cdTau m)
    (hc : P1hiCc B D.r) (hq : Q.QC D) :
    P1hvCmp B.C_h1 B.C_hL (fun i : {i : P1hiIdx B Q' // i.Is .trip ∨ ∃ s, i.Is (.nod s)} =>
      p1hiFam i.1) h := by
  rintro ⟨i, hi⟩ q p - hf
  cases i with
  | sm u R hR => rcases hi with hi | ⟨s, hi⟩ <;> exact hi.elim
  | N D' h' hc' hq' => exact p1kc_CN hQ h hl hc hq h' hc' hq' q p hf
  | T D' h' hc' hq' => exact p1kc_CT hQ h hl hc hq h' hc' hq' q p hf
  | C D' h' hl' hc' hq' => rcases hi with hi | ⟨s, hi⟩ <;> exact hi.elim

/-! ## 3. All pairs -/

/-- **The local transition property between two families**, for all pairs of charts of the types
`sm`, `N`, `T`, `C`. -/
theorem p1kc_locT₂ (hQ : P1kcNk Q) (hQ' : P1kcNk Q') (i : P1hiIdx B Q) (j : P1hiIdx B Q') :
    P1hmLocT (p1hiFam i) (p1hiFam j) := by
  have hδ := p1mob8CT.hδ
  cases i with
  | sm u R hR =>
    cases j with
    | sm u' R' hR' =>
      exact fun q q' hi => p1hs_loc (p1hiCen u) (p1hiCen u') hR hR' p1zfd q q' hi
    | N D' h' hc' hq' =>
      exact (p1hk_Nsm_locT B.N_h1 h' hc'.rad (p1hi_sub_N B h') (p1hiCen u) hR
        (p1hi_sub_sm u R)).symm
    | T D' h' hc' hq' =>
      exact (p1hu_Tsm_locT B.T_hEc h' hc'.rad (p1hi_sub_T B h') (p1hiCen u) hR
        (p1hi_sub_sm u R)).symm
    | C D' h' hl' hc' hq' =>
      exact (p1hv9_Csm_locT h' B.C_hσ (p1hi_sub_C B h') hc'.bd.rad
        (p1hiCen u) hR (p1hi_sub_sm u R)).symm
  | N D h hc hq =>
    cases j with
    | sm u' R' hR' =>
      exact p1hk_Nsm_locT B.N_h1 h hc.rad (p1hi_sub_N B h) (p1hiCen u') hR'
        (p1hi_sub_sm u' R')
    | N D' h' hc' hq' =>
      exact p1hk_NN_locT B.N_h1 B.N_h1 hδ p1hi_ndtWt h h' hc.rad hc'.rad
        (p1hi_sub_N B h) (p1hi_sub_N B h')
    | T D' h' hc' hq' =>
      exact p1hu_NT_locT B.T_hEc h' hc'.rad (p1hi_sub_T B h') B.N_h1 h hc.rad
        (p1hi_sub_N B h)
    | C D' h' hl' hc' hq' =>
      exact (p1kc_CN hQ' h' hl' hc' hq' h hc hq).symm
  | T D h hc hq =>
    cases j with
    | sm u' R' hR' =>
      exact p1hu_Tsm_locT B.T_hEc h hc.rad (p1hi_sub_T B h) (p1hiCen u') hR'
        (p1hi_sub_sm u' R')
    | N D' h' hc' hq' =>
      exact (p1hu_NT_locT B.T_hEc h hc.rad (p1hi_sub_T B h) B.N_h1 h' hc'.rad
        (p1hi_sub_N B h')).symm
    | T D' h' hc' hq' =>
      exact p1hu_TT_locT B.T_hEc hδ p1hi_ndtWt h h' hc.rad hc'.rad
        (p1hi_sub_T B h) (p1hi_sub_T B h')
    | C D' h' hl' hc' hq' =>
      exact (p1kc_CT hQ' h' hl' hc' hq' h hc hq).symm
  | C D h hl hc hq =>
    cases j with
    | sm u' R' hR' =>
      exact p1hv9_Csm_locT h B.C_hσ (p1hi_sub_C B h) hc.bd.rad (p1hiCen u') hR'
        (p1hi_sub_sm u' R')
    | N D' h' hc' hq' =>
      exact p1kc_CN hQ h hl hc hq h' hc' hq'
    | T D' h' hc' hq' =>
      exact p1kc_CT hQ h hl hc hq h' hc' hq'
    | C D' h' hl' hc' hq' =>
      obtain ⟨m, hm⟩ := id hl
      obtain ⟨m', hm'⟩ := id hl'
      have hne : D'.lab ≠ Equiv.swap 0 1 * D.lab := by rw [hm, hm']; exact p1hv9_tau_ne m m'
      rcases le_total D.r D'.r with hr | hr
      · exact p1hv9_CC_locT h h' B.C_hσ hc'.bd hr le_rfl hne (p1hi_sub_C B h) (p1hi_hvCov B Q h)
          (p1kc_cmp hQ h hl hc hq) (p1kc_cmp hQ' h' hl' hc' hq') (p1hi_sub_C B h')
      · exact p1hv9_CC_locT h h' B.C_hσ hc.bd le_rfl hr hne (p1hi_sub_C B h) (p1hi_hvCov B Q h)
          (p1kc_cmp hQ h hl hc hq) (p1kc_cmp hQ' h' hl' hc' hq') (p1hi_sub_C B h')

/-- **The local transition property between two families**, in the category of all stable maps. -/
theorem p1kc_loc₂ (hQ : P1kcNk Q) (hQ' : P1kcNk Q') (i : P1hiIdx B Q) (j : P1hiIdx B Q') :
    T4gLocalTrans p1hmZOb p1hmZ_haut (p1hiFam i) (p1hiFam j) :=
  p1hm_localTrans_iff.2 (p1kc_locT₂ hQ hQ' i j)

/-- **The local transition property for all pairs of charts of the family**
(memoir Proposition 3.12). -/
theorem p1kc_loc (hQ : P1kcNk Q) : P1hmLoc (p1hiFam (B := B) (Q := Q)) := p1kc_loc₂ hQ hQ

end Pair

end GWMemoir
