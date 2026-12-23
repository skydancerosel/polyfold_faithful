import GWMemoir.P1Ke3
import GWMemoir.P1Ka8
import GWMemoir.P1Kb4

/-!
# The natural orientation over the charts at smooth centres and with one node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(p. 101), for the family `p1hiFam B Q`: the comparison `GWMemoir.P1keLocSm` with the bundles over
the charts at smooth centres, type by type.

* `P1keEN Q`: the further conditions of the family contain the bound `P1kbRad` of the radius for the
  charts of type `T`; `p1keExtT B`: it holds for all small radii;
* **`p1keExt B`**: all bounds of the radii together; `p1keExt_nk`, `p1keExt_N`, `p1keExt_T`;
* **`p1ke_or_sm`**, **`p1ke_or_N`**, **`p1ke_or_T`**: the condition `P1hpOr` of the natural
  orientation for every chart at a smooth centre, of type `N`, of type `T`;
* `P1keLocC B Q`: the comparison of the charts of type `C` with the charts at smooth centres;
  **`p1ke_locSm`**, **`p1ke_or_all`**: with it the condition holds for every chart;
* **`p1ke_all_ext`**: all conditions of the orientation theorem for the family with `p1keExt B`,
  from the comparison `P1keLoc` of all pairs of bundle charts.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

/-! ## 1. The bounds of the radii -/

/-- **The further conditions contain the bound of the radius for the bundles over the charts of
type `T`.** -/
def P1keEN {B : P1hiBase} (Q : P1hiExt B) : Prop := ∀ D, Q.QT D → P1kbRad B.CT D.r

variable {B : P1hiBase} {Q Q' : P1hiExt B}

variable (B) in
/-- **The bound of the radius for the bundles** over the charts of type `T`, as a further
condition. -/
def p1keExtT : P1hiExt B where
  QN _ := True
  QT D := P1kbRad B.CT D.r
  QC _ := True
  smN := (p1hiExt0 B).smN
  smT := by
    obtain ⟨r, hr, h⟩ := p1kb_exists_rad B.CT B.T_hle B.T_h1
    exact p1hiSmT_of_rad _ (Q := fun r _ => P1kbRad B.CT r) hr one_pos
      fun r' _ _ h' _ _ => h.mono h'
  smC := (p1hiExt0 B).smC

lemma p1keEN_ext : P1keEN (p1keExtT B) := fun _ h => h

lemma P1keEN.and_left (h : P1keEN Q) : P1keEN (Q.and Q') := fun D h' => h D h'.1

lemma P1keEN.and_right (h : P1keEN Q') : P1keEN (Q.and Q') := fun D h' => h D h'.2

variable (B) in
/-- **All bounds of the radii together.** -/
def p1keExt : P1hiExt B := (p1kcExt B).and ((p1kaExt B).and (p1keExtT B))

lemma p1keExt_nk : P1kcNk (p1keExt B) := p1kcNk_ext.and_left

lemma p1keExt_N : P1kaEN (p1keExt B) := p1kaEN_ext.and_left.and_right

lemma p1keExt_T : P1keEN (p1keExt B) := p1keEN_ext.and_right.and_right

/-! ## 2. The natural orientation, type by type -/

/-- **The condition of the natural orientation over every chart at a smooth centre.** -/
theorem p1ke_or_sm (u : P1hsSm) {R : ℝ} (hR : 0 < R) :
    P1hpOr (p1keBd (.sm u R hR : P1hiIdx B Q)).toB :=
  p1kc_or _ _ fun u' _ hR' => p1keLoc_sm (B := B) (Q := Q) u u' hR hR'

/-- **The condition of the natural orientation over every chart of type `N`.** -/
theorem p1ke_or_N (hQ : P1kaEN Q) {D : P1hfDat} (h : P1hiNok B D) (hc : P1hiNc B D.r)
    (hq : Q.QN D) : P1hpOr (p1keBd (.N D h hc hq : P1hiIdx B Q)).toB :=
  p1kc_or _ _ fun u _ hR => p1ka8_Nsm hQ h hc hq (p1hiCen u) hR

/-- **The condition of the natural orientation over every chart of type `T`.** -/
theorem p1ke_or_T (hQ : P1keEN Q) {D : P1hgDat} (h : P1hiTok B D) (hc : P1hiTc B D.r D.t)
    (hq : Q.QT D) : P1hpOr (p1keBd (.T D h hc hq : P1hiIdx B Q)).toB :=
  p1kc_or _ _ fun u _ hR => p1kb_Tsm B.T_hle B.T_hE B.T_hEc B.T_h1 hc.fit h (hQ D hq) p1hmZ_haut
    (p1hi_sub_T B h) (p1hiCen u) hR

variable (B Q) in
/-- **The comparison of the charts of type `C` with the charts at smooth centres.** -/
def P1keLocC : Prop := ∀ (D : P1hhDat) (h : P1hhOK B.CC D) (hl : _) (hc : _) (hq : Q.QC D)
  (u : P1hsSm) (R : ℝ) (hR : 0 < R),
  P1zbLoc (p1keBd (.C D h hl hc hq : P1hiIdx B Q)).toB (p1hsB (p1hiCen u) hR p1zfd)

/-- **All charts are comparable with the charts at smooth centres**, when those of type `C` are. -/
theorem p1ke_locSm (hN : P1kaEN Q) (hT : P1keEN Q) (hC : P1keLocC B Q) : P1keLocSm B Q
  | .sm u _ hR, u', _, hR' => p1keLoc_sm (B := B) (Q := Q) u u' hR hR'
  | .N _ h hc hq, u, _, hR => p1ka8_Nsm hN h hc hq (p1hiCen u) hR
  | .T D h hc hq, u, _, hR => p1kb_Tsm B.T_hle B.T_hE B.T_hEc B.T_h1 hc.fit h (hT D hq) p1hmZ_haut
      (p1hi_sub_T B h) (p1hiCen u) hR
  | .C D h hl hc hq, u, R, hR => hC D h hl hc hq u R hR

/-- **The condition of the natural orientation for every chart of the family**, from the comparison
for the charts of type `C`. -/
theorem p1ke_or_all (hN : P1kaEN Q) (hT : P1keEN Q) (hC : P1keLocC B Q) (i : P1hiIdx B Q) :
    P1hpOr (p1keBd i).toB := p1ke_or (p1ke_locSm hN hT hC) i

/-- **All conditions on the family with all bounds of the radii**, with a locally finite shrinking
and an orientation of `∂̄_J` on `W → Z`, from the comparison of the bundle charts. -/
theorem p1ke_all_ext (h : P1keLoc B (p1keExt B)) :
    P1hpAll p1hiFam (p1keBd (B := B) (Q := p1keExt B)) 6 := p1ke_all p1keExt_nk h

end GWMemoir
