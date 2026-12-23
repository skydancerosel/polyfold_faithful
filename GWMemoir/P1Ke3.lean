import GWMemoir.P1Ke1
import GWMemoir.P1Ke2

/-!
# The bundle data and the natural orientation over all charts of the class `[ℙ¹]`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.10 and
Theorem 1.11 = Theorem 4.6 (p. 101: the natural orientation), for the family `p1hiFam B Q`
(`GWMemoir.P1Hi16`) of charts at smooth centres and at twisted centres of the types `N`, `T`, `C`.

* **`p1keBd B Q`**: the bundle data over every chart of the family; `p1keBd_sm`: over the charts at
  smooth centres they are `GWMemoir.p1hsB`;
* **`p1keBd_ok`**: the conditions `P1hmBd.Ok` with the index `6`, for every chart;
* **`p1keBd_isJ`**: the structure `ξ ↦ -ξ ∘ j` exists on the fibre over every point of every chart;
  `p1keBd_J`: so `GWMemoir.p1hpJ` represents it;
* `P1keLoc B Q`: the comparison, with forms, of all pairs of bundle charts;
  `p1keLoc_sm`: it holds for two charts at smooth centres;
* `P1keLocSm B Q`: the comparison of the charts of the types `N`, `T`, `C` with the charts at smooth
  centres; `P1keLoc.toSm`; **`p1ke_or`**: it gives the condition `P1hpOr` of the natural
  orientation for every chart;
* **`p1ke_zh`**, **`p1ke_all`**: from `P1keLoc` alone (and the bound `P1kcNk` of the radii, which is
  part of the family), the conditions `P1hmZH` on the family with bundle data, the condition
  `P1hpOr`, a locally finite shrinking and an orientation of `∂̄_J` on `W → Z`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

variable {B : P1hiBase} {Q : P1hiExt B}

/-! ## 1. The bundle data -/

/-- **The bundle data over the charts of the family.** -/
def p1keBd : ∀ i : P1hiIdx B Q, P1hmBd (p1hiFam i)
  | .sm u R hR => p1keSmBd (haut := p1hmZ_haut) (p1hiCen u) hR (p1hi_sub_sm u R)
  | .N _ h hc _ => p1htBd (haut := p1hmZ_haut) hc.fit h B.N_h1 (p1hi_sub_N B h)
  | .T _ h hc _ => p1hyBd hc.fit B.T_hle B.T_hE B.T_h1 h p1hmZ_haut (p1hi_sub_T B h)
  | .C _ h _ hc _ => p1hzBd hc.fit h p1hmZ_haut (p1hi_sub_C B h)

/-- Over the charts at smooth centres the bundle data are the charts `p1hsB`. -/
theorem p1keBd_sm (u : P1hsSm) (R : ℝ) (hR : 0 < R) :
    (p1keBd (.sm u R hR : P1hiIdx B Q)).toB = p1hsB (p1hiCen u) hR p1zfd := rfl

/-- **All conditions on the bundle data hold over every chart, with the index `6`.** -/
theorem p1keBd_ok : ∀ i : P1hiIdx B Q, (p1keBd i).Ok 6
  | .sm u _ hR => p1keSmBd_ok (haut := p1hmZ_haut) (p1hiCen u) hR _ p1mob8CT.hδ0
  | .N _ h hc _ => p1htBd_ok (haut := p1hmZ_haut) hc.fit h B.N_h1 (p1hi_sub_N B h)
  | .T _ h hc _ => p1hyBd_ok hc.fit B.T_hle B.T_hE B.T_h1 h p1hmZ_haut (p1hi_sub_T B h)
  | .C _ h _ hc _ => p1hzBd_ok hc.fit h p1hmZ_haut (p1hi_sub_C B h)

/-- **The structure `ξ ↦ -ξ ∘ j` exists on the fibre over every point of every chart.** -/
theorem p1keBd_isJ : ∀ (i : P1hiIdx B Q) (x : (p1keBd i).toB.O), ∃ L, P1hpIsJ (p1keBd i).toB x L
  | .sm u _ hR, x => p1keSmBd_isJ (haut := p1hmZ_haut) (p1hiCen u) hR _ x
  | .N _ h hc _, x => ⟨_, p1keN_isJ (haut := p1hmZ_haut) hc.fit h B.N_h1 (p1hi_sub_N B h) x⟩
  | .T _ h hc _, x =>
    ⟨_, p1keT_isJ hc.fit B.T_hle B.T_hE B.T_h1 h p1hmZ_haut (p1hi_sub_T B h) x⟩
  | .C _ h _ hc _, x => ⟨_, p1keC_isJ hc.fit h p1hmZ_haut (p1hi_sub_C B h) x⟩

/-- `p1hpJ` represents `ξ ↦ -ξ ∘ j` on every fibre. -/
theorem p1keBd_J (i : P1hiIdx B Q) (x : (p1keBd i).toB.O) :
    P1hpIsJ (p1keBd i).toB x (p1hpJ (p1keBd i).toB x) := p1hpJ_spec (p1keBd_isJ i x)

/-! ## 2. The condition of the natural orientation -/

variable (B Q) in
/-- **The comparison, with forms, of all pairs of bundle charts of the family.** -/
def P1keLoc : Prop := ∀ i j : P1hiIdx B Q, P1zbLoc (p1keBd i).toB (p1keBd j).toB

variable (B Q) in
/-- **The comparison, with forms, of all bundle charts with the charts at smooth centres.** -/
def P1keLocSm : Prop := ∀ (i : P1hiIdx B Q) (u : P1hsSm) (R : ℝ) (hR : 0 < R),
  P1zbLoc (p1keBd i).toB (p1hsB (p1hiCen u) hR p1zfd)

theorem P1keLoc.toSm (h : P1keLoc B Q) : P1keLocSm B Q := fun i u R hR => h i (.sm u R hR)

/-- Two charts at smooth centres are comparable. -/
theorem p1keLoc_sm (u u' : P1hsSm) {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') :
    P1zbLoc (p1keBd (.sm u R hR : P1hiIdx B Q)).toB (p1keBd (.sm u' R' hR' : P1hiIdx B Q)).toB :=
  p1hsB_loc (p1hiCen u) (p1hiCen u') hR hR' p1zfd

/-- **The condition of the natural orientation for every chart of the family**, from the comparison
with the charts at smooth centres. -/
theorem p1ke_or (h : P1keLocSm B Q) (i : P1hiIdx B Q) : P1hpOr (p1keBd i).toB :=
  p1kc_or i (p1keBd i) (h i)

/-- **The conditions `P1hmZH` on the family with its bundle data**, from the comparison of the
bundle charts. -/
theorem p1ke_zh (hQ : P1kcNk Q) (h : P1keLoc B Q) :
    P1hmZH p1hiFam (p1keBd (B := B) (Q := Q)) 6 where
  hG := p1hi_hG B Q
  hSC := p1hi_hSC B Q
  hct := p1hi_hct B Q
  hcl := p1kc_closed hQ
  ok := p1keBd_ok
  hAL := h

/-- **All conditions on the family with its bundle data together**, with a locally finite shrinking
and an orientation of `∂̄_J` on `W → Z`, from the comparison of the bundle charts. -/
theorem p1ke_all (hQ : P1kcNk Q) (h : P1keLoc B Q) :
    P1hpAll p1hiFam (p1keBd (B := B) (Q := Q)) 6 :=
  p1hpAll_of (p1ke_zh hQ h) (p1ke_or h.toSm)

end GWMemoir
