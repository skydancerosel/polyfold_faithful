import GWMemoir.P1Ka7
import GWMemoir.P1Hi16

/-!
# The bundle transitions of the charts with one node in the family of all stable maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.55 and
Proposition 3.39 (p. 98): the statements of `GWMemoir.P1Ka7` for the charts of type `N` and the
smooth charts of the family `p1hiFam` of `GWMemoir.P1Hi16`.

* `P1kaEN Q`: the further conditions `Q` of the family contain the bound `P1kaRd` of the radius;
  **`p1kaExt B`**: it holds for all small radii; `p1kaEN_ext`, `P1kaEN.and_left`,
  `P1kaEN.and_right`;
* `p1kaBdN`: the bundle data with forms over a chart of type `N` of the family;
* **`p1ka8_NN`**, **`p1ka8_Nsm`**: the comparison of the bundles for the pairs `N`–`N` and
  `N`–smooth of the family.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

/-- The bound of the radius for the charts of type `N`. -/
abbrev P1kaNb (B : P1hiBase) (r : ℝ) : Prop :=
  P1kaRd (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN) r

/-- **The further conditions contain the bound of the radius for the bundles over the charts of
type `N`.** -/
def P1kaEN {B : P1hiBase} (Q : P1hiExt B) : Prop := ∀ D, Q.QN D → P1kaNb B D.r

variable {B : P1hiBase} {Q Q' : P1hiExt B}

variable (B) in
/-- **The bound of the radius for the bundles** over the charts of type `N`, as a further
condition. -/
def p1kaExt : P1hiExt B where
  QN D := P1kaNb B D.r
  QT _ := True
  QC _ := True
  smN := by
    obtain ⟨r, hr, h⟩ := p1ka_exists_rd (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono
      (p1nb_dense B.CN) (p1nb_glueCharts B.CN) B.N_h1
    exact p1hiSmN_of_rad _ _ _ _ _ (Q := P1kaNb B) hr fun r' _ h' => h.mono h'
  smT := (p1hiExt0 B).smT
  smC := (p1hiExt0 B).smC

lemma p1kaEN_ext : P1kaEN (p1kaExt B) := fun _ h => h

lemma P1kaEN.and_left (h : P1kaEN Q) : P1kaEN (Q.and Q') := fun D h' => h D h'.1

lemma P1kaEN.and_right (h : P1kaEN Q') : P1kaEN (Q.and Q') := fun D h' => h D h'.2

/-- **The bundle data with forms over a chart of type `N` of the family.** -/
def p1kaBdN (D : P1hfDat) (h : P1hiNok B D) (hc : P1hiNc B D.r) (hq : Q.QN D) :
    P1hmBd (p1hiFam (.N D h hc hq : P1hiIdx B Q)) :=
  p1htBd (haut := p1hmZ_haut) hc.fit h B.N_h1 (p1hi_sub_N B h)

/-- **Two charts of type `N` of the family**: the bundles with their forms are comparable at every
pair of isomorphic objects. -/
theorem p1ka8_NN (hQ : P1kaEN Q) (hQ' : P1kaEN Q') {D D' : P1hfDat} (h : P1hiNok B D)
    (hc : P1hiNc B D.r) (hq : Q.QN D) (h' : P1hiNok B D') (hc' : P1hiNc B D'.r) (hq' : Q'.QN D') :
    P1zbLoc (p1kaBdN D h hc hq).toB (p1kaBdN D' h' hc' hq').toB :=
  p1ka_NN hc.fit hc'.fit B.N_h1 h h' (hQ D hq) (hQ' D' hq') _ _ rfl
    (p1hi_ndtWt : P1ndtWt B.CN.δ 1 Real.pi)

/-- **A chart of type `N` of the family and a smooth chart**, for all smooth centres and radii: the
bundles with their forms are comparable at every pair of isomorphic objects. -/
theorem p1ka8_Nsm (hQ : P1kaEN Q) {D : P1hfDat} (h : P1hiNok B D) (hc : P1hiNc B D.r)
    (hq : Q.QN D) (K : P1hsCen) {R : ℝ} (hR : 0 < R) :
    P1zbLoc (p1kaBdN D h hc hq).toB (p1hsB K hR (B.CN.δ 0)) :=
  p1ka_Nsm hc.fit B.N_h1 h (hQ D hq) _ K hR

end GWMemoir
