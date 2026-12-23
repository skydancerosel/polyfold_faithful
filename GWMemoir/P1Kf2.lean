import GWMemoir.P1Kf1
import GWMemoir.P1Ke3

/-!
# The solutions in the family of charts of all stable maps of the class `[ℙ¹]`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for the
charts `p1hiFam B Q` of the category `p1hmZCat` with the bundle data `p1keBd`.

* `p1kf_sm_zero`: on a chart at a smooth centre the section vanishes only if `∂̄_J u = 0`;
* **`p1kf_zero`**, `p1kf_zero_iff`: the same for every chart of the family, at every point;
* `p1kf_cls`: the solutions among the objects have arithmetic genus `0` and class `[ℙ¹]`;
  `p1kf_cov`: every solution is isomorphic to an object of a chart of the family;
* **`p1kf_sol`**: the conditions `P1hqSol` for `p1hiFam` and `p1keBd`, without hypotheses;
* **`p1kf_hyp`**: the conditions `P1hqHyp` of Theorem 1.12 from the comparisons of bundle charts.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

/-! ## 1. The charts at smooth centres -/

section Sm

variable (K : P1hsCen) {R : ℝ} (hR : 0 < R) {d : ℝ}

/-- The zeros of `∂̄_J u` form a closed set for the maps of a chart at a smooth centre. -/
lemma p1kf_sm_closed (x : p1ggcO K.C.W R) :
    IsClosed {y | (p1hsMap K R d x).dbar jStd y = 0} :=
  isClosed_of_closure_subset fun y hy => g5_eq_zero_of_mem_closure
    (g5_continuousAt_formAt_dbar jStd (p1hsU_contMDiffAt K.C x.down.1 y)) hy

/-- **On the charts at smooth centres the section vanishes only at solutions**, for every
radius. -/
theorem p1kf_sm_zero (x : p1ggcO K.C.W R) (h : p1hsK K hR x.down.1 = 0) :
    (p1hsMap K R d x).dbar jStd = 0 := by
  have h1 := p1ke_sm_rep K hR x
  rw [h] at h1
  refine p1ke_zero_of_rep (X := sphere3) h1 rfl sphere3_chartsOnto (p1kf_sm_closed K x)
    (R := fun y => Ring.inverse (ncM_localAddition.transport jStd (K.C.u y)
      (p1g20Sec K.C x.down.1 y))) (fun y v hv => ?_) fun y => rfl
  have h2 := p1oll_tr_inv (K.C.u y) (p1g20Sec K.C x.down.1 y) v
  rw [hv, map_zero] at h2
  exact h2.symm

end Sm

/-! ## 2. The family -/

variable {B : P1hiBase} {Q : P1hiExt B}

/-- **On every chart of the family the section vanishes only at the maps with `∂̄_J u = 0`.** -/
theorem p1kf_zero : ∀ (i : P1hiIdx B Q) (x : (p1hiFam i).O), (p1keBd i).g x = 0 →
    ((p1keBd i).toB.ob x).dbar jStd = 0
  | .sm u _ hR, x, h => p1kf_sm_zero (p1hiCen u) hR x
      (congrArg (fun v => ULift.down (Subtype.val v)) h)
  | .N _ h hc _, x, hx => p1kf_N_zero hc.fit h (ULift.down x) hx
  | .T _ h hc _, x, hx => p1kf_T_zero hc.fit B.T_hle B.T_hE h (ULift.down x) hx
  | .C _ h _ hc _, x, hx => p1kf_C_zero hc.fit h (ULift.down x) hx

/-- **The section vanishes exactly at the maps with `∂̄_J u = 0`.** -/
theorem p1kf_zero_iff (i : P1hiIdx B Q) (x : (p1hiFam i).O) : (p1keBd i).g x = 0 ↔
    ((p1keBd i).toB.ob x).dbar jStd = 0 := ⟨p1kf_zero i x, (p1keBd_ok i).hz0 x⟩

/-- The objects of the charts have arithmetic genus `0` and class `[ℙ¹]`. -/
theorem p1kf_mem (i : P1hiIdx B Q) (x : (p1hiFam i).O) :
    ((p1keBd i).toB.ob x).dom.arithGenus = 0 ∧
      P1soClass ((p1keBd i).toB.ob x).dom ((p1keBd i).toB.ob x).u :=
  p1hmZ_mem.1 ((p1hiFam i).obj x).2

/-- **The objects with `∂̄_J u = 0` are solutions of the class.** -/
theorem p1kf_cls (i : P1hiIdx B Q) (x : (p1hiFam i).O)
    (h : ((p1keBd i).toB.ob x).dbar jStd = 0) : P1soSol ((p1keBd i).toB.ob x) :=
  ⟨congrFun h, (p1kf_mem i x).1, (p1kf_mem i x).2⟩

variable (B Q) in
/-- **Every solution of the class is isomorphic to an object of a chart.** -/
theorem p1kf_cov (α : StableMap omS2 3 3 p1zfd) (h : P1soSol α) :
    ∃ (i : P1hiIdx B Q) (x : (p1hiFam i).O), Nonempty (((p1keBd i).toB.ob x).Iso α) := by
  obtain ⟨i, x, ⟨g⟩⟩ := p1hi_cov B Q ⟨α, p1hmZ_mem.2 ⟨h.genus, h.cls⟩⟩
  exact ⟨i, x, ⟨g.symm⟩⟩

variable (B Q) in
/-- **The conditions at the solutions hold for the family of charts of all stable maps** of genus
`0` with three marked points and class `[ℙ¹]`: the section of a chart vanishes only at solutions,
and every solution is isomorphic to an object of a chart. -/
theorem p1kf_sol : P1hqSol (p1hiFam (B := B) (Q := Q)) p1keBd where
  zero := p1kf_zero
  cls := p1kf_cls
  cov := p1kf_cov B Q

/-- **The conditions of Theorem 1.12 for the family**, from the comparison, with forms, of all pairs
of bundle charts and the comparison with the charts of small finite families at the solutions. -/
theorem p1kf_hyp (hQ : P1kcNk Q) (h : P1keLoc B Q)
    (hc : P1hqCmp (p1keBd (B := B) (Q := Q))) :
    P1hqHyp (p1hiFam (B := B) (Q := Q)) p1keBd where
  zh := p1ke_zh hQ h
  or := p1ke_or h.toSm
  sol := p1kf_sol B Q
  cmp := hc

/-- The conditions at the solutions hold for the tree charts `p1hiBase0`. -/
theorem p1kf_sol0 : P1hqSol (p1hiFam (B := p1hiBase0) (Q := p1hiExt0 p1hiBase0)) p1keBd :=
  p1kf_sol _ _

end GWMemoir
