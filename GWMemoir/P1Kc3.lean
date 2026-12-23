import GWMemoir.P1Kc2
import GWMemoir.P1Kb4

/-!
# The condition for the natural orientation on a chart at a triple point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(p. 101), for genus `0`, three marked points and `Q = ℙ¹ = S²`: the hypothesis of `p1kc_or`
(`GWMemoir.P1Kc2`), the comparison of the bundle over a chart with the bundles over the smooth
charts, holds for charts of the family.

* **`p1kc_or_T`**: `P1hpOr` for the bundle data over a chart of type `T` with the bound `P1kbRad` of
  the radius;
* **`p1kc_exists_T`**: there are such charts in the family, for every choice of the tree charts and
  every cross-ratio `κ₀ ≠ 0, 1`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

variable {B : P1hiBase}

/-- **The condition for the natural orientation over a chart of type `T`.** -/
theorem p1kc_or_T {Q : P1hiExt B} {D : P1hgDat} (h : P1hiTok B D) (hc : P1hiTc B D.r D.t)
    (hq : Q.QT D) (hr : P1kbRad B.CT D.r) :
    P1hpOr (p1hyBd hc.fit B.T_hle B.T_hE B.T_h1 h p1hmZ_haut (p1hi_sub_T B h)).toB :=
  p1kc_or (Q := Q) (.T D h hc hq)
    (p1hyBd hc.fit B.T_hle B.T_hE B.T_h1 h p1hmZ_haut (p1hi_sub_T B h)) fun u _ hR =>
      p1kb_Tsm B.T_hle B.T_hE B.T_hEc B.T_h1 hc.fit h hr p1hmZ_haut (p1hi_sub_T B h)
        (p1hiCen u) hR

/-- **There are charts of type `T` in the family with this bound**, for every cross-ratio. -/
theorem p1kc_exists_T (B : P1hiBase) {κ₀ : ℂ} (k0 : κ₀ ≠ 0) (k1 : κ₀ ≠ 1) : ∃ D : P1hgDat,
    D.κ₀ = κ₀ ∧ P1hiTok B D ∧ P1hiTc B D.r D.t ∧ P1kbRad B.CT D.r := by
  obtain ⟨r, hr, hT⟩ := p1hi_exists_Tc B
  obtain ⟨r', hr', hK⟩ := p1kb_exists_rad B.CT B.T_hle B.T_h1
  obtain ⟨l, t, ht, hlam⟩ := p1hg_exists_lam k0 k1
  obtain ⟨D, -, hD, -, -, hk, hb, -⟩ := p1hu_exists_chart_at B.CT B.T_h1
    (P1hdTw.of twoSpheres p1Std)
    (hlam κ₀ (Metric.mem_closedBall_self ht.le)) p1hf_std_area.1 p1hf_std_area.2 (lt_min hr hr')
  have h0 : 0 < min D.t 1 := lt_min D.tpos one_pos
  exact ⟨p1hyDat D D.pos D.spos h0, hk,
    p1hy_ok_mono hD D.pos D.spos h0 le_rfl le_rfl (min_le_left _ _),
    hT _ (hb.trans (min_le_left _ _)) _ (min_le_right _ _), hK.mono (hb.trans (min_le_right _ _))⟩

end GWMemoir
