import GWMemoir.P1Kk11
import GWMemoir.P1Kd18

/-!
# The bundles with forms over two choices of the tree charts are locally comparable

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (Proposition 3.39) and
Theorem 1.8.  Let `B`, `B'` be two choices of the tree charts of the types `N`, `T`, `C`, and `Q`,
`Q'` conditions on the radii.  Every stable map of the class `[ℙ¹]` lies in a chart of the family of
`(B, Q)` and in a chart of the family of `(B', Q')` whose bundles with forms are locally comparable
at this map (`p1kk12_mid`): two charts at smooth centres, or two charts with the same twist.  With
the comparison of all pairs of charts for one choice this gives the comparison of all pairs of
charts of the two families.

* `p1kk12_mid`: the two charts;
* **`p1kk_bd_loc`**: the bundles over all charts of the two families are locally comparable at every
  pair of isomorphic objects, for all conditions which contain the bounds of the radii;
* **`p1kk_bd_loc_all`**: the same for the conditions `p1kdAll`, for all `B`, `B'`, without
  hypotheses.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open GWMemoir.Neck (IsCutoff stdCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

variable {B B' : P1hiBase}

/-- **Every stable map lies in two charts of the two families with comparable bundles.** -/
theorem p1kk12_mid (Q : P1hiExt B) (Q' : P1hiExt B') (α : p1hmZCat.Obj) :
    ∃ (i : P1hiIdx B Q) (j : P1hiIdx B' Q') (x : (p1hiFam i).O) (y : (p1hiFam j).O),
      Nonempty (StableMap.Iso α.1 ((p1hiFam i).obj x).1) ∧
      Nonempty (StableMap.Iso α.1 ((p1hiFam j).obj y).1) ∧
      P1zbLocAt (p1keBd i).toB (p1keBd j).toB x y := by
  obtain ⟨hg, hc⟩ := p1hmZ_mem.1 α.2
  obtain ⟨t, ht, -⟩ := p1hc_nf le_rfl p1mob8CT.hδ0 (p1mob8CT.hδ 0).le hg hc
  cases t with
  | sm =>
    obtain ⟨u, hu⟩ := p1hs_countable
    have hn : α.1.dom.nodes = ∅ := by
      obtain ⟨D, x₀, hd, U, ⟨F⟩⟩ := ht
      cases hd
      have h1 := F.φ.nodes
      have h2 : (U.toMap (P1hcDom.stable P1hcDom.sm)).dom.nodes = ∅ := rfl
      rw [h2] at h1
      exact image_eq_empty.1 h1
    obtain ⟨n, m, z, hz⟩ := hu p1zfd α.1 hg hn hc p1mob8CT.δ p1mob8CT.h0 p1mob8CT.hmono
    exact ⟨.sm (u n) (m + 1) (Nat.cast_add_one_pos m), .sm (u n) (m + 1) (Nat.cast_add_one_pos m),
      z, z, hz, hz, p1hsB_loc (p1hiCen (u n)) (p1hiCen (u n)) (Nat.cast_add_one_pos m)
        (Nat.cast_add_one_pos m) p1zfd z z ⟨StableMap.Iso.refl _⟩⟩
  | nod s =>
    have q : ∀ (B : P1hiBase) (Q : P1hiExt B), P1hiSmN (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0
        B.CN.hmono (p1nb_dense B.CN) fun D => P1hiNc B D.r ∧ Q.QN D := fun B Q => by
      obtain ⟨r, hr, h⟩ := p1hi_exists_Nc B
      exact (p1hiSmN_of_rad _ _ _ _ _ (Q := P1hiNc B) hr fun r _ k => h r k).and _ _ _ _ _ Q.smN
    obtain ⟨D, D', h, h', x, x', ⟨hc, hq⟩, ⟨hc', hq'⟩, hA, hl, hx, hx', hη, f, f'⟩ :=
      p1kk11_jointN (p1nb_isStdNeck B.CN) (p1nb_isStdNeck B'.CN) B.CN.h0 B.CN.hmono
        (p1nb_dense B.CN) (p1nb_dense B'.CN) (p1nb_glueCharts B.CN) (p1nb_glueCharts B'.CN)
        (p1nb_sigDisc B.CN) (p1nb_sigDisc B'.CN) B.N_h1 B'.N_h1 B.CN.hδ0 B.CN.hδ
        (p1hi_ndtWt : P1ndtWt B.CN.δ 1 Real.pi) isCutoff_stdCutoff (q B Q) (q B' Q') ht
    exact ⟨.N D h hc hq, .N D' h' hc' hq', ULift.up x, ULift.up x', f, f',
      p1kk8_locN (C := B.CN) (C₀ := B'.CN₀) h h' hA hl hc.fit hc'.fit rfl rfl
        (haut := p1hmZ_haut) (haut' := p1hmZ_haut) (p1hi_sub_N B h) (p1hi_sub_N B' h') B.N_h1
        B'.N_h1 (p1hi_ndtWt : P1ndtWt B.CN.δ 1 Real.pi) (ULift.up x) (ULift.up x') hx hx' hη⟩
  | trip =>
    have q : ∀ (B : P1hiBase) (Q : P1hiExt B),
        P1hiSmT B.CT fun D => P1hiTc B D.r D.t ∧ Q.QT D := fun B Q => by
      obtain ⟨r, hr, h⟩ := p1hi_exists_Tc B
      exact (p1hiSmT_of_rad B.CT (Q := P1hiTc B) hr one_pos fun r t _ k _ k' => h r k t k').and _
        Q.smT
    obtain ⟨D, D', h, h', x, x', ⟨hc, hq⟩, ⟨hc', hq'⟩, hA, hl, hκ, hx, hx', hη, f, f'⟩ :=
      p1kk11_jointT (C := B.CT) (C₀ := B'.CT₀) B.T_hle B.T_hE B.T_hσ B.T_h1 B'.T_hle B'.T_hE
        B'.T_hEc B'.T_h1 (p1hi_ndtWt : P1ndtWt B.CT.δ 1 Real.pi) isCutoff_stdCutoff
        (q B Q) (q B' Q') ht
    exact ⟨.T D h hc hq, .T D' h' hc' hq', ULift.up x, ULift.up x', f, f',
      p1kk9_locT (C := B.CT) (C₀ := B'.CT₀) (hle := B.T_hle) (hE := B.T_hE) (hle' := B'.T_hle)
        (hE' := B'.T_hE) h h' hA hl hκ hc.fit hc'.fit B.T_h1 B'.T_h1 (haut := p1hmZ_haut)
        (haut' := p1hmZ_haut) (p1hi_sub_T B h) (p1hi_sub_T B' h') B.T_hEc B'.T_hEc
        (p1hi_ndtWt : P1ndtWt B.CT.δ 1 Real.pi) (ULift.up x) (ULift.up x') (congrArg Prod.snd hx)
        (hx'.trans hx.symm) hη⟩
  | chain m =>
    have q : ∀ (B : P1hiBase) (Q : P1hiExt B),
        P1hiSmC B.CC fun D => P1hiCc B D.r ∧ Q.QC D := fun B Q => by
      obtain ⟨r, hr, h⟩ := p1hi_exists_Cc B
      exact (p1hiSmC_of_rad B.CC (Q := P1hiCc B) hr fun r _ k => h r k).and _ Q.smC
    obtain ⟨D, D', h, h', x, x', ⟨hc, hq⟩, ⟨hc', hq'⟩, hA, hl, hlm, hx, hx', hη, f, f'⟩ :=
      p1kk11_jointC (C := B.CC) (C₀ := B'.CC₀) B.C_hL B.C_hσ B.C_h1 B'.C_hL B'.C_hσ B'.C_h1
        (p1hi_ndtWt : P1ndtWt B.CC.δ 1 Real.pi) isCutoff_stdCutoff (q B Q) (q B' Q') ht
    exact ⟨.C D h ⟨m, hlm⟩ hc hq, .C D' h' ⟨m, hl.trans hlm⟩ hc' hq', ULift.up x, ULift.up x', f,
      f', p1kk10_locC (C := B.CC) (C₀ := B'.CC₀) h h' hA hl hc.fit hc'.fit (haut := p1hmZ_haut)
        (haut' := p1hmZ_haut) (p1hi_sub_C B h) (p1hi_sub_C B' h') B.C_hσ B'.C_hσ
        (p1hi_ndtWt : P1ndtWt B.CC.δ 1 Real.pi) (ULift.up x) (ULift.up x') hx hx' hη⟩

variable {Q : P1hiExt B} {Q' : P1hiExt B'}

/-- **The bundles with forms over all charts of the families of two choices of the tree charts are
locally comparable** at every pair of isomorphic objects, for all conditions which contain the
bounds of the radii. -/
theorem p1kk_bd_loc (hQ : P1kdEx Q) (hQ' : P1kdEx Q') (i : P1hiIdx B Q) (j : P1hiIdx B' Q') :
    P1zbLoc (p1keBd i).toB (p1keBd j).toB := by
  intro q q' hi
  obtain ⟨i₀, j₀, x, y, ⟨f⟩, ⟨g⟩, L⟩ := p1kk12_mid Q Q' ((p1hiFam i).obj q)
  exact ((p1kd18_loc hQ i i₀ q x ⟨f⟩).trans L).trans
    (p1kd18_loc hQ' j₀ j y q' (hi.map fun k => g.symm.trans k))

/-- **The comparison for the conditions `p1kdAll`**, for all choices of the tree charts. -/
theorem p1kk_bd_loc_all (B B' : P1hiBase) (i : P1hiIdx B (p1kdAll B))
    (j : P1hiIdx B' (p1kdAll B')) : P1zbLoc (p1keBd i).toB (p1keBd j).toB :=
  p1kk_bd_loc (p1kdEx_all B) (p1kdEx_all B') i j

end GWMemoir
