import GWMemoir.P1Kg3
import GWMemoir.P1Kg4
import GWMemoir.P1Kg5
import GWMemoir.P1Kf2
import GWMemoir.P1Hq10
import GWMemoir.P1UnA8

/-!
# The common family of charts and the small finite families at the solutions

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12, Theorem 2.55 and
Proposition 3.39 (p. 98).

At every nodal solution `α` of `∂̄_J u = 0` in the class `[ℙ¹]` there are a small family with a chart
centred at `α` and a chart of the common family with the corresponding constant twist, and the
second is a part of the first one: `p1kg_near_N`, `p1kg_near_T`, `p1kg_near_C`.  All small families
are comparable with each other, and so are, by the hypothesis `P1keLoc`, all charts of the common
family.  Hence

* **`p1kg_cmp`**: the charts of the common family are comparable, at the solutions, to the charts of
  all small families (`P1hqCmp`);
* **`p1kg_hyp`**: the conditions `P1hqHyp` for the common family, from the comparison of its bundle
  charts alone.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. Normal forms of the centres -/

lemma p1kg_nnf {k : ℕ} {d : ℝ} (β : StableMap omS2 3 k d) {s : Fin 3} {c : p1Conf3}
    (h : β.dom = p1NDom0 s) (hu : HEq β.u (p1NCentreU c)) : P1ClsNNF β s c := by
  obtain ⟨dom, u⟩ := β
  change dom = _ at h
  subst h
  exact ⟨NodalSurface.Iso.refl _, fun x => (congrFun (eq_of_heq hu) x).symm⟩

lemma p1kg_tnf {k : ℕ} {d : ℝ} (β : StableMap omS2 3 k d) {l κ : ℂ} {hl : P1TripLam l κ}
    {c : p1Conf3} (h : β.dom = p1TripDom0F l κ hl) (hu : HEq β.u (p1NCentreU c)) :
    P1ClsTNF β l κ hl c := by
  obtain ⟨dom, u⟩ := β
  change dom = _ at h
  subst h
  exact ⟨NodalSurface.Iso.refl _, fun x => (congrFun (eq_of_heq hu) x).symm⟩

lemma p1kg_cnf {k : ℕ} {d : ℝ} (β : StableMap omS2 3 k d) {m : Fin 3} {c : p1Conf3}
    (h : β.dom = chain3Dom (p1cdTau m))
    (hu : HEq β.u fun x => p1Mob c (ntCentre3.fold x)) : P1ClsCNF β m c := by
  obtain ⟨dom, u⟩ := β
  change dom = _ at h
  subst h
  exact ⟨NodalSurface.Iso.refl _, fun x => (congrFun (eq_of_heq hu) x).symm⟩

/-! ## 2. The charts at the nodal solutions -/

local notation "B₀" => p1hiBase0

/-- **A chart of the common family through `α` which is a part of a chart of a small family.** -/
def P1kgNear (Q : P1hiExt B₀) (σ : P1zbSz) (α : StableMap omS2 3 3 p1zfd) : Prop :=
  ∃ (Y : P1zbFam) (_ : P1zbAdm σ Y) (HY : P1zbIn Y) (y : P1GIdx Y.nN Y.nT Y.nC)
    (i : P1hiIdx B₀ Q) (z : (p1keBd i).toB.O),
    P1kgIncl (p1zbW Y HY y) (p1keBd i).toB ∧ Nonempty (α.Iso ((p1keBd i).toB.ob z))

variable (Q : P1hiExt B₀) {σ : P1zbSz} {ρ : P1zfRho} (S : P1zbSys σ ρ) (X : P1zbFam)
  {α : StableMap omS2 3 3 p1zfd}

include S X in
theorem p1kg_near_N {s : Fin 3} {c : p1Conf3} (hα : P1ClsNNF α s c) : P1kgNear Q σ α := by
  obtain ⟨r, ε, hr0, hR, hS, hE, hd, hr, hY⟩ := p1kg_exists_YN X σ c
  obtain ⟨D, h, hc, hq, hA, hl, hDr, -⟩ := p1kg_idx_N Q c hr0 s
  have hT : ∀ y, D.A.c y = c := fun y => by rw [hA]; rfl
  refine ⟨p1kgYN X c r ε hR hS hE hd hr, hY, S.in hY, .N s (0 : Fin 1), .N D h hc hq,
    ULift.up (p1hfO0 (p1nb_isStdNeck (B₀).CN) (B₀).CN.δ (B₀).CN.h0 (B₀).CN.hmono
      (p1nb_dense (B₀).CN) (p1nb_glueCharts (B₀).CN) (p1nb_sigDisc (B₀).CN) (B₀).CN.hδ0
      isCutoff_stdCutoff D), ?_, ?_⟩
  · exact p1kg_N (S.in hY) s (0 : Fin 1) hc.fit p1hiBase0_charts.1 h (B₀).N_h1 (p1hi_sub_N B₀ h) hT hl hDr
  · obtain ⟨e1, e2⟩ := p1hfObj_centre (hG := p1nb_glueCharts (B₀).CN)
      (hσ := p1nb_sigDisc (B₀).CN) (hδ0 := (B₀).CN.hδ0) (hβ := isCutoff_stdCutoff) h
    subst hl
    refine p1cls_iso_N hα (p1kg_nnf _ e1 ?_) rfl rfl
    rw [hA] at e2
    exact e2

include S X in
theorem p1kg_near_T {l κ : ℂ} {hl : P1TripLam l κ} {c : p1Conf3} (hα : P1ClsTNF α l κ hl c) :
    P1kgNear Q σ α := by
  obtain ⟨t, r, ε, hr0, ht, ht1, hΛ, hR, hS, hE, hr, hY⟩ := p1kg_exists_YT X σ hl c
  obtain ⟨D, h, hc, hq, hA, e1, e2, hDr, hDt, hDs⟩ :=
    p1kg_idx_T Q c (lt_min (lt_min hr0 ht) one_pos) hl
  have hT : ∀ y, D.A.c y = c := fun y => by rw [hA]; rfl
  refine ⟨p1kgYT X l κ c t r ε ht ht1 hΛ hR hS hE hr, hY, S.in hY, .T (0 : Fin 1), .T D h hc hq,
    ULift.up (p1hgO0 (B₀).CT isCutoff_stdCutoff D), ?_, ?_⟩
  · exact p1kg_T (S.in hY) (0 : Fin 1) hc.fit (B₀).T_hle (B₀).T_hE (B₀).T_h1 h p1hmZ_haut (p1hi_sub_T B₀ h)
      hT e1 e2 (hDr.trans ((min_le_left _ _).trans (min_le_left _ _)))
      (by
        rw [e2]
        exact ball_subset_ball (hDt.trans ((min_le_left _ _).trans (min_le_right _ _))))
      (hDs.trans (min_le_right _ _))
  · subst e1 e2
    obtain ⟨g1, g2⟩ := p1hgUnif_centre (B₀).CT (B₀).T_hle (B₀).T_hE (B₀).T_h1 isCutoff_stdCutoff h hl
    refine p1cls_iso_T hα (p1kg_tnf _ g1 ?_) rfl
    rw [hA] at g2
    exact g2

include S X in
theorem p1kg_near_C {m : Fin 3} {c : p1Conf3} (hα : P1ClsCNF α m c) : P1kgNear Q σ α := by
  obtain ⟨r, hr0, hR, hD, hr, hY⟩ := p1kg_exists_YC X σ c
  obtain ⟨D, h, hc, hq, hA, hl, hDr, -⟩ := p1kg_idx_C Q c hr0 m
  have hT : ∀ y, D.A.c y = c := fun y => by rw [hA]; rfl
  refine ⟨p1kgYC X c r hR hD hr, hY, S.in hY, .C m (0 : Fin 1), .C D h ⟨m, hl⟩ hc hq,
    ULift.up (p1hhO0 (B₀).CC isCutoff_stdCutoff D), ?_, ?_⟩
  · exact p1kg_C (S.in hY) m (0 : Fin 1) hc.fit h hT hl hDr (p1hi_sub_C B₀ h)
  · obtain ⟨g1, g2⟩ := p1hhObj_centre (hβ := isCutoff_stdCutoff) h
    rw [hl] at g1
    refine p1cls_iso_C hα (p1kg_cnf _ g1 ?_) rfl
    rw [hA] at g2
    exact g2

/-! ## 3. The comparison -/

variable {Q}

/-- **The charts of the common family are comparable, at the solutions, to the charts of all small
families**, if the charts of the common family are comparable with each other. -/
theorem p1kg_cmp (hL : P1keLoc B₀ Q) : P1hqCmp (p1keBd (B := B₀) (Q := Q)) := by
  obtain ⟨σ, ρ, S⟩ := p1zb_exists_sys
  refine ⟨σ, fun X hX HX i z j w hz hi => ?_⟩
  -- the comparison through a part of a chart of a small family
  have key : P1kgNear Q σ ((p1keBd i).toB.ob z) →
      P1zbLocAt (p1keBd i).toB (p1zbW X HX j) z w := by
    rintro ⟨Y, hY, HY, y, i₀, z₀, ⟨h1, h2⟩, h3⟩
    obtain ⟨x, h4⟩ := h2 z₀
    have h5 : Nonempty (((p1zbW Y HY y).ob x).Iso ((p1zbW X HX j).ob w)) := by
      obtain ⟨f⟩ := h3
      obtain ⟨g⟩ := h4
      obtain ⟨k⟩ := hi
      exact ⟨g.trans (f.symm.trans k)⟩
    exact ((hL i i₀ z z₀ h3).trans (h1 x z₀ h4).symm).trans
      (p1zb_loc_two S hY hX HY HX y j x w h5)
  have hs := p1kf_cls i z hz
  rcases (p1so_nf_iff_of_unif p1ua_unif le_rfl).1 hs with (⟨p, hp⟩ | ⟨s, c, hc⟩) |
    (⟨l, κ, hl, c, hc⟩ | ⟨m, c, hc⟩)
  · obtain ⟨u, R, hR, y, hy⟩ := p1kc_cov_sm (B := B₀) (Q := Q) ((p1hiFam i).obj z) ⟨hp.choose⟩
    have h5 : Nonempty (((p1zbW X HX j).ob w).Iso ((p1hsB (p1hiCen u) hR p1zfd).ob y)) := by
      obtain ⟨f⟩ := hi
      obtain ⟨g⟩ := hy
      exact ⟨f.symm.trans g⟩
    exact (hL i (.sm u R hR) z y hy).trans (p1hp_loc_all S hX HX j (p1hiCen u) hR w y h5).symm
  · exact key (p1kg_near_N Q S X hc)
  · exact key (p1kg_near_T Q S X hc)
  · exact key (p1kg_near_C Q S X hc)

/-- **All conditions `P1hqHyp` on the common family**, from the comparison of its bundle charts. -/
theorem p1kg_hyp (hQ : P1kcNk Q) (hL : P1keLoc B₀ Q) :
    P1hqHyp (p1hiFam (B := B₀) (Q := Q)) p1keBd := p1kf_hyp hQ hL (p1kg_cmp hL)

end GWMemoir
