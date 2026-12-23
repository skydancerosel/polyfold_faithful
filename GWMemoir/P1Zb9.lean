import GWMemoir.P1Zb8

/-!
# All pairs of bundle charts of two families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13 (p. 72) and
Proposition 3.39 (p. 98), for two families of charts.

* `p1zb_loc_node`: two nodal charts of two families at the nodal points;
* **`p1zb_loc_two`**: near every pair of points with isomorphic objects, the bundles of any two
  charts of two families correspond under a local strong bundle isomorphism which is the pull-back
  of `(0,1)`-forms.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {σ : P1zbSz} {ρ : P1zfRho} (S : P1zbSys σ ρ) {X Y : P1zbFam}
  (hX : P1zbAdm σ X) (hY : P1zbAdm σ Y) (HX : P1zbIn X) (HY : P1zbIn Y)

/-- **The nodal points of `N_s` and of `T_{j'}` are not isomorphic.** -/
theorem p1zb_NT_empty (s : Fin 3) (j : Fin X.nN) (j' : Fin Y.nT) (q : (p1g2Psi X.F (.N s j)).O)
    (q' : (p1g2Psi Y.F (.T j')).O) (hq : ¬ P1p12Gl X.F (.N s j) q)
    (hq' : ¬ P1p12Gl Y.F (.T j') q') :
    IsEmpty (StableMap.Iso (p1zfo X.F (.N s j) q) (p1zfo Y.F (.T j') q')) := by
  refine ⟨fun f => ?_⟩
  have ha : q.down.1.1 = 0 := not_not.1 hq
  have ha' : (p1off2Pt Y.E.CT Y.E.hle isCutoff_stdCutoff q'.down).1.1 = 0 := not_not.1 hq'
  have eN := (p1nfObj_zero_dom_u s (X.E.hRN s j) q.down ha).1
  have eT := p1TripObjF_dom_zero (p1tuLam (Y.E.hΛT j') (p1t1In q'.down)) (Y.E.hRT j')
    (p1off2Pt Y.E.CT Y.E.hle isCutoff_stdCutoff q'.down) ha'
  obtain ⟨v, hv⟩ : ∃ v : Fin 3, v ≠ p1NMain s := ⟨p1NGhost s 0, p1es_ghost0_ne_main s⟩
  have key : ∀ (l κ : ℂ) (hl : P1TripLam l κ) (V W : NodalSurface 3), V = p1NDom0 s →
      W = p1TripDom0F l κ hl → V.Iso W → False := by
    intro l κ hl V W eV eW g
    subst eV eW
    exact p1crs_N0_not_same s hv (P1crsSame.iso g.symm (p1crs_T0_same hl _ _))
  exact key _ _ (p1tuLam (Y.E.hΛT j') (p1t1In q'.down)) _ _ eN eT f.φ

include S hX hY in
/-- **Two nodal charts of two families at the nodal points** are comparable, with forms. -/
theorem p1zb_loc_node : ∀ (i : P1GIdx X.nN X.nT X.nC) (i' : P1GIdx Y.nN Y.nT Y.nC)
    (q : (p1zbW X HX i).O) (q' : (p1zbW Y HY i').O), ¬ P1p12Gl X.F i q → ¬ P1p12Gl Y.F i' q' →
    Nonempty (((p1zbW X HX i).ob q).Iso ((p1zbW Y HY i').ob q')) →
    P1zbLocAt (p1zbW X HX i) (p1zbW Y HY i') q q' := by
  rintro (_ | ⟨s, j⟩ | j | ⟨s, j⟩) (_ | ⟨s', j'⟩ | j' | ⟨s', j'⟩) q q' hq hq' hi
  · exact absurd trivial hq
  · exact absurd trivial hq
  · exact absurd trivial hq
  · exact absurd trivial hq
  · exact absurd trivial hq'
  · by_cases hs : s = s'
    · subst hs
      exact p1zb_loc_NN S hX hY HX HY s j j' q q' hi
    · obtain ⟨f⟩ := hi
      exfalso
      have aX := X.E.hEN s j
      have aY := Y.E.hEN s' j'
      rcases le_total Y.E.εN X.E.εN with h | h
      · have hc : 2 * X.E.εN + 2 * Y.E.εN ≤
            dist (p1Pt (X.E.cN s j) 0) (p1Pt (X.E.cN s j) 2) := by
          have := X.E.hdNN s j
          linarith
        exact (p1es_N_N_empty X.E.hA X.E.CT.δ X.E.CT.h0 X.E.CT.hmono X.E.hDN X.E.hG X.E.hσ
          X.E.CT.hδ0 isCutoff_stdCutoff X.E.h1 (X.E.hRN s j) (X.E.hSN s j) (Y.E.hRN s' j')
          (Y.E.hSN s' j') hs aX aY hc q q').false f
      · have hc : 2 * Y.E.εN + 2 * X.E.εN ≤
            dist (p1Pt (Y.E.cN s' j') 0) (p1Pt (Y.E.cN s' j') 2) := by
          have := Y.E.hdNN s' j'
          linarith
        exact (p1es_N_N_empty X.E.hA X.E.CT.δ X.E.CT.h0 X.E.CT.hmono X.E.hDN X.E.hG X.E.hσ
          X.E.CT.hδ0 isCutoff_stdCutoff X.E.h1 (Y.E.hRN s' j') (Y.E.hSN s' j') (X.E.hRN s j)
          (X.E.hSN s j) (Ne.symm hs) aY aX hc q' q).false f.symm
  · obtain ⟨f⟩ := hi
    exact ((p1zb_NT_empty (X := X) (Y := Y) s j j' q q' hq hq').false f).elim
  · exact p1zb_loc_NC S hX hY HX HY s j s' j' q q' hi
  · exact absurd trivial hq'
  · obtain ⟨f⟩ := hi
    exact ((p1zb_NT_empty (X := Y) (Y := X) s' j' j q' q hq' hq).false f.symm).elim
  · exact p1zb_loc_TT S hX hY HX HY j j' q q' hi
  · exact p1zb_loc_TC S hX hY HX HY j s' j' q q' hi
  · exact absurd trivial hq'
  · exact (p1zb_loc_NC S hY hX HY HX s' j' s j).symm q q' hi
  · exact (p1zb_loc_TC S hY hX HY HX j' s j).symm q q' hi
  · exact p1zb_loc_CC S hX hY HX HY s j s' j' q q' hi

include S hX hY in
/-- **All pairs of charts of two families are comparable**: near every pair of points with
isomorphic objects the bundles correspond under a local strong bundle isomorphism which is the
pull-back of `(0,1)`-forms in both directions. -/
theorem p1zb_loc_two (i : P1GIdx X.nN X.nT X.nC) (i' : P1GIdx Y.nN Y.nT Y.nC) :
    P1zbLoc (p1zbW X HX i) (p1zbW Y HY i') := by
  by_cases h : i = .sm
  · subst h
    by_cases h' : i' = .sm
    · subst h'
      exact p1zb_loc_smsm S hX hY HX HY
    · exact p1zb_loc_sm S hX hY HX HY i' h'
  · by_cases h' : i' = .sm
    · subst h'
      exact (p1zb_loc_sm S hY hX HY HX i h).symm
    · intro q q' hi
      by_cases hq : P1p12Gl X.F i q
      · exact p1zb_loc_glued S hX hY HX HY h h' q q' hq hi
      · refine p1zb_loc_node S hX hY HX HY i i' q q' hq (fun hq' => hq ?_) hi
        obtain ⟨f⟩ := hi
        exact p1zf_gl_of_iso2 (X := Y.toP1zfPack) (Y := X.toP1zfPack) f.symm hq'

end GWMemoir
