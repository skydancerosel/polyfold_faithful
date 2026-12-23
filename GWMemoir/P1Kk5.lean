import GWMemoir.P1Kk4
import GWMemoir.P1Kc2

/-!
# The space of all stable maps does not depend on the tree charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12,
Theorem 3.13 and Definition 3.26, for genus `0`, three marked points and `Q = ℙ¹ = S²`: the
families `p1hiFam` of charts for two choices `B`, `B'` of the tree charts and for any further
conditions `Q`, `Q'` on the radii which contain the bound at the second node of the chain.

* `p1kk_loc_sm`, `p1kk_loc_N`: the charts at smooth centres and those of type `N` of the two
  families are locally comparable at all pairs of isomorphic objects;
* `p1kk_loc_T`, `p1kk_loc_C`: those of the types `T` and `C` are locally comparable at the objects
  over the zero gluing parameter;
* `p1kkExt`: a bound of the radius on the chain as a further condition;
* **`p1kk_locT₂`**: the local transition property between the two families for all pairs of charts;
  at a pair of isomorphic objects the comparison is composed of one in the family for `B`, one
  between two charts of the type of the object, and one in the family for `B'`;
* **`p1kkTop_eq`**: the topology of the space of all stable maps does not depend on `B` and `Q`;
* **`p1kk_id_chart`**: the identity is an sc-diffeomorphism in the charts of the two families;
* `p1kk_top_base0`: every choice gives the topology of the choice `p1hiBase0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff stdCutoff isCutoff_stdCutoff)

variable {B B' : P1hiBase} {Q : P1hiExt B} {Q' : P1hiExt B'}

/-! ## 1. Charts of the same type -/

/-- **The charts at smooth centres** of the two families. -/
theorem p1kk_loc_sm (u u' : P1hsSm) {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') :
    P1hmLocT (p1hiFam (.sm u R hR : P1hiIdx B Q)) (p1hiFam (.sm u' R' hR' : P1hiIdx B' Q')) :=
  fun q q' hi => p1hs_loc (p1hiCen u) (p1hiCen u') hR hR' p1zfd q q' hi

/-- **The charts of type `N`** of the two families. -/
theorem p1kk_loc_N {D D' : P1hfDat} (h : P1hiNok B D) (hc : P1hiNc B D.r) (hq : Q.QN D)
    (h' : P1hiNok B' D') (hc' : P1hiNc B' D'.r) (hq' : Q'.QN D') :
    P1hmLocT (p1hiFam (.N D h hc hq : P1hiIdx B Q)) (p1hiFam (.N D' h' hc' hq' : P1hiIdx B' Q')) :=
  p1hk_NN_locT B.N_h1 B'.N_h1 p1mob8CT.hδ p1hi_ndtWt h h' hc.rad hc'.rad (p1hi_sub_N B h)
    (p1hi_sub_N B' h')

/-- **The charts of type `T`** of the two families at the objects over `a = 0`. -/
theorem p1kk_loc_T {D D' : P1hgDat} (h : P1hiTok B D) (hc : P1hiTc B D.r D.t) (hq : Q.QT D)
    (h' : P1hiTok B' D') (hc' : P1hiTc B' D'.r D'.t) (hq' : Q'.QT D')
    (q : (p1hgUnif B.CT B.T_hle B.T_hE B.T_h1 isCutoff_stdCutoff h).O)
    (q' : (p1hgUnif B'.CT B'.T_hle B'.T_hE B'.T_h1 isCutoff_stdCutoff h').O)
    (ha : q.down.1.1.2 = 0)
    (hi : Nonempty (StableMap.Iso ((p1hiFam (.T D h hc hq : P1hiIdx B Q)).obj q).1
      ((p1hiFam (.T D' h' hc' hq' : P1hiIdx B' Q')).obj q').1)) :
    P1hmLocAt (p1hiFam (.T D h hc hq : P1hiIdx B Q)) (p1hiFam (.T D' h' hc' hq' : P1hiIdx B' Q'))
      q q' :=
  p1kk2_locAt (C := B.CT) (C₀ := B'.CT₀) (hle := B.T_hle) (hE := B.T_hE) (h1 := B.T_h1)
    (hle' := B'.T_hle) (hE' := B'.T_hE) (h1' := B'.T_h1) (hβ := isCutoff_stdCutoff)
    (hδ := p1mob8CT.hδ) (hW := p1hi_ndtWt) B.T_hEc B'.T_hEc h h' hc.rad.neck hc'.rad.neck q q' ha
    hi

variable (B B') in
/-- **The charts of type `C`** of the two families at the objects over `a₁ = a₂ = 0`, for small
radii. -/
theorem p1kk_loc_C : ∃ ρ > 0, ∀ (Q : P1hiExt B) (Q' : P1hiExt B') (D D' : P1hhDat)
    (h : P1hhOK B.CC D) (hl : ∃ m, D.lab = p1cdTau m) (hc : P1hiCc B D.r) (hq : Q.QC D)
    (h' : P1hhOK B'.CC D') (hl' : ∃ m, D'.lab = p1cdTau m) (hc' : P1hiCc B' D'.r)
    (hq' : Q'.QC D') (q : (p1hhUnif B.CC isCutoff_stdCutoff h B.C_h1 B.C_hL).O)
    (q' : (p1hhUnif B'.CC isCutoff_stdCutoff h' B'.C_h1 B'.C_hL).O), D.r ≤ ρ → D'.r ≤ ρ →
      q.down.1.1.1 = 0 → q.down.1.1.2 = 0 →
      Nonempty (StableMap.Iso ((p1hiFam (.C D h hl hc hq : P1hiIdx B Q)).obj q).1
        ((p1hiFam (.C D' h' hl' hc' hq' : P1hiIdx B' Q')).obj q').1) →
      P1hmLocAt (p1hiFam (.C D h hl hc hq : P1hiIdx B Q))
        (p1hiFam (.C D' h' hl' hc' hq' : P1hiIdx B' Q')) q q' := by
  obtain ⟨ρ, hρ, key⟩ := p1kk4_locAt (C := B.CC) (C₀ := B'.CC₀) B.C_hσ B.C_h1 B.C_hL B'.C_hσ
    B'.C_h1 B'.C_hL p1hi_ndtWt isCutoff_stdCutoff
  refine ⟨ρ, hρ, fun Q Q' D D' h hl hc hq h' hl' hc' hq' q q' hr hr' h₁ h₂ hi => ?_⟩
  obtain ⟨m, hm⟩ := hl
  obtain ⟨m', hm'⟩ := hl'
  exact key D D' h h' hr hr' (by rw [hm, hm']; exact p1hv9_tau_ne m m') q q' h₁ h₂ hi

/-! ## 2. All pairs of charts -/

variable (B) in
/-- A bound of the radius on the chain, together with the bound at its second node, as a further
condition. -/
def p1kkExt {ρ : ℝ} (hρ : 0 < ρ) : P1hiExt B :=
  (p1kcExt B).and
    { QN := fun _ => True
      QT := fun _ => True
      QC := fun D => D.r ≤ ρ
      smN := (p1hiExt0 B).smN
      smT := (p1hiExt0 B).smT
      smC := p1hiSmC_of_rad B.CC (Q := fun r => r ≤ ρ) hρ fun _ _ h => h }

lemma p1kkExt_nk {ρ : ℝ} (hρ : 0 < ρ) : P1kcNk (p1kkExt B hρ) := p1kcNk_ext.and_left

lemma p1kkExt_le {ρ : ℝ} (hρ : 0 < ρ) {D : P1hhDat} (h : (p1kkExt B hρ).QC D) : D.r ≤ ρ := h.2

/-- An object with a ghost sphere with two marked points lies over `a = 0` in every chart of type
`T`. -/
lemma p1kk_zero_T {D : P1hgDat} (h : P1hiTok B D) {α : StableMap omS2 3 3 (B.CT.δ 0)}
    (hα : P1hcForm .trip α) (q : p1hgO B.CT isCutoff_stdCutoff D)
    (hi : Nonempty (α.Iso (p1hgObj h (p1hgParC B.T_hle B.T_hE q)))) : q.1.1.2 = 0 := by
  obtain ⟨D₁, h₁, z, -, -, hz, ⟨g⟩⟩ := p1hi_form_trip (C := B.CT) (hle := B.T_hle) (hE := B.T_hE)
    (hβ := isCutoff_stdCutoff) B.T_hσ B.T_h1 hα one_pos
  obtain ⟨f⟩ := hi
  have hz' : (p1hgParC B.T_hle B.T_hE z).x.1.1 = 0 := congrFun (congrArg Prod.snd hz) p1nbJ
  have ha := (p1hu3_type h₁ h _ _ (g.symm.trans f)).1 hz'
  exact funext fun j => by rw [p1nb_fin_eq j]; exact ha

/-- An object on the chain lies over `a₁ = a₂ = 0` in every chart of type `C`. -/
lemma p1kk_zero_C {D : P1hhDat} (h : P1hhOK B.CC D) {m : Fin 3}
    {α : StableMap omS2 3 3 (B.CC.δ 0)} (hα : P1hcForm (.chain m) α)
    (q : p1hhO B.CC isCutoff_stdCutoff D) (hi : Nonempty (α.Iso (p1hhObj h q))) :
    q.1.1.1 = 0 ∧ q.1.1.2 = 0 := by
  classical
  obtain ⟨D₁, h₁, z, -, -, -, hz, ⟨g⟩⟩ := p1hi_form_chain (C := B.CC) (hβ := isCutoff_stdCutoff)
    B.C_hL B.C_hσ hα one_pos
  obtain ⟨f⟩ := hi
  have e₁ : z.1.1.1 = 0 := congrArg Prod.fst hz
  have e₂ : z.1.1.2 = 0 := congrArg Prod.snd hz
  refine p1hv4_two h q ?_
  rw [← p1cd_nodes_ncard (g.symm.trans f).φ, p1hhObj_ncard, if_pos e₁, if_pos e₂]

/-- **The local transition property between the families of two choices of the tree charts**, for
all pairs of charts. -/
theorem p1kk_locT₂ (hQ : P1kcNk Q) (hQ' : P1kcNk Q') (i : P1hiIdx B Q) (j : P1hiIdx B' Q') :
    P1hmLocT (p1hiFam i) (p1hiFam j) := fun q q' hi => by
  obtain ⟨ρ, hρ, hC⟩ := p1kk_loc_C B B'
  obtain ⟨hg, hc⟩ := p1hmZ_mem.1 ((p1hiFam i).obj q).2
  obtain ⟨t, ht, -⟩ := p1hc_nf le_rfl p1mob8CT.hδ0 (p1mob8CT.hδ 0).le hg hc
  obtain ⟨s, -, cov⟩ := p1hi_hct_type B (p1kkExt B hρ)
  obtain ⟨s', -, cov'⟩ := p1hi_hct_type B' (p1kkExt B' hρ)
  obtain ⟨i₀, -, hi₀, x₀, ⟨f⟩⟩ := cov ((p1hiFam i).obj q) t ht
  obtain ⟨j₀, -, hj₀, y₀, ⟨g⟩⟩ := cov' ((p1hiFam i).obj q) t ht
  have L₁ := p1kc_locT₂ hQ (p1kkExt_nk hρ) i i₀ q x₀ ⟨f⟩
  have L₂ := p1kc_locT₂ (p1kkExt_nk hρ) hQ' j₀ j y₀ q' (hi.map fun k => g.symm.trans k)
  have hm : Nonempty (StableMap.Iso ((p1hiFam i₀).obj x₀).1 ((p1hiFam j₀).obj y₀).1) :=
    ⟨f.symm.trans g⟩
  have L : P1hmLocAt (p1hiFam i₀) (p1hiFam j₀) x₀ y₀ := by
    cases t with
    | sm =>
      cases i₀ <;> first | exact hi₀.elim | skip
      cases j₀ <;> first | exact hj₀.elim | skip
      exact p1kk_loc_sm _ _ _ _ x₀ y₀ hm
    | nod s =>
      cases i₀ <;> first | exact hi₀.elim | skip
      cases j₀ <;> first | exact hj₀.elim | skip
      exact p1kk_loc_N _ _ _ _ _ _ x₀ y₀ hm
    | trip =>
      cases i₀ <;> first | exact hi₀.elim | skip
      cases j₀ <;> first | exact hj₀.elim | skip
      exact p1kk_loc_T _ _ _ _ _ _ x₀ y₀ (p1kk_zero_T _ ht x₀.down ⟨f⟩) hm
    | chain m =>
      cases i₀ <;> first | exact hi₀.elim | skip
      cases j₀ <;> first | exact hj₀.elim | skip
      rename_i D h hl hc hq D' h' hl' hc' hq'
      obtain ⟨h₁, h₂⟩ := p1kk_zero_C h ht x₀.down ⟨f⟩
      exact hC _ _ D D' h hl hc hq h' hl' hc' hq' x₀ y₀ (p1kkExt_le hρ hq) (p1kkExt_le hρ hq') h₁
        h₂ hm
  exact (P1hmLocAt.trans L₁ L).trans L₂

/-- **The local transition property between the families of two choices of the tree charts**, in the
category of all stable maps. -/
theorem p1kk_loc₂ (hQ : P1kcNk Q) (hQ' : P1kcNk Q') (i : P1hiIdx B Q) (j : P1hiIdx B' Q') :
    T4gLocalTrans p1hmZOb p1hmZ_haut (p1hiFam i) (p1hiFam j) :=
  p1hm_localTrans_iff.2 (p1kk_locT₂ hQ hQ' i j)

/-! ## 3. The topology and the smooth structure -/

/-- **The topology of the space of all stable maps does not depend on the tree charts** and on the
further conditions. -/
theorem p1kkTop_eq (hQ : P1kcNk Q) (hQ' : P1kcNk Q') : p1kcTop B Q = p1kcTop B' Q' :=
  p1hmTop_eq (p1hi_cov B Q) (p1hi_cov B' Q') (p1kk_loc₂ hQ hQ') (p1kk_loc₂ hQ' hQ)

/-- **The identity of `Z` in the charts of the families of two choices of the tree charts** is given
by sc-diffeomorphisms between open sets. -/
theorem p1kk_id_chart (hQ : P1kcNk Q) (hQ' : P1kcNk Q') (i : P1hiIdx B Q) (j : P1hiIdx B' Q')
    (q : (p1hiFam i).O) (q' : (p1hiFam j).O) (h : p1hmπ p1hiFam i q = p1hmπ p1hiFam j q') :
    ∃ (V : Set (p1hiFam i).O) (τ : (p1hiFam i).O → (p1hiFam j).O)
      (g : (p1hiFam j).O → (p1hiFam i).O), IsOpen V ∧ q ∈ V ∧ τ q = q' ∧
      (p1hiFam i).P.IsScDiffeoOn (p1hiFam j).P τ g V (τ '' V) ∧
      ∀ x ∈ V, p1hmπ p1hiFam i x = p1hmπ p1hiFam j (τ x) := by
  obtain ⟨V, τ, g, hV, hq, h1, h2, h3⟩ := p1kk_locT₂ hQ hQ' i j q q' (p1hm_π_iff.1 h)
  exact ⟨V, τ, g, hV, hq, h1, h3, fun x hx => p1hm_π_iff.2 (h2 x hx)⟩

/-- **Every choice of the tree charts gives the topology of the choice `p1hiBase0`**, with no
hypothesis on the choice. -/
theorem p1kk_top_base0 (B : P1hiBase) : p1kcTop B (p1kcExt B) = p1kcTop p1hiBase0 p1kcExt0 :=
  p1kkTop_eq p1kcNk_ext p1kcNk0

end GWMemoir
