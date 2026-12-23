import GWMemoir.P1Kd17
import GWMemoir.P1Ke4

/-!
# The comparison of all pairs of bundle charts of the family

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), Theorem 2.55 (pp. 57–60), §2.6 and Proposition 3.39.

The bundles with forms over all charts of the family of the category of all stable maps of the class
— at smooth centres, at the nodal centres, at the triple points and on the chain — are locally
comparable at every pair of isomorphic objects: the unique isomorphisms pull back the
`(0,1)`-forms by local strong bundle isomorphisms over the local sc-diffeomorphisms of the bases.

* `P1kdCb B r`: the bound of the radius for the charts on the chain of the family; `p1kdExt B`: all
  bounds of the radii of the pairs with a chart on the chain, as a further condition;
* **`p1kdAll B`**: all bounds of the radii together; `P1kdEx Q`, `p1kdEx_all`: a further condition
  which contains them;
* **`p1kd18_Csm`**, **`p1kd18_CN`**, **`p1kd18_CT`**, **`p1kd18_CC`**: the pairs with a chart on the
  chain;
* **`p1kd18_loc`**, **`p1kd18_loc_all`**: `P1keLoc B Q`, the comparison of all pairs of the family;
* `p1kd_zh_all`, `p1kd_all`: the conditions on the family which follow from it;
* `p1kd18_exists_C`: charts on the chain with all three labels satisfy all bounds.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The bounds of the radii -/

/-- The bound of the radius for the fibre maps between the charts of the types `C` and `N`. -/
abbrev P1kdNb (B : P1hiBase) (r : ℝ) : Prop :=
  P1kdRn B.CC B.C_h1 (p1nb_isStdNeck B.CN) (p1nb_dense B.CN) r

/-- **The bound of the radius for the charts on the chain** of the family. -/
structure P1kdCb (B : P1hiBase) (r : ℝ) : Prop where
  rc : P1kdRc B.CC B.C_hσ B.C_h1 r
  rn : P1kdNb B r
  rt : P1kdRg B.CT B.CC₀ r

variable {B : P1hiBase} {Q Q' : P1hiExt B}

lemma P1kdCb.mono {r r' : ℝ} (h : P1kdCb B r) (hr : r' ≤ r) : P1kdCb B r' :=
  ⟨h.rc.mono hr, h.rn.mono hr, h.rt.mono hr⟩

variable (B) in
lemma p1kd18_exists_n : ∃ r > 0, P1kdNb B r :=
  p1kd14_exists_rad (C := B.CC) (h1 := B.C_h1) (hA := p1nb_isStdNeck B.CN)
    (hD := p1nb_dense B.CN) B.C_hσ (p1nb_glueCharts B.CN) B.N_h1

variable (B) in
lemma p1kd18_exists_t : ∃ r > 0, P1kdRg B.CT B.CC₀ r :=
  p1kd8_exists_rad B.C_h1 B.T_h1 B.C_hσ

variable (B) in
/-- **The bound holds for all small radii.** -/
theorem p1kd18_exists_rad : ∃ r > 0, P1kdCb B r := by
  obtain ⟨r₁, k₁, H₁⟩ := p1kd17_exists_rad (hσ := B.C_hσ) (h1 := B.C_h1) B.C_hL
    (p1hi_ndtWt : P1ndtWt B.CC.δ 1 Real.pi)
  obtain ⟨r₂, k₂, H₂⟩ := p1kd18_exists_n B
  obtain ⟨r₃, k₃, H₃⟩ := p1kd18_exists_t B
  exact ⟨min r₁ (min r₂ r₃), lt_min k₁ (lt_min k₂ k₃), H₁.mono (min_le_left _ _),
    H₂.mono ((min_le_right _ _).trans (min_le_left _ _)),
    H₃.mono ((min_le_right _ _).trans (min_le_right _ _))⟩

variable (B) in
/-- **The bounds of the radii for the pairs with a chart on the chain**, as a further condition. -/
def p1kdExt : P1hiExt B where
  QN D := P1kdNb B D.r
  QT D := P1kdRg B.CT B.CC₀ D.r
  QC D := P1kdCb B D.r
  smN := by
    obtain ⟨r, hr, h⟩ := p1kd18_exists_n B
    exact p1hiSmN_of_rad _ _ _ _ _ (Q := P1kdNb B) hr fun r' _ h' => h.mono h'
  smT := by
    obtain ⟨r, hr, h⟩ := p1kd18_exists_t B
    exact p1hiSmT_of_rad B.CT (Q := fun r _ => P1kdRg B.CT B.CC₀ r) hr one_pos
      fun r' _ _ h' _ _ => h.mono h'
  smC := by
    obtain ⟨r, hr, h⟩ := p1kd18_exists_rad B
    exact p1hiSmC_of_rad B.CC (Q := P1kdCb B) hr fun r' _ h' => h.mono h'

variable (B) in
/-- **All bounds of the radii together**: the conjunction of `p1kcExt B`, `p1kaExt B`, `p1keExtT B`
(these three are `p1keExt B`), of `p1kbExt B` and of `p1kdExt B`. -/
def p1kdAll : P1hiExt B := (p1keExt B).and ((p1kbExt B).and (p1kdExt B))

/-- **A further condition which contains all bounds of the radii.** -/
structure P1kdEx (Q : P1hiExt B) : Prop where
  nk : P1kcNk Q
  eN : P1kaEN Q
  eT : P1kbET Q
  dN : ∀ D, Q.QN D → P1kdNb B D.r
  dT : ∀ D, Q.QT D → P1kdRg B.CT B.CC₀ D.r
  dC : ∀ D, Q.QC D → P1kdCb B D.r

variable (B) in
theorem p1kdEx_all : P1kdEx (p1kdAll B) where
  nk := p1keExt_nk.and_left
  eN := p1keExt_N.and_left
  eT := p1kbET_ext.and_left.and_right
  dN _ h := h.2.2
  dT _ h := h.2.2
  dC _ h := h.2.2

/-! ## 2. The pairs with a chart on the chain -/

section Pair

variable (hQ : P1kdEx Q) {D : P1hhDat} (h : P1hhOK B.CC D) (hl : ∃ m, D.lab = p1cdTau m)
  (hc : P1hiCc B D.r) (hq : Q.QC D)

include hQ in
/-- **A chart on the chain and a chart at a smooth centre**, for all centres and radii. -/
theorem p1kd18_Csm (K : P1hsCen) {R : ℝ} (hR : 0 < R) : P1zbLoc (p1keBd (.C D h hl hc hq : P1hiIdx B Q)).toB (p1hsB K hR p1zfd) :=
  p1kd_Csm hc.fit h B.C_hσ (hQ.dC D hq).rc.sm (p1hi_sub_C B h) K hR

include hQ in
/-- **A chart on the chain and a chart of type `N`.** -/
theorem p1kd18_CN {D' : P1hfDat} (h' : P1hiNok B D') (hc' : P1hiNc B D'.r) (hq' : Q.QN D') :
    P1zbLoc (p1keBd (.C D h hl hc hq : P1hiIdx B Q)).toB (p1keBd (.N D' h' hc' hq' : P1hiIdx B Q)).toB :=
  p1kd_CN B.T_hle B.T_hE B.T_hEc B.T_h1 hc.fit h B.C_hσ (p1hi_ndtWt : P1ndtWt B.CT.δ 1 Real.pi)
    (hQ.nk.rad hc hq) (hQ.dC D hq).rc.sm (p1hi_sub_C B h) (hB := p1nb_isStdNeck B.CN)
    (hDB := p1nb_dense B.CN) hc'.fit B.N_h1 h' hc'.rad.neck (hQ.eN D' hq') (hQ.dC D hq).rn
    (hQ.dN D' hq') (p1hi_sub_N B h')

include hQ in
/-- **A chart on the chain and a chart of type `T`.** -/
theorem p1kd18_CT {D' : P1hgDat} (h' : P1hiTok B D') (hc' : P1hiTc B D'.r D'.t) (hq' : Q.QT D') :
    P1zbLoc (p1keBd (.C D h hl hc hq : P1hiIdx B Q)).toB (p1keBd (.T D' h' hc' hq' : P1hiIdx B Q)).toB :=
  p1kd_CT B.T_hle B.T_hE B.T_hEc B.T_h1 hc.fit h B.C_hσ (p1hi_ndtWt : P1ndtWt B.CT.δ 1 Real.pi)
    (hQ.nk.rad hc hq) (hQ.dC D hq).rc.sm (p1hi_sub_C B h) hc'.fit h' (hQ.eT D' hq').rad B.T_hL
    hc'.rad.neck (hQ.dC D hq).rt (hQ.dT D' hq') p1hmZ_haut (p1hi_sub_T B h')

include hQ in
/-- The charts of the types `N` and `T` are comparable with every chart on the chain. -/
theorem p1kd18_cmp (i : {i : P1hiIdx B Q // i.Is .trip ∨ ∃ s, i.Is (.nod s)}) :
    P1zbLoc (p1keBd (.C D h hl hc hq : P1hiIdx B Q)).toB (p1keBd i.1).toB := by
  obtain ⟨i, hi⟩ := i
  cases i with
  | sm u R hR => rcases hi with hi | ⟨s, hi⟩ <;> exact hi.elim
  | N D' h' hc' hq' => exact p1kd18_CN hQ h hl hc hq h' hc' hq'
  | T D' h' hc' hq' => exact p1kd18_CT hQ h hl hc hq h' hc' hq'
  | C D' h' hl' hc' hq' => rcases hi with hi | ⟨s, hi⟩ <;> exact hi.elim

include hQ in
/-- **Two charts on the chain.** -/
theorem p1kd18_CC {D' : P1hhDat} (h' : P1hhOK B.CC D') (hl' : ∃ m, D'.lab = p1cdTau m)
    (hc' : P1hiCc B D'.r) (hq' : Q.QC D') :
    P1zbLoc (p1keBd (.C D h hl hc hq : P1hiIdx B Q)).toB (p1keBd (.C D' h' hl' hc' hq' : P1hiIdx B Q)).toB := by
  have hne : D'.lab ≠ Equiv.swap 0 1 * D.lab := by
    obtain ⟨m, hm⟩ := hl
    obtain ⟨m', hm'⟩ := hl'
    rw [hm, hm']; exact p1hv9_tau_ne m m'
  have hcov : ∀ x : p1hhO B.CC isCutoff_stdCutoff D, P1hvOne x →
      ∃ (k : {i : P1hiIdx B Q // i.Is .trip ∨ ∃ s, i.Is (.nod s)}) (p : (p1keBd k.1).toB.O),
        Nonempty ((p1hhObj h x).Iso ((p1keBd k.1).toB.ob p)) := p1hi_hvCov B Q h
  have key : ∀ {r : ℝ}, P1kdRc B.CC B.C_hσ B.C_h1 r → D.r ≤ r → D'.r ≤ r →
      P1zbLoc (p1keBd (.C D h hl hc hq : P1hiIdx B Q)).toB (p1keBd (.C D' h' hl' hc' hq' : P1hiIdx B Q)).toB := fun hR hr hr' =>
    p1kd_CC hc.fit hc'.fit h h' B.C_hσ hR hr hr' hne (haut := p1hmZ_haut) (haut' := p1hmZ_haut)
      (p1hi_sub_C B h) (p1hi_sub_C B h')
      (fun k : {i : P1hiIdx B Q // i.Is .trip ∨ ∃ s, i.Is (.nod s)} => (p1keBd k.1).toB) hcov
      (p1kd18_cmp hQ h hl hc hq) (p1kd18_cmp hQ h' hl' hc' hq')
  rcases le_total D.r D'.r with hr | hr
  · exact key (hQ.dC D' hq').rc hr le_rfl
  · exact key (hQ.dC D hq).rc le_rfl hr

end Pair

/-! ## 3. All pairs of the family -/

/-- **The bundles with forms over all charts of the family are locally comparable** at every pair of
isomorphic objects, for every further condition which contains the bounds of the radii. -/
theorem p1kd18_loc (hQ : P1kdEx Q) : P1keLoc B Q := by
  intro i j
  cases i with
  | sm u R hR =>
    cases j with
    | sm u' R' hR' => exact p1keLoc_sm (B := B) (Q := Q) u u' hR hR'
    | N D' h' hc' hq' => exact (p1ka8_Nsm hQ.eN h' hc' hq' (p1hiCen u) hR).symm
    | T D' h' hc' hq' => exact (p1kb8_Tsm hQ.eT h' hc' hq' (p1hiCen u) hR).symm
    | C D' h' hl' hc' hq' => exact (p1kd18_Csm hQ h' hl' hc' hq' (p1hiCen u) hR).symm
  | N D h hc hq =>
    cases j with
    | sm u' R' hR' => exact p1ka8_Nsm hQ.eN h hc hq (p1hiCen u') hR'
    | N D' h' hc' hq' => exact p1ka8_NN hQ.eN hQ.eN h hc hq h' hc' hq'
    | T D' h' hc' hq' => exact p1kb8_NT hQ.eT hQ.eN h' hc' hq' h hc hq
    | C D' h' hl' hc' hq' => exact (p1kd18_CN hQ h' hl' hc' hq' h hc hq).symm
  | T D h hc hq =>
    cases j with
    | sm u' R' hR' => exact p1kb8_Tsm hQ.eT h hc hq (p1hiCen u') hR'
    | N D' h' hc' hq' => exact p1kb8_TN hQ.eT hQ.eN h hc hq h' hc' hq'
    | T D' h' hc' hq' => exact p1kb8_TT hQ.eT hQ.eT h hc hq h' hc' hq'
    | C D' h' hl' hc' hq' => exact (p1kd18_CT hQ h' hl' hc' hq' h hc hq).symm
  | C D h hl hc hq =>
    cases j with
    | sm u' R' hR' => exact p1kd18_Csm hQ h hl hc hq (p1hiCen u') hR'
    | N D' h' hc' hq' => exact p1kd18_CN hQ h hl hc hq h' hc' hq'
    | T D' h' hc' hq' => exact p1kd18_CT hQ h hl hc hq h' hc' hq'
    | C D' h' hl' hc' hq' => exact p1kd18_CC hQ h hl hc hq h' hl' hc' hq'

variable (B)

/-- **The comparison of all pairs of bundle charts of the family with the bounds `p1kdAll B`**, for
every choice `B` of the tree charts. -/
theorem p1kd18_loc_all : P1keLoc B (p1kdAll B) := p1kd18_loc (p1kdEx_all B)

/-- **The conditions `P1hmZH` hold for the family with its bundle data.** -/
theorem p1kd_zh_all : P1hmZH p1hiFam (p1keBd (B := B) (Q := p1kdAll B)) 6 :=
  p1ke_zh (p1kdEx_all B).nk (p1kd18_loc_all B)

/-- **All conditions on the family with its bundle data together**, with a locally finite shrinking
and an orientation of `∂̄_J` on `W → Z`. -/
theorem p1kd_all : P1hpAll p1hiFam (p1keBd (B := B) (Q := p1kdAll B)) 6 :=
  p1ke_all (p1kdEx_all B).nk (p1kd18_loc_all B)

/-! ## 4. The bounds hold together -/

/-- **Charts on the chain with all three labels satisfy all bounds.** -/
theorem p1kd18_exists_C (m : Fin 3) : ∃ D : P1hhDat, P1hhOK B.CC D ∧ D.lab = p1cdTau m ∧
    P1hiCc B D.r ∧ (p1kdAll B).QC D := by
  obtain ⟨r₁, k₁, H₁⟩ := p1hi_exists_Cc B
  obtain ⟨r₂, k₂, H₂⟩ := p1kd18_exists_rad B
  obtain ⟨r₃, k₃, H₃⟩ := p1hw_exists_nkB B.CC B.C_h1 B.C_hσ
  obtain ⟨e, he⟩ := B.C_hσ
  obtain ⟨D, -, hD, hl, hr, -⟩ := p1hh_exists_chart_at B.C_hL (p1corner_stab e he)
    (P1hdTw.of chain3.X p1Std) p1hh_std_cls (p1cdTau m) (lt_min k₁ (lt_min k₂ k₃))
  have h₂ := hr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₃ := hr.trans ((min_le_right _ _).trans (min_le_right _ _))
  exact ⟨D, hD, hl, H₁ _ (hr.trans (min_le_left _ _)), ⟨H₃.mono h₃, trivial, trivial⟩, trivial,
    H₂.mono h₂⟩

end GWMemoir
