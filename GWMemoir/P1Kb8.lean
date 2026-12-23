import GWMemoir.P1Kb7
import GWMemoir.P1Ka8

/-!
# The bundle transitions of the charts at a triple point in the family of all stable maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.55,
Lemma 3.17 and Proposition 3.39 (p. 98): the bundles with forms over the twisted charts at a triple
point, compared with the bundles over the twisted charts with one node, and the statements for the
family `p1hiFam` of `GWMemoir.P1Hi16`.

* `p1kb8_isEmpty`: an object with a node of a one-node chart is not isomorphic to an object of a
  chart at a triple point;
* **`p1kb_NT`**, `p1kb_TN`: a chart with one node and a chart at a triple point: the bundles are
  comparable at every pair of isomorphic objects;
* `P1kbTb`: the bound of the radius for the charts of type `T`; `p1kb8_exists_rad`: it holds for all
  small radii; `P1kbET Q`: the further conditions `Q` of the family contain it; **`p1kbExt B`**;
* `p1kbBdT`: the bundle data with forms over a chart of type `T` of the family;
* **`p1kb8_TT`**, **`p1kb8_Tsm`**, **`p1kb8_NT`**, **`p1kb8_TN`**: the comparison of the bundles for
  the pairs of the family;
* **`p1kb_exists_ok`**: one tree chart and conditions on the radii which serve every stable map with
  its marked points at a triple point.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory
open GWMemoir.Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

/-! ## 1. The charts with one node and the charts at a triple point -/

section NT

variable {C : NTChart sphTree2 ntCentre2} (hle : P1NBLe C) (hE : P1TripObjE0 C)
  (hEc : P1TripEc C) (h1 : ∀ j, (ntA2 C).s0 j = 1) {D : P1hgDat} (F : P1hyFit C D)
  (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D) (hrr : P1kbRad C D.r)
  {ι ι' : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  {Ob' : ι' → Set (StableMap omS2 3 3 (C.δ 0))}
  (haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α)
  (hs : p1hgOb C hle hE isCutoff_stdCutoff h ⊆ ⋃ i, Ob i)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {hD : P1NDense hA C.δ C.h0 C.hmono} {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < C.δ 0}
  {DN : P1hfDat} (FN : P1htFit (A := A) C.δ DN.r) (h1N : ∀ j, A.s0 j = 1)
  (hO : P1hfOK hA C.δ C.h0 C.hmono hD DN) (hRN : P1kaRd hA C.δ C.h0 C.hmono hD DN.r)
  {haut' : ∀ α ∈ ⋃ i, Ob' i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (hsub : p1hfOb hA C.δ C.h0 C.hmono hD hG hσ hδ0 isCutoff_stdCutoff hO ⊆ ⋃ i, Ob' i)

/-- **The objects with a node of the two types are not isomorphic.** -/
theorem p1kb8_isEmpty (y : p1hgO C isCutoff_stdCutoff D)
    (x : p1hfO hA C.δ C.h0 C.hmono hD hG hσ hδ0 isCutoff_stdCutoff DN) (hx : x.1.1 = 0) :
    IsEmpty ((p1hyOb hle hE h y).Iso (p1hfObj hO x)) := ⟨fun f => by
  have hn := p1cd_nodes_ncard f.φ
  rw [(p1hf_dom hO x).1 hx] at hn
  by_cases hy : y.1.1.2 p1nbJ = 0
  · have g := f.symm.φ
    rw [p1hfObj_of_zero hO x hx, (p1hgObj_zero_dom_u h (p1hgParC hle hE y) hy).1] at g
    exact (p1hu_isEmpty_NT DN.lab _).false g
  · rw [p1kb_nodes hle hE h y hy, ncard_empty] at hn
    exact zero_ne_one hn⟩

include hEc hrr hRN in
/-- **A chart at a triple point and a chart with one node**: the bundles with forms are comparable
at every pair of isomorphic objects, for all twists and all positions of the marked points. -/
theorem p1kb_TN : P1zbLoc (p1hyBd F hle hE h1 h haut hs).toB
    (p1htBd (haut := haut') FN hO h1N hsub).toB :=
  p1ka_loc_N_of_sm FN h1N hO hRN hsub (p1kb_Tsm hle hE hEc h1 F h hrr haut hs)
    fun q x hx => p1kb8_isEmpty hle hE h hO (ULift.down q) x hx

include hEc hrr hRN in
/-- **A chart with one node and a chart at a triple point**: the bundles with forms are comparable
at every pair of isomorphic objects. -/
theorem p1kb_NT : P1zbLoc (p1htBd (haut := haut') FN hO h1N hsub).toB
    (p1hyBd F hle hE h1 h haut hs).toB := fun q q' hi =>
  (p1kb_TN hle hE hEc h1 F h hrr haut hs FN h1N hO hRN hsub q' q (hi.map fun f => f.symm)).symm

end NT

/-! ## 2. The bound of the radius in the family -/

/-- The bound of the radius for the charts of type `T`. -/
structure P1kbTb (B : P1hiBase) (r : ℝ) : Prop where
  rad : P1kbRad B.CT r
  fib : P1kaRad (p1nb_isStdNeck B.CT) B.CT.δ B.CT.h0 B.CT.hmono (p1nb_dense B.CT) r

lemma P1kbTb.mono {B : P1hiBase} {r r' : ℝ} (h : P1kbTb B r) (hr : r' ≤ r) : P1kbTb B r' :=
  ⟨h.rad.mono hr, h.fib.mono hr⟩

/-- **The bound holds for all small radii.** -/
theorem p1kb8_exists_rad (B : P1hiBase) : ∃ r > 0, P1kbTb B r := by
  obtain ⟨r, hr, h⟩ := p1kb_exists_rad B.CT B.T_hle B.T_h1
  obtain ⟨r', hr', h'⟩ := p1ka_exists_rad (p1nb_isStdNeck B.CT) B.CT.δ B.CT.h0 B.CT.hmono
    (p1nb_dense B.CT) (p1nb_glueCharts B.CT) B.T_h1
  exact ⟨min r r', lt_min hr hr', h.mono (min_le_left _ _), h'.mono (min_le_right _ _)⟩

/-- **The further conditions contain the bound of the radius for the bundles over the charts of
type `T`.** -/
def P1kbET {B : P1hiBase} (Q : P1hiExt B) : Prop := ∀ D, Q.QT D → P1kbTb B D.r

variable {B : P1hiBase} {Q Q' : P1hiExt B}

variable (B) in
/-- **The bound of the radius for the bundles** over the charts of type `T`, as a further
condition. -/
def p1kbExt : P1hiExt B where
  QN _ := True
  QT D := P1kbTb B D.r
  QC _ := True
  smN := (p1hiExt0 B).smN
  smT := by
    obtain ⟨r, hr, h⟩ := p1kb8_exists_rad B
    exact p1hiSmT_of_rad B.CT (Q := fun r _ => P1kbTb B r) hr one_pos
      fun r' _ _ h' _ _ => h.mono h'
  smC := (p1hiExt0 B).smC

lemma p1kbET_ext : P1kbET (p1kbExt B) := fun _ h => h

lemma P1kbET.and_left (h : P1kbET Q) : P1kbET (Q.and Q') := fun D h' => h D h'.1

lemma P1kbET.and_right (h : P1kbET Q') : P1kbET (Q.and Q') := fun D h' => h D h'.2

/-- The bounds for the charts of the types `N` and `T` hold together. -/
lemma p1kb8_ext_and : P1kaEN ((p1kaExt B).and (p1kbExt B)) ∧
    P1kbET ((p1kaExt B).and (p1kbExt B)) :=
  ⟨p1kaEN_ext.and_left, p1kbET_ext.and_right⟩

/-! ## 3. The pairs of the family -/

/-- **The bundle data with forms over a chart of type `T` of the family.** -/
def p1kbBdT (D : P1hgDat) (h : P1hiTok B D) (hc : P1hiTc B D.r D.t) (hq : Q.QT D) :
    P1hmBd (p1hiFam (.T D h hc hq : P1hiIdx B Q)) :=
  p1hyBd hc.fit B.T_hle B.T_hE B.T_h1 h p1hmZ_haut (p1hi_sub_T B h)

/-- **Two charts of type `T` of the family**: the bundles with their forms are comparable at every
pair of isomorphic objects. -/
theorem p1kb8_TT (hQ : P1kbET Q) (hQ' : P1kbET Q') {D D' : P1hgDat} (h : P1hiTok B D)
    (hc : P1hiTc B D.r D.t) (hq : Q.QT D) (h' : P1hiTok B D') (hc' : P1hiTc B D'.r D'.t)
    (hq' : Q'.QT D') : P1zbLoc (p1kbBdT D h hc hq).toB (p1kbBdT D' h' hc' hq').toB :=
  p1kb_TT B.T_hle B.T_hE B.T_hEc B.T_h1 hc.fit hc'.fit h h' B.CT.hδ
    (p1hi_ndtWt : P1ndtWt B.CT.δ 1 Real.pi) (hQ D hq).fib (hQ' D' hq').fib p1hmZ_haut p1hmZ_haut
    (p1hi_sub_T B h) (p1hi_sub_T B h') (hQ D hq).rad (hQ' D' hq').rad

/-- **A chart of type `T` of the family and a smooth chart**, for all smooth centres and radii: the
bundles with their forms are comparable at every pair of isomorphic objects. -/
theorem p1kb8_Tsm (hQ : P1kbET Q) {D : P1hgDat} (h : P1hiTok B D) (hc : P1hiTc B D.r D.t)
    (hq : Q.QT D) (K : P1hsCen) {R : ℝ} (hR : 0 < R) :
    P1zbLoc (p1kbBdT D h hc hq).toB (p1hsB K hR (B.CT.δ 0)) :=
  p1kb_Tsm B.T_hle B.T_hE B.T_hEc B.T_h1 hc.fit h (hQ D hq).rad p1hmZ_haut (p1hi_sub_T B h) K hR

/-- **A chart of type `T` and a chart of type `N` of the family**: the bundles with their forms are
comparable at every pair of isomorphic objects. -/
theorem p1kb8_TN (hQ : P1kbET Q) (hQ' : P1kaEN Q') {D : P1hgDat} (h : P1hiTok B D)
    (hc : P1hiTc B D.r D.t) (hq : Q.QT D) {D' : P1hfDat} (h' : P1hiNok B D') (hc' : P1hiNc B D'.r)
    (hq' : Q'.QN D') : P1zbLoc (p1kbBdT D h hc hq).toB (p1kaBdN D' h' hc' hq').toB :=
  p1kb_TN B.T_hle B.T_hE B.T_hEc B.T_h1 hc.fit h (hQ D hq).rad p1hmZ_haut (p1hi_sub_T B h)
    hc'.fit B.N_h1 h' (hQ' D' hq') (p1hi_sub_N B h')

/-- **A chart of type `N` and a chart of type `T` of the family.** -/
theorem p1kb8_NT (hQ : P1kbET Q) (hQ' : P1kaEN Q') {D : P1hgDat} (h : P1hiTok B D)
    (hc : P1hiTc B D.r D.t) (hq : Q.QT D) {D' : P1hfDat} (h' : P1hiNok B D') (hc' : P1hiNc B D'.r)
    (hq' : Q'.QN D') : P1zbLoc (p1kaBdN D' h' hc' hq').toB (p1kbBdT D h hc hq).toB :=
  fun q q' hi => (p1kb8_TN hQ hQ' h hc hq h' hc' hq' q' q (hi.map fun f => f.symm)).symm

/-! ## 4. The conditions hold together -/

/-- **One tree chart for all twisted charts at a triple point**: for every `B` (there is one,
`p1hiBase0`), countably many charts of type `T` satisfying all conditions of the comparison of the
bundles contain every stable map of the category with its marked points at a triple point. -/
theorem p1kb_exists_ok (B : P1hiBase) :
    ∃ s : Set {D : P1hgDat // P1hiTok B D ∧ P1hiTc B D.r D.t ∧ P1kbTb B D.r}, s.Countable ∧
      ∀ α : p1hmZCat.Obj, P1hcForm .trip α.1 → ∃ D ∈ s, ∃ z : p1hgO B.CT isCutoff_stdCutoff D.1,
        Nonempty (α.1.Iso (p1hgObj D.2.1 (p1hgParC B.T_hle B.T_hE z))) := by
  classical
  obtain ⟨s, hs, H⟩ := p1hi_hct_type B (p1kbExt B)
  let f : P1hiIdx B (p1kbExt B) →
      Option {D : P1hgDat // P1hiTok B D ∧ P1hiTc B D.r D.t ∧ P1kbTb B D.r} := fun
    | .T D h hc hq => some ⟨D, h, hc, hq⟩
    | _ => none
  refine ⟨{D | some D ∈ f '' s}, (hs.image f).preimage (Option.some_injective _), fun α hα => ?_⟩
  obtain ⟨i, hi, ht, x, hx⟩ := H α .trip hα
  cases i with
  | sm u R hR => exact absurd ht id
  | N D h hc hq => exact absurd ht id
  | C D h hl hc hq => exact absurd ht id
  | T D h hc hq => exact ⟨⟨D, h, hc, hq⟩, ⟨_, hi, rfl⟩, ULift.down x, hx⟩

end GWMemoir
