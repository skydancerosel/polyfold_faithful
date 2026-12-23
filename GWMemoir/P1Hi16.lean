import GWMemoir.P1Hi15
import GWMemoir.P1Hm5
import GWMemoir.P1Ht11
import GWMemoir.P1Hy5
import GWMemoir.P1Hu9
import GWMemoir.P1Hv9
import GWMemoir.P1Hw4
import GWMemoir.P1Hz5
import GWMemoir.P1Mob9

/-!
# All stable maps of the class `[ℙ¹]` in one countable family of charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9, Theorem 3.22
and §3.6, for genus `0`, three marked points and `Q = ℙ¹ = S²`.

The charts at smooth centres, at twisted centres with one node (types `N` and `T`) and on the chain
of three spheres (type `C`) form one family of uniformizers of the category `p1hmZCat` of all stable
maps of the class, with one index type.

* `p1hiRe C`: the tree chart `C` with the weights of `p1mob8CT`, so that all objects have the
  regularity `p1zfd` by definition; `p1hiRe_eq`: nothing changes if the weights agree;
* **`P1hiBase`**: three tree charts `C_N`, `C_T`, `C_C` with the properties used by the charts;
  **`p1hiBase0`**: there are such charts, those of the charts of `Z_{X,Y}`;
* `P1hiNc`, `P1hiTc`, `P1hiCc`: the conditions on the radii which hold for all small radii, for all
  twists; `P1hiNc.fit`: the fit of the charts of type `N`;
* `P1hiExt B`: further conditions on the charts, each of which holds for all small radii;
* **`P1hiIdx B Q`**, **`p1hiFam B Q`**: the index type and the family; `p1hiFam_toZ_*`: the charts
  are those of `p1hmToZ`;
* `p1hi_hG`, **`p1hi_hSC`**: trivial groups and second countable parameter domains;
* **`p1hi_hct`**: `P1hmCount (p1hiFam B Q)`: countably many charts of the family contain every
  stable map up to isomorphism; `p1hi_hct_type`: each in a chart of its own type;
* **`p1hi_hvCov`**: the charts of the types `N`, `T` cover the objects with one node of the charts
  on the chain (`P1hvCov`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory TopologicalSpace
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

/-! ## 1. The tree charts with common weights -/

/-- **The tree chart `C` with the weights of `p1mob8CT`.** -/
abbrev p1hiRe {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) : NTChart T c :=
  { C with δ := p1mob8CT.δ, hδ0 := p1mob8CT.hδ0, hmono := p1mob8CT.hmono, hδ := p1mob8CT.hδ }

/-- A chart with the weights of `p1mob8CT` is unchanged by `p1hiRe`. -/
theorem p1hiRe_eq {m : ℕ} {T : SphTree m} {c : NTCentre T} {C : NTChart T c}
    (h : C.δ = p1mob8CT.δ) : p1hiRe C = C := by
  cases C
  dsimp only at h
  subst h
  rfl

lemma p1hi_wt : p1mob8CT.δ = nodeWeights := p1nb_D123.choose_spec.2.2.2.2.1

/-- The weights satisfy the conditions of the transition theorems. -/
lemma p1hi_ndtWt : P1ndtWt p1mob8CT.δ 1 Real.pi := by rw [p1hi_wt]; exact p1ndtWt_nodeWeights

/-- **The indices `6`, `6`, `4` of the filled section** of a tree chart on two spheres. -/
def P1hiMain (C : NTChart sphTree2 ntCentre2) : Prop :=
  ∀ {e : Fin sphTree2.k → (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)) 0},
    (∀ j, e j ∈ (sectionSc C.A C.δ C.h0 C.hmono (ntPart_secDense C)).smooth) →
    NTFinMainOf C ntNodeDiscs_centre2 (ntFillG C ntNodeDiscs_centre2 e) 6 6 4

/-- **The tree charts of the family**: `C_N` for the charts with one node, `C_T` for the charts at a
triple point, `C_C` on the chain, all with the weights of `p1mob8CT`, with the properties used by
the charts, by their transitions and by the bundles over them. -/
structure P1hiBase where
  /-- The tree chart of the type `N`. -/
  CN₀ : NTChart sphTree2 ntCentre2
  /-- The tree chart of the type `T`. -/
  CT₀ : NTChart sphTree2 ntCentre2
  /-- The tree chart of the type `C`. -/
  CC₀ : NTChart chain3 ntCentre3
  N_s0 : ∀ o, (p1hiRe CN₀).A.s0 o = 1
  N_h1 : ∀ j, (ntA2 (p1hiRe CN₀)).s0 j = 1
  N_hL : (p1hiRe CN₀).L = p1NLoc
  N_smooth : NeckSmooth (p1hiRe CN₀).A
  N_hE : ntEu (p1hiRe CN₀) = p1NEu (p1nb_isStdNeck (p1hiRe CN₀)) (p1hiRe CN₀).δ (p1hiRe CN₀).h0
    (p1hiRe CN₀).hmono
  N_main : P1hiMain (p1hiRe CN₀)
  T_h1 : ∀ j, (ntA2 (p1hiRe CT₀)).s0 j = 1
  T_hL : (p1hiRe CT₀).L = p1NLoc
  T_smooth : NeckSmooth (p1hiRe CT₀).A
  T_hσ : ∃ e : (p1hiRe CT₀).s = 2, (p1hiRe CT₀).σ = p1trcSig ∘ Fin.cast e
  T_hle : P1NBLe (p1hiRe CT₀)
  T_hE : P1TripObjE0 (p1hiRe CT₀)
  T_hEc : P1TripEc (p1hiRe CT₀)
  C_h1 : ∀ j, (p1gCC CC₀ (p1hiRe CT₀)).A.s0 j = 1
  C_hL : (p1gCC CC₀ (p1hiRe CT₀)).L = p1NLoc
  C_smooth : NeckSmooth (p1gCC CC₀ (p1hiRe CT₀)).A
  C_hσ : ∃ e : (p1gCC CC₀ (p1hiRe CT₀)).s = 2, (p1gCC CC₀ (p1hiRe CT₀)).σ = ntSig3 ∘ Fin.cast e

namespace P1hiBase

variable (B : P1hiBase)

/-- The tree chart of the type `N`, with the common weights. -/
abbrev CN : NTChart sphTree2 ntCentre2 := p1hiRe B.CN₀

/-- The tree chart of the type `T`, with the common weights. -/
abbrev CT : NTChart sphTree2 ntCentre2 := p1hiRe B.CT₀

/-- The tree chart of the type `C`, with the weights of `C_T`. -/
abbrev CC : NTChart chain3 ntCentre3 := p1gCC B.CC₀ B.CT

lemma T_s0 : ∀ o, B.CT.A.s0 o = 1 := fun o => B.T_h1 o

/-- The three tree charts have the same weights. -/
lemma weights : B.CN.δ = p1mob8CT.δ ∧ B.CT.δ = p1mob8CT.δ ∧ B.CC.δ = p1mob8CT.δ := ⟨rfl, rfl, rfl⟩

end P1hiBase

/-- **There are tree charts with all these properties**: the charts `p1mob8CN`, `p1mob8CT`,
`p1mob8CC` (`p1gb10_chart`, `p1nb_D123`, `p1corner_exists_chart`), with the weights
`nodeWeights`. -/
def p1hiBase0 : P1hiBase :=
  have eN : p1hiRe p1mob8CN = p1mob8CN :=
    p1hiRe_eq (p1gb10_chart.choose_spec.2.2.2.2.1.trans p1hi_wt.symm)
  have eT : p1hiRe p1mob8CT = p1mob8CT := p1hiRe_eq rfl
  have hT := p1nb_D123.choose_spec
  { CN₀ := p1mob8CN
    CT₀ := p1mob8CT
    CC₀ := p1mob8CC
    N_s0 := by rw [eN]; exact p1gb10_chart.choose_spec.1
    N_h1 := by rw [eN]; exact p1gb10_chart.choose_spec.2.1
    N_hL := by rw [eN]; exact p1gb10_chart.choose_spec.2.2.2.1
    N_smooth := by rw [eN]; exact p1gb10_chart.choose_spec.2.2.1
    N_hE := by rw [eN]; exact p1gb10_chart.choose_spec.2.2.2.2.2.1
    N_main := by
      rw [eN]
      have h : P1hiMain p1gb10_chart.choose := p1gb10_chart.choose_spec.2.2.2.2.2.2.2
      exact @h
    T_h1 := by rw [eT]; exact hT.1
    T_hL := by rw [eT]; exact hT.2.2.1
    T_smooth := by rw [eT]; exact hT.2.1
    T_hσ := by rw [eT]; exact hT.2.2.2.2.2.1
    T_hle := by rw [eT]; exact hT.2.2.2.2.2.2.1
    T_hE := by rw [eT]; exact fun v hv => ((hT.2.2.2.2.2.2.2.1 v).1 hv).2
    T_hEc := by rw [eT]; exact fun v hv hη => (hT.2.2.2.2.2.2.2.1 v).2 ⟨hv, hη⟩
    C_h1 := p1corner_exists_chart.choose_spec.choose
    C_hL := p1mob9_hLC
    C_smooth := p1corner_exists_chart.choose_spec.choose_spec.choose_spec.1
    C_hσ := p1corner_exists_chart.choose_spec.choose_spec.choose_spec.2.2.2.1 }

lemma p1hiBase0_charts : p1hiBase0.CN = p1mob8CN ∧ p1hiBase0.CT = p1mob8CT ∧
    p1hiBase0.CC = p1gCC p1mob8CC p1mob8CT :=
  ⟨p1hiRe_eq (p1gb10_chart.choose_spec.2.2.2.2.1.trans p1hi_wt.symm), p1hiRe_eq rfl, rfl⟩

/-! ## 2. The conditions on the radii -/

section Cond

variable (B : P1hiBase)

/-- The radius conditions of a chart of type `N`. -/
abbrev P1hiNok (D : P1hfDat) : Prop :=
  P1hfOK (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN) D

/-- The radius conditions of a chart of type `T`. -/
abbrev P1hiTok (D : P1hgDat) : Prop :=
  P1hgOK (p1nb_isStdNeck B.CT) B.CT.δ B.CT.h0 B.CT.hmono (p1nb_dense B.CT) D

/-- **The conditions on the radius of a chart of type `N`** which do not depend on the twist. -/
structure P1hiNc (r : ℝ) : Prop where
  rad : P1hkRad (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN) r
  hrR : r ≤ ntIdxRad B.CN ntNodeDiscs_centre2
  hrz : r ≤ p1bzRad B.CN B.N_hL B.N_s0

variable {B} in
/-- **The fit of the tree chart `C_N`.** -/
def P1hiNc.fit {r : ℝ} (h : P1hiNc B r) : P1htFit (A := ntA2 B.CN) B.CN.δ r where
  C := B.CN
  hAe := rfl
  hδe := rfl
  hs0 := B.N_s0
  hL := B.N_hL
  hE := B.N_hE
  hrR := h.hrR
  hrz := h.hrz
  hmain := B.N_main

/-- **The conditions on the radii of a chart of type `T`** which do not depend on the twist. -/
structure P1hiTc (r t : ℝ) : Prop where
  rad : P1huRad B.CT r
  hrR : r ≤ ntIdxRad B.CT ntNodeDiscs_centre2
  hrz : r ≤ p1bzRad B.CT B.T_hL B.T_s0
  ht : t ≤ 1

variable {B} in
/-- **The fit of the tree chart `C_T`.** -/
theorem P1hiTc.fit {D : P1hgDat} (h : P1hiTc B D.r D.t) : P1hyFit B.CT D :=
  ⟨B.T_hL, B.T_s0, B.T_hσ.1, h.hrR, h.hrz, h.ht⟩

/-- **The conditions on the radius of a chart of type `C`** which do not depend on the twist. -/
structure P1hiCc (r : ℝ) : Prop where
  bd : P1hvBd B.CC B.C_h1 B.C_hL r
  fit : P1hzFit B.CC r
  nk : P1hwNkC B.CC r

/-- **They hold for all small radii.** -/
theorem p1hi_exists_Nc : ∃ r₁ > 0, ∀ r ≤ r₁, P1hiNc B r := by
  obtain ⟨r, hr, h⟩ := p1hk_exists_rad (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono
    (p1nb_dense B.CN) B.N_h1
  refine ⟨min r (min (ntIdxRad B.CN ntNodeDiscs_centre2) (p1bzRad B.CN B.N_hL B.N_s0)),
    lt_min hr (lt_min (ntIdxRad_pos _ _) (p1bzRad_pos _ _ _)), fun r' h' => ⟨?_, ?_, ?_⟩⟩
  · exact h.mono (h'.trans (min_le_left _ _))
  · exact h'.trans ((min_le_right _ _).trans (min_le_left _ _))
  · exact h'.trans ((min_le_right _ _).trans (min_le_right _ _))

theorem p1hi_exists_Tc : ∃ r₁ > 0, ∀ r ≤ r₁, ∀ t ≤ 1, P1hiTc B r t := by
  obtain ⟨r, hr, h⟩ := p1hu5_exists_rad B.CT B.T_h1
  refine ⟨min r (min (ntIdxRad B.CT ntNodeDiscs_centre2) (p1bzRad B.CT B.T_hL B.T_s0)),
    lt_min hr (lt_min (ntIdxRad_pos _ _) (p1bzRad_pos _ _ _)), fun r' h' t ht => ⟨?_, ?_, ?_, ht⟩⟩
  · exact h.mono (h'.trans (min_le_left _ _))
  · exact h'.trans ((min_le_right _ _).trans (min_le_left _ _))
  · exact h'.trans ((min_le_right _ _).trans (min_le_right _ _))

theorem p1hi_exists_Cc : ∃ r₁ > 0, ∀ r ≤ r₁, P1hiCc B r := by
  obtain ⟨r, hr, h⟩ := p1hv9_exists_bd B.C_h1 B.C_hL B.C_hσ (p1hi_ndtWt : P1ndtWt B.CC.δ 1 Real.pi)
  obtain ⟨r', hr', h'⟩ := p1hz_exists_fit B.CC B.C_h1 B.C_hL B.C_hσ.1
  obtain ⟨r'', hr'', h''⟩ := p1hw_exists_nkC B.CC B.C_hσ B.C_h1
  refine ⟨min r (min r' r''), lt_min hr (lt_min hr' hr''), fun ρ hρ => ⟨?_, ?_, ?_⟩⟩
  · exact h.mono (hρ.trans (min_le_left _ _))
  · exact h' _ (hρ.trans ((min_le_right _ _).trans (min_le_left _ _)))
  · exact h''.mono (hρ.trans ((min_le_right _ _).trans (min_le_right _ _)))

/-- **Further conditions on the charts** of the types `N`, `T`, `C`, each of which holds for all
small radii. -/
structure P1hiExt where
  QN : P1hfDat → Prop
  QT : P1hgDat → Prop
  QC : P1hhDat → Prop
  smN : P1hiSmN (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN) QN
  smT : P1hiSmT B.CT QT
  smC : P1hiSmC B.CC QC

/-- No further condition. -/
def p1hiExt0 : P1hiExt B where
  QN _ := True
  QT _ := True
  QC _ := True
  smN := ⟨1, one_pos, fun _ _ _ => ⟨1, one_pos, fun _ _ _ _ => trivial⟩⟩
  smT := ⟨1, one_pos, 1, one_pos, fun _ _ _ _ => ⟨1, one_pos, fun _ _ _ _ => trivial⟩⟩
  smC := ⟨1, one_pos, fun _ _ _ => ⟨1, one_pos, fun _ _ _ _ => trivial⟩⟩

variable {B} in
/-- Both conditions. -/
def P1hiExt.and (Q Q' : P1hiExt B) : P1hiExt B where
  QN D := Q.QN D ∧ Q'.QN D
  QT D := Q.QT D ∧ Q'.QT D
  QC D := Q.QC D ∧ Q'.QC D
  smN := Q.smN.and _ _ _ _ _ Q'.smN
  smT := Q.smT.and _ Q'.smT
  smC := Q.smC.and _ Q'.smC

end Cond

/-! ## 3. The index type and the family -/

section Fam

variable (B : P1hiBase) (Q : P1hiExt B)

/-- **The index type of the charts**: the smooth centres with a radius, and the data of the charts
of the types `N`, `T`, `C` with their conditions. -/
inductive P1hiIdx : Type
  | sm (u : P1hsSm) (R : ℝ) (hR : 0 < R)
  | N (D : P1hfDat) (h : P1hiNok B D) (hc : P1hiNc B D.r) (hq : Q.QN D)
  | T (D : P1hgDat) (h : P1hiTok B D) (hc : P1hiTc B D.r D.t) (hq : Q.QT D)
  | C (D : P1hhDat) (h : P1hhOK B.CC D) (hl : ∃ m, D.lab = p1cdTau m) (hc : P1hiCc B D.r)
      (hq : Q.QC D)

variable {B Q} in
/-- **The type of a stable map over the centre of a chart.** -/
def P1hiIdx.Is : P1hiIdx B Q → P1hcTy → Prop
  | .sm _ _ _, .sm => True
  | .N D _ _ _, .nod s => D.lab = s
  | .T _ _ _ _, .trip => True
  | .C D _ _ _ _, .chain m => D.lab = p1cdTau m
  | _, _ => False

/-- The centre at a smooth map of the class, with the common weights. -/
abbrev p1hiCen (u : P1hsSm) : P1hsCen :=
  p1hsAt u.2.1 u.2.2 p1mob8CT.δ p1mob8CT.h0 p1mob8CT.hmono

lemma p1hi_sub_sm (u : P1hsSm) (R : ℝ) :
    p1hsOb (p1hiCen u) R p1zfd ⊆ ⋃ i, p1hmZOb i := by
  rintro _ ⟨z, rfl⟩
  exact p1hmZ_mem.2 (p1hsStable_cls _ _ _)

lemma p1hi_sub_N {D : P1hfDat} (h : P1hiNok B D) : p1hfOb (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0
    B.CN.hmono (p1nb_dense B.CN) (p1nb_glueCharts B.CN) (p1nb_sigDisc B.CN) B.CN.hδ0
    isCutoff_stdCutoff h ⊆ ⋃ i, p1hmZOb i := by
  rintro _ ⟨z, rfl⟩
  exact p1hmZ_mem.2 ⟨p1hfObj_genus h _, p1hfObj_class h _⟩

lemma p1hi_sub_T {D : P1hgDat} (h : P1hiTok B D) :
    p1hgOb B.CT B.T_hle B.T_hE isCutoff_stdCutoff h ⊆ ⋃ i, p1hmZOb i := by
  rintro _ ⟨z, rfl⟩
  exact p1hmZ_mem.2 ⟨p1hgObj_genus h _, p1hgObj_class h _⟩

lemma p1hi_sub_C {D : P1hhDat} (h : P1hhOK B.CC D) :
    p1hhOb B.CC isCutoff_stdCutoff h ⊆ ⋃ i, p1hmZOb i := by
  rintro _ ⟨z, rfl⟩
  exact p1hmZ_mem.2 ⟨p1hhObj_genus h _, p1hhObj_class h _⟩

variable {B Q} in
/-- **The family of charts of the category of all stable maps.** -/
def p1hiFam : P1hiIdx B Q → p1hmZCat.Uniformizer
  | .sm u R hR => p1hsLift (haut := p1hmZ_haut) (p1hiCen u) hR (p1hi_sub_sm u R)
  | .N _ h _ _ => p1hkLift (haut := p1hmZ_haut) h B.N_h1 (p1hi_sub_N B h)
  | .T _ h _ _ => p1huLiftU B.T_hle B.T_hE B.T_h1 h (haut := p1hmZ_haut) (p1hi_sub_T B h)
  | .C _ h _ _ _ => p1hvLift B.C_h1 B.C_hL h isCutoff_stdCutoff (haut := p1hmZ_haut)
      (p1hi_sub_C B h)

lemma p1hiFam_toZ_N (D : P1hfDat) (h : P1hiNok B D) (hc : P1hiNc B D.r) (hq : Q.QN D) :
    p1hiFam (Q := Q) (.N D h hc hq) = p1hmToZ
      (p1hfUnif (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN)
        (p1nb_glueCharts B.CN) (p1nb_sigDisc B.CN) B.CN.hδ0 isCutoff_stdCutoff h B.N_h1)
      (p1hf_class _ _ _ _ _ _ _ _ _ _ _) := rfl

lemma p1hiFam_toZ_T (D : P1hgDat) (h : P1hiTok B D) (hc : P1hiTc B D.r D.t) (hq : Q.QT D) :
    p1hiFam (Q := Q) (.T D h hc hq) = p1hmToZ
      (p1hgUnif B.CT B.T_hle B.T_hE B.T_h1 isCutoff_stdCutoff h)
      (p1hg_class _ _ _ _ _ _) := rfl

lemma p1hiFam_toZ_C (D : P1hhDat) (h : P1hhOK B.CC D) (hl : ∃ m, D.lab = p1cdTau m)
    (hc : P1hiCc B D.r) (hq : Q.QC D) :
    p1hiFam (Q := Q) (.C D h hl hc hq) = p1hmToZ (p1hhUnif B.CC isCutoff_stdCutoff h B.C_h1 B.C_hL)
      (p1hh_class _ _ _ _ _) := rfl

/-- **The groups are trivial.** -/
theorem p1hi_hG : ∀ i : P1hiIdx B Q, Subsingleton (p1hiFam i).G
  | .sm _ _ _ => inferInstanceAs (Subsingleton PUnit.{2})
  | .N _ _ _ _ => inferInstanceAs (Subsingleton PUnit.{2})
  | .T _ _ _ _ => inferInstanceAs (Subsingleton PUnit.{2})
  | .C _ _ _ _ _ => inferInstanceAs (Subsingleton PUnit.{2})

/-- **The parameter domains are second countable.** -/
theorem p1hi_hSC : ∀ i : P1hiIdx B Q, SecondCountableTopology (p1hiFam i).O
  | .sm u R _ => by
    have := p1hi_secondCountable (p1hiCen u).C.W
    have : SecondCountableTopology (p1ggcB (p1hiCen u).C.W R) := inferInstance
    have : SecondCountableTopology (p1ggcO (p1hiCen u).C.W R) :=
      (Homeomorph.ulift.{1, 0}).isEmbedding.secondCountableTopology
    exact this
  | .N D _ _ _ => by
    have := p1hi_secondCountable ((ScBanach.const ℂ).prod (p1NEuSc (p1nb_isStdNeck B.CN) B.CN.δ
      B.CN.h0 B.CN.hmono (p1nb_dense B.CN)))
    have : SecondCountableTopology (p1hfO (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono
      (p1nb_dense B.CN) (p1nb_glueCharts B.CN) (p1nb_sigDisc B.CN) B.CN.hδ0 isCutoff_stdCutoff D) :=
      inferInstance
    exact (Homeomorph.ulift.{1, 0}).isEmbedding.secondCountableTopology
  | .T D _ _ _ => by
    have := p1hi_secondCountable (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc B.CT))
    have : SecondCountableTopology (p1hgO B.CT isCutoff_stdCutoff D) := inferInstance
    exact (Homeomorph.ulift.{1, 0}).isEmbedding.secondCountableTopology
  | .C D _ _ _ _ => by
    have := p1hi_secondCountable (parDom (ℂ × ℂ) (ntEuSc B.CC))
    have : SecondCountableTopology (p1hhO B.CC isCutoff_stdCutoff D) := inferInstance
    exact (Homeomorph.ulift.{1, 0}).isEmbedding.secondCountableTopology

/-- **Countably many charts of the family contain every stable map** of genus `0` and class `[ℙ¹]`,
up to isomorphism, each in a chart of its own type. -/
theorem p1hi_hct_type : ∃ s : Set (P1hiIdx B Q), s.Countable ∧ ∀ (α : p1hmZCat.Obj) (t : P1hcTy),
    P1hcForm t α.1 → ∃ i ∈ s, i.Is t ∧ ∃ x, Nonempty (StableMap.Iso α.1 ((p1hiFam i).obj x).1) := by
  obtain ⟨u, hu⟩ := p1hs_countable
  obtain ⟨rN, hrN, hNc⟩ := p1hi_exists_Nc B
  obtain ⟨rT, hrT, hTc⟩ := p1hi_exists_Tc B
  obtain ⟨rC, hrC, hCc⟩ := p1hi_exists_Cc B
  have qN := (p1hiSmN_of_rad (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN)
    (Q := P1hiNc B) hrN fun r _ h => hNc r h).and _ _ _ _ _ Q.smN
  have qT := (p1hiSmT_of_rad B.CT (Q := P1hiTc B) hrT one_pos fun r t _ h _ h' =>
    hTc r h t h').and _ Q.smT
  have qC := (p1hiSmC_of_rad B.CC (Q := P1hiCc B) hrC fun r _ h => hCc r h).and _ Q.smC
  obtain ⟨TN, cN, okN, covN⟩ := p1hi_countable_nod (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono
    (p1nb_dense B.CN) (p1nb_glueCharts B.CN) (p1nb_sigDisc B.CN) B.CN.hδ0 isCutoff_stdCutoff
    (fun j => (B.N_h1 j).ge) (B.CN.hδ 0) qN
  obtain ⟨TT, cT, okT, covT⟩ := p1hi_countable_trip B.CT B.T_hle B.T_hσ B.T_hE B.T_h1
    isCutoff_stdCutoff qT
  obtain ⟨TC, cC, okC, covC⟩ := p1hi_countable_chain B.CC B.C_hL B.C_hσ isCutoff_stdCutoff qC
  have := cN.to_subtype
  have := cT.to_subtype
  have := cC.to_subtype
  let iS : ℕ × ℕ → P1hiIdx B Q := fun p => .sm (u p.1) (p.2 + 1) (Nat.cast_add_one_pos p.2)
  let iN : TN → P1hiIdx B Q := fun D => .N D.1 (okN _ D.2).1 (okN _ D.2).2.1 (okN _ D.2).2.2
  let iT : TT → P1hiIdx B Q := fun D => .T D.1 (okT _ D.2).1 (okT _ D.2).2.1 (okT _ D.2).2.2
  let iC : TC → P1hiIdx B Q := fun D =>
    .C D.1 (okC _ D.2).1 (okC _ D.2).2.1 (okC _ D.2).2.2.1 (okC _ D.2).2.2.2
  refine ⟨range iS ∪ (range iN ∪ (range iT ∪ range iC)), (countable_range iS).union
    ((countable_range iN).union ((countable_range iT).union (countable_range iC))),
    fun α t ht => ?_⟩
  obtain ⟨hg, hc⟩ := p1hmZ_mem.1 α.2
  cases t with
  | sm =>
    have hn : α.1.dom.nodes = ∅ := by
      obtain ⟨D, x₀, hd, U, ⟨F⟩⟩ := ht
      cases hd
      have h1 := F.φ.nodes
      have h2 : (U.toMap (P1hcDom.stable P1hcDom.sm)).dom.nodes = ∅ := rfl
      rw [h2] at h1
      exact image_eq_empty.1 h1
    obtain ⟨n, m, z, hz⟩ := hu p1zfd α.1 hg hn hc p1mob8CT.δ p1mob8CT.h0 p1mob8CT.hmono
    exact ⟨iS (n, m), Or.inl ⟨_, rfl⟩, trivial, z, hz⟩
  | nod s =>
    obtain ⟨D, hD, h, x, hl, -, hx⟩ := covN ht
    exact ⟨iN ⟨D, hD⟩, Or.inr (Or.inl ⟨_, rfl⟩), hl, ULift.up x, hx⟩
  | trip =>
    obtain ⟨D, hD, h, x, -, hx⟩ := covT ht
    exact ⟨iT ⟨D, hD⟩, Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)), trivial, ULift.up x, hx⟩
  | chain m =>
    obtain ⟨D, hD, h, x, hl, -, hx⟩ := covC ht
    exact ⟨iC ⟨D, hD⟩, Or.inr (Or.inr (Or.inr ⟨_, rfl⟩)), hl, ULift.up x, hx⟩

/-- **Countably many charts of the family contain every stable map** of genus `0` and class `[ℙ¹]`,
up to isomorphism. -/
theorem p1hi_hct : P1hmCount (p1hiFam (B := B) (Q := Q)) := by
  obtain ⟨s, hs, h⟩ := p1hi_hct_type B Q
  refine ⟨s, hs, fun α => ?_⟩
  obtain ⟨hg, hc⟩ := p1hmZ_mem.1 α.2
  obtain ⟨t, ht, -⟩ := p1hc_nf le_rfl p1mob8CT.hδ0 (p1mob8CT.hδ 0).le hg hc
  obtain ⟨i, hi, -, x, hx⟩ := h α t ht
  exact ⟨i, hi, x, hx⟩

/-- **The covering condition.** -/
theorem p1hi_cov : P1hmCov (p1hiFam (B := B) (Q := Q)) := (p1hi_hct B Q).cov

/-- The isomorphisms of stable maps preserve the number of nodes. -/
lemma p1hi_ncard_iso {α β : StableMap omS2 3 3 p1zfd} (f : α.Iso β) :
    α.dom.nodes.ncard = β.dom.nodes.ncard := p1cd_nodes_ncard f.φ

/-- **The charts of the types `N` and `T` cover the objects with exactly one node** of every chart
on the chain. -/
theorem p1hi_hvCov {D : P1hhDat} (h : P1hhOK B.CC D) :
    P1hvCov (fun i : {i : P1hiIdx B Q // i.Is .trip ∨ ∃ s, i.Is (.nod s)} => p1hiFam i.1) h := by
  classical
  intro x hx
  let α : p1hmZCat.Obj := ⟨p1hhObj h x, p1hmZ_mem.2 ⟨p1hhObj_genus h x, p1hhObj_class h x⟩⟩
  have hn : (p1hhObj h x).dom.nodes.ncard = 1 := by
    rw [p1hhObj_ncard]
    rcases hx with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [h₁, h₂]
  obtain ⟨s, -, hs⟩ := p1hi_hct_type B Q
  obtain ⟨t, ht, -⟩ := p1hc_nf le_rfl p1mob8CT.hδ0 (p1mob8CT.hδ 0).le (p1hhObj_genus h x)
    (p1hhObj_class h x)
  obtain ⟨i, -, hi, z, hz⟩ := hs α t ht
  cases t with
  | nod s => exact ⟨⟨i, Or.inr ⟨s, hi⟩⟩, z, hz⟩
  | trip => exact ⟨⟨i, Or.inl hi⟩, z, hz⟩
  | sm =>
    obtain ⟨D, x₀, hd, U, ⟨F⟩⟩ := ht
    cases hd
    have h1 := p1cd_nodes_ncard F.φ
    have h2 : (U.toMap (P1hcDom.stable P1hcDom.sm)).dom.nodes = ∅ := rfl
    rw [h2, ncard_empty] at h1
    omega
  | chain m =>
    obtain ⟨D', h', q, -, -, -, hq, ⟨F⟩⟩ := p1hi_form_chain B.CC isCutoff_stdCutoff B.C_hL B.C_hσ ht
      one_pos
    have h1 := hn.symm.trans (p1cd_nodes_ncard F.φ)
    have h2 : q.1.1.1 = 0 := congrArg Prod.fst hq
    have h3 : q.1.1.2 = 0 := congrArg Prod.snd hq
    rw [p1hhObj_ncard h' q, if_pos h2, if_pos h3] at h1
    omega

end Fam

end GWMemoir
