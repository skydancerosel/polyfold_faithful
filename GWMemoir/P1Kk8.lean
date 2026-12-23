import GWMemoir.P1Kk7
import GWMemoir.P1Kb8
import GWMemoir.P1Kd5

/-!
# The bundles over two charts of type `N` with the same twist and two tree charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17, §3.6
(Proposition 3.39) and Theorem 1.8.  The conditions of `GWMemoir.P1Kk7` for the charts with one node
of the type `N`.  The point `(a, x)` of the chart over `C` and the point `(a, S x)` of the chart
with the same twist over `C'` have the same object, and the forms are represented by `w` and by
`R w`, with `R` the change of atlas of `p1kk_exists_fib`.

* `p1kk8_exists_R`: the change of atlas on the fibres;
* **`p1kk8_locN`**: the two bundle charts are comparable at the corresponding points.

The type `T` is treated in `GWMemoir.P1Kk9`, the type `C` in `GWMemoir.P1Kk10`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle
open GWMemoir.Neck (IsCutoff stdCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

/-- The reading of a form on an object is the reading on an equal object. -/
lemma p1kk8_int {X : NodalSurface 3} {c : X.S → p1Conf3} {V : X.S → S2} {d : ℝ}
    {α β : StableMap omS2 3 3 d} (h : α = β) (haut : ∀ g : α.Iso α, g = StableMap.Iso.refl α)
    {Ψ : Form E2 X} {ζ : Form E2 α.dom} {ζ' : Form E2 β.dom} (hz : HEq ζ ζ')
    (H : P1hnOut X c V α Ψ ζ) : P1hnInt X c V β Ψ ζ' := by
  subst h
  obtain rfl := eq_of_heq hz
  exact H.int fun g g' => (haut g).trans (haut g').symm

lemma p1kk8_anti {d : ℝ} {α β : StableMap omS2 3 3 d} (h : α = β) {ζ : Form E2 α.dom}
    {ζ' : Form E2 β.dom} (hz : HEq ζ ζ')
    (H : ∀ y, ζ y ∈ α.dom.antiLinearForms jStd (α.u y) y) :
    ∀ y, ζ' y ∈ β.dom.antiLinearForms jStd (β.u y) y := by
  subst h
  obtain rfl := eq_of_heq hz
  exact H

/-! ## 1. One node, type `N` -/

section N

variable {C C₀ : NTChart sphTree2 ntCentre2}

set_option hygiene false in
local notation "C'" => p1kkRe C C₀
set_option hygiene false in
local notation "EA" => p1NEuSc (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
set_option hygiene false in
local notation "EB" => p1NEuSc (p1nb_isStdNeck C') C.δ C.h0 C.hmono (p1nb_dense C')
set_option hygiene false in
local notation "ηA" => p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
set_option hygiene false in
local notation "ηB" => p1NEta (p1nb_isStdNeck C') C.δ C.h0 C.hmono (p1nb_dense C')
set_option hygiene false in
local notation "OA" => p1hfO (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1nb_glueCharts C)
  (p1nb_sigDisc C) C.hδ0 isCutoff_stdCutoff D
set_option hygiene false in
local notation "OB" => p1hfO (p1nb_isStdNeck C') C.δ C.h0 C.hmono (p1nb_dense C')
  (p1nb_glueCharts C') (p1nb_sigDisc C') C.hδ0 isCutoff_stdCutoff D'

variable (h1 : ∀ j, C.A.s0 j = 1) (h1' : ∀ j, C₀.A.s0 j = 1) {D D' : P1hfDat}
  (h : P1hfOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D)
  (h' : P1hfOK (p1nb_isStdNeck C') C.δ C.h0 C.hmono (p1nb_dense C') D')
  (hA : D'.A = D.A) (hl : D'.lab = D.lab)

include hA hl in
/-- **The points with the same parameter and the same section have the same object.** -/
theorem p1kk8_eqN (x : OA) (x' : OB) (ha : x'.1.1 = x.1.1) (hη : ηB x'.1.2 = ηA x.1.2) :
    p1hfObj h x = p1hfObj h' x' := by
  by_cases h0 : x.1.1 = 0
  · obtain ⟨d, u⟩ := p1hfObj_zero_dom_u h x h0
    obtain ⟨d', u'⟩ := p1hfObj_zero_dom_u h' x' (ha.trans h0)
    refine p1kk7_map_ext (d.trans ((congrArg p1NDom0 hl.symm).trans d'.symm))
      (u.trans (HEq.trans ?_ u'.symm))
    rw [hη, hA]
  · obtain ⟨d, u⟩ := p1hfObj_ne_dom_u h x h0
    obtain ⟨d', u'⟩ := p1hfObj_ne_dom_u h' x' (ha ▸ h0)
    have key : ∀ (l l' : Fin 3) (a a' : ℂ) (_ : l' = l) (_ : a' = a) h1 h2 h1' h2',
        p1NDomSa l a h1 h2 = p1NDomSa l' a' h1' h2' := by
      rintro l _ a _ rfl rfl _ _ _ _; rfl
    refine p1kk7_map_ext (d.trans ((key _ _ _ _ hl ha _ _ _ _).trans d'.symm))
      (u.trans (HEq.trans ?_ u'.symm))
    rw [hη, hA, ha]

include h1 h1' in
/-- The change of atlas on the readings of the forms. -/
theorem p1kk8_relN {R : ScOperator (ntFib C) (ntFib C')}
    (hR : ∀ (ξ : Form E2 sphTree2.X) (w : (ntFib C) 0), IsAntiOff jStd sphTree2.X ntCentre2.fold ξ →
      IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) ξ w.1 →
      IsFormRep (A := (C').ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) ξ (R 0 w).1)
    {T : P1hdTw twoSpheres} {l : Fin 3 → Fin 3} {a : ℂ} {η : Section E2 twoSpheres}
    {w : (ntFib C) 0} {d : ℝ} {α β : StableMap omS2 3 3 d} (hαβ : α = β)
    (haut : ∀ g : α.Iso α, g = StableMap.Iso.refl α) {ζ : Form E2 α.dom} {ζ' : Form E2 β.dom}
    (hz : HEq ζ ζ') (H : P1kaOut C T l a η w α ζ) : P1kaInt C' T l a η (R 0 w) β ζ' where
  zero h0 := by
    obtain ⟨hz', F, F1, F2, F3⟩ := H.zero h0
    exact ⟨hz', F, hR _ _ F1 F2, p1kk8_int hαβ haut hz F3⟩
  ne h0 := by
    obtain ⟨hz', F, F1, F2, F3⟩ := H.ne h0
    exact ⟨hz', F, hR _ _ F1 F2, p1kk8_int hαβ haut hz F3⟩

/-- The set of the points `(a, x)` such that `(a, S x)` satisfies the bounds of the second chart. -/
def p1kk8GN (D' : P1hfDat) (S : ScOperator EA EB) : Set ((parDom ℂ EA) 0) :=
  {y | ‖y.1‖ < ntA0 C'} ∩ ({y | ‖y.1‖ < saA1 (p1nb_glueCharts C')} ∩ ({y | ‖y.1‖ < D'.s} ∩
    {y | ‖S 0 y.2‖ < D'.r}))

lemma p1kk8GN_isOpen (S : ScOperator EA EB) : IsOpen (p1kk8GN D' S) := by
  have c1 : Continuous fun y : (parDom ℂ EA) 0 => ‖y.1‖ := continuous_fst.norm
  exact (isOpen_lt c1 continuous_const).inter ((isOpen_lt c1 continuous_const).inter
    ((isOpen_lt c1 continuous_const).inter (isOpen_lt ((S 0).continuous.comp continuous_snd).norm
      continuous_const)))

variable (F : P1htFit (A := ntA2 C) C.δ D.r) (F' : P1htFit (A := ntA2 C') C.δ D'.r)
  (hC : F.C = C) (hC' : F'.C = C')

include h1 h1' hA hl hC hC' in
/-- **The conditions of the comparison for the charts of type `N`.** -/
theorem p1kk8_datN {S : ScOperator EA EB} (hS : ∀ x, ηB (S 0 x) = ηA x)
    {R : ScOperator (ntFib F.C) (ntFib F'.C)}
    (hR : ∀ (ξ : Form E2 sphTree2.X) (w : (ntFib F.C) 0),
      IsAntiOff jStd sphTree2.X ntCentre2.fold ξ →
      IsFormRep (A := F.C.ntAtlas) (δ := F.C.δ) (h0 := F.C.h0) (hmono := F.C.hmono) ξ w.1 →
      IsFormRep (A := F'.C.ntAtlas) (δ := F'.C.δ) (h0 := F'.C.h0) (hmono := F'.C.hmono) ξ
        (R 0 w).1) :
    P1kk7Dat (Φ := p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam F.C))
      (Φ' := p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam F'.C))
      (fun y : ULift.{1} OA => p1hfObj h y.down) (fun y v ζ => (p1htAt F h y.down).Rep v ζ)
      (fun y : ULift.{1} OB => p1hfObj h' y.down) (fun y v ζ => (p1htAt F' h' y.down).Rep v ζ)
      (p1kk8GN D' S) S R := by
  obtain ⟨CF, a1, a2, a3, a4, a5, a6, a7, a8⟩ := F
  obtain ⟨CF', b1, b2, b3, b4, b5, b6, b7, b8⟩ := F'
  obtain rfl : C = CF := hC.symm
  obtain rfl : p1kkRe C C₀ = CF' := hC'.symm
  have key : ∀ (y : ULift.{1} OA) (y' : ULift.{1} OB), y'.down.1 = p1kkPar S y.down.1 →
      p1hfObj h y.down = p1hfObj h' y'.down := fun y y' e =>
    p1kk8_eqN h h' hA hl y.down y'.down (congrArg Prod.fst e)
      ((congrArg ηB (congrArg Prod.snd e)).trans (hS y.down.1.2))
  refine ⟨p1kk8GN_isOpen S, fun y hy => hy.1, fun y hy hyO => ?_, fun y y' _ e => key y y' e,
    fun y y' hy e v t ζ ζ' ht hz hv => ?_⟩
  · obtain ⟨m1, m2, m3⟩ := (mem_p1NO _ _ _ _ _ _ _ _ _).1 hyO.1
    exact ⟨(mem_p1NO _ _ _ _ _ _ _ _ _).2 ⟨hy.2.1, p1kk7_projN h1 h1' isCutoff_stdCutoff m1 hy.2.1
      (hS y.2) m2, hy.2.2.2⟩, hy.2.2.1⟩
  · obtain ⟨m1, m2⟩ := p1ka3_out _ h y.down v ζ hv
    have ha : y'.down.1.1 = y.down.1.1 := congrArg Prod.fst e
    have hη : ηB y'.down.1.2 = ηA y.down.1.2 :=
      (congrArg ηB (congrArg Prod.snd e)).trans (hS y.down.1.2)
    refine p1ka3_in _ h' y'.down (R 0 v.1.down) t ζ' ?_ ⟨p1kk8_anti (key y y' e) hz m1, ?_⟩
    · refine ht.trans ?_
      rw [ha]; rfl
    · have hη' : p1NEta (p1nb_isStdNeck C') (C').δ (C').h0 (C').hmono (p1nb_dense C') y'.down.1.2 =
        ηA y.down.1.2 := hη
      rw [hη', ha, hA, hl]
      exact p1kk8_relN h1 h1' hR (key y y' e) (p1hf_aut h y.down) hz m2

include h1 h1' in
/-- The change of atlas between the fibres of two tree charts, in both directions. -/
theorem p1kk8_exists_R {CF CF' : NTChart sphTree2 ntCentre2} (hC : CF = C) (hC' : CF' = C') :
    (∃ R : ScOperator (ntFib CF) (ntFib CF'), ∀ (ξ : Form E2 sphTree2.X) (w : (ntFib CF) 0),
      IsAntiOff jStd sphTree2.X ntCentre2.fold ξ →
      IsFormRep (A := CF.ntAtlas) (δ := CF.δ) (h0 := CF.h0) (hmono := CF.hmono) ξ w.1 →
      IsFormRep (A := CF'.ntAtlas) (δ := CF'.δ) (h0 := CF'.h0) (hmono := CF'.hmono) ξ (R 0 w).1) ∧
    ∃ R : ScOperator (ntFib CF') (ntFib CF), ∀ (ξ : Form E2 sphTree2.X) (w : (ntFib CF') 0),
      IsAntiOff jStd sphTree2.X ntCentre2.fold ξ →
      IsFormRep (A := CF'.ntAtlas) (δ := CF'.δ) (h0 := CF'.h0) (hmono := CF'.hmono) ξ w.1 →
      IsFormRep (A := CF.ntAtlas) (δ := CF.δ) (h0 := CF.h0) (hmono := CF.hmono) ξ (R 0 w).1 := by
  subst hC hC'
  exact ⟨p1kk_exists_fib h1 h1', p1kk_exists_fib (C := p1kkRe CF C₀) (C₀ := CF) h1' h1⟩

variable {ι ι' : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (hsub : p1hfOb (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1nb_glueCharts C)
    (p1nb_sigDisc C) C.hδ0 isCutoff_stdCutoff h ⊆ ⋃ i, Ob i)
  {Ob' : ι' → Set (StableMap omS2 3 3 (C.δ 0))}
  {haut' : ∀ α ∈ ⋃ i, Ob' i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (hsub' : p1hfOb (p1nb_isStdNeck C') C.δ C.h0 C.hmono (p1nb_dense C') (p1nb_glueCharts C')
    (p1nb_sigDisc C') C.hδ0 isCutoff_stdCutoff h' ⊆ ⋃ i, Ob' i)
  (h2 : ∀ j, (ntA2 C).s0 j = 1) (h2' : ∀ j, (ntA2 C').s0 j = 1)

include hA hl hC hC' in
/-- **The bundles over two charts of type `N` with the same twist** and two tree charts are locally
comparable at the points over `a = 0` with the same section. -/
theorem p1kk8_locN {κw Dw : ℝ} (hW : P1ndtWt C.δ κw Dw)
    (q : (p1htBd (haut := haut) F h h2 hsub).toB.O)
    (q' : (p1htBd (haut := haut') F' h' h2' hsub').toB.O) (ha : (ULift.down q : OA).1.1 = 0)
    (ha' : (ULift.down q' : OB).1.1 = 0)
    (hη : ηB (ULift.down q' : OB).1.2 = ηA (ULift.down q : OA).1.2) :
    P1zbLocAt (p1htBd (haut := haut) F h h2 hsub).toB (p1htBd (haut := haut') F' h' h2' hsub').toB
      q q' := by
  have g1 := p1ht_good (haut := haut) F h h2 hsub
  have g2 := p1ht_good (haut := haut') F' h' h2' hsub'
  obtain ⟨S, hS⟩ := p1kk_exists_one (p1nb_isStdNeck C) (p1nb_isStdNeck C') C.h0 C.hmono
    (p1nb_dense C) (p1nb_dense C') (p1nb_glueCharts C) (p1nb_glueCharts C') h2 h2' C.hδ0 C.hδ hW
  obtain ⟨S', hS'⟩ := p1kk_exists_one (p1nb_isStdNeck C') (p1nb_isStdNeck C) C.h0 C.hmono
    (p1nb_dense C') (p1nb_dense C) (p1nb_glueCharts C') (p1nb_glueCharts C) h2' h2 C.hδ0 C.hδ hW
  obtain ⟨⟨R, hR⟩, R', hR'⟩ := p1kk8_exists_R h2 h2' hC hC'
  have d := p1kk8_datN h2 h2' h h' hA hl F F' hC hC' hS hR
  have d' := p1kk8_datN (C := C') (C₀ := C) h2' h2 h' h hA.symm hl.symm F' F hC' hC hS' hR'
  have e : (ULift.down q' : OB).1 = p1kkPar S (ULift.down q : OA).1 := by
    refine Prod.ext (ha'.trans ha.symm) (p1kk_eta_inj _ _ _ _ _ ?_)
    exact hη.trans (hS _).symm
  have e' : (ULift.down q : OA).1 = p1kkPar S' (ULift.down q' : OB).1 := by
    refine Prod.ext (ha.trans ha'.symm) (p1kk_eta_inj _ _ _ _ _ ?_)
    exact hη.symm.trans (hS' _).symm
  refine p1kk7_locAt g1 g2 (fun y => p1hf_aut h (ULift.down y))
    (fun y => p1hf_aut h' (ULift.down y)) (fun y y' hy => ULift.ext _ _ (p1hf_inj h _ _ h2 hy.some))
    (fun y y' hy => ULift.ext _ _ (p1hf_inj h' _ _ h2' hy.some)) d d' ?_ ?_ e
  · refine ⟨?_, ?_, ?_, ?_⟩
    · change ‖(ULift.down q : OA).1.1‖ < _
      rw [ha, norm_zero]; exact ntA0_pos _
    · change ‖(ULift.down q : OA).1.1‖ < _
      rw [ha, norm_zero]; exact saA1_pos _
    · change ‖(ULift.down q : OA).1.1‖ < _
      rw [ha, norm_zero]; exact D'.spos
    · change ‖S 0 (ULift.down q : OA).1.2‖ < _
      exact (congrArg (fun z => ‖z.2‖) e).symm.trans_lt (p1hf_norm_lt (ULift.down q' : OB))
  · refine ⟨?_, ?_, ?_, ?_⟩
    · change ‖(ULift.down q' : OB).1.1‖ < _
      rw [ha', norm_zero]; exact ntA0_pos _
    · change ‖(ULift.down q' : OB).1.1‖ < _
      rw [ha', norm_zero]; exact saA1_pos _
    · change ‖(ULift.down q' : OB).1.1‖ < _
      rw [ha', norm_zero]; exact D.spos
    · change ‖S' 0 (ULift.down q' : OB).1.2‖ < _
      exact (congrArg (fun z => ‖z.2‖) e').symm.trans_lt (p1hf_norm_lt (ULift.down q : OA))

end N

end GWMemoir
