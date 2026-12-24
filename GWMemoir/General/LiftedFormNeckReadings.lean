import GWMemoir.General.LiftedFormNeckCalculus
import GWMemoir.General.LiftedFormTransition

/-!
# The lifted family on the long necks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 3.6, equation (3.9), and the proof of
Proposition 3.39.  Let `D` be good data, `q = (a, v, η)` and `ξ` with the forms along `u`.  In the neck at a nodal
point `x`, on the part `s ≤ R/2 + M`, and for `a_x = 0` on the whole neck:

* **`GoodData.pair_on_neck`**: `(⊕_a u, ⊕_a η)` is the glued function `wideGlue` of the pairs `(u, η)`;
* **`GoodData.form_on_neck`**: the value on `∂_s` of `⊕̂_a ξ` is the glued function of the values of `ξ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Module
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace GWMemoir.General

open HolAtlas GWMemoir.P1soHolChart SmallDiskStructure

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)}

namespace GoodData

variable {D : GoodData α} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {J : AlmostComplexStructure E Q} (q : D.params o hβ) (x : nodalPts α.dom)

/-- The length of the neck at `x`. -/
abbrev neckLen (q : D.params o hβ) (x : nodalPts α.dom) : ℝ := lenAt (gl q).1 x

/-- The map `⊕_a u` as a map on `S°`. -/
def gmap (q : D.params o hβ) (y : α.dom.S) : Q :=
  D.𝒟.gluedMap (gl q).toPlumbing β D.A.neckQ α.u (D.𝒟.proj (gl q).toPlumbing y)

/-- The section `⊕_a η` as a section over `S°`. -/
def gsec (q : D.params o hβ) (y : α.dom.S) : E :=
  D.𝒟.glueSection D.A β (gl q) (D.secOf q.1) (D.𝒟.proj (gl q).toPlumbing y)

/-- The values of `ξ` on `∂_s` in the neck at `x`, with a cut-off at `s = 0`. -/
def formBlock (w : D.Fu J 0) (x : nodalPts α.dom) (p : ℝ × ℝ) : E :=
  Real.smoothTransition p.1 • D.A.formVal (D.formOf J w) x p

lemma formBlock_periodic (w : D.Fu J 0) (x : nodalPts α.dom) (s t : ℝ) :
    formBlock w x (s, t + 1) = formBlock w x (s, t) := by
  simp only [formBlock]
  exact congrArg _ (polarRead_per _ _ _ _ _)

variable {q x} {p : ℝ × ℝ}

lemma neckPt_mem_disk (hp : 0 < p.1) : D.A.neckPt x p ∈ D.𝒟.disk x 1 ∧ D.𝒟.chart x (D.A.neckPt x p) = expPolar p := by
  have hn : ‖expPolar p‖ < 1 := by
    rw [norm_expPolar, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
  rw [D.isGluingData.neckPt_eq]
  exact ⟨pt_mem_disk hn.le hn, chart_pt hn.le⟩

lemma neckPt_mem_dom (hp : 0 < p.1) (h : (gl q).toPlumbing.at' x ≠ 0 → p.1 < neckLen q x) :
    D.A.neckPt x p ∈ D.𝒟.dom (gl q).toPlumbing := by
  refine (mem_dom_iff (disk_subset_cdisk _ _ (neckPt_mem_disk hp).1)).2 fun h0 => ?_
  rw [(neckPt_mem_disk hp).2, at_eq_expPolar h0]
  exact norm_expPolar_lt_iff.2 (h h0)

private lemma core_of_zero (hp : 0 < p.1) (h0 : (gl q).toPlumbing.at' x = 0) :
    ∀ x', (gl q).toPlumbing.at' x' ≠ 0 → D.A.neckPt x p ∉ D.𝒟.disk x' 1 := fun x' h1 h2 => by
  obtain rfl := SmallDiskStructure.eq_of_mem (disk_subset_cdisk _ _ h2) (disk_subset_cdisk _ _ (neckPt_mem_disk hp).1)
  exact h1 h0

private lemma aux (b : ℝ) (c P P' : E × E) : b • (c + P) + (1 - b) • (c + P') = c + (b • P + (1 - b) • P') := by
  module

/-- **The pair `(⊕_a u, ⊕_a η)` on the long neck.** -/
theorem pair_on_neck {M : ℕ} (hp : 0 < p.1) (h : (gl q).toPlumbing.at' x ≠ 0 →
    p.1 ≤ neckLen q x / 2 + M ∧ M < neckLen q x / 2) :
    (D.A.neckQ x (gmap q (D.A.neckPt x p)), rd (D.A.neckQ x) (gmap q (D.A.neckPt x p)) (gsec q (D.A.neckPt x p))) =
      D.A.neckPairConst (D.secOf q.1) x + wideGlue β M ((gl q).1 (nodeOf x)) (D.A.neckPairRem (D.secOf q.1) x)
        (D.A.neckPairRem (D.secOf q.1) (partner x)) p := by
  have hu := D.centre.smooth
  by_cases h0 : (gl q).toPlumbing.at' x = 0
  · have hc := core_of_zero hp h0
    have h1 : (gl q).1 (nodeOf x) = 0 := by by_contra h1; exact at_ne_zero_iff.2 h1 h0
    have g1 : gsec q (D.A.neckPt x p) = D.secOf q.1 (D.A.neckPt x p) :=
      glueSection_core (η := D.secOf q.1) D.isGluingData hβ hu.continuous
        (D.isContSection_sec _) (D.isMatching_sec _) ((HolAtlas.mem_glueCore_iff_disk D.isGluingData).2 hc)
    have g2 : gmap q (D.A.neckPt x p) = α.u (D.A.neckPt x p) := gluedMap_core hβ D.isGluingData.glueCharts hc
    rw [wideGlue, if_pos h1, ← neckPair_eq x hp.le, neckPair, g1, g2]
    rfl
  · obtain ⟨h1, h2⟩ := h h0
    have h3 : p.1 < neckLen q x := by linarith
    have h1' := at_ne_zero_iff.1 h0
    have g1 : D.A.neckQ x (gmap q (D.A.neckPt x p)) = D.A.glueU β (gl q).1 x p :=
      chart_gluedMap_neckPt D.isGluingData hβ h0 hp h3
    have g2 : rd (D.A.neckQ x) (gmap q (D.A.neckPt x p)) (gsec q (D.A.neckPt x p)) =
        D.A.glueH β (gl q).1 (D.secOf q.1) x p :=
      rd_glueSection_neckPt (η := D.secOf q.1) D.isGluingData hβ hu.continuous (D.isContSection_sec _)
        (D.isMatching_sec _) h0 hp h3
    rw [wideGlue_eq hβ h1' h1, g1, g2]
    have e1 := neckPair_eq (A := D.A) (η := D.secOf q.1) x hp.le
    have e2 := neckPair_eq (A := D.A) (η := D.secOf q.1) (partner x)
      (p := (neckLen q x - p.1, glTwist ((gl q).1 (nodeOf x)) - p.2)) (sub_nonneg.2 h3.le)
    have e3 : D.A.neckPairConst (D.secOf q.1) (partner x) = D.A.neckPairConst (D.secOf q.1) x :=
      neckPairConst_partner D.centre.matching (D.isMatching_sec _) x
    have e4 : (D.A.glueU β (gl q).1 x p, D.A.glueH β (gl q).1 (D.secOf q.1) x p) =
        β (p.1 - neckLen q x / 2) • D.A.neckPair (D.secOf q.1) x p + (1 - β (p.1 - neckLen q x / 2)) •
          D.A.neckPair (D.secOf q.1) (partner x) (neckLen q x - p.1, glTwist ((gl q).1 (nodeOf x)) - p.2) := rfl
    rw [e4, e1, e2, e3]
    exact aux _ _ _ _

/-- **The value of `⊕̂_a ξ` on `∂_s` on the long neck.** -/
theorem form_on_neck (w : D.Fu J 0) {M : ℕ} (hp : 1 ≤ p.1) (h : (gl q).toPlumbing.at' x ≠ 0 →
    p.1 ≤ neckLen q x / 2 + M ∧ M + 1 ≤ neckLen q x / 2) :
    rd (D.A.neckQ x) (gmap q (D.A.neckPt x p)) (D.𝒟.pullForm (gl q).toPlumbing (gluedOf q w) (D.A.neckPt x p)
      (Dsymm (D.A.neck x) (expPolar p) (dPolar p))) =
        wideGlue β M ((gl q).1 (nodeOf x)) (formBlock w x) (fun p => -formBlock w (partner x) p) p := by
  have hu := D.centre.smooth
  have hp0 : 0 < p.1 := by linarith
  have hS : IsGluedForm D.A (D.JJ J) (gl q).1 (D.A.hatTotalGlue β (gl q).1 (D.formOf J w)) :=
    isGluedForm_hatTotalGlue hβ D.isGluingData.disjointNecks (gl q).2 hu D.centre.sep (D.isForm_formOf J w)
  obtain ⟨hd, hch⟩ := neckPt_mem_disk (D := D) (x := x) hp0
  have hone : ∀ (y : nodalPts α.dom) {r : ℝ × ℝ}, 1 ≤ r.1 → formBlock w y r = D.A.formVal (D.formOf J w) y r :=
    fun y r hr => by rw [formBlock, Real.smoothTransition.one_of_one_le hr, one_smul]
  by_cases h0 : (gl q).toPlumbing.at' x = 0
  · have hc := core_of_zero hp0 h0
    have h1 : (gl q).1 (nodeOf x) = 0 := by by_contra h1; exact at_ne_zero_iff.2 h1 h0
    have hdom := neckPt_mem_dom (q := q) (x := x) hp0 fun h => absurd h0 h
    have hcore := (HolAtlas.mem_glueCore_iff_disk (b := gl q) D.isGluingData).2 hc
    rw [wideGlue, if_pos h1, hone x hp, gmap, gluedMap_core hβ D.isGluingData.glueCharts hc, gluedOf,
      SmallDiskStructure.glueForm, pullForm_descForm hS hdom, preForm_core D.isGluingData hcore,
      hatTotalGlue_core hcore]
    rfl
  · obtain ⟨h1, h2⟩ := h h0
    have h3 : p.1 < neckLen q x := by linarith
    have h1' := at_ne_zero_iff.1 h0
    have hdom := neckPt_mem_dom (q := q) (x := x) hp0 fun _ => h3
    have k := pullForm_descForm_value (JW := ComplexAlong.of (X := D.𝒟.glue (gl q) α.dom.j agreesOn_j) J
      (contMDiff_gluedMap_of D.isGluingData hβ D.centre.smooth)) D.isGluingData hβ hS h0 hdom hd
    rw [hch] at k
    rw [wideGlue_eq hβ h1' h1, hone x hp, hone (partner x) (by change 1 ≤ neckLen q x - p.1; linarith)]
    have e : D.A.neck x = D.𝒟.chart x := D.isGluingData.neck x
    rw [e]
    refine k.trans ?_
    have h4 : (logE (expPolar p)).1 = p.1 := by rw [← radius_eq_logE (expPolar_ne_zero p), radius_expPolar]
    rw [hatTotalGlue_neck h1' (by rw [h4]; exact ⟨hp0.le, h3.le⟩)]
    refine (comp_logE_expPolar (F := glueVal β (lenAt (gl q).1 x) (glTwist ((gl q).1 (nodeOf x)))
      (D.A.formVal (D.formOf J w) x) fun q => -D.A.formVal (D.formOf J w) (partner x) q) (fun s t => ?_) p).trans rfl
    have p1 : ∀ (y : nodalPts α.dom) s t, D.A.formVal (D.formOf J w) y (s, t + 1) =
      D.A.formVal (D.formOf J w) y (s, t) := fun y s t => polarRead_per _ _ _ _ _
    have p2 := p1 (partner x) (lenAt (gl q).1 x - s) (glTwist ((gl q).1 (nodeOf x)) - (t + 1))
    rw [show glTwist ((gl q).1 (nodeOf x)) - (t + 1) + 1 = glTwist ((gl q).1 (nodeOf x)) - t by ring] at p2
    simp only [glueVal, p1, p2]

end GoodData

end GWMemoir.General
