import GWMemoir.P1NCTAbs
import GWMemoir.P1NCQReg
import GWMemoir.P1NCF2
import GWMemoir.S2QRegMain

/-!
# The model on the main sphere for the filled section of a ghost-bubble chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7 (p. 102)
and 4.23 (p. 118), for genus `0`, three marked points, `Q = ℙ¹ = S²`, `J = jStd`, at the centre
`u₀ = p1NFold` of the chart of a stratum `D_{ij}`, with the local addition `p1NLoc`.

The first model of the patching (`GWMemoir.P1NCTAbs`) is the section `qF` of the identity of
`S²` (`GWMemoir.S2Q.qF`) for the atlas `B = p1ncbAtlas` of the discs on the main sphere.

* **`p1nct_frameGood`**: `jStd` read in a chart of `S²` is the constant `b · R`, `b = ±1`
  (`GWMemoir.S2DegLin.s2J_rot_const`), so every atlas along the identity satisfies the frame
  condition `QFrameGood`; with `GWMemoir.S2Q.prop_4_7_qF_reg`, **`p1nct_prop_4_7_qF`**:
  Proposition 4.7 for `qF` on the ball of radius `qRegRad`.
* `p1nctQ1B`: the sc-operator `ξ ↦ (1 − χ₄) ξ` from the fibre blocks at `u₀` to the fibre blocks
  of `B` (disc `i` of `A` to disc `i` of `B`, `0` on the last disc of `B`), with
  `p1ncrQ1 = p1nctQ1B ∘ ι` (`p1nctQ1B_comp`);
* **`p1nctQ1B_rep`**: it maps a representative of a form `ξ` along `u₀` to a representative of
  the form `(1 − χ₄) ξ` on the main sphere, anti-linear when `ξ` is; **`p1nctQ1B_mem`**: it maps
  the fibre at `u₀` into the fibre over the identity of `S²`;
* **`p1nctQ1`**: `Q₁ : F_{u₀} → F_{id}` as an sc-operator, `ι ∘ Q₁ = p1ncrQ1`
  (`p1nctQ1_coe`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The frame condition -/

/-- **Every atlas along the identity of `S²` satisfies the frame condition** for `jStd`:
`jStd` read in the chart at `c` is a constant `b · R` with `b² = 1`. -/
theorem p1nct_frameGood (B : SectionAtlas (E := E2) sphere3 ncMU) :
    S2Q.QFrameGood jStd ncMU B := by
  intro i p _
  obtain ⟨b, hb, hJ⟩ := S2DegLin.s2J_rot_const (ncMU (B.center i))
  have e : ∀ q : ℝ × ℝ, S2Q.qKp jStd ncMU (B.center i) (B.ε i) q = b • s2Rot := fun q =>
    hJ _
  rw [e, e]
  refine S2Q.isUnit_add_self ?_
  refine ContinuousLinearMap.ext fun v => ?_
  have h := congrArg (fun L : E2 →L[ℝ] E2 => L v) s2Rot_sq
  simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply,
    ContinuousLinearMap.id_apply] at h
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, map_smul, h,
    _root_.neg_apply, ContinuousLinearMap.id_apply, smul_neg, smul_smul, ← sq, hb,
    one_smul]

section Model

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hG : GlueCharts A)
  (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hs0 : ∀ j, 1 ≤ A.s0 j)

local notation "BB" => p1ncbAtlas hA hs0
local notation "SB" => S2Q.qSecSc contMDiff_ncMU (p1ncb_discsInCharts hA hs0) δ h0 hmono
local notation "FS" => S2Q.qFibSc jStd contMDiff_ncMU (p1ncb_discsInCharts hA hs0) δ h0 hmono
local notation "FU" => p1ncgFib hA δ h0 hmono hG hδ hδ0
local notation "FB" => fibreBlocks (p1NAtlas A hA) δ h0 hmono
local notation "FBB" => fibreBlocks BB δ h0 hmono

/-- **Proposition 4.7 for the section of the identity of `S²`** on the ball of radius
`qRegRad`, for the atlas `B` of the discs on the main sphere. -/
theorem p1nct_prop_4_7_qF :
    Prop_4_7 (ball 0 (S2Q.qRegRad jStd p1NLoc contMDiff_ncMU (p1ncb_discsInCharts hA hs0)))
      (S2Q.qF jStd p1NLoc contMDiff_ncMU (p1ncb_discsInCharts hA hs0) (p1ncbGlue hA hs0)
        δ h0 hmono) :=
  S2Q.prop_4_7_qF_reg jStd p1NLoc contMDiff_ncMU (p1ncb_discsInCharts hA hs0) (p1ncbGlue hA hs0)
    δ h0 hmono (p1nct_frameGood _)

/-- `qF` has `C^∞` level maps. -/
theorem p1nct_lacLvl_qF :
    LacLvl (S2Q.qF jStd p1NLoc contMDiff_ncMU (p1ncb_discsInCharts hA hs0) (p1ncbGlue hA hs0)
      δ h0 hmono) :=
  ⟨S2Q.mapsTo_level_qF jStd p1NLoc contMDiff_ncMU (p1ncb_discsInCharts hA hs0)
      (p1ncbGlue hA hs0) δ h0 hmono,
    S2Q.contDiff_levelMap_qF jStd p1NLoc contMDiff_ncMU (p1ncb_discsInCharts hA hs0)
      (p1ncbGlue hA hs0) δ h0 hmono⟩

/-! ## 2. The cut-off towards the main sphere -/

/-- **`ξ ↦ (1 − χ₄) ξ`** from the fibre blocks at `u₀` to the fibre blocks of the atlas `B`,
`0` on the last disc of `B`. -/
def p1nctQ1B : ScOperator FB FBB :=
  ((p1ncbPull (Neck.scCylOff 2 δ h0 hmono) (p1ncrIxF A)).prodMap (ScOperator.zero _ _)).comp
    (p1ncrMF hA δ h0 hmono)

lemma p1nctQ1B_comp (m : ℕ) (w : FU m) :
    p1ncrQ1 hA δ h0 hmono hG hδ hδ0 hs0 m w = p1nctQ1B hA δ h0 hmono hs0 m w.1 := rfl

/-- The form `(1 − χ₄) ξ` on the main sphere. -/
def p1nctCut (ξ : Form E2 twoSpheres) : Form E2 sphere3 :=
  fun y => (1 - p1ncsChi4 (Sum.inl y)) • ξ (Sum.inl y)

include hA hs0 in
lemma p1nctCut_anti {ξ : Form E2 twoSpheres} (h : IsAntiOff jStd twoSpheres p1NFold ξ) :
    IsAntiOff jStd sphere3 ncMU (p1nctCut ξ) := fun z _ => by
  by_cases hz : ∀ p ∈ twoSpheres.nodes, (Sum.inl z : twoSpheres.S) ∉ p
  · exact Submodule.smul_mem _ _ (h _ hz)
  · push Not at hz
    have h1 : p1ncsChi4 (Sum.inl z) = 1 := (p1ncrChi4_cut hA hs0).nodal hz
    change (1 - p1ncsChi4 (Sum.inl z)) • ξ (Sum.inl z) ∈ _
    rw [h1, sub_self, zero_smul]
    exact Submodule.zero_mem _

/-- `(1 − χ₄) ξ` read in the chart of a point of the main sphere. -/
lemma p1nctCut_formAt (ξ : Form E2 twoSpheres) (z y : S2) :
    formAt ncMU z (p1nctCut ξ) y =
      (1 - p1ncsChi4 (Sum.inl y)) • formAt p1NFold (Sum.inl z) ξ (Sum.inl y) := by
  change (tangentCoordChange 𝓘(ℝ, E2) y z y).comp
      (((1 - p1ncsChi4 (Sum.inl y)) • ξ (Sum.inl y)).comp (tangentCoordChange 𝓘(ℝ, E2) z y y)) =
    (1 - p1ncsChi4 (Sum.inl y)) • (tangentCoordChange 𝓘(ℝ, E2) y z y).comp
      ((ξ (Sum.inl y)).comp
        (tangentCoordChange 𝓘(ℝ, E2) (Sum.inl z : S22) (Sum.inl y) (Sum.inl y)))
  rw [tangentCoordChange_inl]
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, map_smul]

/-- `(1 − χ₄) ξ` vanishes on the disc of radius `1` at `e₂`, read in its chart. -/
lemma p1nctCut_far (ξ : Form E2 twoSpheres) (d : Fin 2) (k : Fin (Module.finrank ℝ E2)) :
    (fun p => discCut p * crd k (formAt ncMU (pt 2 : S2) (p1nctCut ξ)
      (sphere3.discPt (pt 2 : S2) 1 p) (EuclideanSpace.single d 1))) =ᵐ[cyl] 0 := by
  filter_upwards [ae_disc_or_ext] with p hp
  rcases hp.2 with hpD | hpE
  · erw [p1nctCut_formAt, p1ncbChi4_far hpD]
    simp
  · simp [discCut_eq_zero (not_mem_closedDisc_of_extD hpE)]

/-- **`Q₁` on the representatives**: a representative of a form `ξ` along `u₀` goes to a
representative of `(1 − χ₄) ξ` on the main sphere, for the atlas `B`. -/
theorem p1nctQ1B_rep {ξ : Form E2 twoSpheres} {w : FB 0}
    (hr : IsFormRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) ξ w) :
    IsFormRep (A := BB) (δ := δ) (h0 := h0) (hmono := hmono) (p1nctCut ξ)
      (p1nctQ1B hA δ h0 hmono hs0 0 w) := by
  refine ⟨fun i' d k => ?_, fun j k => j.elim0⟩
  induction i' using Fin.lastCases with
  | last =>
    have e : fDiscBlock (A := BB) (p1nctQ1B hA δ h0 hmono hs0 0 w) (Fin.last A.nd) d k = 0 :=
      p1ncbPull_none (Neck.scCylOff 2 δ h0 hmono) (f := p1ncrIxF A) (k := (Fin.last A.nd, d, k))
        (by simp [p1ncrIxF]) 0 _
    rw [e]
    have hcen : (BB).center (Fin.last A.nd) = pt 2 := p1ncbCen_last
    have hsc : (BB).ε (Fin.last A.nd) = 1 := p1ncbSc_last
    refine val_zero_ae.trans (EventuallyEq.symm ?_)
    change (fun p => discCut p * crd k (formAt ncMU ((BB).center (Fin.last A.nd)) (p1nctCut ξ)
      (sphere3.discPt ((BB).center (Fin.last A.nd)) ((BB).ε (Fin.last A.nd)) p)
      (EuclideanSpace.single d 1))) =ᵐ[cyl] 0
    rw [hcen, hsc]
    exact p1nctCut_far ξ d k
  | cast i =>
    have e : fDiscBlock (A := BB) (p1nctQ1B hA δ h0 hmono hs0 0 w) i.castSucc d k =
        (p1ncrMF hA δ h0 hmono 0 w).1 (i, d, k) :=
      p1ncbPull_some (Neck.scCylOff 2 δ h0 hmono) (f := p1ncrIxF A) (k := (i.castSucc, d, k))
        (i := (i, d, k)) (by simp [p1ncrIxF]) 0 _
    rw [e]
    have hQ := coeFn_p1ncbMulF δ h0 hmono
      (fun i => contDiff_p1ncbC (A := p1NAtlas A hA) twoSpheres_target p1ncb_one_sub_smooth i)
      (fun i => tsupport_p1ncbC (A := p1NAtlas A hA) _ i) w i d k
    have hcase : (∃ z, A.center i = Sum.inl z) ∨ ∃ z, A.center i = Sum.inr z := by
      rcases A.center i with z | z
      exacts [Or.inl ⟨z, rfl⟩, Or.inr ⟨z, rfl⟩]
    rcases hcase with ⟨z, hci⟩ | ⟨z, hci⟩
    · have hcen : (BB).center i.castSucc = z := (p1ncbCen_cast i).trans (by rw [hci]; rfl)
      have hsc : (BB).ε i.castSucc = A.ε i := (p1ncbSc_cast i).trans (by rw [hci]; rfl)
      filter_upwards [hQ, hr.1 i d k] with p h1 h2
      refine h1.trans ?_
      change p1ncbC (p1NAtlas A hA) (fun y => 1 - p1ncsChi4 y) i p * H.val (w.1 (i, d, k)) p =
        discCut p * crd k (formAt ncMU ((BB).center i.castSucc) (p1nctCut ξ)
          (sphere3.discPt ((BB).center i.castSucc) ((BB).ε i.castSucc) p)
          (EuclideanSpace.single d 1))
      have h2' : H.val (w.1 (i, d, k)) p = formDiscRep (p1NAtlas A hA) i d k ξ p := h2
      rw [h2', hcen, hsc]
      change chiP p * (1 - p1ncsChi4 (twoSpheres.discPt (A.center i) (A.ε i) p)) *
          (discCut p * crd k (formAt p1NFold (A.center i) ξ
            (twoSpheres.discPt (A.center i) (A.ε i) p) (EuclideanSpace.single d 1))) = _
      rw [hci, discPt_inl_two]
      erw [p1nctCut_formAt]
      have key : ∀ t c : ℝ, chiP p * t * (discCut p * c) = discCut p * (t * c) := fun t c => by
        linear_combination t * c * p1ncb_discCut_chiP p
      rw [_root_.smul_apply, map_smul, smul_eq_mul]
      exact key _ _
    · have hcen : (BB).center i.castSucc = pt 2 := (p1ncbCen_cast i).trans (by rw [hci]; rfl)
      have hsc : (BB).ε i.castSucc = 1 := (p1ncbSc_cast i).trans (by rw [hci]; rfl)
      have hz : ∀ p, p1ncbC (p1NAtlas A hA) (fun y => 1 - p1ncsChi4 y) i p = 0 := fun p => by
        have h1 : p1ncsChi4 (twoSpheres.discPt (A.center i) (A.ε i) p) = 1 := by
          rw [hci, discPt_inr_two]; exact p1ncsCut_inr (by norm_num) (by norm_num) _
        change chiP p * (1 - p1ncsChi4 (twoSpheres.discPt (A.center i) (A.ε i) p)) = 0
        rw [h1]; ring
      filter_upwards [hQ, p1nctCut_far ξ d k] with p h1 h2
      refine h1.trans ?_
      rw [hz, zero_mul]
      change 0 = discCut p * crd k (formAt ncMU ((BB).center i.castSucc) (p1nctCut ξ)
        (sphere3.discPt ((BB).center i.castSucc) ((BB).ε i.castSucc) p)
        (EuclideanSpace.single d 1))
      rw [hcen, hsc]
      exact h2.symm

/-- **`Q₁` maps the fibre at `u₀` into the fibre over the identity of `S²`.** -/
theorem p1nctQ1B_mem {w : FB 0} (hw : w ∈ fibreSpace jStd (p1NAtlas A hA) δ h0 hmono) :
    p1nctQ1B hA δ h0 hmono hs0 0 w ∈ fibreSpace jStd BB δ h0 hmono := by
  have hmap : MapsTo (p1nctQ1B hA δ h0 hmono hs0 0)
      (formsSub jStd (p1NAtlas A hA) δ h0 hmono : Set (FB 0))
      (formsSub jStd BB δ h0 hmono : Set (FBB 0)) := by
    rintro v ⟨ξ, ha, hv⟩
    exact ⟨p1nctCut ξ, p1nctCut_anti hA hs0 ha, p1nctQ1B_rep hA δ h0 hmono hs0 hv⟩
  have hw' : w ∈ closure (formsSub jStd (p1NAtlas A hA) δ h0 hmono : Set (FB 0)) := by
    rw [← Submodule.topologicalClosure_coe]; exact hw
  have := map_mem_closure (p1nctQ1B hA δ h0 hmono hs0 0).continuous hw' hmap
  rw [← Submodule.topologicalClosure_coe] at this
  exact this

/-- **`Q₁ : ξ ↦ (1 − χ₄) ξ`** from the fibre at `u₀` to the fibre over the identity of `S²` for
the atlas `B`, as an sc-operator. -/
def p1nctQ1 : ScOperator FU FS :=
  (p1nctQ1B hA δ h0 hmono hs0).restrict (p1ncg_formsDense hA δ h0 hmono hG hδ hδ0)
    (formsDense_of_discsInCharts rfl sphere3_chartsOnto contMDiff_ncMU jStd BB
      (p1ncb_discsInCharts hA hs0) δ h0 hmono)
    fun _ hw => p1nctQ1B_mem hA δ h0 hmono hs0 hw

/-- `ι ∘ Q₁ = p1ncrQ1` on every level. -/
lemma p1nctQ1_coe (m : ℕ) (w : FU m) :
    ((p1nctQ1 hA δ h0 hmono hG hδ hδ0 hs0 m w).1 : FBB m) =
      p1ncrQ1 hA δ h0 hmono hG hδ hδ0 hs0 m w := rfl

end Model

end GWMemoir
