import GWMemoir.P1BunU2
import GWMemoir.P1BunT53
import GWMemoir.P1CCa23

/-!
# The charts on two spheres of a corner chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.10 (pp. 66–67)
and §5.1 (pp. 135–147).

The atlases `p1csA1`, `p1csA2` of `twoSpheres` at the two nodes of a corner chart, and the atlas
`p1csA2` with the two spheres exchanged, are atlases of charts on `sphTree2` with the weights of
the corner chart.  Their fibres are therefore spaces of the same blocks.

* `p1bucSwA`: an atlas of a constant map with the two spheres exchanged;
  `p1buc3_rep_sw`, `p1buc3_form_sw`: the representatives of `ζ ∘ sw`;
* `p1bucT2`: an atlas of `twoSpheres` read on `sphTree2`; `p1bucNT`: the chart;
* `p1bucC1`, `p1bucC2`, `p1bucC3`: the three charts of a corner chart.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The exchange of the two spheres -/

section Swap

/-- The exchange of the two spheres. -/
def p1bucS (x : twoSpheres.S) : twoSpheres.S := Sum.swap (x : twoSpheres.S)

lemma p1buc3_S_inj : Injective p1bucS := Sum.swap_leftInverse.injective

lemma p1buc3_S_S (x : twoSpheres.S) : p1bucS (p1bucS x) = x := Sum.swap_swap x

lemma p1buc3_disc (x : twoSpheres.S) (ε : ℝ) (p : ℝ × ℝ) :
    twoSpheres.discPt (p1bucS x) ε p = p1bucS (twoSpheres.discPt x ε p) := by
  rcases x with z | z
  · change twoSpheres.discPt (Sum.inr z : S2 ⊕ S2) ε p = _
    rw [p1ns_discPt_inl, p1ns_discPt_inr]; rfl
  · change twoSpheres.discPt (Sum.inl z : S2 ⊕ S2) ε p = _
    rw [p1ns_discPt_inl, p1ns_discPt_inr]; rfl

lemma p1buc3_polar (x : twoSpheres.S) (p : ℝ × ℝ) :
    twoSpheres.polar (nodeChart (p1bucS x)) p = p1bucS (twoSpheres.polar (nodeChart x) p) := by
  rcases x with z | z
  · change holChartInr.symm (expPolar p) = p1bucS (holChartInl.symm (expPolar p))
    rw [nodeSec_holChartInl_symm, nodeSec_holChartInr_symm]; rfl
  · change holChartInl.symm (expPolar p) = p1bucS (holChartInr.symm (expPolar p))
    rw [nodeSec_holChartInl_symm, nodeSec_holChartInr_symm]; rfl

lemma p1buc3_node {x : twoSpheres.S} {q : Sym2 twoSpheres.S} (hq : q ∈ twoSpheres.nodes) :
    p1bucS x ∈ q ↔ (x : twoSpheres.S) ∈ q := by
  obtain rfl : q = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hq
  constructor
  · intro h
    rcases Sym2.mem_iff.1 h with h | h
    · exact Sym2.mem_iff.2 (Or.inr (by rw [← p1buc3_S_S x]; exact congrArg p1bucS h))
    · exact Sym2.mem_iff.2 (Or.inl (by rw [← p1buc3_S_S x]; exact congrArg p1bucS h))
  · intro h
    rcases Sym2.mem_iff.1 h with rfl | rfl
    · exact Sym2.mem_iff.2 (Or.inr rfl)
    · exact Sym2.mem_iff.2 (Or.inl rfl)

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E2 Q] [IsManifold 𝓘(ℝ, E2) ∞ Q] {q₀ : Q}

/-- **The atlas with the two spheres exchanged.** -/
def p1bucSwA (A : SectionAtlas (E := E2) twoSpheres (fun _ => q₀)) (hA : IsStdNeck A) :
    SectionAtlas (E := E2) twoSpheres (fun _ => q₀) where
  nd := A.nd
  center i := p1bucS (A.center i)
  ε := A.ε
  ε_pos := A.ε_pos
  disc_chart i p _ := ⟨Set.eq_univ_iff_forall.1 (twoSpheres_target _) _, mem_extChartAt_source _⟩
  disc_avoid i p hp q hq h := by
    rw [p1buc3_disc] at h
    exact A.disc_avoid i p hp q hq ((p1buc3_node hq).1 h)
  nn := A.nn
  node j := p1bucS (A.node j)
  hol j := nodeChart (p1bucS (A.node j))
  s0 := A.s0
  isHol j := isHolChart_nodeChart _ (by
    obtain ⟨q, hq, h⟩ := A.node_nodal j
    exact ⟨q, hq, (p1buc3_node hq).2 h⟩)
  neck_chart j p _ := ⟨Set.eq_univ_iff_forall.1 (nodeChart_target _) _, mem_extChartAt_source _⟩
  node_nodal j := by
    obtain ⟨q, hq, h⟩ := A.node_nodal j
    exact ⟨q, hq, (p1buc3_node hq).2 h⟩
  nodal_node q hq x hx := by
    obtain ⟨j, hj⟩ := A.nodal_node q hq (p1bucS x) ((p1buc3_node hq).2 hx)
    exact ⟨j, by rw [hj]; exact p1buc3_S_S x⟩
  cover y := by
    rcases A.cover (p1bucS y) with ⟨i, p, hp, h⟩ | ⟨j, h | ⟨p, hp, h⟩⟩
    · exact Or.inl ⟨i, p, hp, by rw [p1buc3_disc, ← h]; exact (p1buc3_S_S y).symm⟩
    · exact Or.inr ⟨j, Or.inl (by rw [← h]; exact (p1buc3_S_S y).symm)⟩
    · refine Or.inr ⟨j, Or.inr ⟨p, hp, ?_⟩⟩
      rw [p1buc3_polar, ← hA j, ← h]; exact (p1buc3_S_S y).symm

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => q₀)} (hA : IsStdNeck A)

theorem p1buc3_std : IsStdNeck (p1bucSwA A hA) := fun _ => rfl

theorem p1buc3_glue (hG : GlueCharts A) (hinj : Injective A.node) :
    GlueCharts (p1bucSwA A hA) :=
  glueCharts_of_isStdNeck (p1buc3_std hA) (fun _ _ h => hinj (p1buc3_S_inj h))
    fun (i : Fin A.nd) p hp (j : Fin A.nn) h => hG.avoid i p hp j (by
      change twoSpheres.discPt (p1bucS (A.center i)) (A.ε i) p = p1bucS (A.node j) at h
      rw [p1buc3_disc] at h
      exact p1buc3_S_inj h)

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **The representatives of `ζ ∘ sw`** in the exchanged atlas. -/
theorem p1buc3_rep_sw {ζ : Section E2 twoSpheres} {v : (blocks A δ h0 hmono) 0}
    (h : IsRep (A := A) ζ v) :
    IsRep (A := p1bucSwA A hA) (δ := δ) (h0 := h0) (hmono := hmono)
      (fun x => ζ (p1bucS x)) (v : (blocks A δ h0 hmono) 0) := by
  have e1 : ∀ (i : Fin A.nd) k, discRep (p1bucSwA A hA) i k (fun x => ζ (p1bucS x)) = discRep A i k ζ :=
    fun i k => funext fun p => by
      change discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2) q₀ q₀ q₀
        (ζ (p1bucS (twoSpheres.discPt (p1bucS (A.center i)) (A.ε i) p)))) = _
      rw [p1buc3_disc, p1buc3_S_S]; rfl
  have e2 : ∀ (j : Fin A.nn) k, neckRep (p1bucSwA A hA) j k (fun x => ζ (p1bucS x)) = neckRep A j k ζ :=
    fun j k => funext fun p => by
      change Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2) q₀ q₀ q₀
        (ζ (p1bucS (twoSpheres.polar (nodeChart (p1bucS (A.node j))) (p.1 + A.s0 j, p.2))))) -
          crd k (ζ (p1bucS (p1bucS (A.node j))))) = _
      rw [p1buc3_polar, p1buc3_S_S, p1buc3_S_S, neckRep, hA j]; rfl
  refine ⟨fun i k => (h.1 i k).trans (EventuallyEq.of_eq (e1 i k).symm), fun j k =>
    ⟨(h.2 j k).1.trans ?_, (h.2 j k).2.trans (EventuallyEq.of_eq (e2 j k).symm)⟩⟩
  change crd k (ζ (A.node j)) = crd k (ζ (p1bucS (p1bucS (A.node j))))
  rw [p1buc3_S_S]

end Swap

/-! ## 2. The exchange on the forms -/

section SwapF

/-- `(ν₁, ν₂) ↦ (ν₂, ν₁)`. -/
def p1bucSf (ν : Form E2 twoSpheres) : Form E2 twoSpheres := p1byTwo (p1byR ν) (p1byL ν)

lemma p1buc3_Sf_Sf (ν : Form E2 twoSpheres) : p1bucSf (p1bucSf ν) = ν := by
  funext x; rcases x with z | z <;> rfl

variable {q₀ : E2} {A : SectionAtlas (E := E2) twoSpheres (fun _ => q₀)} (hA : IsStdNeck A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **The representatives of the exchanged forms.** -/
theorem p1buc3_form_sw {ν : Form E2 twoSpheres} {v : (fibreBlocks A δ h0 hmono) 0} :
    IsFormRep (A := p1bucSwA A hA) (δ := δ) (h0 := h0) (hmono := hmono) (p1bucSf ν)
      (v : (fibreBlocks A δ h0 hmono) 0) ↔ IsFormRep (A := A) ν v := by
  have e1 : ∀ (i : Fin A.nd) d k, formDiscRep (p1bucSwA A hA) i d k (p1bucSf ν) = formDiscRep A i d k ν :=
    fun i d k => funext fun p => by
      rcases hc : (show S2 ⊕ S2 from A.center i) with z | z
      · exact (p1bv_discRep_inr (p1bucSwA A hA) (i := i) (z := z) (congrArg p1bucS hc) d k _ p).trans
          (p1bv_discRep_inl A (z := z) hc d k ν p).symm
      · exact (p1bv_discRep_inl (p1bucSwA A hA) (i := i) (z := z) (congrArg p1bucS hc) d k _ p).trans
          (p1bv_discRep_inr A (z := z) hc d k ν p).symm
  have e2 : ∀ (j : Fin A.nn) k, formNeckRep (p1bucSwA A hA) j k (p1bucSf ν) = formNeckRep A j k ν :=
    fun j k => funext fun p => by
      rcases twoSpheres_nodal_cases (A.node_nodal j) with hc | hc
      · exact (p1bv_neckS_inr (p1bucSwA A hA) (p1buc3_std hA) (j := j) (congrArg p1bucS hc) k _
          p).trans (p1bv_neckS_inl A hA hc k ν p).symm
      · exact (p1bv_neckS_inl (p1bucSwA A hA) (p1buc3_std hA) (j := j) (congrArg p1bucS hc) k _
          p).trans (p1bv_neckS_inr A hA hc k ν p).symm
  constructor
  · exact fun h => ⟨fun i d k => (h.1 i d k).trans (EventuallyEq.of_eq (e1 i d k)),
      fun j k => (h.2 j k).trans (EventuallyEq.of_eq (e2 j k))⟩
  · exact fun h => ⟨fun i d k => (h.1 i d k).trans (EventuallyEq.of_eq (e1 i d k).symm),
      fun j k => (h.2 j k).trans (EventuallyEq.of_eq (e2 j k).symm)⟩

end SwapF

/-! ## 3. Atlases on `twoSpheres` as atlases of the tree -/

section Tree

variable (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2)))

/-- **An atlas of `twoSpheres` read on `sphTree2`.** -/
def p1bucT2 : SectionAtlas (E := E2) sphTree2.X (fun _ => (pt 2 : S2)) where
  nd := A.nd
  center := A.center
  ε := A.ε
  ε_pos := A.ε_pos
  disc_chart := A.disc_chart
  disc_avoid i p hp q hq := A.disc_avoid i p hp q (by rw [← p1nb_nodes]; exact hq)
  nn := A.nn
  node := A.node
  hol := A.hol
  s0 := A.s0
  isHol := A.isHol
  neck_chart := A.neck_chart
  node_nodal j := by
    obtain ⟨q, hq, h⟩ := A.node_nodal j
    exact ⟨q, by rw [p1nb_nodes]; exact hq, h⟩
  nodal_node q hq := A.nodal_node q (by rw [← p1nb_nodes]; exact hq)
  cover := A.cover

variable {A} (hA : IsStdNeck A) (hinj : Injective A.node)
  (hav : ∀ i, ∀ p ∈ closedDisc, ∀ j, twoSpheres.discPt (A.center i) (A.ε i) p ≠ A.node j)
  (hs : ∀ j, A.s0 j = 1)

include hA in
theorem p1buc3_T2_std : sphTree2.IsStdNeck (p1bucT2 A) := fun j =>
  (hA j).trans (sphTree2_nodeChart _ (A.node_nodal j)).symm

/-- **The chart on `sphTree2` with a given atlas** and given weights. -/
def p1bucNT {δ : ℕ → ℝ} (hδ0 : 0 < δ 0) (hmono : StrictMono δ)
    (hδ : ∀ m, δ m < 2 * Real.pi) : NTChart sphTree2 ntCentre2 where
  A := p1bucT2 A
  hA := p1buc3_T2_std hA
  hG := sphTree2.ntGlueCharts (p1buc3_T2_std hA) hinj hav fun j => one_pos.trans_le (hs j).ge
  hs0 j := (hs j).ge
  G := (sphTree2.exists_glueDataN_of_atlas (p1buc3_T2_std hA) hinj hav fun j => one_pos.trans_le (hs j).ge).choose
  hK := (sphTree2.exists_glueDataN_of_atlas (p1buc3_T2_std hA) hinj hav fun j => one_pos.trans_le (hs j).ge).choose_spec
  L := p1NLoc
  ρ := 1
  hL := p1NLoc_affine
  δ := δ
  hδ0 := hδ0
  hmono := hmono
  hδ := hδ
  s := 0
  σ := Fin.elim0
  hσinj l := l.elim0
  hσmain l := l.elim0
  hσdisc l := l.elim0
  hσcap l := l.elim0
  hdisc i p _ := ntStd_hdisc sphTree2 {0} _ _ _ p
  hcap vb hn z hz := ntStd_hcap sphTree2 {0} _ vb hn z (by linarith)

end Tree

/-! ## 4. The three charts of a corner chart -/

section Three

variable (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1)

lemma p1buc3_av1 (i : Fin (p1csA1 C).nd) (p : ℝ × ℝ) (hp : p ∈ closedDisc)
    (j : Fin (p1csA1 C).nn) :
    twoSpheres.discPt ((p1csA1 C).center i) ((p1csA1 C).ε i) p ≠ (p1csA1 C).node j :=
  (p1csA1_glueCharts C).avoid i p hp j

lemma p1buc3_av2 (i : Fin (p1csA2 C).nd) (p : ℝ × ℝ) (hp : p ∈ closedDisc)
    (j : Fin (p1csA2 C).nn) :
    twoSpheres.discPt ((p1csA2 C).center i) ((p1csA2 C).ε i) p ≠ (p1csA2 C).node j :=
  (p1csA2_glueCharts C).avoid i p hp j

/-- The atlas at the second node with the two spheres exchanged. -/
abbrev p1bucA3 : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2)) :=
  p1bucSwA (p1csA2 C) (p1csA2_isStdNeck C)

lemma p1buc3_A3_std : IsStdNeck (p1bucA3 C) := p1buc3_std _

lemma p1buc3_A3_glue : GlueCharts (p1bucA3 C) :=
  p1buc3_glue _ (p1csA2_glueCharts C) p1csNd_injective

lemma p1buc3_A3_inj : Injective (p1bucA3 C).node := fun _ _ h =>
  p1csNd_injective (p1buc3_S_inj h)

lemma p1buc3_A3_s0 (h1 : ∀ j, C.A.s0 j = 1) (j : Fin (p1bucA3 C).nn) : (p1bucA3 C).s0 j = 1 :=
  p1cc_s0A2 h1 j

/-- **The chart at the first node.** -/
def p1bucC1 : NTChart sphTree2 ntCentre2 :=
  p1bucNT (p1csA1_isStdNeck C) p1csNd_injective (p1buc3_av1 C) (p1cc_s0A1 h1) C.hδ0 C.hmono C.hδ

/-- **The chart at the second node.** -/
def p1bucC2 : NTChart sphTree2 ntCentre2 :=
  p1bucNT (p1csA2_isStdNeck C) p1csNd_injective (p1buc3_av2 C) (p1cc_s0A2 h1) C.hδ0 C.hmono C.hδ

/-- **The chart at the second node with the two spheres exchanged.** -/
def p1bucC3 : NTChart sphTree2 ntCentre2 :=
  p1bucNT (p1buc3_A3_std C) (p1buc3_A3_inj C) (p1buc3_A3_glue C).avoid (p1buc3_A3_s0 C h1)
    C.hδ0 C.hmono C.hδ

end Three

end GWMemoir
