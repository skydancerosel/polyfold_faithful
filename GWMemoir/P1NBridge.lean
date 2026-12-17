import GWMemoir.NTSplice
import GWMemoir.NTChartEx

/-!
# Tree charts on `sphTree2` read on `twoSpheres`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (pp. 66–68: the space
`H^{3,δ₀}_c(u*TQ)` and `E_u`), for genus `0`, `Q = ℙ¹ = S²`.  A tree chart `C : NTChart sphTree2 c`
(`GWMemoir.NTSec`) carries an atlas of the constant map `e₂` of `sphTree2.X`; the ghost-bubble
files of step 7 (`GWMemoir.P1NodeSec`, `GWMemoir.P1NodeSplice`, …) take an atlas of `twoSpheres`.
`sphTree2.X` and `twoSpheres` have the same surface, charts, `j` and marked points
definitionally, and the same nodal pairs as sets (`GWMemoir.sphTree2_X`), so the atlas is
rebuilt field by field, its data unchanged.

## The atlas

* `ntA2 C`: the discs and necks of `C.A`, as an atlas of the constant map `e₂` of `twoSpheres`;
  the data (`nd`, `center`, `ε`, `nn`, `node`, `hol`, `s0`) are those of `C.A`, the block spaces
  are the same (`p1nb_blocks`, by `rfl`);
* `p1nb_isStdNeck`: the standard neck charts (`GWMemoir.sphTree2_nodeChart`);
  `p1nb_node_injective`: the necks are at distinct nodal points (disjoint caps);
  **`p1nb_glueCharts`**: `GlueCharts (ntA2 C)`;
* **`p1nb_sigDisc`**: `P1NSigDisc (ntA2 C)`; the tree chart gives `s₀ ≥ 1`, and the point `e₁` of
  the first sphere then lies off the necks (only `s₀ > -1` is used).

## The sections at `ntCentre2`

For `C : NTChart sphTree2 ntCentre2` (`ntCentre2.fold = p1NFold`, propositionally):

* `p1nb_isRep_iff`, `p1nb_isContSection_iff`, `p1nb_isMatching_iff`: the representatives, the
  continuity and the matching condition along `ntCentre2.fold` on `sphTree2.X` are those along
  `p1NFold` on `twoSpheres` for the atlas `p1NAtlas (ntA2 C)`;
* `p1nb_sectionsSub`, **`p1nb_fu`**: `ntFu C = p1NFu`; **`p1nb_dense`**: `P1NDense` for
  `ntA2 C` and the weights of `C`, from `GWMemoir.nt_dense`;
* `p1nb_mem_ntEu_iff`: `E_c` read along `p1NFold`; **`p1nb_ntEu_le`**: `E_c ⊆ E_{u₀}` when one
  stabilization point of `C` is `inl e₁`; **`p1nb_ntEu_eq`**: `E_c = E_{u₀}` when all are;
  **`p1nb_mem_ntEu_iff_pt`**: `E_c = E_{u₀} ∩ {η(z) = 0}` when the stabilization points are
  `inl e₁` and `z` (the chart at `D₁₂₃`, `z = inl e₀`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-- The nodal pairs of `sphTree2` are those of `twoSpheres`. -/
theorem p1nb_nodes : sphTree2.X.nodes = twoSpheres.nodes := sphTree2_nodeSet

/-- The nodal points of `sphTree2` are those of `twoSpheres`. -/
theorem p1nb_nodalPts : sphTree2.X.nodalPts = twoSpheres.nodalPts := by
  ext x
  change (∃ q ∈ sphTree2.X.nodes, x ∈ q) ↔ ∃ q ∈ twoSpheres.nodes, x ∈ q
  rw [p1nb_nodes]
  exact Iff.rfl

section Atlas

variable {c : NTCentre sphTree2} (C : NTChart sphTree2 c)

/-- **The atlas of a tree chart on `sphTree2`, read on `twoSpheres`**: the same discs and
necks. -/
def ntA2 : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2)) where
  nd := C.A.nd
  center := C.A.center
  ε := C.A.ε
  ε_pos := C.A.ε_pos
  disc_chart := C.A.disc_chart
  disc_avoid i p hp q hq := C.A.disc_avoid i p hp q (by rw [p1nb_nodes]; exact hq)
  nn := C.A.nn
  node := C.A.node
  hol := C.A.hol
  s0 := C.A.s0
  isHol := C.A.isHol
  neck_chart := C.A.neck_chart
  node_nodal j := by
    obtain ⟨q, hq, h⟩ := C.A.node_nodal j
    exact ⟨q, by rw [← p1nb_nodes]; exact hq, h⟩
  nodal_node q hq := C.A.nodal_node q (by rw [p1nb_nodes]; exact hq)
  cover := C.A.cover

/-- The block spaces of `C.A` and of `ntA2 C` are the same. -/
lemma p1nb_blocks (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    blocks (ntA2 C) δ h0 hmono = blocks C.A δ h0 hmono := rfl

/-- The necks of `ntA2 C` start where those of `C.A` do. -/
lemma p1nb_s0 : (ntA2 C).s0 = C.A.s0 := rfl

/-- **The neck charts of `ntA2 C` are the standard ones.** -/
theorem p1nb_isStdNeck : IsStdNeck (ntA2 C) := fun j =>
  (C.hA j).trans (sphTree2_nodeChart _ (p1n_node_nodal (A := ntA2 C) j))

/-- The necks of a tree chart are at distinct nodal points (their caps are disjoint). -/
theorem p1nb_node_injective : Injective C.A.node := fun j j' h => by
  by_contra hne
  have h' : C.A.node j ∈ ntGlueCap C.A j' := h ▸ NTGlue.node_mem_ntCap j'
  exact Set.disjoint_left.1 (C.hG.capDisjoint j j' hne) (NTGlue.node_mem_ntCap j) h'

/-- **`ntA2 C` satisfies `GlueCharts`.** -/
theorem p1nb_glueCharts : GlueCharts (ntA2 C) :=
  glueCharts_of_isStdNeck (p1nb_isStdNeck C) (p1nb_node_injective C) C.hG.avoid

/-- **The stabilization point `e₁` of the first sphere lies in a disc of `ntA2 C`**: the
necks start at `s₀ ≥ 1`. -/
theorem p1nb_sigDisc : P1NSigDisc (ntA2 C) := by
  have hA := p1nb_isStdNeck C
  rcases (ntA2 C).cover (Sum.inl (pt 1)) with ⟨i, p, hp, hx⟩ | ⟨j, hj | ⟨p, hp, hx⟩⟩
  · refine ⟨i, ?_⟩
    rw [hx]
    refine ⟨discPt_mem_source twoSpheres_target _ _ p, ?_⟩
    change placeInv _ _ (extChartAt 𝓘(ℝ, E2) _ (twoSpheres.discPt _ _ p)) ∈ discD
    rw [extChartAt_discPt twoSpheres_target, placeInv_place _ ((ntA2 C).ε_pos i).ne']
    exact mem_discD_of_core hp
  · exfalso
    rcases twoSpheres_nodal_cases (p1n_node_nodal j) with h | h
    · exact inl_pt_ne (by decide : (1 : Fin 3) ≠ 2) (hj.trans h)
    · exact Sum.inl_ne_inr (hj.trans h)
  · exfalso
    rw [NodalSurface.polar_eq, hA j] at hx
    rcases twoSpheres_nodal_cases (p1n_node_nodal j) with h | h
    · rw [h] at hx
      change (Sum.inl (pt 1) : S22) = holChartInl.symm _ at hx
      rw [nodeSec_holChartInl_symm] at hx
      have e : nodeU_chart (pt 1) = expPolar p := by
        rw [Sum.inl_injective hx]
        exact nodeU_chart.right_inv (mem_univ _)
      have hn : ‖nodeU_chart (pt 1)‖ = 1 := by
        change ‖stereoC (-1) (pt 1)‖ = 1
        simp [stereoC, pt]
      rw [e, norm_expPolar] at hn
      have hs : 1 ≤ (ntA2 C).s0 j := C.hs0 j
      have hp1 : (0 : ℝ) < p.1 := by linarith
      have : Real.exp (-2 * Real.pi * p.1) < 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
      linarith
    · rw [h] at hx
      change (Sum.inl (pt 1) : S22) = holChartInr.symm _ at hx
      rw [nodeSec_holChartInr_symm] at hx
      exact Sum.inl_ne_inr hx

end Atlas

/-! ## 2. The sections along the centre -/

section Sections

variable (C : NTChart sphTree2 ntCentre2)

local notation "A2" => p1NAtlas (ntA2 C) (p1nb_isStdNeck C)

/-- The disc representatives along `ntCentre2.fold` and along `p1NFold` agree. -/
lemma p1nb_discRep (i : Fin C.A.nd) (k : Fin (Module.finrank ℝ E2)) (η : Section E2 twoSpheres) :
    discRep C.ntAtlas i k η = discRep A2 i k η := by
  funext p
  change discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2)
    (ntCentre2.fold (twoSpheres.discPt (C.A.center i) (C.A.ε i) p))
    (ntCentre2.fold (C.A.center i)) (ntCentre2.fold (twoSpheres.discPt (C.A.center i) (C.A.ε i) p))
    (η (twoSpheres.discPt (C.A.center i) (C.A.ε i) p))) = _
  rw [ntCentre2_fold]
  rfl

/-- The neck representatives along `ntCentre2.fold` and along `p1NFold` agree. -/
lemma p1nb_neckRep (j : Fin C.A.nn) (k : Fin (Module.finrank ℝ E2)) (η : Section E2 twoSpheres) :
    neckRep C.ntAtlas j k η = neckRep A2 j k η := by
  funext p
  change Real.smoothTransition p.1 * (crd k (tangentCoordChange 𝓘(ℝ, E2)
    (ntCentre2.fold (twoSpheres.polar (C.A.hol j) (p.1 + C.A.s0 j, p.2)))
    (ntCentre2.fold (C.A.node j))
    (ntCentre2.fold (twoSpheres.polar (C.A.hol j) (p.1 + C.A.s0 j, p.2)))
    (η (twoSpheres.polar (C.A.hol j) (p.1 + C.A.s0 j, p.2)))) - crd k (η (C.A.node j))) = _
  rw [ntCentre2_fold]
  rfl

/-- **The representatives along `ntCentre2.fold` and along `p1NFold` are the same.** -/
theorem p1nb_isRep_iff {η : Section E2 twoSpheres} {v : (blocks C.A C.δ C.h0 C.hmono) 0} :
    IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v ↔
      IsRep (A := A2) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i k => ?_, fun j k => ⟨(h2 j k).1, ?_⟩⟩
    · exact (h1 i k).trans (EventuallyEq.of_eq (p1nb_discRep C i k η))
    · exact (h2 j k).2.trans (EventuallyEq.of_eq (p1nb_neckRep C j k η))
  · rintro ⟨h1, h2⟩
    refine ⟨fun i k => ?_, fun j k => ⟨(h2 j k).1, ?_⟩⟩
    · exact (h1 i k).trans (EventuallyEq.of_eq (p1nb_discRep C i k η).symm)
    · exact (h2 j k).2.trans (EventuallyEq.of_eq (p1nb_neckRep C j k η).symm)

/-- Continuity along `ntCentre2.fold` is continuity along `p1NFold`. -/
theorem p1nb_isContSection_iff {η : Section E2 twoSpheres} :
    IsContSection ntCentre2.fold η ↔ IsContSection p1NFold η := by
  rw [ntCentre2_fold]
  exact Iff.rfl

/-- The matching condition at the nodes of `sphTree2` is that of `twoSpheres`. -/
theorem p1nb_isMatching_iff {η : Section E2 twoSpheres} :
    IsMatchingSection sphTree2.X η ↔ IsMatchingSection twoSpheres η := by
  unfold IsMatchingSection
  rw [p1nb_nodes]
  exact Iff.rfl

/-- The representatives of the sections are the same. -/
theorem p1nb_sectionsSub :
    sectionsSub C.ntAtlas C.δ C.h0 C.hmono = sectionsSub A2 C.δ C.h0 C.hmono := by
  ext v
  constructor
  · rintro ⟨η, hc, hm, hr⟩
    exact ⟨η, p1nb_isContSection_iff.1 hc, p1nb_isMatching_iff.1 hm, (p1nb_isRep_iff C).1 hr⟩
  · rintro ⟨η, hc, hm, hr⟩
    exact ⟨η, p1nb_isContSection_iff.2 hc, p1nb_isMatching_iff.2 hm, (p1nb_isRep_iff C).2 hr⟩

/-- **`H^{3,δ₀}_c` of the tree chart is `H^{3,δ₀}_c(u₀*TS²)`.** -/
theorem p1nb_fu : ntFu C = p1NFu (p1nb_isStdNeck C) C.δ C.h0 C.hmono := by
  unfold ntFu p1NFu sectionSpace
  rw [p1nb_sectionsSub]
  rfl

/-- **The density `P1NDense`** for `ntA2 C`, from the density on the tree. -/
theorem p1nb_dense : P1NDense (p1nb_isStdNeck C) C.δ C.h0 C.hmono := by
  have h := nt_dense C
  unfold SectionsDense at h
  unfold P1NDense SectionsDense
  have e : sectionSpace C.ntAtlas C.δ C.h0 C.hmono = sectionSpace A2 C.δ C.h0 C.hmono := by
    unfold sectionSpace
    rw [p1nb_sectionsSub]
    rfl
  rw [← e]
  exact h

/-- **`E_c` of a tree chart on `sphTree2`, read along `u₀`.** -/
theorem p1nb_mem_ntEu_iff {v : (blocks C.A C.δ C.h0 C.hmono) 0} :
    v ∈ ntEu C ↔ ∃ η : Section E2 twoSpheres, IsContSection p1NFold η ∧
      IsMatchingSection twoSpheres η ∧
      IsRep (A := A2) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v ∧ ∀ l, η (C.σ l) = 0 := by
  rw [mem_ntEu_iff]
  constructor
  · rintro ⟨η, hc, hm, hr, hσ⟩
    exact ⟨η, p1nb_isContSection_iff.1 hc, p1nb_isMatching_iff.1 hm, (p1nb_isRep_iff C).1 hr, hσ⟩
  · rintro ⟨η, hc, hm, hr, hσ⟩
    exact ⟨η, p1nb_isContSection_iff.2 hc, p1nb_isMatching_iff.2 hm, (p1nb_isRep_iff C).2 hr, hσ⟩

/-- **`E_c ⊆ E_{u₀}`** when one of the stabilization points of the tree chart is `e₁` of the
first sphere. -/
theorem p1nb_ntEu_le {l₀ : Fin C.s} (hl₀ : C.σ l₀ = Sum.inl (pt 1)) :
    ntEu C ≤ p1NEu (p1nb_isStdNeck C) C.δ C.h0 C.hmono := fun v hv => by
  obtain ⟨η, hc, hm, hr, hσ⟩ := (p1nb_mem_ntEu_iff C).1 hv
  exact (mem_p1NEu_iff _ _ _ _).2 ⟨η, hc, hm, hr, hl₀ ▸ hσ l₀⟩

/-- **`E_c = E_{u₀}`** when the stabilization points of the tree chart are `e₁` of the first
sphere. -/
theorem p1nb_ntEu_eq {l₀ : Fin C.s} (hσ : ∀ l, C.σ l = Sum.inl (pt 1)) :
    ntEu C = p1NEu (p1nb_isStdNeck C) C.δ C.h0 C.hmono := by
  refine le_antisymm (p1nb_ntEu_le C (hσ l₀)) fun v hv => ?_
  obtain ⟨η, hc, hm, hr, h1⟩ := (mem_p1NEu_iff _ _ _ _).1 hv
  exact (p1nb_mem_ntEu_iff C).2 ⟨η, hc, hm, hr, fun l => by rw [hσ l]; exact h1⟩

/-- **`E_c = E_{u₀} ∩ {η(z) = 0}`** when the stabilization points of the tree chart are `e₁` of
the first sphere and one further point `z`. -/
theorem p1nb_mem_ntEu_iff_pt {z : twoSpheres.S} (hσ1 : ∃ l, C.σ l = Sum.inl (pt 1))
    (hσ : ∀ l, C.σ l = Sum.inl (pt 1) ∨ C.σ l = z) (hz : ∃ l, C.σ l = z)
    {v : (blocks C.A C.δ C.h0 C.hmono) 0} :
    v ∈ ntEu C ↔ v ∈ p1NEu (p1nb_isStdNeck C) C.δ C.h0 C.hmono ∧
      ∃ η : Section E2 twoSpheres, IsContSection p1NFold η ∧
        IsRep (A := A2) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v ∧ η z = 0 := by
  obtain ⟨l₁, hl₁⟩ := hσ1
  obtain ⟨lz, hlz⟩ := hz
  constructor
  · intro hv
    obtain ⟨η, hc, -, hr, h0⟩ := (p1nb_mem_ntEu_iff C).1 hv
    exact ⟨p1nb_ntEu_le C hl₁ hv, η, hc, hr, hlz ▸ h0 lz⟩
  · rintro ⟨hv, η, hc, hr, hηz⟩
    obtain ⟨η', hc', hm', hr', h1⟩ := (mem_p1NEu_iff _ _ _ _).1 hv
    have e : η = η' := p1n_rep_unique C.δ C.h0 C.hmono contMDiff_p1NFold.continuous A2 hc hr hc' hr'
    subst e
    refine (p1nb_mem_ntEu_iff C).2 ⟨η, hc, hm', hr, fun l => ?_⟩
    rcases hσ l with h | h <;> rw [h]
    exacts [h1, hηz]

end Sections

end GWMemoir
