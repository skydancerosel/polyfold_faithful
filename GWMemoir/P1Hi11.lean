import GWMemoir.P1Hi10
import GWMemoir.P1Hc4
import GWMemoir.P1Hf5

/-!
# Every nodal stable map is a point of a chart at a twisted centre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and Theorem
3.13, for maps to `ℙ¹` of degree one.  The stable maps of genus zero with three marked points of the
class `[ℙ¹]` have one of the eight types of `p1hc_nf`.  For the seven nodal types a stable map `α` of
regularity `(3, δ₀)` is isomorphic to the object of a chart at a twisted centre at a point over the
gluing parameter `0`, and the radii of the chart can be taken as small as one likes.

* `p1hi_iso_of`: isomorphisms of stable maps from their domains and maps;
* **`p1hi_form_nod`**: one node, the types `nod s`, charts `p1hfObj`;
* **`p1hi_form_trip`**: the three marked points on the ghost, charts `p1hgObj`;
* **`p1hi_form_chain`**: two nodes, charts `p1hhObj`;
* **`p1hi_nodal_charts`**: the three statements together, for the weights `nodeWeights`, without
  hypotheses.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-! ## 1. Isomorphisms -/

/-- **An isomorphism of stable maps** from the domains, the maps and an isomorphism of the domains. -/
lemma p1hi_iso_of {k : ℕ} {d : ℝ} {γ β : StableMap omS2 3 k d} {D D' : NodalSurface 3} {u : D.S → S2}
    {v : D'.S → S2} (g1 : γ.dom = D) (g2 : HEq γ.u u) (b1 : β.dom = D') (b2 : HEq β.u v)
    (f : D'.Iso D) (hf : ∀ z, v z = u (f.φ z)) : Nonempty (γ.Iso β) := by
  subst g1 b1
  obtain rfl := eq_of_heq g2
  obtain rfl := eq_of_heq b2
  exact ⟨StableMap.Iso.symm ⟨f, fun z => (hf z).symm⟩⟩

/-! ## 2. One node, the types `nod s` -/

section Nod

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hσ : P1NSigDisc A) (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **Every stable map of the type `nod s` is a point of a chart at a twisted centre.** -/
theorem p1hi_form_nod (hs0 : ∀ j, 1 ≤ A.s0 j) (hδ : δ 0 < 2 * Real.pi)
    {α : StableMap omS2 3 3 (δ 0)} {s : Fin 3} (hα : P1hcForm (.nod s) α) {b : ℝ} (hb : 0 < b) :
    ∃ (D : P1hfDat) (h : P1hfOK hA δ h0 hmono hD D) (x : p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D),
      D.lab = s ∧ D.r ≤ b ∧ D.s ≤ b ∧ x.1.1 = 0 ∧ Nonempty (α.Iso (p1hfObj h x)) := by
  obtain ⟨D₀, x₀, hd, U, ⟨F⟩⟩ := hα
  cases hd
  have hgh : p1soK (p1NDom0 s) (Sum.inr (pt 0) : S22) ≠ p1soK (p1NDom0 s) (Sum.inl (pt 2) : S22) :=
    fun e => by
      have h1 := p1soK_eq'.1 e
      have h2 : (Sum.inr (pt 0) : S22) ∈ connectedComponent (Sum.inl (pt 2) : S22) :=
        h1 ▸ mem_connectedComponent
      rw [connectedComponent_inl] at h2
      obtain ⟨z, hz⟩ := h2
      exact absurd hz (by simp)
  obtain ⟨D, y, f, hOK, rfl, hr, hs, hy, he⟩ := p1hi_mem_chart hA δ h0 hmono hD hG hσ hs0 hδ0 hδ s
    U.reg (U.matching _ _ rfl)
    ((p1so_area_congr_comp (X := p1NDom0 s) (p1hf_inl_comp _ _)).trans U.main) (U.ghost _ hgh) hb
  have hx : ((0, y) : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0) ∈
      p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D :=
    ⟨(mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).2
      ⟨by change ‖(0 : ℂ)‖ < _; rw [norm_zero]; exact saA1_pos hG,
        p1NProj_zero hA δ h0 hmono hD hG hσ hβ y, hy⟩,
      by change ‖(0 : ℂ)‖ < _; rw [norm_zero]; exact D.spos⟩
  obtain ⟨g1, g2⟩ := p1hfObj_zero_dom_u hOK ⟨_, hx⟩ rfl
  obtain ⟨G⟩ := p1hi_iso_of (γ := U.toMap _) rfl HEq.rfl g1 g2 f he
  exact ⟨D, hOK, ⟨_, hx⟩, rfl, hr, hs, rfl, ⟨F.trans G⟩⟩

end Nod

/-! ## 3. One node, the three marked points on the ghost -/

section Trip

variable (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C) (hE : P1TripObjE0 C) {β : ℝ → ℝ}
  (hβ : IsCutoff β)

/-- **Every stable map of the type `trip` is a point of a chart at a twisted centre.** -/
theorem p1hi_form_trip (hσ : ∃ e : C.s = 2, C.σ = p1trcSig ∘ Fin.cast e)
    (h1 : ∀ j, (ntA2 C).s0 j = 1) {α : StableMap omS2 3 3 (C.δ 0)} (hα : P1hcForm .trip α) {b : ℝ}
    (hb : 0 < b) :
    ∃ (D : P1hgDat) (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D)
      (z : p1hgO C hβ D), D.r ≤ b ∧ D.s ≤ b ∧ z.1.1 = 0 ∧
        Nonempty (α.Iso (p1hgObj h (p1hgParC hle hE z))) := by
  obtain ⟨D₀, x₀, hd, U, ⟨F⟩⟩ := hα
  cases hd with
  | trip l κ hl =>
  have hgh : p1soK (p1TripDom0F l κ hl) (Sum.inr (pt 0) : S22) ≠
      p1soK (p1TripDom0F l κ hl) (Sum.inl (pt 2) : S22) := fun e => by
    have h1 := p1soK_eq'.1 e
    have h2 : (Sum.inr (pt 0) : S22) ∈ connectedComponent (Sum.inl (pt 2) : S22) :=
      h1 ▸ mem_connectedComponent
    rw [connectedComponent_inl] at h2
    obtain ⟨z, hz⟩ := h2
    exact absurd hz (by simp)
  obtain ⟨D, y, f, hOK, rfl, rfl, hr, hs, hy, he⟩ := p1hi_mem_chart_trip C hle hσ hE h1 hl U.reg
    (U.matching _ _ rfl)
    ((p1so_area_congr_comp (X := p1TripDom0F l κ hl) (p1hf_inl_comp _ _)).trans U.main)
    (U.ghost _ hgh) hb
  have hz := p1hi_memT hβ D hy
  obtain ⟨g1, g2⟩ := p1hgObj_zero_dom_u hOK (p1hgParC hle hE ⟨_, hz⟩) rfl
  have e1 : (p1hgParC hle hE (⟨_, hz⟩ : p1hgO C hβ D)).κ = D.κ₀ := add_zero D.κ₀
  obtain ⟨G⟩ := p1hi_iso_of (γ := U.toMap _) rfl HEq.rfl (g1.trans (p1hg_dom0F_congr e1 _ hl)) g2 f he
  exact ⟨D, hOK, ⟨_, hz⟩, hr, hs, rfl, ⟨F.trans G⟩⟩

end Trip

/-! ## 4. Two nodes -/

section Chain

variable (C : NTChart chain3 ntCentre3) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **Every stable map of a type `chain m` is a point of a chart at a twisted centre.** -/
theorem p1hi_form_chain (hL : C.L = p1NLoc) (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
    {α : StableMap omS2 3 3 (C.δ 0)} {m : Fin 3} (hα : P1hcForm (.chain m) α) {b : ℝ} (hb : 0 < b) :
    ∃ (D : P1hhDat) (h : P1hhOK C D) (q : p1hhO C hβ D), D.lab = p1cdTau m ∧ D.r ≤ b ∧ D.s ≤ b ∧
      q.1.1 = 0 ∧ Nonempty (α.Iso (p1hhObj h q)) := by
  obtain ⟨D₀, x₀, hd, U, ⟨F⟩⟩ := hα
  cases hd
  have hgh : ∀ v : Fin (chain3.k + 1), v ≠ 0 →
      (chain3Dom (p1cdTau m)).area omS2 U.u (NTSph.comp chain3.k v (pt 0)) = 0 := fun v hv =>
    U.ghost _ fun e => by
      have h1 := p1soK_eq'.1 e
      have h2 : NTSph.comp chain3.k v (pt 0) ∈ connectedComponent (NTSph.comp chain3.k 0 (pt 2)) :=
        h1 ▸ mem_connectedComponent
      rw [ntoc_connectedComponent_eq (T := chain3)] at h2
      obtain ⟨z, hz⟩ := h2
      have h3 := congrArg (fun y => (NTSph.proj chain3.k y).1) hz
      have h4 : (0 : Fin (chain3.k + 1)) = v :=
        (congrArg Prod.fst (NTSph.proj_comp chain3.k 0 z)).symm.trans
          (h3.trans (congrArg Prod.fst (NTSph.proj_comp chain3.k v (pt 0))))
      exact hv h4.symm
  obtain ⟨D, y, f, hOK, hlab, hr, hs, hy, he⟩ := p1hi_mem_chart_chain C hL hσ (p1cdTau m) U.reg
    U.matching ((p1so_area_congr_comp (X := chain3Dom (p1cdTau m)) (p1hh_comp_congr 0 _ _)).trans
      U.main) (hgh 1 (by decide)) (hgh 2 (by decide)) hb
  have hq := p1hi_memC hβ D hy
  obtain ⟨g1, g2⟩ := p1hhObj_dom_u_00 hOK ⟨_, hq⟩ rfl rfl
  obtain ⟨G⟩ := p1hi_iso_of (γ := U.toMap _) rfl HEq.rfl (g1.trans (congrArg chain3Dom hlab)) g2 f he
  exact ⟨D, hOK, ⟨_, hq⟩, hlab, hr, hs, rfl, ⟨F.trans G⟩⟩

end Chain

/-! ## 5. The seven nodal types together -/

/-- **Every nodal stable map of the class `[ℙ¹]` is a point of a chart at a twisted centre.**  There
are tree charts `C₂`, `C₃` on two spheres and on the chain, with the weights `nodeWeights`, such that
every stable map of one of the seven nodal types is isomorphic to an object over the gluing
parameter `0` of a twisted chart over `C₂` or `C₃`, with radii as small as one likes. -/
theorem p1hi_nodal_charts : ∃ (C₂ : NTChart sphTree2 ntCentre2) (hle : P1NBLe C₂)
    (hE : P1TripObjE0 C₂) (C₃ : NTChart chain3 ntCentre3), C₂.δ = nodeWeights ∧ C₃.δ = nodeWeights ∧
    ∀ {β : ℝ → ℝ} (hβ : IsCutoff β) {b : ℝ}, 0 < b →
      (∀ {α : StableMap omS2 3 3 (C₂.δ 0)} {s : Fin 3}, P1hcForm (.nod s) α →
        ∃ (D : P1hfDat) (h : P1hfOK (p1nb_isStdNeck C₂) C₂.δ C₂.h0 C₂.hmono (p1nb_dense C₂) D)
          (x : p1hfO (p1nb_isStdNeck C₂) C₂.δ C₂.h0 C₂.hmono (p1nb_dense C₂) (p1nb_glueCharts C₂)
            (p1nb_sigDisc C₂) C₂.hδ0 hβ D),
          D.lab = s ∧ D.r ≤ b ∧ D.s ≤ b ∧ x.1.1 = 0 ∧ Nonempty (α.Iso (p1hfObj h x))) ∧
      (∀ {α : StableMap omS2 3 3 (C₂.δ 0)}, P1hcForm .trip α →
        ∃ (D : P1hgDat) (h : P1hgOK (p1nb_isStdNeck C₂) C₂.δ C₂.h0 C₂.hmono (p1nb_dense C₂) D)
          (z : p1hgO C₂ hβ D), D.r ≤ b ∧ D.s ≤ b ∧ z.1.1 = 0 ∧
            Nonempty (α.Iso (p1hgObj h (p1hgParC hle hE z)))) ∧
      ∀ {α : StableMap omS2 3 3 (C₃.δ 0)} {m : Fin 3}, P1hcForm (.chain m) α →
        ∃ (D : P1hhDat) (h : P1hhOK C₃ D) (q : p1hhO C₃ hβ D), D.lab = p1cdTau m ∧ D.r ≤ b ∧
          D.s ≤ b ∧ q.1.1 = 0 ∧ Nonempty (α.Iso (p1hhObj h q)) := by
  obtain ⟨C₂, hle, h1, hE, -, -, -, hδ₂, hσ₂, -, -⟩ := p1t1_exists_chart
  obtain ⟨C₃, -, -, hL, -, hδ₃, hσ₃⟩ := p1corner_chart
  refine ⟨C₂, hle, hE, C₃, hδ₂, hδ₃, fun {β} hβ {b} hb => ⟨fun hα => ?_, fun hα => ?_, fun hα => ?_⟩⟩
  · exact p1hi_form_nod (p1nb_isStdNeck C₂) C₂.δ C₂.h0 C₂.hmono (p1nb_dense C₂) (p1nb_glueCharts C₂)
      (p1nb_sigDisc C₂) C₂.hδ0 hβ (fun j => (h1 j).ge) (C₂.hδ 0) hα hb
  · exact p1hi_form_trip C₂ hle hE hβ hσ₂ h1 hα hb
  · exact p1hi_form_chain C₃ hβ hL hσ₃ hα hb

end GWMemoir
