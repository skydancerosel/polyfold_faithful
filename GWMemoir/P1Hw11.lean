import GWMemoir.P1Hw10
import GWMemoir.P1Hv9

/-!
# The transitions between twisted charts on the chain and twisted charts with one node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12 and
Theorem 3.13 (pp. 69–75), for genus `0`, three marked points and `Q = S²`; continued from
`GWMemoir.P1Hw5`, `GWMemoir.P1Hw10` (objects with one node) and `GWMemoir.P1Hv9` (objects without
nodes).

* `P1hwRad C h1 r`: the bound of the radius of a chart on the chain, a condition on the sections of
  the chain without twist; `P1hwRad.mono`, `p1hw_exists_rad`;
* **`p1hw_CN`**, **`p1hw_CT`**: a twisted chart on the chain and a twisted chart at a nodal centre,
  respectively at a triple point, are locally comparable at all pairs of points with isomorphic
  objects;
* **`p1hw_CN_locT`**, **`p1hw_CT_locT`**, **`p1hw_CN_trans`**, **`p1hw_CT_trans`**: the same for the
  uniformizers on larger full subcategories, and as the local transition property in one category;
* `p1hw_cmp_of_locT`: the condition `P1hvCmp` of `GWMemoir.P1Hv9` for a family of such charts;
* **`p1hw_CN_exists_ok`**, **`p1hw_CT_exists_ok`**: joint witnesses of the hypotheses.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold
open GWMemoir.Neck (IsCutoff stdCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

local notation "β₀" => isCutoff_stdCutoff

/-! ## 1. The bound of the radius -/

/-- **The bound of the radius of a chart on the chain** for the transitions to the charts with one
node; it does not depend on the twist. -/
structure P1hwRad (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1) (r : ℝ) : Prop where
  glued : P1hvRad C r
  fst : P1hwNkC C r
  snd : P1hwNkB C h1 r

lemma P1hwRad.mono {C : NTChart chain3 ntCentre3} {h1 : ∀ j, C.A.s0 j = 1} {r r' : ℝ}
    (h : P1hwRad C h1 r) (hr : r' ≤ r) : P1hwRad C h1 r' :=
  ⟨h.glued.mono hr, h.fst.mono hr, h.snd.mono hr⟩

/-- **The bound holds for all small radii.** -/
theorem p1hw_exists_rad {C : NTChart chain3 ntCentre3} (h1 : ∀ j, C.A.s0 j = 1)
    (hL : C.L = p1NLoc) (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) :
    ∃ r > 0, P1hwRad C h1 r := by
  obtain ⟨r₁, k₁, H₁⟩ := p1hv8_exists_rad hL hσ
  obtain ⟨r₂, k₂, H₂⟩ := p1hw_exists_nkC C hσ h1
  obtain ⟨r₃, k₃, H₃⟩ := p1hw_exists_nkB C h1 hσ
  exact ⟨min r₁ (min r₂ r₃), lt_min k₁ (lt_min k₂ k₃), H₁.mono (min_le_left _ _),
    H₂.mono ((min_le_right _ _).trans (min_le_left _ _)),
    H₃.mono ((min_le_right _ _).trans (min_le_right _ _))⟩

/-! ## 2. Charts at nodal centres -/

section N

variable {C : NTChart chain3 ntCentre3} {hs1 : ∀ j, C.A.s0 j = 1} {hL : C.L = p1NLoc}
  {D : P1hhDat} (h : P1hhOK C D) (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (hR : P1hwRad C hs1 D.r)
  {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hB : IsStdNeck B}
  {hDB : P1NDense hB C.δ C.h0 C.hmono} {hGC : GlueCharts B} {hσD : P1NSigDisc B}
  (hsB : ∀ j, B.s0 j = 1) {D' : P1hfDat} (h' : P1hfOK hB C.δ C.h0 C.hmono hDB D')
  (hR' : P1hkRad hB C.δ C.h0 C.hmono hDB D'.r)
  (hδ : ∀ m, C.δ m < 2 * Real.pi) {κw Dw : ℝ} (hW : P1ndtWt C.δ κw Dw)

include hσ hR hR' hδ hW in
/-- **A twisted chart on the chain and a twisted one-node chart are locally comparable** at all
pairs of points with isomorphic objects. -/
theorem p1hw_CN : P1zfLoc (p1hhUnif C β₀ h hs1 hL).P
    (fun q => ((p1hhUnif C β₀ h hs1 hL).obj q).1)
    (p1hfUnif hB C.δ C.h0 C.hmono hDB hGC hσD C.hδ0 β₀ h' hsB).P
    (fun z => ((p1hfUnif hB C.δ C.h0 C.hmono hDB hGC hσD C.hδ0 β₀ h' hsB).obj z).1) :=
    fun q z hi => by
  by_cases h₁ : q.down.1.1.1 = 0
  · exact p1hw_locAt_CN h h' hσ hsB hδ hW hR.snd hR'.neck q z (Or.inl h₁) hi
  · by_cases h₂ : q.down.1.1.2 = 0
    · exact p1hw_locAt_CN h h' hσ hsB hδ hW hR.snd hR'.neck q z (Or.inr h₂) hi
    · exact p1hv9_CN_glued hσ h hR.glued hsB h' hR' q z h₁ h₂ hi

section Cat

variable {ι₁ ι₂ : Type} {Ob₁ : ι₁ → Set (StableMap omS2 3 3 (C.δ 0))}
  {Ob₂ : ι₂ → Set (StableMap omS2 3 3 (C.δ 0))}
  {a₁ : ∀ α ∈ ⋃ i, Ob₁ i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {a₂ : ∀ α ∈ ⋃ i, Ob₂ i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (k₁ : p1hhOb C β₀ h ⊆ ⋃ i, Ob₁ i)

include hσ hR hR' hδ hW in
/-- `p1hw_CN` for the uniformizers on two larger full subcategories. -/
theorem p1hw_CN_locT
    (k₂ : p1hfOb hB C.δ C.h0 C.hmono hDB hGC hσD C.hδ0 β₀ h' ⊆ ⋃ i, Ob₂ i) :
    P1hmLocT (p1hvLift hs1 hL h β₀ (haut := a₁) k₁) (p1hkLift (haut := a₂) h' hsB k₂) :=
  fun q z hi => p1hw_CN (hL := hL) h hσ hR hsB h' hR' hδ hW q z hi

include hσ hR hR' hδ hW in
/-- **The local transition property of a twisted chart on the chain and a twisted one-node chart in
one category.** -/
theorem p1hw_CN_trans
    (k₂ : p1hfOb hB C.δ C.h0 C.hmono hDB hGC hσD C.hδ0 β₀ h' ⊆ ⋃ i, Ob₁ i) :
    T4gLocalTrans Ob₁ a₁ (p1hvLift hs1 hL h β₀ (haut := a₁) k₁)
      (p1hkLift (haut := a₁) h' hsB k₂) :=
  p1hm_localTrans_iff.2 (p1hw_CN_locT h hσ hR hsB h' hR' hδ hW k₁ k₂)

end Cat

/-- **The condition `P1hvCmp`** for a family of charts which are locally comparable with the chart
on the chain. -/
theorem p1hw_cmp_of_locT {κ ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
    {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
    {Φ : κ → (t4gCat Ob haut).Uniformizer} (k₁ : p1hhOb C β₀ h ⊆ ⋃ i, Ob i)
    (H : ∀ k, P1hmLocT (p1hvLift hs1 hL h β₀ (haut := haut) k₁) (Φ k)) :
    P1hvCmp hs1 hL Φ h := fun k q p _ hi => H k q p hi

end N

/-! ## 3. Charts at triple points -/

section T

variable {CT : NTChart sphTree2 ntCentre2} {C₀ : NTChart chain3 ntCentre3} {hle : P1NBLe CT}
  {hE : P1TripObjE0 CT} {hT1 : ∀ j, (ntA2 CT).s0 j = 1}

set_option hygiene false in
local notation "CC" => p1gCC C₀ CT

variable {hs1 : ∀ j, (CC).A.s0 j = 1} {hL : (CC).L = p1NLoc} {D : P1hhDat} (h : P1hhOK CC D)
  (hσ : ∃ e : (CC).s = 2, (CC).σ = ntSig3 ∘ Fin.cast e) (hR : P1hwRad CC hs1 D.r)
  (hEc : P1TripEc CT) {D' : P1hgDat}
  (h' : P1hgOK (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT) D')
  (hR' : P1huRad CT D'.r)
  (hδ : ∀ m, CT.δ m < 2 * Real.pi) {κw Dw : ℝ} (hW : P1ndtWt CT.δ κw Dw)

include hσ hR hEc hR' hδ hW in
/-- **A twisted chart on the chain and a chart at a twisted triple point are locally comparable** at
all pairs of points with isomorphic objects. -/
theorem p1hw_CT : P1zfLoc (p1hhUnif CC β₀ h hs1 hL).P
    (fun q => ((p1hhUnif CC β₀ h hs1 hL).obj q).1) (p1hgUnif CT hle hE hT1 β₀ h').P
    (fun z => ((p1hgUnif CT hle hE hT1 β₀ h').obj z).1) := fun q z hi => by
  by_cases h₁ : q.down.1.1.1 = 0
  · exact p1hw_locAt_CT h h' hEc hσ hδ hW hR.fst hR'.neck q z (Or.inl h₁) hi
  · by_cases h₂ : q.down.1.1.2 = 0
    · exact p1hw_locAt_CT h h' hEc hσ hδ hW hR.fst hR'.neck q z (Or.inr h₂) hi
    · exact p1hv9_CT_glued hσ h hR.glued hEc h' hR' q z h₁ h₂ hi

section Cat

variable {ι₁ ι₂ : Type} {Ob₁ : ι₁ → Set (StableMap omS2 3 3 (CT.δ 0))}
  {Ob₂ : ι₂ → Set (StableMap omS2 3 3 (CT.δ 0))}
  {a₁ : ∀ α ∈ ⋃ i, Ob₁ i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {a₂ : ∀ α ∈ ⋃ i, Ob₂ i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (k₁ : p1hhOb CC β₀ h ⊆ ⋃ i, Ob₁ i)

include hσ hR hEc hR' hδ hW in
/-- `p1hw_CT` for the uniformizers on two larger full subcategories. -/
theorem p1hw_CT_locT (k₂ : p1hgOb CT hle hE β₀ h' ⊆ ⋃ i, Ob₂ i) :
    P1hmLocT (p1hvLift (C := CC) hs1 hL h β₀ (haut := a₁) k₁)
      (p1huLiftU hle hE hT1 h' (haut := a₂) k₂) :=
  fun q z hi => p1hw_CT (hL := hL) (hle := hle) (hE := hE) (hT1 := hT1) h hσ hR hEc h'
    hR' hδ hW q z hi

include hσ hR hEc hR' hδ hW in
/-- **The local transition property of a twisted chart on the chain and a chart at a twisted triple
point in one category.** -/
theorem p1hw_CT_trans (k₂ : p1hgOb CT hle hE β₀ h' ⊆ ⋃ i, Ob₁ i) :
    T4gLocalTrans Ob₁ a₁ (p1hvLift (C := CC) hs1 hL h β₀ (haut := a₁) k₁)
      (p1huLiftU hle hE hT1 h' (haut := a₁) k₂) :=
  p1hm_localTrans_iff.2 (p1hw_CT_locT h hσ hR hEc h' hR' hδ hW k₁ k₂)

end Cat

end T

/-! ## 4. Joint witnesses -/

/-- A chart on the chain with every label and the bound of the radius. -/
lemma p1hw_exists_dat {C : NTChart chain3 ntCentre3} (h1 : ∀ j, C.A.s0 j = 1)
    (hL : C.L = p1NLoc) (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
    (lab : Equiv.Perm (Fin 3)) : ∃ D : P1hhDat, D.lab = lab ∧ P1hhOK C D ∧ P1hwRad C h1 D.r := by
  obtain ⟨ρ, hρ, hR⟩ := p1hw_exists_rad h1 hL hσ
  obtain ⟨e, he⟩ := hσ
  obtain ⟨D, -, hD, hl, hr, -⟩ := p1hh_exists_chart_at hL (p1corner_stab e he)
    (P1hdTw.of chain3.X p1Std) p1hh_std_cls lab hρ
  exact ⟨D, hl, hD, hR.mono hr⟩

/-- **A joint witness of the hypotheses of `p1hw_CN`**, with all labels. -/
theorem p1hw_CN_exists_ok (lab : Equiv.Perm (Fin 3)) (lab' : Fin 3) :
    ∃ (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1)
      (B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) (hB : IsStdNeck B)
      (hDB : P1NDense hB C.δ C.h0 C.hmono) (D : P1hhDat) (D' : P1hfDat),
      C.L = p1NLoc ∧ (∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) ∧ GlueCharts B ∧ P1NSigDisc B ∧
      (∀ j, B.s0 j = 1) ∧ (∀ m, C.δ m < 2 * Real.pi) ∧ P1ndtWt C.δ 1 Real.pi ∧
      D.lab = lab ∧ P1hhOK C D ∧ P1hwRad C h1 D.r ∧
      D'.lab = lab' ∧ P1hfOK hB C.δ C.h0 C.hmono hDB D' ∧
      P1hkRad hB C.δ C.h0 C.hmono hDB D'.r := by
  obtain ⟨C, h1, -, hL, -, hδ, hσ⟩ := p1corner_chart
  obtain ⟨B, hB, hG, hσB, hsB, -⟩ := p1nf_exists_chart
  have hDB := p1n_dense hB C.δ C.h0 C.hmono hG C.hδ C.hδ0
  obtain ⟨D, hl, hD, hR⟩ := p1hw_exists_dat h1 hL hσ lab
  obtain ⟨D', -, hD', hR', hl', -⟩ := p1hk_exists_chart_at hB C.δ C.h0 C.hmono hDB hsB C.hδ0
    (C.hδ 0) (P1hdTw.of twoSpheres p1Std) lab' p1hf_std_area.1 p1hf_std_area.2 one_pos
  exact ⟨C, h1, B, hB, hDB, D, D', hL, hσ, hG, hσB, hsB, C.hδ,
    by rw [hδ]; exact p1ndtWt_nodeWeights, hl, hD, hR, hl', hD', hR'⟩

/-- **A joint witness of the hypotheses of `p1hw_CT`**, with all labels and every cross-ratio
`κ₀ ≠ 0, 1`. -/
theorem p1hw_CT_exists_ok (lab : Equiv.Perm (Fin 3)) {κ₀ : ℂ} (k0 : κ₀ ≠ 0) (k1 : κ₀ ≠ 1) :
    ∃ (C₀ : NTChart chain3 ntCentre3) (CT : NTChart sphTree2 ntCentre2)
      (hs1 : ∀ j, (p1gCC C₀ CT).A.s0 j = 1) (D : P1hhDat) (D' : P1hgDat),
      P1NBLe CT ∧ P1TripObjE0 CT ∧ P1TripEc CT ∧ (∀ j, (ntA2 CT).s0 j = 1) ∧
      (p1gCC C₀ CT).L = p1NLoc ∧
      (∃ e : (p1gCC C₀ CT).s = 2, (p1gCC C₀ CT).σ = ntSig3 ∘ Fin.cast e) ∧
      (∀ m, CT.δ m < 2 * Real.pi) ∧ P1ndtWt CT.δ 1 Real.pi ∧
      D.lab = lab ∧ P1hhOK (p1gCC C₀ CT) D ∧ P1hwRad (p1gCC C₀ CT) hs1 D.r ∧
      D'.κ₀ = κ₀ ∧ P1hgOK (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT) D' ∧
      P1huRad CT D'.r := by
  obtain ⟨C₀, h1, -, hL, -, -, hσ⟩ := p1corner_chart
  obtain ⟨CT, hle, hE, hEc, hT1, hδ, hW, H⟩ := p1hu_exists_ok
  obtain ⟨D', hk, hD', hR'⟩ := H k0 k1
  have hs1 : ∀ j, (p1gCC C₀ CT).A.s0 j = 1 := h1
  have hL' : (p1gCC C₀ CT).L = p1NLoc := hL
  have hσ' : ∃ e : (p1gCC C₀ CT).s = 2, (p1gCC C₀ CT).σ = ntSig3 ∘ Fin.cast e := hσ
  obtain ⟨D, hl, hD, hR⟩ := p1hw_exists_dat hs1 hL' hσ' lab
  exact ⟨C₀, CT, hs1, D, D', hle, hE, hEc, hT1, hL', hσ', hδ, hW, hl, hD, hR, hk, hD', hR'⟩

end GWMemoir
