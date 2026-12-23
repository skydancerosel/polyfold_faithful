import GWMemoir.P1Hv5
import GWMemoir.P1Hv8
import GWMemoir.P1Hu9
import GWMemoir.P1Hh8

/-!
# The transitions of the twisted charts on the chain

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12 and
Theorem 3.13 (pp. 69–75), for genus `0`, three marked points and `Q = S²`; continued from
`GWMemoir.P1Hv5` (objects with two nodes) and `GWMemoir.P1Hv8` (objects without nodes).

* `P1zfLocAt.trans`: the local comparison of charts is transitive;
* `P1hvBd C ρ`: the bound of the radius for two charts on the chain; it does not depend on the
  twists, `p1hv9_exists_bd`, `P1hvBd.mono`;
* **`p1hv9_CT_glued`**, **`p1hv9_CN_glued`**: at an object without nodes a chart on the chain is
  locally comparable with a chart at a twisted triple point, and with a twisted one-node chart;
* **`p1hv9_CC_glued`**, **`p1hv9_CC_two`**: two charts on the chain at objects without nodes and at
  objects with two nodes;
* `P1hvOne`: the points with exactly one node; `P1hvCov`, `P1hvCmp`: a family of charts covers the
  objects at these points, and is locally comparable with the chart there;
  **`p1hv9_CC_one`**: two charts on the chain are then locally comparable at these points;
* **`p1hv9_CC`**, `p1hv9_CC_locT`, `p1hv9_CC_trans`: two charts on the chain, at all pairs of points
  with isomorphic objects; `p1hv9_Csm_locT`, `p1hv9_Csm_trans`: a chart on the chain and a smooth
  chart;
* `p1hv9_tau_ne`: the condition on the labels holds for the three labels `p1cdTau m` of the types;
  `p1hv9_cov_self`, `p1hv9_cmp_self`: a joint witness of `P1hvCov` and `P1hvCmp`;
  **`p1hv9_exists_ok`**: a joint witness of the other hypotheses.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold
open GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The composition of local comparisons -/

section Comp

variable {d : ℝ} {O₁ O₂ O₃ : Type 1} [TopologicalSpace O₁] [T2Space O₁] [ParacompactSpace O₁]
  [TopologicalSpace O₂] [T2Space O₂] [ParacompactSpace O₂]
  [TopologicalSpace O₃] [T2Space O₃] [ParacompactSpace O₃]
  {P₁ : MPolyfold O₁} {o₁ : O₁ → StableMap omS2 3 3 d}
  {P₂ : MPolyfold O₂} {o₂ : O₂ → StableMap omS2 3 3 d}
  {P₃ : MPolyfold O₃} {o₃ : O₃ → StableMap omS2 3 3 d}

/-- **The local comparison of charts at a pair of points is transitive.** -/
theorem P1zfLocAt.trans {q : O₁} {q' : O₂} {q'' : O₃} (h : P1zfLocAt P₁ o₁ P₂ o₂ q q')
    (h' : P1zfLocAt P₂ o₂ P₃ o₃ q' q'') : P1zfLocAt P₁ o₁ P₃ o₃ q q'' := by
  obtain ⟨V, τ, g, hV, hq, rfl, hi, hd⟩ := h
  obtain ⟨V', τ', g', hV', hq', rfl, hi', hd'⟩ := h'
  have ho : IsOpen (V ∩ τ ⁻¹' V') := hd.isScSmoothOn.continuousOn.isOpen_inter_preimage hV hV'
  have h1 := hd.restrict ho inter_subset_left
  have hsub : τ '' (V ∩ τ ⁻¹' V') ⊆ V' := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  rw [← h1.image_eq] at h1
  have h2 := hd'.restrict h1.isOpen_target hsub
  have h3 := h2.comp h1
  refine ⟨V ∩ τ ⁻¹' V', τ' ∘ τ, g ∘ g', ho, ⟨hq, hq'⟩, rfl, fun x hx => ?_, ?_⟩
  · obtain ⟨f⟩ := hi x hx.1
    obtain ⟨f'⟩ := hi' _ hx.2
    exact ⟨f.trans f'⟩
  · rw [h3.image_eq]
    exact h3

end Comp

/-! ## 2. The bound of the radius -/

local notation "β₀" => isCutoff_stdCutoff

/-- **The bound of the radius for two charts on the chain**: the condition at the slice points, and
the local comparison at the objects with two nodes for all twists with radii at most `ρ`. -/
structure P1hvBd (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc)
    (ρ : ℝ) : Prop where
  rad : P1hvRad C ρ
  two : ∀ (D D' : P1hhDat) (h : P1hhOK C D) (h' : P1hhOK C D'),
    D.r ≤ ρ → D'.r ≤ ρ → D'.lab ≠ Equiv.swap 0 1 * D.lab →
    ∀ (q : (p1hhUnif C β₀ h h1 hL).O) (q' : (p1hhUnif C β₀ h' h1 hL).O),
      q.down.1.1.1 = 0 → q.down.1.1.2 = 0 →
      Nonempty (StableMap.Iso ((p1hhUnif C β₀ h h1 hL).obj q).1
        ((p1hhUnif C β₀ h' h1 hL).obj q').1) →
      P1zfLocAt (p1hhUnif C β₀ h h1 hL).P (fun q => ((p1hhUnif C β₀ h h1 hL).obj q).1)
        (p1hhUnif C β₀ h' h1 hL).P (fun q => ((p1hhUnif C β₀ h' h1 hL).obj q).1) q q'

lemma P1hvBd.mono {C : NTChart chain3 ntCentre3} {h1 : ∀ j, C.A.s0 j = 1} {hL : C.L = p1NLoc}
    {ρ ρ' : ℝ} (h : P1hvBd C h1 hL ρ) (hr : ρ' ≤ ρ) : P1hvBd C h1 hL ρ' :=
  ⟨h.rad.mono hr, fun D D' k k' hD hD' => h.two D D' k k' (hD.trans hr) (hD'.trans hr)⟩

/-- **The bound holds for all small radii.** -/
theorem p1hv9_exists_bd {C : NTChart chain3 ntCentre3} (h1 : ∀ j, C.A.s0 j = 1)
    (hL : C.L = p1NLoc) (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) {κw Dw : ℝ}
    (hW : P1ndtWt C.δ κw Dw) : ∃ ρ > 0, P1hvBd C h1 hL ρ := by
  obtain ⟨r₁, k₁, H₁⟩ := p1hv8_exists_rad hL hσ
  obtain ⟨r₂, k₂, H₂⟩ := p1hv5_locAt hσ h1 hL hW β₀
  exact ⟨min r₁ r₂, lt_min k₁ k₂, H₁.mono (min_le_left _ _), fun D D' k k' hD hD' =>
    H₂ D D' k k' (hD.trans (min_le_right _ _)) (hD'.trans (min_le_right _ _))⟩

/-- **The three labels of the types of chains satisfy the condition on the labels.** -/
lemma p1hv9_tau_ne : ∀ m m' : Fin 3, p1cdTau m' ≠ Equiv.swap 0 1 * p1cdTau m := by decide

/-! ## 3. Objects without nodes -/

section Glued

variable {C : NTChart chain3 ntCentre3} {h1 : ∀ j, C.A.s0 j = 1} {hL : C.L = p1NLoc}
  (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) {D D' : P1hhDat} (h : P1hhOK C D)
  (h' : P1hhOK C D') (hr : P1hvRad C D.r) (hr' : P1hvRad C D'.r)

/-- The object at a point with `a₁, a₂ ≠ 0` has no nodes. -/
lemma p1hv9_nodes (x : p1hhO C β₀ D) (h₁ : x.1.1.1 ≠ 0) (h₂ : x.1.1.2 ≠ 0) :
    (p1hhObj h x).dom.nodes = ∅ := by
  rw [(p1hhObj_dom_u_11 h x h₁ h₂).1]; rfl

/-- The set of objects of one chart as a family with one member. -/
lemma p1hv9_haut : ∀ α ∈ ⋃ _ : Unit, p1hhOb C β₀ h, ∀ g : StableMap.Iso α α,
    g = StableMap.Iso.refl α := fun α hα =>
  p1hh_haut C β₀ h α (iUnion_const (ι := Unit) (p1hhOb C β₀ h) ▸ hα)

include hσ hr hr' in
/-- **Two charts on the chain are locally comparable at the objects without nodes.** -/
theorem p1hv9_CC_glued (q : (p1hhUnif C β₀ h h1 hL).O) (q' : (p1hhUnif C β₀ h' h1 hL).O)
    (h₁ : q.down.1.1.1 ≠ 0) (h₂ : q.down.1.1.2 ≠ 0)
    (hi : Nonempty (StableMap.Iso ((p1hhUnif C β₀ h h1 hL).obj q).1
      ((p1hhUnif C β₀ h' h1 hL).obj q').1)) :
    P1zfLocAt (p1hhUnif C β₀ h h1 hL).P (fun q => ((p1hhUnif C β₀ h h1 hL).obj q).1)
      (p1hhUnif C β₀ h' h1 hL).P (fun q => ((p1hhUnif C β₀ h' h1 hL).obj q).1) q q' := by
  have k₂ : p1hhOb C β₀ h' ⊆ ⋃ _ : Unit, p1hhOb C β₀ h' := subset_iUnion (fun _ : Unit => _) ()
  obtain ⟨h₁', h₂'⟩ := p1hv8_ne_of_iso h' q'.down (p1hv9_nodes h q.down h₁ h₂) hi.some.symm
  exact p1hv8_locAt_of_chart h1 hL hσ h hr (Φ := p1hvLift h1 hL h' β₀ (haut := p1hv9_haut h') k₂)
    q h₁ h₂ q' hi (p1hv8_chartAt h1 hL hσ h' hr' k₂ q' h₁' h₂')

section N

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {hD : P1NDense hA C.δ C.h0 C.hmono} {hG : GlueCharts A} {hσA : P1NSigDisc A} {hδ0 : 0 < C.δ 0}
  {DN : P1hfDat} (h1N : ∀ j, A.s0 j = 1) (hN : P1hfOK hA C.δ C.h0 C.hmono hD DN)
  (hRN : P1hkRad hA C.δ C.h0 C.hmono hD DN.r)

include hσ hr hRN in
/-- **A chart on the chain and a twisted one-node chart are locally comparable at the objects
without nodes.** -/
theorem p1hv9_CN_glued (q : (p1hhUnif C β₀ h h1 hL).O)
    (q' : (p1hfUnif hA C.δ C.h0 C.hmono hD hG hσA hδ0 β₀ hN h1N).O)
    (h₁ : q.down.1.1.1 ≠ 0) (h₂ : q.down.1.1.2 ≠ 0)
    (hi : Nonempty (StableMap.Iso ((p1hhUnif C β₀ h h1 hL).obj q).1
      ((p1hfUnif hA C.δ C.h0 C.hmono hD hG hσA hδ0 β₀ hN h1N).obj q').1)) :
    P1zfLocAt (p1hhUnif C β₀ h h1 hL).P (fun q => ((p1hhUnif C β₀ h h1 hL).obj q).1)
      (p1hfUnif hA C.δ C.h0 C.hmono hD hG hσA hδ0 β₀ hN h1N).P
      (fun q => ((p1hfUnif hA C.δ C.h0 C.hmono hD hG hσA hδ0 β₀ hN h1N).obj q).1) q q' := by
  have k₂ : p1hfOb hA C.δ C.h0 C.hmono hD hG hσA hδ0 β₀ hN ⊆
      ⋃ _ : Unit, p1hfOb hA C.δ C.h0 C.hmono hD hG hσA hδ0 β₀ hN :=
    subset_iUnion (fun _ : Unit => _) ()
  have a₂ : ∀ α ∈ ⋃ _ : Unit, p1hfOb hA C.δ C.h0 C.hmono hD hG hσA hδ0 β₀ hN,
      ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α := fun α hα =>
    p1hf_haut hA C.δ C.h0 C.hmono hD hG hσA hδ0 β₀ hN α (iUnion_const (ι := Unit)
      (p1hfOb hA C.δ C.h0 C.hmono hD hG hσA hδ0 β₀ hN) ▸ hα)
  have hq' := p1hk_ne_of_iso hN q'.down (p1hv9_nodes h q.down h₁ h₂) hi.some.symm
  exact p1hv8_locAt_of_chart h1 hL hσ h hr (Φ := p1hkLift (haut := a₂) hN h1N k₂) q h₁ h₂ q' hi
    (p1hk10_chartAt hN h1N hRN.der hRN.sig k₂ q' hq')

end N

end Glued

section T

variable {CT : NTChart sphTree2 ntCentre2} {C₀ : NTChart chain3 ntCentre3} {hle : P1NBLe CT}
  {hE : P1TripObjE0 CT} {hT1 : ∀ j, (ntA2 CT).s0 j = 1}

set_option hygiene false in
local notation "CC" => p1gCC C₀ CT

variable {h1 : ∀ j, (CC).A.s0 j = 1} {hL : (CC).L = p1NLoc} {D : P1hhDat} {DT : P1hgDat}
  (hσ : ∃ e : (CC).s = 2, (CC).σ = ntSig3 ∘ Fin.cast e) (h : P1hhOK CC D) (hr : P1hvRad CC D.r)
  (hEc : P1TripEc CT)
  (hT : P1hgOK (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT) DT) (hRT : P1huRad CT DT.r)

include hσ hr hEc hRT in
/-- **A chart on the chain and a chart at a twisted triple point are locally comparable at the
objects without nodes.** -/
theorem p1hv9_CT_glued (q : (p1hhUnif CC β₀ h h1 hL).O) (q' : (p1hgUnif CT hle hE hT1 β₀ hT).O)
    (h₁ : q.down.1.1.1 ≠ 0) (h₂ : q.down.1.1.2 ≠ 0)
    (hi : Nonempty (StableMap.Iso ((p1hhUnif CC β₀ h h1 hL).obj q).1
      ((p1hgUnif CT hle hE hT1 β₀ hT).obj q').1)) :
    P1zfLocAt (p1hhUnif CC β₀ h h1 hL).P (fun q => ((p1hhUnif CC β₀ h h1 hL).obj q).1)
      (p1hgUnif CT hle hE hT1 β₀ hT).P (fun q => ((p1hgUnif CT hle hE hT1 β₀ hT).obj q).1)
      q q' := by
  have k₂ : p1hgOb CT hle hE β₀ hT ⊆ ⋃ _ : Unit, p1hgOb CT hle hE β₀ hT :=
    subset_iUnion (fun _ : Unit => _) ()
  have hq' := p1hu_ne_of_iso (hle := hle) (hE := hE) hT q'.down (p1hv9_nodes h q.down h₁ h₂)
    hi.some.symm
  exact p1hv8_locAt_of_chart h1 hL hσ h hr
    (Φ := p1huLiftU hle hE hT1 hT (haut := p1hu_haut (hle := hle) (hE := hE) hT) k₂) q h₁ h₂ q' hi
    (p1hu8_chartAt (hEc := hEc) (h1 := hT1) hT hRT k₂ q' hq')

end T

/-! ## 4. Objects with exactly one node -/

section One

variable {C : NTChart chain3 ntCentre3} {h1 : ∀ j, C.A.s0 j = 1} {hL : C.L = p1NLoc}
  {D D' : P1hhDat}

/-- **The points of a chart on the chain with exactly one node.** -/
def P1hvOne {β : ℝ → ℝ} {hβ : IsCutoff β} (x : p1hhO C hβ D) : Prop :=
  (x.1.1.1 = 0 ∧ x.1.1.2 ≠ 0) ∨ (x.1.1.1 ≠ 0 ∧ x.1.1.2 = 0)

variable {κ ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (Φ : κ → (t4gCat Ob haut).Uniformizer)

/-- **A family of charts covers the objects with exactly one node** of a chart on the chain. -/
def P1hvCov (h : P1hhOK C D) : Prop :=
  ∀ x : p1hhO C β₀ D, P1hvOne x →
    ∃ (k : κ) (p : (Φ k).O), Nonempty (StableMap.Iso (p1hhObj h x) ((Φ k).obj p).1)

variable (h1 hL) in
/-- **A family of charts is locally comparable with a chart on the chain** at the points with
exactly one node. -/
def P1hvCmp (h : P1hhOK C D) : Prop :=
  ∀ (k : κ) (q : (p1hhUnif C β₀ h h1 hL).O) (p : (Φ k).O), P1hvOne q.down →
    Nonempty (StableMap.Iso ((p1hhUnif C β₀ h h1 hL).obj q).1 ((Φ k).obj p).1) →
    P1zfLocAt (p1hhUnif C β₀ h h1 hL).P (fun q => ((p1hhUnif C β₀ h h1 hL).obj q).1) (Φ k).P
      (fun p => ((Φ k).obj p).1) q p

/-- Isomorphic objects have the same number of nodes. -/
lemma p1hv9_one_iff (h : P1hhOK C D) (h' : P1hhOK C D') (x : p1hhO C β₀ D) (x' : p1hhO C β₀ D')
    (f : (p1hhObj h x).Iso (p1hhObj h' x')) (hx : P1hvOne x) : P1hvOne x' := by
  classical
  have hn := p1cd_nodes_ncard f.φ
  rw [p1hhObj_ncard, p1hhObj_ncard] at hn
  unfold P1hvOne at hx ⊢
  by_cases a : x.1.1.1 = 0 <;> by_cases b : x.1.1.2 = 0 <;> by_cases c : x'.1.1.1 = 0 <;>
    by_cases d : x'.1.1.2 = 0 <;> simp_all

variable {Φ} (h : P1hhOK C D) (h' : P1hhOK C D')

/-- **Two charts on the chain are locally comparable at the objects with exactly one node**, through
a family of charts which covers these objects and is locally comparable with both charts there. -/
theorem p1hv9_CC_one (hcov : P1hvCov Φ h) (hcmp : P1hvCmp h1 hL Φ h) (hcmp' : P1hvCmp h1 hL Φ h')
    (q : (p1hhUnif C β₀ h h1 hL).O) (q' : (p1hhUnif C β₀ h' h1 hL).O) (hq : P1hvOne q.down)
    (hi : Nonempty (StableMap.Iso ((p1hhUnif C β₀ h h1 hL).obj q).1
      ((p1hhUnif C β₀ h' h1 hL).obj q').1)) :
    P1zfLocAt (p1hhUnif C β₀ h h1 hL).P (fun q => ((p1hhUnif C β₀ h h1 hL).obj q).1)
      (p1hhUnif C β₀ h' h1 hL).P (fun q => ((p1hhUnif C β₀ h' h1 hL).obj q).1) q q' := by
  obtain ⟨f⟩ := hi
  obtain ⟨k, p, ⟨g⟩⟩ := hcov q.down hq
  exact (hcmp k q p hq ⟨g⟩).trans (hcmp' k q' p (p1hv9_one_iff h h' q.down q'.down f hq)
    ⟨f.symm.trans g⟩).symm

/-! ## 5. All objects -/

variable (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) {ρ : ℝ} (hB : P1hvBd C h1 hL ρ)
  (hr : D.r ≤ ρ) (hr' : D'.r ≤ ρ) (hl : D'.lab ≠ Equiv.swap 0 1 * D.lab)

include hB hr hr' hl in
/-- **Two charts on the chain are locally comparable at the objects with two nodes.** -/
theorem p1hv9_CC_two (q : (p1hhUnif C β₀ h h1 hL).O) (q' : (p1hhUnif C β₀ h' h1 hL).O)
    (h₁ : q.down.1.1.1 = 0) (h₂ : q.down.1.1.2 = 0)
    (hi : Nonempty (StableMap.Iso ((p1hhUnif C β₀ h h1 hL).obj q).1
      ((p1hhUnif C β₀ h' h1 hL).obj q').1)) :
    P1zfLocAt (p1hhUnif C β₀ h h1 hL).P (fun q => ((p1hhUnif C β₀ h h1 hL).obj q).1)
      (p1hhUnif C β₀ h' h1 hL).P (fun q => ((p1hhUnif C β₀ h' h1 hL).obj q).1) q q' :=
  hB.two D D' h h' hr hr' hl q q' h₁ h₂ hi

include hσ hB hr hr' hl in
/-- **Two charts on the chain are locally comparable** at all pairs of points with isomorphic
objects, for all twists with radii at most `ρ`, if a family of charts covers the objects of the
first with exactly one node and is locally comparable with both there. -/
theorem p1hv9_CC (hcov : P1hvCov Φ h) (hcmp : P1hvCmp h1 hL Φ h) (hcmp' : P1hvCmp h1 hL Φ h') :
    P1zfLoc (p1hhUnif C β₀ h h1 hL).P (fun q => ((p1hhUnif C β₀ h h1 hL).obj q).1)
      (p1hhUnif C β₀ h' h1 hL).P (fun q => ((p1hhUnif C β₀ h' h1 hL).obj q).1) :=
    fun q q' hi => by
  by_cases h₁ : q.down.1.1.1 = 0 <;> by_cases h₂ : q.down.1.1.2 = 0
  · exact hB.two D D' h h' hr hr' hl q q' h₁ h₂ hi
  · exact p1hv9_CC_one h h' hcov hcmp hcmp' q q' (Or.inl ⟨h₁, h₂⟩) hi
  · exact p1hv9_CC_one h h' hcov hcmp hcmp' q q' (Or.inr ⟨h₁, h₂⟩) hi
  · exact p1hv9_CC_glued hσ h h' (hB.rad.mono hr) (hB.rad.mono hr') q q' h₁ h₂ hi

section Cat

variable {ι₁ ι₂ : Type} {Ob₁ : ι₁ → Set (StableMap omS2 3 3 (C.δ 0))}
  {Ob₂ : ι₂ → Set (StableMap omS2 3 3 (C.δ 0))}
  {a₁ : ∀ α ∈ ⋃ i, Ob₁ i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {a₂ : ∀ α ∈ ⋃ i, Ob₂ i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (k₁ : p1hhOb C β₀ h ⊆ ⋃ i, Ob₁ i)

include hσ hB hr hr' hl in
/-- `p1hv9_CC` for the uniformizers on two larger full subcategories. -/
theorem p1hv9_CC_locT (hcov : P1hvCov Φ h) (hcmp : P1hvCmp h1 hL Φ h)
    (hcmp' : P1hvCmp h1 hL Φ h') (k₂ : p1hhOb C β₀ h' ⊆ ⋃ i, Ob₂ i) :
    P1hmLocT (p1hvLift h1 hL h β₀ (haut := a₁) k₁) (p1hvLift h1 hL h' β₀ (haut := a₂) k₂) :=
  fun q q' hi => p1hv9_CC h h' hσ hB hr hr' hl hcov hcmp hcmp' q q' hi

include hσ hB hr hr' hl in
/-- **The local transition property of two charts on the chain in one category.** -/
theorem p1hv9_CC_trans (hcov : P1hvCov Φ h) (hcmp : P1hvCmp h1 hL Φ h)
    (hcmp' : P1hvCmp h1 hL Φ h') (k₂ : p1hhOb C β₀ h' ⊆ ⋃ i, Ob₁ i) :
    T4gLocalTrans Ob₁ a₁ (p1hvLift h1 hL h β₀ (haut := a₁) k₁)
      (p1hvLift h1 hL h' β₀ (haut := a₁) k₂) :=
  p1hm_localTrans_iff.2 (p1hv9_CC_locT h h' hσ hB hr hr' hl k₁ hcov hcmp hcmp' k₂)

include hσ in
/-- `p1hv8_Csm` for the uniformizers on two larger full subcategories. -/
theorem p1hv9_Csm_locT (hR : P1hvRad C D.r) (K : P1hsCen) {R : ℝ} (hR₀ : 0 < R)
    (k₂ : p1hsOb K R (C.δ 0) ⊆ ⋃ i, Ob₂ i) :
    P1hmLocT (p1hvLift h1 hL h β₀ (haut := a₁) k₁) (p1hsLift (haut := a₂) K hR₀ k₂) :=
  fun q q' hi => p1hv8_Csm h1 hL hσ h hR K hR₀ q q' hi

include hσ in
/-- **The local transition property of a chart on the chain and a smooth chart in one category.** -/
theorem p1hv9_Csm_trans (hR : P1hvRad C D.r) (K : P1hsCen) {R : ℝ} (hR₀ : 0 < R)
    (k₂ : p1hsOb K R (C.δ 0) ⊆ ⋃ i, Ob₁ i) :
    T4gLocalTrans Ob₁ a₁ (p1hvLift h1 hL h β₀ (haut := a₁) k₁) (p1hsLift (haut := a₁) K hR₀ k₂) :=
  p1hm_localTrans_iff.2 (p1hv9_Csm_locT h hσ k₁ hR K hR₀ k₂)

end Cat

/-! ## 6. A witness of the conditions at the objects with one node -/

/-- The chart itself covers its objects. -/
lemma p1hv9_cov_self : P1hvCov (fun _ : Unit =>
    p1hvLift h1 hL h β₀ (haut := p1hv9_haut h) (subset_iUnion (fun _ : Unit => _) ())) h :=
  fun x _ =>
  ⟨(), ULift.up x, ⟨StableMap.Iso.refl _⟩⟩

/-- The chart is locally comparable with itself. -/
lemma p1hv9_cmp_self : P1hvCmp h1 hL (fun _ : Unit =>
    p1hvLift h1 hL h β₀ (haut := p1hv9_haut h) (subset_iUnion (fun _ : Unit => _) ())) h :=
    fun _ q p _ hi => by
  have e : q = p := ULift.ext _ _ ((p1hh_iso_iff h h1 hL _ _).1 hi)
  subst e
  have k : (p1hhUnif C β₀ h h1 hL).P.IsScDiffeoOn (p1hhUnif C β₀ h h1 hL).P id id univ
      (id '' univ) := by
    rw [image_id]; exact (p1hhUnif C β₀ h h1 hL).P.isScDiffeoOn_id isOpen_univ
  exact ⟨univ, id, id, isOpen_univ, mem_univ _, rfl, fun x _ => ⟨StableMap.Iso.refl _⟩, k⟩

end One

/-- **A joint witness of the hypotheses on the chain, the weights, the radius and the labels.** -/
theorem p1hv9_exists_ok : ∃ (C : NTChart chain3 ntCentre3) (h1 : ∀ j, C.A.s0 j = 1)
    (hL : C.L = p1NLoc), (∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) ∧ P1ndtWt C.δ 1 Real.pi ∧
      ∃ ρ > 0, P1hvBd C h1 hL ρ ∧ ∀ m : Fin 3, ∃ D : P1hhDat, D.lab = p1cdTau m ∧ D.r ≤ ρ ∧
        P1hhOK C D := by
  obtain ⟨C, h1, -, hL, -, hδ, hσ⟩ := p1corner_chart
  have hW : P1ndtWt C.δ 1 Real.pi := by rw [hδ]; exact p1ndtWt_nodeWeights
  obtain ⟨ρ, hρ, hB⟩ := p1hv9_exists_bd h1 hL hσ hW
  refine ⟨C, h1, hL, hσ, hW, ρ, hρ, hB, fun m => ?_⟩
  obtain ⟨e, he⟩ := hσ
  obtain ⟨D, -, hD, hl, hr, -⟩ := p1hh_exists_chart_at hL (p1corner_stab e he)
    (P1hdTw.of chain3.X p1Std) p1hh_std_cls (p1cdTau m) hρ
  exact ⟨D, hl, hr, hD⟩

end GWMemoir
