import GWMemoir.P1Hu8
import GWMemoir.P1Hk11
import GWMemoir.P1Hc4

/-!
# The transitions of the charts at twisted triple points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12 and
Theorem 3.13 (pp. 69–75), for genus `0`, three marked points and `Q = S²`; continued from
`GWMemoir.P1Hu4` (points over `a = 0`) and `GWMemoir.P1Hu8` (points with `a ≠ 0`).

* `p1hu_exists_chart_at`: every twisted centre of the areas `∫ ω` and `0`, with every position of
  the three marked points on the ghost sphere, is, up to an automorphism of the domain, the centre
  of a chart with the bound `P1huRad` of the radius; **`p1hu_exists_ok`**: a joint witness of all
  hypotheses;
* **`p1hu_locAt_of_chart`**: at a glued point a twisted chart at a triple point is locally
  comparable with every chart of any category which has at the other point a local chart into a
  smooth model;
* `p1hu_isEmpty_NT`: the two-component domains with the marked points distributed `1 | 2` and
  `0 | 3` are not isomorphic;
* **`p1hu_TT`**, **`p1hu_Tsm`**, **`p1hu_NT`**: two twisted charts at triple points; a twisted chart
  at a triple point and a smooth chart; a twisted one-node chart and a twisted chart at a triple
  point: they are locally comparable at all pairs of points with isomorphic objects;
* `p1hu_TT_locT`, …, `p1hu_NT_trans`: the same for the uniformizers on larger full subcategories,
  and as the local transition property in one category.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The domains -/

/-- **The marked points separate the types**: a two-component domain with one marked point on the
main sphere and two on the ghost sphere is not isomorphic to one with three on the ghost sphere. -/
theorem p1hu_isEmpty_NT (s : Fin 3) {l κ : ℂ} (hl : P1TripLam l κ) :
    IsEmpty ((p1NDom0 s).Iso (p1TripDom0F l κ hl)) := ⟨fun f => by
  have hT : ∀ i j, p1soK (p1TripDom0F l κ hl) ((p1TripDom0F l κ hl).marked i) =
      p1soK (p1TripDom0F l κ hl) ((p1TripDom0F l κ hl).marked j) := by
    have h0 : ∀ i, ∃ z : S2, (p1TripDom0F l κ hl).marked i = (Sum.inr z : S22) := fun i => by
      rw [p1TripDom0F_marked]
      fin_cases i
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    intro i j
    obtain ⟨z, hz⟩ := h0 i
    obtain ⟨z', hz'⟩ := h0 j
    rw [hz, hz']
    exact (p1hc_K_trip hl z z').2.1
  have hN := (P1hcDom.nod s).inv.2
  have h1 : p1soK (p1NDom0 s) ((p1NDom0 s).marked (p1NGhost s 0)) =
      p1soK (p1NDom0 s) ((p1NDom0 s).marked (p1NMain s)) := by
    rw [← p1hc_K_iff f, f.marked, f.marked]
    exact hT _ _
  have hd : ∀ s : Fin 3, p1NGhost s 0 ≠ p1NMain s := by decide
  exact hd s ((hN (p1NGhost s 0)).1 (h1.trans ((hN (p1NMain s)).2 rfl)))⟩

/-! ## 2. The existence of charts with the bound of the radius -/

/-- **A chart with the bound of the radius at every twisted centre** of the areas `∫ ω` and `0`, up
to an automorphism of the nodal domain. -/
theorem p1hu_exists_chart_at (C : NTChart sphTree2 ntCentre2) (h1 : ∀ j, (ntA2 C).s0 j = 1)
    (T : P1hdTw twoSpheres) {l κ₀ : ℂ} (hl : P1TripLam l κ₀)
    (hm : twoSpheres.area omS2 (p1hfV T) (Sum.inl (pt 0)) = p1soA)
    (hg : twoSpheres.area omS2 (p1hfV T) (Sum.inr (pt 0)) = 0) {b : ℝ} (hb : 0 < b) :
    ∃ (D : P1hgDat) (f : (p1TripDom0F l κ₀ hl).Iso (p1TripDom0F l κ₀ hl)),
      P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D ∧ P1huRad C D.r ∧
      D.l = l ∧ D.κ₀ = κ₀ ∧ D.r ≤ b ∧ D.s ≤ b ∧ ∀ y : S22, p1hfV D.A y = p1hfV T (f.φ y) := by
  obtain ⟨r, hr, hR⟩ := p1hu5_exists_rad C h1
  obtain ⟨D, f, k1, k2, k3, k4, k5, k6⟩ := p1hg_exists_chart_at (p1nb_isStdNeck C) C.δ C.h0 C.hmono
    (p1nb_dense C) (fun j => (h1 j).ge) C.hδ0 (C.hδ 0) T hl hm hg (lt_min hr hb)
  exact ⟨D, f, k1, hR.mono (k4.trans (min_le_left _ _)), k2, k3, k4.trans (min_le_right _ _),
    k5.trans (min_le_right _ _), k6⟩

/-- **A joint witness of the hypotheses of the transitions**, with every cross-ratio
`κ₀ ≠ 0, 1`. -/
theorem p1hu_exists_ok :
    ∃ C : NTChart sphTree2 ntCentre2, P1NBLe C ∧ P1TripObjE0 C ∧ P1TripEc C ∧
      (∀ j, (ntA2 C).s0 j = 1) ∧ (∀ m, C.δ m < 2 * Real.pi) ∧ P1ndtWt C.δ 1 Real.pi ∧
      ∀ {κ₀ : ℂ}, κ₀ ≠ 0 → κ₀ ≠ 1 → ∃ D : P1hgDat, D.κ₀ = κ₀ ∧
        P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D ∧ P1huRad C D.r := by
  obtain ⟨C, h1, -, -, -, hδ, -, hle, hiff, -, -⟩ := p1nb_D123
  refine ⟨C, hle, fun v hv => ((hiff v).1 hv).2, fun v hv hη => (hiff v).2 ⟨hv, hη⟩, h1, C.hδ,
    by rw [hδ]; exact p1ndtWt_nodeWeights, fun {κ₀} k0 k1 => ?_⟩
  obtain ⟨l, t, ht, hlam⟩ := p1hg_exists_lam k0 k1
  obtain ⟨D, -, hD, hR, -, hk, -⟩ := p1hu_exists_chart_at C h1 (P1hdTw.of twoSpheres p1Std)
    (hlam κ₀ (mem_closedBall_self ht.le)) p1hf_std_area.1 p1hf_std_area.2 one_pos
  exact ⟨D, hk, hD, hR⟩

/-! ## 3. The transitions -/

section Loc

variable {C : NTChart sphTree2 ntCentre2} {hle : P1NBLe C} {hE : P1TripObjE0 C}
  {h1 : ∀ j, (ntA2 C).s0 j = 1} {hβ : IsCutoff stdCutoff} {D D' : P1hgDat}

/-- The set of objects of one chart as a family with one member. -/
lemma p1hu_haut (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D) :
    ∀ α ∈ ⋃ _ : Unit, p1hgOb C hle hE hβ h, ∀ g : StableMap.Iso α α,
      g = StableMap.Iso.refl α := fun α hα =>
  p1hg_haut C hle hE hβ h α (iUnion_const (ι := Unit) (p1hgOb C hle hE hβ h) ▸ hα)

/-- An object at a point over `a = 0` is not isomorphic to a map without nodes. -/
lemma p1hu_ne_of_iso (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D)
    (x : p1hgO C hβ D) {α : StableMap omS2 3 3 (C.δ 0)} (hα : α.dom.nodes = ∅)
    (f : (p1hgObj h (p1hgParC hle hE x)).Iso α) : x.1.1.2 p1nbJ ≠ 0 := fun hx => by
  have h3 := p1cd_nodes_ncard f.φ
  rw [(p1hgObj_zero_dom_u h (p1hgParC hle hE x) hx).1, hα, ncard_empty] at h3
  have h4 : (p1TripDom0F D.l (p1hgParC hle hE x).κ (p1hgOK_lam h _)).nodes.ncard = 1 :=
    ncard_singleton _
  rw [h4] at h3
  exact one_ne_zero h3

section Glued

variable (hEc : P1TripEc C) (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D)
  (hR : P1huRad C D.r)

include hEc hR in
/-- **The comparison at a glued point.** At a point with `a ≠ 0` a twisted chart at a triple point is
locally comparable with every chart which has at the other point a local chart into the model at a
smooth centre. -/
theorem p1hu_locAt_of_chart {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
    {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
    {Φ : (t4gCat Ob haut).Uniformizer} (q : (p1hgUnif C hle hE h1 hβ h).O)
    (hq : q.down.1.1.2 p1nbJ ≠ 0) (q' : Φ.O)
    (hi : Nonempty (StableMap.Iso ((p1hgUnif C hle hE h1 hβ h).obj q).1 (Φ.obj q').1))
    (hc : ∃ C', P1gcChartAt C' Φ q') :
    P1zfLocAt (p1hgUnif C hle hE h1 hβ h).P (fun q => ((p1hgUnif C hle hE h1 hβ h).obj q).1) Φ.P
      (fun q => (Φ.obj q).1) q q' := by
  have k₁ : p1hgOb C hle hE hβ h ⊆ ⋃ _ : Unit, p1hgOb C hle hE hβ h :=
    subset_iUnion (fun _ : Unit => _) ()
  exact p1zf_locAt_of_charts
    (Φ₁ := p1huLiftU hle hE h1 h (haut := p1hu_haut (hle := hle) (hE := hE) (hβ := hβ) h) k₁)
    (Φ₂ := Φ) hi (p1hu8_chartAt (hEc := hEc) (h1 := h1) h hR k₁ q hq) hc

include hEc hR in
/-- **A twisted chart at a triple point and a smooth chart are locally comparable**, for all smooth
centres and radii. -/
theorem p1hu_Tsm (K : P1hsCen) {R : ℝ} (hR' : 0 < R) :
    P1zfLoc (p1hgUnif C hle hE h1 hβ h).P (fun q => ((p1hgUnif C hle hE h1 hβ h).obj q).1)
      (p1hsUnif K hR' (C.δ 0)).P (fun q => ((p1hsUnif K hR' (C.δ 0)).obj q).1) := fun q q' hi => by
  have k₂ : p1hsOb K R (C.δ 0) ⊆ ⋃ _ : Unit, p1hsOb K R (C.δ 0) :=
    subset_iUnion (fun _ : Unit => _) ()
  have a₂ : ∀ α ∈ ⋃ _ : Unit, p1hsOb K R (C.δ 0), ∀ g : StableMap.Iso α α,
      g = StableMap.Iso.refl α := fun α hα =>
    p1hs_haut K R (C.δ 0) α (iUnion_const (ι := Unit) (p1hsOb K R (C.δ 0)) ▸ hα)
  exact p1hu_locAt_of_chart hEc h hR (Φ := p1hsLift (haut := a₂) K hR' k₂) q
    (p1hu_ne_of_iso h q.down rfl hi.some) q' hi ⟨_, p1hs_chartAt K hR' k₂ q'⟩

section OneNode

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {hD : P1NDense hA C.δ C.h0 C.hmono} {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < C.δ 0}
  {DN : P1hfDat} (h1N : ∀ j, A.s0 j = 1) (hN : P1hfOK hA C.δ C.h0 C.hmono hD DN)
  (hRN : P1hkRad hA C.δ C.h0 C.hmono hD DN.r)

include hEc hR hRN in
/-- **A twisted one-node chart and a twisted chart at a triple point are locally comparable** at all
pairs of points with isomorphic objects; these are glued points of both charts. -/
theorem p1hu_NT :
    P1zfLoc (p1hfUnif hA C.δ C.h0 C.hmono hD hG hσ hδ0 hβ hN h1N).P
      (fun q => ((p1hfUnif hA C.δ C.h0 C.hmono hD hG hσ hδ0 hβ hN h1N).obj q).1)
      (p1hgUnif C hle hE h1 hβ h).P (fun q => ((p1hgUnif C hle hE h1 hβ h).obj q).1) :=
    fun q q' hi => by
  obtain ⟨f⟩ := hi
  have f' : (p1hfObj hN q.down).Iso (p1hgObj h (p1hgParC hle hE q'.down)) := f
  have hn := p1cd_nodes_ncard f'.φ
  -- the point of the chart at the triple point is a glued one
  have hq' : q'.down.1.1.2 p1nbJ ≠ 0 := fun e => by
    have e1 := (p1hgObj_zero_dom_u h (p1hgParC hle hE q'.down) e).1
    have e2 : (p1TripDom0F D.l (p1hgParC hle hE q'.down).κ (p1hgOK_lam h _)).nodes.ncard = 1 :=
      ncard_singleton _
    by_cases hq : q.down.1.1 = 0
    · have g := f'.φ
      rw [p1hfObj_of_zero hN q.down hq, e1] at g
      exact (p1hu_isEmpty_NT DN.lab _).false g
    · rw [(p1hf_dom hN q.down).2 hq, e1, e2, ncard_empty] at hn
      exact zero_ne_one hn
  have hq : q.down.1.1 ≠ 0 := fun e => by
    have e2 : (p1TripDomSaF (p1hgParC hle hE q'.down).x.1.1 D.l (p1hgParC hle hE q'.down).κ hq'
      (p1hg_a_half _) (p1hgOK_lam h _)).nodes.ncard = 0 := ncard_empty _
    rw [(p1hf_dom hN q.down).1 e, (p1hgObj_ne_dom_u h (p1hgParC hle hE q'.down) hq').1, e2] at hn
    exact one_ne_zero hn
  have k₂ : p1hgOb C hle hE hβ h ⊆ ⋃ _ : Unit, p1hgOb C hle hE hβ h :=
    subset_iUnion (fun _ : Unit => _) ()
  exact p1hk_locAt_of_chart h1N hN hRN
    (Φ := p1huLiftU hle hE h1 h (haut := p1hu_haut (hle := hle) (hE := hE) (hβ := hβ) h) k₂) q hq q'
    ⟨f⟩ (p1hu8_chartAt (hEc := hEc) (h1 := h1) h hR k₂ q' hq')

end OneNode

end Glued

variable (hEc : P1TripEc C) (hδ : ∀ m, C.δ m < 2 * Real.pi) {κw Dw : ℝ} (hW : P1ndtWt C.δ κw Dw)
  (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D)
  (h' : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D')
  (hR : P1huRad C D.r) (hR' : P1huRad C D'.r)

include hEc hδ hW hR hR' in
/-- **Two twisted charts at triple points are locally comparable** at all pairs of points with
isomorphic objects, for all twists and all positions of the marked points. -/
theorem p1hu_TT :
    P1zfLoc (p1hgUnif C hle hE h1 hβ h).P (fun q => ((p1hgUnif C hle hE h1 hβ h).obj q).1)
      (p1hgUnif C hle hE h1 hβ h').P (fun q => ((p1hgUnif C hle hE h1 hβ h').obj q).1) :=
    fun q q' hi => by
  by_cases hq : q.down.1.1.2 p1nbJ = 0
  · refine p1hu4_locAt (h1 := h1) (hδ := hδ) (hW := hW) hEc h h' hR.neck hR'.neck q q' ?_ hi
    exact funext fun j => by rw [p1nb_fin_eq j]; exact hq
  · obtain ⟨f⟩ := hi
    have hq' : q'.down.1.1.2 p1nbJ ≠ 0 := fun e =>
      hq ((p1hu3_type h h' (p1hgParC hle hE q.down) (p1hgParC hle hE q'.down) f).2 e)
    have k₂ : p1hgOb C hle hE hβ h' ⊆ ⋃ _ : Unit, p1hgOb C hle hE hβ h' :=
      subset_iUnion (fun _ : Unit => _) ()
    exact p1hu_locAt_of_chart hEc h hR
      (Φ := p1huLiftU hle hE h1 h' (haut := p1hu_haut (hle := hle) (hE := hE) (hβ := hβ) h') k₂) q hq
      q' ⟨f⟩ (p1hu8_chartAt (hEc := hEc) (h1 := h1) h' hR' k₂ q' hq')

/-! ## 4. The transitions on larger categories -/

section Cat

variable {ι₁ ι₂ : Type} {Ob₁ : ι₁ → Set (StableMap omS2 3 3 (C.δ 0))}
  {Ob₂ : ι₂ → Set (StableMap omS2 3 3 (C.δ 0))}
  {a₁ : ∀ α ∈ ⋃ i, Ob₁ i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {a₂ : ∀ α ∈ ⋃ i, Ob₂ i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (k₁ : p1hgOb C hle hE isCutoff_stdCutoff h ⊆ ⋃ i, Ob₁ i)

include hEc hδ hW hR hR' in
/-- `p1hu_TT` for the uniformizers on two larger full subcategories. -/
theorem p1hu_TT_locT (k₂ : p1hgOb C hle hE isCutoff_stdCutoff h' ⊆ ⋃ i, Ob₂ i) :
    P1hmLocT (p1huLiftU hle hE h1 h (haut := a₁) k₁) (p1huLiftU hle hE h1 h' (haut := a₂) k₂) :=
  fun q q' hi => p1hu_TT (hle := hle) (hE := hE) (h1 := h1) hEc hδ hW h h' hR hR' q q' hi

include hEc hR in
/-- `p1hu_Tsm` for the uniformizers on two larger full subcategories. -/
theorem p1hu_Tsm_locT (K : P1hsCen) {R : ℝ} (hR₀ : 0 < R)
    (k₂ : p1hsOb K R (C.δ 0) ⊆ ⋃ i, Ob₂ i) :
    P1hmLocT (p1huLiftU hle hE h1 h (haut := a₁) k₁) (p1hsLift (haut := a₂) K hR₀ k₂) :=
  fun q q' hi => p1hu_Tsm (hle := hle) (hE := hE) (h1 := h1) hEc h hR K hR₀ q q' hi

include hEc hδ hW hR hR' in
/-- **The local transition property of two twisted charts at triple points in one category.** -/
theorem p1hu_TT_trans (k₂ : p1hgOb C hle hE isCutoff_stdCutoff h' ⊆ ⋃ i, Ob₁ i) :
    T4gLocalTrans Ob₁ a₁ (p1huLiftU hle hE h1 h (haut := a₁) k₁)
      (p1huLiftU hle hE h1 h' (haut := a₁) k₂) :=
  p1hm_localTrans_iff.2 (p1hu_TT_locT hEc hδ hW h h' hR hR' k₁ k₂)

include hEc hR in
/-- **The local transition property of a twisted chart at a triple point and a smooth chart in one
category.** -/
theorem p1hu_Tsm_trans (K : P1hsCen) {R : ℝ} (hR₀ : 0 < R)
    (k₂ : p1hsOb K R (C.δ 0) ⊆ ⋃ i, Ob₁ i) :
    T4gLocalTrans Ob₁ a₁ (p1huLiftU hle hE h1 h (haut := a₁) k₁)
      (p1hsLift (haut := a₁) K hR₀ k₂) :=
  p1hm_localTrans_iff.2 (p1hu_Tsm_locT hEc h hR k₁ K hR₀ k₂)

section OneNode

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {hD : P1NDense hA C.δ C.h0 C.hmono} {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < C.δ 0}
  {DN : P1hfDat} (h1N : ∀ j, A.s0 j = 1) (hN : P1hfOK hA C.δ C.h0 C.hmono hD DN)
  (hRN : P1hkRad hA C.δ C.h0 C.hmono hD DN.r)

include hEc hR hRN in
/-- `p1hu_NT` for the uniformizers on two larger full subcategories. -/
theorem p1hu_NT_locT
    (k₂ : p1hfOb hA C.δ C.h0 C.hmono hD hG hσ hδ0 isCutoff_stdCutoff hN ⊆ ⋃ i, Ob₂ i) :
    P1hmLocT (p1hkLift (haut := a₂) hN h1N k₂) (p1huLiftU hle hE h1 h (haut := a₁) k₁) :=
  fun q q' hi => p1hu_NT (hle := hle) (hE := hE) (h1 := h1) (hG := hG) (hσ := hσ) (hδ0 := hδ0)
    hEc h hR h1N hN hRN q q' hi

include hEc hR hRN in
/-- **The local transition property of a twisted one-node chart and a twisted chart at a triple
point in one category.** -/
theorem p1hu_NT_trans
    (k₂ : p1hfOb hA C.δ C.h0 C.hmono hD hG hσ hδ0 isCutoff_stdCutoff hN ⊆ ⋃ i, Ob₁ i) :
    T4gLocalTrans Ob₁ a₁ (p1hkLift (haut := a₁) hN h1N k₂)
      (p1huLiftU hle hE h1 h (haut := a₁) k₁) :=
  p1hm_localTrans_iff.2 (p1hu_NT_locT hEc h hR k₁ h1N hN hRN k₂)

end OneNode

end Cat

end Loc

end GWMemoir
