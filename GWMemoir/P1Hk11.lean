import GWMemoir.P1Hk10
import GWMemoir.P1Hm3

/-!
# The transitions between twisted one-node charts and smooth charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12 and
Theorem 3.13 (pp. 69–75), for genus `0`, three marked points and `Q = S²`; continued from
`GWMemoir.P1Hk10`.

* `P1hkRad r`: the bound of the radius, which does not depend on the twist, for the transitions;
  `P1hkRad.mono`, `p1hk_exists_rad`, and **`p1hk_exists_chart_at`**: every twisted centre of the
  areas `∫ ω` and `0` is, up to an automorphism of the domain, the centre of a chart with this
  condition; `p1hk_exists_ok`: a joint witness of all hypotheses;
* **`p1hk_locAt_of_chart`**: at a glued point a twisted one-node chart is locally comparable with
  every chart of any category which has at the other point a local chart into a smooth model;
* **`p1hk_NN`**, **`p1hk_Nsm`**: two twisted one-node charts, and a twisted one-node chart and a
  smooth chart, are locally comparable at all pairs of points with isomorphic objects;
* **`p1hk_NN_locT`**, **`p1hk_Nsm_locT`**, **`p1hk_NN_trans`**, **`p1hk_Nsm_trans`**: the same for
  the uniformizers on larger full subcategories, and as the local transition property in one
  category.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The radius -/

section Rad

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

/-- **The bound of the radius for the transitions**, a condition on the space of sections at the
untwisted centre: the reading at the node is small, the maps have an injective derivative at the
stabilization point, and take its value only there. -/
structure P1hkRad (r : ℝ) : Prop where
  neck : P1hkNeck hA δ h0 hmono hD r
  der : P1g18Rad hA δ h0 hmono hD r
  sig : P1NPSig hA δ h0 hmono hD r

variable {hA δ h0 hmono hD} in
lemma P1hkRad.mono {r r' : ℝ} (h : P1hkRad hA δ h0 hmono hD r) (hr : r' ≤ r) :
    P1hkRad hA δ h0 hmono hD r' := ⟨h.neck.mono hr, h.der.mono hr, h.sig.mono hr⟩

/-- **The bound holds for all small radii.** -/
theorem p1hk_exists_rad (h1 : ∀ j, A.s0 j = 1) : ∃ r > 0, P1hkRad hA δ h0 hmono hD r := by
  obtain ⟨r₁, h₁, k₁⟩ := p1hk5_exists_neck hA δ h0 hmono hD fun j => (h1 j).ge
  obtain ⟨r₂, h₂, k₂⟩ := p1g18_exists_rad hA δ h0 hmono hD h1
  obtain ⟨r₃, h₃, k₃⟩ := p1np_exists_sigRad hA δ h0 hmono hD fun j => by rw [h1 j]; norm_num
  exact ⟨min r₁ (min r₂ r₃), lt_min h₁ (lt_min h₂ h₃), k₁.mono (min_le_left _ _),
    k₂.mono ((min_le_right _ _).trans (min_le_left _ _)),
    k₃.mono ((min_le_right _ _).trans (min_le_right _ _))⟩

/-- **A chart with the bound of the radius at every twisted centre** of the areas `∫ ω` and `0`, up
to an automorphism of the nodal domain, with all three positions of the marked points. -/
theorem p1hk_exists_chart_at (h1 : ∀ j, A.s0 j = 1) (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi)
    (T : P1hdTw twoSpheres) (lab : Fin 3)
    (hm : twoSpheres.area omS2 (p1hfV T) (Sum.inl (pt 0)) = p1soA)
    (hg : twoSpheres.area omS2 (p1hfV T) (Sum.inr (pt 0)) = 0) {t : ℝ} (ht : 0 < t) :
    ∃ (D : P1hfDat) (f : (p1NDom0 lab).Iso (p1NDom0 lab)), P1hfOK hA δ h0 hmono hD D ∧
      P1hkRad hA δ h0 hmono hD D.r ∧ D.lab = lab ∧ D.r ≤ t ∧ D.s ≤ t ∧
      ∀ y : S22, p1hfV D.A y = p1hfV T (f.φ y) := by
  obtain ⟨r, hr, hR⟩ := p1hk_exists_rad hA δ h0 hmono hD h1
  obtain ⟨D, f, k1, k2, k3, k4, k5⟩ := p1hf_exists_chart_at hA δ h0 hmono hD (fun j => (h1 j).ge)
    hδ0 hδ T lab hm hg (lt_min hr ht)
  exact ⟨D, f, k1, hR.mono (k3.trans (min_le_left _ _)), k2, k3.trans (min_le_right _ _),
    k4.trans (min_le_right _ _), k5⟩

end Rad

/-- **A joint witness of the hypotheses of the transitions**, with every position of the marked
points. -/
theorem p1hk_exists_ok (lab : Fin 3) :
    ∃ (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) (hA : IsStdNeck A)
      (hG : GlueCharts A), P1NSigDisc A ∧ (∀ j, A.s0 j = 1) ∧ (∀ m, nodeWeights m < 2 * Real.pi) ∧
      P1ndtWt nodeWeights 1 Real.pi ∧ ∃ D : P1hfDat, D.lab = lab ∧
        P1hfOK hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1) D ∧
        P1hkRad hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
          (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1) D.r := by
  obtain ⟨A, hA, hG, hσ, h1, -⟩ := p1nf_exists_chart
  obtain ⟨D, -, hD, hR, hl, -⟩ := p1hk_exists_chart_at hA nodeWeights nodeWeights_spec.1.le
    nodeWeights_spec.2.1 (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1)
    h1 nodeWeights_spec.1 (nodeWeights_spec.2.2 0)
    (P1hdTw.of twoSpheres p1Std) lab p1hf_std_area.1 p1hf_std_area.2 one_pos
  exact ⟨A, hA, hG, hσ, h1, nodeWeights_spec.2.2, p1ndtWt_nodeWeights, D, hl, hD, hR⟩

/-! ## 2. The transitions -/

section Loc

variable {A B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {hB : IsStdNeck B} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hD : P1NDense hA δ h0 hmono} {hDB : P1NDense hB δ h0 hmono} {hG : GlueCharts A}
  {hGC : GlueCharts B} {hσ : P1NSigDisc A} {hσD : P1NSigDisc B} {hδ0 : 0 < δ 0}
  {hβ : IsCutoff stdCutoff} {D D' : P1hfDat}

section Glued

variable (h1 : ∀ j, A.s0 j = 1) (h : P1hfOK hA δ h0 hmono hD D)
  (hR : P1hkRad hA δ h0 hmono hD D.r)

include hR in
/-- **The comparison at a glued point.** At a point with `a ≠ 0` a twisted one-node chart is locally
comparable with every chart which has at the other point a local chart into the model at a smooth
centre. -/
theorem p1hk_locAt_of_chart {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (δ 0))}
    {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
    {Φ : (t4gCat Ob haut).Uniformizer} (q : (p1hfUnif hA δ h0 hmono hD hG hσ hδ0 hβ h h1).O)
    (hq : q.down.1.1 ≠ 0) (q' : Φ.O)
    (hi : Nonempty (StableMap.Iso ((p1hfUnif hA δ h0 hmono hD hG hσ hδ0 hβ h h1).obj q).1
      (Φ.obj q').1)) (hc : ∃ C, P1gcChartAt C Φ q') :
    P1zfLocAt (p1hfUnif hA δ h0 hmono hD hG hσ hδ0 hβ h h1).P
      (fun q => ((p1hfUnif hA δ h0 hmono hD hG hσ hδ0 hβ h h1).obj q).1) Φ.P
      (fun q => (Φ.obj q).1) q q' := by
  have k₁ : p1hfOb hA δ h0 hmono hD hG hσ hδ0 hβ h ⊆
      ⋃ _ : Unit, p1hfOb hA δ h0 hmono hD hG hσ hδ0 hβ h := subset_iUnion (fun _ : Unit => _) ()
  have a₁ : ∀ α ∈ ⋃ _ : Unit, p1hfOb hA δ h0 hmono hD hG hσ hδ0 hβ h,
      ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α := fun α hα =>
    p1hf_haut hA δ h0 hmono hD hG hσ hδ0 hβ h α (iUnion_const (ι := Unit) (p1hfOb hA δ h0 hmono hD
      hG hσ hδ0 hβ h) ▸ hα)
  exact p1zf_locAt_of_charts (Φ₁ := p1hkLift (haut := a₁) h h1 k₁) (Φ₂ := Φ) hi
    (p1hk10_chartAt h h1 hR.der hR.sig k₁ q hq) hc

/-- An object at a point over `a = 0` is not isomorphic to a map without nodes. -/
lemma p1hk_ne_of_iso (x : p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D) {α : StableMap omS2 3 3 (δ 0)}
    (hα : α.dom.nodes = ∅) (f : (p1hfObj h x).Iso α) : x.1.1 ≠ 0 := fun hx => by
  have h2 := (p1hf_dom h x).1 hx
  have h3 := f.φ.nodes
  rw [hα] at h3
  rw [image_eq_empty.1 h3, ncard_empty] at h2
  exact absurd h2 (by norm_num)

include hR in
/-- **A twisted one-node chart and a smooth chart are locally comparable**, for all smooth centres,
weights and radii. -/
theorem p1hk_Nsm (K : P1hsCen) {R : ℝ} (hR' : 0 < R) :
    P1zfLoc (p1hfUnif hA δ h0 hmono hD hG hσ hδ0 hβ h h1).P
      (fun q => ((p1hfUnif hA δ h0 hmono hD hG hσ hδ0 hβ h h1).obj q).1)
      (p1hsUnif K hR' (δ 0)).P (fun q => ((p1hsUnif K hR' (δ 0)).obj q).1) := fun q q' hi => by
  have k₂ : p1hsOb K R (δ 0) ⊆ ⋃ _ : Unit, p1hsOb K R (δ 0) := subset_iUnion (fun _ : Unit => _) ()
  have a₂ : ∀ α ∈ ⋃ _ : Unit, p1hsOb K R (δ 0), ∀ g : StableMap.Iso α α,
      g = StableMap.Iso.refl α := fun α hα =>
    p1hs_haut K R (δ 0) α (iUnion_const (ι := Unit) (p1hsOb K R (δ 0)) ▸ hα)
  exact p1hk_locAt_of_chart h1 h hR (Φ := p1hsLift (haut := a₂) K hR' k₂) q
    (p1hk_ne_of_iso h q.down rfl hi.some) q' hi ⟨_, p1hs_chartAt K hR' k₂ q'⟩

end Glued

variable (h1 : ∀ j, A.s0 j = 1) (h1' : ∀ j, B.s0 j = 1) (hδ : ∀ m, δ m < 2 * Real.pi) {κw Dw : ℝ}
  (hW : P1ndtWt δ κw Dw) (h : P1hfOK hA δ h0 hmono hD D) (h' : P1hfOK hB δ h0 hmono hDB D')
  (hR : P1hkRad hA δ h0 hmono hD D.r) (hR' : P1hkRad hB δ h0 hmono hDB D'.r)

include hδ hW hR hR' in
/-- **Two twisted one-node charts are locally comparable** at all pairs of points with isomorphic
objects, for all twists, all positions of the marked points and all atlases. -/
theorem p1hk_NN :
    P1zfLoc (p1hfUnif hA δ h0 hmono hD hG hσ hδ0 hβ h h1).P
      (fun q => ((p1hfUnif hA δ h0 hmono hD hG hσ hδ0 hβ h h1).obj q).1)
      (p1hfUnif hB δ h0 hmono hDB hGC hσD hδ0 hβ h' h1').P
      (fun q => ((p1hfUnif hB δ h0 hmono hDB hGC hσD hδ0 hβ h' h1').obj q).1) := fun q q' hi => by
  by_cases hq : q.down.1.1 = 0
  · exact p1hk5_locAt h1 h1' hδ hW h h' hR.neck hR'.neck q q' hq hi
  · have hq' : q'.down.1.1 ≠ 0 := fun e =>
      hq (p1hk5_iso_zero h' h q'.down q.down e (hi.map fun f => f.symm)).1
    have k₂ : p1hfOb hB δ h0 hmono hDB hGC hσD hδ0 hβ h' ⊆
        ⋃ _ : Unit, p1hfOb hB δ h0 hmono hDB hGC hσD hδ0 hβ h' :=
      subset_iUnion (fun _ : Unit => _) ()
    have a₂ : ∀ α ∈ ⋃ _ : Unit, p1hfOb hB δ h0 hmono hDB hGC hσD hδ0 hβ h',
        ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α := fun α hα =>
      p1hf_haut hB δ h0 hmono hDB hGC hσD hδ0 hβ h' α (iUnion_const (ι := Unit) (p1hfOb hB δ h0
        hmono hDB hGC hσD hδ0 hβ h') ▸ hα)
    exact p1hk_locAt_of_chart h1 h hR (Φ := p1hkLift (haut := a₂) h' h1' k₂) q hq q' hi
      (p1hk10_chartAt h' h1' hR'.der hR'.sig k₂ q' hq')

/-! ## 3. The transitions on larger categories -/

section Cat

variable {ι₁ ι₂ : Type} {Ob₁ : ι₁ → Set (StableMap omS2 3 3 (δ 0))}
  {Ob₂ : ι₂ → Set (StableMap omS2 3 3 (δ 0))}
  {a₁ : ∀ α ∈ ⋃ i, Ob₁ i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {a₂ : ∀ α ∈ ⋃ i, Ob₂ i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (k₁ : p1hfOb hA δ h0 hmono hD hG hσ hδ0 hβ h ⊆ ⋃ i, Ob₁ i)

include hδ hW hR hR' in
/-- `p1hk_NN` for the uniformizers on two larger full subcategories. -/
theorem p1hk_NN_locT (k₂ : p1hfOb hB δ h0 hmono hDB hGC hσD hδ0 hβ h' ⊆ ⋃ i, Ob₂ i) :
    P1hmLocT (p1hkLift (haut := a₁) h h1 k₁) (p1hkLift (haut := a₂) h' h1' k₂) := fun q q' hi =>
  p1hk_NN (hG := hG) (hGC := hGC) (hσ := hσ) (hσD := hσD) (hδ0 := hδ0) (hβ := hβ) h1 h1' hδ hW h h'
    hR hR' q q' hi

include hR in
/-- `p1hk_Nsm` for the uniformizers on two larger full subcategories. -/
theorem p1hk_Nsm_locT (K : P1hsCen) {R : ℝ} (hR₀ : 0 < R) (k₂ : p1hsOb K R (δ 0) ⊆ ⋃ i, Ob₂ i) :
    P1hmLocT (p1hkLift (haut := a₁) h h1 k₁) (p1hsLift (haut := a₂) K hR₀ k₂) := fun q q' hi =>
  p1hk_Nsm (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) h1 h hR K hR₀ q q' hi

include hδ hW hR hR' in
/-- **The local transition property of two twisted one-node charts in one category.** -/
theorem p1hk_NN_trans (k₂ : p1hfOb hB δ h0 hmono hDB hGC hσD hδ0 hβ h' ⊆ ⋃ i, Ob₁ i) :
    T4gLocalTrans Ob₁ a₁ (p1hkLift (haut := a₁) h h1 k₁) (p1hkLift (haut := a₁) h' h1' k₂) :=
  p1hm_localTrans_iff.2 (p1hk_NN_locT h1 h1' hδ hW h h' hR hR' k₁ k₂)

include hR in
/-- **The local transition property of a twisted one-node chart and a smooth chart in one
category.** -/
theorem p1hk_Nsm_trans (K : P1hsCen) {R : ℝ} (hR₀ : 0 < R)
    (k₂ : p1hsOb K R (δ 0) ⊆ ⋃ i, Ob₁ i) :
    T4gLocalTrans Ob₁ a₁ (p1hkLift (haut := a₁) h h1 k₁) (p1hsLift (haut := a₁) K hR₀ k₂) :=
  p1hm_localTrans_iff.2 (p1hk_Nsm_locT h1 h hR k₁ K hR₀ k₂)

end Cat

end Loc

end GWMemoir
