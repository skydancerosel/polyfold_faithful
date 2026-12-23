import GWMemoir.P1Ka6
import GWMemoir.P1Kb4

/-!
# Bundle transitions of the twisted charts with one node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.55 and
Proposition 3.39 (p. 98).

* **`p1ka_Nsm`**: the bundle over a chart at a twisted nodal centre and the bundle over a smooth
  chart are comparable at every pair of isomorphic objects, for all smooth centres and radii; the
  local strong bundle isomorphisms are the pull-back of `(0,1)`-forms;
* `p1ka_NN_ne`: two charts at twisted nodal centres, at the objects without nodes;
* **`p1ka_NN`**: two charts at twisted nodal centres, at every pair of isomorphic objects;
* `p1ka_loc_N_of_sm`: a chart without common objects with nodes and a chart with one node;
* `p1ka_exists_all`: the hypotheses hold together, with one atlas and one tree chart for all
  centres.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle
open GWMemoir.Neck (stdCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

section N

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {D : P1hfDat}
  (F : P1htFit (A := A) δ D.r) (h1 : ∀ j, A.s0 j = 1) (hO : P1hfOK hA δ h0 hmono hD D)
  (hR : P1kaRd hA δ h0 hmono hD D.r)

local notation "OO" => p1hfO hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff D

include F in
omit hR hO h1 in
/-- The weights of a fitting chart are below `2π`. -/
lemma p1ka7_wt : ∀ m, δ m < 2 * Real.pi := fun m => by
  rw [F.hδe]; exact F.C.hδ m

variable (hG hσ hδ0) in
/-- **The bundle chart with forms** over the retract of the chart. -/
abbrev p1ka7B : P1zbB (δ 0) :=
  p1kaB (p1hf_isScRetract hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff D)
    (p1hfO0 hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff D) (p1htDB hG hσ hδ0 F)
    (fun y : ULift.{1} OO => p1hfObj hO y.down) (fun y v ζ => (p1htAt F hO y.down).Rep v ζ)

include h1 in
omit hR in
lemma p1ka7_good : (p1ka7B hG hσ hδ0 F hO).Good :=
  p1ht_good (haut := fun α hα => p1hf_haut hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff hO α
    (iUnion_const (ι := Unit) (p1hfOb hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff hO) ▸ hα))
    F hO h1
    (subset_iUnion (fun _ : Unit => p1hfOb hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff hO) ())

include h1 hR in
/-- The comparison with a smooth chart, for the bundle over the retract. -/
theorem p1ka7_sm (K : P1hsCen) {R : ℝ} (hR' : 0 < R) :
    P1zbLoc (p1ka7B hG hσ hδ0 F hO) (p1hsB K hR' (δ 0)) := by
  intro q q' hi
  have hg := p1ka7_good (hG := hG) (hσ := hσ) (hδ0 := hδ0) F h1 hO
  obtain ⟨V, τ, g, hVo, hqV, hqq, hiso, hd⟩ := p1hk_Nsm (hG := hG) (hσ := hσ) (hδ0 := hδ0)
    (hβ := isCutoff_stdCutoff) h1 hO hR.tr K hR' q q' hi
  have ha0 : (ULift.down q : OO).1.1 ≠ 0 := p1hk_ne_of_iso hO q.down rfl hi.some
  have hrep : ∀ y ∈ V, p1ggcRep K.C R (p1hfObj hO (ULift.down y : OO)) (τ y) := fun y hy => by
    obtain ⟨f⟩ := hiso y hy
    exact p1zb_crep_iso f (p1hs_rep _)
  have hv := p1ka6_hvN hG hσ hδ0 (p1ka7_wt F) h1 F hO hR q ha0 hR' hqV hd.isScSmoothOn hrep
  have ht : P1zbTo (p1ka7B hG hσ hδ0 F hO) K.C hR' τ q :=
    p1kb_to_of_halves _ _ (p1htDB hG hσ hδ0 F) hR' hqV hd hrep (p1ka_ex hg)
      (fun y v w ζ hv hw => p1ka_uniq hg hv hw) hv
  exact p1zb_locAt_of_to (A := p1ka7B hG hσ hδ0 F hO) (B := p1hsB K hR' (δ 0)) (hR := hR')
    (τB := id)    hVo hqV hqq hd.isScSmoothOn.continuousOn hiso ht (p1hsB_to K hR' (δ 0) q')

variable {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (hsub : p1hfOb hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff hO ⊆ ⋃ i, Ob i)

include hR in
/-- **A chart at a twisted nodal centre and a smooth chart**: the bundles with their forms are
comparable at every pair of isomorphic objects, for all smooth centres and radii. -/
theorem p1ka_Nsm (K : P1hsCen) {R : ℝ} (hR' : 0 < R) :
    P1zbLoc (p1htBd (haut := haut) F hO h1 hsub).toB (p1hsB K hR' (δ 0)) := by
  rw [p1ka4_toB]
  exact p1ka7_sm F h1 hO hR K hR'

end N

/-! ## 2. Two charts -/

section Two

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {D D' : P1hfDat}
  (F : P1htFit (A := A) δ D.r) (F' : P1htFit (A := A) δ D'.r) (h1 : ∀ j, A.s0 j = 1)
  (hO : P1hfOK hA δ h0 hmono hD D) (hO' : P1hfOK hA δ h0 hmono hD D')
  (hR : P1kaRd hA δ h0 hmono hD D.r) (hR' : P1kaRd hA δ h0 hmono hD D'.r)
  {ι ι' : Type} {Ob : ι → Set (StableMap omS2 3 3 (δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (hsub : p1hfOb hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff hO ⊆ ⋃ i, Ob i)
  {Ob' : ι' → Set (StableMap omS2 3 3 (δ 0))}
  {haut' : ∀ α ∈ ⋃ i, Ob' i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (hsub' : p1hfOb hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff hO' ⊆ ⋃ i, Ob' i)

local notation "OO" => p1hfO hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff D

/-- The objects over `a ≠ 0` have no nodes. -/
lemma p1ka7_nodes (x : OO) (ha0 : x.1.1 ≠ 0) : (p1hfObj hO x).dom.nodes = ∅ := by
  rw [(p1hfObj_ne_dom_u hO x ha0).1]; rfl

include hR hR' in
/-- **Two charts at twisted nodal centres, at the objects without nodes**: the bundles are locally
comparable. -/
theorem p1ka_NN_ne (q : (p1htBd (haut := haut) F hO h1 hsub).toB.O)
    (q' : (p1htBd (haut := haut') F' hO' h1 hsub').toB.O) (hq : (ULift.down q : OO).1.1 ≠ 0)
    (hi : Nonempty (((p1htBd (haut := haut) F hO h1 hsub).toB.ob q).Iso
      ((p1htBd (haut := haut') F' hO' h1 hsub').toB.ob q'))) :
    P1zbLocAt (p1htBd (haut := haut) F hO h1 hsub).toB
      (p1htBd (haut := haut') F' hO' h1 hsub').toB q q' :=
  p1kb_loc_of_sm h0 hmono (p1ka_Nsm F h1 hO hR hsub) (p1ka_Nsm F' h1 hO' hR' hsub')
    (p1hfObj_genus hO _) (p1ka7_nodes hO _ hq) (p1hfObj_class hO _) hi

include hR hR' in
/-- **Two charts at twisted nodal centres**: the bundles with their forms are comparable at every
pair of isomorphic objects, for all twists and all positions of the marked points. -/
theorem p1ka_NN (hC : F'.C = F.C) {κw Dw : ℝ} (hW : P1ndtWt δ κw Dw) :
    P1zbLoc (p1htBd (haut := haut) F hO h1 hsub).toB
      (p1htBd (haut := haut') F' hO' h1 hsub').toB := fun q q' hi => by
  by_cases hq : (ULift.down q : OO).1.1 = 0
  · exact p1ka4_locAt F F' hC h1 (p1ka7_wt F) hW hO hO' hR.tr.neck hR'.tr.neck hR.fib hR'.fib hsub
      hsub' q q' hq hi
  · exact p1ka_NN_ne F F' h1 hO hO' hR hR' hsub hsub' q q' hq hi

include hR in
/-- **A bundle chart whose objects with nodes are not isomorphic to those of the chart** at a
twisted nodal centre is comparable with this chart, when it is comparable with the smooth charts. -/
theorem p1ka_loc_N_of_sm {B : P1zbB (δ 0)}
    (hB : ∀ (K : P1hsCen) {R : ℝ} (hR : 0 < R), P1zbLoc B (p1hsB K hR (δ 0)))
    (hne : ∀ (q : B.O) (x : OO), x.1.1 = 0 → IsEmpty ((B.ob q).Iso (p1hfObj hO x))) :
    P1zbLoc B (p1htBd (haut := haut) F hO h1 hsub).toB := by
  intro q q' hi
  have hq' : (ULift.down q' : OO).1.1 ≠ 0 := fun e => (hne q _ e).false hi.some
  exact (p1kb_loc_of_sm h0 hmono (p1ka_Nsm F h1 hO hR hsub) hB
    (p1hfObj_genus hO _) (p1ka7_nodes hO _ hq') (p1hfObj_class hO _) ⟨hi.some.symm⟩).symm

end Two

/-! ## 3. The hypotheses hold together -/

/-- **One atlas and one tree chart for all twisted nodal centres**: the conditions on the radii and
on the weights hold together at every centre with the areas of the class `[ℙ¹]`, with the same tree
chart. -/
theorem p1ka_exists_all :
    ∃ (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) (hA : IsStdNeck A)
      (hG : GlueCharts A) (C : NTChart sphTree2 ntCentre2), P1NSigDisc A ∧ (∀ j, A.s0 j = 1) ∧
      P1ndtWt nodeWeights 1 Real.pi ∧
      ∀ (T : P1hdTw twoSpheres) (lab : Fin 3),
        twoSpheres.area omS2 (p1hfV T) (Sum.inl (pt 0)) = p1soA →
        twoSpheres.area omS2 (p1hfV T) (Sum.inr (pt 0)) = 0 →
        ∃ (D : P1hfDat) (f : (p1NDom0 lab).Iso (p1NDom0 lab))
          (F : P1htFit (A := A) nodeWeights D.r),
          D.lab = lab ∧ F.C = C ∧
          P1hfOK hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
            (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1) D ∧
          P1kaRd hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
            (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1) D.r ∧
          ∀ y : S22, p1hfV D.A y = p1hfV T (f.φ y) := by
  obtain ⟨C, h1, h1', -, hL, hδ, hE, -, hmain⟩ := p1gb10_chart
  have hA := p1nb_isStdNeck C
  have hG := p1nb_glueCharts C
  obtain ⟨r₁, hr₁, k₁⟩ := p1ka_exists_rd hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
    (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1) hG h1'
  refine ⟨ntA2 C, hA, hG, C, p1nb_sigDisc C, h1', p1ndtWt_nodeWeights, fun T lab hm hg => ?_⟩
  obtain ⟨D, f, hD, hl, hr, -, hV⟩ := p1hf_exists_chart_at hA nodeWeights nodeWeights_spec.1.le
    nodeWeights_spec.2.1 (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1)
    (fun j => (h1' j).ge) nodeWeights_spec.1 (nodeWeights_spec.2.2 0) T lab hm hg
    (t := min r₁ (min (ntIdxRad C ntNodeDiscs_centre2) (p1bzRad C hL h1)))
    (lt_min hr₁ (lt_min (ntIdxRad_pos C ntNodeDiscs_centre2) (p1bzRad_pos C hL h1)))
  have hr₂ := hr.trans (min_le_right _ _)
  let F : P1htFit (A := ntA2 C) nodeWeights D.r :=
    { C := C
      hAe := rfl
      hδe := hδ.symm
      hs0 := h1
      hL := hL
      hE := hE
      hrR := hr₂.trans (min_le_left _ _)
      hrz := hr₂.trans (min_le_right _ _)
      hmain := fun he => hmain he }
  exact ⟨D, f, F, hl, rfl, hD, k₁.mono (hr.trans (min_le_left _ _)), hV⟩

end GWMemoir
