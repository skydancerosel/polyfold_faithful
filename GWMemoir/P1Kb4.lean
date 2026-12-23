import GWMemoir.P1Kb3
import GWMemoir.P1Hs9

/-!
# Bundle transitions of the twisted charts at triple points, at the objects without nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.55 and
Proposition 3.39 (p. 98).

* `p1kb_toB`: the bundle chart with forms of the twisted chart is `p1kaB`;
* **`p1kb_Tsm`**: the bundle over a twisted chart at a triple point and the bundle over a smooth
  chart are comparable at every pair of isomorphic objects, for all smooth centres and radii: the
  local strong bundle isomorphisms are the pull-back of `(0,1)`-forms;
* `p1kb_loc_of_sm`: two bundle charts are comparable at an object without nodes when both are
  comparable with the smooth charts;
* **`p1kb_TT_ne`**: two twisted charts at triple points at the objects without nodes;
* `p1kb_loc_T_of_sm`: a chart without common objects with nodes and a chart at a triple point.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle GWMemoir.Neck

noncomputable section

namespace GWMemoir

section T

variable {C : NTChart sphTree2 ntCentre2} (hle : P1NBLe C) (hE : P1TripObjE0 C)
  (hEc : P1TripEc C) (h1 : ∀ j, (ntA2 C).s0 j = 1) {D : P1hgDat} (F : P1hyFit C D)
  (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D) (hrr : P1kbRad C D.r)
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  (haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α)
  (hs : p1hgOb C hle hE isCutoff_stdCutoff h ⊆ ⋃ i, Ob i)

local notation "OT" => p1hgO C isCutoff_stdCutoff D

/-- **The bundle chart with forms of the twisted chart**, over the retract. -/
abbrev p1kbT : P1zbB (C.δ 0) :=
  p1kaB (p1hg_isScRetract C isCutoff_stdCutoff D) (p1hgO0 C isCutoff_stdCutoff D) (p1hyDB F)
    (fun y : ULift.{1} (OT) => p1hyOb hle hE h y.down) (fun y => (p1hyAt F hle hE h y.down).Rep)

theorem p1kb_toB : (p1hyBd F hle hE h1 h haut hs).toB = p1kbT hle hE F h := rfl

include h1 haut hs in
theorem p1kbT_good : (p1kbT hle hE F h).Good := p1hyBd_good F hle hE h1 h haut hs

include hEc h1 hrr in
/-- The base part of the comparison with a smooth chart. -/
theorem p1kb_Tsm_base (K : P1hsCen) {R : ℝ} (hR : 0 < R) :
    P1zfLoc (saUPolyR (p1hg_isScRetract C isCutoff_stdCutoff D) (p1hgO0 C isCutoff_stdCutoff D))
      (fun y : ULift.{1} (OT) => p1hyOb hle hE h y.down) (p1ggcPoly K.C.W hR)
      (p1hsMap K R (C.δ 0)) :=
  p1hu_Tsm (hle := hle) (hE := hE) (h1 := h1) hEc h hrr.rad K hR

include hEc h1 hrr haut hs in
/-- The comparison with a smooth chart, for the bundle over the retract. -/
theorem p1kbT_sm (K : P1hsCen) {R : ℝ} (hR : 0 < R) :
    P1zbLoc (p1kbT hle hE F h) (p1hsB K hR (C.δ 0)) := by
  intro q q' hi
  have hg := p1kbT_good hle hE h1 F h haut hs
  obtain ⟨V, τ, g, hVo, hqV, hqq, hiso, hd⟩ := p1kb_Tsm_base hle hE hEc h1 h hrr K hR q q' hi
  have ha0 : q.down.1.1.2 p1nbJ ≠ 0 := p1hu_ne_of_iso h q.down rfl hi.some
  have hrep : ∀ y ∈ V, p1ggcRep K.C R (p1hyOb hle hE h y.down) (τ y) := fun y hy => by
    obtain ⟨f⟩ := hiso y hy
    exact p1zb_crep_iso f (p1hs_rep _)
  have hv := p1kb_hvT hle hE hEc h1 F h hrr q ha0 hR hqV hd.isScSmoothOn hrep
  have ht : P1zbTo (p1kbT hle hE F h) K.C hR τ q :=
    p1kb_to_of_halves _ _ (p1hyDB F) hR hqV hd hrep (p1ka_ex hg)
      (fun y v w ζ hv hw => p1ka_uniq hg hv hw) hv
  exact p1zb_locAt_of_to (A := p1kbT hle hE F h) (B := p1hsB K hR (C.δ 0)) (hR := hR) (τB := id)
    hVo hqV hqq hd.isScSmoothOn.continuousOn hiso ht (p1hsB_to K hR (C.δ 0) q')

include hEc h1 hrr haut hs in
/-- **A twisted chart at a triple point and a smooth chart**: the bundles are comparable at every
pair of isomorphic objects, for all smooth centres and radii. -/
theorem p1kb_Tsm (K : P1hsCen) {R : ℝ} (hR : 0 < R) :
    P1zbLoc (p1hyBd F hle hE h1 h haut hs).toB (p1hsB K hR (C.δ 0)) := by
  rw [p1kb_toB]
  exact p1kbT_sm hle hE hEc h1 F h hrr haut hs K hR

end T

/-- **Two bundle charts at an object without nodes** are comparable when both are comparable with
the smooth charts. -/
theorem p1kb_loc_of_sm {δ : ℕ → ℝ} (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {A B : P1zbB (δ 0)}
    (hA : ∀ (K : P1hsCen) {R : ℝ} (hR : 0 < R), P1zbLoc A (p1hsB K hR (δ 0)))
    (hB : ∀ (K : P1hsCen) {R : ℝ} (hR : 0 < R), P1zbLoc B (p1hsB K hR (δ 0)))
    {q : A.O} {q' : B.O} (hg : (A.ob q).dom.arithGenus = 0) (hn : (A.ob q).dom.nodes = ∅)
    (hcl : P1soClass (A.ob q).dom (A.ob q).u)
    (hi : Nonempty ((A.ob q).Iso (B.ob q'))) : P1zbLocAt A B q q' := by
  obtain ⟨K, R, hR, z, -, ⟨g⟩⟩ := p1hs_prop_3_10 (A.ob q) hg hn hcl δ h0 hmono
  obtain ⟨f⟩ := hi
  exact (hA K hR q z ⟨g⟩).trans (hB K hR q' z ⟨f.symm.trans g⟩).symm

section Two

variable {C : NTChart sphTree2 ntCentre2} (hle : P1NBLe C) (hE : P1TripObjE0 C)
  (hEc : P1TripEc C) (h1 : ∀ j, (ntA2 C).s0 j = 1) {D D' : P1hgDat}
  (F : P1hyFit C D) (F' : P1hyFit C D')
  (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D)
  (h' : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D')
  (hrr : P1kbRad C D.r) (hrr' : P1kbRad C D'.r)
  {ι ι' : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  {Ob' : ι' → Set (StableMap omS2 3 3 (C.δ 0))}
  (haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α)
  (haut' : ∀ α ∈ ⋃ i, Ob' i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α)
  (hs : p1hgOb C hle hE isCutoff_stdCutoff h ⊆ ⋃ i, Ob i)
  (hs' : p1hgOb C hle hE isCutoff_stdCutoff h' ⊆ ⋃ i, Ob' i)

/-- The objects over `a ≠ 0` have no nodes. -/
lemma p1kb_nodes (x : p1hgO C isCutoff_stdCutoff D) (ha0 : x.1.1.2 p1nbJ ≠ 0) :
    (p1hyOb hle hE h x).dom.nodes = ∅ := by
  rw [(p1hgObj_ne_dom_u h (p1hgParC hle hE x) ha0).1]; rfl

/-- The objects over `a = 0` have a node. -/
lemma p1kb_nodes0 (x : p1hgO C isCutoff_stdCutoff D) (ha0 : x.1.1.2 p1nbJ = 0) :
    (p1hyOb hle hE h x).dom.nodes ≠ ∅ := by
  rw [(p1hgObj_zero_dom_u h (p1hgParC hle hE x) ha0).1]
  exact (singleton_nonempty _).ne_empty

include hEc h1 hrr hrr' haut hs haut' hs' in
/-- **Two twisted charts at triple points, at the objects without nodes**: the bundles are locally
comparable. -/
theorem p1kb_TT_ne (q : (p1hyBd F hle hE h1 h haut hs).toB.O)
    (q' : (p1hyBd F' hle hE h1 h' haut' hs').toB.O) (hq : q.down.1.1.2 p1nbJ ≠ 0)
    (hi : Nonempty (((p1hyBd F hle hE h1 h haut hs).toB.ob q).Iso
      ((p1hyBd F' hle hE h1 h' haut' hs').toB.ob q'))) :
    P1zbLocAt (p1hyBd F hle hE h1 h haut hs).toB (p1hyBd F' hle hE h1 h' haut' hs').toB q q' :=
  p1kb_loc_of_sm C.h0 C.hmono (p1kb_Tsm hle hE hEc h1 F h hrr haut hs)
    (p1kb_Tsm hle hE hEc h1 F' h' hrr' haut' hs')
    (p1hgObj_genus h (p1hgParC hle hE q.down)) (p1kb_nodes hle hE h q.down hq)
    (p1hgObj_class h (p1hgParC hle hE q.down)) hi

include hEc h1 hrr haut hs in
/-- **A bundle chart whose objects with nodes are not isomorphic to those of the twisted chart** at
a triple point is comparable with this chart, when it is comparable with the smooth charts. -/
theorem p1kb_loc_T_of_sm {A : P1zbB (C.δ 0)}
    (hA : ∀ (K : P1hsCen) {R : ℝ} (hR : 0 < R), P1zbLoc A (p1hsB K hR (C.δ 0)))
    (hne : ∀ (q : A.O) (x : p1hgO C isCutoff_stdCutoff D), x.1.1.2 p1nbJ = 0 →
      IsEmpty ((A.ob q).Iso (p1hyOb hle hE h x))) :
    P1zbLoc A (p1hyBd F hle hE h1 h haut hs).toB := by
  intro q q' hi
  have hq' : q'.down.1.1.2 p1nbJ ≠ 0 := fun e => (hne q q'.down e).false hi.some
  exact (p1kb_loc_of_sm C.h0 C.hmono (p1kb_Tsm hle hE hEc h1 F h hrr haut hs) hA
    (p1hgObj_genus h (p1hgParC hle hE q'.down)) (p1kb_nodes hle hE h q'.down hq')
    (p1hgObj_class h (p1hgParC hle hE q'.down)) ⟨hi.some.symm⟩).symm

end Two

end GWMemoir
