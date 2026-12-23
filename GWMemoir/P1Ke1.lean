import GWMemoir.P1Hp9
import GWMemoir.P1Ht14
import GWMemoir.P1Hy5
import GWMemoir.P1Hz9

/-!
# The complex structure of the fibres over the twisted nodal charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.4 (p. 101) and
Theorem 1.11, for the bundle data `p1htBd`, `p1hyBd`, `p1hzBd` over the charts at twisted centres
with one node (types `N` and `T`) and on the chain of three spheres (type `C`).

The realisations of the fibres (`GWMemoir.P1Bz10At`) have an operator `J` which represents
`ξ ↦ ξ ∘ j` for every represented form `ξ`, and `J² = -1`.  Since `ξ ∘ j ∘ j ∘ j = -ξ ∘ j`, the
operator `-J = J³` represents `ξ ↦ -ξ ∘ j`, with no condition that the representation relation is
additive.

* **`p1ke_isJ_of_cx`**: the general statement, in terms of `GWMemoir.P1hpIsJ`;
* `p1keOp`: `-J` read through the coordinates of the fibre; `p1keOp_sq`;
* `p1keT_rep_iff`: the representation of forms by the vectors of the fibre, type `T`;
* **`p1keN_isJ`**, **`p1keT_isJ`**, **`p1keC_isJ`**: the structure exists at every point of the
  charts of the types `N`, `T`, `C`, the points with nodes included;
* `p1keN_J`, `p1keT_J`, `p1keC_J`: so it is `GWMemoir.p1hpJ`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The general statement -/

section Gen

variable {M L : Type*} [AddCommGroup M] [Module ℝ M] [TopologicalSpace M]
  [AddCommGroup L] [Module ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]

/-- The operator `-J` read through the coordinates `e` of the fibre. -/
def p1keOp (e : M ≃L[ℝ] L) (J : L →L[ℝ] L) : M →L[ℝ] M :=
  (e.symm : L →L[ℝ] M).comp ((-J).comp (e : M →L[ℝ] L))

lemma p1keOp_apply (e : M ≃L[ℝ] L) (J : L →L[ℝ] L) (v : M) :
    e (p1keOp e J v) = -J (e v) := e.apply_symm_apply _

/-- The operator has square `-1`. -/
theorem p1keOp_sq (e : M ≃L[ℝ] L) {J : L →L[ℝ] L} (hJ : ∀ v, J (J v) = -v) (v : M) :
    p1keOp e J (p1keOp e J v) = -v := by
  apply e.injective
  rw [p1keOp_apply, p1keOp_apply, map_neg, neg_neg, hJ, map_neg]

end Gen

/-- **The operator `-J` represents `ξ ↦ -ξ ∘ j`** when `J` represents `ξ ↦ ξ ∘ j` and `J² = -1`. -/
theorem p1ke_isJ_of_cx {d : ℝ} {A : P1zbB d} {x : A.O} {L : Type*} [AddCommGroup L] [Module ℝ L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] (e : (A.p ⁻¹' {x}) ≃L[ℝ] L) {J : L →L[ℝ] L}
    (hJ : ∀ v, J (J v) = -v) {Rep : L → Form E2 (A.ob x).dom → Prop}
    (hR : ∀ v ξ, P1hpRep A x v ξ ↔ Rep (e v) ξ)
    (cx : ∀ v ζ, Rep v ζ → Rep (J v) fun p => (ζ p).comp ((A.ob x).dom.j.J p)) :
    P1hpIsJ A x (p1keOp e J) := by
  intro v ξ h
  have h3 := cx _ _ (cx _ _ (cx _ _ ((hR v ξ).1 h)))
  rw [hJ, p1hp_j_cube ξ] at h3
  rw [hR, p1keOp_apply]
  exact h3

/-! ## 2. One ghost sphere with two marked points -/

section N

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {D : P1hfDat}
  (F : P1htFit (A := A) δ D.r) (hO : P1hfOK hA δ h0 hmono hD D) (h1 : ∀ j, A.s0 j = 1)

/-- The complex structure of the fibre has square `-1`. -/
theorem p1ke_htJ_sq (x : p1hfO hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff D) (v : P1htL F x) :
    p1htJ F x (p1htJ F x v) = -v :=
  p1bz9JL_sq (p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam F.C)) (p1bz9JC F.C 0)
    (fun _ w => p1bz9_rho F.C _ w) (fun w => p1bz9JF_sq _ w) x.1.1 v

variable {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (hsub : p1hfOb hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff hO ⊆ ⋃ i, Ob i)

local notation "BB" => p1htBd (haut := haut) F hO h1 hsub

/-- **The structure `ξ ↦ -ξ ∘ j` on the fibre over every point of a twisted chart of type `N`.** -/
theorem p1keN_isJ (x : (BB).toB.O) :
    P1hpIsJ (BB).toB x (p1keOp ((BB).D.fiber x) (p1htJ F (ULift.down x))) :=
  p1ke_isJ_of_cx (A := (BB).toB) (x := x) ((BB).D.fiber x) (p1ke_htJ_sq F (ULift.down x))
    (Rep := (p1htAt F hO (ULift.down x)).Rep) (p1ht_hpRep_iff F hO h1 hsub x)
    (p1htAt F hO (ULift.down x)).cx

theorem p1keN_J (x : (BB).toB.O) :
    p1hpJ (BB).toB x = p1keOp ((BB).D.fiber x) (p1htJ F (ULift.down x)) :=
  p1hpJ_eq (p1ht_good F hO h1 hsub) (p1keN_isJ F hO h1 hsub x)

end N

/-! ## 3. One ghost sphere with three marked points -/

section T

variable {C : NTChart sphTree2 ntCentre2} {D : P1hgDat} (F : P1hyFit C D)
  (hle : P1NBLe C) (hE : P1TripObjE0 C) (h1 : ∀ j, (ntA2 C).s0 j = 1)
  (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D)
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  (haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α)
  (hs : p1hgOb C hle hE isCutoff_stdCutoff h ⊆ ⋃ i, Ob i)

local notation "𝒜" => p1hyBd F hle hE h1 h haut hs

/-- The representation of forms by the vectors of the fibre `K_x`. -/
theorem p1keT_rep_iff (x : (𝒜).toB.O) (v : (𝒜).toB.p ⁻¹' {x})
    (ξ : Form E2 ((𝒜).toB.ob x).dom) :
    P1hpRep (𝒜).toB x v ξ ↔ (p1hyAt F hle hE h (ULift.down x)).Rep ((𝒜).D.fiber x v) ξ := by
  obtain ⟨k, rfl⟩ := v
  exact p1hpRep_iff (p1hyBd_good F hle hE h1 h haut hs) k ξ

/-- **The structure `ξ ↦ -ξ ∘ j` on the fibre over every point of a twisted chart of type `T`.** -/
theorem p1keT_isJ (x : (𝒜).toB.O) :
    P1hpIsJ (𝒜).toB x (p1keOp ((𝒜).D.fiber x) (p1hyJ C (ULift.down x).1.1)) :=
  p1ke_isJ_of_cx (A := (𝒜).toB) (x := x) ((𝒜).D.fiber x) (p1hyJ_sq (ULift.down x).1.1)
    (Rep := (p1hyAt F hle hE h (ULift.down x)).Rep) (p1keT_rep_iff F hle hE h1 h haut hs x)
    (p1hyAt F hle hE h (ULift.down x)).cx

theorem p1keT_J (x : (𝒜).toB.O) :
    p1hpJ (𝒜).toB x = p1keOp ((𝒜).D.fiber x) (p1hyJ C (ULift.down x).1.1) :=
  p1hpJ_eq (p1hyBd_good F hle hE h1 h haut hs) (p1keT_isJ F hle hE h1 h haut hs x)

end T

/-! ## 4. The chain of three spheres -/

section C

variable {C : NTChart chain3 ntCentre3} {D : P1hhDat} (F : P1hzFit C D.r) (h : P1hhOK C D)

/-- The complex structure of the fibre has square `-1`. -/
theorem p1ke_hzJ_sq (x : p1hhO C isCutoff_stdCutoff D) (v : p1hzL x) :
    p1hzJ x (p1hzJ x v) = -v :=
  p1bz9JL_sq (p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam C)) (p1bz9JC C 0)
    (fun _ w => p1bz9_rho C _ w) (fun w => p1bz9JF_sq _ w) x.1.1 v

variable {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  (haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α)
  (hs : p1hhOb C isCutoff_stdCutoff h ⊆ ⋃ i, Ob i)

local notation "𝒜" => p1hzBd F h haut hs

/-- **The structure `ξ ↦ -ξ ∘ j` on the fibre over every point of a twisted chart of type `C`.** -/
theorem p1keC_isJ (x : (𝒜).toB.O) :
    P1hpIsJ (𝒜).toB x (p1keOp ((𝒜).D.fiber x) (p1hzJ (ULift.down x))) :=
  p1ke_isJ_of_cx (A := (𝒜).toB) (x := x) ((𝒜).D.fiber x) (p1ke_hzJ_sq (ULift.down x))
    (Rep := (p1hzAt F h (ULift.down x)).Rep) (p1hz_hpRep_iff F h haut hs x)
    (p1hzAt F h (ULift.down x)).cx

theorem p1keC_J (x : (𝒜).toB.O) :
    p1hpJ (𝒜).toB x = p1keOp ((𝒜).D.fiber x) (p1hzJ (ULift.down x)) :=
  p1hpJ_eq (p1hzBd_good F h haut hs) (p1keC_isJ F h haut hs x)

end C

end GWMemoir
