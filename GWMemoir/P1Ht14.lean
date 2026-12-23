import GWMemoir.P1Ht13
import GWMemoir.P1Hp2

/-!
# The fibres of the bundle over a twisted nodal chart as spaces of forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (pp. 7–8) and
Theorem 1.10 (p. 8), for the bundle data `p1htBd` of `GWMemoir.P1Ht11`.

* `p1ht_hpRep_iff`: "a vector of the fibre `K_x` represents `ξ`" is the relation of `p1htAt`;
* **`p1htBd_class`**: this relation is a linear bijection of `K_x` onto the space of the
  `(0,1)`-forms of class `(2, δ₀)` along the map of the object over `x`;
* **`p1ht_exists_bundle`**: at every twisted centre with the areas of the class `[ℙ¹]` there is a
  chart with bundle data satisfying all conditions `P1hmBd.Ok 6` whose fibres are these spaces.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- Transport of the fibre along a linear bijection. -/
lemma p1ht_bij_equiv {L M : Type*} [AddCommGroup L] [Module ℝ L] [AddCommGroup M] [Module ℝ M]
    {V : Type} [AddCommGroup V] [Module ℝ V] {K : V → Prop} {Rep : L → V → Prop}
    (h : P1WiBij K Rep) (e : M ≃ₗ[ℝ] L) : P1WiBij K fun v => Rep (e v) where
  cadd := h.cadd
  csmul := h.csmul
  exi v := h.exi (e v)
  sur ζ hζ := by
    obtain ⟨v, hv⟩ := h.sur ζ hζ
    exact ⟨e.symm v, by rwa [e.apply_symm_apply]⟩
  inj := h.inj
  add h1 h2 h3 h4 := by rw [map_add]; exact h.add h1 h2 h3 h4
  smul r _ _ h1 h2 := by rw [map_smul]; exact h.smul r h1 h2

section Chart

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {D : P1hfDat}
  (F : P1htFit (A := A) δ D.r) (hO : P1hfOK hA δ h0 hmono hD D) (h1 : ∀ j, A.s0 j = 1)

variable {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (hsub : p1hfOb hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff hO ⊆ ⋃ i, Ob i)

local notation "BB" => p1htBd (haut := haut) F hO h1 hsub

/-- The representation of forms by the vectors of the fibre `K_x`. -/
theorem p1ht_hpRep_iff (x : (BB).toB.O) (v : (BB).toB.p ⁻¹' {x})
    (ξ : Form E2 ((BB).toB.ob x).dom) :
    P1hpRep (BB).toB x v ξ ↔ (p1htAt F hO (ULift.down x)).Rep ((BB).D.fiber x v) ξ := by
  obtain ⟨k, rfl⟩ := v
  exact p1hpRep_iff (p1ht_good F hO h1 hsub) k ξ

/-- **The fibre of the bundle over `x` is the space of the `(0,1)`-forms of class `(2, δ₀)`** along
the map of the object over `x`. -/
theorem p1htBd_class (x : (BB).toB.O) :
    letI := (BB).D.addK x
    letI := (BB).D.modK x
    P1WiAt ((BB).toB.ob x).dom ((BB).toB.ob x).u (δ 0) (P1hpRep (BB).toB x) := by
  let := (BB).D.addK x
  let := (BB).D.modK x
  exact P1WiAt.congr (p1ht_bij_equiv (p1ht_at_class F hO (ULift.down x))
    ((BB).D.fiber x).toLinearEquiv) fun v ζ => (p1ht_hpRep_iff F hO h1 hsub x v ζ).symm

end Chart

/-- **The bundle over a chart at every twisted centre of the class `[ℙ¹]`**: all conditions
`P1hmBd.Ok` with index `6`, with fibres the spaces of the `(0,1)`-forms of class `(2, δ₀)`. -/
theorem p1ht_exists_bundle (T : P1hdTw twoSpheres) (lab : Fin 3)
    (hm : twoSpheres.area omS2 (p1hfV T) (Sum.inl (pt 0)) = p1soA)
    (hg : twoSpheres.area omS2 (p1hfV T) (Sum.inr (pt 0)) = 0) :
    ∃ (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) (hA : IsStdNeck A)
      (hG : GlueCharts A) (hσ : P1NSigDisc A) (h1 : ∀ j, A.s0 j = 1) (D : P1hfDat)
      (f : (p1NDom0 lab).Iso (p1NDom0 lab)) (hO : P1hfOK hA nodeWeights nodeWeights_spec.1.le
        nodeWeights_spec.2.1 (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1) D)
      (F : P1htFit (A := A) nodeWeights D.r)
      (haut : ∀ α ∈ ⋃ _ : Unit, p1hfOb hA _ _ _ _ hG hσ nodeWeights_spec.1 isCutoff_stdCutoff hO,
        ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α),
      let B := p1htBd (haut := haut) F hO h1 (subset_iUnion (fun _ : Unit =>
        p1hfOb hA _ _ _ _ hG hσ nodeWeights_spec.1 isCutoff_stdCutoff hO) ())
      D.lab = lab ∧ (∀ y : S22, p1hfV D.A y = p1hfV T (f.φ y)) ∧ B.Ok 6 ∧
      ∀ x : B.toB.O,
        letI := B.D.addK x
        letI := B.D.modK x
        P1WiAt (B.toB.ob x).dom (B.toB.ob x).u (nodeWeights 0) (P1hpRep B.toB x) := by
  obtain ⟨A, hA, hG, hσ, h1, D, f, hO, F, haut, hl, hV, h⟩ := p1ht_exists_ok T lab hm hg
  exact ⟨A, hA, hG, hσ, h1, D, f, hO, F, haut, hl, hV, h, fun x => p1htBd_class F hO h1 _ x⟩

end GWMemoir
