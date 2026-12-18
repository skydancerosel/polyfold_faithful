import GWMemoir.P1GlGl3
import GWMemoir.S2DegSec

/-!
# Smooth models of `Z̄_{0,3}(ℙ¹, [ℙ¹])` at an arbitrary smooth centre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75), §3.1 (p. 66: the section spaces
`H^{3,δ₀}(S², u*TS²)` at a smooth map `u`), for genus `0`, three marked points and `Q = S²`.

The large Möbius models of `GWMemoir.P1GlGl2` represent only maps with three distinct values at
the marked points (`p1gg_not_smRep_of_ev_eq`).  The glued maps of a ghost-bubble chart carry two
marked points on the ghost sphere, where the map is the node value moved by the section; where
the section vanishes there the two values agree, and the glued point is represented in no Möbius
model.  The smooth parametrization near such a map is centred at a smooth map `u : S² → S²` which
need not be Möbius: `η ↦ (sphere3, ex(u, η))`, with `η` in the section space
`H^{3,δ₀}(S², u*TS²)` (`S2Deg.degSecSc`); the domain `sphere3` is determined by its three marked
points.

## The ball models

For an sc-Banach space `W` and `R > 0`: `p1ggcO W R = B_R ⊆ W₀` with the retract M-polyfold
`p1ggcPoly` (`saUPolyR`), and the change of radius `p1ggcTau` (**`p1ggcTau_isScDiffeoOn`**), as
`p1ssTau` for the Möbius models.

## The model at a smooth centre

`P1ggCentre`: a smooth map `u : S² → S²`, an atlas of `u` with discs in the charts, and the
weights.  The representation `p1ggcRep C R α z`, `z ∈ B_R ⊆ H^{3,δ₀}(S², u*TS²)`: `z` has a
continuous representative, and a domain isomorphism `φ : dom α ≅ sphere3` carries `α.u` to
`ex(u, η)` for every continuous representative `η` of `z`.

* **`p1ggc_rep_uniq`**, **`p1ggc_rep_iso`**: the two conditions of a model (the isomorphisms of
  `sphere3` are the identity, `ex(y, ·)` is injective, and the blocks of a section are unique,
  `secRep_unique`);
* `p1ggc_rep_tau`, **`p1ggc_locChart_radius`**: the change of radius;
* `P1gcChartAt C Ψ q`: `Ψ` has a local chart at `q` into the model at `C` of some radius;
* **`p1ggc_locAt_of_charts`**: two such local charts, of `Ψ₁` at `q` and `Ψ₂` at `τ q`, at the same
  centre, give the local form of `τ` at `q`;
* `p1ggc_rep_of_iso`: the representation is invariant under isomorphism.

## Witness

`p1ggcAt`: a centre at every smooth map `u` (an atlas exists); `p1ggcStd`: the centre `u = id`;
**`p1ggc_rep_id`**: a stable map `(sphere3, id)` (up to isomorphism) is represented at `0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

/-! ## 1. The ball models and the change of radius -/

section Ball

variable (W : ScBanach)

/-- The ball `‖x‖ < R` of `W₀`. -/
abbrev p1ggcB (R : ℝ) : Set (W 0) := ball 0 R

lemma p1ggc_isScRetract_ball (R : ℝ) : IsScRetract W univ (p1ggcB W R) :=
  (show IsRelOpenInQuadrant W univ (p1ggcB W R) from
    ⟨isPartialQuadrant_univ _, p1ggcB W R, isOpen_ball, (inter_univ _).symm⟩).isScRetract

/-- **The ball model** `B_R ⊆ W₀`. -/
abbrev p1ggcO (R : ℝ) : Type 1 := ULift.{1} (p1ggcB W R)

/-- **The M-polyfold of the ball model** (the retract `B_R` of `W`). -/
abbrev p1ggcPoly {R : ℝ} (hR : 0 < R) : MPolyfold (p1ggcO W R) :=
  saUPolyR (p1ggc_isScRetract_ball W R) ⟨0, mem_ball_self hR⟩

instance p1ggcO_paracompact (R : ℝ) : ParacompactSpace (p1ggcO W R) := inferInstance

/-- **`x ↦ x` from `{‖x‖ < R'} ⊆ B_R` to `B_{R'}`**, extended by `0` elsewhere. -/
def p1ggcTau {R : ℝ} (R' : ℝ) (hR' : 0 < R') (b : p1ggcO W R) : p1ggcO W R' := by
  classical
  exact ULift.up (if h : ‖b.down.1‖ < R' then ⟨b.down.1, mem_ball_zero_iff.2 h⟩
    else ⟨0, mem_ball_self hR'⟩)

/-- The domain `{‖x‖ < R'}` of the change of radius. -/
def p1ggcV (R R' : ℝ) : Set (p1ggcO W R) := {b | ‖b.down.1‖ < R'}

variable {W}

lemma p1ggcTau_val {R R' : ℝ} {hR' : 0 < R'} {b : p1ggcO W R} (hb : b ∈ p1ggcV W R R') :
    (p1ggcTau W R' hR' b).down.1 = b.down.1 := by
  simp only [p1ggcTau, dif_pos (show ‖b.down.1‖ < R' from hb)]

lemma p1ggc_lt {R : ℝ} (b : p1ggcO W R) : ‖b.down.1‖ < R := mem_ball_zero_iff.1 b.down.2

lemma isOpen_p1gcV (R R' : ℝ) : IsOpen (p1ggcV W R R') :=
  isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp continuous_uliftDown))
    continuous_const

lemma p1ggcTau_mapsTo {R R' : ℝ} (hR' : 0 < R') :
    MapsTo (p1ggcTau W R' hR') (p1ggcV W R R') (p1ggcV W R' R) := fun b hb => by
  change ‖(p1ggcTau W R' hR' b).down.1‖ < R
  rw [p1ggcTau_val hb]
  exact p1ggc_lt b

lemma p1ggcTau_tau {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') {b : p1ggcO W R}
    (hb : b ∈ p1ggcV W R R') : p1ggcTau W R hR (p1ggcTau W R' hR' b) = b := by
  have h1 := p1ggcTau_mapsTo hR' hb
  refine ULift.ext _ _ (Subtype.ext ?_)
  rw [p1ggcTau_val h1, p1ggcTau_val hb]

theorem p1ggcTau_isScSmoothOn {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') :
    (p1ggcPoly W hR).IsScSmoothOn (p1ggcPoly W hR') (p1ggcTau W R' hR') (p1ggcV W R R') :=
  saC_isScSmoothOn_retract _ _ _ _ (isOpen_p1gcV R R') (isScDomain_univ _)
    (isScSmooth_id (isScDomain_univ _)) (fun _ _ => trivial) fun _ hb => p1ggcTau_val hb

/-- **The change of radius is an sc-diffeomorphism** from `{‖x‖ < R'} ⊆ B_R` onto
`{‖x‖ < R} ⊆ B_{R'}`. -/
theorem p1ggcTau_isScDiffeoOn {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') :
    (p1ggcPoly W hR).IsScDiffeoOn (p1ggcPoly W hR') (p1ggcTau W R' hR') (p1ggcTau W R hR)
      (p1ggcV W R R') (p1ggcV W R' R) :=
  ⟨p1ggcTau_isScSmoothOn hR hR', p1ggcTau_isScSmoothOn hR' hR, p1ggcTau_mapsTo hR',
    p1ggcTau_mapsTo hR, fun _ hb => p1ggcTau_tau hR hR' hb, fun _ hb => p1ggcTau_tau hR' hR hb⟩

end Ball

/-! ## 2. The centre and the representation -/

/-- **A smooth centre**: a smooth map `u : S² → S²`, an atlas of `u` whose discs lie in the
charts of `S²`, and the weights. -/
structure P1ggCentre where
  u : sphere3.S → S2
  hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u
  A : SectionAtlas (E := E2) sphere3 u
  hA : DiscsInCharts A
  δ : ℕ → ℝ
  h0 : 0 ≤ δ 0
  hmono : StrictMono δ

namespace P1ggCentre

variable (C : P1ggCentre)

/-- **The section space at the centre**: `H^{3,δ₀}(S², u*TS²)`. -/
abbrev W : ScBanach := S2Deg.degSecSc C.hu C.hA C.δ C.h0 C.hmono

/-- The blocks of a point of the model. -/
abbrev blk {R : ℝ} (z : p1ggcO C.W R) : (blocks C.A C.δ C.h0 C.hmono) 0 := z.down.1.1

end P1ggCentre

section Rep

variable {d : ℝ} (C : P1ggCentre)

/-- **The representation at the centre `C`**: `z` has a continuous representative, and a domain
isomorphism `φ : dom α ≅ sphere3` carries `α.u` to `ex(u, η)` for every continuous
representative `η` of `z`. -/
def p1ggcRep (R : ℝ) (α : StableMap omS2 3 3 d) (z : p1ggcO C.W R) : Prop :=
  (∃ η : Section E2 sphere3, IsContSection C.u η ∧ IsRep η (C.blk z)) ∧
    ∃ φ : α.dom.Iso sphere3, ∀ η : Section E2 sphere3, IsContSection C.u η → IsRep η (C.blk z) →
      ∀ x, ncM_localAddition.ex ⟨C.u (φ.φ x), η (φ.φ x)⟩ = α.u x

variable {C}

/-- **Isomorphic stable maps are represented at the same point.** -/
theorem p1ggc_rep_uniq (R : ℝ) : P1ggRepUniq (p1ggcRep (d := d) C R) := by
  rintro α β z z' ⟨F⟩ ⟨⟨η, hc, hr⟩, φ, hφ⟩ ⟨⟨η', hc', hr'⟩, φ', hφ'⟩
  let f : sphere3.Iso sphere3 := φ.symm.trans (F.φ.trans φ')
  have hid := p1sm_sphere3_iso_apply f
  have hη : η = η' := funext fun y => by
    set x := φ.symm.φ y
    have hy : φ'.φ (F.φ.φ x) = y := hid y
    have h1 := hφ' η' hc' hr' (F.φ.φ x)
    have h2 := hφ η hc hr x
    rw [hy, F.comm] at h1
    rw [NodalSurface.Iso.apply_symm_apply] at h2
    exact (p1sm_ex_inj _ (h2.trans h1.symm))
  subst hη
  exact ULift.ext _ _ (Subtype.ext (Subtype.ext (secRep_unique hr hr')))

/-- **Two stable maps represented at the same point are isomorphic.** -/
theorem p1ggc_rep_iso (R : ℝ) : P1ggRepIso (p1ggcRep (d := d) C R) := by
  rintro α β z ⟨⟨η, hc, hr⟩, φ, hφ⟩ ⟨-, φ', hφ'⟩
  refine ⟨⟨φ.trans φ'.symm, fun x => ?_⟩⟩
  change β.u (φ'.symm.φ (φ.φ x)) = α.u x
  rw [← hφ' η hc hr, NodalSurface.Iso.apply_symm_apply, hφ η hc hr]

/-- **The representation is invariant under isomorphism.** -/
theorem p1ggc_rep_of_iso {R : ℝ} {α β : StableMap omS2 3 3 d} (F : StableMap.Iso α β)
    {z : p1ggcO C.W R} (h : p1ggcRep C R β z) : p1ggcRep C R α z := by
  obtain ⟨he, φ, hφ⟩ := h
  refine ⟨he, F.φ.trans φ, fun η hc hr x => ?_⟩
  change ncM_localAddition.ex ⟨C.u (φ.φ (F.φ.φ x)), η (φ.φ (F.φ.φ x))⟩ = _
  rw [hφ η hc hr, F.comm]

/-- **The representation and the change of radius.** -/
theorem p1ggc_rep_tau {R R' : ℝ} (hR' : 0 < R') {α : StableMap omS2 3 3 d} {z : p1ggcO C.W R}
    (hz : z ∈ p1ggcV C.W R R') (h : p1ggcRep C R α z) :
    p1ggcRep C R' α (p1ggcTau C.W R' hR' z) := by
  have e : C.blk (p1ggcTau C.W R' hR' z) = C.blk z := by
    change (p1ggcTau C.W R' hR' z).down.1.1 = z.down.1.1
    rw [p1ggcTau_val hz]
  obtain ⟨he, φ, hφ⟩ := h
  exact ⟨by rw [e]; exact he, φ, fun η hc hr => hφ η hc (e ▸ hr)⟩

end Rep

/-! ## 3. Local charts into the model at a centre -/

section Chart

variable {d : ℝ} {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (C : P1ggCentre)

/-- **`Ψ` has a local chart at `q` into the model at the centre `C`, of some radius.** -/
def P1gcChartAt (Φ : (t4gCat Ob haut).Uniformizer) (q : Φ.O) : Prop :=
  ∃ (R : ℝ) (hR : 0 < R), P1ggLocChart Φ (p1ggcPoly C.W hR) (p1ggcRep C R) q

variable {C}

/-- **The change of radius of a local chart.** -/
theorem p1ggc_locChart_radius {Φ : (t4gCat Ob haut).Uniformizer} {R R' : ℝ} (hR : 0 < R)
    (hR' : 0 < R') {q : Φ.O} (H : P1ggLocChart Φ (p1ggcPoly C.W hR) (p1ggcRep C R) q)
    (hq : ∀ W τ₀ g₀, q ∈ W → Φ.P.IsScDiffeoOn (p1ggcPoly C.W hR) τ₀ g₀ W (τ₀ '' W) →
      (∀ q' ∈ W, p1ggcRep C R (Φ.obj q').1 (τ₀ q')) → τ₀ q ∈ p1ggcV C.W R R') :
    P1ggLocChart Φ (p1ggcPoly C.W hR') (p1ggcRep C R') q := by
  obtain ⟨W, τ₀, g₀, hqW, hd, hr⟩ := H
  have hqV := hq W τ₀ g₀ hqW hd hr
  set W' := W ∩ τ₀ ⁻¹' p1ggcV C.W R R' with hW'
  have hW'o : IsOpen W' := hd.isScSmoothOn.continuousOn.isOpen_inter_preimage
    hd.isOpen_source (isOpen_p1gcV R R')
  have hd₁ := hd.restrict hW'o inter_subset_left
  set Y := τ₀ '' W ∩ g₀ ⁻¹' W' with hY
  have hYo : IsOpen Y :=
    hd.isScSmoothOn_inv.continuousOn.isOpen_inter_preimage hd.isOpen_target hW'o
  have hYsub : Y ⊆ p1ggcV C.W R R' := fun y hy => by
    obtain ⟨p, hp, rfl⟩ := hy.1
    have h1 := hy.2
    rw [mem_preimage, hd.left_inv p hp] at h1
    exact h1.2
  have hd₂ := (p1ggcTau_isScDiffeoOn (W := C.W) hR hR').restrict hYo hYsub
  have hc := hd₂.comp hd₁
  refine ⟨W', p1ggcTau C.W R' hR' ∘ τ₀, g₀ ∘ p1ggcTau C.W R hR, ⟨hqW, hqV⟩, ?_,
    fun q' hq' => p1ggc_rep_tau hR' hq'.2 (hr q' hq'.1)⟩
  rw [hc.image_eq]
  exact hc

/-- A local chart into the model of radius `R` is one into the model of every radius `R' ≥ R`. -/
theorem p1ggc_locChart_mono {Φ : (t4gCat Ob haut).Uniformizer} {R R' : ℝ} (hR : 0 < R)
    (hR' : 0 < R') (hRR : R ≤ R') {q : Φ.O}
    (H : P1ggLocChart Φ (p1ggcPoly C.W hR) (p1ggcRep C R) q) :
    P1ggLocChart Φ (p1ggcPoly C.W hR') (p1ggcRep C R') q :=
  p1ggc_locChart_radius hR hR' H fun _ τ₀ _ _ _ _ =>
    lt_of_lt_of_le (p1ggc_lt (τ₀ q)) hRR

/-- **Two local charts into the models at one centre give the local form of `τ`.** -/
theorem p1ggc_locAt_of_charts {Φ₁ Φ₂ : (t4gCat Ob haut).Uniformizer} [Nonempty Φ₂.O]
    [Subsingleton Φ₂.G] {q : Φ₁.O} (hq : q ∈ p1nstV Φ₁ Φ₂) (H₁ : P1gcChartAt C Φ₁ q)
    (H₂ : P1gcChartAt C Φ₂ (p1nstTau Φ₁ Φ₂ q)) :
    ∃ (W : Set Φ₁.O) (g : Φ₂.O → Φ₁.O), q ∈ W ∧ W ⊆ p1nstV Φ₁ Φ₂ ∧
      Φ₁.P.IsScDiffeoOn Φ₂.P (p1nstTau Φ₁ Φ₂) g W (p1nstTau Φ₁ Φ₂ '' W) := by
  obtain ⟨R₁, hR₁, c₁⟩ := H₁
  obtain ⟨R₂, hR₂, c₂⟩ := H₂
  have hR : 0 < max R₁ R₂ := lt_max_of_lt_left hR₁
  exact p1gg_locAt_of_charts (p1ggc_rep_uniq _) (p1ggc_rep_iso _) hq
    (p1ggc_locChart_mono hR₁ hR (le_max_left _ _) c₁)
    (p1ggc_locChart_mono hR₂ hR (le_max_right _ _) c₂)

end Chart

/-! ## 4. Witness: the centre `u = id` -/

section Witness

/-- **A centre at every smooth map**: `u` with an atlas of `u` whose discs lie in the charts
(`exists_sectionAtlas_discsInCharts`) and the weights `δ`. -/
def p1ggcAt {u : sphere3.S → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (δ : ℕ → ℝ)
    (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) : P1ggCentre where
  u := u
  hu := hu
  A := (exists_sectionAtlas_discsInCharts sphere3 u hu.continuous rfl).choose
  hA := (exists_sectionAtlas_discsInCharts sphere3 u hu.continuous rfl).choose_spec
  δ := δ
  h0 := h0
  hmono := hmono

/-- **The centre `u = id`.** -/
abbrev p1ggcStd (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) : P1ggCentre :=
  p1ggcAt contMDiff_ncMU δ h0 hmono

/-- **Witness for `p1ggcRep`**: a stable map whose domain is `sphere3` up to an isomorphism `φ`
with `α.u = φ` (for instance `(sphere3, id)`) is represented at `0` at the centre `u = id`: the
only continuous representative of `0` is `0` (`p1h0_rep_eq`), and `ex(y, 0) = y`. -/
theorem p1ggc_rep_id {d : ℝ} (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {R : ℝ}
    (hR : 0 < R) {α : StableMap omS2 3 3 d} (φ : α.dom.Iso sphere3) (hφ : ∀ x, φ.φ x = α.u x) :
    p1ggcRep (p1ggcStd δ h0 hmono) R α (ULift.up ⟨0, mem_ball_self hR⟩) := by
  have hb : (p1ggcStd δ h0 hmono).blk
      (ULift.up ⟨0, mem_ball_self hR⟩ : p1ggcO (p1ggcStd δ h0 hmono).W R) = 0 := rfl
  refine ⟨⟨0, isContSection_zero, by rw [hb]; exact isRep_zero⟩, φ, fun η hc hr x => ?_⟩
  rw [hb] at hr
  have e : η = 0 := p1h0_rep_eq δ h0 hmono hc hr isContSection_zero isRep_zero
  subst e
  exact (p1sm_ex_zero (φ.φ x)).trans (hφ x)

end Witness

end GWMemoir
