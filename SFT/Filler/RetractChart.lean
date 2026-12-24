import SFT.Orbit.PolyfoldTools

/-!
# Charts of an M-polyfold from a retraction in a sc-Banach space

A general criterion.  Let `C` be a partial quadrant of `E`, `Ω ⊆ E` open, `R` an sc-smooth map on `Ω` which is a retraction on `Ω ∩ C`,
`π : Ω ∩ C → Y` sc-smooth with `π ∘ R = π`, and `F : S → Ω ∩ C` an sc-smooth section of `π` on an open set `S ⊆ Y` with values in
the fixed points of `R`, such that `F (π x) = x` for the fixed points `x` with `π x ∈ S` (`RetractData`).  Then `F` is a chart of `Y`, with inverse `π` and with
the image `{x ∈ Ω ∩ C | π x ∈ S, R x = x}`: **`RetractData.chart`**, **`RetractData.isChart`**.

The converse direction is `MChart` itself; compare Fish–Hofer, *Polyfold and SFT Notes I*, Theorem 3.2.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open Polyfold Polyfold.MPolyfold

noncomputable section

namespace SFT.Filler

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : MPolyfold Y} {E : ScBanach}

lemma relOpen_inter {C Ω : Set (E 0)} (hC : IsPartialQuadrant E C) (hΩ : IsOpen Ω) : IsRelOpenInQuadrant E C (Ω ∩ C) :=
  ⟨hC, Ω, hΩ, rfl⟩

/-- **The data of a chart given by a retraction.** -/
structure RetractData (P : MPolyfold Y) (C Ω : Set (E 0)) (R : E 0 → E 0) (π : E 0 → Y) (S : Set Y) (F : Y → E 0) : Prop where
  quadrant : IsPartialQuadrant E C
  isOpen : IsOpen Ω
  nonempty : (Ω ∩ C).Nonempty
  smooth_R : IsScSmooth Ω R
  R_mem : ∀ x ∈ Ω ∩ C, R x ∈ C
  idem : ∀ x ∈ Ω ∩ C, R x ∈ Ω → R (R x) = R x
  smooth_π : ((relOpen_inter quadrant isOpen).toMPolyfold nonempty).IsScSmoothMap P fun x => π x
  π_R : ∀ x ∈ Ω ∩ C, R x ∈ Ω → π (R x) = π x
  smooth_F : P.IsScSmoothOn (scPolyfold E) F S
  F_mem : ∀ y ∈ S, F y ∈ Ω ∩ C ∧ R (F y) = F y ∧ π (F y) = y
  F_π : ∀ x ∈ Ω ∩ C, R x = x → π x ∈ S → F (π x) = x

namespace RetractData

variable {C Ω : Set (E 0)} {R : E 0 → E 0} {π : E 0 → Y} {S : Set Y} {F : Y → E 0} (h : RetractData P C Ω R π S F)

include h

/-- The data for a smaller domain of the chart. -/
theorem restrict {S' : Set Y} (hS' : IsOpen S') : RetractData P C Ω R π (S ∩ S') F :=
  { h with
    smooth_F := h.smooth_F.mono (h.smooth_F.isOpen.inter hS') inter_subset_left
    F_mem := fun y hy => h.F_mem y hy.1
    F_π := fun x hx hR hS => h.F_π x hx hR hS.1 }

lemma continuousOn_π : ContinuousOn π (Ω ∩ C) :=
  continuousOn_iff_continuous_domRestrict.2 (continuousOn_univ.1 h.smooth_π.continuousOn)

/-- The domain of the retraction is relatively open. -/
lemma relOpen_dom : IsRelOpenInQuadrant E C {x | x ∈ Ω ∩ C ∧ R x ∈ Ω ∧ π x ∈ S} := by
  obtain ⟨V, hV, e⟩ := continuousOn_iff'.1 h.continuousOn_π S h.smooth_F.isOpen
  refine ⟨h.quadrant, (Ω ∩ R ⁻¹' Ω) ∩ V, (h.smooth_R.isSc1.isSc0.continuousOn_base.isOpen_inter_preimage h.isOpen h.isOpen).inter hV, ?_⟩
  ext x
  have e1 := Set.ext_iff.1 e x
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨⟨h1.1, h2⟩, (e1.1 ⟨h3, h1⟩).1⟩, h1.2⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨⟨h1, h4⟩, h2, (e1.2 ⟨h3, h1, h4⟩).1⟩

/-- The image of the chart is an sc-smooth retract. -/
theorem isScRetract : IsScRetract E C {x | x ∈ Ω ∩ C ∧ π x ∈ S ∧ R x = x} := by
  refine ⟨⟨_, R, h.relOpen_dom, fun x hx => ?_, ?_, fun x hx => h.idem x hx.1 hx.2.1⟩, ?_⟩
  · refine ⟨⟨hx.2.1, h.R_mem x hx.1⟩, ?_, ?_⟩
    · rw [h.idem x hx.1 hx.2.1]; exact hx.2.1
    · rw [h.π_R x hx.1 hx.2.1]; exact hx.2.2
  · exact IsScSmooth.comp h.relOpen_dom.isScDomain (show IsRelOpenInQuadrant E univ Ω from
      ⟨isPartialQuadrant_univ E, Ω, h.isOpen, (inter_univ _).symm⟩).isScDomain h.smooth_R ((ScOperator.id E).isScSmooth h.relOpen_dom.isScDomain)
      fun x hx => hx.1.1
  · ext x
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨hx.2.1, h.R_mem x hx.1⟩, ?_, h.idem x hx.1 hx.2.1⟩
      change π (R x) ∈ S
      rw [h.π_R x hx.1 hx.2.1]; exact hx.2.2
    · rintro ⟨h1, h2, h3⟩
      exact ⟨x, ⟨h1, by rw [h3]; exact h1.1, h2⟩, h3⟩

/-- **The chart**: `F` on `S`, with the inverse `π` on `{x ∈ Ω ∩ C | π x ∈ S, R x = x}`. -/
def chart : MChart Y where
  model := ⟨E, C, {x | x ∈ Ω ∩ C ∧ π x ∈ S ∧ R x = x}, h.isScRetract⟩
  toPartialEquiv :=
    { toFun := F
      invFun := π
      source := S
      target := {x | x ∈ Ω ∩ C ∧ π x ∈ S ∧ R x = x}
      map_source' := fun y hy => by
        obtain ⟨h1, h2, h3⟩ := h.F_mem y hy
        exact ⟨h1, by rw [h3]; exact hy, h2⟩
      map_target' := fun x hx => hx.2.1
      left_inv' := fun y hy => (h.F_mem y hy).2.2
      right_inv' := fun x hx => h.F_π x hx.1 hx.2.2 hx.2.1 }
  isOpen_source := h.smooth_F.isOpen
  target_eq := rfl
  continuousOn_toFun := h.smooth_F.continuousOn
  continuousOn_invFun := h.continuousOn_π.mono fun _ hx => hx.1

/-- **It is a chart of the given structure.** -/
theorem isChart : P.IsChart h.chart := fun ψ hψ => by
  have hψ' := P.isChart_of_mem hψ
  constructor
  · set hU := relOpen_inter h.quadrant h.isOpen
    set φ := (LocalModel.ofRelOpen hU).selfChart h.nonempty with hφ
    have hc : Continuous fun x : (Ω ∩ C : Set (E 0)) => π x := continuousOn_univ.1 h.smooth_π.continuousOn
    have hV : IsOpen ((fun x : (Ω ∩ C : Set (E 0)) => π x) ⁻¹' ψ.source) := ψ.isOpen_source.preimage hc
    have h1 := h.smooth_π.smooth φ ψ ((hU.toMPolyfold h.nonempty).isChart_of_mem (mem_singleton _)) hψ' _ hV
      (fun x _ => ⟨mem_univ _, mem_univ _⟩) fun x hx => hx
    have hsub : h.chart.overlap ψ ⊆ φ '' ((fun x : (Ω ∩ C : Set (E 0)) => π x) ⁻¹' ψ.source) := by
      rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩
      obtain ⟨h2, h3, h4⟩ := h.F_mem y hy
      exact ⟨⟨F y, h2⟩, by change π (F y) ∈ ψ.source; rw [h4]; exact hy', rfl⟩
    refine ((h1.mono_source (φ.isScRetract_image (fun x _ => mem_univ _) hV) hsub).congr ?_).mono_target (h.chart.transition_mapsTo ψ)
    intro z hz
    obtain ⟨x, hx, rfl⟩ := hsub hz
    change ψ (π (φ.symm (φ x)).1) = ψ (π x.1)
    rw [φ.symm_apply_apply (mem_univ x)]
  · have h1 := h.smooth_F.smooth ψ (scChart E) hψ' (isChart_scChart E) _ (ψ.isOpen_source.inter h.chart.isOpen_source)
      (fun x hx => ⟨hx.2, hx.1⟩) fun _ _ => mem_univ _
    exact ⟨ψ.transition_mapsTo h.chart, h1.comp_isScSmooth⟩

end RetractData

end SFT.Filler
