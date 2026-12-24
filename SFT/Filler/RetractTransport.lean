import SFT.Filler.OrbitFilledChart

/-!
# Transport of charts by sc-diffeomorphisms

A general tool for the space of maps into a manifold; compare Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), 3.7.1.

* **`RetractData.transport`**: a chart of `X` given by `RetractData`, with a domain inside an open set `𝒱`, as a chart of `Z`, for an sc-diffeomorphism from an open set
  `𝒰 ⊆ Z` onto `𝒱`.  The image of the chart does not change (last statement of the theorem).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open Polyfold Polyfold.MPolyfold

noncomputable section

namespace SFT.Filler

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} {Z : Type*} [TopologicalSpace Z] [T2Space Z] [ParacompactSpace Z]
  {PZ : MPolyfold Z} {E : ScBanach} {C Ω : Set (E 0)} {R : E 0 → E 0} {π : E 0 → X} {S : Set X} {F : X → E 0}

namespace RetractData

/-- `{x ∈ Ω | π x ∈ 𝒱}`, as an open subset of `E`. -/
lemma exists_open_preimage (h : RetractData P C Ω R π S F) {𝒱 : Set X} (h𝒱 : IsOpen 𝒱) : ∃ V : Set (E 0), IsOpen V ∧ V ∩ C = {x | x ∈ Ω ∩ C ∧ π x ∈ 𝒱} := by
  obtain ⟨V, hV, e⟩ := continuousOn_iff'.1 h.continuousOn_π 𝒱 h𝒱
  refine ⟨V ∩ Ω, hV.inter h.isOpen, ?_⟩
  ext x
  have e1 := Set.ext_iff.1 e x
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h2, h3⟩, (e1.2 ⟨h1, h2, h3⟩).1⟩, fun ⟨h1, h2⟩ => ⟨⟨(e1.1 ⟨h2, h1⟩).1, h1.1⟩, h1.2⟩⟩

/-- **The same chart for `Z`**, if `f : 𝒰 → 𝒱` is an sc-diffeomorphism with the inverse `g` and the domain `S` lies in `𝒱`. -/
theorem transport (h : RetractData P C Ω R π S F) {f : Z → X} {g : X → Z} {𝒰 : Set Z} {𝒱 : Set X} (hf : PZ.IsScDiffeoOn P f g 𝒰 𝒱) (hS : S ⊆ 𝒱)
    (hne : S.Nonempty) : ∃ (Ω' : Set (E 0)) (h' : RetractData PZ C Ω' R (fun x => g (π x)) (𝒰 ∩ f ⁻¹' S) (fun z => F (f z))),
      Ω' ∩ C = {x | x ∈ Ω ∩ C ∧ π x ∈ 𝒱} ∧ h'.chart.model.O = h.chart.model.O := by
  obtain ⟨Ω', hΩ', e⟩ := h.exists_open_preimage hf.isScSmoothOn_inv.isOpen
  have e' : ∀ x, x ∈ Ω' ∩ C ↔ x ∈ Ω ∩ C ∧ π x ∈ 𝒱 := fun x => Set.ext_iff.1 e x
  have hne' : (Ω' ∩ C).Nonempty := by
    obtain ⟨y, hy⟩ := hne
    obtain ⟨h1, -, h3⟩ := h.F_mem y hy
    exact ⟨F y, (e' _).2 ⟨h1, by rw [h3]; exact hS hy⟩⟩
  -- sets
  have hR : ∀ x ∈ Ω' ∩ C, R x ∈ Ω' → R x ∈ Ω := fun x hx hx' => ((e' _).1 ⟨hx', h.R_mem x ((e' x).1 hx).1⟩).1.1
  -- `Ω ∩ Ω'` is used for the smoothness of `R`
  have key : ∀ x ∈ Ω' ∩ C, x ∈ Ω ∩ Ω' ∩ C := fun x hx => ⟨⟨((e' x).1 hx).1.1, hx.1⟩, hx.2⟩
  have e2 : ∀ x, x ∈ (Ω ∩ Ω') ∩ C ↔ x ∈ Ω ∩ C ∧ π x ∈ 𝒱 := fun x => ⟨fun hx => (e' x).1 ⟨hx.1.2, hx.2⟩, fun hx => key x ((e' x).2 hx)⟩
  have hΩ2 : IsOpen (Ω ∩ Ω') := h.isOpen.inter hΩ'
  have hne2 : ((Ω ∩ Ω') ∩ C).Nonempty := hne'.imp fun x hx => key x hx
  have h' : RetractData PZ C (Ω ∩ Ω') R (fun x => g (π x)) (𝒰 ∩ f ⁻¹' S) (fun z => F (f z)) := by
    refine ⟨h.quadrant, hΩ2, hne2, ?_, fun x hx => h.R_mem x ⟨hx.1.1, hx.2⟩, fun x hx h3 => h.idem x ⟨hx.1.1, hx.2⟩ h3.1, ?_,
      fun x hx h3 => congrArg g (h.π_R x ⟨hx.1.1, hx.2⟩ h3.1), ?_, fun z hz => ?_, fun x hx h3 h4 => ?_⟩
    · have hd := Orbit.isScDomain_of_isOpen hΩ2
      exact IsScSmooth.comp hd (Orbit.isScDomain_of_isOpen h.isOpen) h.smooth_R ((ScOperator.id E).isScSmooth hd) fun x hx => hx.1
    · have h3 : ((relOpen_inter h.quadrant hΩ2).toMPolyfold hne2).IsScSmoothMap ((relOpen_inter h.quadrant h.isOpen).toMPolyfold h.nonempty)
          fun x => ⟨x.1, x.2.1.1, x.2.2⟩ := (isScSmoothOn_relOpen_iff _ _).2 (isScSmoothMap_val (relOpen_inter h.quadrant hΩ2) hne2)
      have h4 := IsScSmoothOn.comp (f := fun x : ((Ω ∩ Ω') ∩ C : Set (E 0)) => (⟨x.1, x.2.1.1, x.2.2⟩ : (Ω ∩ C : Set (E 0))))
        (g := fun x : (Ω ∩ C : Set (E 0)) => π x) h.smooth_π h3 (mapsTo_univ _ _)
      exact IsScSmoothOn.comp hf.isScSmoothOn_inv h4 fun x _ => ((e2 x.1).1 x.2).2
    · have h3 : IsOpen (𝒰 ∩ f ⁻¹' S) := hf.isScSmoothOn.continuousOn.isOpen_inter_preimage hf.isScSmoothOn.isOpen h.smooth_F.isOpen
      exact IsScSmoothOn.comp h.smooth_F (hf.isScSmoothOn.mono h3 inter_subset_left) fun z hz => hz.2
    · obtain ⟨h1, h2, h3⟩ := h.F_mem (f z) hz.2
      exact ⟨(e2 _).2 ⟨h1, by rw [h3]; exact hS hz.2⟩, h2, by rw [h3]; exact hf.left_inv z hz.1⟩
    · have h5 := hf.right_inv _ ((e2 x).1 hx).2
      have h6 : f (g (π x)) ∈ S := h4.2
      rw [h5] at h6 ⊢
      exact h.F_π x ⟨hx.1.1, hx.2⟩ h3 h6
  refine ⟨Ω ∩ Ω', h', Set.ext e2, Set.ext fun x => ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨h1, h2, h3⟩ => ?_⟩⟩
  · have h5 := hf.right_inv _ ((e2 x).1 h1).2
    have h6 : f (g (π x)) ∈ S := h2.2
    rw [h5] at h6
    exact ⟨((e2 x).1 h1).1, h6, h3⟩
  · have h5 := hf.right_inv _ (hS h2)
    exact ⟨(e2 x).2 ⟨h1, hS h2⟩, ⟨hf.mapsTo_inv (hS h2), by change f (g (π x)) ∈ S; rw [h5]; exact h2⟩, h3⟩

end RetractData

end SFT.Filler
