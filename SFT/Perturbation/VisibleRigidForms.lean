import SFT.Perturbation.DecompositionForms
import SFT.Perturbation.DecompositionRatioChange
import SFT.Perturbation.EndDepth

/-!
# Forms on two buildings which correspond to each other under an isomorphism of the surfaces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and §18.3 (perturbations which do not see the ends).

Let `e` be an isomorphism of the surfaces of two buildings `α`, `β`. The buildings need not be isomorphic: their maps agree off a set `S` only (`BuildingData.AgreesAlong`).

* `Building.Corr e η θ`: `θ(e(ζ)) ∘ De(ζ) = η(ζ)` for all `ζ`; `Corr.trans`, `Corr.symm`, `Corr.unique_right`, `Building.Iso.corr_act`.
* **`Building.exists_corr_of_agrees`**: if every point of `α` has a neighbourhood on which `η = 0` or which does not meet `S`, then there is a form `θ` on `β` which corresponds to `η`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

namespace Building

variable {α β γ : Building H 3 (δ.δ 0).δ}

/-- **The forms `η` on `α` and `θ` on `β` correspond to each other under `e`.** -/
def Corr (e : α.dom.Iso β.dom) (η : α.Forms) (θ : β.Forms) : Prop := ∀ ζ v, θ.eval (e.φ ζ) (e.D ζ v) = η.eval ζ v

theorem Iso.corr_act (f : Building.Iso α β) (η : α.Forms) : Corr f.φ η (f.actCLE η) := fun ζ v =>
  congrArg₂ (fun z u => η.eval z u) (f.φ.symm_φ_apply ζ) (f.φ.D_symm_apply ζ v)

theorem Corr.trans {e : α.dom.Iso β.dom} {f : β.dom.Iso γ.dom} {η : α.Forms} {θ : β.Forms} {ξ : γ.Forms} (h : Corr e η θ) (h' : Corr f θ ξ) : Corr (e.trans f) η ξ := fun ζ v => by
  rw [NodedSurface.Iso.D_trans]
  exact (h' (e.φ ζ) (e.D ζ v)).trans (h ζ v)

theorem Corr.symm {e : α.dom.Iso β.dom} {η : α.Forms} {θ : β.Forms} (h : Corr e η θ) : Corr e.symm θ η := fun ζ v =>
  (h (e.symm.φ ζ) (e.symm.D ζ v)).symm.trans (congrArg₂ (fun z u => θ.eval z u) (e.symm.symm_φ_apply ζ) (e.symm.D_symm_apply ζ v))

theorem Corr.unique_right {e : α.dom.Iso β.dom} {η : α.Forms} {θ θ' : β.Forms} (h : Corr e η θ) (h' : Corr e η θ') : θ = θ' := Building.Forms.ext_eval fun ζ v =>
  (h.symm ζ v).symm.trans (h'.symm ζ v)

theorem Corr.unique_left {e : α.dom.Iso β.dom} {η η' : α.Forms} {θ : β.Forms} (h : Corr e η θ) (h' : Corr e η' θ) : η = η' := Building.Forms.ext_eval fun ζ v => (h ζ v).symm.trans (h' ζ v)

/-- **Existence of the corresponding form.** Let the maps of `α` and `β` agree by `e` off `S`. If every point of `α` has a neighbourhood on which `η` is `0` or which does not meet `S`, then a form on `β` corresponds to `η`. -/
theorem exists_corr_of_agrees {e : α.dom.Iso β.dom} {S : Set α.dom.S} (h : BuildingData.AgreesAlong e α.data β.data S) (η : α.Forms) (hS : ∀ ζ, (∀ᶠ z in 𝓝 ζ, ∀ v, η.eval z v = 0) ∨ ∀ᶠ z in 𝓝 ζ, z ∉ S) : ∃ θ : β.Forms, Corr e η θ := by
  have h' := h.symm
  let f : β.dom.S → E2 →L[ℝ] ℝ × E := fun y => η.down.1 (e.symm.φ y) ∘L tm β.dom α.dom e.symm.φ y
  have hpts : ∀ y, e.symm.φ y ∈ (α.ends δ).pts ↔ y ∈ (β.ends δ).pts := fun y => by
    rw [Building.mem_pts_ends, Building.mem_pts_ends]
    exact or_congr (h'.punct y) (Set.ext_iff.1 e.symm.preimage_nodalPts y)
  have hc : ∀ y, Tendsto e.symm.φ (𝓝 y) (𝓝 (e.symm.φ y)) := fun y => e.symm.φ.continuous.tendsto y
  have hmem : f ∈ β.mu δ 0 := by
    refine mem_along_of_local η.down.2 (fun y hy => ?_) fun y => ?_
    · change η.down.1 (e.symm.φ y) ∘L tm β.dom α.dom e.symm.φ y = 0
      rw [η.down.2.1.zero _ ((hpts y).2 hy), ContinuousLinearMap.zero_comp]
    · rcases hS (e.symm.φ y) with h1 | h1
      · refine Or.inl ?_
        filter_upwards [(hc y).eventually h1] with z hz
        exact ContinuousLinearMap.ext fun v => hz _
      · refine Or.inr ⟨e.symm.φ, SFT.Perturbation.isLocalHolIso_iso e.symm y, hpts y, fun _ => ?_, ?_, Eventually.of_forall fun _ => rfl⟩
        · rw [Building.ends_w, Building.ends_w, h'.orbit y]
        · filter_upwards [(hc y).eventually h1] with z hz hz'
          exact (h'.comm_u z (fun h2 => hz' ((Building.mem_pts_ends).2 (Or.inl h2))) hz).symm
  refine ⟨Building.Forms.up _ ⟨f, hmem⟩, fun ζ v => ?_⟩
  exact congrArg₂ (fun z u => η.eval z u) (e.symm_φ_apply ζ) (e.D_symm_apply ζ v)

end Building

end SFT
