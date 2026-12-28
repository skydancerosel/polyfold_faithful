import SFT.Perturbation.ProductFormulaPart

/-!
# Decompositions of a part, carried to a member of a chart

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and §18.3.

* **`Decomposition.exists_carried`**: let `e` be an isomorphism of the domain of a member `Y_r` of a chart with the domain of `γ`, along which the data agree up to the depth `ℓ'`. If the points of small depth of an exact decomposition of `γ` do not go to the points of depth `> ℓ'`, then `e⁻¹ ∘ Θ` is an exact decomposition of `Y_r` into the same buildings, with the same cores. If the collar formula has the values of `Λ` there, then so it has for `γ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open BuildingData NodedSurface BuildingDisks SFT.Perturbation Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [CompactSpace Q] [HasProperEmbedding E Q]

/-- **A decomposition of `γ` carried back along `e`.** -/
theorem Decomposition.exists_carried {K : Type} [Finite K] {L : ℝ} (hL : 0 < L) {d : K → DiscFam δ} {β : K → Building H 3 (δ.δ 0).δ} {γ : Building H 3 (δ.δ 0).δ} {N : ∀ b, ∀ x : (β b).dom.S, Set (CoordAt (β b).dom x)} {D : Decomposition stdRho L d β γ} (hD : D.IsExact N) (hγ : γ.IsPlain)
    {Y : ChartData δ} {r : Y.Sp 0} (hr : r ∈ Y.O) (hY : (Y.glued r hr).IsPlain) (e : (Y.glued r hr).dom.Iso γ.dom) {ℓ' : ℝ} (hag : BuildingData.AgreesAlong e (Y.glued r hr).data γ.data (ChartData.hidden r ℓ')) (hav : ∀ y ∈ D.shallow (L + 4), ∀ ζ ∈ ChartData.hidden r ℓ', e.φ ζ ≠ D.Θ y) :
    ∃ D' : Decomposition stdRho L d β (Y.glued r hr), D'.IsExact N ∧ (∀ y, e.φ (D'.Θ y) = D.Θ y) ∧ (∀ b, D'.core b = D.core b) ∧
      ∀ [Fintype K] (Λ : FormSpace δ → ℚ≥0), SameAlong Λ e → ∀ Λb : K → FormSpace δ → ℚ≥0, (∀ η, D'.IsCollarValue Λb η (Λ (formClass (Y.glued r hr) η))) → ∀ θ, D.IsCollarValue Λb θ (Λ (formClass γ θ)) := by
  have hflγ : ∀ x, γ.data.floor x = 0 := fun x => Nat.le_zero.1 ((γ.isBuilding.floor_le x).trans hγ.1.le)
  have h1 := hag.symm
  have hp : γ.data.punct ⊆ e.symm.φ ⁻¹' ChartData.hidden r ℓ' := fun x hx =>
    punct_subset_hidden hr ℓ' ((hag.punct _).1 (by rw [show e.φ (e.symm.φ x) = x from e.φ_symm_apply x]; exact hx))
  have hS : ∀ y ∈ D.shallow (L + 4), D.Θ y ∉ e.symm.φ ⁻¹' ChartData.hidden r ℓ' := fun y hy h => hav y hy _ h (e.φ_symm_apply _)
  have hT : ∀ t, (Y.glued r hr).data.IsTrivialCyl (e.symm.φ t) ↔ γ.data.IsTrivialCyl t := fun t => iff_of_false (hY.not_cyl _) (hγ.not_cyl t)
  obtain ⟨c, hc⟩ := h1.comm_a
  have hs : ∀ b y, (⟨b, y⟩ : Σ b, (β b).dom.S) ∈ D.shallow (L + 4) → (Y.glued r hr).data.a (e.symm.φ (D.Θ ⟨b, y⟩)) = γ.data.a (D.Θ ⟨b, y⟩) + (fun _ => c 0) b := fun b y hy => by
    rw [hc _ (fun h => hS _ hy (hp h)) (hS _ hy), hflγ]
  let D' := D.along hL isStraightening_stdRho h1 hT hp hS _ hs
  have hD' : D'.IsExact N := along_isExact hD hL isStraightening_stdRho h1 hT hp hS _ hs
  have hΘ : ∀ y, e.φ (D'.Θ y) = D.Θ y := fun y => e.φ_symm_apply (D.Θ y)
  refine ⟨D', hD', hΘ, fun _ => rfl, fun Λ hΛ Λb hv θ => ?_⟩
  exact isCollarValue_along hD' hL (fun y => (hΘ y).symm) (fun _ => rfl) hag (fun y hy h => hav y hy _ h (hΘ y)) hΛ hv θ

end SFT
