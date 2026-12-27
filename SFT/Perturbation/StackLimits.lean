/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SFT.Building.StackLimitChart
import SFT.Perturbation.ModuliCompactOf
import SFT.Perturbation.DiscField

/-!
# Limits of stacked buildings

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.4, 12.1 and 12.3; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory* (arXiv math/0308183), Chapter 9.

* **`Building.exists_tendsto_stack`**: if the classes of `α_i` and `β_i` converge to the classes of `α` and `β` along an ultrafilter, then the classes of the buildings stacked from `α_i` and `β_i` converge to the class of a building stacked from `α` and `β`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open GWMemoir.Neck

noncomputable section

namespace SFT

open BuildingDisks NodedSurface BuildingData SmallDiskStructure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-- The positive punctures of a glued building of a chart are those of the centre. -/
def ChartData.posE (X : ChartData δ) {p : X.Sp 0} (hp : p ∈ X.O) : X.B.pos ≃ (X.glued p hp).data.pos :=
  Equiv.ofBijective (fun z => ⟨X.𝓕.prP p z.1, ⟨z.1, z.2, rfl⟩⟩) ⟨fun z z' h => Subtype.ext (MultiDisks.eq_of_proj_eq (X.𝓕.agrees_parO p) (X.𝓕.𝔅.free_subset_core _ (Or.inr z.2)) (MultiDisks.core_subset_dom (X.𝓕.𝔅.free_subset_core _ (Or.inr z'.2))) (congrArg Subtype.val h)),
    fun ⟨_, z, hz, h⟩ => ⟨⟨z, hz⟩, Subtype.ext h⟩⟩

/-- The negative punctures of a glued building of a chart are those of the centre. -/
def ChartData.negE (X : ChartData δ) {p : X.Sp 0} (hp : p ∈ X.O) : X.B.neg ≃ (X.glued p hp).data.neg :=
  Equiv.ofBijective (fun z => ⟨X.𝓕.prP p z.1, ⟨z.1, z.2, rfl⟩⟩) ⟨fun z z' h => Subtype.ext (MultiDisks.eq_of_proj_eq (X.𝓕.agrees_parO p) (X.𝓕.𝔅.free_subset_core _ (Or.inl (Or.inl z.2))) (MultiDisks.core_subset_dom (X.𝓕.𝔅.free_subset_core _ (Or.inl (Or.inl z'.2)))) (congrArg Subtype.val h)),
    fun ⟨_, z, hz, h⟩ => ⟨⟨z, hz⟩, Subtype.ext h⟩⟩

/-- **Stacking is continuous along ultrafilters**, up to the choice of the matching in the limit. -/
theorem Building.exists_tendsto_stack {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {αs βs : ℕ → Building H 3 (δ.δ 0).δ} {α β : Building H 3 (δ.δ 0).δ}
    (hα : Tendsto (fun i => bldClass (αs i)) 𝒰 (𝓝 (bldClass α))) (hβ : Tendsto (fun i => bldClass (βs i)) 𝒰 (𝓝 (bldClass β))) (M : ∀ i, Building.Matching (αs i) (βs i)) :
    ∃ M₀ : Building.Matching α β, Tendsto (fun i => bldClass (Building.stack le_rfl (δ.δ 0).pos (M i))) 𝒰 (𝓝 (bldClass (Building.stack le_rfl (δ.δ 0).pos M₀))) := by
  classical
  have map_iso : ∀ {a a' b b' : Building H 3 (δ.δ 0).δ} (f : Building.Iso a a') (g : Building.Iso b b') (m : Building.Matching a b),
      Nonempty (Building.Iso (Building.stack le_rfl (δ.δ 0).pos (m.map le_rfl (δ.δ 0).pos (δ.δ 0).lt f g)) (Building.stack le_rfl (δ.δ 0).pos m)) := fun f g m =>
    ⟨(Building.stackMap (Building.Matching.isMap_map le_rfl (δ.δ 0).pos (δ.δ 0).lt f g m) le_rfl (δ.δ 0).pos).symm⟩
  obtain ⟨X₁, hX₁, ⟨Λ₁⟩⟩ := SFT.Perturbation.exists_center α
  obtain ⟨X₂, hX₂, ⟨Λ₂⟩⟩ := SFT.Perturbation.exists_center β
  obtain ⟨Γ₁, -⟩ := X₁.exists_isoCenter
  obtain ⟨Γ₂, -⟩ := X₂.exists_isoCenter
  have c₁ : bldClass α = bldClass (bld X₁.hB) := (buildingClass_eq_iff _).2 ⟨Λ₁.trans Γ₁.symm⟩
  have c₂ : bldClass β = bldClass (bld X₂.hB) := (buildingClass_eq_iff _).2 ⟨Λ₂.trans Γ₂.symm⟩
  obtain ⟨p₁, t₁, i₁⟩ := ChartData.exists_params_near hX₁ h𝒰 (c₁ ▸ hα)
  obtain ⟨p₂, t₂, i₂⟩ := ChartData.exists_params_near hX₂ h𝒰 (c₂ ▸ hβ)
  -- the bijection of the punctures is constant
  have f₁ : Finite X₁.B.pos := X₁.hB.finite_pos.to_subtype
  have f₂ : Finite X₂.B.neg := X₂.hB.finite_neg.to_subtype
  have hF : ∀ᶠ i in (𝒰 : Filter ℕ), ∃ ε ∈ (univ : Set (X₁.B.pos ≃ X₂.B.neg)), ∃ (h₁ : p₁ i ∈ X₁.O) (h₂ : p₂ i ∈ X₂.O) (N : Building.Matching (X₁.glued (p₁ i) h₁) (X₂.glued (p₂ i) h₂)),
      (∀ z, N.e (X₁.posE h₁ z) = X₂.negE h₂ (ε z)) ∧ Nonempty (Building.Iso (Building.stack le_rfl (δ.δ 0).pos N) (Building.stack le_rfl (δ.δ 0).pos (M i))) := by
    filter_upwards [i₁, i₂] with i ⟨h₁, ⟨Θ₁⟩⟩ ⟨h₂, ⟨Θ₂⟩⟩
    let N := (M i).map le_rfl (δ.δ 0).pos (δ.δ 0).lt Θ₁.symm Θ₂.symm
    exact ⟨(X₁.posE h₁).trans (N.e.trans (X₂.negE h₂).symm), trivial, h₁, h₂, N, fun z => ((X₂.negE h₂).apply_symm_apply _).symm, map_iso _ _ _⟩
  obtain ⟨ε, -, hε⟩ := (Ultrafilter.eventually_exists_mem_iff finite_univ).1 hF
  have ho : ∀ z, X₁.B.orbit z.1 = X₂.B.orbit (ε z).1 := fun z => by
    obtain ⟨i, h₁, h₂, N, h3, -⟩ := hε.exists
    have h4 := N.orbit (X₁.posE h₁ z)
    rw [h3] at h4
    exact (glueBuilding_orbit (MultiDisks.core_subset_dom (X₁.𝓕.𝔅.free_subset_core _ (Or.inr z.2)))).symm.trans (h4.trans (glueBuilding_orbit (MultiDisks.core_subset_dom (X₂.𝓕.𝔅.free_subset_core _ (Or.inl (Or.inl (ε z).2))))))
  obtain ⟨I, _, Y, B, e₁, e₂, hB, h, hi⟩ := exists_halved X₁.hB X₂.hB ε ho
  obtain ⟨D⟩ := exists_joinFam h hB X₁.hB X₂.hB X₁.hβ
  obtain ⟨g₁, l₁, n₁⟩ := D.T₁.exists_params_transition
  obtain ⟨g₂, l₂, n₂⟩ := D.T₂.exists_params_transition
  have q₁ := l₁ t₁ (i₁.mono fun i h => h.1)
  have q₂ := l₂ t₂ (i₂.mono fun i h => h.1)
  obtain ⟨M₀, hM₀⟩ := D.exists_tendsto_stack hi (𝒰 := 𝒰) (q := fun i => (g₁ (p₁ i), g₂ (p₂ i))) (q₁.prodMk_nhds q₂) (γ := fun i => Building.stack le_rfl (δ.δ 0).pos (M i)) (by
    filter_upwards [hε, t₁.eventually n₁, t₂.eventually n₂] with i ⟨h₁, h₂, N, h3, ⟨Θ⟩⟩ a₁ a₂
    obtain ⟨r₁, hb₁, val₁, Ψ₁, -, pos₁⟩ := a₁ h₁
    obtain ⟨r₂, hb₂, val₂, Ψ₂, neg₂, -⟩ := a₂ h₂
    obtain ⟨Θ'⟩ := map_iso Ψ₁ Ψ₂ N
    refine ⟨r₁, r₂, val₁, val₂, hb₁, hb₂, N.map le_rfl (δ.δ 0).pos (δ.δ 0).lt Ψ₁ Ψ₂, fun z₁ z hz => ?_, ⟨Θ'.trans Θ⟩⟩
    have h4 : z = Ψ₁.posE (X₁.posE h₁ z₁) := Subtype.ext (hz.trans (pos₁ z₁.1 z₁.2).symm)
    rw [h4, (Building.Matching.isMap_map le_rfl (δ.δ 0).pos (δ.δ 0).lt Ψ₁ Ψ₂ N).e, h3]
    exact neg₂ _ (ε z₁).2) (buildingsData δ)
  obtain ⟨Θ⟩ := map_iso (Γ₁.trans Λ₁.symm) (Γ₂.trans Λ₂.symm) M₀
  refine ⟨M₀.map le_rfl (δ.δ 0).pos (δ.δ 0).lt (Γ₁.trans Λ₁.symm) (Γ₂.trans Λ₂.symm), ?_⟩
  rw [show bldClass (Building.stack le_rfl (δ.δ 0).pos (M₀.map le_rfl (δ.δ 0).pos (δ.δ 0).lt (Γ₁.trans Λ₁.symm) (Γ₂.trans Λ₂.symm))) = bldClass (Building.stack le_rfl (δ.δ 0).pos M₀) from (buildingClass_eq_iff _).2 ⟨Θ⟩]
  exact hM₀

end SFT
