import SFT.Building.BuildingPolyfold

/-!
# Unglued buildings near a member of a chart, from the transition maps

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Theorems 3.2, 3.4; blueprint for the stable buildings, 12.1 and 13.3.

* `ChartData.HasFamilyTransition`: the existence of the transition map (12.1) into a chart `X'`, where on the left side there is a uniformizing family `𝓕` of the domain of a building, with ambient
  loops and a cut-off function, and not necessarily a chart. It is a hypothesis in this file; it is proved in `TransitionMember.lean`
  (`ChartData.hasFamilyTransition`).
* **`ChartData.HasFamilyTransition.hasNearbyUnglued`**: it implies the condition `ChartData.HasNearbyUnglued`, which is its restriction to `r = 0`, `a = 0`.
* **`polyfoldData_of_transitions`**: the data of the polyfold of stable buildings, from the transition maps in the two forms.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open GWMemoir.Neck

noncomputable section

namespace SFT

open BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-- **The transition map from a family into a chart** (12.1). `𝓕` is a uniformizing family of the domain of a building `B`, with ambient loops `L` and a cut-off function `β`; `Ψ(p)` is the glued
building. For every isomorphism `Φ₀ : Ψ(p₀) → Ψ'(p₀')`, `p₀' ∈ O'`, there is a map `f`, `f(p₀) = p₀'`, continuous at `p₀` on `{r ≥ 0}`, such that for all `p` near `p₀` with `r ≥ 0`, for which `Ψ(p)`
is a building with values in the hypersurface, `f(p) ∈ O'` and `Ψ(p)` is isomorphic to `Ψ'(f(p))`. It is proved for all charts in
`TransitionMember.lean` (`ChartData.hasFamilyTransition`). -/
def ChartData.HasFamilyTransition (X' : ChartData δ) : Prop :=
  ∀ {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P F₀ : Set (NodedSurface.sigma Y).S} (𝓕 : BuildingFamily B P F₀) {N : ℕ}
    (L : BaseLoops B N) {β : ℝ → ℝ}, IsCutoff β → ∀ {p₀ : (𝓕.PSp N hB) 0}, p₀.1 ∈ glueDom hB → (∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) →
    ∀ hb : (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p₀) p₀.1).IsBuilding 3 (δ.δ 0).δ,
    (∀ ζ ∉ (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p₀) p₀.1).punct, (glueMap β 𝓕.𝔅 L (𝓕.agrees_parO p₀) p₀.1 ζ).2 ∈ range L.emb) →
    ∀ {p₀' : X'.Sp 0} (hp' : p₀' ∈ X'.O), Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) (X'.glued p₀' hp') →
    ∃ f : (𝓕.PSp N hB) 0 → X'.Sp 0, f p₀ = p₀' ∧ ContinuousWithinAt f {p | ∀ m, 0 ≤ p.1.1 m} p₀ ∧
      ∀ᶠ p : (𝓕.PSp N hB) 0 in 𝓝 p₀, (∀ m, 0 ≤ p.1.1 m) → ∀ hb : (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).IsBuilding 3 (δ.δ 0).δ,
        (∀ ζ ∉ (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1).punct, (glueMap β 𝓕.𝔅 L (𝓕.agrees_parO p) p.1 ζ).2 ∈ range L.emb) →
        ∃ hp' : f p ∈ X'.O, Nonempty (Building.Iso (⟨_, _, hb⟩ : Building H 3 (δ.δ 0).δ) (X'.glued (f p) hp'))

omit [T2Space Q] in
/-- The points with `r = 0`, `a = 0` lie in the domain of the glueing construction. -/
theorem mem_glueDom_of_zero {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {x : (GSp δ hB N) 0}
    (h1 : x.1 = 0) (h2 : x.2.1 = 0) : x ∈ glueDom hB := by
  refine mem_glueDom_iff.2 ⟨fun e => ?_, fun m => ?_, fun z => ?_⟩
  · rw [h2]; exact lt_of_eq_of_lt norm_zero one_half_pos
  · rw [h1]; exact ⟨le_rfl, zero_lt_one⟩
  · exact Or.inl (by rw [h1]; rfl)

/-- **The transition map implies the condition on the unglued buildings** (13.3). -/
theorem ChartData.HasFamilyTransition.hasNearbyUnglued {X' : ChartData δ} (h : X'.HasFamilyTransition) : X'.HasNearbyUnglued := by
  intro I _ Y B hB P F₀ 𝓕 N L p₀ h1 h2 hO hb hv p₀' hp' ⟨Φ₀⟩
  obtain ⟨f, -, -, hf⟩ := h 𝓕 L X'.hβ (mem_glueDom_of_zero h1 h2) hO hb hv hp' Φ₀
  filter_upwards [hf] with p hp r0 _ hb' hv'
  obtain ⟨h3, h4⟩ := hp (fun m => by rw [r0]; exact le_rfl) hb' hv'
  exact ⟨f p, h3, h4⟩

/-- **The data of the polyfold of stable buildings** over a closed manifold, for the full charts with a condition `𝒞` which holds for all small parameter sets, from the transition maps (12.1): in the
form of core-smooth families between two charts, and in the form with a uniformizing family on the left. -/
theorem polyfoldData_of_transitions [CompactSpace Q] {𝒞 : ChartData δ → Prop} (h𝒞 : HoldsForSmall 𝒞)
    (H₁ : ∀ (X X' : ChartData δ), X.IsFull → X'.IsFull → 𝒞 X → 𝒞 X' → ∀ (p₀ : X.Sp 0) (p₀' : X'.Sp 0) (hp : p₀ ∈ X.O) (hp' : p₀' ∈ X'.O) (Φ₀ : Building.Iso (X.glued p₀ hp) (X'.glued p₀' hp')),
      ChartData.HasTransition hp hp' Φ₀)
    (H₂ : ∀ X : ChartData δ, X.IsFull → 𝒞 X → X.HasFamilyTransition) : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞) :=
  polyfoldData_buildings h𝒞 H₁ fun X h h' => ChartData.HasFamilyTransition.hasNearbyUnglued (H₂ X h h')

end SFT
