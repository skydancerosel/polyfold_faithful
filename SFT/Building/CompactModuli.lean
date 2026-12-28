import SFT.Building.ConvergesSpace

/-!
# Compactness of the spaces of holomorphic buildings

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, Geom. Topol. 7 (2003), Theorem 10.1; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*
(arXiv 1808.07147), Theorem 3.4, last sentence.

The space of stable buildings is metrizable (`PolyfoldData.metrizable`), so compact and sequentially compact sets are the same.

* **`CompactForType.isCompact`**: compactness for the type `τ` and the area `A` gives that the classes of the `J̃`-holomorphic buildings of type `τ` with area at most `A` are a compact set.
* **`SFTCompactnessAll.moduliCompact`**: `SFTCompactnessAll δ → ModuliCompact δ`.
* `ModuliCompactConnected δ`: the statement `ModuliCompact δ` for the types of connected buildings. **`SFTCompactness.moduliCompactConnected`**: it follows from `SFTCompactness δ`.

`SFTCompactness δ` and `ModuliCompact δ` are proved for `2 ≤ n` in `SFT/Compactness/CompactnessTheorem.lean` (`sftCompactness`, `moduliCompact`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {τ : Multiset ℤ × ℕ × Multiset (OrbitsStar H) × Multiset (OrbitsStar H)} {A : ℝ}

/-- **Compactness for `(τ, A)`**: the classes of the `J̃`-holomorphic buildings of type `τ` with `∫ u*ω ≤ A` are a compact set in the space of stable buildings. -/
theorem CompactForType.isCompact (hn : 2 ≤ n) (h : CompactForType δ τ A) :
    IsCompact {z : (buildingsData δ).gct.toGroupoidStr.OrbitSpace | ∃ a : (buildings δ).Obj,
      (buildingsData δ).gct.toGroupoidStr.π a = z ∧ a.1.IsHolomorphic ∧ a.1.type = τ ∧ a.1.totalArea ≤ A} := by
  have : TopologicalSpace.MetrizableSpace (buildingsData δ).gct.toGroupoidStr.OrbitSpace := (buildingsData δ).metrizable
  let _ := TopologicalSpace.metrizableSpaceMetric (buildingsData δ).gct.toGroupoidStr.OrbitSpace
  refine IsSeqCompact.isCompact fun z hz => ?_
  choose a ha hα using hz
  obtain ⟨φ, hφ, α₀, h1, h2⟩ := h.exists_tendsto hn (α := fun i => (a i).1) hα
  refine ⟨_, ⟨(α₀, none), rfl, h1⟩, φ, hφ, ?_⟩
  refine Tendsto.congr (fun i => ?_) h2
  exact ((buildingClass_eq_iff (a (φ i)).2).2 ⟨Building.Iso.refl _⟩).trans (ha (φ i))

/-- **Compactness for all types** gives the compactness of the spaces of holomorphic buildings. -/
theorem SFTCompactnessAll.moduliCompact (hn : 2 ≤ n) (h : SFTCompactnessAll δ) : ModuliCompact δ := fun τ A => (h τ A).isCompact hn

variable (δ) in
/-- **Compactness of the spaces of connected holomorphic buildings**: `ModuliCompact` for the types with one arithmetic genus, that is, for the buildings whose underlying noded surface is connected. -/
def ModuliCompactConnected : Prop :=
  ∀ (τ : Multiset ℤ × ℕ × Multiset (OrbitsStar H) × Multiset (OrbitsStar H)) (A : ℝ), τ.1.card = 1 →
    IsCompact {z : (buildingsData δ).gct.toGroupoidStr.OrbitSpace | ∃ a : (buildings δ).Obj,
      (buildingsData δ).gct.toGroupoidStr.π a = z ∧ a.1.IsHolomorphic ∧ a.1.type = τ ∧ a.1.totalArea ≤ A}

theorem ModuliCompact.connected (h : ModuliCompact δ) : ModuliCompactConnected δ := fun τ A _ => h τ A

/-- **Compactness in symplectic field theory** gives the compactness of the spaces of connected holomorphic buildings. -/
theorem SFTCompactness.moduliCompactConnected (hn : 2 ≤ n) (h : SFTCompactness δ) : ModuliCompactConnected δ := fun τ A hτ => (h τ A hτ).isCompact hn

end SFT
