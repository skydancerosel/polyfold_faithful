import SFT.Building.ConvergesSpace

/-!
# The type and the area of a limit

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 7.3 and Theorem 10.1.

The convergence of `J̃`-holomorphic buildings in the sense of 7.3 implies the convergence of their classes in the space of stable buildings, and there the type and the area are locally constant. So the limit has the type and the area of the members of the
sequence; neither has to be part of the compactness statement.

* **`Building.ConvergesTo.type_area`**: the type and the area of the limit.
* `compactForType_of`: compactness for `(τ, A)` follows from the existence of holomorphic limits.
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

/-- **The type and the area of a limit**: the type is the one of the sequence, and the areas are equal to the area of the limit for almost all members. -/
theorem Building.ConvergesTo.type_area (hn : 2 ≤ n) {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {α : ℕ → Building H 3 (δ.δ 0).δ} {α₀ : Building H 3 (δ.δ 0).δ} (h : Building.ConvergesTo 𝒰 α α₀)
    (hα : ∀ i, (α i).IsHolomorphic ∧ (α i).type = τ ∧ (α i).totalArea ≤ A) (hα₀ : α₀.IsHolomorphic) :
    α₀.type = τ ∧ α₀.totalArea ≤ A ∧ ∀ᶠ i in 𝒰, (α i).totalArea = α₀.totalArea := by
  have h1 : ∀ᶠ i in 𝒰, (α i).inv = α₀.inv ∧ (α i).type = α₀.type := by
    filter_upwards [(h.tendsto hn h𝒰 hα hα₀).eventually (eventually_profile (α₀, none))] with i hi
    obtain ⟨-, h2, h3, -⟩ := hi (α i, none) rfl
    exact ⟨h2, h3⟩
  have h2 : ∀ᶠ i in 𝒰, (α i).totalArea = α₀.totalArea := h1.mono fun i hi => by rw [totalArea_eq, totalArea_eq, hi.1]
  obtain ⟨i, hi, hi'⟩ := (h1.and h2).exists
  exact ⟨hi.2.symm.trans (hα i).2.1, hi' ▸ (hα i).2.2, h2⟩

/-- **Compactness for `(τ, A)`** follows if each sequence has a subsequence with a holomorphic limit. -/
theorem compactForType_of (hn : 2 ≤ n) (h : ∀ α : ℕ → Building H 3 (δ.δ 0).δ, (∀ i, (α i).IsHolomorphic ∧ (α i).type = τ ∧ (α i).totalArea ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ α₀ : Building H 3 (δ.δ 0).δ, α₀.IsHolomorphic ∧ ∀ 𝒰 : Ultrafilter ℕ, ↑𝒰 ≤ (atTop : Filter ℕ) → Building.ConvergesTo 𝒰 (fun i => α (φ i)) α₀) : CompactForType δ τ A := fun α hα => by
  obtain ⟨φ, hφ, α₀, h1, h2⟩ := h α hα
  obtain ⟨𝒰, h𝒰⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  obtain ⟨h3, h4, -⟩ := (h2 𝒰 h𝒰).type_area hn h𝒰 (fun i => hα (φ i)) h1
  exact ⟨φ, hφ, α₀, ⟨h1, h3, h4⟩, h2⟩

end SFT
