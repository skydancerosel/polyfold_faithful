import SFT.Building.ConvergesFamConv
import SFT.Building.FiltrationFinite

/-!
# Convergence of holomorphic buildings in the space of stable buildings

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, Geom. Topol. 7 (2003), cited as [BEHWZ]: 7.3 and Theorem 10.1; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*
(arXiv 1808.07147), Theorem 3.4 and 17.1.

* **`Building.ConvergesTo.tendsto`**: if `J̃`-holomorphic buildings of one type, with bounded `ω`-area, converge to a `J̃`-holomorphic building in the sense of [BEHWZ], 7.3, then their classes converge in the
  space of stable buildings, with the topology of the polyfold structure.
* **`CompactForType.exists_tendsto`**: every sequence of `J̃`-holomorphic buildings of type `τ` with area at most `A` has a subsequence whose classes converge to the class of a `J̃`-holomorphic building of type
  `τ` with area at most `A`, if compactness holds for `τ` and `A`.
* **`SFTCompactness.exists_tendsto`**: this for all types of connected buildings. Its hypothesis is proved for `2 ≤ n`, `sftCompactness` in `SFT/Compactness/CompactnessTheorem.lean`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open GWMemoir.Neck

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-- **Convergence in the sense of [BEHWZ], 7.3, gives convergence in the space of stable buildings**, for `J̃`-holomorphic buildings of one type with bounded area. -/
theorem Building.ConvergesTo.tendsto (hn : 2 ≤ n) {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {α : ℕ → Building H 3 (δ.δ 0).δ} {α₀ : Building H 3 (δ.δ 0).δ} (h : Building.ConvergesTo 𝒰 α α₀)
    {τ : Multiset ℤ × ℕ × Multiset (OrbitsStar H) × Multiset (OrbitsStar H)} {A : ℝ} (hα : ∀ i, (α i).IsHolomorphic ∧ (α i).type = τ ∧ (α i).totalArea ≤ A) (hα₀ : α₀.IsHolomorphic) :
    Tendsto (fun i => buildingClass δ (α i)) 𝒰 (@nhds _ (orbitTop (buildingsData δ).compatible (buildingsData δ).cover) (buildingClass δ α₀)) := by
  obtain ⟨I, hI, X, 𝒟, Z, Φ, B, hB, Bn, hBn, ⟨f₀⟩, hf, ⟨Λ⟩, ⟨Ang⟩⟩ := h
  let _ := Fintype.ofFinite I
  obtain ⟨P, -, ⟨𝓕⟩, hd, hP⟩ := exists_family_of_discs hB 𝒟 Λ.free_disc
  obtain ⟨R⟩ := exists_domRep Λ 𝓕 (eventually_genus hBn hf fun i => (hα i).2.1) hd hP
  obtain ⟨N, L, -⟩ := exists_baseLoops_orbit hB
  obtain ⟨v₀, hv⟩ := exists_center 𝓕.𝔅 L hB
  obtain ⟨β, hβ⟩ : ∃ β, IsCutoff β := ⟨_, GWMemoir.Neck.isCutoff_stdCutoff⟩
  have hh₀ := f₀.isHolomorphic_iff.2 hα₀
  have hh := fun i => (hf i).some.isHolomorphic_iff.2 (hα i).1
  have hA : ∀ᶠ i in (𝒰 : Filter ℕ), (NodedSurface.sigma (Z i)).surfaceIntegral (pullOm H.om (Bn i).u) ≤ A := Eventually.of_forall fun i => by
    have h1 : (⟨_, Bn i, hBn i⟩ : Building H 3 (δ.δ 0).δ).totalArea = (α i).totalArea := by
      rw [totalArea_eq, totalArea_eq, Building.inv_iso (hf i).some le_rfl (δ.δ 0).pos (δ.δ 0).lt]
    exact h1.trans_le (hα i).2.2
  obtain ⟨C⟩ := R.nonempty_famConv h𝒰 Ang hB hBn hh₀ hh hA hn L hv hβ
  have h1 := C.tendsto_orbitTop hβ hv (buildingsData δ)
  rw [show buildingClass δ (bld hB) = buildingClass δ α₀ from (buildingClass_eq_iff _).2 ⟨f₀⟩] at h1
  exact h1.congr fun i => (buildingClass_eq_iff _).2 (hf i)

variable {τ : Multiset ℤ × ℕ × Multiset (OrbitsStar H) × Multiset (OrbitsStar H)} {A : ℝ}

/-- **Compactness for `(τ, A)` in the space of stable buildings**: a sequence of `J̃`-holomorphic buildings of type `τ` with area at most `A` has a subsequence whose classes converge to the class of such a building. -/
theorem CompactForType.exists_tendsto (hn : 2 ≤ n) (h : CompactForType δ τ A) {α : ℕ → Building H 3 (δ.δ 0).δ} (hα : ∀ i, (α i).IsHolomorphic ∧ (α i).type = τ ∧ (α i).totalArea ≤ A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ α₀ : Building H 3 (δ.δ 0).δ, (α₀.IsHolomorphic ∧ α₀.type = τ ∧ α₀.totalArea ≤ A) ∧
      Tendsto (fun i => buildingClass δ (α (φ i))) atTop (@nhds _ (orbitTop (buildingsData δ).compatible (buildingsData δ).cover) (buildingClass δ α₀)) := by
  obtain ⟨φ, hφ, α₀, h1, h2⟩ := h α hα
  exact ⟨φ, hφ, α₀, h1, tendsto_iff_ultrafilter _ _ _ |>.2 fun 𝒰 h𝒰 => (h2 𝒰 h𝒰).tendsto hn h𝒰 (fun i => hα (φ i)) h1.1⟩

/-- **Compactness in symplectic field theory gives convergence in the space of stable buildings**, for all types of connected buildings. -/
theorem SFTCompactness.exists_tendsto (hn : 2 ≤ n) (h : SFTCompactness δ) (hτ : τ.1.card = 1) {α : ℕ → Building H 3 (δ.δ 0).δ}
    (hα : ∀ i, (α i).IsHolomorphic ∧ (α i).type = τ ∧ (α i).totalArea ≤ A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ α₀ : Building H 3 (δ.δ 0).δ, (α₀.IsHolomorphic ∧ α₀.type = τ ∧ α₀.totalArea ≤ A) ∧
      Tendsto (fun i => buildingClass δ (α (φ i))) atTop (@nhds _ (orbitTop (buildingsData δ).compatible (buildingsData δ).cover) (buildingClass δ α₀)) :=
  (h τ A hτ).exists_tendsto hn hα

end SFT
