import SFT.SectionIndex.PieceIndex
import SFT.SectionIndex.ParityIndex
import SFT.Lift.PerturbationOriented

/-!
# The index formula: summary, dimension of the solutions, example

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), Proposition 1.7.1; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; HWZ, *Polyfold and Fredholm Theory*
(Springer 2021), Theorem 15.4.1.

* `Building.HasIndexNumber α i`: `i` is the number `(n - 3)(E - #Γ₊ - #Γ₋) + ∑₊ μ - ∑₋ μ + 2 c₁ + 2 r` for some trivializations of the periodic orbits and some embedding of `Q`.
* **`index_formula`**: for every representative of `∂̄_J̃` and every stable building `α`, `ind D_α = i` if and only if `α` is of all classes and `i` is this number. So the number does not depend on the choices, `HasIndexNumber.unique`.
* **`mem_indexPart_iff_hasIndexNumber`**: the points over `α` lie in the part of index `i - 1` of the space, where `1_V Θ` has dimension `i - 1` for a consistent perturbation (`ConsistentPerturbation.isTameBranched_index`).
* `exists_hasInd`, **`exists_index_ellipsoid`**: over the ellipsoid there is a building with an index.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.MPolyfold
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle EndSystem.EndBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-- **`i` is the number of the index formula**, computed with one trivialization `ψ_P` for every periodic orbit and with some embedding of `Q`. -/
def Building.HasIndexNumber (α : Building H 3 (δ.δ 0).δ) (hl : ∀ m, α.IsLevel δ m) (i : ℤ) : Prop :=
  ∃ (γ : orbits H → EmbeddedLoop E Q) (ψ : orbits H → SpecialCoord J (stdCS (n - 1))) (𝒪 : OrbitData (α.ends δ) J α.data.a α.data.u) (N : ℕ) (Φ : Q → Fin N → ℝ) (𝒜 : Ambient J Φ),
    (∀ P : orbits H, γ P ∈ P.1.reps ∧ (ψ P).loop = (γ P).1) ∧ HasTriv ψ 𝒪 ∧ i = α.indNum 𝒪 (𝒪.c1 𝒜 (isSmoothCylMap hl))

variable [CompactSpace Q] [HasProperEmbedding E Q] {R : CRRep δ} {α : Building H 3 (δ.δ 0).δ}

/-- **The index formula** for the section `∂̄_J̃` on the space of stable buildings. -/
theorem index_formula (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {i : ℤ} : HasInd R α i ↔ ∃ hl : ∀ m, α.IsLevel δ m, α.HasIndexNumber hl i := by
  have hF := (isTameFredholm_rep hn hR).1
  constructor
  · intro h
    have hl := h.isLevel hF
    obtain ⟨γ, ψ, hψ⟩ := SFT.Glue.exists_trivs J
    obtain ⟨N, Φ, ⟨𝒜⟩⟩ := exists_ambient_some J
    obtain ⟨𝒪, h𝒪⟩ := Building.exists_hasTriv hl hψ
    exact ⟨hl, γ, ψ, 𝒪, N, Φ, 𝒜, hψ, h𝒪, (hasInd_iff hn hR hF hl hψ h𝒪 𝒜).1 h⟩
  · rintro ⟨hl, γ, ψ, 𝒪, N, Φ, 𝒜, hψ, h𝒪, h⟩
    exact (hasInd_iff hn hR hF hl hψ h𝒪 𝒜).2 h

/-- The number does not depend on the choices. -/
theorem Building.HasIndexNumber.unique (hn : 2 ≤ n) {hl : ∀ m, α.IsLevel δ m} {i j : ℤ} (h : α.HasIndexNumber hl i) (h' : α.HasIndexNumber hl j) : i = j := by
  obtain ⟨R, hR⟩ := Quotient.exists_rep (dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
  exact HasInd.unique (isTameFredholm_rep hn hR).1 hl ((index_formula hn hR).2 ⟨hl, h⟩) ((index_formula hn hR).2 ⟨hl, h'⟩)

/-- **The dimension of the solutions**: the points over `α` lie in the part of index `i - 1`, if and only if `i` is the number of the index formula. -/
theorem mem_indexPart_iff_hasIndexNumber (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hl : ∀ m, α.IsLevel δ m) {x : R.S.A.Obj} (hx : R.g x = buildingClass δ α) {i : ℤ} :
    x ∈ indexPart R.S.A R.F (i - 1) ↔ α.HasIndexNumber hl i := by
  obtain ⟨hF, hft⟩ := isTameFredholm_rep hn hR
  have hs := mem_smoothSet_of_isLevel hl hx
  rw [mem_indexPart_iff (admitsBumpFunctions_rep R) hft hs]
  constructor
  · intro h
    obtain ⟨_, h1⟩ := (index_formula hn hR).1 ⟨x, hx, h⟩
    exact h1
  · rintro ⟨γ, ψ, 𝒪, N, Φ, 𝒜, hψ, h𝒪, rfl⟩
    exact (isIndexAt_iff hn hR hF hl hψ h𝒪 𝒜 hx).2 rfl

/-- Every building of all classes has an index. -/
theorem exists_hasInd (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hl : ∀ m, α.IsLevel δ m) : ∃! i, HasInd R α i := by
  have hF := (isTameFredholm_rep hn hR).1
  obtain ⟨γ, ψ, hψ⟩ := SFT.Glue.exists_trivs J
  obtain ⟨N, Φ, ⟨𝒜⟩⟩ := exists_ambient_some J
  obtain ⟨𝒪, h𝒪⟩ := Building.exists_hasTriv hl hψ
  exact ⟨_, hasInd_indNum hn hR hF hl hψ h𝒪 𝒜, fun _ h => (hasInd_iff hn hR hF hl hψ h𝒪 𝒜).1 h⟩

open Ellipsoid in
/-- **An example**: over the ellipsoid `S³` with an irrational parameter there are weights, a representative of `∂̄_J̃` and a stable building with an index, which is the number of the index formula. -/
theorem exists_index_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) : ∃ (δ : WeightSequence (ellCJ hb)) (R : CRRep δ) (α : Building (ellSH hb) 3 (δ.δ 0).δ) (hl : ∀ m, α.IsLevel δ m) (i : ℤ),
    ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions ∧ HasInd R α i ∧ α.HasIndexNumber hl i := by
  obtain ⟨δ, -, -, -, -, -, z, -⟩ := perturbation_hypotheses_ellipsoid hb hirr
  obtain ⟨R, hR⟩ := Quotient.exists_rep (dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
  obtain ⟨x₀, -⟩ := surjective_g R z
  obtain ⟨x, -, hs⟩ := R.S.A.X.PObj.dense_smoothSet.inter_open_nonempty _ isOpen_univ ⟨x₀, mem_univ _⟩
  obtain ⟨T⟩ := ChartTriv.nonempty R x
  have hl := fun m => T.isLevel_of_smooth T.mem hs m
  obtain ⟨i, hi, -⟩ := exists_hasInd le_rfl hR hl
  obtain ⟨_, h⟩ := (index_formula le_rfl hR).1 hi
  exact ⟨δ, R, T.bld x, hl, i, hR, hi, h⟩

end SFT
