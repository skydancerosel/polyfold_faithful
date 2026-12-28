import SFT.Building.InterleaveConv
import SFT.Building.InterleaveGlueIso
import SFT.Building.InterleaveCylinders
import SFT.Building.InterleaveChain
import SFT.Perturbation.InterleaveSteps
import SFT.Perturbation.ModuliCompactOf

/-!
# The interleaving of limits

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4, 12.3 and 18.1; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory* (arXiv math/0308183), Chapters 8 and 9.

* **`piecesInterleaveOne`**: let `α_i` be buildings of one class with one floor whose trivial cylinders are holomorphic, and let their pieces converge in the space of buildings to buildings `y_c` with holomorphic trivial cylinders. Then the `α_i` converge to a building whose pieces are pieces of the `y_c`.
  The pieces need not be holomorphic.
* **`piecesInterleave`**: the same for buildings with any number of floors.
* **`moduliCompact_of_sftCompactness`**: compactness for connected holomorphic buildings gives the compactness of the spaces of holomorphic buildings of all types. The hypothesis is proved for `2 ≤ n`, `sftCompactness` in `SFT/Compactness/CompactnessTheorem.lean`.
* **`productsCompact`**: the statement `ProductsCompact R` on the sets of the products of solutions.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-- **The interleaving of limits for buildings with one floor.** -/
theorem piecesInterleaveOne (δ : WeightSequence J) : PiecesInterleaveOne δ := by
  intro 𝒰 h𝒰 a α h1 h2 h0 K _ e y hy hlim
  obtain ⟨β, hβ⟩ : ∃ β : ℝ → ℝ, IsCutoff β := ⟨_, isCutoff_stdCutoff⟩
  have hK : Nonempty K := by
    obtain ⟨x, -, hx⟩ := (α 0).isBuilding.nontrivial 0 (Nat.zero_le _)
    exact ⟨(e 0).symm (Building.exists_pieceSet hx).choose⟩
  obtain ⟨S, hS, col, hκ⟩ := exists_hasColumns (𝒰 := 𝒰) h1 h2 h0
  obtain ⟨D, hD⟩ := exists_interleaveData h𝒰 (z := fun c i => (α i).piece (e i c)) col hβ (fun c i => Building.top_pieceBuilding le_rfl (δ.δ 0).pos _) hy hlim
  obtain ⟨βs, C₀, hr, hC⟩ := D.exists_base
  obtain ⟨γ, τ, hγ, hread⟩ := D.exists_ifaces_free C₀
  obtain ⟨a₂, u₂, h, hiso⟩ := D.exists_isRead_iso C₀ h0 hr (fun c => (hC c).mono fun i hi => hi.1) (fun c => (hC c).mono fun i hi => hi.2) hκ hγ τ
  obtain ⟨k1, k2, k3⟩ := hread a₂ u₂ h
  obtain ⟨C⟩ := h.exists_famConv k1 k2 k3 hiso
  have ht : Tendsto (fun i => bldClass (α i)) 𝒰 (𝓝 (bldClass (⟨_, D.B, D.hB⟩ : Building H 3 (δ.δ 0).δ))) := C.tendsto_orbitTop hβ D.center (buildingsData δ)
  obtain ⟨i, hi⟩ := (eventually_cls ht).exists
  exact ⟨⟨_, D.B, D.hB⟩, ht, D.cyl, hi.symm.trans (h2 i), .of_forall fun i => (h0 i).le.trans (Nat.zero_le _), hD⟩

/-- **The interleaving of limits.** Buildings of one class with holomorphic trivial cylinders converge if their pieces converge to buildings with holomorphic trivial cylinders; the pieces of the limit are pieces of the limits of the pieces. -/
theorem piecesInterleave (δ : WeightSequence J) : PiecesInterleave δ := (piecesInterleaveOne δ).interleave

/-- **Compactness for connected holomorphic buildings gives compactness for all types**, for `Q` of dimension `2 n - 1`, `n ≥ 2`. -/
theorem moduliCompact_of_sftCompactness {δ : WeightSequence J} (hn : 2 ≤ n) (h : SFTCompactness δ) : ModuliCompact δ := h.moduliCompact hn (piecesInterleave δ)

/-- **Compactness of the products**: if the spaces of holomorphic buildings are compact, then for data of the earlier classes with the properties of the induction the set of the products of solutions is compact. -/
theorem productsCompact {δ : WeightSequence J} (R : CRRep δ) : ProductsCompact (BClass H) R := productsCompact_of_interleave R (piecesInterleave δ).keys

end SFT
