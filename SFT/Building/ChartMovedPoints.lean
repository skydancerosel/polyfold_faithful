import SFT.Building.MovedPoints
import SFT.Building.ChartData
import SFT.Building.LimitFamily

/-!
# The moved points for two charts of the space of buildings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 10; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13.

* **`ChartData.exists_movedPoints`**: for the data `X`, `X'` of two charts, points `p₀ ∈ O`, `p₀' ∈ O'`, which need not be the centres, and an isomorphism `Φ₀ : Ψ(p₀) → Ψ'(p₀')`, the moved points `x(p)`
  and the isomorphisms `φ_p`, `p` near `p₀`, exist, with `φ_{p₀} = φ₀`.
* `ChartData.exists_movedPoints_center`: there are such data for every building over a closed manifold.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

namespace ChartData

variable [T2Space Q] {δ : WeightSequence J} {X X' : ChartData δ}

/-- The number of the marked points is finite. -/
instance finite_marks (c : X.I) : Finite (markedPieces X.B X.P c).marks := (X.𝓕.T.isUniformizing c).adm.finite

theorem isProperEmbedding [CompactSpace Q] (X : ChartData δ) : IsProperEmbedding E X.L.emb := .of_compactSpace X.L.smooth X.L.embedding.injective X.L.immersion

/-- The map of `p ∈ O` satisfies the constraints. -/
theorem sat {p : X.Sp 0} (hp : p ∈ X.O) : X.K.Sat X.L X.hB p.1.2.2 := by
  obtain ⟨⟨-, -, h1, -, h2⟩, -⟩ := mem_O_iff.1 hp
  have h3 := Constraints.sat_kap h1
  rwa [h2] at h3

theorem anchor_off (X : ChartData δ) : ∀ i, ∀ υ ∈ X.A.Υ i, υ.2 ∉ (X.𝓕.S.G υ.1).𝒟.union := X.𝓕.anchor_notMem_union X.hB fun i x hx => (X.anchor_spec i x hx).2

/-- The values of the map of `Ψ(p)` lie in `ℝ × Q`. -/
theorem glueMap_mem {p : X.Sp 0} (hp : p ∈ X.O) : ∀ ζ ∉ (glueBuilding X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO p) p.1).punct, (glueMap X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO p) p.1 ζ).2 ∈ range X.L.emb :=
  glueMap_mem_of_tgt_eq (X.𝓕.agrees_parO p) (tgtDom_of_mem hp) (mem_O_iff.1 hp).1.2.2.2.1

/-- **An isomorphism `Φ₀ : Ψ(p₀) → Ψ'(p₀')`** as an isomorphism of the members of the families; `Θ` is any map with `Θ(q) = q` for `q ∈ Q`, in the two embeddings. -/
theorem exists_startIso {Θ : RN X.N → RN X'.N} (hΘ : ∀ q, Θ (X.L.emb q) = X'.L.emb q) {p₀ : X.Sp 0} {p₀' : X'.Sp 0} (hp : p₀ ∈ X.O) (hp' : p₀' ∈ X'.O) (Φ₀ : Building.Iso (X.glued p₀ hp) (X'.glued p₀' hp')) :
    ∃ S : StartIso X.𝓕 X'.𝓕 X.L X'.L X.β X'.β Θ p₀ p₀', ∀ c y c' y', Φ₀.φ.φ (X.pr p₀ ⟨c, y⟩) = X'.pr p₀' ⟨c', y'⟩ ↔ S.ψ.φ (X.𝓕.T.pr (X.𝓕.parO p₀) c y) = X'.𝓕.T.pr (X'.𝓕.parO p₀') c' y' :=
  BuildingFamily.exists_startIso X.hβ X'.hβ hΘ (mem_glueDom hp) (mem_glueDom hp') (goodAt hp).param (goodAt hp').param (isBuilding hp) (isBuilding hp') (glueMap_mem hp) (glueMap_mem hp') Φ₀

theorem pts_subset (X : ChartData δ) : ↑X.K.pts ⊆ X.P := X.pts_eq.le

/-- **The moved points exist** for every isomorphism `Φ₀ : Ψ(p₀) → Ψ'(p₀')`, `p₀ ∈ O`, `p₀' ∈ O'`. -/
theorem exists_movedPoints [CompactSpace Q] [∀ c, Fintype (markedPieces X'.B X'.P c).marks] {p₀ : X.Sp 0} {p₀' : X'.Sp 0} (hp : p₀ ∈ X.O) (hp' : p₀' ∈ X'.O)
    (Φ₀ : Building.Iso (X.glued p₀ hp) (X'.glued p₀' hp')) :
    ∃ (Θ : RN X.N → RN X'.N) (S : StartIso X.𝓕 X'.𝓕 X.L X'.L X.β X'.β Θ p₀ p₀') (D : MoveData S), ContDiff ℝ ∞ Θ ∧ (∀ q, Θ (X.L.emb q) = X'.L.emb q) ∧
      (∀ c y c' y', Φ₀.φ.φ (X.pr p₀ ⟨c, y⟩) = X'.pr p₀' ⟨c', y'⟩ ↔ S.ψ.φ (X.𝓕.T.pr (X.𝓕.parO p₀) c y) = X'.𝓕.T.pr (X'.𝓕.parO p₀') c' y') ∧
      Nonempty (MovedPoints D X'.K X'.pts_subset) := by
  obtain ⟨Θ, -, h1, -, h2, -⟩ := exists_contDiff_change X.isProperEmbedding X'.isProperEmbedding
  obtain ⟨S, h3⟩ := exists_startIso h2 hp hp' Φ₀
  obtain ⟨D⟩ := exists_moveData S
  obtain ⟨M, -⟩ := D.exists_movedPoints X'.pts_subset X.hβ X'.hβ h1 (.of_mem (mem_glueDom hp)) (goodAt hp).param (.of_mem (mem_glueDom hp')) (goodAt hp') X'.anchor_off (sat hp')
    (G := fun _ => True) (Eventually.of_forall fun _ => trivial)
  exact ⟨Θ, S, D, h1, h2, h3, ⟨M⟩⟩

/-- **Such data exist for every building over a closed manifold**: two sets of data for the charts at `α` and an isomorphism of the glued buildings at the centres. -/
theorem exists_movedPoints_center [CompactSpace Q] (δ : WeightSequence J) (α : Building H 3 (δ.δ 0).δ) {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β') :
    ∃ X X' : ChartData δ, X.β = β ∧ X'.β = β' ∧ Nonempty (Building.Iso (X.glued X.center X.center_mem) (X'.glued X'.center X'.center_mem)) := by
  obtain ⟨X, h1, ⟨e⟩, -⟩ := α.exists_chartData δ hβ
  obtain ⟨X', h1', ⟨e'⟩, -⟩ := α.exists_chartData δ hβ'
  obtain ⟨f, -⟩ := X.exists_isoCenter
  obtain ⟨f', -⟩ := X'.exists_isoCenter
  exact ⟨X, X', h1, h1', ⟨((f.symm.trans e).trans e'.symm).trans f'⟩⟩

end ChartData

end SFT
