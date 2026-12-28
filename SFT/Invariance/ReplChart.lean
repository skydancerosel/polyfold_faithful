import SFT.Invariance.SphereDecomposition
import SFT.Perturbation.CoherentDiscsUnique

/-!
# Pairs of charts for the replacement of the marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 10, 13 and 15.

* `Building.Iso.repl`: an isomorphism `α → β` is an isomorphism of the buildings with constant marked spheres.
* **`ReplChart q p`**: a full chart `X` at `p` and a full chart `X'` at `repl q p`, with a bijection of their surfaces and a map `ρ` of their parameters, such that the building of `X'` at `ρ(x)` is the building of `X` at `x` with the constant map `q` on the marked sphere.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] {δ : WeightSequence J}

namespace Building

variable {α β : Building H 3 (δ.δ 0).δ}

theorem isMarked_iff_of_iso (f : Iso α β) : β.IsMarked ↔ α.IsMarked := ⟨fun h => h.iso f.symm le_rfl (δ.δ 0).pos (δ.δ 0).lt, fun h => h.iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt⟩

theorem mem_replSet_iso (f : Iso α β) {y : α.dom.S} : f.φ.φ y ∈ β.replSet ↔ y ∈ α.replSet := and_congr (isMarked_iff_of_iso f) (mem_sphereSet_iso f)

/-- **An isomorphism `α → β` is an isomorphism of the buildings with constant marked spheres**, with the same map. -/
def Iso.repl (f : Iso α β) (q : Q) : Iso (Building.repl q α) (Building.repl q β) where
  φ := f.φ
  neg := f.neg
  mark := f.mark
  pos := f.pos
  floor := f.floor
  angle := f.angle
  comm_u x hx := by
    by_cases hy : x ∈ α.replSet
    · exact (BuildingData.constOn_u_mem ((mem_replSet_iso f).2 hy)).trans (BuildingData.constOn_u_mem hy).symm
    · exact (BuildingData.constOn_u_notMem fun h1 => hy ((mem_replSet_iso f).1 h1)).trans ((f.comm_u x hx).trans (BuildingData.constOn_u_notMem hy).symm)
  comm_a := by
    obtain ⟨c, hc⟩ := f.comm_a
    refine ⟨c, fun x hx => ?_⟩
    by_cases hy : x ∈ α.replSet
    · have h1 : β.IsMarked := (isMarked_iff_of_iso f).2 hy.1
      have h2 : β.replLevel = α.replLevel + c (α.data.floor x) := by rw [replLevel_of_marked h1, replLevel_of_marked hy.1]; exact sphereLevel_iso hy.1 h1 f hc hy.2
      exact (BuildingData.constOn_a_mem ((mem_replSet_iso f).2 hy)).trans (h2.trans (congrArg (· + c (α.data.floor x)) (BuildingData.constOn_a_mem hy).symm))
    · exact (BuildingData.constOn_a_notMem fun h1 => hy ((mem_replSet_iso f).1 h1)).trans ((hc x hx).trans (congrArg (· + c (α.data.floor x)) (BuildingData.constOn_a_notMem hy).symm))

end Building

/-- **A pair of charts for the replacement of the marked sphere.** -/
structure ReplChart (q : Q) (p : Building H 3 (δ.δ 0).δ) where
  X : ChartData δ
  X' : ChartData δ
  full : X.IsFull
  full' : X'.IsFull
  Φ : Building.Iso p (X.glued X.center X.center_mem)
  Φ' : Building.Iso (repl q p) (X'.glued X'.center X'.center_mem)
  /-- the points of the two surfaces -/
  θ : (NodedSurface.sigma X.Y).S ≃ₜ (NodedSurface.sigma X'.Y).S
  punct : ∀ z, θ z ∈ X'.B.punct ↔ z ∈ X.B.punct
  nodal : ∀ z, θ z ∈ (NodedSurface.sigma X'.Y).nodalPts ↔ z ∈ (NodedSurface.sigma X.Y).nodalPts
  free : ∀ z, θ z ∈ X'.B.neg ∪ X'.B.pos ↔ z ∈ X.B.neg ∪ X.B.pos
  /-- the isomorphisms at the centres correspond to each other -/
  center : ∀ y s, X'.pr X'.center (θ s) = Φ'.φ.φ y ↔ X.pr X.center s = Φ.φ.φ y
  /-- the map of the parameters -/
  ρ : X.Sp 0 → X'.Sp 0
  tendsto : Tendsto ρ (𝓝 X.center) (𝓝 X'.center)
  /-- the building of `X'` at `ρ(x)`, with coordinates of the same size at the free punctures -/
  near : ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O, ∃ (hx' : ρ x ∈ X'.O) (f : Building.Iso (repl q (X.glued x hx)) (X'.glued (ρ x) hx')), (∀ s, f.φ.φ (X.pr x s) = X'.pr (ρ x) (θ s)) ∧
    ∀ (d d' : DiscFam δ) (V : Set (Building H 3 (δ.δ 0).δ)) (σ : ℝ) (β : Building H 3 (δ.δ 0).δ) (Ψ : Building.Iso β (X.glued x hx)), Natural V d' → repl q β ∈ V → ∀ ζ ∈ β.data.neg ∪ β.data.pos, d' (repl q β) ζ = d β ζ → d β ζ = DiscAt.pull Ψ.φ (d (X.glued x hx) (Ψ.φ.φ ζ)) →
      pullDiscs Ψ (normDiscs X d σ x hx) ζ ⊆ pullDiscs ((Ψ.repl q).trans f) (normDiscs X' d' σ (ρ x) hx') ζ

end SFT
