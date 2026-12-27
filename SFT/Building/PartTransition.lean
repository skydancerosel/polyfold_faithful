import SFT.Building.TransitionMember
import SFT.Building.Pieces

/-!
# The part of a glued building: the statement of the transition

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4, Theorem 3.12 and Lecture 8.4.

Let `X` be the data of a chart at a building `b`, `W` a part of `b` with the floors `l, …, h`, and `p` a parameter for which the interfaces directly below the floor `l` and directly above the floor `h` are
not glued. The points of the glued building `Ψ(p)` which come from `W` form a part of `Ψ(p)`.

* `ChartData.uncut X l h`: the parameters with `r ≥ 0` for which these two interfaces are not glued.
* `ChartData.partSet X W p`: the points of `Ψ(p)` which come from `W`.
* **`ChartData.HasPartTransition`**: near the centre this part is a glued building of every chart `X'` at the part of `b`, for parameters which are continuous at the centre. This file contains the statement only.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace ChartData

variable (X : ChartData δ)

/-- **The parameters for which the floors `l, …, h` are separated from the others**: `r ≥ 0`, and `r = 0` at the interface between the floors `l - 1` and `l` and at the one between `h` and `h + 1`. -/
def uncut (l h : ℕ) : Set (X.Sp 0) := {p | (∀ m, 0 ≤ p.1.1 m) ∧ ∀ m : Fin X.B.top, (m : ℕ) + 1 = l ∨ (m : ℕ) = h → p.1.1 m = 0}

/-- The points of the glued surface which come from `W`. -/
def partSet (W : Set (NodedSurface.sigma X.Y).S) (p : X.Sp 0) : Set (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p)).S :=
  X.pr p '' (W ∩ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1))

/-- **The part of a glued building is a glued building of a chart at the part of the centre.** `W` is a part of the building `b` at the centre of `X` with the floors `l, …, h`, and `X'` a chart at the building `b|_W`.
There is a map `f`, which maps the centre to the centre and is continuous there on the parameters for which the floors `l, …, h` are separated from the others, such that for all these `p` near the centre the
points of `Ψ(p)` over `W` are a part of `Ψ(p)`, `f(p) ∈ O'`, and this part is isomorphic to `Ψ'(f(p))`. -/
def HasPartTransition : Prop :=
  ∀ {W : Set (NodedSurface.sigma X.Y).S} {l h : ℕ} (hW : (bld X.hB).data.IsPart W l h) (X' : ChartData δ),
    Building.Iso ((bld X.hB).restrict le_rfl (δ.δ 0).pos hW) (bld X'.hB) →
    ∃ f : X.Sp 0 → X'.Sp 0, f X.center = X'.center ∧ ContinuousWithinAt f (X.uncut l h) X.center ∧
      ∀ᶠ p in 𝓝 X.center, ∀ hp : p ∈ X.O, p ∈ X.uncut l h →
        ∃ (hp' : f p ∈ X'.O) (hWp : (glued p hp).data.IsPart (X.partSet W p) (floorIndex p.1.1 l) (floorIndex p.1.1 h)),
          Nonempty (Building.Iso ((glued p hp).restrict le_rfl (δ.δ 0).pos hWp) (X'.glued (f p) hp'))

/-- The centre is one of these parameters. -/
theorem center_mem_uncut (l h : ℕ) : X.center ∈ X.uncut l h := ⟨fun _ => le_rfl, fun _ _ => rfl⟩

end ChartData

end SFT
