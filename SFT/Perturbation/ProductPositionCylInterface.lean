import SFT.Perturbation.ProductPositionCyl
import SFT.Perturbation.ProductPositionGerm
import SFT.Building.BundleChart

/-!
# Variations of a building along a trivial cylinder: the statement

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 9.3, §18.3.

`X` is a chart at a building, and `p₀` its centre. The variations of `p₀` without gluing at the interfaces are `u ↦ X.var u`, for `u ∈ X.varDom ⊆ X.Var 0`.

* `ChartData.CylValue K v e`: the derivative of the section `K.s` along the variation `v` is at the points of the trivial cylinders the form `e`, in the coordinates of the fibres of the chart (`FormData.fibreEquiv_apply`).
* **`PreChart.Dom.OntoCyl`**: for every trivial cylinder, all pairs of asymptotic constants and all sections of class `(3, δ₀)` over it are variations which do not change the parts without trivial cylinders, and the derivative of the values of the section is given by the linearized
  operator over this cylinder, and is `0` on the other trivial cylinders.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace ChartData

/-- **The derivative of the section along `v` is `e` on the trivial cylinders of the centre**: at a point `z = [y]` of a trivial cylinder, the value of `D(K.s ∘ X.var)(0) v` at `y` is the image of `e(z)` in the coordinates of the fibres. -/
def CylValue {X : ChartData δ} (K : X.CRData) (v : X.Var 0) (e : Building.CylPt (X.glued X.center X.center_mem) → E2 →L[ℝ] ℝ × E) : Prop :=
  ∀ (z : Building.CylPt (X.glued X.center X.center_mem)), ∀ y ∉ (endSystem δ X.hB).pts, pr X.center y = z.1 → ∀ w : E2,
    evF 0 y (scDeriv (E := X.Var) (F := X.Fm) X.varDom (fun u => K.s (X.var u)) 0 v) (shiftJ (NodedSurface.sigma X.Y).j (MultiDisks.withK (X.str X.center)).j y w) =
      embC X.L.emb J.Jtilde ((X.glued X.center X.center_mem).data.u z.1) (e z (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar X.center.1) (X.𝓕.agrees_parO X.center) y w))

end ChartData

variable {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {L : BaseLoops B N} {R : TargetProj L}
  {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}

/-- **Everything on the trivial cylinders is a variation with fixed pieces.** For every datum `d` on a trivial cylinder of the centre there is a variation `v` such that

* `D g_c(0) v = 0` for the variations `g_c` of all parts without trivial cylinders;
* the derivative of the values of the section along `v` consists of the values of the linearized operator at `d`. -/
def PreChart.Dom.OntoCyl {D : PreChart δ B hB L R} {β : ℝ → ℝ} {hβ : IsCutoff β} (S : D.Dom hβ) (K : (D.chart S).CRData) (𝒜 : Ambient J Φ) : Prop :=
  ∀ d : Building.CylDatum ((D.chart S).glued (D.chart S).center (D.chart S).center_mem) 𝒜, ∃ v : (D.chart S).Var 0,
    (∀ (I' : Type) (_ : Fintype I') (Y' : I' → NodalSurface 0) (C : BuildingData H (NodedSurface.sigma Y')) (hC : C.IsBuilding 3 (δ.δ 0).δ) (ε : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S) (𝔮 : D.Part hC ε) (S' : 𝔮.D'.Dom hβ),
      scDeriv (E := (D.chart S).Var) (F := (𝔮.D'.chart S').Sp) (𝔮.varbDom S S') (𝔮.varb S S') 0 v = 0) ∧
    ∃ e, (D.chart S).CylValue K v e ∧ d.IsValue fun z => hatV E Φ (((D.chart S).glued (D.chart S).center (D.chart S).center_mem).data.u z.1) ∘L e z

/-- **The statement which is needed on the trivial cylinders**: `OntoCyl` for every chart with a natural family of domains, at a centre which has all levels and which is holomorphic on its trivial cylinders. -/
def OntoCylStatement (𝒜 : Ambient J Φ) : Prop :=
  ∀ (I : Type) (_ : Fintype I) (Y : I → NodalSurface 0) (B : BuildingData H (NodedSurface.sigma Y)) (hB : B.IsBuilding 3 (δ.δ 0).δ) (N : ℕ) (L : BaseLoops B N) (R : TargetProj L) (D : PreChart δ B hB L R) (β : ℝ → ℝ) (hβ : IsCutoff β) (S : D.Dom hβ)
    (K : (D.chart S).CRData) (ρ : ℝ), D.𝓕.IsNat ρ → (D.chart S).IsFull → (∀ m, ((D.chart S).glued (D.chart S).center (D.chart S).center_mem).IsLevel δ m) →
    (∀ z, ((D.chart S).glued (D.chart S).center (D.chart S).center_mem).data.IsTrivialCyl z → ((D.chart S).glued (D.chart S).center (D.chart S).center_mem).crSection δ z = 0) → S.OntoCyl K 𝒜

end SFT
