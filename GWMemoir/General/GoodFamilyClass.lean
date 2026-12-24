import GWMemoir.General.GoodFamily
import GWMemoir.General.GluedMapHomology
import GWMemoir.General.ArithmeticGenus
import GWMemoir.General.DeformationStable

/-!
# The genus and the homology class of the members of a good uniformizing family

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.1 and §3.1: the space `Z` of
stable curves is the disjoint union of the sets `Z_{g,m,A}` of the classes with arithmetic genus `g`,
`m` marked points and homology class `A`.  A good uniformizing family centred at `α` consists of stable
maps with the invariants of `α`.  The number of marked points is part of the type of `α_q`.

* `GoodData.arithGenus_fam`: the arithmetic genus of the domain of `α_q` is that of `α`; the theorems
  of Chapter 2 which the memoir cites are hypotheses, as in `arithGenus_glue`.
* **`GoodData.homologyClass_fam`**: `[α_q] = [α]`.
* `HasInvariants g A α`: `α` has the arithmetic genus `g` and the class `A`; `hasInvariants_iso`;
  **`GoodData.hasInvariants_fam`**, `GoodData.hasInvariants_of_iso_fam`: a stable map isomorphic to a
  member of the family has the invariants of the centre.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {om : SymplecticForm E Q}

/-- **The set `Z_{g,m,A}`**: the arithmetic genus of the domain is `g`, and the class is `A`. -/
def HasInvariants {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 2 * Real.pi) (g : ℤ)
    (A : Module.Dual ℝ (DeRhamH2 E Q)) (α : StableMap om m 3 δ) : Prop :=
  α.dom.arithGenus = g ∧ StableMap.homologyClass le_rfl h0 h1.le α = A

/-- Isomorphic stable maps have the same invariants. -/
theorem hasInvariants_iso {δ : ℝ} {h0 : 0 < δ} {h1 : δ < 2 * Real.pi} {g : ℤ}
    {A : Module.Dual ℝ (DeRhamH2 E Q)} {α α' : StableMap om m 3 δ} (f : StableMap.Iso α α') :
    HasInvariants h0 h1 g A α ↔ HasInvariants h0 h1 g A α' := by
  rw [HasInvariants, HasInvariants, arithGenus_iso f.φ, StableMap.homologyClass_iso le_rfl h0 h1.le f]

variable {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)}

namespace GoodData

variable {D : GoodData α} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}
  (hT : SmallDiskStructure.TorusConstituents α.dom) (q : D.params o hβ)

/-- **The arithmetic genus of `S_a` is that of `S`.** -/
theorem arithGenus_fam (h22 : Theorem_2_2 Unit) (h213 : Theorem_2_13 Unit .exponential)
    (h219 : Theorem_2_19 Unit .exponential) : (fam hT q).dom.arithGenus = α.dom.arithGenus :=
  arithGenus_glue h22 (prop_2_7 Unit) h213 h219 α.dom D.𝒟 (gl q) (str q) (agreesOn_str q)

/-- **`α_q` represents the class of `α`.** -/
theorem homologyClass_fam : StableMap.homologyClass le_rfl D.centre.pos (D.centre.lt 0).le (fam hT q) =
    StableMap.homologyClass le_rfl D.centre.pos (D.centre.lt 0).le α :=
  homologyClass_gluedStableMap D.centre.pos (D.centre.lt 0) hβ hT (glueAdmissible q)

/-- **The good uniformizing family of `α ∈ Z_{g,m,A}` stays in `Z_{g,m,A}`.** -/
theorem hasInvariants_fam (h22 : Theorem_2_2 Unit) (h213 : Theorem_2_13 Unit .exponential)
    (h219 : Theorem_2_19 Unit .exponential) {g : ℤ} {A : Module.Dual ℝ (DeRhamH2 E Q)} :
    HasInvariants D.centre.pos (D.centre.lt 0) g A (fam hT q) ↔
      HasInvariants D.centre.pos (D.centre.lt 0) g A α := by
  rw [HasInvariants, HasInvariants, arithGenus_fam hT q h22 h213 h219, homologyClass_fam]

/-- A stable map which is isomorphic to a member of the family has the invariants of the centre. -/
theorem hasInvariants_of_iso_fam (h22 : Theorem_2_2 Unit) (h213 : Theorem_2_13 Unit .exponential)
    (h219 : Theorem_2_19 Unit .exponential) {g : ℤ} {A : Module.Dual ℝ (DeRhamH2 E Q)}
    {γ : StableMap om m 3 (δ 0)} (f : StableMap.Iso γ (fam hT q)) :
    HasInvariants D.centre.pos (D.centre.lt 0) g A γ ↔
      HasInvariants D.centre.pos (D.centre.lt 0) g A α :=
  (hasInvariants_iso f).trans (hasInvariants_fam hT q h22 h213 h219)

end GoodData

end GWMemoir.General
