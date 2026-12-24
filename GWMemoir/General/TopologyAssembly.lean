import GWMemoir.General.TopologyCountableCover
import GWMemoir.General.GenusTorus

/-!
# The space of stable maps as a polyfold

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.6, Theorem 1.7, Theorems 3.22, 3.27, 3.35.

Let `(Q, ω)` be a closed symplectic manifold of positive dimension and `0 < δ₀ < δ₁ < ⋯ < 2π`.  The hypotheses are the
memoir's Theorem 2.2 and Theorem 2.13 on stable noded surfaces with unordered marked points, and Theorem 3.13 for the
good uniformizing families, as the statements `Thm313` and `CSClosed` on the germs of the transition maps.

* `hasClassUniformizers_stableMaps`, `countableGoodCover_stableMaps`: Proposition 3.10 and Lemma 3.34.
* **`polyfoldData_stableMaps`**: the conditions of a polyfold structure.
* **`stableMaps_polyfold`**: Theorem 1.6; `stableMaps_theorem_3_22`: Theorem 3.22.
* **`isClopen_typeClasses_stableMaps`**: the subsets `Z_{g,m,A}` are open and closed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [CompactSpace Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ}

/-- **Proposition 3.10**: every stable map is a member of a good uniformizing family. -/
theorem hasClassUniformizers_stableMaps (h213 : Theorem_2_13 Unit .exponential) (h0 : 0 < δ 0)
    (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi) : (goodUniformizers om m δ).HasClassUniformizers :=
  hasClassUniformizers_goodUniformizers h213 h0 hmono hlt fun γ => SmallDiskStructure.torusConstituents γ.dom

/-- **Lemma 3.34**: countably many good uniformizing families cover the space of stable maps. -/
theorem countableGoodCover_stableMaps (h22 : Theorem_2_2 Unit) (h213 : Theorem_2_13 Unit .exponential)
    (h0 : 0 < δ 0) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi) : CountableGoodCover m om δ :=
  countableGoodCover h22 h213 h0 hmono hlt fun γ => SmallDiskStructure.torusConstituents γ.dom

/-- **The good uniformizing families satisfy the conditions of a polyfold structure.** -/
theorem polyfoldData_stableMaps [Nontrivial E] (h22 : Theorem_2_2 Unit) (h213 : Theorem_2_13 Unit .exponential)
    (h0 : 0 < δ 0) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
    {CS : CSPred (goodUniformizers om m δ)} (H : Thm313 (goodUniformizers om m δ) CS)
    (hCS : CSClosed (goodUniformizers om m δ) CS) : PolyfoldData (goodUniformizers om m δ) CS :=
  polyfoldData_goodUniformizers (hasClassUniformizers_stableMaps h213 h0 hmono hlt) H hCS
    (countableGoodCover_stableMaps h22 h213 h0 hmono hlt)

/-- **Theorem 1.6 (Theorem 3.35)**: the space of the isomorphism classes of stable maps, with its natural topology, is
metrizable and second countable; the good uniformizing families define a polyfold class on it, which is effective and
has (ZHOU); the isotropy groups of its models are the automorphism groups of the stable maps. -/
theorem stableMaps_polyfold [Nontrivial E] (h22 : Theorem_2_2 Unit) (h213 : Theorem_2_13 Unit .exponential)
    (h0 : 0 < δ 0) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
    {CS : CSPred (goodUniformizers om m δ)} (H : Thm313 (goodUniformizers om m δ) CS)
    (hCS : CSClosed (goodUniformizers om m δ) CS) :
    let D := polyfoldData_stableMaps h22 h213 h0 hmono hlt H hCS
    @TopologicalSpace.MetrizableSpace (stableMaps om m δ).OrbitSpace (orbitTop D.compatible D.cover) ∧
    @SecondCountableTopology (stableMaps om m δ).OrbitSpace (orbitTop D.compatible D.cover) ∧
    D.construction.IsZhou ∧ D.construction.IsEffective ∧
    Nonempty (PolyfoldClass D.gct.toGroupoidStr.OrbitSpace) ∧
    (∀ (ι : Type 1) (Ψ : ι → D.construction.Unif) (x : D.construction.ModelObj Ψ),
      Nonempty ((D.construction.modelEpGroupoid Ψ).Isotropy x ≃*
        (stableMaps om m δ).toGroupoidStr.Isotropy (show (stableMaps om m δ).Obj from (Ψ x.1).1.obj x.2))) ∧
    ∀ α : (stableMaps om m δ).Obj, ∃ (Ψ : (goodUniformizers om m δ).Unif) (q : Ψ.1.O),
      (stableMaps om m δ).π (Ψ.1.obj q) = (stableMaps om m δ).π α ∧
        Nonempty (MulAction.stabilizer Ψ.1.G q ≃* (stableMaps om m δ).toGroupoidStr.Isotropy α) :=
  (polyfoldData_stableMaps h22 h213 h0 hmono hlt H hCS).polyfold

/-- **Theorem 3.22** for the good uniformizing families. -/
theorem stableMaps_theorem_3_22 [Nontrivial E] (h22 : Theorem_2_2 Unit) (h213 : Theorem_2_13 Unit .exponential)
    (h0 : 0 < δ 0) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
    {CS : CSPred (goodUniformizers om m δ)} (H : Thm313 (goodUniformizers om m δ) CS)
    (hCS : CSClosed (goodUniformizers om m δ) CS) :
    Theorem_3_22 (goodUniformizers om m δ) (polyfoldData_stableMaps h22 h213 h0 hmono hlt H hCS).T :=
  (polyfoldData_stableMaps h22 h213 h0 hmono hlt H hCS).theorem_3_22

/-- **The subsets `Z_{g,m,A}` of the space of stable maps are open and closed** ; they are disjoint and cover it
(`disjoint_typeClasses`, `iUnion_typeClasses`). -/
theorem isClopen_typeClasses_stableMaps (h22 : Theorem_2_2 Unit) (h213 : Theorem_2_13 Unit .exponential)
    (h219 : Theorem_2_19 Unit .exponential) (h0 : 0 < δ 0) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
    {CS : CSPred (goodUniformizers om m δ)} (H : Thm313 (goodUniformizers om m δ) CS) (g : ℤ)
    (A : Module.Dual ℝ (DeRhamH2 E Q)) :
    @IsClopen _ (orbitTop H (hasClassUniformizers_stableMaps h213 h0 hmono hlt))
      (typeClasses m om h0 (hlt 0) g A) :=
  isClopen_typeClasses h22 h213 h219 _ H h0 (hlt 0) g A

end GWMemoir.General
