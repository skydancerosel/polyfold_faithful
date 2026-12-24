import GWMemoir.General.TopologyFaithful
import GWMemoir.General.EveryStableMap
import GWMemoir.General.GoodFamilyClass
import GWMemoir.P1Hi12

/-!
# The polyfold structure on the space of stable maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.6, Theorem 1.7, §3.3–§3.5
(Theorems 3.22, 3.27, 3.35).

Let `(Q, ω)` be a closed symplectic manifold of positive dimension, `0 < δ₀ < δ₁ < ⋯ < 2π`, and `Z` the space of the
isomorphism classes of stable maps with `m` marked points, of class `(3, δ₀)`.  The good uniformizing families form
a uniformizer construction (`goodUniformizers`).

* `secondCountable_goodUniformizer`: the parameter sets `O` are second countable.
* `CountableGoodCover`: countably many good uniformizing families cover `Z` (Lemma 3.34).
* **`polyfoldData_goodUniformizers`**: from Theorem 3.13 (`Thm313`, `CSClosed`) and the countable cover, all the
  conditions of `PolyfoldData` hold; so `PolyfoldData.polyfold`, `.theorem_3_22`, `.metrizable` apply to `Z`.
* `typeClasses g A`: the subset `Z_{g,m,A}` of `Z`; **`isClopen_typeClasses`**: it is open and closed;
  `disjoint_typeClasses`, `iUnion_typeClasses`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ}

/-! ## 1. The conditions of the polyfold structure -/

/-- The parameter set `O` of a good uniformizing family is second countable. -/
theorem secondCountable_goodUniformizer (Ψ : (goodUniformizers om m δ).Unif) :
    SecondCountableTopology Ψ.1.O := by
  obtain ⟨_, a, -, α, D, -, o, β, hβ, hT, V, rfl⟩ := Ψ
  have : SecondCountableTopology (D.ParSp 0) := p1hi_secondCountable _
  exact (Homeomorph.ulift (X := V.dom)).isInducing.secondCountableTopology

variable (om m δ) in
/-- **Countably many good uniformizing families cover the space of stable maps** (proof of Lemma 3.34). -/
def CountableGoodCover : Prop :=
  ∃ 𝒞 : Set (goodUniformizers om m δ).Unif, 𝒞.Countable ∧
    ∀ z : (stableMaps om m δ).OrbitSpace, ∃ Ψ ∈ 𝒞, ∃ q : Ψ.1.O, (stableMaps om m δ).π (Ψ.1.obj q) = z

/-- **The space of stable maps satisfies the conditions of a polyfold structure**: Theorem 3.22 and the
effectiveness are proved in `GWMemoir.General.TopologyClosure` and `GWMemoir.General.TopologyFaithful`. -/
theorem polyfoldData_goodUniformizers [Nontrivial E] {CS : CSPred (goodUniformizers om m δ)}
    (hB : (goodUniformizers om m δ).HasClassUniformizers) (H : Thm313 (goodUniformizers om m δ) CS)
    (hCS : CSClosed (goodUniformizers om m δ) CS) (hc : CountableGoodCover m om δ) :
    PolyfoldData (goodUniformizers om m δ) CS where
  cover := hB
  compatible := H
  germs := hCS
  imageClosed := imageClosed_goodUniformizers
  countable := let ⟨𝒞, h1, h2⟩ := hc; ⟨𝒞, h1, fun Ψ _ => secondCountable_goodUniformizer Ψ, h2⟩
  faithful := isTangentFaithfulAt_goodUniformizers

/-! ## 2. The parts `Z_{g,m,A}` -/

variable (om m) in
/-- **The subset `Z_{g,m,A}`** of the classes of arithmetic genus `g` and homology class `A`. -/
def typeClasses (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (g : ℤ) (A : Module.Dual ℝ (DeRhamH2 E Q)) :
    Set (stableMaps om m δ).OrbitSpace :=
  {z | ∃ a : (stableMaps om m δ).Obj, (stableMaps om m δ).π a = z ∧ HasInvariants h0 h1 g A a.1}

lemma mem_typeClasses {h0 : 0 < δ 0} {h1 : δ 0 < 2 * Real.pi} {g : ℤ}
    {A : Module.Dual ℝ (DeRhamH2 E Q)} {a : (stableMaps om m δ).Obj} :
    (stableMaps om m δ).π a ∈ typeClasses m om h0 h1 g A ↔ HasInvariants h0 h1 g A a.1 := by
  refine ⟨?_, fun h => ⟨a, rfl, h⟩⟩
  rintro ⟨b, hb, h⟩
  obtain ⟨F⟩ := (namedCategory_π_eq_iff le_rfl _ _).1 hb
  exact (hasInvariants_iso F).1 h

/-- `Z` is the union of the sets `Z_{g,m,A}`. -/
theorem iUnion_typeClasses (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) :
    ⋃ (g : ℤ) (A : Module.Dual ℝ (DeRhamH2 E Q)), typeClasses m om h0 h1 g A = univ := by
  refine eq_univ_of_forall fun z => ?_
  obtain ⟨a, rfl⟩ := (stableMaps om m δ).toGroupoidStr.surjective_π z
  exact mem_iUnion₂.2 ⟨_, _, mem_typeClasses.2 ⟨rfl, rfl⟩⟩

/-- The sets `Z_{g,m,A}` are mutually disjoint. -/
theorem disjoint_typeClasses {h0 : 0 < δ 0} {h1 : δ 0 < 2 * Real.pi} {g g' : ℤ}
    {A A' : Module.Dual ℝ (DeRhamH2 E Q)} (h : (g, A) ≠ (g', A')) :
    Disjoint (typeClasses m om h0 h1 g A) (typeClasses m om h0 h1 g' A') := by
  refine disjoint_left.2 fun z hz hz' => h ?_
  obtain ⟨a, rfl⟩ := (stableMaps om m δ).toGroupoidStr.surjective_π z
  have e1 := mem_typeClasses.1 hz
  have e2 := mem_typeClasses.1 hz'
  exact Prod.ext (e1.1.symm.trans e2.1) (e1.2.symm.trans e2.2)

/-- Along a good uniformizing family the invariants are constant. -/
theorem hasInvariants_unif_iff (h22 : Theorem_2_2 Unit) (h213 : Theorem_2_13 Unit .exponential)
    (h219 : Theorem_2_19 Unit .exponential) {h0 : 0 < δ 0} {h1 : δ 0 < 2 * Real.pi} {g : ℤ}
    {A : Module.Dual ℝ (DeRhamH2 E Q)} (Ψ : (goodUniformizers om m δ).Unif) (q q' : Ψ.1.O) :
    HasInvariants h0 h1 g A (Ψ.1.obj q).1 ↔ HasInvariants h0 h1 g A (Ψ.1.obj q').1 := by
  obtain ⟨_, a, -, α, D, -, o, β, hβ, hT, V, rfl⟩ := Ψ
  exact (GoodData.hasInvariants_fam hT _ h22 h213 h219).trans
    (GoodData.hasInvariants_fam hT _ h22 h213 h219).symm

/-- **`Z_{g,m,A}` is open and closed in `Z`.** -/
theorem isClopen_typeClasses (h22 : Theorem_2_2 Unit) (h213 : Theorem_2_13 Unit .exponential)
    (h219 : Theorem_2_19 Unit .exponential) {CS : CSPred (goodUniformizers om m δ)}
    (hB : (goodUniformizers om m δ).HasClassUniformizers) (H : Thm313 (goodUniformizers om m δ) CS)
    (h0 : 0 < δ 0) (h1 : δ 0 < 2 * Real.pi) (g : ℤ) (A : Module.Dual ℝ (DeRhamH2 E Q)) :
    @IsClopen _ (orbitTop H hB) (typeClasses m om h0 h1 g A) := by
  let _inst := orbitTop H hB
  -- a set which contains with a member of a family the whole family is open
  have key : ∀ S : Set (stableMaps om m δ).OrbitSpace,
      (∀ (Ψ : (goodUniformizers om m δ).Unif) (q q' : Ψ.1.O),
        (stableMaps om m δ).π (Ψ.1.obj q) ∈ S → (stableMaps om m δ).π (Ψ.1.obj q') ∈ S) → IsOpen S := by
    intro S hS
    refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    obtain ⟨Ψ, q, rfl⟩ := exists_unif_eq hB z
    refine mem_of_superset ((isOpen_image_orbitTop H hB Ψ isOpen_univ).mem_nhds ⟨q, mem_univ _, rfl⟩) ?_
    rintro _ ⟨q', -, rfl⟩
    exact hS Ψ q q' hz
  refine ⟨⟨key _ fun Ψ q q' hq hq' => hq ?_⟩, key _ fun Ψ q q' hq => ?_⟩
  · exact mem_typeClasses.2 ((hasInvariants_unif_iff h22 h213 h219 Ψ q' q).1 (mem_typeClasses.1 hq'))
  · exact mem_typeClasses.2 ((hasInvariants_unif_iff h22 h213 h219 Ψ q q').1 (mem_typeClasses.1 hq))

end GWMemoir.General
