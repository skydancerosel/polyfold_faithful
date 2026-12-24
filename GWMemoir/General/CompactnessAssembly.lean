import GWMemoir.General.CompactnessRefinement
import GWMemoir.General.SolutionSetHolomorphic

/-!
# Compactness of the solution set from Gromov compactness

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, p. 9, Proposition 4.9 and Remark 4.10.

Let `(Q, ω)` be a closed symplectic manifold and `J` an `ω`-compatible almost complex structure.

* **`GeometricConvergence.tendsto_orbitTop`**: geometric convergence of `J`-holomorphic stable maps of a fixed class implies
  convergence of the classes in the natural topology of `Z`; `GeometricConvergence.hasInvariants`: the limit has the same
  arithmetic genus and the same class.
* `area_eq_of_represents`: the symplectic area of a stable map of class `A` is `⟨[ω], A⟩`.
* **`isCompact_holomorphicClasses_of_gromovCompactness`**: the classes of the `J`-holomorphic stable maps in `Z_{g,m,A}` form a
  compact set.
* `isCompact_solutionClasses`: the same for the solutions of `∂̄_J = 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [CompactSpace Q] [T2Space Q]
  {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q} {m : ℕ} {δ : ℕ → ℝ}

/-- **The symplectic area of a stable map of class `A`** is the value of `A` on the class of `ω`. -/
lemma area_eq_of_represents {k : ℕ} (hk : 3 ≤ k) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 2 * Real.pi) {α : StableMap om m k δ}
    {A : Module.Dual ℝ (DeRhamH2 E Q)} (h : StableMap.Represents hk hδ hδ' A α) :
    areaOn α.dom om α.u univ = A (deRhamClass om.toClosed) := by
  rw [areaOn_univ_eq (StableMap.punctAdm hk hδ hδ' α), ← h]; rfl

/-- **Geometric convergence implies convergence in `Z`** for `J`-holomorphic stable maps of a fixed class. -/
theorem GeometricConvergence.tendsto_orbitTop {αs : ℕ → StableMap om m 3 (δ 0)} {α : StableMap om m 3 (δ 0)}
    (G : GeometricConvergence J αs α) (hF : RefinesInFamilies om J m δ) (hJ : IsCompatible om J) (h0 : 0 < δ 0)
    (h1 : δ 0 < 2 * Real.pi) (hαs : ∀ n, IsJHolMap J (αs n).dom (αs n).u) (hα : IsJHolMap J α.dom α.u)
    {A : Module.Dual ℝ (DeRhamH2 E Q)} (hA : ∀ n, StableMap.Represents le_rfl h0 h1.le A (αs n))
    {CS : CSPred (goodUniformizers om m δ)} (hB : (goodUniformizers om m δ).HasClassUniformizers)
    (H : Thm313 (goodUniformizers om m δ) CS) :
    Tendsto (fun n => stableClass (αs n)) atTop (@nhds _ (orbitTop H hB) (stableClass α)) := by
  let _inst := orbitTop H hB
  have hU := isHolSeq_of_represents hJ.isTame le_rfl h0 h1.le hαs hA
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, -, h2⟩ := (G.comp hns).exists_tendsto_orbitTop hF hJ (hU.comp ns) hα hB H
  exact ⟨φ, h2⟩

/-- **The limit of a geometrically convergent sequence in `Z_{g,m,A}` lies in `Z_{g,m,A}`.** -/
theorem GeometricConvergence.hasInvariants {αs : ℕ → StableMap om m 3 (δ 0)} {α : StableMap om m 3 (δ 0)}
    (G : GeometricConvergence J αs α) (hF : RefinesInFamilies om J m δ) (hJ : IsCompatible om J) {h0 : 0 < δ 0}
    {h1 : δ 0 < 2 * Real.pi} (hαs : ∀ n, IsJHolMap J (αs n).dom (αs n).u) (hα : IsJHolMap J α.dom α.u) {g : ℤ}
    {A : Module.Dual ℝ (DeRhamH2 E Q)} (hA : ∀ n, HasInvariants h0 h1 g A (αs n))
    {CS : CSPred (goodUniformizers om m δ)} (hB : (goodUniformizers om m δ).HasClassUniformizers)
    (H : Thm313 (goodUniformizers om m δ) CS) : HasInvariants h0 h1 g A α := by
  let _inst := orbitTop H hB
  have h2 := G.tendsto_orbitTop hF hJ h0 h1 hαs hα (fun n => (hA n).2) hB H
  have h3 : stableClass α ∈ typeClasses m om h0 h1 g A := (isClopen_typeClasses_family hB H h0 h1 g A).1.mem_of_tendsto h2
    (Eventually.of_forall fun n => mem_typeClasses.2 (hA n))
  exact mem_typeClasses.1 h3

/-- **Compactness of the set of the classes of the `J`-holomorphic stable maps in `Z_{g,m,A}`** (p. 9), from Gromov compactness,
the change of the presentation of converging noded surfaces, and the memoir's Theorem 2.13. -/
theorem isCompact_holomorphicClasses_of_gromovCompactness (hJ : IsCompatible om J) {h0 : 0 < δ 0} {h1 : δ 0 < 2 * Real.pi}
    (hG : GromovCompactness om J m h0 h1) (hch : ChangesPresentations om J m) (h213 : Theorem_2_13 Unit .exponential)
    (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi) {CS : CSPred (goodUniformizers om m δ)}
    (D : PolyfoldData (goodUniformizers om m δ) CS) (g : ℤ) (A : Module.Dual ℝ (DeRhamH2 E Q)) :
    @IsCompact _ (orbitTop D.compatible D.cover) ((stableMaps om m δ).π ''
      {a | HasInvariants h0 h1 g A a.1 ∧ IsJHolMap J a.1.dom a.1.u}) :=
  isCompact_holomorphicClasses hJ hG (refinesInFamilies hch h213 h0 hmono hlt) D g A

/-- **The classes of the solutions of `∂̄_J = 0` in `Z_{g,m,A}` form a compact set.** -/
theorem isCompact_solutionClasses (hJ : IsCompatible om J) {h0 : 0 < δ 0} {h1 : δ 0 < 2 * Real.pi}
    (hG : GromovCompactness om J m h0 h1) (hch : ChangesPresentations om J m) (h213 : Theorem_2_13 Unit .exponential)
    (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi) {CS : CSPred (goodUniformizers om m δ)}
    (D : PolyfoldData (goodUniformizers om m δ) CS) (g : ℤ) (A : Module.Dual ℝ (DeRhamH2 E Q)) :
    @IsCompact _ (orbitTop D.compatible D.cover) ((stableMaps om m δ).π ''
      {a | HasInvariants h0 h1 g A a.1 ∧ stableCR J a.1 = 0}) := by
  have h2 : {a : (stableMaps om m δ).Obj | HasInvariants h0 h1 g A a.1 ∧ stableCR J a.1 = 0} =
      {a | HasInvariants h0 h1 g A a.1 ∧ IsJHolMap J a.1.dom a.1.u} :=
    Set.ext fun a => and_congr_right fun _ => stableCR_eq_zero_iff_isJHolMap hJ le_rfl h0 h1
  rw [h2]
  exact isCompact_holomorphicClasses_of_gromovCompactness hJ hG hch h213 hmono hlt D g A

end GWMemoir.General
