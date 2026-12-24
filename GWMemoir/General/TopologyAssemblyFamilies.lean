import GWMemoir.General.TopologyCountableTypes

/-!
# The space of stable maps as a polyfold, from the local families of noded surfaces

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.6, Theorem 1.7, §2.1, Theorems 3.22, 3.27, 3.35.

The statements of `TopologyAssembly` with fewer hypotheses.  Let `(Q, ω)` be a closed symplectic manifold of positive dimension
and `0 < δ₀ < δ₁ < ⋯ < 2π`.  The hypotheses are the existence of the local uniformizing families of stable noded surfaces
with unordered marked points (Theorem 2.13) and Theorem 3.13 for the good uniformizing families (`Thm313`, `CSClosed`).
Theorem 2.2 is not used: countably many families suffice by `countableStrata`.

* **`secondCountableTopology_moduli`**: the space of stable noded surfaces is second countable (a part of Theorem 2.2).
* `countableGoodCover_of_families`: Lemma 3.34.
* **`polyfoldData_of_families`**: the conditions of a polyfold structure.
* **`stableMaps_polyfold_of_families`**: Theorem 1.6; `stableMaps_theorem_3_22_of_families`: Theorem 3.22.
* `isClopen_typeClasses_of_families`: the subsets `Z_{g,m,A}` are open and closed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir.General

/-- **The space of stable noded surfaces is second countable** (a part of Theorem 2.2), for finitely many labels, from the
local families of Theorem 2.13. -/
theorem secondCountableTopology_moduli {L : Type} [Finite L] (h213 : Theorem_2_13 L .exponential) :
    SecondCountableTopology (Moduli L) := by
  obtain ⟨𝒮, hc, h1, h2⟩ := countableStrata h213
  have := hc.to_subtype
  let U : 𝒮 → Set (Moduli L) := fun s => range (s.1.2.cls .exponential (h1 _ s.2).2.2.1.adm (h1 _ s.2).2.2.1.stable)
  have hU : ∀ s, SecondCountableTopology (U s) := fun s => by
    have hun := (h1 _ s.2).2.2.1
    have hE : FiniteDimensional ℝ s.1.2.𝔡.E := FiniteDimensional.complexToReal _
    have : ProperSpace s.1.2.𝔡.E := FiniteDimensional.proper ℝ _
    have hN : Finite s.1.1.X.nodes := s.1.1.X.finite_nodes.to_subtype
    have : SecondCountableTopology s.1.2.toGluingData.Param := inferInstance
    let f : s.1.2.O → U s := rangeFactorization (s.1.2.cls .exponential hun.adm hun.stable)
    have hf : Continuous f := hun.continuous.subtype_mk _
    have hfo : IsOpenMap f := hun.isOpenMap.subtype_mk _
    exact (hfo.isQuotientMap hf rangeFactorization_surjective).secondCountableTopology hfo
  refine TopologicalSpace.secondCountableTopology_of_countable_cover (U := U)
    (fun s => (h1 _ s.2).2.2.1.isOpenMap.isOpen_range) (eq_univ_of_forall fun q => ?_)
  obtain ⟨β, ha, hs, rfl⟩ := q.exists_rep
  obtain ⟨s, hs', o, ho, ⟨g⟩⟩ := h2 β ha hs
  exact mem_iUnion.2 ⟨⟨s, hs'⟩, o, Moduli.mk_eq_iff.2 ⟨(g.trans (s.2.isoStratum .exponential o ho)).symm⟩⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [CompactSpace Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ}

/-- **Lemma 3.34**: countably many good uniformizing families cover the space of stable maps. -/
theorem countableGoodCover_of_families (h213 : Theorem_2_13 Unit .exponential)
    (h0 : 0 < δ 0) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi) : CountableGoodCover m om δ :=
  countableGoodCover_of_strata (countableStrata h213) h213 h0 hmono hlt fun γ =>
    SmallDiskStructure.torusConstituents γ.dom

/-- **The good uniformizing families satisfy the conditions of a polyfold structure.** -/
theorem polyfoldData_of_families [Nontrivial E] (h213 : Theorem_2_13 Unit .exponential)
    (h0 : 0 < δ 0) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
    {CS : CSPred (goodUniformizers om m δ)} (H : Thm313 (goodUniformizers om m δ) CS)
    (hCS : CSClosed (goodUniformizers om m δ) CS) : PolyfoldData (goodUniformizers om m δ) CS :=
  polyfoldData_goodUniformizers (hasClassUniformizers_stableMaps h213 h0 hmono hlt) H hCS
    (countableGoodCover_of_families h213 h0 hmono hlt)

/-- **Theorem 1.6 (Theorem 3.35)**: the space of the isomorphism classes of stable maps, with its natural topology, is
metrizable and second countable; the good uniformizing families define a polyfold class on it, which is effective and
has (ZHOU); the isotropy groups of its models are the automorphism groups of the stable maps. -/
theorem stableMaps_polyfold_of_families [Nontrivial E] (h213 : Theorem_2_13 Unit .exponential)
    (h0 : 0 < δ 0) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
    {CS : CSPred (goodUniformizers om m δ)} (H : Thm313 (goodUniformizers om m δ) CS)
    (hCS : CSClosed (goodUniformizers om m δ) CS) :
    let D := polyfoldData_of_families h213 h0 hmono hlt H hCS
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
  (polyfoldData_of_families h213 h0 hmono hlt H hCS).polyfold

/-- **Theorem 3.22** for the good uniformizing families. -/
theorem stableMaps_theorem_3_22_of_families [Nontrivial E] (h213 : Theorem_2_13 Unit .exponential)
    (h0 : 0 < δ 0) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
    {CS : CSPred (goodUniformizers om m δ)} (H : Thm313 (goodUniformizers om m δ) CS)
    (hCS : CSClosed (goodUniformizers om m δ) CS) :
    Theorem_3_22 (goodUniformizers om m δ) (polyfoldData_of_families h213 h0 hmono hlt H hCS).T :=
  (polyfoldData_of_families h213 h0 hmono hlt H hCS).theorem_3_22

/-- **The subsets `Z_{g,m,A}` of the space of stable maps are open and closed.** -/
theorem isClopen_typeClasses_of_families (h213 : Theorem_2_13 Unit .exponential)
    (h0 : 0 < δ 0) (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi)
    {CS : CSPred (goodUniformizers om m δ)} (H : Thm313 (goodUniformizers om m δ) CS) (g : ℤ)
    (A : Module.Dual ℝ (DeRhamH2 E Q)) :
    @IsClopen _ (orbitTop H (hasClassUniformizers_stableMaps h213 h0 hmono hlt))
      (typeClasses m om h0 (hlt 0) g A) :=
  isClopen_typeClasses_family _ H h0 (hlt 0) g A

end GWMemoir.General
