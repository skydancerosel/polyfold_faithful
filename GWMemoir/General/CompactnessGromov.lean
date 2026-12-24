import GWMemoir.General.CompactnessAssembly
import GWMemoir.General.CompactnessChangeOfDisks
import GWMemoir.General.CompactnessContractionStatement
import GWMemoir.General.DomainCompactnessStatement
import GWMemoir.General.GhostType

/-!
# Gromov compactness from the compactness of the domains and the contraction of constant components

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.2, Proposition 4.9 and Remark 4.10.

Let `α_n` be `J`-holomorphic stable maps of arithmetic genus `g` with `m` marked points in the class `A`.  The numbers of the
components and of the nodal pairs of the domains are bounded (`exists_type_bound`), so that a subsequence of the domains is
presented by glued surfaces of one noded surface (`DomainCompactness`).  Bubbling gives, for a subsequence, a limit map on a
noded surface (`GluedSeq.exists_bubbleLimit`), which may be constant on unstable components.  These are contracted
(`ContractsConstantComponents`), and the limit is a stable map.

* `StableMap.exists_ne_of_unstable`: a stable map is not constant on an unstable component.
* `exists_domains_gluedSeq`: a subsequence of the domains is presented by glued surfaces of one noded surface.
* `exists_bubbleLimit_of_invariants`: a subsequence has a limit map.
* **`gromovCompactness_of_contraction`**: `GromovCompactness`.
* **`isCompact_holomorphicClasses_of_gromov`**: the compactness of the set of the classes of the `J`-holomorphic stable maps in
  `Z_{g,m,A}`, from `GromovCompactness` and Theorem 2.13.
* **`isCompact_holomorphicClasses_of_contraction`**: the same from `DomainCompactness`, `ContractsConstantComponents` and
  Theorem 2.13.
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
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q} {m : ℕ}

/-- **A stable map is not constant on an unstable component**, as its area there is positive. -/
theorem StableMap.exists_ne_of_unstable {k : ℕ} {δ : ℝ} (α : StableMap om m k δ) {x : α.dom.S}
    (hx : α.dom.IsUnstableComponent x) : ∃ y ∈ connectedComponent x, α.u y ≠ α.u x := by
  by_contra h
  push Not at h
  refine (α.stable x hx).ne' ?_
  rw [p1na_area_eq]
  have h1 : (connectedComponent x).indicator (p1naPull α.dom om α.u) = fun _ => 0 := by
    funext p
    by_cases hp : p ∈ connectedComponent x
    · rw [indicator_of_mem hp]
      have h2 : α.u =ᶠ[𝓝 p] fun _ => α.u x := by
        filter_upwards [(isClopen_component x).isOpen.mem_nhds hp] with q hq using h q hq
      have h3 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun _ : α.dom.S => α.u x) p = 0 := mfderiv_const
      rw [p1naPull_congr α.dom om h2]
      ext a b
      rw [p1naPull, h3]
      change om.form (α.u x) (0 : E) (0 : E) = 0
      rw [map_zero]
    · exact indicator_of_notMem hp _
  rw [h1]
  exact surfaceIntegral_zero

variable [CompactSpace Q] [T2Space Q]

/-- **The domains of `J`-holomorphic stable maps of type `(g, m)` and class `A`** have a subsequence which is presented by glued
surfaces of one noded surface. -/
theorem exists_domains_gluedSeq (hJ : IsCompatible om J) (hD : DomainCompactness m) {δ : ℝ} {h0 : 0 < δ}
    {h1 : δ < 2 * Real.pi} {g : ℤ} {A : Module.Dual ℝ (DeRhamH2 E Q)} {αs : ℕ → StableMap om m 3 δ}
    (hα : ∀ n, IsJHolMap J (αs n).dom (αs n).u) (hA : ∀ n, HasInvariants h0 h1 g A (αs n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (GluedSeq fun n => (αs (φ n)).dom) := by
  obtain ⟨N, hN⟩ := exists_type_bound (m := m) hJ.isTame h0 h1 g A
  exact hD N (fun n => (αs n).dom) (fun n => (hN _ (hα n) (hA n)).1) (fun n => (hN _ (hα n) (hA n)).2.1)
    fun n => (hN _ (hα n) (hA n)).2.2

/-- **`J`-holomorphic stable maps of type `(g, m)` and class `A`** have a subsequence with a limit map on a noded surface. -/
theorem exists_bubbleLimit_of_invariants (hJ : IsCompatible om J) (hD : DomainCompactness m) {δ : ℝ} {h0 : 0 < δ}
    {h1 : δ < 2 * Real.pi} {g : ℤ} {A : Module.Dual ℝ (DeRhamH2 E Q)} {αs : ℕ → StableMap om m 3 δ}
    (hα : ∀ n, IsJHolMap J (αs n).dom (αs n).u) (hA : ∀ n, HasInvariants h0 h1 g A (αs n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (D : GluedSeq fun n => (αs (φ n)).dom) (V : D.X.S → Q),
      BubbleLimit om J (fun n => (αs (φ n)).u) D V := by
  obtain ⟨φ, hφ, ⟨D⟩⟩ := exists_domains_gluedSeq hJ hD hα hA
  have hU := isHolSeq_of_represents hJ.isTame le_rfl h0 h1.le hα fun n => (hA n).2
  obtain ⟨ψ, hψ, D', V, h⟩ := D.exists_bubbleLimit hJ (hU.comp φ)
  exact ⟨fun n => φ (ψ n), hφ.comp hψ, D', V, h⟩

/-- **Gromov compactness**, from the compactness of the domains and the contraction of constant components. -/
theorem gromovCompactness_of_contraction (hJ : IsCompatible om J) (hD : DomainCompactness m)
    (hc : ContractsConstantComponents om J m) {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 2 * Real.pi) :
    GromovCompactness om J m h0 h1 := by
  intro g A αs hα hA
  obtain ⟨φ, hφ, D, V, h⟩ := exists_bubbleLimit_of_invariants hJ hD hα hA
  have hU := (isHolSeq_of_represents hJ.isTame le_rfl h0 h1.le hα fun n => (hA n).2).comp φ
  obtain ⟨ψ, hψ, D', V', h', hst⟩ := hc D V hU (fun n x hx => StableMap.exists_ne_of_unstable (αs (φ n)) hx) h
  obtain ⟨α, h2, h3⟩ := h'.exists_geometricConvergence hJ le_rfl h0.le h1 (hU.comp ψ) hst
  exact ⟨fun n => φ (ψ n), hφ.comp hψ, α, h2, h3⟩

variable {δ : ℕ → ℝ}

/-- **Compactness of the set of the classes of the `J`-holomorphic stable maps in `Z_{g,m,A}`** (p. 9), from Gromov compactness
and the memoir's Theorem 2.13. -/
theorem isCompact_holomorphicClasses_of_gromov (hJ : IsCompatible om J) {h0 : 0 < δ 0} {h1 : δ 0 < 2 * Real.pi}
    (hG : GromovCompactness om J m h0 h1) (h213 : Theorem_2_13 Unit .exponential) (hmono : StrictMono δ)
    (hlt : ∀ n, δ n < 2 * Real.pi) {CS : CSPred (goodUniformizers om m δ)}
    (D : PolyfoldData (goodUniformizers om m δ) CS) (g : ℤ) (A : Module.Dual ℝ (DeRhamH2 E Q)) :
    @IsCompact _ (orbitTop D.compatible D.cover) ((stableMaps om m δ).π ''
      {a | HasInvariants h0 h1 g A a.1 ∧ IsJHolMap J a.1.dom a.1.u}) :=
  isCompact_holomorphicClasses_of_gromovCompactness hJ hG changesPresentations h213 hmono hlt D g A

/-- **Compactness of the set of the classes of the `J`-holomorphic stable maps in `Z_{g,m,A}`**, from the compactness of the
domains, the contraction of constant components and the memoir's Theorem 2.13. -/
theorem isCompact_holomorphicClasses_of_contraction (hJ : IsCompatible om J) {h0 : 0 < δ 0} {h1 : δ 0 < 2 * Real.pi}
    (hD : DomainCompactness m) (hc : ContractsConstantComponents om J m) (h213 : Theorem_2_13 Unit .exponential)
    (hmono : StrictMono δ) (hlt : ∀ n, δ n < 2 * Real.pi) {CS : CSPred (goodUniformizers om m δ)}
    (D : PolyfoldData (goodUniformizers om m δ) CS) (g : ℤ) (A : Module.Dual ℝ (DeRhamH2 E Q)) :
    @IsCompact _ (orbitTop D.compatible D.cover) ((stableMaps om m δ).π ''
      {a | HasInvariants h0 h1 g A a.1 ∧ IsJHolMap J a.1.dom a.1.u}) :=
  isCompact_holomorphicClasses_of_gromov hJ (gromovCompactness_of_contraction hJ hD hc h0 h1) h213 hmono hlt D g A

end GWMemoir.General
