import SFT.Invariance.SphereCollar
import SFT.Invariance.GivenData
import SFT.Invariance.SphereFamilies

/-!
# The data for the buildings with a marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13, 14 and 18.

The induction step for the keys of the blocks: the functor near the products of solutions is given by the collar formula and does not perturb on the marked sphere (`exists_collar_all_sphere`); it is extended within the class `sphereClass R` (`exists_connected_of_class`); the data below and above the sphere are given (`exists_markedData_of_step`).

* **`stepStatements_marked`**: the statements of the induction step for the keys of the buildings with a marked sphere.
* `exists_markedData_of_families`: the data exist, if the class `sphereClass R` has enough families of multisections; **`exists_markedData`**: the data exist.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation StrongPolyfoldBundle Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-- **The statements of the induction step** for the keys of the buildings with a marked sphere. -/
theorem stepStatements_marked (hn : 2 ≤ n) (R : CRRep δ) : letI := markedDataKeys δ; StepStatements (Position × BClass H) R :=
  letI := markedPartKeys δ
  stepStatements_of hn R (keysAlongFaces_marked R) (keysInterleave_marked δ)

/-- **The data for the buildings with a marked sphere** between the data of two perturbations, if the class of the multisections which do not perturb on the marked sphere has enough families (`HasFamilies`). -/
theorem exists_markedData_of_families (hn : 2 ≤ n) (hc : ModuliCompact δ) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hfam : (sphereClass R).HasFamilies R.F R.S.A.X.PObj.boundary)
    {𝒟₀ 𝒟₁ : BClass H → ClassData δ} (h₀ : PerturbationData R 𝒟₀) (h₁ : PerturbationData R 𝒟₁) : ∃ 𝒟 : Position × BClass H → ClassData δ, MarkedData R 𝒟₀ 𝒟₁ 𝒟 := by
  let := markedDataKeys δ
  have I := stepStatements_marked hn R
  refine exists_markedData_of_step hc h₀ h₁ fun 𝒟 b hb hE hz => ?_
  obtain ⟨V₀, Λ, a1, a2, a3, a4, a5, a6, a7⟩ := exists_collar_all_sphere hc I hE hz
  obtain ⟨D, hD, hD'⟩ := exists_connected_of_class I hn hc hE hb hR (Or.inl rfl) (sphereClass R) (fun h => ⟨h.1, fun x hx => ebClass_of_sphereClass (h.2 x hx)⟩) (hasCutoffs_sphereClass R) hfam
    ⟨V₀, Λ, a1, a2, a3, (sphereClass_isOver_iff a1).2 ⟨a4, fun α hα _ => a7 α hα⟩, a5, a6⟩
  exact ⟨D, hD, fun α hα => ((sphereClass_isOver_iff hD.isOpen_Up).1 hD').2 α hα (((DataKeys.mem_memSet _ _).1 (hD.sub_class hα)).1 rfl)⟩

/-- **The data for the buildings with a marked sphere** between the data of two perturbations exist. -/
theorem exists_markedData (hn : 2 ≤ n) (hc : ModuliCompact δ) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
    {𝒟₀ 𝒟₁ : BClass H → ClassData δ} (h₀ : PerturbationData R 𝒟₀) (h₁ : PerturbationData R 𝒟₁) : ∃ 𝒟 : Position × BClass H → ClassData δ, MarkedData R 𝒟₀ 𝒟₁ 𝒟 :=
  exists_markedData_of_families hn hc R hR (hasFamilies_sphereClass hn hR) h₀ h₁

end SFT
