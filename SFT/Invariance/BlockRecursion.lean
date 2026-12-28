import SFT.Invariance.GivenDataFamily
import SFT.Invariance.BlockInvariants

/-!
# The recursion for the buildings with a marked sphere, with the conditions on the blocks

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13, 16 and 18.

* `BlockInv.sphereVanish`: the data of the key do not perturb on the marked sphere.
* **`exists_blockData_of_step`**: from the step for one key `(block, b)`, with the conditions `BlockInv` for the earlier keys, one gets data `MarkedData` between two given perturbations with `BlockInv` for all keys `(block, b)` which are not empty.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation StrongPolyfoldBundle Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-- **The data of a key with the conditions `BlockInv` do not perturb on the marked sphere.** -/
theorem BlockInv.sphereVanish {R : CRRep δ} {𝒟 : Position × BClass H → ClassData δ} {b : BClass H} (hU : IsOpen (𝒟 (.block, b)).Up) (h : BlockInv R 𝒟 b) : (𝒟 (.block, b)).SphereVanish :=
  fun α hα => ((sphereClass_isOver_iff hU).1 h.isOver).2 α hα (mem_markedSet.1 (h.free.sub hα))

open Classical in
/-- **The data for the buildings with a marked sphere, with the conditions on the blocks**, between the data `𝒟₀` of a perturbation below the sphere and the data `𝒟₁` of a perturbation above it, from the step for the keys `(block, b)`. In the step the earlier blocks satisfy `BlockInv`, and the family with the new data has to satisfy it at the key. -/
theorem exists_blockData_of_step (hc : ModuliCompact δ) {R : CRRep δ} {𝒟₀ 𝒟₁ : BClass H → ClassData δ} (h₀ : PerturbationData R 𝒟₀) (h₁ : PerturbationData R 𝒟₁)
    (hstep : letI := markedDataKeys δ; ∀ (𝒟 : Position × BClass H → ClassData δ) (b : BClass H), ¬ DataKeys.IsEmpty (δ := δ) ((Position.block, b) : Position × BClass H) → EarlierGood R stdRho 𝒟 ((Position.block, b) : Position × BClass H) → EarlierInv R 𝒟 b →
      ∃ D : ClassData δ, StepData R stdRho 𝒟 ((Position.block, b) : Position × BClass H) D ∧ BlockInv R (Function.update 𝒟 (.block, b) D) b) :
    ∃ 𝒟 : Position × BClass H → ClassData δ, MarkedData R 𝒟₀ 𝒟₁ 𝒟 ∧ letI := markedDataKeys δ; ∀ b : BClass H, ¬ DataKeys.IsEmpty (δ := δ) ((Position.block, b) : Position × BClass H) → BlockInv R 𝒟 b := by
  let := markedDataKeys δ
  let 𝒟' : Position × BClass H → ClassData δ := fun a => match a.1 with
    | .below => 𝒟₀ a.2
    | .block => ClassData.empty
    | .above => 𝒟₁ a.2
  refine (exists_perturbationData_given' (K := Position × BClass H) hc (R := R) {a | a.1 ≠ .block} 𝒟' (fun 𝒟 a => BlockInv R 𝒟 a.2) ?_ ?_ ?_ ?_).elim fun 𝒟 ⟨h1, h2, h3⟩ => ?_
  · rintro 𝒟 𝒟'' ⟨p, b⟩ ha - g0 g0' he hlt hG h
    obtain rfl : p = .block := not_not.1 ha
    exact h.congr hc g0 g0' he hlt (hG.sub.trans hG.sub_class)
  · rintro ⟨_ | _ | _, b⟩ ha he
    · exact h₀.empty b he
    · exact absurd rfl ha
    · exact h₁.empty b he
  · rintro 𝒟 hD ⟨_ | _ | _, b⟩ ha he
    · exact (h₀.good b he).of_ne (by simp) fun b => hD (.below, b) (by simp)
    · exact absurd rfl ha
    · exact (h₁.good b he).of_ne (by simp) fun b => hD (.above, b) (by simp)
  · rintro 𝒟 ⟨p, b⟩ ha he hE hD hP
    obtain rfl : p = .block := not_not.1 ha
    exact hstep 𝒟 b he hE fun b' hb' hlt => hP (.block, b') (by simp) hb' hlt
  · refine ⟨𝒟, ⟨h1, fun b => h2 (.below, b) (by simp), fun b => h2 (.above, b) (by simp), fun b => ?_⟩, fun b hb => h3 (.block, b) (by simp) hb⟩
    by_cases hb : DataKeys.IsEmpty (δ := δ) ((Position.block, b) : Position × BClass H)
    · rw [h1.empty _ hb]; exact ClassData.sphereVanish_empty
    · exact (h3 (.block, b) (by simp) hb).sphereVanish (h1.good _ hb).isOpen_Up

end SFT
