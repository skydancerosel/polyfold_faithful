import SFT.Invariance.GivenData

/-!
# The recursion with given data and a condition on the family

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13 and 18.

* **`exists_perturbationData_given'`**: the recursion over the keys, with given data on a set `N` of keys, and with an additional condition `P 𝒟 a` for the other keys `a`. In `exists_perturbationData_given` the condition concerns only the data `𝒟 a` of the key; here it may read the data at `a` and at the earlier keys, for example those of the components of the buildings with the key `a`.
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

/-- **The recursion with given data and a condition on the family.** On the set `N` of keys the data `𝒟₀` are given; they satisfy the conditions (I1)–(I6) in every family which agrees with `𝒟₀` on `N`. `P 𝒟 a` is a condition which reads only the data of the family `𝒟` at `a` and at the earlier keys (`hP`; there the family may be assumed to satisfy the conditions (I1)–(I6) at `a`).
For the other keys which are not empty the step is assumed; it may use `P` for the earlier keys, and it gives `P` at the key for the family with the new data. Then there are data for all keys, with the given ones on `N` and with `P` off `N`. -/
theorem exists_perturbationData_given' {K : Type} [DecidableEq K] [DataKeys δ K] (hc : ModuliCompact δ) {R : CRRep δ} (N : Set K) (𝒟₀ : K → ClassData δ) (P : (K → ClassData δ) → K → Prop)
    (hP : ∀ (𝒟 𝒟' : K → ClassData δ) (a : K), a ∉ N → ¬ DataKeys.IsEmpty (δ := δ) a → (∀ b, DataKeys.IsEmpty (δ := δ) b → 𝒟 b = ClassData.empty) → (∀ b, DataKeys.IsEmpty (δ := δ) b → 𝒟' b = ClassData.empty) → 𝒟 a = 𝒟' a →
      (∀ b, DataKeys.Lt δ b a → 𝒟 b = 𝒟' b) → IsGood R stdRho 𝒟 a → P 𝒟 a → P 𝒟' a)
    (h0 : ∀ a ∈ N, DataKeys.IsEmpty (δ := δ) a → 𝒟₀ a = ClassData.empty)
    (hN : ∀ 𝒟 : K → ClassData δ, (∀ a ∈ N, 𝒟 a = 𝒟₀ a) → ∀ a ∈ N, ¬ DataKeys.IsEmpty (δ := δ) a → IsGood R stdRho 𝒟 a)
    (hstep : ∀ (𝒟 : K → ClassData δ) (a : K), a ∉ N → ¬ DataKeys.IsEmpty (δ := δ) a → EarlierGood R stdRho 𝒟 a → (∀ b ∈ N, 𝒟 b = 𝒟₀ b) → (∀ b ∉ N, ¬ DataKeys.IsEmpty (δ := δ) b → DataKeys.Lt δ b a → P 𝒟 b) →
      ∃ D : ClassData δ, StepData R stdRho 𝒟 a D ∧ P (Function.update 𝒟 a D) a) :
    ∃ 𝒟 : K → ClassData δ, PerturbationData R 𝒟 ∧ (∀ a ∈ N, 𝒟 a = 𝒟₀ a) ∧ ∀ a ∉ N, ¬ DataKeys.IsEmpty (δ := δ) a → P 𝒟 a := by
  classical
  let x₀ : K → ClassData δ := fun a => if a ∈ N then 𝒟₀ a else ClassData.empty
  have e1 : ∀ a ∈ N, x₀ a = 𝒟₀ a := fun a ha => if_pos ha
  have e2 : ∀ a, DataKeys.IsEmpty (δ := δ) a → x₀ a = ClassData.empty := fun a ha => by
    by_cases h : a ∈ N
    · exact (e1 a h).trans (h0 a h ha)
    · exact if_neg h
  refine (exists_recursion (DataKeys.lt_wf (δ := δ)) (N ∪ {b : K | DataKeys.IsEmpty (δ := δ) b}) x₀ (fun 𝒟 a => IsGood R stdRho 𝒟 a ∧ P 𝒟 a) ?_ ?_ fun _ _ _ => DataKeys.Lt.trans).elim fun 𝒟 ⟨h1, h2⟩ => ?_
  · intro 𝒟 𝒟' a ha g0 g0' he hlt h
    have h3 : ∀ b, DataKeys.IsEmpty (δ := δ) b → 𝒟 b = ClassData.empty := fun b hb => (g0 b (.inr hb)).trans (e2 b hb)
    have h4 : ∀ b, DataKeys.IsEmpty (δ := δ) b → 𝒟' b = ClassData.empty := fun b hb => (g0' b (.inr hb)).trans (e2 b hb)
    exact ⟨h.1.congr hc h3 h4 he hlt, hP 𝒟 𝒟' a (fun h => ha (.inl h)) (fun h => ha (.inr h)) h3 h4 he hlt h.1 h.2⟩
  · intro 𝒟 a ha g0 h
    have ha1 : a ∉ N := fun h => ha (.inl h)
    have ha2 : ¬ DataKeys.IsEmpty (δ := δ) a := fun h => ha (.inr h)
    have h3 : ∀ b ∈ N, 𝒟 b = 𝒟₀ b := fun b hb => (g0 b (.inl hb)).trans (e1 b hb)
    have h4 : EarlierGood R stdRho 𝒟 a := ⟨fun b hb => (g0 b (.inr hb)).trans (e2 b hb), fun b hb hba => by
      by_cases h5 : b ∈ N
      · exact hN 𝒟 h3 b h5 hb
      · exact (h b (fun h' => h'.elim h5 hb) hba).1⟩
    obtain ⟨D, hD, hPD⟩ := hstep 𝒟 a ha1 ha2 h4 h3 fun b hb hb' hba => (h b (fun h' => h'.elim hb hb') hba).2
    refine ⟨Function.update 𝒟 a D, fun b hb => Function.update_of_ne hb _ _, ?_, hPD⟩
    convert hD.isGood hc h4 ha2
  · have h3 : ∀ a ∈ N, 𝒟 a = 𝒟₀ a := fun a ha => (h1 a (.inl ha)).trans (e1 a ha)
    refine ⟨𝒟, ⟨fun a ha => (h1 a (.inr ha)).trans (e2 a ha), fun a ha => ?_⟩, h3, fun a ha ha' => (h2 a (fun h => h.elim ha ha')).2⟩
    by_cases h : a ∈ N
    · exact hN 𝒟 h3 a h ha
    · exact (h2 a (fun h' => h'.elim h ha)).1

end SFT
