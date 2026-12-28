import SFT.MarkedInvariance.UnionStatements

/-!
# The union formula for each class

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 and 2.3.

* `BClass.join`: the class of the union `a ⊔ b' ⊔ c` of two blocks `a ⊔ c`, `b' ⊔ c` with a common marked sphere `c`.
* **`UnionClassFormula`**: for a class `b` with `j` components beside the sphere,
  `κ j μ_b^w = ∑_{(a, b')} ± ∑_S ± μ_a^{w|S} μ_{b'}^{w|Sᶜ}`,
  where `a` is connected and `a ⊔ b'` has the class `b`; `μ_a^w` is the integral of `τ ∧ Ω_w` over the solutions in the class `a`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15 Polyfold.MPolyfold
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open NodedSurface Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {k : ℕ} {hn : 2 ≤ n} {hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions}

variable (h : PerturbationOver R 𝒰 Λ) (hs : 𝒰 ⊆ markedSet δ) (hz : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → SphereZero γ.cr) (hP : UnionPerturbation 𝒰 Λ) (e : E ≃L[ℝ] Par k) (hk : 0 < k)
  {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} (hN : H.IsNondegenerate) {L : Multiset (OrbitsStar H) → List (Good H)} (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 L)
  {ρ : ℝ → ℝ} (hρ : IsRise ρ) {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1))
  (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)) (hβ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (β i)) (η : ManifoldForm 𝓘(ℝ, E) Q k) (hη : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ η)

/-- **The class of the union** of two blocks with a common marked sphere, which has the genus `0` and three marked points. -/
def BClass.join (a b' : BClass H) : BClass H := (((a.1.1 + b'.1.1).erase 0, a.1.2.1 + b'.1.2.1 - 3, b'.1.2.2.1 + a.1.2.2.1, b'.1.2.2.2 + a.1.2.2.2), a.2 + b'.2)

/-- **The union formula for the class `b`.** `P` is a finite set of pairs of classes with the union `b`, which contains the pairs of classes of the parts of all solutions in the class `b`. -/
def UnionClassFormula : Prop :=
  ∀ b : BClass H, b.EndsOK 𝔉.orbPar → ∀ (w : List τ) (P : Finset (BClass H × BClass H)), (∀ p ∈ P, p.1.partsOff = 1 ∧ BClass.join p.1 p.2 = b) →
    (∀ (γ : Building H 3 (δ.δ 0).δ) (hm : γ.IsMarked) (ht : γ.data.top = 0), IsSolutionFor 𝒰 Λ γ → γ.cls = b → ∀ (i : γ.dom.PieceIdx) (hi : i ≠ sphereIdx hm), ((comp hm ht i).cls, (rest hm ht i hi).cls) ∈ P) →
    blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη (blockSphereCls (H := H)) [] univ * ((b.partsOff : ℝ) * blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη b w univ) =
      ∑ p ∈ P, (unionListSign hN 𝔉.orbPar L p.1 p.2 b : ℝ) * ∑ S : Finset (Fin w.length), (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour S) *
        (blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη p.1 (Weyl.restrictWord w S) univ * blockMeasure h 𝒪 hρ Θ β hΘ hβ η hη p.2 (Weyl.restrictWord w Sᶜ) univ)

end SFT
