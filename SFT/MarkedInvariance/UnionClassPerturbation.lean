import SFT.MarkedInvariance.UnionGlobal
import SFT.MarkedInvariance.UnionCutOnto
import SFT.MarkedInvariance.ValueSwapPerturbation

/-!
# The union formula for a perturbation of the blocks

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 and 2.3.

* `UnionPerturbation.cutsOnto`: near a union all pairs of solutions near its two parts, with the same value of the sphere, come from the cut maps.
* `kappa_eq_blockMeasure`: the number `κ` of a perturbation of the blocks is the value of the measure.
* **`SpherePerturbation.unionClassFormula`**: the union formula for each class, for a perturbation of the blocks which is a product at the unions, a smooth form `η` of the degree `dim Q` with connected `{η ≠ 0}`, and `κ ≠ 0`.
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

/-- **The cut maps are onto near a union.** -/
theorem UnionPerturbation.cutsOnto (h : PerturbationOver R 𝒰 Λ) (hP : UnionPerturbation 𝒰 Λ) (hs : 𝒰 ⊆ markedSet δ) (hz : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → SphereZero γ.cr) (hz₀ : ZeroOnSpheres (H := H) 𝒰 Λ) (hN : H.IsNondegenerate) {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {L : Multiset (OrbitsStar H) → List (Good H)}
    (hL : ∀ s, AllGood s → (((L s).map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = s) (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 L) {e : E ≃L[ℝ] Par k} (hco : HasSphereCoords R 𝒰 Λ e) : CutsOnto R 𝒰 Λ 𝔉.orbPar := by
  intro α hm W₁ W₂ hW ht hα hok x hxs hx f Vx hVx
  obtain ⟨ok0, ok1⟩ := hW.endsOK ht hok
  obtain ⟨s0, s1⟩ := (hP.parts ht hW).1 hα
  have dim : ∀ γ : Building H 3 (δ.δ 0).δ, γ.data.top = 0 → IsSolutionFor 𝒰 Λ γ → γ.cls.EndsOK 𝔉.orbPar → ∃ p : ℕ, HasInd R γ ((k + p : ℕ) + 1) := fun γ gt g gok => by
    obtain ⟨m, hm'⟩ := h.exists_dim hn hR g
    obtain ⟨y, hy⟩ := h.exists_level_obj hn hR g
    obtain ⟨q, gq⟩ := exists_markValue hs hz g
    obtain ⟨K⟩ := hco γ g gt q q q gq (mem_chart_source E q) y (h.exists_level hR (isTameFredholm_rep hn hR).1 g hy).choose_spec.2.1 hy
    have h1 := h.le_dim hn hR K ⟨γ, hy, gt, g⟩ (𝒪.isOr γ.cls m gok.1 gok.2) (h.mem_indexClassPart_of_solution hn hR g hm' hy)
    exact ⟨m - k, by rwa [Nat.add_sub_cancel' h1]⟩
  obtain ⟨p, hp⟩ := dim _ (Nat.sub_self _) s0 ok0
  obtain ⟨p', hp'⟩ := dim _ (Nat.sub_self _) s1 ok1
  obtain ⟨Y₀, h0, Y₁, h1, h2⟩ := UnionCuts.exists_of_parts h hP hn hR hs hz hz₀ hN hL 𝒪 hco hα hok hxs hx f (h.mem_indexClassPart_of_solution hn hR s0 hp f.g_xb_zero) (h.mem_indexClassPart_of_solution hn hR s1 hp' f.g_xb_one) hVx
  refine ⟨Y₀, h0, Y₁, h1, fun y₀ hy₀ y₁ hy₁ t₀ t₁ ⟨q, v₀, v₁⟩ => ?_⟩
  obtain ⟨y, a1, a2, a3, a4⟩ := h2 y₀ hy₀ y₁ hy₁ t₀ t₁ q v₀ v₁
  exact ⟨y, a1, a2, congrArg _ a3, congrArg _ a4⟩

variable {𝒰₀ 𝒰₁ : Set (BldSpace δ)} {Λ₀ Λ₁ : FormSpace δ → ℚ≥0} (h : SpherePerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {L : Multiset (OrbitsStar H) → List (Good H)}
  (hL : ∀ s, AllGood s → (((L s).map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = s) (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 L)
  {ρ : ℝ → ℝ} (hρ : IsRise ρ) {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1))
  (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)) (hβ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (β i)) (η : ManifoldForm 𝓘(ℝ, E) Q k) (hη : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ η)

include hL in
/-- The number `κ` is the value of the measure for the class of the constant sphere. -/
theorem SpherePerturbation.kappa_eq_blockMeasure : h.kappa hn hR 𝔉 hρ Θ β hΘ hβ η hη = blockMeasure h.over 𝒪 hρ Θ β hΘ hβ η hη (blockSphereCls (H := H)) [] univ := by
  have h1 : (L (0 : Multiset (OrbitsStar H))).map (fun g => (some g.1 : OrbitsStar H)) = [] := (Multiset.coe_eq_zero _).1 (hL 0 fun _ ho => absurd ho (Multiset.notMem_zero _))
  have h2 := blockIntegral_eq_blockMeasure h.over 𝒪 hρ Θ β hΘ hβ η hη hL (blockSphereCls (H := H)) []
  rw [show (blockSphereCls (H := H)).1.2.2.1 = 0 from rfl, show (blockSphereCls (H := H)).1.2.2.2 = 0 from rfl, h1] at h2
  exact h2

include h hL in
/-- **The union formula for each class**, for a perturbation of the blocks. -/
theorem SpherePerturbation.unionClassFormula (hP : UnionPerturbation 𝒰 Λ) (hN : H.IsNondegenerate) (hk : k = Module.finrank ℝ E) (hU : IsPreconnected {q | η q ≠ 0}) (hκ : h.kappa hn hR 𝔉 hρ Θ β hΘ hβ η hη ≠ 0) :
    UnionClassFormula h.over hN 𝒪 hρ Θ β hΘ hβ η hη := by
  have hs := h.sub
  have hz := h.sphereZero
  have hco := h.hasSphereCoords h.over hP hn hR (modelIso hk)
  have hk0 : 0 < k := by have := H.dim; omega
  rw [h.kappa_eq_blockMeasure hL 𝒪] at hκ
  exact SFT.unionClassFormula h.over hs hz hP (modelIso hk) hk0 hN 𝒪 hρ Θ β hΘ hβ η hη h.zeroOnSpheres hco (fun q₀ => h.valueSwap hP hn hR hk 𝒪 hρ Θ β hΘ hβ η hη q₀) hU hκ
    (fun q₀ => UnionPerturbation.unionGermFormula h.over hP hn hR hs hz h.zeroOnSpheres hN hL 𝒪 hρ Θ β hΘ hβ η hη hco (h.hasFormSplit hP hn hR hρ Θ β η (modelIso hk)) q₀) (hP.cutsOnto h.over hs hz h.zeroOnSpheres hN hL 𝒪 hco)

end SFT
