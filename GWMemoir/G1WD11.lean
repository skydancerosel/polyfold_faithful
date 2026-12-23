import GWMemoir.G1WD10
import GWMemoir.G1WF5

/-!
# `P(4,6)` with a parameter: the integral over `T²` for the complex orientation

For Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definition 9.5.6
(p. 439), Theorem 15.4.1 (pp. 701–702) and Theorem 16.6.6 (p. 739).

## What is formalized (namespace `GWMemoir`)

* `IsG1wComplexRep`: an orientation in the sense of Definition 16.6.5 is the complex one.
* **`frWt_g1wOne_of_isG1wComplex`**: the signed weight of a positive frame of `T²` in the sheet is
  `-2/24`.
* **`g1wOrT2_integral`**: for the complex orientation, `T²` with the orientation of an orthonormal
  basis `b` of `ℝ²`, for every pair that controls compactness, every admissible canonically
  oriented perturbation `Q` and every smooth `2`-form `α` on `T²`:
  `∫_Q pr^*α = -(1/24) ∫_{T²} α`.
* **`g1wOrRepT2_integral`**: the same for the basis `(∂_x, ∂_y)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter Module Polyfold Polyfold.MPolyfold

open scoped ContDiff Manifold

noncomputable section

namespace GWMemoir

open Polyfold.TrivialBundle Polyfold.StrongBundle Polyfold.StrongRetr AffOrient
  Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization
  Polyfold.Examples.Classical Polyfold.EpGroupoid

local notation "Λ₁" => stdLattice 1

/-! ### The signed weight of the sheet -/

/-- **An orientation of the sc-Fredholm section over the model `g1wRep` is the complex one**: its
family `o.o`, read over `g1wFM PM`, has the property `IsG1wComplex`. -/
def IsG1wComplexRep {M : Type} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
    [SecondCountableTopology M] {PM : MPolyfold M} {n : ℕ} (𝒪 : G1wOrAtlas PM n)
    (hM : IsLocallyRn PM n) (o : OrientationRep (g1wFredholmSection hM)) : Prop :=
  ∀ (hf : (g1wAM PM).B.IsScFredholmSection (g1wFM PM))
    (oo : ∀ y (hy : y ∈ (g1wAM PM).X.PObj.smoothSet), Orx (g1wFM PM) hf y hy),
    HEq oo o.o → IsG1wComplex 𝒪 hf oo

theorem isG1wComplexRep_g1wOrRep {M : Type} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
    [SecondCountableTopology M] {PM : MPolyfold M} {n : ℕ} (𝒪 : G1wOrAtlas PM n) :
    IsG1wComplexRep 𝒪 𝒪.isLocallyRn (g1wOrRep 𝒪) := fun _ oo hoo => by
  have e : oo = g1wOrC 𝒪 := eq_of_heq hoo
  rw [e]
  exact isG1wComplex_g1wOrC _

/-- **The signed weight of a positive frame of `T²` in the sheet is `-2/24`** for the complex
orientation. -/
theorem frWt_g1wOne_of_isG1wComplex (b : OrthonormalBasis (Fin 2) ℝ (StdE 1))
    {hf : (g1wAM g1wPT2).B.IsScFredholmSection (g1wFM g1wPT2)}
    {hsec : (g1wAM g1wPT2).B.HasScPlusSectionsThrough}
    {oo : ∀ y (hy : y ∈ (g1wAM g1wPT2).X.PObj.smoothSet), Orx (g1wFM g1wPT2) hf y hy}
    (ho : IsG1wComplex (g1wOrT2 b.toBasis) hf oo)
    {T : (g1wAM g1wPT2).Obj → (g1wAM g1wPT2).X.PObj.OrTangent →₀ ℚ}
    (hT : IsCanonicalFor (g1wLamW g1wPT2) hf hsec oo 2 T) (e : StdE 1) :
    G1WLat.frWt (P := (g1wXM g1wPT2).PObj) (T (g1wObjT e)) (g1wFrT b e) = -(2 / 24) := by
  classical
  have h3 : (fun j => g1wShVec (torusPi Λ₁ e) (b j)) = g1wFrT b e := rfl
  have hu : 0 < b.toBasis.det (fun j => b j) := by
    have h2 : b.toBasis.det (fun j => b j) = 1 := by
      rw [← b.coe_toBasis]; exact b.toBasis.det_self
    rw [h2]; exact one_pos
  have h1 := frWt_g1wOne hT e (g1wFrT b e) False fun σ hσ h _ hdet => iff_false_intro (by
    rw [← h3]
    exact not_g1wFrPos_of_neg hsec ho (torusPi Λ₁ e) hσ h hdet hu)
  rw [h1, if_neg not_false]

/-! ### The integral -/

/-- The integral for an orientation over the model `g1wRep` which is the complex one. -/
theorem g1w_integral_of_isG1wComplexRep (b : OrthonormalBasis (Fin 2) ℝ (StdE 1))
    {o : OrientationRep (g1wFredholmSection isLocallyRn_g1wPT2)}
    (ha : o.a = g1wRep isLocallyRn_g1wPT2)
    (ho : IsG1wComplexRep (g1wOrT2 b.toBasis) isLocallyRn_g1wPT2 o)
    {n : (g1wAM g1wPT2).E.toEpGroupoid.OrbitSpace → ℝ} {U : Set (g1wAM g1wPT2).X.OrbitSpace}
    (hcc : (g1wFredholmSection isLocallyRn_g1wPT2).1.ControlsCompactness n U)
    {Q : OrientedPerturbation (g1wFredholmSection isLocallyRn_g1wPT2).1 1}
    (hQ : Q.IsAdmissible n U) (hcan : IsCanonicalSolutionSet o Q)
    (α : ManifoldForm 𝓘(ℝ, StdE 1) G1wT2 2) (hα : ManifoldForm.ContMDiffForm 𝓘(ℝ, StdE 1) ∞ α) :
    Q.integral (g1wPrForm α hα) = -(1 / 24) * g1wTInt Λ₁ b α ∧
      Q.integralEff (g1wPrForm α hα) = -(1 / 24) * g1wTInt Λ₁ b α := by
  obtain ⟨Q₁, ht, c₁, he⟩ := g1w_integral_eq_of_pair ha hcc hQ hcan
  have h5 : Q₁.integral (g1wPrForm α hα) = -(1 / 24) * g1wTInt Λ₁ b α ∧
      Q₁.integralEff (g1wPrForm α hα) = Q₁.integral (g1wPrForm α hα) := by
    refine Exists.elim (integral_g1wT ha ht c₁ b) fun hf h => Exists.elim h fun hsec h =>
      Exists.elim h fun oo h => Exists.elim h fun T h => ?_
    have hw := frWt_g1wOne_of_isG1wComplex b (ho hf oo h.1) h.2.1 0
    have hI := h.2.2 0 α hα
    refine ⟨hI.1.trans ?_, hI.2⟩
    rw [hw]; ring
  have h6 := he (g1wPrForm α hα) (d_g1wPrForm α hα)
  exact ⟨h6.1.trans h5.1, h6.2.trans (h5.2.trans h5.1)⟩

/-- **`∫_Q pr^*α = -(1/24) ∫_{T²} α`** for the complex orientation, `T²` with the orientation of the
orthonormal basis `b` of `ℝ²`: for every pair `(n, U)` that controls compactness, every admissible
perturbation `Q` with the canonical orientation of `(f, o)` and every smooth `2`-form `α` on
`T²`; the effective integral is the same. -/
theorem g1wOrT2_integral (b : OrthonormalBasis (Fin 2) ℝ (StdE 1))
    {n : (g1wAM g1wPT2).E.toEpGroupoid.OrbitSpace → ℝ} {U : Set (g1wAM g1wPT2).X.OrbitSpace}
    (hcc : (g1wFredholmSection isLocallyRn_g1wPT2).1.ControlsCompactness n U)
    {Q : OrientedPerturbation (g1wFredholmSection isLocallyRn_g1wPT2).1 1}
    (hQ : Q.IsAdmissible n U)
    (hcan : IsCanonicalSolutionSet (g1wOrRep (g1wOrT2 b.toBasis)) Q)
    (α : ManifoldForm 𝓘(ℝ, StdE 1) G1wT2 2) (hα : ManifoldForm.ContMDiffForm 𝓘(ℝ, StdE 1) ∞ α) :
    Q.integral (g1wPrForm α hα) = -(1 / 24) * g1wTInt Λ₁ b α ∧
      Q.integralEff (g1wPrForm α hα) = -(1 / 24) * g1wTInt Λ₁ b α :=
  g1w_integral_of_isG1wComplexRep b (g1wOrRep_a (g1wOrT2 b.toBasis))
    (isG1wComplexRep_g1wOrRep (g1wOrT2 b.toBasis)) hcc hQ hcan α hα

/-- **`∫_Q pr^*α = -(1/24) ∫_{T²} α`** for the complex orientation and the standard orientation of
`T² = ℝ²/ℤ²`, for which `(∂_x, ∂_y)` is a positive frame. -/
theorem g1wOrRepT2_integral
    {n : (g1wAM g1wPT2).E.toEpGroupoid.OrbitSpace → ℝ} {U : Set (g1wAM g1wPT2).X.OrbitSpace}
    (hcc : (g1wFredholmSection isLocallyRn_g1wPT2).1.ControlsCompactness n U)
    {Q : OrientedPerturbation (g1wFredholmSection isLocallyRn_g1wPT2).1 1}
    (hQ : Q.IsAdmissible n U) (hcan : IsCanonicalSolutionSet g1wOrRepT2 Q)
    (α : ManifoldForm 𝓘(ℝ, StdE 1) G1wT2 2) (hα : ManifoldForm.ContMDiffForm 𝓘(ℝ, StdE 1) ∞ α) :
    Q.integral (g1wPrForm α hα) = -(1 / 24) * g1wTInt Λ₁ g1wStdON α ∧
      Q.integralEff (g1wPrForm α hα) = -(1 / 24) * g1wTInt Λ₁ g1wStdON α := by
  refine g1w_integral_of_isG1wComplexRep g1wStdON (g1wOrRep_a (g1wOrT2 (stdCBasis 1))) ?_ hcc hQ
    hcan α hα
  rw [g1wStdON_toBasis]
  exact isG1wComplexRep_g1wOrRep (g1wOrT2 (stdCBasis 1))

end GWMemoir
