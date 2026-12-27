import Polyfold.Chapter15.RestrictedClassFamilies
import Polyfold.Chapter15.TransversalExtensionWitness

/-!
Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §15.3, proof of
**Theorem 15.3.9**, steps (c)–(d), pp. 698–699: an instance with boundary and non-zero fibres of
all hypotheses of the relative general position theorem with families from a class.

# The half-disc example for `generalPosition_class_relative`

The base is the half-plane `H = [0, ∞) × ℝ`, the bundle is `H × ℝ → H`, the section is the graph
of `φ(a, y) = a² + y² − 1` (`TransversalExtensionWitness.lean`); `Λ₀` is the multisection of the
zero section, `Z = ∂H`, `h ≡ 1`, and `𝒢` is the class of all sc⁺-multisections.  The set
`supp(Λ₀ ∘ f)` is the half circle; it meets `∂H` in two points and has points off `∂H`.

* `generalPosition_class_hypotheses_halfSEP`: all hypotheses hold at once;
* `generalPosition_class_halfSEP`: the conclusion there.
-/

set_option maxSynthPendingDepth 3

open Set Function Topology Filter

noncomputable section

namespace Polyfold

namespace HalfSpaceBundle

open SBLocalization StrongBundle MPolyfold

/-- **All hypotheses of `generalPosition_class_relative` on the half-disc example**, with
`𝒢` = all sc⁺-multisections, `Z = ∂H ≠ ∅`, `h ≡ 1`, `Λ₀` the multisection of the zero section; the
fibres are non-zero and `supp(Λ₀ ∘ f)` meets `∂H`. -/
theorem generalPosition_class_hypotheses_halfSEP :
    (∃ x ∈ (halfSEP 1 1).X.PObj.boundary,
      0 < zeroMultisection (halfSEP 1 1) (halfDiscSection x)) ∧
    (∀ y : (halfSEP 1 1).Obj, Nontrivial ((halfSEP 1 1).P ⁻¹' {y})) ∧
    IsPerturbationClass (A := halfSEP 1 1) (IsScPlusMultisection (halfSEP 1 1)) ∧
    (halfSEP 1 1).X.IsTame ∧ (halfSEP 1 1).X.PObj.AdmitsBumpFunctions ∧
    (halfSEP 1 1).E.IsScFredholmSectionFunctor halfDiscSection ∧
    (halfSEP 1 1).B.IsScFredholmSectionTame halfDiscSection ∧
    ∃ (N : (halfSEP 1 1).B.One → ℝ) (U : Set (halfSEP 1 1).Obj),
      ControlsCompactness (halfSEP 1 1) halfDiscSection N U ∧
      IsScPlusMultisection (halfSEP 1 1) (zeroMultisection (halfSEP 1 1)) ∧
      domSupp (zeroMultisection (halfSEP 1 1)) ⊆ U ∧
      (∀ x, pointwiseNorm N (zeroMultisection (halfSEP 1 1)) x < 1) ∧
      (∀ x : (halfSEP 1 1).X.PObj.Level 1,
        (halfSEP 1 1).X.PObj.levelVal 1 x ∈ (halfSEP 1 1).X.PObj.boundary →
        0 < zeroMultisection (halfSEP 1 1) (halfDiscSection ((halfSEP 1 1).X.PObj.levelVal 1 x)) →
        IsReducedOntoAtPt halfDiscSection (zeroMultisection (halfSEP 1 1)) x) ∧
      ∀ x : (halfSEP 1 1).X.PObj.Level 1,
        (halfSEP 1 1).X.PObj.levelVal 1 x ∉ (halfSEP 1 1).X.PObj.boundary →
        0 < zeroMultisection (halfSEP 1 1) (halfDiscSection ((halfSEP 1 1).X.PObj.levelVal 1 x)) →
        HasClassFamilyAt (IsScPlusMultisection (halfSEP 1 1)) halfDiscSection
          (zeroMultisection (halfSEP 1 1)) N (U ∩ (halfSEP 1 1).X.PObj.boundaryᶜ)
          (fun y => 1 - pointwiseNorm N (zeroMultisection (halfSEP 1 1)) y) x := by
  obtain ⟨-, hfib, hsupp, hX, -, hPU, hf, hft, -, N, U, hcc, hc, hfun, -, -, hdom, hN, hgp⟩ :=
    theorem_15_3_7_relative_hypotheses_halfSEP
  have hΛ := isScPlusMultisection_zeroMultisection (halfSEP 1 1)
  exact ⟨hsupp, hfib, isPerturbationClass_isScPlusMultisection, hX, hPU.admitsBumpFunctions, hf,
    hft, N, U, hcc, hΛ, hdom, hN, hgp,
    hasClassFamilyAt_of_seeds (h := fun _ => 1) hf hcc hΛ hdom hc hfun (fun _ => le_rfl) hN
      (hasLocalParamSeedsRel hX hPU.admitsBumpFunctions hf hft hΛ hcc.1.isAuxNorm)⟩

/-- **The conclusion of `generalPosition_class_relative` on the half-disc example.** -/
theorem generalPosition_class_halfSEP :
    ∃ (N : (halfSEP 1 1).B.One → ℝ) (U : Set (halfSEP 1 1).Obj),
      ControlsCompactness (halfSEP 1 1) halfDiscSection N U ∧
      ∃ Λ₁ : (halfSEP 1 1).W → ℚ≥0, IsScPlusMultisection (halfSEP 1 1) Λ₁ ∧
        (∃ O : Set (halfSEP 1 1).Obj, IsOpen O ∧ (halfSEP 1 1).X.PObj.boundary ⊆ O ∧
          ∀ w, (halfSEP 1 1).P w ∈ O →
            multisectionAdd (zeroMultisection (halfSEP 1 1)) Λ₁ w =
              zeroMultisection (halfSEP 1 1) w) ∧
        IsInGeneralPosition (halfSEP 1 1) halfDiscSection
          (multisectionAdd (zeroMultisection (halfSEP 1 1)) Λ₁) := by
  obtain ⟨-, -, h𝒢, hX, hbump, hf, hft, N, U, hcc, hΛ, hdom, hN, hZ, hfam⟩ :=
    generalPosition_class_hypotheses_halfSEP
  obtain ⟨Λ₁, h1, h2, -, -, -, h3⟩ := generalPosition_class_relative h𝒢 hX hbump hf hft hcc
    (h := fun _ => 1) (fun _ => le_rfl) hΛ hdom hN hZ hfam
  exact ⟨N, U, hcc, Λ₁, h1, h2, h3⟩

end HalfSpaceBundle

end Polyfold
