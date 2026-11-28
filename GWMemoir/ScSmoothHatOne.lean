import GWMemoir.ScSmoothHatDecay

/-!
# Theorem 2.50(2): the sc¹ condition, reduced to the parameter `a ≠ 0` and the tangent map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4, pp. 51–52; the book's
Definition 1.1.15 (2021 p. 10).

`MemoirTheorem250Two` asks that `π̂ : B_{1/2} ⊕ F → F` be sc^k for every `k`.  Proved so far:

* `k = 0`: `memoir_theorem_2_50_two_isSc0` (`GWMemoir.ScSmoothHat`);
* for `k = 1`, condition (2) of Definition 1.1.15 at the points `(0, ξ)`, with the derivative
  `(b, η) ↦ η` (`memoir_theorem_2_50_two_deriv_zero`, from the loss estimate
  `piHatLvl_incl_sub_le` and the exponential gluing profile).

This file states the two remaining parts of the condition sc¹ as named propositions about the
defined map `piHatSc` and a derivative family `D` with `D(0, ξ) = (b, η) ↦ η`:

* `HatDerivOffZero D`: condition (2) at the points `(a, ξ)`, `0 < |a| < 1/2`, `ξ ∈ F₁` (the
  classical differentiability in `a` through `R = φ(|a|)`, `ϑ`, the shift and the cut-offs);
* `HatTangentSc0 D`: condition (3), the tangent map `Tπ̂(a, ξ, b, η) = (π̂_a ξ, D(a, ξ)(b, η))` is
  sc⁰ on `T(B_{1/2} ⊕ F)`; at `a = 0` this needs the `a`-derivative of `π̂_a` at level `m + 1`
  to tend to `0` in level `m` as `a → 0`.

`memoir_theorem_2_50_two_sc1_of`: the two propositions give `IsSck 1` for `π̂`, the first step
(`k = 1`) of `MemoirTheorem250Two`.  The steps `k ≥ 2` concern the iterated tangent maps.
-/

open Set Filter Topology
open Polyfold Polyfold.CylinderSobolev

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

section One

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- A derivative family for `π̂` with the derivative `(b, η) ↦ η` at the points `a = 0`. -/
def IsHatDerivFamily (D : ((ScBanach.const ℂ).prod (scFHat ℓ δ h0 hmono)) 1 →
    ((ScBanach.const ℂ).prod (scFHat ℓ δ h0 hmono)) 0 →L[ℝ] (scFHat ℓ δ h0 hmono) 0) : Prop :=
  ∀ ξ, D ((0 : ℂ), ξ) = ContinuousLinearMap.snd ℝ ℂ ((scFHat ℓ δ h0 hmono) 0)

/-- **Named proposition** (condition (2) of Definition 1.1.15 for `a ≠ 0`): at every
`(a, ξ) ∈ U₁` with `a ≠ 0`, `π̂ ∘ ι₁` has the derivative `D(a, ξ) ∘ ι₁` within `U₁`. -/
def HatDerivOffZero (D : ((ScBanach.const ℂ).prod (scFHat ℓ δ h0 hmono)) 1 →
    ((ScBanach.const ℂ).prod (scFHat ℓ δ h0 hmono)) 0 →L[ℝ] (scFHat ℓ δ h0 hmono) 0) : Prop :=
  ∀ x ∈ ((ScBanach.const ℂ).prod (scFHat ℓ δ h0 hmono)).lvlSet {p | ‖p.1‖ < 1 / 2} 1, x.1 ≠ 0 →
    HasFDerivWithinAt
      (piHatSc ℓ δ h0 hmono hβ ∘ ((ScBanach.const ℂ).prod (scFHat ℓ δ h0 hmono)).toBase 1)
      ((D x).comp (((ScBanach.const ℂ).prod (scFHat ℓ δ h0 hmono)).toBase 1))
      (((ScBanach.const ℂ).prod (scFHat ℓ δ h0 hmono)).lvlSet {p | ‖p.1‖ < 1 / 2} 1) x

/-- **Named proposition** (condition (3) of Definition 1.1.15): the tangent map of `π̂` built from
`D` is sc⁰ on `TU`. -/
def HatTangentSc0 (D : ((ScBanach.const ℂ).prod (scFHat ℓ δ h0 hmono)) 1 →
    ((ScBanach.const ℂ).prod (scFHat ℓ δ h0 hmono)) 0 →L[ℝ] (scFHat ℓ δ h0 hmono) 0) : Prop :=
  IsSc0 ((ScBanach.const ℂ).prod (scFHat ℓ δ h0 hmono)).tangent (scFHat ℓ δ h0 hmono).tangent
    (((ScBanach.const ℂ).prod (scFHat ℓ δ h0 hmono)).tangentSet {p | ‖p.1‖ < 1 / 2})
    (tangentMapWith (piHatSc ℓ δ h0 hmono hβ) D)

/-- **Theorem 2.50(2), the sc¹ step, reduced**: a derivative family `D` with `D(0, ξ) = snd`
satisfying `HatDerivOffZero` and `HatTangentSc0` satisfies Definition 1.1.15 (2021 p. 10) for `π̂`
on `B_{1/2} ⊕ F`.  The sc⁰ condition and condition (2) at `a = 0` are proved (`isSc0_piHatSc`,
`hasFDerivAt_piHatSc_zero`). -/
theorem isSc1_piHatSc_of
    {D : ((ScBanach.const ℂ).prod (scFHat ℓ δ h0 hmono)) 1 →
      ((ScBanach.const ℂ).prod (scFHat ℓ δ h0 hmono)) 0 →L[ℝ] (scFHat ℓ δ h0 hmono) 0}
    (hD : IsHatDerivFamily ℓ δ h0 hmono D) (hne : HatDerivOffZero ℓ δ h0 hmono hβ D)
    (hT : HatTangentSc0 ℓ δ h0 hmono hβ D) :
    IsSc1With {p : ((ScBanach.const ℂ).prod (scFHat ℓ δ h0 hmono)) 0 | ‖p.1‖ < 1 / 2}
      (piHatSc ℓ δ h0 hmono hβ) D := by
  refine ⟨isSc0_piHatSc ℓ δ h0 hmono hβ, fun x hx => ?_, hT⟩
  by_cases h : x.1 = 0
  · obtain ⟨a, ξ⟩ := x
    simp only at h
    subst h
    rw [hD ξ]
    exact (hasFDerivAt_piHatSc_zero ℓ δ h0 hmono hβ ξ).hasFDerivWithinAt
  · exact hne x hx h

/-- The memoir's case `ℓ = 2`: the step `k = 1` of `MemoirTheorem250Two` from the two named
propositions (the tangent map with the chosen derivative agrees with the one built from `D`,
since `U₁` is open). -/
theorem memoir_theorem_2_50_two_sc1_of
    {D : ((ScBanach.const ℂ).prod (scFHat 2 δ h0 hmono)) 1 →
      ((ScBanach.const ℂ).prod (scFHat 2 δ h0 hmono)) 0 →L[ℝ] (scFHat 2 δ h0 hmono) 0}
    (hD : IsHatDerivFamily 2 δ h0 hmono D) (hne : HatDerivOffZero 2 δ h0 hmono hβ D)
    (hT : HatTangentSc0 2 δ h0 hmono hβ D) :
    IsSck 1 ((ScBanach.const ℂ).prod (scFHat 2 δ h0 hmono)) (scFHat 2 δ h0 hmono)
      {p | ‖p.1‖ < 1 / 2} (piHatSc 2 δ h0 hmono hβ) := by
  have hW := isSc1_piHatSc_of 2 δ h0 hmono hβ hD hne hT
  have hU : ∀ x ∈ ((ScBanach.const ℂ).prod (scFHat 2 δ h0 hmono)).lvlSet {p | ‖p.1‖ < 1 / 2} 1,
      UniqueDiffWithinAt ℝ
        (((ScBanach.const ℂ).prod (scFHat 2 δ h0 hmono)).lvlSet {p | ‖p.1‖ < 1 / 2} 1) x :=
    fun x hx => (ScBanach.isOpen_lvlSet (E := (ScBanach.const ℂ).prod (scFHat 2 δ h0 hmono))
      (isOpen_lt continuous_fst.norm continuous_const) 1).uniqueDiffWithinAt hx
  exact ⟨⟨D, hW⟩, IsSc0.congr hT (IsSc1.tangentMap_eqOn hW hU).symm⟩

end One

end GWMemoir.Neck
