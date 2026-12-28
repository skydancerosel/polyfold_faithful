import SFT.Building.UnstableArea
import SFT.Invariance.HbarInvarianceTheorem

/-!
# The terms of the Hamiltonian which do not depend on the perturbation

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 to 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13 to 18.

The Hamiltonians `H₀`, `H₁` of two perturbations satisfy `H₀ U = U H₁` with `U = :e^F:` (`exists_expRel_perturbation`). So in general a single coefficient depends on the perturbation. The numbers `ν = -χ` and the area `A` are additive in products. If all monomials of `F`, `H₀`, `H₁` with area `< C` have `ν ≥ 1`, then the terms of `H₀ U` and `U H₁` which contain a factor from `F` have `ν ≥ 2` or area `≥ C`, and the coefficients of `H₀` and `H₁` agree for `ν ≤ 1` and area `< C`.

* **`Weyl.WHat.ExpRel.eq_of_nu_le_one`**: the statement in the algebra.
* `one_le_nu_of_mem_holMons`: the condition holds for the monomials of the holomorphic buildings, if the unstable components which are not trivial cylinders have area `≥ C` (`UnstableAreaGE δ C`).
* **`hamiltonian_eq_of_nu_le_one`**: for two perturbations which come from the induction (`PerturbationData`), with the signs of the same orientations, the coefficients of the Hamiltonians agree at each monomial with `ν ≤ 1` and area `< C`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped Manifold ContDiff NNRat NNReal
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

namespace SFT

/-! ## 1. The algebra -/

namespace Weyl.WHat

variable {O : Type*} {V : Vars O} {K : ℝ≥0} {M₀ : Set (Mon O)} {C : ℝ}

/-- A monomial joined from at least one factor has `ν ≥ 1`, if its area is `< C` and the factors with area `< C` have `ν ≥ 1`. -/
theorem one_le_nu_of_isJoin (hM : Elementary V K M₀) (hC : ∀ b ∈ M₀, b.A < C → 1 ≤ b.nu) {S : Multiset (Mon O)} (hS : S ≠ 0) {n : Mon O} (h : IsJoin V K M₀ S n) (hA : n.A < C) : 1 ≤ n.nu := by
  have h1 : ∀ b ∈ S, 1 ≤ b.nu := fun b hb => by
    refine hC b (h.mem b hb) (lt_of_le_of_lt ?_ hA)
    rw [h.area]
    exact Multiset.single_le_sum (fun a ha => by obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 ha; exact hM.area_nonneg c (h.mem c hc)) _ (Multiset.mem_map_of_mem _ hb)
  obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hS
  rw [h.nu]
  exact (h1 b hb).trans (Multiset.single_le_sum (fun a ha => by obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 ha; exact zero_le_one.trans (h1 c hc)) _ (Multiset.mem_map_of_mem _ hb))

variable {h₀ h₁ : HbarHam (hbarPartWHat V K)}

/-- **The coefficients for `ν ≤ 1` and area `< C` agree**, if all monomials in `M₀` with area `< C` have `ν ≥ 1`. -/
theorem ExpRel.eq_of_nu_le_one (r : ExpRel M₀ h₀ h₁) (hC : ∀ b ∈ M₀, b.A < C → 1 ≤ b.nu) {m : Mon O} (hν : m.nu ≤ 1) (hA : m.A < C) : h₀.H.1 m = h₁.H.1 m := by
  obtain ⟨F, h, e⟩ := r.exists_exp
  have hM := h.elem
  have e1 : h₀.H * (nexp h - 1) + h₀.H = (nexp h - 1) * h₁.H + h₁.H := by rw [mul_sub, sub_mul, mul_one, one_mul, sub_add_cancel, sub_add_cancel, e]
  have hF : ∀ {a b : Mon O}, a ∈ M₀ → (nexp h - 1).1 b ≠ 0 → m.nu = a.nu + b.nu → m.A = a.A + b.A → False := fun {a b} ha hb hn hm => by
    obtain ⟨S, hS, j⟩ := h.hasFactors b hb
    have h1 := hM.area_nonneg a ha
    have h2 := j.area_nonneg hM
    have h3 := hC a ha (by linarith)
    have h4 := one_le_nu_of_isJoin hM hC hS j (by linarith)
    omega
  have h2 : (h₀.H * (nexp h - 1)).1 m = 0 := by
    by_contra h0
    obtain ⟨a, b, ha, hb, hc⟩ := WHat.exists_of_mul_ne h0
    exact hF (r.supp₀ a ha) hb hc.nu hc.A
  have h3 : ((nexp h - 1) * h₁.H).1 m = 0 := by
    by_contra h0
    obtain ⟨b, a, hb, ha, hc⟩ := WHat.exists_of_mul_ne h0
    exact hF (r.supp₁ a ha) hb (hc.nu.trans (add_comm _ _)) (hc.A.trans (add_comm _ _))
  have h4 : (h₀.H * (nexp h - 1)).1 m + h₀.H.1 m = ((nexp h - 1) * h₁.H).1 m + h₁.H.1 m := congrArg (fun f : WHat V K => f.1 m) e1
  rwa [h2, h3, zero_add, zero_add] at h4

end Weyl.WHat

/-! ## 2. The Hamiltonians -/

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation SFT.Orientation StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] {δ : WeightSequence J} {C : ℝ}

/-- **The monomials of the holomorphic buildings with area `< C` have `ν ≥ 1`.** -/
theorem one_le_nu_of_mem_holMons (h : UnstableAreaGE δ C) {m : Weyl.Mon (Good H)} (hm : m ∈ holMons δ) (hA : m.A < C) : 1 ≤ m.nu := by
  obtain ⟨γ, hγ, e⟩ := maxHeight_ne_zero_iff.1 hm
  have h1 := h.top_le hγ (by rw [e]; exact hA)
  rw [e] at h1
  change (γ.data.top + 1 : ℤ) ≤ - -m.nu + ((0 : ℕ) : ℤ) at h1
  push_cast at h1
  omega

/-- **The terms with `ν ≤ 1` and area `< C` do not depend on the perturbation.** Let `𝒟₀` and `𝒟₁` be the data of two perturbations, for the same `J`, `δ`, `R` and `𝔉`, with the signs which belong to the orientations `repOr hn hR 𝔉`; and let the unstable components of holomorphic buildings which are not trivial cylinders have area `≥ C`. -/
theorem hamiltonian_eq_of_nu_le_one [Nonempty Q] (hn : 2 ≤ n) (hN : H.IsNondegenerate) (hC : UnstableAreaGE δ C) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
    (𝒟₀ 𝒟₁ : BClass H → ClassData δ) (h₀ : PerturbationData R 𝒟₀) (h₁ : PerturbationData R 𝒟₁) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco 𝔉.basePoint α)
    (S₀ : CountSigns R (unionU 𝒟₀) (unionΛ 𝒟₀) (czParity J) 𝔉.basePoint) (S₁ : CountSigns R (unionU 𝒟₁) (unionΛ 𝒟₁) (czParity J) 𝔉.basePoint) (e₀ : S₀.sgn = signOf (repOr hn hR 𝔉)) (e₁ : S₁.sgn = signOf (repOr hn hR 𝔉))
    {m : Weyl.Mon (Good H)} (hν : m.nu ≤ 1) (hA : m.A < C) :
    ((S₀.rigidCount (h₀.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hamiltonian hN dec).1 m =
      ((S₁.rigidCount (h₁.consistent hn hR) hn hR (isTameFredholm_rep hn hR).1 (moduliCompact hn δ) hN (indOdd_czParity hn hR)).hamiltonian hN dec).1 m := by
  obtain ⟨K₀, hK⟩ := exists_expRel_perturbation J hn hN
  obtain ⟨S₀', S₁', e₀', e₁', b₀, b₁, k₀, k₁, r⟩ := hK K₀ le_rfl δ R hR 𝒟₀ 𝒟₁ h₀ h₁ 𝔉 dec
  obtain rfl : S₀ = S₀' := by
    obtain ⟨⟨s, _⟩, _⟩ := S₀; obtain ⟨⟨s', _⟩, _⟩ := S₀'
    obtain rfl : s = s' := e₀.trans e₀'.symm
    rfl
  obtain rfl : S₁ = S₁' := by
    obtain ⟨⟨s, _⟩, _⟩ := S₁; obtain ⟨⟨s', _⟩, _⟩ := S₁'
    obtain rfl : s = s' := e₁.trans e₁'.symm
    rfl
  exact r.eq_of_nu_le_one (fun b hb hb' => one_le_nu_of_mem_holMons hC hb hb') hν hA

end SFT

/-! The statement is long. It is left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statement and the proof. -/
run_cmd
  for n in ["hamiltonian_eq_of_nu_le_one"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
