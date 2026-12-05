import Polyfold.Chapter1.ScFredholmCriterion
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Sc-Fredholm operators that do not see a factor `ℂ`

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definition 1.1.9 and Proposition 1.1.10,
for an sc-operator on `ℂ ⊕ E` (the constant sc-structure on `ℂ`, Definition 1.1.1) that factors
through the projection onto `E`.  This is the linear algebra behind the index `2n + 2` of the
four-pointed spheres in HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179,
Theorem 4.6 (p. 101): the conformal parameter `κ ∈ ℂ` enters the kernel and not the operator.

* `scOpSnd T`: the sc-operator `(c, e) ↦ T e` on `ℂ ⊕ E`.
* **`isScFredholm_constProd`**: if `S (c, e) = T e` on level `0` and `T` is sc-Fredholm, then `S`
  is sc-Fredholm and `ind S = ind T + 2`.
-/

open Set Function Module

noncomputable section

namespace GWMemoir

open Polyfold

variable {E F : ScBanach}

/-- **The sc-operator `(c, e) ↦ T e` on `ℂ ⊕ E`.** -/
def scOpSnd (T : ScOperator E F) : ScOperator ((ScBanach.const ℂ).prod E) F where
  lvl m := (T m).comp (ContinuousLinearMap.snd ℝ ℂ (E m))
  incl_comm m x := T.incl_comm m x.2

lemma scOpSnd_apply (T : ScOperator E F) (m : ℕ) (p : ((ScBanach.const ℂ).prod E) m) :
    scOpSnd T m p = T m p.2 := rfl

variable {T : ScOperator E F} {S : ScOperator ((ScBanach.const ℂ).prod E) F}

/-- The range of `S₀` is the range of `T₀`. -/
lemma range_constProd (hS : ∀ p, S 0 p = T 0 p.2) :
    LinearMap.range (S 0 : ((ScBanach.const ℂ).prod E) 0 →ₗ[ℝ] F 0) =
      LinearMap.range (T 0 : E 0 →ₗ[ℝ] F 0) := by
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.2, (hS p).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨((0 : ℂ), x), hS _⟩

/-- `ker S₀ ≃ ℂ × ker T₀`. -/
def kerConstProdEquiv (hS : ∀ p, S 0 p = T 0 p.2) :
    LinearMap.ker (S 0 : ((ScBanach.const ℂ).prod E) 0 →ₗ[ℝ] F 0) ≃ₗ[ℝ]
      ℂ × LinearMap.ker (T 0 : E 0 →ₗ[ℝ] F 0) where
  toFun p := (p.1.1, ⟨p.1.2, by
    have h := p.2
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hS] at h
    exact h⟩)
  invFun q := ⟨(q.1, q.2.1), by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hS]
    exact q.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- **An sc-operator on `ℂ ⊕ E` that factors through `E` is sc-Fredholm with index
`ind T + 2`** (2021 Definition 1.1.9 through `isScFredholm_iff`: Fredholm on level `0` and
regularizing).  The kernel is `ℂ × ker T₀`, the range is that of `T₀`, and the level-`m` points of
`ℂ ⊕ E` are `ℂ × E_m`. -/
theorem isScFredholm_constProd (hT : IsScFredholm T) (hS : ∀ p, S 0 p = T 0 p.2) :
    IsScFredholm S ∧ scIndex S = scIndex T + 2 := by
  obtain ⟨hF, hreg⟩ := isScFredholm_iff.1 hT
  have hR := range_constProd hS
  have : FiniteDimensional ℝ (LinearMap.ker (T 0 : E 0 →ₗ[ℝ] F 0)) := hF.finite_ker
  have hker : FiniteDimensional ℝ (LinearMap.ker (S 0 : ((ScBanach.const ℂ).prod E) 0 →ₗ[ℝ] F 0)) :=
    (kerConstProdEquiv hS).symm.finiteDimensional
  have hfr : finrank ℝ (LinearMap.ker (S 0 : ((ScBanach.const ℂ).prod E) 0 →ₗ[ℝ] F 0)) =
      2 + finrank ℝ (LinearMap.ker (T 0 : E 0 →ₗ[ℝ] F 0)) := by
    rw [(kerConstProdEquiv hS).finrank_eq, Module.finrank_prod, Complex.finrank_real_complex]
  refine ⟨isScFredholm_iff.2 ⟨isFredholm_of_banach (S 0) hker ?_ ?_, ?_⟩, ?_⟩
  · have : ((S 0).range : Set (F 0)) = ((T 0).range : Set (F 0)) :=
      congrArg (fun s : Submodule ℝ (F 0) => (s : Set (F 0))) hR
    rw [this]
    exact hF.isClosed_range
  · have h := hF.finite_coker
    change (LinearMap.range (S 0 : ((ScBanach.const ℂ).prod E) 0 →ₗ[ℝ] F 0)).CoFG
    rw [hR]
    exact h
  · intro m p hp
    rw [hS] at hp
    obtain ⟨y, hy⟩ := hreg m p.2 hp
    refine ⟨(p.1, y), ?_⟩
    rw [ScBanach.prod_toBase, ScBanach.const_toBase, hy]
  · unfold scIndex
    rw [hR, hfr]
    push_cast
    ring

end GWMemoir
