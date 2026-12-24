import GWMemoir.General.LinearCRHomotopy
import GWMemoir.General.ChernClass

/-!
# The classical index formula for the linearized operator

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (Theorem 1.11): the
index of the Cauchy–Riemann section on the component of genus `g`, class `A` and `k` marked points
is `2n(1 - g) + 2c₁(A) + 6g - 6 + 2k`.  The part `2n(1 - g) + 2c₁(A)` is the index of the linearized
operator on one noded surface.  The memoir refers for it to the literature on the index of
Cauchy–Riemann operators on punctured surfaces; here it is a named statement.

* `ClassicalIndexFormula E Q`: `ind D = 2 c₁(J; [u]) + dim_ℝ Q · (1 - g_a(S, D))` for every closed noded
  surface, every smooth `u` matched at the nodal pairs, every almost complex structure `J` and every
  operator `D` of Cauchy–Riemann type.
  - `c₁(J; [u])` is `chernNumber J [u]`, the integral over `S` of the pull-back of the Chern–Weil form
    of `(TQ, J)`;
  - `g_a` is `NodalSurface.arithGenus`, `1 + #D + Σ_C (g(C) - 1)`.
* `classicalIndexFormula_iff`: it is enough to know it for one operator for each `(X, u, J)`.
* `ClassicalIndexFormula.linearizedCR`: the formula for the linearization of `∂̄_J`.

The statement is satisfiable, being the Riemann–Roch theorem: on the normalization, a section of
class `(3, δ)`, `0 < δ < 2π`, with asymptotic constants is a section over the closed surface, so that
the operator without the matching conditions has the index `Σ_C (2n (1 - g(C)) + 2 c₁(C))`; the
matching at the nodal pairs are `2n #D` further linear conditions.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Module Polyfold

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

/-- A smooth map has a homology class. -/
lemma IsCentre.punctAdm {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ} (h : IsCentre A δ) :
    PunctAdm E X ∅ u := punctAdm_of_contMDiff (h.smooth.of_le (by simp)) ∅

variable (E Q) in
/-- **The classical index formula**: `ind D = 2 c₁(J; [u]) + dim_ℝ Q · (1 - g_a)`. -/
def ClassicalIndexFormula [CompactSpace Q] [T2Space Q] : Prop :=
  ∀ (m : ℕ) (X : NodalSurface m) (u : X.S → Q) (J : AlmostComplexStructure E Q)
    (A : HolAtlas (E := E) X u) (δ : ℕ → ℝ) (h : IsCentre A δ)
    (D : CROperator (ComplexAlong.of J h.smooth)),
      (D.index h : ℝ) = 2 * chernNumber J h.punctAdm.homologyClass +
        finrank ℝ E * (1 - (X.arithGenus : ℝ))

/-- One operator for each `(X, u, J)` is enough. -/
theorem classicalIndexFormula_iff [CompactSpace Q] [T2Space Q] :
    ClassicalIndexFormula E Q ↔
      ∀ (m : ℕ) (X : NodalSurface m) (u : X.S → Q) (J : AlmostComplexStructure E Q)
        (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (A : HolAtlas (E := E) X u) (δ : ℕ → ℝ)
        (h : IsCentre A δ), ∃ D : CROperator (ComplexAlong.of J hu),
          (D.index h : ℝ) = 2 * chernNumber J h.punctAdm.homologyClass +
            finrank ℝ E * (1 - (X.arithGenus : ℝ)) := by
  constructor
  · intro H m X u J hu A δ h
    obtain ⟨g, -⟩ := exists_metric_isFlatOver (E := E) (Q := Q) ∅ (fun q => chartAt E q)
      (by simp) (by simp) (by simp) 1
    obtain ⟨L, -⟩ := exists_localAddition (E := E) (Q := Q) ∅ (fun q => chartAt E q)
      (by simp) (by simp) (by simp) g 1 1
    exact ⟨linearizedCR J L hu, H m X u J A δ h _⟩
  · intro H m X u J A δ h D
    obtain ⟨D', hD'⟩ := H m X u J h.smooth A δ h
    rw [← hD', D'.index_eq D h]

/-- The formula for the linearization of `∂̄_J` at `u`. -/
theorem ClassicalIndexFormula.linearizedCR [CompactSpace Q] [T2Space Q]
    (H : ClassicalIndexFormula E Q) (J : AlmostComplexStructure E Q) (L : LocalAddition E Q)
    {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ} (h : IsCentre A δ) :
    ((GWMemoir.General.linearizedCR J L h.smooth).index h : ℝ) =
      2 * chernNumber J h.punctAdm.homologyClass + finrank ℝ E * (1 - (X.arithGenus : ℝ)) :=
  H m X u J A δ h _

end GWMemoir.General
