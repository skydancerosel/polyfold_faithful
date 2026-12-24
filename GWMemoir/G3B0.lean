import GWMemoir.G3A0
import GWMemoir.G2D11
import GWMemoir.G2F1
import Polyfold.Chapter18.LinearizationSetLocal

/-!
# Families of branches over the charts of a strong bundle

* `G3Br T k`: over every chart, `k` values in each fibre up to their order, carried to each other by
  the cocycle `T`, and locally given by `k` sc⁺-sections.
* `g3Form`: the forms `conj (br τ l) · kap τ · e₀` on the tori `T_τ`.
-/

set_option autoImplicit false

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

section Br

variable {C : GroupoidalCategory.{1}} {κ : Type*} {Φ : κ → C.Uniformizer}
  {F : κ → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)] {D : ∀ i, GwIsoBunData (Φ i) (F i)}

/-- **A family of `k` branches over the charts.** -/
structure G3Br (T : G2cCocycle D) (k : ℕ) where
  /-- The values, in some order. -/
  val : ∀ i q, Fin k → (D i).rep.L q
  /-- The cocycle carries the values to each other. -/
  equiv : ∀ i j (h : (Φ i).Trans (Φ j)), ∃ π : Equiv.Perm (Fin k), ∀ l,
    T.T i j h (val i h.src l) = val j h.tgt (π l)
  /-- Near every point the values are those of `k` sc⁺-sections. -/
  smooth : ∀ i (q₀ : (Φ i).O), ∃ (V : Set (Φ i).O) (s : Fin k → (Φ i).O → (D i).K), IsOpen V ∧
    q₀ ∈ V ∧ (∀ l, (D i).B.IsScPlusSectionOn (s l) V) ∧
      ∀ q ∈ V, ∃ π : Equiv.Perm (Fin k), ∀ l, s l q = (D i).lift q (val i q (π l))

end Br

section Form

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The `l`-th form on `T_τ`**: the `(0,1)`-form with value `conj (br τ l) · kap τ · e₀` on
`∂_s`. -/
def g3Form (N : G3Num) (J₀ : E →L[ℝ] E) (e₀ : E) (τ : G1ybSh) (l : Fin 24) :
    Form E (g1yb_surf τ) :=
  g2d_ofVal J₀ (g1yb_surf τ) fun x => N.kap τ x • g2d_mul J₀ (conj (N.br τ l)) e₀

end Form

end GWMemoir
