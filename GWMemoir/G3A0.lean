import GWMemoir.G1YB2

/-!
# The scalar data of an equivariant multisection over the shapes of tori

For the shapes `{Re τ > 0}` of the tori `T_τ = ℂ/(iℤ + τℤ)` with the action of `SL₂(ℤ)` and the factor
`c(A, τ)` (the isomorphism `T_τ → T_{Aτ}` is `ζ ↦ c ζ` on the lifts), `G3Num` is

* a family of 24 complex numbers `br τ l`, up to their order, with `br (A τ) = c(A, τ)⁻¹ br τ`
  (weight one), smooth in `τ` for a local choice of the order, equal to `± ε` for large `Re τ`, and
  zero at exactly one shape `τs` up to `SL₂(ℤ)`, there for two of the 24 indices, with a nonzero
  complex derivative;
* an invariant cut-off `kap τ` on the torus, smooth, nonnegative, with positive mean value, and for
  large `Re τ` a fixed radial bump function around the marked point `0`.

The form with value `conj (br τ l) · kap τ · e₀` on `∂_s` is then carried to a form of the same family
by every isomorphism of tori (`g2d_pull_ofVal`).
-/

set_option autoImplicit false

open scoped ContDiff Topology ComplexConjugate
open Set Function Filter

noncomputable section

namespace GWMemoir

local notation "SL2" => Matrix.SpecialLinearGroup (Fin 2) ℤ

/-- The point of `S¹ × S¹` with coordinates `(u, v)`; on `T_τ` it is the class of `u τ + i v`. -/
def g3_pt (p : ℝ × ℝ) : UnitAddCircle × UnitAddCircle :=
  ((p.1 : UnitAddCircle), (p.2 : UnitAddCircle))

/-- **The scalar data of the multisection.** -/
structure G3Num where
  /-- The 24 values, in some order. -/
  br : G1ybSh → Fin 24 → ℂ
  br_smul : ∀ (A : SL2) (τ : G1ybSh), ∃ π : Equiv.Perm (Fin 24), ∀ l,
    br (A • τ) (π l) = (g1yb_c A τ)⁻¹ * br τ l
  br_smooth : ∀ τ₀ : G1ybSh, ∃ (V : Set ℂ) (g : Fin 24 → ℂ → ℂ), IsOpen V ∧ τ₀.1 ∈ V ∧
    (∀ l, ContDiffOn ℝ ∞ (g l) V) ∧
      ∀ τ : G1ybSh, τ.1 ∈ V → ∃ π : Equiv.Perm (Fin 24), ∀ l, br τ (π l) = g l τ.1
  /-- From this height on the values are `± ε`. -/
  h₀ : ℝ
  h₀_pos : 0 < h₀
  ε : ℝ
  ε_pos : 0 < ε
  br_cusp : ∀ τ : G1ybSh, h₀ ≤ τ.1.re → ∃ π : Equiv.Perm (Fin 24), ∀ l,
    br τ (π l) = if l.1 < 12 then (ε : ℂ) else -(ε : ℂ)
  /-- The shape at which there is a zero. -/
  τs : G1ybSh
  br_zero : ∀ τ : G1ybSh, (∃ l, br τ l = 0) ↔ ∃ A : SL2, A • τs = τ
  τs_stab : ∀ A : SL2, A • τs = τs → A = 1 ∨ A = -1
  br_card : (Finset.univ.filter fun l => br τs l = 0).card = 2
  /-- Near `τs` the values are smooth functions; those which vanish at `τs` have a complex derivative
  there, which is not zero. -/
  br_deriv : ∃ (V : Set ℂ) (g : Fin 24 → ℂ → ℂ), IsOpen V ∧ τs.1 ∈ V ∧
    (∀ l, ContDiffOn ℝ ∞ (g l) V) ∧
      (∀ τ : G1ybSh, τ.1 ∈ V → ∃ π : Equiv.Perm (Fin 24), ∀ l, br τ (π l) = g l τ.1) ∧
        ∀ l, g l τs.1 = 0 → ∃ d : ℂ, d ≠ 0 ∧ HasDerivAt (g l) d τs.1
  /-- The cut-off on the tori. -/
  kap : G1ybSh → UnitAddCircle × UnitAddCircle → ℝ
  kap_smul : ∀ (A : SL2) (τ : G1ybSh) (x : UnitAddCircle × UnitAddCircle),
    kap (A • τ) (g1yb_sl A x) = kap τ x
  /-- `kap` is smooth in `(τ, u, v)`. -/
  kap_smooth : ∃ K : ℂ × ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ K {z | 0 < z.1.re} ∧
    ∀ (τ : G1ybSh) (p : ℝ × ℝ), kap τ (g3_pt p) = K (τ.1, p)
  kap_nonneg : ∀ τ x, 0 ≤ kap τ x
  kap_pos : ∀ τ, 0 < kap τ 0
  /-- The radius of the support of the bump function for large `Re τ`; it may be prescribed. -/
  rad : ℝ
  rad_pos : 0 < rad
  rad_lt : rad < 1 / 4
  bump : ℝ → ℝ
  bump_smooth : ContDiff ℝ ∞ fun ζ : ℂ => bump ‖ζ‖
  bump_supp : ∀ t, rad ≤ t → bump t = 0
  /-- For `Re τ ≥ h₀` the cut-off at the class of `ζ`, `|Re ζ| ≤ Re τ / 2`, `|Im ζ| ≤ 1 / 2`, is the
  bump function at `ζ`. -/
  kap_cusp : ∀ τ : G1ybSh, h₀ ≤ τ.1.re → ∀ ζ : ℂ, |ζ.re| ≤ τ.1.re / 2 → |ζ.im| ≤ 1 / 2 →
    kap τ (g1yb_pi τ ζ) = bump ‖ζ‖

end GWMemoir
