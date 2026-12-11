import GWMemoir.S2MobPull

/-!
# The Möbius map from three points of `S²`: the polynomial data and its identities

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (pp. 62–70) and
Theorem 1.12 (p. 9), for genus `0`, three marked points and `Q = ℙ¹ = S²`: the global smooth
chart near the Möbius maps puts the freedom of `PSL₂(ℂ)` on the target, through the Möbius map
`M_p` with `M_p(eᵢ) = pᵢ` for a triple `p = (a, b, c)` of distinct points of `S²`.  This file
gives `M_p` as a projective map of `ℝ³` whose coefficients are polynomials in `(a, b, c)`, and
proves the polynomial identities behind its properties; `GWMemoir.P1Mob` uses them.

## The formula

On Hermitian `2 × 2` matrices (Minkowski space `ℝ^{3,1}`), `y ∈ S²` is the rank-one projector
`H_y = ½ (I + y·σ)`, and `A ∈ GL₂(ℂ)` acts by `H ↦ A H A*`; in the stereographic coordinate
`σ₁ = holChart 1` this is `z ↦ (αz + β)/(γz + δ)`.  For the `A` sending the lines of `e₂, e₀, e₁`
(`z = ∞, 1, −i`) to those of `c, a, b`, the action can be written without choosing the lines:
with `λ₀ = 1 − ⟨b, c⟩`, `λ₁ = 1 − ⟨a, c⟩`, `λ₂ = 1 − ⟨a, b⟩` and `s(y) = 1 − y₀ − y₁ − y₂`,

  `N(y) = s(y) n + y₀ λ₀ a + y₁ λ₁ b + y₂ λ₂ c`,   `D(y) = s(y) d + y₀ λ₀ + y₁ λ₁ + y₂ λ₂`,

  `d = ½ (3 − ⟨a, b⟩ − ⟨a, c⟩ − ⟨b, c⟩ − ⟨a, b × c⟩)`,
  `n = ½ (a + b + c − b × c − c × a − a × b − ⟨b, c⟩ a − ⟨a, c⟩ b − ⟨a, b⟩ c)`,

and `M_p(y) = N(y) / D(y)`.  The `4 × 4` matrix `Λ = [[d, ℓᵀ], [n, L]]`, `ℓ_k = λ_k − d`,
`L e_k = λ_k p_k − n`, is a Lorentz matrix up to the factor `c² = λ₀ λ₁ λ₂`, so the inverse is the
projective map of `η Λᵀ η`:

  `D'(x) = d − ⟨n, x⟩`,   `N'(x)_k = D'(x) − λ_k (1 − ⟨p_k, x⟩)`.

## The identities (for `a, b, c ∈ S²`)

* `p1m_num_sq`: `‖N(y)‖² = D(y)²` for `y ∈ S²`; `p1m_inum_sq`: `‖N'(x)‖² = D'(x)²` for `x ∈ S²`;
* `p1m_ell_sq`, `p1m_nn_sq`: `d² − ‖ℓ‖² = c²` and `d² − ‖n‖² = c²` (the first row and column of
  `Λ`);
* `p1m_inv_den`, `p1m_inv_num_*`: `d D(y) − ⟨n, N(y)⟩ = c²` and
  `λ_k (D(y) − ⟨p_k, N(y)⟩) = c² (1 − y_k)` (`ΛᵀηΛ = c² η`, so `M' ∘ M = id`);
* `p1m_fwd_den`, `p1m_fwd_num_*`: `d D'(x) + ⟨ℓ, N'(x)⟩ = c²` and
  `n D'(x) + L N'(x) = c² x` (`ΛηΛᵀ = c² η`, so `M ∘ M' = id`);
* `p1m_cross_*`: `N(y) × L w = D(y) L(y × w) − ⟨ℓ, y × w⟩ N(y)` for `y ∈ S²`, `w ⊥ y`: the
  identity behind `M(y) × dM_y(w) = dM_y(y × w)`, i.e. the holomorphy of `M_p` for `jStd`.

Each identity is checked by `linear_combination` against the relations `‖a‖² = ‖b‖² = ‖c‖² = 1`
(and `‖y‖² = 1`, `⟨y, w⟩ = 0` where they enter), with coefficients found by reduction modulo these
relations.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

/-! ## 1. Coordinates of the cross product, smoothness rules -/

lemma p1m_crossL_zero (x y : E3) : crossL x y 0 = x 1 * y 2 - x 2 * y 1 := by
  simp [crossL_apply, cross_apply]

lemma p1m_crossL_one (x y : E3) : crossL x y 1 = x 2 * y 0 - x 0 * y 2 := by
  simp [crossL_apply, cross_apply]

lemma p1m_crossL_two (x y : E3) : crossL x y 2 = x 0 * y 1 - x 1 * y 0 := by
  simp [crossL_apply, cross_apply]

@[fun_prop] theorem p1m_contDiff_inner {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → E3} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => (inner ℝ (f x) (g x) : ℝ) := ContDiff.inner ℝ hf hg

@[fun_prop] theorem p1m_contDiff_crossL {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → E3} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => crossL (f x) (g x) :=
  (crossL.contDiff.comp hf).clm_apply hg

/-! ## 2. The coefficients -/

/-- The basis vector `e_i` of `ℝ³` (the marked point `pt i` of `sphere3`). -/
def p1ME (i : Fin 3) : E3 := EuclideanSpace.single i 1

/-- `d = ½ (3 − ⟨a, b⟩ − ⟨a, c⟩ − ⟨b, c⟩ − ⟨a, b × c⟩)`. -/
def p1MDd (a b c : E3) : ℝ :=
  (3 - inner ℝ a b - inner ℝ a c - inner ℝ b c - inner ℝ a (crossL b c)) / 2

/-- `n = ½ (a + b + c − b × c − c × a − a × b − ⟨b, c⟩ a − ⟨a, c⟩ b − ⟨a, b⟩ c)`. -/
def p1MNn (a b c : E3) : E3 :=
  (1 / 2 : ℝ) • (a + b + c - crossL b c - crossL c a - crossL a b - inner ℝ b c • a -
    inner ℝ a c • b - inner ℝ a b • c)

/-- `c² = λ₀ λ₁ λ₂ = (1 − ⟨b, c⟩)(1 − ⟨a, c⟩)(1 − ⟨a, b⟩)`. -/
def p1MC2 (a b c : E3) : ℝ := (1 - inner ℝ b c) * (1 - inner ℝ a c) * (1 - inner ℝ a b)

/-- **The numerator** `N(y) = s(y) n + y₀ λ₀ a + y₁ λ₁ b + y₂ λ₂ c`. -/
def p1MNum (a b c y : E3) : E3 :=
  (1 - y 0 - y 1 - y 2) • p1MNn a b c + (y 0 * (1 - inner ℝ b c)) • a +
    (y 1 * (1 - inner ℝ a c)) • b + (y 2 * (1 - inner ℝ a b)) • c

/-- **The denominator** `D(y) = s(y) d + y₀ λ₀ + y₁ λ₁ + y₂ λ₂`. -/
def p1MDen (a b c y : E3) : ℝ :=
  (1 - y 0 - y 1 - y 2) * p1MDd a b c + y 0 * (1 - inner ℝ b c) + y 1 * (1 - inner ℝ a c) +
    y 2 * (1 - inner ℝ a b)

/-- The linear part `L w = N(w) − N(0)` of the numerator. -/
def p1MNumL (a b c w : E3) : E3 :=
  (-(w 0 + w 1 + w 2)) • p1MNn a b c + (w 0 * (1 - inner ℝ b c)) • a +
    (w 1 * (1 - inner ℝ a c)) • b + (w 2 * (1 - inner ℝ a b)) • c

/-- The linear part `⟨ℓ, w⟩ = D(w) − D(0)` of the denominator. -/
def p1MDenL (a b c w : E3) : ℝ :=
  (-(w 0 + w 1 + w 2)) * p1MDd a b c + w 0 * (1 - inner ℝ b c) + w 1 * (1 - inner ℝ a c) +
    w 2 * (1 - inner ℝ a b)

/-- **The denominator of the inverse**, `D'(x) = d − ⟨n, x⟩`. -/
def p1MIDen (a b c x : E3) : ℝ := p1MDd a b c - inner ℝ (p1MNn a b c) x

/-- **The numerator of the inverse**, `N'(x)_k = D'(x) − λ_k (1 − ⟨p_k, x⟩)`. -/
def p1MINum (a b c x : E3) : E3 :=
  p1MIDen a b c x • (p1ME 0 + p1ME 1 + p1ME 2) -
    ((1 - inner ℝ b c) * (1 - inner ℝ a x)) • p1ME 0 -
    ((1 - inner ℝ a c) * (1 - inner ℝ b x)) • p1ME 1 -
    ((1 - inner ℝ a b) * (1 - inner ℝ c x)) • p1ME 2

lemma p1MNn_apply (a b c : E3) (i : Fin 3) : p1MNn a b c i = 1 / 2 * (a i + b i + c i -
    crossL b c i - crossL c a i - crossL a b i - inner ℝ b c * a i - inner ℝ a c * b i -
    inner ℝ a b * c i) := by
  simp [p1MNn]

lemma p1MNum_apply (a b c y : E3) (i : Fin 3) : p1MNum a b c y i =
    (1 - y 0 - y 1 - y 2) * p1MNn a b c i + y 0 * (1 - inner ℝ b c) * a i +
    y 1 * (1 - inner ℝ a c) * b i + y 2 * (1 - inner ℝ a b) * c i := by
  simp [p1MNum]

lemma p1MNumL_apply (a b c w : E3) (i : Fin 3) : p1MNumL a b c w i =
    (-(w 0 + w 1 + w 2)) * p1MNn a b c i + w 0 * (1 - inner ℝ b c) * a i +
    w 1 * (1 - inner ℝ a c) * b i + w 2 * (1 - inner ℝ a b) * c i := by
  simp [p1MNumL]

lemma p1MINum_zero (a b c x : E3) :
    p1MINum a b c x 0 = p1MIDen a b c x - (1 - inner ℝ b c) * (1 - inner ℝ a x) := by
  simp [p1MINum, p1ME]

lemma p1MINum_one (a b c x : E3) :
    p1MINum a b c x 1 = p1MIDen a b c x - (1 - inner ℝ a c) * (1 - inner ℝ b x) := by
  simp [p1MINum, p1ME]

lemma p1MINum_two (a b c x : E3) :
    p1MINum a b c x 2 = p1MIDen a b c x - (1 - inner ℝ a b) * (1 - inner ℝ c x) := by
  simp [p1MINum, p1ME]

/-- `N(y) = N(0) + L y`. -/
lemma p1MNum_eq_add (a b c y : E3) : p1MNum a b c y = p1MNn a b c + p1MNumL a b c y := by
  ext i
  simp only [PiLp.add_apply, p1MNum_apply, p1MNumL_apply]
  ring

/-- `D(y) = d + ⟨ℓ, y⟩`. -/
lemma p1MDen_eq_add (a b c y : E3) : p1MDen a b c y = p1MDd a b c + p1MDenL a b c y := by
  simp only [p1MDen, p1MDenL]
  ring

/-- `⟨ℓ, y⟩ = ∑ (λ_k − d) y_k`. -/
lemma p1MDenL_eq (a b c y : E3) : p1MDenL a b c y =
    (1 - inner ℝ b c - p1MDd a b c) * y 0 + (1 - inner ℝ a c - p1MDd a b c) * y 1 +
      (1 - inner ℝ a b - p1MDd a b c) * y 2 := by
  simp only [p1MDenL]
  ring

/-! ## 3. Smoothness of the coefficients -/

theorem p1m_contDiff_num : ContDiff ℝ ∞
    (fun q : E3 × E3 × E3 × E3 => p1MNum q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  unfold p1MNum p1MNn
  fun_prop

theorem p1m_contDiff_den : ContDiff ℝ ∞
    (fun q : E3 × E3 × E3 × E3 => p1MDen q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  unfold p1MDen p1MDd
  fun_prop

theorem p1m_contDiff_inum : ContDiff ℝ ∞
    (fun q : E3 × E3 × E3 × E3 => p1MINum q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  unfold p1MINum p1MIDen p1MDd p1MNn
  fun_prop

theorem p1m_contDiff_iden : ContDiff ℝ ∞
    (fun q : E3 × E3 × E3 × E3 => p1MIDen q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  unfold p1MIDen p1MDd p1MNn
  fun_prop

/-! ## 4. The identities -/

section Identities

variable {a b c : E3} (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1)
  (hb : b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 = 1) (hc : c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 = 1)


include ha hb hc in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
/-- **`‖N(y)‖² = D(y)²`** for `y ∈ S²`. -/
theorem p1m_num_sq {y : E3} (hy : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1) :
    inner ℝ (p1MNum a b c y) (p1MNum a b c y) = p1MDen a b c y ^ 2 := by
  simp only [p1m_crossL_zero, p1m_crossL_one, p1m_crossL_two, p1MNum_apply, p1MNumL_apply,
      p1MDen, p1MDenL, p1MNn_apply, p1MDd, p1MC2, p1MIDen, p1MINum_zero, p1MINum_one, p1MINum_two,
      inner_E3]
  linear_combination ((a 0)^2*(b 0)^2*(c 0)^2/4 + (a 0)^2*(b 0)^2*(c 1)^2/4 + (a 0)^2*(b 0)^2*(c
    2)^2/4 - (a 0)^2*(b 0)^2/4 + (a 0)^2*(b 1)^2*(c 0)^2/4 + (a 0)^2*(b 1)^2*(c 1)^2/4 - (a
    0)^2*(b 1)^2*(c 2)^2/4 + (a 0)^2*(b 1)^2/4 + (a 0)^2*(b 1)*(b 2)*(c 1)*(c 2) - (a 0)^2*(b
    1)*(c 1) + (a 0)^2*(b 2)^2*(c 0)^2/4 - (a 0)^2*(b 2)^2*(c 1)^2/4 + (a 0)^2*(b 2)^2*(c 2)^2/4 +
    (a 0)^2*(b 2)^2/4 - (a 0)^2*(b 2)*(c 2) - (a 0)^2*(c 0)^2/4 + (a 0)^2*(c 1)^2/4 + (a 0)^2*(c
    2)^2/4 + (a 0)^2/4 + (a 0)*(a 1)*(b 0)*(b 1)*(c 2)^2 - (a 0)*(a 1)*(b 0)*(b 1) - (a 0)*(a
    1)*(b 0)*(b 2)*(c 1)*(c 2) + (a 0)*(a 1)*(b 0)*(c 1) - (a 0)*(a 1)*(b 1)*(b 2)*(c 0)*(c 2) +
    (a 0)*(a 1)*(b 1)*(c 0) + (a 0)*(a 1)*(b 2)^2*(c 0)*(c 1) - (a 0)*(a 1)*(c 0)*(c 1) - (a 0)*(a
    2)*(b 0)*(b 1)*(c 1)*(c 2) + (a 0)*(a 2)*(b 0)*(b 2)*(c 1)^2 - (a 0)*(a 2)*(b 0)*(b 2) + (a
    0)*(a 2)*(b 0)*(c 2) + (a 0)*(a 2)*(b 1)^2*(c 0)*(c 2) - (a 0)*(a 2)*(b 1)*(b 2)*(c 0)*(c 1) +
    (a 0)*(a 2)*(b 2)*(c 0) - (a 0)*(a 2)*(c 0)*(c 2) + (a 0)*(b 0)*(b 1)*(c 1) + (a 0)*(b 0)*(b
    2)*(c 2) - (a 0)*(b 0)*(c 1)^2 - (a 0)*(b 0)*(c 2)^2 - (a 0)*(b 1)^2*(c 0) + (a 0)*(b 1)*(c
    0)*(c 1) - (a 0)*(b 2)^2*(c 0) + (a 0)*(b 2)*(c 0)*(c 2) + (a 1)^2*(b 0)^2*(c 0)^2/4 + (a
    1)^2*(b 0)^2*(c 1)^2/4 - (a 1)^2*(b 0)^2*(c 2)^2/4 + (a 1)^2*(b 0)^2/4 + (a 1)^2*(b 0)*(b
    2)*(c 0)*(c 2) - (a 1)^2*(b 0)*(c 0) + (a 1)^2*(b 1)^2*(c 0)^2/4 + (a 1)^2*(b 1)^2*(c 1)^2/4 +
    (a 1)^2*(b 1)^2*(c 2)^2/4 - (a 1)^2*(b 1)^2/4 - (a 1)^2*(b 2)^2*(c 0)^2/4 + (a 1)^2*(b 2)^2*(c
    1)^2/4 + (a 1)^2*(b 2)^2*(c 2)^2/4 + (a 1)^2*(b 2)^2/4 - (a 1)^2*(b 2)*(c 2) + (a 1)^2*(c
    0)^2/4 - (a 1)^2*(c 1)^2/4 + (a 1)^2*(c 2)^2/4 + (a 1)^2/4 + (a 1)*(a 2)*(b 0)^2*(c 1)*(c 2) -
    (a 1)*(a 2)*(b 0)*(b 1)*(c 0)*(c 2) - (a 1)*(a 2)*(b 0)*(b 2)*(c 0)*(c 1) + (a 1)*(a 2)*(b
    1)*(b 2)*(c 0)^2 - (a 1)*(a 2)*(b 1)*(b 2) + (a 1)*(a 2)*(b 1)*(c 2) + (a 1)*(a 2)*(b 2)*(c 1)
    - (a 1)*(a 2)*(c 1)*(c 2) - (a 1)*(b 0)^2*(c 1) + (a 1)*(b 0)*(b 1)*(c 0) + (a 1)*(b 0)*(c
    0)*(c 1) + (a 1)*(b 1)*(b 2)*(c 2) - (a 1)*(b 1)*(c 0)^2 - (a 1)*(b 1)*(c 2)^2 - (a 1)*(b
    2)^2*(c 1) + (a 1)*(b 2)*(c 1)*(c 2) + (a 2)^2*(b 0)^2*(c 0)^2/4 - (a 2)^2*(b 0)^2*(c 1)^2/4 +
    (a 2)^2*(b 0)^2*(c 2)^2/4 + (a 2)^2*(b 0)^2/4 + (a 2)^2*(b 0)*(b 1)*(c 0)*(c 1) - (a 2)^2*(b
    0)*(c 0) - (a 2)^2*(b 1)^2*(c 0)^2/4 + (a 2)^2*(b 1)^2*(c 1)^2/4 + (a 2)^2*(b 1)^2*(c 2)^2/4 +
    (a 2)^2*(b 1)^2/4 - (a 2)^2*(b 1)*(c 1) + (a 2)^2*(b 2)^2*(c 0)^2/4 + (a 2)^2*(b 2)^2*(c
    1)^2/4 + (a 2)^2*(b 2)^2*(c 2)^2/4 - (a 2)^2*(b 2)^2/4 + (a 2)^2*(c 0)^2/4 + (a 2)^2*(c 1)^2/4
    - (a 2)^2*(c 2)^2/4 + (a 2)^2/4 - (a 2)*(b 0)^2*(c 2) + (a 2)*(b 0)*(b 2)*(c 0) + (a 2)*(b
    0)*(c 0)*(c 2) - (a 2)*(b 1)^2*(c 2) + (a 2)*(b 1)*(b 2)*(c 1) + (a 2)*(b 1)*(c 1)*(c 2) - (a
    2)*(b 2)*(c 0)^2 - (a 2)*(b 2)*(c 1)^2 - (b 0)^2*(c 0)^2/4 + (b 0)^2*(c 1)^2/4 + (b 0)^2*(c
    2)^2/4 + (b 0)^2/4 - (b 0)*(b 1)*(c 0)*(c 1) - (b 0)*(b 2)*(c 0)*(c 2) + (b 1)^2*(c 0)^2/4 -
    (b 1)^2*(c 1)^2/4 + (b 1)^2*(c 2)^2/4 + (b 1)^2/4 - (b 1)*(b 2)*(c 1)*(c 2) + (b 2)^2*(c
    0)^2/4 + (b 2)^2*(c 1)^2/4 - (b 2)^2*(c 2)^2/4 + (b 2)^2/4 + (c 0)^2/4 + (c 1)^2/4 + (c 2)^2/4
    - 1/4) * hy + ((b 0)^2*(c 0)^2*(y 0)*(y 1)/2 + (b 0)^2*(c 0)^2*(y 0)*(y 2)/2 - 3*(b 0)^2*(c
    0)^2*(y 0)/2 + (b 0)^2*(c 0)^2*(y 1)*(y 2)/2 - 3*(b 0)^2*(c 0)^2*(y 1)/2 - 3*(b 0)^2*(c
    0)^2*(y 2)/2 + 5*(b 0)^2*(c 0)^2/2 + (b 0)^2*(c 1)^2*(y 0)*(y 1)/2 - (b 0)^2*(c 1)^2*(y 0)*(y
    2)/2 - (b 0)^2*(c 1)^2*(y 0)/2 - (b 0)^2*(c 1)^2*(y 1)*(y 2)/2 - (b 0)^2*(c 1)^2*(y 1)/2 + (b
    0)^2*(c 1)^2*(y 2)/2 + (b 0)^2*(c 1)^2/2 + (b 0)^2*(c 2)^2*(y 0)*(y 1)/2 - (b 0)^2*(c 2)^2*(y
    0)*(y 2)/2 - (b 0)^2*(c 2)^2*(y 0)/2 - (b 0)^2*(c 2)^2*(y 1)*(y 2)/2 - (b 0)^2*(c 2)^2*(y 1)/2
    + (b 0)^2*(c 2)^2*(y 2)/2 + (b 0)^2*(c 2)^2/2 - (b 0)^2*(y 0)*(y 1)/2 + (b 0)^2*(y 0)*(y 2)/2
    + (b 0)^2*(y 0)/2 + (b 0)^2*(y 1)*(y 2)/2 + (b 0)^2*(y 1)/2 - (b 0)^2*(y 2)/2 - (b 0)^2/2 +
    2*(b 0)*(b 1)*(c 0)*(c 1)*(y 1)*(y 2) - 2*(b 0)*(b 1)*(c 0)*(c 1)*(y 1) - 2*(b 0)*(b 1)*(c
    0)*(c 1)*(y 2) + 2*(b 0)*(b 1)*(c 0)*(c 1) + 2*(b 0)*(b 2)*(c 0)*(c 2)*(y 1)*(y 2) - 2*(b
    0)*(b 2)*(c 0)*(c 2)*(y 1) - 2*(b 0)*(b 2)*(c 0)*(c 2)*(y 2) + 2*(b 0)*(b 2)*(c 0)*(c 2) -
    2*(b 0)*(c 0)*(y 1)*(y 2) + 2*(b 0)*(c 0)*(y 1) + 2*(b 0)*(c 0)*(y 2) - 2*(b 0)*(c 0) - (b
    1)^2*(c 0)^2*(y 0)*(y 1)/2 + (b 1)^2*(c 0)^2*(y 0)*(y 2)/2 - (b 1)^2*(c 0)^2*(y 0)/2 - (b
    1)^2*(c 0)^2*(y 1)*(y 2)/2 + (b 1)^2*(c 0)^2*(y 1)/2 - (b 1)^2*(c 0)^2*(y 2)/2 + (b 1)^2*(c
    0)^2/2 - (b 1)^2*(c 1)^2*(y 0)*(y 1)/2 - (b 1)^2*(c 1)^2*(y 0)*(y 2)/2 + (b 1)^2*(c 1)^2*(y
    0)/2 + (b 1)^2*(c 1)^2*(y 1)*(y 2)/2 - (b 1)^2*(c 1)^2*(y 1)/2 - (b 1)^2*(c 1)^2*(y 2)/2 + (b
    1)^2*(c 1)^2/2 - (b 1)^2*(c 2)^2*(y 0)*(y 1)/2 - (b 1)^2*(c 2)^2*(y 0)*(y 2)/2 + (b 1)^2*(c
    2)^2*(y 0)/2 - (b 1)^2*(c 2)^2*(y 1)*(y 2)/2 + (b 1)^2*(c 2)^2*(y 1)/2 + (b 1)^2*(c 2)^2*(y
    2)/2 - (b 1)^2*(c 2)^2/2 + (b 1)^2*(y 0)*(y 1)/2 + (b 1)^2*(y 0)*(y 2)/2 - (b 1)^2*(y 0)/2 +
    (b 1)^2*(y 1)*(y 2)/2 - (b 1)^2*(y 1)/2 - (b 1)^2*(y 2)/2 + (b 1)^2/2 + 2*(b 1)*(b 2)*(c 1)*(c
    2)*(y 1)*(y 2) - 2*(b 1)*(b 2)*(c 1)*(c 2)*(y 1) - 2*(b 1)*(b 2)*(c 1)*(c 2)*(y 2) + 2*(b
    1)*(b 2)*(c 1)*(c 2) - 2*(b 1)*(c 1)*(y 1)*(y 2) + 2*(b 1)*(c 1)*(y 1) + 2*(b 1)*(c 1)*(y 2) -
    2*(b 1)*(c 1) - (b 2)^2*(c 0)^2*(y 0)*(y 1)/2 + (b 2)^2*(c 0)^2*(y 0)*(y 2)/2 - (b 2)^2*(c
    0)^2*(y 0)/2 - (b 2)^2*(c 0)^2*(y 1)*(y 2)/2 + (b 2)^2*(c 0)^2*(y 1)/2 - (b 2)^2*(c 0)^2*(y
    2)/2 + (b 2)^2*(c 0)^2/2 - (b 2)^2*(c 1)^2*(y 0)*(y 1)/2 - (b 2)^2*(c 1)^2*(y 0)*(y 2)/2 + (b
    2)^2*(c 1)^2*(y 0)/2 - (b 2)^2*(c 1)^2*(y 1)*(y 2)/2 + (b 2)^2*(c 1)^2*(y 1)/2 + (b 2)^2*(c
    1)^2*(y 2)/2 - (b 2)^2*(c 1)^2/2 - (b 2)^2*(c 2)^2*(y 0)*(y 1)/2 - (b 2)^2*(c 2)^2*(y 0)*(y
    2)/2 + (b 2)^2*(c 2)^2*(y 0)/2 + (b 2)^2*(c 2)^2*(y 1)*(y 2)/2 - (b 2)^2*(c 2)^2*(y 1)/2 - (b
    2)^2*(c 2)^2*(y 2)/2 + (b 2)^2*(c 2)^2/2 + (b 2)^2*(y 0)*(y 1)/2 + (b 2)^2*(y 0)*(y 2)/2 - (b
    2)^2*(y 0)/2 + (b 2)^2*(y 1)*(y 2)/2 - (b 2)^2*(y 1)/2 - (b 2)^2*(y 2)/2 + (b 2)^2/2 - 2*(b
    2)*(c 2)*(y 1)*(y 2) + 2*(b 2)*(c 2)*(y 1) + 2*(b 2)*(c 2)*(y 2) - 2*(b 2)*(c 2) + (c 0)^2*(y
    0)*(y 1)/2 - (c 0)^2*(y 0)*(y 2)/2 + (c 0)^2*(y 0)/2 + (c 0)^2*(y 1)*(y 2)/2 - (c 0)^2*(y 1)/2
    + (c 0)^2*(y 2)/2 - (c 0)^2/2 + (c 1)^2*(y 0)*(y 1)/2 + (c 1)^2*(y 0)*(y 2)/2 - (c 1)^2*(y
    0)/2 + (c 1)^2*(y 1)*(y 2)/2 - (c 1)^2*(y 1)/2 - (c 1)^2*(y 2)/2 + (c 1)^2/2 + (c 2)^2*(y
    0)*(y 1)/2 + (c 2)^2*(y 0)*(y 2)/2 - (c 2)^2*(y 0)/2 + (c 2)^2*(y 1)*(y 2)/2 - (c 2)^2*(y 1)/2
    - (c 2)^2*(y 2)/2 + (c 2)^2/2 - (y 0)*(y 1)/2 - (y 0)*(y 2)/2 + (y 0)/2 + (y 1)*(y 2)/2 - (y
    1)/2 - (y 2)/2 + 1/2) * ha + (2*(a 0)*(a 1)*(c 0)*(c 1)*(y 0)*(y 2) - 2*(a 0)*(a 1)*(c 0)*(c
    1)*(y 0) - 2*(a 0)*(a 1)*(c 0)*(c 1)*(y 2) + 2*(a 0)*(a 1)*(c 0)*(c 1) + 2*(a 0)*(a 2)*(c
    0)*(c 2)*(y 0)*(y 2) - 2*(a 0)*(a 2)*(c 0)*(c 2)*(y 0) - 2*(a 0)*(a 2)*(c 0)*(c 2)*(y 2) +
    2*(a 0)*(a 2)*(c 0)*(c 2) - 2*(a 0)*(c 0)*(y 0)*(y 2) + 2*(a 0)*(c 0)*(y 0) + 2*(a 0)*(c 0)*(y
    2) - 2*(a 0)*(c 0) - (a 1)^2*(c 0)^2*(y 0)*(y 1) - (a 1)^2*(c 0)^2*(y 0)*(y 2) + 2*(a 1)^2*(c
    0)^2*(y 0) + (a 1)^2*(c 0)^2*(y 1) + (a 1)^2*(c 0)^2*(y 2) - 2*(a 1)^2*(c 0)^2 - (a 1)^2*(c
    1)^2*(y 0)*(y 1) + (a 1)^2*(c 1)^2*(y 0)*(y 2) + (a 1)^2*(c 1)^2*(y 1) - (a 1)^2*(c 1)^2*(y 2)
    - (a 1)^2*(c 2)^2*(y 0)*(y 1) + (a 1)^2*(c 2)^2*(y 0) + (a 1)^2*(c 2)^2*(y 1) - (a 1)^2*(c
    2)^2 + (a 1)^2*(y 0)*(y 1) - (a 1)^2*(y 0) - (a 1)^2*(y 1) + (a 1)^2 + 2*(a 1)*(a 2)*(c 1)*(c
    2)*(y 0)*(y 2) - 2*(a 1)*(a 2)*(c 1)*(c 2)*(y 0) - 2*(a 1)*(a 2)*(c 1)*(c 2)*(y 2) + 2*(a
    1)*(a 2)*(c 1)*(c 2) - 2*(a 1)*(c 1)*(y 0)*(y 2) + 2*(a 1)*(c 1)*(y 0) + 2*(a 1)*(c 1)*(y 2) -
    2*(a 1)*(c 1) - (a 2)^2*(c 0)^2*(y 0)*(y 1) - (a 2)^2*(c 0)^2*(y 0)*(y 2) + 2*(a 2)^2*(c
    0)^2*(y 0) + (a 2)^2*(c 0)^2*(y 1) + (a 2)^2*(c 0)^2*(y 2) - 2*(a 2)^2*(c 0)^2 - (a 2)^2*(c
    1)^2*(y 0)*(y 1) + (a 2)^2*(c 1)^2*(y 0) + (a 2)^2*(c 1)^2*(y 1) - (a 2)^2*(c 1)^2 - (a
    2)^2*(c 2)^2*(y 0)*(y 1) + (a 2)^2*(c 2)^2*(y 0)*(y 2) + (a 2)^2*(c 2)^2*(y 1) - (a 2)^2*(c
    2)^2*(y 2) + (a 2)^2*(y 0)*(y 1) - (a 2)^2*(y 0) - (a 2)^2*(y 1) + (a 2)^2 - 2*(a 2)*(c 2)*(y
    0)*(y 2) + 2*(a 2)*(c 2)*(y 0) + 2*(a 2)*(c 2)*(y 2) - 2*(a 2)*(c 2) + (c 0)^2*(y 0)*(y 1) +
    (c 0)^2*(y 0)*(y 2) - 2*(c 0)^2*(y 0) - (c 0)^2*(y 1) - (c 0)^2*(y 2) + 2*(c 0)^2 + (c 1)^2*(y
    0)*(y 1) - (c 1)^2*(y 0) - (c 1)^2*(y 1) + (c 1)^2 + (c 2)^2*(y 0)*(y 1) - (c 2)^2*(y 0) - (c
    2)^2*(y 1) + (c 2)^2 - (y 0)*(y 1) + (y 0)*(y 2) + (y 1) - (y 2)) * hb + (2*(a 0)*(a 1)*(b
    0)*(b 1)*(y 0)*(y 1) - 2*(a 0)*(a 1)*(b 0)*(b 1)*(y 0) - 2*(a 0)*(a 1)*(b 0)*(b 1)*(y 1) +
    2*(a 0)*(a 1)*(b 0)*(b 1) + 2*(a 0)*(a 2)*(b 0)*(b 2)*(y 0)*(y 1) - 2*(a 0)*(a 2)*(b 0)*(b
    2)*(y 0) - 2*(a 0)*(a 2)*(b 0)*(b 2)*(y 1) + 2*(a 0)*(a 2)*(b 0)*(b 2) - 2*(a 0)*(b 0)*(y
    0)*(y 1) + 2*(a 0)*(b 0)*(y 0) + 2*(a 0)*(b 0)*(y 1) - 2*(a 0)*(b 0) + 2*(a 1)^2*(b 1)^2*(y
    0)*(y 1) - 2*(a 1)^2*(b 1)^2*(y 0) - 2*(a 1)^2*(b 1)^2*(y 1) + 2*(a 1)^2*(b 1)^2 + (a 1)^2*(b
    2)^2*(y 0)*(y 1) - (a 1)^2*(b 2)^2*(y 0) - (a 1)^2*(b 2)^2*(y 1) + (a 1)^2*(b 2)^2 - (a
    1)^2*(y 0)*(y 1) + (a 1)^2*(y 0) + (a 1)^2*(y 1) - (a 1)^2 + 2*(a 1)*(a 2)*(b 1)*(b 2)*(y
    0)*(y 1) - 2*(a 1)*(a 2)*(b 1)*(b 2)*(y 0) - 2*(a 1)*(a 2)*(b 1)*(b 2)*(y 1) + 2*(a 1)*(a
    2)*(b 1)*(b 2) - 2*(a 1)*(b 1)*(y 0)*(y 1) + 2*(a 1)*(b 1)*(y 0) + 2*(a 1)*(b 1)*(y 1) - 2*(a
    1)*(b 1) + (a 2)^2*(b 1)^2*(y 0)*(y 1) - (a 2)^2*(b 1)^2*(y 0) - (a 2)^2*(b 1)^2*(y 1) + (a
    2)^2*(b 1)^2 + 2*(a 2)^2*(b 2)^2*(y 0)*(y 1) - 2*(a 2)^2*(b 2)^2*(y 0) - 2*(a 2)^2*(b 2)^2*(y
    1) + 2*(a 2)^2*(b 2)^2 - (a 2)^2*(y 0)*(y 1) + (a 2)^2*(y 0) + (a 2)^2*(y 1) - (a 2)^2 - 2*(a
    2)*(b 2)*(y 0)*(y 1) + 2*(a 2)*(b 2)*(y 0) + 2*(a 2)*(b 2)*(y 1) - 2*(a 2)*(b 2) - (b 1)^2*(y
    0)*(y 1) + (b 1)^2*(y 0) + (b 1)^2*(y 1) - (b 1)^2 - (b 2)^2*(y 0)*(y 1) + (b 2)^2*(y 0) + (b
    2)^2*(y 1) - (b 2)^2 + 2*(y 0)*(y 1) - 2*(y 0) - 2*(y 1) + 2) * hc

include ha hb hc in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
/-- **The first row of `Λ`**: `d² − ‖ℓ‖² = c²`. -/
theorem p1m_ell_sq :
    p1MDd a b c ^ 2 - ((1 - inner ℝ b c - p1MDd a b c) ^ 2 + (1 - inner ℝ a c - p1MDd a b c) ^ 2 +
      (1 - inner ℝ a b - p1MDd a b c) ^ 2) = p1MC2 a b c := by
  simp only [p1m_crossL_zero, p1m_crossL_one, p1m_crossL_two, p1MNum_apply, p1MNumL_apply,
      p1MDen, p1MDenL, p1MNn_apply, p1MDd, p1MC2, p1MIDen, p1MINum_zero, p1MINum_one, p1MINum_two,
      inner_E3]
  linear_combination ((b 0)^2*(c 0)^2 - (b 0)^2/2 + (b 0)*(b 1)*(c 0)*(c 1) + (b 0)*(b 2)*(c 0)*(c
    2) - (b 1)^2*(c 2)^2/2 + (b 1)*(b 2)*(c 1)*(c 2) - (b 2)^2*(c 1)^2/2 - (c 0)^2/2) * ha + ((a
    0)*(a 1)*(c 0)*(c 1) + (a 0)*(a 2)*(c 0)*(c 2) - (a 1)^2*(c 0)^2 - (a 1)^2*(c 2)^2/2 + (a
    1)^2/2 + (a 1)*(a 2)*(c 1)*(c 2) - (a 2)^2*(c 0)^2 - (a 2)^2*(c 1)^2/2 + (a 2)^2/2 + (c 0)^2/2
    - 1/2) * hb + ((a 0)*(a 1)*(b 0)*(b 1) + (a 0)*(a 2)*(b 0)*(b 2) + (a 1)^2*(b 1)^2 + (a
    1)^2*(b 2)^2/2 - (a 1)^2/2 + (a 1)*(a 2)*(b 1)*(b 2) + (a 2)^2*(b 1)^2/2 + (a 2)^2*(b 2)^2 -
    (a 2)^2/2 - (b 1)^2/2 - (b 2)^2/2) * hc

include ha hb hc in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
/-- **The first column of `Λ`**: `d² − ‖n‖² = c²`. -/
theorem p1m_nn_sq :
    p1MDd a b c ^ 2 - inner ℝ (p1MNn a b c) (p1MNn a b c) = p1MC2 a b c := by
  simp only [p1m_crossL_zero, p1m_crossL_one, p1m_crossL_two, p1MNum_apply, p1MNumL_apply,
      p1MDen, p1MDenL, p1MNn_apply, p1MDd, p1MC2, p1MIDen, p1MINum_zero, p1MINum_one, p1MINum_two,
      inner_E3]
  linear_combination (-5*(b 0)^2*(c 0)^2/4 - (b 0)^2*(c 1)^2/4 - (b 0)^2*(c 2)^2/4 + (b 0)^2/4 -
    (b 0)*(b 1)*(c 0)*(c 1) - (b 0)*(b 2)*(c 0)*(c 2) + (b 0)*(c 0) - (b 1)^2*(c 0)^2/4 - (b
    1)^2*(c 1)^2/4 + (b 1)^2*(c 2)^2/4 - (b 1)^2/4 - (b 1)*(b 2)*(c 1)*(c 2) + (b 1)*(c 1) - (b
    2)^2*(c 0)^2/4 + (b 2)^2*(c 1)^2/4 - (b 2)^2*(c 2)^2/4 - (b 2)^2/4 + (b 2)*(c 2) + (c 0)^2/4 -
    (c 1)^2/4 - (c 2)^2/4 - 1/4) * ha + (-(a 0)*(a 1)*(c 0)*(c 1) - (a 0)*(a 2)*(c 0)*(c 2) + (a
    0)*(c 0) + (a 1)^2*(c 0)^2 + (a 1)^2*(c 2)^2/2 - (a 1)^2/2 - (a 1)*(a 2)*(c 1)*(c 2) + (a
    1)*(c 1) + (a 2)^2*(c 0)^2 + (a 2)^2*(c 1)^2/2 - (a 2)^2/2 + (a 2)*(c 2) - (c 0)^2 - (c 1)^2/2
    - (c 2)^2/2) * hb + (-(a 0)*(a 1)*(b 0)*(b 1) - (a 0)*(a 2)*(b 0)*(b 2) + (a 0)*(b 0) - (a
    1)^2*(b 1)^2 - (a 1)^2*(b 2)^2/2 + (a 1)^2/2 - (a 1)*(a 2)*(b 1)*(b 2) + (a 1)*(b 1) - (a
    2)^2*(b 1)^2/2 - (a 2)^2*(b 2)^2 + (a 2)^2/2 + (a 2)*(b 2) + (b 1)^2/2 + (b 2)^2/2 - 1) * hc

include ha hb hc in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
/-- `d D(y) − ⟨n, N(y)⟩ = c²`. -/
theorem p1m_inv_den (y : E3) :
    p1MDd a b c * p1MDen a b c y - inner ℝ (p1MNn a b c) (p1MNum a b c y) = p1MC2 a b c := by
  simp only [p1m_crossL_zero, p1m_crossL_one, p1m_crossL_two, p1MNum_apply, p1MNumL_apply,
      p1MDen, p1MDenL, p1MNn_apply, p1MDd, p1MC2, p1MIDen, p1MINum_zero, p1MINum_one, p1MINum_two,
      inner_E3]
  linear_combination (3*(b 0)^2*(c 0)^2*(y 0)/4 + 3*(b 0)^2*(c 0)^2*(y 1)/4 + 3*(b 0)^2*(c 0)^2*(y
    2)/4 - 5*(b 0)^2*(c 0)^2/4 + (b 0)^2*(c 1)^2*(y 0)/4 + (b 0)^2*(c 1)^2*(y 1)/4 - (b 0)^2*(c
    1)^2*(y 2)/4 - (b 0)^2*(c 1)^2/4 + (b 0)^2*(c 2)^2*(y 0)/4 + (b 0)^2*(c 2)^2*(y 1)/4 - (b
    0)^2*(c 2)^2*(y 2)/4 - (b 0)^2*(c 2)^2/4 - (b 0)^2*(y 0)/4 - (b 0)^2*(y 1)/4 + (b 0)^2*(y 2)/4
    + (b 0)^2/4 + (b 0)*(b 1)*(c 0)*(c 1)*(y 1) + (b 0)*(b 1)*(c 0)*(c 1)*(y 2) - (b 0)*(b 1)*(c
    0)*(c 1) + (b 0)*(b 2)*(c 0)*(c 2)*(y 1) + (b 0)*(b 2)*(c 0)*(c 2)*(y 2) - (b 0)*(b 2)*(c
    0)*(c 2) - (b 0)*(c 0)*(y 1) - (b 0)*(c 0)*(y 2) + (b 0)*(c 0) + (b 1)^2*(c 0)^2*(y 0)/4 - (b
    1)^2*(c 0)^2*(y 1)/4 + (b 1)^2*(c 0)^2*(y 2)/4 - (b 1)^2*(c 0)^2/4 - (b 1)^2*(c 1)^2*(y 0)/4 +
    (b 1)^2*(c 1)^2*(y 1)/4 + (b 1)^2*(c 1)^2*(y 2)/4 - (b 1)^2*(c 1)^2/4 - (b 1)^2*(c 2)^2*(y
    0)/4 - (b 1)^2*(c 2)^2*(y 1)/4 - (b 1)^2*(c 2)^2*(y 2)/4 + (b 1)^2*(c 2)^2/4 + (b 1)^2*(y 0)/4
    + (b 1)^2*(y 1)/4 + (b 1)^2*(y 2)/4 - (b 1)^2/4 + (b 1)*(b 2)*(c 1)*(c 2)*(y 1) + (b 1)*(b
    2)*(c 1)*(c 2)*(y 2) - (b 1)*(b 2)*(c 1)*(c 2) - (b 1)*(c 1)*(y 1) - (b 1)*(c 1)*(y 2) + (b
    1)*(c 1) + (b 2)^2*(c 0)^2*(y 0)/4 - (b 2)^2*(c 0)^2*(y 1)/4 + (b 2)^2*(c 0)^2*(y 2)/4 - (b
    2)^2*(c 0)^2/4 - (b 2)^2*(c 1)^2*(y 0)/4 - (b 2)^2*(c 1)^2*(y 1)/4 - (b 2)^2*(c 1)^2*(y 2)/4 +
    (b 2)^2*(c 1)^2/4 - (b 2)^2*(c 2)^2*(y 0)/4 + (b 2)^2*(c 2)^2*(y 1)/4 + (b 2)^2*(c 2)^2*(y
    2)/4 - (b 2)^2*(c 2)^2/4 + (b 2)^2*(y 0)/4 + (b 2)^2*(y 1)/4 + (b 2)^2*(y 2)/4 - (b 2)^2/4 -
    (b 2)*(c 2)*(y 1) - (b 2)*(c 2)*(y 2) + (b 2)*(c 2) - (c 0)^2*(y 0)/4 + (c 0)^2*(y 1)/4 - (c
    0)^2*(y 2)/4 + (c 0)^2/4 + (c 1)^2*(y 0)/4 + (c 1)^2*(y 1)/4 + (c 1)^2*(y 2)/4 - (c 1)^2/4 +
    (c 2)^2*(y 0)/4 + (c 2)^2*(y 1)/4 + (c 2)^2*(y 2)/4 - (c 2)^2/4 - (y 0)/4 + (y 1)/4 + (y 2)/4
    - 1/4) * ha + ((a 0)*(a 1)*(c 0)*(c 1)*(y 0) + (a 0)*(a 1)*(c 0)*(c 1)*(y 2) - (a 0)*(a 1)*(c
    0)*(c 1) + (a 0)*(a 2)*(c 0)*(c 2)*(y 0) + (a 0)*(a 2)*(c 0)*(c 2)*(y 2) - (a 0)*(a 2)*(c
    0)*(c 2) - (a 0)*(c 0)*(y 0) - (a 0)*(c 0)*(y 2) + (a 0)*(c 0) - (a 1)^2*(c 0)^2*(y 0) - (a
    1)^2*(c 0)^2*(y 1)/2 - (a 1)^2*(c 0)^2*(y 2)/2 + (a 1)^2*(c 0)^2 - (a 1)^2*(c 1)^2*(y 1)/2 +
    (a 1)^2*(c 1)^2*(y 2)/2 - (a 1)^2*(c 2)^2*(y 0)/2 - (a 1)^2*(c 2)^2*(y 1)/2 + (a 1)^2*(c
    2)^2/2 + (a 1)^2*(y 0)/2 + (a 1)^2*(y 1)/2 - (a 1)^2/2 + (a 1)*(a 2)*(c 1)*(c 2)*(y 0) + (a
    1)*(a 2)*(c 1)*(c 2)*(y 2) - (a 1)*(a 2)*(c 1)*(c 2) - (a 1)*(c 1)*(y 0) - (a 1)*(c 1)*(y 2) +
    (a 1)*(c 1) - (a 2)^2*(c 0)^2*(y 0) - (a 2)^2*(c 0)^2*(y 1)/2 - (a 2)^2*(c 0)^2*(y 2)/2 + (a
    2)^2*(c 0)^2 - (a 2)^2*(c 1)^2*(y 0)/2 - (a 2)^2*(c 1)^2*(y 1)/2 + (a 2)^2*(c 1)^2/2 - (a
    2)^2*(c 2)^2*(y 1)/2 + (a 2)^2*(c 2)^2*(y 2)/2 + (a 2)^2*(y 0)/2 + (a 2)^2*(y 1)/2 - (a 2)^2/2
    - (a 2)*(c 2)*(y 0) - (a 2)*(c 2)*(y 2) + (a 2)*(c 2) + (c 0)^2*(y 0) + (c 0)^2*(y 1)/2 + (c
    0)^2*(y 2)/2 - (c 0)^2 + (c 1)^2*(y 0)/2 + (c 1)^2*(y 1)/2 - (c 1)^2/2 + (c 2)^2*(y 0)/2 + (c
    2)^2*(y 1)/2 - (c 2)^2/2 - (y 1)/2 + (y 2)/2) * hb + ((a 0)*(a 1)*(b 0)*(b 1)*(y 0) + (a 0)*(a
    1)*(b 0)*(b 1)*(y 1) - (a 0)*(a 1)*(b 0)*(b 1) + (a 0)*(a 2)*(b 0)*(b 2)*(y 0) + (a 0)*(a
    2)*(b 0)*(b 2)*(y 1) - (a 0)*(a 2)*(b 0)*(b 2) - (a 0)*(b 0)*(y 0) - (a 0)*(b 0)*(y 1) + (a
    0)*(b 0) + (a 1)^2*(b 1)^2*(y 0) + (a 1)^2*(b 1)^2*(y 1) - (a 1)^2*(b 1)^2 + (a 1)^2*(b
    2)^2*(y 0)/2 + (a 1)^2*(b 2)^2*(y 1)/2 - (a 1)^2*(b 2)^2/2 - (a 1)^2*(y 0)/2 - (a 1)^2*(y 1)/2
    + (a 1)^2/2 + (a 1)*(a 2)*(b 1)*(b 2)*(y 0) + (a 1)*(a 2)*(b 1)*(b 2)*(y 1) - (a 1)*(a 2)*(b
    1)*(b 2) - (a 1)*(b 1)*(y 0) - (a 1)*(b 1)*(y 1) + (a 1)*(b 1) + (a 2)^2*(b 1)^2*(y 0)/2 + (a
    2)^2*(b 1)^2*(y 1)/2 - (a 2)^2*(b 1)^2/2 + (a 2)^2*(b 2)^2*(y 0) + (a 2)^2*(b 2)^2*(y 1) - (a
    2)^2*(b 2)^2 - (a 2)^2*(y 0)/2 - (a 2)^2*(y 1)/2 + (a 2)^2/2 - (a 2)*(b 2)*(y 0) - (a 2)*(b
    2)*(y 1) + (a 2)*(b 2) - (b 1)^2*(y 0)/2 - (b 1)^2*(y 1)/2 + (b 1)^2/2 - (b 2)^2*(y 0)/2 - (b
    2)^2*(y 1)/2 + (b 2)^2/2 + (y 0) + (y 1) - 1) * hc

include ha hb hc in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
/-- `λ_0 (D(y) − ⟨p_0, N(y)⟩) = c² (1 − y_0)`. -/
theorem p1m_inv_num_0 (y : E3) :
    (1 - inner ℝ b c) * (p1MDen a b c y - inner ℝ a (p1MNum a b c y)) =
      p1MC2 a b c * (1 - y 0) := by
  simp only [p1m_crossL_zero, p1m_crossL_one, p1m_crossL_two, p1MNum_apply, p1MNumL_apply,
      p1MDen, p1MDenL, p1MNn_apply, p1MDd, p1MC2, p1MIDen, p1MINum_zero, p1MINum_one, p1MINum_two,
      inner_E3]
  linear_combination (-(b 0)^2*(c 0)^2*(y 0)/2 + (b 0)^2*(c 0)^2*(y 1)/2 + (b 0)^2*(c 0)^2*(y 2)/2
    - (b 0)^2*(c 0)^2/2 - (b 0)*(b 1)*(c 0)*(c 1)*(y 0) + (b 0)*(b 1)*(c 0)*(c 1)*(y 1) + (b 0)*(b
    1)*(c 0)*(c 1)*(y 2) - (b 0)*(b 1)*(c 0)*(c 1) - (b 0)*(b 2)*(c 0)*(c 2)*(y 0) + (b 0)*(b
    2)*(c 0)*(c 2)*(y 1) + (b 0)*(b 2)*(c 0)*(c 2)*(y 2) - (b 0)*(b 2)*(c 0)*(c 2) + (b 0)*(c
    0)*(y 0) - (b 0)*(c 0)*(y 1) - (b 0)*(c 0)*(y 2) + (b 0)*(c 0) - (b 1)^2*(c 1)^2*(y 0)/2 + (b
    1)^2*(c 1)^2*(y 1)/2 + (b 1)^2*(c 1)^2*(y 2)/2 - (b 1)^2*(c 1)^2/2 - (b 1)*(b 2)*(c 1)*(c
    2)*(y 0) + (b 1)*(b 2)*(c 1)*(c 2)*(y 1) + (b 1)*(b 2)*(c 1)*(c 2)*(y 2) - (b 1)*(b 2)*(c
    1)*(c 2) + (b 1)*(c 1)*(y 0) - (b 1)*(c 1)*(y 1) - (b 1)*(c 1)*(y 2) + (b 1)*(c 1) - (b
    2)^2*(c 2)^2*(y 0)/2 + (b 2)^2*(c 2)^2*(y 1)/2 + (b 2)^2*(c 2)^2*(y 2)/2 - (b 2)^2*(c 2)^2/2 +
    (b 2)*(c 2)*(y 0) - (b 2)*(c 2)*(y 1) - (b 2)*(c 2)*(y 2) + (b 2)*(c 2) - (y 0)/2 + (y 1)/2 +
    (y 2)/2 - 1/2) * ha

include ha hb hc in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
/-- `λ_1 (D(y) − ⟨p_1, N(y)⟩) = c² (1 − y_1)`. -/
theorem p1m_inv_num_1 (y : E3) :
    (1 - inner ℝ a c) * (p1MDen a b c y - inner ℝ b (p1MNum a b c y)) =
      p1MC2 a b c * (1 - y 1) := by
  simp only [p1m_crossL_zero, p1m_crossL_one, p1m_crossL_two, p1MNum_apply, p1MNumL_apply,
      p1MDen, p1MDenL, p1MNn_apply, p1MDd, p1MC2, p1MIDen, p1MINum_zero, p1MINum_one, p1MINum_two,
      inner_E3]
  linear_combination ((b 0)^2*(c 0)^2*(y 0)/2 - (b 0)^2*(c 0)^2*(y 1)/2 + (b 0)^2*(c 0)^2*(y 2)/2
    - (b 0)^2*(c 0)^2/2 + (b 1)^2*(c 0)^2*(y 0)/2 - (b 1)^2*(c 0)^2*(y 1)/2 + (b 1)^2*(c 0)^2*(y
    2)/2 - (b 1)^2*(c 0)^2/2 + (b 2)^2*(c 0)^2*(y 0)/2 - (b 2)^2*(c 0)^2*(y 1)/2 + (b 2)^2*(c
    0)^2*(y 2)/2 - (b 2)^2*(c 0)^2/2 - (c 0)^2*(y 0)/2 + (c 0)^2*(y 1)/2 - (c 0)^2*(y 2)/2 + (c
    0)^2/2) * ha + ((a 0)*(a 1)*(c 0)*(c 1)*(y 0) - (a 0)*(a 1)*(c 0)*(c 1)*(y 1) + (a 0)*(a 1)*(c
    0)*(c 1)*(y 2) - (a 0)*(a 1)*(c 0)*(c 1) + (a 0)*(a 2)*(c 0)*(c 2)*(y 0) - (a 0)*(a 2)*(c
    0)*(c 2)*(y 1) + (a 0)*(a 2)*(c 0)*(c 2)*(y 2) - (a 0)*(a 2)*(c 0)*(c 2) - (a 0)*(c 0)*(y 0) +
    (a 0)*(c 0)*(y 1) - (a 0)*(c 0)*(y 2) + (a 0)*(c 0) - (a 1)^2*(c 0)^2*(y 0)/2 + (a 1)^2*(c
    0)^2*(y 1)/2 - (a 1)^2*(c 0)^2*(y 2)/2 + (a 1)^2*(c 0)^2/2 + (a 1)^2*(c 1)^2*(y 0)/2 - (a
    1)^2*(c 1)^2*(y 1)/2 + (a 1)^2*(c 1)^2*(y 2)/2 - (a 1)^2*(c 1)^2/2 + (a 1)*(a 2)*(c 1)*(c
    2)*(y 0) - (a 1)*(a 2)*(c 1)*(c 2)*(y 1) + (a 1)*(a 2)*(c 1)*(c 2)*(y 2) - (a 1)*(a 2)*(c
    1)*(c 2) - (a 1)*(c 1)*(y 0) + (a 1)*(c 1)*(y 1) - (a 1)*(c 1)*(y 2) + (a 1)*(c 1) - (a
    2)^2*(c 0)^2*(y 0)/2 + (a 2)^2*(c 0)^2*(y 1)/2 - (a 2)^2*(c 0)^2*(y 2)/2 + (a 2)^2*(c 0)^2/2 +
    (a 2)^2*(c 2)^2*(y 0)/2 - (a 2)^2*(c 2)^2*(y 1)/2 + (a 2)^2*(c 2)^2*(y 2)/2 - (a 2)^2*(c
    2)^2/2 - (a 2)*(c 2)*(y 0) + (a 2)*(c 2)*(y 1) - (a 2)*(c 2)*(y 2) + (a 2)*(c 2) + (c 0)^2*(y
    0)/2 - (c 0)^2*(y 1)/2 + (c 0)^2*(y 2)/2 - (c 0)^2/2 + (y 0)/2 - (y 1)/2 + (y 2)/2 - 1/2) * hb

include ha hb hc in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
/-- `λ_2 (D(y) − ⟨p_2, N(y)⟩) = c² (1 − y_2)`. -/
theorem p1m_inv_num_2 (y : E3) :
    (1 - inner ℝ a b) * (p1MDen a b c y - inner ℝ c (p1MNum a b c y)) =
      p1MC2 a b c * (1 - y 2) := by
  simp only [p1m_crossL_zero, p1m_crossL_one, p1m_crossL_two, p1MNum_apply, p1MNumL_apply,
      p1MDen, p1MDenL, p1MNn_apply, p1MDd, p1MC2, p1MIDen, p1MINum_zero, p1MINum_one, p1MINum_two,
      inner_E3]
  linear_combination ((b 0)^2*(c 0)^2*(y 0)/2 + (b 0)^2*(c 0)^2*(y 1)/2 - (b 0)^2*(c 0)^2*(y 2)/2
    - (b 0)^2*(c 0)^2/2 + (b 0)^2*(c 1)^2*(y 0)/2 + (b 0)^2*(c 1)^2*(y 1)/2 - (b 0)^2*(c 1)^2*(y
    2)/2 - (b 0)^2*(c 1)^2/2 + (b 0)^2*(c 2)^2*(y 0)/2 + (b 0)^2*(c 2)^2*(y 1)/2 - (b 0)^2*(c
    2)^2*(y 2)/2 - (b 0)^2*(c 2)^2/2 - (b 0)^2*(y 0)/2 - (b 0)^2*(y 1)/2 + (b 0)^2*(y 2)/2 + (b
    0)^2/2) * ha + (-(a 1)^2*(c 0)^2*(y 0)/2 - (a 1)^2*(c 0)^2*(y 1)/2 + (a 1)^2*(c 0)^2*(y 2)/2 +
    (a 1)^2*(c 0)^2/2 - (a 1)^2*(c 1)^2*(y 0)/2 - (a 1)^2*(c 1)^2*(y 1)/2 + (a 1)^2*(c 1)^2*(y
    2)/2 + (a 1)^2*(c 1)^2/2 - (a 1)^2*(c 2)^2*(y 0)/2 - (a 1)^2*(c 2)^2*(y 1)/2 + (a 1)^2*(c
    2)^2*(y 2)/2 + (a 1)^2*(c 2)^2/2 + (a 1)^2*(y 0)/2 + (a 1)^2*(y 1)/2 - (a 1)^2*(y 2)/2 - (a
    1)^2/2 - (a 2)^2*(c 0)^2*(y 0)/2 - (a 2)^2*(c 0)^2*(y 1)/2 + (a 2)^2*(c 0)^2*(y 2)/2 + (a
    2)^2*(c 0)^2/2 - (a 2)^2*(c 1)^2*(y 0)/2 - (a 2)^2*(c 1)^2*(y 1)/2 + (a 2)^2*(c 1)^2*(y 2)/2 +
    (a 2)^2*(c 1)^2/2 - (a 2)^2*(c 2)^2*(y 0)/2 - (a 2)^2*(c 2)^2*(y 1)/2 + (a 2)^2*(c 2)^2*(y
    2)/2 + (a 2)^2*(c 2)^2/2 + (a 2)^2*(y 0)/2 + (a 2)^2*(y 1)/2 - (a 2)^2*(y 2)/2 - (a 2)^2/2 +
    (c 0)^2*(y 0)/2 + (c 0)^2*(y 1)/2 - (c 0)^2*(y 2)/2 - (c 0)^2/2 + (c 1)^2*(y 0)/2 + (c 1)^2*(y
    1)/2 - (c 1)^2*(y 2)/2 - (c 1)^2/2 + (c 2)^2*(y 0)/2 + (c 2)^2*(y 1)/2 - (c 2)^2*(y 2)/2 - (c
    2)^2/2 - (y 0)/2 - (y 1)/2 + (y 2)/2 + 1/2) * hb + ((a 0)*(a 1)*(b 0)*(b 1)*(y 0) + (a 0)*(a
    1)*(b 0)*(b 1)*(y 1) - (a 0)*(a 1)*(b 0)*(b 1)*(y 2) - (a 0)*(a 1)*(b 0)*(b 1) + (a 0)*(a
    2)*(b 0)*(b 2)*(y 0) + (a 0)*(a 2)*(b 0)*(b 2)*(y 1) - (a 0)*(a 2)*(b 0)*(b 2)*(y 2) - (a
    0)*(a 2)*(b 0)*(b 2) - (a 0)*(b 0)*(y 0) - (a 0)*(b 0)*(y 1) + (a 0)*(b 0)*(y 2) + (a 0)*(b 0)
    + (a 1)^2*(b 1)^2*(y 0) + (a 1)^2*(b 1)^2*(y 1) - (a 1)^2*(b 1)^2*(y 2) - (a 1)^2*(b 1)^2 + (a
    1)^2*(b 2)^2*(y 0)/2 + (a 1)^2*(b 2)^2*(y 1)/2 - (a 1)^2*(b 2)^2*(y 2)/2 - (a 1)^2*(b 2)^2/2 -
    (a 1)^2*(y 0)/2 - (a 1)^2*(y 1)/2 + (a 1)^2*(y 2)/2 + (a 1)^2/2 + (a 1)*(a 2)*(b 1)*(b 2)*(y
    0) + (a 1)*(a 2)*(b 1)*(b 2)*(y 1) - (a 1)*(a 2)*(b 1)*(b 2)*(y 2) - (a 1)*(a 2)*(b 1)*(b 2) -
    (a 1)*(b 1)*(y 0) - (a 1)*(b 1)*(y 1) + (a 1)*(b 1)*(y 2) + (a 1)*(b 1) + (a 2)^2*(b 1)^2*(y
    0)/2 + (a 2)^2*(b 1)^2*(y 1)/2 - (a 2)^2*(b 1)^2*(y 2)/2 - (a 2)^2*(b 1)^2/2 + (a 2)^2*(b
    2)^2*(y 0) + (a 2)^2*(b 2)^2*(y 1) - (a 2)^2*(b 2)^2*(y 2) - (a 2)^2*(b 2)^2 - (a 2)^2*(y 0)/2
    - (a 2)^2*(y 1)/2 + (a 2)^2*(y 2)/2 + (a 2)^2/2 - (a 2)*(b 2)*(y 0) - (a 2)*(b 2)*(y 1) + (a
    2)*(b 2)*(y 2) + (a 2)*(b 2) - (b 1)^2*(y 0)/2 - (b 1)^2*(y 1)/2 + (b 1)^2*(y 2)/2 + (b 1)^2/2
    - (b 2)^2*(y 0)/2 - (b 2)^2*(y 1)/2 + (b 2)^2*(y 2)/2 + (b 2)^2/2 + (y 0) + (y 1) - (y 2) - 1)
    * hc

include ha hb hc in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
/-- `d D'(x) + ⟨ℓ, N'(x)⟩ = c²`. -/
theorem p1m_fwd_den (x : E3) :
    p1MDd a b c * p1MIDen a b c x + ((1 - inner ℝ b c - p1MDd a b c) * p1MINum a b c x 0 +
      (1 - inner ℝ a c - p1MDd a b c) * p1MINum a b c x 1 +
      (1 - inner ℝ a b - p1MDd a b c) * p1MINum a b c x 2) = p1MC2 a b c := by
  simp only [p1m_crossL_zero, p1m_crossL_one, p1m_crossL_two, p1MNum_apply, p1MNumL_apply,
      p1MDen, p1MDenL, p1MNn_apply, p1MDd, p1MC2, p1MIDen, p1MINum_zero, p1MINum_one, p1MINum_two,
      inner_E3]
  linear_combination ((b 0)^2*(c 0)^2 - (b 0)^2*(c 0)*(x 0)/2 + (b 0)^2*(c 1)*(x 1)/2 + (b 0)^2*(c
    2)*(x 2)/2 - (b 0)^2/2 + (b 0)*(b 1)*(c 0)*(c 1) - (b 0)*(b 1)*(c 0)*(x 1)/2 - (b 0)*(b 1)*(c
    1)*(x 0)/2 + (b 0)*(b 2)*(c 0)*(c 2) - (b 0)*(b 2)*(c 0)*(x 2)/2 - (b 0)*(b 2)*(c 2)*(x 0)/2 -
    (b 0)*(c 0)^2*(x 0)/2 - (b 0)*(c 0)*(c 1)*(x 1)/2 - (b 0)*(c 0)*(c 2)*(x 2)/2 + (b 0)*(x 0)/2
    - (b 1)^2*(c 2)^2/2 + (b 1)^2*(c 2)*(x 2)/2 + (b 1)*(b 2)*(c 1)*(c 2) - (b 1)*(b 2)*(c 1)*(x
    2)/2 - (b 1)*(b 2)*(c 2)*(x 1)/2 + (b 1)*(c 0)^2*(x 1)/2 - (b 1)*(c 0)*(c 1)*(x 0)/2 - (b
    1)*(c 1)*(c 2)*(x 2)/2 + (b 1)*(c 2)^2*(x 1)/2 - (b 2)^2*(c 1)^2/2 + (b 2)^2*(c 1)*(x 1)/2 +
    (b 2)*(c 0)^2*(x 2)/2 - (b 2)*(c 0)*(c 2)*(x 0)/2 + (b 2)*(c 1)^2*(x 2)/2 - (b 2)*(c 1)*(c
    2)*(x 1)/2 - (c 0)^2/2 + (c 0)*(x 0)/2) * ha + ((a 0)*(a 1)*(c 0)*(c 1) - (a 0)*(a 1)*(c 0)*(x
    1)/2 - (a 0)*(a 1)*(c 1)*(x 0)/2 + (a 0)*(a 2)*(c 0)*(c 2) - (a 0)*(a 2)*(c 0)*(x 2)/2 - (a
    0)*(a 2)*(c 2)*(x 0)/2 - (a 0)*(c 0)^2*(x 0)/2 - (a 0)*(c 0)*(c 1)*(x 1)/2 - (a 0)*(c 0)*(c
    2)*(x 2)/2 + (a 0)*(x 0)/2 - (a 1)^2*(c 0)^2 + (a 1)^2*(c 0)*(x 0)/2 - (a 1)^2*(c 1)*(x 1)/2 -
    (a 1)^2*(c 2)^2/2 + (a 1)^2/2 + (a 1)*(a 2)*(c 1)*(c 2) - (a 1)*(a 2)*(c 1)*(x 2)/2 - (a 1)*(a
    2)*(c 2)*(x 1)/2 + (a 1)*(c 0)^2*(x 1)/2 - (a 1)*(c 0)*(c 1)*(x 0)/2 - (a 1)*(c 1)*(c 2)*(x
    2)/2 + (a 1)*(c 2)^2*(x 1)/2 - (a 2)^2*(c 0)^2 + (a 2)^2*(c 0)*(x 0)/2 - (a 2)^2*(c 1)^2/2 -
    (a 2)^2*(c 2)*(x 2)/2 + (a 2)^2/2 + (a 2)*(c 0)^2*(x 2)/2 - (a 2)*(c 0)*(c 2)*(x 0)/2 + (a
    2)*(c 1)^2*(x 2)/2 - (a 2)*(c 1)*(c 2)*(x 1)/2 + (c 0)^2/2 + (c 1)*(x 1)/2 + (c 2)*(x 2)/2 -
    1/2) * hb + ((a 0)*(a 1)*(b 0)*(b 1) - (a 0)*(a 1)*(b 0)*(x 1)/2 - (a 0)*(a 1)*(b 1)*(x 0)/2 +
    (a 0)*(a 2)*(b 0)*(b 2) - (a 0)*(a 2)*(b 0)*(x 2)/2 - (a 0)*(a 2)*(b 2)*(x 0)/2 - (a 0)*(b
    0)*(b 1)*(x 1)/2 - (a 0)*(b 0)*(b 2)*(x 2)/2 + (a 0)*(b 1)^2*(x 0)/2 + (a 0)*(b 2)^2*(x 0)/2 +
    (a 1)^2*(b 0)*(x 0)/2 + (a 1)^2*(b 1)^2 - (a 1)^2*(b 1)*(x 1)/2 + (a 1)^2*(b 2)^2/2 - (a
    1)^2/2 + (a 1)*(a 2)*(b 1)*(b 2) - (a 1)*(a 2)*(b 1)*(x 2)/2 - (a 1)*(a 2)*(b 2)*(x 1)/2 - (a
    1)*(b 0)*(b 1)*(x 0)/2 - (a 1)*(b 1)^2*(x 1)/2 - (a 1)*(b 1)*(b 2)*(x 2)/2 + (a 1)*(x 1)/2 +
    (a 2)^2*(b 0)*(x 0)/2 + (a 2)^2*(b 1)^2/2 + (a 2)^2*(b 2)^2 - (a 2)^2*(b 2)*(x 2)/2 - (a
    2)^2/2 - (a 2)*(b 0)*(b 2)*(x 0)/2 - (a 2)*(b 1)*(b 2)*(x 1)/2 - (a 2)*(b 2)^2*(x 2)/2 + (a
    2)*(x 2)/2 - (b 1)^2/2 + (b 1)*(x 1)/2 - (b 2)^2/2 + (b 2)*(x 2)/2) * hc

include ha hb hc in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
/-- Coordinate `0` of `n D'(x) + L N'(x) = c² x`. -/
theorem p1m_fwd_num_0 (x : E3) :
    p1MNn a b c 0 * p1MIDen a b c x +
      (p1MINum a b c x 0 * ((1 - inner ℝ b c) * a 0 - p1MNn a b c 0) +
        p1MINum a b c x 1 * ((1 - inner ℝ a c) * b 0 - p1MNn a b c 0) +
        p1MINum a b c x 2 * ((1 - inner ℝ a b) * c 0 - p1MNn a b c 0)) = p1MC2 a b c * x 0 := by
  simp only [p1m_crossL_zero, p1m_crossL_one, p1m_crossL_two, p1MNum_apply, p1MNumL_apply,
      p1MDen, p1MDenL, p1MNn_apply, p1MDd, p1MC2, p1MIDen, p1MINum_zero, p1MINum_one, p1MINum_two,
      inner_E3]
  linear_combination (-(b 0)^2*(c 0)^2*(x 0)/2 - (b 0)^2*(c 0)*(c 1)*(x 1)/2 - (b 0)^2*(c 0)*(c
    2)*(x 2)/2 + (b 0)^2*(c 0)/2 - (b 0)*(b 1)*(c 0)^2*(x 1)/2 - (b 0)*(b 1)*(c 1)^2*(x 1)/2 - (b
    0)*(b 1)*(c 1)*(c 2)*(x 2)/2 + (b 0)*(b 1)*(c 1)/2 - (b 0)*(b 2)*(c 0)^2*(x 2)/2 - (b 0)*(b
    2)*(c 1)*(c 2)*(x 1)/2 - (b 0)*(b 2)*(c 2)^2*(x 2)/2 + (b 0)*(b 2)*(c 2)/2 + (b 0)*(c 0)^2/2 +
    (b 0)*(c 1)*(x 1)/2 + (b 0)*(c 2)*(x 2)/2 - (b 0)/2 - (b 1)^2*(c 0)*(c 1)*(x 1)/2 + (b 1)^2*(c
    1)^2*(x 0)/2 - (b 1)*(b 2)*(c 0)*(c 1)*(x 2)/2 - (b 1)*(b 2)*(c 0)*(c 2)*(x 1)/2 + (b 1)*(b
    2)*(c 1)*(c 2)*(x 0) + (b 1)*(c 0)*(c 1)/2 + (b 1)*(c 0)*(x 1)/2 - (b 1)*(c 1)*(x 0) - (b
    2)^2*(c 0)*(c 2)*(x 2)/2 + (b 2)^2*(c 2)^2*(x 0)/2 + (b 2)*(c 0)*(c 2)/2 + (b 2)*(c 0)*(x 2)/2
    - (b 2)*(c 2)*(x 0) - (c 0)/2 + (x 0)/2) * ha + (-(a 0)*(a 1)*(c 0)^2*(x 1)/2 - (a 0)*(a 1)*(c
    1)^2*(x 1)/2 - (a 0)*(a 1)*(c 1)*(c 2)*(x 2)/2 + (a 0)*(a 1)*(c 1)/2 - (a 0)*(a 2)*(c 0)^2*(x
    2)/2 - (a 0)*(a 2)*(c 1)*(c 2)*(x 1)/2 - (a 0)*(a 2)*(c 2)^2*(x 2)/2 + (a 0)*(a 2)*(c 2)/2 +
    (a 0)*(c 0)^2/2 + (a 0)*(c 1)*(x 1)/2 + (a 0)*(c 2)*(x 2)/2 - (a 0)/2 + (a 1)^2*(c 0)^2*(x
    0)/2 + (a 1)^2*(c 0)*(c 2)*(x 2)/2 - (a 1)^2*(c 0)/2 + (a 1)^2*(c 1)^2*(x 0)/2 - (a 1)*(a
    2)*(c 0)*(c 1)*(x 2)/2 - (a 1)*(a 2)*(c 0)*(c 2)*(x 1)/2 + (a 1)*(a 2)*(c 1)*(c 2)*(x 0) + (a
    1)*(c 0)*(c 1)/2 + (a 1)*(c 0)*(x 1)/2 - (a 1)*(c 1)*(x 0) + (a 2)^2*(c 0)^2*(x 0)/2 + (a
    2)^2*(c 0)*(c 1)*(x 1)/2 - (a 2)^2*(c 0)/2 + (a 2)^2*(c 2)^2*(x 0)/2 + (a 2)*(c 0)*(c 2)/2 +
    (a 2)*(c 0)*(x 2)/2 - (a 2)*(c 2)*(x 0) - (c 0)^2*(x 0)/2 - (c 0)*(c 1)*(x 1)/2 - (c 0)*(c
    2)*(x 2)/2 + (x 0)/2) * hb + (-(a 0)*(a 1)*(b 1)*(b 2)*(x 2)/2 + (a 0)*(a 1)*(b 1)/2 + (a
    0)*(a 1)*(b 2)^2*(x 1)/2 - (a 0)*(a 1)*(x 1)/2 + (a 0)*(a 2)*(b 1)^2*(x 2)/2 - (a 0)*(a 2)*(b
    1)*(b 2)*(x 1)/2 + (a 0)*(a 2)*(b 2)/2 - (a 0)*(a 2)*(x 2)/2 - (a 0)*(b 1)^2/2 + (a 0)*(b
    1)*(x 1)/2 - (a 0)*(b 2)^2/2 + (a 0)*(b 2)*(x 2)/2 + (a 1)^2*(b 0)*(b 2)*(x 2)/2 - (a 1)^2*(b
    0)/2 - (a 1)^2*(b 2)^2*(x 0)/2 + (a 1)^2*(x 0)/2 - (a 1)*(a 2)*(b 0)*(b 1)*(x 2)/2 - (a 1)*(a
    2)*(b 0)*(b 2)*(x 1)/2 + (a 1)*(a 2)*(b 1)*(b 2)*(x 0) + (a 1)*(b 0)*(b 1)/2 + (a 1)*(b 0)*(x
    1)/2 - (a 1)*(b 1)*(x 0) + (a 2)^2*(b 0)*(b 1)*(x 1)/2 - (a 2)^2*(b 0)/2 - (a 2)^2*(b 1)^2*(x
    0)/2 + (a 2)^2*(x 0)/2 + (a 2)*(b 0)*(b 2)/2 + (a 2)*(b 0)*(x 2)/2 - (a 2)*(b 2)*(x 0) - (b
    0)*(b 1)*(x 1)/2 - (b 0)*(b 2)*(x 2)/2 + (b 1)^2*(x 0)/2 + (b 2)^2*(x 0)/2) * hc

include ha hb hc in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
/-- Coordinate `1` of `n D'(x) + L N'(x) = c² x`. -/
theorem p1m_fwd_num_1 (x : E3) :
    p1MNn a b c 1 * p1MIDen a b c x +
      (p1MINum a b c x 0 * ((1 - inner ℝ b c) * a 1 - p1MNn a b c 1) +
        p1MINum a b c x 1 * ((1 - inner ℝ a c) * b 1 - p1MNn a b c 1) +
        p1MINum a b c x 2 * ((1 - inner ℝ a b) * c 1 - p1MNn a b c 1)) = p1MC2 a b c * x 1 := by
  simp only [p1m_crossL_zero, p1m_crossL_one, p1m_crossL_two, p1MNum_apply, p1MNumL_apply,
      p1MDen, p1MDenL, p1MNn_apply, p1MDd, p1MC2, p1MIDen, p1MINum_zero, p1MINum_one, p1MINum_two,
      inner_E3]
  linear_combination ((b 0)^2*(c 0)^2*(x 1) - (b 0)^2*(c 0)*(c 1)*(x 0)/2 + (b 0)^2*(c 1)^2*(x
    1)/2 + (b 0)^2*(c 1)*(c 2)*(x 2)/2 - (b 0)^2*(c 1)/2 - (b 0)*(b 1)*(c 0)^2*(x 0)/2 - (b 0)*(b
    1)*(c 0)*(c 2)*(x 2)/2 + (b 0)*(b 1)*(c 0)/2 - (b 0)*(b 1)*(c 1)^2*(x 0)/2 - (b 0)*(b 2)*(c
    0)*(c 1)*(x 2)/2 + (b 0)*(b 2)*(c 0)*(c 2)*(x 1) - (b 0)*(b 2)*(c 1)*(c 2)*(x 0)/2 + (b 0)*(c
    0)*(c 1)/2 - (b 0)*(c 0)*(x 1) + (b 0)*(c 1)*(x 0)/2 + (b 1)^2*(c 0)^2*(x 1)/2 - (b 1)^2*(c
    0)*(c 1)*(x 0)/2 + (b 1)*(b 2)*(c 0)^2*(x 2)/2 - (b 1)*(b 2)*(c 0)*(c 2)*(x 0)/2 + (b 1)*(b
    2)*(c 2)/2 - (b 1)*(b 2)*(x 2)/2 - (b 1)*(c 0)^2/2 + (b 1)*(c 0)*(x 0)/2 - (b 1)*(c 2)^2/2 +
    (b 1)*(c 2)*(x 2)/2 - (b 2)^2*(c 1)/2 + (b 2)^2*(x 1)/2 + (b 2)*(c 1)*(c 2)/2 + (b 2)*(c 1)*(x
    2)/2 - (b 2)*(c 2)*(x 1) - (c 1)*(c 2)*(x 2)/2 + (c 2)^2*(x 1)/2) * ha + (-(a 0)*(a 1)*(c
    0)^2*(x 0)/2 - (a 0)*(a 1)*(c 0)*(c 2)*(x 2)/2 + (a 0)*(a 1)*(c 0)/2 - (a 0)*(a 1)*(c 1)^2*(x
    0)/2 - (a 0)*(a 2)*(c 0)*(c 1)*(x 2)/2 + (a 0)*(a 2)*(c 0)*(c 2)*(x 1) - (a 0)*(a 2)*(c 1)*(c
    2)*(x 0)/2 + (a 0)*(c 0)*(c 1)/2 - (a 0)*(c 0)*(x 1) + (a 0)*(c 1)*(x 0)/2 - (a 1)^2*(c
    0)^2*(x 1)/2 - (a 1)^2*(c 1)^2*(x 1)/2 - (a 1)^2*(c 1)*(c 2)*(x 2)/2 + (a 1)^2*(c 1)/2 + (a
    1)*(a 2)*(c 0)^2*(x 2)/2 - (a 1)*(a 2)*(c 0)*(c 2)*(x 0)/2 + (a 1)*(a 2)*(c 2)/2 - (a 1)*(a
    2)*(x 2)/2 - (a 1)*(c 0)^2/2 + (a 1)*(c 0)*(x 0)/2 - (a 1)*(c 2)^2/2 + (a 1)*(c 2)*(x 2)/2 -
    (a 2)^2*(c 0)^2*(x 1) + (a 2)^2*(c 0)*(c 1)*(x 0)/2 - (a 2)^2*(c 1)^2*(x 1)/2 - (a 2)^2*(c
    1)*(c 2)*(x 2)/2 + (a 2)^2*(x 1)/2 + (a 2)*(c 1)*(c 2)/2 + (a 2)*(c 1)*(x 2)/2 - (a 2)*(c
    2)*(x 1) + (c 0)^2*(x 1) - (c 0)*(c 1)*(x 0)/2 + (c 1)^2*(x 1)/2 - (c 1)/2 + (c 2)^2*(x 1)/2)
    * hb + (-(a 0)*(a 1)*(b 0)*(b 2)*(x 2)/2 + (a 0)*(a 1)*(b 0)/2 + (a 0)*(a 1)*(b 2)^2*(x 0)/2 -
    (a 0)*(a 1)*(x 0)/2 - (a 0)*(a 2)*(b 0)*(b 1)*(x 2)/2 + (a 0)*(a 2)*(b 0)*(b 2)*(x 1) - (a
    0)*(a 2)*(b 1)*(b 2)*(x 0)/2 + (a 0)*(b 0)*(b 1)/2 - (a 0)*(b 0)*(x 1) + (a 0)*(b 1)*(x 0)/2 -
    (a 1)^2*(b 1)*(b 2)*(x 2)/2 + (a 1)^2*(b 1)/2 + (a 1)^2*(b 2)^2*(x 1)/2 - (a 1)^2*(x 1)/2 - (a
    1)*(a 2)*(b 0)*(b 2)*(x 0)/2 - (a 1)*(a 2)*(b 1)^2*(x 2)/2 - (a 1)*(a 2)*(b 2)^2*(x 2)/2 + (a
    1)*(a 2)*(b 2)/2 + (a 1)*(b 0)*(x 0)/2 + (a 1)*(b 1)^2/2 + (a 1)*(b 2)*(x 2)/2 - (a 1)/2 + (a
    2)^2*(b 0)*(b 1)*(x 0)/2 + (a 2)^2*(b 1)^2*(x 1)/2 - (a 2)^2*(b 1)*(b 2)*(x 2)/2 + (a 2)^2*(b
    2)^2*(x 1) - (a 2)^2*(x 1)/2 + (a 2)*(b 1)*(b 2)/2 + (a 2)*(b 1)*(x 2)/2 - (a 2)*(b 2)*(x 1) -
    (b 0)*(b 1)*(x 0)/2 - (b 1)^2*(x 1)/2 - (b 1)/2 - (b 2)^2*(x 1)/2 + (x 1)) * hc

include ha hb hc in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
/-- Coordinate `2` of `n D'(x) + L N'(x) = c² x`. -/
theorem p1m_fwd_num_2 (x : E3) :
    p1MNn a b c 2 * p1MIDen a b c x +
      (p1MINum a b c x 0 * ((1 - inner ℝ b c) * a 2 - p1MNn a b c 2) +
        p1MINum a b c x 1 * ((1 - inner ℝ a c) * b 2 - p1MNn a b c 2) +
        p1MINum a b c x 2 * ((1 - inner ℝ a b) * c 2 - p1MNn a b c 2)) = p1MC2 a b c * x 2 := by
  simp only [p1m_crossL_zero, p1m_crossL_one, p1m_crossL_two, p1MNum_apply, p1MNumL_apply,
      p1MDen, p1MDenL, p1MNn_apply, p1MDd, p1MC2, p1MIDen, p1MINum_zero, p1MINum_one, p1MINum_two,
      inner_E3]
  linear_combination ((b 0)^2*(c 0)^2*(x 2) - (b 0)^2*(c 0)*(c 2)*(x 0)/2 + (b 0)^2*(c 1)*(c 2)*(x
    1)/2 + (b 0)^2*(c 2)^2*(x 2)/2 - (b 0)^2*(c 2)/2 + (b 0)*(b 1)*(c 0)*(c 1)*(x 2) - (b 0)*(b
    1)*(c 0)*(c 2)*(x 1)/2 - (b 0)*(b 1)*(c 1)*(c 2)*(x 0)/2 - (b 0)*(b 2)*(c 0)^2*(x 0)/2 - (b
    0)*(b 2)*(c 0)*(c 1)*(x 1)/2 + (b 0)*(b 2)*(c 0)/2 - (b 0)*(b 2)*(c 2)^2*(x 0)/2 + (b 0)*(c
    0)*(c 2)/2 - (b 0)*(c 0)*(x 2) + (b 0)*(c 2)*(x 0)/2 - (b 1)^2*(c 2)/2 + (b 1)^2*(x 2)/2 + (b
    1)*(b 2)*(c 0)^2*(x 1)/2 - (b 1)*(b 2)*(c 0)*(c 1)*(x 0)/2 + (b 1)*(b 2)*(c 1)/2 - (b 1)*(b
    2)*(x 1)/2 + (b 1)*(c 1)*(c 2)/2 - (b 1)*(c 1)*(x 2) + (b 1)*(c 2)*(x 1)/2 + (b 2)^2*(c
    0)^2*(x 2)/2 - (b 2)^2*(c 0)*(c 2)*(x 0)/2 - (b 2)*(c 0)^2/2 + (b 2)*(c 0)*(x 0)/2 - (b 2)*(c
    1)^2/2 + (b 2)*(c 1)*(x 1)/2 + (c 1)^2*(x 2)/2 - (c 1)*(c 2)*(x 1)/2) * ha + ((a 0)*(a 1)*(c
    0)*(c 1)*(x 2) - (a 0)*(a 1)*(c 0)*(c 2)*(x 1)/2 - (a 0)*(a 1)*(c 1)*(c 2)*(x 0)/2 - (a 0)*(a
    2)*(c 0)^2*(x 0)/2 - (a 0)*(a 2)*(c 0)*(c 1)*(x 1)/2 + (a 0)*(a 2)*(c 0)/2 - (a 0)*(a 2)*(c
    2)^2*(x 0)/2 + (a 0)*(c 0)*(c 2)/2 - (a 0)*(c 0)*(x 2) + (a 0)*(c 2)*(x 0)/2 - (a 1)^2*(c
    0)^2*(x 2) + (a 1)^2*(c 0)*(c 2)*(x 0)/2 - (a 1)^2*(c 1)*(c 2)*(x 1)/2 - (a 1)^2*(c 2)^2*(x
    2)/2 + (a 1)^2*(x 2)/2 + (a 1)*(a 2)*(c 0)^2*(x 1)/2 - (a 1)*(a 2)*(c 0)*(c 1)*(x 0)/2 + (a
    1)*(a 2)*(c 1)/2 - (a 1)*(a 2)*(x 1)/2 + (a 1)*(c 1)*(c 2)/2 - (a 1)*(c 1)*(x 2) + (a 1)*(c
    2)*(x 1)/2 - (a 2)^2*(c 0)^2*(x 2)/2 - (a 2)^2*(c 1)*(c 2)*(x 1)/2 - (a 2)^2*(c 2)^2*(x 2)/2 +
    (a 2)^2*(c 2)/2 - (a 2)*(c 0)^2/2 + (a 2)*(c 0)*(x 0)/2 - (a 2)*(c 1)^2/2 + (a 2)*(c 1)*(x
    1)/2 + (c 0)^2*(x 2) - (c 0)*(c 2)*(x 0)/2 + (c 1)^2*(x 2)/2 + (c 2)^2*(x 2)/2 - (c 2)/2) * hb
    + ((a 0)*(a 1)*(b 0)*(b 1)*(x 2) - (a 0)*(a 1)*(b 0)*(b 2)*(x 1)/2 - (a 0)*(a 1)*(b 1)*(b
    2)*(x 0)/2 - (a 0)*(a 2)*(b 0)*(b 1)*(x 1)/2 + (a 0)*(a 2)*(b 0)/2 + (a 0)*(a 2)*(b 1)^2*(x
    0)/2 - (a 0)*(a 2)*(x 0)/2 + (a 0)*(b 0)*(b 2)/2 - (a 0)*(b 0)*(x 2) + (a 0)*(b 2)*(x 0)/2 +
    (a 1)^2*(b 0)*(b 2)*(x 0)/2 + (a 1)^2*(b 1)^2*(x 2) - (a 1)^2*(b 1)*(b 2)*(x 1)/2 + (a 1)^2*(b
    2)^2*(x 2)/2 - (a 1)^2*(x 2)/2 - (a 1)*(a 2)*(b 0)*(b 1)*(x 0)/2 - (a 1)*(a 2)*(b 1)^2*(x 1)/2
    + (a 1)*(a 2)*(b 1)/2 - (a 1)*(a 2)*(b 2)^2*(x 1)/2 + (a 1)*(b 1)*(b 2)/2 - (a 1)*(b 1)*(x 2)
    + (a 1)*(b 2)*(x 1)/2 + (a 2)^2*(b 1)^2*(x 2)/2 - (a 2)^2*(b 1)*(b 2)*(x 1)/2 + (a 2)^2*(b
    2)/2 - (a 2)^2*(x 2)/2 + (a 2)*(b 0)*(x 0)/2 + (a 2)*(b 1)*(x 1)/2 + (a 2)*(b 2)^2/2 - (a 2)/2
    - (b 0)*(b 2)*(x 0)/2 - (b 1)^2*(x 2)/2 - (b 2)^2*(x 2)/2 - (b 2)/2 + (x 2)) * hc

include ha hb hc in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
/-- **`‖N'(x)‖² = D'(x)²`** for `x ∈ S²`. -/
theorem p1m_inum_sq {x : E3} (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) :
    inner ℝ (p1MINum a b c x) (p1MINum a b c x) = p1MIDen a b c x ^ 2 := by
  simp only [p1m_crossL_zero, p1m_crossL_one, p1m_crossL_two, p1MNum_apply, p1MNumL_apply,
      p1MDen, p1MDenL, p1MNn_apply, p1MDd, p1MC2, p1MIDen, p1MINum_zero, p1MINum_one, p1MINum_two,
      inner_E3]
  linear_combination (-3*(a 0)^2*(b 0)^2*(c 0)^2/2 - (a 0)^2*(b 0)*(b 1)*(c 0)*(c 1) - (a 0)^2*(b
    0)*(b 2)*(c 0)*(c 2) + (a 0)^2*(b 0)*(c 0) + (a 0)^2*(b 1)^2*(c 1)^2/2 + (a 0)^2*(b 1)*(b
    2)*(c 1)*(c 2) - (a 0)^2*(b 1)*(c 1) + (a 0)^2*(b 2)^2*(c 2)^2/2 - (a 0)^2*(b 2)*(c 2) + (a
    0)^2/2 - (a 0)*(a 1)*(b 0)^2*(c 0)*(c 1) - (a 0)*(a 1)*(b 0)*(b 1)*(c 0)^2 - (a 0)*(a 1)*(b
    0)*(b 1)*(c 1)^2 - (a 0)*(a 1)*(b 0)*(b 2)*(c 1)*(c 2) + (a 0)*(a 1)*(b 0)*(c 1) - (a 0)*(a
    1)*(b 1)^2*(c 0)*(c 1) - (a 0)*(a 1)*(b 1)*(b 2)*(c 0)*(c 2) + (a 0)*(a 1)*(b 1)*(c 0) - (a
    0)*(a 2)*(b 0)^2*(c 0)*(c 2) - (a 0)*(a 2)*(b 0)*(b 1)*(c 1)*(c 2) - (a 0)*(a 2)*(b 0)*(b
    2)*(c 0)^2 - (a 0)*(a 2)*(b 0)*(b 2)*(c 2)^2 + (a 0)*(a 2)*(b 0)*(c 2) - (a 0)*(a 2)*(b 1)*(b
    2)*(c 0)*(c 1) - (a 0)*(a 2)*(b 2)^2*(c 0)*(c 2) + (a 0)*(a 2)*(b 2)*(c 0) + (a 0)*(b 0)^2*(c
    0) + (a 0)*(b 0)*(b 1)*(c 1) + (a 0)*(b 0)*(b 2)*(c 2) + (a 0)*(b 0)*(c 0)^2 - (a 0)*(b 0) +
    (a 0)*(b 1)*(c 0)*(c 1) + (a 0)*(b 2)*(c 0)*(c 2) - (a 0)*(c 0) + (a 1)^2*(b 0)^2*(c 1)^2/2 -
    (a 1)^2*(b 0)*(b 1)*(c 0)*(c 1) + (a 1)^2*(b 1)^2*(c 0)^2/2 + (a 1)^2*(b 2)^2/2 - (a 1)^2*(b
    2)*(c 2) + (a 1)^2*(c 2)^2/2 + (a 1)*(a 2)*(b 0)^2*(c 1)*(c 2) - (a 1)*(a 2)*(b 0)*(b 1)*(c
    0)*(c 2) - (a 1)*(a 2)*(b 0)*(b 2)*(c 0)*(c 1) + (a 1)*(a 2)*(b 1)*(b 2)*(c 0)^2 - (a 1)*(a
    2)*(b 1)*(b 2) + (a 1)*(a 2)*(b 1)*(c 2) + (a 1)*(a 2)*(b 2)*(c 1) - (a 1)*(a 2)*(c 1)*(c 2) -
    (a 1)*(b 0)^2*(c 1) + (a 1)*(b 0)*(b 1)*(c 0) + (a 1)*(b 0)*(c 0)*(c 1) + (a 1)*(b 1)*(b 2)*(c
    2) - (a 1)*(b 1)*(c 0)^2 - (a 1)*(b 1)*(c 2)^2 - (a 1)*(b 2)^2*(c 1) + (a 1)*(b 2)*(c 1)*(c 2)
    + (a 2)^2*(b 0)^2*(c 2)^2/2 - (a 2)^2*(b 0)*(b 2)*(c 0)*(c 2) + (a 2)^2*(b 1)^2/2 - (a 2)^2*(b
    1)*(c 1) + (a 2)^2*(b 2)^2*(c 0)^2/2 + (a 2)^2*(c 1)^2/2 - (a 2)*(b 0)^2*(c 2) + (a 2)*(b
    0)*(b 2)*(c 0) + (a 2)*(b 0)*(c 0)*(c 2) - (a 2)*(b 1)^2*(c 2) + (a 2)*(b 1)*(b 2)*(c 1) + (a
    2)*(b 1)*(c 1)*(c 2) - (a 2)*(b 2)*(c 0)^2 - (a 2)*(b 2)*(c 1)^2 + (b 0)^2/2 - (b 0)*(c 0) +
    (b 1)^2*(c 2)^2/2 - (b 1)*(b 2)*(c 1)*(c 2) + (b 2)^2*(c 1)^2/2 + (c 0)^2/2) * hx + (3*(b
    0)^2*(c 0)^2*(x 1)^2/2 + 3*(b 0)^2*(c 0)^2*(x 2)^2/2 - 3*(b 0)^2*(c 0)^2/2 - (b 0)^2*(c 0)*(c
    1)*(x 0)*(x 1) - (b 0)^2*(c 0)*(c 2)*(x 0)*(x 2) + (b 0)^2*(c 0)*(x 0) + (b 0)^2*(c 1)^2*(x
    1)^2/2 + (b 0)^2*(c 1)*(c 2)*(x 1)*(x 2) - (b 0)^2*(c 1)*(x 1) + (b 0)^2*(c 2)^2*(x 2)^2/2 -
    (b 0)^2*(c 2)*(x 2) + (b 0)^2/2 - (b 0)*(b 1)*(c 0)^2*(x 0)*(x 1) + (b 0)*(b 1)*(c 0)*(c 1)*(x
    2)^2 - (b 0)*(b 1)*(c 0)*(c 1) - (b 0)*(b 1)*(c 0)*(c 2)*(x 1)*(x 2) + (b 0)*(b 1)*(c 0)*(x 1)
    - (b 0)*(b 1)*(c 1)^2*(x 0)*(x 1) - (b 0)*(b 1)*(c 1)*(c 2)*(x 0)*(x 2) + (b 0)*(b 1)*(c 1)*(x
    0) - (b 0)*(b 2)*(c 0)^2*(x 0)*(x 2) - (b 0)*(b 2)*(c 0)*(c 1)*(x 1)*(x 2) + (b 0)*(b 2)*(c
    0)*(c 2)*(x 1)^2 - (b 0)*(b 2)*(c 0)*(c 2) + (b 0)*(b 2)*(c 0)*(x 2) - (b 0)*(b 2)*(c 1)*(c
    2)*(x 0)*(x 1) - (b 0)*(b 2)*(c 2)^2*(x 0)*(x 2) + (b 0)*(b 2)*(c 2)*(x 0) + (b 0)*(c 0)^2*(x
    0) + (b 0)*(c 0)*(c 1)*(x 1) + (b 0)*(c 0)*(c 2)*(x 2) - (b 0)*(c 0)*(x 1)^2 - (b 0)*(c 0)*(x
    2)^2 + (b 0)*(c 1)*(x 0)*(x 1) + (b 0)*(c 2)*(x 0)*(x 2) - (b 0)*(x 0) + (b 1)^2*(c 0)^2*(x
    1)^2/2 - (b 1)^2*(c 0)*(c 1)*(x 0)*(x 1) - (b 1)^2*(c 1)^2*(x 1)^2/2 - (b 1)^2*(c 1)^2*(x
    2)^2/2 + (b 1)^2*(c 1)^2/2 + (b 1)^2*(c 2)^2/2 - (b 1)^2*(c 2)*(x 2) + (b 1)^2*(x 2)^2/2 + (b
    1)*(b 2)*(c 0)^2*(x 1)*(x 2) - (b 1)*(b 2)*(c 0)*(c 1)*(x 0)*(x 2) - (b 1)*(b 2)*(c 0)*(c
    2)*(x 0)*(x 1) - (b 1)*(b 2)*(c 1)*(c 2)*(x 1)^2 - (b 1)*(b 2)*(c 1)*(c 2)*(x 2)^2 + (b 1)*(b
    2)*(c 1)*(x 2) + (b 1)*(b 2)*(c 2)*(x 1) - (b 1)*(b 2)*(x 1)*(x 2) - (b 1)*(c 0)^2*(x 1) + (b
    1)*(c 0)*(c 1)*(x 0) + (b 1)*(c 0)*(x 0)*(x 1) + (b 1)*(c 1)*(c 2)*(x 2) + (b 1)*(c 1)*(x 1)^2
    - (b 1)*(c 1) - (b 1)*(c 2)^2*(x 1) + (b 1)*(c 2)*(x 1)*(x 2) + (b 2)^2*(c 0)^2*(x 2)^2/2 - (b
    2)^2*(c 0)*(c 2)*(x 0)*(x 2) + (b 2)^2*(c 1)^2/2 - (b 2)^2*(c 1)*(x 1) - (b 2)^2*(c 2)^2*(x
    1)^2/2 - (b 2)^2*(c 2)^2*(x 2)^2/2 + (b 2)^2*(c 2)^2/2 + (b 2)^2*(x 1)^2/2 - (b 2)*(c 0)^2*(x
    2) + (b 2)*(c 0)*(c 2)*(x 0) + (b 2)*(c 0)*(x 0)*(x 2) - (b 2)*(c 1)^2*(x 2) + (b 2)*(c 1)*(c
    2)*(x 1) + (b 2)*(c 1)*(x 1)*(x 2) + (b 2)*(c 2)*(x 2)^2 - (b 2)*(c 2) + (c 0)^2/2 - (c 0)*(x
    0) + (c 1)^2*(x 2)^2/2 - (c 1)*(c 2)*(x 1)*(x 2) + (c 2)^2*(x 1)^2/2 - (x 1)^2/2 - (x 2)^2/2 +
    1/2) * ha + (-(a 0)*(a 1)*(c 0)^2*(x 0)*(x 1) + (a 0)*(a 1)*(c 0)*(c 1)*(x 2)^2 - (a 0)*(a
    1)*(c 0)*(c 1) - (a 0)*(a 1)*(c 0)*(c 2)*(x 1)*(x 2) + (a 0)*(a 1)*(c 0)*(x 1) - (a 0)*(a
    1)*(c 1)^2*(x 0)*(x 1) - (a 0)*(a 1)*(c 1)*(c 2)*(x 0)*(x 2) + (a 0)*(a 1)*(c 1)*(x 0) - (a
    0)*(a 2)*(c 0)^2*(x 0)*(x 2) - (a 0)*(a 2)*(c 0)*(c 1)*(x 1)*(x 2) + (a 0)*(a 2)*(c 0)*(c
    2)*(x 1)^2 - (a 0)*(a 2)*(c 0)*(c 2) + (a 0)*(a 2)*(c 0)*(x 2) - (a 0)*(a 2)*(c 1)*(c 2)*(x
    0)*(x 1) - (a 0)*(a 2)*(c 2)^2*(x 0)*(x 2) + (a 0)*(a 2)*(c 2)*(x 0) + (a 0)*(c 0)^2*(x 0) +
    (a 0)*(c 0)*(c 1)*(x 1) + (a 0)*(c 0)*(c 2)*(x 2) - (a 0)*(c 0)*(x 1)^2 - (a 0)*(c 0)*(x 2)^2
    + (a 0)*(c 1)*(x 0)*(x 1) + (a 0)*(c 2)*(x 0)*(x 2) - (a 0)*(x 0) - (a 1)^2*(c 0)^2*(x 1)^2 -
    3*(a 1)^2*(c 0)^2*(x 2)^2/2 + 3*(a 1)^2*(c 0)^2/2 + (a 1)^2*(c 0)*(c 2)*(x 0)*(x 2) - (a
    1)^2*(c 0)*(x 0) - (a 1)^2*(c 1)^2*(x 1)^2 - (a 1)^2*(c 1)^2*(x 2)^2/2 + (a 1)^2*(c 1)^2/2 -
    (a 1)^2*(c 1)*(c 2)*(x 1)*(x 2) + (a 1)^2*(c 1)*(x 1) - (a 1)^2*(c 2)^2*(x 2)^2/2 + (a 1)^2*(c
    2)^2/2 + (a 1)^2*(x 2)^2/2 - (a 1)^2/2 + (a 1)*(a 2)*(c 0)^2*(x 1)*(x 2) - (a 1)*(a 2)*(c
    0)*(c 1)*(x 0)*(x 2) - (a 1)*(a 2)*(c 0)*(c 2)*(x 0)*(x 1) - (a 1)*(a 2)*(c 1)*(c 2)*(x 1)^2 -
    (a 1)*(a 2)*(c 1)*(c 2)*(x 2)^2 + (a 1)*(a 2)*(c 1)*(x 2) + (a 1)*(a 2)*(c 2)*(x 1) - (a 1)*(a
    2)*(x 1)*(x 2) - (a 1)*(c 0)^2*(x 1) + (a 1)*(c 0)*(c 1)*(x 0) + (a 1)*(c 0)*(x 0)*(x 1) + (a
    1)*(c 1)*(c 2)*(x 2) + (a 1)*(c 1)*(x 1)^2 - (a 1)*(c 1) - (a 1)*(c 2)^2*(x 1) + (a 1)*(c
    2)*(x 1)*(x 2) - 3*(a 2)^2*(c 0)^2*(x 1)^2/2 - (a 2)^2*(c 0)^2*(x 2)^2 + 3*(a 2)^2*(c 0)^2/2 +
    (a 2)^2*(c 0)*(c 1)*(x 0)*(x 1) - (a 2)^2*(c 0)*(x 0) - (a 2)^2*(c 1)^2*(x 1)^2/2 + (a 2)^2*(c
    1)^2/2 - (a 2)^2*(c 1)*(c 2)*(x 1)*(x 2) - (a 2)^2*(c 2)^2*(x 1)^2/2 - (a 2)^2*(c 2)^2*(x 2)^2
    + (a 2)^2*(c 2)^2/2 + (a 2)^2*(c 2)*(x 2) + (a 2)^2*(x 1)^2/2 - (a 2)^2/2 - (a 2)*(c 0)^2*(x
    2) + (a 2)*(c 0)*(c 2)*(x 0) + (a 2)*(c 0)*(x 0)*(x 2) - (a 2)*(c 1)^2*(x 2) + (a 2)*(c 1)*(c
    2)*(x 1) + (a 2)*(c 1)*(x 1)*(x 2) + (a 2)*(c 2)*(x 2)^2 - (a 2)*(c 2) + 3*(c 0)^2*(x 1)^2/2 +
    3*(c 0)^2*(x 2)^2/2 - (c 0)^2 - (c 0)*(c 1)*(x 0)*(x 1) - (c 0)*(c 2)*(x 0)*(x 2) + (c 1)^2*(x
    1)^2/2 + (c 1)^2*(x 2)^2/2 - (c 1)*(x 1) + (c 2)^2*(x 1)^2/2 + (c 2)^2*(x 2)^2/2 - (c 2)*(x 2)
    - (x 1)^2/2 - (x 2)^2/2 + 1) * hb + ((a 0)*(a 1)*(b 0)*(b 1)*(x 2)^2 - (a 0)*(a 1)*(b 0)*(b 1)
    - (a 0)*(a 1)*(b 0)*(b 2)*(x 1)*(x 2) + (a 0)*(a 1)*(b 0)*(x 1) - (a 0)*(a 1)*(b 1)*(b 2)*(x
    0)*(x 2) + (a 0)*(a 1)*(b 1)*(x 0) + (a 0)*(a 1)*(b 2)^2*(x 0)*(x 1) - (a 0)*(a 1)*(x 0)*(x 1)
    - (a 0)*(a 2)*(b 0)*(b 1)*(x 1)*(x 2) + (a 0)*(a 2)*(b 0)*(b 2)*(x 1)^2 - (a 0)*(a 2)*(b 0)*(b
    2) + (a 0)*(a 2)*(b 0)*(x 2) + (a 0)*(a 2)*(b 1)^2*(x 0)*(x 2) - (a 0)*(a 2)*(b 1)*(b 2)*(x
    0)*(x 1) + (a 0)*(a 2)*(b 2)*(x 0) - (a 0)*(a 2)*(x 0)*(x 2) + (a 0)*(b 0)*(b 1)*(x 1) + (a
    0)*(b 0)*(b 2)*(x 2) - (a 0)*(b 0)*(x 1)^2 - (a 0)*(b 0)*(x 2)^2 - (a 0)*(b 1)^2*(x 0) + (a
    0)*(b 1)*(x 0)*(x 1) - (a 0)*(b 2)^2*(x 0) + (a 0)*(b 2)*(x 0)*(x 2) + (a 1)^2*(b 0)*(b 2)*(x
    0)*(x 2) - (a 1)^2*(b 0)*(x 0) + (a 1)^2*(b 1)^2*(x 2)^2 - (a 1)^2*(b 1)^2 - (a 1)^2*(b 1)*(b
    2)*(x 1)*(x 2) + (a 1)^2*(b 1)*(x 1) + (a 1)^2*(b 2)^2*(x 1)^2 + (a 1)^2*(b 2)^2*(x 2)^2 - (a
    1)^2*(b 2)^2 - (a 1)^2*(x 1)^2 - (a 1)^2*(x 2)^2 + (a 1)^2 - (a 1)*(a 2)*(b 0)*(b 1)*(x 0)*(x
    2) - (a 1)*(a 2)*(b 0)*(b 2)*(x 0)*(x 1) - (a 1)*(a 2)*(b 1)^2*(x 1)*(x 2) - (a 1)*(a 2)*(b
    1)*(b 2)*(x 1)^2 - (a 1)*(a 2)*(b 1)*(b 2)*(x 2)^2 + (a 1)*(a 2)*(b 1)*(x 2) - (a 1)*(a 2)*(b
    2)^2*(x 1)*(x 2) + (a 1)*(a 2)*(b 2)*(x 1) + (a 1)*(b 0)*(b 1)*(x 0) + (a 1)*(b 0)*(x 0)*(x 1)
    + (a 1)*(b 1)^2*(x 1) + (a 1)*(b 1)*(b 2)*(x 2) + (a 1)*(b 1)*(x 1)^2 - (a 1)*(b 1) + (a 1)*(b
    2)*(x 1)*(x 2) - (a 1)*(x 1) + (a 2)^2*(b 0)*(b 1)*(x 0)*(x 1) - (a 2)^2*(b 0)*(x 0) + (a
    2)^2*(b 1)^2*(x 1)^2 + (a 2)^2*(b 1)^2*(x 2)^2 - (a 2)^2*(b 1)^2 - (a 2)^2*(b 1)*(b 2)*(x
    1)*(x 2) + (a 2)^2*(b 2)^2*(x 1)^2 - (a 2)^2*(b 2)^2 + (a 2)^2*(b 2)*(x 2) - (a 2)^2*(x 1)^2 -
    (a 2)^2*(x 2)^2 + (a 2)^2 + (a 2)*(b 0)*(b 2)*(x 0) + (a 2)*(b 0)*(x 0)*(x 2) + (a 2)*(b 1)*(b
    2)*(x 1) + (a 2)*(b 1)*(x 1)*(x 2) + (a 2)*(b 2)^2*(x 2) + (a 2)*(b 2)*(x 2)^2 - (a 2)*(b 2) -
    (a 2)*(x 2) - (b 0)*(b 1)*(x 0)*(x 1) - (b 0)*(b 2)*(x 0)*(x 2) - (b 1)^2*(x 1)^2 - (b 1)^2*(x
    2)^2 + (b 1)^2 - (b 1)*(x 1) - (b 2)^2*(x 1)^2 - (b 2)^2*(x 2)^2 + (b 2)^2 - (b 2)*(x 2) + (x
    1)^2 + (x 2)^2) * hc

include ha hb hc in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
/-- Coordinate `0` of `N(y) × L w = D(y) L(y × w) − ⟨ℓ, y × w⟩ N(y)` for `y ∈ S²`, `w ⊥ y`. -/
theorem p1m_cross_zero {y w : E3} (hy : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1)
    (hw : y 0 * w 0 + y 1 * w 1 + y 2 * w 2 = 0) :
    crossL (p1MNum a b c y) (p1MNumL a b c w) 0 =
      p1MDen a b c y * p1MNumL a b c (crossL y w) 0 -
        p1MDenL a b c (crossL y w) * p1MNum a b c y 0 := by
  simp only [p1m_crossL_zero, p1m_crossL_one, p1m_crossL_two, p1MNum_apply, p1MNumL_apply,
      p1MDen, p1MDenL, p1MNn_apply, p1MDd, p1MC2, p1MIDen, p1MINum_zero, p1MINum_one, p1MINum_two,
      inner_E3]
  linear_combination (-(a 0)^2*(b 0)^2*(c 0)*(y 0)/2 + (a 0)^2*(b 0)^2*(c 0)*(y 1)/2 - (a 0)^2*(b
    0)*(b 1)*(c 1)*(y 0)/2 - (a 0)^2*(b 0)*(b 1)*(c 1)*(y 2)/2 - (a 0)^2*(b 0)*(b 2)*(c 2)*(y 0)/2
    - (a 0)^2*(b 0)*(b 2)*(c 2)*(y 2)/2 + (a 0)^2*(b 0)*(c 0)^2*(y 0)/2 - (a 0)^2*(b 0)*(c 0)^2*(y
    2)/2 + (a 0)^2*(b 0)*(y 0)/2 + (a 0)^2*(b 0)*(y 2)/2 + (a 0)^2*(b 1)^2*(c 1)*(c 2)*(y 1)/2 -
    (a 0)^2*(b 1)^2*(c 1)*(c 2)*(y 2)/2 - (a 0)^2*(b 1)*(b 2)*(c 1)^2*(y 1)/2 + (a 0)^2*(b 1)*(b
    2)*(c 1)^2*(y 2)/2 + (a 0)^2*(b 1)*(b 2)*(c 2)^2*(y 1)/2 - (a 0)^2*(b 1)*(b 2)*(c 2)^2*(y 2)/2
    + (a 0)^2*(b 1)*(c 0)*(c 1)*(y 0)/2 + (a 0)^2*(b 1)*(c 0)*(c 1)*(y 1)/2 - (a 0)^2*(b 1)*(c
    2)*(y 1)/2 + (a 0)^2*(b 1)*(c 2)*(y 2)/2 - (a 0)^2*(b 2)^2*(c 1)*(c 2)*(y 1)/2 + (a 0)^2*(b
    2)^2*(c 1)*(c 2)*(y 2)/2 + (a 0)^2*(b 2)*(c 0)*(c 2)*(y 0)/2 + (a 0)^2*(b 2)*(c 0)*(c 2)*(y
    1)/2 + (a 0)^2*(b 2)*(c 1)*(y 1)/2 - (a 0)^2*(b 2)*(c 1)*(y 2)/2 - (a 0)^2*(c 0)*(y 0)/2 - (a
    0)^2*(c 0)*(y 1)/2 + (a 0)*(a 1)*(b 0)^2*(c 1)*(y 1)/2 + (a 0)*(a 1)*(b 0)^2*(c 1)*(y 2)/2 -
    (a 0)*(a 1)*(b 0)*(b 1)*(c 0)*(y 0)/2 + (a 0)*(a 1)*(b 0)*(b 1)*(c 0)*(y 1)/2 - (a 0)*(a 1)*(b
    0)*(b 1)*(c 1)*(c 2)*(y 0)/2 - (a 0)*(a 1)*(b 0)*(b 1)*(c 1)*(c 2)*(y 1)/2 + (a 0)*(a 1)*(b
    0)*(b 1)*(c 1)*(c 2)*(y 2) + (a 0)*(a 1)*(b 0)*(b 2)*(c 1)^2*(y 0)/2 - (a 0)*(a 1)*(b 0)*(b
    2)*(c 1)^2*(y 2)/2 - (a 0)*(a 1)*(b 0)*(b 2)*(c 2)^2*(y 1)/2 + (a 0)*(a 1)*(b 0)*(b 2)*(c
    2)^2*(y 2)/2 - (a 0)*(a 1)*(b 0)*(b 2)*(y 0)/2 + (a 0)*(a 1)*(b 0)*(b 2)*(y 1)/2 + (a 0)*(a
    1)*(b 0)*(c 0)*(c 1)*(y 0)/2 - (a 0)*(a 1)*(b 0)*(c 0)*(c 1)*(y 2)/2 + (a 0)*(a 1)*(b 0)*(c
    2)*(y 0)/2 - (a 0)*(a 1)*(b 0)*(c 2)*(y 2)/2 + (a 0)*(a 1)*(b 1)^2*(c 0)*(c 2)*(y 0)/2 - (a
    0)*(a 1)*(b 1)^2*(c 0)*(c 2)*(y 1)/2 - (a 0)*(a 1)*(b 1)^2*(c 1)*(y 0)/2 - (a 0)*(a 1)*(b
    1)^2*(c 1)*(y 2)/2 - (a 0)*(a 1)*(b 1)*(b 2)*(c 0)*(c 1)*(y 0)/2 + (a 0)*(a 1)*(b 1)*(b 2)*(c
    0)*(c 1)*(y 1) - (a 0)*(a 1)*(b 1)*(b 2)*(c 0)*(c 1)*(y 2)/2 - (a 0)*(a 1)*(b 1)*(b 2)*(c
    2)*(y 0)/2 - (a 0)*(a 1)*(b 1)*(b 2)*(c 2)*(y 2)/2 - (a 0)*(a 1)*(b 1)*(c 0)^2*(y 1)/2 - (a
    0)*(a 1)*(b 1)*(c 0)^2*(y 2)/2 + (a 0)*(a 1)*(b 1)*(c 1)^2*(y 0)/2 + (a 0)*(a 1)*(b 1)*(c
    1)^2*(y 1)/2 + (a 0)*(a 1)*(b 1)*(y 0)/2 + (a 0)*(a 1)*(b 1)*(y 2)/2 + (a 0)*(a 1)*(b 2)^2*(c
    0)*(c 2)*(y 1)/2 - (a 0)*(a 1)*(b 2)^2*(c 0)*(c 2)*(y 2)/2 + (a 0)*(a 1)*(b 2)*(c 0)*(y 0)/2 -
    (a 0)*(a 1)*(b 2)*(c 0)*(y 1)/2 + (a 0)*(a 1)*(b 2)*(c 1)*(c 2)*(y 0)/2 + (a 0)*(a 1)*(b 2)*(c
    1)*(c 2)*(y 1)/2 - (a 0)*(a 1)*(c 0)*(c 2)*(y 0)/2 + (a 0)*(a 1)*(c 0)*(c 2)*(y 2)/2 - (a
    0)*(a 1)*(c 1)*(y 0)/2 - (a 0)*(a 1)*(c 1)*(y 1)/2 + (a 0)*(a 2)*(b 0)^2*(c 2)*(y 1)/2 + (a
    0)*(a 2)*(b 0)^2*(c 2)*(y 2)/2 + (a 0)*(a 2)*(b 0)*(b 1)*(c 1)^2*(y 1)/2 - (a 0)*(a 2)*(b
    0)*(b 1)*(c 1)^2*(y 2)/2 - (a 0)*(a 2)*(b 0)*(b 1)*(c 2)^2*(y 0)/2 + (a 0)*(a 2)*(b 0)*(b
    1)*(c 2)^2*(y 2)/2 + (a 0)*(a 2)*(b 0)*(b 1)*(y 0)/2 - (a 0)*(a 2)*(b 0)*(b 1)*(y 1)/2 - (a
    0)*(a 2)*(b 0)*(b 2)*(c 0)*(y 0)/2 + (a 0)*(a 2)*(b 0)*(b 2)*(c 0)*(y 1)/2 + (a 0)*(a 2)*(b
    0)*(b 2)*(c 1)*(c 2)*(y 0)/2 + (a 0)*(a 2)*(b 0)*(b 2)*(c 1)*(c 2)*(y 1)/2 - (a 0)*(a 2)*(b
    0)*(b 2)*(c 1)*(c 2)*(y 2) + (a 0)*(a 2)*(b 0)*(c 0)*(c 2)*(y 0)/2 - (a 0)*(a 2)*(b 0)*(c
    0)*(c 2)*(y 2)/2 - (a 0)*(a 2)*(b 0)*(c 1)*(y 0)/2 + (a 0)*(a 2)*(b 0)*(c 1)*(y 2)/2 - (a
    0)*(a 2)*(b 1)^2*(c 0)*(c 1)*(y 1)/2 + (a 0)*(a 2)*(b 1)^2*(c 0)*(c 1)*(y 2)/2 + (a 0)*(a
    2)*(b 1)*(b 2)*(c 0)*(c 2)*(y 0)/2 - (a 0)*(a 2)*(b 1)*(b 2)*(c 0)*(c 2)*(y 1) + (a 0)*(a
    2)*(b 1)*(b 2)*(c 0)*(c 2)*(y 2)/2 - (a 0)*(a 2)*(b 1)*(b 2)*(c 1)*(y 0)/2 - (a 0)*(a 2)*(b
    1)*(b 2)*(c 1)*(y 2)/2 - (a 0)*(a 2)*(b 1)*(c 0)*(y 0)/2 + (a 0)*(a 2)*(b 1)*(c 0)*(y 1)/2 +
    (a 0)*(a 2)*(b 1)*(c 1)*(c 2)*(y 0)/2 + (a 0)*(a 2)*(b 1)*(c 1)*(c 2)*(y 1)/2 - (a 0)*(a 2)*(b
    2)^2*(c 0)*(c 1)*(y 0)/2 + (a 0)*(a 2)*(b 2)^2*(c 0)*(c 1)*(y 1)/2 - (a 0)*(a 2)*(b 2)^2*(c
    2)*(y 0)/2 - (a 0)*(a 2)*(b 2)^2*(c 2)*(y 2)/2 - (a 0)*(a 2)*(b 2)*(c 0)^2*(y 1)/2 - (a 0)*(a
    2)*(b 2)*(c 0)^2*(y 2)/2 + (a 0)*(a 2)*(b 2)*(c 2)^2*(y 0)/2 + (a 0)*(a 2)*(b 2)*(c 2)^2*(y
    1)/2 + (a 0)*(a 2)*(b 2)*(y 0)/2 + (a 0)*(a 2)*(b 2)*(y 2)/2 + (a 0)*(a 2)*(c 0)*(c 1)*(y 0)/2
    - (a 0)*(a 2)*(c 0)*(c 1)*(y 2)/2 - (a 0)*(a 2)*(c 2)*(y 0)/2 - (a 0)*(a 2)*(c 2)*(y 1)/2 - (a
    0)*(b 0)^2*(c 0)^2*(y 1)/2 + (a 0)*(b 0)^2*(c 0)^2*(y 2)/2 - (a 0)*(b 0)^2*(y 1)/2 - (a 0)*(b
    0)^2*(y 2)/2 - (a 0)*(b 0)*(b 1)*(c 0)*(c 1)*(y 1)/2 + (a 0)*(b 0)*(b 1)*(c 0)*(c 1)*(y 2)/2 +
    (a 0)*(b 0)*(b 1)*(c 2)*(y 1)/2 - (a 0)*(b 0)*(b 1)*(c 2)*(y 2)/2 - (a 0)*(b 0)*(b 2)*(c 0)*(c
    2)*(y 1)/2 + (a 0)*(b 0)*(b 2)*(c 0)*(c 2)*(y 2)/2 - (a 0)*(b 0)*(b 2)*(c 1)*(y 1)/2 + (a
    0)*(b 0)*(b 2)*(c 1)*(y 2)/2 + (a 0)*(b 1)*(c 0)*(c 2)*(y 1)/2 - (a 0)*(b 1)*(c 0)*(c 2)*(y
    2)/2 - (a 0)*(b 1)*(c 1)*(y 1)/2 + (a 0)*(b 1)*(c 1)*(y 2)/2 - (a 0)*(b 2)*(c 0)*(c 1)*(y 1)/2
    + (a 0)*(b 2)*(c 0)*(c 1)*(y 2)/2 - (a 0)*(b 2)*(c 2)*(y 1)/2 + (a 0)*(b 2)*(c 2)*(y 2)/2 + (a
    0)*(c 0)^2*(y 1)/2 + (a 0)*(c 0)^2*(y 2)/2 + (a 0)*(y 1)/2 - (a 0)*(y 2)/2 + (a 1)^2*(b
    0)^2*(c 1)*(c 2)*(y 0)/2 - (a 1)^2*(b 0)^2*(c 1)*(c 2)*(y 2)/2 - (a 1)^2*(b 0)*(b 1)*(c 0)*(c
    2)*(y 0)/2 + (a 1)^2*(b 0)*(b 1)*(c 0)*(c 2)*(y 1)/2 + (a 1)^2*(b 0)*(b 1)*(c 1)*(y 1)/2 + (a
    1)^2*(b 0)*(b 1)*(c 1)*(y 2)/2 - (a 1)^2*(b 0)*(b 2)*(c 0)*(c 1)*(y 0)/2 + (a 1)^2*(b 0)*(b
    2)*(c 0)*(c 1)*(y 2)/2 + (a 1)^2*(b 1)*(b 2)*(c 0)^2*(y 0)/2 - (a 1)^2*(b 1)*(b 2)*(c 0)^2*(y
    1)/2 - (a 1)^2*(b 1)*(b 2)*(y 0)/2 + (a 1)^2*(b 1)*(b 2)*(y 1)/2 - (a 1)^2*(b 1)*(c 0)*(c
    1)*(y 1)/2 - (a 1)^2*(b 1)*(c 0)*(c 1)*(y 2)/2 + (a 1)^2*(b 1)*(c 2)*(y 0)/2 - (a 1)^2*(b
    1)*(c 2)*(y 1)/2 + (a 1)^2*(b 2)*(c 1)*(y 0)/2 - (a 1)^2*(b 2)*(c 1)*(y 2)/2 - (a 1)^2*(c
    1)*(c 2)*(y 0)/2 + (a 1)^2*(c 1)*(c 2)*(y 2)/2 - (a 1)*(a 2)*(b 0)^2*(c 1)^2*(y 0)/2 + (a
    1)*(a 2)*(b 0)^2*(c 1)^2*(y 2)/2 + (a 1)*(a 2)*(b 0)^2*(c 2)^2*(y 0)/2 - (a 1)*(a 2)*(b
    0)^2*(c 2)^2*(y 2)/2 + (a 1)*(a 2)*(b 0)*(b 1)*(c 0)*(c 1)*(y 0) - (a 1)*(a 2)*(b 0)*(b 1)*(c
    0)*(c 1)*(y 1)/2 - (a 1)*(a 2)*(b 0)*(b 1)*(c 0)*(c 1)*(y 2)/2 + (a 1)*(a 2)*(b 0)*(b 1)*(c
    2)*(y 1)/2 + (a 1)*(a 2)*(b 0)*(b 1)*(c 2)*(y 2)/2 - (a 1)*(a 2)*(b 0)*(b 2)*(c 0)*(c 2)*(y 0)
    + (a 1)*(a 2)*(b 0)*(b 2)*(c 0)*(c 2)*(y 1)/2 + (a 1)*(a 2)*(b 0)*(b 2)*(c 0)*(c 2)*(y 2)/2 +
    (a 1)*(a 2)*(b 0)*(b 2)*(c 1)*(y 1)/2 + (a 1)*(a 2)*(b 0)*(b 2)*(c 1)*(y 2)/2 - (a 1)*(a 2)*(b
    1)^2*(c 0)^2*(y 0)/2 + (a 1)*(a 2)*(b 1)^2*(c 0)^2*(y 1)/2 + (a 1)*(a 2)*(b 1)^2*(y 0)/2 - (a
    1)*(a 2)*(b 1)^2*(y 1)/2 - (a 1)*(a 2)*(b 1)*(c 0)*(c 2)*(y 1)/2 - (a 1)*(a 2)*(b 1)*(c 0)*(c
    2)*(y 2)/2 - (a 1)*(a 2)*(b 1)*(c 1)*(y 0) + (a 1)*(a 2)*(b 1)*(c 1)*(y 1)/2 + (a 1)*(a 2)*(b
    1)*(c 1)*(y 2)/2 + (a 1)*(a 2)*(b 2)^2*(c 0)^2*(y 0)/2 - (a 1)*(a 2)*(b 2)^2*(c 0)^2*(y 1)/2 -
    (a 1)*(a 2)*(b 2)^2*(y 0)/2 + (a 1)*(a 2)*(b 2)^2*(y 1)/2 - (a 1)*(a 2)*(b 2)*(c 0)*(c 1)*(y
    1)/2 - (a 1)*(a 2)*(b 2)*(c 0)*(c 1)*(y 2)/2 + (a 1)*(a 2)*(b 2)*(c 2)*(y 0) - (a 1)*(a 2)*(b
    2)*(c 2)*(y 1)/2 - (a 1)*(a 2)*(b 2)*(c 2)*(y 2)/2 + (a 1)*(a 2)*(c 1)^2*(y 0)/2 - (a 1)*(a
    2)*(c 1)^2*(y 2)/2 - (a 1)*(a 2)*(c 2)^2*(y 0)/2 + (a 1)*(a 2)*(c 2)^2*(y 2)/2 - (a 1)*(b
    0)^2*(c 0)*(c 1)*(y 0)/2 - (a 1)*(b 0)^2*(c 0)*(c 1)*(y 1)/2 - (a 1)*(b 0)^2*(c 2)*(y 0)/2 +
    (a 1)*(b 0)^2*(c 2)*(y 2)/2 + (a 1)*(b 0)*(b 1)*(c 0)^2*(y 0)/2 + (a 1)*(b 0)*(b 1)*(c 0)^2*(y
    2)/2 - (a 1)*(b 0)*(b 1)*(c 1)^2*(y 0)/2 - (a 1)*(b 0)*(b 1)*(c 1)^2*(y 1)/2 - (a 1)*(b 0)*(b
    1)*(y 1)/2 - (a 1)*(b 0)*(b 1)*(y 2)/2 + (a 1)*(b 0)*(b 2)*(c 0)*(y 0)/2 - (a 1)*(b 0)*(b
    2)*(c 0)*(y 1)/2 - (a 1)*(b 0)*(b 2)*(c 1)*(c 2)*(y 0)/2 - (a 1)*(b 0)*(b 2)*(c 1)*(c 2)*(y
    1)/2 + (a 1)*(b 0)*(c 0)*(c 2)*(y 0)/2 - (a 1)*(b 0)*(c 0)*(c 2)*(y 2)/2 + (a 1)*(b 0)*(c
    1)*(y 0)/2 - (a 1)*(b 0)*(c 1)*(y 2)/2 + (a 1)*(b 1)^2*(c 0)*(c 1)*(y 0)/2 + (a 1)*(b 1)^2*(c
    0)*(c 1)*(y 2)/2 - (a 1)*(b 1)^2*(c 2)*(y 0)/2 + (a 1)*(b 1)^2*(c 2)*(y 1)/2 + (a 1)*(b 1)*(b
    2)*(c 0)*(c 2)*(y 0)/2 + (a 1)*(b 1)*(b 2)*(c 0)*(c 2)*(y 2)/2 + (a 1)*(b 1)*(b 2)*(c 1)*(y
    0)/2 - (a 1)*(b 1)*(b 2)*(c 1)*(y 1) + (a 1)*(b 1)*(b 2)*(c 1)*(y 2)/2 - (a 1)*(b 1)*(c 0)*(y
    0)/2 + (a 1)*(b 1)*(c 0)*(y 1)/2 + (a 1)*(b 1)*(c 1)*(c 2)*(y 0)/2 + (a 1)*(b 1)*(c 1)*(c
    2)*(y 1)/2 - (a 1)*(b 1)*(c 1)*(c 2)*(y 2) - (a 1)*(b 2)^2*(c 2)*(y 1)/2 + (a 1)*(b 2)^2*(c
    2)*(y 2)/2 - (a 1)*(b 2)*(c 0)^2*(y 0)/2 + (a 1)*(b 2)*(c 0)^2*(y 1)/2 - (a 1)*(b 2)*(c
    1)^2*(y 0)/2 + (a 1)*(b 2)*(c 1)^2*(y 2)/2 + (a 1)*(b 2)*(c 2)^2*(y 1)/2 - (a 1)*(b 2)*(c
    2)^2*(y 2)/2 + (a 1)*(c 0)*(c 1)*(y 1)/2 + (a 1)*(c 0)*(c 1)*(y 2)/2 - (a 2)^2*(b 0)^2*(c
    1)*(c 2)*(y 0)/2 + (a 2)^2*(b 0)^2*(c 1)*(c 2)*(y 2)/2 + (a 2)^2*(b 0)*(b 1)*(c 0)*(c 2)*(y
    0)/2 - (a 2)^2*(b 0)*(b 1)*(c 0)*(c 2)*(y 2)/2 + (a 2)^2*(b 0)*(b 2)*(c 0)*(c 1)*(y 0)/2 - (a
    2)^2*(b 0)*(b 2)*(c 0)*(c 1)*(y 1)/2 + (a 2)^2*(b 0)*(b 2)*(c 2)*(y 1)/2 + (a 2)^2*(b 0)*(b
    2)*(c 2)*(y 2)/2 - (a 2)^2*(b 1)*(b 2)*(c 0)^2*(y 0)/2 + (a 2)^2*(b 1)*(b 2)*(c 0)^2*(y 1)/2 +
    (a 2)^2*(b 1)*(b 2)*(y 0)/2 - (a 2)^2*(b 1)*(b 2)*(y 1)/2 - (a 2)^2*(b 1)*(c 2)*(y 0)/2 + (a
    2)^2*(b 1)*(c 2)*(y 2)/2 - (a 2)^2*(b 2)*(c 0)*(c 2)*(y 1)/2 - (a 2)^2*(b 2)*(c 0)*(c 2)*(y
    2)/2 - (a 2)^2*(b 2)*(c 1)*(y 0)/2 + (a 2)^2*(b 2)*(c 1)*(y 1)/2 + (a 2)^2*(c 1)*(c 2)*(y 0)/2
    - (a 2)^2*(c 1)*(c 2)*(y 2)/2 - (a 2)*(b 0)^2*(c 0)*(c 2)*(y 0)/2 - (a 2)*(b 0)^2*(c 0)*(c
    2)*(y 1)/2 + (a 2)*(b 0)^2*(c 1)*(y 0)/2 - (a 2)*(b 0)^2*(c 1)*(y 2)/2 - (a 2)*(b 0)*(b 1)*(c
    0)*(y 0)/2 + (a 2)*(b 0)*(b 1)*(c 0)*(y 1)/2 - (a 2)*(b 0)*(b 1)*(c 1)*(c 2)*(y 0)/2 - (a
    2)*(b 0)*(b 1)*(c 1)*(c 2)*(y 1)/2 + (a 2)*(b 0)*(b 2)*(c 0)^2*(y 0)/2 + (a 2)*(b 0)*(b 2)*(c
    0)^2*(y 2)/2 - (a 2)*(b 0)*(b 2)*(c 2)^2*(y 0)/2 - (a 2)*(b 0)*(b 2)*(c 2)^2*(y 1)/2 - (a
    2)*(b 0)*(b 2)*(y 1)/2 - (a 2)*(b 0)*(b 2)*(y 2)/2 - (a 2)*(b 0)*(c 0)*(c 1)*(y 0)/2 + (a
    2)*(b 0)*(c 0)*(c 1)*(y 2)/2 + (a 2)*(b 0)*(c 2)*(y 0)/2 - (a 2)*(b 0)*(c 2)*(y 2)/2 + (a
    2)*(b 1)^2*(c 1)*(y 1)/2 - (a 2)*(b 1)^2*(c 1)*(y 2)/2 + (a 2)*(b 1)*(b 2)*(c 0)*(c 1)*(y 0)/2
    + (a 2)*(b 1)*(b 2)*(c 0)*(c 1)*(y 2)/2 - (a 2)*(b 1)*(b 2)*(c 2)*(y 0)/2 + (a 2)*(b 1)*(b
    2)*(c 2)*(y 1) - (a 2)*(b 1)*(b 2)*(c 2)*(y 2)/2 + (a 2)*(b 1)*(c 0)^2*(y 0)/2 - (a 2)*(b
    1)*(c 0)^2*(y 1)/2 - (a 2)*(b 1)*(c 1)^2*(y 1)/2 + (a 2)*(b 1)*(c 1)^2*(y 2)/2 + (a 2)*(b
    1)*(c 2)^2*(y 0)/2 - (a 2)*(b 1)*(c 2)^2*(y 2)/2 + (a 2)*(b 2)^2*(c 0)*(c 2)*(y 0)/2 + (a
    2)*(b 2)^2*(c 0)*(c 2)*(y 2)/2 + (a 2)*(b 2)^2*(c 1)*(y 0)/2 - (a 2)*(b 2)^2*(c 1)*(y 1)/2 -
    (a 2)*(b 2)*(c 0)*(y 0)/2 + (a 2)*(b 2)*(c 0)*(y 1)/2 - (a 2)*(b 2)*(c 1)*(c 2)*(y 0)/2 - (a
    2)*(b 2)*(c 1)*(c 2)*(y 1)/2 + (a 2)*(b 2)*(c 1)*(c 2)*(y 2) + (a 2)*(c 0)*(c 2)*(y 1)/2 + (a
    2)*(c 0)*(c 2)*(y 2)/2 + (b 0)^2*(c 0)*(y 0)/2 + (b 0)^2*(c 0)*(y 1)/2 - (b 0)*(b 1)*(c 0)*(c
    2)*(y 1)/2 + (b 0)*(b 1)*(c 0)*(c 2)*(y 2)/2 + (b 0)*(b 1)*(c 1)*(y 0)/2 + (b 0)*(b 1)*(c
    1)*(y 1)/2 + (b 0)*(b 2)*(c 0)*(c 1)*(y 1)/2 - (b 0)*(b 2)*(c 0)*(c 1)*(y 2)/2 + (b 0)*(b
    2)*(c 2)*(y 0)/2 + (b 0)*(b 2)*(c 2)*(y 1)/2 - (b 0)*(c 0)^2*(y 0)/2 - (b 0)*(c 0)^2*(y 2)/2 -
    (b 0)*(y 0)/2 + (b 0)*(y 2)/2 - (b 1)^2*(c 1)*(c 2)*(y 1)/2 + (b 1)^2*(c 1)*(c 2)*(y 2)/2 + (b
    1)*(b 2)*(c 1)^2*(y 1)/2 - (b 1)*(b 2)*(c 1)^2*(y 2)/2 - (b 1)*(b 2)*(c 2)^2*(y 1)/2 + (b
    1)*(b 2)*(c 2)^2*(y 2)/2 - (b 1)*(c 0)*(c 1)*(y 0)/2 - (b 1)*(c 0)*(c 1)*(y 2)/2 + (b 2)^2*(c
    1)*(c 2)*(y 1)/2 - (b 2)^2*(c 1)*(c 2)*(y 2)/2 - (b 2)*(c 0)*(c 2)*(y 0)/2 - (b 2)*(c 0)*(c
    2)*(y 2)/2 + (c 0)*(y 0)/2 - (c 0)*(y 1)/2) * hw + ((a 0)^2*(b 0)^2*(c 0)*(w 0)/2 - (a 0)^2*(b
    0)^2*(c 0)*(w 1)/2 + (a 0)^2*(b 0)*(b 1)*(c 1)*(w 0)/2 + (a 0)^2*(b 0)*(b 1)*(c 1)*(w 2)/2 +
    (a 0)^2*(b 0)*(b 2)*(c 2)*(w 0)/2 + (a 0)^2*(b 0)*(b 2)*(c 2)*(w 2)/2 - (a 0)^2*(b 0)*(c
    0)^2*(w 0)/2 + (a 0)^2*(b 0)*(c 0)^2*(w 2)/2 - (a 0)^2*(b 0)*(w 0)/2 - (a 0)^2*(b 0)*(w 2)/2 -
    (a 0)^2*(b 1)^2*(c 1)*(c 2)*(w 1)/2 + (a 0)^2*(b 1)^2*(c 1)*(c 2)*(w 2)/2 + (a 0)^2*(b 1)*(b
    2)*(c 1)^2*(w 1)/2 - (a 0)^2*(b 1)*(b 2)*(c 1)^2*(w 2)/2 - (a 0)^2*(b 1)*(b 2)*(c 2)^2*(w 1)/2
    + (a 0)^2*(b 1)*(b 2)*(c 2)^2*(w 2)/2 - (a 0)^2*(b 1)*(c 0)*(c 1)*(w 0)/2 - (a 0)^2*(b 1)*(c
    0)*(c 1)*(w 1)/2 + (a 0)^2*(b 1)*(c 2)*(w 1)/2 - (a 0)^2*(b 1)*(c 2)*(w 2)/2 + (a 0)^2*(b
    2)^2*(c 1)*(c 2)*(w 1)/2 - (a 0)^2*(b 2)^2*(c 1)*(c 2)*(w 2)/2 - (a 0)^2*(b 2)*(c 0)*(c 2)*(w
    0)/2 - (a 0)^2*(b 2)*(c 0)*(c 2)*(w 1)/2 - (a 0)^2*(b 2)*(c 1)*(w 1)/2 + (a 0)^2*(b 2)*(c
    1)*(w 2)/2 + (a 0)^2*(c 0)*(w 0)/2 + (a 0)^2*(c 0)*(w 1)/2 - (a 0)*(a 1)*(b 0)^2*(c 1)*(w 1)/2
    - (a 0)*(a 1)*(b 0)^2*(c 1)*(w 2)/2 + (a 0)*(a 1)*(b 0)*(b 1)*(c 0)*(w 0)/2 - (a 0)*(a 1)*(b
    0)*(b 1)*(c 0)*(w 1)/2 + (a 0)*(a 1)*(b 0)*(b 1)*(c 1)*(c 2)*(w 0)/2 + (a 0)*(a 1)*(b 0)*(b
    1)*(c 1)*(c 2)*(w 1)/2 - (a 0)*(a 1)*(b 0)*(b 1)*(c 1)*(c 2)*(w 2) - (a 0)*(a 1)*(b 0)*(b
    2)*(c 1)^2*(w 0)/2 + (a 0)*(a 1)*(b 0)*(b 2)*(c 1)^2*(w 2)/2 + (a 0)*(a 1)*(b 0)*(b 2)*(c
    2)^2*(w 1)/2 - (a 0)*(a 1)*(b 0)*(b 2)*(c 2)^2*(w 2)/2 + (a 0)*(a 1)*(b 0)*(b 2)*(w 0)/2 - (a
    0)*(a 1)*(b 0)*(b 2)*(w 1)/2 - (a 0)*(a 1)*(b 0)*(c 0)*(c 1)*(w 0)/2 + (a 0)*(a 1)*(b 0)*(c
    0)*(c 1)*(w 2)/2 - (a 0)*(a 1)*(b 0)*(c 2)*(w 0)/2 + (a 0)*(a 1)*(b 0)*(c 2)*(w 2)/2 - (a
    0)*(a 1)*(b 1)^2*(c 0)*(c 2)*(w 0)/2 + (a 0)*(a 1)*(b 1)^2*(c 0)*(c 2)*(w 1)/2 + (a 0)*(a
    1)*(b 1)^2*(c 1)*(w 0)/2 + (a 0)*(a 1)*(b 1)^2*(c 1)*(w 2)/2 + (a 0)*(a 1)*(b 1)*(b 2)*(c
    0)*(c 1)*(w 0)/2 - (a 0)*(a 1)*(b 1)*(b 2)*(c 0)*(c 1)*(w 1) + (a 0)*(a 1)*(b 1)*(b 2)*(c
    0)*(c 1)*(w 2)/2 + (a 0)*(a 1)*(b 1)*(b 2)*(c 2)*(w 0)/2 + (a 0)*(a 1)*(b 1)*(b 2)*(c 2)*(w
    2)/2 + (a 0)*(a 1)*(b 1)*(c 0)^2*(w 1)/2 + (a 0)*(a 1)*(b 1)*(c 0)^2*(w 2)/2 - (a 0)*(a 1)*(b
    1)*(c 1)^2*(w 0)/2 - (a 0)*(a 1)*(b 1)*(c 1)^2*(w 1)/2 - (a 0)*(a 1)*(b 1)*(w 0)/2 - (a 0)*(a
    1)*(b 1)*(w 2)/2 - (a 0)*(a 1)*(b 2)^2*(c 0)*(c 2)*(w 1)/2 + (a 0)*(a 1)*(b 2)^2*(c 0)*(c
    2)*(w 2)/2 - (a 0)*(a 1)*(b 2)*(c 0)*(w 0)/2 + (a 0)*(a 1)*(b 2)*(c 0)*(w 1)/2 - (a 0)*(a
    1)*(b 2)*(c 1)*(c 2)*(w 0)/2 - (a 0)*(a 1)*(b 2)*(c 1)*(c 2)*(w 1)/2 + (a 0)*(a 1)*(c 0)*(c
    2)*(w 0)/2 - (a 0)*(a 1)*(c 0)*(c 2)*(w 2)/2 + (a 0)*(a 1)*(c 1)*(w 0)/2 + (a 0)*(a 1)*(c
    1)*(w 1)/2 - (a 0)*(a 2)*(b 0)^2*(c 2)*(w 1)/2 - (a 0)*(a 2)*(b 0)^2*(c 2)*(w 2)/2 - (a 0)*(a
    2)*(b 0)*(b 1)*(c 1)^2*(w 1)/2 + (a 0)*(a 2)*(b 0)*(b 1)*(c 1)^2*(w 2)/2 + (a 0)*(a 2)*(b
    0)*(b 1)*(c 2)^2*(w 0)/2 - (a 0)*(a 2)*(b 0)*(b 1)*(c 2)^2*(w 2)/2 - (a 0)*(a 2)*(b 0)*(b
    1)*(w 0)/2 + (a 0)*(a 2)*(b 0)*(b 1)*(w 1)/2 + (a 0)*(a 2)*(b 0)*(b 2)*(c 0)*(w 0)/2 - (a
    0)*(a 2)*(b 0)*(b 2)*(c 0)*(w 1)/2 - (a 0)*(a 2)*(b 0)*(b 2)*(c 1)*(c 2)*(w 0)/2 - (a 0)*(a
    2)*(b 0)*(b 2)*(c 1)*(c 2)*(w 1)/2 + (a 0)*(a 2)*(b 0)*(b 2)*(c 1)*(c 2)*(w 2) - (a 0)*(a
    2)*(b 0)*(c 0)*(c 2)*(w 0)/2 + (a 0)*(a 2)*(b 0)*(c 0)*(c 2)*(w 2)/2 + (a 0)*(a 2)*(b 0)*(c
    1)*(w 0)/2 - (a 0)*(a 2)*(b 0)*(c 1)*(w 2)/2 + (a 0)*(a 2)*(b 1)^2*(c 0)*(c 1)*(w 1)/2 - (a
    0)*(a 2)*(b 1)^2*(c 0)*(c 1)*(w 2)/2 - (a 0)*(a 2)*(b 1)*(b 2)*(c 0)*(c 2)*(w 0)/2 + (a 0)*(a
    2)*(b 1)*(b 2)*(c 0)*(c 2)*(w 1) - (a 0)*(a 2)*(b 1)*(b 2)*(c 0)*(c 2)*(w 2)/2 + (a 0)*(a
    2)*(b 1)*(b 2)*(c 1)*(w 0)/2 + (a 0)*(a 2)*(b 1)*(b 2)*(c 1)*(w 2)/2 + (a 0)*(a 2)*(b 1)*(c
    0)*(w 0)/2 - (a 0)*(a 2)*(b 1)*(c 0)*(w 1)/2 - (a 0)*(a 2)*(b 1)*(c 1)*(c 2)*(w 0)/2 - (a
    0)*(a 2)*(b 1)*(c 1)*(c 2)*(w 1)/2 + (a 0)*(a 2)*(b 2)^2*(c 0)*(c 1)*(w 0)/2 - (a 0)*(a 2)*(b
    2)^2*(c 0)*(c 1)*(w 1)/2 + (a 0)*(a 2)*(b 2)^2*(c 2)*(w 0)/2 + (a 0)*(a 2)*(b 2)^2*(c 2)*(w
    2)/2 + (a 0)*(a 2)*(b 2)*(c 0)^2*(w 1)/2 + (a 0)*(a 2)*(b 2)*(c 0)^2*(w 2)/2 - (a 0)*(a 2)*(b
    2)*(c 2)^2*(w 0)/2 - (a 0)*(a 2)*(b 2)*(c 2)^2*(w 1)/2 - (a 0)*(a 2)*(b 2)*(w 0)/2 - (a 0)*(a
    2)*(b 2)*(w 2)/2 - (a 0)*(a 2)*(c 0)*(c 1)*(w 0)/2 + (a 0)*(a 2)*(c 0)*(c 1)*(w 2)/2 + (a
    0)*(a 2)*(c 2)*(w 0)/2 + (a 0)*(a 2)*(c 2)*(w 1)/2 + (a 0)*(b 0)^2*(c 0)^2*(w 1)/2 - (a 0)*(b
    0)^2*(c 0)^2*(w 2)/2 + (a 0)*(b 0)^2*(w 1)/2 + (a 0)*(b 0)^2*(w 2)/2 + (a 0)*(b 0)*(b 1)*(c
    0)*(c 1)*(w 1)/2 - (a 0)*(b 0)*(b 1)*(c 0)*(c 1)*(w 2)/2 - (a 0)*(b 0)*(b 1)*(c 2)*(w 1)/2 +
    (a 0)*(b 0)*(b 1)*(c 2)*(w 2)/2 + (a 0)*(b 0)*(b 2)*(c 0)*(c 2)*(w 1)/2 - (a 0)*(b 0)*(b 2)*(c
    0)*(c 2)*(w 2)/2 + (a 0)*(b 0)*(b 2)*(c 1)*(w 1)/2 - (a 0)*(b 0)*(b 2)*(c 1)*(w 2)/2 - (a
    0)*(b 1)*(c 0)*(c 2)*(w 1)/2 + (a 0)*(b 1)*(c 0)*(c 2)*(w 2)/2 + (a 0)*(b 1)*(c 1)*(w 1)/2 -
    (a 0)*(b 1)*(c 1)*(w 2)/2 + (a 0)*(b 2)*(c 0)*(c 1)*(w 1)/2 - (a 0)*(b 2)*(c 0)*(c 1)*(w 2)/2
    + (a 0)*(b 2)*(c 2)*(w 1)/2 - (a 0)*(b 2)*(c 2)*(w 2)/2 - (a 0)*(c 0)^2*(w 1)/2 - (a 0)*(c
    0)^2*(w 2)/2 - (a 0)*(w 1)/2 + (a 0)*(w 2)/2 - (a 1)^2*(b 0)^2*(c 1)*(c 2)*(w 0)/2 + (a
    1)^2*(b 0)^2*(c 1)*(c 2)*(w 2)/2 + (a 1)^2*(b 0)*(b 1)*(c 0)*(c 2)*(w 0)/2 - (a 1)^2*(b 0)*(b
    1)*(c 0)*(c 2)*(w 1)/2 - (a 1)^2*(b 0)*(b 1)*(c 1)*(w 1)/2 - (a 1)^2*(b 0)*(b 1)*(c 1)*(w 2)/2
    + (a 1)^2*(b 0)*(b 2)*(c 0)*(c 1)*(w 0)/2 - (a 1)^2*(b 0)*(b 2)*(c 0)*(c 1)*(w 2)/2 - (a
    1)^2*(b 1)*(b 2)*(c 0)^2*(w 0)/2 + (a 1)^2*(b 1)*(b 2)*(c 0)^2*(w 1)/2 + (a 1)^2*(b 1)*(b
    2)*(w 0)/2 - (a 1)^2*(b 1)*(b 2)*(w 1)/2 + (a 1)^2*(b 1)*(c 0)*(c 1)*(w 1)/2 + (a 1)^2*(b
    1)*(c 0)*(c 1)*(w 2)/2 - (a 1)^2*(b 1)*(c 2)*(w 0)/2 + (a 1)^2*(b 1)*(c 2)*(w 1)/2 - (a
    1)^2*(b 2)*(c 1)*(w 0)/2 + (a 1)^2*(b 2)*(c 1)*(w 2)/2 + (a 1)^2*(c 1)*(c 2)*(w 0)/2 - (a
    1)^2*(c 1)*(c 2)*(w 2)/2 + (a 1)*(a 2)*(b 0)^2*(c 1)^2*(w 0)/2 - (a 1)*(a 2)*(b 0)^2*(c
    1)^2*(w 2)/2 - (a 1)*(a 2)*(b 0)^2*(c 2)^2*(w 0)/2 + (a 1)*(a 2)*(b 0)^2*(c 2)^2*(w 2)/2 - (a
    1)*(a 2)*(b 0)*(b 1)*(c 0)*(c 1)*(w 0) + (a 1)*(a 2)*(b 0)*(b 1)*(c 0)*(c 1)*(w 1)/2 + (a
    1)*(a 2)*(b 0)*(b 1)*(c 0)*(c 1)*(w 2)/2 - (a 1)*(a 2)*(b 0)*(b 1)*(c 2)*(w 1)/2 - (a 1)*(a
    2)*(b 0)*(b 1)*(c 2)*(w 2)/2 + (a 1)*(a 2)*(b 0)*(b 2)*(c 0)*(c 2)*(w 0) - (a 1)*(a 2)*(b
    0)*(b 2)*(c 0)*(c 2)*(w 1)/2 - (a 1)*(a 2)*(b 0)*(b 2)*(c 0)*(c 2)*(w 2)/2 - (a 1)*(a 2)*(b
    0)*(b 2)*(c 1)*(w 1)/2 - (a 1)*(a 2)*(b 0)*(b 2)*(c 1)*(w 2)/2 + (a 1)*(a 2)*(b 1)^2*(c
    0)^2*(w 0)/2 - (a 1)*(a 2)*(b 1)^2*(c 0)^2*(w 1)/2 - (a 1)*(a 2)*(b 1)^2*(w 0)/2 + (a 1)*(a
    2)*(b 1)^2*(w 1)/2 + (a 1)*(a 2)*(b 1)*(c 0)*(c 2)*(w 1)/2 + (a 1)*(a 2)*(b 1)*(c 0)*(c 2)*(w
    2)/2 + (a 1)*(a 2)*(b 1)*(c 1)*(w 0) - (a 1)*(a 2)*(b 1)*(c 1)*(w 1)/2 - (a 1)*(a 2)*(b 1)*(c
    1)*(w 2)/2 - (a 1)*(a 2)*(b 2)^2*(c 0)^2*(w 0)/2 + (a 1)*(a 2)*(b 2)^2*(c 0)^2*(w 1)/2 + (a
    1)*(a 2)*(b 2)^2*(w 0)/2 - (a 1)*(a 2)*(b 2)^2*(w 1)/2 + (a 1)*(a 2)*(b 2)*(c 0)*(c 1)*(w 1)/2
    + (a 1)*(a 2)*(b 2)*(c 0)*(c 1)*(w 2)/2 - (a 1)*(a 2)*(b 2)*(c 2)*(w 0) + (a 1)*(a 2)*(b 2)*(c
    2)*(w 1)/2 + (a 1)*(a 2)*(b 2)*(c 2)*(w 2)/2 - (a 1)*(a 2)*(c 1)^2*(w 0)/2 + (a 1)*(a 2)*(c
    1)^2*(w 2)/2 + (a 1)*(a 2)*(c 2)^2*(w 0)/2 - (a 1)*(a 2)*(c 2)^2*(w 2)/2 + (a 1)*(b 0)^2*(c
    0)*(c 1)*(w 0)/2 + (a 1)*(b 0)^2*(c 0)*(c 1)*(w 1)/2 + (a 1)*(b 0)^2*(c 2)*(w 0)/2 - (a 1)*(b
    0)^2*(c 2)*(w 2)/2 - (a 1)*(b 0)*(b 1)*(c 0)^2*(w 0)/2 - (a 1)*(b 0)*(b 1)*(c 0)^2*(w 2)/2 +
    (a 1)*(b 0)*(b 1)*(c 1)^2*(w 0)/2 + (a 1)*(b 0)*(b 1)*(c 1)^2*(w 1)/2 + (a 1)*(b 0)*(b 1)*(w
    1)/2 + (a 1)*(b 0)*(b 1)*(w 2)/2 - (a 1)*(b 0)*(b 2)*(c 0)*(w 0)/2 + (a 1)*(b 0)*(b 2)*(c
    0)*(w 1)/2 + (a 1)*(b 0)*(b 2)*(c 1)*(c 2)*(w 0)/2 + (a 1)*(b 0)*(b 2)*(c 1)*(c 2)*(w 1)/2 -
    (a 1)*(b 0)*(c 0)*(c 2)*(w 0)/2 + (a 1)*(b 0)*(c 0)*(c 2)*(w 2)/2 - (a 1)*(b 0)*(c 1)*(w 0)/2
    + (a 1)*(b 0)*(c 1)*(w 2)/2 - (a 1)*(b 1)^2*(c 0)*(c 1)*(w 0)/2 - (a 1)*(b 1)^2*(c 0)*(c 1)*(w
    2)/2 + (a 1)*(b 1)^2*(c 2)*(w 0)/2 - (a 1)*(b 1)^2*(c 2)*(w 1)/2 - (a 1)*(b 1)*(b 2)*(c 0)*(c
    2)*(w 0)/2 - (a 1)*(b 1)*(b 2)*(c 0)*(c 2)*(w 2)/2 - (a 1)*(b 1)*(b 2)*(c 1)*(w 0)/2 + (a
    1)*(b 1)*(b 2)*(c 1)*(w 1) - (a 1)*(b 1)*(b 2)*(c 1)*(w 2)/2 + (a 1)*(b 1)*(c 0)*(w 0)/2 - (a
    1)*(b 1)*(c 0)*(w 1)/2 - (a 1)*(b 1)*(c 1)*(c 2)*(w 0)/2 - (a 1)*(b 1)*(c 1)*(c 2)*(w 1)/2 +
    (a 1)*(b 1)*(c 1)*(c 2)*(w 2) + (a 1)*(b 2)^2*(c 2)*(w 1)/2 - (a 1)*(b 2)^2*(c 2)*(w 2)/2 + (a
    1)*(b 2)*(c 0)^2*(w 0)/2 - (a 1)*(b 2)*(c 0)^2*(w 1)/2 + (a 1)*(b 2)*(c 1)^2*(w 0)/2 - (a
    1)*(b 2)*(c 1)^2*(w 2)/2 - (a 1)*(b 2)*(c 2)^2*(w 1)/2 + (a 1)*(b 2)*(c 2)^2*(w 2)/2 - (a
    1)*(c 0)*(c 1)*(w 1)/2 - (a 1)*(c 0)*(c 1)*(w 2)/2 + (a 2)^2*(b 0)^2*(c 1)*(c 2)*(w 0)/2 - (a
    2)^2*(b 0)^2*(c 1)*(c 2)*(w 2)/2 - (a 2)^2*(b 0)*(b 1)*(c 0)*(c 2)*(w 0)/2 + (a 2)^2*(b 0)*(b
    1)*(c 0)*(c 2)*(w 2)/2 - (a 2)^2*(b 0)*(b 2)*(c 0)*(c 1)*(w 0)/2 + (a 2)^2*(b 0)*(b 2)*(c
    0)*(c 1)*(w 1)/2 - (a 2)^2*(b 0)*(b 2)*(c 2)*(w 1)/2 - (a 2)^2*(b 0)*(b 2)*(c 2)*(w 2)/2 + (a
    2)^2*(b 1)*(b 2)*(c 0)^2*(w 0)/2 - (a 2)^2*(b 1)*(b 2)*(c 0)^2*(w 1)/2 - (a 2)^2*(b 1)*(b
    2)*(w 0)/2 + (a 2)^2*(b 1)*(b 2)*(w 1)/2 + (a 2)^2*(b 1)*(c 2)*(w 0)/2 - (a 2)^2*(b 1)*(c
    2)*(w 2)/2 + (a 2)^2*(b 2)*(c 0)*(c 2)*(w 1)/2 + (a 2)^2*(b 2)*(c 0)*(c 2)*(w 2)/2 + (a
    2)^2*(b 2)*(c 1)*(w 0)/2 - (a 2)^2*(b 2)*(c 1)*(w 1)/2 - (a 2)^2*(c 1)*(c 2)*(w 0)/2 + (a
    2)^2*(c 1)*(c 2)*(w 2)/2 + (a 2)*(b 0)^2*(c 0)*(c 2)*(w 0)/2 + (a 2)*(b 0)^2*(c 0)*(c 2)*(w
    1)/2 - (a 2)*(b 0)^2*(c 1)*(w 0)/2 + (a 2)*(b 0)^2*(c 1)*(w 2)/2 + (a 2)*(b 0)*(b 1)*(c 0)*(w
    0)/2 - (a 2)*(b 0)*(b 1)*(c 0)*(w 1)/2 + (a 2)*(b 0)*(b 1)*(c 1)*(c 2)*(w 0)/2 + (a 2)*(b
    0)*(b 1)*(c 1)*(c 2)*(w 1)/2 - (a 2)*(b 0)*(b 2)*(c 0)^2*(w 0)/2 - (a 2)*(b 0)*(b 2)*(c
    0)^2*(w 2)/2 + (a 2)*(b 0)*(b 2)*(c 2)^2*(w 0)/2 + (a 2)*(b 0)*(b 2)*(c 2)^2*(w 1)/2 + (a
    2)*(b 0)*(b 2)*(w 1)/2 + (a 2)*(b 0)*(b 2)*(w 2)/2 + (a 2)*(b 0)*(c 0)*(c 1)*(w 0)/2 - (a
    2)*(b 0)*(c 0)*(c 1)*(w 2)/2 - (a 2)*(b 0)*(c 2)*(w 0)/2 + (a 2)*(b 0)*(c 2)*(w 2)/2 - (a
    2)*(b 1)^2*(c 1)*(w 1)/2 + (a 2)*(b 1)^2*(c 1)*(w 2)/2 - (a 2)*(b 1)*(b 2)*(c 0)*(c 1)*(w 0)/2
    - (a 2)*(b 1)*(b 2)*(c 0)*(c 1)*(w 2)/2 + (a 2)*(b 1)*(b 2)*(c 2)*(w 0)/2 - (a 2)*(b 1)*(b
    2)*(c 2)*(w 1) + (a 2)*(b 1)*(b 2)*(c 2)*(w 2)/2 - (a 2)*(b 1)*(c 0)^2*(w 0)/2 + (a 2)*(b
    1)*(c 0)^2*(w 1)/2 + (a 2)*(b 1)*(c 1)^2*(w 1)/2 - (a 2)*(b 1)*(c 1)^2*(w 2)/2 - (a 2)*(b
    1)*(c 2)^2*(w 0)/2 + (a 2)*(b 1)*(c 2)^2*(w 2)/2 - (a 2)*(b 2)^2*(c 0)*(c 2)*(w 0)/2 - (a
    2)*(b 2)^2*(c 0)*(c 2)*(w 2)/2 - (a 2)*(b 2)^2*(c 1)*(w 0)/2 + (a 2)*(b 2)^2*(c 1)*(w 1)/2 +
    (a 2)*(b 2)*(c 0)*(w 0)/2 - (a 2)*(b 2)*(c 0)*(w 1)/2 + (a 2)*(b 2)*(c 1)*(c 2)*(w 0)/2 + (a
    2)*(b 2)*(c 1)*(c 2)*(w 1)/2 - (a 2)*(b 2)*(c 1)*(c 2)*(w 2) - (a 2)*(c 0)*(c 2)*(w 1)/2 - (a
    2)*(c 0)*(c 2)*(w 2)/2 - (b 0)^2*(c 0)*(w 0)/2 - (b 0)^2*(c 0)*(w 1)/2 + (b 0)*(b 1)*(c 0)*(c
    2)*(w 1)/2 - (b 0)*(b 1)*(c 0)*(c 2)*(w 2)/2 - (b 0)*(b 1)*(c 1)*(w 0)/2 - (b 0)*(b 1)*(c
    1)*(w 1)/2 - (b 0)*(b 2)*(c 0)*(c 1)*(w 1)/2 + (b 0)*(b 2)*(c 0)*(c 1)*(w 2)/2 - (b 0)*(b
    2)*(c 2)*(w 0)/2 - (b 0)*(b 2)*(c 2)*(w 1)/2 + (b 0)*(c 0)^2*(w 0)/2 + (b 0)*(c 0)^2*(w 2)/2 +
    (b 0)*(w 0)/2 - (b 0)*(w 2)/2 + (b 1)^2*(c 1)*(c 2)*(w 1)/2 - (b 1)^2*(c 1)*(c 2)*(w 2)/2 - (b
    1)*(b 2)*(c 1)^2*(w 1)/2 + (b 1)*(b 2)*(c 1)^2*(w 2)/2 + (b 1)*(b 2)*(c 2)^2*(w 1)/2 - (b
    1)*(b 2)*(c 2)^2*(w 2)/2 + (b 1)*(c 0)*(c 1)*(w 0)/2 + (b 1)*(c 0)*(c 1)*(w 2)/2 - (b 2)^2*(c
    1)*(c 2)*(w 1)/2 + (b 2)^2*(c 1)*(c 2)*(w 2)/2 + (b 2)*(c 0)*(c 2)*(w 0)/2 + (b 2)*(c 0)*(c
    2)*(w 2)/2 - (c 0)*(w 0)/2 + (c 0)*(w 1)/2) * hy + (-(b 0)^2*(c 0)*(w 0)*(y 1) - (b 0)^2*(c
    0)*(w 0)*(y 2)/2 + (b 0)^2*(c 0)*(w 0)/2 + (b 0)^2*(c 0)*(w 1)*(y 0) + (b 0)^2*(c 0)*(w 1)*(y
    2)/2 - (b 0)^2*(c 0)*(w 1)/2 + (b 0)^2*(c 0)*(w 2)*(y 0)/2 - (b 0)^2*(c 0)*(w 2)*(y 1)/2 + (b
    0)*(b 1)*(c 0)*(c 2)*(w 1)*(y 2)/2 - (b 0)*(b 1)*(c 0)*(c 2)*(w 1)/2 - (b 0)*(b 1)*(c 0)*(c
    2)*(w 2)*(y 1)/2 + (b 0)*(b 1)*(c 0)*(c 2)*(w 2)/2 - (b 0)*(b 1)*(c 1)*(w 0)*(y 1)/2 - (b
    0)*(b 1)*(c 1)*(w 0)*(y 2)/2 + (b 0)*(b 1)*(c 1)*(w 0)/2 + (b 0)*(b 1)*(c 1)*(w 1)*(y 0)/2 +
    (b 0)*(b 1)*(c 1)*(w 2)*(y 0)/2 - (b 0)*(b 2)*(c 0)*(c 1)*(w 1)*(y 2)/2 + (b 0)*(b 2)*(c 0)*(c
    1)*(w 1)/2 + (b 0)*(b 2)*(c 0)*(c 1)*(w 2)*(y 1)/2 - (b 0)*(b 2)*(c 0)*(c 1)*(w 2)/2 - (b
    0)*(b 2)*(c 2)*(w 0)*(y 1)/2 - (b 0)*(b 2)*(c 2)*(w 0)*(y 2)/2 + (b 0)*(b 2)*(c 2)*(w 0)/2 +
    (b 0)*(b 2)*(c 2)*(w 1)*(y 0)/2 + (b 0)*(b 2)*(c 2)*(w 2)*(y 0)/2 + (b 0)*(c 0)^2*(w 0)*(y
    1)/2 + (b 0)*(c 0)^2*(w 0)*(y 2) - (b 0)*(c 0)^2*(w 0)/2 - (b 0)*(c 0)^2*(w 1)*(y 0)/2 + (b
    0)*(c 0)^2*(w 1)*(y 2)/2 - (b 0)*(c 0)^2*(w 2)*(y 0) - (b 0)*(c 0)^2*(w 2)*(y 1)/2 + (b 0)*(c
    0)^2*(w 2)/2 + (b 0)*(c 1)^2*(w 0)*(y 2)/2 + (b 0)*(c 1)^2*(w 1)*(y 2)/2 - (b 0)*(c 1)^2*(w
    2)*(y 0)/2 - (b 0)*(c 1)^2*(w 2)*(y 1)/2 + (b 0)*(c 1)^2*(w 2)/2 + (b 0)*(c 2)^2*(w 0)*(y 2)/2
    + (b 0)*(c 2)^2*(w 1)*(y 2)/2 - (b 0)*(c 2)^2*(w 2)*(y 0)/2 - (b 0)*(c 2)^2*(w 2)*(y 1)/2 + (b
    0)*(c 2)^2*(w 2)/2 + (b 0)*(w 0)*(y 1)/2 - (b 0)*(w 0)/2 - (b 0)*(w 1)*(y 0)/2 - (b 0)*(w
    1)*(y 2)/2 + (b 0)*(w 2)*(y 1)/2 - (b 0)*(w 2)/2 - (b 1)^2*(c 0)*(w 0)*(y 1)/2 + (b 1)^2*(c
    0)*(w 1)*(y 0)/2 + (b 1)^2*(c 0)*(w 1)*(y 2)/2 - (b 1)^2*(c 0)*(w 1)/2 - (b 1)^2*(c 0)*(w
    2)*(y 1)/2 + (b 1)^2*(c 1)*(c 2)*(w 1)*(y 2)/2 - (b 1)^2*(c 1)*(c 2)*(w 1)/2 - (b 1)^2*(c
    1)*(c 2)*(w 2)*(y 1)/2 + (b 1)^2*(c 1)*(c 2)*(w 2)/2 - (b 1)*(b 2)*(c 1)^2*(w 1)*(y 2)/2 + (b
    1)*(b 2)*(c 1)^2*(w 1)/2 + (b 1)*(b 2)*(c 1)^2*(w 2)*(y 1)/2 - (b 1)*(b 2)*(c 1)^2*(w 2)/2 +
    (b 1)*(b 2)*(c 2)^2*(w 1)*(y 2)/2 - (b 1)*(b 2)*(c 2)^2*(w 1)/2 - (b 1)*(b 2)*(c 2)^2*(w 2)*(y
    1)/2 + (b 1)*(b 2)*(c 2)^2*(w 2)/2 + (b 1)*(c 0)*(c 1)*(w 0)*(y 1)/2 + (b 1)*(c 0)*(c 1)*(w
    0)*(y 2)/2 - (b 1)*(c 0)*(c 1)*(w 0)/2 - (b 1)*(c 0)*(c 1)*(w 1)*(y 0)/2 - (b 1)*(c 0)*(c
    1)*(w 2)*(y 0)/2 - (b 1)*(c 2)*(w 1)*(y 2)/2 + (b 1)*(c 2)*(w 1)/2 + (b 1)*(c 2)*(w 2)*(y 1)/2
    - (b 1)*(c 2)*(w 2)/2 - (b 2)^2*(c 0)*(w 0)*(y 1)/2 + (b 2)^2*(c 0)*(w 1)*(y 0)/2 + (b 2)^2*(c
    0)*(w 1)*(y 2)/2 - (b 2)^2*(c 0)*(w 1)/2 - (b 2)^2*(c 0)*(w 2)*(y 1)/2 - (b 2)^2*(c 1)*(c
    2)*(w 1)*(y 2)/2 + (b 2)^2*(c 1)*(c 2)*(w 1)/2 + (b 2)^2*(c 1)*(c 2)*(w 2)*(y 1)/2 - (b
    2)^2*(c 1)*(c 2)*(w 2)/2 + (b 2)*(c 0)*(c 2)*(w 0)*(y 1)/2 + (b 2)*(c 0)*(c 2)*(w 0)*(y 2)/2 -
    (b 2)*(c 0)*(c 2)*(w 0)/2 - (b 2)*(c 0)*(c 2)*(w 1)*(y 0)/2 - (b 2)*(c 0)*(c 2)*(w 2)*(y 0)/2
    + (b 2)*(c 1)*(w 1)*(y 2)/2 - (b 2)*(c 1)*(w 1)/2 - (b 2)*(c 1)*(w 2)*(y 1)/2 + (b 2)*(c 1)*(w
    2)/2 - (c 0)*(w 0)*(y 2)/2 + (c 0)*(w 0)/2 - (c 0)*(w 1)*(y 2)/2 + (c 0)*(w 1)/2 + (c 0)*(w
    2)*(y 0)/2 + (c 0)*(w 2)*(y 1)/2) * ha + ((a 0)*(a 1)*(c 0)*(c 2)*(w 0)*(y 2)/2 - (a 0)*(a
    1)*(c 0)*(c 2)*(w 0)/2 - (a 0)*(a 1)*(c 0)*(c 2)*(w 2)*(y 0)/2 + (a 0)*(a 1)*(c 0)*(c 2)*(w
    2)/2 - (a 0)*(a 1)*(c 1)*(w 0)*(y 1)/2 + (a 0)*(a 1)*(c 1)*(w 1)*(y 0)/2 + (a 0)*(a 1)*(c
    1)*(w 1)*(y 2)/2 - (a 0)*(a 1)*(c 1)*(w 1)/2 - (a 0)*(a 1)*(c 1)*(w 2)*(y 1)/2 - (a 0)*(a
    2)*(c 0)*(c 1)*(w 0)*(y 2)/2 + (a 0)*(a 2)*(c 0)*(c 1)*(w 0)/2 + (a 0)*(a 2)*(c 0)*(c 1)*(w
    2)*(y 0)/2 - (a 0)*(a 2)*(c 0)*(c 1)*(w 2)/2 - (a 0)*(a 2)*(c 2)*(w 0)*(y 1)/2 + (a 0)*(a
    2)*(c 2)*(w 1)*(y 0)/2 + (a 0)*(a 2)*(c 2)*(w 1)*(y 2)/2 - (a 0)*(a 2)*(c 2)*(w 1)/2 - (a
    0)*(a 2)*(c 2)*(w 2)*(y 1)/2 + (a 0)*(c 0)^2*(w 0)*(y 1)/2 - (a 0)*(c 0)^2*(w 0)*(y 2)/2 - (a
    0)*(c 0)^2*(w 1)*(y 0)/2 - (a 0)*(c 0)^2*(w 1)*(y 2) + (a 0)*(c 0)^2*(w 1)/2 + (a 0)*(c
    0)^2*(w 2)*(y 0)/2 + (a 0)*(c 0)^2*(w 2)*(y 1) - (a 0)*(c 0)^2*(w 2)/2 - (a 0)*(c 1)^2*(w
    0)*(y 2)/2 - (a 0)*(c 1)^2*(w 1)*(y 2)/2 + (a 0)*(c 1)^2*(w 2)*(y 0)/2 + (a 0)*(c 1)^2*(w
    2)*(y 1)/2 - (a 0)*(c 1)^2*(w 2)/2 - (a 0)*(c 2)^2*(w 0)*(y 2)/2 - (a 0)*(c 2)^2*(w 1)*(y 2)/2
    + (a 0)*(c 2)^2*(w 2)*(y 0)/2 + (a 0)*(c 2)^2*(w 2)*(y 1)/2 - (a 0)*(c 2)^2*(w 2)/2 + (a 0)*(w
    0)*(y 1)/2 + (a 0)*(w 0)*(y 2)/2 - (a 0)*(w 1)*(y 0)/2 + (a 0)*(w 1)/2 - (a 0)*(w 2)*(y 0)/2 +
    (a 0)*(w 2)/2 + (a 1)^2*(c 0)*(w 0)*(y 1)/2 - (a 1)^2*(c 0)*(w 1)*(y 0)/2 - (a 1)^2*(c 0)*(w
    1)*(y 2)/2 + (a 1)^2*(c 0)*(w 1)/2 + (a 1)^2*(c 0)*(w 2)*(y 1)/2 + (a 1)^2*(c 1)*(c 2)*(w
    0)*(y 2)/2 - (a 1)^2*(c 1)*(c 2)*(w 0)/2 - (a 1)^2*(c 1)*(c 2)*(w 2)*(y 0)/2 + (a 1)^2*(c
    1)*(c 2)*(w 2)/2 - (a 1)*(a 2)*(c 1)^2*(w 0)*(y 2)/2 + (a 1)*(a 2)*(c 1)^2*(w 0)/2 + (a 1)*(a
    2)*(c 1)^2*(w 2)*(y 0)/2 - (a 1)*(a 2)*(c 1)^2*(w 2)/2 + (a 1)*(a 2)*(c 2)^2*(w 0)*(y 2)/2 -
    (a 1)*(a 2)*(c 2)^2*(w 0)/2 - (a 1)*(a 2)*(c 2)^2*(w 2)*(y 0)/2 + (a 1)*(a 2)*(c 2)^2*(w 2)/2
    + (a 1)*(c 0)*(c 1)*(w 0)*(y 1)/2 - (a 1)*(c 0)*(c 1)*(w 1)*(y 0)/2 - (a 1)*(c 0)*(c 1)*(w
    1)*(y 2)/2 + (a 1)*(c 0)*(c 1)*(w 1)/2 + (a 1)*(c 0)*(c 1)*(w 2)*(y 1)/2 - (a 1)*(c 2)*(w
    0)*(y 2)/2 + (a 1)*(c 2)*(w 0)/2 + (a 1)*(c 2)*(w 2)*(y 0)/2 - (a 1)*(c 2)*(w 2)/2 + (a
    2)^2*(c 0)*(w 0)*(y 1)/2 - (a 2)^2*(c 0)*(w 1)*(y 0)/2 - (a 2)^2*(c 0)*(w 1)*(y 2)/2 + (a
    2)^2*(c 0)*(w 1)/2 + (a 2)^2*(c 0)*(w 2)*(y 1)/2 - (a 2)^2*(c 1)*(c 2)*(w 0)*(y 2)/2 + (a
    2)^2*(c 1)*(c 2)*(w 0)/2 + (a 2)^2*(c 1)*(c 2)*(w 2)*(y 0)/2 - (a 2)^2*(c 1)*(c 2)*(w 2)/2 +
    (a 2)*(c 0)*(c 2)*(w 0)*(y 1)/2 - (a 2)*(c 0)*(c 2)*(w 1)*(y 0)/2 - (a 2)*(c 0)*(c 2)*(w 1)*(y
    2)/2 + (a 2)*(c 0)*(c 2)*(w 1)/2 + (a 2)*(c 0)*(c 2)*(w 2)*(y 1)/2 + (a 2)*(c 1)*(w 0)*(y 2)/2
    - (a 2)*(c 1)*(w 0)/2 - (a 2)*(c 1)*(w 2)*(y 0)/2 + (a 2)*(c 1)*(w 2)/2 - (c 0)*(w 0)*(y 1) +
    (c 0)*(w 1)*(y 0) + (c 0)*(w 1)*(y 2) - (c 0)*(w 1) - (c 0)*(w 2)*(y 1)) * hb + ((a 0)*(a
    1)*(b 0)*(b 2)*(w 0)*(y 1)/2 - (a 0)*(a 1)*(b 0)*(b 2)*(w 0)/2 - (a 0)*(a 1)*(b 0)*(b 2)*(w
    1)*(y 0)/2 + (a 0)*(a 1)*(b 0)*(b 2)*(w 1)/2 + (a 0)*(a 1)*(b 1)*(w 0)*(y 2)/2 + (a 0)*(a
    1)*(b 1)*(w 1)*(y 2)/2 - (a 0)*(a 1)*(b 1)*(w 2)*(y 0)/2 - (a 0)*(a 1)*(b 1)*(w 2)*(y 1)/2 +
    (a 0)*(a 1)*(b 1)*(w 2)/2 - (a 0)*(a 2)*(b 0)*(b 1)*(w 0)*(y 1)/2 + (a 0)*(a 2)*(b 0)*(b 1)*(w
    0)/2 + (a 0)*(a 2)*(b 0)*(b 1)*(w 1)*(y 0)/2 - (a 0)*(a 2)*(b 0)*(b 1)*(w 1)/2 + (a 0)*(a
    2)*(b 2)*(w 0)*(y 2)/2 + (a 0)*(a 2)*(b 2)*(w 1)*(y 2)/2 - (a 0)*(a 2)*(b 2)*(w 2)*(y 0)/2 -
    (a 0)*(a 2)*(b 2)*(w 2)*(y 1)/2 + (a 0)*(a 2)*(b 2)*(w 2)/2 + (a 0)*(b 1)^2*(w 0)*(y 2)/2 + (a
    0)*(b 1)^2*(w 1)*(y 2)/2 - (a 0)*(b 1)^2*(w 2)*(y 0)/2 - (a 0)*(b 1)^2*(w 2)*(y 1)/2 + (a
    0)*(b 1)^2*(w 2)/2 + (a 0)*(b 2)^2*(w 0)*(y 2)/2 + (a 0)*(b 2)^2*(w 1)*(y 2)/2 - (a 0)*(b
    2)^2*(w 2)*(y 0)/2 - (a 0)*(b 2)^2*(w 2)*(y 1)/2 + (a 0)*(b 2)^2*(w 2)/2 - (a 0)*(w 0)*(y 2) -
    (a 0)*(w 1)*(y 2) + (a 0)*(w 2)*(y 0) + (a 0)*(w 2)*(y 1) - (a 0)*(w 2) - (a 1)^2*(b 0)*(w
    0)*(y 2)/2 - (a 1)^2*(b 0)*(w 1)*(y 2)/2 + (a 1)^2*(b 0)*(w 2)*(y 0)/2 + (a 1)^2*(b 0)*(w
    2)*(y 1)/2 - (a 1)^2*(b 0)*(w 2)/2 + (a 1)^2*(b 1)*(b 2)*(w 0)*(y 1)/2 - (a 1)^2*(b 1)*(b
    2)*(w 0)/2 - (a 1)^2*(b 1)*(b 2)*(w 1)*(y 0)/2 + (a 1)^2*(b 1)*(b 2)*(w 1)/2 - (a 1)*(a 2)*(b
    1)^2*(w 0)*(y 1)/2 + (a 1)*(a 2)*(b 1)^2*(w 0)/2 + (a 1)*(a 2)*(b 1)^2*(w 1)*(y 0)/2 - (a
    1)*(a 2)*(b 1)^2*(w 1)/2 + (a 1)*(a 2)*(b 2)^2*(w 0)*(y 1)/2 - (a 1)*(a 2)*(b 2)^2*(w 0)/2 -
    (a 1)*(a 2)*(b 2)^2*(w 1)*(y 0)/2 + (a 1)*(a 2)*(b 2)^2*(w 1)/2 - (a 1)*(b 0)*(b 1)*(w 0)*(y
    2)/2 - (a 1)*(b 0)*(b 1)*(w 1)*(y 2)/2 + (a 1)*(b 0)*(b 1)*(w 2)*(y 0)/2 + (a 1)*(b 0)*(b
    1)*(w 2)*(y 1)/2 - (a 1)*(b 0)*(b 1)*(w 2)/2 - (a 1)*(b 2)*(w 0)*(y 1)/2 + (a 1)*(b 2)*(w 0)/2
    + (a 1)*(b 2)*(w 1)*(y 0)/2 - (a 1)*(b 2)*(w 1)/2 - (a 2)^2*(b 0)*(w 0)*(y 2)/2 - (a 2)^2*(b
    0)*(w 1)*(y 2)/2 + (a 2)^2*(b 0)*(w 2)*(y 0)/2 + (a 2)^2*(b 0)*(w 2)*(y 1)/2 - (a 2)^2*(b
    0)*(w 2)/2 - (a 2)^2*(b 1)*(b 2)*(w 0)*(y 1)/2 + (a 2)^2*(b 1)*(b 2)*(w 0)/2 + (a 2)^2*(b
    1)*(b 2)*(w 1)*(y 0)/2 - (a 2)^2*(b 1)*(b 2)*(w 1)/2 - (a 2)*(b 0)*(b 2)*(w 0)*(y 2)/2 - (a
    2)*(b 0)*(b 2)*(w 1)*(y 2)/2 + (a 2)*(b 0)*(b 2)*(w 2)*(y 0)/2 + (a 2)*(b 0)*(b 2)*(w 2)*(y
    1)/2 - (a 2)*(b 0)*(b 2)*(w 2)/2 + (a 2)*(b 1)*(w 0)*(y 1)/2 - (a 2)*(b 1)*(w 0)/2 - (a 2)*(b
    1)*(w 1)*(y 0)/2 + (a 2)*(b 1)*(w 1)/2 + (b 0)*(w 0)*(y 2) + (b 0)*(w 1)*(y 2) - (b 0)*(w
    2)*(y 0) - (b 0)*(w 2)*(y 1) + (b 0)*(w 2)) * hc

include ha hb hc in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
/-- Coordinate `1` of `N(y) × L w = D(y) L(y × w) − ⟨ℓ, y × w⟩ N(y)` for `y ∈ S²`, `w ⊥ y`. -/
theorem p1m_cross_one {y w : E3} (hy : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1)
    (hw : y 0 * w 0 + y 1 * w 1 + y 2 * w 2 = 0) :
    crossL (p1MNum a b c y) (p1MNumL a b c w) 1 =
      p1MDen a b c y * p1MNumL a b c (crossL y w) 1 -
        p1MDenL a b c (crossL y w) * p1MNum a b c y 1 := by
  simp only [p1m_crossL_zero, p1m_crossL_one, p1m_crossL_two, p1MNum_apply, p1MNumL_apply,
      p1MDen, p1MDenL, p1MNn_apply, p1MDd, p1MC2, p1MIDen, p1MINum_zero, p1MINum_one, p1MINum_two,
      inner_E3]
  linear_combination ((a 0)^2*(b 0)*(b 1)*(c 0)*(y 1)/2 + (a 0)^2*(b 0)*(b 1)*(c 0)*(y 2)/2 + (a
    0)^2*(b 0)*(b 1)*(c 1)*(c 2)*(y 0)/2 - (a 0)^2*(b 0)*(b 1)*(c 1)*(c 2)*(y 1)/2 - (a 0)^2*(b
    0)*(b 2)*(c 1)^2*(y 0)/2 + (a 0)^2*(b 0)*(b 2)*(c 1)^2*(y 1)/2 + (a 0)^2*(b 0)*(b 2)*(y 0)/2 -
    (a 0)^2*(b 0)*(b 2)*(y 1)/2 - (a 0)^2*(b 0)*(c 0)*(c 1)*(y 1)/2 - (a 0)^2*(b 0)*(c 0)*(c 1)*(y
    2)/2 - (a 0)^2*(b 0)*(c 2)*(y 0)/2 + (a 0)^2*(b 0)*(c 2)*(y 1)/2 - (a 0)^2*(b 1)^2*(c 0)*(c
    2)*(y 0)/2 + (a 0)^2*(b 1)^2*(c 0)*(c 2)*(y 2)/2 + (a 0)^2*(b 1)*(b 2)*(c 0)*(c 1)*(y 0)/2 -
    (a 0)^2*(b 1)*(b 2)*(c 0)*(c 1)*(y 2)/2 - (a 0)^2*(b 2)*(c 0)*(y 0)/2 + (a 0)^2*(b 2)*(c 0)*(y
    2)/2 + (a 0)^2*(c 0)*(c 2)*(y 0)/2 - (a 0)^2*(c 0)*(c 2)*(y 2)/2 - (a 0)*(a 1)*(b 0)^2*(c
    0)*(y 0)/2 - (a 0)*(a 1)*(b 0)^2*(c 0)*(y 2)/2 - (a 0)*(a 1)*(b 0)^2*(c 1)*(c 2)*(y 0)/2 + (a
    0)*(a 1)*(b 0)^2*(c 1)*(c 2)*(y 1)/2 + (a 0)*(a 1)*(b 0)*(b 1)*(c 0)*(c 2)*(y 0)/2 + (a 0)*(a
    1)*(b 0)*(b 1)*(c 0)*(c 2)*(y 1)/2 - (a 0)*(a 1)*(b 0)*(b 1)*(c 0)*(c 2)*(y 2) - (a 0)*(a
    1)*(b 0)*(b 1)*(c 1)*(y 0)/2 + (a 0)*(a 1)*(b 0)*(b 1)*(c 1)*(y 1)/2 + (a 0)*(a 1)*(b 0)*(b
    2)*(c 0)*(c 1)*(y 0)/2 - (a 0)*(a 1)*(b 0)*(b 2)*(c 0)*(c 1)*(y 1) + (a 0)*(a 1)*(b 0)*(b
    2)*(c 0)*(c 1)*(y 2)/2 - (a 0)*(a 1)*(b 0)*(b 2)*(c 2)*(y 0)/2 - (a 0)*(a 1)*(b 0)*(b 2)*(c
    2)*(y 2)/2 + (a 0)*(a 1)*(b 0)*(c 0)^2*(y 0)/2 + (a 0)*(a 1)*(b 0)*(c 0)^2*(y 1)/2 - (a 0)*(a
    1)*(b 0)*(c 1)^2*(y 1)/2 - (a 0)*(a 1)*(b 0)*(c 1)^2*(y 2)/2 + (a 0)*(a 1)*(b 0)*(y 0)/2 + (a
    0)*(a 1)*(b 0)*(y 2)/2 + (a 0)*(a 1)*(b 1)^2*(c 0)*(y 1)/2 + (a 0)*(a 1)*(b 1)^2*(c 0)*(y 2)/2
    - (a 0)*(a 1)*(b 1)*(b 2)*(c 0)^2*(y 0)/2 + (a 0)*(a 1)*(b 1)*(b 2)*(c 0)^2*(y 2)/2 + (a 0)*(a
    1)*(b 1)*(b 2)*(c 2)^2*(y 1)/2 - (a 0)*(a 1)*(b 1)*(b 2)*(c 2)^2*(y 2)/2 + (a 0)*(a 1)*(b
    1)*(b 2)*(y 0)/2 - (a 0)*(a 1)*(b 1)*(b 2)*(y 1)/2 + (a 0)*(a 1)*(b 1)*(c 0)*(c 1)*(y 0)/2 -
    (a 0)*(a 1)*(b 1)*(c 0)*(c 1)*(y 2)/2 - (a 0)*(a 1)*(b 1)*(c 2)*(y 0)/2 + (a 0)*(a 1)*(b 1)*(c
    2)*(y 2)/2 - (a 0)*(a 1)*(b 2)^2*(c 1)*(c 2)*(y 1)/2 + (a 0)*(a 1)*(b 2)^2*(c 1)*(c 2)*(y 2)/2
    + (a 0)*(a 1)*(b 2)*(c 0)*(c 2)*(y 0)/2 + (a 0)*(a 1)*(b 2)*(c 0)*(c 2)*(y 1)/2 - (a 0)*(a
    1)*(b 2)*(c 1)*(y 0)/2 + (a 0)*(a 1)*(b 2)*(c 1)*(y 1)/2 - (a 0)*(a 1)*(c 0)*(y 0)/2 - (a
    0)*(a 1)*(c 0)*(y 1)/2 + (a 0)*(a 1)*(c 1)*(c 2)*(y 0)/2 - (a 0)*(a 1)*(c 1)*(c 2)*(y 2)/2 +
    (a 0)*(a 2)*(b 0)^2*(c 1)^2*(y 0)/2 - (a 0)*(a 2)*(b 0)^2*(c 1)^2*(y 1)/2 - (a 0)*(a 2)*(b
    0)^2*(y 0)/2 + (a 0)*(a 2)*(b 0)^2*(y 1)/2 - (a 0)*(a 2)*(b 0)*(b 1)*(c 0)*(c 1)*(y 0) + (a
    0)*(a 2)*(b 0)*(b 1)*(c 0)*(c 1)*(y 1)/2 + (a 0)*(a 2)*(b 0)*(b 1)*(c 0)*(c 1)*(y 2)/2 + (a
    0)*(a 2)*(b 0)*(b 1)*(c 2)*(y 1)/2 + (a 0)*(a 2)*(b 0)*(b 1)*(c 2)*(y 2)/2 + (a 0)*(a 2)*(b
    0)*(c 0)*(y 0) - (a 0)*(a 2)*(b 0)*(c 0)*(y 1)/2 - (a 0)*(a 2)*(b 0)*(c 0)*(y 2)/2 - (a 0)*(a
    2)*(b 0)*(c 1)*(c 2)*(y 1)/2 - (a 0)*(a 2)*(b 0)*(c 1)*(c 2)*(y 2)/2 + (a 0)*(a 2)*(b 1)^2*(c
    0)^2*(y 0)/2 - (a 0)*(a 2)*(b 1)^2*(c 0)^2*(y 2)/2 - (a 0)*(a 2)*(b 1)^2*(c 2)^2*(y 0)/2 + (a
    0)*(a 2)*(b 1)^2*(c 2)^2*(y 2)/2 + (a 0)*(a 2)*(b 1)*(b 2)*(c 0)*(y 1)/2 + (a 0)*(a 2)*(b
    1)*(b 2)*(c 0)*(y 2)/2 + (a 0)*(a 2)*(b 1)*(b 2)*(c 1)*(c 2)*(y 0) - (a 0)*(a 2)*(b 1)*(b
    2)*(c 1)*(c 2)*(y 1)/2 - (a 0)*(a 2)*(b 1)*(b 2)*(c 1)*(c 2)*(y 2)/2 - (a 0)*(a 2)*(b 2)^2*(c
    1)^2*(y 0)/2 + (a 0)*(a 2)*(b 2)^2*(c 1)^2*(y 1)/2 + (a 0)*(a 2)*(b 2)^2*(y 0)/2 - (a 0)*(a
    2)*(b 2)^2*(y 1)/2 - (a 0)*(a 2)*(b 2)*(c 0)*(c 1)*(y 1)/2 - (a 0)*(a 2)*(b 2)*(c 0)*(c 1)*(y
    2)/2 - (a 0)*(a 2)*(b 2)*(c 2)*(y 0) + (a 0)*(a 2)*(b 2)*(c 2)*(y 1)/2 + (a 0)*(a 2)*(b 2)*(c
    2)*(y 2)/2 - (a 0)*(a 2)*(c 0)^2*(y 0)/2 + (a 0)*(a 2)*(c 0)^2*(y 2)/2 + (a 0)*(a 2)*(c
    2)^2*(y 0)/2 - (a 0)*(a 2)*(c 2)^2*(y 2)/2 + (a 0)*(b 0)^2*(c 0)*(c 1)*(y 0)/2 + (a 0)*(b
    0)^2*(c 0)*(c 1)*(y 2)/2 + (a 0)*(b 0)^2*(c 2)*(y 0)/2 - (a 0)*(b 0)^2*(c 2)*(y 1)/2 - (a
    0)*(b 0)*(b 1)*(c 0)^2*(y 0)/2 - (a 0)*(b 0)*(b 1)*(c 0)^2*(y 1)/2 + (a 0)*(b 0)*(b 1)*(c
    1)^2*(y 0)/2 + (a 0)*(b 0)*(b 1)*(c 1)^2*(y 2)/2 - (a 0)*(b 0)*(b 1)*(y 1)/2 - (a 0)*(b 0)*(b
    1)*(y 2)/2 - (a 0)*(b 0)*(b 2)*(c 0)*(y 0)/2 + (a 0)*(b 0)*(b 2)*(c 0)*(y 1) - (a 0)*(b 0)*(b
    2)*(c 0)*(y 2)/2 + (a 0)*(b 0)*(b 2)*(c 1)*(c 2)*(y 0)/2 + (a 0)*(b 0)*(b 2)*(c 1)*(c 2)*(y
    2)/2 - (a 0)*(b 0)*(c 0)*(c 2)*(y 0)/2 - (a 0)*(b 0)*(c 0)*(c 2)*(y 1)/2 + (a 0)*(b 0)*(c
    0)*(c 2)*(y 2) - (a 0)*(b 0)*(c 1)*(y 0)/2 + (a 0)*(b 0)*(c 1)*(y 1)/2 - (a 0)*(b 1)^2*(c
    0)*(c 1)*(y 0)/2 - (a 0)*(b 1)^2*(c 0)*(c 1)*(y 1)/2 + (a 0)*(b 1)^2*(c 2)*(y 0)/2 - (a 0)*(b
    1)^2*(c 2)*(y 2)/2 - (a 0)*(b 1)*(b 2)*(c 0)*(c 2)*(y 0)/2 - (a 0)*(b 1)*(b 2)*(c 0)*(c 2)*(y
    1)/2 - (a 0)*(b 1)*(b 2)*(c 1)*(y 0)/2 + (a 0)*(b 1)*(b 2)*(c 1)*(y 1)/2 + (a 0)*(b 1)*(c
    0)*(y 0)/2 - (a 0)*(b 1)*(c 0)*(y 2)/2 - (a 0)*(b 1)*(c 1)*(c 2)*(y 0)/2 + (a 0)*(b 1)*(c
    1)*(c 2)*(y 2)/2 + (a 0)*(b 2)^2*(c 2)*(y 1)/2 - (a 0)*(b 2)^2*(c 2)*(y 2)/2 + (a 0)*(b 2)*(c
    0)^2*(y 0)/2 - (a 0)*(b 2)*(c 0)^2*(y 2)/2 + (a 0)*(b 2)*(c 1)^2*(y 0)/2 - (a 0)*(b 2)*(c
    1)^2*(y 1)/2 - (a 0)*(b 2)*(c 2)^2*(y 1)/2 + (a 0)*(b 2)*(c 2)^2*(y 2)/2 + (a 0)*(c 0)*(c
    1)*(y 1)/2 + (a 0)*(c 0)*(c 1)*(y 2)/2 - (a 1)^2*(b 0)^2*(c 0)*(c 2)*(y 1)/2 + (a 1)^2*(b
    0)^2*(c 0)*(c 2)*(y 2)/2 - (a 1)^2*(b 0)*(b 1)*(c 0)*(y 0)/2 - (a 1)^2*(b 0)*(b 1)*(c 0)*(y
    2)/2 + (a 1)^2*(b 0)*(b 2)*(c 0)^2*(y 1)/2 - (a 1)^2*(b 0)*(b 2)*(c 0)^2*(y 2)/2 - (a 1)^2*(b
    0)*(b 2)*(c 2)^2*(y 1)/2 + (a 1)^2*(b 0)*(b 2)*(c 2)^2*(y 2)/2 + (a 1)^2*(b 0)*(c 0)*(c 1)*(y
    0)/2 + (a 1)^2*(b 0)*(c 0)*(c 1)*(y 1)/2 + (a 1)^2*(b 0)*(c 2)*(y 1)/2 - (a 1)^2*(b 0)*(c
    2)*(y 2)/2 - (a 1)^2*(b 1)^2*(c 1)*(y 0)/2 + (a 1)^2*(b 1)^2*(c 1)*(y 1)/2 - (a 1)^2*(b 1)*(b
    2)*(c 2)*(y 0)/2 - (a 1)^2*(b 1)*(b 2)*(c 2)*(y 2)/2 + (a 1)^2*(b 1)*(c 1)^2*(y 0)/2 - (a
    1)^2*(b 1)*(c 1)^2*(y 2)/2 + (a 1)^2*(b 1)*(y 0)/2 + (a 1)^2*(b 1)*(y 2)/2 + (a 1)^2*(b
    2)^2*(c 0)*(c 2)*(y 1)/2 - (a 1)^2*(b 2)^2*(c 0)*(c 2)*(y 2)/2 - (a 1)^2*(b 2)*(c 0)*(y 1)/2 +
    (a 1)^2*(b 2)*(c 0)*(y 2)/2 + (a 1)^2*(b 2)*(c 1)*(c 2)*(y 0)/2 + (a 1)^2*(b 2)*(c 1)*(c 2)*(y
    1)/2 - (a 1)^2*(c 1)*(y 0)/2 - (a 1)^2*(c 1)*(y 1)/2 + (a 1)*(a 2)*(b 0)^2*(c 0)*(c 1)*(y 1)/2
    - (a 1)*(a 2)*(b 0)^2*(c 0)*(c 1)*(y 2)/2 - (a 1)*(a 2)*(b 0)*(b 1)*(c 0)^2*(y 1)/2 + (a 1)*(a
    2)*(b 0)*(b 1)*(c 0)^2*(y 2)/2 + (a 1)*(a 2)*(b 0)*(b 1)*(c 2)^2*(y 0)/2 - (a 1)*(a 2)*(b
    0)*(b 1)*(c 2)^2*(y 2)/2 - (a 1)*(a 2)*(b 0)*(b 1)*(y 0)/2 + (a 1)*(a 2)*(b 0)*(b 1)*(y 1)/2 -
    (a 1)*(a 2)*(b 0)*(b 2)*(c 0)*(y 0)/2 - (a 1)*(a 2)*(b 0)*(b 2)*(c 0)*(y 2)/2 - (a 1)*(a 2)*(b
    0)*(b 2)*(c 1)*(c 2)*(y 0)/2 + (a 1)*(a 2)*(b 0)*(b 2)*(c 1)*(c 2)*(y 1) - (a 1)*(a 2)*(b
    0)*(b 2)*(c 1)*(c 2)*(y 2)/2 + (a 1)*(a 2)*(b 0)*(c 0)*(c 2)*(y 0)/2 + (a 1)*(a 2)*(b 0)*(c
    0)*(c 2)*(y 1)/2 + (a 1)*(a 2)*(b 0)*(c 1)*(y 0)/2 - (a 1)*(a 2)*(b 0)*(c 1)*(y 1)/2 + (a
    1)*(a 2)*(b 1)^2*(c 2)*(y 1)/2 + (a 1)*(a 2)*(b 1)^2*(c 2)*(y 2)/2 - (a 1)*(a 2)*(b 1)*(b
    2)*(c 0)*(c 2)*(y 0)/2 - (a 1)*(a 2)*(b 1)*(b 2)*(c 0)*(c 2)*(y 1)/2 + (a 1)*(a 2)*(b 1)*(b
    2)*(c 0)*(c 2)*(y 2) - (a 1)*(a 2)*(b 1)*(b 2)*(c 1)*(y 0)/2 + (a 1)*(a 2)*(b 1)*(b 2)*(c
    1)*(y 1)/2 + (a 1)*(a 2)*(b 1)*(c 0)*(y 0)/2 - (a 1)*(a 2)*(b 1)*(c 0)*(y 2)/2 + (a 1)*(a
    2)*(b 1)*(c 1)*(c 2)*(y 0)/2 - (a 1)*(a 2)*(b 1)*(c 1)*(c 2)*(y 2)/2 + (a 1)*(a 2)*(b 2)^2*(c
    0)*(c 1)*(y 0)/2 - (a 1)*(a 2)*(b 2)^2*(c 0)*(c 1)*(y 1)/2 - (a 1)*(a 2)*(b 2)^2*(c 2)*(y 0)/2
    - (a 1)*(a 2)*(b 2)^2*(c 2)*(y 2)/2 - (a 1)*(a 2)*(b 2)*(c 1)^2*(y 1)/2 - (a 1)*(a 2)*(b 2)*(c
    1)^2*(y 2)/2 + (a 1)*(a 2)*(b 2)*(c 2)^2*(y 0)/2 + (a 1)*(a 2)*(b 2)*(c 2)^2*(y 1)/2 + (a
    1)*(a 2)*(b 2)*(y 0)/2 + (a 1)*(a 2)*(b 2)*(y 2)/2 - (a 1)*(a 2)*(c 0)*(c 1)*(y 0)/2 + (a
    1)*(a 2)*(c 0)*(c 1)*(y 2)/2 - (a 1)*(a 2)*(c 2)*(y 0)/2 - (a 1)*(a 2)*(c 2)*(y 1)/2 - (a
    1)*(b 0)*(b 1)*(c 0)*(c 1)*(y 1)/2 + (a 1)*(b 0)*(b 1)*(c 0)*(c 1)*(y 2)/2 - (a 1)*(b 0)*(b
    1)*(c 2)*(y 1)/2 + (a 1)*(b 0)*(b 1)*(c 2)*(y 2)/2 - (a 1)*(b 0)*(c 0)*(y 1)/2 + (a 1)*(b
    0)*(c 0)*(y 2)/2 - (a 1)*(b 0)*(c 1)*(c 2)*(y 1)/2 + (a 1)*(b 0)*(c 1)*(c 2)*(y 2)/2 - (a
    1)*(b 1)^2*(c 1)^2*(y 1)/2 + (a 1)*(b 1)^2*(c 1)^2*(y 2)/2 - (a 1)*(b 1)^2*(y 1)/2 - (a 1)*(b
    1)^2*(y 2)/2 + (a 1)*(b 1)*(b 2)*(c 0)*(y 1)/2 - (a 1)*(b 1)*(b 2)*(c 0)*(y 2)/2 - (a 1)*(b
    1)*(b 2)*(c 1)*(c 2)*(y 1)/2 + (a 1)*(b 1)*(b 2)*(c 1)*(c 2)*(y 2)/2 + (a 1)*(b 2)*(c 0)*(c
    1)*(y 1)/2 - (a 1)*(b 2)*(c 0)*(c 1)*(y 2)/2 - (a 1)*(b 2)*(c 2)*(y 1)/2 + (a 1)*(b 2)*(c
    2)*(y 2)/2 + (a 1)*(c 1)^2*(y 1)/2 + (a 1)*(c 1)^2*(y 2)/2 + (a 1)*(y 1)/2 - (a 1)*(y 2)/2 -
    (a 2)^2*(b 0)*(b 1)*(c 1)*(c 2)*(y 0)/2 + (a 2)^2*(b 0)*(b 1)*(c 1)*(c 2)*(y 2)/2 + (a 2)^2*(b
    0)*(b 2)*(c 1)^2*(y 0)/2 - (a 2)^2*(b 0)*(b 2)*(c 1)^2*(y 1)/2 - (a 2)^2*(b 0)*(b 2)*(y 0)/2 +
    (a 2)^2*(b 0)*(b 2)*(y 1)/2 + (a 2)^2*(b 0)*(c 2)*(y 0)/2 - (a 2)^2*(b 0)*(c 2)*(y 2)/2 + (a
    2)^2*(b 1)^2*(c 0)*(c 2)*(y 0)/2 - (a 2)^2*(b 1)^2*(c 0)*(c 2)*(y 2)/2 - (a 2)^2*(b 1)*(b
    2)*(c 0)*(c 1)*(y 0)/2 + (a 2)^2*(b 1)*(b 2)*(c 0)*(c 1)*(y 1)/2 + (a 2)^2*(b 1)*(b 2)*(c
    2)*(y 1)/2 + (a 2)^2*(b 1)*(b 2)*(c 2)*(y 2)/2 + (a 2)^2*(b 2)*(c 0)*(y 0)/2 - (a 2)^2*(b
    2)*(c 0)*(y 1)/2 - (a 2)^2*(b 2)*(c 1)*(c 2)*(y 1)/2 - (a 2)^2*(b 2)*(c 1)*(c 2)*(y 2)/2 - (a
    2)^2*(c 0)*(c 2)*(y 0)/2 + (a 2)^2*(c 0)*(c 2)*(y 2)/2 - (a 2)*(b 0)^2*(c 0)*(y 1)/2 + (a
    2)*(b 0)^2*(c 0)*(y 2)/2 - (a 2)*(b 0)*(b 1)*(c 0)*(c 2)*(y 0)/2 - (a 2)*(b 0)*(b 1)*(c 0)*(c
    2)*(y 1)/2 + (a 2)*(b 0)*(b 1)*(c 1)*(y 0)/2 - (a 2)*(b 0)*(b 1)*(c 1)*(y 1)/2 + (a 2)*(b
    0)*(b 2)*(c 0)*(c 1)*(y 0)/2 + (a 2)*(b 0)*(b 2)*(c 0)*(c 1)*(y 2)/2 + (a 2)*(b 0)*(b 2)*(c
    2)*(y 0)/2 - (a 2)*(b 0)*(b 2)*(c 2)*(y 1) + (a 2)*(b 0)*(b 2)*(c 2)*(y 2)/2 + (a 2)*(b 0)*(c
    0)^2*(y 1)/2 - (a 2)*(b 0)*(c 0)^2*(y 2)/2 - (a 2)*(b 0)*(c 1)^2*(y 0)/2 + (a 2)*(b 0)*(c
    1)^2*(y 1)/2 - (a 2)*(b 0)*(c 2)^2*(y 0)/2 + (a 2)*(b 0)*(c 2)^2*(y 2)/2 - (a 2)*(b 1)^2*(c
    0)*(y 0)/2 + (a 2)*(b 1)^2*(c 0)*(y 2)/2 - (a 2)*(b 1)^2*(c 1)*(c 2)*(y 0)/2 - (a 2)*(b
    1)^2*(c 1)*(c 2)*(y 1)/2 + (a 2)*(b 1)*(b 2)*(c 1)^2*(y 0)/2 + (a 2)*(b 1)*(b 2)*(c 1)^2*(y
    2)/2 - (a 2)*(b 1)*(b 2)*(c 2)^2*(y 0)/2 - (a 2)*(b 1)*(b 2)*(c 2)^2*(y 1)/2 - (a 2)*(b 1)*(b
    2)*(y 1)/2 - (a 2)*(b 1)*(b 2)*(y 2)/2 + (a 2)*(b 1)*(c 0)*(c 1)*(y 0)/2 - (a 2)*(b 1)*(c
    0)*(c 1)*(y 2)/2 + (a 2)*(b 1)*(c 2)*(y 0)/2 - (a 2)*(b 1)*(c 2)*(y 2)/2 - (a 2)*(b 2)^2*(c
    0)*(y 0)/2 + (a 2)*(b 2)^2*(c 0)*(y 1)/2 + (a 2)*(b 2)^2*(c 1)*(c 2)*(y 0)/2 + (a 2)*(b
    2)^2*(c 1)*(c 2)*(y 2)/2 + (a 2)*(b 2)*(c 0)*(c 2)*(y 0)/2 + (a 2)*(b 2)*(c 0)*(c 2)*(y 1)/2 -
    (a 2)*(b 2)*(c 0)*(c 2)*(y 2) - (a 2)*(b 2)*(c 1)*(y 0)/2 + (a 2)*(b 2)*(c 1)*(y 1)/2 + (a
    2)*(c 1)*(c 2)*(y 1)/2 + (a 2)*(c 1)*(c 2)*(y 2)/2 + (b 0)^2*(c 0)*(c 2)*(y 1)/2 - (b 0)^2*(c
    0)*(c 2)*(y 2)/2 + (b 0)*(b 1)*(c 0)*(y 0)/2 + (b 0)*(b 1)*(c 0)*(y 1)/2 + (b 0)*(b 1)*(c
    1)*(c 2)*(y 1)/2 - (b 0)*(b 1)*(c 1)*(c 2)*(y 2)/2 - (b 0)*(b 2)*(c 0)^2*(y 1)/2 + (b 0)*(b
    2)*(c 0)^2*(y 2)/2 + (b 0)*(b 2)*(c 2)^2*(y 1)/2 - (b 0)*(b 2)*(c 2)^2*(y 2)/2 - (b 0)*(c
    0)*(c 1)*(y 0)/2 - (b 0)*(c 0)*(c 1)*(y 2)/2 + (b 1)^2*(c 1)*(y 0)/2 + (b 1)^2*(c 1)*(y 1)/2 -
    (b 1)*(b 2)*(c 0)*(c 1)*(y 1)/2 + (b 1)*(b 2)*(c 0)*(c 1)*(y 2)/2 + (b 1)*(b 2)*(c 2)*(y 0)/2
    + (b 1)*(b 2)*(c 2)*(y 1)/2 - (b 1)*(c 1)^2*(y 0)/2 - (b 1)*(c 1)^2*(y 2)/2 - (b 1)*(y 0)/2 +
    (b 1)*(y 2)/2 - (b 2)^2*(c 0)*(c 2)*(y 1)/2 + (b 2)^2*(c 0)*(c 2)*(y 2)/2 - (b 2)*(c 1)*(c
    2)*(y 0)/2 - (b 2)*(c 1)*(c 2)*(y 2)/2 + (c 1)*(y 0)/2 - (c 1)*(y 1)/2) * hw + (-(a 0)^2*(b
    0)*(b 1)*(c 0)*(w 1)/2 - (a 0)^2*(b 0)*(b 1)*(c 0)*(w 2)/2 - (a 0)^2*(b 0)*(b 1)*(c 1)*(c
    2)*(w 0)/2 + (a 0)^2*(b 0)*(b 1)*(c 1)*(c 2)*(w 1)/2 + (a 0)^2*(b 0)*(b 2)*(c 1)^2*(w 0)/2 -
    (a 0)^2*(b 0)*(b 2)*(c 1)^2*(w 1)/2 - (a 0)^2*(b 0)*(b 2)*(w 0)/2 + (a 0)^2*(b 0)*(b 2)*(w
    1)/2 + (a 0)^2*(b 0)*(c 0)*(c 1)*(w 1)/2 + (a 0)^2*(b 0)*(c 0)*(c 1)*(w 2)/2 + (a 0)^2*(b
    0)*(c 2)*(w 0)/2 - (a 0)^2*(b 0)*(c 2)*(w 1)/2 + (a 0)^2*(b 1)^2*(c 0)*(c 2)*(w 0)/2 - (a
    0)^2*(b 1)^2*(c 0)*(c 2)*(w 2)/2 - (a 0)^2*(b 1)*(b 2)*(c 0)*(c 1)*(w 0)/2 + (a 0)^2*(b 1)*(b
    2)*(c 0)*(c 1)*(w 2)/2 + (a 0)^2*(b 2)*(c 0)*(w 0)/2 - (a 0)^2*(b 2)*(c 0)*(w 2)/2 - (a
    0)^2*(c 0)*(c 2)*(w 0)/2 + (a 0)^2*(c 0)*(c 2)*(w 2)/2 + (a 0)*(a 1)*(b 0)^2*(c 0)*(w 0)/2 +
    (a 0)*(a 1)*(b 0)^2*(c 0)*(w 2)/2 + (a 0)*(a 1)*(b 0)^2*(c 1)*(c 2)*(w 0)/2 - (a 0)*(a 1)*(b
    0)^2*(c 1)*(c 2)*(w 1)/2 - (a 0)*(a 1)*(b 0)*(b 1)*(c 0)*(c 2)*(w 0)/2 - (a 0)*(a 1)*(b 0)*(b
    1)*(c 0)*(c 2)*(w 1)/2 + (a 0)*(a 1)*(b 0)*(b 1)*(c 0)*(c 2)*(w 2) + (a 0)*(a 1)*(b 0)*(b
    1)*(c 1)*(w 0)/2 - (a 0)*(a 1)*(b 0)*(b 1)*(c 1)*(w 1)/2 - (a 0)*(a 1)*(b 0)*(b 2)*(c 0)*(c
    1)*(w 0)/2 + (a 0)*(a 1)*(b 0)*(b 2)*(c 0)*(c 1)*(w 1) - (a 0)*(a 1)*(b 0)*(b 2)*(c 0)*(c
    1)*(w 2)/2 + (a 0)*(a 1)*(b 0)*(b 2)*(c 2)*(w 0)/2 + (a 0)*(a 1)*(b 0)*(b 2)*(c 2)*(w 2)/2 -
    (a 0)*(a 1)*(b 0)*(c 0)^2*(w 0)/2 - (a 0)*(a 1)*(b 0)*(c 0)^2*(w 1)/2 + (a 0)*(a 1)*(b 0)*(c
    1)^2*(w 1)/2 + (a 0)*(a 1)*(b 0)*(c 1)^2*(w 2)/2 - (a 0)*(a 1)*(b 0)*(w 0)/2 - (a 0)*(a 1)*(b
    0)*(w 2)/2 - (a 0)*(a 1)*(b 1)^2*(c 0)*(w 1)/2 - (a 0)*(a 1)*(b 1)^2*(c 0)*(w 2)/2 + (a 0)*(a
    1)*(b 1)*(b 2)*(c 0)^2*(w 0)/2 - (a 0)*(a 1)*(b 1)*(b 2)*(c 0)^2*(w 2)/2 - (a 0)*(a 1)*(b
    1)*(b 2)*(c 2)^2*(w 1)/2 + (a 0)*(a 1)*(b 1)*(b 2)*(c 2)^2*(w 2)/2 - (a 0)*(a 1)*(b 1)*(b
    2)*(w 0)/2 + (a 0)*(a 1)*(b 1)*(b 2)*(w 1)/2 - (a 0)*(a 1)*(b 1)*(c 0)*(c 1)*(w 0)/2 + (a
    0)*(a 1)*(b 1)*(c 0)*(c 1)*(w 2)/2 + (a 0)*(a 1)*(b 1)*(c 2)*(w 0)/2 - (a 0)*(a 1)*(b 1)*(c
    2)*(w 2)/2 + (a 0)*(a 1)*(b 2)^2*(c 1)*(c 2)*(w 1)/2 - (a 0)*(a 1)*(b 2)^2*(c 1)*(c 2)*(w 2)/2
    - (a 0)*(a 1)*(b 2)*(c 0)*(c 2)*(w 0)/2 - (a 0)*(a 1)*(b 2)*(c 0)*(c 2)*(w 1)/2 + (a 0)*(a
    1)*(b 2)*(c 1)*(w 0)/2 - (a 0)*(a 1)*(b 2)*(c 1)*(w 1)/2 + (a 0)*(a 1)*(c 0)*(w 0)/2 + (a
    0)*(a 1)*(c 0)*(w 1)/2 - (a 0)*(a 1)*(c 1)*(c 2)*(w 0)/2 + (a 0)*(a 1)*(c 1)*(c 2)*(w 2)/2 -
    (a 0)*(a 2)*(b 0)^2*(c 1)^2*(w 0)/2 + (a 0)*(a 2)*(b 0)^2*(c 1)^2*(w 1)/2 + (a 0)*(a 2)*(b
    0)^2*(w 0)/2 - (a 0)*(a 2)*(b 0)^2*(w 1)/2 + (a 0)*(a 2)*(b 0)*(b 1)*(c 0)*(c 1)*(w 0) - (a
    0)*(a 2)*(b 0)*(b 1)*(c 0)*(c 1)*(w 1)/2 - (a 0)*(a 2)*(b 0)*(b 1)*(c 0)*(c 1)*(w 2)/2 - (a
    0)*(a 2)*(b 0)*(b 1)*(c 2)*(w 1)/2 - (a 0)*(a 2)*(b 0)*(b 1)*(c 2)*(w 2)/2 - (a 0)*(a 2)*(b
    0)*(c 0)*(w 0) + (a 0)*(a 2)*(b 0)*(c 0)*(w 1)/2 + (a 0)*(a 2)*(b 0)*(c 0)*(w 2)/2 + (a 0)*(a
    2)*(b 0)*(c 1)*(c 2)*(w 1)/2 + (a 0)*(a 2)*(b 0)*(c 1)*(c 2)*(w 2)/2 - (a 0)*(a 2)*(b 1)^2*(c
    0)^2*(w 0)/2 + (a 0)*(a 2)*(b 1)^2*(c 0)^2*(w 2)/2 + (a 0)*(a 2)*(b 1)^2*(c 2)^2*(w 0)/2 - (a
    0)*(a 2)*(b 1)^2*(c 2)^2*(w 2)/2 - (a 0)*(a 2)*(b 1)*(b 2)*(c 0)*(w 1)/2 - (a 0)*(a 2)*(b
    1)*(b 2)*(c 0)*(w 2)/2 - (a 0)*(a 2)*(b 1)*(b 2)*(c 1)*(c 2)*(w 0) + (a 0)*(a 2)*(b 1)*(b
    2)*(c 1)*(c 2)*(w 1)/2 + (a 0)*(a 2)*(b 1)*(b 2)*(c 1)*(c 2)*(w 2)/2 + (a 0)*(a 2)*(b 2)^2*(c
    1)^2*(w 0)/2 - (a 0)*(a 2)*(b 2)^2*(c 1)^2*(w 1)/2 - (a 0)*(a 2)*(b 2)^2*(w 0)/2 + (a 0)*(a
    2)*(b 2)^2*(w 1)/2 + (a 0)*(a 2)*(b 2)*(c 0)*(c 1)*(w 1)/2 + (a 0)*(a 2)*(b 2)*(c 0)*(c 1)*(w
    2)/2 + (a 0)*(a 2)*(b 2)*(c 2)*(w 0) - (a 0)*(a 2)*(b 2)*(c 2)*(w 1)/2 - (a 0)*(a 2)*(b 2)*(c
    2)*(w 2)/2 + (a 0)*(a 2)*(c 0)^2*(w 0)/2 - (a 0)*(a 2)*(c 0)^2*(w 2)/2 - (a 0)*(a 2)*(c
    2)^2*(w 0)/2 + (a 0)*(a 2)*(c 2)^2*(w 2)/2 - (a 0)*(b 0)^2*(c 0)*(c 1)*(w 0)/2 - (a 0)*(b
    0)^2*(c 0)*(c 1)*(w 2)/2 - (a 0)*(b 0)^2*(c 2)*(w 0)/2 + (a 0)*(b 0)^2*(c 2)*(w 1)/2 + (a
    0)*(b 0)*(b 1)*(c 0)^2*(w 0)/2 + (a 0)*(b 0)*(b 1)*(c 0)^2*(w 1)/2 - (a 0)*(b 0)*(b 1)*(c
    1)^2*(w 0)/2 - (a 0)*(b 0)*(b 1)*(c 1)^2*(w 2)/2 + (a 0)*(b 0)*(b 1)*(w 1)/2 + (a 0)*(b 0)*(b
    1)*(w 2)/2 + (a 0)*(b 0)*(b 2)*(c 0)*(w 0)/2 - (a 0)*(b 0)*(b 2)*(c 0)*(w 1) + (a 0)*(b 0)*(b
    2)*(c 0)*(w 2)/2 - (a 0)*(b 0)*(b 2)*(c 1)*(c 2)*(w 0)/2 - (a 0)*(b 0)*(b 2)*(c 1)*(c 2)*(w
    2)/2 + (a 0)*(b 0)*(c 0)*(c 2)*(w 0)/2 + (a 0)*(b 0)*(c 0)*(c 2)*(w 1)/2 - (a 0)*(b 0)*(c
    0)*(c 2)*(w 2) + (a 0)*(b 0)*(c 1)*(w 0)/2 - (a 0)*(b 0)*(c 1)*(w 1)/2 + (a 0)*(b 1)^2*(c
    0)*(c 1)*(w 0)/2 + (a 0)*(b 1)^2*(c 0)*(c 1)*(w 1)/2 - (a 0)*(b 1)^2*(c 2)*(w 0)/2 + (a 0)*(b
    1)^2*(c 2)*(w 2)/2 + (a 0)*(b 1)*(b 2)*(c 0)*(c 2)*(w 0)/2 + (a 0)*(b 1)*(b 2)*(c 0)*(c 2)*(w
    1)/2 + (a 0)*(b 1)*(b 2)*(c 1)*(w 0)/2 - (a 0)*(b 1)*(b 2)*(c 1)*(w 1)/2 - (a 0)*(b 1)*(c
    0)*(w 0)/2 + (a 0)*(b 1)*(c 0)*(w 2)/2 + (a 0)*(b 1)*(c 1)*(c 2)*(w 0)/2 - (a 0)*(b 1)*(c
    1)*(c 2)*(w 2)/2 - (a 0)*(b 2)^2*(c 2)*(w 1)/2 + (a 0)*(b 2)^2*(c 2)*(w 2)/2 - (a 0)*(b 2)*(c
    0)^2*(w 0)/2 + (a 0)*(b 2)*(c 0)^2*(w 2)/2 - (a 0)*(b 2)*(c 1)^2*(w 0)/2 + (a 0)*(b 2)*(c
    1)^2*(w 1)/2 + (a 0)*(b 2)*(c 2)^2*(w 1)/2 - (a 0)*(b 2)*(c 2)^2*(w 2)/2 - (a 0)*(c 0)*(c
    1)*(w 1)/2 - (a 0)*(c 0)*(c 1)*(w 2)/2 + (a 1)^2*(b 0)^2*(c 0)*(c 2)*(w 1)/2 - (a 1)^2*(b
    0)^2*(c 0)*(c 2)*(w 2)/2 + (a 1)^2*(b 0)*(b 1)*(c 0)*(w 0)/2 + (a 1)^2*(b 0)*(b 1)*(c 0)*(w
    2)/2 - (a 1)^2*(b 0)*(b 2)*(c 0)^2*(w 1)/2 + (a 1)^2*(b 0)*(b 2)*(c 0)^2*(w 2)/2 + (a 1)^2*(b
    0)*(b 2)*(c 2)^2*(w 1)/2 - (a 1)^2*(b 0)*(b 2)*(c 2)^2*(w 2)/2 - (a 1)^2*(b 0)*(c 0)*(c 1)*(w
    0)/2 - (a 1)^2*(b 0)*(c 0)*(c 1)*(w 1)/2 - (a 1)^2*(b 0)*(c 2)*(w 1)/2 + (a 1)^2*(b 0)*(c
    2)*(w 2)/2 + (a 1)^2*(b 1)^2*(c 1)*(w 0)/2 - (a 1)^2*(b 1)^2*(c 1)*(w 1)/2 + (a 1)^2*(b 1)*(b
    2)*(c 2)*(w 0)/2 + (a 1)^2*(b 1)*(b 2)*(c 2)*(w 2)/2 - (a 1)^2*(b 1)*(c 1)^2*(w 0)/2 + (a
    1)^2*(b 1)*(c 1)^2*(w 2)/2 - (a 1)^2*(b 1)*(w 0)/2 - (a 1)^2*(b 1)*(w 2)/2 - (a 1)^2*(b
    2)^2*(c 0)*(c 2)*(w 1)/2 + (a 1)^2*(b 2)^2*(c 0)*(c 2)*(w 2)/2 + (a 1)^2*(b 2)*(c 0)*(w 1)/2 -
    (a 1)^2*(b 2)*(c 0)*(w 2)/2 - (a 1)^2*(b 2)*(c 1)*(c 2)*(w 0)/2 - (a 1)^2*(b 2)*(c 1)*(c 2)*(w
    1)/2 + (a 1)^2*(c 1)*(w 0)/2 + (a 1)^2*(c 1)*(w 1)/2 - (a 1)*(a 2)*(b 0)^2*(c 0)*(c 1)*(w 1)/2
    + (a 1)*(a 2)*(b 0)^2*(c 0)*(c 1)*(w 2)/2 + (a 1)*(a 2)*(b 0)*(b 1)*(c 0)^2*(w 1)/2 - (a 1)*(a
    2)*(b 0)*(b 1)*(c 0)^2*(w 2)/2 - (a 1)*(a 2)*(b 0)*(b 1)*(c 2)^2*(w 0)/2 + (a 1)*(a 2)*(b
    0)*(b 1)*(c 2)^2*(w 2)/2 + (a 1)*(a 2)*(b 0)*(b 1)*(w 0)/2 - (a 1)*(a 2)*(b 0)*(b 1)*(w 1)/2 +
    (a 1)*(a 2)*(b 0)*(b 2)*(c 0)*(w 0)/2 + (a 1)*(a 2)*(b 0)*(b 2)*(c 0)*(w 2)/2 + (a 1)*(a 2)*(b
    0)*(b 2)*(c 1)*(c 2)*(w 0)/2 - (a 1)*(a 2)*(b 0)*(b 2)*(c 1)*(c 2)*(w 1) + (a 1)*(a 2)*(b
    0)*(b 2)*(c 1)*(c 2)*(w 2)/2 - (a 1)*(a 2)*(b 0)*(c 0)*(c 2)*(w 0)/2 - (a 1)*(a 2)*(b 0)*(c
    0)*(c 2)*(w 1)/2 - (a 1)*(a 2)*(b 0)*(c 1)*(w 0)/2 + (a 1)*(a 2)*(b 0)*(c 1)*(w 1)/2 - (a
    1)*(a 2)*(b 1)^2*(c 2)*(w 1)/2 - (a 1)*(a 2)*(b 1)^2*(c 2)*(w 2)/2 + (a 1)*(a 2)*(b 1)*(b
    2)*(c 0)*(c 2)*(w 0)/2 + (a 1)*(a 2)*(b 1)*(b 2)*(c 0)*(c 2)*(w 1)/2 - (a 1)*(a 2)*(b 1)*(b
    2)*(c 0)*(c 2)*(w 2) + (a 1)*(a 2)*(b 1)*(b 2)*(c 1)*(w 0)/2 - (a 1)*(a 2)*(b 1)*(b 2)*(c
    1)*(w 1)/2 - (a 1)*(a 2)*(b 1)*(c 0)*(w 0)/2 + (a 1)*(a 2)*(b 1)*(c 0)*(w 2)/2 - (a 1)*(a
    2)*(b 1)*(c 1)*(c 2)*(w 0)/2 + (a 1)*(a 2)*(b 1)*(c 1)*(c 2)*(w 2)/2 - (a 1)*(a 2)*(b 2)^2*(c
    0)*(c 1)*(w 0)/2 + (a 1)*(a 2)*(b 2)^2*(c 0)*(c 1)*(w 1)/2 + (a 1)*(a 2)*(b 2)^2*(c 2)*(w 0)/2
    + (a 1)*(a 2)*(b 2)^2*(c 2)*(w 2)/2 + (a 1)*(a 2)*(b 2)*(c 1)^2*(w 1)/2 + (a 1)*(a 2)*(b 2)*(c
    1)^2*(w 2)/2 - (a 1)*(a 2)*(b 2)*(c 2)^2*(w 0)/2 - (a 1)*(a 2)*(b 2)*(c 2)^2*(w 1)/2 - (a
    1)*(a 2)*(b 2)*(w 0)/2 - (a 1)*(a 2)*(b 2)*(w 2)/2 + (a 1)*(a 2)*(c 0)*(c 1)*(w 0)/2 - (a
    1)*(a 2)*(c 0)*(c 1)*(w 2)/2 + (a 1)*(a 2)*(c 2)*(w 0)/2 + (a 1)*(a 2)*(c 2)*(w 1)/2 + (a
    1)*(b 0)*(b 1)*(c 0)*(c 1)*(w 1)/2 - (a 1)*(b 0)*(b 1)*(c 0)*(c 1)*(w 2)/2 + (a 1)*(b 0)*(b
    1)*(c 2)*(w 1)/2 - (a 1)*(b 0)*(b 1)*(c 2)*(w 2)/2 + (a 1)*(b 0)*(c 0)*(w 1)/2 - (a 1)*(b
    0)*(c 0)*(w 2)/2 + (a 1)*(b 0)*(c 1)*(c 2)*(w 1)/2 - (a 1)*(b 0)*(c 1)*(c 2)*(w 2)/2 + (a
    1)*(b 1)^2*(c 1)^2*(w 1)/2 - (a 1)*(b 1)^2*(c 1)^2*(w 2)/2 + (a 1)*(b 1)^2*(w 1)/2 + (a 1)*(b
    1)^2*(w 2)/2 - (a 1)*(b 1)*(b 2)*(c 0)*(w 1)/2 + (a 1)*(b 1)*(b 2)*(c 0)*(w 2)/2 + (a 1)*(b
    1)*(b 2)*(c 1)*(c 2)*(w 1)/2 - (a 1)*(b 1)*(b 2)*(c 1)*(c 2)*(w 2)/2 - (a 1)*(b 2)*(c 0)*(c
    1)*(w 1)/2 + (a 1)*(b 2)*(c 0)*(c 1)*(w 2)/2 + (a 1)*(b 2)*(c 2)*(w 1)/2 - (a 1)*(b 2)*(c
    2)*(w 2)/2 - (a 1)*(c 1)^2*(w 1)/2 - (a 1)*(c 1)^2*(w 2)/2 - (a 1)*(w 1)/2 + (a 1)*(w 2)/2 +
    (a 2)^2*(b 0)*(b 1)*(c 1)*(c 2)*(w 0)/2 - (a 2)^2*(b 0)*(b 1)*(c 1)*(c 2)*(w 2)/2 - (a 2)^2*(b
    0)*(b 2)*(c 1)^2*(w 0)/2 + (a 2)^2*(b 0)*(b 2)*(c 1)^2*(w 1)/2 + (a 2)^2*(b 0)*(b 2)*(w 0)/2 -
    (a 2)^2*(b 0)*(b 2)*(w 1)/2 - (a 2)^2*(b 0)*(c 2)*(w 0)/2 + (a 2)^2*(b 0)*(c 2)*(w 2)/2 - (a
    2)^2*(b 1)^2*(c 0)*(c 2)*(w 0)/2 + (a 2)^2*(b 1)^2*(c 0)*(c 2)*(w 2)/2 + (a 2)^2*(b 1)*(b
    2)*(c 0)*(c 1)*(w 0)/2 - (a 2)^2*(b 1)*(b 2)*(c 0)*(c 1)*(w 1)/2 - (a 2)^2*(b 1)*(b 2)*(c
    2)*(w 1)/2 - (a 2)^2*(b 1)*(b 2)*(c 2)*(w 2)/2 - (a 2)^2*(b 2)*(c 0)*(w 0)/2 + (a 2)^2*(b
    2)*(c 0)*(w 1)/2 + (a 2)^2*(b 2)*(c 1)*(c 2)*(w 1)/2 + (a 2)^2*(b 2)*(c 1)*(c 2)*(w 2)/2 + (a
    2)^2*(c 0)*(c 2)*(w 0)/2 - (a 2)^2*(c 0)*(c 2)*(w 2)/2 + (a 2)*(b 0)^2*(c 0)*(w 1)/2 - (a
    2)*(b 0)^2*(c 0)*(w 2)/2 + (a 2)*(b 0)*(b 1)*(c 0)*(c 2)*(w 0)/2 + (a 2)*(b 0)*(b 1)*(c 0)*(c
    2)*(w 1)/2 - (a 2)*(b 0)*(b 1)*(c 1)*(w 0)/2 + (a 2)*(b 0)*(b 1)*(c 1)*(w 1)/2 - (a 2)*(b
    0)*(b 2)*(c 0)*(c 1)*(w 0)/2 - (a 2)*(b 0)*(b 2)*(c 0)*(c 1)*(w 2)/2 - (a 2)*(b 0)*(b 2)*(c
    2)*(w 0)/2 + (a 2)*(b 0)*(b 2)*(c 2)*(w 1) - (a 2)*(b 0)*(b 2)*(c 2)*(w 2)/2 - (a 2)*(b 0)*(c
    0)^2*(w 1)/2 + (a 2)*(b 0)*(c 0)^2*(w 2)/2 + (a 2)*(b 0)*(c 1)^2*(w 0)/2 - (a 2)*(b 0)*(c
    1)^2*(w 1)/2 + (a 2)*(b 0)*(c 2)^2*(w 0)/2 - (a 2)*(b 0)*(c 2)^2*(w 2)/2 + (a 2)*(b 1)^2*(c
    0)*(w 0)/2 - (a 2)*(b 1)^2*(c 0)*(w 2)/2 + (a 2)*(b 1)^2*(c 1)*(c 2)*(w 0)/2 + (a 2)*(b
    1)^2*(c 1)*(c 2)*(w 1)/2 - (a 2)*(b 1)*(b 2)*(c 1)^2*(w 0)/2 - (a 2)*(b 1)*(b 2)*(c 1)^2*(w
    2)/2 + (a 2)*(b 1)*(b 2)*(c 2)^2*(w 0)/2 + (a 2)*(b 1)*(b 2)*(c 2)^2*(w 1)/2 + (a 2)*(b 1)*(b
    2)*(w 1)/2 + (a 2)*(b 1)*(b 2)*(w 2)/2 - (a 2)*(b 1)*(c 0)*(c 1)*(w 0)/2 + (a 2)*(b 1)*(c
    0)*(c 1)*(w 2)/2 - (a 2)*(b 1)*(c 2)*(w 0)/2 + (a 2)*(b 1)*(c 2)*(w 2)/2 + (a 2)*(b 2)^2*(c
    0)*(w 0)/2 - (a 2)*(b 2)^2*(c 0)*(w 1)/2 - (a 2)*(b 2)^2*(c 1)*(c 2)*(w 0)/2 - (a 2)*(b
    2)^2*(c 1)*(c 2)*(w 2)/2 - (a 2)*(b 2)*(c 0)*(c 2)*(w 0)/2 - (a 2)*(b 2)*(c 0)*(c 2)*(w 1)/2 +
    (a 2)*(b 2)*(c 0)*(c 2)*(w 2) + (a 2)*(b 2)*(c 1)*(w 0)/2 - (a 2)*(b 2)*(c 1)*(w 1)/2 - (a
    2)*(c 1)*(c 2)*(w 1)/2 - (a 2)*(c 1)*(c 2)*(w 2)/2 - (b 0)^2*(c 0)*(c 2)*(w 1)/2 + (b 0)^2*(c
    0)*(c 2)*(w 2)/2 - (b 0)*(b 1)*(c 0)*(w 0)/2 - (b 0)*(b 1)*(c 0)*(w 1)/2 - (b 0)*(b 1)*(c
    1)*(c 2)*(w 1)/2 + (b 0)*(b 1)*(c 1)*(c 2)*(w 2)/2 + (b 0)*(b 2)*(c 0)^2*(w 1)/2 - (b 0)*(b
    2)*(c 0)^2*(w 2)/2 - (b 0)*(b 2)*(c 2)^2*(w 1)/2 + (b 0)*(b 2)*(c 2)^2*(w 2)/2 + (b 0)*(c
    0)*(c 1)*(w 0)/2 + (b 0)*(c 0)*(c 1)*(w 2)/2 - (b 1)^2*(c 1)*(w 0)/2 - (b 1)^2*(c 1)*(w 1)/2 +
    (b 1)*(b 2)*(c 0)*(c 1)*(w 1)/2 - (b 1)*(b 2)*(c 0)*(c 1)*(w 2)/2 - (b 1)*(b 2)*(c 2)*(w 0)/2
    - (b 1)*(b 2)*(c 2)*(w 1)/2 + (b 1)*(c 1)^2*(w 0)/2 + (b 1)*(c 1)^2*(w 2)/2 + (b 1)*(w 0)/2 -
    (b 1)*(w 2)/2 + (b 2)^2*(c 0)*(c 2)*(w 1)/2 - (b 2)^2*(c 0)*(c 2)*(w 2)/2 + (b 2)*(c 1)*(c
    2)*(w 0)/2 + (b 2)*(c 1)*(c 2)*(w 2)/2 - (c 1)*(w 0)/2 + (c 1)*(w 1)/2) * hy + (-(b 0)^2*(c
    0)*(c 2)*(w 0)*(y 2)/2 + (b 0)^2*(c 0)*(c 2)*(w 0)/2 - (b 0)^2*(c 0)*(c 2)*(w 1)*(y 2)/2 + (b
    0)^2*(c 0)*(c 2)*(w 1)/2 + (b 0)^2*(c 0)*(c 2)*(w 2)*(y 0)/2 + (b 0)^2*(c 0)*(c 2)*(w 2)*(y
    1)/2 - (b 0)^2*(c 0)*(c 2)*(w 2) - (b 0)*(b 1)*(c 0)*(w 0)*(y 1)/2 - (b 0)*(b 1)*(c 0)*(w
    0)*(y 2)/2 + (b 0)*(b 1)*(c 0)*(w 0)/2 + (b 0)*(b 1)*(c 0)*(w 1)*(y 0)/2 + (b 0)*(b 1)*(c
    0)*(w 2)*(y 0)/2 - (b 0)*(b 1)*(c 1)*(c 2)*(w 1)*(y 2)/2 + (b 0)*(b 1)*(c 1)*(c 2)*(w 1)/2 +
    (b 0)*(b 1)*(c 1)*(c 2)*(w 2)*(y 1)/2 - (b 0)*(b 1)*(c 1)*(c 2)*(w 2)/2 - (b 0)*(b 2)*(c
    0)^2*(w 0)*(y 1)/2 + (b 0)*(b 2)*(c 0)^2*(w 0)/2 + (b 0)*(b 2)*(c 0)^2*(w 1)*(y 0)/2 + (b
    0)*(b 2)*(c 0)^2*(w 1)*(y 2)/2 - (b 0)*(b 2)*(c 0)^2*(w 1) - (b 0)*(b 2)*(c 0)^2*(w 2)*(y 1)/2
    + (b 0)*(b 2)*(c 0)^2*(w 2)/2 - (b 0)*(b 2)*(c 1)^2*(w 0)*(y 1)/2 + (b 0)*(b 2)*(c 1)^2*(w
    0)/2 + (b 0)*(b 2)*(c 1)^2*(w 1)*(y 0)/2 - (b 0)*(b 2)*(c 1)^2*(w 1)/2 - (b 0)*(b 2)*(c
    2)^2*(w 0)*(y 1)/2 + (b 0)*(b 2)*(c 2)^2*(w 0)/2 + (b 0)*(b 2)*(c 2)^2*(w 1)*(y 0)/2 - (b
    0)*(b 2)*(c 2)^2*(w 1)*(y 2)/2 + (b 0)*(b 2)*(c 2)^2*(w 2)*(y 1)/2 - (b 0)*(b 2)*(c 2)^2*(w
    2)/2 + (b 0)*(b 2)*(w 0)*(y 1)/2 - (b 0)*(b 2)*(w 0)/2 - (b 0)*(b 2)*(w 1)*(y 0)/2 + (b 0)*(b
    2)*(w 1)/2 + (b 0)*(c 0)*(c 1)*(w 0)*(y 1)/2 + (b 0)*(c 0)*(c 1)*(w 0)*(y 2)/2 - (b 0)*(c
    0)*(c 1)*(w 0)/2 - (b 0)*(c 0)*(c 1)*(w 1)*(y 0)/2 - (b 0)*(c 0)*(c 1)*(w 2)*(y 0)/2 + (b
    0)*(c 2)*(w 1)*(y 2)/2 - (b 0)*(c 2)*(w 1)/2 - (b 0)*(c 2)*(w 2)*(y 1)/2 + (b 0)*(c 2)*(w 2)/2
    - (b 1)^2*(c 0)*(c 2)*(w 0)*(y 2)/2 + (b 1)^2*(c 0)*(c 2)*(w 0)/2 + (b 1)^2*(c 0)*(c 2)*(w
    2)*(y 0)/2 - (b 1)^2*(c 0)*(c 2)*(w 2)/2 - (b 1)^2*(c 1)*(w 0)*(y 1)/2 - (b 1)^2*(c 1)*(w
    0)*(y 2)/2 + (b 1)^2*(c 1)*(w 0)/2 + (b 1)^2*(c 1)*(w 1)*(y 0)/2 + (b 1)^2*(c 1)*(w 2)*(y 0)/2
    + (b 1)*(b 2)*(c 0)*(c 1)*(w 1)*(y 2)/2 - (b 1)*(b 2)*(c 0)*(c 1)*(w 1)/2 - (b 1)*(b 2)*(c
    0)*(c 1)*(w 2)*(y 1)/2 + (b 1)*(b 2)*(c 0)*(c 1)*(w 2)/2 - (b 1)*(b 2)*(c 2)*(w 0)*(y 1)/2 -
    (b 1)*(b 2)*(c 2)*(w 0)*(y 2)/2 + (b 1)*(b 2)*(c 2)*(w 0)/2 + (b 1)*(b 2)*(c 2)*(w 1)*(y 0)/2
    + (b 1)*(b 2)*(c 2)*(w 2)*(y 0)/2 + (b 1)*(c 1)^2*(w 0)*(y 1)/2 + (b 1)*(c 1)^2*(w 0)*(y 2)/2
    - (b 1)*(c 1)^2*(w 0)/2 - (b 1)*(c 1)^2*(w 1)*(y 0)/2 - (b 1)*(c 1)^2*(w 2)*(y 0)/2 + (b 1)*(w
    0)*(y 1)/2 + (b 1)*(w 0)*(y 2)/2 - (b 1)*(w 0)/2 - (b 1)*(w 1)*(y 0)/2 - (b 1)*(w 2)*(y 0)/2 -
    (b 2)^2*(c 0)*(c 2)*(w 0)*(y 2)/2 + (b 2)^2*(c 0)*(c 2)*(w 0)/2 + (b 2)^2*(c 0)*(c 2)*(w 1)*(y
    2)/2 - (b 2)^2*(c 0)*(c 2)*(w 1)/2 + (b 2)^2*(c 0)*(c 2)*(w 2)*(y 0)/2 - (b 2)^2*(c 0)*(c
    2)*(w 2)*(y 1)/2 - (b 2)*(c 0)*(w 1)*(y 2)/2 + (b 2)*(c 0)*(w 1)/2 + (b 2)*(c 0)*(w 2)*(y 1)/2
    - (b 2)*(c 0)*(w 2)/2 + (b 2)*(c 1)*(c 2)*(w 0)*(y 1)/2 + (b 2)*(c 1)*(c 2)*(w 0)*(y 2)/2 - (b
    2)*(c 1)*(c 2)*(w 0)/2 - (b 2)*(c 1)*(c 2)*(w 1)*(y 0)/2 - (b 2)*(c 1)*(c 2)*(w 2)*(y 0)/2 +
    (c 0)*(c 2)*(w 0)*(y 2)/2 - (c 0)*(c 2)*(w 0)/2 - (c 0)*(c 2)*(w 2)*(y 0)/2 + (c 0)*(c 2)*(w
    2)/2 - (c 1)*(w 0)*(y 1)/2 - (c 1)*(w 0)*(y 2)/2 + (c 1)*(w 0)/2 + (c 1)*(w 1)*(y 0)/2 + (c
    1)*(w 2)*(y 0)/2) * ha + (-(a 0)*(a 1)*(c 0)*(w 0)*(y 1)/2 + (a 0)*(a 1)*(c 0)*(w 1)*(y 0)/2 +
    (a 0)*(a 1)*(c 0)*(w 1)*(y 2)/2 - (a 0)*(a 1)*(c 0)*(w 1)/2 - (a 0)*(a 1)*(c 0)*(w 2)*(y 1)/2
    - (a 0)*(a 1)*(c 1)*(c 2)*(w 0)*(y 2)/2 + (a 0)*(a 1)*(c 1)*(c 2)*(w 0)/2 + (a 0)*(a 1)*(c
    1)*(c 2)*(w 2)*(y 0)/2 - (a 0)*(a 1)*(c 1)*(c 2)*(w 2)/2 + (a 0)*(a 2)*(c 0)^2*(w 0)*(y 1)/2 +
    (a 0)*(a 2)*(c 0)^2*(w 0)*(y 2)/2 - (a 0)*(a 2)*(c 0)^2*(w 0) - (a 0)*(a 2)*(c 0)^2*(w 1)*(y
    0)/2 + (a 0)*(a 2)*(c 0)^2*(w 1)/2 - (a 0)*(a 2)*(c 0)^2*(w 2)*(y 0)/2 + (a 0)*(a 2)*(c
    0)^2*(w 2)/2 + (a 0)*(a 2)*(c 1)^2*(w 0)*(y 1)/2 - (a 0)*(a 2)*(c 1)^2*(w 0)/2 - (a 0)*(a
    2)*(c 1)^2*(w 1)*(y 0)/2 + (a 0)*(a 2)*(c 1)^2*(w 1)/2 + (a 0)*(a 2)*(c 2)^2*(w 0)*(y 1)/2 -
    (a 0)*(a 2)*(c 2)^2*(w 0)*(y 2)/2 - (a 0)*(a 2)*(c 2)^2*(w 1)*(y 0)/2 + (a 0)*(a 2)*(c 2)^2*(w
    1)/2 + (a 0)*(a 2)*(c 2)^2*(w 2)*(y 0)/2 - (a 0)*(a 2)*(c 2)^2*(w 2)/2 - (a 0)*(a 2)*(w 0)*(y
    1)/2 + (a 0)*(a 2)*(w 0)/2 + (a 0)*(a 2)*(w 1)*(y 0)/2 - (a 0)*(a 2)*(w 1)/2 + (a 0)*(c 0)*(c
    1)*(w 0)*(y 1)/2 - (a 0)*(c 0)*(c 1)*(w 1)*(y 0)/2 - (a 0)*(c 0)*(c 1)*(w 1)*(y 2)/2 + (a
    0)*(c 0)*(c 1)*(w 1)/2 + (a 0)*(c 0)*(c 1)*(w 2)*(y 1)/2 + (a 0)*(c 2)*(w 0)*(y 2)/2 - (a
    0)*(c 2)*(w 0)/2 - (a 0)*(c 2)*(w 2)*(y 0)/2 + (a 0)*(c 2)*(w 2)/2 + (a 1)^2*(c 0)*(c 2)*(w
    0)*(y 2)/2 - (a 1)^2*(c 0)*(c 2)*(w 0)/2 - (a 1)^2*(c 0)*(c 2)*(w 2)*(y 0)/2 + (a 1)^2*(c
    0)*(c 2)*(w 2)/2 - (a 1)^2*(c 1)*(w 0)*(y 1)/2 + (a 1)^2*(c 1)*(w 1)*(y 0)/2 + (a 1)^2*(c
    1)*(w 1)*(y 2)/2 - (a 1)^2*(c 1)*(w 1)/2 - (a 1)^2*(c 1)*(w 2)*(y 1)/2 + (a 1)*(a 2)*(c 0)*(c
    1)*(w 0)*(y 2)/2 - (a 1)*(a 2)*(c 0)*(c 1)*(w 0)/2 - (a 1)*(a 2)*(c 0)*(c 1)*(w 2)*(y 0)/2 +
    (a 1)*(a 2)*(c 0)*(c 1)*(w 2)/2 - (a 1)*(a 2)*(c 2)*(w 0)*(y 1)/2 + (a 1)*(a 2)*(c 2)*(w 1)*(y
    0)/2 + (a 1)*(a 2)*(c 2)*(w 1)*(y 2)/2 - (a 1)*(a 2)*(c 2)*(w 1)/2 - (a 1)*(a 2)*(c 2)*(w
    2)*(y 1)/2 + (a 1)*(c 1)^2*(w 0)*(y 1)/2 - (a 1)*(c 1)^2*(w 1)*(y 0)/2 - (a 1)*(c 1)^2*(w
    1)*(y 2)/2 + (a 1)*(c 1)^2*(w 1)/2 + (a 1)*(c 1)^2*(w 2)*(y 1)/2 + (a 1)*(w 0)*(y 1)/2 - (a
    1)*(w 1)*(y 0)/2 - (a 1)*(w 1)*(y 2)/2 + (a 1)*(w 1)/2 + (a 1)*(w 2)*(y 1)/2 + (a 2)^2*(c
    0)*(c 2)*(w 0)*(y 2) - (a 2)^2*(c 0)*(c 2)*(w 0) - (a 2)^2*(c 0)*(c 2)*(w 2)*(y 0) + (a
    2)^2*(c 0)*(c 2)*(w 2) - (a 2)*(c 0)*(w 0)*(y 2)/2 + (a 2)*(c 0)*(w 0)/2 + (a 2)*(c 0)*(w
    2)*(y 0)/2 - (a 2)*(c 0)*(w 2)/2 + (a 2)*(c 1)*(c 2)*(w 0)*(y 1)/2 - (a 2)*(c 1)*(c 2)*(w
    1)*(y 0)/2 - (a 2)*(c 1)*(c 2)*(w 1)*(y 2)/2 + (a 2)*(c 1)*(c 2)*(w 1)/2 + (a 2)*(c 1)*(c
    2)*(w 2)*(y 1)/2 - (c 0)*(c 2)*(w 0)*(y 2)/2 + (c 0)*(c 2)*(w 0)/2 + (c 0)*(c 2)*(w 2)*(y 0)/2
    - (c 0)*(c 2)*(w 2)/2 - (c 1)*(w 0)*(y 1)/2 + (c 1)*(w 1)*(y 0)/2 + (c 1)*(w 1)*(y 2)/2 - (c
    1)*(w 1)/2 - (c 1)*(w 2)*(y 1)/2) * hb + ((a 0)*(a 1)*(b 0)*(w 0)*(y 2)/2 + (a 0)*(a 1)*(b
    0)*(w 1)*(y 2)/2 - (a 0)*(a 1)*(b 0)*(w 2)*(y 0)/2 - (a 0)*(a 1)*(b 0)*(w 2)*(y 1)/2 + (a
    0)*(a 1)*(b 0)*(w 2)/2 - (a 0)*(a 1)*(b 1)*(b 2)*(w 0)*(y 1)/2 + (a 0)*(a 1)*(b 1)*(b 2)*(w
    0)/2 + (a 0)*(a 1)*(b 1)*(b 2)*(w 1)*(y 0)/2 - (a 0)*(a 1)*(b 1)*(b 2)*(w 1)/2 - (a 0)*(a
    2)*(b 1)^2*(w 0)*(y 1)/2 + (a 0)*(a 2)*(b 1)^2*(w 0)/2 + (a 0)*(a 2)*(b 1)^2*(w 1)*(y 0)/2 -
    (a 0)*(a 2)*(b 1)^2*(w 1)/2 - (a 0)*(a 2)*(b 2)^2*(w 0)*(y 1) + (a 0)*(a 2)*(b 2)^2*(w 0) + (a
    0)*(a 2)*(b 2)^2*(w 1)*(y 0) - (a 0)*(a 2)*(b 2)^2*(w 1) + (a 0)*(a 2)*(w 0)*(y 1)/2 - (a
    0)*(a 2)*(w 0)/2 - (a 0)*(a 2)*(w 1)*(y 0)/2 + (a 0)*(a 2)*(w 1)/2 - (a 0)*(b 0)*(b 1)*(w
    0)*(y 2)/2 - (a 0)*(b 0)*(b 1)*(w 1)*(y 2)/2 + (a 0)*(b 0)*(b 1)*(w 2)*(y 0)/2 + (a 0)*(b
    0)*(b 1)*(w 2)*(y 1)/2 - (a 0)*(b 0)*(b 1)*(w 2)/2 + (a 0)*(b 2)*(w 0)*(y 1)/2 - (a 0)*(b
    2)*(w 0)/2 - (a 0)*(b 2)*(w 1)*(y 0)/2 + (a 0)*(b 2)*(w 1)/2 + (a 1)^2*(b 0)*(b 2)*(w 0)*(y
    1)/2 - (a 1)^2*(b 0)*(b 2)*(w 0)/2 - (a 1)^2*(b 0)*(b 2)*(w 1)*(y 0)/2 + (a 1)^2*(b 0)*(b
    2)*(w 1)/2 + (a 1)^2*(b 1)*(w 0)*(y 2)/2 + (a 1)^2*(b 1)*(w 1)*(y 2)/2 - (a 1)^2*(b 1)*(w
    2)*(y 0)/2 - (a 1)^2*(b 1)*(w 2)*(y 1)/2 + (a 1)^2*(b 1)*(w 2)/2 + (a 1)*(a 2)*(b 0)*(b 1)*(w
    0)*(y 1)/2 - (a 1)*(a 2)*(b 0)*(b 1)*(w 0)/2 - (a 1)*(a 2)*(b 0)*(b 1)*(w 1)*(y 0)/2 + (a
    1)*(a 2)*(b 0)*(b 1)*(w 1)/2 + (a 1)*(a 2)*(b 2)*(w 0)*(y 2)/2 + (a 1)*(a 2)*(b 2)*(w 1)*(y
    2)/2 - (a 1)*(a 2)*(b 2)*(w 2)*(y 0)/2 - (a 1)*(a 2)*(b 2)*(w 2)*(y 1)/2 + (a 1)*(a 2)*(b
    2)*(w 2)/2 - (a 1)*(b 1)^2*(w 0)*(y 2)/2 - (a 1)*(b 1)^2*(w 1)*(y 2)/2 + (a 1)*(b 1)^2*(w
    2)*(y 0)/2 + (a 1)*(b 1)^2*(w 2)*(y 1)/2 - (a 1)*(b 1)^2*(w 2)/2 - (a 1)*(w 0)*(y 2)/2 - (a
    1)*(w 1)*(y 2)/2 + (a 1)*(w 2)*(y 0)/2 + (a 1)*(w 2)*(y 1)/2 - (a 1)*(w 2)/2 + (a 2)^2*(b
    0)*(b 2)*(w 0)*(y 1) - (a 2)^2*(b 0)*(b 2)*(w 0) - (a 2)^2*(b 0)*(b 2)*(w 1)*(y 0) + (a
    2)^2*(b 0)*(b 2)*(w 1) - (a 2)*(b 0)*(w 0)*(y 1)/2 + (a 2)*(b 0)*(w 0)/2 + (a 2)*(b 0)*(w
    1)*(y 0)/2 - (a 2)*(b 0)*(w 1)/2 - (a 2)*(b 1)*(b 2)*(w 0)*(y 2)/2 - (a 2)*(b 1)*(b 2)*(w
    1)*(y 2)/2 + (a 2)*(b 1)*(b 2)*(w 2)*(y 0)/2 + (a 2)*(b 1)*(b 2)*(w 2)*(y 1)/2 - (a 2)*(b
    1)*(b 2)*(w 2)/2 - (b 0)*(b 2)*(w 0)*(y 1)/2 + (b 0)*(b 2)*(w 0)/2 + (b 0)*(b 2)*(w 1)*(y 0)/2
    - (b 0)*(b 2)*(w 1)/2 + (b 1)*(w 0)*(y 2)/2 + (b 1)*(w 1)*(y 2)/2 - (b 1)*(w 2)*(y 0)/2 - (b
    1)*(w 2)*(y 1)/2 + (b 1)*(w 2)/2) * hc

include ha hb hc in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
/-- Coordinate `2` of `N(y) × L w = D(y) L(y × w) − ⟨ℓ, y × w⟩ N(y)` for `y ∈ S²`, `w ⊥ y`. -/
theorem p1m_cross_two {y w : E3} (hy : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1)
    (hw : y 0 * w 0 + y 1 * w 1 + y 2 * w 2 = 0) :
    crossL (p1MNum a b c y) (p1MNumL a b c w) 2 =
      p1MDen a b c y * p1MNumL a b c (crossL y w) 2 -
        p1MDenL a b c (crossL y w) * p1MNum a b c y 2 := by
  simp only [p1m_crossL_zero, p1m_crossL_one, p1m_crossL_two, p1MNum_apply, p1MNumL_apply,
      p1MDen, p1MDenL, p1MNn_apply, p1MDd, p1MC2, p1MIDen, p1MINum_zero, p1MINum_one, p1MINum_two,
      inner_E3]
  linear_combination ((a 0)^2*(b 0)*(b 1)*(c 2)^2*(y 0)/2 - (a 0)^2*(b 0)*(b 1)*(c 2)^2*(y 1)/2 -
    (a 0)^2*(b 0)*(b 1)*(y 0)/2 + (a 0)^2*(b 0)*(b 1)*(y 1)/2 + (a 0)^2*(b 0)*(b 2)*(c 0)*(y 1)/2
    + (a 0)^2*(b 0)*(b 2)*(c 0)*(y 2)/2 - (a 0)^2*(b 0)*(b 2)*(c 1)*(c 2)*(y 0)/2 + (a 0)^2*(b
    0)*(b 2)*(c 1)*(c 2)*(y 1)/2 - (a 0)^2*(b 0)*(c 0)*(c 2)*(y 1)/2 - (a 0)^2*(b 0)*(c 0)*(c
    2)*(y 2)/2 + (a 0)^2*(b 0)*(c 1)*(y 0)/2 - (a 0)^2*(b 0)*(c 1)*(y 1)/2 - (a 0)^2*(b 1)*(b
    2)*(c 0)*(c 2)*(y 0)/2 + (a 0)^2*(b 1)*(b 2)*(c 0)*(c 2)*(y 2)/2 + (a 0)^2*(b 1)*(c 0)*(y 0)/2
    - (a 0)^2*(b 1)*(c 0)*(y 2)/2 + (a 0)^2*(b 2)^2*(c 0)*(c 1)*(y 0)/2 - (a 0)^2*(b 2)^2*(c 0)*(c
    1)*(y 2)/2 - (a 0)^2*(c 0)*(c 1)*(y 0)/2 + (a 0)^2*(c 0)*(c 1)*(y 2)/2 - (a 0)*(a 1)*(b
    0)^2*(c 2)^2*(y 0)/2 + (a 0)*(a 1)*(b 0)^2*(c 2)^2*(y 1)/2 + (a 0)*(a 1)*(b 0)^2*(y 0)/2 - (a
    0)*(a 1)*(b 0)^2*(y 1)/2 + (a 0)*(a 1)*(b 0)*(b 2)*(c 0)*(c 2)*(y 0) - (a 0)*(a 1)*(b 0)*(b
    2)*(c 0)*(c 2)*(y 1)/2 - (a 0)*(a 1)*(b 0)*(b 2)*(c 0)*(c 2)*(y 2)/2 + (a 0)*(a 1)*(b 0)*(b
    2)*(c 1)*(y 1)/2 + (a 0)*(a 1)*(b 0)*(b 2)*(c 1)*(y 2)/2 - (a 0)*(a 1)*(b 0)*(c 0)*(y 0) + (a
    0)*(a 1)*(b 0)*(c 0)*(y 1)/2 + (a 0)*(a 1)*(b 0)*(c 0)*(y 2)/2 - (a 0)*(a 1)*(b 0)*(c 1)*(c
    2)*(y 1)/2 - (a 0)*(a 1)*(b 0)*(c 1)*(c 2)*(y 2)/2 + (a 0)*(a 1)*(b 1)^2*(c 2)^2*(y 0)/2 - (a
    0)*(a 1)*(b 1)^2*(c 2)^2*(y 1)/2 - (a 0)*(a 1)*(b 1)^2*(y 0)/2 + (a 0)*(a 1)*(b 1)^2*(y 1)/2 +
    (a 0)*(a 1)*(b 1)*(b 2)*(c 0)*(y 1)/2 + (a 0)*(a 1)*(b 1)*(b 2)*(c 0)*(y 2)/2 - (a 0)*(a 1)*(b
    1)*(b 2)*(c 1)*(c 2)*(y 0) + (a 0)*(a 1)*(b 1)*(b 2)*(c 1)*(c 2)*(y 1)/2 + (a 0)*(a 1)*(b
    1)*(b 2)*(c 1)*(c 2)*(y 2)/2 - (a 0)*(a 1)*(b 1)*(c 0)*(c 2)*(y 1)/2 - (a 0)*(a 1)*(b 1)*(c
    0)*(c 2)*(y 2)/2 + (a 0)*(a 1)*(b 1)*(c 1)*(y 0) - (a 0)*(a 1)*(b 1)*(c 1)*(y 1)/2 - (a 0)*(a
    1)*(b 1)*(c 1)*(y 2)/2 - (a 0)*(a 1)*(b 2)^2*(c 0)^2*(y 0)/2 + (a 0)*(a 1)*(b 2)^2*(c 0)^2*(y
    2)/2 + (a 0)*(a 1)*(b 2)^2*(c 1)^2*(y 0)/2 - (a 0)*(a 1)*(b 2)^2*(c 1)^2*(y 2)/2 + (a 0)*(a
    1)*(c 0)^2*(y 0)/2 - (a 0)*(a 1)*(c 0)^2*(y 2)/2 - (a 0)*(a 1)*(c 1)^2*(y 0)/2 + (a 0)*(a
    1)*(c 1)^2*(y 2)/2 - (a 0)*(a 2)*(b 0)^2*(c 0)*(y 0)/2 - (a 0)*(a 2)*(b 0)^2*(c 0)*(y 2)/2 +
    (a 0)*(a 2)*(b 0)^2*(c 1)*(c 2)*(y 0)/2 - (a 0)*(a 2)*(b 0)^2*(c 1)*(c 2)*(y 1)/2 - (a 0)*(a
    2)*(b 0)*(b 1)*(c 0)*(c 2)*(y 0)/2 + (a 0)*(a 2)*(b 0)*(b 1)*(c 0)*(c 2)*(y 1) - (a 0)*(a
    2)*(b 0)*(b 1)*(c 0)*(c 2)*(y 2)/2 - (a 0)*(a 2)*(b 0)*(b 1)*(c 1)*(y 0)/2 - (a 0)*(a 2)*(b
    0)*(b 1)*(c 1)*(y 2)/2 - (a 0)*(a 2)*(b 0)*(b 2)*(c 0)*(c 1)*(y 0)/2 - (a 0)*(a 2)*(b 0)*(b
    2)*(c 0)*(c 1)*(y 1)/2 + (a 0)*(a 2)*(b 0)*(b 2)*(c 0)*(c 1)*(y 2) - (a 0)*(a 2)*(b 0)*(b
    2)*(c 2)*(y 0)/2 + (a 0)*(a 2)*(b 0)*(b 2)*(c 2)*(y 1)/2 + (a 0)*(a 2)*(b 0)*(c 0)^2*(y 0)/2 +
    (a 0)*(a 2)*(b 0)*(c 0)^2*(y 1)/2 - (a 0)*(a 2)*(b 0)*(c 2)^2*(y 1)/2 - (a 0)*(a 2)*(b 0)*(c
    2)^2*(y 2)/2 + (a 0)*(a 2)*(b 0)*(y 0)/2 + (a 0)*(a 2)*(b 0)*(y 2)/2 + (a 0)*(a 2)*(b 1)^2*(c
    1)*(c 2)*(y 1)/2 - (a 0)*(a 2)*(b 1)^2*(c 1)*(c 2)*(y 2)/2 + (a 0)*(a 2)*(b 1)*(b 2)*(c
    0)^2*(y 0)/2 - (a 0)*(a 2)*(b 1)*(b 2)*(c 0)^2*(y 2)/2 - (a 0)*(a 2)*(b 1)*(b 2)*(c 1)^2*(y
    1)/2 + (a 0)*(a 2)*(b 1)*(b 2)*(c 1)^2*(y 2)/2 - (a 0)*(a 2)*(b 1)*(b 2)*(y 0)/2 + (a 0)*(a
    2)*(b 1)*(b 2)*(y 1)/2 + (a 0)*(a 2)*(b 1)*(c 0)*(c 1)*(y 0)/2 + (a 0)*(a 2)*(b 1)*(c 0)*(c
    1)*(y 1)/2 + (a 0)*(a 2)*(b 1)*(c 2)*(y 0)/2 - (a 0)*(a 2)*(b 1)*(c 2)*(y 1)/2 + (a 0)*(a
    2)*(b 2)^2*(c 0)*(y 1)/2 + (a 0)*(a 2)*(b 2)^2*(c 0)*(y 2)/2 + (a 0)*(a 2)*(b 2)*(c 0)*(c
    2)*(y 0)/2 - (a 0)*(a 2)*(b 2)*(c 0)*(c 2)*(y 2)/2 + (a 0)*(a 2)*(b 2)*(c 1)*(y 0)/2 - (a
    0)*(a 2)*(b 2)*(c 1)*(y 2)/2 - (a 0)*(a 2)*(c 0)*(y 0)/2 - (a 0)*(a 2)*(c 0)*(y 1)/2 - (a
    0)*(a 2)*(c 1)*(c 2)*(y 0)/2 + (a 0)*(a 2)*(c 1)*(c 2)*(y 2)/2 + (a 0)*(b 0)^2*(c 0)*(c 2)*(y
    0)/2 + (a 0)*(b 0)^2*(c 0)*(c 2)*(y 2)/2 - (a 0)*(b 0)^2*(c 1)*(y 0)/2 + (a 0)*(b 0)^2*(c
    1)*(y 1)/2 + (a 0)*(b 0)*(b 1)*(c 0)*(y 0)/2 - (a 0)*(b 0)*(b 1)*(c 0)*(y 1) + (a 0)*(b 0)*(b
    1)*(c 0)*(y 2)/2 + (a 0)*(b 0)*(b 1)*(c 1)*(c 2)*(y 0)/2 + (a 0)*(b 0)*(b 1)*(c 1)*(c 2)*(y
    2)/2 - (a 0)*(b 0)*(b 2)*(c 0)^2*(y 0)/2 - (a 0)*(b 0)*(b 2)*(c 0)^2*(y 1)/2 + (a 0)*(b 0)*(b
    2)*(c 2)^2*(y 0)/2 + (a 0)*(b 0)*(b 2)*(c 2)^2*(y 2)/2 - (a 0)*(b 0)*(b 2)*(y 1)/2 - (a 0)*(b
    0)*(b 2)*(y 2)/2 + (a 0)*(b 0)*(c 0)*(c 1)*(y 0)/2 + (a 0)*(b 0)*(c 0)*(c 1)*(y 1)/2 - (a
    0)*(b 0)*(c 0)*(c 1)*(y 2) - (a 0)*(b 0)*(c 2)*(y 0)/2 + (a 0)*(b 0)*(c 2)*(y 1)/2 - (a 0)*(b
    1)^2*(c 1)*(y 1)/2 + (a 0)*(b 1)^2*(c 1)*(y 2)/2 - (a 0)*(b 1)*(b 2)*(c 0)*(c 1)*(y 0)/2 - (a
    0)*(b 1)*(b 2)*(c 0)*(c 1)*(y 1)/2 + (a 0)*(b 1)*(b 2)*(c 2)*(y 0)/2 - (a 0)*(b 1)*(b 2)*(c
    2)*(y 1)/2 - (a 0)*(b 1)*(c 0)^2*(y 0)/2 + (a 0)*(b 1)*(c 0)^2*(y 2)/2 + (a 0)*(b 1)*(c
    1)^2*(y 1)/2 - (a 0)*(b 1)*(c 1)^2*(y 2)/2 - (a 0)*(b 1)*(c 2)^2*(y 0)/2 + (a 0)*(b 1)*(c
    2)^2*(y 1)/2 - (a 0)*(b 2)^2*(c 0)*(c 2)*(y 0)/2 - (a 0)*(b 2)^2*(c 0)*(c 2)*(y 1)/2 - (a
    0)*(b 2)^2*(c 1)*(y 0)/2 + (a 0)*(b 2)^2*(c 1)*(y 2)/2 + (a 0)*(b 2)*(c 0)*(y 0)/2 - (a 0)*(b
    2)*(c 0)*(y 2)/2 + (a 0)*(b 2)*(c 1)*(c 2)*(y 0)/2 - (a 0)*(b 2)*(c 1)*(c 2)*(y 2)/2 + (a
    0)*(c 0)*(c 2)*(y 1)/2 + (a 0)*(c 0)*(c 2)*(y 2)/2 - (a 1)^2*(b 0)*(b 1)*(c 2)^2*(y 0)/2 + (a
    1)^2*(b 0)*(b 1)*(c 2)^2*(y 1)/2 + (a 1)^2*(b 0)*(b 1)*(y 0)/2 - (a 1)^2*(b 0)*(b 1)*(y 1)/2 +
    (a 1)^2*(b 0)*(b 2)*(c 1)*(c 2)*(y 0)/2 - (a 1)^2*(b 0)*(b 2)*(c 1)*(c 2)*(y 2)/2 - (a 1)^2*(b
    0)*(c 1)*(y 0)/2 + (a 1)^2*(b 0)*(c 1)*(y 2)/2 + (a 1)^2*(b 1)*(b 2)*(c 0)*(c 2)*(y 0)/2 - (a
    1)^2*(b 1)*(b 2)*(c 0)*(c 2)*(y 1)/2 + (a 1)^2*(b 1)*(b 2)*(c 1)*(y 1)/2 + (a 1)^2*(b 1)*(b
    2)*(c 1)*(y 2)/2 - (a 1)^2*(b 1)*(c 0)*(y 0)/2 + (a 1)^2*(b 1)*(c 0)*(y 1)/2 - (a 1)^2*(b
    1)*(c 1)*(c 2)*(y 1)/2 - (a 1)^2*(b 1)*(c 1)*(c 2)*(y 2)/2 - (a 1)^2*(b 2)^2*(c 0)*(c 1)*(y
    0)/2 + (a 1)^2*(b 2)^2*(c 0)*(c 1)*(y 2)/2 + (a 1)^2*(c 0)*(c 1)*(y 0)/2 - (a 1)^2*(c 0)*(c
    1)*(y 2)/2 - (a 1)*(a 2)*(b 0)^2*(c 0)*(c 2)*(y 1)/2 + (a 1)*(a 2)*(b 0)^2*(c 0)*(c 2)*(y 2)/2
    - (a 1)*(a 2)*(b 0)*(b 1)*(c 0)*(y 0)/2 - (a 1)*(a 2)*(b 0)*(b 1)*(c 0)*(y 2)/2 + (a 1)*(a
    2)*(b 0)*(b 1)*(c 1)*(c 2)*(y 0)/2 - (a 1)*(a 2)*(b 0)*(b 1)*(c 1)*(c 2)*(y 1) + (a 1)*(a
    2)*(b 0)*(b 1)*(c 1)*(c 2)*(y 2)/2 + (a 1)*(a 2)*(b 0)*(b 2)*(c 0)^2*(y 1)/2 - (a 1)*(a 2)*(b
    0)*(b 2)*(c 0)^2*(y 2)/2 - (a 1)*(a 2)*(b 0)*(b 2)*(c 1)^2*(y 0)/2 + (a 1)*(a 2)*(b 0)*(b
    2)*(c 1)^2*(y 2)/2 + (a 1)*(a 2)*(b 0)*(b 2)*(y 0)/2 - (a 1)*(a 2)*(b 0)*(b 2)*(y 1)/2 + (a
    1)*(a 2)*(b 0)*(c 0)*(c 1)*(y 0)/2 + (a 1)*(a 2)*(b 0)*(c 0)*(c 1)*(y 1)/2 - (a 1)*(a 2)*(b
    0)*(c 2)*(y 0)/2 + (a 1)*(a 2)*(b 0)*(c 2)*(y 1)/2 - (a 1)*(a 2)*(b 1)^2*(c 0)*(c 2)*(y 0)/2 +
    (a 1)*(a 2)*(b 1)^2*(c 0)*(c 2)*(y 1)/2 - (a 1)*(a 2)*(b 1)^2*(c 1)*(y 0)/2 - (a 1)*(a 2)*(b
    1)^2*(c 1)*(y 2)/2 + (a 1)*(a 2)*(b 1)*(b 2)*(c 0)*(c 1)*(y 0)/2 + (a 1)*(a 2)*(b 1)*(b 2)*(c
    0)*(c 1)*(y 1)/2 - (a 1)*(a 2)*(b 1)*(b 2)*(c 0)*(c 1)*(y 2) - (a 1)*(a 2)*(b 1)*(b 2)*(c
    2)*(y 0)/2 + (a 1)*(a 2)*(b 1)*(b 2)*(c 2)*(y 1)/2 + (a 1)*(a 2)*(b 1)*(c 1)^2*(y 0)/2 + (a
    1)*(a 2)*(b 1)*(c 1)^2*(y 1)/2 - (a 1)*(a 2)*(b 1)*(c 2)^2*(y 1)/2 - (a 1)*(a 2)*(b 1)*(c
    2)^2*(y 2)/2 + (a 1)*(a 2)*(b 1)*(y 0)/2 + (a 1)*(a 2)*(b 1)*(y 2)/2 + (a 1)*(a 2)*(b 2)^2*(c
    1)*(y 1)/2 + (a 1)*(a 2)*(b 2)^2*(c 1)*(y 2)/2 - (a 1)*(a 2)*(b 2)*(c 0)*(y 0)/2 + (a 1)*(a
    2)*(b 2)*(c 0)*(y 2)/2 + (a 1)*(a 2)*(b 2)*(c 1)*(c 2)*(y 0)/2 - (a 1)*(a 2)*(b 2)*(c 1)*(c
    2)*(y 2)/2 + (a 1)*(a 2)*(c 0)*(c 2)*(y 0)/2 - (a 1)*(a 2)*(c 0)*(c 2)*(y 2)/2 - (a 1)*(a
    2)*(c 1)*(y 0)/2 - (a 1)*(a 2)*(c 1)*(y 1)/2 + (a 1)*(b 0)^2*(c 0)*(y 1)/2 - (a 1)*(b 0)^2*(c
    0)*(y 2)/2 + (a 1)*(b 0)*(b 1)*(c 0)*(c 2)*(y 0)/2 + (a 1)*(b 0)*(b 1)*(c 0)*(c 2)*(y 2)/2 -
    (a 1)*(b 0)*(b 1)*(c 1)*(y 0)/2 + (a 1)*(b 0)*(b 1)*(c 1)*(y 1) - (a 1)*(b 0)*(b 1)*(c 1)*(y
    2)/2 - (a 1)*(b 0)*(b 2)*(c 0)*(c 1)*(y 0)/2 - (a 1)*(b 0)*(b 2)*(c 0)*(c 1)*(y 1)/2 - (a
    1)*(b 0)*(b 2)*(c 2)*(y 0)/2 + (a 1)*(b 0)*(b 2)*(c 2)*(y 1)/2 - (a 1)*(b 0)*(c 0)^2*(y 1)/2 +
    (a 1)*(b 0)*(c 0)^2*(y 2)/2 + (a 1)*(b 0)*(c 1)^2*(y 0)/2 - (a 1)*(b 0)*(c 1)^2*(y 2)/2 + (a
    1)*(b 0)*(c 2)^2*(y 0)/2 - (a 1)*(b 0)*(c 2)^2*(y 1)/2 + (a 1)*(b 1)^2*(c 0)*(y 0)/2 - (a
    1)*(b 1)^2*(c 0)*(y 1)/2 + (a 1)*(b 1)^2*(c 1)*(c 2)*(y 0)/2 + (a 1)*(b 1)^2*(c 1)*(c 2)*(y
    2)/2 - (a 1)*(b 1)*(b 2)*(c 1)^2*(y 0)/2 - (a 1)*(b 1)*(b 2)*(c 1)^2*(y 1)/2 + (a 1)*(b 1)*(b
    2)*(c 2)^2*(y 0)/2 + (a 1)*(b 1)*(b 2)*(c 2)^2*(y 2)/2 - (a 1)*(b 1)*(b 2)*(y 1)/2 - (a 1)*(b
    1)*(b 2)*(y 2)/2 - (a 1)*(b 1)*(c 0)*(c 1)*(y 0)/2 - (a 1)*(b 1)*(c 0)*(c 1)*(y 1)/2 + (a
    1)*(b 1)*(c 0)*(c 1)*(y 2) - (a 1)*(b 1)*(c 2)*(y 0)/2 + (a 1)*(b 1)*(c 2)*(y 1)/2 + (a 1)*(b
    2)^2*(c 0)*(y 0)/2 - (a 1)*(b 2)^2*(c 0)*(y 2)/2 - (a 1)*(b 2)^2*(c 1)*(c 2)*(y 0)/2 - (a
    1)*(b 2)^2*(c 1)*(c 2)*(y 1)/2 - (a 1)*(b 2)*(c 0)*(c 2)*(y 0)/2 + (a 1)*(b 2)*(c 0)*(c 2)*(y
    2)/2 + (a 1)*(b 2)*(c 1)*(y 0)/2 - (a 1)*(b 2)*(c 1)*(y 2)/2 + (a 1)*(c 1)*(c 2)*(y 1)/2 + (a
    1)*(c 1)*(c 2)*(y 2)/2 + (a 2)^2*(b 0)^2*(c 0)*(c 1)*(y 1)/2 - (a 2)^2*(b 0)^2*(c 0)*(c 1)*(y
    2)/2 - (a 2)^2*(b 0)*(b 1)*(c 0)^2*(y 1)/2 + (a 2)^2*(b 0)*(b 1)*(c 0)^2*(y 2)/2 + (a 2)^2*(b
    0)*(b 1)*(c 1)^2*(y 1)/2 - (a 2)^2*(b 0)*(b 1)*(c 1)^2*(y 2)/2 - (a 2)^2*(b 0)*(b 2)*(c 0)*(y
    0)/2 - (a 2)^2*(b 0)*(b 2)*(c 0)*(y 2)/2 + (a 2)^2*(b 0)*(c 0)*(c 2)*(y 0)/2 + (a 2)^2*(b
    0)*(c 0)*(c 2)*(y 1)/2 - (a 2)^2*(b 0)*(c 1)*(y 1)/2 + (a 2)^2*(b 0)*(c 1)*(y 2)/2 - (a
    2)^2*(b 1)^2*(c 0)*(c 1)*(y 1)/2 + (a 2)^2*(b 1)^2*(c 0)*(c 1)*(y 2)/2 - (a 2)^2*(b 1)*(b
    2)*(c 1)*(y 0)/2 - (a 2)^2*(b 1)*(b 2)*(c 1)*(y 2)/2 + (a 2)^2*(b 1)*(c 0)*(y 1)/2 - (a
    2)^2*(b 1)*(c 0)*(y 2)/2 + (a 2)^2*(b 1)*(c 1)*(c 2)*(y 0)/2 + (a 2)^2*(b 1)*(c 1)*(c 2)*(y
    1)/2 - (a 2)^2*(b 2)^2*(c 2)*(y 0)/2 + (a 2)^2*(b 2)^2*(c 2)*(y 1)/2 + (a 2)^2*(b 2)*(c
    2)^2*(y 0)/2 - (a 2)^2*(b 2)*(c 2)^2*(y 2)/2 + (a 2)^2*(b 2)*(y 0)/2 + (a 2)^2*(b 2)*(y 2)/2 -
    (a 2)^2*(c 2)*(y 0)/2 - (a 2)^2*(c 2)*(y 1)/2 - (a 2)*(b 0)*(b 2)*(c 0)*(c 2)*(y 1)/2 + (a
    2)*(b 0)*(b 2)*(c 0)*(c 2)*(y 2)/2 + (a 2)*(b 0)*(b 2)*(c 1)*(y 1)/2 - (a 2)*(b 0)*(b 2)*(c
    1)*(y 2)/2 - (a 2)*(b 0)*(c 0)*(y 1)/2 + (a 2)*(b 0)*(c 0)*(y 2)/2 + (a 2)*(b 0)*(c 1)*(c
    2)*(y 1)/2 - (a 2)*(b 0)*(c 1)*(c 2)*(y 2)/2 - (a 2)*(b 1)*(b 2)*(c 0)*(y 1)/2 + (a 2)*(b
    1)*(b 2)*(c 0)*(y 2)/2 - (a 2)*(b 1)*(b 2)*(c 1)*(c 2)*(y 1)/2 + (a 2)*(b 1)*(b 2)*(c 1)*(c
    2)*(y 2)/2 - (a 2)*(b 1)*(c 0)*(c 2)*(y 1)/2 + (a 2)*(b 1)*(c 0)*(c 2)*(y 2)/2 - (a 2)*(b
    1)*(c 1)*(y 1)/2 + (a 2)*(b 1)*(c 1)*(y 2)/2 - (a 2)*(b 2)^2*(c 2)^2*(y 1)/2 + (a 2)*(b
    2)^2*(c 2)^2*(y 2)/2 - (a 2)*(b 2)^2*(y 1)/2 - (a 2)*(b 2)^2*(y 2)/2 + (a 2)*(c 2)^2*(y 1)/2 +
    (a 2)*(c 2)^2*(y 2)/2 + (a 2)*(y 1)/2 - (a 2)*(y 2)/2 - (b 0)^2*(c 0)*(c 1)*(y 1)/2 + (b
    0)^2*(c 0)*(c 1)*(y 2)/2 + (b 0)*(b 1)*(c 0)^2*(y 1)/2 - (b 0)*(b 1)*(c 0)^2*(y 2)/2 - (b
    0)*(b 1)*(c 1)^2*(y 1)/2 + (b 0)*(b 1)*(c 1)^2*(y 2)/2 + (b 0)*(b 2)*(c 0)*(y 0)/2 + (b 0)*(b
    2)*(c 0)*(y 1)/2 - (b 0)*(b 2)*(c 1)*(c 2)*(y 1)/2 + (b 0)*(b 2)*(c 1)*(c 2)*(y 2)/2 - (b
    0)*(c 0)*(c 2)*(y 0)/2 - (b 0)*(c 0)*(c 2)*(y 2)/2 + (b 1)^2*(c 0)*(c 1)*(y 1)/2 - (b 1)^2*(c
    0)*(c 1)*(y 2)/2 + (b 1)*(b 2)*(c 0)*(c 2)*(y 1)/2 - (b 1)*(b 2)*(c 0)*(c 2)*(y 2)/2 + (b
    1)*(b 2)*(c 1)*(y 0)/2 + (b 1)*(b 2)*(c 1)*(y 1)/2 - (b 1)*(c 1)*(c 2)*(y 0)/2 - (b 1)*(c
    1)*(c 2)*(y 2)/2 + (b 2)^2*(c 2)*(y 0)/2 + (b 2)^2*(c 2)*(y 1)/2 - (b 2)*(c 2)^2*(y 0)/2 - (b
    2)*(c 2)^2*(y 2)/2 - (b 2)*(y 0)/2 + (b 2)*(y 2)/2 + (c 2)*(y 0)/2 - (c 2)*(y 1)/2) * hw +
    (-(a 0)^2*(b 0)*(b 1)*(c 2)^2*(w 0)/2 + (a 0)^2*(b 0)*(b 1)*(c 2)^2*(w 1)/2 + (a 0)^2*(b 0)*(b
    1)*(w 0)/2 - (a 0)^2*(b 0)*(b 1)*(w 1)/2 - (a 0)^2*(b 0)*(b 2)*(c 0)*(w 1)/2 - (a 0)^2*(b
    0)*(b 2)*(c 0)*(w 2)/2 + (a 0)^2*(b 0)*(b 2)*(c 1)*(c 2)*(w 0)/2 - (a 0)^2*(b 0)*(b 2)*(c
    1)*(c 2)*(w 1)/2 + (a 0)^2*(b 0)*(c 0)*(c 2)*(w 1)/2 + (a 0)^2*(b 0)*(c 0)*(c 2)*(w 2)/2 - (a
    0)^2*(b 0)*(c 1)*(w 0)/2 + (a 0)^2*(b 0)*(c 1)*(w 1)/2 + (a 0)^2*(b 1)*(b 2)*(c 0)*(c 2)*(w
    0)/2 - (a 0)^2*(b 1)*(b 2)*(c 0)*(c 2)*(w 2)/2 - (a 0)^2*(b 1)*(c 0)*(w 0)/2 + (a 0)^2*(b
    1)*(c 0)*(w 2)/2 - (a 0)^2*(b 2)^2*(c 0)*(c 1)*(w 0)/2 + (a 0)^2*(b 2)^2*(c 0)*(c 1)*(w 2)/2 +
    (a 0)^2*(c 0)*(c 1)*(w 0)/2 - (a 0)^2*(c 0)*(c 1)*(w 2)/2 + (a 0)*(a 1)*(b 0)^2*(c 2)^2*(w
    0)/2 - (a 0)*(a 1)*(b 0)^2*(c 2)^2*(w 1)/2 - (a 0)*(a 1)*(b 0)^2*(w 0)/2 + (a 0)*(a 1)*(b
    0)^2*(w 1)/2 - (a 0)*(a 1)*(b 0)*(b 2)*(c 0)*(c 2)*(w 0) + (a 0)*(a 1)*(b 0)*(b 2)*(c 0)*(c
    2)*(w 1)/2 + (a 0)*(a 1)*(b 0)*(b 2)*(c 0)*(c 2)*(w 2)/2 - (a 0)*(a 1)*(b 0)*(b 2)*(c 1)*(w
    1)/2 - (a 0)*(a 1)*(b 0)*(b 2)*(c 1)*(w 2)/2 + (a 0)*(a 1)*(b 0)*(c 0)*(w 0) - (a 0)*(a 1)*(b
    0)*(c 0)*(w 1)/2 - (a 0)*(a 1)*(b 0)*(c 0)*(w 2)/2 + (a 0)*(a 1)*(b 0)*(c 1)*(c 2)*(w 1)/2 +
    (a 0)*(a 1)*(b 0)*(c 1)*(c 2)*(w 2)/2 - (a 0)*(a 1)*(b 1)^2*(c 2)^2*(w 0)/2 + (a 0)*(a 1)*(b
    1)^2*(c 2)^2*(w 1)/2 + (a 0)*(a 1)*(b 1)^2*(w 0)/2 - (a 0)*(a 1)*(b 1)^2*(w 1)/2 - (a 0)*(a
    1)*(b 1)*(b 2)*(c 0)*(w 1)/2 - (a 0)*(a 1)*(b 1)*(b 2)*(c 0)*(w 2)/2 + (a 0)*(a 1)*(b 1)*(b
    2)*(c 1)*(c 2)*(w 0) - (a 0)*(a 1)*(b 1)*(b 2)*(c 1)*(c 2)*(w 1)/2 - (a 0)*(a 1)*(b 1)*(b
    2)*(c 1)*(c 2)*(w 2)/2 + (a 0)*(a 1)*(b 1)*(c 0)*(c 2)*(w 1)/2 + (a 0)*(a 1)*(b 1)*(c 0)*(c
    2)*(w 2)/2 - (a 0)*(a 1)*(b 1)*(c 1)*(w 0) + (a 0)*(a 1)*(b 1)*(c 1)*(w 1)/2 + (a 0)*(a 1)*(b
    1)*(c 1)*(w 2)/2 + (a 0)*(a 1)*(b 2)^2*(c 0)^2*(w 0)/2 - (a 0)*(a 1)*(b 2)^2*(c 0)^2*(w 2)/2 -
    (a 0)*(a 1)*(b 2)^2*(c 1)^2*(w 0)/2 + (a 0)*(a 1)*(b 2)^2*(c 1)^2*(w 2)/2 - (a 0)*(a 1)*(c
    0)^2*(w 0)/2 + (a 0)*(a 1)*(c 0)^2*(w 2)/2 + (a 0)*(a 1)*(c 1)^2*(w 0)/2 - (a 0)*(a 1)*(c
    1)^2*(w 2)/2 + (a 0)*(a 2)*(b 0)^2*(c 0)*(w 0)/2 + (a 0)*(a 2)*(b 0)^2*(c 0)*(w 2)/2 - (a
    0)*(a 2)*(b 0)^2*(c 1)*(c 2)*(w 0)/2 + (a 0)*(a 2)*(b 0)^2*(c 1)*(c 2)*(w 1)/2 + (a 0)*(a
    2)*(b 0)*(b 1)*(c 0)*(c 2)*(w 0)/2 - (a 0)*(a 2)*(b 0)*(b 1)*(c 0)*(c 2)*(w 1) + (a 0)*(a
    2)*(b 0)*(b 1)*(c 0)*(c 2)*(w 2)/2 + (a 0)*(a 2)*(b 0)*(b 1)*(c 1)*(w 0)/2 + (a 0)*(a 2)*(b
    0)*(b 1)*(c 1)*(w 2)/2 + (a 0)*(a 2)*(b 0)*(b 2)*(c 0)*(c 1)*(w 0)/2 + (a 0)*(a 2)*(b 0)*(b
    2)*(c 0)*(c 1)*(w 1)/2 - (a 0)*(a 2)*(b 0)*(b 2)*(c 0)*(c 1)*(w 2) + (a 0)*(a 2)*(b 0)*(b
    2)*(c 2)*(w 0)/2 - (a 0)*(a 2)*(b 0)*(b 2)*(c 2)*(w 1)/2 - (a 0)*(a 2)*(b 0)*(c 0)^2*(w 0)/2 -
    (a 0)*(a 2)*(b 0)*(c 0)^2*(w 1)/2 + (a 0)*(a 2)*(b 0)*(c 2)^2*(w 1)/2 + (a 0)*(a 2)*(b 0)*(c
    2)^2*(w 2)/2 - (a 0)*(a 2)*(b 0)*(w 0)/2 - (a 0)*(a 2)*(b 0)*(w 2)/2 - (a 0)*(a 2)*(b 1)^2*(c
    1)*(c 2)*(w 1)/2 + (a 0)*(a 2)*(b 1)^2*(c 1)*(c 2)*(w 2)/2 - (a 0)*(a 2)*(b 1)*(b 2)*(c
    0)^2*(w 0)/2 + (a 0)*(a 2)*(b 1)*(b 2)*(c 0)^2*(w 2)/2 + (a 0)*(a 2)*(b 1)*(b 2)*(c 1)^2*(w
    1)/2 - (a 0)*(a 2)*(b 1)*(b 2)*(c 1)^2*(w 2)/2 + (a 0)*(a 2)*(b 1)*(b 2)*(w 0)/2 - (a 0)*(a
    2)*(b 1)*(b 2)*(w 1)/2 - (a 0)*(a 2)*(b 1)*(c 0)*(c 1)*(w 0)/2 - (a 0)*(a 2)*(b 1)*(c 0)*(c
    1)*(w 1)/2 - (a 0)*(a 2)*(b 1)*(c 2)*(w 0)/2 + (a 0)*(a 2)*(b 1)*(c 2)*(w 1)/2 - (a 0)*(a
    2)*(b 2)^2*(c 0)*(w 1)/2 - (a 0)*(a 2)*(b 2)^2*(c 0)*(w 2)/2 - (a 0)*(a 2)*(b 2)*(c 0)*(c
    2)*(w 0)/2 + (a 0)*(a 2)*(b 2)*(c 0)*(c 2)*(w 2)/2 - (a 0)*(a 2)*(b 2)*(c 1)*(w 0)/2 + (a
    0)*(a 2)*(b 2)*(c 1)*(w 2)/2 + (a 0)*(a 2)*(c 0)*(w 0)/2 + (a 0)*(a 2)*(c 0)*(w 1)/2 + (a
    0)*(a 2)*(c 1)*(c 2)*(w 0)/2 - (a 0)*(a 2)*(c 1)*(c 2)*(w 2)/2 - (a 0)*(b 0)^2*(c 0)*(c 2)*(w
    0)/2 - (a 0)*(b 0)^2*(c 0)*(c 2)*(w 2)/2 + (a 0)*(b 0)^2*(c 1)*(w 0)/2 - (a 0)*(b 0)^2*(c
    1)*(w 1)/2 - (a 0)*(b 0)*(b 1)*(c 0)*(w 0)/2 + (a 0)*(b 0)*(b 1)*(c 0)*(w 1) - (a 0)*(b 0)*(b
    1)*(c 0)*(w 2)/2 - (a 0)*(b 0)*(b 1)*(c 1)*(c 2)*(w 0)/2 - (a 0)*(b 0)*(b 1)*(c 1)*(c 2)*(w
    2)/2 + (a 0)*(b 0)*(b 2)*(c 0)^2*(w 0)/2 + (a 0)*(b 0)*(b 2)*(c 0)^2*(w 1)/2 - (a 0)*(b 0)*(b
    2)*(c 2)^2*(w 0)/2 - (a 0)*(b 0)*(b 2)*(c 2)^2*(w 2)/2 + (a 0)*(b 0)*(b 2)*(w 1)/2 + (a 0)*(b
    0)*(b 2)*(w 2)/2 - (a 0)*(b 0)*(c 0)*(c 1)*(w 0)/2 - (a 0)*(b 0)*(c 0)*(c 1)*(w 1)/2 + (a
    0)*(b 0)*(c 0)*(c 1)*(w 2) + (a 0)*(b 0)*(c 2)*(w 0)/2 - (a 0)*(b 0)*(c 2)*(w 1)/2 + (a 0)*(b
    1)^2*(c 1)*(w 1)/2 - (a 0)*(b 1)^2*(c 1)*(w 2)/2 + (a 0)*(b 1)*(b 2)*(c 0)*(c 1)*(w 0)/2 + (a
    0)*(b 1)*(b 2)*(c 0)*(c 1)*(w 1)/2 - (a 0)*(b 1)*(b 2)*(c 2)*(w 0)/2 + (a 0)*(b 1)*(b 2)*(c
    2)*(w 1)/2 + (a 0)*(b 1)*(c 0)^2*(w 0)/2 - (a 0)*(b 1)*(c 0)^2*(w 2)/2 - (a 0)*(b 1)*(c
    1)^2*(w 1)/2 + (a 0)*(b 1)*(c 1)^2*(w 2)/2 + (a 0)*(b 1)*(c 2)^2*(w 0)/2 - (a 0)*(b 1)*(c
    2)^2*(w 1)/2 + (a 0)*(b 2)^2*(c 0)*(c 2)*(w 0)/2 + (a 0)*(b 2)^2*(c 0)*(c 2)*(w 1)/2 + (a
    0)*(b 2)^2*(c 1)*(w 0)/2 - (a 0)*(b 2)^2*(c 1)*(w 2)/2 - (a 0)*(b 2)*(c 0)*(w 0)/2 + (a 0)*(b
    2)*(c 0)*(w 2)/2 - (a 0)*(b 2)*(c 1)*(c 2)*(w 0)/2 + (a 0)*(b 2)*(c 1)*(c 2)*(w 2)/2 - (a
    0)*(c 0)*(c 2)*(w 1)/2 - (a 0)*(c 0)*(c 2)*(w 2)/2 + (a 1)^2*(b 0)*(b 1)*(c 2)^2*(w 0)/2 - (a
    1)^2*(b 0)*(b 1)*(c 2)^2*(w 1)/2 - (a 1)^2*(b 0)*(b 1)*(w 0)/2 + (a 1)^2*(b 0)*(b 1)*(w 1)/2 -
    (a 1)^2*(b 0)*(b 2)*(c 1)*(c 2)*(w 0)/2 + (a 1)^2*(b 0)*(b 2)*(c 1)*(c 2)*(w 2)/2 + (a 1)^2*(b
    0)*(c 1)*(w 0)/2 - (a 1)^2*(b 0)*(c 1)*(w 2)/2 - (a 1)^2*(b 1)*(b 2)*(c 0)*(c 2)*(w 0)/2 + (a
    1)^2*(b 1)*(b 2)*(c 0)*(c 2)*(w 1)/2 - (a 1)^2*(b 1)*(b 2)*(c 1)*(w 1)/2 - (a 1)^2*(b 1)*(b
    2)*(c 1)*(w 2)/2 + (a 1)^2*(b 1)*(c 0)*(w 0)/2 - (a 1)^2*(b 1)*(c 0)*(w 1)/2 + (a 1)^2*(b
    1)*(c 1)*(c 2)*(w 1)/2 + (a 1)^2*(b 1)*(c 1)*(c 2)*(w 2)/2 + (a 1)^2*(b 2)^2*(c 0)*(c 1)*(w
    0)/2 - (a 1)^2*(b 2)^2*(c 0)*(c 1)*(w 2)/2 - (a 1)^2*(c 0)*(c 1)*(w 0)/2 + (a 1)^2*(c 0)*(c
    1)*(w 2)/2 + (a 1)*(a 2)*(b 0)^2*(c 0)*(c 2)*(w 1)/2 - (a 1)*(a 2)*(b 0)^2*(c 0)*(c 2)*(w 2)/2
    + (a 1)*(a 2)*(b 0)*(b 1)*(c 0)*(w 0)/2 + (a 1)*(a 2)*(b 0)*(b 1)*(c 0)*(w 2)/2 - (a 1)*(a
    2)*(b 0)*(b 1)*(c 1)*(c 2)*(w 0)/2 + (a 1)*(a 2)*(b 0)*(b 1)*(c 1)*(c 2)*(w 1) - (a 1)*(a
    2)*(b 0)*(b 1)*(c 1)*(c 2)*(w 2)/2 - (a 1)*(a 2)*(b 0)*(b 2)*(c 0)^2*(w 1)/2 + (a 1)*(a 2)*(b
    0)*(b 2)*(c 0)^2*(w 2)/2 + (a 1)*(a 2)*(b 0)*(b 2)*(c 1)^2*(w 0)/2 - (a 1)*(a 2)*(b 0)*(b
    2)*(c 1)^2*(w 2)/2 - (a 1)*(a 2)*(b 0)*(b 2)*(w 0)/2 + (a 1)*(a 2)*(b 0)*(b 2)*(w 1)/2 - (a
    1)*(a 2)*(b 0)*(c 0)*(c 1)*(w 0)/2 - (a 1)*(a 2)*(b 0)*(c 0)*(c 1)*(w 1)/2 + (a 1)*(a 2)*(b
    0)*(c 2)*(w 0)/2 - (a 1)*(a 2)*(b 0)*(c 2)*(w 1)/2 + (a 1)*(a 2)*(b 1)^2*(c 0)*(c 2)*(w 0)/2 -
    (a 1)*(a 2)*(b 1)^2*(c 0)*(c 2)*(w 1)/2 + (a 1)*(a 2)*(b 1)^2*(c 1)*(w 0)/2 + (a 1)*(a 2)*(b
    1)^2*(c 1)*(w 2)/2 - (a 1)*(a 2)*(b 1)*(b 2)*(c 0)*(c 1)*(w 0)/2 - (a 1)*(a 2)*(b 1)*(b 2)*(c
    0)*(c 1)*(w 1)/2 + (a 1)*(a 2)*(b 1)*(b 2)*(c 0)*(c 1)*(w 2) + (a 1)*(a 2)*(b 1)*(b 2)*(c
    2)*(w 0)/2 - (a 1)*(a 2)*(b 1)*(b 2)*(c 2)*(w 1)/2 - (a 1)*(a 2)*(b 1)*(c 1)^2*(w 0)/2 - (a
    1)*(a 2)*(b 1)*(c 1)^2*(w 1)/2 + (a 1)*(a 2)*(b 1)*(c 2)^2*(w 1)/2 + (a 1)*(a 2)*(b 1)*(c
    2)^2*(w 2)/2 - (a 1)*(a 2)*(b 1)*(w 0)/2 - (a 1)*(a 2)*(b 1)*(w 2)/2 - (a 1)*(a 2)*(b 2)^2*(c
    1)*(w 1)/2 - (a 1)*(a 2)*(b 2)^2*(c 1)*(w 2)/2 + (a 1)*(a 2)*(b 2)*(c 0)*(w 0)/2 - (a 1)*(a
    2)*(b 2)*(c 0)*(w 2)/2 - (a 1)*(a 2)*(b 2)*(c 1)*(c 2)*(w 0)/2 + (a 1)*(a 2)*(b 2)*(c 1)*(c
    2)*(w 2)/2 - (a 1)*(a 2)*(c 0)*(c 2)*(w 0)/2 + (a 1)*(a 2)*(c 0)*(c 2)*(w 2)/2 + (a 1)*(a
    2)*(c 1)*(w 0)/2 + (a 1)*(a 2)*(c 1)*(w 1)/2 - (a 1)*(b 0)^2*(c 0)*(w 1)/2 + (a 1)*(b 0)^2*(c
    0)*(w 2)/2 - (a 1)*(b 0)*(b 1)*(c 0)*(c 2)*(w 0)/2 - (a 1)*(b 0)*(b 1)*(c 0)*(c 2)*(w 2)/2 +
    (a 1)*(b 0)*(b 1)*(c 1)*(w 0)/2 - (a 1)*(b 0)*(b 1)*(c 1)*(w 1) + (a 1)*(b 0)*(b 1)*(c 1)*(w
    2)/2 + (a 1)*(b 0)*(b 2)*(c 0)*(c 1)*(w 0)/2 + (a 1)*(b 0)*(b 2)*(c 0)*(c 1)*(w 1)/2 + (a
    1)*(b 0)*(b 2)*(c 2)*(w 0)/2 - (a 1)*(b 0)*(b 2)*(c 2)*(w 1)/2 + (a 1)*(b 0)*(c 0)^2*(w 1)/2 -
    (a 1)*(b 0)*(c 0)^2*(w 2)/2 - (a 1)*(b 0)*(c 1)^2*(w 0)/2 + (a 1)*(b 0)*(c 1)^2*(w 2)/2 - (a
    1)*(b 0)*(c 2)^2*(w 0)/2 + (a 1)*(b 0)*(c 2)^2*(w 1)/2 - (a 1)*(b 1)^2*(c 0)*(w 0)/2 + (a
    1)*(b 1)^2*(c 0)*(w 1)/2 - (a 1)*(b 1)^2*(c 1)*(c 2)*(w 0)/2 - (a 1)*(b 1)^2*(c 1)*(c 2)*(w
    2)/2 + (a 1)*(b 1)*(b 2)*(c 1)^2*(w 0)/2 + (a 1)*(b 1)*(b 2)*(c 1)^2*(w 1)/2 - (a 1)*(b 1)*(b
    2)*(c 2)^2*(w 0)/2 - (a 1)*(b 1)*(b 2)*(c 2)^2*(w 2)/2 + (a 1)*(b 1)*(b 2)*(w 1)/2 + (a 1)*(b
    1)*(b 2)*(w 2)/2 + (a 1)*(b 1)*(c 0)*(c 1)*(w 0)/2 + (a 1)*(b 1)*(c 0)*(c 1)*(w 1)/2 - (a
    1)*(b 1)*(c 0)*(c 1)*(w 2) + (a 1)*(b 1)*(c 2)*(w 0)/2 - (a 1)*(b 1)*(c 2)*(w 1)/2 - (a 1)*(b
    2)^2*(c 0)*(w 0)/2 + (a 1)*(b 2)^2*(c 0)*(w 2)/2 + (a 1)*(b 2)^2*(c 1)*(c 2)*(w 0)/2 + (a
    1)*(b 2)^2*(c 1)*(c 2)*(w 1)/2 + (a 1)*(b 2)*(c 0)*(c 2)*(w 0)/2 - (a 1)*(b 2)*(c 0)*(c 2)*(w
    2)/2 - (a 1)*(b 2)*(c 1)*(w 0)/2 + (a 1)*(b 2)*(c 1)*(w 2)/2 - (a 1)*(c 1)*(c 2)*(w 1)/2 - (a
    1)*(c 1)*(c 2)*(w 2)/2 - (a 2)^2*(b 0)^2*(c 0)*(c 1)*(w 1)/2 + (a 2)^2*(b 0)^2*(c 0)*(c 1)*(w
    2)/2 + (a 2)^2*(b 0)*(b 1)*(c 0)^2*(w 1)/2 - (a 2)^2*(b 0)*(b 1)*(c 0)^2*(w 2)/2 - (a 2)^2*(b
    0)*(b 1)*(c 1)^2*(w 1)/2 + (a 2)^2*(b 0)*(b 1)*(c 1)^2*(w 2)/2 + (a 2)^2*(b 0)*(b 2)*(c 0)*(w
    0)/2 + (a 2)^2*(b 0)*(b 2)*(c 0)*(w 2)/2 - (a 2)^2*(b 0)*(c 0)*(c 2)*(w 0)/2 - (a 2)^2*(b
    0)*(c 0)*(c 2)*(w 1)/2 + (a 2)^2*(b 0)*(c 1)*(w 1)/2 - (a 2)^2*(b 0)*(c 1)*(w 2)/2 + (a
    2)^2*(b 1)^2*(c 0)*(c 1)*(w 1)/2 - (a 2)^2*(b 1)^2*(c 0)*(c 1)*(w 2)/2 + (a 2)^2*(b 1)*(b
    2)*(c 1)*(w 0)/2 + (a 2)^2*(b 1)*(b 2)*(c 1)*(w 2)/2 - (a 2)^2*(b 1)*(c 0)*(w 1)/2 + (a
    2)^2*(b 1)*(c 0)*(w 2)/2 - (a 2)^2*(b 1)*(c 1)*(c 2)*(w 0)/2 - (a 2)^2*(b 1)*(c 1)*(c 2)*(w
    1)/2 + (a 2)^2*(b 2)^2*(c 2)*(w 0)/2 - (a 2)^2*(b 2)^2*(c 2)*(w 1)/2 - (a 2)^2*(b 2)*(c
    2)^2*(w 0)/2 + (a 2)^2*(b 2)*(c 2)^2*(w 2)/2 - (a 2)^2*(b 2)*(w 0)/2 - (a 2)^2*(b 2)*(w 2)/2 +
    (a 2)^2*(c 2)*(w 0)/2 + (a 2)^2*(c 2)*(w 1)/2 + (a 2)*(b 0)*(b 2)*(c 0)*(c 2)*(w 1)/2 - (a
    2)*(b 0)*(b 2)*(c 0)*(c 2)*(w 2)/2 - (a 2)*(b 0)*(b 2)*(c 1)*(w 1)/2 + (a 2)*(b 0)*(b 2)*(c
    1)*(w 2)/2 + (a 2)*(b 0)*(c 0)*(w 1)/2 - (a 2)*(b 0)*(c 0)*(w 2)/2 - (a 2)*(b 0)*(c 1)*(c
    2)*(w 1)/2 + (a 2)*(b 0)*(c 1)*(c 2)*(w 2)/2 + (a 2)*(b 1)*(b 2)*(c 0)*(w 1)/2 - (a 2)*(b
    1)*(b 2)*(c 0)*(w 2)/2 + (a 2)*(b 1)*(b 2)*(c 1)*(c 2)*(w 1)/2 - (a 2)*(b 1)*(b 2)*(c 1)*(c
    2)*(w 2)/2 + (a 2)*(b 1)*(c 0)*(c 2)*(w 1)/2 - (a 2)*(b 1)*(c 0)*(c 2)*(w 2)/2 + (a 2)*(b
    1)*(c 1)*(w 1)/2 - (a 2)*(b 1)*(c 1)*(w 2)/2 + (a 2)*(b 2)^2*(c 2)^2*(w 1)/2 - (a 2)*(b
    2)^2*(c 2)^2*(w 2)/2 + (a 2)*(b 2)^2*(w 1)/2 + (a 2)*(b 2)^2*(w 2)/2 - (a 2)*(c 2)^2*(w 1)/2 -
    (a 2)*(c 2)^2*(w 2)/2 - (a 2)*(w 1)/2 + (a 2)*(w 2)/2 + (b 0)^2*(c 0)*(c 1)*(w 1)/2 - (b
    0)^2*(c 0)*(c 1)*(w 2)/2 - (b 0)*(b 1)*(c 0)^2*(w 1)/2 + (b 0)*(b 1)*(c 0)^2*(w 2)/2 + (b
    0)*(b 1)*(c 1)^2*(w 1)/2 - (b 0)*(b 1)*(c 1)^2*(w 2)/2 - (b 0)*(b 2)*(c 0)*(w 0)/2 - (b 0)*(b
    2)*(c 0)*(w 1)/2 + (b 0)*(b 2)*(c 1)*(c 2)*(w 1)/2 - (b 0)*(b 2)*(c 1)*(c 2)*(w 2)/2 + (b
    0)*(c 0)*(c 2)*(w 0)/2 + (b 0)*(c 0)*(c 2)*(w 2)/2 - (b 1)^2*(c 0)*(c 1)*(w 1)/2 + (b 1)^2*(c
    0)*(c 1)*(w 2)/2 - (b 1)*(b 2)*(c 0)*(c 2)*(w 1)/2 + (b 1)*(b 2)*(c 0)*(c 2)*(w 2)/2 - (b
    1)*(b 2)*(c 1)*(w 0)/2 - (b 1)*(b 2)*(c 1)*(w 1)/2 + (b 1)*(c 1)*(c 2)*(w 0)/2 + (b 1)*(c
    1)*(c 2)*(w 2)/2 - (b 2)^2*(c 2)*(w 0)/2 - (b 2)^2*(c 2)*(w 1)/2 + (b 2)*(c 2)^2*(w 0)/2 + (b
    2)*(c 2)^2*(w 2)/2 + (b 2)*(w 0)/2 - (b 2)*(w 2)/2 - (c 2)*(w 0)/2 + (c 2)*(w 1)/2) * hy + ((b
    0)^2*(c 0)*(c 1)*(w 0)*(y 2)/2 - (b 0)^2*(c 0)*(c 1)*(w 0)/2 + (b 0)^2*(c 0)*(c 1)*(w 1)*(y
    2)/2 - (b 0)^2*(c 0)*(c 1)*(w 1)/2 - (b 0)^2*(c 0)*(c 1)*(w 2)*(y 0)/2 - (b 0)^2*(c 0)*(c
    1)*(w 2)*(y 1)/2 + (b 0)^2*(c 0)*(c 1)*(w 2) + (b 0)*(b 1)*(c 0)^2*(w 0)*(y 1)/2 - (b 0)*(b
    1)*(c 0)^2*(w 0)/2 - (b 0)*(b 1)*(c 0)^2*(w 1)*(y 0)/2 - (b 0)*(b 1)*(c 0)^2*(w 1)*(y 2)/2 +
    (b 0)*(b 1)*(c 0)^2*(w 1) + (b 0)*(b 1)*(c 0)^2*(w 2)*(y 1)/2 - (b 0)*(b 1)*(c 0)^2*(w 2)/2 +
    (b 0)*(b 1)*(c 1)^2*(w 0)*(y 1)/2 - (b 0)*(b 1)*(c 1)^2*(w 0)/2 - (b 0)*(b 1)*(c 1)^2*(w 1)*(y
    0)/2 + (b 0)*(b 1)*(c 1)^2*(w 1)*(y 2)/2 - (b 0)*(b 1)*(c 1)^2*(w 2)*(y 1)/2 + (b 0)*(b 1)*(c
    1)^2*(w 2)/2 + (b 0)*(b 1)*(c 2)^2*(w 0)*(y 1)/2 - (b 0)*(b 1)*(c 2)^2*(w 0)/2 - (b 0)*(b
    1)*(c 2)^2*(w 1)*(y 0)/2 + (b 0)*(b 1)*(c 2)^2*(w 1)/2 - (b 0)*(b 1)*(w 0)*(y 1)/2 + (b 0)*(b
    1)*(w 0)/2 + (b 0)*(b 1)*(w 1)*(y 0)/2 - (b 0)*(b 1)*(w 1)/2 - (b 0)*(b 2)*(c 0)*(w 0)*(y 1)/2
    - (b 0)*(b 2)*(c 0)*(w 0)*(y 2)/2 + (b 0)*(b 2)*(c 0)*(w 0)/2 + (b 0)*(b 2)*(c 0)*(w 1)*(y
    0)/2 + (b 0)*(b 2)*(c 0)*(w 2)*(y 0)/2 + (b 0)*(b 2)*(c 1)*(c 2)*(w 1)*(y 2)/2 - (b 0)*(b
    2)*(c 1)*(c 2)*(w 1)/2 - (b 0)*(b 2)*(c 1)*(c 2)*(w 2)*(y 1)/2 + (b 0)*(b 2)*(c 1)*(c 2)*(w
    2)/2 + (b 0)*(c 0)*(c 2)*(w 0)*(y 1)/2 + (b 0)*(c 0)*(c 2)*(w 0)*(y 2)/2 - (b 0)*(c 0)*(c
    2)*(w 0)/2 - (b 0)*(c 0)*(c 2)*(w 1)*(y 0)/2 - (b 0)*(c 0)*(c 2)*(w 2)*(y 0)/2 - (b 0)*(c
    1)*(w 1)*(y 2)/2 + (b 0)*(c 1)*(w 1)/2 + (b 0)*(c 1)*(w 2)*(y 1)/2 - (b 0)*(c 1)*(w 2)/2 + (b
    1)^2*(c 0)*(c 1)*(w 0)*(y 2)/2 - (b 1)^2*(c 0)*(c 1)*(w 0)/2 - (b 1)^2*(c 0)*(c 1)*(w 1)*(y
    2)/2 + (b 1)^2*(c 0)*(c 1)*(w 1)/2 - (b 1)^2*(c 0)*(c 1)*(w 2)*(y 0)/2 + (b 1)^2*(c 0)*(c
    1)*(w 2)*(y 1)/2 - (b 1)*(b 2)*(c 0)*(c 2)*(w 1)*(y 2)/2 + (b 1)*(b 2)*(c 0)*(c 2)*(w 1)/2 +
    (b 1)*(b 2)*(c 0)*(c 2)*(w 2)*(y 1)/2 - (b 1)*(b 2)*(c 0)*(c 2)*(w 2)/2 - (b 1)*(b 2)*(c 1)*(w
    0)*(y 1)/2 - (b 1)*(b 2)*(c 1)*(w 0)*(y 2)/2 + (b 1)*(b 2)*(c 1)*(w 0)/2 + (b 1)*(b 2)*(c
    1)*(w 1)*(y 0)/2 + (b 1)*(b 2)*(c 1)*(w 2)*(y 0)/2 + (b 1)*(c 0)*(w 1)*(y 2)/2 - (b 1)*(c
    0)*(w 1)/2 - (b 1)*(c 0)*(w 2)*(y 1)/2 + (b 1)*(c 0)*(w 2)/2 + (b 1)*(c 1)*(c 2)*(w 0)*(y 1)/2
    + (b 1)*(c 1)*(c 2)*(w 0)*(y 2)/2 - (b 1)*(c 1)*(c 2)*(w 0)/2 - (b 1)*(c 1)*(c 2)*(w 1)*(y
    0)/2 - (b 1)*(c 1)*(c 2)*(w 2)*(y 0)/2 + (b 2)^2*(c 0)*(c 1)*(w 0)*(y 2)/2 - (b 2)^2*(c 0)*(c
    1)*(w 0)/2 - (b 2)^2*(c 0)*(c 1)*(w 2)*(y 0)/2 + (b 2)^2*(c 0)*(c 1)*(w 2)/2 - (b 2)^2*(c
    2)*(w 0)*(y 1)/2 - (b 2)^2*(c 2)*(w 0)*(y 2)/2 + (b 2)^2*(c 2)*(w 0)/2 + (b 2)^2*(c 2)*(w
    1)*(y 0)/2 + (b 2)^2*(c 2)*(w 2)*(y 0)/2 + (b 2)*(c 2)^2*(w 0)*(y 1)/2 + (b 2)*(c 2)^2*(w
    0)*(y 2)/2 - (b 2)*(c 2)^2*(w 0)/2 - (b 2)*(c 2)^2*(w 1)*(y 0)/2 - (b 2)*(c 2)^2*(w 2)*(y 0)/2
    + (b 2)*(w 0)*(y 1)/2 + (b 2)*(w 0)*(y 2)/2 - (b 2)*(w 0)/2 - (b 2)*(w 1)*(y 0)/2 - (b 2)*(w
    2)*(y 0)/2 - (c 0)*(c 1)*(w 0)*(y 2)/2 + (c 0)*(c 1)*(w 0)/2 + (c 0)*(c 1)*(w 2)*(y 0)/2 - (c
    0)*(c 1)*(w 2)/2 - (c 2)*(w 0)*(y 1)/2 - (c 2)*(w 0)*(y 2)/2 + (c 2)*(w 0)/2 + (c 2)*(w 1)*(y
    0)/2 + (c 2)*(w 2)*(y 0)/2) * ha + (-(a 0)*(a 1)*(c 0)^2*(w 0)*(y 1)/2 - (a 0)*(a 1)*(c
    0)^2*(w 0)*(y 2)/2 + (a 0)*(a 1)*(c 0)^2*(w 0) + (a 0)*(a 1)*(c 0)^2*(w 1)*(y 0)/2 - (a 0)*(a
    1)*(c 0)^2*(w 1)/2 + (a 0)*(a 1)*(c 0)^2*(w 2)*(y 0)/2 - (a 0)*(a 1)*(c 0)^2*(w 2)/2 - (a
    0)*(a 1)*(c 1)^2*(w 0)*(y 1)/2 + (a 0)*(a 1)*(c 1)^2*(w 0)*(y 2)/2 + (a 0)*(a 1)*(c 1)^2*(w
    1)*(y 0)/2 - (a 0)*(a 1)*(c 1)^2*(w 1)/2 - (a 0)*(a 1)*(c 1)^2*(w 2)*(y 0)/2 + (a 0)*(a 1)*(c
    1)^2*(w 2)/2 - (a 0)*(a 1)*(c 2)^2*(w 0)*(y 1)/2 + (a 0)*(a 1)*(c 2)^2*(w 0)/2 + (a 0)*(a
    1)*(c 2)^2*(w 1)*(y 0)/2 - (a 0)*(a 1)*(c 2)^2*(w 1)/2 + (a 0)*(a 1)*(w 0)*(y 1)/2 - (a 0)*(a
    1)*(w 0)/2 - (a 0)*(a 1)*(w 1)*(y 0)/2 + (a 0)*(a 1)*(w 1)/2 - (a 0)*(a 2)*(c 0)*(w 0)*(y 1)/2
    + (a 0)*(a 2)*(c 0)*(w 1)*(y 0)/2 + (a 0)*(a 2)*(c 0)*(w 1)*(y 2)/2 - (a 0)*(a 2)*(c 0)*(w
    1)/2 - (a 0)*(a 2)*(c 0)*(w 2)*(y 1)/2 + (a 0)*(a 2)*(c 1)*(c 2)*(w 0)*(y 2)/2 - (a 0)*(a
    2)*(c 1)*(c 2)*(w 0)/2 - (a 0)*(a 2)*(c 1)*(c 2)*(w 2)*(y 0)/2 + (a 0)*(a 2)*(c 1)*(c 2)*(w
    2)/2 + (a 0)*(c 0)*(c 2)*(w 0)*(y 1)/2 - (a 0)*(c 0)*(c 2)*(w 1)*(y 0)/2 - (a 0)*(c 0)*(c
    2)*(w 1)*(y 2)/2 + (a 0)*(c 0)*(c 2)*(w 1)/2 + (a 0)*(c 0)*(c 2)*(w 2)*(y 1)/2 - (a 0)*(c
    1)*(w 0)*(y 2)/2 + (a 0)*(c 1)*(w 0)/2 + (a 0)*(c 1)*(w 2)*(y 0)/2 - (a 0)*(c 1)*(w 2)/2 - (a
    1)^2*(c 0)*(c 1)*(w 0)*(y 2) + (a 1)^2*(c 0)*(c 1)*(w 0) + (a 1)^2*(c 0)*(c 1)*(w 2)*(y 0) -
    (a 1)^2*(c 0)*(c 1)*(w 2) - (a 1)*(a 2)*(c 0)*(c 2)*(w 0)*(y 2)/2 + (a 1)*(a 2)*(c 0)*(c 2)*(w
    0)/2 + (a 1)*(a 2)*(c 0)*(c 2)*(w 2)*(y 0)/2 - (a 1)*(a 2)*(c 0)*(c 2)*(w 2)/2 - (a 1)*(a
    2)*(c 1)*(w 0)*(y 1)/2 + (a 1)*(a 2)*(c 1)*(w 1)*(y 0)/2 + (a 1)*(a 2)*(c 1)*(w 1)*(y 2)/2 -
    (a 1)*(a 2)*(c 1)*(w 1)/2 - (a 1)*(a 2)*(c 1)*(w 2)*(y 1)/2 + (a 1)*(c 0)*(w 0)*(y 2)/2 - (a
    1)*(c 0)*(w 0)/2 - (a 1)*(c 0)*(w 2)*(y 0)/2 + (a 1)*(c 0)*(w 2)/2 + (a 1)*(c 1)*(c 2)*(w
    0)*(y 1)/2 - (a 1)*(c 1)*(c 2)*(w 1)*(y 0)/2 - (a 1)*(c 1)*(c 2)*(w 1)*(y 2)/2 + (a 1)*(c
    1)*(c 2)*(w 1)/2 + (a 1)*(c 1)*(c 2)*(w 2)*(y 1)/2 - (a 2)^2*(c 0)*(c 1)*(w 0)*(y 2)/2 + (a
    2)^2*(c 0)*(c 1)*(w 0)/2 + (a 2)^2*(c 0)*(c 1)*(w 2)*(y 0)/2 - (a 2)^2*(c 0)*(c 1)*(w 2)/2 -
    (a 2)^2*(c 2)*(w 0)*(y 1)/2 + (a 2)^2*(c 2)*(w 1)*(y 0)/2 + (a 2)^2*(c 2)*(w 1)*(y 2)/2 - (a
    2)^2*(c 2)*(w 1)/2 - (a 2)^2*(c 2)*(w 2)*(y 1)/2 + (a 2)*(c 2)^2*(w 0)*(y 1)/2 - (a 2)*(c
    2)^2*(w 1)*(y 0)/2 - (a 2)*(c 2)^2*(w 1)*(y 2)/2 + (a 2)*(c 2)^2*(w 1)/2 + (a 2)*(c 2)^2*(w
    2)*(y 1)/2 + (a 2)*(w 0)*(y 1)/2 - (a 2)*(w 1)*(y 0)/2 - (a 2)*(w 1)*(y 2)/2 + (a 2)*(w 1)/2 +
    (a 2)*(w 2)*(y 1)/2 + (c 0)*(c 1)*(w 0)*(y 2)/2 - (c 0)*(c 1)*(w 0)/2 - (c 0)*(c 1)*(w 2)*(y
    0)/2 + (c 0)*(c 1)*(w 2)/2 - (c 2)*(w 0)*(y 1)/2 + (c 2)*(w 1)*(y 0)/2 + (c 2)*(w 1)*(y 2)/2 -
    (c 2)*(w 1)/2 - (c 2)*(w 2)*(y 1)/2) * hb + ((a 0)*(a 1)*(b 1)^2*(w 0)*(y 1) - (a 0)*(a 1)*(b
    1)^2*(w 0) - (a 0)*(a 1)*(b 1)^2*(w 1)*(y 0) + (a 0)*(a 1)*(b 1)^2*(w 1) + (a 0)*(a 1)*(b
    2)^2*(w 0)*(y 1)/2 - (a 0)*(a 1)*(b 2)^2*(w 0)/2 - (a 0)*(a 1)*(b 2)^2*(w 1)*(y 0)/2 + (a
    0)*(a 1)*(b 2)^2*(w 1)/2 - (a 0)*(a 1)*(w 0)*(y 1)/2 + (a 0)*(a 1)*(w 0)/2 + (a 0)*(a 1)*(w
    1)*(y 0)/2 - (a 0)*(a 1)*(w 1)/2 + (a 0)*(a 2)*(b 0)*(w 0)*(y 2)/2 + (a 0)*(a 2)*(b 0)*(w
    1)*(y 2)/2 - (a 0)*(a 2)*(b 0)*(w 2)*(y 0)/2 - (a 0)*(a 2)*(b 0)*(w 2)*(y 1)/2 + (a 0)*(a
    2)*(b 0)*(w 2)/2 + (a 0)*(a 2)*(b 1)*(b 2)*(w 0)*(y 1)/2 - (a 0)*(a 2)*(b 1)*(b 2)*(w 0)/2 -
    (a 0)*(a 2)*(b 1)*(b 2)*(w 1)*(y 0)/2 + (a 0)*(a 2)*(b 1)*(b 2)*(w 1)/2 - (a 0)*(b 0)*(b 2)*(w
    0)*(y 2)/2 - (a 0)*(b 0)*(b 2)*(w 1)*(y 2)/2 + (a 0)*(b 0)*(b 2)*(w 2)*(y 0)/2 + (a 0)*(b
    0)*(b 2)*(w 2)*(y 1)/2 - (a 0)*(b 0)*(b 2)*(w 2)/2 - (a 0)*(b 1)*(w 0)*(y 1)/2 + (a 0)*(b
    1)*(w 0)/2 + (a 0)*(b 1)*(w 1)*(y 0)/2 - (a 0)*(b 1)*(w 1)/2 - (a 1)^2*(b 0)*(b 1)*(w 0)*(y 1)
    + (a 1)^2*(b 0)*(b 1)*(w 0) + (a 1)^2*(b 0)*(b 1)*(w 1)*(y 0) - (a 1)^2*(b 0)*(b 1)*(w 1) - (a
    1)*(a 2)*(b 0)*(b 2)*(w 0)*(y 1)/2 + (a 1)*(a 2)*(b 0)*(b 2)*(w 0)/2 + (a 1)*(a 2)*(b 0)*(b
    2)*(w 1)*(y 0)/2 - (a 1)*(a 2)*(b 0)*(b 2)*(w 1)/2 + (a 1)*(a 2)*(b 1)*(w 0)*(y 2)/2 + (a
    1)*(a 2)*(b 1)*(w 1)*(y 2)/2 - (a 1)*(a 2)*(b 1)*(w 2)*(y 0)/2 - (a 1)*(a 2)*(b 1)*(w 2)*(y
    1)/2 + (a 1)*(a 2)*(b 1)*(w 2)/2 + (a 1)*(b 0)*(w 0)*(y 1)/2 - (a 1)*(b 0)*(w 0)/2 - (a 1)*(b
    0)*(w 1)*(y 0)/2 + (a 1)*(b 0)*(w 1)/2 - (a 1)*(b 1)*(b 2)*(w 0)*(y 2)/2 - (a 1)*(b 1)*(b
    2)*(w 1)*(y 2)/2 + (a 1)*(b 1)*(b 2)*(w 2)*(y 0)/2 + (a 1)*(b 1)*(b 2)*(w 2)*(y 1)/2 - (a
    1)*(b 1)*(b 2)*(w 2)/2 - (a 2)^2*(b 0)*(b 1)*(w 0)*(y 1)/2 + (a 2)^2*(b 0)*(b 1)*(w 0)/2 + (a
    2)^2*(b 0)*(b 1)*(w 1)*(y 0)/2 - (a 2)^2*(b 0)*(b 1)*(w 1)/2 + (a 2)^2*(b 2)*(w 0)*(y 2)/2 +
    (a 2)^2*(b 2)*(w 1)*(y 2)/2 - (a 2)^2*(b 2)*(w 2)*(y 0)/2 - (a 2)^2*(b 2)*(w 2)*(y 1)/2 + (a
    2)^2*(b 2)*(w 2)/2 - (a 2)*(b 2)^2*(w 0)*(y 2)/2 - (a 2)*(b 2)^2*(w 1)*(y 2)/2 + (a 2)*(b
    2)^2*(w 2)*(y 0)/2 + (a 2)*(b 2)^2*(w 2)*(y 1)/2 - (a 2)*(b 2)^2*(w 2)/2 - (a 2)*(w 0)*(y 2)/2
    - (a 2)*(w 1)*(y 2)/2 + (a 2)*(w 2)*(y 0)/2 + (a 2)*(w 2)*(y 1)/2 - (a 2)*(w 2)/2 + (b 0)*(b
    1)*(w 0)*(y 1)/2 - (b 0)*(b 1)*(w 0)/2 - (b 0)*(b 1)*(w 1)*(y 0)/2 + (b 0)*(b 1)*(w 1)/2 + (b
    2)*(w 0)*(y 2)/2 + (b 2)*(w 1)*(y 2)/2 - (b 2)*(w 2)*(y 0)/2 - (b 2)*(w 2)*(y 1)/2 + (b 2)*(w
    2)/2) * hc

end Identities

end GWMemoir
