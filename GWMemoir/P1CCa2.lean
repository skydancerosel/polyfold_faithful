import GWMemoir.P1CCa1

/-!
# The changes of the three spheres of the corner chart, and the data of its two necks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.2, Lemmas 3.14–3.17, for
the transitions between the corner charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near the points `a₁ = a₂ = 0`.

The domain of the corner chart is the chain `A – B – C`.  In the coordinate `y` of `A` the
forgetful domain over `(a₁, a₂)`, `cᵢ = c(aᵢ)`, `p = c₁c₂`, is a sphere with the marked points
`z_k : y = c₁`, `z_i : y = p`, `z_j : y = −ip`.  The Möbius maps that carry the marked points of one
such sphere to those of another are

  `D_A(y) = (y + p²S)/(A + By)`,  `S = iB/E`,  `E = A + (1 − i)Bp`,

with the two parameters `A ≠ 0`, `B`; the new `c`-parameters are
`c₁U/(A + Bc₁)` and `c₂(A + Bc₁)/(UE)`, `U = 1 + c₁c₂²S`.  In the coordinates of `B` and `C` the
map is `D_B(w) = D_A(c₁w)/c₁^{new}` and `D_C(t) = c₂^{new}/D_B(c₂/t)`; over `a₁ = a₂ = 0` both are the
identity.  **At each of the two nodes the pair of maps has the form of the one-node neck data**
(`p1ccNk`), with the other gluing parameter among the parameters:

* node `A ∼ B`: `κ₁ = c₁c₂²S`, `κ₂ = B/A`, `Q₊ = 1/A`, `Q₋ = U/(1 + (B/A)c₁)`;
* node `B ∼ C`: `κ₁ = c₁c₂S`, `κ₂ = Bc₁/A`, `Q₊ = (A + Bc₁)/(AU)`, `Q₋ = A/E`.

The algebraic identities hold for arbitrary constants `m`, `k` in the place of `i`, `1 − i`.

## Main results

* `p1ccE`, `p1ccS`, `p1ccU`, `p1ccC1`, `p1ccC2`; **`p1cc_invol`**: `(c₁, c₂, A, B) ↦
  (c₁^{new}, c₂^{new}, 1/A, −B/A)` is an involution.
* `p1ccDA`, `p1ccDB`, `p1ccDC` and their relations and values at the marked points.
* **`p1cc_nk1`**, **`p1cc_nk2`**: the data `p1ccNk` of the two necks.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

/-! ## 1. The rational functions -/

section Alg

variable (m k c1 c2 A B : ℂ)

/-- `E = A + kBc₁c₂`. -/
def p1ccE : ℂ := A + k * B * (c1 * c2)

/-- `S = mB/E`. -/
def p1ccS : ℂ := m * B / p1ccE k c1 c2 A B

/-- `U = 1 + c₁c₂²S`. -/
def p1ccU : ℂ := 1 + c1 * c2 ^ 2 * p1ccS m k c1 c2 A B

/-- The new first parameter `c₁U/(A + Bc₁)`. -/
def p1ccC1 : ℂ := p1ccU m k c1 c2 A B / (A + B * c1) * c1

/-- The new second parameter `c₂(A + Bc₁)/(UE)`. -/
def p1ccC2 : ℂ := (A + B * c1) / (p1ccU m k c1 c2 A B * p1ccE k c1 c2 A B) * c2

/-- **The open set of parameters** on which all denominators, also those of the inverse, are
different from `0`. -/
structure p1ccOk : Prop where
  A_ne : A ≠ 0
  E_ne : p1ccE k c1 c2 A B ≠ 0
  U_ne : p1ccU m k c1 c2 A B ≠ 0
  F_ne : A + B * c1 ≠ 0
  X_ne : A - (p1ccU m k c1 c2 A B - 1) * (B * c1) ≠ 0

variable {m k c1 c2 A B}

/-- `c₁^{new} c₂^{new} = c₁c₂/E`. -/
lemma p1cc_C1_C2 (h : p1ccOk m k c1 c2 A B) :
    p1ccC1 m k c1 c2 A B * p1ccC2 m k c1 c2 A B = c1 * c2 / p1ccE k c1 c2 A B := by
  have := h.E_ne; have := h.U_ne; have := h.F_ne
  rw [p1ccC1, p1ccC2]; field_simp

/-- `E^{new} = 1/E`. -/
lemma p1cc_E_new (h : p1ccOk m k c1 c2 A B) :
    p1ccE k (p1ccC1 m k c1 c2 A B) (p1ccC2 m k c1 c2 A B) (1 / A) (-B / A) =
      1 / p1ccE k c1 c2 A B := by
  have h1 := h.E_ne; have := h.A_ne
  have e : k * B * (c1 * c2) = p1ccE k c1 c2 A B - A := by rw [p1ccE]; ring
  rw [p1ccE, p1cc_C1_C2 h]
  field_simp
  linear_combination -e

/-- `S^{new} = −ES/A · E`: the constant of the inverse. -/
lemma p1cc_S_new (h : p1ccOk m k c1 c2 A B) :
    p1ccS m k (p1ccC1 m k c1 c2 A B) (p1ccC2 m k c1 c2 A B) (1 / A) (-B / A) =
      -(m * B) / A * p1ccE k c1 c2 A B := by
  have := h.E_ne; have := h.A_ne
  rw [p1ccS, p1cc_E_new h]; field_simp

/-- `U^{new} = (A − (U − 1)Bc₁)/(UA)`. -/
lemma p1cc_U_new (h : p1ccOk m k c1 c2 A B) :
    p1ccU m k (p1ccC1 m k c1 c2 A B) (p1ccC2 m k c1 c2 A B) (1 / A) (-B / A) =
      (A - (p1ccU m k c1 c2 A B - 1) * (B * c1)) / (p1ccU m k c1 c2 A B * A) := by
  have hE := h.E_ne; have hA := h.A_ne; have hU := h.U_ne; have hF := h.F_ne
  have e : c1 * c2 ^ 2 * (m * B) = (p1ccU m k c1 c2 A B - 1) * p1ccE k c1 c2 A B := by
    rw [p1ccU, p1ccS]; field_simp; ring
  have e2 : p1ccC1 m k c1 c2 A B * p1ccC2 m k c1 c2 A B ^ 2 =
      c1 * c2 ^ 2 * (A + B * c1) / (p1ccU m k c1 c2 A B * p1ccE k c1 c2 A B ^ 2) := by
    rw [pow_two, ← mul_assoc, p1cc_C1_C2 h, p1ccC2]; field_simp
  rw [p1ccU, p1cc_S_new h, e2]
  field_simp
  linear_combination (-(A + B * c1)) * e

/-- **The involution** `(c₁, c₂, A, B) ↦ (c₁^{new}, c₂^{new}, 1/A, −B/A)`. -/
theorem p1cc_invol (h : p1ccOk m k c1 c2 A B) :
    p1ccC1 m k (p1ccC1 m k c1 c2 A B) (p1ccC2 m k c1 c2 A B) (1 / A) (-B / A) = c1 ∧
      p1ccC2 m k (p1ccC1 m k c1 c2 A B) (p1ccC2 m k c1 c2 A B) (1 / A) (-B / A) = c2 := by
  have hE := h.E_ne; have hA := h.A_ne; have hU := h.U_ne; have hF := h.F_ne; have hX := h.X_ne
  have eF : 1 / A + -B / A * p1ccC1 m k c1 c2 A B =
      (A - (p1ccU m k c1 c2 A B - 1) * (B * c1)) / (A * (A + B * c1)) := by
    rw [p1ccC1]; field_simp; ring
  constructor
  · conv_lhs => rw [p1ccC1, p1cc_U_new h, eF]
    rw [p1ccC1]
    generalize A - (p1ccU m k c1 c2 A B - 1) * (B * c1) = X at hX
    field_simp
  · conv_lhs => rw [p1ccC2, p1cc_U_new h, p1cc_E_new h, eF]
    rw [p1ccC2]
    generalize A - (p1ccU m k c1 c2 A B - 1) * (B * c1) = X at hX
    field_simp

/-- The inverse parameters lie in the open set again. -/
theorem p1ccOk.inv (h : p1ccOk m k c1 c2 A B) :
    p1ccOk m k (p1ccC1 m k c1 c2 A B) (p1ccC2 m k c1 c2 A B) (1 / A) (-B / A) := by
  have hE := h.E_ne; have hA := h.A_ne; have hU := h.U_ne; have hF := h.F_ne; have hX := h.X_ne
  refine ⟨one_div_ne_zero hA, ?_, ?_, ?_, ?_⟩
  · rw [p1cc_E_new h]; exact one_div_ne_zero hE
  · rw [p1cc_U_new h]; exact div_ne_zero hX (mul_ne_zero hU hA)
  · have eF : 1 / A + -B / A * p1ccC1 m k c1 c2 A B =
        (A - (p1ccU m k c1 c2 A B - 1) * (B * c1)) / (A * (A + B * c1)) := by
      rw [p1ccC1]; field_simp; ring
    rw [eF]; exact div_ne_zero hX (mul_ne_zero hA hF)
  · have e : 1 / A -
        (p1ccU m k (p1ccC1 m k c1 c2 A B) (p1ccC2 m k c1 c2 A B) (1 / A) (-B / A) - 1) *
          (-B / A * p1ccC1 m k c1 c2 A B) =
          (A - (p1ccU m k c1 c2 A B - 1) * (B * c1)) / (A * A) := by
      rw [p1cc_U_new h, p1ccC1]; field_simp; ring
    rw [e]; exact div_ne_zero hX (mul_ne_zero hA hA)

/-- `p²S` of the inverse is `−p²S/A`. -/
lemma p1cc_e_new (h : p1ccOk m k c1 c2 A B) :
    (p1ccC1 m k c1 c2 A B * p1ccC2 m k c1 c2 A B) ^ 2 *
      p1ccS m k (p1ccC1 m k c1 c2 A B) (p1ccC2 m k c1 c2 A B) (1 / A) (-B / A) =
      -((c1 * c2) ^ 2 * p1ccS m k c1 c2 A B) / A := by
  have := h.E_ne; have := h.A_ne
  rw [p1cc_C1_C2 h, p1cc_S_new h, p1ccS]; field_simp

/-- Over `c₁ = 0` or `c₂ = 0`: `U = 1`, `E = A`. -/
lemma p1ccE_zero (h : c1 * c2 = 0) : p1ccE k c1 c2 A B = A := by rw [p1ccE, h]; ring

lemma p1ccU_zero (h : c1 * c2 = 0) : p1ccU m k c1 c2 A B = 1 := by
  rw [p1ccU, show c1 * c2 ^ 2 = c1 * c2 * c2 by ring, h]; ring

lemma p1ccOk_zero (hA : A ≠ 0) : p1ccOk m k 0 0 A B :=
  ⟨hA, by rw [p1ccE_zero (by simp)]; exact hA, by rw [p1ccU_zero (by simp)]; exact one_ne_zero,
    by simpa using hA, by simpa using hA⟩

/-! ## 2. The three maps in coordinates -/

variable (m k c1 c2 A B)

/-- **The map of `A`**, `D_A(y) = (y + p²S)/(A + By)`. -/
def p1ccDA (y : ℂ) : ℂ := (y + (c1 * c2) ^ 2 * p1ccS m k c1 c2 A B) / (A + B * y)

/-- **The map of `B`**, `D_B(w) = (A + Bc₁)(w + c₁c₂²S)/((A + Bc₁w)U)`. -/
def p1ccDB (w : ℂ) : ℂ :=
  (A + B * c1) * (w + c1 * c2 ^ 2 * p1ccS m k c1 c2 A B) /
    ((A + B * c1 * w) * p1ccU m k c1 c2 A B)

/-- **The map of `C`**, `D_C(t) = (At + Bp)/((1 + pSt)E)`. -/
def p1ccDC (t : ℂ) : ℂ :=
  (A * t + B * (c1 * c2)) / ((1 + c1 * c2 * p1ccS m k c1 c2 A B * t) * p1ccE k c1 c2 A B)

variable {m k c1 c2 A B}

/-- **At the node `A ∼ B`**: `D_A(c₁w) = c₁^{new} D_B(w)`. -/
theorem p1cc_DA_DB (h : p1ccOk m k c1 c2 A B) {w : ℂ} (hw : A + B * c1 * w ≠ 0) :
    p1ccDA m k c1 c2 A B (c1 * w) = p1ccC1 m k c1 c2 A B * p1ccDB m k c1 c2 A B w := by
  have hU := h.U_ne; have hF := h.F_ne
  rw [p1ccDA, p1ccDB, p1ccC1, ← mul_assoc B]
  generalize A + B * c1 * w = X at hw
  generalize A + B * c1 = F at hF
  field_simp

/-- **At the node `B ∼ C`**: `D_B(w) D_C(c₂/w) = c₂^{new}`. -/
theorem p1cc_DB_DC (h : p1ccOk m k c1 c2 A B) {w : ℂ} (hw0 : w ≠ 0) (hw : A + B * c1 * w ≠ 0)
    (hw2 : w + c1 * c2 ^ 2 * p1ccS m k c1 c2 A B ≠ 0) :
    p1ccDB m k c1 c2 A B w * p1ccDC m k c1 c2 A B (c2 / w) = p1ccC2 m k c1 c2 A B := by
  have hU := h.U_ne; have hF := h.F_ne; have hE := h.E_ne
  have e1 : A * (c2 / w) + B * (c1 * c2) = c2 * (A + B * c1 * w) / w := by field_simp
  have e2 : 1 + c1 * c2 * p1ccS m k c1 c2 A B * (c2 / w) =
      (w + c1 * c2 ^ 2 * p1ccS m k c1 c2 A B) / w := by field_simp
  rw [p1ccDC, e1, e2, p1ccDB, p1ccC2]; field_simp

/-- `D_B` fixes the marked point `z_k`. -/
theorem p1cc_DB_one (h : p1ccOk m k c1 c2 A B) : p1ccDB m k c1 c2 A B 1 = 1 := by
  have hU := h.U_ne; have hF := h.F_ne
  rw [p1ccDB, mul_one, show 1 + c1 * c2 ^ 2 * p1ccS m k c1 c2 A B = p1ccU m k c1 c2 A B from rfl,
    div_self (mul_ne_zero hF hU)]

/-- `D_C` fixes `z_i`, when `m + k = 1`. -/
theorem p1cc_DC_one (h : p1ccOk m k c1 c2 A B) (hmk : m + k = 1)
    (h1 : 1 + c1 * c2 * p1ccS m k c1 c2 A B ≠ 0) : p1ccDC m k c1 c2 A B 1 = 1 := by
  have hE := h.E_ne
  have e : (1 + c1 * c2 * p1ccS m k c1 c2 A B) * p1ccE k c1 c2 A B = A + B * (c1 * c2) := by
    rw [add_mul, p1ccS, mul_assoc, div_mul_cancel₀ _ hE, p1ccE]
    linear_combination (B * (c1 * c2)) * hmk
  rw [p1ccDC, mul_one, mul_one, div_eq_one_iff_eq (mul_ne_zero h1 hE), e]

/-- `D_C` fixes `z_j = i`, when `m = i`, `k = 1 − i`. -/
theorem p1cc_DC_I (h : p1ccOk Complex.I (1 - Complex.I) c1 c2 A B)
    (h1 : 1 + c1 * c2 * p1ccS Complex.I (1 - Complex.I) c1 c2 A B * Complex.I ≠ 0) :
    p1ccDC Complex.I (1 - Complex.I) c1 c2 A B Complex.I = Complex.I := by
  have hE := h.E_ne
  have e : (1 + c1 * c2 * p1ccS Complex.I (1 - Complex.I) c1 c2 A B * Complex.I) *
      p1ccE (1 - Complex.I) c1 c2 A B = A - B * (c1 * c2) * Complex.I := by
    have e0 : p1ccS Complex.I (1 - Complex.I) c1 c2 A B * p1ccE (1 - Complex.I) c1 c2 A B =
        Complex.I * B := by rw [p1ccS, div_mul_cancel₀ _ hE]
    have e1 : (1 + c1 * c2 * p1ccS Complex.I (1 - Complex.I) c1 c2 A B * Complex.I) *
        p1ccE (1 - Complex.I) c1 c2 A B = p1ccE (1 - Complex.I) c1 c2 A B + c1 * c2 * Complex.I *
        (p1ccS Complex.I (1 - Complex.I) c1 c2 A B * p1ccE (1 - Complex.I) c1 c2 A B) := by ring
    rw [e1, e0, p1ccE]
    linear_combination (B * (c1 * c2)) * Complex.I_sq
  rw [p1ccDC, div_eq_iff (mul_ne_zero h1 hE), e]
  linear_combination (B * (c1 * c2)) * Complex.I_sq

/-- Over `c₁c₂ = 0` the map of `C` is the identity, up to the factor `1`. -/
theorem p1cc_DC_zero (hA : A ≠ 0) (h : c1 * c2 = 0) (t : ℂ) : p1ccDC m k c1 c2 A B t = t := by
  rw [p1ccDC, p1ccE_zero h, h]; field_simp; ring

/-- Over `c₁ = 0` the map of `B` is the identity. -/
theorem p1cc_DB_zero (hA : A ≠ 0) (w : ℂ) : p1ccDB m k 0 c2 A B w = w := by
  rw [p1ccDB, p1ccU_zero (by simp)]
  simp only [mul_zero, zero_mul, add_zero, mul_one]
  rw [mul_div_cancel_left₀ _ hA]

/-- Over `c₁c₂ = 0` the map of `A` is `y ↦ y/(A + By)`. -/
theorem p1cc_DA_zero (h : c1 * c2 = 0) (y : ℂ) : p1ccDA m k c1 c2 A B y = y / (A + B * y) := by
  rw [p1ccDA, h]; ring

/-- **The inverse map of `A`** has the parameters `1/A`, `−B/A`. -/
theorem p1cc_DA_inv (h : p1ccOk m k c1 c2 A B) {y : ℂ} (hy : A + B * y ≠ 0)
    (hd : A - B * ((c1 * c2) ^ 2 * p1ccS m k c1 c2 A B) ≠ 0) :
    p1ccDA m k (p1ccC1 m k c1 c2 A B) (p1ccC2 m k c1 c2 A B) (1 / A) (-B / A)
      (p1ccDA m k c1 c2 A B y) = y := by
  have hA := h.A_ne
  set e := (c1 * c2) ^ 2 * p1ccS m k c1 c2 A B with he
  have h1 : 1 / A + -B / A * p1ccDA m k c1 c2 A B y = (A - B * e) / (A * (A + B * y)) := by
    rw [p1ccDA, ← he]; field_simp; ring
  have h2 : p1ccDA m k c1 c2 A B y + -e / A = y * (A - B * e) / (A * (A + B * y)) := by
    rw [p1ccDA, ← he, div_add_div _ _ hy hA, div_eq_div_iff (mul_ne_zero hy hA)
      (mul_ne_zero hA hy)]
    ring
  rw [p1ccDA, p1cc_e_new h, ← he, h1, h2]
  generalize A - B * e = X at hd
  generalize A + B * y = F at hy
  field_simp

end Alg

/-! ## 3. The data of the two necks -/

section Necks

variable (m k : ℂ)

/-- The parameters `(a₁, (a₂, A, B))` of the node `A ∼ B`. -/
abbrev p1ccPar : Type := ℂ × ℂ × ℂ

/-- The open set of parameters at the node `A ∼ B`. -/
def p1ccU1 : Set (ℂ × p1ccPar) :=
  {q | p1ccOk m k (sdnl_cZ q.1) (sdnl_cZ q.2.1) q.2.2.1 q.2.2.2}

/-- The open set of parameters `(a₂, (a₁, A, B))` at the node `B ∼ C`. -/
def p1ccU2 : Set (ℂ × p1ccPar) :=
  {q | p1ccOk m k (sdnl_cZ q.2.1) (sdnl_cZ q.1) q.2.2.1 q.2.2.2}

/-- Exchange of the two gluing parameters. -/
def p1ccSw (q : ℂ × p1ccPar) : ℂ × p1ccPar := (q.2.1, q.1, q.2.2)

lemma p1ccSw_contDiff : ContDiff ℝ ∞ p1ccSw :=
  (contDiff_fst.comp contDiff_snd).prodMk (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))

lemma p1cc_mem_U2 {q : ℂ × p1ccPar} : q ∈ p1ccU2 m k ↔ p1ccSw q ∈ p1ccU1 m k := Iff.rfl

/-- `κ₁ = c₁c₂²S` at `A ∼ B`. -/
def p1ccK11 (q : ℂ × p1ccPar) : ℂ :=
  sdnl_cZ q.1 * sdnl_cZ q.2.1 ^ 2 * p1ccS m k (sdnl_cZ q.1) (sdnl_cZ q.2.1) q.2.2.1 q.2.2.2

/-- `κ₂ = B/A` at `A ∼ B`. -/
def p1ccK12 (q : ℂ × p1ccPar) : ℂ := q.2.2.2 / q.2.2.1

/-- `Q₊ = 1/A` at `A ∼ B`. -/
def p1ccQp1 (q : ℂ × p1ccPar) : ℂ := 1 / q.2.2.1

/-- `Q₋ = U/(1 + (B/A)c₁)` at `A ∼ B`. -/
def p1ccQm1 (q : ℂ × p1ccPar) : ℂ :=
  p1ccU m k (sdnl_cZ q.1) (sdnl_cZ q.2.1) q.2.2.1 q.2.2.2 * q.2.2.1 /
    (q.2.2.1 + q.2.2.2 * sdnl_cZ q.1)

/-- `κ₁ = c₁c₂S` at `B ∼ C`. -/
def p1ccK21 (q : ℂ × p1ccPar) : ℂ :=
  sdnl_cZ q.2.1 * sdnl_cZ q.1 * p1ccS m k (sdnl_cZ q.2.1) (sdnl_cZ q.1) q.2.2.1 q.2.2.2

/-- `κ₂ = Bc₁/A` at `B ∼ C`. -/
def p1ccK22 (q : ℂ × p1ccPar) : ℂ := q.2.2.2 * sdnl_cZ q.2.1 / q.2.2.1

/-- `Q₊ = (A + Bc₁)/(AU)` at `B ∼ C`. -/
def p1ccQp2 (q : ℂ × p1ccPar) : ℂ :=
  (q.2.2.1 + q.2.2.2 * sdnl_cZ q.2.1) /
    (q.2.2.1 * p1ccU m k (sdnl_cZ q.2.1) (sdnl_cZ q.1) q.2.2.1 q.2.2.2)

/-- `Q₋ = A/E` at `B ∼ C`. -/
def p1ccQm2 (q : ℂ × p1ccPar) : ℂ :=
  q.2.2.1 / p1ccE k (sdnl_cZ q.2.1) (sdnl_cZ q.1) q.2.2.1 q.2.2.2

/-- `Q₊Q₋c₁ = c₁^{new}` at `A ∼ B`. -/
lemma p1cc_Q1 {q : ℂ × p1ccPar} (h : q ∈ p1ccU1 m k) :
    p1ccQp1 q * p1ccQm1 m k q * sdnl_cZ q.1 =
      p1ccC1 m k (sdnl_cZ q.1) (sdnl_cZ q.2.1) q.2.2.1 q.2.2.2 := by
  have := p1ccOk.A_ne h; have := p1ccOk.F_ne h
  rw [p1ccQp1, p1ccQm1, p1ccC1]; field_simp

/-- `Q₊Q₋c₂ = c₂^{new}` at `B ∼ C`. -/
lemma p1cc_Q2 {q : ℂ × p1ccPar} (h : q ∈ p1ccU2 m k) :
    p1ccQp2 m k q * p1ccQm2 k q * sdnl_cZ q.1 =
      p1ccC2 m k (sdnl_cZ q.2.1) (sdnl_cZ q.1) q.2.2.1 q.2.2.2 := by
  have := p1ccOk.A_ne h; have := p1ccOk.F_ne h; have := p1ccOk.E_ne h; have := p1ccOk.U_ne h
  rw [p1ccQp2, p1ccQm2, p1ccC2]; field_simp

lemma p1cc_div {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℂ} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (h : g x ≠ 0) :
    ContDiffAt ℝ ∞ (fun x => f x / g x) x := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv h)

/-- The coordinate functions at the node `A ∼ B` are smooth. -/
lemma p1cc_coord_smooth :
    ContDiff ℝ ∞ (fun q : ℂ × p1ccPar => sdnl_cZ q.1) ∧
      ContDiff ℝ ∞ (fun q : ℂ × p1ccPar => sdnl_cZ q.2.1) ∧
      ContDiff ℝ ∞ (fun q : ℂ × p1ccPar => q.2.2.1) ∧
      ContDiff ℝ ∞ (fun q : ℂ × p1ccPar => q.2.2.2) :=
  ⟨sdnl_contDiff_cZ.comp contDiff_fst, sdnl_contDiff_cZ.comp (contDiff_fst.comp contDiff_snd),
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd),
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)⟩

lemma p1cc_E_smooth : ContDiff ℝ ∞ (fun q : ℂ × p1ccPar =>
    p1ccE k (sdnl_cZ q.1) (sdnl_cZ q.2.1) q.2.2.1 q.2.2.2) := by
  obtain ⟨h1, h2, h3, h4⟩ := p1cc_coord_smooth
  exact h3.add ((contDiff_const.mul h4).mul (h1.mul h2))

lemma p1cc_S_smoothAt {q : ℂ × p1ccPar}
    (h : p1ccE k (sdnl_cZ q.1) (sdnl_cZ q.2.1) q.2.2.1 q.2.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℂ × p1ccPar =>
      p1ccS m k (sdnl_cZ q.1) (sdnl_cZ q.2.1) q.2.2.1 q.2.2.2) q := by
  obtain ⟨h1, h2, h3, h4⟩ := p1cc_coord_smooth
  exact p1cc_div (contDiffAt_const.mul h4.contDiffAt) (p1cc_E_smooth k).contDiffAt h

lemma p1cc_U_smoothAt {q : ℂ × p1ccPar}
    (h : p1ccE k (sdnl_cZ q.1) (sdnl_cZ q.2.1) q.2.2.1 q.2.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℂ × p1ccPar =>
      p1ccU m k (sdnl_cZ q.1) (sdnl_cZ q.2.1) q.2.2.1 q.2.2.2) q := by
  obtain ⟨h1, h2, h3, h4⟩ := p1cc_coord_smooth
  exact contDiffAt_const.add (((h1.mul (h2.pow 2)).contDiffAt).mul (p1cc_S_smoothAt m k h))

/-- **The set of parameters is open.** -/
theorem p1cc_isOpen_U1 : IsOpen (p1ccU1 m k) := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  obtain ⟨h1, h2, h3, h4⟩ := p1cc_coord_smooth
  have hU := (p1cc_U_smoothAt m k (p1ccOk.E_ne hq)).continuousAt
  have hE := (p1cc_E_smooth k).continuous.continuousAt (x := q)
  have hF : ContinuousAt (fun q : ℂ × p1ccPar => q.2.2.1 + q.2.2.2 * sdnl_cZ q.1) q :=
    (h3.add (h4.mul h1)).continuous.continuousAt
  have hX : ContinuousAt (fun q : ℂ × p1ccPar => q.2.2.1 -
      (p1ccU m k (sdnl_cZ q.1) (sdnl_cZ q.2.1) q.2.2.1 q.2.2.2 - 1) *
        (q.2.2.2 * sdnl_cZ q.1)) q :=
    h3.continuous.continuousAt.sub ((hU.sub continuousAt_const).mul
      (h4.mul h1).continuous.continuousAt)
  filter_upwards [h3.continuous.continuousAt.eventually_ne (p1ccOk.A_ne hq),
    hE.eventually_ne (p1ccOk.E_ne hq), hU.eventually_ne (p1ccOk.U_ne hq),
    hF.eventually_ne (p1ccOk.F_ne hq), hX.eventually_ne (p1ccOk.X_ne hq)] with x a b c d e
  exact ⟨a, b, c, d, e⟩

theorem p1cc_isOpen_U2 : IsOpen (p1ccU2 m k) :=
  (p1cc_isOpen_U1 m k).preimage p1ccSw_contDiff.continuous

variable {A₀ : ℂ} (hA : A₀ ≠ 0) (B₀ : ℂ)

lemma p1cc_mem_U1_zero (hA : A₀ ≠ 0) (B₀ : ℂ) : ((0 : ℂ), ((0 : ℂ), A₀, B₀)) ∈ p1ccU1 m k := by
  change p1ccOk m k (sdnl_cZ 0) (sdnl_cZ 0) A₀ B₀
  rw [sdnl_cZ_zero]; exact p1ccOk_zero hA

lemma p1cc_mem_U2_zero (hA : A₀ ≠ 0) (B₀ : ℂ) : ((0 : ℂ), ((0 : ℂ), A₀, B₀)) ∈ p1ccU2 m k :=
  p1cc_mem_U1_zero m k hA B₀

/-- **The data of the neck at `A ∼ B`** near `a₁ = a₂ = 0`, `(A, B) = (A₀, B₀)`, `A₀ ≠ 0`. -/
theorem p1cc_nk1 (hA : A₀ ≠ 0) (B₀ : ℂ) :
    p1ccNk (p1ccU1 m k) ((0 : ℂ), A₀, B₀) (p1ccK11 m k) p1ccK12 p1ccQp1 (p1ccQm1 m k) := by
  obtain ⟨h1, h2, h3, h4⟩ := p1cc_coord_smooth
  refine ⟨p1cc_isOpen_U1 m k, p1cc_mem_U1_zero m k hA B₀, fun q hq => ?_, fun q hq => ?_,
    fun q hq => ?_, fun q hq => ?_, one_div_ne_zero hA, fun v _ => ?_, fun v hv => ?_⟩
  · exact ((h1.mul (h2.pow 2)).contDiffAt.mul
      (p1cc_S_smoothAt m k (p1ccOk.E_ne hq))).contDiffWithinAt
  · exact (p1cc_div h4.contDiffAt h3.contDiffAt (p1ccOk.A_ne hq)).contDiffWithinAt
  · exact (p1cc_div contDiffAt_const h3.contDiffAt (p1ccOk.A_ne hq)).contDiffWithinAt
  · exact (p1cc_div ((p1cc_U_smoothAt m k (p1ccOk.E_ne hq)).mul h3.contDiffAt)
      (h3.add (h4.mul h1)).contDiffAt (p1ccOk.F_ne hq)).contDiffWithinAt
  · simp [p1ccK11, sdnl_cZ_zero]
  · have hA' := p1ccOk.A_ne hv
    simp only at hA'
    simp only [p1ccQm1, sdnl_cZ_zero]
    rw [p1ccU_zero (by simp), mul_zero, add_zero, one_mul, div_self hA']

/-- **The data of the neck at `B ∼ C`** near `a₁ = a₂ = 0`, `(A, B) = (A₀, B₀)`, `A₀ ≠ 0`. -/
theorem p1cc_nk2 (hA : A₀ ≠ 0) (B₀ : ℂ) :
    p1ccNk (p1ccU2 m k) ((0 : ℂ), A₀, B₀) (p1ccK21 m k) p1ccK22 (p1ccQp2 m k) (p1ccQm2 k) := by
  obtain ⟨h1, h2, h3, h4⟩ := p1cc_coord_smooth
  have hsw : ∀ q, ContDiffAt ℝ ∞ p1ccSw q := fun q => p1ccSw_contDiff.contDiffAt
  have hS : ∀ q ∈ p1ccU2 m k, ContDiffAt ℝ ∞ (fun q : ℂ × p1ccPar =>
      p1ccS m k (sdnl_cZ q.2.1) (sdnl_cZ q.1) q.2.2.1 q.2.2.2) q := fun q hq =>
    (p1cc_S_smoothAt m k (q := p1ccSw q) (p1ccOk.E_ne hq)).comp q (hsw q)
  have hU : ∀ q ∈ p1ccU2 m k, ContDiffAt ℝ ∞ (fun q : ℂ × p1ccPar =>
      p1ccU m k (sdnl_cZ q.2.1) (sdnl_cZ q.1) q.2.2.1 q.2.2.2) q := fun q hq =>
    (p1cc_U_smoothAt m k (q := p1ccSw q) (p1ccOk.E_ne hq)).comp q (hsw q)
  have hE : ∀ q, ContDiffAt ℝ ∞ (fun q : ℂ × p1ccPar =>
      p1ccE k (sdnl_cZ q.2.1) (sdnl_cZ q.1) q.2.2.1 q.2.2.2) q := fun q =>
    (p1cc_E_smooth k).contDiffAt.comp q (hsw q)
  refine ⟨p1cc_isOpen_U2 m k, p1cc_mem_U2_zero m k hA B₀, fun q hq => ?_, fun q hq => ?_,
    fun q hq => ?_, fun q hq => ?_, ?_, fun v _ => ?_, fun v hv => ?_⟩
  · exact ((h2.mul h1).contDiffAt.mul (hS q hq)).contDiffWithinAt
  · exact (p1cc_div (h4.mul h2).contDiffAt h3.contDiffAt (p1ccOk.A_ne hq)).contDiffWithinAt
  · exact (p1cc_div (h3.add (h4.mul h2)).contDiffAt (h3.contDiffAt.mul (hU q hq))
      (mul_ne_zero (p1ccOk.A_ne hq) (p1ccOk.U_ne hq))).contDiffWithinAt
  · exact (p1cc_div h3.contDiffAt (hE q) (p1ccOk.E_ne hq)).contDiffWithinAt
  · have hq := p1cc_mem_U2_zero m k hA B₀
    exact div_ne_zero (p1ccOk.F_ne hq) (mul_ne_zero (p1ccOk.A_ne hq) (p1ccOk.U_ne hq))
  · simp [p1ccK21, sdnl_cZ_zero]
  · have hA' := p1ccOk.A_ne hv
    simp only at hA'
    simp only [p1ccQm2, sdnl_cZ_zero]
    rw [p1ccE_zero (by simp), div_self hA']

/-- **The hypotheses are satisfiable**: `A₀ = 1`, `B₀ = 1`, `m = i`, `k = 1 − i`. -/
theorem p1cc_nk_witness :
    p1ccNk (p1ccU1 Complex.I (1 - Complex.I)) ((0 : ℂ), (1 : ℂ), (1 : ℂ))
        (p1ccK11 Complex.I (1 - Complex.I)) p1ccK12 p1ccQp1 (p1ccQm1 Complex.I (1 - Complex.I)) ∧
      p1ccNk (p1ccU2 Complex.I (1 - Complex.I)) ((0 : ℂ), (1 : ℂ), (1 : ℂ))
        (p1ccK21 Complex.I (1 - Complex.I)) p1ccK22 (p1ccQp2 Complex.I (1 - Complex.I))
        (p1ccQm2 (1 - Complex.I)) :=
  ⟨p1cc_nk1 _ _ one_ne_zero 1, p1cc_nk2 _ _ one_ne_zero 1⟩

end Necks

end GWMemoir
