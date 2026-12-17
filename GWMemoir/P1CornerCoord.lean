import GWMemoir.P1TripCoord

/-!
# Cross-ratio coordinates of the glued surfaces on a corner chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 3.12, for the
corner charts of `M̄₀,₃(ℙ¹, 1)`: the domain is a chain of three spheres `A – B – C` (`NodeTwoSurf`),
`A` the main sphere with the stabilization points `σ₁ = e₀`, `σ₂ = e₁`, the ghost `B` with the
marked point `z_k = e₀`, the ghost `C` with `z_i = e₀`, `z_j = e₁`.  With `c_i = c(a_i)`, the
glued surface read in the coordinate `σ_B` (`nodeTwo_Phi_pieces`: `χ_A/c₁` on `A`, `σ_B` on `B`,
`c₂ σ_C` on `C`) carries the points

  `σ₁ = 1/c₁,  σ₂ = i/c₁,  z_k = 1,  z_i = c₂,  z_j = -i c₂`

(`σ(e₀) = 1`, `σ(e₁) = -i`), the node `A ∼ B` at `∞` and the node `B ∼ C` at `0`.

The cross-ratio `p1cco_cr a b c d` is the image of `d` under the Möbius map with
`a ↦ 1, b ↦ ∞, c ↦ 0`; `nodeSa_M c = p1cco_cr 1 i c` (`p1cco_cr_M`).

## Results

* Types `10` and `01` (one node glued): the cross-ratios `(σ₁, σ₂, z_k; node B∼C)` and
  `(z_k, node A∼B, z_i; z_j)` are both `m(c) = -(1 + i)c/(1 - c)` (`p1cco_X10_eq`, `p1cco_X01_eq`),
  with `c = c₁`, resp. `c₂`; the inverse is `p1tco_mInv` and `m` is injective on `c ≠ 1`.
* Type `11`: `X₁ = (σ₁, σ₂, z_k; z_i)`, `X₂ = (σ₁, σ₂, z_k; z_j)`, `p = c₁ c₂`:
  `X₁ = (1 - i)(p - c₁)/((p - i)(1 - c₁))`, `X₂ = (1 - i)(p - i c₁)/((p + 1)(1 - c₁))`.
  The quotient `X₁/X₂` is not a function of `p` alone.  The quotient of the complementary
  cross-ratios `1 - X = (z_k, σ₂, σ₁; ·)` (normalization `σ₁ ↦ 0, z_k ↦ 1, σ₂ ↦ ∞`,
  `p1cco_one_sub_cr`) is: **`(1 - X₁)/(1 - X₂) = g(p) = (p² - 1)/(p - i)²`**
  (`p1cco_g_eq`), with `g(0) = 1`, `g'(0) = -2i` (`p1cco_g_hasDerivAt`).  Equivalently
  `X₂(p² - 1) - X₁(p - i)² = 2ip` (`p1cco_rel`).
* `g(p) = g(q)` gives `(p - q)(pq + 1) = 0` (`p1cco_g_inj`), so `p` is determined on `|p| < 1`;
  then `c₁ = ((1 - i)p - X₁(p - i))/((1 - i) - X₁(p - i))` (`p1cco_c1Of_X1`) and `c₂ = p/c₁`.
* **`p1cco_inj11`**: `(c₁, c₂) ↦ (X₁, X₂)` is injective on `c₁ ≠ 0`, `|c₁|, |c₂| < 1/2`.
-/

set_option linter.unusedSectionVars false

open Set Function

noncomputable section

namespace GWMemoir

lemma p1cco_I3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring

lemma p1cco_I4 : Complex.I ^ 4 = 1 := by rw [show 4 = 2 * 2 by rfl, pow_mul, Complex.I_sq]; ring

/-- `ring` modulo `i² = -1`. -/
local macro "p1cco_ring" : tactic =>
  `(tactic| (ring_nf <;> (try simp only [Complex.I_sq, p1cco_I3, p1cco_I4]) <;> (try ring_nf)))

/-! ## 1. The cross-ratio -/

/-- **The cross-ratio** `(a, b, c; d) = (d - c)(a - b)/((d - b)(a - c))`: the image of `d`
under the Möbius map with `a ↦ 1`, `b ↦ ∞`, `c ↦ 0`. -/
def p1cco_cr (a b c d : ℂ) : ℂ := (d - c) * (a - b) / ((d - b) * (a - c))

/-- The cross-ratio with `b = ∞`: `(d - c)/(a - c)`. -/
def p1cco_crInf (a c d : ℂ) : ℂ := (d - c) / (a - c)

/-- The normalizing Möbius map of `S_a` is a cross-ratio: `M_c(z) = (1, i, c; z)`. -/
lemma p1cco_cr_M (c z : ℂ) : nodeSa_M c z = p1cco_cr 1 Complex.I c z := by
  unfold nodeSa_M p1cco_cr; ring

/-- The cross-ratio is invariant under scaling. -/
lemma p1cco_cr_smul {t : ℂ} (ht : t ≠ 0) (a b c d : ℂ) :
    p1cco_cr (t * a) (t * b) (t * c) (t * d) = p1cco_cr a b c d := by
  unfold p1cco_cr
  rw [show (t * d - t * c) * (t * a - t * b) = t ^ 2 * ((d - c) * (a - b)) by ring,
    show (t * d - t * b) * (t * a - t * c) = t ^ 2 * ((d - b) * (a - c)) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 ht)]

/-- **The complementary cross-ratio**: `1 - (a, b, c; d) = (c, b, a; d)`, the normalization
`a ↦ 0`, `c ↦ 1`, `b ↦ ∞`. -/
lemma p1cco_one_sub_cr {a b c d : ℂ} (hdb : d ≠ b) (hac : a ≠ c) :
    1 - p1cco_cr a b c d = p1cco_cr c b a d := by
  have h1 : d - b ≠ 0 := sub_ne_zero.2 hdb
  have h2 : a - c ≠ 0 := sub_ne_zero.2 hac
  have h3 : c - a ≠ 0 := sub_ne_zero.2 hac.symm
  unfold p1cco_cr
  field_simp
  ring

/-! ## 2. One node glued -/

/-- Type `10`: `(σ₁, σ₂, z_k; node) = (1/c₁, i/c₁, 1; 0)`. -/
def p1cco_X10 (c₁ : ℂ) : ℂ := p1cco_cr (1 / c₁) (Complex.I / c₁) 1 0

/-- Type `01`: `(z_k, node, z_i; z_j) = (1, ∞, c₂; -i c₂)`. -/
def p1cco_X01 (c₂ : ℂ) : ℂ := p1cco_crInf 1 c₂ (-Complex.I * c₂)

/-- **Type `10`**: `(1/c₁, i/c₁, 1; 0) = (1, i, c₁; 0) = M_{c₁}(0) = m(c₁)`. -/
lemma p1cco_X10_eq {c₁ : ℂ} (h0 : c₁ ≠ 0) (h1 : c₁ ≠ 1) : p1cco_X10 c₁ = p1tco_m c₁ := by
  have e := p1cco_cr_smul (inv_ne_zero h0) 1 Complex.I c₁ (c₁ * 0)
  rw [mul_zero, mul_zero, inv_mul_cancel₀ h0, mul_one] at e
  unfold p1cco_X10
  rw [one_div, div_eq_inv_mul, e, ← p1cco_cr_M, ← mul_zero c₁, mul_zero, p1tco_M_zero h1]

/-- **Type `01`**: `(1, ∞, c₂; -i c₂) = m(c₂)`. -/
lemma p1cco_X01_eq (c₂ : ℂ) : p1cco_X01 c₂ = p1tco_m c₂ := by
  unfold p1cco_X01 p1cco_crInf p1tco_m
  congr 1; ring

/-- The inverse of the type-`10` cross-ratio. -/
lemma p1cco_X10_inv {c₁ : ℂ} (h0 : c₁ ≠ 0) (h1 : c₁ ≠ 1) : p1tco_mInv (p1cco_X10 c₁) = c₁ := by
  rw [p1cco_X10_eq h0 h1, p1tco_mInv_m h1]

/-- The inverse of the type-`01` cross-ratio. -/
lemma p1cco_X01_inv {c₂ : ℂ} (h1 : c₂ ≠ 1) : p1tco_mInv (p1cco_X01 c₂) = c₂ := by
  rw [p1cco_X01_eq, p1tco_mInv_m h1]

/-- **Type `10` determines `c₁`** on `0 < |c₁| < 1`. -/
theorem p1cco_inj10 {c c' : ℂ} (h0 : c ≠ 0) (h0' : c' ≠ 0) (hc : ‖c‖ < 1) (hc' : ‖c'‖ < 1)
    (h : p1cco_X10 c = p1cco_X10 c') : c = c' := by
  rw [← p1cco_X10_inv h0 (p1tco_ne_one hc), h, p1cco_X10_inv h0' (p1tco_ne_one hc')]

/-- **Type `01` determines `c₂`** on `|c₂| < 1`. -/
theorem p1cco_inj01 {c c' : ℂ} (hc : ‖c‖ < 1) (hc' : ‖c'‖ < 1)
    (h : p1cco_X01 c = p1cco_X01 c') : c = c' := by
  rw [← p1cco_X01_inv (p1tco_ne_one hc), h, p1cco_X01_inv (p1tco_ne_one hc')]

/-! ## 3. Both nodes glued -/

/-- `X₁ = (σ₁, σ₂, z_k; z_i)`. -/
def p1cco_X1 (c₁ c₂ : ℂ) : ℂ := p1cco_cr (1 / c₁) (Complex.I / c₁) 1 c₂

/-- `X₂ = (σ₁, σ₂, z_k; z_j)`. -/
def p1cco_X2 (c₁ c₂ : ℂ) : ℂ := p1cco_cr (1 / c₁) (Complex.I / c₁) 1 (-Complex.I * c₂)

/-- `g(p) = (p² - 1)/(p - i)²`. -/
def p1cco_g (p : ℂ) : ℂ := (p ^ 2 - 1) / (p - Complex.I) ^ 2

section Eleven

variable {c₁ c₂ : ℂ}

/-- The standing nondegeneracy conditions for the closed forms. -/
structure P1ccoNd (c₁ c₂ : ℂ) : Prop where
  ne0 : c₁ ≠ 0
  ne1 : c₁ ≠ 1
  neI : c₁ ≠ Complex.I
  pI : c₁ * c₂ ≠ Complex.I
  p1 : c₁ * c₂ ≠ 1
  pm1 : c₁ * c₂ ≠ -1

lemma p1cco_nd_of_norm (h0 : c₁ ≠ 0) (h1 : ‖c₁‖ < 1 / 2) (h2 : ‖c₂‖ < 1 / 2) : P1ccoNd c₁ c₂ := by
  have hp : ‖c₁ * c₂‖ < 1 := by
    rw [norm_mul]
    nlinarith [norm_nonneg c₁, norm_nonneg c₂]
  have hc : ‖c₁‖ < 1 := by linarith
  exact ⟨h0, p1tco_ne_one hc, p1tco_ne_I hc, p1tco_ne_I hp, p1tco_ne_one hp,
    p1tco_ne_of_norm_lt_one hp (by simp)⟩

variable (hn : P1ccoNd c₁ c₂)
include hn

lemma P1ccoNd.sub1 : (1 : ℂ) - c₁ ≠ 0 := sub_ne_zero.2 (Ne.symm hn.ne1)
lemma P1ccoNd.subI : c₁ * c₂ - Complex.I ≠ 0 := sub_ne_zero.2 hn.pI
lemma P1ccoNd.add1 : c₁ * c₂ + 1 ≠ 0 := fun h => hn.pm1 (by linear_combination h)
lemma P1ccoNd.subc : c₁ - Complex.I ≠ 0 := sub_ne_zero.2 hn.neI
lemma P1ccoNd.oneSub : (1 : ℂ) - c₁ * c₂ ≠ 0 := sub_ne_zero.2 (Ne.symm hn.p1)

/-- **`X₁ = (1 - i)(p - c₁)/((p - i)(1 - c₁))`**, `p = c₁ c₂`. -/
lemma p1cco_X1_eq : p1cco_X1 c₁ c₂ =
    (1 - Complex.I) * (c₁ * c₂ - c₁) / ((c₁ * c₂ - Complex.I) * (1 - c₁)) := by
  have h0 := hn.ne0; have h1 := hn.sub1; have h2 := hn.subI
  have e1 : c₂ - Complex.I / c₁ = (c₁ * c₂ - Complex.I) / c₁ := by field_simp
  have e2 : 1 / c₁ - 1 = (1 - c₁) / c₁ := by field_simp
  unfold p1cco_X1 p1cco_cr
  rw [e1, e2]
  field_simp

/-- **`X₂ = (1 - i)(p - i c₁)/((p + 1)(1 - c₁))`**. -/
lemma p1cco_X2_eq : p1cco_X2 c₁ c₂ =
    (1 - Complex.I) * (c₁ * c₂ - Complex.I * c₁) / ((c₁ * c₂ + 1) * (1 - c₁)) := by
  have h0 := hn.ne0; have h1 := hn.sub1; have h2 := hn.add1
  have e1 : -Complex.I * c₂ - Complex.I / c₁ = -Complex.I * (c₁ * c₂ + 1) / c₁ := by
    field_simp; ring
  have e2 : 1 / c₁ - 1 = (1 - c₁) / c₁ := by field_simp
  unfold p1cco_X2 p1cco_cr
  rw [e1, e2]
  field_simp
  p1cco_ring

/-- `1 - X₁ = (1 - p)(c₁ - i)/((p - i)(1 - c₁))`. -/
lemma p1cco_one_sub_X1 : 1 - p1cco_X1 c₁ c₂ =
    (1 - c₁ * c₂) * (c₁ - Complex.I) / ((c₁ * c₂ - Complex.I) * (1 - c₁)) := by
  have h1 := hn.sub1; have h2 := hn.subI
  rw [p1cco_X1_eq hn]
  field_simp
  p1cco_ring

/-- `1 - X₂ = -(p - i)(c₁ - i)/((p + 1)(1 - c₁))`. -/
lemma p1cco_one_sub_X2 : 1 - p1cco_X2 c₁ c₂ =
    -((c₁ * c₂ - Complex.I) * (c₁ - Complex.I)) / ((c₁ * c₂ + 1) * (1 - c₁)) := by
  have h1 := hn.sub1; have h2 := hn.add1
  rw [p1cco_X2_eq hn]
  field_simp
  p1cco_ring

lemma p1cco_one_sub_X2_ne : 1 - p1cco_X2 c₁ c₂ ≠ 0 := by
  rw [p1cco_one_sub_X2 hn]
  exact div_ne_zero (neg_ne_zero.2 (mul_ne_zero hn.subI hn.subc)) (mul_ne_zero hn.add1 hn.sub1)

/-- **`(1 - X₁)/(1 - X₂) = g(c₁ c₂)`.** -/
theorem p1cco_g_eq : (1 - p1cco_X1 c₁ c₂) / (1 - p1cco_X2 c₁ c₂) = p1cco_g (c₁ * c₂) := by
  have h1 := hn.sub1; have h2 := hn.subI; have h3 := hn.add1; have h4 := hn.subc
  rw [p1cco_one_sub_X1 hn, p1cco_one_sub_X2 hn]
  unfold p1cco_g
  field_simp
  p1cco_ring

/-- **The relation** `X₂(p² - 1) - X₁(p - i)² = 2ip`. -/
theorem p1cco_rel : p1cco_X2 c₁ c₂ * ((c₁ * c₂) ^ 2 - 1) -
    p1cco_X1 c₁ c₂ * (c₁ * c₂ - Complex.I) ^ 2 = 2 * Complex.I * (c₁ * c₂) := by
  have h1 := hn.sub1; have h2 := hn.subI; have h3 := hn.add1
  rw [p1cco_X1_eq hn, p1cco_X2_eq hn]
  field_simp
  p1cco_ring

/-- **`c₁` from `p` and `X₁`**: a Möbius map of `X₁`. -/
def p1cco_c1Of (p X : ℂ) : ℂ :=
  ((1 - Complex.I) * p - X * (p - Complex.I)) / ((1 - Complex.I) - X * (p - Complex.I))

theorem p1cco_c1Of_X1 : p1cco_c1Of (c₁ * c₂) (p1cco_X1 c₁ c₂) = c₁ := by
  have h1 := hn.sub1; have h2 := hn.subI; have h3 := hn.oneSub
  have hI := nodeSa_one_sub_I_ne
  have hd : (1 - Complex.I) - p1cco_X1 c₁ c₂ * (c₁ * c₂ - Complex.I) =
      (1 - Complex.I) * (1 - c₁ * c₂) / (1 - c₁) := by
    rw [p1cco_X1_eq hn]; field_simp; p1cco_ring
  have hm : (1 - Complex.I) * (c₁ * c₂) - p1cco_X1 c₁ c₂ * (c₁ * c₂ - Complex.I) =
      (1 - Complex.I) * c₁ * (1 - c₁ * c₂) / (1 - c₁) := by
    rw [p1cco_X1_eq hn]; field_simp; p1cco_ring
  unfold p1cco_c1Of
  rw [hd, hm]
  field_simp

end Eleven

/-- `g(0) = 1`. -/
lemma p1cco_g_zero : p1cco_g 0 = 1 := by
  simp [p1cco_g]

/-- **`g'(0) = -2i`.** -/
theorem p1cco_g_hasDerivAt : HasDerivAt p1cco_g (-2 * Complex.I) 0 := by
  have hn : HasDerivAt (fun p : ℂ => p ^ 2 - 1) (2 * 0) 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℂ)).sub_const 1)
  have hd : HasDerivAt (fun p : ℂ => (p - Complex.I) ^ 2) (2 * (0 - Complex.I)) 0 := by
    have := ((hasDerivAt_id' (0 : ℂ)).sub_const Complex.I).pow 2
    exact this.congr_deriv (by norm_num)
  have h2 : ((0 : ℂ) - Complex.I) ^ 2 = -1 := by rw [zero_sub, neg_sq, Complex.I_sq]
  have := hn.div hd (by rw [h2]; norm_num)
  rw [h2] at this
  exact this.congr_deriv (by ring)

/-- **`g` is injective near `0`**: `g(p) = g(q)` gives `2i(q - p)(pq + 1) = 0`. -/
theorem p1cco_g_inj {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) (h : p1cco_g p = p1cco_g q) :
    p = q := by
  have hpI : p - Complex.I ≠ 0 := sub_ne_zero.2 (p1tco_ne_I hp)
  have hqI : q - Complex.I ≠ 0 := sub_ne_zero.2 (p1tco_ne_I hq)
  unfold p1cco_g at h
  rw [div_eq_div_iff (pow_ne_zero 2 hpI) (pow_ne_zero 2 hqI)] at h
  have h2 : 2 * Complex.I * (q - p) * (p * q + 1) = 0 := by
    linear_combination h - (p ^ 2 - q ^ 2) * Complex.I_sq
  have hpq : p * q + 1 ≠ 0 := by rw [add_comm]; exact nodeSa_one_add_mul_ne hp hq
  rcases mul_eq_zero.1 h2 with h3 | h3
  · rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd h4 (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    · exact (sub_eq_zero.1 h4).symm
  · exact absurd h3 hpq

/-- For a given `p ≠ 1`, `c ↦ (p - c)/(1 - c)` is injective on `c ≠ 1`. -/
lemma p1cco_mob_inj {p c c' : ℂ} (hp : p ≠ 1) (hc : c ≠ 1) (hc' : c' ≠ 1)
    (h : (p - c) / (1 - c) = (p - c') / (1 - c')) : c = c' := by
  rw [div_eq_div_iff (sub_ne_zero.2 (Ne.symm hc)) (sub_ne_zero.2 (Ne.symm hc'))] at h
  have h2 : (p - 1) * (c - c') = 0 := by linear_combination h
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd (sub_eq_zero.1 h3) hp
  · exact sub_eq_zero.1 h3

/-- **Injectivity of the type-`11` cross-ratios**: on `c₁ ≠ 0`, `|c₁|, |c₂| < 1/2`,
`(X₁, X₂)` determines `(c₁, c₂)`: `g(p)` gives `p = c₁ c₂`, then `X₁` gives `c₁`. -/
theorem p1cco_inj11 {c₁ c₂ c₁' c₂' : ℂ} (h0 : c₁ ≠ 0) (h0' : c₁' ≠ 0) (h1 : ‖c₁‖ < 1 / 2)
    (h2 : ‖c₂‖ < 1 / 2) (h1' : ‖c₁'‖ < 1 / 2) (h2' : ‖c₂'‖ < 1 / 2)
    (hX1 : p1cco_X1 c₁ c₂ = p1cco_X1 c₁' c₂') (hX2 : p1cco_X2 c₁ c₂ = p1cco_X2 c₁' c₂') :
    c₁ = c₁' ∧ c₂ = c₂' := by
  have hn := p1cco_nd_of_norm h0 h1 h2
  have hn' := p1cco_nd_of_norm h0' h1' h2'
  have hp : ‖c₁ * c₂‖ < 1 := by rw [norm_mul]; nlinarith [norm_nonneg c₁, norm_nonneg c₂]
  have hp' : ‖c₁' * c₂'‖ < 1 := by rw [norm_mul]; nlinarith [norm_nonneg c₁', norm_nonneg c₂']
  have hg : p1cco_g (c₁ * c₂) = p1cco_g (c₁' * c₂') := by
    rw [← p1cco_g_eq hn, ← p1cco_g_eq hn', hX1, hX2]
  have hpp := p1cco_g_inj hp hp' hg
  have hc1 : c₁ = c₁' := by
    rw [← p1cco_c1Of_X1 hn, ← p1cco_c1Of_X1 hn', hX1, hpp]
  subst hc1
  exact ⟨rfl, mul_left_cancel₀ h0 hpp⟩

/-- The same for the gluing parameters: `(a₁, a₂) ↦ (X₁, X₂)(c(a₁), c(a₂))` is injective on
`0 < |a₁|, |a₂| < 1/2`. -/
theorem p1cco_inj11_a {a₁ a₂ a₁' a₂' : ℂ} (h1 : a₁ ≠ 0) (h1' : ‖a₁‖ < 1 / 2) (h2 : a₂ ≠ 0)
    (h2' : ‖a₂‖ < 1 / 2) (k1 : a₁' ≠ 0) (k1' : ‖a₁'‖ < 1 / 2) (k2 : a₂' ≠ 0)
    (k2' : ‖a₂'‖ < 1 / 2)
    (hX1 : p1cco_X1 (nodeSa_c a₁) (nodeSa_c a₂) = p1cco_X1 (nodeSa_c a₁') (nodeSa_c a₂'))
    (hX2 : p1cco_X2 (nodeSa_c a₁) (nodeSa_c a₂) = p1cco_X2 (nodeSa_c a₁') (nodeSa_c a₂')) :
    a₁ = a₁' ∧ a₂ = a₂' := by
  have q := fun {a : ℂ} (h : a ≠ 0) (h' : ‖a‖ < 1 / 2) =>
    (nodeSa_norm_c_lt h h').trans (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  obtain ⟨e1, e2⟩ := p1cco_inj11 (nodeSa_c_ne_zero a₁) (nodeSa_c_ne_zero a₁') (q h1 h1')
    (q h2 h2') (q k1 k1') (q k2 k2') hX1 hX2
  exact ⟨nodeSa_c_injective h1 k1 e1, nodeSa_c_injective h2 k2 e2⟩

end GWMemoir
