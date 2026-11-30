import GWMemoir.NodeBelReg

/-!
# Complex structures on ℂ and Beltrami coefficients

A complex structure on ℂ is a real-linear k with k² = −1. Its Beltrami coefficient is
μ_k = (p − i)/(i − p̄), p = k(1) (`nodeBel_muK`). For real-linear L : ℂ → ℂ write
∂L = ½(L1 − iLi) and ∂̄L = ½(L1 + iLi), so L v = ∂L·v + ∂̄L·v̄ (`nodeBel_lin_delL`).

* **`nodeBel_hol_iff`**: for k(1) ≠ −i, L ∘ k = iL exactly when ∂̄L = μ_k ∂L.
* `nodeBel_norm_muK_lt_iff`: |μ_k| < 1 exactly when Im k(1) > 0 (k induces the orientation).
* `nodeBel_kOf μ`: k_μ v = (i(1 + |μ|²)v + 2iμv̄)/(1 − |μ|²), the pull-back of i by
  A_μ v = v + μv̄; for |μ| < 1 it is a complex structure (`nodeBel_kOf_sq`) inducing the
  orientation (`nodeBel_kOf_im`), and A_μ ∘ k_μ = iA_μ (`nodeBel_kOf_hol`).
* **`nodeBel_muK_kOf`, `nodeBel_kOf_muK`**: k ↦ μ_k and μ ↦ k_μ are mutually inverse between
  complex structures inducing the orientation and the open unit disc.
* `nodeBel_hol_iff_pull`: for invertible L, L ∘ k = iL exactly when k = L⁻¹ i L.
* **`nodeBel_beltrami_iff`**: for a field k of complex structures, ψ is holomorphic from k to i
  at z exactly when ∂̄ψ(z) = μ_{k(z)} ∂ψ(z).
* **`nodeBel_acs_unif_partial`**: a smooth field k of complex structures inducing the
  orientation and equal to i outside a disc has Beltrami coefficient μ_k ∈ C_c^∞; if μ_k is
  small in C^m (m > s + 2, s > 2), then ψ = ψ_{μ_k} is a homeomorphism of ℂ, C¹ with C¹
  inverse, and k = ψ^*i at every point.
* `nodeBel_normalize`: the affine normalization (ψ − ψ(0))/(ψ(1) − ψ(0)) keeps 0, 1 in place and
  stays holomorphic from k to i.
* `nodeBel_acs_unif_witness`: for every δ > 0 a field k = k_μ, not identically i, meets the
  hypotheses with ‖μ_k‖_{C^6} < δ.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Complex Function Metric
open scoped FourierTransform SchwartzMap Real NNReal ContDiff

noncomputable section

namespace GWMemoir

/-! ## Pointwise: complex structures on ℂ and Beltrami coefficients -/

/-- The complex-linear part ∂L = ½(L1 − iLi) of a real-linear map L : ℂ → ℂ. -/
def nodeBel_delL (L : ℂ →L[ℝ] ℂ) : ℂ := (1 / 2 : ℂ) * (L 1 - I * L I)

/-- The anti-linear part ∂̄L = ½(L1 + iLi). -/
def nodeBel_dbarL (L : ℂ →L[ℝ] ℂ) : ℂ := (1 / 2 : ℂ) * (L 1 + I * L I)

/-- The Beltrami coefficient μ_k = (p − i)/(i − p̄), p = k(1), of a complex structure k on ℂ. -/
def nodeBel_muK (k : ℂ →L[ℝ] ℂ) : ℂ := (k 1 - I) / (I - (starRingEnd ℂ) (k 1))

lemma nodeBel_lin (T : ℂ →L[ℝ] ℂ) (v : ℂ) : T v = v.re * T 1 + v.im * T I := by
  have hv : v = v.re • (1 : ℂ) + v.im • I := by apply Complex.ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]

lemma nodeBel_lin_delL (L : ℂ →L[ℝ] ℂ) (v : ℂ) :
    L v = nodeBel_delL L * v + nodeBel_dbarL L * (starRingEnd ℂ) v := by
  rw [nodeBel_lin L v, nodeBel_delL, nodeBel_dbarL]
  conv_rhs => rw [← Complex.re_add_im v]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

lemma nodeBel_im_ne_zero {k : ℂ →L[ℝ] ℂ} (hk : ∀ v, k (k v) = -v) : (k 1).im ≠ 0 := by
  intro h
  have hP : k 1 = ((k 1).re : ℂ) := Complex.ext (by simp) (by simp [h])
  have h1 : k (k 1) = (k 1).re * k 1 := by
    rw [nodeBel_lin k (k 1), h]; simp
  rw [hk 1] at h1
  have h2 := congrArg Complex.re h1
  rw [hP] at h2
  simp only [neg_re, one_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero] at h2
  nlinarith [sq_nonneg (k 1).re]

lemma nodeBel_alg {X Y : ℂ} {a b : ℝ} (hne : I - ((a : ℂ) - b * I) ≠ 0) :
    (1 / 2 : ℂ) * (X + I * Y) = ((a + b * I) - I) / (I - (a - b * I)) * ((1 / 2 : ℂ) * (X - I * Y))
      ↔ a * X + b * Y = I * X := by
  rw [div_mul_eq_mul_div ((a : ℂ) + b * I - I), eq_div_iff hne]
  have hI : I ^ 2 = -1 := I_sq
  constructor
  · intro h; linear_combination (-1 : ℂ) * h + (b : ℂ) * Y * hI
  · intro h; linear_combination (-1 : ℂ) * h + (b : ℂ) * Y * hI

lemma nodeBel_conj_ne {p : ℂ} (hp : p ≠ -I) : I - (starRingEnd ℂ) p ≠ 0 := by
  intro h
  apply hp
  have : (starRingEnd ℂ) p = I := by linear_combination -h
  have := congrArg (starRingEnd ℂ) this
  rwa [Complex.conj_conj, Complex.conj_I] at this

/-- **L intertwines k with i iff ∂̄L = μ_k ∂L.** For a complex structure k on ℂ (k² = −1) with
k(1) ≠ −i and a real-linear L : ℂ → ℂ, L ∘ k = i L exactly when ∂̄L = μ_k ∂L. -/
theorem nodeBel_hol_iff {k : ℂ →L[ℝ] ℂ} (hk : ∀ v, k (k v) = -v) (hp : k 1 ≠ -I)
    (L : ℂ →L[ℝ] ℂ) :
    (∀ v, L (k v) = I * L v) ↔ nodeBel_dbarL L = nodeBel_muK k * nodeBel_delL L := by
  set P := k 1
  have hPe : P = (P.re : ℂ) + P.im * I := (Complex.re_add_im P).symm
  have hPc : (starRingEnd ℂ) P = (P.re : ℂ) - P.im * I := by
    conv_lhs => rw [hPe]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have hne : I - ((P.re : ℂ) - P.im * I) ≠ 0 := by rw [← hPc]; exact nodeBel_conj_ne hp
  have hLP : L P = P.re * L 1 + P.im * L I := nodeBel_lin L P
  have key : nodeBel_dbarL L = nodeBel_muK k * nodeBel_delL L ↔
      (P.re : ℂ) * L 1 + P.im * L I = I * L 1 := by
    have e := nodeBel_alg (X := L 1) (Y := L I) hne
    rw [← hPe, ← hPc] at e
    rw [nodeBel_dbarL, nodeBel_delL, nodeBel_muK]
    exact e
  rw [key]
  constructor
  · intro h; rw [← hLP]; exact h 1
  · intro h v
    have hb : P.im ≠ 0 := nodeBel_im_ne_zero hk
    set Q := k I
    have hkP : P.re * P + P.im * Q = -1 := by
      have e := congrArg k (show P = (P.re : ℝ) • (1 : ℂ) + (P.im : ℝ) • I by
        apply Complex.ext <;> simp)
      rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul] at e
      rw [← hk 1]; exact e.symm
    have hLQ : (P.im : ℂ) * L Q = -L 1 - P.re * (I * L 1) := by
      have e := congrArg L hkP
      rw [map_add, map_neg, show P.re * P = (P.re : ℝ) • P from (Complex.real_smul).symm,
        show (P.im : ℂ) * Q = (P.im : ℝ) • Q from (Complex.real_smul).symm, map_smul,
        map_smul, Complex.real_smul, Complex.real_smul, hLP, h] at e
      linear_combination e
    have hQ : L Q = I * L I := by
      have hb' : (P.im : ℂ) ≠ 0 := ofReal_ne_zero.2 hb
      refine mul_left_cancel₀ hb' ?_
      rw [hLQ]
      linear_combination (-I) * h + (-L 1) * I_sq
    rw [nodeBel_lin k v, show k 1 = P from rfl]
    have e : (v.re : ℂ) * P + v.im * Q = (v.re : ℝ) • P + (v.im : ℝ) • Q := by
      simp [Complex.real_smul]
    rw [e, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul, hQ, hLP, h,
      nodeBel_lin L v]
    ring

lemma nodeBel_normSq_sub (P : ℂ) :
    ‖P - I‖ ^ 2 + 4 * P.im = ‖I - (starRingEnd ℂ) P‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [sub_re, sub_im, I_re, I_im, conj_re, conj_im]
  ring

/-- |μ_k| < 1 exactly when k(1) lies in the upper half plane, i.e. k induces the orientation
of ℂ. -/
lemma nodeBel_norm_muK_lt_iff {k : ℂ →L[ℝ] ℂ} (hp : k 1 ≠ -I) :
    ‖nodeBel_muK k‖ < 1 ↔ 0 < (k 1).im := by
  have hpos : 0 < ‖I - (starRingEnd ℂ) (k 1)‖ := norm_pos_iff.2 (nodeBel_conj_ne hp)
  rw [nodeBel_muK, norm_div, div_lt_one hpos]
  have e := nodeBel_normSq_sub (k 1)
  constructor
  · intro h
    have := pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
    linarith
  · intro h
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)

lemma nodeBel_ne_negI_of_im {p : ℂ} (h : 0 < p.im) : p ≠ -I := fun e => by
  rw [e] at h; simp at h; linarith

/-- The complex structure with Beltrami coefficient μ:
k_μ v = (i(1 + |μ|²) v + 2iμ v̄)/(1 − |μ|²), the pull-back of i by v ↦ v + μv̄. -/
def nodeBel_kOf (μ : ℂ) : ℂ →L[ℝ] ℂ :=
  (I * (1 + (Complex.normSq μ : ℂ)) / (1 - (Complex.normSq μ : ℂ))) •
      ContinuousLinearMap.id ℝ ℂ +
    (2 * I * μ / (1 - (Complex.normSq μ : ℂ))) • Complex.conjCLE.toContinuousLinearMap

lemma nodeBel_kOf_apply (μ v : ℂ) :
    nodeBel_kOf μ v = I * (1 + (Complex.normSq μ : ℂ)) / (1 - (Complex.normSq μ : ℂ)) * v +
      2 * I * μ / (1 - (Complex.normSq μ : ℂ)) * (starRingEnd ℂ) v := rfl

/-- The real-linear map A_μ v = v + μ v̄, with ∂A_μ = 1 and ∂̄A_μ = μ. -/
def nodeBel_Amap (μ : ℂ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.id ℝ ℂ + μ • Complex.conjCLE.toContinuousLinearMap

lemma nodeBel_Amap_apply (μ v : ℂ) : nodeBel_Amap μ v = v + μ * (starRingEnd ℂ) v := rfl

lemma nodeBel_delL_Amap (μ : ℂ) : nodeBel_delL (nodeBel_Amap μ) = 1 := by
  simp only [nodeBel_delL, nodeBel_Amap_apply, map_one, Complex.conj_I]
  linear_combination (-(1 / 2 : ℂ) * (1 - μ)) * I_sq

lemma nodeBel_dbarL_Amap (μ : ℂ) : nodeBel_dbarL (nodeBel_Amap μ) = μ := by
  simp only [nodeBel_dbarL, nodeBel_Amap_apply, map_one, Complex.conj_I]
  linear_combination ((1 / 2 : ℂ) * (1 - μ)) * I_sq

lemma nodeBel_normSq_ne {μ : ℂ} (hμ : ‖μ‖ < 1) : (1 : ℂ) - (Complex.normSq μ : ℂ) ≠ 0 := by
  have : Complex.normSq μ < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg μ]
  intro h
  have h2 : ((Complex.normSq μ : ℝ) : ℂ) = 1 := by linear_combination -h
  have := Complex.ofReal_injective (h2.trans Complex.ofReal_one.symm)
  linarith

lemma nodeBel_mul_conj (μ : ℂ) : μ * (starRingEnd ℂ) μ = (Complex.normSq μ : ℂ) :=
  Complex.mul_conj μ

/-- k_μ² = −1. -/
lemma nodeBel_kOf_sq {μ : ℂ} (hμ : ‖μ‖ < 1) (v : ℂ) :
    nodeBel_kOf μ (nodeBel_kOf μ v) = -v := by
  have hn := nodeBel_normSq_ne hμ
  have hm := nodeBel_mul_conj μ
  simp only [nodeBel_kOf_apply, map_add, map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal,
    Complex.conj_conj, map_one, map_ofNat, map_sub]
  set n : ℂ := (Complex.normSq μ : ℂ)
  field_simp
  linear_combination (-4 * I ^ 2 * v) * hm + (1 - n) ^ 2 * v * I_sq

/-- A_μ ∘ k_μ = i A_μ: v ↦ v + μv̄ is holomorphic from k_μ to i. -/
lemma nodeBel_kOf_hol {μ : ℂ} (hμ : ‖μ‖ < 1) (v : ℂ) :
    nodeBel_Amap μ (nodeBel_kOf μ v) = I * nodeBel_Amap μ v := by
  have hn := nodeBel_normSq_ne hμ
  have hm := nodeBel_mul_conj μ
  simp only [nodeBel_Amap_apply, nodeBel_kOf_apply, map_add, map_mul, map_div₀, Complex.conj_I,
    Complex.conj_ofReal, Complex.conj_conj, map_one, map_ofNat, map_sub]
  set n : ℂ := (Complex.normSq μ : ℂ)
  field_simp
  linear_combination (-2 * v) * hm

lemma nodeBel_Amap_injective {μ : ℂ} (hμ : ‖μ‖ < 1) {v w : ℂ}
    (h : nodeBel_Amap μ v = nodeBel_Amap μ w) : v = w := by
  have h0 : nodeBel_Amap μ (v - w) = 0 := by rw [map_sub, h, sub_self]
  rw [nodeBel_Amap_apply] at h0
  have e : v - w = -(μ * (starRingEnd ℂ) (v - w)) := by linear_combination h0
  have hn : ‖v - w‖ = ‖μ‖ * ‖v - w‖ := by
    conv_lhs => rw [e]
    rw [norm_neg, norm_mul, Complex.norm_conj]
  have : ‖v - w‖ = 0 := by
    by_contra hne
    have hp : 0 < ‖v - w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    nlinarith
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

lemma nodeBel_kOf_one_ne {μ : ℂ} (hμ : ‖μ‖ < 1) : nodeBel_kOf μ 1 ≠ -I := by
  intro h
  have e := nodeBel_kOf_hol hμ 1
  rw [h, nodeBel_Amap_apply, nodeBel_Amap_apply] at e
  simp only [map_neg, Complex.conj_I, map_one] at e
  have : (2 : ℂ) * I = 0 := by linear_combination -e
  simp at this

/-- k ↦ μ_k inverts μ ↦ k_μ. -/
lemma nodeBel_muK_kOf {μ : ℂ} (hμ : ‖μ‖ < 1) : nodeBel_muK (nodeBel_kOf μ) = μ := by
  have h := (nodeBel_hol_iff (nodeBel_kOf_sq hμ) (nodeBel_kOf_one_ne hμ)
    (nodeBel_Amap μ)).1 (nodeBel_kOf_hol hμ)
  rw [nodeBel_dbarL_Amap, nodeBel_delL_Amap, mul_one] at h
  exact h.symm

/-- k_μ induces the orientation of ℂ. -/
lemma nodeBel_kOf_im {μ : ℂ} (hμ : ‖μ‖ < 1) : 0 < (nodeBel_kOf μ 1).im := by
  rw [← nodeBel_norm_muK_lt_iff (nodeBel_kOf_one_ne hμ), nodeBel_muK_kOf hμ]; exact hμ

/-- μ ↦ k_μ inverts k ↦ μ_k on complex structures inducing the orientation. -/
lemma nodeBel_kOf_muK {k : ℂ →L[ℝ] ℂ} (hk : ∀ v, k (k v) = -v) (hp : 0 < (k 1).im) :
    nodeBel_kOf (nodeBel_muK k) = k := by
  have hp' := nodeBel_ne_negI_of_im hp
  have hμ : ‖nodeBel_muK k‖ < 1 := (nodeBel_norm_muK_lt_iff hp').2 hp
  have hA := (nodeBel_hol_iff hk hp' (nodeBel_Amap (nodeBel_muK k))).2
    (by rw [nodeBel_dbarL_Amap, nodeBel_delL_Amap, mul_one])
  ext1 v
  refine nodeBel_Amap_injective hμ ?_
  rw [nodeBel_kOf_hol hμ, hA]

/-- For an invertible L, L ∘ k = i L exactly when k = L⁻¹ i L (k is the pull-back of i). -/
lemma nodeBel_hol_iff_pull (L : ℂ ≃L[ℝ] ℂ) (k : ℂ →L[ℝ] ℂ) :
    (∀ v, L (k v) = I * L v) ↔
      k = (L.symm : ℂ →L[ℝ] ℂ) ∘L nodeBel_Jc ∘L (L : ℂ →L[ℝ] ℂ) := by
  constructor
  · intro h
    ext1 v
    apply L.injective
    simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, comp_apply,
      ContinuousLinearEquiv.apply_symm_apply, nodeBel_Jc_apply]
    exact h v
  · intro h v
    rw [h]
    simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, comp_apply,
      ContinuousLinearEquiv.apply_symm_apply, nodeBel_Jc_apply]

/-! ## Fields of complex structures and the Beltrami equation -/

/-- The Beltrami coefficient z ↦ μ_{k(z)} of a field k of complex structures on ℂ. -/
def nodeBel_muF (k : ℂ → ℂ →L[ℝ] ℂ) (z : ℂ) : ℂ := nodeBel_muK (k z)

/-- **k = ψ^*i ⟺ ∂̄ψ = μ_k ∂ψ**, pointwise: ψ is holomorphic from k to i at z exactly when
∂̄ψ(z) = μ_{k(z)} ∂ψ(z). -/
theorem nodeBel_beltrami_iff {k : ℂ → ℂ →L[ℝ] ℂ} (hk : ∀ z v, k z (k z v) = -v)
    (hp : ∀ z, 0 < (k z 1).im) (ψ : ℂ → ℂ) (z : ℂ) :
    (∀ v, fderiv ℝ ψ z (k z v) = I * fderiv ℝ ψ z v) ↔
      nodeBel_dbarF ψ z = nodeBel_muF k z * nodeBel_delF ψ z :=
  nodeBel_hol_iff (hk z) (nodeBel_ne_negI_of_im (hp z)) _

lemma nodeBel_muK_Jc : nodeBel_muK nodeBel_Jc = 0 := by
  simp [nodeBel_muK, nodeBel_Jc_apply]

lemma nodeBel_kOf_zero : nodeBel_kOf 0 = nodeBel_Jc := by
  ext1 v; simp [nodeBel_kOf_apply, nodeBel_Jc_apply]

lemma nodeBel_contDiff_muF {k : ℂ → ℂ →L[ℝ] ℂ} (hk : ContDiff ℝ ∞ k)
    (hp : ∀ z, 0 < (k z 1).im) : ContDiff ℝ ∞ (nodeBel_muF k) := by
  have h1 : ContDiff ℝ ∞ (fun z => k z 1) := hk.clm_apply contDiff_const
  have h2 : ContDiff ℝ ∞ (fun z => I - Complex.conjCLE (k z 1)) :=
    contDiff_const.sub (Complex.conjCLE.contDiff.comp h1)
  have e : nodeBel_muF k = fun z => (k z 1 - I) * (fun z => I - Complex.conjCLE (k z 1))⁻¹ z := by
    funext z; simp [nodeBel_muF, nodeBel_muK, div_eq_mul_inv]
  rw [e]
  exact (h1.sub contDiff_const).mul
    (h2.inv fun z => by simpa using nodeBel_conj_ne (nodeBel_ne_negI_of_im (hp z)))

/-- **Uniformization of a complex structure near j on ℂ.** Let s > 2, m > s + 2 and R be given.
There is δ > 0 such that for every smooth field k of complex structures on ℂ inducing the
orientation and equal to i outside the disc of radius R, its Beltrami coefficient μ_k is a
Schwartz map supported in that disc, and if ‖μ_k‖_{C^m} < δ, then ψ = ψ_{μ_k} is a
homeomorphism of ℂ, C¹ with C¹ inverse, and k = ψ^*i: k(z) = Dψ(z)⁻¹ i Dψ(z) at every z. -/
theorem nodeBel_acs_unif_partial {s : ℝ≥0} (hs : 2 < (s : ℝ)) {m : ℕ} (hm : (s : ℝ) + 2 < m)
    (R : ℝ) :
    ∃ δ > 0, ∀ k : ℂ → ℂ →L[ℝ] ℂ, ContDiff ℝ ∞ k → (∀ z v, k z (k z v) = -v) →
      (∀ z, 0 < (k z 1).im) → (∀ z, R < ‖z‖ → k z = nodeBel_Jc) →
      ∃ μ : 𝓢(ℂ, ℂ), ⇑μ = nodeBel_muF k ∧ tsupport μ ⊆ closedBall 0 R ∧
        (nodeBel_Cm m μ < δ →
          ∃ e : ℂ ≃ₜ ℂ, ⇑e = nodeBel_psi s μ ∧ ContDiff ℝ 1 (nodeBel_psi s μ) ∧
            ContDiff ℝ 1 e.symm ∧
            ∀ z, ∃ L : ℂ ≃L[ℝ] ℂ, (L : ℂ →L[ℝ] ℂ) = fderiv ℝ (nodeBel_psi s μ) z ∧
              k z = (L.symm : ℂ →L[ℝ] ℂ) ∘L nodeBel_Jc ∘L (L : ℂ →L[ℝ] ℂ)) := by
  obtain ⟨δ₁, hδ₁, H₁⟩ := nodeBel_psi_reg_partial hs (k := 1) (by push_cast; linarith) hm R
  obtain ⟨δ₂, hδ₂, H₂⟩ := nodeBel_psi_homeo_partial hs hm R
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun k hk hkk hp hfar => ?_⟩
  have hsupp : support (nodeBel_muF k) ⊆ closedBall 0 R := fun z hz => by
    by_contra h
    apply hz
    rw [mem_closedBall, dist_zero_right, not_le] at h
    simp [nodeBel_muF, hfar z h, nodeBel_muK_Jc]
  have hts : tsupport (nodeBel_muF k) ⊆ closedBall 0 R :=
    closure_minimal hsupp isClosed_closedBall
  have hc : HasCompactSupport (nodeBel_muF k) :=
    (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset (isClosed_tsupport _) hts
  set μ : 𝓢(ℂ, ℂ) := hc.toSchwartzMap (nodeBel_contDiff_muF hk hp)
  have hμ : ⇑μ = nodeBel_muF k := rfl
  have hμR : tsupport μ ⊆ closedBall 0 R := by rw [hμ]; exact hts
  refine ⟨μ, hμ, hμR, fun hCm => ?_⟩
  obtain ⟨hψ1, e, he, he1, hinv, -⟩ := H₁ μ hμR (lt_of_lt_of_le hCm (min_le_left _ _))
  obtain ⟨hq, -⟩ := H₂ μ hμR (lt_of_lt_of_le hCm (min_le_right _ _))
  have hK : 2 ^ ((s : ℝ) / 2) * ‖nodeBel_mulK s μ‖ < 1 := by linarith
  obtain ⟨-, -, hB⟩ :=
    nodeBel_psi_beltrami_partial hs (nodeBel_hasCompactSupport_of_tsupport hμR) hK
  refine ⟨e, he, by exact_mod_cast hψ1, by exact_mod_cast he1, fun z => ?_⟩
  obtain ⟨L, hL⟩ := hinv z
  refine ⟨L, hL, (nodeBel_hol_iff_pull L (k z)).1 fun v => ?_⟩
  have h := (nodeBel_beltrami_iff hkk hp (nodeBel_psi s μ) z).2 (hB z)
  have h' := h v
  rw [← hL] at h'
  simpa using h'

/-- **Normalization.** If ψ is differentiable and holomorphic from k to i and ψ(1) ≠ ψ(0), the
affine map φ = (ψ − ψ(0))/(ψ(1) − ψ(0)) keeps 0 and 1 in place and is again holomorphic from k
to i. -/
lemma nodeBel_normalize {ψ : ℂ → ℂ} (hψ : Differentiable ℝ ψ) {k : ℂ → ℂ →L[ℝ] ℂ}
    (hh : ∀ z v, fderiv ℝ ψ z (k z v) = I * fderiv ℝ ψ z v) :
    (fun z => (ψ 1 - ψ 0)⁻¹ * (ψ z - ψ 0)) 0 = 0 ∧
      (ψ 1 ≠ ψ 0 → (fun z => (ψ 1 - ψ 0)⁻¹ * (ψ z - ψ 0)) 1 = 1) ∧
      ∀ z v, fderiv ℝ (fun z => (ψ 1 - ψ 0)⁻¹ * (ψ z - ψ 0)) z (k z v) =
        I * fderiv ℝ (fun z => (ψ 1 - ψ 0)⁻¹ * (ψ z - ψ 0)) z v := by
  refine ⟨by simp, fun h => inv_mul_cancel₀ (sub_ne_zero.2 h), fun z v => ?_⟩
  have hd : HasFDerivAt (fun z => (ψ 1 - ψ 0)⁻¹ * (ψ z - ψ 0))
      ((ψ 1 - ψ 0)⁻¹ • fderiv ℝ ψ z) z :=
    ((hψ z).hasFDerivAt.sub_const (ψ 0)).const_mul _
  rw [hd.fderiv, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, hh]
  ring

/-- **Witness**: for every δ > 0 there is a smooth field k of complex structures on ℂ, not
identically i, inducing the orientation, equal to i outside the disc of radius 2, whose
Beltrami coefficient has C^6 norm below δ. Here k = k_μ for a small nonzero μ ∈ C_c^∞. -/
lemma nodeBel_acs_unif_witness {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℂ → ℂ →L[ℝ] ℂ, (∃ z, k z ≠ nodeBel_Jc) ∧ ContDiff ℝ ∞ k ∧
      (∀ z v, k z (k z v) = -v) ∧ (∀ z, 0 < (k z 1).im) ∧
      (∀ z, 2 < ‖z‖ → k z = nodeBel_Jc) ∧
      ∀ μ : 𝓢(ℂ, ℂ), ⇑μ = nodeBel_muF k → nodeBel_Cm 6 μ < δ := by
  obtain ⟨μ₀, h0, hR, hC⟩ := nodeBel_small_nbhd_witness_partial 6 le_rfl (lt_min hδ one_pos)
  have hsup : ∀ z, ‖μ₀ z‖ < 1 := fun z => by
    have h1 := SchwartzMap.norm_le_seminorm ℝ μ₀ z
    have h2 : SchwartzMap.seminorm ℝ 0 0 μ₀ ≤ nodeBel_Cm 6 μ₀ :=
      Finset.single_le_sum (f := fun i => SchwartzMap.seminorm ℝ 0 i μ₀)
        (fun i _ => apply_nonneg _ _) (Finset.mem_range.2 (by norm_num))
    linarith [min_le_right δ 1]
  set k : ℂ → ℂ →L[ℝ] ℂ := fun z => nodeBel_kOf (μ₀ z)
  have hmu : nodeBel_muF k = ⇑μ₀ := funext fun z => nodeBel_muK_kOf (hsup z)
  have hn : ContDiff ℝ ∞ (fun z => (Complex.normSq (μ₀ z) : ℂ)) := by
    have e : (fun z => (Complex.normSq (μ₀ z) : ℂ)) =
        fun z => μ₀ z * Complex.conjCLE (μ₀ z) := funext fun z => by
      simp [nodeBel_mul_conj]
    rw [e]
    exact (μ₀.smooth ⊤).mul (Complex.conjCLE.contDiff.comp (μ₀.smooth ⊤))
  have hd : ∀ z, (fun z => 1 - (Complex.normSq (μ₀ z) : ℂ)) z ≠ 0 := fun z =>
    nodeBel_normSq_ne (hsup z)
  have hdi := (contDiff_const.sub hn).inv hd
  have ha : ContDiff ℝ ∞ (fun z => I * (1 + (Complex.normSq (μ₀ z) : ℂ)) /
      (1 - (Complex.normSq (μ₀ z) : ℂ))) := by
    simp only [div_eq_mul_inv]
    exact (contDiff_const.mul (contDiff_const.add hn)).mul hdi
  have hb : ContDiff ℝ ∞ (fun z => 2 * I * μ₀ z / (1 - (Complex.normSq (μ₀ z) : ℂ))) := by
    simp only [div_eq_mul_inv]
    exact (contDiff_const.mul (μ₀.smooth ⊤)).mul hdi
  refine ⟨k, ?_, (ha.smul contDiff_const).add (hb.smul contDiff_const),
    fun z v => nodeBel_kOf_sq (hsup z) v, fun z => nodeBel_kOf_im (hsup z), fun z hz => ?_,
    fun μ hμ => ?_⟩
  · obtain ⟨z, hz⟩ : ∃ z, μ₀ z ≠ 0 := by
      by_contra h
      exact h0 (SchwartzMap.ext fun z => by_contra fun hz => h ⟨z, by simpa using hz⟩)
    refine ⟨z, fun e => hz ?_⟩
    have := congrFun hmu z
    rw [nodeBel_muF, e, nodeBel_muK_Jc] at this
    exact this.symm
  · have hz0 : μ₀ z = 0 := image_eq_zero_of_notMem_tsupport fun h => by
      have := hR h; rw [mem_closedBall, dist_zero_right] at this; linarith
    change nodeBel_kOf (μ₀ z) = _
    rw [hz0, nodeBel_kOf_zero]
  · have : μ = μ₀ := SchwartzMap.ext fun z => by rw [hμ, hmu]
    rw [this]; linarith [min_le_left δ 1]

end GWMemoir
