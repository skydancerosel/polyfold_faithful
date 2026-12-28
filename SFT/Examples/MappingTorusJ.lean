import SFT.Examples.MappingTorus

/-!
# The almost complex structure on the mapping torus of a hyperbolic matrix

Let `A ∈ SL(2, ℤ)` with `tr A > 2`. Then `A` has the eigenvalues `e^{±μ}`, `μ > 0`. Let `e_U`, `e_S` be eigenvectors with `ω(e_U, e_S) = 1` for `ω = dx ∧ dy`. The field `J`, with `J(e^{μt} e_U) = e^{-μt} e_S` and `J ∂_t = 0`, is invariant under the group of the mapping torus, and it is compatible with `(dt, dx ∧ dy)` in the sense of Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.1.

* `EigenBasis A`: `μ`, `e_U`, `e_S`; **`exists_eigenBasis`**: they exist if `tr A > 2`.
* `EigenBasis.U`, `EigenBasis.S`: the coordinates, `v = t ∂_t + U e_U + S e_S`.
* **`EigenBasis.mappingTorusJ`**: the compatible `J`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.longLine false

open Set Function Filter Topology Module
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace SFT

open MulAction QuotientMfd E3

variable {A : SL(2, ℤ)}

/-- **The eigenvectors of a hyperbolic matrix** `A ∈ SL(2, ℤ)`, with the eigenvalues `e^μ` and `e^{-μ}`, and `ω(e_U, e_S) = 1`. -/
structure EigenBasis (A : SL(2, ℤ)) where
  /-- the logarithm of the larger eigenvalue -/
  μ : ℝ
  pos : 0 < μ
  /-- the eigenvector for `e^μ` -/
  eU : E3
  /-- the eigenvector for `e^{-μ}` -/
  eS : E3
  t_eU : t eU = 0
  t_eS : t eS = 0
  map_eU : mapL A eU = Real.exp μ • eU
  map_eS : mapL A eS = Real.exp (-μ) • eS
  om : stdOm 1 ![eU, eS] = 1

/-- **A matrix `A ∈ SL(2, ℤ)` with `tr A > 2` has such eigenvectors.** -/
theorem exists_eigenBasis (h : 2 < A 0 0 + A 1 1) : Nonempty (EigenBasis A) := by
  have hd : (A 0 0 : ℝ) * A 1 1 - A 0 1 * A 1 0 = 1 := det_real A
  have hdz : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by have := A.det_coe; rwa [Matrix.det_fin_two] at this
  have hb : (A 0 1 : ℝ) ≠ 0 := fun h0 => by
    have h1 : A 0 1 = 0 := by exact_mod_cast h0
    rw [h1, zero_mul, sub_zero] at hdz
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdz with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> omega
  have ht : (2 : ℝ) < A 0 0 + A 1 1 := by exact_mod_cast h
  set a : ℝ := ((A 0 0 : ℤ) : ℝ)
  set b : ℝ := ((A 0 1 : ℤ) : ℝ)
  set c : ℝ := ((A 1 0 : ℤ) : ℝ)
  set d : ℝ := ((A 1 1 : ℤ) : ℝ)
  let s := Real.sqrt ((a + d) ^ 2 - 4)
  have hs : s ^ 2 = (a + d) ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  have hs0 : 0 < s := Real.sqrt_pos.2 (by nlinarith)
  let l := (a + d + s) / 2
  have hl1 : 1 < l := by change 1 < (a + d + s) / 2; linarith
  have hl : l ^ 2 = (a + d) * l - 1 := by change ((a + d + s) / 2) ^ 2 = (a + d) * ((a + d + s) / 2) - 1; linear_combination hs / 4
  have hl0 : 0 < l := by linarith
  have hinv : l⁻¹ = a + d - l := by rw [inv_eq_iff_eq_inv, ← one_div, eq_div_iff (by nlinarith)]; linear_combination -hl
  have hD : b * (l⁻¹ - l) ≠ 0 := mul_ne_zero hb (by have := inv_lt_one_of_one_lt₀ hl1; linarith)
  have he : Real.exp (Real.log l) = l := Real.exp_log hl0
  have he' : Real.exp (-Real.log l) = l⁻¹ := by rw [Real.exp_neg, he]
  refine ⟨⟨Real.log l, Real.log_pos hl1, E3.mk 0 b (l - a), (b * (l⁻¹ - l))⁻¹ • E3.mk 0 b (l⁻¹ - a), rfl, mul_zero _, ?_, ?_, ?_⟩⟩
  · rw [he]
    refine ext' (mul_zero l).symm ?_ ?_
    · change a * b + b * (l - a) = l * b; ring
    · change c * b + d * (l - a) = l * (l - a); linear_combination -hl - hd
  · rw [map_smul, he', smul_comm]
    congr 1
    refine ext' (mul_zero l⁻¹).symm ?_ ?_
    · change a * b + b * (l⁻¹ - a) = l⁻¹ * b; ring
    · change c * b + d * (l⁻¹ - a) = l⁻¹ * (l⁻¹ - a); rw [hinv]; linear_combination -hl - hd
  · rw [stdOm_eq]
    change b * ((b * (l⁻¹ - l))⁻¹ * (l⁻¹ - a)) - (b * (l⁻¹ - l))⁻¹ * b * (l - a) = 1
    rw [show b * ((b * (l⁻¹ - l))⁻¹ * (l⁻¹ - a)) - (b * (l⁻¹ - l))⁻¹ * b * (l - a) = (b * (l⁻¹ - l))⁻¹ * (b * (l⁻¹ - l)) by ring, inv_mul_cancel₀ hD]

namespace EigenBasis

variable (e : EigenBasis A)

/-- The coordinate `U`, `U(v) = ω(v, e_S)`. -/
def U : E3 →L[ℝ] ℝ := (twoL E3 (stdOm 1)).flip e.eS

/-- The coordinate `S`, `S(v) = ω(e_U, v)`. -/
def S : E3 →L[ℝ] ℝ := twoL E3 (stdOm 1) e.eU

theorem U_apply (v : E3) : e.U v = x v * y e.eS - x e.eS * y v := (twoL_apply _ _ _).trans (stdOm_eq _ _)

theorem S_apply (v : E3) : e.S v = x e.eU * y v - x v * y e.eU := (twoL_apply _ _ _).trans (stdOm_eq _ _)

theorem om' : x e.eU * y e.eS - x e.eS * y e.eU = 1 := (stdOm_eq _ _).symm.trans e.om

@[simp] theorem U_eU : e.U e.eU = 1 := (e.U_apply _).trans e.om'
@[simp] theorem U_eS : e.U e.eS = 0 := (e.U_apply _).trans (by ring)
@[simp] theorem S_eU : e.S e.eU = 0 := (e.S_apply _).trans (by ring)
@[simp] theorem S_eS : e.S e.eS = 1 := (e.S_apply _).trans e.om'
@[simp] theorem U_bas : e.U (bas 1 none) = 0 := by
  rw [U_apply]; change coordL 1 (some (0, 0)) (bas 1 none) * _ - _ * coordL 1 (some (0, 1)) (bas 1 none) = 0
  rw [coordL_bas, coordL_bas]; simp
@[simp] theorem S_bas : e.S (bas 1 none) = 0 := by
  rw [S_apply]; change _ * coordL 1 (some (0, 1)) (bas 1 none) - coordL 1 (some (0, 0)) (bas 1 none) * _ = 0
  rw [coordL_bas, coordL_bas]; simp

/-- `v = U(v) e_U + S(v) e_S` for `v` with `t(v) = 0`. -/
theorem eq_of_t_eq_zero {v : E3} (h : t v = 0) : v = e.U v • e.eU + e.S v • e.eS := by
  have h1 := e.om'
  refine ext' ?_ ?_ ?_
  · change t v = e.U v * t e.eU + e.S v * t e.eS; rw [h, e.t_eU, e.t_eS]; ring
  · change x v = e.U v * x e.eU + e.S v * x e.eS; rw [U_apply, S_apply]; linear_combination -(x v) * h1
  · change y v = e.U v * y e.eU + e.S v * y e.eS; rw [U_apply, S_apply]; linear_combination -(y v) * h1

/-- `ω = dU ∧ dS`. -/
theorem stdOm_eq_US (v w : E3) : stdOm 1 ![v, w] = e.U v * e.S w - e.U w * e.S v := by
  rw [stdOm_eq, U_apply, S_apply, U_apply, S_apply]; linear_combination -(x v * y w - x w * y v) * e.om'

/-! ## 1. The powers of `A` -/

theorem map_zpow_eU (k : ℤ) : mapL (A ^ k) e.eU = Real.exp (k * e.μ) • e.eU := by
  induction k using Int.induction_on with
  | zero => rw [zpow_zero, mapL_one]; simp
  | succ i ih =>
    rw [add_comm, zpow_add, zpow_one, mapL_mul, ih, map_smul, e.map_eU, smul_smul, ← Real.exp_add]
    congr 2; push_cast; ring
  | pred i ih =>
    have h1 : mapL A⁻¹ e.eU = Real.exp (-e.μ) • e.eU := by
      have h2 : mapL A⁻¹ (mapL A e.eU) = e.eU := by rw [← mapL_mul, inv_mul_cancel, mapL_one]
      rw [e.map_eU, map_smul] at h2
      rw [← h2, smul_smul, ← Real.exp_add]; simp [h2]
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, mapL_mul, ih, map_smul, h1, smul_smul, ← Real.exp_add]
    congr 2; push_cast; ring

theorem map_zpow_eS (k : ℤ) : mapL (A ^ k) e.eS = Real.exp (-(k * e.μ)) • e.eS := by
  induction k using Int.induction_on with
  | zero => rw [zpow_zero, mapL_one]; simp
  | succ i ih =>
    rw [add_comm, zpow_add, zpow_one, mapL_mul, ih, map_smul, e.map_eS, smul_smul, ← Real.exp_add]
    congr 2; push_cast; ring
  | pred i ih =>
    have h1 : mapL A⁻¹ e.eS = Real.exp e.μ • e.eS := by
      have h2 : mapL A⁻¹ (mapL A e.eS) = e.eS := by rw [← mapL_mul, inv_mul_cancel, mapL_one]
      rw [e.map_eS, map_smul] at h2
      rw [← h2, smul_smul, ← Real.exp_add]; simp [h2]
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, mapL_mul, ih, map_smul, h1, smul_smul, ← Real.exp_add]
    congr 2; push_cast; ring

/-- `U(A^k v) = e^{kμ} U(v)`. -/
theorem U_map (k : ℤ) (v : E3) : e.U (mapL (A ^ k) v) = Real.exp (k * e.μ) * e.U v := by
  have h1 : stdOm 1 ![mapL (A ^ k) v, mapL (A ^ k) e.eS] = stdOm 1 ![v, e.eS] := stdOm_mapL _ _ _
  rw [map_zpow_eS, stdOm_eq_US, stdOm_eq_US, map_smul, map_smul, U_eS, S_eS, Real.exp_neg] at h1
  have h2 := (Real.exp_pos (k * e.μ)).ne'
  simp only [smul_eq_mul, mul_zero, zero_mul, sub_zero, mul_one] at h1
  rw [← h1]; field_simp

/-- `S(A^k v) = e^{-kμ} S(v)`. -/
theorem S_map (k : ℤ) (v : E3) : e.S (mapL (A ^ k) v) = Real.exp (-(k * e.μ)) * e.S v := by
  have h1 : stdOm 1 ![mapL (A ^ k) e.eU, mapL (A ^ k) v] = stdOm 1 ![e.eU, v] := stdOm_mapL _ _ _
  rw [map_zpow_eU, stdOm_eq_US, stdOm_eq_US, map_smul, map_smul, U_eU, S_eU] at h1
  have h2 := (Real.exp_pos (k * e.μ)).ne'
  simp only [smul_eq_mul, mul_zero, sub_zero, mul_one, one_mul] at h1
  rw [← h1, Real.exp_neg]; field_simp

/-! ## 2. The almost complex structure -/

/-- **The field `J` on `ℝ³`**: `J(e^{μt} e_U) = e^{-μt} e_S`, `J(e^{-μt} e_S) = -e^{μt} e_U`, `J ∂_t = 0`. -/
def JE (p : E3) : E3 →L[ℝ] E3 := Real.exp (-(2 * e.μ * t p)) • e.U.smulRight e.eS - Real.exp (2 * e.μ * t p) • e.S.smulRight e.eU

theorem JE_apply (p v : E3) : e.JE p v = (Real.exp (-(2 * e.μ * t p)) * e.U v) • e.eS - (Real.exp (2 * e.μ * t p) * e.S v) • e.eU := by
  change Real.exp (-(2 * e.μ * t p)) • (e.U v • e.eS) - Real.exp (2 * e.μ * t p) • (e.S v • e.eU) = _
  rw [smul_smul, smul_smul]

theorem U_JE (p v : E3) : e.U (e.JE p v) = -(Real.exp (2 * e.μ * t p) * e.S v) := by
  rw [JE_apply, map_sub, map_smul, map_smul, U_eU, U_eS]; simp

theorem S_JE (p v : E3) : e.S (e.JE p v) = Real.exp (-(2 * e.μ * t p)) * e.U v := by
  rw [JE_apply, map_sub, map_smul, map_smul, S_eU, S_eS]; simp

theorem t_JE (p v : E3) : t (e.JE p v) = 0 := by
  rw [JE_apply]
  change _ * t e.eS - _ * t e.eU = 0
  rw [e.t_eU, e.t_eS]; ring

theorem contDiff_JE : ContDiff ℝ ∞ e.JE := by
  have ht : ContDiff ℝ ∞ fun p : E3 => t p := (coordL 1 none).contDiff
  exact ((Real.contDiff_exp.comp (contDiff_const.mul ht).neg).smul contDiff_const).sub ((Real.contDiff_exp.comp (contDiff_const.mul ht)).smul contDiff_const)

/-- **`J` is invariant** under the group of the mapping torus. -/
theorem isInvariantEnd_JE : IsInvariantEnd (DeckGroup A) e.JE := fun g p v => by
  have ht : t (g • p) = t p + g.k := rfl
  rw [DeckGroup.fderiv_smul, JE_apply, JE_apply, map_sub, map_smul, map_smul, map_zpow_eU, map_zpow_eS, U_map, S_map, ht, smul_smul, smul_smul]
  congr 2
  · have h : Real.exp (-(2 * e.μ * (t p + g.k))) * Real.exp (g.k * e.μ) = Real.exp (-(2 * e.μ * t p)) * Real.exp (-(g.k * e.μ)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    linear_combination e.U v * h
  · have h : Real.exp (2 * e.μ * (t p + g.k)) * Real.exp (-(g.k * e.μ)) = Real.exp (2 * e.μ * t p) * Real.exp (g.k * e.μ) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    linear_combination e.S v * h

/-- `ω(v, J w) = e^{-2μt} U(v) U(w) + e^{2μt} S(v) S(w)`. -/
theorem stdOm_JE (p v w : E3) : stdOm 1 ![v, e.JE p w] = Real.exp (-(2 * e.μ * t p)) * (e.U v * e.U w) + Real.exp (2 * e.μ * t p) * (e.S v * e.S w) := by
  rw [e.stdOm_eq_US, U_JE, S_JE]; ring

/-- **The compatible almost complex structure on the mapping torus** of a hyperbolic matrix. -/
def mappingTorusJ : (mappingTorusSH A).CompatibleJ where
  J q := e.JE (lift q)
  smooth := contDiffOn_endChart_descend e.isInvariantEnd_JE e.contDiff_JE
  reeb q := by rw [mappingTorusSH_reeb, JE_apply]; simp
  mem_xi q v := (mem_xi_mappingTorusSH A).2 (e.t_JE _ _)
  sq q v hv := by
    rw [mem_xi_mappingTorusSH] at hv
    have h1 : Real.exp (-(2 * e.μ * t (lift q))) * Real.exp (2 * e.μ * t (lift q)) = 1 := by rw [← Real.exp_add]; simp
    rw [JE_apply, U_JE, S_JE]
    conv_rhs => rw [e.eq_of_t_eq_zero hv]
    rw [show Real.exp (-(2 * e.μ * t (lift q))) * -(Real.exp (2 * e.μ * t (lift q)) * e.S v) = -e.S v by linear_combination -(e.S v) * h1,
      show Real.exp (2 * e.μ * t (lift q)) * (Real.exp (-(2 * e.μ * t (lift q))) * e.U v) = e.U v by linear_combination (e.U v) * h1]
    rw [neg_smul, neg_add]; abel
  symm q u _ v _ := (e.stdOm_JE _ u v).trans ((e.stdOm_JE _ v u).trans (by ring)).symm
  pos q v hv hv0 := by
    rw [mem_xi_mappingTorusSH] at hv
    refine lt_of_lt_of_eq ?_ (e.stdOm_JE _ v v).symm
    have h1 := Real.exp_pos (-(2 * e.μ * t (lift q)))
    have h2 := Real.exp_pos (2 * e.μ * t (lift q))
    by_cases hU : e.U v = 0
    · have hS : e.S v ≠ 0 := fun hS => hv0 (by rw [e.eq_of_t_eq_zero hv, hU, hS]; simp)
      exact add_pos_of_nonneg_of_pos (mul_nonneg h1.le (mul_self_nonneg _)) (mul_pos h2 (mul_self_pos.2 hS))
    · exact add_pos_of_pos_of_nonneg (mul_pos h1 (mul_self_pos.2 hU)) (mul_nonneg h2.le (mul_self_nonneg _))

theorem mappingTorusJ_J (q : MappingTorus A) : e.mappingTorusJ.J q = e.JE (lift q) := rfl

end EigenBasis

end SFT
