import SFT.Filler.Witness
import SFT.Orbit.CoretractionFormula

/-!
# The data of the splicing along a periodic orbit

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Definitions 3.12, 3.17 and Section 3.6; *Lectures on Polyfolds and Symplectic
Field Theory*, §11 and §18.3.

The parameters are `v = (r, (c^x, c^y, m, ϑ)) ∈ ℝ × ℝ⁴`, centred at `(0, p₀)`; the gluing parameter is `a = ρ(r, c^y - c^x) e^{-2πiϑ}`
(`coreGl`), on the open set where `ρ` is defined and `|a| < 1/4`; `r < 0` is allowed there.  The coefficients are given by loops
`M(u)`, `u ∈ ℝ/ℤ`, along the simple orbit: `M(kt + m)` in the coordinate `t` and `M(kt' + m + kϑ)` in the coordinate `t'`.

* `OrbitLoops ι κ`: `J`, `S`, `X`, `Y` as functions of `u`.
* **`orbitNeck L hk T p₀ : NeckData (ℝ × ℝ⁴) ι κ`**, with `C = {r ≥ 0}`.  Over `C` the coefficients match, because `ϑ(a) = ϑ` modulo `ℤ` for
  `r > 0` (`glTwist_orbitGluing`); for `r < 0` one has `ϑ(a) = ϑ + 1/2`, and for odd `k` they do not match when the loops do not have the
  period `1/2`: **`not_match_of_neg`**.
* `isPartialQuadrant_nonneg`: `C` is a partial quadrant.
* **`rotLoops`**, **`exists_rot_isoAt`**, **`exists_rot_spliceFiller`**: an example with `k = 1`, `J = i`, `S = 2π`, `X = e^{2πiu}`; these loops do not have
  the period `1/2` (`rotLoops_half`), the matching over `r ≥ 0` holds, and (F) holds for all parameters.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff RealInnerProductSpace
open Set Filter Topology MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT.Filler

/-- `{(r, p) | r ≥ 0}` is a partial quadrant in `ℝ × W`. -/
theorem isPartialQuadrant_nonneg {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] :
    IsPartialQuadrant (ScBanach.const (ℝ × W)) {q : ℝ × W | 0 ≤ q.1} := by
  let e : (ℝ × W) ≃L[ℝ] ((Fin 1 → ℝ) × W) := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.prodCongr (ContinuousLinearEquiv.refl ℝ W)
  refine ⟨1, ScBanach.const W, { lvl := fun _ => e, incl_comm := fun _ _ => rfl }, ?_⟩
  ext q
  change 0 ≤ q.1 ↔ ∀ i : Fin 1, 0 ≤ (e q).1 i
  exact ⟨fun h _ => h, fun h => h 0⟩

/-! ## 1. Loops with a phase -/

section Phase

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {κ ι : Type}

/-- The family `M(kt + μ(p))`. -/
def phaseMat (M : κ → ι → ℝ → ℝ) (hM : ∀ j i, ContDiff ℝ ∞ (M j i)) (hP : ∀ j i, Function.Periodic (M j i) 1) (k : ℤ) {μ : P → ℝ}
    (hμ : ContDiff ℝ ∞ μ) : LoopMat P κ ι where
  B j i x := M j i (k * x.2 + μ x.1)
  smooth j i := (hM j i).comp ((contDiff_const.mul contDiff_snd).add (hμ.comp contDiff_fst))
  periodic j i p t := by
    have h := (hP j i).int_mul k (k * t + μ p)
    rw [mul_one] at h
    rw [← h]
    change M j i (k * (t + 1) + μ p) = _
    congr 1; ring

lemma phaseMat_apply (M : κ → ι → ℝ → ℝ) (hM : ∀ j i, ContDiff ℝ ∞ (M j i)) (hP : ∀ j i, Function.Periodic (M j i) 1) (k : ℤ) {μ : P → ℝ}
    (hμ : ContDiff ℝ ∞ μ) (j : κ) (i : ι) (p : P) (t : ℝ) : (phaseMat M hM hP k hμ).B j i (p, t) = M j i (k * t + μ p) := rfl

lemma per_int {f : ℝ → ℝ} (hf : Function.Periodic f 1) (n : ℤ) (x : ℝ) : f (x + n) = f x := by
  have h := hf.int_mul n x
  rwa [mul_one] at h

/-- The mean of `f(kt + m)` is the mean of `f`. -/
lemma integral_covered {f : ℝ → ℝ} (hc : Continuous f) (hf : Function.Periodic f 1) {k : ℤ} (hk : k ≠ 0) (m : ℝ) :
    ∫ t in Ioc (0 : ℝ) 1, f (k * t + m) = ∫ t in Ioc (0 : ℝ) 1, f t := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  rw [← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_add f hk' m, mul_zero, zero_add, mul_one, add_comm (k : ℝ) m]
  have h := hf.intervalIntegral_add_zsmul_eq k m fun _ _ => hc.intervalIntegrable _ _
  rw [zsmul_eq_mul, mul_one] at h
  rw [h, zsmul_eq_mul, hf.intervalIntegral_add_eq m 0, zero_add, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hk', one_mul]

end Phase

/-! ## 2. The data -/

/-- `J`, `S`, the asymptotic constants `X_i` and the dual loops `Y_i`, as functions of `u ∈ ℝ/ℤ` along the simple orbit. -/
structure OrbitLoops (ι κ : Type) [Fintype ι] [DecidableEq κ] where
  /-- the almost complex structure -/
  J : ι → ι → ℝ → ℝ
  /-- the zeroth order term -/
  S : ι → ι → ℝ → ℝ
  /-- the asymptotic constants, in the columns -/
  X : ι → κ → ℝ → ℝ
  /-- the dual loops, in the rows -/
  Y : κ → ι → ℝ → ℝ
  smooth_J : ∀ i j, ContDiff ℝ ∞ (J i j)
  smooth_S : ∀ i j, ContDiff ℝ ∞ (S i j)
  smooth_X : ∀ i j, ContDiff ℝ ∞ (X i j)
  smooth_Y : ∀ i j, ContDiff ℝ ∞ (Y i j)
  periodic_J : ∀ i j, Function.Periodic (J i j) 1
  periodic_S : ∀ i j, Function.Periodic (S i j) 1
  periodic_X : ∀ i j, Function.Periodic (X i j) 1
  periodic_Y : ∀ i j, Function.Periodic (Y i j) 1
  dual : ∀ i j, ∫ u in Ioc (0 : ℝ) 1, ∑ l, Y i l u * X l j u = if i = j then 1 else 0

/-- `m(v)`, the phase in the coordinate `t`. -/
def phX (p₀ : Par4) (v : ℝ × Par4) : ℝ := (p₀ + v.2).2.2.1

/-- `m(v) + k ϑ(v)`, the phase in the coordinate `t'`. -/
def phY (k : ℤ) (p₀ : Par4) (v : ℝ × Par4) : ℝ := (p₀ + v.2).2.2.1 + k * (p₀ + v.2).2.2.2

lemma contDiff_phX (p₀ : Par4) : ContDiff ℝ ∞ (phX p₀) := by unfold phX; fun_prop
lemma contDiff_phY (k : ℤ) (p₀ : Par4) : ContDiff ℝ ∞ (phY k p₀) := by unfold phY; fun_prop

/-- The parameters `v` centred at `(0, p₀)`. -/
def cenPar (p₀ : Par4) (v : ℝ × Par4) : ℝ × Par4 := (v.1, p₀ + v.2)

lemma contDiff_cenPar (p₀ : Par4) : ContDiff ℝ ∞ (cenPar p₀) := by unfold cenPar; fun_prop

/-- `kt + m` and `k(t - ϑ(a)) + m + kϑ` differ by an integer, for `r > 0`. -/
lemma phase_match {T : ℝ} (k : ℤ) (p₀ : Par4) {v : ℝ × Par4} (hv : cenPar p₀ v ∈ corePar T) (hr : 0 < v.1) :
    ∃ n : ℤ, ∀ t : ℝ, k * t + phX p₀ v = (k * (t - glTwist (coreGl T (cenPar p₀ v))) + phY k p₀ v) + n := by
  obtain ⟨n, hn⟩ := glTwist_orbitGluing (T := T) (r := v.1) (c := (p₀ + v.2).2.1 - (p₀ + v.2).1) hr hv.1 (p₀ + v.2).2.2.2
  refine ⟨k * n, fun t => ?_⟩
  have e : glTwist (coreGl T (cenPar p₀ v)) = (p₀ + v.2).2.2.2 + n := hn
  rw [e, phX, phY]; push_cast; ring

lemma pos_of_ne {T : ℝ} {p₀ : Par4} {v : ℝ × Par4} (h1 : 0 ≤ v.1) (h2 : coreGl T (cenPar p₀ v) ≠ 0) : 0 < v.1 :=
  h1.lt_of_ne fun h => h2 (by
    have e : cenPar p₀ v = (0, p₀ + v.2) := Prod.ext h.symm rfl
    rw [e, coreGl_zero])

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- **The data of the splicing along a periodic orbit** with the covering number `k`, at the reference point `(0, p₀)`. -/
def orbitNeck (L : OrbitLoops ι κ) {k : ℤ} (hk : k ≠ 0) (T : ℝ) (p₀ : Par4) : NeckData (ℝ × Par4) ι κ where
  a v := coreGl T (cenPar p₀ v)
  D := {v | cenPar p₀ v ∈ corePar T}
  isOpen_D := (isOpen_corePar T).preimage (contDiff_cenPar p₀).continuous
  smooth_a := (contDiffOn_coreGl' T).comp (contDiff_cenPar p₀).contDiffOn fun _ h => h.1
  small _ h := h.2
  C := {v | 0 ≤ v.1}
  Jx := phaseMat L.J L.smooth_J L.periodic_J k (contDiff_phX p₀)
  Jy := phaseMat L.J L.smooth_J L.periodic_J k (contDiff_phY k p₀)
  Sx := phaseMat L.S L.smooth_S L.periodic_S k (contDiff_phX p₀)
  Sy := phaseMat L.S L.smooth_S L.periodic_S k (contDiff_phY k p₀)
  Xx := phaseMat L.X L.smooth_X L.periodic_X k (contDiff_phX p₀)
  Xy := phaseMat L.X L.smooth_X L.periodic_X k (contDiff_phY k p₀)
  Yx := phaseMat L.Y L.smooth_Y L.periodic_Y k (contDiff_phX p₀)
  Yy := phaseMat L.Y L.smooth_Y L.periodic_Y k (contDiff_phY k p₀)
  match_J v hv ha i j t := by
    obtain ⟨n, hn⟩ := phase_match k p₀ hv.1 (pos_of_ne hv.2 ha)
    simp only [phaseMat_apply, hn]; exact per_int (L.periodic_J i j) n _
  match_S v hv ha i j t := by
    obtain ⟨n, hn⟩ := phase_match k p₀ hv.1 (pos_of_ne hv.2 ha)
    simp only [phaseMat_apply, hn]; exact per_int (L.periodic_S i j) n _
  match_X v hv ha i j t := by
    obtain ⟨n, hn⟩ := phase_match k p₀ hv.1 (pos_of_ne hv.2 ha)
    simp only [phaseMat_apply, hn]; exact per_int (L.periodic_X i j) n _
  match_Y v hv ha i j t := by
    obtain ⟨n, hn⟩ := phase_match k p₀ hv.1 (pos_of_ne hv.2 ha)
    simp only [phaseMat_apply, hn]; exact per_int (L.periodic_Y i j) n _
  dual v _ _ i j := by
    simp only [phaseMat_apply]
    exact (integral_covered (f := fun u => ∑ l, L.Y i l u * L.X l j u)
      (continuous_finsetSum _ fun l _ => (L.smooth_Y i l).continuous.mul (L.smooth_X l j).continuous) (fun u => by simp only [L.periodic_Y _ _ u, L.periodic_X _ _ u]) hk _).trans
      (L.dual i j)

/-- The centre `(0, p₀)` belongs to `D ∩ C`. -/
theorem zero_mem_orbitNeck (L : OrbitLoops ι κ) {k : ℤ} (hk : k ≠ 0) {T : ℝ} (hT : 0 < T) (p₀ : Par4) :
    (0 : ℝ × Par4) ∈ (orbitNeck L hk T p₀).D ∧ (0 : ℝ × Par4) ∈ (orbitNeck L hk T p₀).C := by
  refine ⟨?_, show (0 : ℝ) ≤ 0 from le_rfl⟩
  change (((0 : ℝ), p₀ + 0) : ℝ × Par4) ∈ corePar T
  exact mem_corePar_of_lengthDomain hT (zero_mem_lengthDomain _ _)

/-! ## 3. Negative values of `r` -/

/-- **For `r < 0` the rotation of the gluing parameter is `ϑ + 1/2`**, modulo `ℤ`. -/
theorem glTwist_of_neg {T r c : ℝ} (hr : r < 0) (h : (r, c) ∈ rhoDomain T) (ϑ : ℝ) :
    ∃ n : ℤ, glTwist (orbitGluing T r c ϑ) = ϑ + 1 / 2 + n := by
  have h0 : orbitRho T r c < 0 := div_neg_of_neg_of_pos hr h.2
  have hn : ‖orbitGluing T r c ϑ‖ = -orbitRho T r c := by
    have h2 : -2 * (Real.pi : ℂ) * Complex.I * (ϑ : ℂ) = ((-2 * Real.pi * ϑ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [orbitGluing, norm_mul, h2, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonpos h0.le]
  have h1 := glTwist_spec (orbitGluing T r c ϑ)
  rw [hn] at h1
  have h2 : (orbitRho T r c : ℂ) ≠ 0 := by exact_mod_cast h0.ne
  have h3 : Complex.exp (-2 * Real.pi * Complex.I * ((ϑ + 1 / 2 : ℝ) : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * (glTwist (orbitGluing T r c ϑ) : ℂ)) := by
    have e1 : -2 * (Real.pi : ℂ) * Complex.I * ((ϑ + 1 / 2 : ℝ) : ℂ) = -2 * Real.pi * Complex.I * ϑ - Real.pi * Complex.I := by push_cast; ring
    rw [e1, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
    refine mul_left_cancel₀ h2 ?_
    rw [orbitGluing] at h1 ⊢
    push_cast at h1
    linear_combination -h1
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
  refine ⟨n, ?_⟩
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h4 : (2 * Real.pi * Complex.I) * (glTwist (orbitGluing T r c ϑ) : ℂ) = (2 * Real.pi * Complex.I) * ((ϑ + 1 / 2 : ℝ) + n) := by
    linear_combination hn
  have h5 := mul_left_cancel₀ (by simp [hpi]) h4
  exact_mod_cast h5

/-! ## 4. An example with loops which do not have the period `1/2` -/

/-- The loop `u ↦ e^{2πiu} z`. -/
def rotFun (z : ℂ) (u : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * u) * z

lemma contDiff_rotFun (z : ℂ) : ContDiff ℝ ∞ (rotFun z) :=
  (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp.mul contDiff_const

lemma rotFun_add_one (z : ℂ) (u : ℝ) : rotFun z (u + 1) = rotFun z u := by
  have e : 2 * (Real.pi : ℂ) * Complex.I * ((u + 1 : ℝ) : ℂ) = 2 * Real.pi * Complex.I * u + 2 * Real.pi * Complex.I := by push_cast; ring
  rw [rotFun, e, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, rotFun]

lemma rotFun_add_half (z : ℂ) (u : ℝ) : rotFun z (u + 1 / 2) = -rotFun z u := by
  have e : 2 * (Real.pi : ℂ) * Complex.I * ((u + 1 / 2 : ℝ) : ℂ) = 2 * Real.pi * Complex.I * u + Real.pi * Complex.I := by push_cast; ring
  rw [rotFun, e, Complex.exp_add, Complex.exp_pi_mul_I, rotFun]; ring

lemma inner_rotFun (z w : ℂ) (u : ℝ) : ⟪rotFun z u, rotFun w u⟫ = ⟪z, w⟫ := by
  have h : ‖Complex.exp (2 * Real.pi * Complex.I * u)‖ = 1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * u = ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have h2 : (starRingEnd ℂ) (Complex.exp (2 * Real.pi * Complex.I * u)) * Complex.exp (2 * Real.pi * Complex.I * u) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]; norm_num
  simp only [Complex.inner, rotFun, map_mul]
  congr 1
  linear_combination (starRingEnd ℂ z * w) * h2

local notation "bC" => Complex.orthonormalBasisOneI

/-- **The example**: `J = i`, `S = 2π`, `X_j(u) = e^{2πiu} b_j`, `Y = Xᵀ` on `ℂ`. -/
def rotLoops : OrbitLoops (Fin 2) (Fin 2) where
  J i j _ := Fredholm.matJ bC Fredholm.iStr i j
  S i j _ := ⟪bC i, (2 * Real.pi) • bC j⟫
  X i j u := ⟪bC i, rotFun (bC j) u⟫
  Y i j u := ⟪bC j, rotFun (bC i) u⟫
  smooth_J _ _ := contDiff_const
  smooth_S _ _ := contDiff_const
  smooth_X _ _ := contDiff_const.inner ℝ (contDiff_rotFun _)
  smooth_Y _ _ := contDiff_const.inner ℝ (contDiff_rotFun _)
  periodic_J _ _ _ := rfl
  periodic_S _ _ _ := rfl
  periodic_X i j u := congrArg (inner ℝ (bC i)) (rotFun_add_one (bC j) u)
  periodic_Y i j u := congrArg (inner ℝ (bC j)) (rotFun_add_one (bC i) u)
  dual i j := by
    have h : ∀ u, ∑ l, ⟪bC l, rotFun (bC i) u⟫ * ⟪bC l, rotFun (bC j) u⟫ = if i = j then 1 else 0 := fun u => by
      have h1 := OrthonormalBasis.sum_inner_mul_inner bC (rotFun (bC i) u) (rotFun (bC j) u)
      rw [inner_rotFun, orthonormal_iff_ite.1 (OrthonormalBasis.orthonormal bC)] at h1
      rw [← h1]
      exact Finset.sum_congr rfl fun l _ => by rw [real_inner_comm]
    simp only [h]
    simp

/-- The loops `X_j` change the sign under `u ↦ u + 1/2`; so they do not have the period `1/2`. -/
theorem rotLoops_half (i j : Fin 2) (u : ℝ) : rotLoops.X i j (u + 1 / 2) = -rotLoops.X i j u := by
  change ⟪bC i, rotFun (bC j) (u + 1 / 2)⟫ = -⟪bC i, rotFun (bC j) u⟫
  rw [rotFun_add_half, inner_neg_right]

/-- **Over `r < 0` the coefficients do not match**, for `k = 1` and these loops: the condition `p ∈ C` in `NeckData` is needed. -/
theorem not_match_of_neg {T : ℝ} (p₀ : Par4) {v : ℝ × Par4} (hv : v ∈ (orbitNeck rotLoops one_ne_zero T p₀).D) (hr : v.1 < 0) :
    ¬∀ i j t, (orbitNeck rotLoops one_ne_zero T p₀).Xx.B i j (v, t) =
      (orbitNeck rotLoops one_ne_zero T p₀).Xy.B i j (v, t - glTwist ((orbitNeck rotLoops one_ne_zero T p₀).a v)) := fun h => by
  obtain ⟨n, hn⟩ := glTwist_of_neg (T := T) (r := v.1) (c := (p₀ + v.2).2.1 - (p₀ + v.2).1) hr hv.1 (p₀ + v.2).2.2.2
  have h1 := h 0 0 (-(p₀ + v.2).2.2.1)
  have e : glTwist ((orbitNeck rotLoops one_ne_zero T p₀).a v) = (p₀ + v.2).2.2.2 + 1 / 2 + n := hn
  rw [e] at h1
  change rotLoops.X 0 0 ((1 : ℤ) * -(p₀ + v.2).2.2.1 + phX p₀ v) =
    rotLoops.X 0 0 ((1 : ℤ) * (-(p₀ + v.2).2.2.1 - ((p₀ + v.2).2.2.2 + 1 / 2 + n)) + phY 1 p₀ v) at h1
  rw [show ((1 : ℤ) : ℝ) * -(p₀ + v.2).2.2.1 + phX p₀ v = 0 by rw [phX]; push_cast; ring,
    show ((1 : ℤ) : ℝ) * (-(p₀ + v.2).2.2.1 - ((p₀ + v.2).2.2.2 + 1 / 2 + n)) + phY 1 p₀ v = 1 / 2 + ((-1 - n : ℤ) : ℝ) by
      rw [phY]; push_cast; ring, per_int (rotLoops.periodic_X 0 0)] at h1
  have h2 := rotLoops_half 0 0 0
  rw [zero_add] at h2
  have h3 : rotLoops.X 0 0 0 = 1 := by
    change ⟪bC 0, rotFun (bC 0) 0⟫ = 1
    have e0 : rotFun (bC 0) 0 = bC 0 := by simp [rotFun]
    rw [e0, orthonormal_iff_ite.1 (OrthonormalBasis.orthonormal bC), if_pos rfl]
  rw [h2, h3] at h1
  norm_num at h1

/-- The loop `t ↦ e^{2πi(t + m)} z` on the circle. -/
def rotLoop (z : ℂ) : C(AddCircle (1 : ℝ), ℂ) := fourier 1 * ContinuousMap.const _ z

lemma rotLoop_coe (z : ℂ) (t : ℝ) : rotLoop z (t : AddCircle (1 : ℝ)) = rotFun z t := by
  change fourier 1 (t : AddCircle (1 : ℝ)) * z = _
  rw [fourier_coe_apply, rotFun]; push_cast; congr 2; ring

lemma hasDerivAt_rotFun (z : ℂ) (t : ℝ) : HasDerivAt (rotFun z) (2 * Real.pi * Complex.I * rotFun z t) t := by
  have h1 : HasDerivAt (fun u : ℝ => 2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) (2 * Real.pi * Complex.I) t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (2 * (Real.pi : ℂ) * Complex.I)
  exact (h1.cexp.mul_const z).congr_deriv (by rw [rotFun]; ring)

lemma rotLoop_mem (z : ℂ) : rotLoop z ∈ Fredholm.kerLoops Fredholm.iStr (Fredholm.constS (2 * Real.pi)) := by
  rw [Fredholm.mem_kerLoops]
  intro t
  have h : HasDerivAt (fun s : ℝ => rotLoop z (s : AddCircle (1 : ℝ))) (2 * Real.pi * Complex.I * rotFun z t) t := by
    simpa only [rotLoop_coe] using hasDerivAt_rotFun z t
  refine h.congr_deriv ?_
  rw [Fredholm.constS_apply, zero_smul, add_zero, rotLoop_coe]
  change _ = Complex.I * ((2 * Real.pi) • rotFun z t)
  rw [Complex.real_smul]
  push_cast; ring

/-- **The kernel of `-i ∂_t - 2π`** consists of the loops `e^{2πit} z`. -/
def rotKer : ℂ ≃ₗ[ℝ] Fredholm.kerLoops Fredholm.iStr (Fredholm.constS (2 * Real.pi)) :=
  LinearEquiv.ofBijective
    { toFun := fun z => ⟨rotLoop z, rotLoop_mem z⟩
      map_add' := fun z w => Subtype.ext (ContinuousMap.ext fun x => mul_add (fourier 1 x) z w)
      map_smul' := fun c z => Subtype.ext (ContinuousMap.ext fun x => by
        change fourier 1 x * (c • z) = c • (fourier 1 x * z)
        exact mul_smul_comm c (fourier 1 x) z) }
    ⟨fun z w h => by
      have h1 := congrArg (fun u : Fredholm.kerLoops Fredholm.iStr (Fredholm.constS (2 * Real.pi)) => (u : C(AddCircle (1 : ℝ), ℂ)) ((0 : ℝ) : AddCircle (1 : ℝ))) h
      have h2 : rotLoop z ((0 : ℝ) : AddCircle (1 : ℝ)) = rotLoop w ((0 : ℝ) : AddCircle (1 : ℝ)) := h1
      rw [rotLoop_coe, rotLoop_coe] at h2
      simpa [rotFun] using h2, fun u => by
      have hu := Fredholm.mem_kerLoops.1 u.2
      have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => rotFun ((u : C(AddCircle (1 : ℝ), ℂ)) (t : AddCircle (1 : ℝ))) (-t)) 0 t := fun t => by
        have e1 : HasDerivAt (fun t : ℝ => 2 * (Real.pi : ℂ) * Complex.I * ((-t : ℝ) : ℂ)) (-(2 * Real.pi * Complex.I)) t := by
          have h := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (2 * (Real.pi : ℂ) * Complex.I)).neg
          refine (h.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
          change _ = -(2 * (Real.pi : ℂ) * Complex.I * (s : ℂ)); push_cast; ring
        refine (e1.cexp.mul (hu t)).congr_deriv ?_
        rw [Fredholm.constS_apply, zero_smul, add_zero]
        change _ + _ * (Complex.I * ((2 * Real.pi) • (u : C(AddCircle (1 : ℝ), ℂ)) (t : AddCircle (1 : ℝ)))) = 0
        rw [Complex.real_smul]
        push_cast; ring
      refine ⟨(u : C(AddCircle (1 : ℝ), ℂ)) ((0 : ℝ) : AddCircle (1 : ℝ)), Subtype.ext (ContinuousMap.ext fun x => ?_)⟩
      induction x using QuotientAddGroup.induction_on with
      | H t =>
        have h2 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv) t 0
        change rotLoop _ (t : AddCircle (1 : ℝ)) = (u : C(AddCircle (1 : ℝ), ℂ)) (t : AddCircle (1 : ℝ))
        rw [rotLoop_coe]
        have h3 : rotFun ((u : C(AddCircle (1 : ℝ), ℂ)) ((0 : ℝ) : AddCircle (1 : ℝ))) (-0) = (u : C(AddCircle (1 : ℝ), ℂ)) ((0 : ℝ) : AddCircle (1 : ℝ)) := by
          simp [rotFun]
        have h4 : rotFun (rotFun ((u : C(AddCircle (1 : ℝ), ℂ)) (t : AddCircle (1 : ℝ))) (-t)) t = (u : C(AddCircle (1 : ℝ), ℂ)) (t : AddCircle (1 : ℝ)) := by
          rw [rotFun, rotFun, ← mul_assoc, ← Complex.exp_add]
          simp
        rw [← h4]
        exact congrArg (fun z => rotFun z t) (h3.symm.trans h2.symm)⟩

/-- The rotation `z ↦ e^{2πim} z`. -/
def rotEq (m : ℝ) : ℂ ≃ₗ[ℝ] ℂ :=
  LinearEquiv.ofBijective
    { toFun := fun z => rotFun z m
      map_add' := fun z w => mul_add _ z w
      map_smul' := fun c z => mul_smul_comm c _ z }
    ⟨fun z w h => mul_left_cancel₀ (Complex.exp_ne_zero _) h, fun z => ⟨rotFun z (-m), by
      change rotFun (rotFun z (-m)) m = z
      rw [rotFun, rotFun, ← mul_assoc, ← Complex.exp_add]; simp⟩⟩

lemma rotFun_rotFun (z : ℂ) (m t : ℝ) : rotFun (rotFun z m) t = rotFun z (t + m) := by
  rw [rotFun, rotFun, rotFun, ← mul_assoc, ← Complex.exp_add]; push_cast; congr 2; ring

/-- **(F) holds in this example**, for `k = 1`, every `T`, every reference point and every parameter, for a sequence of weights. -/
theorem exists_rot_isoAt : ∃ (δ : ℕ → ℝ) (h0 : 0 < δ 0) (hmono : StrictMono δ), ∀ (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (β : ℝ → ℝ) (hβ : IsCutoff β) (T : ℝ)
    (p₀ : Par4) (v : ℝ × Par4), (orbitNeck rotLoops one_ne_zero T p₀).IsoAt hℓ δ h0.le hmono hβ v := by
  obtain ⟨d, hd, h⟩ := Fredholm.exists_admissible Fredholm.iStr (Fredholm.isSymm_constS (2 * Real.pi))
  have hmono : StrictMono fun n : ℕ => d * (1 - 1 / ((n : ℝ) + 2)) := fun m n hmn => by
    have h1 : (m : ℝ) < n := by exact_mod_cast hmn
    have h2 : 1 / ((n : ℝ) + 2) < 1 / ((m : ℝ) + 2) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
    exact mul_lt_mul_of_pos_left (by linarith) hd
  have h0 : 0 < d * (1 - 1 / (((0 : ℕ) : ℝ) + 2)) := by norm_num; exact hd
  refine ⟨_, h0, hmono, fun ℓ hℓ β hβ T p₀ v => ?_⟩
  refine isoAt_of_loop bC (orbitNeck rotLoops one_ne_zero T p₀) hℓ h0 hmono hβ (Fredholm.isSymm_constS _) (Fredholm.isLoopSmooth_constS _)
    (fun m μ hμ hle => h μ hμ (hle.trans ?_)) ((OrthonormalBasis.toBasis bC).map ((rotEq (phX p₀ v)).trans rotKer)) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun i j t => ?_)
  · have : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
    nlinarith
  · have e : (((OrthonormalBasis.toBasis bC).map ((rotEq (phX p₀ v)).trans rotKer) j : Fredholm.kerLoops Fredholm.iStr (Fredholm.constS (2 * Real.pi))) :
        C(AddCircle (1 : ℝ), ℂ)) (t : AddCircle (1 : ℝ)) = rotFun (bC j) (t + phX p₀ v) := by
      rw [Basis.map_apply, OrthonormalBasis.coe_toBasis]
      change rotLoop (rotFun (bC j) (phX p₀ v)) (t : AddCircle (1 : ℝ)) = _
      rw [rotLoop_coe, rotFun_rotFun]
    rw [e]
    change ⟪bC i, rotFun (bC j) ((1 : ℤ) * t + phX p₀ v)⟫ = _
    rw [Int.cast_one, one_mul]

/-- **The filler at a periodic orbit has an example** with a gluing parameter `ρ(r, c) e^{-2πiϑ}` near `r = 0`, `k = 1`, and loops which do not have
the period `1/2`; the parameters lie in the partial quadrant `r ≥ 0`, and `0` belongs to `D ∩ C`. -/
theorem exists_rot_spliceFiller {T : ℝ} (hT : 0 < T) (p₀ : Par4) : ∃ (δ : ℕ → ℝ) (h0 : 0 < δ 0) (hmono : StrictMono δ)
    (S : SpliceFiller (ℝ × Par4) (pairSc 3 δ h0.le hmono (Fin 2)) (pairSc 2 δ h0.le hmono (Fin 2))),
    IsPartialQuadrant (ScBanach.const (ℝ × Par4)) S.C ∧ (0 : ℝ × Par4) ∈ S.D ∩ S.C ∧ S.C = {v | 0 ≤ v.1} := by
  obtain ⟨δ, h0, hmono, h⟩ := exists_rot_isoAt
  exact ⟨δ, h0, hmono, (orbitNeck rotLoops one_ne_zero T p₀).spliceFiller le_rfl δ h0 hmono isCutoff_stdCutoff fun v _ _ => h 2 le_rfl _ _ T p₀ v,
    isPartialQuadrant_nonneg, zero_mem_orbitNeck rotLoops one_ne_zero hT p₀, rfl⟩

end SFT.Filler
