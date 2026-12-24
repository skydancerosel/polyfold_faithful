import SFT.Index.OrbitIndex
import SFT.PeriodicOrbitExamples

/-!
# The index of explicit periodic orbits

The arcs `t ↦ e^{πimt} (cosh(at) + sinh(at) X)`, `X` a real structure, and the periodic orbits `([γ], k, k)` of the
structures `hypSH j` on `S¹ × ℝ²`, with `Φ(t) = Rot(πjkt) diag(e^{kt}, e^{-kt})`.

## Main results

* **`cz_rotHypArc`**: the index of `t ↦ e^{πimt} (cosh(at) + sinh(at) X)` is `m n`.
* **`orbitIndex_orb`**: the index of `([γ], k, k)` in the given coordinates is `j k`; for `j` odd and `k` even the orbit is
  bad: `j k` is even and the index `j` of the simple orbit is odd.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module
open scoped RealInnerProductSpace unitInterval

noncomputable section

namespace SFT

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => UnitAddCircle

section Arcs

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {J : ComplexStr F}

theorem Sp.rot_add (a b : ℝ) : Sp.rot J (a + b) = Sp.rot J a * Sp.rot J b :=
  Subtype.ext <| ContinuousLinearMap.ext fun v => by
    change Real.cos (a + b) • v + Real.sin (a + b) • J.J v =
      Real.cos a • (Real.cos b • v + Real.sin b • J.J v) + Real.sin a • J.J (Real.cos b • v + Real.sin b • J.J v)
    rw [map_add, map_smul, map_smul, J.sq, Real.cos_add, Real.sin_add]
    module

/-- The loop `t ↦ e^{2πilt}`. -/
def rotLoopPow (J : ComplexStr F) (l : ℤ) : C(S¹, Sp J) := (rotLoop J).comp ⟨fun x => l • x, continuous_zsmul l⟩

theorem rotLoopPow_coe (l : ℤ) (t : ℝ) : rotLoopPow J l (t : S¹) = Sp.rot J (2 * Real.pi * (l * t)) := by
  change rotLoop J (l • (t : S¹)) = _
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul, rotLoop_coe]

theorem rotLoopPow_zero (l : ℤ) : rotLoopPow J l 0 = 1 := by
  rw [← AddCircle.coe_zero, rotLoopPow_coe, mul_zero, mul_zero, Sp.rot_zero]

theorem maslov_rotLoopPow (l : ℤ) : maslov (rotLoopPow J l) = l * J.cdim := by
  refine HasDegree.circleDegree_eq ⟨fun t => J.cdim * (l * t), by fun_prop, fun t => ?_, fun t => by push_cast; ring⟩
  change _ = rho (rotLoopPow J l (t : S¹))
  rw [rotLoopPow_coe, rho_rot]

variable {X : F →L[ℝ] F} (hX : IsReflection J X)
include hX

/-- `-(cosh a + sinh a X)` never has the eigenvalue `1`. -/
theorem nondeg_neg_hypSp (a : ℝ) : Nondeg (Sp.rot J Real.pi * hypSp hX a) := fun v hv => by
  rw [Sp.rot_pi] at hv
  have h1 : -(Real.cosh a • v + Real.sinh a • X v) = v := hv
  have h2 : ⟪-(Real.cosh a • v + Real.sinh a • X v), v⟫ = ⟪v, v⟫ := by rw [h1]
  rw [inner_neg_left, inner_add_left, real_inner_smul_left, real_inner_smul_left] at h2
  have h3 : ‖X v‖ = ‖v‖ := by
    have h4 : ⟪X v, X v⟫ = ⟪v, v⟫ := by rw [hX.symm, hX.sq]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h4
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h4
  have h5 := abs_real_inner_le_norm (X v) v
  rw [h3] at h5
  have h6 : |Real.sinh a| ≤ Real.cosh a := abs_le.2 ⟨by have := Real.cosh_add_sinh a; have := Real.exp_pos a; linarith,
    by have := Real.cosh_sub_sinh a; have := Real.exp_pos (-a); linarith⟩
  have h7 : |Real.sinh a * ⟪X v, v⟫| ≤ Real.cosh a * (‖v‖ * ‖v‖) := by
    rw [abs_mul]; exact mul_le_mul h6 h5 (abs_nonneg _) (Real.cosh_pos a).le
  have h8 := (abs_le.1 h7).1
  rw [real_inner_self_eq_norm_mul_norm] at h2
  have h9 : ‖v‖ * ‖v‖ ≤ 0 := by linarith
  exact norm_eq_zero.1 (mul_self_eq_zero.1 (le_antisymm h9 (mul_self_nonneg _)))

/-- The arc `t ↦ e^{πit} (cosh(at) + sinh(at) X)`, for every real `a`. -/
def halfHypArc (a : ℝ) : SpArc J where
  path := ⟨fun t => Sp.rot J (Real.pi * t) * hypSp hX (a * t),
    (Sp.continuous_rot.comp (by fun_prop)).mul ((continuous_hypSp hX).comp (by fun_prop))⟩
  zero := by
    change Sp.rot J (Real.pi * ((0 : I) : ℝ)) * hypSp hX (a * ((0 : I) : ℝ)) = 1
    rw [Icc.coe_zero, mul_zero, mul_zero, Sp.rot_zero, one_mul]
    refine Subtype.ext (ContinuousLinearMap.ext fun v => ?_)
    rw [hypSp_apply, Real.cosh_zero, Real.sinh_zero, one_smul, zero_smul, add_zero]; rfl
  nondeg := by
    change Nondeg (Sp.rot J (Real.pi * ((1 : I) : ℝ)) * hypSp hX (a * ((1 : I) : ℝ)))
    rw [Icc.coe_one, mul_one, mul_one]; exact nondeg_neg_hypSp hX a

theorem cz_halfHypArc (a : ℝ) : cz (halfHypArc hX a) = J.cdim := by
  have h1 : Continuous fun b : ℝ => halfHypArc hX b := continuous_arc_family <| by
    change Continuous fun p : ℝ × I => Sp.rot J (Real.pi * (p.2 : ℝ)) * hypSp hX (p.1 * (p.2 : ℝ))
    exact (Sp.continuous_rot.comp (by fun_prop)).mul ((continuous_hypSp hX).comp (by fun_prop))
  rw [cz_eq_of_homotopy h1 a 0, ← cz_halfTurn (J := J)]
  congr 1
  refine SpArc.ext fun t => ?_
  change Sp.rot J (Real.pi * t) * hypSp hX (0 * t) = Sp.rot J (Real.pi * 1 * t)
  rw [mul_one, zero_mul]
  refine Eq.trans ?_ (mul_one _)
  congr 1
  refine Subtype.ext (ContinuousLinearMap.ext fun v => ?_)
  rw [hypSp_apply, Real.cosh_zero, Real.sinh_zero, one_smul, zero_smul, add_zero]; rfl

/-- **An arc with the values `e^{πimt} (cosh(at) + sinh(at) X)`, `a ≠ 0`, has index `m n`.** -/
theorem cz_rotHypArc {a : ℝ} (ha : a ≠ 0) (m : ℤ) {Φ : SpArc J}
    (h : ∀ t : I, Φ.path t = Sp.rot J (Real.pi * m * t) * hypSp hX (a * t)) : cz Φ = m * J.cdim := by
  rcases Int.even_or_odd' m with ⟨l, rfl | rfl⟩
  · have h1 : Φ = loopMul (rotLoopPow J l) (rotLoopPow_zero l) (hypArc hX a ha) := SpArc.ext fun t => by
      rw [h]
      change _ = rotLoopPow J l ((t : ℝ) : S¹) * hypSp hX (a * t)
      rw [rotLoopPow_coe]; congr 2; push_cast; ring
    rw [h1, cz_loop_mul, cz_hypArc, maslov_rotLoopPow]; ring
  · have h1 : Φ = loopMul (rotLoopPow J l) (rotLoopPow_zero l) (halfHypArc hX a) := SpArc.ext fun t => by
      rw [h]
      change _ = rotLoopPow J l ((t : ℝ) : S¹) * (Sp.rot J (Real.pi * t) * hypSp hX (a * t))
      rw [rotLoopPow_coe, ← mul_assoc, ← Sp.rot_add]; congr 2; push_cast; ring
    rw [h1, cz_loop_mul, cz_halfHypArc, maslov_rotLoopPow]; ring

end Arcs

/-! ### The periodic orbits -/

theorem stdCS_zero (v : GWMemoir.StdE 1) : (stdCS 1).J v i0 = -v i1 := by
  change GWMemoir.stdJ 1 v i0 = _; rw [GWMemoir.stdJ_apply]; simp

theorem stdCS_one (v : GWMemoir.StdE 1) : (stdCS 1).J v i1 = v i0 := by
  change GWMemoir.stdJ 1 v i1 = _; rw [GWMemoir.stdJ_apply]; simp

/-- `(x, y) ↦ (x, -y)`. -/
theorem isReflection_diag : IsReflection (stdCS 1) (mat 1 0 0 (-1)) where
  symm u v := by rw [inner_plane, inner_plane, mat_zero, mat_one, mat_zero, mat_one]; ring
  sq v := plane_ext (by rw [mat_zero, mat_zero]; ring) (by rw [mat_one, mat_one]; ring)
  anti v := plane_ext
    (by
      change _ = -((stdCS 1).J (mat 1 0 0 (-1) v) i0)
      rw [mat_zero, stdCS_zero, stdCS_one, stdCS_zero, mat_one]; ring)
    (by
      change _ = -((stdCS 1).J (mat 1 0 0 (-1) v) i1)
      rw [mat_one, stdCS_zero, stdCS_one, stdCS_one, mat_zero]; ring)

theorem hypSol_eq (j : ℤ) (s : ℝ) :
    hypSol j s = (Sp.rot (stdCS 1) (Real.pi * j * s) * hypSp isReflection_diag s : Sp (stdCS 1)) := by
  refine ContinuousLinearMap.ext fun v => ?_
  set w := (hypSp isReflection_diag s : GWMemoir.StdE 1 →L[ℝ] GWMemoir.StdE 1) v with hw
  have h0 : w i0 = Real.exp s * v i0 := by
    change Real.cosh s * v i0 + Real.sinh s * mat 1 0 0 (-1) v i0 = _
    rw [mat_zero, ← Real.cosh_add_sinh]; ring
  have h1 : w i1 = Real.exp (-s) * v i1 := by
    change Real.cosh s * v i1 + Real.sinh s * mat 1 0 0 (-1) v i1 = _
    rw [mat_one, ← Real.cosh_sub_sinh]; ring
  refine plane_ext ?_ ?_
  · change _ = Real.cos (Real.pi * j * s) * w i0 + Real.sin (Real.pi * j * s) * (stdCS 1).J w i0
    rw [stdCS_zero, h0, h1, hypSol, mat_zero]; ring
  · change _ = Real.cos (Real.pi * j * s) * w i1 + Real.sin (Real.pi * j * s) * (stdCS 1).J w i1
    rw [stdCS_one, h0, h1, hypSol, mat_one]; ring

/-- **The index of the periodic orbit `([γ], k, k)` of `hypSH j` is `j k`**, in the coordinates `(hypData j).coord`. -/
theorem orbitIndex_orb (j : ℤ) (k : ℕ) (hk : 1 ≤ k) :
    orbitIndex ((hypData j).isReebOrbit_orb k hk) ((hypData j).coord_isFor k hk) (isNondegenerate_orb j k hk) = j * k := by
  have h := orbitArc_spec ((hypData j).isReebOrbit_orb k hk) ((hypData j).coord_isFor k hk) (isNondegenerate_orb j k hk)
  have h1 := h.eq (X := fun t => hypSol j (k * t)) (by rw [mul_zero, hypSol_zero]; rfl) (hasDeriv_cover j k hk)
  have hk0 : (k : ℝ) ≠ 0 := by have : (0 : ℝ) < k := by exact_mod_cast hk
                               exact this.ne'
  rw [orbitIndex, cz_rotHypArc isReflection_diag hk0 (j * k) fun t => Subtype.ext ?_, cdim_stdCS]
  · simp
  · rw [h1, hypSol_eq]; congr 3; push_cast; ring

/-- The bad orbits of the example: for `j` odd and `k` even the index `j k` is even, the index `j` of the simple orbit is
odd. -/
theorem orbitIndex_bad {j : ℤ} (hj : Odd j) {k : ℕ} (hk : 1 ≤ k) (hk2 : Even k) :
    IsBad (hypSH j) (LoopData.orb 1 k hk) ∧
    Even (orbitIndex ((hypData j).isReebOrbit_orb k hk) ((hypData j).coord_isFor k hk) (isNondegenerate_orb j k hk)) ∧
    Odd (orbitIndex ((hypData j).isReebOrbit_orb 1 le_rfl) ((hypData j).coord_isFor 1 le_rfl)
      (isNondegenerate_orb j 1 le_rfl)) := by
  refine ⟨isBad_orb hj hk hk2, ?_, ?_⟩
  · rw [orbitIndex_orb]; exact ((Int.even_coe_nat k).2 hk2).mul_left j
  · rw [orbitIndex_orb]; simpa using hj

end SFT
