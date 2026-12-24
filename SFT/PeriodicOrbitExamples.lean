import SFT.TwistedCylinder

/-!
# Examples of periodic orbits

Witnesses for the definitions of §18.2, §18.3 and Definition 15.3 of Fish–Hofer, *Lectures on Polyfolds
and Symplectic Field Theory*.  For `j ∈ ℤ` consider on `S¹ × ℝ²` the structure of `SFT.TwistedCylinder` with
`B_j(t) = π j J₀ + [[cos 2πjt, sin 2πjt], [sin 2πjt, -cos 2πjt]]`.  The flow of the linearized equation is
`Φ_j(t) = Rot(π j t) diag(e^t, e^{-t})`.

## Main definitions

* `hypData j`: the loop `B_j`; `hypSH j`, `hypCJ j`: the structure and its compatible `J`.

## Main results

* **`isNondegenerate_hypSH`**: `hypSH j` is a non-degenerate stable Hamiltonian structure; its periodic
  orbits are `([γ], k, k)`, `γ(t) = (t, 0)` (`eq_orb`).
* **`isBad_orb`**: for odd `j` and even `k` the orbit `([γ], k, k)` is bad; `not_isBad_orb`: for even `j` no
  orbit is bad.
* **`exists_weightSequence_hyp`**: `(hypSH j, hypCJ j)` has weight sequences, and `0 ∉ σ(γ, J)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module
open scoped Manifold RealInnerProductSpace
open GWMemoir

/-- Smoothness `C^∞`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

/-! ### `2 × 2` matrices acting on `ℝ²` -/

/-- The first and the second index of `ℝ² = ℝ^{Fin 1 × Fin 2}`. -/
abbrev i0 : Fin 1 × Fin 2 := (0, 0)

/-- The second index. -/
abbrev i1 : Fin 1 × Fin 2 := (0, 1)

theorem plane_ext {v w : StdE 1} (h0 : v i0 = w i0) (h1 : v i1 = w i1) : v = w := by
  ext p
  obtain ⟨i, j⟩ := p
  obtain rfl : i = 0 := Subsingleton.elim _ _
  fin_cases j
  · exact h0
  · exact h1

/-- The elementary matrix with entry `1` at `(p, q)`. -/
def elM (p q : Fin 1 × Fin 2) : StdE 1 →L[ℝ] StdE 1 :=
  (EuclideanSpace.proj q : StdE 1 →L[ℝ] ℝ).smulRight (EuclideanSpace.single p (1 : ℝ))

theorem elM_apply (p q r : Fin 1 × Fin 2) (v : StdE 1) :
    elM p q v r = if r = p then v q else 0 := by
  change v q * (EuclideanSpace.single p (1 : ℝ) : StdE 1) r = _
  rw [PiLp.single_apply]; split_ifs <;> simp

/-- The matrix `[[a, b], [c, d]]`. -/
def mat (a b c d : ℝ) : StdE 1 →L[ℝ] StdE 1 :=
  a • elM i0 i0 + b • elM i0 i1 + (c • elM i1 i0 + d • elM i1 i1)

theorem mat_zero (a b c d : ℝ) (v : StdE 1) : mat a b c d v i0 = a * v i0 + b * v i1 := by
  change a * elM i0 i0 v i0 + b * elM i0 i1 v i0 + (c * elM i1 i0 v i0 + d * elM i1 i1 v i0) = _
  simp [elM_apply]

theorem mat_one (a b c d : ℝ) (v : StdE 1) : mat a b c d v i1 = c * v i0 + d * v i1 := by
  change a * elM i0 i0 v i1 + b * elM i0 i1 v i1 + (c * elM i1 i0 v i1 + d * elM i1 i1 v i1) = _
  simp [elM_apply]

theorem mat_comp (a b c d a' b' c' d' : ℝ) : (mat a b c d).comp (mat a' b' c' d') =
    mat (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
  ext1 v
  refine plane_ext ?_ ?_
  · rw [ContinuousLinearMap.comp_apply, mat_zero, mat_zero, mat_one, mat_zero]; ring
  · rw [ContinuousLinearMap.comp_apply, mat_one, mat_zero, mat_one, mat_one]; ring

theorem mat_id : mat 1 0 0 1 = ContinuousLinearMap.id ℝ (StdE 1) := by
  ext1 v
  refine plane_ext ?_ ?_
  · rw [mat_zero]; simp
  · rw [mat_one]; simp

theorem hasDerivAt_mat {a b c d : ℝ → ℝ} {a' b' c' d' t : ℝ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) (hc : HasDerivAt c c' t) (hd : HasDerivAt d d' t) :
    HasDerivAt (fun s => mat (a s) (b s) (c s) (d s)) (mat a' b' c' d') t :=
  ((ha.smul_const _).add (hb.smul_const _)).add ((hc.smul_const _).add (hd.smul_const _))

theorem inner_plane (u v : StdE 1) : ⟪u, v⟫ = u i0 * v i0 + u i1 * v i1 := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two]
  simp [mul_comm]

/-! ### The loops `B_j` -/

/-- **The loop `B_j`.** -/
def hypData (j : ℤ) : LoopData 1 where
  B t := mat (Real.cos (2 * Real.pi * j * t)) (Real.sin (2 * Real.pi * j * t) - Real.pi * j)
    (Real.sin (2 * Real.pi * j * t) + Real.pi * j) (-Real.cos (2 * Real.pi * j * t))
  smooth := by
    have hc : ContDiff ℝ ∞ fun t : ℝ => Real.cos (2 * Real.pi * j * t) :=
      Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
    have hs : ContDiff ℝ ∞ fun t : ℝ => Real.sin (2 * Real.pi * j * t) :=
      Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
    exact ((hc.smul contDiff_const).add ((hs.sub contDiff_const).smul contDiff_const)).add
      (((hs.add contDiff_const).smul contDiff_const).add (hc.neg.smul contDiff_const))
  per t := by
    have e : 2 * Real.pi * j * (t + 1) = 2 * Real.pi * j * t + j * (2 * Real.pi) := by ring
    simp only [e, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  symm t u v := by
    have h0 : ∀ w : StdE 1, stdJ 1 w i0 = -w i1 := fun w => by rw [stdJ_apply]; simp
    have h1 : ∀ w : StdE 1, stdJ 1 w i1 = w i0 := fun w => by rw [stdJ_apply]; simp
    rw [inner_plane, inner_plane, h0, h1, h0, h1, mat_zero, mat_one, mat_zero, mat_one]
    ring

/-- **The fundamental solution** `Φ_j(t) = Rot(π j t) diag(e^t, e^{-t})`. -/
def hypSol (j : ℤ) (t : ℝ) : StdE 1 →L[ℝ] StdE 1 :=
  mat (Real.cos (Real.pi * j * t) * Real.exp t) (-(Real.sin (Real.pi * j * t) * Real.exp (-t)))
    (Real.sin (Real.pi * j * t) * Real.exp t) (Real.cos (Real.pi * j * t) * Real.exp (-t))

theorem hypSol_zero (j : ℤ) : hypSol j 0 = ContinuousLinearMap.id ℝ (StdE 1) := by
  rw [hypSol, ← mat_id]; simp

theorem hasDerivAt_hypSol (j : ℤ) (t : ℝ) :
    HasDerivAt (hypSol j) (((hypData j).B t).comp (hypSol j t)) t := by
  have hl : HasDerivAt (fun t : ℝ => Real.pi * j * t) (Real.pi * j) t := by
    simpa using (hasDerivAt_id t).const_mul (Real.pi * j)
  have hc := hl.cos
  have hs := hl.sin
  have he := Real.hasDerivAt_exp t
  have he' : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  have h := hasDerivAt_mat (hc.mul he) (hs.mul he').neg (hs.mul he) (hc.mul he')
  refine h.congr_deriv ?_
  change _ = (mat _ _ _ _).comp (mat _ _ _ _)
  rw [mat_comp]
  have e : 2 * Real.pi * j * t = 2 * (Real.pi * j * t) := by ring
  rw [e, Real.cos_two_mul, Real.sin_two_mul]
  set C := Real.cos (Real.pi * j * t)
  set S := Real.sin (Real.pi * j * t)
  have h1 : S ^ 2 + C ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  congr 1
  · linear_combination (-2 * C * Real.exp t) * h1
  · linear_combination (2 * S * Real.exp (-t)) * h1 - 2 * S * Real.exp (-t) * h1
  · linear_combination 0 * h1
  · linear_combination (2 * C * Real.exp (-t)) * h1

/-- `‖Φ_j(t) v‖² = e^{2t} v₀² + e^{-2t} v₁²`. -/
theorem inner_hypSol (j : ℤ) (t : ℝ) (v : StdE 1) : ⟪hypSol j t v, hypSol j t v⟫ =
    Real.exp t ^ 2 * v i0 ^ 2 + Real.exp (-t) ^ 2 * v i1 ^ 2 := by
  rw [inner_plane, hypSol, mat_zero, mat_one]
  have h1 := Real.sin_sq_add_cos_sq (Real.pi * j * t)
  linear_combination (Real.exp t ^ 2 * v i0 ^ 2 + Real.exp (-t) ^ 2 * v i1 ^ 2) * h1

/-- `Φ_j(t)` is surjective. -/
theorem hypSol_surjective (j : ℤ) (t : ℝ) : Surjective (hypSol j t) := by
  refine LinearMap.surjective_of_injective (f := (hypSol j t).toLinearMap) ?_
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h1 := inner_hypSol j t v
  rw [show hypSol j t v = 0 from hv, inner_zero_left] at h1
  have a1 := pow_pos (Real.exp_pos t) 2
  have a2 := pow_pos (Real.exp_pos (-t)) 2
  have b1 := mul_nonneg a1.le (sq_nonneg (v i0))
  have b2 := mul_nonneg a2.le (sq_nonneg (v i1))
  have h2 : v i0 ^ 2 = 0 := (mul_eq_zero.1 (show Real.exp t ^ 2 * v i0 ^ 2 = 0 by
    linarith)).resolve_left a1.ne'
  have h3 : v i1 ^ 2 = 0 := (mul_eq_zero.1 (show Real.exp (-t) ^ 2 * v i1 ^ 2 = 0 by
    linarith)).resolve_left a2.ne'
  exact plane_ext (pow_eq_zero_iff two_ne_zero |>.1 h2) (pow_eq_zero_iff two_ne_zero |>.1 h3)

/-! ### The return maps -/

/-- The stable Hamiltonian structure on `S¹ × ℝ²` with the loop `B_j`. -/
abbrev hypSH (j : ℤ) : StableHamiltonian (CylV 1) (CylQ 1) 2 := (hypData j).SH

/-- The compatible `J`. -/
abbrev hypCJ (j : ℤ) : (hypSH j).CompatibleJ := (hypData j).CJ

/-- The covered loop and the solution `t ↦ Φ_j(k t)`. -/
theorem hasDeriv_cover (j : ℤ) (k : ℕ) (hk : 1 ≤ k) : ∀ t ∈ Icc (0 : ℝ) 1,
    HasDerivWithinAt (fun t : ℝ => hypSol j (k * t))
      ((coverLoop (LoopData.orb 1 k hk).k ((hypData j).coord.B (LoopData.orb 1 k hk).minPeriod)
        (t : S¹)).comp (hypSol j (k * t))) (Icc 0 1) t := fun t _ => by
  rw [LoopData.minPeriod_orb, coverLoop_coe]
  have h1 := HasDerivAt.scomp t (hasDerivAt_hypSol j (k * t)) ((hasDerivAt_id t).const_mul (k : ℝ))
  refine (h1.congr_deriv ?_).hasDerivWithinAt
  change ((k : ℝ) * 1) • _ = ((k : ℝ) • (hypData j).coord.B 1 ((k * t : ℝ) : S¹)).comp _
  rw [(hypData j).coord_B, mul_one, ContinuousLinearMap.smul_comp]

/-- `Φ_j(k) = ± diag(e^k, e^{-k})`. -/
theorem hypSol_nat (j : ℤ) (k : ℕ) : hypSol j k =
    mat (Real.cos (Real.pi * j * k) * Real.exp k) 0 0 (Real.cos (Real.pi * j * k) * Real.exp (-k)) ∧
    Real.cos (Real.pi * j * k) ^ 2 = 1 := by
  have h1 : Real.sin (Real.pi * j * k) = 0 := by
    have : Real.pi * j * k = ((j * k : ℤ) : ℝ) * Real.pi := by push_cast; ring
    rw [this, Real.sin_int_mul_pi]
  refine ⟨by rw [hypSol, h1]; simp, ?_⟩
  have := Real.sin_sq_add_cos_sq (Real.pi * j * k)
  rw [h1] at this; linarith

/-- **The orbits `([γ], k, k)` are non-degenerate.** -/
theorem isNondegenerate_orb (j : ℤ) (k : ℕ) (hk : 1 ≤ k) :
    (LoopData.orb 1 k hk).IsNondegenerate (hypSH j) := by
  refine (SpecialCoord.isNondegenerate_iff_special ((hypData j).isReebOrbit_orb k hk)
    ((hypData j).coord_isFor k hk) (Φ := fun t => hypSol j (k * t)) (by rw [mul_zero, hypSol_zero])
    (hasDeriv_cover j k hk)).2 fun v hv => ?_
  rw [mul_one] at hv
  obtain ⟨h1, h2⟩ := hypSol_nat j k
  rw [h1] at hv
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have a0 := congrArg (fun w : StdE 1 => w i0) hv
  have a1 := congrArg (fun w : StdE 1 => w i1) hv
  change mat _ _ _ _ v i0 = v i0 at a0
  change mat _ _ _ _ v i1 = v i1 at a1
  rw [mat_zero, zero_mul, add_zero] at a0
  rw [mat_one, zero_mul, zero_add] at a1
  set c := Real.cos (Real.pi * j * k)
  have key : ∀ E x : ℝ, 0 < E → E ≠ 1 → c * E * x = x → x = 0 := fun E x hE hE1 h => by
    have h3 : (E ^ 2 - 1) * x = 0 := by
      linear_combination (c * E + 1) * h - E ^ 2 * x * h2
    refine (mul_eq_zero.1 h3).resolve_left fun h4 => hE1 ?_
    nlinarith
  refine plane_ext ?_ ?_
  · exact key _ _ (Real.exp_pos _) (by rw [Ne, Real.exp_eq_one_iff]; exact hk0.ne') a0
  · exact key _ _ (Real.exp_pos _) (by rw [Ne, Real.exp_eq_one_iff]; linarith) a1

/-! ### All periodic orbits -/

theorem periodicOrbit_ext {P P' : PeriodicOrbit (CylV 1) (CylQ 1)} (h1 : P.cls = P'.cls)
    (h2 : P.T = P'.T) (h3 : P.k = P'.k) : P = P' := by
  obtain ⟨cls, T, k, hT, hk⟩ := P
  obtain ⟨cls', T', k', hT', hk'⟩ := P'
  change cls = cls' at h1
  change T = T' at h2
  change k = k' at h3
  subst h1 h2 h3
  rfl

/-- **Every periodic orbit of `hypSH j` is one of the orbits `([γ], k, k)`.** -/
theorem eq_orb (j : ℤ) (P : PeriodicOrbit (CylV 1) (CylQ 1)) (hP : IsReebOrbit (hypSH j) P) :
    P = LoopData.orb 1 P.k P.one_le := by
  obtain ⟨γ, hγP⟩ := P.reps_nonempty
  set τ := P.minPeriod with hτdef
  have hτ : 0 < τ := P.minPeriod_pos
  have hc := (hP γ hγP).curve hτ
  obtain ⟨y₀, hy₀⟩ := cylPi_surjective (γ.1 ((0 : ℝ) : S¹))
  set z₀ := cylZ 1 y₀ with hz₀
  obtain ⟨v, hv⟩ := hypSol_surjective j z₀ (cylW 1 y₀)
  -- an explicit solution
  have hc' : IsCurveOn (hypSH j).reeb
      (fun t => cylPi 1 (cylP 1 (z₀ + t) (hypSol j (z₀ + t) v))) univ := by
    have h1 := (hypData j).isCurveOn_pi (z := fun t => z₀ + t) (w := fun t => hypSol j (z₀ + t) v)
      (τ := 1) (fun t => (hasDerivAt_id t).const_add z₀) (fun t => by
        have h2 := ((hasDerivAt_hypSol j (z₀ + t)).comp_const_add z₀ t).clm_apply
          (hasDerivAt_const t v)
        refine h2.congr_deriv ?_
        rw [map_zero, add_zero, one_smul]; rfl)
    simpa only [one_smul] using h1
  have hEq := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (I := 𝓘(ℝ, CylV 1)) (t₀ := 0)
    ((hypSH j).isSmoothField_reeb.section.of_le (by norm_cast))
    (isMIntegralCurve_iff_isMIntegralCurveOn.2 hc) (isMIntegralCurve_iff_isMIntegralCurveOn.2 hc') (by
      change γ.1 ((0 / τ : ℝ) : S¹) = cylPi 1 (cylP 1 (z₀ + 0) (hypSol j (z₀ + 0) v))
      rw [zero_div, ← hy₀, add_zero, hv, cylP_ZW])
  have hE : ∀ t : ℝ, γ.1 ((t / τ : ℝ) : S¹) = cylPi 1 (cylP 1 (z₀ + t) (hypSol j (z₀ + t) v)) :=
    fun t => congrFun hEq t
  have hγ0 : γ.1 ((0 : ℝ) : S¹) = cylPi 1 (cylP 1 z₀ (hypSol j z₀ v)) := by
    have := hE 0; rwa [zero_div, add_zero] at this
  -- the solution returns after the times `±τ`
  have hone : ((1 : ℝ) : S¹) = ((0 : ℝ) : S¹) := by simp
  have hp : cylPi 1 (cylP 1 (z₀ + τ) (hypSol j (z₀ + τ) v)) = cylPi 1 (cylP 1 z₀ (hypSol j z₀ v)) := by
    rw [← hE, ← hγ0, div_self hτ.ne', hone]
  have hm : cylPi 1 (cylP 1 (z₀ + -τ) (hypSol j (z₀ + -τ) v)) =
      cylPi 1 (cylP 1 z₀ (hypSol j z₀ v)) := by
    rw [← hE, ← hγ0, neg_div, div_self hτ.ne', AddCircle.coe_neg, hone]; simp
  obtain ⟨p1, p2⟩ := cylPi_eq_iff.1 hp
  obtain ⟨-, m2⟩ := cylPi_eq_iff.1 hm
  rw [cylZ_P, cylZ_P] at p1
  rw [cylW_P, cylW_P] at p2 m2
  -- hence `v = 0`
  have hv0 : v = 0 := by
    have b1 := inner_hypSol j (z₀ + τ) v
    have b2 := inner_hypSol j (z₀ + -τ) v
    rw [p2, inner_hypSol] at b1
    rw [m2, inner_hypSol] at b2
    rw [neg_add, neg_neg, Real.exp_add, Real.exp_add] at b2
    rw [neg_add, Real.exp_add, Real.exp_add] at b1
    have hinv : Real.exp τ * Real.exp (-τ) = 1 := by rw [← Real.exp_add]; simp
    set E := Real.exp τ with hEdef
    set E' := Real.exp (-τ)
    have hE1 : 1 < E := Real.one_lt_exp_iff.2 hτ
    have hE' : 0 < E' := Real.exp_pos _
    set a := Real.exp z₀ ^ 2 * v i0 ^ 2 with ha
    set d := Real.exp (-z₀) ^ 2 * v i1 ^ 2 with hd
    have ha0 : 0 ≤ a := by positivity
    have hd0 : 0 ≤ d := by positivity
    have c1 : a + d = E ^ 2 * a + E' ^ 2 * d := by rw [b1, ha, hd]; ring
    have c2 : a + d = E' ^ 2 * a + E ^ 2 * d := by rw [b2, ha, hd]; ring
    have c3 : (a + d) * (E - E') ^ 2 = 0 := by linear_combination -c1 - c2 - 2 * (a + d) * hinv
    have c4 : E - E' ≠ 0 := by
      have : E' < 1 := by nlinarith
      linarith
    have c5 : a + d = 0 := (mul_eq_zero.1 c3).resolve_right (pow_ne_zero 2 c4)
    have c6 : a = 0 := by linarith
    have c7 : d = 0 := by linarith
    have f1 := (mul_eq_zero.1 (ha ▸ c6)).resolve_left (pow_ne_zero 2 (Real.exp_pos z₀).ne')
    have f2 := (mul_eq_zero.1 (hd ▸ c7)).resolve_left (pow_ne_zero 2 (Real.exp_pos (-z₀)).ne')
    exact plane_ext (pow_eq_zero_iff two_ne_zero |>.1 f1) (pow_eq_zero_iff two_ne_zero |>.1 f2)
  simp only [hv0, map_zero] at hE hγ0
  -- the period is `1`
  have hτ1 : τ = 1 := by
    have q1 : ((τ : ℝ) : S¹) = 0 := by rw [AddCircle.coe_add] at p1; exact add_eq_left.1 p1
    obtain ⟨N, hN⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 q1
    have q2 : γ.1 ((1 / τ : ℝ) : S¹) = γ.1 ((0 : ℝ) : S¹) := by
      rw [hE, hγ0]
      exact LoopData.axis_per z₀
    have q3 := γ.2.inj q2
    obtain ⟨M, hM⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 (q3.trans (by simp))
    rw [zsmul_eq_mul, mul_one] at hN hM
    have q4 : (M : ℝ) * N = 1 := by rw [hM, hN, one_div, inv_mul_cancel₀ hτ.ne']
    have q5 : M * N = 1 := by exact_mod_cast q4
    have q6 : 0 < N := by have : (0 : ℝ) < N := by rw [hN]; exact hτ
                          exact_mod_cast this
    have q7 : N = 1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' q5 with h | h
      · exact h.2
      · omega
    rw [← hN, q7]; simp
  -- the loop is a rotation of the axis
  have hcls : γ ∈ (LoopData.orb 1 P.k P.one_le).reps := by
    refine (PeriodicOrbit.mem_reps_iff _ (LoopData.axisEmb_mem P.k P.one_le)).2 ⟨(z₀ : S¹), fun t => ?_⟩
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
    have := hE t
    rw [hτ1, div_one] at this
    refine this.trans ?_
    change (LoopData.axisLoop ((z₀ + t : ℝ) : S¹) : CylQ 1) = LoopData.axisLoop ((t : S¹) + (z₀ : S¹))
    rw [AddCircle.coe_add, add_comm]
  have hT : P.T = P.k := by rw [← P.k_mul_minPeriod, ← hτdef, hτ1, mul_one]
  have h1 : P.cls = (LoopData.orb 1 P.k P.one_le).cls := hγP.symm.trans hcls
  exact periodicOrbit_ext h1 hT rfl

/-- **`hypSH j` is a non-degenerate stable Hamiltonian structure.** -/
theorem isNondegenerate_hypSH (j : ℤ) : (hypSH j).IsNondegenerate := fun P hP => by
  rw [eq_orb j P hP]; exact isNondegenerate_orb j _ _

/-- **Weight sequences for `(hypSH j, hypCJ j)`**; for its periodic orbits the statement of Lemma 18.13
holds and `0 ∉ σ(γ, J)`. -/
theorem exists_weightSequence_hyp (j : ℤ) : Nonempty (WeightSequence (hypCJ j)) ∧
    (orbits (hypSH j)).Nonempty ∧
    ∀ P ∈ orbits (hypSH j), lemma_18_13 (hypCJ j) P (stdCS 1) ∧ (0 : ℝ) ∉ jSpectrum (hypCJ j) P :=
  ⟨exists_weightSequence _ (isNondegenerate_hypSH j),
    ⟨_, (hypData j).isReebOrbit_orb 1 le_rfl⟩, fun P hP =>
    ⟨by rw [eq_orb j P hP]; exact (hypData j).lemma_18_13_orb _ _,
      zero_notMem_jSpectrum hP (isNondegenerate_hypSH j P hP)⟩⟩

/-! ### Bad orbits -/

/-- The characteristic polynomial of a diagonal matrix. -/
theorem charpoly_mat (a d : ℝ) : (mat a 0 0 d).toLinearMap.charpoly =
    (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C d) := by
  let e := (EuclideanSpace.basisFun (Fin 1 × Fin 2) ℝ).toBasis
  have h1 : LinearMap.toMatrix e e (mat a 0 0 d).toLinearMap =
      Matrix.diagonal fun p : Fin 1 × Fin 2 => if p.2 = 0 then a else d := by
    ext p q
    rw [LinearMap.toMatrix_apply]
    change mat a 0 0 d (e q) p = _
    have h2 : e q = EuclideanSpace.single q (1 : ℝ) := by
      change (EuclideanSpace.basisFun (Fin 1 × Fin 2) ℝ) q = _
      rw [EuclideanSpace.basisFun_apply]
    rw [h2]
    obtain ⟨i, p⟩ := p; obtain ⟨i', q⟩ := q
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : i' = 0 := Subsingleton.elim _ _
    fin_cases p
    · refine (mat_zero a 0 0 d _).trans ?_
      fin_cases q <;> simp [Matrix.diagonal]
    · refine (mat_one a 0 0 d _).trans ?_
      fin_cases q <;> simp [Matrix.diagonal]
  rw [← LinearMap.charpoly_toMatrix (mat a 0 0 d).toLinearMap e, h1, Matrix.charpoly_diagonal,
    Fintype.prod_prod_type, Fin.prod_univ_one, Fin.prod_univ_two]
  simp

/-- The number of eigenvalues in `(-1, 0)` of the return map of `([γ], 1, 1)`. -/
theorem numNeg_orb (j : ℤ) (k : ℕ) (hk : 1 ≤ k) :
    numNeg (linReturn (hypSH j) (LoopData.orb 1 k hk).prime LoopData.axisLoop ((0 : ℝ) : S¹)) =
      if Odd j then 1 else 0 := by
  have hprime : (LoopData.orb 1 k hk).prime = LoopData.orb 1 1 le_rfl :=
    periodicOrbit_ext rfl ((LoopData.minPeriod_orb k hk).trans Nat.cast_one.symm) rfl
  rw [hprime]
  obtain ⟨e, he⟩ := SpecialCoord.linReturn_conj_special ((hypData j).isReebOrbit_orb 1 le_rfl)
    ((hypData j).coord_isFor 1 le_rfl) (Φ := fun t => hypSol j ((1 : ℕ) * t))
    (by rw [mul_zero, hypSol_zero]) (hasDeriv_cover j 1 le_rfl)
  have h1 : numNeg (linReturn (hypSH j) (LoopData.orb 1 1 le_rfl) (hypData j).coord.loop
      ((0 : ℝ) : S¹)) = if Odd j then 1 else 0 := by
    rw [he, numNeg, LinearEquiv.charpoly_conj, mul_one, (hypSol_nat j 1).1, charpoly_mat]
    set c := Real.cos (Real.pi * j * (1 : ℕ)) with hc
    have hcj : c = (-1) ^ j := by
      rw [hc, Nat.cast_one, mul_one, mul_comm, Real.cos_int_mul_pi]
    rw [Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      Multiset.filter_add, Multiset.filter_singleton, Multiset.filter_singleton, Nat.cast_one]
    have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
    have he2 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    have he3 := Real.exp_pos (-1)
    rcases Int.even_or_odd j with hj | hj
    · rw [hj.neg_one_zpow] at hcj
      rw [if_neg (Int.not_odd_iff_even.2 hj), hcj, one_mul, one_mul,
        if_neg (fun h => by linarith [h.2]), if_neg (fun h => by linarith [h.2])]
      rfl
    · rw [hj.neg_one_zpow] at hcj
      rw [if_pos hj, hcj, if_neg (fun h => by linarith [h.1]),
        if_pos ⟨by linarith, by linarith⟩]
      rfl
  rw [(hypData j).coord_loop] at h1
  exact h1

/-- **Bad orbits**: for odd `j` and even `k` the orbit `([γ], k, k)` is bad. -/
theorem isBad_orb {j : ℤ} (hj : Odd j) {k : ℕ} (hk : 1 ≤ k) (hk2 : Even k) :
    IsBad (hypSH j) (LoopData.orb 1 k hk) := by
  refine (isBad_iff ((hypData j).isReebOrbit_orb k hk) (LoopData.axisEmb_mem k hk)
    ((0 : ℝ) : S¹)).2 ⟨hk2, ?_⟩
  have h1 := numNeg_orb j k hk
  rw [if_pos hj] at h1
  have h2 : Odd (numNeg (linReturn (hypSH j) (LoopData.orb 1 k hk).prime LoopData.axisLoop
      ((0 : ℝ) : S¹))) := by rw [h1]; exact odd_one
  exact h2

/-- For even `j` no periodic orbit is bad. -/
theorem not_isBad_orb {j : ℤ} (hj : Even j) {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsBad (hypSH j) (LoopData.orb 1 k hk) := fun h => by
  have h2 := ((isBad_iff ((hypData j).isReebOrbit_orb k hk) (LoopData.axisEmb_mem k hk)
    ((0 : ℝ) : S¹)).1 h).2
  have h1 := numNeg_orb j k hk
  rw [if_neg (Int.not_odd_iff_even.2 hj)] at h1
  have h3 : Odd (numNeg (linReturn (hypSH j) (LoopData.orb 1 k hk).prime LoopData.axisLoop
      ((0 : ℝ) : S¹))) := h2
  rw [h1] at h3
  exact absurd h3 (by decide)

end SFT
