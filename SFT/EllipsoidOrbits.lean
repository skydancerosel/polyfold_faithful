import SFT.Ellipsoid
import SFT.AsymptoticOperator

/-!
# The irrational ellipsoid is non-degenerate

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §18.1.4 and §18.3.2, for the contact form `λ` of
`SFT.Ellipsoid` on the closed manifold `S³`, with `R(z₁, z₂) = (i z₁, i b z₂)`.

The flow of `R` is `φ_t(z₁, z₂) = (e^{it} z₁, e^{ibt} z₂)`.  If `b` is irrational, a point with `z₁ ≠ 0` and `z₂ ≠ 0` is not
periodic, and on `z₂ = 0` (or `z₁ = 0`) the return map on `ξ` is the rotation by an angle which is not a multiple of `2π`.

## Main results

* `flowMap_ell`: the flow.
* **`isNondegenerate_ell`**: for irrational `b ≥ 1` the structure `ellSH hb` is non-degenerate.
* `isReebOrbit_circle`: the orbits `([t ↦ (e^{2πit}, 0)], 2πk, k)`.
* **`exists_nondegenerate_closed`**: on the closed manifold `S³` there is a non-degenerate stable Hamiltonian structure
  with a compatible `J`, periodic orbits, and weight sequences.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology Module Metric
open scoped Manifold RealInnerProductSpace

/-- Smoothness `C^∞`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

namespace Ellipsoid

variable {b : ℝ}

/-! ### The flow -/

/-- `z₁`. -/
def P1 : R4 →L[ℝ] R4 := mk4 (co 0) (co 1) 0 0
/-- `i z₁`. -/
def P1' : R4 →L[ℝ] R4 := mk4 (-co 1) (co 0) 0 0
/-- `z₂`. -/
def P2 : R4 →L[ℝ] R4 := mk4 0 0 (co 2) (co 3)
/-- `i z₂`. -/
def P2' : R4 →L[ℝ] R4 := mk4 0 0 (-co 3) (co 2)

/-- The rotation `(e^{it} z₁, e^{ibt} z₂)`. -/
def rot (b t : ℝ) : R4 →L[ℝ] R4 :=
  Real.cos t • P1 + Real.sin t • P1' + (Real.cos (b * t) • P2 + Real.sin (b * t) • P2')

theorem rot_0 (t : ℝ) (x : R4) : rot b t x 0 = Real.cos t * x 0 - Real.sin t * x 1 := by
  simp [rot, P1, P1', P2, P2', co_apply]; ring
theorem rot_1 (t : ℝ) (x : R4) : rot b t x 1 = Real.sin t * x 0 + Real.cos t * x 1 := by
  simp [rot, P1, P1', P2, P2', co_apply]; ring
theorem rot_2 (t : ℝ) (x : R4) : rot b t x 2 = Real.cos (b * t) * x 2 - Real.sin (b * t) * x 3 := by
  simp [rot, P1, P1', P2, P2', co_apply]; ring
theorem rot_3 (t : ℝ) (x : R4) : rot b t x 3 = Real.sin (b * t) * x 2 + Real.cos (b * t) * x 3 := by
  simp [rot, P1, P1', P2, P2', co_apply]; ring

theorem rot_zero (x : R4) : rot b 0 x = x := by
  refine ext4 ?_ ?_ ?_ ?_ <;> simp [rot_0, rot_1, rot_2, rot_3]

theorem inner_rot (t : ℝ) (x : R4) : ⟪rot b t x, rot b t x⟫ = ⟪x, x⟫ := by
  rw [inner4, inner4, rot_0, rot_1, rot_2, rot_3]
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq t +
    (x 2 ^ 2 + x 3 ^ 2) * Real.sin_sq_add_cos_sq (b * t)

theorem rot_mem (t : ℝ) (q : S3) : rot b t (incl q) ∈ sphere (0 : R4) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have h1 := inner_rot (b := b) t (incl q)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    show ‖incl q‖ = 1 from norm_eq_of_mem_sphere q] at h1
  nlinarith [norm_nonneg (rot b t (incl q))]

/-- The flow of `R` on `S³`. -/
def fw (b t : ℝ) (q : S3) : S3 := ⟨rot b t (incl q), rot_mem t q⟩

theorem incl_fw (t : ℝ) (q : S3) : incl (fw b t q) = rot b t (incl q) := rfl

theorem hasDerivAt_rot (t : ℝ) (x : R4) : HasDerivAt (fun s => rot b s x) (Rv b (rot b t x)) t := by
  have h1 : HasDerivAt (fun s : ℝ => Real.cos (b * s)) (-Real.sin (b * t) * b) t := by
    simpa using ((hasDerivAt_id t).const_mul b).cos
  have h2 : HasDerivAt (fun s : ℝ => Real.sin (b * s)) (Real.cos (b * t) * b) t := by
    simpa using ((hasDerivAt_id t).const_mul b).sin
  have h3 := (((Real.hasDerivAt_cos t).smul_const (P1 x)).add ((Real.hasDerivAt_sin t).smul_const (P1' x))).add
    ((h1.smul_const (P2 x)).add (h2.smul_const (P2' x)))
  refine h3.congr_deriv ?_
  refine ext4 ?_ ?_ ?_ ?_ <;> simp [Rv, co_apply, rot_0, rot_1, rot_2, rot_3, P1, P1', P2, P2'] <;> ring

theorem contMDiff_fw (t : ℝ) : ContMDiff 𝓘(ℝ, R3) 𝓘(ℝ, R3) ∞ (fw b t) :=
  ContMDiff.codRestrict_sphere (E := R4) (n := 3) (f := fun q : S3 => rot b t (incl q))
    ((rot b t).contDiff.contMDiff.comp contMDiff_incl) (rot_mem t)

theorem contMDiff_curve (q : S3) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, R3) ∞ (fun t => fw b t q) := by
  refine ContMDiff.codRestrict_sphere (E := R4) (n := 3) (f := fun t : ℝ => rot b t (incl q))
    (ContDiff.contMDiff ?_) fun t => rot_mem t q
  have h1 : ContDiff ℝ ∞ fun t : ℝ => Real.cos (b * t) := Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have h2 : ContDiff ℝ ∞ fun t : ℝ => Real.sin (b * t) := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  exact ((Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)).add
    ((h1.smul contDiff_const).add (h2.smul contDiff_const))

/-- The derivative of a curve in `S³` is determined in `ℝ⁴`. -/
theorem hasMFDerivAt_curve {c : ℝ → S3} {t : ℝ} (hc : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, R3) c t) {w : R4}
    (h : HasDerivAt (fun s => incl (c s)) w t) {v : R3} (hv : inc (c t) v = w) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, R3) c t ((1 : ℝ →L[ℝ] ℝ).smulRight v : ℝ →L[ℝ] R3) := by
  let D : ℝ →L[ℝ] R3 := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, R3) c t
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, R4) (fun s => incl (c s)) t ((inc (c t)).comp D : ℝ →L[ℝ] R4) :=
    HasMFDerivAt.comp t (hasMFDerivAt_incl _) hc.hasMFDerivAt
  have h2 : HasFDerivAt (fun s => incl (c s)) ((inc (c t)).comp D : ℝ →L[ℝ] R4) t := hasMFDerivAt_iff_hasFDerivAt.1 h1
  have h3 : inc (c t) (D 1) = w := h2.hasDerivAt.unique h
  have h4 : D = (1 : ℝ →L[ℝ] ℝ).smulRight v := by
    ext1
    rw [inc_injective _ (h3.trans hv.symm)]; simp
  rw [← h4]; exact hc.hasMFDerivAt

/-- `t ↦ φ_t(q)` is an integral curve of `R`. -/
theorem isCurveOn_fw (hb : 1 ≤ b) (q : S3) : IsCurveOn (ellSH hb).reeb (fun t => fw b t q) univ := fun t _ =>
  (hasMFDerivAt_curve ((contMDiff_curve q).mdifferentiableAt (by simp)) (hasDerivAt_rot t _)
    (inc_reeb hb _)).hasMFDerivWithinAt

/-- **The flow of the Reeb vector field.** -/
theorem flowMap_ell (hb : 1 ≤ b) {t : ℝ} (ht : 0 ≤ t) : flowMap (ellSH hb).reeb t = fw b t := funext fun q => by
  have h1 := (isCurveOn_fw hb q).isTraj isOpen_univ ht (subset_univ _)
  rw [sub_zero, show fw b 0 q = q from Subtype.ext (rot_zero _)] at h1
  exact h1.flowMap_eq (ellSH hb).isSmoothField_reeb ht

theorem inc_mfderiv_fw (t : ℝ) (q : S3) (v : R3) :
    inc (fw b t q) ((mfderiv 𝓘(ℝ, R3) 𝓘(ℝ, R3) (fw b t) q : R3 →L[ℝ] R3) v) = rot b t (inc q v) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, R3) 𝓘(ℝ, R4) (fun q => incl (fw b t q)) q
      ((inc (fw b t q)).comp (mfderiv 𝓘(ℝ, R3) 𝓘(ℝ, R3) (fw b t) q : R3 →L[ℝ] R3) : R3 →L[ℝ] R4) :=
    HasMFDerivAt.comp q (hasMFDerivAt_incl _) ((contMDiff_fw t).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, R3) 𝓘(ℝ, R4) (fun q => incl (fw b t q)) q ((rot b t).comp (inc q) : R3 →L[ℝ] R4) :=
    HasMFDerivAt.comp (g := rot b t) (f := incl) q (rot b t).hasFDerivAt.hasMFDerivAt (hasMFDerivAt_incl q)
  exact congrArg (fun L : R3 →L[ℝ] R4 => L v) (hasMFDerivAt_unique h1 h2)

/-! ### Non-degeneracy -/

/-- An invariant vector of a rotation of the plane. -/
theorem plane_rot_eq {θ u v : ℝ} (h1 : Real.cos θ * u - Real.sin θ * v = u) (h2 : Real.sin θ * u + Real.cos θ * v = v)
    (h : Real.cos θ ≠ 1) : u = 0 ∧ v = 0 := by
  have h3 := Real.sin_sq_add_cos_sq θ
  have h4 : 2 * (1 - Real.cos θ) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.2 h.symm)
  constructor
  · refine (mul_eq_zero.1 (?_ : 2 * (1 - Real.cos θ) * u = 0)).resolve_left h4
    linear_combination (Real.cos θ - 1) * h1 + Real.sin θ * h2 - u * h3
  · refine (mul_eq_zero.1 (?_ : 2 * (1 - Real.cos θ) * v = 0)).resolve_left h4
    linear_combination (-Real.sin θ) * h1 + (Real.cos θ - 1) * h2 - v * h3

theorem not_both (hirr : Irrational b) {T : ℝ} (hT : T ≠ 0) : ¬(Real.cos T = 1 ∧ Real.cos (b * T) = 1) := by
  rintro ⟨h1, h2⟩
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 h1
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 h2
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hm0 : (m : ℝ) ≠ 0 := fun h => hT (by rw [← hm, h, zero_mul])
  refine hirr ⟨(k : ℚ) / m, ?_⟩
  push_cast
  rw [div_eq_iff hm0]
  apply mul_right_cancel₀ hpi
  rw [hk, ← hm]; ring

/-- **The irrational ellipsoid is non-degenerate.** -/
theorem isNondegenerate_ell (hb : 1 ≤ b) (hirr : Irrational b) : (ellSH hb).IsNondegenerate := fun P hP γ hγ t hspec => by
  obtain ⟨-, hfix, -, hD, -⟩ := linReturn_apply hP hγ t
  obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.2 hspec).exists_hasEigenvector
  have hv1 : linReturn (ellSH hb) P γ.1 t v = v := by have := hv.apply_eq_smul; rwa [one_smul] at this
  refine hv.2 (Subtype.ext ?_)
  have h1 := hD v
  rw [hv1] at h1
  let q := γ.1 t
  rw [flowMap_ell hb P.T_pos.le] at hfix h1
  have hw := inc_mfderiv_fw (b := b) P.T q (v : R3)
  have h2 : (mfderiv 𝓘(ℝ, R3) 𝓘(ℝ, R3) (fw b P.T) q : R3 →L[ℝ] R3) (v : R3) = (v : R3) := h1.symm
  rw [h2, hfix] at hw
  have hx : rot b P.T (incl q) = incl q := by rw [← incl_fw, hfix]
  have hσ := (mem_xi_ell hb q v).1 v.2
  have ho := inner_inc q v
  have hs := sq_sum q
  apply inc_injective q
  change inc q (v : R3) = inc q 0
  rw [map_zero]
  set w := inc q (v : R3)
  set x := incl q
  have x0 := congrArg (fun y : R4 => y 0) hx
  have x1 := congrArg (fun y : R4 => y 1) hx
  have x2 := congrArg (fun y : R4 => y 2) hx
  have x3 := congrArg (fun y : R4 => y 3) hx
  have w0 := congrArg (fun y : R4 => y 0) hw
  have w1 := congrArg (fun y : R4 => y 1) hw
  have w2 := congrArg (fun y : R4 => y 2) hw
  have w3 := congrArg (fun y : R4 => y 3) hw
  simp only [rot_0, rot_1, rot_2, rot_3] at x0 x1 x2 x3 w0 w1 w2 w3
  rw [inner4] at ho
  rw [sig] at hσ
  by_cases hc : Real.cos P.T = 1
  · have hc' : Real.cos (b * P.T) ≠ 1 := fun h => not_both hirr P.T_pos.ne' ⟨hc, h⟩
    obtain ⟨a2, a3⟩ := plane_rot_eq x2 x3 hc'
    obtain ⟨b2, b3⟩ := plane_rot_eq w2.symm w3.symm hc'
    rw [a2, a3] at ho hσ hs
    refine ext4 ?_ ?_ b2 b3
    · change w 0 = 0
      linear_combination x 0 * ho - x 1 * hσ - w 0 * hs
    · change w 1 = 0
      linear_combination x 1 * ho + x 0 * hσ - w 1 * hs
  · obtain ⟨a0, a1⟩ := plane_rot_eq x0 x1 hc
    obtain ⟨b0, b1⟩ := plane_rot_eq w0.symm w1.symm hc
    rw [a0, a1] at ho hσ hs
    refine ext4 b0 b1 ?_ ?_
    · change w 2 = 0
      linear_combination x 2 * ho - x 3 * hσ - w 2 * hs
    · change w 3 = 0
      linear_combination x 3 * ho + x 2 * hσ - w 3 * hs

/-! ### A periodic orbit -/

/-- The point `(1, 0)`. -/
def pt : S3 := ⟨EuclideanSpace.single 0 1, by simp⟩

theorem pt_0 : incl pt 0 = 1 := by simp [incl, pt]
theorem pt_1 : incl pt 1 = 0 := by simp [incl, pt]
theorem pt_2 : incl pt 2 = 0 := by simp [incl, pt]
theorem pt_3 : incl pt 3 = 0 := by simp [incl, pt]

theorem fw_pt_eq (s t : ℝ) : fw b s pt = fw b t pt ↔ ∃ k : ℤ, s = t + k * (2 * Real.pi) := by
  have h0 : ∀ t, incl (fw b t pt) 0 = Real.cos t := fun t => by rw [incl_fw, rot_0, pt_0, pt_1]; ring
  have h1 : ∀ t, incl (fw b t pt) 1 = Real.sin t := fun t => by rw [incl_fw, rot_1, pt_0, pt_1]; ring
  have h2 : ∀ t, incl (fw b t pt) 2 = 0 := fun t => by rw [incl_fw, rot_2, pt_2, pt_3]; ring
  have h3 : ∀ t, incl (fw b t pt) 3 = 0 := fun t => by rw [incl_fw, rot_3, pt_2, pt_3]; ring
  constructor
  · intro h
    have a0 : Real.cos s = Real.cos t := by rw [← h0, ← h0, h]
    have a1 : Real.sin s = Real.sin t := by rw [← h1, ← h1, h]
    have a2 : Real.cos (s - t) = 1 := by
      rw [Real.cos_sub, a0, a1]; linear_combination Real.sin_sq_add_cos_sq t
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 a2
    exact ⟨k, by linarith⟩
  · rintro ⟨k, rfl⟩
    refine Subtype.ext (ext4 ?_ ?_ ?_ ?_)
    · exact (h0 _).trans ((Real.cos_add_int_mul_two_pi t k).trans (h0 _).symm)
    · exact (h1 _).trans ((Real.sin_add_int_mul_two_pi t k).trans (h1 _).symm)
    · exact (h2 _).trans (h2 _).symm
    · exact (h3 _).trans (h3 _).symm

/-- The loop `t ↦ (e^{2πit}, 0)`. -/
def circ (b : ℝ) : S¹ → S3 := Periodic.lift (f := fun t : ℝ => fw b (2 * Real.pi * t) pt) (c := 1) fun t =>
  (fw_pt_eq _ _).2 ⟨1, by push_cast; ring⟩

theorem circ_coe (t : ℝ) : circ b (t : S¹) = fw b (2 * Real.pi * t) pt := rfl

theorem solvesReeb_circ (hb : 1 ≤ b) : SolvesReeb (ellSH hb) (circ b) (2 * Real.pi) := fun t _ => by
  have h1 : HasDerivAt (fun s : ℝ => incl (circ b (s : S¹)))
      ((2 * Real.pi) • Rv b (rot b (2 * Real.pi * t) (incl pt))) t := by
    have h2 : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    exact HasDerivAt.scomp t (hasDerivAt_rot (b := b) (2 * Real.pi * t) (incl pt)) h2
  have h3 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, R3) ∞ fun s : ℝ => circ b (s : S¹) :=
    (contMDiff_curve pt).comp (contDiff_const.mul contDiff_id).contMDiff
  refine (hasMFDerivAt_curve (h3.mdifferentiableAt (by simp)) h1 ?_).hasMFDerivWithinAt
  rw [map_smul, inc_reeb hb]; rfl

theorem isEmbeddedLoop_circ (hb : 1 ≤ b) : IsEmbeddedLoop R3 (circ b) where
  smooth := (contMDiff_curve pt).comp (contDiff_const.mul contDiff_id).contMDiff
  inj := fun s t h => by
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective s
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
    obtain ⟨k, hk⟩ := (fw_pt_eq _ _).1 h
    have hk' : s = t + k := by
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      apply mul_left_cancel₀ hpi; rw [hk]; ring
    rw [← sub_eq_zero]
    exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨k, by simp [hk']⟩
  immersion t h := by
    have h1 := (solvesReeb_circ hb t (mem_univ _)).hasMFDerivAt univ_mem
    have h2 := congrArg (fun L : ℝ →L[ℝ] R3 => L 1) (h1.mfderiv.symm.trans h)
    change (1 : ℝ) • (2 * Real.pi) • (ellSH hb).reeb _ = 0 at h2
    rw [one_smul] at h2
    exact (smul_ne_zero (by positivity) (reeb_ne_zero (ellSH hb) _)) h2

/-- The orbit `([t ↦ (e^{2πit}, 0)], 2πk, k)`. -/
def circOrb (hb : 1 ≤ b) (k : ℕ) (hk : 1 ≤ k) : PeriodicOrbit R3 S3 :=
  PeriodicOrbit.mk' ⟨circ b, isEmbeddedLoop_circ hb⟩ (2 * Real.pi * k) k
    (mul_pos (by positivity) (by exact_mod_cast hk)) hk

theorem isReebOrbit_circle (hb : 1 ≤ b) (k : ℕ) (hk : 1 ≤ k) : IsReebOrbit (ellSH hb) (circOrb hb k hk) := by
  refine isReebOrbit_of (γ := ⟨circ b, isEmbeddedLoop_circ hb⟩) rfl ?_
  have h1 : (circOrb hb k hk).minPeriod = 2 * Real.pi :=
    mul_div_cancel_right₀ _ (by exact_mod_cast (by omega : k ≠ 0))
  rw [h1]; exact solvesReeb_circ hb

end Ellipsoid

open Ellipsoid

/-- **A non-degenerate stable Hamiltonian structure on a closed manifold**: on `S³` there are `(λ, ω)`, non-degenerate, and
a compatible `J`, for which there are weight sequences (Definition 18.21); there are periodic orbits, and
`0 ∉ σ(γ, J)` for all of them. -/
theorem exists_nondegenerate_closed : CompactSpace S3 ∧ ∃ (H : StableHamiltonian R3 S3 2) (J : H.CompatibleJ),
    H.IsNondegenerate ∧ (orbits H).Nonempty ∧ Nonempty (WeightSequence J) ∧
      ∀ P ∈ orbits H, (0 : ℝ) ∉ jSpectrum J P := by
  have hb : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have h := isNondegenerate_ell hb irrational_sqrt_two
  exact ⟨inferInstance, ellSH hb, ellCJ hb, h, ⟨_, isReebOrbit_circle hb 1 le_rfl⟩, exists_weightSequence _ h,
    fun P hP => (isNondegenerate_iff_jSpectrum hP).1 (h P hP)⟩

end SFT
