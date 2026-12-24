import SFT.Index.Maslov
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# The Conley–Zehnder index

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Theorem 18.23.

`Σ(n)` is the space of the arcs `Φ : [0, 1] → Sp(n)` with `Φ(0) = Id` for which `1` is not an eigenvalue of
`Φ(1)`.  For such an arc let `S` be the symmetric map with `J₀ S = (Φ(1) + 1)(Φ(1) - 1)⁻¹`.  The index is

  `μ_CZ(Φ) = 2 Δ(ρ ∘ Φ) - (1/π) tr arctan S`,

where `Δ` is the variation of the angle; the second term is computed as the variation of the angle of
`det(1 + i s S)`, `0 ≤ s ≤ 1`.  This is an integer by the identity `detC_mul_two_pow`.  The characterization of the text
is Theorem 18.23, whose properties are proved here; the uniqueness is in `SFT.Index.ConleyZehnderUnique`.

## Main definitions

* `Nondeg A`: `1` is not an eigenvalue; **`SpArc J₀`**: the space `Σ(n)`; **`cz Φ ∈ ℤ`**.

## Main results

* **`cz_eq_of_homotopy`** (18.23 (1)); **`cz_loop_mul`** (2): `μ(α Φ) = μ(Φ) + 2 μ_M(α)`; **`cz_inv`** (3);
  **`cz_rotArc`** (4): `μ(e^{πit} Id) = n`, so `1` on `ℝ²`; **`cz_sum`** (5).
* **`cz_parity`**: `(-1)^{μ(Φ) + n}` is the sign of `det(1 - Φ(1))`.
* `cz_conj`: invariance under conjugation by a symplectic map.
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

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {J : ComplexStr F}

/-! ### Maps without eigenvalue `1` -/

/-- `1` is not an eigenvalue of `A`. -/
def Nondeg (A : Sp J) : Prop := ∀ v, (A : F →L[ℝ] F) v = v → v = 0

theorem clm_isUnit_of_ker {B : F →L[ℝ] F} (h : ∀ v, B v = 0 → v = 0) : IsUnit B := by
  have hinj : Injective B.toLinearMap := (injective_iff_map_eq_zero _).2 h
  let e := LinearEquiv.ofInjectiveEndo B.toLinearMap hinj
  let B' : F →L[ℝ] F := LinearMap.toContinuousLinearMap e.symm.toLinearMap
  have h1 : B' * B = 1 := ContinuousLinearMap.ext fun v => e.symm_apply_apply v
  exact ⟨⟨B, B', clm_mul_eq_one_comm h1, h1⟩, rfl⟩

theorem Nondeg.isUnit {A : Sp J} (h : Nondeg A) : IsUnit ((A : F →L[ℝ] F) - 1) :=
  clm_isUnit_of_ker fun v hv => h v (sub_eq_zero.1 hv)

theorem nondeg_iff_isUnit {A : Sp J} : Nondeg A ↔ IsUnit ((A : F →L[ℝ] F) - 1) := by
  refine ⟨Nondeg.isUnit, fun h v hv => ?_⟩
  have h1 := Ring.inverse_mul_cancel _ h
  have h2 : ((A : F →L[ℝ] F) - 1) v = 0 := sub_eq_zero.2 hv
  have h3 := congrArg (fun L : F →L[ℝ] F => L v) h1
  change Ring.inverse ((A : F →L[ℝ] F) - 1) (((A : F →L[ℝ] F) - 1) v) = v at h3
  rw [h2, map_zero] at h3; exact h3.symm

theorem det_ne_zero_of_isUnit {B : F →L[ℝ] F} (h : IsUnit B) : LinearMap.det B.toLinearMap ≠ 0 := by
  obtain ⟨u, rfl⟩ := h
  have h1 : (u : F →L[ℝ] F).toLinearMap * ((u⁻¹ : (F →L[ℝ] F)ˣ) : F →L[ℝ] F).toLinearMap = 1 :=
    congrArg ContinuousLinearMap.toLinearMap u.mul_inv
  intro h2
  have h3 := congrArg LinearMap.det h1
  rw [map_mul, h2, zero_mul, map_one] at h3
  exact zero_ne_one h3

/-- **`1` is not an eigenvalue iff `det(1 - A) ≠ 0`.** -/
theorem nondeg_iff_det {A : Sp J} : Nondeg A ↔ LinearMap.det (1 - (A : F →L[ℝ] F)).toLinearMap ≠ 0 := by
  constructor
  · intro h
    refine det_ne_zero_of_isUnit ?_
    rw [← neg_sub]; exact h.isUnit.neg
  · intro h v hv
    by_contra hv0
    refine h (LinearMap.det_eq_zero_iff_ker_ne_bot.2 fun hk => hv0 ?_)
    have : v ∈ LinearMap.ker (1 - (A : F →L[ℝ] F)).toLinearMap := by
      change v - (A : F →L[ℝ] F) v = 0
      rw [hv, sub_self]
    rw [hk] at this; exact this

/-- `det(A - 1) = det(1 - A)`: the dimension is even. -/
theorem det_sub_one (J : ComplexStr F) (A : F →L[ℝ] F) :
    LinearMap.det (A - 1).toLinearMap = LinearMap.det (1 - A).toLinearMap := by
  have h : (A - 1).toLinearMap = (-1 : ℝ) • (1 - A).toLinearMap := LinearMap.ext fun v => by
    change A v - v = (-1 : ℝ) • (v - A v)
    module
  rw [h, LinearMap.det_smul, J.finrank_eq, pow_mul]; norm_num

variable (J) in
/-- **The symmetric map `S` with `J₀ S = (A + 1)(A - 1)⁻¹`.** -/
def cayleyS (A : F →L[ℝ] F) : F →L[ℝ] F := -(J.J * (1 + (2 : ℝ) • Ring.inverse (A - 1)))

theorem J_mul_cayleyS (A : F →L[ℝ] F) : J.J * cayleyS J A = 1 + (2 : ℝ) • Ring.inverse (A - 1) := by
  rw [cayleyS, mul_neg, ← mul_assoc, J.J_mul_J, neg_mul, one_mul, neg_neg]

/-- `S (A - 1) v = -J₀ (A + 1) v`. -/
theorem cayleyS_apply {A : F →L[ℝ] F} (h : IsUnit (A - 1)) (v : F) : cayleyS J A (A v - v) = -J.J (A v + v) := by
  have h1 := congrArg (fun L : F →L[ℝ] F => L v) (Ring.inverse_mul_cancel _ h)
  change Ring.inverse (A - 1) (A v - v) = v at h1
  change -(J.J ((A v - v) + (2 : ℝ) • Ring.inverse (A - 1) (A v - v))) = _
  rw [h1]
  congr 2; module

/-- `S` is determined by `S (A - 1) = -J₀ (A + 1)`. -/
theorem cayleyS_eq {A S : F →L[ℝ] F} (h : IsUnit (A - 1)) (hS : ∀ v, S (A v - v) = -J.J (A v + v)) :
    cayleyS J A = S := ContinuousLinearMap.ext fun w => by
  obtain ⟨v, rfl⟩ : ∃ v, w = A v - v := ⟨Ring.inverse (A - 1) w, by
    have h1 := congrArg (fun L : F →L[ℝ] F => L w) (Ring.mul_inverse_cancel _ h)
    exact h1.symm⟩
  rw [cayleyS_apply h, hS]

theorem cayleyS_symm {A : Sp J} (h : Nondeg A) (u v : F) :
    ⟪cayleyS J (A : F →L[ℝ] F) u, v⟫ = ⟪u, cayleyS J (A : F →L[ℝ] F) v⟫ := by
  set a : F →L[ℝ] F := (A : F →L[ℝ] F)
  have hsurj : ∀ w, ∃ v, w = a v - v := fun w => ⟨Ring.inverse (a - 1) w, by
    have h1 := congrArg (fun L : F →L[ℝ] F => L w) (Ring.mul_inverse_cancel _ h.isUnit)
    exact h1.symm⟩
  obtain ⟨u, rfl⟩ := hsurj u
  obtain ⟨v, rfl⟩ := hsurj v
  rw [cayleyS_apply h.isUnit, cayleyS_apply h.isUnit]
  have hA := mem_Sp_iff.1 A.2
  have hsk : ∀ x y, ⟪x, J.J y⟫ = -⟪J.J x, y⟫ := fun x y => by rw [J.skew, neg_neg]
  simp only [inner_neg_left, inner_neg_right, map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, hsk]
  have h1 := hA u v
  change ⟪J.J (a u), a v⟫ = _ at h1
  rw [h1]; ring

theorem continuousAt_cayleyS {A : F →L[ℝ] F} (h : IsUnit (A - 1)) : ContinuousAt (cayleyS J) A := by
  obtain ⟨u, hu⟩ := h
  have h1 := NormedRing.inverse_continuousAt u
  rw [hu] at h1
  have h2 : ContinuousAt (fun B : F →L[ℝ] F => Ring.inverse (B - 1)) A :=
    ContinuousAt.comp (f := fun B : F →L[ℝ] F => B - 1) h1 (by fun_prop)
  exact (continuousAt_const.mul (continuousAt_const.add (h2.const_smul (2 : ℝ)))).neg

/-! ### The correction term -/

/-- `(1/2π) tr arctan S`, as the variation of the angle of `det(1 + i s S)`, `0 ≤ s ≤ 1`. -/
def theta (S : F →L[ℝ] F) : ℝ := circleVar fun s : I => angle (symG ((s : ℝ) • S))

theorem symG_smul_ne_zero {S : F →L[ℝ] F} (hS : ∀ u v, ⟪S u, v⟫ = ⟪u, S v⟫) (s : ℝ) : symG (s • S) ≠ 0 :=
  symG_ne_zero fun u v => by
    change ⟪s • S u, v⟫ = ⟪u, s • S v⟫
    rw [real_inner_smul_left, real_inner_smul_right, hS]

theorem continuous_theta {X : Type*} [TopologicalSpace X] {S : X → F →L[ℝ] F} (hc : Continuous S)
    (hS : ∀ x u v, ⟪S x u, v⟫ = ⟪u, S x v⟫) : Continuous fun x => theta (S x) := by
  refine continuous_circleVar (H := fun p : X × I => angle (symG ((p.2 : ℝ) • S p.1))) ?_
  refine continuous_angle_comp (continuous_symG.comp ?_) fun p => symG_smul_ne_zero (hS p.1) _
  exact (continuous_subtype_val.comp continuous_snd).smul (hc.comp continuous_fst)

theorem continuous_theta_path {S : F →L[ℝ] F} (hS : ∀ u v, ⟪S u, v⟫ = ⟪u, S v⟫) :
    Continuous fun s : I => angle (symG ((s : ℝ) • S)) :=
  continuous_angle_comp (continuous_symG.comp (by fun_prop)) fun s => symG_smul_ne_zero hS _

theorem coe_theta {S : F →L[ℝ] F} (hS : ∀ u v, ⟪S u, v⟫ = ⟪u, S v⟫) : (theta S : S¹) = angle (symG S) := by
  rw [theta, coe_circleVar (continuous_theta_path hS), Icc.coe_one, Icc.coe_zero, one_smul, zero_smul, symG_zero,
    angle_one, sub_zero]

@[simp] theorem theta_zero : theta (0 : F →L[ℝ] F) = 0 := by
  rw [theta]; simp only [smul_zero, symG_zero, angle_one]; exact circleVar_const 0

theorem theta_neg {S : F →L[ℝ] F} (hS : ∀ u v, ⟪S u, v⟫ = ⟪u, S v⟫) : theta (-S) = -theta S := by
  rw [theta, theta, ← circleVar_neg (continuous_theta_path hS)]
  congr 1; funext s
  rw [smul_neg, symG_neg, angle_conj]

theorem symG_conj {B B' : F →L[ℝ] F} (h : B * B' = 1) (S : F →L[ℝ] F) : symG (B * S * B') = symG S := by
  have h' : B' * B = 1 := clm_mul_eq_one_comm h
  have h1 : 1 + Complex.I • bc (B * S * B') = bc B * (1 + Complex.I • bc S) * bc B' := by
    rw [mul_add, add_mul, mul_one, ← bc_mul, h, bc_one, mul_smul_comm, smul_mul_assoc, bc_mul, bc_mul]
  have h2 : LinearMap.det (bc B) * LinearMap.det (bc B') = 1 := by rw [← map_mul, ← bc_mul, h, bc_one, map_one]
  rw [symG, h1, map_mul, map_mul, mul_right_comm, h2, one_mul]; rfl

theorem theta_conj {B B' : F →L[ℝ] F} (h : B * B' = 1) (S : F →L[ℝ] F) : theta (B * S * B') = theta S := by
  rw [theta, theta]
  congr 1; funext s
  have h1 : (s : ℝ) • (B * S * B') = B * ((s : ℝ) • S) * B' := by rw [mul_smul_comm, smul_mul_assoc]
  rw [h1, symG_conj h]

/-- `θ(r · 1) = n arctan(r)/π`. -/
theorem theta_smul_one (J : ComplexStr F) (r : ℝ) : theta (r • (1 : F →L[ℝ] F)) = J.cdim * Real.arctan r / Real.pi := by
  have hn : finrank ℂ (TensorProduct ℝ ℂ F) = 2 * J.cdim := by rw [Module.finrank_baseChange, J.finrank_eq]
  have h1 : ∀ x : ℝ, symG (x • (1 : F →L[ℝ] F)) = (1 + x * Complex.I) ^ (2 * J.cdim) := fun x => by
    have e1 : bc (x • (1 : F →L[ℝ] F)) = (x : ℂ) • 1 := by
      refine TensorProduct.AlgebraTensorModule.ext fun z v => ?_
      change z ⊗ₜ[ℝ] (x • v) = (x : ℂ) • (z ⊗ₜ[ℝ] v)
      rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Complex.real_smul, smul_eq_mul]
    have e2 : 1 + Complex.I • bc (x • (1 : F →L[ℝ] F)) = (1 + x * Complex.I) • 1 := by
      rw [e1, smul_smul, add_smul, one_smul, mul_comm]
    rw [symG, e2, LinearMap.det_smul, map_one, mul_one, hn]
  have h2 : ∀ x : ℝ, (1 + x * Complex.I) = (Real.sqrt (1 + x ^ 2) : ℝ) *
      Complex.exp ((2 * Real.pi * (Real.arctan x / (2 * Real.pi)) : ℝ) * Complex.I) := fun x => by
    have hp := Real.pi_pos.ne'
    have e1 : 2 * Real.pi * (Real.arctan x / (2 * Real.pi)) = Real.arctan x := by field_simp
    have hs : Real.sqrt (1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    rw [e1]
    refine Complex.ext ?_ ?_
    · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_arctan]
      simp; field_simp
    · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_arctan]
      simp; field_simp
  have h3 : ∀ x : ℝ, angle (symG (x • (1 : F →L[ℝ] F))) = ((J.cdim * Real.arctan x / Real.pi : ℝ) : S¹) := fun x => by
    have hs : (0 : ℝ) < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hne : ((Real.sqrt (1 + x ^ 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
    rw [h1, h2, angle_pow (mul_ne_zero hne (Complex.exp_ne_zero _)), angle_mul hne (Complex.exp_ne_zero _),
      angle_ofReal hs, zero_add, angle_exp, ← AddCircle.coe_nsmul, nsmul_eq_mul]
    congr 1
    have := Real.pi_pos.ne'
    push_cast; field_simp
  have h4 : (fun s : I => angle (symG ((s : ℝ) • r • (1 : F →L[ℝ] F)))) =
      fun s : I => ((J.cdim * Real.arctan (s * r) / Real.pi : ℝ) : S¹) := funext fun s => by rw [smul_smul, h3]
  rw [theta, h4, circleVar_coe (by fun_prop)]
  simp

/-! ### The space of arcs and the index -/

variable (J) in
/-- **The space `Σ(n)`**: the continuous arcs `Φ : [0, 1] → Sp(n)` with `Φ(0) = Id` for which `1` is not an eigenvalue
of `Φ(1)`. -/
structure SpArc where
  /-- the arc -/
  path : C(I, Sp J)
  zero : path 0 = 1
  nondeg : Nondeg (path 1)

/-- The `C⁰`-topology of `Σ(n)`. -/
instance : TopologicalSpace (SpArc J) := TopologicalSpace.induced SpArc.path inferInstance

theorem continuous_arc_path : Continuous (SpArc.path : SpArc J → C(I, Sp J)) := continuous_induced_dom

@[ext] theorem SpArc.ext {Φ Ψ : SpArc J} (h : ∀ t, Φ.path t = Ψ.path t) : Φ = Ψ := by
  cases Φ; cases Ψ; congr 1; exact ContinuousMap.ext h

/-- The index as a real number. -/
def czReal (Φ : SpArc J) : ℝ :=
  2 * circleVar (fun t => rho (Φ.path t)) - 2 * theta (cayleyS J (Φ.path 1 : F →L[ℝ] F))

theorem continuous_rho_arc (Φ : SpArc J) : Continuous fun t => rho (Φ.path t) :=
  continuous_rho.comp Φ.path.continuous

theorem continuous_czReal : Continuous (czReal : SpArc J → ℝ) := by
  have h1 : Continuous fun Φ : SpArc J => circleVar fun t => rho (Φ.path t) := by
    refine continuous_circleVar (H := fun p : SpArc J × I => rho (p.1.path p.2)) (continuous_rho.comp ?_)
    exact ContinuousEval.continuous_eval.comp ((continuous_arc_path.comp continuous_fst).prodMk continuous_snd)
  have h2 : Continuous fun Φ : SpArc J => (Φ.path 1 : F →L[ℝ] F) :=
    continuous_subtype_val.comp ((ContinuousEvalConst.continuous_eval_const (1 : I)).comp continuous_arc_path)
  have h3 : Continuous fun Φ : SpArc J => cayleyS J (Φ.path 1 : F →L[ℝ] F) :=
    continuous_iff_continuousAt.2 fun Φ =>
      ContinuousAt.comp (f := fun Φ : SpArc J => (Φ.path 1 : F →L[ℝ] F)) (continuousAt_cayleyS Φ.nondeg.isUnit)
        h2.continuousAt
  exact (continuous_const.mul h1).sub (continuous_const.mul (continuous_theta h3 fun Φ => cayleyS_symm Φ.nondeg))

/-- The angle of `(-1)^n det(1 - Φ(1))`. -/
theorem coe_czReal_half (Φ : SpArc J) : ((czReal Φ / 2 : ℝ) : S¹) =
    angle (((-1 : ℝ) ^ J.cdim * LinearMap.det (1 - (Φ.path 1 : F →L[ℝ] F)).toLinearMap : ℝ) : ℂ) := by
  set A := Φ.path 1 with hA
  set S := cayleyS J (A : F →L[ℝ] F) with hSdef
  have hS := cayleyS_symm Φ.nondeg
  have h1 : czReal Φ / 2 = circleVar (fun t => rho (Φ.path t)) - theta S := by rw [czReal]; ring
  rw [h1, AddCircle.coe_sub, coe_circleVar (continuous_rho_arc Φ), coe_theta hS, Φ.zero, rho_one, sub_zero]
  have h2 := detC_mul_two_pow (Ring.mul_inverse_cancel _ Φ.nondeg.isUnit) (J_mul_cayleyS (J := J) (A : F →L[ℝ] F))
  have hd : LinearMap.det (1 - (A : F →L[ℝ] F)).toLinearMap ≠ 0 := nondeg_iff_det.1 Φ.nondeg
  have hr : (-1 : ℝ) ^ J.cdim * LinearMap.det (1 - (A : F →L[ℝ] F)).toLinearMap ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) hd
  have h3 : (2 : ℂ) ^ (2 * J.cdim) = ((2 ^ (2 * J.cdim) : ℝ) : ℂ) := by push_cast; rfl
  have h4 : ((-1 : ℂ) ^ J.cdim * (LinearMap.det ((A : F →L[ℝ] F) - 1).toLinearMap : ℝ)) =
      (((-1 : ℝ) ^ J.cdim * LinearMap.det (1 - (A : F →L[ℝ] F)).toLinearMap : ℝ) : ℂ) := by
    rw [det_sub_one J]; push_cast; rfl
  have h5 := congrArg angle h2
  rw [h4, h3, angle_mul (detC_ne_zero A) (Complex.ofReal_ne_zero.2 (by positivity)), angle_ofReal (by positivity),
    add_zero, angle_mul (Complex.ofReal_ne_zero.2 hr) (symG_ne_zero hS)] at h5
  change angle (detC J (A : F →L[ℝ] F)) - angle (symG S) = _
  rw [h5, add_sub_cancel_right]

theorem exists_int_czReal (Φ : SpArc J) : ∃ k : ℤ, czReal Φ = k ∧
    (Even k ↔ 0 < (-1 : ℝ) ^ J.cdim * LinearMap.det (1 - (Φ.path 1 : F →L[ℝ] F)).toLinearMap) := by
  have h := coe_czReal_half Φ
  set r := (-1 : ℝ) ^ J.cdim * LinearMap.det (1 - (Φ.path 1 : F →L[ℝ] F)).toLinearMap with hr
  have hr0 : r ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (nondeg_iff_det.1 Φ.nondeg)
  rcases lt_or_gt_of_ne hr0 with h1 | h1
  · rw [angle_neg_real h1] at h
    obtain ⟨n, hn⟩ := coeCircle_eq_iff.1 h
    refine ⟨2 * n + 1, by push_cast; linarith, iff_of_false (fun he => ?_) (not_lt.2 h1.le)⟩
    obtain ⟨m, hm⟩ := he; omega
  · rw [angle_ofReal h1] at h
    obtain ⟨n, hn⟩ := (coeCircle_eq_iff (y := 0)).1 (by simpa using h)
    exact ⟨2 * n, by push_cast; linarith, iff_of_true ⟨n, by ring⟩ h1⟩

/-- **The Conley–Zehnder index.** -/
def cz (Φ : SpArc J) : ℤ := ⌊czReal Φ⌋

theorem coe_cz (Φ : SpArc J) : (cz Φ : ℝ) = czReal Φ := by
  obtain ⟨k, hk, -⟩ := exists_int_czReal Φ
  rw [cz, hk, Int.floor_intCast]

theorem cz_eq_iff {Φ : SpArc J} {k : ℤ} : cz Φ = k ↔ czReal Φ = k := by
  rw [← coe_cz]; exact_mod_cast Iff.rfl

theorem even_cz_iff (Φ : SpArc J) :
    Even (cz Φ) ↔ 0 < (-1 : ℝ) ^ J.cdim * LinearMap.det (1 - (Φ.path 1 : F →L[ℝ] F)).toLinearMap := by
  obtain ⟨k, hk, h⟩ := exists_int_czReal Φ
  rw [cz_eq_iff.2 hk, h]

/-- **The parity**: `(-1)^{μ(Φ) + n}` is the sign of `det(1 - Φ(1))`. -/
theorem cz_parity (Φ : SpArc J) :
    0 < (-1 : ℝ) ^ (cz Φ + J.cdim) * LinearMap.det (1 - (Φ.path 1 : F →L[ℝ] F)).toLinearMap := by
  have h := even_cz_iff Φ
  set d := LinearMap.det (1 - (Φ.path 1 : F →L[ℝ] F)).toLinearMap with hd
  have hr0 : (-1 : ℝ) ^ J.cdim * d ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (nondeg_iff_det.1 Φ.nondeg)
  rw [zpow_add₀ (by norm_num), zpow_natCast, mul_assoc]
  rcases Int.even_or_odd (cz Φ) with h1 | h1
  · rw [h1.neg_one_zpow, one_mul]; exact h.1 h1
  · rw [h1.neg_one_zpow, neg_one_mul]
    have h2 : ¬ 0 < (-1 : ℝ) ^ J.cdim * d := fun h2 => (Int.not_even_iff_odd.2 h1) (h.2 h2)
    exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 h2) hr0)

/-- **The index is locally constant on `Σ(n)`.** -/
theorem isLocallyConstant_cz : IsLocallyConstant (cz : SpArc J → ℤ) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun Φ => ?_
  have h1 := (continuous_czReal (J := J)).continuousAt (x := Φ)
  filter_upwards [h1.eventually_mem (Metric.ball_mem_nhds _ one_pos)] with Ψ hΨ
  rw [Metric.mem_ball, Real.dist_eq, ← coe_cz, ← coe_cz] at hΨ
  have h2 : |cz Ψ - cz Φ| < 1 := by exact_mod_cast hΨ
  exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h2)

/-- **Theorem 18.23 (1), homotopy invariance** in `Σ(n)`. -/
theorem cz_eq_of_homotopy {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {Φ : X → SpArc J} (hΦ : Continuous Φ)
    (x y : X) : cz (Φ x) = cz (Φ y) :=
  (isLocallyConstant_cz.comp_continuous hΦ).apply_eq_of_preconnectedSpace x y

/-- A family of arcs, continuous in both variables, is continuous. -/
theorem continuous_arc_family {X : Type*} [TopologicalSpace X] {Φ : X → SpArc J}
    (h : Continuous fun p : X × I => (Φ p.1).path p.2) : Continuous Φ :=
  continuous_induced_rng.2 (ContinuousMap.curry ⟨fun p : X × I => (Φ p.1).path p.2, h⟩).continuous

theorem cz_joined {Φ Ψ : SpArc J} (h : Joined Φ Ψ) : cz Φ = cz Ψ := by
  obtain ⟨γ⟩ := h
  have := cz_eq_of_homotopy γ.continuous 0 1
  rwa [γ.source, γ.target] at this

/-! ### Loops -/

/-- The product `(α Φ)(t) = α(t) Φ(t)` of a loop at `Id` and an arc: the action of `G(n)` on `Σ(n)`. -/
def loopMul (α : C(S¹, Sp J)) (hα : α 0 = 1) (Φ : SpArc J) : SpArc J where
  path := ⟨fun t => α ((t : ℝ) : S¹) * Φ.path t,
    (α.continuous.comp (continuous_coeCircle.comp continuous_subtype_val)).mul Φ.path.continuous⟩
  zero := by
    change α (((0 : I) : ℝ) : S¹) * Φ.path 0 = 1
    rw [Icc.coe_zero, AddCircle.coe_zero, hα, Φ.zero, one_mul]
  nondeg := by
    change Nondeg (α (((1 : I) : ℝ) : S¹) * Φ.path 1)
    have h : ((1 : ℝ) : S¹) = 0 := AddCircle.coe_period 1
    rw [Icc.coe_one, h, hα, one_mul]; exact Φ.nondeg

theorem loopMul_one (α : C(S¹, Sp J)) (hα : α 0 = 1) (Φ : SpArc J) : (loopMul α hα Φ).path 1 = Φ.path 1 := by
  change α (((1 : I) : ℝ) : S¹) * Φ.path 1 = _
  have h : ((1 : ℝ) : S¹) = 0 := AddCircle.coe_period 1
  rw [Icc.coe_one, h, hα, one_mul]

/-- **Theorem 18.23 (2)**: `μ_CZ(α Φ) = μ_CZ(Φ) + 2 μ_M(α)`. -/
theorem cz_loop_mul (α : C(S¹, Sp J)) (hα : α 0 = 1) (Φ : SpArc J) : cz (loopMul α hα Φ) = cz Φ + 2 * maslov α := by
  have h : ((1 : ℝ) : S¹) = 0 := AddCircle.coe_period 1
  have hu0 : Sp.IsUnitary (α (((0 : I) : ℝ) : S¹)) := by
    rw [Icc.coe_zero, AddCircle.coe_zero, hα]; exact Sp.isUnitary_one
  have hu1 : Sp.IsUnitary (α (((1 : I) : ℝ) : S¹)) := by rw [Icc.coe_one, h, hα]; exact Sp.isUnitary_one
  have h1 := circleVar_rho_mul (a := fun t : I => α ((t : ℝ) : S¹)) (b := Φ.path)
    (α.continuous.comp (continuous_coeCircle.comp continuous_subtype_val)) Φ.path.continuous (Or.inl hu0) (Or.inl hu1)
  rw [circleVar_maslov] at h1
  refine cz_eq_iff.2 ?_
  have h2 : czReal (loopMul α hα Φ) = 2 * circleVar (fun t : I => rho (α ((t : ℝ) : S¹) * Φ.path t)) -
      2 * theta (cayleyS J (Φ.path 1 : F →L[ℝ] F)) := by rw [czReal, loopMul_one]; rfl
  rw [h2, h1]
  push_cast
  rw [coe_cz, czReal]; ring

/-! ### Inverses -/

theorem Nondeg.inv {A : Sp J} (h : Nondeg A) : Nondeg A⁻¹ := fun v hv => h v <| by
  conv_lhs => rw [← hv]
  exact Sp.apply_inv_self A v

/-- The arc `t ↦ Φ(t)⁻¹`. -/
def SpArc.inv (Φ : SpArc J) : SpArc J where
  path := ⟨fun t => (Φ.path t)⁻¹, Φ.path.continuous.inv⟩
  zero := by change (Φ.path 0)⁻¹ = 1; rw [Φ.zero, inv_one]
  nondeg := Φ.nondeg.inv

theorem cayleyS_inv {A : Sp J} (h : Nondeg A) :
    cayleyS J ((A⁻¹ : Sp J) : F →L[ℝ] F) = -cayleyS J (A : F →L[ℝ] F) := by
  refine cayleyS_eq h.inv.isUnit fun v => ?_
  obtain ⟨w, rfl⟩ : ∃ w, v = (A : F →L[ℝ] F) w := ⟨_, (Sp.apply_inv_self A v).symm⟩
  rw [Sp.inv_apply_self]
  change -(cayleyS J (A : F →L[ℝ] F) (w - (A : F →L[ℝ] F) w)) = _
  rw [← neg_sub, map_neg, neg_neg, cayleyS_apply h.isUnit, add_comm]

/-- **Theorem 18.23 (3)**: `μ_CZ(Φ⁻¹) + μ_CZ(Φ) = 0`. -/
theorem cz_inv (Φ : SpArc J) : cz Φ.inv + cz Φ = 0 := by
  have h1 : czReal Φ.inv = -czReal Φ := by
    have e1 : (fun t => rho (Φ.inv.path t)) = fun t => -rho (Φ.path t) := funext fun t => rho_inv _
    have e2 : cayleyS J (Φ.inv.path 1 : F →L[ℝ] F) = -cayleyS J (Φ.path 1 : F →L[ℝ] F) := cayleyS_inv Φ.nondeg
    rw [czReal, e1, e2, circleVar_neg (continuous_rho_arc Φ), theta_neg (cayleyS_symm Φ.nondeg), czReal]; ring
  have h2 : (cz Φ.inv : ℝ) + cz Φ = 0 := by rw [coe_cz, coe_cz, h1]; ring
  exact_mod_cast h2

/-! ### Conjugation -/

theorem Nondeg.conj {A : Sp J} (h : Nondeg A) (B : Sp J) : Nondeg (B * A * B⁻¹) := fun v hv => by
  have h1 : (A : F →L[ℝ] F) (((B⁻¹ : Sp J) : F →L[ℝ] F) v) = ((B⁻¹ : Sp J) : F →L[ℝ] F) v := by
    have h2 := congrArg (((B⁻¹ : Sp J) : F →L[ℝ] F)) hv
    change ((B⁻¹ : Sp J) : F →L[ℝ] F) ((B : F →L[ℝ] F) ((A : F →L[ℝ] F) (((B⁻¹ : Sp J) : F →L[ℝ] F) v))) = _ at h2
    rwa [Sp.inv_apply_self] at h2
  have h3 := h _ h1
  rw [← Sp.apply_inv_self B v, h3, map_zero]

/-- The arc `t ↦ B Φ(t) B⁻¹`. -/
def SpArc.conj (Φ : SpArc J) (B : Sp J) : SpArc J where
  path := ⟨fun t => B * Φ.path t * B⁻¹, (continuous_const.mul Φ.path.continuous).mul continuous_const⟩
  zero := by change B * Φ.path 0 * B⁻¹ = 1; rw [Φ.zero, mul_one, mul_inv_cancel]
  nondeg := Φ.nondeg.conj B

theorem cayleyS_conj {A U : Sp J} (h : Nondeg A) (hU : Sp.IsUnitary U) :
    cayleyS J ((U * A * U⁻¹ : Sp J) : F →L[ℝ] F) =
      (U : F →L[ℝ] F) * cayleyS J (A : F →L[ℝ] F) * ((U⁻¹ : Sp J) : F →L[ℝ] F) := by
  refine cayleyS_eq (h.conj U).isUnit fun v => ?_
  obtain ⟨w, rfl⟩ : ∃ w, v = (U : F →L[ℝ] F) w := ⟨_, (Sp.apply_inv_self U v).symm⟩
  have h1 : ((U * A * U⁻¹ : Sp J) : F →L[ℝ] F) ((U : F →L[ℝ] F) w) = (U : F →L[ℝ] F) ((A : F →L[ℝ] F) w) := by
    change (U : F →L[ℝ] F) ((A : F →L[ℝ] F) (((U⁻¹ : Sp J) : F →L[ℝ] F) ((U : F →L[ℝ] F) w))) = _
    rw [Sp.inv_apply_self]
  have h2 : ∀ x, (U : F →L[ℝ] F) (J.J x) = J.J ((U : F →L[ℝ] F) x) := fun x =>
    congrArg (fun L : F →L[ℝ] F => L x) hU.eq
  rw [h1, ← map_sub, ← map_add, ← h2]
  change (U : F →L[ℝ] F) (cayleyS J (A : F →L[ℝ] F) (((U⁻¹ : Sp J) : F →L[ℝ] F) ((U : F →L[ℝ] F) _))) = _
  rw [Sp.inv_apply_self, cayleyS_apply h.isUnit, map_neg]

/-- **Invariance under conjugation** by a symplectic map. -/
theorem cz_conj (Φ : SpArc J) (B : Sp J) : cz (Φ.conj B) = cz Φ := by
  have h1 : cz (Φ.conj (Sp.retr 1 B)) = cz (Φ.conj (Sp.retr 0 B)) := by
    refine cz_eq_of_homotopy (X := I) (Φ := fun s => Φ.conj (Sp.retr s B)) (continuous_arc_family ?_) 1 0
    have h2 : Continuous fun p : I × I => Sp.retr p.1 B :=
      Sp.continuous_retr.comp (continuous_fst.prodMk continuous_const)
    exact (h2.mul (Φ.path.continuous.comp continuous_snd)).mul h2.inv
  rw [Sp.retr_one, Sp.retr_zero] at h1
  rw [h1]
  have hU := Sp.isUnitary_polarU B
  refine cz_eq_iff.2 ?_
  rw [coe_cz, czReal, czReal]
  have e1 : (fun t => rho ((Φ.conj (Sp.polarU B)).path t)) = fun t => rho (Φ.path t) :=
    funext fun t => rho_conj_unitary hU _
  have e2 : cayleyS J ((Φ.conj (Sp.polarU B)).path 1 : F →L[ℝ] F) = _ := cayleyS_conj Φ.nondeg hU
  rw [e1, e2, theta_conj (congrArg Subtype.val (mul_inv_cancel (Sp.polarU B)))]

/-! ### The arcs `e^{πict}` -/

theorem nondeg_rot {θ : ℝ} (h : Real.sin (θ / 2) ≠ 0) : Nondeg (Sp.rot J θ) := fun v hv => by
  have h1 : (Real.cos θ - 1) • v + Real.sin θ • J.J v = 0 := by
    have : Real.cos θ • v + Real.sin θ • J.J v = v := hv
    calc _ = (Real.cos θ • v + Real.sin θ • J.J v) - v := by module
      _ = 0 := by rw [this, sub_self]
  have h2 := congrArg J.J h1
  rw [map_add, map_smul, map_smul, J.sq, map_zero] at h2
  have h3 : ((Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2) • v = 0 := by
    calc _ = (Real.cos θ - 1) • ((Real.cos θ - 1) • v + Real.sin θ • J.J v) -
          Real.sin θ • ((Real.cos θ - 1) • J.J v + Real.sin θ • -v) := by module
      _ = 0 := by rw [h1, h2]; simp
  refine (smul_eq_zero.1 h3).resolve_left ?_
  have h4 : (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
    have a1 := Real.sin_sq_add_cos_sq θ
    have a2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul (θ / 2)
      rw [mul_div_cancel₀ _ (two_ne_zero)] at this
      rw [this, Real.cos_sq']; ring
    have a3 : (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 = 2 - 2 * Real.cos θ := by linear_combination a1
    rw [a3, a2]; ring
  rw [h4]; positivity

variable (J) in
/-- The arc `t ↦ e^{πict}`, `c` not an even integer. -/
def rotArc (c : ℝ) (hc : ∀ k : ℤ, c ≠ 2 * k) : SpArc J where
  path := ⟨fun t => Sp.rot J (Real.pi * c * t), Sp.continuous_rot.comp (by fun_prop)⟩
  zero := by change Sp.rot J (Real.pi * c * ((0 : I) : ℝ)) = 1; rw [Icc.coe_zero, mul_zero, Sp.rot_zero]
  nondeg := by
    refine nondeg_rot fun h => ?_
    rw [Icc.coe_one, mul_one] at h
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h
    refine hc k ?_
    have := Real.pi_pos.ne'
    field_simp at hk; linarith

theorem cayleyS_rot {θ : ℝ} (h : Real.sin (θ / 2) ≠ 0) :
    cayleyS J (Sp.rot J θ : F →L[ℝ] F) = (-(Real.cos (θ / 2) / Real.sin (θ / 2))) • 1 := by
  refine cayleyS_eq (nondeg_rot h).isUnit fun v => ?_
  change (-(Real.cos (θ / 2) / Real.sin (θ / 2))) • ((Real.cos θ • v + Real.sin θ • J.J v) - v) =
    -J.J ((Real.cos θ • v + Real.sin θ • J.J v) + v)
  have a2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_two_mul (θ / 2)
    rw [mul_div_cancel₀ _ (two_ne_zero)] at this
    rw [this, Real.cos_sq']; ring
  have a3 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have := Real.sin_two_mul (θ / 2)
    rwa [mul_div_cancel₀ _ (two_ne_zero)] at this
  have a4 := Real.sin_sq_add_cos_sq (θ / 2)
  rw [map_add, map_add, map_smul, map_smul, J.sq, a2, a3]
  match_scalars
  · field_simp; ring
  · field_simp; linear_combination (-2 : ℝ) * a4

/-- **The index of `e^{πict}`**: `n (2 ⌊c/2⌋ + 1)`. -/
theorem cz_rotArc (c : ℝ) (hc : ∀ k : ℤ, c ≠ 2 * k) : cz (rotArc J c hc) = J.cdim * (2 * ⌊c / 2⌋ + 1) := by
  refine cz_eq_iff.2 ?_
  have hp := Real.pi_pos
  have e1 : (fun t => rho ((rotArc J c hc).path t)) = fun t : I => ((J.cdim * (c * t / 2) : ℝ) : S¹) :=
    funext fun t => by
      change rho (Sp.rot J (Real.pi * c * t)) = _
      rw [← rho_rot]; congr 2; ring
  have hs : Real.sin (Real.pi * c / 2) ≠ 0 := fun h => by
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h
    refine hc k ?_
    have := hp.ne'
    field_simp at hk; linarith
  have e2 : cayleyS J ((rotArc J c hc).path 1 : F →L[ℝ] F) =
      (-(Real.cos (Real.pi * c / 2) / Real.sin (Real.pi * c / 2))) • 1 := by
    change cayleyS J (Sp.rot J (Real.pi * c * ((1 : I) : ℝ)) : F →L[ℝ] F) = _
    rw [Icc.coe_one, mul_one, cayleyS_rot hs]
  set m := ⌊c / 2⌋ with hm
  have hm1 : (m : ℝ) ≤ c / 2 := Int.floor_le _
  have hm1' : (m : ℝ) < c / 2 := lt_of_le_of_ne hm1 fun h => hc m (by linarith)
  have hm2 : c / 2 < m + 1 := Int.lt_floor_add_one _
  have e3 : Real.arctan (-(Real.cos (Real.pi * c / 2) / Real.sin (Real.pi * c / 2))) =
      Real.pi * c / 2 - Real.pi / 2 - m * Real.pi := by
    have h1 : -(Real.cos (Real.pi * c / 2) / Real.sin (Real.pi * c / 2)) =
        Real.tan (Real.pi * c / 2 - Real.pi / 2 - m * Real.pi) := by
      rw [Real.tan_sub_int_mul_pi, Real.tan_eq_sin_div_cos, Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two, neg_div]
    rw [h1, Real.arctan_tan]
    · nlinarith
    · nlinarith
  rw [czReal, e1, e2, circleVar_coe (by fun_prop), theta_smul_one J, e3, Icc.coe_one, Icc.coe_zero]
  push_cast
  field_simp; ring

theorem one_ne_two_mul_int (k : ℤ) : (1 : ℝ) ≠ 2 * k := fun h => by
  have h1 : (1 : ℤ) = 2 * k := by exact_mod_cast h
  omega

/-- **Theorem 18.23 (4)**: the arc `t ↦ e^{πit} Id` has index `n`; for `n = 1` this is `1`. -/
theorem cz_halfTurn : cz (rotArc J 1 one_ne_two_mul_int) = J.cdim := by
  rw [cz_rotArc]
  have : ⌊(1 / 2 : ℝ)⌋ = 0 := by norm_num
  rw [this]; ring

/-! ### Direct sums -/

section Sum

variable {F₁ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {J₁ : ComplexStr F₁} {J₂ : ComplexStr F₂} (e : Splitting J₁ J₂ J)

theorem Nondeg.sum {A : Sp J₁} {B : Sp J₂} (hA : Nondeg A) (hB : Nondeg B) : Nondeg (e.sum (A, B)) := fun w hw => by
  have h1 := congrArg e.p₁ hw
  have h2 := congrArg e.p₂ hw
  rw [e.coe_sum, e.p₁_sumL] at h1
  rw [e.coe_sum, e.p₂_sumL] at h2
  rw [← e.i_p w, hA _ h1, hB _ h2, map_zero, map_zero, add_zero]

/-- The direct sum of arcs. -/
def sumArc (Φ : SpArc J₁) (Ψ : SpArc J₂) : SpArc J where
  path := ⟨fun t => e.sum (Φ.path t, Ψ.path t), e.continuous_sum.comp (Φ.path.continuous.prodMk Ψ.path.continuous)⟩
  zero := by
    change e.sum (Φ.path 0, Ψ.path 0) = 1
    rw [Φ.zero, Ψ.zero]; exact map_one e.sum
  nondeg := Φ.nondeg.sum e Ψ.nondeg

theorem cayleyS_sum {A : Sp J₁} {B : Sp J₂} (hA : Nondeg A) (hB : Nondeg B) :
    cayleyS J (e.sum (A, B) : F →L[ℝ] F) =
      e.sumL (cayleyS J₁ (A : F₁ →L[ℝ] F₁)) (cayleyS J₂ (B : F₂ →L[ℝ] F₂)) := by
  refine cayleyS_eq (hA.sum e hB).isUnit fun w => ?_
  obtain ⟨u, v, rfl⟩ := e.span w
  have h1 : (e.sum (A, B) : F →L[ℝ] F) (e.i₁ u + e.i₂ v) = e.i₁ ((A : F₁ →L[ℝ] F₁) u) + e.i₂ ((B : F₂ →L[ℝ] F₂) v) := by
    rw [e.coe_sum, map_add, e.sumL_i₁, e.sumL_i₂]
  have h2 : e.i₁ ((A : F₁ →L[ℝ] F₁) u) + e.i₂ ((B : F₂ →L[ℝ] F₂) v) - (e.i₁ u + e.i₂ v) =
      e.i₁ ((A : F₁ →L[ℝ] F₁) u - u) + e.i₂ ((B : F₂ →L[ℝ] F₂) v - v) := by rw [map_sub, map_sub]; abel
  have h3 : e.i₁ ((A : F₁ →L[ℝ] F₁) u) + e.i₂ ((B : F₂ →L[ℝ] F₂) v) + (e.i₁ u + e.i₂ v) =
      e.i₁ ((A : F₁ →L[ℝ] F₁) u + u) + e.i₂ ((B : F₂ →L[ℝ] F₂) v + v) := by rw [map_add, map_add]; abel
  rw [h1, h2, h3, map_add, e.sumL_i₁, e.sumL_i₂, cayleyS_apply hA.isUnit, cayleyS_apply hB.isUnit, map_neg, map_neg,
    e.complex₁, e.complex₂, map_add J.J, neg_add]

theorem theta_sumL {S₁ : F₁ →L[ℝ] F₁} {S₂ : F₂ →L[ℝ] F₂} (h₁ : ∀ u v, ⟪S₁ u, v⟫ = ⟪u, S₁ v⟫)
    (h₂ : ∀ u v, ⟪S₂ u, v⟫ = ⟪u, S₂ v⟫) : theta (e.sumL S₁ S₂) = theta S₁ + theta S₂ := by
  rw [theta, theta, theta, ← circleVar_add (continuous_theta_path h₁) (continuous_theta_path h₂)]
  congr 1; funext s
  have h : (s : ℝ) • e.sumL S₁ S₂ = e.sumL ((s : ℝ) • S₁) ((s : ℝ) • S₂) := ContinuousLinearMap.ext fun w => by
    change (s : ℝ) • (e.i₁ (S₁ (e.p₁ w)) + e.i₂ (S₂ (e.p₂ w))) =
      e.i₁ ((s : ℝ) • S₁ (e.p₁ w)) + e.i₂ ((s : ℝ) • S₂ (e.p₂ w))
    rw [map_smul, map_smul, smul_add]
  rw [h, symG_sumL, angle_mul (symG_smul_ne_zero h₁ _) (symG_smul_ne_zero h₂ _)]

/-- **Theorem 18.23 (5)**: `μ_CZ(Φ ⊕ Ψ) = μ_CZ(Φ) + μ_CZ(Ψ)`. -/
theorem cz_sum (Φ : SpArc J₁) (Ψ : SpArc J₂) : cz (sumArc e Φ Ψ) = cz Φ + cz Ψ := by
  refine cz_eq_iff.2 ?_
  have e1 : (fun t => rho ((sumArc e Φ Ψ).path t)) = fun t => rho (Φ.path t) + rho (Ψ.path t) :=
    funext fun t => rho_sum e _
  have e2 : cayleyS J ((sumArc e Φ Ψ).path 1 : F →L[ℝ] F) =
      e.sumL (cayleyS J₁ (Φ.path 1 : F₁ →L[ℝ] F₁)) (cayleyS J₂ (Ψ.path 1 : F₂ →L[ℝ] F₂)) :=
    cayleyS_sum e Φ.nondeg Ψ.nondeg
  push_cast
  rw [coe_cz, coe_cz, czReal, e1, e2, circleVar_add (continuous_rho_arc Φ) (continuous_rho_arc Ψ),
    theta_sumL e (cayleyS_symm Φ.nondeg) (cayleyS_symm Ψ.nondeg), czReal, czReal]
  ring

end Sum

end SFT
