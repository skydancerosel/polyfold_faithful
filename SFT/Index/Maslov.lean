import SFT.Index.ComplexDet
import SFT.Index.CirclePaths

/-!
# The Maslov index

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Theorem 18.22.  In the text the sentence before the
theorem and the theorem use the letters `G(n)` and `Σ(n)` in different roles; as we read it `μ_M` is defined on the
loops and `μ_CZ` on the arcs.

## Main definitions

* **`rho : Sp → S¹ = ℝ/ℤ`**, the angle of `det_ℂ U`, where `A = U P` is the polar decomposition.
* **`maslov α ∈ ℤ`** for a loop `α : S¹ → Sp`: the degree of `rho ∘ α`.

## Main results

* `rho_eq_polarU`; `maslov_of_unitary`: for unitary loops the degree of the determinant.
* **`maslov_eq_of_homotopy`**, `maslov_homotopic`: homotopy invariance.
* **`maslov_mul`**, `maslov_inv`, `maslov_one`: a homomorphism for the pointwise product.
* **`maslov_sum`**: additive for direct sums.
* **`maslov_normalization`**: the loop `e^{2πit} ⊕ Id` has index `1`; `maslov_rotLoop`: `e^{2πit} Id` has index `n`.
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

/-! ### The angle of the determinant -/

/-- **The angle of the determinant**, `ρ(A) = arg det_ℂ(A^{ℂ}) / 2π`, `A^{ℂ}` the complex linear part. -/
def rho (A : Sp J) : S¹ := angle (detC J (A : F →L[ℝ] F))

theorem continuous_rho : Continuous (rho : Sp J → S¹) :=
  continuous_angle_comp (continuous_detC.comp continuous_subtype_val) detC_ne_zero

theorem rho_mul_left {U : Sp J} (hU : Sp.IsUnitary U) (B : Sp J) : rho (U * B) = rho U + rho B := by
  rw [rho, Sp.coe_mul, detC_mul_left hU, angle_mul (detC_ne_zero U) (detC_ne_zero B)]; rfl

theorem rho_mul_right (A : Sp J) {U : Sp J} (hU : Sp.IsUnitary U) : rho (A * U) = rho A + rho U := by
  rw [rho, Sp.coe_mul, detC_mul_right _ hU, angle_mul (detC_ne_zero A) (detC_ne_zero U)]; rfl

@[simp] theorem rho_one : rho (1 : Sp J) = 0 := by rw [rho, Sp.coe_one, detC_one, angle_one]

theorem rho_of_psd {P : Sp J} (hP : PSD (P : F →L[ℝ] F)) : rho P = 0 := by
  obtain ⟨r, hr, h⟩ := detC_pos hP
  rw [rho, h, angle_ofReal hr]

/-- **`ρ(A)` is the angle of the determinant of the unitary factor.** -/
theorem rho_eq_polarU (A : Sp J) : rho A = rho (Sp.polarU A) := by
  conv_lhs => rw [← Sp.polarU_mul_polarP A]
  rw [rho_mul_left (Sp.isUnitary_polarU A), rho_of_psd (Sp.psd_polarP A), add_zero]

theorem psd_cay (s : I) {P : F →L[ℝ] F} (hP : PSD P) : PSD (Sp.cay s P) := by
  set N := Sp.num s P with hN
  set D := Sp.den s P with hD
  have hu : IsUnit D := Sp.isUnit_den s hP
  set E := Ring.inverse D
  have hED : E * D = 1 := Ring.inverse_mul_cancel _ hu
  have hDE : D * E = 1 := Ring.mul_inverse_cancel _ hu
  have h1 : ∀ v, Sp.cay s P (D v) = N v := fun v => by
    have := congrArg (fun L : F →L[ℝ] F => N (L v)) hED
    exact this
  have hsurj : ∀ v, ∃ w, v = D w := fun v => ⟨E v, (congrArg (fun L : F →L[ℝ] F => L v) hDE).symm⟩
  have hNv : ∀ v, N v = (1 + (s : ℝ)) • P v + (1 - (s : ℝ)) • v := fun v => rfl
  have hDv : ∀ v, D v = (1 - (s : ℝ)) • P v + (1 + (s : ℝ)) • v := fun v => rfl
  have h2 : ∀ u v, ⟪N u, D v⟫ = (1 + (s : ℝ)) * (1 - (s : ℝ)) * (⟪P u, P v⟫ + ⟪u, v⟫) +
      ((1 + (s : ℝ)) ^ 2 + (1 - (s : ℝ)) ^ 2) * ⟪P u, v⟫ := fun u v => by
    rw [hNv, hDv]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [← hP.symm u v]; ring
  refine ⟨fun u v => ?_, fun v => ?_⟩
  · obtain ⟨u, rfl⟩ := hsurj u
    obtain ⟨v, rfl⟩ := hsurj v
    rw [h1, h1, real_inner_comm (N v), h2, h2, real_inner_comm (P u) (P v), real_inner_comm u v, hP.symm v u,
      real_inner_comm (P u) v]
  · obtain ⟨v, rfl⟩ := hsurj v
    rw [h1, h2]
    have a1 := s.2.1
    have a2 := s.2.2
    have a3 := hP.nonneg v
    have a4 := real_inner_self_nonneg (x := P v)
    have a5 := real_inner_self_nonneg (x := v)
    have a6 : 0 ≤ 1 - (s : ℝ) := by linarith
    positivity

/-- `ρ` is constant along the retraction. -/
theorem rho_retr (s : I) (A : Sp J) : rho (Sp.retr s A) = rho A := by
  rw [Sp.retr, rho_mul_left (Sp.isUnitary_polarU A), rho_of_psd (P := ⟨_, Sp.cay_mem s (Sp.polarP A) (Sp.psd_polarP A)⟩) (psd_cay s (Sp.psd_polarP A)), add_zero,
    ← rho_eq_polarU]

theorem rho_inv (A : Sp J) : rho A⁻¹ = -rho A := by
  have h1 : A⁻¹ = (Sp.polarP A)⁻¹ * (Sp.polarU A)⁻¹ := by rw [← mul_inv_rev, Sp.polarU_mul_polarP]
  have hU := Sp.isUnitary_polarU A
  have h2 : PSD (((Sp.polarP A)⁻¹ : Sp J) : F →L[ℝ] F) := by
    have hP := Sp.psd_polarP A
    refine ⟨fun u v => ?_, fun v => ?_⟩
    · conv_lhs => rw [← Sp.apply_inv_self (Sp.polarP A) v]
      rw [← hP.symm, Sp.apply_inv_self]
    · conv => rhs; rw [← Sp.apply_inv_self (Sp.polarP A) v]
      rw [Sp.inv_apply_self, ← hP.symm]; exact hP.nonneg _
  have h3 : rho (Sp.polarU A)⁻¹ = -rho (Sp.polarU A) := by
    have := rho_mul_left hU.inv (Sp.polarU A)
    rw [inv_mul_cancel, rho_one] at this
    exact eq_neg_of_add_eq_zero_left this.symm
  rw [h1, rho_mul_right _ hU.inv, rho_of_psd h2, zero_add, h3, ← rho_eq_polarU]

theorem rho_conj_unitary {U : Sp J} (hU : Sp.IsUnitary U) (A : Sp J) : rho (U * A * U⁻¹) = rho A := by
  rw [mul_assoc, rho_mul_left hU, rho_mul_right _ hU.inv, rho_inv]; abel

/-- `det_ℂ e^{iθ} = e^{inθ}`. -/
theorem detC_rot (θ : ℝ) : detC J (Sp.rot J θ : F →L[ℝ] F) = Complex.exp (θ * Complex.I) ^ J.cdim := by
  have h : cxPart J (Sp.rot J θ : F →L[ℝ] F) = Complex.exp (θ * Complex.I) • (1 : J.Cx →ₗ[ℂ] J.Cx) :=
    ComplexStr.cx_ext fun v => by
      rw [cxPart_apply, clPart_of_commute (Sp.isUnitary_rot θ), LinearMap.smul_apply, Module.End.one_apply,
        ComplexStr.cx_smul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; rfl
  rw [detC, h, LinearMap.det_smul, map_one, mul_one]; rfl

theorem angle_pow {z : ℂ} (hz : z ≠ 0) (n : ℕ) : angle (z ^ n) = n • angle z := by
  induction n with
  | zero => simp [angle_one]
  | succ n ih => rw [pow_succ, angle_mul (pow_ne_zero n hz) hz, ih, succ_nsmul]

/-- `ρ(e^{2πiθ}) = n θ`. -/
theorem rho_rot (θ : ℝ) : rho (Sp.rot J (2 * Real.pi * θ)) = ((J.cdim * θ : ℝ) : S¹) := by
  rw [rho, detC_rot, angle_pow (Complex.exp_ne_zero _), angle_exp, ← AddCircle.coe_nsmul, nsmul_eq_mul]

section Sum

variable {F₁ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {J₁ : ComplexStr F₁} {J₂ : ComplexStr F₂} (e : Splitting J₁ J₂ J)

theorem rho_sum (A : Sp J₁ × Sp J₂) : rho (e.sum A) = rho A.1 + rho A.2 := by
  rw [rho, e.coe_sum, detC_sumL, angle_mul (detC_ne_zero A.1) (detC_ne_zero A.2)]; rfl

end Sum

/-! ### The deviation from additivity -/

/-- `ρ(A_s B_s) - ρ(A) - ρ(B)`. -/
theorem continuous_deviation {X : Type*} [TopologicalSpace X] {a b : X → Sp J} (ha : Continuous a) (hb : Continuous b) :
    Continuous fun x : I × X => rho (Sp.retr x.1 (a x.2) * Sp.retr x.1 (b x.2)) - rho (a x.2) - rho (b x.2) := by
  have h1 : Continuous fun x : I × X => Sp.retr x.1 (a x.2) :=
    Sp.continuous_retr.comp (continuous_fst.prodMk (ha.comp continuous_snd))
  have h2 : Continuous fun x : I × X => Sp.retr x.1 (b x.2) :=
    Sp.continuous_retr.comp (continuous_fst.prodMk (hb.comp continuous_snd))
  exact ((continuous_rho.comp (h1.mul h2)).sub (continuous_rho.comp (ha.comp continuous_snd))).sub
    (continuous_rho.comp (hb.comp continuous_snd))

theorem deviation_left (s : I) {A : Sp J} (hA : Sp.IsUnitary A) (B : Sp J) :
    rho (Sp.retr s A * Sp.retr s B) - rho A - rho B = 0 := by
  rw [Sp.retr_of_isUnitary s hA, rho_mul_left hA, rho_retr]; abel

theorem deviation_right (s : I) (A : Sp J) {B : Sp J} (hB : Sp.IsUnitary B) :
    rho (Sp.retr s A * Sp.retr s B) - rho A - rho B = 0 := by
  rw [Sp.retr_of_isUnitary s hB, rho_mul_right _ hB, rho_retr]; abel

theorem deviation_zero (A B : Sp J) : rho (Sp.retr 0 A * Sp.retr 0 B) - rho A - rho B = 0 := by
  rw [Sp.retr_zero, Sp.retr_zero, rho_mul_left (Sp.isUnitary_polarU A), ← rho_eq_polarU, ← rho_eq_polarU]; abel

/-- **Additivity of the variation of `ρ`** for paths, if at each end point one factor is unitary. -/
theorem circleVar_rho_mul {a b : I → Sp J} (ha : Continuous a) (hb : Continuous b)
    (h0 : Sp.IsUnitary (a 0) ∨ Sp.IsUnitary (b 0)) (h1 : Sp.IsUnitary (a 1) ∨ Sp.IsUnitary (b 1)) :
    circleVar (fun t => rho (a t * b t)) = circleVar (fun t => rho (a t)) + circleVar fun t => rho (b t) := by
  have hra : Continuous fun t => rho (a t) := continuous_rho.comp ha
  have hrb : Continuous fun t => rho (b t) := continuous_rho.comp hb
  have hab : Continuous fun t => rho (a t * b t) := continuous_rho.comp (ha.mul hb)
  have e : ∀ {A B : Sp J}, (Sp.IsUnitary A ∨ Sp.IsUnitary B) → ∀ s : I,
      rho (Sp.retr s A * Sp.retr s B) - rho A - rho B = 0 := fun {A B} h s => by
    rcases h with h | h
    · exact deviation_left s h B
    · exact deviation_right s A h
  have h2 := circleVar_eq_of_homotopy (continuous_deviation ha hb)
    (fun s s' => (e h0 s).trans (e h0 s').symm) (fun s s' => (e h1 s).trans (e h1 s').symm) 1 0
  have h3 : (fun t => rho (Sp.retr 0 (a t) * Sp.retr 0 (b t)) - rho (a t) - rho (b t)) = fun _ => (0 : S¹) :=
    funext fun t => deviation_zero _ _
  change circleVar (fun t => rho (Sp.retr 1 (a t) * Sp.retr 1 (b t)) - rho (a t) - rho (b t)) =
    circleVar (fun t => rho (Sp.retr 0 (a t) * Sp.retr 0 (b t)) - rho (a t) - rho (b t)) at h2
  rw [h3, circleVar_const] at h2
  simp only [Sp.retr_one] at h2
  have hs : Continuous fun t => rho (a t * b t) - rho (a t) := hab.sub hra
  rw [circleVar_sub hs hrb, circleVar_sub hab hra] at h2
  linarith

/-! ### The Maslov index -/

/-- **The Maslov index** of a loop of symplectic maps. -/
def maslov (α : C(S¹, Sp J)) : ℤ := circleDegree fun t => rho (α t)

theorem hasDegree_maslov (α : C(S¹, Sp J)) : HasDegree (fun t => rho (α t)) (maslov α) :=
  (hasDegree_iff_circleDegree_eq (continuous_rho.comp α.continuous)).2 rfl

theorem circleVar_maslov (α : C(S¹, Sp J)) : circleVar (fun t : I => rho (α ((t : ℝ) : S¹))) = maslov α :=
  (hasDegree_maslov α).circleVar_eq

/-- For a loop of unitary maps the Maslov index is the degree of the determinant `U(n) → S¹`. -/
theorem maslov_of_unitary (α : C(S¹, Sp J)) (_h : ∀ t, Sp.IsUnitary (α t)) :
    maslov α = circleDegree fun t => angle (LinearMap.det (cxPart J (α t : F →L[ℝ] F))) := rfl

/-- **Homotopy invariance.** -/
theorem maslov_eq_of_homotopy {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {H : X × S¹ → Sp J}
    (hH : Continuous H) (x y : X) :
    maslov ⟨fun t => H (x, t), by fun_prop⟩ = maslov ⟨fun t => H (y, t), by fun_prop⟩ := by
  have h1 := HasDegree.of_preconnected (f := fun p : X × S¹ => rho (H p)) (continuous_rho.comp hH) (x := x) (y := y)
    (hasDegree_maslov ⟨fun t => H (x, t), by fun_prop⟩)
  exact h1.circleDegree_eq.symm

theorem maslov_homotopic {α β : C(S¹, Sp J)} (h : α.Homotopic β) : maslov α = maslov β := by
  obtain ⟨H⟩ := h
  have h1 := maslov_eq_of_homotopy (X := I) (H := fun p => H p) H.continuous 0 1
  convert h1 using 2
  · ext t; simp
  · ext t; simp

/-- **`μ_M(α β) = μ_M(α) + μ_M(β)`** for the pointwise product. -/
theorem maslov_mul (α β : C(S¹, Sp J)) : maslov (α * β) = maslov α + maslov β := by
  have hc := continuous_deviation α.continuous β.continuous
  have h0 : HasDegree (fun t => rho (Sp.retr 0 (α t) * Sp.retr 0 (β t)) - rho (α t) - rho (β t)) 0 := by
    simp only [deviation_zero]
    simpa using hasDegree_zsmul_add 0 0
  have h1 := HasDegree.of_preconnected (f := fun p : I × S¹ =>
    rho (Sp.retr p.1 (α p.2) * Sp.retr p.1 (β p.2)) - rho (α p.2) - rho (β p.2)) hc (x := 0) (y := 1) h0
  simp only [Sp.retr_one] at h1
  have h2 := (h1.add (hasDegree_maslov β)).add (hasDegree_maslov α)
  have h3 : (fun t => rho (α t * β t) - rho (α t) - rho (β t) + rho (β t) + rho (α t)) =
      fun t => rho ((α * β) t) := funext fun t => by
    rw [ContinuousMap.mul_apply]; abel
  rw [h3] at h2
  have h4 := h2.circleDegree_eq
  rw [maslov, h4]; ring

@[simp] theorem maslov_one : maslov (1 : C(S¹, Sp J)) = 0 := by
  have h := maslov_mul (1 : C(S¹, Sp J)) 1
  rw [mul_one] at h; omega

theorem maslov_inv (α : C(S¹, Sp J)) : maslov α⁻¹ = -maslov α := by
  have h := maslov_mul α⁻¹ α
  rw [inv_mul_cancel, maslov_one] at h; omega

theorem maslov_const (A : Sp J) : maslov (ContinuousMap.const S¹ A) = 0 := by
  have h : HasDegree (fun _ : S¹ => rho A) 0 := by simpa using hasDegree_zsmul_add 0 (rho A)
  exact h.circleDegree_eq

/-- The loop `t ↦ e^{2πit}`. -/
def rotLoop (J : ComplexStr F) : C(S¹, Sp J) where
  toFun := Function.Periodic.lift (f := fun t : ℝ => Sp.rot J (2 * Real.pi * t)) (c := 1) fun t => Subtype.ext <| by
    rw [Sp.coe_rot, Sp.coe_rot, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]
  continuous_toFun := continuous_of_comp_coeCircle <| by
    change Continuous fun t : ℝ => Sp.rot J (2 * Real.pi * t)
    exact Sp.continuous_rot.comp (by fun_prop)

theorem rotLoop_coe (t : ℝ) : rotLoop J (t : S¹) = Sp.rot J (2 * Real.pi * t) := rfl

theorem rotLoop_zero : rotLoop J 0 = 1 := by
  have h := rotLoop_coe (J := J) 0
  rw [mul_zero, Sp.rot_zero] at h; exact h

/-- **`t ↦ e^{2πit}` has Maslov index `n`**, `n` the complex dimension. -/
theorem maslov_rotLoop : maslov (rotLoop J) = J.cdim := by
  refine HasDegree.circleDegree_eq ⟨fun t => J.cdim * t, by fun_prop, fun t => ?_, fun t => by push_cast; ring⟩
  change _ = rho (rotLoop J (t : S¹))
  rw [rotLoop_coe, rho_rot]

section Sum

variable {F₁ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {J₁ : ComplexStr F₁} {J₂ : ComplexStr F₂} (e : Splitting J₁ J₂ J)

/-- The direct sum of loops. -/
def sumLoop (α : C(S¹, Sp J₁)) (β : C(S¹, Sp J₂)) : C(S¹, Sp J) :=
  ⟨fun t => e.sum (α t, β t), e.continuous_sum.comp (α.continuous.prodMk β.continuous)⟩

/-- **`μ_M(α ⊕ β) = μ_M(α) + μ_M(β)`.** -/
theorem maslov_sum (α : C(S¹, Sp J₁)) (β : C(S¹, Sp J₂)) : maslov (sumLoop e α β) = maslov α + maslov β := by
  have h1 := (hasDegree_maslov α).add (hasDegree_maslov β)
  have h2 : (fun t => rho (α t) + rho (β t)) = fun t => rho (sumLoop e α β t) :=
    funext fun t => (rho_sum e (α t, β t)).symm
  rw [h2] at h1
  exact h1.circleDegree_eq

/-- **Theorem 18.22 (3)**: the loop `t ↦ e^{2πit} Id₂ ⊕ Id` has Maslov index `1`. -/
theorem maslov_normalization (h : J₁.cdim = 1) : maslov (sumLoop e (rotLoop J₁) 1) = 1 := by
  rw [maslov_sum, maslov_rotLoop, maslov_one, h]; norm_num

end Sum

end SFT
