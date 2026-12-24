import SFT.UnitaryFrames
import Mathlib.Topology.Algebra.Group.Basic

/-!
# The linear symplectic group

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Lecture 18.4, before Theorem 18.22: the
symplectic vector space `ℝ²ⁿ = ℝ² ⊕ … ⊕ ℝ²` with `ω = Σ dxᵢ ∧ dyᵢ` and its group `Sp(n)` of linear symplectic
maps.  Here `F` is any finite-dimensional real inner product space with a complex structure `J₀`, skew for the
inner product, and `ω(u, v) = ⟨J₀ u, v⟩`; the space `ℝ²ⁿ` is `stdCS n`.

## Main definitions

* **`Sp J₀`**: the linear symplectic maps of `(F, ω)`; a topological group.
* `Sp.IsUnitary A`: `A` commutes with `J₀` (equivalently, `A` is orthogonal).
* `Splitting J₁ J₂ J`: a decomposition `F₁ ⊕ F₂ ≅ F` as Hermitian spaces, and `Splitting.sum`, the direct sum
  `A₁ ⊕ A₂` of symplectic maps.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module
open scoped RealInnerProductSpace

noncomputable section

namespace SFT

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

namespace ComplexStr

variable (J : ComplexStr F)

theorem J_mul_J : J.J * J.J = -1 := ContinuousLinearMap.ext J.sq

theorem star_J : star J.J = -J.J :=
  ContinuousLinearMap.ext fun u => ext_inner_right ℝ fun v => by
    change ⟪ContinuousLinearMap.adjoint J.J u, v⟫ = ⟪-(J.J u), v⟫
    rw [ContinuousLinearMap.adjoint_inner_left, inner_neg_left, J.skew, neg_neg]

end ComplexStr

theorem clm_mul_eq_one_comm {A B : F →L[ℝ] F} (h : A * B = 1) : B * A = 1 := by
  have h1 : A.toLinearMap * B.toLinearMap = 1 := congrArg ContinuousLinearMap.toLinearMap h
  exact ContinuousLinearMap.coe_injective (mul_eq_one_comm.1 h1)

/-- **The linear symplectic group** of `(F, ω)`, `ω(u, v) = ⟨J₀ u, v⟩`: the maps with `A* J₀ A = J₀`. -/
def Sp (J : ComplexStr F) : Submonoid (F →L[ℝ] F) where
  carrier := {A | star A * J.J * A = J.J}
  one_mem' := by simp
  mul_mem' {A B} hA hB := by
    simp only [mem_ofPred_eq] at *
    rw [star_mul]
    calc star B * star A * J.J * (A * B) = star B * (star A * J.J * A) * B := by noncomm_ring
      _ = J.J := by rw [hA, hB]

variable {J : ComplexStr F}

theorem mem_Sp {A : F →L[ℝ] F} : A ∈ Sp J ↔ star A * J.J * A = J.J := Iff.rfl

/-- `A` is symplectic iff `ω(A u, A v) = ω(u, v)`. -/
theorem mem_Sp_iff {A : F →L[ℝ] F} : A ∈ Sp J ↔ ∀ u v, ⟪J.J (A u), A v⟫ = ⟪J.J u, v⟫ := by
  have key : ∀ u v, ⟪(star A * J.J * A) u, v⟫ = ⟪J.J (A u), A v⟫ := fun u v =>
    ContinuousLinearMap.adjoint_inner_left A v (J.J (A u))
  refine ⟨fun h u v => ?_, fun h => ContinuousLinearMap.ext fun u => ext_inner_right ℝ fun v => ?_⟩
  · rw [← key, mem_Sp.1 h]
  · rw [key, h]

namespace Sp

theorem left_inv_aux {A : F →L[ℝ] F} (h : A ∈ Sp J) : (-(J.J * star A * J.J)) * A = 1 := by
  calc (-(J.J * star A * J.J)) * A = -(J.J * (star A * J.J * A)) := by noncomm_ring
    _ = 1 := by rw [mem_Sp.1 h, J.J_mul_J, neg_neg]

theorem right_inv_aux {A : F →L[ℝ] F} (h : A ∈ Sp J) : A * (-(J.J * star A * J.J)) = 1 :=
  clm_mul_eq_one_comm (left_inv_aux h)

/-- `A J₀ A* = J₀`. -/
theorem mul_J_star {A : F →L[ℝ] F} (h : A ∈ Sp J) : A * J.J * star A = J.J := by
  calc A * J.J * star A = -(A * J.J * star A * (J.J * J.J)) := by rw [J.J_mul_J]; noncomm_ring
    _ = (A * (-(J.J * star A * J.J))) * J.J := by noncomm_ring
    _ = J.J := by rw [right_inv_aux h, one_mul]

theorem star_mem {A : F →L[ℝ] F} (h : A ∈ Sp J) : star A ∈ Sp J := by
  rw [mem_Sp, star_star]; exact mul_J_star h

theorem J_mem : J.J ∈ Sp J := by
  rw [mem_Sp, J.star_J]
  calc -J.J * J.J * J.J = -(J.J * J.J) * J.J := by noncomm_ring
    _ = J.J := by rw [J.J_mul_J]; simp

theorem neg_mem {A : F →L[ℝ] F} (h : A ∈ Sp J) : -A ∈ Sp J := by
  rw [mem_Sp, star_neg]
  calc -star A * J.J * -A = star A * J.J * A := by noncomm_ring
    _ = J.J := mem_Sp.1 h

theorem inv_mem {A : F →L[ℝ] F} (h : A ∈ Sp J) : -(J.J * star A * J.J) ∈ Sp J :=
  neg_mem (mul_mem (mul_mem J_mem (star_mem h)) J_mem)

instance : Inv (Sp J) := ⟨fun A => ⟨-(J.J * star (A : F →L[ℝ] F) * J.J), inv_mem A.2⟩⟩

/-- `A⁻¹ = -J₀ A* J₀`. -/
theorem coe_inv (A : Sp J) : ((A⁻¹ : Sp J) : F →L[ℝ] F) = -(J.J * star (A : F →L[ℝ] F) * J.J) := rfl

instance : Group (Sp J) :=
  { (inferInstance : Monoid (Sp J)), (inferInstance : Inv (Sp J)) with
    inv_mul_cancel := fun A => Subtype.ext (left_inv_aux A.2) }

@[simp] theorem coe_mul (A B : Sp J) : ((A * B : Sp J) : F →L[ℝ] F) = (A : F →L[ℝ] F) * B := rfl
@[simp] theorem coe_one : ((1 : Sp J) : F →L[ℝ] F) = 1 := rfl

theorem inv_apply_self (A : Sp J) (v : F) : ((A⁻¹ : Sp J) : F →L[ℝ] F) ((A : F →L[ℝ] F) v) = v :=
  congrArg (fun B : Sp J => (B : F →L[ℝ] F) v) (inv_mul_cancel A)

theorem apply_inv_self (A : Sp J) (v : F) : (A : F →L[ℝ] F) (((A⁻¹ : Sp J) : F →L[ℝ] F) v) = v :=
  congrArg (fun B : Sp J => (B : F →L[ℝ] F) v) (mul_inv_cancel A)

/-- **`Sp` is a topological group**, with the topology of the space of linear maps. -/
instance : IsTopologicalGroup (Sp J) where
  continuous_mul := continuous_mul
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_const.mul continuous_subtype_val.star).mul continuous_const).neg

instance : Neg (Sp J) := ⟨fun A => ⟨-(A : F →L[ℝ] F), neg_mem A.2⟩⟩

@[simp] theorem coe_neg (A : Sp J) : ((-A : Sp J) : F →L[ℝ] F) = -(A : F →L[ℝ] F) := rfl

theorem det_ne_zero (A : Sp J) : LinearMap.det (A : F →L[ℝ] F).toLinearMap ≠ 0 := fun h => by
  have h1 : (A : F →L[ℝ] F).toLinearMap * ((A⁻¹ : Sp J) : F →L[ℝ] F).toLinearMap = 1 :=
    congrArg (fun B : Sp J => (B : F →L[ℝ] F).toLinearMap) (mul_inv_cancel A)
  have h2 := congrArg LinearMap.det h1
  rw [map_mul, h, zero_mul, map_one] at h2
  exact zero_ne_one h2

/-! ### Unitary maps -/

/-- `A` is unitary: it commutes with `J₀`. -/
def IsUnitary (A : Sp J) : Prop := Commute (A : F →L[ℝ] F) J.J

theorem isUnitary_iff_star (A : Sp J) : IsUnitary A ↔ star (A : F →L[ℝ] F) * (A : F →L[ℝ] F) = 1 := by
  constructor
  · intro h
    have h1 := mem_Sp.1 A.2
    rw [mul_assoc, ← h.eq, ← mul_assoc] at h1
    calc star (A : F →L[ℝ] F) * (A : F →L[ℝ] F)
        = -(star (A : F →L[ℝ] F) * (A : F →L[ℝ] F) * J.J * J.J) := by
          rw [mul_assoc _ J.J J.J, J.J_mul_J]; noncomm_ring
      _ = 1 := by rw [h1, J.J_mul_J, neg_neg]
  · intro h
    have h1 := mem_Sp.1 A.2
    have h2 := clm_mul_eq_one_comm h
    change (A : F →L[ℝ] F) * J.J = J.J * A
    calc (A : F →L[ℝ] F) * J.J = (A : F →L[ℝ] F) * (star (A : F →L[ℝ] F) * J.J * A) := by rw [h1]
      _ = ((A : F →L[ℝ] F) * star (A : F →L[ℝ] F)) * J.J * A := by noncomm_ring
      _ = J.J * A := by rw [h2, one_mul]

/-- `A` is unitary iff it is an isometry. -/
theorem isUnitary_iff_inner (A : Sp J) :
    IsUnitary A ↔ ∀ u v, ⟪(A : F →L[ℝ] F) u, (A : F →L[ℝ] F) v⟫ = ⟪u, v⟫ := by
  rw [isUnitary_iff_star]
  have key : ∀ u v, ⟪(star (A : F →L[ℝ] F) * (A : F →L[ℝ] F)) u, v⟫ = ⟪(A : F →L[ℝ] F) u, (A : F →L[ℝ] F) v⟫ :=
    fun u v => ContinuousLinearMap.adjoint_inner_left (A : F →L[ℝ] F) v _
  refine ⟨fun h u v => by rw [← key, h]; rfl,
    fun h => ContinuousLinearMap.ext fun u => ext_inner_right ℝ fun v => ?_⟩
  rw [key, h]; rfl

/-- An isometry which commutes with `J₀` is symplectic. -/
def ofUnitary (U : F →L[ℝ] F) (h1 : ∀ v, U (J.J v) = J.J (U v)) (h2 : ∀ u v, ⟪U u, U v⟫ = ⟪u, v⟫) : Sp J :=
  ⟨U, mem_Sp_iff.2 fun u v => by rw [← h1, h2]⟩

theorem isUnitary_ofUnitary {U : F →L[ℝ] F} (h1 : ∀ v, U (J.J v) = J.J (U v)) (h2 : ∀ u v, ⟪U u, U v⟫ = ⟪u, v⟫) :
    IsUnitary (ofUnitary U h1 h2) := ContinuousLinearMap.ext h1

theorem IsUnitary.mul {A B : Sp J} (hA : IsUnitary A) (hB : IsUnitary B) : IsUnitary (A * B) :=
  Commute.mul_left hA hB

theorem IsUnitary.inv {A : Sp J} (hA : IsUnitary A) : IsUnitary A⁻¹ := by
  have h1 : (A⁻¹ : Sp J) * A = 1 := inv_mul_cancel A
  let JS : Sp J := ⟨J.J, J_mem⟩
  have h2 : Commute A JS := Subtype.ext hA
  exact congrArg Subtype.val h2.inv_left.eq

theorem isUnitary_one : IsUnitary (1 : Sp J) := Commute.one_left _

/-- The multiplication by `e^{iθ}`. -/
def rot (J : ComplexStr F) (θ : ℝ) : Sp J :=
  ⟨Real.cos θ • (1 : F →L[ℝ] F) + Real.sin θ • J.J, by
    rw [mem_Sp, star_add, star_smul, star_smul, star_one, J.star_J]
    simp only [star_trivial]
    have h := J.J_mul_J
    have h2 := Real.cos_sq_add_sin_sq θ
    calc (Real.cos θ • (1 : F →L[ℝ] F) + Real.sin θ • -J.J) * J.J * (Real.cos θ • (1 : F →L[ℝ] F) + Real.sin θ • J.J)
        = (Real.cos θ ^ 2) • J.J - (Real.sin θ ^ 2) • (J.J * J.J * J.J) := by
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_neg, neg_mul]
          module
      _ = (Real.cos θ ^ 2 + Real.sin θ ^ 2) • J.J := by rw [h]; simp only [neg_mul, one_mul]; module
      _ = J.J := by rw [h2, one_smul]⟩

theorem coe_rot (θ : ℝ) : (rot J θ : F →L[ℝ] F) = Real.cos θ • (1 : F →L[ℝ] F) + Real.sin θ • J.J := rfl

theorem continuous_rot : Continuous (rot J) := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

theorem rot_zero : rot J 0 = 1 := Subtype.ext <| by rw [coe_rot]; simp

theorem rot_pi : rot J Real.pi = -1 := Subtype.ext <| by rw [coe_rot]; simp

theorem rot_two_pi : rot J (2 * Real.pi) = 1 := Subtype.ext <| by rw [coe_rot]; simp

theorem isUnitary_rot (θ : ℝ) : IsUnitary (rot J θ) :=
  ((Commute.one_left _).smul_left _).add_left ((Commute.refl _).smul_left _)

end Sp

/-! ### Direct sums -/

variable {F₁ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂]

/-- **An orthogonal decomposition `F₁ ⊕ F₂ ≅ F`** into complex subspaces, given by the two inclusions. -/
structure Splitting (J₁ : ComplexStr F₁) (J₂ : ComplexStr F₂) (J : ComplexStr F) where
  /-- the inclusion of `F₁` -/
  i₁ : F₁ →L[ℝ] F
  /-- the inclusion of `F₂` -/
  i₂ : F₂ →L[ℝ] F
  isom₁ : ∀ u v, ⟪i₁ u, i₁ v⟫ = ⟪u, v⟫
  isom₂ : ∀ u v, ⟪i₂ u, i₂ v⟫ = ⟪u, v⟫
  orth : ∀ u v, ⟪i₁ u, i₂ v⟫ = 0
  span : ∀ w, ∃ u v, w = i₁ u + i₂ v
  complex₁ : ∀ v, i₁ (J₁.J v) = J.J (i₁ v)
  complex₂ : ∀ v, i₂ (J₂.J v) = J.J (i₂ v)

namespace Splitting

variable {J₁ : ComplexStr F₁} {J₂ : ComplexStr F₂} (e : Splitting J₁ J₂ J)

/-- The projection to `F₁`. -/
def p₁ : F →L[ℝ] F₁ := ContinuousLinearMap.adjoint e.i₁
/-- The projection to `F₂`. -/
def p₂ : F →L[ℝ] F₂ := ContinuousLinearMap.adjoint e.i₂

@[simp] theorem p₁_i₁ (v : F₁) : e.p₁ (e.i₁ v) = v := ext_inner_right ℝ fun w => by
  rw [p₁, ContinuousLinearMap.adjoint_inner_left, e.isom₁]
@[simp] theorem p₂_i₂ (v : F₂) : e.p₂ (e.i₂ v) = v := ext_inner_right ℝ fun w => by
  rw [p₂, ContinuousLinearMap.adjoint_inner_left, e.isom₂]
@[simp] theorem p₁_i₂ (v : F₂) : e.p₁ (e.i₂ v) = 0 := ext_inner_right ℝ fun w => by
  rw [p₁, ContinuousLinearMap.adjoint_inner_left, real_inner_comm, e.orth, inner_zero_left]
@[simp] theorem p₂_i₁ (v : F₁) : e.p₂ (e.i₁ v) = 0 := ext_inner_right ℝ fun w => by
  rw [p₂, ContinuousLinearMap.adjoint_inner_left, e.orth, inner_zero_left]

theorem i_p (w : F) : e.i₁ (e.p₁ w) + e.i₂ (e.p₂ w) = w := by
  obtain ⟨u, v, rfl⟩ := e.span w
  simp

theorem p₁_J (w : F) : e.p₁ (J.J w) = J₁.J (e.p₁ w) := by
  obtain ⟨u, v, rfl⟩ := e.span w
  rw [map_add, ← e.complex₁, ← e.complex₂]; simp
theorem p₂_J (w : F) : e.p₂ (J.J w) = J₂.J (e.p₂ w) := by
  obtain ⟨u, v, rfl⟩ := e.span w
  rw [map_add, ← e.complex₁, ← e.complex₂]; simp

/-- `A₁ ⊕ A₂` for linear maps. -/
def sumL (A₁ : F₁ →L[ℝ] F₁) (A₂ : F₂ →L[ℝ] F₂) : F →L[ℝ] F :=
  e.i₁.comp (A₁.comp e.p₁) + e.i₂.comp (A₂.comp e.p₂)

theorem sumL_apply (A₁ : F₁ →L[ℝ] F₁) (A₂ : F₂ →L[ℝ] F₂) (w : F) :
    e.sumL A₁ A₂ w = e.i₁ (A₁ (e.p₁ w)) + e.i₂ (A₂ (e.p₂ w)) := rfl

@[simp] theorem sumL_i₁ (A₁ : F₁ →L[ℝ] F₁) (A₂ : F₂ →L[ℝ] F₂) (v : F₁) : e.sumL A₁ A₂ (e.i₁ v) = e.i₁ (A₁ v) := by
  rw [sumL_apply]; simp
@[simp] theorem sumL_i₂ (A₁ : F₁ →L[ℝ] F₁) (A₂ : F₂ →L[ℝ] F₂) (v : F₂) : e.sumL A₁ A₂ (e.i₂ v) = e.i₂ (A₂ v) := by
  rw [sumL_apply]; simp

theorem inner_eq (u v : F) : ⟪u, v⟫ = ⟪e.p₁ u, e.p₁ v⟫ + ⟪e.p₂ u, e.p₂ v⟫ := by
  conv_lhs => rw [← e.i_p u, ← e.i_p v]
  rw [inner_add_left, inner_add_right, inner_add_right, e.isom₁, e.isom₂, e.orth,
    real_inner_comm (e.i₁ _) (e.i₂ _), e.orth]
  ring

@[simp] theorem p₁_sumL (A₁ : F₁ →L[ℝ] F₁) (A₂ : F₂ →L[ℝ] F₂) (w : F) : e.p₁ (e.sumL A₁ A₂ w) = A₁ (e.p₁ w) := by
  rw [sumL_apply]; simp
@[simp] theorem p₂_sumL (A₁ : F₁ →L[ℝ] F₁) (A₂ : F₂ →L[ℝ] F₂) (w : F) : e.p₂ (e.sumL A₁ A₂ w) = A₂ (e.p₂ w) := by
  rw [sumL_apply]; simp

theorem sumL_mul (A₁ B₁ : F₁ →L[ℝ] F₁) (A₂ B₂ : F₂ →L[ℝ] F₂) :
    e.sumL (A₁ * B₁) (A₂ * B₂) = e.sumL A₁ A₂ * e.sumL B₁ B₂ := ContinuousLinearMap.ext fun w => by
  change _ = e.sumL A₁ A₂ (e.sumL B₁ B₂ w)
  rw [sumL_apply e A₁ A₂, p₁_sumL, p₂_sumL]; rfl

theorem sumL_one : e.sumL 1 1 = 1 := ContinuousLinearMap.ext fun w => e.i_p w

/-- **The direct sum** `(A₁, A₂) ↦ A₁ ⊕ A₂`, `Sp(F₁) × Sp(F₂) → Sp(F)`, a homomorphism. -/
def sum : Sp J₁ × Sp J₂ →* Sp J where
  toFun A := ⟨e.sumL A.1 A.2, mem_Sp_iff.2 fun u v => by
    rw [e.inner_eq, e.p₁_J, e.p₂_J, p₁_sumL, p₂_sumL, p₁_sumL, p₂_sumL, mem_Sp_iff.1 A.1.2, mem_Sp_iff.1 A.2.2,
      e.inner_eq (J.J u) v, e.p₁_J, e.p₂_J]⟩
  map_one' := Subtype.ext e.sumL_one
  map_mul' A B := Subtype.ext (e.sumL_mul _ _ _ _)

theorem coe_sum (A : Sp J₁ × Sp J₂) : (e.sum A : F →L[ℝ] F) = e.sumL A.1 A.2 := rfl

theorem continuous_sum : Continuous e.sum := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous fun A : Sp J₁ × Sp J₂ => (A.1 : F₁ →L[ℝ] F₁) := continuous_subtype_val.comp continuous_fst
  have h2 : Continuous fun A : Sp J₁ × Sp J₂ => (A.2 : F₂ →L[ℝ] F₂) := continuous_subtype_val.comp continuous_snd
  exact (continuous_const.clm_comp (h1.clm_comp continuous_const)).add
    (continuous_const.clm_comp (h2.clm_comp continuous_const))

theorem sum_isUnitary {A₁ : Sp J₁} {A₂ : Sp J₂} (h₁ : Sp.IsUnitary A₁) (h₂ : Sp.IsUnitary A₂) :
    Sp.IsUnitary (e.sum (A₁, A₂)) := (Sp.isUnitary_iff_inner _).2 fun u v => by
  rw [e.coe_sum, e.inner_eq, p₁_sumL, p₂_sumL, p₁_sumL, p₂_sumL, (Sp.isUnitary_iff_inner _).1 h₁,
    (Sp.isUnitary_iff_inner _).1 h₂, ← e.inner_eq]

theorem sum_rot (θ : ℝ) : e.sum (Sp.rot J₁ θ, Sp.rot J₂ θ) = Sp.rot J θ := Subtype.ext <|
  ContinuousLinearMap.ext fun w => by
    obtain ⟨u, v, rfl⟩ := e.span w
    rw [coe_sum, map_add, sumL_i₁, sumL_i₂, Sp.coe_rot, Sp.coe_rot, Sp.coe_rot]
    simp only [add_apply, smul_apply, one_apply_eq_self, map_add, map_smul, e.complex₁, e.complex₂]

end Splitting

end SFT
