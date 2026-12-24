import SFT.Index.PolarDecomposition
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex

/-!
# The complex determinant of the complex linear part

For the Maslov index and the Conley–Zehnder index, Fish–Hofer, *Lectures on Polyfolds and Symplectic Field
Theory*, Theorems 18.22 and 18.23.  Let `J₀` be a complex structure on `F`, skew for the inner product.

## Main definitions and results

* `J.Cx`: the Hermitian space `(F, J₀)`.
* `cxPart J A = (A - J₀ A J₀)/2`: the complex linear part of `A`, and **`detC J A`**, its determinant over `ℂ`.
  On the unitary group this is the determinant `U(n) → S¹`.
* `detC_mul_left`, `detC_mul_right`: multiplicative if one factor commutes with `J₀`.
* `detC_pos`: `detC P > 0` for `P` symmetric, positive and symplectic; hence `detC A ≠ 0` on `Sp`.
* `symG S = det(1 + i S)` for a real symmetric `S`, a determinant over `ℂ`; never `0`.
* **`detC_mul_two_pow`**: if `A - 1` is invertible and `J₀ S = (A + 1)(A - 1)⁻¹` then
  `2^{2n} detC A = (-1)^n det(A - 1) det(1 + i S)`.
* `detC_sumL`, `symG_sumL`: direct sums.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module
open scoped RealInnerProductSpace TensorProduct ComplexConjugate

noncomputable section

namespace SFT

/-- `det(1 + g f) = det(1 + f g)`. -/
theorem det_one_add_comp_comm {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (f : V →ₗ[K] W) (g : W →ₗ[K] V) :
    LinearMap.det (1 + g ∘ₗ f) = LinearMap.det (1 + f ∘ₗ g) := by
  classical
  let b := finBasis K V
  let c := finBasis K W
  rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix c, map_add, map_add, LinearMap.toMatrix_comp b c b,
    LinearMap.toMatrix_comp c b c, LinearMap.toMatrix_one, LinearMap.toMatrix_one]
  exact Matrix.det_one_add_mul_comm _ _

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

namespace ComplexStr

/-- **The Hermitian space `(F, J₀)`.** -/
def Cx (_J : ComplexStr F) : Type _ := F

variable (J : ComplexStr F)

instance : NormedAddCommGroup J.Cx := inferInstanceAs (NormedAddCommGroup F)
instance : InnerProductSpace ℂ J.Cx := J.cx
instance : Module ℝ J.Cx := inferInstanceAs (Module ℝ F)
instance : FiniteDimensional ℝ J.Cx := inferInstanceAs (FiniteDimensional ℝ F)
instance : IsScalarTower ℝ ℂ J.Cx := J.isScalarTower
instance : FiniteDimensional ℂ J.Cx := FiniteDimensional.right ℝ ℂ J.Cx

/-- The complex dimension `n` of `F ≅ ℝ²ⁿ`. -/
def cdim : ℕ := finrank ℂ J.Cx

theorem finrank_eq : finrank ℝ F = 2 * J.cdim := by
  have := finrank_mul_finrank ℝ ℂ J.Cx
  rw [Complex.finrank_real_complex] at this
  exact this.symm

/-- The identity `F → (F, J₀)`. -/
def toCx : F ≃ₗ[ℝ] J.Cx := LinearEquiv.refl ℝ F

variable {J}

theorem cx_smul (z : ℂ) (v : F) : z • J.toCx v = J.toCx (z.re • v + z.im • J.J v) := rfl

theorem cx_inner (u v : F) : inner ℂ (J.toCx u) (J.toCx v) = (⟨⟪u, v⟫, ⟪J.J u, v⟫⟩ : ℂ) := rfl

theorem cx_ext {M : Type*} [AddCommMonoid M] [Module ℂ M] {f g : J.Cx →ₗ[ℂ] M}
    (h : ∀ v : F, f (J.toCx v) = g (J.toCx v)) : f = g := LinearMap.ext h

end ComplexStr

open ComplexStr

variable {J : ComplexStr F}

section MkCx

variable {F' : Type*} [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F'] {J' : ComplexStr F'}
  {F'' : Type*} [NormedAddCommGroup F''] [InnerProductSpace ℝ F''] [FiniteDimensional ℝ F''] {J'' : ComplexStr F''}

/-- A real linear map which commutes with the complex structures, as a complex linear map. -/
def mkCx (f : F →L[ℝ] F') (h : ∀ v, f (J.J v) = J'.J (f v)) : J.Cx →ₗ[ℂ] J'.Cx where
  toFun v := J'.toCx (f (J.toCx.symm v))
  map_add' u v := by rw [map_add, map_add, map_add]
  map_smul' z v := by
    obtain ⟨v, rfl⟩ := J.toCx.surjective v
    rw [cx_smul, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, map_add, map_smul, map_smul, h,
      RingHom.id_apply, cx_smul]

@[simp] theorem mkCx_toCx (f : F →L[ℝ] F') (h : ∀ v, f (J.J v) = J'.J (f v)) (v : F) :
    mkCx (J := J) (J' := J') f h (J.toCx v) = J'.toCx (f v) := rfl

theorem mkCx_comp (g : F' →L[ℝ] F'') (hg : ∀ v, g (J'.J v) = J''.J (g v)) (f : F →L[ℝ] F')
    (hf : ∀ v, f (J.J v) = J'.J (f v)) :
    mkCx (J := J') (J' := J'') g hg ∘ₗ mkCx (J := J) f hf =
      mkCx (g.comp f) fun v => by change g (f (J.J v)) = _; rw [hf, hg]; rfl := rfl

end MkCx

/-! ### The complex linear part -/

variable (J) in
/-- `(A - J₀ A J₀)/2` as a real linear map. -/
def clPart (A : F →L[ℝ] F) : F →L[ℝ] F := (1 / 2 : ℝ) • (A - J.J * A * J.J)

theorem clPart_apply (A : F →L[ℝ] F) (v : F) : clPart J A v = (1 / 2 : ℝ) • (A v - J.J (A (J.J v))) := rfl

theorem clPart_J (A : F →L[ℝ] F) (v : F) : clPart J A (J.J v) = J.J (clPart J A v) := by
  rw [clPart_apply, clPart_apply, map_smul, map_sub, J.sq, J.sq, map_neg, map_neg]; module

/-- For `A` commuting with `J₀` the complex linear part is `A`. -/
theorem clPart_of_commute {A : F →L[ℝ] F} (h : Commute A J.J) : clPart J A = A :=
  ContinuousLinearMap.ext fun v => by
    have h1 : ∀ w, A (J.J w) = J.J (A w) := fun w => congrArg (fun L : F →L[ℝ] F => L w) h.eq
    rw [clPart_apply, h1, J.sq]; module

theorem clPart_mul_left {A : F →L[ℝ] F} (h : Commute A J.J) (B : F →L[ℝ] F) :
    clPart J (A * B) = A * clPart J B := ContinuousLinearMap.ext fun v => by
  have h1 : ∀ w, A (J.J w) = J.J (A w) := fun w => congrArg (fun L : F →L[ℝ] F => L w) h.eq
  change (1 / 2 : ℝ) • (A (B v) - J.J (A (B (J.J v)))) = A ((1 / 2 : ℝ) • (B v - J.J (B (J.J v))))
  rw [map_smul, map_sub, h1]

theorem clPart_mul_right (A : F →L[ℝ] F) {B : F →L[ℝ] F} (h : Commute B J.J) :
    clPart J (A * B) = clPart J A * B := ContinuousLinearMap.ext fun v => by
  have h1 : ∀ w, B (J.J w) = J.J (B w) := fun w => congrArg (fun L : F →L[ℝ] F => L w) h.eq
  change (1 / 2 : ℝ) • (A (B v) - J.J (A (B (J.J v)))) = (1 / 2 : ℝ) • (A (B v) - J.J (A (J.J (B v))))
  rw [h1]

variable (J) in
/-- **The complex linear part** `(A - J₀ A J₀)/2` of `A`. -/
def cxPart (A : F →L[ℝ] F) : J.Cx →ₗ[ℂ] J.Cx := mkCx (clPart J A) (clPart_J A)

theorem cxPart_apply (A : F →L[ℝ] F) (v : F) : cxPart J A (J.toCx v) = J.toCx (clPart J A v) := rfl

theorem cxPart_mul_left {A : F →L[ℝ] F} (h : Commute A J.J) (B : F →L[ℝ] F) :
    cxPart J (A * B) = cxPart J A * cxPart J B := cx_ext fun v => by
  change _ = cxPart J A (cxPart J B (J.toCx v))
  rw [cxPart_apply, cxPart_apply, cxPart_apply, clPart_mul_left h, clPart_of_commute h]; rfl

theorem cxPart_mul_right (A : F →L[ℝ] F) {B : F →L[ℝ] F} (h : Commute B J.J) :
    cxPart J (A * B) = cxPart J A * cxPart J B := cx_ext fun v => by
  change _ = cxPart J A (cxPart J B (J.toCx v))
  rw [cxPart_apply, cxPart_apply, cxPart_apply, clPart_mul_right A h, clPart_of_commute h]; rfl

theorem cxPart_one : cxPart J (1 : F →L[ℝ] F) = 1 := cx_ext fun v => by
  rw [cxPart_apply, clPart_of_commute (Commute.one_left _)]; rfl

variable (J) in
/-- **The determinant over `ℂ` of the complex linear part of `A`.** -/
def detC (A : F →L[ℝ] F) : ℂ := LinearMap.det (cxPart J A)

theorem detC_mul_left {A : F →L[ℝ] F} (h : Commute A J.J) (B : F →L[ℝ] F) :
    detC J (A * B) = detC J A * detC J B := by rw [detC, cxPart_mul_left h, map_mul]; rfl

theorem detC_mul_right (A : F →L[ℝ] F) {B : F →L[ℝ] F} (h : Commute B J.J) :
    detC J (A * B) = detC J A * detC J B := by rw [detC, cxPart_mul_right A h, map_mul]; rfl

@[simp] theorem detC_one : detC J (1 : F →L[ℝ] F) = 1 := by rw [detC, cxPart_one, map_one]

theorem continuous_detC : Continuous (detC J) := by
  classical
  let b := finBasis ℂ J.Cx
  have h : detC J = fun A => (LinearMap.toMatrix b b (cxPart J A)).det :=
    funext fun A => (LinearMap.det_toMatrix b _).symm
  rw [h]
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  have h1 : Continuous fun A : F →L[ℝ] F => (cxPart J A (b j) : J.Cx) := by
    obtain ⟨w, hw⟩ := J.toCx.surjective (b j)
    rw [← hw]
    change Continuous fun A : F →L[ℝ] F => ((1 / 2 : ℝ) • (A w - J.J (A (J.J w))) : F)
    fun_prop
  have h2 : Continuous fun v : J.Cx => b.repr v i :=
    LinearMap.continuous_of_finiteDimensional
      ((Finsupp.lapply i : (Fin (finrank ℂ J.Cx) →₀ ℂ) →ₗ[ℂ] ℂ) ∘ₗ b.repr.toLinearMap)
  simp only [LinearMap.toMatrix_apply]
  exact h2.comp h1

/-- For `A` commuting with `J₀`: `det_ℝ A = |det_ℂ A|²`. -/
theorem det_eq_normSq {A : F →L[ℝ] F} (h : Commute A J.J) :
    LinearMap.det A.toLinearMap = Complex.normSq (detC J A) := by
  have h1 : (cxPart J A).restrictScalars ℝ = (A.toLinearMap : F →ₗ[ℝ] F) :=
    LinearMap.ext fun v => congrArg (fun L : F →L[ℝ] F => L v) (clPart_of_commute h)
  have h2 := LinearMap.det_restrictScalars (R := ℝ) (f := cxPart J A)
  rw [Algebra.norm_complex_eq] at h2
  rw [← h1]; exact h2

theorem det_J (J : ComplexStr F) : LinearMap.det J.J.toLinearMap = 1 := by
  have h1 : 0 ≤ LinearMap.det J.J.toLinearMap := by
    rw [det_eq_normSq (J := J) (Commute.refl _)]; exact Complex.normSq_nonneg _
  have h2 : J.J.toLinearMap * J.J.toLinearMap = (-1 : ℝ) • 1 := LinearMap.ext fun v => by
    change J.J (J.J v) = (-1 : ℝ) • v
    rw [J.sq, neg_one_smul]
  have h3 := congrArg LinearMap.det h2
  rw [map_mul, LinearMap.det_smul, map_one, J.finrank_eq, pow_mul] at h3
  norm_num at h3
  nlinarith

/-! ### Positive symplectic maps -/

/-- **`detC P > 0`** for a symmetric non-negative symplectic `P`. -/
theorem detC_pos {P : Sp J} (hP : PSD (P : F →L[ℝ] F)) : ∃ r : ℝ, 0 < r ∧ detC J (P : F →L[ℝ] F) = r := by
  set p : F →L[ℝ] F := (P : F →L[ℝ] F)
  have hpos : ∀ v, v ≠ 0 → 0 < ⟪p v, v⟫ := fun v hv => by
    obtain ⟨R, hR, hRR⟩ := hP.exists_root
    have h1 : ⟪p v, v⟫ = ⟪R v, R v⟫ := by
      rw [← hR.symm (R v) v]
      exact congrArg (fun L : F →L[ℝ] F => ⟪L v, v⟫) hRR.symm
    refine lt_of_le_of_ne (hP.nonneg v) fun h => hv ?_
    rw [h1] at h
    have h2 : R v = 0 := inner_self_eq_zero.1 h.symm
    have h3 : p v = 0 := by
      have := congrArg (fun L : F →L[ℝ] F => L v) hRR
      change R (R v) = p v at this
      rw [← this, h2, map_zero]
    rw [← Sp.inv_apply_self P v]
    change ((P⁻¹ : Sp J) : F →L[ℝ] F) (p v) = 0
    rw [h3, map_zero]
  have hin : ∀ u v : F, ⟪clPart J p u, v⟫ = (1 / 2) * (⟪p u, v⟫ + ⟪p (J.J u), J.J v⟫) := fun u v => by
    rw [clPart_apply, real_inner_smul_left, inner_sub_left, J.skew]; ring
  have hs1 : ∀ u v : F, ⟪clPart J p u, v⟫ = ⟪u, clPart J p v⟫ := fun u v => by
    rw [real_inner_comm (clPart J p v) u, hin, hin, hP.symm u v, real_inner_comm, hP.symm (J.J u) (J.J v),
      real_inner_comm (J.J u)]
  have hsymm : (cxPart J p).IsSymmetric := fun u v => by
    obtain ⟨u, rfl⟩ := J.toCx.surjective u
    obtain ⟨v, rfl⟩ := J.toCx.surjective v
    rw [cxPart_apply, cxPart_apply, cx_inner, cx_inner, hs1, ← clPart_J, hs1]
  have hn : finrank ℂ J.Cx = finrank ℂ J.Cx := rfl
  have hev : ∀ i, 0 < hsymm.eigenvalues hn i := fun i => by
    obtain ⟨w, hw'⟩ := J.toCx.surjective (hsymm.eigenvectorBasis hn i)
    have hw : w ≠ 0 := fun h => (hsymm.eigenvectorBasis hn).orthonormal.ne_zero i (by rw [← hw', h, map_zero])
    have h1 : clPart J p w = hsymm.eigenvalues hn i • w := by
      have := hsymm.apply_eigenvectorBasis hn i
      rw [← hw', cxPart_apply, cx_smul] at this
      have h3 := J.toCx.injective this
      rw [h3]
      simp
    have h2 : 0 < ⟪clPart J p w, w⟫ := by
      rw [hin]
      have a1 := hpos w hw
      have a2 := hP.nonneg (J.J w)
      linarith
    rw [h1, real_inner_smul_left] at h2
    exact pos_of_mul_pos_left h2 real_inner_self_nonneg
  refine ⟨∏ i, hsymm.eigenvalues hn i, Finset.prod_pos fun i _ => hev i, ?_⟩
  rw [detC, hsymm.det_eq_prod_eigenvalues hn, Complex.ofReal_prod]
  rfl

theorem detC_unitary_ne_zero {U : Sp J} (hU : Sp.IsUnitary U) : detC J (U : F →L[ℝ] F) ≠ 0 := fun h => by
  have h1 := detC_mul_left (J := J) hU ((U⁻¹ : Sp J) : F →L[ℝ] F)
  rw [h, zero_mul, ← Sp.coe_mul, mul_inv_cancel, Sp.coe_one, detC_one] at h1
  exact one_ne_zero h1

/-- **`detC A ≠ 0` on the symplectic group.** -/
theorem detC_ne_zero (A : Sp J) : detC J (A : F →L[ℝ] F) ≠ 0 := by
  have h1 : (A : F →L[ℝ] F) = (Sp.polarU A : F →L[ℝ] F) * (Sp.polarP A : F →L[ℝ] F) :=
    congrArg Subtype.val (Sp.polarU_mul_polarP A).symm
  obtain ⟨r, hr, h2⟩ := detC_pos (Sp.psd_polarP A)
  rw [h1, detC_mul_left (Sp.isUnitary_polarU A), h2]
  exact mul_ne_zero (detC_unitary_ne_zero (Sp.isUnitary_polarU A)) (Complex.ofReal_ne_zero.2 hr.ne')

/-- The determinant of a unitary map has absolute value `1`. -/
theorem norm_detC_unitary {U : Sp J} (hU : Sp.IsUnitary U) : ‖detC J (U : F →L[ℝ] F)‖ = 1 := by
  set u : F →L[ℝ] F := (U : F →L[ℝ] F)
  have h1 : star u * u = 1 := (Sp.isUnitary_iff_star U).1 hU
  have h2 : LinearMap.det u.toLinearMap ^ 2 = 1 := by
    let b := stdOrthonormalBasis ℝ F
    have h3 : LinearMap.det (star u).toLinearMap = LinearMap.det u.toLinearMap := by
      rw [← LinearMap.det_toMatrix b.toBasis, ← LinearMap.det_toMatrix b.toBasis u.toLinearMap]
      rw [← Matrix.det_transpose (LinearMap.toMatrix b.toBasis b.toBasis u.toLinearMap)]
      congr 1
      ext i j
      rw [Matrix.transpose_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
      simp only [OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply]
      change ⟪b i, ContinuousLinearMap.adjoint u (b j)⟫ = ⟪b j, u (b i)⟫
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    have h4 : LinearMap.det ((star u).toLinearMap * u.toLinearMap) = 1 := by
      have : (star u).toLinearMap * u.toLinearMap = 1 := congrArg ContinuousLinearMap.toLinearMap h1
      rw [this, map_one]
    rw [map_mul, h3] at h4
    rw [_root_.sq]; exact h4
  rw [det_eq_normSq (J := J) hU, Complex.normSq_eq_norm_sq] at h2
  have h5 := norm_nonneg (detC J u)
  have h6 : (‖detC J u‖ ^ 2 - 1) * (‖detC J u‖ ^ 2 + 1) = 0 := by nlinarith
  rcases mul_eq_zero.1 h6 with h | h
  · nlinarith
  · nlinarith [sq_nonneg ‖detC J u‖]

/-! ### Complexification -/

/-- The complexification of `A`. -/
def bc (A : F →L[ℝ] F) : Module.End ℂ (ℂ ⊗[ℝ] F) := Module.End.baseChangeHom ℝ ℂ F A.toLinearMap

theorem bc_tmul (A : F →L[ℝ] F) (z : ℂ) (v : F) : bc A (z ⊗ₜ v) = z ⊗ₜ A v := rfl

theorem bc_mul (A B : F →L[ℝ] F) : bc (A * B) = bc A * bc B := map_mul (Module.End.baseChangeHom ℝ ℂ F) _ _
theorem bc_one : bc (1 : F →L[ℝ] F) = 1 := map_one (Module.End.baseChangeHom ℝ ℂ F)
theorem bc_add (A B : F →L[ℝ] F) : bc (A + B) = bc A + bc B := map_add (Module.End.baseChangeHom ℝ ℂ F) _ _
theorem bc_sub (A B : F →L[ℝ] F) : bc (A - B) = bc A - bc B := map_sub (Module.End.baseChangeHom ℝ ℂ F) _ _
theorem bc_neg (A : F →L[ℝ] F) : bc (-A) = -bc A := map_neg (Module.End.baseChangeHom ℝ ℂ F) _
theorem det_bc (A : F →L[ℝ] F) : LinearMap.det (bc A) = ((LinearMap.det A.toLinearMap : ℝ) : ℂ) :=
  LinearMap.det_baseChange _

theorem one_tmul_smul (r : ℝ) (w : F) : (1 : ℂ) ⊗ₜ[ℝ] (r • w) = (r : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] w) := by
  rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Complex.real_smul, smul_eq_mul]

variable (J) in
/-- `v ↦ (v - i J₀ v)/2` from `F` to `ℂ ⊗ F`. -/
def iotaF (v : F) : ℂ ⊗[ℝ] F := (1 / 2 : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] v - Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] (J.J v)))

theorem iotaF_add (u v : F) : iotaF J (u + v) = iotaF J u + iotaF J v := by
  rw [iotaF, iotaF, iotaF, map_add, TensorProduct.tmul_add, TensorProduct.tmul_add]; module

theorem iotaF_smul (z : ℂ) (v : F) : iotaF J (z.re • v + z.im • J.J v) = z • iotaF J v := by
  rw [iotaF, iotaF, map_add, map_smul, map_smul, J.sq, TensorProduct.tmul_add, TensorProduct.tmul_add,
    one_tmul_smul, one_tmul_smul, one_tmul_smul, smul_neg, TensorProduct.tmul_neg, one_tmul_smul]
  set x := (1 : ℂ) ⊗ₜ[ℝ] v
  set y := (1 : ℂ) ⊗ₜ[ℝ] (J.J v)
  conv_rhs => rw [← Complex.re_add_im z]
  match_scalars
  · ring
  · linear_combination ((z.im : ℂ) / 2) * Complex.I_mul_I

variable (J) in
/-- `v ↦ (v - i J₀ v)/2`, complex linear from `(F, J₀)` to `ℂ ⊗ F`. -/
def iotaC : J.Cx →ₗ[ℂ] ℂ ⊗[ℝ] F where
  toFun v := iotaF J (J.toCx.symm v)
  map_add' u v := by rw [map_add, iotaF_add]
  map_smul' z v := by
    obtain ⟨v, rfl⟩ := J.toCx.surjective v
    rw [cx_smul, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, iotaF_smul, RingHom.id_apply]

theorem iotaC_apply (v : F) : iotaC J (J.toCx v) = iotaF J v := rfl

variable (J) in
/-- `z ⊗ v ↦ z v`, complex linear from `ℂ ⊗ F` to `(F, J₀)`. -/
def piC : ℂ ⊗[ℝ] F →ₗ[ℂ] J.Cx := J.toCx.toLinearMap.liftBaseChange ℂ

theorem piC_tmul (z : ℂ) (v : F) : piC J (z ⊗ₜ v) = z • J.toCx v := rfl

theorem piC_bc_iotaC (A : F →L[ℝ] F) : piC J ∘ₗ bc A ∘ₗ iotaC J = cxPart J A := cx_ext fun v => by
  change piC J (bc A (iotaC J (J.toCx v))) = _
  rw [iotaC_apply, iotaF]
  simp only [map_smul (bc A), map_sub (bc A), bc_tmul, map_smul (piC J), map_sub (piC J), piC_tmul, one_smul]
  rw [cxPart_apply, clPart_apply, cx_smul, ← map_sub, cx_smul]
  congr 1
  have h1 : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
  have h2 : (1 / 2 : ℂ).im = 0 := by norm_num
  rw [h1, h2, Complex.I_re, Complex.I_im, zero_smul, zero_smul, one_smul, zero_add, add_zero]

theorem piC_iotaC : piC J ∘ₗ iotaC J = 1 := by
  have h := piC_bc_iotaC (J := J) (1 : F →L[ℝ] F)
  rwa [bc_one, cxPart_one] at h

/-- `ι π = (1 - i J₀)/2`. -/
theorem iotaC_piC : iotaC J ∘ₗ piC J = (1 / 2 : ℂ) • (1 - Complex.I • bc J.J) := by
  refine TensorProduct.AlgebraTensorModule.ext fun z v => ?_
  change iotaC J (piC J (z ⊗ₜ v)) = (1 / 2 : ℂ) • (z ⊗ₜ v - Complex.I • (z ⊗ₜ J.J v))
  rw [piC_tmul, map_smul, iotaC_apply, iotaF]
  have h : ∀ w : F, z ⊗ₜ[ℝ] w = z • ((1 : ℂ) ⊗ₜ[ℝ] w) := fun w => by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h v, h (J.J v)]; module

/-- `detC A` as a determinant on the complexification. -/
theorem detC_eq_det_bc (A : F →L[ℝ] F) :
    detC J A = LinearMap.det (1 + (bc A - 1) * ((1 / 2 : ℂ) • (1 - Complex.I • bc J.J))) := by
  have h1 := det_one_add_comp_comm ((bc A - 1) ∘ₗ iotaC J) (piC J)
  have h2 : 1 + piC J ∘ₗ (bc A - 1) ∘ₗ iotaC J = cxPart J A := by
    rw [LinearMap.sub_comp, LinearMap.comp_sub, piC_bc_iotaC]
    change 1 + (cxPart J A - piC J ∘ₗ iotaC J) = _
    rw [piC_iotaC]; abel
  rw [h2, LinearMap.comp_assoc, iotaC_piC] at h1
  exact h1

/-- `det_ℂ(1 + i S)`. -/
def symG (S : F →L[ℝ] F) : ℂ := LinearMap.det (1 + Complex.I • bc S)

@[simp] theorem symG_zero : symG (0 : F →L[ℝ] F) = 1 := by
  have h : bc (0 : F →L[ℝ] F) = 0 := map_zero (Module.End.baseChangeHom ℝ ℂ F)
  rw [symG, h, smul_zero, add_zero, map_one]

/-- `det(1 + i S)` as a determinant of matrices. -/
theorem symG_eq_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ F) (S : F →L[ℝ] F) :
    symG S = (1 + Complex.I • (LinearMap.toMatrix b b S.toLinearMap).map (algebraMap ℝ ℂ)).det := by
  have h1 : LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ b) (Algebra.TensorProduct.basis ℂ b) (bc S) =
      (LinearMap.toMatrix b b S.toLinearMap).map (algebraMap ℝ ℂ) :=
    LinearMap.toMatrix_baseChange (A := ℂ) S.toLinearMap b b
  rw [symG, ← LinearMap.det_toMatrix (Algebra.TensorProduct.basis ℂ b), map_add, LinearMap.toMatrix_one, map_smul, h1]

theorem continuous_symG : Continuous (symG : (F →L[ℝ] F) → ℂ) := by
  classical
  let b := finBasis ℝ F
  have h : (symG : (F →L[ℝ] F) → ℂ) = fun S =>
      (1 + Complex.I • (LinearMap.toMatrix b b S.toLinearMap).map (algebraMap ℝ ℂ)).det := funext (symG_eq_matrix b)
  rw [h]
  suffices h1 : Continuous fun S : F →L[ℝ] F => (LinearMap.toMatrix b b S.toLinearMap).map (algebraMap ℝ ℂ) from
    Continuous.matrix_det (continuous_const.add (h1.const_smul Complex.I))
  refine continuous_matrix fun i j => ?_
  have h2 : Continuous fun v : F => b.repr v i :=
    LinearMap.continuous_of_finiteDimensional ((Finsupp.lapply i : (Fin (finrank ℝ F) →₀ ℝ) →ₗ[ℝ] ℝ) ∘ₗ b.repr.toLinearMap)
  have h3 : Continuous fun S : F →L[ℝ] F => S (b j) := by fun_prop
  simp only [Matrix.map_apply, LinearMap.toMatrix_apply]
  exact Complex.continuous_ofReal.comp (h2.comp h3)

/-- `det(1 - i S)` is the conjugate of `det(1 + i S)`. -/
theorem symG_neg (S : F →L[ℝ] F) : symG (-S) = conj (symG S) := by
  classical
  let b := finBasis ℝ F
  rw [symG_eq_matrix b, symG_eq_matrix b, RingHom.map_det]
  congr 1
  have h : LinearMap.toMatrix b b (-S).toLinearMap = -LinearMap.toMatrix b b S.toLinearMap := by
    rw [ContinuousLinearMap.toLinearMap_neg, map_neg]
  rw [h]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.neg_apply, RingHom.mapMatrix_apply,
    map_add, smul_eq_mul, map_mul, Complex.conj_I, Complex.coe_algebraMap, Complex.conj_ofReal, Complex.ofReal_neg]
  congr 1
  · by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]
  · ring

/-- `det(1 + i S) ≠ 0` for `S` symmetric. -/
theorem symG_ne_zero {S : F →L[ℝ] F} (hS : ∀ u v, ⟪S u, v⟫ = ⟪u, S v⟫) : symG S ≠ 0 := fun h => by
  have h1 : (1 + Complex.I • bc S) * (1 + Complex.I • bc (-S)) = bc (1 + S * S) := by
    rw [bc_add, bc_mul, bc_one, bc_neg]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_neg, mul_neg]
    match_scalars
    · ring
    · ring
    · linear_combination -Complex.I_mul_I
  have h2 := congrArg LinearMap.det h1
  rw [map_mul, det_bc] at h2
  change symG S * symG (-S) = _ at h2
  rw [h, zero_mul] at h2
  have h3 : LinearMap.det (1 + S * S).toLinearMap = 0 := by exact_mod_cast h2.symm
  obtain ⟨v, hv, hv0⟩ := LinearMap.bot_lt_ker_of_det_eq_zero h3 |>.ne' |> Submodule.exists_mem_ne_zero_of_ne_bot
  have h4 : v + S (S v) = 0 := hv
  have h5 : ⟪v, v⟫ + ⟪S v, S v⟫ = 0 := by
    rw [hS v (S v), ← inner_add_right, h4, inner_zero_right]
  have a1 := real_inner_self_nonneg (x := v)
  have a2 := real_inner_self_nonneg (x := S v)
  exact hv0 (inner_self_eq_zero.1 (le_antisymm (by linarith) a1))

/-- **The determinant of `A` through its Cayley transform.** -/
theorem detC_mul_two_pow {A R S : F →L[ℝ] F} (hR : (A - 1) * R = 1) (hS : J.J * S = 1 + (2 : ℝ) • R) :
    detC J A * 2 ^ (2 * J.cdim) = (-1) ^ J.cdim * (LinearMap.det (A - 1).toLinearMap : ℝ) * symG S := by
  have h2R : bc ((2 : ℝ) • R) = (2 : ℂ) • bc R := by
    rw [two_smul, bc_add, two_smul]
  have key : (2 : ℂ) • (1 + (bc A - 1) * ((1 / 2 : ℂ) • (1 - Complex.I • bc J.J))) =
      (-Complex.I) • (bc (A - 1) * (bc J.J * (1 + Complex.I • bc S))) := by
    have e1 : bc J.J * (1 + Complex.I • bc S) = bc J.J + Complex.I • (1 + (2 : ℂ) • bc R) := by
      rw [mul_add, mul_one, mul_smul_comm, ← bc_mul, hS, bc_add, bc_one, h2R]
    have e2 : bc (A - 1) * bc R = 1 := by rw [← bc_mul, hR, bc_one]
    have e3 : bc A - 1 = bc (A - 1) := by rw [bc_sub, bc_one]
    have e4 : bc (A - 1) * (bc J.J + Complex.I • (1 + (2 : ℂ) • bc R)) =
        bc (A - 1) * bc J.J + Complex.I • (bc (A - 1) + (2 : ℂ) • (1 : Module.End ℂ (ℂ ⊗[ℝ] F))) := by
      rw [mul_add, mul_smul_comm, mul_add, mul_one, mul_smul_comm, e2]
    have e5 : bc (A - 1) * ((1 / 2 : ℂ) • (1 - Complex.I • bc J.J)) =
        (1 / 2 : ℂ) • (bc (A - 1) - Complex.I • (bc (A - 1) * bc J.J)) := by
      rw [mul_smul_comm, mul_sub, mul_one, mul_smul_comm]
    rw [e1, e3, e4, e5]
    simp only [smul_add, smul_sub, smul_smul]
    have hI : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
    rw [← mul_assoc (-Complex.I), hI]
    module
  have hn : finrank ℂ (ℂ ⊗[ℝ] F) = 2 * J.cdim := by rw [Module.finrank_baseChange, J.finrank_eq]
  have h1 := congrArg LinearMap.det key
  rw [LinearMap.det_smul, LinearMap.det_smul, map_mul, map_mul, det_bc, det_bc, det_J, ← detC_eq_det_bc, hn] at h1
  have h3 : (-Complex.I) ^ (2 * J.cdim) = (-1) ^ J.cdim := by
    rw [pow_mul, neg_sq, Complex.I_sq]
  rw [h3] at h1
  rw [mul_comm, h1, Complex.ofReal_one, one_mul, mul_assoc]; rfl

/-! ### Direct sums -/

section Sum

variable {F₁ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {J₁ : ComplexStr F₁} {J₂ : ComplexStr F₂} (e : Splitting J₁ J₂ J)

theorem detC_sumL (A₁ : F₁ →L[ℝ] F₁) (A₂ : F₂ →L[ℝ] F₂) :
    detC J (e.sumL A₁ A₂) = detC J₁ A₁ * detC J₂ A₂ := by
  let i₁ : J₁.Cx →ₗ[ℂ] J.Cx := mkCx e.i₁ e.complex₁
  let i₂ : J₂.Cx →ₗ[ℂ] J.Cx := mkCx e.i₂ e.complex₂
  let p₁ : J.Cx →ₗ[ℂ] J₁.Cx := mkCx e.p₁ e.p₁_J
  let p₂ : J.Cx →ₗ[ℂ] J₂.Cx := mkCx e.p₂ e.p₂_J
  have h11 : p₁ ∘ₗ i₁ = 1 := cx_ext fun v => congrArg J₁.toCx (e.p₁_i₁ v)
  have h22 : p₂ ∘ₗ i₂ = 1 := cx_ext fun v => congrArg J₂.toCx (e.p₂_i₂ v)
  have h1 : cxPart J (e.sumL A₁ A₂) =
      (1 + (i₁ ∘ₗ (cxPart J₁ A₁ - 1)) ∘ₗ p₁) * (1 + (i₂ ∘ₗ (cxPart J₂ A₂ - 1)) ∘ₗ p₂) := cx_ext fun v => by
    have e2 : ∀ w : F, (1 + (i₂ ∘ₗ (cxPart J₂ A₂ - 1)) ∘ₗ p₂) (J.toCx w) =
        J.toCx (w + e.i₂ (clPart J₂ A₂ (e.p₂ w) - e.p₂ w)) := fun w => rfl
    have e1 : ∀ w : F, (1 + (i₁ ∘ₗ (cxPart J₁ A₁ - 1)) ∘ₗ p₁) (J.toCx w) =
        J.toCx (w + e.i₁ (clPart J₁ A₁ (e.p₁ w) - e.p₁ w)) := fun w => rfl
    change _ = (1 + (i₁ ∘ₗ (cxPart J₁ A₁ - 1)) ∘ₗ p₁) ((1 + (i₂ ∘ₗ (cxPart J₂ A₂ - 1)) ∘ₗ p₂) (J.toCx v))
    rw [e2, e1, cxPart_apply]
    congr 1
    obtain ⟨u, w, rfl⟩ := e.span v
    rw [clPart_apply]
    simp only [map_add, ← e.complex₁, ← e.complex₂, e.sumL_i₁, e.sumL_i₂, e.p₁_i₁, e.p₁_i₂, e.p₂_i₁, e.p₂_i₂,
      map_zero, zero_add, add_zero, clPart_apply, map_sub, map_smul, sub_self]
    module
  have d1 : LinearMap.det (1 + (i₁ ∘ₗ (cxPart J₁ A₁ - 1)) ∘ₗ p₁) = detC J₁ A₁ := by
    rw [← det_one_add_comp_comm, ← LinearMap.comp_assoc, h11]
    change LinearMap.det (1 + (cxPart J₁ A₁ - 1)) = _
    rw [add_sub_cancel]; rfl
  have d2 : LinearMap.det (1 + (i₂ ∘ₗ (cxPart J₂ A₂ - 1)) ∘ₗ p₂) = detC J₂ A₂ := by
    rw [← det_one_add_comp_comm, ← LinearMap.comp_assoc, h22]
    change LinearMap.det (1 + (cxPart J₂ A₂ - 1)) = _
    rw [add_sub_cancel]; rfl
  rw [detC, h1, map_mul, d1, d2]

theorem symG_sumL (S₁ : F₁ →L[ℝ] F₁) (S₂ : F₂ →L[ℝ] F₂) : symG (e.sumL S₁ S₂) = symG S₁ * symG S₂ := by
  let i₁ := e.i₁.toLinearMap.baseChange ℂ
  let i₂ := e.i₂.toLinearMap.baseChange ℂ
  let p₁ := e.p₁.toLinearMap.baseChange ℂ
  let p₂ := e.p₂.toLinearMap.baseChange ℂ
  have h11 : p₁ ∘ₗ i₁ = 1 := by
    rw [← LinearMap.baseChange_comp, show e.p₁.toLinearMap ∘ₗ e.i₁.toLinearMap = LinearMap.id from
      LinearMap.ext fun v => e.p₁_i₁ v, LinearMap.baseChange_id]; rfl
  have h22 : p₂ ∘ₗ i₂ = 1 := by
    rw [← LinearMap.baseChange_comp, show e.p₂.toLinearMap ∘ₗ e.i₂.toLinearMap = LinearMap.id from
      LinearMap.ext fun v => e.p₂_i₂ v, LinearMap.baseChange_id]; rfl
  have h12 : p₁ ∘ₗ i₂ = 0 := by
    rw [← LinearMap.baseChange_comp, show e.p₁.toLinearMap ∘ₗ e.i₂.toLinearMap = 0 from
      LinearMap.ext fun v => e.p₁_i₂ v, LinearMap.baseChange_zero]
  have hc : bc (e.sumL S₁ S₂) = i₁ ∘ₗ bc S₁ ∘ₗ p₁ + i₂ ∘ₗ bc S₂ ∘ₗ p₂ := by
    refine TensorProduct.AlgebraTensorModule.ext fun z v => ?_
    change z ⊗ₜ[ℝ] (e.i₁ (S₁ (e.p₁ v)) + e.i₂ (S₂ (e.p₂ v))) =
      z ⊗ₜ[ℝ] (e.i₁ (S₁ (e.p₁ v))) + z ⊗ₜ[ℝ] (e.i₂ (S₂ (e.p₂ v)))
    rw [TensorProduct.tmul_add]
  have h1 : 1 + Complex.I • bc (e.sumL S₁ S₂) =
      (1 + (i₁ ∘ₗ (Complex.I • bc S₁)) ∘ₗ p₁) * (1 + (i₂ ∘ₗ (Complex.I • bc S₂)) ∘ₗ p₂) := by
    have h3 : ((i₁ ∘ₗ (Complex.I • bc S₁)) ∘ₗ p₁) * ((i₂ ∘ₗ (Complex.I • bc S₂)) ∘ₗ p₂) = 0 := by
      change (i₁ ∘ₗ (Complex.I • bc S₁)) ∘ₗ (p₁ ∘ₗ i₂) ∘ₗ (Complex.I • bc S₂) ∘ₗ p₂ = 0
      rw [h12, LinearMap.zero_comp, LinearMap.comp_zero]
    rw [add_mul, one_mul, mul_add, mul_one, h3, add_zero, hc, smul_add, LinearMap.comp_smul, LinearMap.comp_smul,
      LinearMap.smul_comp, LinearMap.smul_comp, LinearMap.comp_assoc, LinearMap.comp_assoc]
    abel
  have d1 : LinearMap.det (1 + (i₁ ∘ₗ (Complex.I • bc S₁)) ∘ₗ p₁) = symG S₁ := by
    rw [← det_one_add_comp_comm, ← LinearMap.comp_assoc, h11]; rfl
  have d2 : LinearMap.det (1 + (i₂ ∘ₗ (Complex.I • bc S₂)) ∘ₗ p₂) = symG S₂ := by
    rw [← det_one_add_comp_comm, ← LinearMap.comp_assoc, h22]; rfl
  rw [symG, h1, map_mul, d1, d2]

end Sum

end SFT
