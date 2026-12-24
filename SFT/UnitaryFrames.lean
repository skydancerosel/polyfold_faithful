import SFT.LoopOperator
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Unitary frames and unitary paths

Linear algebra for the existence of special coordinates (Fish–Hofer, *Lectures on Polyfolds and Symplectic
Field Theory*, Lemma 18.13).

## Main results

* `ComplexStr.cx`: a complex structure `J`, skew for a real inner product, makes the space a complex inner
  product space with the same norm.
* **`exists_unitary_equiv`**: two Hermitian spaces, given by `(J, ω)`, of the same dimension are isomorphic.
* **`exists_unitary_path`**: for a unitary `N` there is a smooth path `u` of unitary maps with
  `u(t + 1) = N u(t)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module
open scoped RealInnerProductSpace ComplexConjugate

/-- Smoothness `C^∞`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

noncomputable section

namespace SFT

namespace ComplexStr

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (J : ComplexStr F)

theorem isom (u v : F) : ⟪J.J u, J.J v⟫ = ⟪u, v⟫ := by
  rw [J.skew, J.sq, inner_neg_right, neg_neg]

theorem inner_self_J (u : F) : ⟪J.J u, u⟫ = 0 := by
  have h1 := J.skew u u
  rw [real_inner_comm (J.J u) u] at h1; linarith

/-- Multiplication by complex numbers: `(a + b i) v = a v + b J v`. -/
@[reducible] def module : Module ℂ F where
  smul z v := z.re • v + z.im • J.J v
  one_smul v := by change (1 : ℂ).re • v + (1 : ℂ).im • J.J v = v; simp
  mul_smul z w v := by
    change (z * w).re • v + (z * w).im • J.J v =
      z.re • (w.re • v + w.im • J.J v) + z.im • J.J (w.re • v + w.im • J.J v)
    rw [map_add, map_smul, map_smul, J.sq, Complex.mul_re, Complex.mul_im]
    module
  smul_zero z := by change z.re • (0 : F) + z.im • J.J 0 = 0; simp
  smul_add z u v := by
    change z.re • (u + v) + z.im • J.J (u + v) = z.re • u + z.im • J.J u + (z.re • v + z.im • J.J v)
    rw [map_add]; module
  add_smul z w v := by
    change (z + w).re • v + (z + w).im • J.J v = z.re • v + z.im • J.J v + (w.re • v + w.im • J.J v)
    rw [Complex.add_re, Complex.add_im]; module
  zero_smul v := by change (0 : ℂ).re • v + (0 : ℂ).im • J.J v = 0; simp

/-- **The complex inner product space** `(F, J)`, with `⟨u, v⟩ = ⟪u, v⟫ + i ⟪J u, v⟫`. -/
@[reducible] def cx : InnerProductSpace ℂ F :=
  letI := J.module
  { J.module with
    norm_smul_le := fun z v => by
      refine le_of_eq ?_
      change ‖z.re • v + z.im • J.J v‖ = _
      have h1 : ‖z.re • v + z.im • J.J v‖ ^ 2 = (‖z‖ * ‖v‖) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, mul_pow, Complex.sq_norm, Complex.normSq_apply,
          ← real_inner_self_eq_norm_sq v, inner_add_left, inner_add_right, inner_add_right,
          real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          J.isom, J.inner_self_J, real_inner_comm (J.J v) v, J.inner_self_J]
        ring
      exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1
    inner := fun u v => ⟨⟪u, v⟫, ⟪J.J u, v⟫⟩
    norm_sq_eq_re_inner := fun v => (real_inner_self_eq_norm_sq v).symm
    conj_inner_symm := fun u v => by
      refine Complex.ext (real_inner_comm _ _) ?_
      change -⟪J.J v, u⟫ = ⟪J.J u, v⟫
      rw [J.skew v u, neg_neg, real_inner_comm]
    add_left := fun u v w => by
      refine Complex.ext (inner_add_left _ _ _) ?_
      change ⟪J.J (u + v), w⟫ = ⟪J.J u, w⟫ + ⟪J.J v, w⟫
      rw [map_add, inner_add_left]
    smul_left := fun u v z => by
      refine Complex.ext ?_ ?_
      · change ⟪z.re • u + z.im • J.J u, v⟫ = z.re * ⟪u, v⟫ - (-z.im) * ⟪J.J u, v⟫
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring
      · change ⟪J.J (z.re • u + z.im • J.J u), v⟫ = z.re * ⟪J.J u, v⟫ + (-z.im) * ⟪u, v⟫
        rw [map_add, map_smul, map_smul, J.sq, inner_add_left, real_inner_smul_left,
          real_inner_smul_left, inner_neg_left]; ring }

theorem isScalarTower : letI := J.cx; IsScalarTower ℝ ℂ F := by
  let := J.cx
  refine ⟨fun r z v => ?_⟩
  change (r • z).re • v + (r • z).im • J.J v = r • (z.re • v + z.im • J.J v)
  rw [Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]; module

/-- **An orthonormal basis of the form `(b_i, J b_i)`.** -/
theorem exists_basis [FiniteDimensional ℝ F] {m : ℕ} (hm : finrank ℝ F = 2 * m) :
    ∃ b : Basis (Fin 2 × Fin m) ℝ F, (∀ i, J.J (b (0, i)) = b (1, i)) ∧
      ∀ p q, ⟪b p, b q⟫ = if p = q then 1 else 0 := by
  let := J.cx
  have := J.isScalarTower
  have : FiniteDimensional ℂ F := FiniteDimensional.right ℝ ℂ F
  have hm' : finrank ℂ F = m := by
    have := finrank_mul_finrank ℝ ℂ F
    rw [Complex.finrank_real_complex, hm] at this; omega
  let c : OrthonormalBasis (Fin m) ℂ F := (stdOrthonormalBasis ℂ F).reindex (finCongr hm')
  let b := Complex.basisOneI.smulTower c.toBasis
  have h0 : ∀ i, b (0, i) = c i := fun i => by
    rw [Basis.smulTower_apply]; simp
  have h1 : ∀ i, b (1, i) = J.J (c i) := fun i => by
    rw [Basis.smulTower_apply]
    simp only [Complex.coe_basisOneI, Matrix.cons_val_one, OrthonormalBasis.coe_toBasis]
    change Complex.I.re • c i + Complex.I.im • J.J (c i) = _
    simp
  have hc : ∀ i j, (⟨⟪c i, c j⟫, ⟪J.J (c i), c j⟫⟩ : ℂ) = if i = j then 1 else 0 := fun i j =>
    orthonormal_iff_ite.1 c.orthonormal i j
  have hr : ∀ i j, ⟪c i, c j⟫ = if i = j then (1 : ℝ) else 0 := fun i j => by
    have := congrArg Complex.re (hc i j)
    refine this.trans ?_; split_ifs <;> simp
  have hi : ∀ i j, ⟪J.J (c i), c j⟫ = 0 := fun i j => by
    have := congrArg Complex.im (hc i j)
    refine this.trans ?_; split_ifs <;> simp
  refine ⟨b, fun i => by rw [h0, h1], ?_⟩
  rintro ⟨a, i⟩ ⟨a', j⟩
  fin_cases a <;> fin_cases a'
  · change ⟪b (0, i), b (0, j)⟫ = _
    rw [h0, h0, hr]; simp
  · change ⟪b (0, i), b (1, j)⟫ = _
    rw [h0, h1, real_inner_comm, hi]; simp
  · change ⟪b (1, i), b (0, j)⟫ = _
    rw [h0, h1, hi]; simp
  · change ⟪b (1, i), b (1, j)⟫ = _
    rw [h1, h1, J.isom, hr]; simp

/-- **A unitary map is the exponential of a skew-Hermitian one.** -/
theorem exists_log [FiniteDimensional ℝ F] {N : F →L[ℝ] F} (hJ : ∀ v, N (J.J v) = J.J (N v))
    (hN : ∀ u v, ⟪N u, N v⟫ = ⟪u, v⟫) : ∃ X : F →L[ℝ] F, (∀ v, X (J.J v) = J.J (X v)) ∧
      (∀ u v, ⟪X u, v⟫ = -⟪u, X v⟫) ∧ NormedSpace.exp X = N := by
  let := J.cx
  have := J.isScalarTower
  have : FiniteDimensional ℂ F := FiniteDimensional.right ℝ ℂ F
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hsm : ∀ (z : ℂ) (v : F), z • v = z.re • v + z.im • J.J v := fun _ _ => rfl
  have hin : ∀ u v : F, inner ℂ u v = (⟨⟪u, v⟫, ⟪J.J u, v⟫⟩ : ℂ) := fun _ _ => rfl
  let N' : F →L[ℂ] F := ⟨{ N.toLinearMap.toAddMonoidHom with
    map_smul' := fun z v => by
      change N (z • v) = z • N v
      rw [hsm, hsm, map_add, map_smul, map_smul, hJ] }, N.continuous⟩
  have hNa : ∀ v, N' v = N v := fun _ => rfl
  have hstar : star N' * N' = 1 := by
    refine ContinuousLinearMap.ext fun v => ext_inner_right ℂ fun w => ?_
    change inner ℂ ((ContinuousLinearMap.adjoint N') (N' v)) w = inner ℂ v w
    rw [ContinuousLinearMap.adjoint_inner_left, hin, hin, hNa, hNa, ← hJ, hN, hN]
  have hU : N' ∈ unitary (F →L[ℂ] F) := by
    refine ⟨hstar, ?_⟩
    have h1 : (star N').toLinearMap * N'.toLinearMap = 1 := congrArg ContinuousLinearMap.toLinearMap hstar
    have h2 := mul_eq_one_comm.1 h1
    exact ContinuousLinearMap.coe_injective h2
  have hNn : IsStarNormal N' := ⟨hU.1.trans hU.2.symm⟩
  have hfin : (spectrum ℂ N').Finite := by
    let e : (F →ₗ[ℂ] F) ≃ₐ[ℂ] (F →L[ℂ] F) := Module.End.toContinuousLinearMap F
    have h1 : spectrum ℂ N' = spectrum ℂ N'.toLinearMap := AlgEquiv.spectrum_eq e N'.toLinearMap
    rw [h1]
    refine (Module.End.finite_hasEigenvalue (f := N'.toLinearMap)).subset fun z hz => ?_
    exact Module.End.hasEigenvalue_iff_mem_spectrum.2 hz
  let f : ℂ → ℂ := fun z => (z.arg : ℂ) * Complex.I
  have hf : ContinuousOn f (spectrum ℂ N') := hfin.continuousOn f
  let X' : F →L[ℂ] F := cfc f N'
  have hexp : NormedSpace.exp X' = N' := by
    rw [← CFC.complex_exp_eq_normedSpace_exp (a := X') (ha := cfc_predicate f N'),
      ← cfc_comp Complex.exp f N' (hg := Complex.continuous_exp.continuousOn) (hf := hf)]
    conv_rhs => rw [← cfc_id ℂ N']
    refine cfc_congr fun z hz => ?_
    have hz1 : ‖z‖ = 1 := by
      have := spectrum.norm_eq_one_of_unitary hU hz; exact this
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [hz1, Complex.ofReal_one, one_mul] at this
    exact this
  have hskew : star X' = -X' := by
    change star (cfc f N') = -cfc f N'
    rw [← cfc_star, ← cfc_neg]
    refine cfc_congr fun z _ => ?_
    change star ((z.arg : ℂ) * Complex.I) = -((z.arg : ℂ) * Complex.I)
    simp
  let ρ : (F →L[ℂ] F) →L[ℝ] (F →L[ℝ] F) := ContinuousLinearMap.restrictScalarsL ℂ F F ℝ ℝ
  refine ⟨ρ X', fun v => ?_, fun u v => ?_, ?_⟩
  · have h1 : ∀ w : F, J.J w = Complex.I • w := fun w => by rw [hsm]; simp
    rw [h1, h1]; exact X'.map_smul _ _
  · have h1 : inner ℂ (X' u) v = inner ℂ u ((star X') v) := by
      change _ = inner ℂ u ((ContinuousLinearMap.adjoint X') v)
      rw [ContinuousLinearMap.adjoint_inner_right]
    rw [hskew] at h1
    have h2 := congrArg Complex.re h1
    change ⟪X' u, v⟫ = ⟪u, -(X' v)⟫ at h2
    rw [inner_neg_right] at h2; exact h2
  · let ρ' : (F →L[ℂ] F) →+* (F →L[ℝ] F) :=
      { toFun := ρ, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
    let _ : NormedAlgebra ℚ (F →L[ℂ] F) := NormedAlgebra.restrictScalars ℚ ℂ _
    let _ : Algebra ℚ (F →L[ℝ] F) := Algebra.restrictScalars ℚ ℝ _
    have h1 := NormedSpace.map_exp ρ' ρ.continuous X'
    change ρ (NormedSpace.exp X') = NormedSpace.exp (ρ X') at h1
    rw [← h1, hexp]; rfl

/-- **Unitary paths**: for a unitary `N` there is a smooth path `u` of unitary maps with `u(t + 1) = N u(t)`. -/
theorem exists_unitary_path [FiniteDimensional ℝ F] {N : F →L[ℝ] F} (hJ : ∀ v, N (J.J v) = J.J (N v))
    (hN : ∀ u v, ⟪N u, N v⟫ = ⟪u, v⟫) : ∃ u : ℝ → F →L[ℝ] F, ContDiff ℝ ∞ u ∧
      (∀ t v, u t (J.J v) = J.J (u t v)) ∧ (∀ t v w, ⟪u t v, u t w⟫ = ⟪v, w⟫) ∧
      ∀ t v, u (t + 1) v = N (u t v) := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  obtain ⟨X, h1, h2, h3⟩ := J.exists_log hJ hN
  let _ : NormedAlgebra ℚ (F →L[ℝ] F) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) (X * NormedSpace.exp (t • X)) t :=
    fun t => hasDerivAt_exp_smul_const' X t
  refine ⟨fun t => NormedSpace.exp (t • X), ?_, fun t v => ?_, fun t v w => ?_, fun t v => ?_⟩
  · have h4 : ContDiff ℝ ∞ (NormedSpace.exp : (F →L[ℝ] F) → F →L[ℝ] F) :=
      contDiff_iff_contDiffAt.2 fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
    exact h4.comp (contDiff_id.smul contDiff_const)
  · have h4 : Commute (t • X) J.J :=
      (show Commute X J.J from ContinuousLinearMap.ext h1).smul_left t
    exact congrArg (fun L : F →L[ℝ] F => L v) h4.exp_left.eq
  · have h4 : ∀ s : ℝ, HasDerivAt
        (fun s : ℝ => ⟪NormedSpace.exp (s • X) v, NormedSpace.exp (s • X) w⟫) 0 s := fun s => by
      have a1 := (hd s).clm_apply (hasDerivAt_const s v)
      have a2 := (hd s).clm_apply (hasDerivAt_const s w)
      refine (a1.inner ℝ a2).congr_deriv ?_
      simp only [map_zero, add_zero]
      change ⟪_, X _⟫ + ⟪X _, _⟫ = 0
      rw [h2]; exact add_neg_cancel _
    have h5 := is_const_of_deriv_eq_zero (fun s => (h4 s).differentiableAt) (fun s => (h4 s).deriv) t 0
    refine h5.trans ?_
    simp
  · have h4 : NormedSpace.exp ((t + 1) • X) = N * NormedSpace.exp (t • X) := by
      rw [add_smul, one_smul, add_comm, NormedSpace.exp_add_of_commute ((Commute.refl X).smul_right t), h3]
    exact congrArg (fun L : F →L[ℝ] F => L v) h4

/-- **Unitary equivalence** of `(F, J)` with a space `W` with `J'`, `ω` compatible. -/
theorem exists_unitary_equiv [FiniteDimensional ℝ F] {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] {J' : W →ₗ[ℝ] W} (hsq : ∀ v, J' (J' v) = -v) {w : W →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    (hskew : ∀ u v, w u v = -w v u) (hsymm : ∀ u v, w u (J' v) = w v (J' u)) (hpos : ∀ v, v ≠ 0 → 0 < w v (J' v)) {m : ℕ}
    (hF : finrank ℝ F = 2 * m) (hW : finrank ℝ W = 2 * m) :
    ∃ A : F ≃ₗ[ℝ] W, (∀ v, A (J.J v) = J' (A v)) ∧ ∀ u v, w (A u) (J' (A v)) = ⟪u, v⟫ := by
  let core : InnerProductSpace.Core ℝ W :=
    { inner := fun u v => w u (J' v)
      conj_inner_symm := fun u v => hsymm v u
      re_inner_nonneg := fun v => by
        by_cases h : v = 0
        · subst h
          change 0 ≤ w 0 (J' 0)
          simp
        · exact (hpos v h).le
      add_left := fun u v z => by
        change w (u + v) (J' z) = w u (J' z) + w v (J' z)
        simp
      smul_left := fun u v r => by
        change w (r • u) (J' v) = r * w u (J' v)
        simp
      definite := fun v hv => by
        by_contra h
        exact (hpos v h).ne' hv }
  let _ : NormedAddCommGroup W := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ W := InnerProductSpace.ofCore core.toCore
  have hin : ∀ u v : W, ⟪u, v⟫ = w u (J' v) := fun _ _ => rfl
  let K : ComplexStr W :=
    { J := LinearMap.toContinuousLinearMap J'
      sq := hsq
      skew := fun u v => by
        change w (J' u) (J' v) = -(w u (J' (J' v)))
        rw [hsymm, hsq, hsq, map_neg, map_neg, neg_neg, ← hskew] }
  obtain ⟨b, b1, b2⟩ := J.exists_basis hF
  obtain ⟨c, c1, c2⟩ := K.exists_basis hW
  let A : F ≃ₗ[ℝ] W := b.equiv c (Equiv.refl _)
  have hA : ∀ p, A (b p) = c p := fun p => b.equiv_apply p c (Equiv.refl _)
  have e1 : A.toLinearMap ∘ₗ J.J.toLinearMap = J' ∘ₗ A.toLinearMap := b.ext fun p => by
    have c1' : ∀ i, J' (c (0, i)) = c (1, i) := c1
    obtain ⟨a, i⟩ := p
    fin_cases a
    · change A (J.J (b (0, i))) = J' (A (b (0, i)))
      rw [b1, hA, hA, c1']
    · change A (J.J (b (1, i))) = J' (A (b (1, i)))
      rw [← b1, J.sq, map_neg, hA, b1, hA, ← c1', hsq]
  let g₁ : F →ₗ[ℝ] F →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun u v => ⟪u, v⟫) inner_add_left
    (fun c u v => real_inner_smul_left u v c) inner_add_right (fun c u v => real_inner_smul_right u v c)
  let g₂ : W →ₗ[ℝ] W →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun u v => ⟪u, v⟫) inner_add_left
    (fun c u v => real_inner_smul_left u v c) inner_add_right (fun c u v => real_inner_smul_right u v c)
  have e2 : g₂.compl₁₂ A.toLinearMap A.toLinearMap = g₁ := b.ext fun p => b.ext fun q => by
    change ⟪A (b p), A (b q)⟫ = ⟪b p, b q⟫
    rw [hA, hA, b2, c2]
  exact ⟨A, fun v => LinearMap.congr_fun e1 v, fun u v =>
    LinearMap.congr_fun (LinearMap.congr_fun e2 u) v⟩

end ComplexStr

end SFT
