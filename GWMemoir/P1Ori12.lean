import Polyfold.Chapter6.ChartTransfer
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# The complex orientation of a determinant line

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(p. 101: `∂̄_J` has a natural orientation), read through the 2021 book, Definitions 6.4.1, 6.4.2
(the determinant `det(T) = λ(ker T) ⊗ λ*(coker T)` and its orientations) and the conjugation of
determinants `conjDet` of `Polyfold.Chapter6.ChartTransfer`.

The natural orientation of the memoir comes from complex linear algebra: the linearizations of
`∂̄_J` are complex linear up to compact operators, and the determinant line of a complex linear
Fredholm operator carries the orientation given by its complex kernel and cokernel.  This file is
the linear algebra of that step.

A complex structure on a real vector space `V` is `J : V → V` with `J² = -1`.

* For `V` finite-dimensional, a *complex basis* `c₁, …, cₙ` (`P1orcBasis`: the real family
  `(c₁, Jc₁, …, cₙ, Jcₙ)` (`p1orcRe`) is a basis) exists (`p1orc_exists_basis`), and the wedges
  of the real families of any two complex bases differ by a positive factor
  (`p1orc_wedge_eq_pos_smul`): the change of basis commutes with `J`, so its real determinant is
  `|det_ℂ|² > 0` (`p1orc_det_nonneg`).  This gives **`p1orcRay`**, the complex orientation of
  `λ(V)` (`p1orcRay_eq`: it is the ray of the wedge of the real family of any complex basis).
* **`p1orcRay_map`**: an isomorphism commuting with the complex structures carries the complex
  orientation to the complex orientation.
* **`p1orc_conj_reverses`**: complex conjugation of `ℂ`, which anticommutes with `J = i`, carries
  the complex orientation of `ℂ` to the opposite one.  For the orientations of a Fredholm
  section on a polyfold this is the reason why the fibre maps of the bundle transitions must
  commute with the complex structures for the complex orientations to be invariant.
* For a linear map `T : E → F` commuting with complex structures `J_E`, `J_F`, with
  finite-dimensional kernel and cokernel, `J_E` and `J_F` induce complex structures on `ker T` and
  `coker T` (`p1orcKerJ`, `p1orcCokJ`), and **`p1orcDet`** is the complex orientation of
  `det(T) = λ(ker T) ⊗ λ*(coker T)`; `p1orcDet_eq` computes it from complex bases.
* **`p1orcDet_conj`**: for a conjugation `S' ∘ A = Γ ∘ S` of bounded operators by isomorphisms
  `A`, `Γ` commuting with the complex structures, `conjDet A Γ` carries the complex orientation
  of `det(S)` to the complex orientation of `det(S')`.
-/

open Module TensorProduct

noncomputable section

namespace GWMemoir

open Polyfold

/-! ## 1. Complex structures and the sign of complex linear maps -/

section Space

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The `ℝ`-algebra map `ℂ → End_ℝ(V)` with `i ↦ J`, for `J² = -1`. -/
def p1orcAlg (J : Module.End ℝ V) (hJ : J * J = -1) : ℂ →ₐ[ℝ] Module.End ℝ V :=
  Complex.lift ⟨J, hJ⟩

theorem p1orcAlg_apply (J : Module.End ℝ V) (hJ : J * J = -1) (z : ℂ) (v : V) :
    p1orcAlg J hJ z v = z.re • v + z.im • J v := by
  simp [p1orcAlg, Complex.lift_apply, Complex.liftAux_apply, Algebra.smul_def]

/-- `J (J v) = -v`. -/
theorem p1orc_J_J {J : Module.End ℝ V} (hJ : J * J = -1) (v : V) : J (J v) = -v := by
  have := congrArg (fun A : Module.End ℝ V => A v) hJ
  simpa using this

/-- The complex vector space `(V, J)`: `(a + bi) v = a v + b J v`. -/
abbrev p1orcMod (J : Module.End ℝ V) (hJ : J * J = -1) : Module ℂ V :=
  Module.compHom V (p1orcAlg J hJ : ℂ →+* Module.End ℝ V)

theorem p1orc_isScalarTower (J : Module.End ℝ V) (hJ : J * J = -1) :
    letI := p1orcMod J hJ
    IsScalarTower ℝ ℂ V := by
  let _ := p1orcMod J hJ
  exact ⟨fun r z v => by
    change p1orcAlg J hJ (r • z) v = r • p1orcAlg J hJ z v
    rw [map_smul]; rfl⟩

/-- **A real linear map commuting with a complex structure has nonnegative determinant**: it is
complex linear for `(V, J)`, and `det_ℝ f = |det_ℂ f|²` (`LinearMap.det_restrictScalars`). -/
theorem p1orc_det_nonneg [FiniteDimensional ℝ V] {J : Module.End ℝ V} (hJ : J * J = -1)
    (f : V →ₗ[ℝ] V) (hf : ∀ v, f (J v) = J (f v)) : 0 ≤ LinearMap.det f := by
  let _ := p1orcMod J hJ
  have := p1orc_isScalarTower J hJ
  let g : V →ₗ[ℂ] V :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun z v => by
        change f (p1orcAlg J hJ z v) = p1orcAlg J hJ z (f v)
        rw [p1orcAlg_apply, p1orcAlg_apply, map_add, map_smul, map_smul, hf] }
  have hg : g.restrictScalars ℝ = f := LinearMap.ext fun _ => rfl
  rw [← hg, LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
  exact Complex.normSq_nonneg _

/-! ## 2. Complex bases and the complex orientation -/

/-- **The real family of a complex family**: `(c₁, J c₁, …, cₙ, J cₙ)`. -/
def p1orcRe (J : Module.End ℝ V) {n : ℕ} (c : Fin n → V) : Fin (n * 2) → V :=
  fun i => (J ^ ((finProdFinEquiv.symm i).2 : ℕ)) (c (finProdFinEquiv.symm i).1)

theorem p1orcRe_apply (J : Module.End ℝ V) {n : ℕ} (c : Fin n → V) (j : Fin n) (k : Fin 2) :
    p1orcRe J c (finProdFinEquiv (j, k)) = (J ^ (k : ℕ)) (c j) := by
  simp [p1orcRe]

/-- **A complex basis** for `J`: `n` vectors whose real family `(c₁, J c₁, …, cₙ, J cₙ)` is
linearly independent, with `2n = dim_ℝ V`. -/
structure P1orcBasis (J : Module.End ℝ V) {n : ℕ} (c : Fin n → V) : Prop where
  li : LinearIndependent ℝ (p1orcRe J c)
  card : n * 2 = finrank ℝ V

/-- In `(V, J)`, `1 • v = v` and `i • v = J v`: the basis `(1, i)` of `ℂ` over `ℝ` acts by
`J^k`. -/
theorem p1orc_basisOneI_smul (J : Module.End ℝ V) (hJ : J * J = -1) (k : Fin 2) (v : V) :
    (letI := p1orcMod J hJ; Complex.basisOneI k • v) = (J ^ (k : ℕ)) v := by
  change p1orcAlg J hJ (Complex.basisOneI k) v = _
  fin_cases k
  · simp [Complex.coe_basisOneI]
  · simp [Complex.coe_basisOneI, p1orcAlg_apply]

/-- **A complex basis exists** on a finite-dimensional space with a complex structure: a basis of
`(V, J)` over `ℂ`. -/
theorem p1orc_exists_basis [FiniteDimensional ℝ V] {J : Module.End ℝ V} (hJ : J * J = -1) :
    ∃ n, ∃ c : Fin n → V, P1orcBasis J c := by
  let _ := p1orcMod J hJ
  have := p1orc_isScalarTower J hJ
  have : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  set b := Module.finBasis ℂ V
  set u := (Complex.basisOneI.smulTower' b).reindex finProdFinEquiv
  have hu : ⇑u = p1orcRe J b := by
    funext i
    obtain ⟨⟨j, k⟩, rfl⟩ := finProdFinEquiv.surjective i
    rw [p1orcRe_apply, Basis.reindex_apply, Equiv.symm_apply_apply, Basis.smulTower'_apply]
    exact p1orc_basisOneI_smul J hJ k (b j)
  refine ⟨_, b, ?_, ?_⟩
  · rw [← hu]; exact u.linearIndependent
  · rw [Module.finrank_eq_card_basis u, Fintype.card_fin]

/-- **Two complex bases have real families with positively proportional wedges**: the real linear
map `f` taking the real family of `c` to that of `c'` commutes with `J`, so
`det f = |det_ℂ f|² > 0`. -/
theorem p1orc_wedge_eq_pos_smul [FiniteDimensional ℝ V] {J : Module.End ℝ V} (hJ : J * J = -1)
    {n m : ℕ} {c : Fin n → V} {c' : Fin m → V} (hc : P1orcBasis J c) (hc' : P1orcBasis J c') :
    ∃ t : ℝ, 0 < t ∧ wedge (p1orcRe J c') hc'.2 = t • wedge (p1orcRe J c) hc.2 := by
  obtain rfl : n = m := by have := hc.2.trans hc'.2.symm; omega
  set u := basisOfLinearIndependentOfCardEqFinrank' (p1orcRe J c) hc.1
    (by rw [Fintype.card_fin]; exact hc.2)
  have hu : ⇑u = p1orcRe J c := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  set f := u.constr ℝ (p1orcRe J c')
  have hfu : ⇑f ∘ ⇑u = p1orcRe J c' := funext fun i => u.constr_basis ℝ _ i
  have hfJ : ∀ v, f (J v) = J (f v) := by
    have key : f ∘ₗ J = J ∘ₗ f := by
      refine u.ext fun i => ?_
      obtain ⟨⟨j, k⟩, rfl⟩ := finProdFinEquiv.surjective i
      have hf1 : ∀ k' : Fin 2, f ((J ^ (k' : ℕ)) (c j)) = (J ^ (k' : ℕ)) (c' j) := by
        intro k'
        rw [← p1orcRe_apply, ← p1orcRe_apply, ← hu]
        exact congrFun hfu _
      simp only [LinearMap.comp_apply, hu, p1orcRe_apply]
      fin_cases k
      · have h0 := hf1 0
        have h1 := hf1 1
        simp only [Fin.isValue, Fin.val_one, pow_one, Fin.val_zero, pow_zero,
          Module.End.one_apply] at h0 h1
        simp [h0, h1]
      · have h0 := hf1 0
        have h1 := hf1 1
        simp only [Fin.isValue, Fin.val_one, pow_one, Fin.val_zero, pow_zero,
          Module.End.one_apply] at h0 h1
        simp only [pow_one]
        rw [p1orc_J_J hJ, map_neg, h0, h1, p1orc_J_J hJ]
    exact fun v => LinearMap.congr_fun key v
  have hw : wedge (p1orcRe J c') hc'.2 = LinearMap.det f • wedge (p1orcRe J c) hc.2 := by
    have hdet : u.det (p1orcRe J c') = LinearMap.det f := by
      rw [← hfu, Basis.det_comp, Basis.det_self, mul_one]
    have e := wedge_eq_det_smul' u (p1orcRe J c') hc.2
    rw [hdet] at e
    rw [e]
    congr 1
    exact congrArg (fun w => wedge w hc.2) hu
  refine ⟨LinearMap.det f, lt_of_le_of_ne (p1orc_det_nonneg hJ f hfJ) fun h0 => ?_, hw⟩
  rw [← h0, zero_smul] at hw
  exact (wedge_ne_zero_iff hc'.2).2 hc'.1 hw

/-- **The complex orientation of `λ(V)`** for a complex structure `J`: the ray of
`c₁ ∧ J c₁ ∧ … ∧ cₙ ∧ J cₙ` for a complex basis `c`. -/
def p1orcRay [FiniteDimensional ℝ V] (J : Module.End ℝ V) (hJ : J * J = -1) :
    Module.Ray ℝ (maxPow V) :=
  rayOfNeZero ℝ (wedge (p1orcRe J (p1orc_exists_basis hJ).choose_spec.choose)
      (p1orc_exists_basis hJ).choose_spec.choose_spec.2)
    ((wedge_ne_zero_iff _).2 (p1orc_exists_basis hJ).choose_spec.choose_spec.1)

/-- **`p1orcRay` is the ray of the wedge of the real family of any complex basis.** -/
theorem p1orcRay_eq [FiniteDimensional ℝ V] {J : Module.End ℝ V} (hJ : J * J = -1) {n : ℕ}
    {c : Fin n → V} (hc : P1orcBasis J c) :
    p1orcRay J hJ = rayOfNeZero ℝ (wedge (p1orcRe J c) hc.2) ((wedge_ne_zero_iff _).2 hc.1) := by
  obtain ⟨t, ht, e⟩ := p1orc_wedge_eq_pos_smul hJ (p1orc_exists_basis hJ).choose_spec.choose_spec
    hc
  rw [p1orcRay, ray_eq_iff, e]
  exact SameRay.sameRay_pos_smul_right _ ht

/-- A nonzero vector `w` is a positive multiple of the chosen vector of its ray. -/
theorem p1orc_someVector {L : Type*} [AddCommGroup L] [Module ℝ L] {w : L} (hw : w ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ w = t • (rayOfNeZero ℝ w hw).someVector := by
  have hs := (rayOfNeZero ℝ w hw).someVector_ne_zero
  have hr : SameRay ℝ (rayOfNeZero ℝ w hw).someVector w := by
    have := (rayOfNeZero ℝ w hw).someVector_ray
    rw [ray_eq_iff] at this
    exact this
  obtain ⟨r₁, r₂, h₁, h₂, e⟩ := hr.exists_pos hs hw
  refine ⟨r₁ / r₂, div_pos h₁ h₂, ?_⟩
  rw [div_eq_mul_inv, mul_comm, mul_smul, e, smul_smul, inv_mul_cancel₀ h₂.ne', one_smul]

/-! ## 3. Complex linear isomorphisms -/

variable {V' : Type*} [AddCommGroup V'] [Module ℝ V']

/-- `Φ ∘ J^k = J'^k ∘ Φ` for `Φ ∘ J = J' ∘ Φ`. -/
theorem p1orc_map_pow {J : Module.End ℝ V} {J' : Module.End ℝ V'} (Φ : V →ₗ[ℝ] V')
    (hΦ : ∀ v, Φ (J v) = J' (Φ v)) (k : ℕ) (v : V) : Φ ((J ^ k) v) = (J' ^ k) (Φ v) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, hΦ]

/-- `Φ` maps the real family of `c` to the real family of `Φ ∘ c`. -/
theorem p1orcRe_map {J : Module.End ℝ V} {J' : Module.End ℝ V'} (Φ : V →ₗ[ℝ] V')
    (hΦ : ∀ v, Φ (J v) = J' (Φ v)) {n : ℕ} (c : Fin n → V) :
    ⇑Φ ∘ p1orcRe J c = p1orcRe J' (⇑Φ ∘ c) :=
  funext fun _ => p1orc_map_pow Φ hΦ _ _

/-- An isomorphism commuting with the complex structures maps complex bases to complex bases. -/
theorem p1orcBasis_map {J : Module.End ℝ V} {J' : Module.End ℝ V'} (Φ : V ≃ₗ[ℝ] V')
    (hΦ : ∀ v, Φ (J v) = J' (Φ v)) {n : ℕ} {c : Fin n → V} (hc : P1orcBasis J c) :
    P1orcBasis J' (⇑Φ ∘ c) := by
  refine ⟨?_, hc.2.trans Φ.finrank_eq⟩
  have e : p1orcRe J' (⇑Φ ∘ c) = ⇑Φ ∘ p1orcRe J c :=
    funext fun i => (p1orc_map_pow (Φ : V →ₗ[ℝ] V') hΦ _ _).symm
  rw [e]
  exact hc.1.map' (Φ : V →ₗ[ℝ] V') Φ.ker

/-- **An isomorphism commuting with the complex structures carries the complex orientation to
the complex orientation**: `λ(Φ)` maps `p1orcRay J` to `p1orcRay J'`. -/
theorem p1orcRay_map [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] {J : Module.End ℝ V}
    {J' : Module.End ℝ V'} (hJ : J * J = -1) (hJ' : J' * J' = -1) (Φ : V ≃ₗ[ℝ] V')
    (hΦ : ∀ v, Φ (J v) = J' (Φ v)) :
    Module.Ray.map (maxPowEquiv Φ) (p1orcRay J hJ) = p1orcRay J' hJ' := by
  obtain ⟨n, c, hc⟩ := p1orc_exists_basis hJ
  rw [p1orcRay_eq hJ hc, Module.Ray.map_apply, p1orcRay_eq hJ' (p1orcBasis_map Φ hΦ hc),
    ray_eq_iff, maxPowEquiv_wedge]
  have e : ⇑Φ ∘ p1orcRe J c = p1orcRe J' (⇑Φ ∘ c) := p1orcRe_map (Φ : V →ₗ[ℝ] V') hΦ c
  rw [show wedge (⇑Φ ∘ p1orcRe J c) (hc.2.trans Φ.finrank_eq) =
      wedge (p1orcRe J' (⇑Φ ∘ c)) (p1orcBasis_map Φ hΦ hc).2 from by rw [e]]

end Space

/-! ## 4. Complex conjugation reverses the complex orientation -/

section Conj

/-- Multiplication by `i` on `ℂ`, as a real linear map. -/
def p1orcJC : Module.End ℝ ℂ := LinearMap.mulLeft ℝ Complex.I

theorem p1orcJC_apply (z : ℂ) : p1orcJC z = Complex.I * z := rfl

theorem p1orcJC_sq : p1orcJC * p1orcJC = -1 :=
  LinearMap.ext fun z => by simp [p1orcJC_apply, ← mul_assoc]

/-- `(1)` is a complex basis of `ℂ` for `J = i`, with real family `(1, i)`. -/
theorem p1orcRe_one : p1orcRe p1orcJC ![(1 : ℂ)] = ⇑Complex.basisOneI := by
  funext i
  obtain ⟨⟨j, k⟩, rfl⟩ := finProdFinEquiv.surjective i
  rw [p1orcRe_apply]
  fin_cases j; fin_cases k
  · simp [Complex.coe_basisOneI]; rfl
  · simp [Complex.coe_basisOneI, p1orcJC_apply]; rfl

theorem p1orcBasis_one : P1orcBasis p1orcJC ![(1 : ℂ)] :=
  ⟨by rw [p1orcRe_one]; exact Complex.basisOneI.linearIndependent, by
    rw [Complex.finrank_real_complex]⟩

/-- **Complex conjugation reverses the complex orientation of `ℂ`**: it anticommutes with `i`,
and its real determinant is `-1` (`Complex.det_conjAe`). -/
theorem p1orc_conj_reverses :
    Module.Ray.map (maxPowEquiv Complex.conjAe.toLinearEquiv) (p1orcRay p1orcJC p1orcJC_sq) =
      -p1orcRay p1orcJC p1orcJC_sq := by
  rw [p1orcRay_eq p1orcJC_sq p1orcBasis_one, Module.Ray.map_apply, neg_rayOfNeZero, ray_eq_iff,
    maxPowEquiv_wedge]
  set u : Basis (Fin (1 * 2)) ℝ ℂ := Complex.basisOneI
  have hu : ⇑u = p1orcRe p1orcJC ![(1 : ℂ)] := p1orcRe_one.symm
  have e := wedge_eq_det_smul' u (⇑Complex.conjAe.toLinearEquiv.toLinearMap ∘ ⇑u)
    p1orcBasis_one.2
  rw [Basis.det_comp, Basis.det_self, mul_one, Complex.det_conjAe, hu] at e
  have e' : (⇑Complex.conjAe.toLinearEquiv ∘ p1orcRe p1orcJC ![(1 : ℂ)]) =
      ⇑Complex.conjAe.toLinearEquiv.toLinearMap ∘ p1orcRe p1orcJC ![(1 : ℂ)] := rfl
  rw [e', e]
  have key : ∀ x : maxPow ℂ, SameRay ℝ ((-1 : ℝ) • x) (-x) := fun x => by
    have h : (-1 : ℝ) • x = -x := neg_one_smul ℝ x
    rw [h]
  exact key _

end Conj

/-! ## 5. The complex orientation of the determinant of a complex linear map -/

section Det

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {JE : Module.End ℝ E} {JF : Module.End ℝ F}

/-- **The complex structure of `ker T`** for `T ∘ J_E = J_F ∘ T`: the restriction of `J_E`. -/
def p1orcKerJ (T : E →ₗ[ℝ] F) (hT : ∀ v, T (JE v) = JF (T v)) :
    Module.End ℝ (LinearMap.ker T) :=
  JE.restrict fun v hv => by rw [LinearMap.mem_ker] at hv ⊢; rw [hT, hv, map_zero]

theorem p1orcKerJ_apply (T : E →ₗ[ℝ] F) (hT : ∀ v, T (JE v) = JF (T v))
    (v : LinearMap.ker T) : (p1orcKerJ T hT v : E) = JE v := rfl

theorem p1orcKerJ_sq (T : E →ₗ[ℝ] F) (hT : ∀ v, T (JE v) = JF (T v)) (hJE : JE * JE = -1) :
    p1orcKerJ T hT * p1orcKerJ T hT = -1 := by
  ext v
  simp [p1orcKerJ_apply, p1orc_J_J hJE]

/-- **The complex structure of `coker T = F / im T`**: the map induced by `J_F`. -/
def p1orcCokJ (T : E →ₗ[ℝ] F) (hT : ∀ v, T (JE v) = JF (T v)) :
    Module.End ℝ (F ⧸ LinearMap.range T) :=
  (LinearMap.range T).mapQ (LinearMap.range T) JF fun y hy => by
    obtain ⟨v, rfl⟩ := hy
    exact ⟨JE v, hT v⟩

theorem p1orcCokJ_mk (T : E →ₗ[ℝ] F) (hT : ∀ v, T (JE v) = JF (T v)) (y : F) :
    p1orcCokJ T hT (Submodule.Quotient.mk y) = Submodule.Quotient.mk (JF y) := rfl

theorem p1orcCokJ_sq (T : E →ₗ[ℝ] F) (hT : ∀ v, T (JE v) = JF (T v)) (hJF : JF * JF = -1) :
    p1orcCokJ T hT * p1orcCokJ T hT = -1 := by
  ext y
  simp [p1orcCokJ_mk, p1orc_J_J hJF]

variable (T : E →ₗ[ℝ] F) (hT : ∀ v, T (JE v) = JF (T v)) (hJE : JE * JE = -1)
  (hJF : JF * JF = -1) [FiniteDimensional ℝ (LinearMap.ker T)]
  [FiniteDimensional ℝ (F ⧸ LinearMap.range T)]

/-- **The complex orientation of `det(T) = λ(ker T) ⊗ λ*(coker T)`** for `T` commuting with the
complex structures: `o_ker ⊗ o_coker*` for the complex orientations of the kernel and of the
cokernel. -/
def p1orcDet : Module.Ray ℝ (linDet T) :=
  rayOfNeZero ℝ ((p1orcRay (p1orcKerJ T hT) (p1orcKerJ_sq T hT hJE)).someVector ⊗ₜ
      dualVec (p1orcRay (p1orcCokJ T hT) (p1orcCokJ_sq T hT hJF)).someVector)
    (tmul_ne_zero_of_ne_zero (Module.Ray.someVector_ne_zero _)
      (dualVec_ne_zero finrank_maxPow (Module.Ray.someVector_ne_zero _)))

/-- **`p1orcDet` from complex bases**: it is the ray of `(a ∧ J a) ⊗ (d ∧ J d)*` for complex bases
`a` of `ker T` and `d` of `coker T`. -/
theorem p1orcDet_eq {n l : ℕ} {a : Fin n → LinearMap.ker T} {d : Fin l → F ⧸ LinearMap.range T}
    (ha : P1orcBasis (p1orcKerJ T hT) a) (hd : P1orcBasis (p1orcCokJ T hT) d) :
    p1orcDet T hT hJE hJF = rayOfNeZero ℝ
      (wedge (p1orcRe (p1orcKerJ T hT) a) ha.2 ⊗ₜ dualVec (wedge (p1orcRe (p1orcCokJ T hT) d) hd.2))
      (tmul_ne_zero_of_ne_zero ((wedge_ne_zero_iff _).2 ha.1)
        (dualVec_ne_zero finrank_maxPow ((wedge_ne_zero_iff _).2 hd.1))) := by
  have hka := (wedge_ne_zero_iff ha.2).2 ha.1
  have hkd := (wedge_ne_zero_iff hd.2).2 hd.1
  obtain ⟨s, hs, es⟩ := p1orc_someVector hka
  obtain ⟨t, ht, et⟩ := p1orc_someVector hkd
  rw [p1orcDet, ray_eq_iff]
  have e1 := p1orcRay_eq (p1orcKerJ_sq T hT hJE) ha
  have e2 := p1orcRay_eq (p1orcCokJ_sq T hT hJF) hd
  rw [e1, e2]
  conv_rhs => rw [es, et]
  rw [dualVec_smul finrank_maxPow (Module.Ray.someVector_ne_zero _) ht.ne', smul_tmul_smul]
  exact SameRay.sameRay_pos_smul_right _ (mul_pos hs (inv_pos.2 ht))

end Det

/-! ## 6. Conjugation by complex linear isomorphisms -/

section Conjugation

variable {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F']
  {JE : Module.End ℝ E} {JF : Module.End ℝ F} {JE' : Module.End ℝ E'} {JF' : Module.End ℝ F'}

/-- **Conjugation by complex linear isomorphisms preserves the complex orientation of the
determinant** (the linear algebra of the invariance of the natural orientation under morphisms):
for `S' ∘ A = Γ ∘ S` with `S`, `S'` commuting with the complex structures and `A`, `Γ` complex
linear isomorphisms, `conjDet A Γ` carries the complex orientation of `det(S)` to that of
`det(S')`. -/
theorem p1orcDet_conj (A : E ≃L[ℝ] E') (Γ : F ≃L[ℝ] F') (hA : ∀ v, A (JE v) = JE' (A v))
    (hΓ : ∀ y, Γ (JF y) = JF' (Γ y)) {S : E →L[ℝ] F} {S' : E' →L[ℝ] F'}
    (hS : ∀ v, S (JE v) = JF (S v)) (hS' : ∀ v, S' (JE' v) = JF' (S' v))
    (h : ∀ v, S' (A v) = Γ (S v)) (hJE : JE * JE = -1) (hJF : JF * JF = -1)
    (hJE' : JE' * JE' = -1) (hJF' : JF' * JF' = -1)
    [FiniteDimensional ℝ (LinearMap.ker (S : E →ₗ[ℝ] F))]
    [FiniteDimensional ℝ (F ⧸ LinearMap.range (S : E →ₗ[ℝ] F))]
    [FiniteDimensional ℝ (LinearMap.ker (S' : E' →ₗ[ℝ] F'))]
    [FiniteDimensional ℝ (F' ⧸ LinearMap.range (S' : E' →ₗ[ℝ] F'))] :
    Module.Ray.map (conjDet A Γ h) (p1orcDet (S : E →ₗ[ℝ] F) hS hJE hJF) =
      p1orcDet (S' : E' →ₗ[ℝ] F') hS' hJE' hJF' := by
  obtain ⟨n, a, ha⟩ := p1orc_exists_basis (p1orcKerJ_sq (S : E →ₗ[ℝ] F) hS hJE)
  obtain ⟨l, d, hd⟩ := p1orc_exists_basis (p1orcCokJ_sq (S : E →ₗ[ℝ] F) hS hJF)
  have hK : ∀ v, conjKerEquiv A Γ h (p1orcKerJ (S : E →ₗ[ℝ] F) hS v) =
      p1orcKerJ (S' : E' →ₗ[ℝ] F') hS' (conjKerEquiv A Γ h v) := fun v =>
    Subtype.ext (hA v)
  have hC : ∀ y, conjCokerEquiv A Γ h (p1orcCokJ (S : E →ₗ[ℝ] F) hS y) =
      p1orcCokJ (S' : E' →ₗ[ℝ] F') hS' (conjCokerEquiv A Γ h y) := by
    intro y
    induction y using Submodule.Quotient.induction_on with
    | H y => exact congrArg Submodule.Quotient.mk (hΓ y)
  have ha' := p1orcBasis_map (conjKerEquiv A Γ h) hK ha
  have hd' := p1orcBasis_map (conjCokerEquiv A Γ h) hC hd
  rw [p1orcDet_eq _ hS hJE hJF ha hd, Module.Ray.map_apply,
    p1orcDet_eq _ hS' hJE' hJF' ha' hd', ray_eq_iff,
    conjDet_wedge_tmul A Γ h _ ha.2 hd.1 hd.2]
  have eK : ⇑(conjKerEquiv A Γ h) ∘ p1orcRe (p1orcKerJ (S : E →ₗ[ℝ] F) hS) a =
      p1orcRe (p1orcKerJ (S' : E' →ₗ[ℝ] F') hS') (⇑(conjKerEquiv A Γ h) ∘ a) :=
    p1orcRe_map (J := p1orcKerJ (S : E →ₗ[ℝ] F) hS)
      (J' := p1orcKerJ (S' : E' →ₗ[ℝ] F') hS') (conjKerEquiv A Γ h).toLinearMap hK a
  have eC : ⇑(conjCokerEquiv A Γ h) ∘ p1orcRe (p1orcCokJ (S : E →ₗ[ℝ] F) hS) d =
      p1orcRe (p1orcCokJ (S' : E' →ₗ[ℝ] F') hS') (⇑(conjCokerEquiv A Γ h) ∘ d) :=
    p1orcRe_map (J := p1orcCokJ (S : E →ₗ[ℝ] F) hS)
      (J' := p1orcCokJ (S' : E' →ₗ[ℝ] F') hS') (conjCokerEquiv A Γ h).toLinearMap hC d
  rw [show wedge (⇑(conjKerEquiv A Γ h) ∘ p1orcRe (p1orcKerJ (S : E →ₗ[ℝ] F) hS) a)
        (ha.2.trans (conjKerEquiv A Γ h).finrank_eq) =
      wedge (p1orcRe (p1orcKerJ (S' : E' →ₗ[ℝ] F') hS') (⇑(conjKerEquiv A Γ h) ∘ a)) ha'.2
      from by rw [eK],
    show wedge (⇑(conjCokerEquiv A Γ h) ∘ p1orcRe (p1orcCokJ (S : E →ₗ[ℝ] F) hS) d)
        (hd.2.trans (conjCokerEquiv A Γ h).finrank_eq) =
      wedge (p1orcRe (p1orcCokJ (S' : E' →ₗ[ℝ] F') hS') (⇑(conjCokerEquiv A Γ h) ∘ d)) hd'.2
      from by rw [eC]]

end Conjugation

end GWMemoir
