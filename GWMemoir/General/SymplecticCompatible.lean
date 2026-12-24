import GWMemoir.General.JFamilyPath
import GWMemoir.General.ExponentialCharts

/-!
# Compatible almost complex structures exist

The memoir fixes a closed symplectic manifold `(Q, ω)` and an almost complex structure `J` compatible with `ω`, that is, such that
`ω(·, J ·)` is a Riemannian metric (introduction, before Theorem 1.12). It uses without further comment that such structures exist.
Here this is proved, so that the statements about all compatible `J` are statements about a non-empty family.

The proof is the polar decomposition. For a Riemannian metric `b` let `A` be the operator with `b(A v, w) = ω(v, w)`. It is skew, `-A²` is
symmetric and positive, `R` is its positive square root, and `J = A R⁻¹`. In coordinates at a point the square root depends smoothly on the
point: the square `X ↦ X²` is a local diffeomorphism at `R`, because `R H + H R = 0` has only the solution `H = 0`, and a root near `R` is the
positive one.

## Main results

* `eq_zero_of_mul_add_mul_eq_zero`, `exists_sqrt_of_pos`, `exists_polar_of_skew`: the linear algebra;
* `IsPolar`, `IsFormPair.exists_isPolar`, `IsPolar.unique`, `IsPolar.pullback`: the almost complex structure of a symplectic form and a scalar
  product, its uniqueness and naturality;
* `contMDiffAt_of_isPolar`: smooth dependence;
* `exists_isCompatible`: **every closed symplectic manifold has a compatible almost complex structure**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology InnerProductSpace
open Set Function Filter Module

noncomputable section

namespace GWMemoir.General

/-! ## 1. Positive operators -/

section Inner

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
lemma eq_zero_of_forall_inner_basis {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {x : V} (h : ∀ i, ⟪b i, x⟫_ℝ = 0) : x = 0 := by
  rw [← b.sum_repr x]
  exact Finset.sum_eq_zero fun i _ => by rw [b.repr_apply_apply, h, zero_smul]

/-- **`R H + H S = 0` has only the solution `H = 0`** if `R` is symmetric and positive and the quadratic form of `S` is positive. -/
theorem eq_zero_of_mul_add_mul_eq_zero {R S H : V →ₗ[ℝ] V} (hR : R.IsSymmetric) (hRp : ∀ v, v ≠ 0 → 0 < ⟪R v, v⟫_ℝ)
    (hSp : ∀ v, v ≠ 0 → 0 < ⟪S v, v⟫_ℝ) (h : ∀ v, R (H v) + H (S v) = 0) : H = 0 := by
  let b := hR.eigenvectorBasis rfl
  refine LinearMap.ext fun v => eq_zero_of_forall_inner_basis b fun i => ?_
  let u := LinearMap.adjoint H (b i)
  have hu : ∀ w, ⟪H w, b i⟫_ℝ = ⟪w, u⟫_ℝ := fun w => (LinearMap.adjoint_inner_right H w (b i)).symm
  have hb : R (b i) = hR.eigenvalues rfl i • b i := hR.apply_eigenvectorBasis rfl i
  have hbi : b i ≠ 0 := b.orthonormal.ne_zero i
  have hμ : 0 < hR.eigenvalues rfl i := by
    have h1 := hRp _ hbi
    rw [hb, inner_smul_left] at h1
    exact pos_of_mul_pos_left h1 real_inner_self_nonneg
  have h0 : u = 0 := by
    by_contra hne
    have h1 : ⟪R (H u) + H (S u), b i⟫_ℝ = 0 := by rw [h, inner_zero_left]
    rw [inner_add_left, hR, hb, inner_smul_right, hu, hu] at h1
    have h2 := mul_pos hμ (real_inner_self_pos.2 hne)
    have h3 := hSp u hne
    linarith
  have h1 := hu v
  rwa [h0, inner_zero_right, real_inner_comm] at h1

/-- **A symmetric positive operator has a symmetric positive square root.** -/
theorem exists_sqrt_of_pos {T : V →ₗ[ℝ] V} (hT : T.IsSymmetric) (hTp : ∀ v, v ≠ 0 → 0 < ⟪T v, v⟫_ℝ) :
    ∃ R : V →ₗ[ℝ] V, R.IsSymmetric ∧ (∀ v, v ≠ 0 → 0 < ⟪R v, v⟫_ℝ) ∧ R ∘ₗ R = T := by
  let b := hT.eigenvectorBasis rfl
  let μ := hT.eigenvalues rfl
  have hb : ∀ i, T (b i) = μ i • b i := fun i => hT.apply_eigenvectorBasis rfl i
  have hμ : ∀ i, 0 < μ i := fun i => by
    have h1 := hTp _ (b.orthonormal.ne_zero i)
    rw [hb, inner_smul_left] at h1
    exact pos_of_mul_pos_left h1 real_inner_self_nonneg
  let R : V →ₗ[ℝ] V := b.toBasis.constr ℝ fun i => √(μ i) • b i
  have hRb : ∀ i, R (b i) = √(μ i) • b i := fun i => by
    have := b.toBasis.constr_basis ℝ (fun i => √(μ i) • b i) i
    rwa [b.coe_toBasis] at this
  have key : ∀ v i, ⟪b i, R v⟫_ℝ = √(μ i) * ⟪b i, v⟫_ℝ := by
    intro v i
    have h1 : (innerₛₗ ℝ (b i)).comp R = √(μ i) • innerₛₗ ℝ (b i) := by
      refine b.toBasis.ext fun j => ?_
      rw [b.coe_toBasis, LinearMap.comp_apply, hRb]
      simp only [LinearMap.smul_apply, innerₛₗ_apply_apply, inner_smul_right, smul_eq_mul, b.inner_eq_ite]
      split_ifs with hij
      · rw [hij]
      · simp
    simpa using LinearMap.congr_fun h1 v
  have hs : ∀ v w, ⟪R v, w⟫_ℝ = ∑ i, √(μ i) * (⟪b i, v⟫_ℝ * ⟪b i, w⟫_ℝ) := fun v w => by
    rw [← b.sum_inner_mul_inner (R v) w]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm, key]; ring
  refine ⟨R, fun v w => ?_, fun v hv => ?_, b.toBasis.ext fun i => ?_⟩
  · rw [real_inner_comm (R w) v, hs, hs]
    exact Finset.sum_congr rfl fun i _ => by ring
  · rw [hs]
    obtain ⟨i, hi⟩ : ∃ i, ⟪b i, v⟫_ℝ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hv (eq_zero_of_forall_inner_basis b hcon)
    refine Finset.sum_pos' (fun j _ => mul_nonneg (Real.sqrt_nonneg _) (mul_self_nonneg _)) ⟨i, Finset.mem_univ _, ?_⟩
    exact mul_pos (Real.sqrt_pos.2 (hμ i)) (mul_self_pos.2 hi)
  · rw [b.coe_toBasis, LinearMap.comp_apply, hRb, map_smul, hRb, smul_smul, Real.mul_self_sqrt (hμ i).le, hb]

/-- **The polar decomposition of a skew operator** `A = J R`: `J² = -1`, `J` is skew, and `v ↦ ⟨A v, J v⟩` is positive. -/
theorem exists_polar_of_skew {A : V →ₗ[ℝ] V} (hA : ∀ v w, ⟪A v, w⟫_ℝ = -⟪v, A w⟫_ℝ) (hinj : ∀ v, A v = 0 → v = 0) :
    ∃ J : V →ₗ[ℝ] V, (∀ v, J (J v) = -v) ∧ (∀ v w, ⟪J v, w⟫_ℝ = -⟪v, J w⟫_ℝ) ∧ (∀ v w, ⟪A v, J w⟫_ℝ = ⟪A w, J v⟫_ℝ) ∧
      ∀ v, v ≠ 0 → 0 < ⟪A v, J v⟫_ℝ := by
  obtain ⟨R, hR, hRp, hR2⟩ := exists_sqrt_of_pos (T := -(A ∘ₗ A))
    (fun v w => by simp [hA]) (fun v hv => by
      have h1 : A v ≠ 0 := fun h => hv (hinj v h)
      have h2 := hA (A v) v
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, inner_neg_left, h2, neg_neg]
      exact real_inner_self_pos.2 h1)
  have hRR : ∀ v, R (R v) = -A (A v) := fun v => LinearMap.congr_fun hR2 v
  have hcomm : ∀ v, R (A v) = A (R v) := by
    have h := eq_zero_of_mul_add_mul_eq_zero (H := R ∘ₗ A - A ∘ₗ R) hR hRp hRp fun v => by
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, hRR, map_neg]; abel
    exact fun v => sub_eq_zero.1 (LinearMap.congr_fun h v)
  have hRinj : Injective R := (injective_iff_map_eq_zero R).2 fun v hv => by
    by_contra hne
    have := hRp v hne
    rw [hv, inner_zero_left] at this
    exact lt_irrefl _ this
  let e : V ≃ₗ[ℝ] V := LinearEquiv.ofInjectiveEndo R hRinj
  have he : ∀ v, R (e.symm v) = v := fun v => e.apply_symm_apply v
  have hJR : ∀ v, A (e.symm (R v)) = A v := fun v => congrArg A (e.symm_apply_apply v)
  have hsurj : ∀ v, ∃ w, R w = v := fun v => ⟨_, he v⟩
  refine ⟨A ∘ₗ e.symm.toLinearMap, fun v => ?_, fun v w => ?_, fun v w => ?_, fun v hv => ?_⟩
  · obtain ⟨v, rfl⟩ := hsurj v
    obtain ⟨v, rfl⟩ := hsurj v
    change A (e.symm (A (e.symm (R (R v))))) = _
    rw [hJR, ← hcomm, hJR, hRR, neg_neg]
  · obtain ⟨v, rfl⟩ := hsurj v
    obtain ⟨w, rfl⟩ := hsurj w
    change ⟪A (e.symm (R v)), R w⟫_ℝ = -⟪R v, A (e.symm (R w))⟫_ℝ
    rw [hJR, hJR, hA, hR, hcomm]
  · obtain ⟨v, rfl⟩ := hsurj v
    obtain ⟨w, rfl⟩ := hsurj w
    change ⟪A (R v), A (e.symm (R w))⟫_ℝ = ⟪A (R w), A (e.symm (R v))⟫_ℝ
    rw [hJR, hJR, ← hcomm, hR, hcomm, real_inner_comm]
  · obtain ⟨w, rfl⟩ := hsurj v
    change 0 < ⟪A (R w), A (e.symm (R w))⟫_ℝ
    have hw : w ≠ 0 := fun h => hv (by rw [h, map_zero])
    rw [hJR, ← hcomm]
    exact hRp _ fun h => hw (hinj w h)

end Inner

section Core

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (c : InnerProductSpace.Core ℝ V)

/-- `eq_zero_of_mul_add_mul_eq_zero` for a scalar product given as a function. -/
theorem eq_zero_of_mul_core {R S H : V →ₗ[ℝ] V} (hR : ∀ v w, c.inner (R v) w = c.inner v (R w))
    (hRp : ∀ v, v ≠ 0 → 0 < c.inner (R v) v) (hSp : ∀ v, v ≠ 0 → 0 < c.inner (S v) v) (h : ∀ v, R (H v) + H (S v) = 0) : H = 0 := by
  let _ : NormedAddCommGroup V := c.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ V := InnerProductSpace.ofCore c.toCore
  exact eq_zero_of_mul_add_mul_eq_zero hR hRp hSp h

/-- `exists_polar_of_skew` for a scalar product given as a function. -/
theorem exists_polar_core {A : V →ₗ[ℝ] V} (hA : ∀ v w, c.inner (A v) w = -c.inner v (A w)) (hinj : ∀ v, A v = 0 → v = 0) :
    ∃ J : V →ₗ[ℝ] V, (∀ v, J (J v) = -v) ∧ (∀ v w, c.inner (J v) w = -c.inner v (J w)) ∧
      (∀ v w, c.inner (A v) (J w) = c.inner (A w) (J v)) ∧ ∀ v, v ≠ 0 → 0 < c.inner (A v) (J v) := by
  let _ : NormedAddCommGroup V := c.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ V := InnerProductSpace.ofCore c.toCore
  exact exists_polar_of_skew hA hinj

end Core

/-! ## 2. The almost complex structure of a symplectic form and a scalar product -/

section Forms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `σ` is antisymmetric and non-degenerate, `b` is a scalar product. -/
structure IsFormPair (σ b : E →L[ℝ] E →L[ℝ] ℝ) : Prop where
  antisymm : ∀ v w, σ v w = -σ w v
  nondeg : ∀ v, (∀ w, σ v w = 0) → v = 0
  symm : ∀ v w, b v w = b w v
  pos : ∀ v, v ≠ 0 → 0 < b v v

/-- **`J` is the almost complex structure of the pair `(σ, b)`**: `J² = -1`, `J` is skew for `b`, and `σ(·, J ·)` is a scalar product. -/
structure IsPolar (σ b : E →L[ℝ] E →L[ℝ] ℝ) (J : E →L[ℝ] E) : Prop where
  sq : ∀ v, J (J v) = -v
  skew : ∀ v w, b (J v) w = -b v (J w)
  symm : ∀ v w, σ v (J w) = σ w (J v)
  pos : ∀ v, v ≠ 0 → 0 < σ v (J v)

/-- The scalar product `b` as an inner product. -/
abbrev IsFormPair.core {σ b : E →L[ℝ] E →L[ℝ] ℝ} (h : IsFormPair σ b) : InnerProductSpace.Core ℝ E where
  inner v w := b v w
  conj_inner_symm v w := h.symm w v
  re_inner_nonneg v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (h.pos v hv).le
  add_left u v w := by simp
  smul_left v w r := by simp
  definite v hv := by_contra fun hne => (h.pos v hne).ne' hv

variable {σ b : E →L[ℝ] E →L[ℝ] ℝ}

/-- `eq_zero_of_mul_add_mul_eq_zero` for the scalar product `b`. -/
theorem IsFormPair.eq_zero_of_mul (h : IsFormPair σ b) {R S H : E →L[ℝ] E} (hR : ∀ v w, b (R v) w = b v (R w))
    (hRp : ∀ v, v ≠ 0 → 0 < b (R v) v) (hSp : ∀ v, v ≠ 0 → 0 < b (S v) v) (h0 : R * H + H * S = 0) : H = 0 := by
  have key := eq_zero_of_mul_core h.core (R := R.toLinearMap) (S := S.toLinearMap) (H := H.toLinearMap) hR hRp hSp
    fun v => DFunLike.congr_fun h0 v
  exact ContinuousLinearMap.ext fun v => LinearMap.congr_fun key v

/-- The scalar product as an isomorphism onto the dual space. -/
def IsFormPair.dual (h : IsFormPair σ b) : E ≃L[ℝ] (E →L[ℝ] ℝ) :=
  (LinearEquiv.ofInjectiveOfFinrankEq b.toLinearMap ((injective_iff_map_eq_zero b.toLinearMap).2 fun v hv =>
    by_contra fun hne => (h.pos v hne).ne' (DFunLike.congr_fun hv v)) (by
      rw [LinearEquiv.finrank_eq (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).symm]
      exact (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm)).toContinuousLinearEquiv

theorem IsFormPair.coe_dual (h : IsFormPair σ b) : (h.dual : E →L[ℝ] (E →L[ℝ] ℝ)) = b := by ext; rfl

/-- The operator `A` with `b(A v, w) = σ(v, w)`. -/
def formOp (σ b : E →L[ℝ] E →L[ℝ] ℝ) : E →L[ℝ] E := (ContinuousLinearMap.inverse b).comp σ

theorem IsFormPair.formOp_apply (h : IsFormPair σ b) (v w : E) : b (formOp σ b v) w = σ v w := by
  have h1 : ContinuousLinearMap.inverse b = (h.dual.symm : (E →L[ℝ] ℝ) →L[ℝ] E) := by
    rw [← ContinuousLinearMap.inverse_equiv, h.coe_dual]
  have h2 : formOp σ b v = h.dual.symm (σ v) := by rw [formOp, h1]; rfl
  rw [h2]
  exact DFunLike.congr_fun (h.dual.apply_symm_apply (σ v)) w

theorem IsFormPair.isUnit_formOp (h : IsFormPair σ b) : IsUnit (formOp σ b) :=
  isUnit_of_forall_eq_zero fun v hv => h.nondeg v fun w => by rw [← h.formOp_apply, hv]; simp

/-- **The almost complex structure exists.** -/
theorem IsFormPair.exists_isPolar (h : IsFormPair σ b) : ∃ J, IsPolar σ b J := by
  let A : E →ₗ[ℝ] E := formOp σ b
  have hA : ∀ v w, b (A v) w = σ v w := h.formOp_apply
  have key : ∃ J : E →ₗ[ℝ] E, (∀ v, J (J v) = -v) ∧ (∀ v w, b (J v) w = -b v (J w)) ∧ (∀ v w, b (A v) (J w) = b (A w) (J v)) ∧
      ∀ v, v ≠ 0 → 0 < b (A v) (J v) := by
    refine exists_polar_core h.core (A := A) (fun v w => ?_) fun v hv => h.nondeg v fun w => ?_
    · change b (A v) w = -b v (A w)
      rw [h.symm v, hA, hA, h.antisymm]
    · rw [← hA, hv]; simp
  obtain ⟨J, h1, h2, h3, h4⟩ := key
  exact ⟨J.toContinuousLinearMap, h1, h2, fun v w => by rw [← hA, ← hA]; exact h3 v w, fun v hv => by rw [← hA]; exact h4 v hv⟩

variable {J : E →L[ℝ] E}

theorem IsPolar.isLinCompatible (hσ : IsFormPair σ b) (h : IsPolar σ b J) : IsLinCompatible σ J where
  sq := ContinuousLinearMap.ext h.sq
  symp v w := by rw [h.symm, h.sq, map_neg, hσ.antisymm w v, neg_neg]
  pos := h.pos

/-- `R = -J A` is symmetric for `b`, positive, and `R² = -A²`. -/
theorem IsPolar.root (hσ : IsFormPair σ b) (h : IsPolar σ b J) :
    (∀ v w, b ((-(J * formOp σ b)) v) w = σ v (J w)) ∧ -(J * formOp σ b) * -(J * formOp σ b) = -(formOp σ b * formOp σ b) := by
  have h1 : ∀ v w, b ((-(J * formOp σ b)) v) w = σ v (J w) := fun v w => by
    change b (-(J (formOp σ b v))) w = _
    rw [map_neg, neg_apply, h.skew, neg_neg, hσ.formOp_apply]
  have hinj : Injective b := (injective_iff_map_eq_zero b).2 fun v hv =>
    by_contra fun hne => (hσ.pos v hne).ne' (DFunLike.congr_fun hv v)
  have h2 : formOp σ b * J = J * formOp σ b := ContinuousLinearMap.ext fun v => hinj (ContinuousLinearMap.ext fun w => by
    change b (formOp σ b (J v)) w = b (J (formOp σ b v)) w
    rw [hσ.formOp_apply, h.skew, hσ.formOp_apply, hσ.antisymm, h.symm])
  have h3 : J * J = -1 := ContinuousLinearMap.ext h.sq
  refine ⟨h1, ?_⟩
  rw [neg_mul_neg, mul_assoc, ← mul_assoc (formOp σ b), h2, mul_assoc J, ← mul_assoc J J, h3, neg_one_mul]

/-- **The square root is determined**: an operator `S` with positive quadratic form and `S² = -A²` is `-J A`. -/
theorem IsPolar.eq_root (hσ : IsFormPair σ b) (h : IsPolar σ b J) {S : E →L[ℝ] E} (hS : ∀ v, v ≠ 0 → 0 < b (S v) v)
    (hS2 : S * S = -(formOp σ b * formOp σ b)) : S = -(J * formOp σ b) := by
  obtain ⟨h1, h2⟩ := h.root hσ
  refine sub_eq_zero.1 (hσ.eq_zero_of_mul (R := -(J * formOp σ b)) (S := S) (fun v w => ?_) (fun v hv => ?_) hS ?_)
  · rw [h1, hσ.symm v, h1, h.symm]
  · rw [h1]; exact h.pos v hv
  · rw [mul_sub, sub_mul, h2, hS2]; abel

theorem IsFormPair.eq_mul_inverse (hσ : IsFormPair σ b) (J : E →L[ℝ] E) :
    J = J * formOp σ b * Ring.inverse (formOp σ b) := by
  rw [mul_assoc, Ring.mul_inverse_cancel _ hσ.isUnit_formOp, mul_one]

/-- **The almost complex structure is unique.** -/
theorem IsPolar.unique (hσ : IsFormPair σ b) {J' : E →L[ℝ] E} (h : IsPolar σ b J) (h' : IsPolar σ b J') : J = J' := by
  obtain ⟨h1, h2⟩ := h'.root hσ
  have e := h.eq_root hσ (fun v hv => by rw [h1]; exact h'.pos v hv) h2
  rw [hσ.eq_mul_inverse J, hσ.eq_mul_inverse J', neg_injective e]

/-- **Naturality** for isomorphisms `P`. -/
theorem IsPolar.pullback (P : E ≃L[ℝ] E) (h : IsPolar σ b J) :
    IsPolar (σ.bilinearComp (P : E →L[ℝ] E) (P : E →L[ℝ] E)) (b.bilinearComp (P : E →L[ℝ] E) (P : E →L[ℝ] E))
      ((P.symm : E →L[ℝ] E).comp (J.comp (P : E →L[ℝ] E))) where
  sq v := by simp [h.sq]
  skew v w := by simp [h.skew]
  symm v w := by simpa using h.symm (P v) (P w)
  pos v hv := by simpa using h.pos (P v) (by simpa using hv)

theorem IsFormPair.pullback (P : E ≃L[ℝ] E) (h : IsFormPair σ b) :
    IsFormPair (σ.bilinearComp (P : E →L[ℝ] E) (P : E →L[ℝ] E)) (b.bilinearComp (P : E →L[ℝ] E) (P : E →L[ℝ] E)) where
  antisymm v w := h.antisymm (P v) (P w)
  nondeg v hv := by
    have h1 : P v = 0 := h.nondeg _ fun w => by simpa using hv (P.symm w)
    simpa using h1
  symm v w := h.symm (P v) (P w)
  pos v hv := h.pos (P v) (by simpa using hv)

/-- Positive forms are an open set. -/
theorem eventually_pos_form {β : E →L[ℝ] E →L[ℝ] ℝ} (hβ : ∀ v, v ≠ 0 → 0 < β v v) :
    ∀ᶠ β' in 𝓝 β, ∀ v : E, v ≠ 0 → 0 < β' v v := by
  obtain ⟨r, hr, hr'⟩ : ∃ r > 0, ∀ v : E, r * ‖v‖ ^ 2 ≤ β v v := by
    rcases subsingleton_or_nontrivial E with hE | hE
    · exact ⟨1, one_pos, fun v => by simp [Subsingleton.elim v 0]⟩
    · obtain ⟨v₀, hv₀, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn (NormedSpace.sphere_nonempty.2 zero_le_one)
        (f := fun v => β v v) (by fun_prop)
      have hne : v₀ ≠ 0 := by rintro rfl; simp at hv₀
      refine ⟨β v₀ v₀, hβ v₀ hne, fun v => ?_⟩
      by_cases hv : v = 0
      · simp [hv]
      have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
      have h1 : (‖v‖⁻¹ • v) ∈ Metric.sphere (0 : E) 1 := by simp [norm_smul, inv_mul_cancel₀ hn]
      have h2 : β v₀ v₀ ≤ β (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := hmin h1
      simp only [map_smul, smul_apply, smul_eq_mul] at h2
      have h3 : ‖v‖ ^ 2 * (‖v‖⁻¹ * (‖v‖⁻¹ * β v v)) = β v v := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖v‖)]
  filter_upwards [Metric.ball_mem_nhds β hr] with β' hβ' v hv
  have h1 : ‖(β' - β) v v‖ ≤ ‖β' - β‖ * ‖v‖ * ‖v‖ := (β' - β).le_opNorm₂ v v
  have h2 : ‖β' - β‖ < r := lt_of_eq_of_lt (dist_eq_norm β' β).symm (Metric.mem_ball.1 hβ')
  have h3 := hr' v
  have h4 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h5 : β' v v = β v v + (β' - β) v v := by simp
  rw [Real.norm_eq_abs] at h1
  have h6 := neg_abs_le ((β' - β) v v)
  have h7 : ‖β' - β‖ * ‖v‖ * ‖v‖ < r * ‖v‖ ^ 2 := by
    rw [mul_assoc, ← sq]; exact mul_lt_mul_of_pos_right h2 (by positivity)
  rw [h5]; linarith

/-! ## 3. Smooth dependence -/

section Smooth

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- The square is a local diffeomorphism at an operator which is symmetric and positive for a scalar product. -/
theorem IsFormPair.exists_smooth_sqrt (hσ : IsFormPair σ b) {R : E →L[ℝ] E} (hR : ∀ v w, b (R v) w = b v (R w))
    (hRp : ∀ v, v ≠ 0 → 0 < b (R v) v) :
    ∃ s : (E →L[ℝ] E) → (E →L[ℝ] E), ContDiffAt ℝ ∞ s (R * R) ∧ s (R * R) = R ∧ ∀ᶠ T in 𝓝 (R * R), s T * s T = T := by
  let f : (E →L[ℝ] E) → (E →L[ℝ] E) := fun X => X * X
  have hf : ContDiff ℝ ∞ f := contDiff_id.mul contDiff_id
  let L : (E →L[ℝ] E) →ₗ[ℝ] (E →L[ℝ] E) := LinearMap.mulLeft ℝ R + LinearMap.mulRight ℝ R
  have hL : Injective L := (injective_iff_map_eq_zero L).2 fun H hH => hσ.eq_zero_of_mul hR hRp hRp hH
  let e : (E →L[ℝ] E) ≃L[ℝ] (E →L[ℝ] E) := (LinearEquiv.ofInjectiveEndo L hL).toContinuousLinearEquiv
  have hd : HasFDerivAt f (e : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)) R := by
    refine ((hasFDerivAt_id R).mul' (hasFDerivAt_id R)).congr_fderiv (ContinuousLinearMap.ext fun H => ?_)
    change R * H + H * R = R * H + H * R
    rfl
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hs := hf.contDiffAt.hasStrictFDerivAt' hd hn
  exact ⟨hf.contDiffAt.localInverse hd hn, hf.contDiffAt.to_localInverse hd hn, hf.contDiffAt.localInverse_apply_image hd hn,
    hs.eventually_right_inverse⟩

/-- **The almost complex structures of a smooth family of pairs form a smooth family.** -/
theorem contMDiffAt_of_isPolar {σ b : M → E →L[ℝ] E →L[ℝ] ℝ} {J : M → E →L[ℝ] E} {x₀ : M}
    (hσs : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ σ x₀) (hbs : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ b x₀)
    (hp : ∀ᶠ x in 𝓝 x₀, IsFormPair (σ x) (b x)) (hJ : ∀ᶠ x in 𝓝 x₀, IsPolar (σ x) (b x) (J x)) :
    ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞ J x₀ := by
  have p0 := hp.self_of_nhds
  have j0 := hJ.self_of_nhds
  -- the operator `A`
  have hA : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞ (fun x => formOp (σ x) (b x)) x₀ := by
    have h1 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (b x₀) := by
      rw [← p0.coe_dual]; exact contDiffAt_map_inverse p0.dual
    exact (h1.contMDiffAt.comp x₀ hbs).clm_comp hσs
  have hT : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞ (fun x => -(formOp (σ x) (b x) * formOp (σ x) (b x))) x₀ := (hA.clm_comp hA).neg
  -- the square root
  obtain ⟨r1, r2⟩ := j0.root p0
  have hRp : ∀ v, v ≠ 0 → 0 < b x₀ ((-(J x₀ * formOp (σ x₀) (b x₀))) v) v := fun v hv => by rw [r1]; exact j0.pos v hv
  obtain ⟨s, hs, hs0, hs2⟩ := p0.exists_smooth_sqrt (R := -(J x₀ * formOp (σ x₀) (b x₀)))
    (fun v w => by rw [r1, p0.symm v, r1, j0.symm]) hRp
  rw [r2] at hs hs0 hs2
  have hS : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞ (fun x => s (-(formOp (σ x) (b x) * formOp (σ x) (b x)))) x₀ :=
    ContMDiffAt.comp x₀ (g := s) hs.contMDiffAt hT
  -- it is positive near `x₀`
  have hpos : ∀ᶠ x in 𝓝 x₀, ∀ v, v ≠ 0 → 0 < b x (s (-(formOp (σ x) (b x) * formOp (σ x) (b x))) v) v := by
    have h1 : ContinuousAt (fun x => (b x).comp (s (-(formOp (σ x) (b x) * formOp (σ x) (b x))))) x₀ :=
      hbs.continuousAt.clm_comp hS.continuousAt
    refine h1.eventually (eventually_pos_form fun v hv => ?_)
    change 0 < b x₀ (s (-(formOp (σ x₀) (b x₀) * formOp (σ x₀) (b x₀))) v) v
    rw [hs0]; exact hRp v hv
  have hu := contDiffAt_ringInverse ℝ (n := ∞) p0.isUnit_formOp.unit
  have hinv : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞ (fun x => Ring.inverse (formOp (σ x) (b x))) x₀ :=
    ContMDiffAt.comp x₀ (g := Ring.inverse) hu.contMDiffAt hA
  refine (hS.neg.clm_comp hinv).congr_of_eventuallyEq ?_
  filter_upwards [hp, hJ, hpos, hT.continuousAt.eventually hs2] with x px jx h1 h2
  have h3 := jx.eq_root px h1 h2
  change J x = -(s _) * Ring.inverse _
  rw [h3, neg_neg]
  exact px.eq_mul_inverse (J x)

end Smooth

end Forms

/-! ## 4. Closed symplectic manifolds -/

section Manifold

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- The change of coordinates `T_x Q → T_x Q` from the chart at `x₀` to the chart at `x`. -/
def coordEquiv {x₀ x : Q} (hx : x ∈ (chartAt E x₀).source) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.equivOfInverse (tangentCoordChange 𝓘(ℝ, E) x₀ x x) (tangentCoordChange 𝓘(ℝ, E) x x₀ x)
    (fun v => (tangentCoordChange_comp (I := 𝓘(ℝ, E)) (w := x₀) (x := x) (y := x₀) (z := x)
      ⟨⟨by simpa using hx, by simp⟩, by simpa using hx⟩).trans (tangentCoordChange_self (by simpa using hx)))
    (fun v => (tangentCoordChange_comp (I := 𝓘(ℝ, E)) (w := x) (x := x₀) (y := x) (z := x)
      ⟨⟨by simp, by simpa using hx⟩, by simp⟩).trans (tangentCoordChange_self (by simp)))

/-- A smooth metric read in the chart at `x₀` is smooth. -/
theorem contMDiffAt_metric_read (b : RiemMetric E Q) (x₀ : Q) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ (fun x : Q => (show E →L[ℝ] E →L[ℝ] ℝ from b.inner x).bilinearComp
      (tangentCoordChange 𝓘(ℝ, E) x₀ x x) (tangentCoordChange 𝓘(ℝ, E) x₀ x x)) x₀ := by
  have h := (Bundle.contMDiffAt_section x₀).1 (b.contMDiff x₀)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt E x₀).open_source.mem_nhds (mem_chart_source E x₀)] with x hx
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  have hx' : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet := by simpa using hx
  have h1 := inCoordinates_apply_eq₂ (F₁ := E) (E₁ := fun x : Q => TangentSpace 𝓘(ℝ, E) x) (F₂ := E)
    (E₂ := fun x : Q => TangentSpace 𝓘(ℝ, E) x) (F₃ := ℝ) (E₃ := Bundle.Trivial Q ℝ) (x₀ := x₀) (x := x) (ϕ := b.inner x) (v := v) (w := w)
    hx' hx' (mem_univ _)
  have h2 : ∀ v : E, (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm x v = tangentCoordChange 𝓘(ℝ, E) x₀ x x v := fun v =>
    (Bundle.Trivialization.symmL_apply (R := ℝ) (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀) hx' v).symm.trans
      (DFunLike.congr_fun (TangentBundle.symmL_trivializationAt_eq_core (𝕜 := ℝ) (I := 𝓘(ℝ, E)) hx) v)
  rw [h2, h2] at h1
  have h3 : ∀ a : ℝ, (trivializationAt ℝ (Bundle.Trivial Q ℝ) x₀).linearMapAt ℝ x a = a := fun a => by
    rw [Bundle.Trivialization.coe_linearMapAt_of_mem _ (mem_univ x)]; rfl
  exact (h3 _).symm.trans h1.symm

/-- A symplectic form read in the chart at `x₀` is smooth. -/
theorem contMDiffAt_symplectic_read (om : SymplecticForm E Q) (x₀ : Q) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ (fun x : Q => (om.form x).bilinearComp
      (tangentCoordChange 𝓘(ℝ, E) x₀ x x) (tangentCoordChange 𝓘(ℝ, E) x₀ x x)) x₀ := by
  have h1 : ContDiffAt ℝ ∞ (inChart om.form x₀) (extChartAt 𝓘(ℝ, E) x₀ x₀) :=
    (om.smooth x₀).contDiffAt (extChartAt_target_mem_nhds x₀)
  refine (h1.contMDiffAt.comp x₀ (contMDiffAt_extChartAt (I := 𝓘(ℝ, E)))).congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) x₀] with x hx
  simp only [comp_apply, inChart, (extChartAt 𝓘(ℝ, E) x₀).left_inv hx]

variable [T2Space Q] [CompactSpace Q]

/-- **Every closed symplectic manifold has a compatible almost complex structure.** -/
theorem exists_isCompatible (om : SymplecticForm E Q) : ∃ J : AlmostComplexStructure E Q, IsCompatible om J := by
  obtain ⟨b, -⟩ := exists_metric_isFlatOver (E := E) (Q := Q) ∅ (fun q => chartAt E q) (by simp) (by simp) (by simp) 1
  let β : Q → E →L[ℝ] E →L[ℝ] ℝ := fun x => b.inner x
  have hp : ∀ x, IsFormPair (om.form x) (β x) := fun x =>
    ⟨om.antisymm x, om.nondeg x, b.symm x, fun v hv => b.pos x v hv⟩
  choose J hJ using fun x => (hp x).exists_isPolar
  refine ⟨⟨J, fun x => ContinuousLinearMap.ext (hJ x).sq, fun x₀ => ?_⟩,
    fun x => ((hJ x).isLinCompatible (hp x)).symp, fun x => ((hJ x).isLinCompatible (hp x)).pos⟩
  have hsrc := (chartAt E x₀).open_source.mem_nhds (mem_chart_source E x₀)
  refine contMDiffAt_of_isPolar (contMDiffAt_symplectic_read om x₀) (contMDiffAt_metric_read b x₀) ?_ ?_
  · filter_upwards [hsrc] with x hx
    exact (hp x).pullback (coordEquiv hx)
  · filter_upwards [hsrc] with x hx
    rw [inTangentCoordinates_eq id id J hx hx]
    exact (hJ x).pullback (coordEquiv hx)

end Manifold

end GWMemoir.General
