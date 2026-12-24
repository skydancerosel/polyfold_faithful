import GWMemoir.Skeleton

/-!
# Paths of compatible almost complex structures

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 and the paragraph after Remark 1.13,
pp. 9–10: the invariants do not depend on the compatible almost complex structure, since a deformation produces an arc
of Cauchy–Riemann sections.

Two almost complex structures `J₀`, `J₁` compatible with `ω` are joined by the Cayley transform: `J₀ + J₁` is invertible,
`S = (J₁ + J₀)⁻¹ (J₁ - J₀)` anticommutes with `J₀` and lies in the Lie algebra of the symplectic group, and
`J_t = J₀ (1 + t S) (1 - t S)⁻¹`, `0 ≤ t ≤ 1`, is compatible with `ω`, because
`ω((1 - tS) v, J₀ (1 + tS) v) = |v|² - t² |S v|²` lies between the values for `t = 0` and `t = 1`.

## Main results

* `CompatiblePath om`: a smooth path `t ↦ J_t`, `t ∈ ℝ`, of almost complex structures compatible with `ω`.
* `cayleyS`, `cayleyJ`: the linear algebra; `isLinCompatible_cayleyJ`, `cayleyJ_zero`, `cayleyJ_one`, `cayleyJ_conj`.
* `contMDiffAt_cayleyJ`: the joint smoothness.
* **`exists_compatiblePath`**: for compatible `J₀`, `J₁` there is such a path with `J_t = J₀` for `t ≤ 1/3` and
  `J_t = J₁` for `t ≥ 2/3`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir.General

/-! ## 1. Linear algebra -/

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- An injective endomorphism of a finite-dimensional space is a unit. -/
theorem isUnit_of_forall_eq_zero {A : E →L[ℝ] E} (h : ∀ v, A v = 0 → v = 0) : IsUnit A := by
  have hi : Injective A := (injective_iff_map_eq_zero A).2 h
  have hb : Bijective A := ⟨hi, (LinearMap.injective_iff_surjective (f := A.toLinearMap)).1 hi⟩
  let e : E ≃L[ℝ] E := (LinearEquiv.ofBijective A.toLinearMap hb).toContinuousLinearEquiv
  exact ⟨⟨A, e.symm, ContinuousLinearMap.ext fun v => e.apply_symm_apply v,
    ContinuousLinearMap.ext fun v => e.symm_apply_apply v⟩, rfl⟩

/-- `S = (J₁ + J₀)⁻¹ (J₁ - J₀)`. -/
def cayleyS (J₀ J₁ : E →L[ℝ] E) : E →L[ℝ] E := Ring.inverse (J₁ + J₀) * (J₁ - J₀)

/-- `J_t = J₀ (1 + t S) (1 - t S)⁻¹`. -/
def cayleyJ (J₀ J₁ : E →L[ℝ] E) (t : ℝ) : E →L[ℝ] E :=
  J₀ * (1 + t • cayleyS J₀ J₁) * Ring.inverse (1 - t • cayleyS J₀ J₁)

/-- `J` is compatible with the bilinear form `σ`. -/
structure IsLinCompatible (σ : E →L[ℝ] E →L[ℝ] ℝ) (J : E →L[ℝ] E) : Prop where
  sq : J * J = -1
  symp : ∀ v w, σ (J v) (J w) = σ v w
  pos : ∀ v, v ≠ 0 → 0 < σ v (J v)

variable {σ : E →L[ℝ] E →L[ℝ] ℝ} {J₀ J₁ : E →L[ℝ] E}

theorem IsLinCompatible.apply_apply (h : IsLinCompatible σ J₀) (v : E) : J₀ (J₀ v) = -v :=
  DFunLike.congr_fun h.sq v

theorem IsLinCompatible.skew (h : IsLinCompatible σ J₀) (v w : E) : σ (J₀ v) w = -σ v (J₀ w) := by
  have := h.symp v (J₀ w)
  rw [h.apply_apply, map_neg] at this
  linarith

section Two

variable (h₀ : IsLinCompatible σ J₀) (h₁ : IsLinCompatible σ J₁)
include h₀ h₁

theorem isUnit_add : IsUnit (J₁ + J₀) := by
  refine isUnit_of_forall_eq_zero fun v hv => by_contra fun hne => ?_
  have h := add_pos (h₁.pos v hne) (h₀.pos v hne)
  rw [← map_add, ← add_apply, hv, map_zero] at h
  exact lt_irrefl _ h

theorem add_mul_cayleyS : (J₁ + J₀) * cayleyS J₀ J₁ = J₁ - J₀ := by
  rw [cayleyS, ← mul_assoc, Ring.mul_inverse_cancel _ (isUnit_add h₀ h₁), one_mul]

/-- `S` anticommutes with `J₀`. -/
theorem cayleyS_mul : cayleyS J₀ J₁ * J₀ = -(J₀ * cayleyS J₀ J₁) := by
  refine (isUnit_add h₀ h₁).mul_left_cancel ?_
  have e : (J₁ + J₀) * J₀ = J₁ * (J₁ + J₀) := by rw [add_mul, mul_add, h₀.sq, h₁.sq, add_comm]
  rw [← mul_assoc, add_mul_cayleyS h₀ h₁, mul_neg, ← mul_assoc, e, mul_assoc, add_mul_cayleyS h₀ h₁, sub_mul, mul_sub,
    h₀.sq, h₁.sq]
  abel

/-- `S` lies in the Lie algebra of the symplectic group. -/
theorem cayleyS_skew (v w : E) : σ (cayleyS J₀ J₁ v) w = -σ v (cayleyS J₀ J₁ w) := by
  have hA : ∀ v w, σ ((J₁ + J₀) v) w = -σ v ((J₁ + J₀) w) := fun v w => by
    simp only [add_apply, map_add, h₀.skew, h₁.skew]; ring
  have hB : ∀ v w, σ ((J₁ - J₀) v) w = -σ v ((J₁ - J₀) w) := fun v w => by
    simp only [sub_apply, map_sub, h₀.skew, h₁.skew]; ring
  have hs : ∀ v, (J₁ + J₀) (cayleyS J₀ J₁ v) = (J₁ - J₀) v := fun v => DFunLike.congr_fun (add_mul_cayleyS h₀ h₁) v
  obtain ⟨u, rfl⟩ : ∃ u, (J₁ + J₀) u = w :=
    ⟨Ring.inverse (J₁ + J₀) w, DFunLike.congr_fun (Ring.mul_inverse_cancel _ (isUnit_add h₀ h₁)) w⟩
  have h2 : cayleyS J₀ J₁ ((J₁ + J₀) u) = -(J₁ - J₀) u := by
    refine (injective_iff_map_eq_zero (J₁ + J₀)).2 (fun x hx => ?_) ?_
    · have := DFunLike.congr_fun (Ring.inverse_mul_cancel _ (isUnit_add h₀ h₁)) x
      change Ring.inverse (J₁ + J₀) ((J₁ + J₀) x) = x at this
      rw [hx, map_zero] at this; exact this.symm
    · rw [hs]
      simp only [add_apply, sub_apply, map_add, map_sub, map_neg, h₀.apply_apply,
        h₁.apply_apply]
      abel
  have h3 := hA (cayleyS J₀ J₁ v) u
  rw [hs, hB] at h3
  rw [h2, map_neg]
  linarith

/-- The value of the metric of `J_t`: `ω((1 - tS) v, J₀ (1 + tS) v) = |v|² - t² |S v|²`. -/
theorem cayley_form (t : ℝ) (v : E) :
    σ ((1 - t • cayleyS J₀ J₁) v) (J₀ ((1 + t • cayleyS J₀ J₁) v)) =
      σ v (J₀ v) - t ^ 2 * σ (cayleyS J₀ J₁ v) (J₀ (cayleyS J₀ J₁ v)) := by
  have h1 := cayleyS_skew h₀ h₁ v (J₀ v)
  have h2 : cayleyS J₀ J₁ (J₀ v) = -J₀ (cayleyS J₀ J₁ v) := DFunLike.congr_fun (cayleyS_mul h₀ h₁) v
  rw [h2, map_neg, neg_neg] at h1
  simp only [sub_apply, add_apply, one_apply_eq_self,
    smul_apply, map_sub, map_add, map_smul, smul_eq_mul]
  rw [h1]; ring

theorem cayley_form_pos {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {v : E} (hv : v ≠ 0) :
    0 < σ v (J₀ v) - t ^ 2 * σ (cayleyS J₀ J₁ v) (J₀ (cayleyS J₀ J₁ v)) := by
  have hS1 : (J₁ + J₀) (cayleyS J₀ J₁ v) = (J₁ - J₀) v := DFunLike.congr_fun (add_mul_cayleyS h₀ h₁) v
  have a := cayley_form h₀ h₁ 1 v
  have e1 : J₀ ((1 + (1 : ℝ) • cayleyS J₀ J₁) v) = J₁ ((1 - (1 : ℝ) • cayleyS J₀ J₁) v) := by
    simp only [sub_apply, add_apply, one_apply_eq_self,
      one_smul, map_sub, map_add] at hS1 ⊢
    rw [eq_sub_iff_add_eq, add_assoc, add_comm (J₀ _) (J₁ _), hS1]; abel
  rw [e1] at a
  have hne : (1 - (1 : ℝ) • cayleyS J₀ J₁) v ≠ 0 := fun h => by
    rw [h, map_zero] at e1
    have e2 : (1 + (1 : ℝ) • cayleyS J₀ J₁) v = 0 := by
      have := h₀.apply_apply ((1 + (1 : ℝ) • cayleyS J₀ J₁) v)
      rw [e1, map_zero] at this; exact neg_eq_zero.1 this.symm
    have e3 : (2 : ℝ) • v = (1 - (1 : ℝ) • cayleyS J₀ J₁) v + (1 + (1 : ℝ) • cayleyS J₀ J₁) v := by
      simp only [sub_apply, add_apply, one_apply_eq_self, two_smul]
      abel
    rw [h, e2, add_zero, smul_eq_zero] at e3
    exact hv (e3.resolve_left two_ne_zero)
  have p1 := h₁.pos _ hne
  rw [a] at p1
  have p0 := h₀.pos v hv
  by_cases hs : cayleyS J₀ J₁ v = 0
  · rw [hs]; simpa using p0
  · have := h₀.pos _ hs
    have ht : t ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ h0 h1 2
    nlinarith

theorem isUnit_one_sub_cayleyS {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : IsUnit (1 - t • cayleyS J₀ J₁) := by
  refine isUnit_of_forall_eq_zero fun v hv => by_contra fun hne => ?_
  have h := cayley_form_pos h₀ h₁ h0 h1 hne
  rw [← cayley_form h₀ h₁, hv, map_zero, zero_apply] at h
  exact lt_irrefl _ h

theorem cayleyJ_apply {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (v : E) :
    cayleyJ J₀ J₁ t ((1 - t • cayleyS J₀ J₁) v) = J₀ ((1 + t • cayleyS J₀ J₁) v) := by
  have := DFunLike.congr_fun (Ring.inverse_mul_cancel _ (isUnit_one_sub_cayleyS h₀ h₁ h0 h1)) v
  exact congrArg (fun x => J₀ ((1 + t • cayleyS J₀ J₁) x)) this

theorem exists_eq_one_sub_cayleyS {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (w : E) :
    ∃ v, (1 - t • cayleyS J₀ J₁) v = w :=
  ⟨_, DFunLike.congr_fun (Ring.mul_inverse_cancel _ (isUnit_one_sub_cayleyS h₀ h₁ h0 h1)) w⟩

/-- **`J_t` is compatible with `σ`** for `0 ≤ t ≤ 1`. -/
theorem isLinCompatible_cayleyJ {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : IsLinCompatible σ (cayleyJ J₀ J₁ t) := by
  have hc : ∀ v, J₀ ((1 + t • cayleyS J₀ J₁) v) = (1 - t • cayleyS J₀ J₁) (J₀ v) := fun v => by
    have h2 : cayleyS J₀ J₁ (J₀ v) = -J₀ (cayleyS J₀ J₁ v) := DFunLike.congr_fun (cayleyS_mul h₀ h₁) v
    simp only [sub_apply, add_apply, one_apply_eq_self,
      smul_apply, map_add, map_smul, h2, smul_neg, sub_neg_eq_add]
  refine ⟨ContinuousLinearMap.ext fun w => ?_, fun v w => ?_, fun w hw => ?_⟩
  · obtain ⟨v, rfl⟩ := exists_eq_one_sub_cayleyS h₀ h₁ h0 h1 w
    change cayleyJ J₀ J₁ t (cayleyJ J₀ J₁ t _) = -_
    rw [cayleyJ_apply h₀ h₁ h0 h1, hc, cayleyJ_apply h₀ h₁ h0 h1, hc, h₀.apply_apply, map_neg]; rfl
  · obtain ⟨v, rfl⟩ := exists_eq_one_sub_cayleyS h₀ h₁ h0 h1 v
    obtain ⟨w, rfl⟩ := exists_eq_one_sub_cayleyS h₀ h₁ h0 h1 w
    rw [cayleyJ_apply h₀ h₁ h0 h1, cayleyJ_apply h₀ h₁ h0 h1, h₀.symp]
    simp only [sub_apply, add_apply, one_apply_eq_self,
      smul_apply, map_sub, map_add, map_smul, smul_eq_mul, cayleyS_skew h₀ h₁ v]
    ring
  · obtain ⟨v, rfl⟩ := exists_eq_one_sub_cayleyS h₀ h₁ h0 h1 w
    rw [cayleyJ_apply h₀ h₁ h0 h1, cayley_form h₀ h₁]
    exact cayley_form_pos h₀ h₁ h0 h1 fun h => hw (by rw [h, map_zero])

theorem cayleyJ_one : cayleyJ J₀ J₁ 1 = J₁ := by
  refine ContinuousLinearMap.ext fun w => ?_
  obtain ⟨v, rfl⟩ := exists_eq_one_sub_cayleyS h₀ h₁ zero_le_one le_rfl w
  rw [cayleyJ_apply h₀ h₁ zero_le_one le_rfl]
  have hS1 : (J₁ + J₀) (cayleyS J₀ J₁ v) = (J₁ - J₀) v := DFunLike.congr_fun (add_mul_cayleyS h₀ h₁) v
  simp only [sub_apply, add_apply, one_apply_eq_self,
    one_smul, map_sub, map_add] at hS1 ⊢
  rw [eq_sub_iff_add_eq, add_assoc, add_comm (J₀ _) (J₁ _), hS1]; abel

end Two

theorem cayleyJ_zero (J₀ J₁ : E →L[ℝ] E) : cayleyJ J₀ J₁ 0 = J₀ := by
  simp [cayleyJ]

/-- `J_t` is natural for linear isomorphisms. -/
theorem cayleyJ_conj (e : E ≃L[ℝ] E) (J₀ J₁ : E →L[ℝ] E) (t : ℝ) :
    cayleyJ ((e : E →L[ℝ] E) * J₀ * (e.symm : E →L[ℝ] E)) ((e : E →L[ℝ] E) * J₁ * (e.symm : E →L[ℝ] E)) t =
      (e : E →L[ℝ] E) * cayleyJ J₀ J₁ t * (e.symm : E →L[ℝ] E) := by
  let u : (E →L[ℝ] E)ˣ := ⟨e, e.symm, ContinuousLinearMap.ext e.apply_symm_apply, ContinuousLinearMap.ext e.symm_apply_apply⟩
  have h1 : (e.symm : E →L[ℝ] E) * (e : E →L[ℝ] E) = 1 := u.inv_mul
  have h2 : (e : E →L[ℝ] E) * (e.symm : E →L[ℝ] E) = 1 := u.mul_inv
  have hm : ∀ a b : E →L[ℝ] E, ((e : E →L[ℝ] E) * a * (e.symm : E →L[ℝ] E)) * ((e : E →L[ℝ] E) * b * (e.symm : E →L[ℝ] E)) =
      (e : E →L[ℝ] E) * (a * b) * (e.symm : E →L[ℝ] E) := fun a b => by
    rw [show ((e : E →L[ℝ] E) * a * (e.symm : E →L[ℝ] E)) * ((e : E →L[ℝ] E) * b * (e.symm : E →L[ℝ] E)) =
      (e : E →L[ℝ] E) * a * ((e.symm : E →L[ℝ] E) * (e : E →L[ℝ] E)) * b * (e.symm : E →L[ℝ] E) by noncomm_ring, h1]
    noncomm_ring
  have hi : ∀ a : E →L[ℝ] E, Ring.inverse ((e : E →L[ℝ] E) * a * (e.symm : E →L[ℝ] E)) =
      (e : E →L[ℝ] E) * Ring.inverse a * (e.symm : E →L[ℝ] E) := fun a => by
    by_cases ha : IsUnit a
    · obtain ⟨a, rfl⟩ := ha
      have : (e : E →L[ℝ] E) * (a : E →L[ℝ] E) * (e.symm : E →L[ℝ] E) = ((u * a * u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) := rfl
      rw [this, Ring.inverse_unit, Ring.inverse_unit, mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc]; rfl
    · rw [Ring.inverse_non_unit a ha, Ring.inverse_non_unit, mul_zero, zero_mul]
      intro h
      apply ha
      have h3 := (u⁻¹.isUnit.mul h).mul u.isUnit
      have : (u⁻¹ : (E →L[ℝ] E)ˣ) * ((e : E →L[ℝ] E) * a * (e.symm : E →L[ℝ] E)) * (u : E →L[ℝ] E) = a := by
        change (e.symm : E →L[ℝ] E) * ((e : E →L[ℝ] E) * a * (e.symm : E →L[ℝ] E)) * (e : E →L[ℝ] E) = a
        rw [show (e.symm : E →L[ℝ] E) * ((e : E →L[ℝ] E) * a * (e.symm : E →L[ℝ] E)) * (e : E →L[ℝ] E) =
          ((e.symm : E →L[ℝ] E) * (e : E →L[ℝ] E)) * a * ((e.symm : E →L[ℝ] E) * (e : E →L[ℝ] E)) by noncomm_ring, h1]
        simp
      rwa [this] at h3
  have hS : cayleyS ((e : E →L[ℝ] E) * J₀ * (e.symm : E →L[ℝ] E)) ((e : E →L[ℝ] E) * J₁ * (e.symm : E →L[ℝ] E)) =
      (e : E →L[ℝ] E) * cayleyS J₀ J₁ * (e.symm : E →L[ℝ] E) := by
    rw [cayleyS, cayleyS, ← add_mul, ← mul_add, ← sub_mul, ← mul_sub, hi, hm]
  have h3 : ∀ a : E →L[ℝ] E, 1 + (e : E →L[ℝ] E) * a * (e.symm : E →L[ℝ] E) =
      (e : E →L[ℝ] E) * (1 + a) * (e.symm : E →L[ℝ] E) := fun a => by rw [mul_add, mul_one, add_mul, h2]
  have h4 : ∀ a : E →L[ℝ] E, 1 - (e : E →L[ℝ] E) * a * (e.symm : E →L[ℝ] E) =
      (e : E →L[ℝ] E) * (1 - a) * (e.symm : E →L[ℝ] E) := fun a => by rw [mul_sub, mul_one, sub_mul, h2]
  have h5 : t • ((e : E →L[ℝ] E) * cayleyS J₀ J₁ * (e.symm : E →L[ℝ] E)) =
      (e : E →L[ℝ] E) * (t • cayleyS J₀ J₁) * (e.symm : E →L[ℝ] E) := by rw [mul_smul_comm, smul_mul_assoc]
  rw [cayleyJ, hS, h5, h3, h4, hi, hm, hm, cayleyJ]

end Linear

/-! ## 2. The path depends smoothly on its ends -/

theorem contDiffAt_cayleyJ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {J₀ J₁ : E →L[ℝ] E} {t : ℝ}
    (h1 : IsUnit (J₁ + J₀)) (h2 : IsUnit (1 - t • cayleyS J₀ J₁)) :
    ContDiffAt ℝ ∞ (fun p : ℝ × (E →L[ℝ] E) × (E →L[ℝ] E) => cayleyJ p.2.1 p.2.2 p.1) (t, J₀, J₁) := by
  have a0 : ContDiffAt ℝ ∞ (fun p : ℝ × (E →L[ℝ] E) × (E →L[ℝ] E) => p.2.1) (t, J₀, J₁) := by fun_prop
  have a1 : ContDiffAt ℝ ∞ (fun p : ℝ × (E →L[ℝ] E) × (E →L[ℝ] E) => p.2.2) (t, J₀, J₁) := by fun_prop
  have at' : ContDiffAt ℝ ∞ (fun p : ℝ × (E →L[ℝ] E) × (E →L[ℝ] E) => p.1) (t, J₀, J₁) := by fun_prop
  have inv : ∀ {f : ℝ × (E →L[ℝ] E) × (E →L[ℝ] E) → (E →L[ℝ] E)}, ContDiffAt ℝ ∞ f (t, J₀, J₁) → IsUnit (f (t, J₀, J₁)) →
      ContDiffAt ℝ ∞ (fun p => Ring.inverse (f p)) (t, J₀, J₁) := fun {f} hf ⟨u, hu⟩ =>
    ContDiffAt.comp (t, J₀, J₁) (g := Ring.inverse) (hu ▸ contDiffAt_ringInverse ℝ u) hf
  have hS : ContDiffAt ℝ ∞ (fun p : ℝ × (E →L[ℝ] E) × (E →L[ℝ] E) => cayleyS p.2.1 p.2.2) (t, J₀, J₁) :=
    (inv (a1.add a0) h1).mul (a1.sub a0)
  exact (a0.mul (contDiffAt_const.add (at'.smul hS))).mul (inv (contDiffAt_const.sub (at'.smul hS)) h2)

/-! ## 3. Paths of compatible structures on a manifold -/

section Manifold

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- **A smooth path of almost complex structures compatible with `ω`**, for all real `t`, smooth jointly in `(t, q)`. -/
structure CompatiblePath (om : SymplecticForm E Q) where
  J : ℝ → AlmostComplexStructure E Q
  compatible : ∀ t, IsCompatible om (J t)
  smooth : ∀ p₀ : ℝ × Q, ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E →L[ℝ] E) ∞
    (fun p => inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E) id id (J p.1).J p₀.2 p.2) p₀

variable {om : SymplecticForm E Q} {J₀ J₁ : AlmostComplexStructure E Q}

lemma _root_.GWMemoir.IsCompatible.isLinCompatible (h : IsCompatible om J₀) (x : Q) : IsLinCompatible (om.form x) (J₀.J x) :=
  ⟨J₀.sq x, h.1 x, h.2 x⟩

/-- The reading of a field of endomorphisms in the chart at `x₀` is a conjugation. -/
private lemma exists_read_eq_conj {x₀ x : Q} (hx : x ∈ (chartAt E x₀).source) : ∃ e : E ≃L[ℝ] E, ∀ A : Q → E →L[ℝ] E,
    inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E) id id A x₀ x = (e : E →L[ℝ] E) * A x * (e.symm : E →L[ℝ] E) := by
  have hx' : x ∈ (extChartAt 𝓘(ℝ, E) x₀).source := by rwa [extChartAt_source]
  let p : E →L[ℝ] E := tangentCoordChange 𝓘(ℝ, E) x x₀ x
  let r : E →L[ℝ] E := tangentCoordChange 𝓘(ℝ, E) x₀ x x
  have h1 : ∀ w, r (p w) = w := fun w => by
    change tangentCoordChange 𝓘(ℝ, E) x₀ x x (tangentCoordChange 𝓘(ℝ, E) x x₀ x w) = w
    rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hx'⟩, mem_extChartAt_source _⟩,
      tangentCoordChange_self (mem_extChartAt_source _)]
  have h2 : ∀ w, p (r w) = w := fun w => by
    change tangentCoordChange 𝓘(ℝ, E) x x₀ x (tangentCoordChange 𝓘(ℝ, E) x₀ x x w) = w
    rw [tangentCoordChange_comp ⟨⟨hx', mem_extChartAt_source _⟩, hx'⟩, tangentCoordChange_self hx']
  refine ⟨ContinuousLinearEquiv.equivOfInverse p r h1 h2, fun A => ?_⟩
  rw [inTangentCoordinates_eq (f := id) (g := id) _ hx hx]; rfl

/-- **The joint smoothness** of `(t, x) ↦ J₀ (1 + χ(t) S) (1 - χ(t) S)⁻¹`. -/
theorem contMDiffAt_cayleyJ (h₀ : IsCompatible om J₀) (h₁ : IsCompatible om J₁) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ0 : ∀ t, 0 ≤ χ t) (hχ1 : ∀ t, χ t ≤ 1) (p₀ : ℝ × Q) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E →L[ℝ] E) ∞ (fun p => inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E) id id
      (fun x => cayleyJ (J₀.J x) (J₁.J x) (χ p.1)) p₀.2 p.2) p₀ := by
  obtain ⟨t₀, x₀⟩ := p₀
  let R : AlmostComplexStructure E Q → Q → E →L[ℝ] E := fun J x => inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E) id id J.J x₀ x
  have hR : ∀ J, ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E →L[ℝ] E) ∞ (fun p : ℝ × Q => R J p.2) (t₀, x₀) := fun J =>
    ContMDiffAt.comp (I' := 𝓘(ℝ, E)) (t₀, x₀) (g := R J) (f := Prod.snd) (J.smooth x₀) contMDiffAt_snd
  have hc : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Q => χ p.1) (t₀, x₀) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ)) (t₀, x₀) (g := χ) (f := Prod.fst) hχ.contMDiff.contMDiffAt contMDiffAt_fst
  -- at `x₀` the reading is the field
  have hx₀ : ∀ J : AlmostComplexStructure E Q, R J x₀ = J.J x₀ := fun J => by
    have hx := mem_chart_source E x₀
    change inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E) id id J.J x₀ x₀ = _
    rw [inTangentCoordinates_eq (f := id) (g := id) _ hx hx]
    ext1 w
    change tangentCoordChange 𝓘(ℝ, E) x₀ x₀ x₀ (J.J x₀ (tangentCoordChange 𝓘(ℝ, E) x₀ x₀ x₀ w)) = _
    rw [tangentCoordChange_self (mem_extChartAt_source _), tangentCoordChange_self (mem_extChartAt_source _)]
  have l₀ := h₀.isLinCompatible x₀
  have l₁ := h₁.isLinCompatible x₀
  have h1 := ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × (E →L[ℝ] E) × (E →L[ℝ] E))) (t₀, x₀)
    (g := fun p : ℝ × (E →L[ℝ] E) × (E →L[ℝ] E) => cayleyJ p.2.1 p.2.2 p.1)
    (f := fun p : ℝ × Q => (χ p.1, R J₀ p.2, R J₁ p.2)) (ContDiffAt.contMDiffAt (by
      change ContDiffAt ℝ ∞ _ (χ t₀, R J₀ x₀, R J₁ x₀)
      rw [hx₀, hx₀]
      exact contDiffAt_cayleyJ (isUnit_add l₀ l₁) (isUnit_one_sub_cayleyS l₀ l₁ (hχ0 _) (hχ1 _))))
    (hc.prodMk_space ((hR J₀).prodMk_space (hR J₁)))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.preimage_mem_nhds ((chartAt E x₀).open_source.mem_nhds (mem_chart_source E x₀))] with p hp
  obtain ⟨e, he⟩ := exists_read_eq_conj hp
  have e0 : R J₀ p.2 = _ := he J₀.J
  have e1 : R J₁ p.2 = _ := he J₁.J
  change _ = cayleyJ (R J₀ p.2) (R J₁ p.2) (χ p.1)
  rw [he, e0, e1, cayleyJ_conj]

/-- **Two compatible almost complex structures are the ends of a smooth path of compatible structures**, constant for
`t ≤ 1/3` and for `t ≥ 2/3`. -/
theorem exists_compatiblePath (h₀ : IsCompatible om J₀) (h₁ : IsCompatible om J₁) :
    ∃ P : CompatiblePath om, (∀ t ≤ 1 / 3, P.J t = J₀) ∧ ∀ t, 2 / 3 ≤ t → P.J t = J₁ := by
  let χ : ℝ → ℝ := fun t => Real.smoothTransition (3 * t - 1)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hχ0 : ∀ t, 0 ≤ χ t := fun t => Real.smoothTransition.nonneg _
  have hχ1 : ∀ t, χ t ≤ 1 := fun t => Real.smoothTransition.le_one _
  have hs := contMDiffAt_cayleyJ h₀ h₁ hχ hχ0 hχ1
  have hl := fun t x => isLinCompatible_cayleyJ (h₀.isLinCompatible x) (h₁.isLinCompatible x) (hχ0 t) (hχ1 t)
  let J : ℝ → AlmostComplexStructure E Q := fun t =>
    { J := fun x => cayleyJ (J₀.J x) (J₁.J x) (χ t)
      sq := fun x => (hl t x).sq
      smooth := fun x₀ => ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) x₀ (f := fun x : Q => (t, x)) (hs (t, x₀))
        (contMDiffAt_const.prodMk contMDiffAt_id) }
  have hext : ∀ {I I' : AlmostComplexStructure E Q}, I.J = I'.J → I = I' := fun {I I'} h => by
    cases I; cases I'; congr
  refine ⟨⟨J, fun t => ⟨fun x => (hl t x).symp, fun x => (hl t x).pos⟩, hs⟩, fun t ht => hext ?_, fun t ht => hext ?_⟩
  · funext x
    have : χ t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    change cayleyJ _ _ (χ t) = _
    rw [this, cayleyJ_zero]
  · funext x
    have : χ t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    change cayleyJ _ _ (χ t) = _
    rw [this, cayleyJ_one (h₀.isLinCompatible x) (h₁.isLinCompatible x)]

end Manifold

end GWMemoir.General
