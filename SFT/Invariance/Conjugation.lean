import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.NoncommRing

/-!
# Invertible elements which intertwine two Hamiltonians

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3–2.6: the count of the curves in a cobordism gives an element `U` with `H⁻ U = U H⁺`. This file has the algebra which belongs to an *invertible* element `U`, in any ring with a parity.

* `Parity A`: a ring automorphism `σ` with `σ ∘ σ = id`, the sign `(-1)^{|f|}` on homogeneous elements. `Ham π`: an odd element `H` with `H H = 0`; `Ham.D f = H f - σ(f) H`.
* `Ham.homology`: the homology of `D`, a ring (`Ham.cocycles` modulo the two-sided ideal `Ham.boundaries`).
* `conj U f = U⁻¹ f U`; **`Intertwines.conj_H`**, **`Intertwines.conj_D`**: if `U` is even and `H⁻ U = U H⁺`, then `f ↦ U⁻¹ f U` is an automorphism of the ring which carries `H⁻` to `H⁺` and commutes with the differentials.
* **`Intertwines.homologyEquiv`**: the isomorphism of the homology rings; `Intertwines.mul`, `Intertwines.homologyEquiv_mul`: compositions.
* **`Intertwines.homologyEquiv_eq`**: `U₁ = U₀ + H⁻ K + K H⁺` with `K` odd implies that `U₀` and `U₁` give the same isomorphism of the homology.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl

variable {A : Type*} [Ring A]

variable (A) in
/-- A parity: a ring endomorphism `σ` with `σ ∘ σ = id`. -/
structure Parity where
  σ : A →+* A
  invol : ∀ f, σ (σ f) = f

/-- An odd element with `H H = 0`. -/
structure Ham (π : Parity A) where
  H : A
  odd : π.σ H = -H
  sq : H * H = 0

variable {π : Parity A}

namespace Ham

variable (h : Ham π)

/-- The differential `D f = H f - (-1)^{|f|} f H`. -/
def D : A →+ A := AddMonoidHom.mulLeft h.H - (AddMonoidHom.mulRight h.H).comp π.σ.toAddMonoidHom

theorem D_apply (f : A) : h.D f = h.H * f - π.σ f * h.H := rfl

/-- The graded Leibniz rule. -/
theorem D_mul (f g : A) : h.D (f * g) = h.D f * g + π.σ f * h.D g := by
  simp only [D_apply, map_mul]; noncomm_ring

theorem D_σ (f : A) : h.D (π.σ f) = -π.σ (h.D f) := by
  simp only [D_apply, map_sub, map_mul, π.invol, h.odd]; noncomm_ring

theorem D_D (f : A) : h.D (h.D f) = 0 := by
  have e : h.D (h.D f) = h.H * h.H * f - f * (h.H * h.H) := by
    simp only [D_apply, map_sub, map_mul, π.invol, h.odd]; noncomm_ring
  rw [e, h.sq, zero_mul, mul_zero, sub_zero]

/-- The cocycles, a subring. -/
def cocycles : Subring A where
  carrier := {f | h.D f = 0}
  mul_mem' {f g} hf hg := by
    change h.D (f * g) = 0
    rw [D_mul, show h.D f = 0 from hf, show h.D g = 0 from hg, zero_mul, mul_zero, add_zero]
  one_mem' := by change h.D 1 = 0; rw [D_apply, map_one, mul_one, one_mul, sub_self]
  add_mem' {f g} hf hg := by
    change h.D (f + g) = 0
    rw [map_add, show h.D f = 0 from hf, show h.D g = 0 from hg, add_zero]
  zero_mem' := map_zero _
  neg_mem' {f} hf := by change h.D (-f) = 0; rw [map_neg, show h.D f = 0 from hf, neg_zero]

theorem mem_cocycles {f : A} : f ∈ h.cocycles ↔ h.D f = 0 := Iff.rfl

/-- The boundaries, an ideal of the ring of the cocycles. -/
def boundaries : Ideal h.cocycles where
  carrier := {z | ∃ g, h.D g = z}
  add_mem' := by rintro _ _ ⟨g, hg⟩ ⟨g', hg'⟩; exact ⟨g + g', by rw [map_add, hg, hg']; rfl⟩
  zero_mem' := ⟨0, map_zero _⟩
  smul_mem' := by
    rintro ⟨z, hz⟩ x ⟨g, hg⟩
    refine ⟨π.σ z * g, ?_⟩
    rw [D_mul, D_σ, show h.D z = 0 from hz, map_zero, neg_zero, zero_mul, zero_add, π.invol, hg]; rfl

theorem mem_boundaries {z : h.cocycles} : z ∈ h.boundaries ↔ ∃ g, h.D g = z := Iff.rfl

instance : h.boundaries.IsTwoSided where
  mul_mem_of_left := by
    rintro x ⟨z, hz⟩ ⟨g, hg⟩
    refine ⟨g * z, ?_⟩
    rw [D_mul, show h.D z = 0 from hz, mul_zero, add_zero, hg]; rfl

/-- **The homology of `D`**, a ring. -/
abbrev homology : Type _ := h.cocycles ⧸ h.boundaries

/-- The class of a cocycle. -/
def cls (z : h.cocycles) : h.homology := Ideal.Quotient.mk h.boundaries z

end Ham

/-! ## Conjugation -/

/-- `f ↦ U⁻¹ f U`. -/
def conj (U : Aˣ) : A ≃+* A where
  toFun f := ↑U⁻¹ * f * U
  invFun f := U * f * ↑U⁻¹
  left_inv f := by simp [mul_assoc]
  right_inv f := by simp [mul_assoc]
  map_mul' f g := by simp [mul_assoc]
  map_add' f g := by rw [mul_add, add_mul]

theorem conj_apply (U : Aˣ) (f : A) : conj U f = ↑U⁻¹ * f * U := rfl

theorem conj_mul (U U' : Aˣ) (f : A) : conj (U * U') f = conj U' (conj U f) := by
  simp [conj_apply, mul_assoc]

/-- The inverse of an even unit is even. -/
theorem Parity.σ_inv {U : Aˣ} (hU : π.σ U = U) : π.σ ↑U⁻¹ = (↑U⁻¹ : A) := by
  calc π.σ ↑U⁻¹ = π.σ ↑U⁻¹ * (π.σ U * ↑U⁻¹) := by rw [hU, Units.mul_inv, mul_one]
    _ = π.σ (↑U⁻¹ * U) * ↑U⁻¹ := by rw [map_mul, mul_assoc]
    _ = ↑U⁻¹ := by rw [Units.inv_mul, map_one, one_mul]

/-- **`U` is an even unit with `H⁻ U = U H⁺`.** -/
structure Intertwines (h₀ h₁ : Ham π) (U : Aˣ) : Prop where
  even : π.σ U = U
  eq : h₀.H * U = U * h₁.H

/-- Every even unit intertwines `H` and `U⁻¹ H U`. -/
def Ham.conj (h : Ham π) (U : Aˣ) (hU : π.σ U = U) : Ham π where
  H := ↑U⁻¹ * h.H * U
  odd := by rw [map_mul, map_mul, hU, Parity.σ_inv hU, h.odd]; noncomm_ring
  sq := by
    calc (↑U⁻¹ * h.H * U) * (↑U⁻¹ * h.H * U) = ↑U⁻¹ * (h.H * h.H) * U := by simp [mul_assoc]
      _ = 0 := by rw [h.sq, mul_zero, zero_mul]

theorem Ham.intertwines_conj (h : Ham π) (U : Aˣ) (hU : π.σ U = U) : Intertwines h (h.conj U hU) U :=
  ⟨hU, by change _ = (U : A) * (↑U⁻¹ * h.H * U); simp [mul_assoc]⟩

namespace Intertwines

variable {h₀ h₁ h₂ : Ham π} {U U' U₀ U₁ : Aˣ}

theorem refl (h : Ham π) : Intertwines h h 1 := ⟨by simp, by simp⟩

theorem mul (i : Intertwines h₀ h₁ U) (i' : Intertwines h₁ h₂ U') : Intertwines h₀ h₂ (U * U') :=
  ⟨by rw [Units.val_mul, map_mul, i.even, i'.even], by rw [Units.val_mul, ← mul_assoc, i.eq, mul_assoc, i'.eq, mul_assoc]⟩

theorem inv_eq (i : Intertwines h₀ h₁ U) : ↑U⁻¹ * h₀.H = h₁.H * ↑U⁻¹ := by
  calc ↑U⁻¹ * h₀.H = ↑U⁻¹ * (h₀.H * U) * ↑U⁻¹ := by simp [mul_assoc]
    _ = h₁.H * ↑U⁻¹ := by rw [i.eq, Units.inv_mul_cancel_left]

/-- **`φ(H⁻) = H⁺`** for `φ(f) = U⁻¹ f U`. -/
theorem conj_H (i : Intertwines h₀ h₁ U) : conj U h₀.H = h₁.H := by
  rw [conj_apply, mul_assoc, i.eq, Units.inv_mul_cancel_left]

theorem conj_σ (i : Intertwines h₀ h₁ U) (f : A) : π.σ (conj U f) = conj U (π.σ f) := by
  rw [conj_apply, conj_apply, map_mul, map_mul, i.even, Parity.σ_inv i.even]

/-- **`φ ∘ D⁻ = D⁺ ∘ φ`.** -/
theorem conj_D (i : Intertwines h₀ h₁ U) (f : A) : conj U (h₀.D f) = h₁.D (conj U f) := by
  rw [Ham.D_apply, Ham.D_apply, map_sub, map_mul, map_mul, i.conj_H, i.conj_σ]

theorem conj_symm_D (i : Intertwines h₀ h₁ U) (f : A) : (conj U).symm (h₁.D f) = h₀.D ((conj U).symm f) := by
  rw [RingEquiv.symm_apply_eq, i.conj_D, RingEquiv.apply_symm_apply]

/-- `φ` on the cocycles. -/
def cocyclesEquiv (i : Intertwines h₀ h₁ U) : h₀.cocycles ≃+* h₁.cocycles where
  toFun f := ⟨conj U f.1, by rw [Ham.mem_cocycles, ← i.conj_D, h₀.mem_cocycles.1 f.2, map_zero]⟩
  invFun f := ⟨(conj U).symm f.1, by rw [Ham.mem_cocycles, ← i.conj_symm_D, h₁.mem_cocycles.1 f.2, map_zero]⟩
  left_inv f := Subtype.ext ((conj U).symm_apply_apply f.1)
  right_inv f := Subtype.ext ((conj U).apply_symm_apply f.1)
  map_mul' f g := Subtype.ext (map_mul (conj U) f.1 g.1)
  map_add' f g := Subtype.ext (map_add (conj U) f.1 g.1)

theorem boundaries_eq (i : Intertwines h₀ h₁ U) : h₁.boundaries = h₀.boundaries.map (i.cocyclesEquiv : h₀.cocycles →+* h₁.cocycles) := by
  rw [Ideal.map_comap_of_equiv]
  ext z
  rw [Ideal.mem_comap]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨(conj U).symm g, ?_⟩
    rw [← i.conj_symm_D, hg]; rfl
  · rintro ⟨g, hg⟩
    refine ⟨conj U g, ?_⟩
    rw [← i.conj_D, hg]
    exact (conj U).apply_symm_apply z.1

/-- **The isomorphism of the homology rings** given by `U`. -/
def homologyEquiv (i : Intertwines h₀ h₁ U) : h₀.homology ≃+* h₁.homology := Ideal.quotientEquiv _ _ i.cocyclesEquiv i.boundaries_eq

theorem homologyEquiv_cls (i : Intertwines h₀ h₁ U) (z : h₀.cocycles) : i.homologyEquiv (h₀.cls z) = h₁.cls (i.cocyclesEquiv z) := rfl

/-- The isomorphisms are compatible with compositions. -/
theorem homologyEquiv_mul (i : Intertwines h₀ h₁ U) (i' : Intertwines h₁ h₂ U') (x : h₀.homology) : (i.mul i').homologyEquiv x = i'.homologyEquiv (i.homologyEquiv x) := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact congrArg h₂.cls (Subtype.ext (conj_mul U U' z.1))

theorem homologyEquiv_refl (h : Ham π) (x : h.homology) : (refl h).homologyEquiv x = x := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine congrArg h.cls (Subtype.ext ?_)
  change conj 1 z.1 = z.1
  simp [conj_apply]

/-! ## Homotopies -/

/-- **Homotopic elements**: if `U₁ - U₀ = H⁻ K + K H⁺` with `K` odd, then `U₁⁻¹ f U₁` and `U₀⁻¹ f U₀` differ by a boundary, for each cocycle `f`. -/
theorem exists_D_eq (i₀ : Intertwines h₀ h₁ U₀) (i₁ : Intertwines h₀ h₁ U₁) {K : A} (hK : π.σ K = -K) (e : (U₁ : A) = U₀ + h₀.H * K + K * h₁.H) {f : A} (hf : h₀.D f = 0) :
    ∃ M, h₁.D M = conj U₁ f - conj U₀ f := by
  obtain ⟨g, hg⟩ : ∃ g, g = conj U₀ f := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = ↑U₀⁻¹ * K := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = h₁.H := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : A, w = ↑U₁⁻¹ * ↑U₀ := ⟨_, rfl⟩
  have g1 : h₁.D g = 0 := by rw [hg, ← i₀.conj_D, hf, map_zero]
  have g2 : S * g = π.σ g * S := by rw [hS]; exact sub_eq_zero.1 g1
  have g3 : S * π.σ g = g * S := by
    have h := congrArg π.σ g2
    rw [map_mul, map_mul, π.invol, hS, h₁.odd, neg_mul, mul_neg, neg_inj] at h
    rw [hS]; exact h
  have hLσ : π.σ L = -L := by rw [hL, map_mul, Parity.σ_inv i₀.even, hK, mul_neg]
  have hV : (↑U₀⁻¹ * ↑U₁ : A) = 1 + S * L + L * S := by
    calc (↑U₀⁻¹ * ↑U₁ : A) = ↑U₀⁻¹ * ↑U₀ + (↑U₀⁻¹ * h₀.H) * K + (↑U₀⁻¹ * K) * h₁.H := by rw [e]; noncomm_ring
      _ = 1 + S * L + L * S := by rw [Units.inv_mul, i₀.inv_eq, ← hL, hS, hL, mul_assoc]
  have hw1 : h₁.D w = 0 := by
    have hσ : π.σ w = w := by rw [hw, map_mul, Parity.σ_inv i₁.even, i₀.even]
    rw [Ham.D_apply, hσ, hw, ← mul_assoc, ← i₁.inv_eq, mul_assoc, i₀.eq, mul_assoc, sub_self]
  have hwσ : π.σ w = w := by rw [hw, map_mul, Parity.σ_inv i₁.even, i₀.even]
  have hM : h₁.D (π.σ g * L - L * g) = g * (1 + S * L + L * S) - (1 + S * L + L * S) * g := by
    calc h₁.D (π.σ g * L - L * g) = (S * π.σ g) * L - S * L * g + g * L * S - L * (π.σ g * S) := by
          rw [Ham.D_apply, map_sub, map_mul, map_mul, π.invol, hLσ, ← hS]; noncomm_ring
      _ = (g * S) * L - S * L * g + g * L * S - L * (S * g) := by rw [g3, ← g2]
      _ = _ := by noncomm_ring
  refine ⟨w * (π.σ g * L - L * g), ?_⟩
  rw [Ham.D_mul, hw1, zero_mul, zero_add, hwσ, hM, ← hV]
  have w1 : w * (↑U₀⁻¹ * ↑U₁) = 1 := by rw [hw]; simp [mul_assoc]
  have w2 : w * g * (↑U₀⁻¹ * ↑U₁) = conj U₁ f := by rw [hw, hg, conj_apply, conj_apply]; simp [mul_assoc]
  calc w * (g * (↑U₀⁻¹ * ↑U₁) - ↑U₀⁻¹ * ↑U₁ * g) = w * g * (↑U₀⁻¹ * ↑U₁) - w * (↑U₀⁻¹ * ↑U₁) * g := by
        rw [mul_sub, ← mul_assoc w g, ← mul_assoc w _ g]
    _ = conj U₁ f - conj U₀ f := by rw [w1, w2, one_mul, hg]

/-- **Homotopic elements give the same isomorphism of the homology.** -/
theorem homologyEquiv_eq (i₀ : Intertwines h₀ h₁ U₀) (i₁ : Intertwines h₀ h₁ U₁) {K : A} (hK : π.σ K = -K) (e : (U₁ : A) = U₀ + h₀.H * K + K * h₁.H) : i₁.homologyEquiv = i₀.homologyEquiv := by
  refine RingEquiv.ext fun x => ?_
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨M, hM⟩ := exists_D_eq i₀ i₁ hK e (h₀.mem_cocycles.1 z.2)
  exact Ideal.Quotient.eq.2 ⟨M, hM⟩

end Intertwines

end SFT.Weyl
