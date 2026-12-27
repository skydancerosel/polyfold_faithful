/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SFT.Building.StackHalves
import SFT.Building.MapSpaceGroup

/-!
# The angles of a matching in coordinates

Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4.

* `NodedSurface.crossRays`: the pairs `(v, w)` with `dφ(v) dφ'(w) ∈ ℝ_{>0} e^{-2πiθ}`; **`crossAngle_eq_crossRays`**: the angles are these sets; `crossRays_eq_iff`: `θ` is determined up to integers.
* `Building.exists_phase`: at a positive puncture and a negative puncture over the same orbit of covering number `k` the maps match along the angle `θ` iff `k θ` is a given element of `ℝ/ℤ`.
* **`Matching.exists_angle`**: so the angles of two matchings at the same pair differ by `j / k`, `0 ≤ j < k`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

local notation "S¹" => AddCircle (1 : ℝ)

namespace NodedSurface

variable {X Y : NodedSurface} {φ : OpenPartialHomeomorph X.S ℂ} {φ' : OpenPartialHomeomorph Y.S ℂ} {x : X.S} {y : Y.S}

/-- The pairs with `dφ(v) dφ'(w) ∈ ℝ_{>0} e^{-2πiθ}`. -/
def crossRays (φ : OpenPartialHomeomorph X.S ℂ) (φ' : OpenPartialHomeomorph Y.S ℂ) (x : X.S) (y : Y.S) (θ : ℝ) : Set (E2 × E2) :=
  {z | ∃ r : ℝ, 0 < r ∧ X.dφ φ x z.1 * Y.dφ φ' y z.2 = r * Complex.exp (-2 * Real.pi * θ * Complex.I)}

/-- **The angle classes in coordinates.** -/
theorem crossAngle_eq_crossRays (hφ : X.IsHolChart φ x) (hφ' : Y.IsHolChart φ' y) {v w : E2} {r₀ r₁ θ₀ θ₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hv : X.dφ φ x v = r₀ * Complex.exp (-2 * Real.pi * θ₀ * Complex.I))
    (hw : Y.dφ φ' y w = r₁ * Complex.exp (-2 * Real.pi * θ₁ * Complex.I)) : crossAngle X Y x y v w = crossRays φ φ' x y (θ₀ + θ₁) := by
  ext z
  constructor
  · rintro ⟨r, r', hr, hr', θ, rfl⟩
    refine ⟨r * r' * r₀ * r₁, by positivity, ?_⟩
    have h1 : Complex.exp (2 * Real.pi * θ * Complex.I) * Complex.exp (2 * Real.pi * (-θ : ℝ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; convert Complex.exp_zero using 2; push_cast; ring
    have h2 : Complex.exp (-2 * Real.pi * ((θ₀ + θ₁ : ℝ) : ℂ) * Complex.I) = Complex.exp (-2 * Real.pi * θ₀ * Complex.I) * Complex.exp (-2 * Real.pi * θ₁ * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp only [map_smul, hφ.dφ_rot, hφ'.dφ_rot, hv, hw, Complex.real_smul, h2]
    push_cast at h1 ⊢
    linear_combination (r * r' * r₀ * r₁ * Complex.exp (-2 * Real.pi * θ₀ * Complex.I) * Complex.exp (-2 * Real.pi * θ₁ * Complex.I) : ℂ) * h1
  · rintro ⟨R, hR, h⟩
    have h0 : z.1 ≠ 0 := fun h0 => by
      rw [h0, map_zero, zero_mul] at h
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 hR.ne') (Complex.exp_ne_zero _) h.symm
    obtain ⟨ρ, hρ, α, hα⟩ := hφ.exists_dir h0
    refine ⟨ρ / r₀, R / (ρ * r₁), by positivity, by positivity, θ₀ - α, Prod.ext ?_ ?_⟩
    · refine hφ.dφ_injective ?_
      have h1 : Complex.exp (2 * Real.pi * (θ₀ - α : ℝ) * Complex.I) * Complex.exp (-2 * Real.pi * θ₀ * Complex.I) = Complex.exp (-2 * Real.pi * α * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hr : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr₀.ne'
      simp only [map_smul, hφ.dφ_rot, hv, hα, Complex.real_smul]
      rw [← h1]; push_cast; field_simp
    · refine hφ'.dφ_injective ?_
      have hr : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr₁.ne'
      have hr' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
      have hE : (ρ : ℂ) * Complex.exp (-2 * Real.pi * α * Complex.I) ≠ 0 := mul_ne_zero hr' (Complex.exp_ne_zero _)
      refine mul_left_cancel₀ hE ?_
      rw [← hα, h, hα]
      have h1 : Complex.exp (-2 * Real.pi * α * Complex.I) * (Complex.exp (2 * Real.pi * (-(θ₀ - α) : ℝ) * Complex.I) * Complex.exp (-2 * Real.pi * θ₁ * Complex.I)) = Complex.exp (-2 * Real.pi * ((θ₀ + θ₁ : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      simp only [map_smul, hφ'.dφ_rot, hw, Complex.real_smul]
      rw [← h1]; push_cast; field_simp

theorem crossRays_nonempty (hφ : X.IsHolChart φ x) (hφ' : Y.IsHolChart φ' y) (θ : ℝ) : ∃ v w, X.dφ φ x v = 1 ∧ Y.dφ φ' y w = Complex.exp (-2 * Real.pi * θ * Complex.I) ∧ (v, w) ∈ crossRays φ φ' x y θ := by
  obtain ⟨v, hv⟩ := hφ.dφ_surjective 1
  obtain ⟨w, hw⟩ := hφ'.dφ_surjective (Complex.exp (-2 * Real.pi * θ * Complex.I))
  exact ⟨v, w, hv, hw, 1, one_pos, by rw [hv, hw]; push_cast; ring⟩

/-- The angle `θ` is determined up to integers. -/
theorem crossRays_eq_iff (hφ : X.IsHolChart φ x) (hφ' : Y.IsHolChart φ' y) {θ θ' : ℝ} : crossRays φ φ' x y θ = crossRays φ φ' x y θ' ↔ ((θ : ℝ) : S¹) = θ' := by
  constructor
  · intro h
    obtain ⟨v, w, hv, hw, h1⟩ := crossRays_nonempty hφ hφ' θ
    rw [h] at h1
    obtain ⟨r, hr, h2⟩ := h1
    rw [hv, hw] at h2
    exact ray_eq one_pos hr (by rw [Complex.ofReal_one]; exact h2)
  · intro h
    obtain ⟨m, rfl⟩ := circle_eq_iff.1 h
    have h1 : Complex.exp (-2 * Real.pi * ((θ' + m : ℝ) : ℂ) * Complex.I) = Complex.exp (-2 * Real.pi * θ' * Complex.I) :=
      Complex.exp_eq_exp_iff_exists_int.2 ⟨-m, by push_cast; ring⟩
    unfold crossRays
    simp only [h1]

end NodedSurface

open NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
  {k : ℕ} {δ : OrbitsStar H → ℝ}

namespace Building

variable {α β : Building H k δ}

/-- **The phases at two punctures over the same orbit.** -/
theorem exists_phase (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi) {x : α.dom.S} {y : β.dom.S} (hx : x ∈ α.data.posAll) (hy : y ∈ β.data.negAll) {P : orbits H} (hP : α.data.orbit x = some P) (hP' : β.data.orbit y = some P)
    {φ : OpenPartialHomeomorph α.dom.S ℂ} {φ' : OpenPartialHomeomorph β.dom.S ℂ} (hφ : α.dom.IsHolChart φ x) (hφ' : β.dom.IsHolChart φ' y) :
    ∃ m : S¹, ∀ θ : ℝ, (∀ v ∈ crossRays φ φ' x y θ, ∃ q, α.dom.IsDirLimit α.data.u x v.1 q ∧ β.dom.IsDirLimit β.data.u y v.2 q) ↔ ((P.1.k * θ : ℝ) : S¹) = m := by
  obtain ⟨γ, hγ⟩ := P.1.reps_nonempty
  obtain ⟨c, θ₁, e1⟩ := (α.isBuilding.end_read (by omega) (fun o => (hδ o).le) hδ' hP hφ hγ).1 hx
  obtain ⟨c', θ₂, e2⟩ := (β.isBuilding.end_read (by omega) (fun o => (hδ o).le) hδ' hP' hφ' hγ).2 hy
  refine ⟨θ₂ - θ₁, fun θ => ?_⟩
  have key : ∀ θ₀ : ℝ, γ.1 (((1 * P.1.k * θ₀ : ℝ) : S¹) + θ₁) = γ.1 (((-1 * P.1.k * (θ - θ₀) : ℝ) : S¹) + θ₂) ↔ ((P.1.k * θ : ℝ) : S¹) = θ₂ - θ₁ := fun θ₀ => by
    have h1 : ((P.1.k * θ : ℝ) : S¹) = ((1 * P.1.k * θ₀ : ℝ) : S¹) - ((-1 * P.1.k * (θ - θ₀) : ℝ) : S¹) := by rw [← AddCircle.coe_sub]; congr 1; ring
    rw [γ.2.inj.eq_iff, h1, sub_eq_sub_iff_add_eq_add, add_comm θ₂]
  constructor
  · intro h
    obtain ⟨v, w, hv, hw, h1⟩ := crossRays_nonempty hφ hφ' θ
    obtain ⟨q, q1, q2⟩ := h _ h1
    have r1 := (e1.isDirLimit_iff (Or.inl rfl) hk (hδ' _) hφ (r := 1) (θ := 0) one_pos (by rw [hv]; simp)).1 q1
    have r2 := (e2.isDirLimit_iff (Or.inr rfl) hk (hδ' _) hφ' (r := 1) (θ := θ - 0) one_pos (by rw [hw, sub_zero]; simp)).1 q2
    exact (key 0).1 (r1.symm.trans r2)
  · rintro h ⟨v, w⟩ ⟨R, hR, h1⟩
    have h0 : v ≠ 0 := fun h0 => by
      simp only [h0, map_zero, zero_mul] at h1
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 hR.ne') (Complex.exp_ne_zero _) h1.symm
    obtain ⟨ρ, hρ, θ₀, h2⟩ := hφ.exists_dir h0
    have hr' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
    have h3 : β.dom.dφ φ' y w = (R / ρ : ℝ) * Complex.exp (-2 * Real.pi * ((θ - θ₀ : ℝ) : ℂ) * Complex.I) := by
      refine mul_left_cancel₀ (mul_ne_zero hr' (Complex.exp_ne_zero (-2 * Real.pi * θ₀ * Complex.I))) ?_
      rw [← h2, h1, h2, show Complex.exp (-2 * Real.pi * θ * Complex.I) = Complex.exp (-2 * Real.pi * θ₀ * Complex.I) * Complex.exp (-2 * Real.pi * ((θ - θ₀ : ℝ) : ℂ) * Complex.I) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring]
      push_cast; field_simp
    exact ⟨_, (e1.isDirLimit_iff (Or.inl rfl) hk (hδ' _) hφ hρ h2).2 rfl, (e2.isDirLimit_iff (Or.inr rfl) hk (hδ' _) hφ' (div_pos hR hρ) h3).2 ((key θ₀).2 h)⟩

/-- The angle of a matching in coordinates. -/
theorem Matching.exists_crossRays (M : Matching α β) (z : α.data.pos) {φ : OpenPartialHomeomorph α.dom.S ℂ} {φ' : OpenPartialHomeomorph β.dom.S ℂ} (hφ : α.dom.IsHolChart φ z.1) (hφ' : β.dom.IsHolChart φ' (M.e z).1) :
    ∃ θ : ℝ, M.angle z = crossRays φ φ' z.1 (M.e z).1 θ := by
  obtain ⟨v, w, hv, hw, h1⟩ := M.isAngle z
  obtain ⟨r₀, h2, θ₀, h3⟩ := hφ.exists_dir hv
  obtain ⟨r₁, h4, θ₁, h5⟩ := hφ'.exists_dir hw
  exact ⟨θ₀ + θ₁, h1.trans (crossAngle_eq_crossRays hφ hφ' h2 h4 h3 h5)⟩

/-- **The angles of two matchings at the same pair** differ by `j / k`, `0 ≤ j < k`. -/
theorem Matching.exists_angle (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi) (M M' : Matching α β) {z : α.data.pos} (he : M.e z = M'.e z) {P : orbits H} (hP : α.data.orbit z.1 = some P)
    {φ : OpenPartialHomeomorph α.dom.S ℂ} {φ' : OpenPartialHomeomorph β.dom.S ℂ} (hφ : α.dom.IsHolChart φ z.1) (hφ' : β.dom.IsHolChart φ' (M.e z).1) {θ : ℝ} (hθ : M.angle z = crossRays φ φ' z.1 (M.e z).1 θ) :
    ∃ j : ℕ, j < P.1.k ∧ M'.angle z = crossRays φ φ' z.1 (M.e z).1 (θ + j / P.1.k) := by
  obtain ⟨m, hm⟩ := exists_phase hk hδ hδ' (Or.inl z.2) (Or.inl (M.e z).2) hP ((M.orbit z).symm.trans hP) hφ hφ'
  obtain ⟨θ', hθ'⟩ := M'.exists_crossRays z hφ (he ▸ hφ')
  rw [← he] at hθ'
  have h1 := (hm θ).1 fun v hv => M.lim z v (hθ ▸ hv)
  have h2 := (hm θ').1 fun v hv => by rw [he]; exact M'.lim z v (hθ' ▸ hv)
  obtain ⟨i, hi⟩ := circle_eq_iff.1 (h2.trans h1.symm)
  have hk0 : 0 < P.1.k := by exact_mod_cast P.1.k_pos
  have hk1 : ((P.1.k : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
  have hk2 : ((P.1.k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
  have h3 : 0 ≤ i % P.1.k := Int.emod_nonneg _ (by exact_mod_cast hk0.ne')
  have h4 : i % P.1.k < P.1.k := Int.emod_lt_of_pos _ (by exact_mod_cast hk0)
  refine ⟨(i % P.1.k).toNat, by omega, ?_⟩
  rw [hθ']
  refine (crossRays_eq_iff hφ hφ').2 (circle_eq_iff.2 ⟨i / P.1.k, ?_⟩)
  have h5 : (((i % P.1.k).toNat : ℕ) : ℝ) = ((i % P.1.k : ℤ) : ℝ) := by exact_mod_cast congrArg (Int.cast (R := ℝ)) (Int.toNat_of_nonneg h3)
  have h6 : (i : ℝ) = P.1.k * ((i / P.1.k : ℤ) : ℝ) + ((i % P.1.k : ℤ) : ℝ) := by exact_mod_cast (Int.mul_ediv_add_emod i P.1.k).symm
  rw [h5]
  field_simp
  linear_combination hi + h6

end Building

end SFT
