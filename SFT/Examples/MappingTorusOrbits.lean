import SFT.Examples.MappingTorusIndex

/-!
# The periodic orbits of the mapping torus

The periodic orbits of the Reeb field `∂_t` on the mapping torus `Q_A`, `A ∈ SL(2, ℤ)`, with their covers, belong to the periodic points of `A` on `T² = ℝ²/ℤ²`: the orbits of period `N` pass through the points `(0, x, y)` with `A^N (x, y) - (x, y) ∈ ℤ²`. All rational points are periodic, so there are infinitely many simple orbits (Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, arXiv 1808.07147, Definitions 18.6 and 18.7).

* `IsFix A N x y`: `(x, y)` is a fixed point of `A^N` on `T²`.
* **`exists_orbit_of_isFix`**, **`exists_isFix`**: the fixed points of the powers `A^N`, `N ≥ 1`, give the periodic orbits, and every periodic orbit is of this form.
* **`infinite_orbits`**: there are infinitely many simple periodic orbits.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.longLine false

open Set Function Filter Topology Module
open scoped Manifold ContDiff MatrixGroups

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

namespace MappingTorus

open MulAction QuotientMfd E3

variable {A : SL(2, ℤ)}

/-- The image of `(x, y)` in `T²` is a fixed point of `A^N`. -/
def IsFix (A : SL(2, ℤ)) (N : ℕ) (x y : ℝ) : Prop :=
  ∃ m n : ℤ, (A ^ N) 0 0 * x + (A ^ N) 0 1 * y + m = x ∧ (A ^ N) 1 0 * x + (A ^ N) 1 1 * y + n = y

/-- `(x, y)` is a fixed point of `A^N` if and only if the line through `(0, x, y)` closes after the time `N`. -/
theorem isFix_iff {N : ℕ} {x y : ℝ} : IsFix A N x y ↔ proj (DeckGroup A) (E3.mk 0 x y + (N : ℝ) • dt) = proj _ (E3.mk 0 x y) := by
  rw [proj_eq_iff]
  constructor
  · rintro ⟨m, n, h1, h2⟩
    refine ⟨⟨N, m, n⟩, ext' ?_ ?_ ?_⟩
    · change 0 + ((N : ℤ) : ℝ) = 0 + N * t dt; rw [t_dt]; push_cast; ring
    · change (A ^ (N : ℤ)) 0 0 * x + (A ^ (N : ℤ)) 0 1 * y + m = x + N * E3.x dt; rw [x_dt, zpow_natCast, h1]; ring
    · change (A ^ (N : ℤ)) 1 0 * x + (A ^ (N : ℤ)) 1 1 * y + n = y + N * E3.y dt; rw [y_dt, zpow_natCast, h2]; ring
  · rintro ⟨g, hg⟩
    have h0 : 0 + (g.k : ℝ) = 0 + N * t dt := congrArg t hg
    have h1 : (A ^ g.k) 0 0 * x + (A ^ g.k) 0 1 * y + g.m = x + N * E3.x dt := congrArg E3.x hg
    have h2 : (A ^ g.k) 1 0 * x + (A ^ g.k) 1 1 * y + g.n = y + N * E3.y dt := congrArg E3.y hg
    have hk : g.k = (N : ℤ) := by
      rw [t_dt, zero_add, zero_add, mul_one] at h0; exact_mod_cast h0
    rw [hk, zpow_natCast, x_dt, mul_zero, add_zero] at h1
    rw [hk, zpow_natCast, y_dt, mul_zero, add_zero] at h2
    exact ⟨g.m, g.n, h1, h2⟩

/-- **A fixed point of `A^N` gives a periodic orbit of period `N`.** -/
theorem exists_orbit_of_isFix {N : ℕ} (hN : 0 < N) {x y : ℝ} (h : IsFix A N x y) :
    ∃ P : PeriodicOrbit E3 (MappingTorus A), IsReebOrbit (mappingTorusSH A) P ∧ P.T = N ∧ ∃ γ ∈ P.reps, γ.1 0 = proj (DeckGroup A) (E3.mk 0 x y) := by
  obtain ⟨P, h1, h2, ⟨γ, h3, h4⟩, -⟩ := remark_18_8 (mappingTorusSH A) (isCurveOn_line (A := A) (E3.mk 0 x y)) (T := N) (by exact_mod_cast hN) (by
    change proj _ _ = proj _ (E3.mk 0 x y + (0 : ℝ) • dt)
    rw [zero_smul, add_zero]; exact isFix_iff.1 h)
  refine ⟨P, h1, h2, γ, h3, ?_⟩
  have h5 := h4 0
  rw [zero_mul, zero_smul, add_zero] at h5
  exact h5

/-- **Every periodic orbit is of this form**: its period is a positive integer `N`, and it passes through a point `(0, x, y)` such that `(x, y)` is a fixed point of `A^N`. -/
theorem exists_isFix {P : PeriodicOrbit E3 (MappingTorus A)} (hP : IsReebOrbit (mappingTorusSH A) P) :
    ∃ N : ℕ, 0 < N ∧ P.T = N ∧ ∃ x y : ℝ, IsFix A N x y ∧ ∀ γ ∈ P.reps, ∃ c : S¹, γ.1 c = proj (DeckGroup A) (E3.mk 0 x y) := by
  obtain ⟨γ, hγ⟩ := P.reps_nonempty
  obtain ⟨k, hk, -⟩ := exists_linReturn hP hγ 0
  have hk0 : 0 < -k := by have h := P.T_pos; rw [hk] at h; exact_mod_cast h
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le hk0.le
  have hT : P.T = N := by rw [hk, ← Int.cast_neg, hN]; rfl
  have hτ := P.minPeriod_pos
  have hl := eq_line hτ (hP γ hγ)
  set v : E3 := lift (γ.1 0) with hv
  have hp : v + (P.minPeriod * (-(t v) / P.minPeriod)) • dt = E3.mk 0 (E3.x v) (E3.y v) := by
    rw [mul_div_cancel₀ _ hτ.ne']
    refine ext' ?_ ?_ ?_
    · change t v + -(t v) * t dt = 0; rw [t_dt]; ring
    · change E3.x v + -(t v) * E3.x dt = E3.x v; rw [x_dt]; ring
    · change E3.y v + -(t v) * E3.y dt = E3.y v; rw [y_dt]; ring
  have h1 : γ.1 ((-(t v) / P.minPeriod : ℝ) : S¹) = proj (DeckGroup A) (E3.mk 0 (E3.x v) (E3.y v)) := by rw [hl, hp]
  refine ⟨N, by omega, hT, E3.x v, E3.y v, isFix_iff.2 ?_, fun γ' hγ' => ?_⟩
  · have h2 := hl (-(t v) / P.minPeriod + P.k)
    have h3 : ((-(t v) / P.minPeriod + P.k : ℝ) : S¹) = ((-(t v) / P.minPeriod : ℝ) : S¹) := by
      have h4 : (((P.k : ℕ) : ℝ) : S¹) = 0 := (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨P.k, by simp⟩
      rw [AddCircle.coe_add, h4, add_zero]
    have h5 : P.minPeriod * P.k = N := by
      have h6 : (P.k : ℝ) ≠ 0 := by have := P.one_le; positivity
      rw [PeriodicOrbit.minPeriod, div_mul_cancel₀ _ h6, hT]
    rw [h3, h1, mul_add, h5, add_smul, ← add_assoc, hp] at h2
    exact h2.symm
  · obtain ⟨c, hc⟩ := (P.mem_reps_iff hγ).1 hγ'
    exact ⟨((-(t v) / P.minPeriod : ℝ) : S¹) - c, by rw [hc, sub_add_cancel, h1]⟩

/-! ## 2. Infinitely many simple orbits -/

/-- Some power of `A` is congruent to `1` modulo `M`. -/
theorem exists_pow_congr (A : SL(2, ℤ)) (M : ℕ) [NeZero M] : ∃ N : ℕ, 0 < N ∧ (M : ℤ) ∣ (A ^ N) 0 1 ∧ (M : ℤ) ∣ (A ^ N) 1 1 - 1 := by
  let f := Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod M))
  refine ⟨orderOf (f A), orderOf_pos _, ?_, ?_⟩
  all_goals
    have h1 : f (A ^ orderOf (f A)) = 1 := by rw [map_pow, pow_orderOf_eq_one]
  · have h2 : (((A ^ orderOf (f A)) 0 1 : ℤ) : ZMod M) = 0 := congrArg (fun B : Matrix.SpecialLinearGroup (Fin 2) (ZMod M) => B 0 1) h1
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h2
  · have h2 : (((A ^ orderOf (f A)) 1 1 : ℤ) : ZMod M) = 1 := congrArg (fun B : Matrix.SpecialLinearGroup (Fin 2) (ZMod M) => B 1 1) h1
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by rw [Int.cast_sub, h2, Int.cast_one, sub_self])

/-- **The point `(0, 1/M)` is periodic.** -/
theorem exists_isFix_inv (A : SL(2, ℤ)) (M : ℕ) [NeZero M] : ∃ N : ℕ, 0 < N ∧ IsFix A N 0 (M : ℝ)⁻¹ := by
  obtain ⟨N, hN, ⟨a, ha⟩, ⟨b, hb⟩⟩ := exists_pow_congr A M
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  refine ⟨N, hN, -a, -b, ?_, ?_⟩
  · rw [ha]; push_cast; field_simp; ring
  · rw [show (A ^ N) 1 1 = M * b + 1 by linarith]; push_cast; field_simp; ring

/-- If the points `(0, 0, 1/M)` and `(0, 0, 1/M')` lie on the same line in the direction `∂_t` in `Q_A`, then `M'` divides `M`. -/
theorem dvd_of_line {M M' : ℕ} [NeZero M] [NeZero M'] {s : ℝ} (h : proj (DeckGroup A) (E3.mk 0 0 (M : ℝ)⁻¹ + s • dt) = proj _ (E3.mk 0 0 (M' : ℝ)⁻¹)) : M' ∣ M := by
  obtain ⟨g, hg⟩ := proj_eq_iff.1 h.symm
  have h2 : (A ^ g.k) 1 0 * (0 + s * E3.x dt) + (A ^ g.k) 1 1 * ((M : ℝ)⁻¹ + s * E3.y dt) + g.n = (M' : ℝ)⁻¹ := congrArg E3.y hg
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have hM' : (M' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M')
  rw [x_dt, y_dt, mul_zero, add_zero, mul_zero, zero_add, add_zero] at h2
  field_simp at h2
  have h3 : (M : ℤ) = M' * ((A ^ g.k) 1 1 + M * g.n) := by
    have : ((M : ℤ) : ℝ) = ((M' * ((A ^ g.k) 1 1 + M * g.n) : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  exact Int.natCast_dvd_natCast.1 ⟨_, h3⟩

/-- **There are infinitely many simple periodic orbits**, that is, infinitely many classes `[γ]`. -/
theorem infinite_orbits (A : SL(2, ℤ)) : (PeriodicOrbit.cls '' orbits (mappingTorusSH A)).Infinite := by
  have h : ∀ M : ℕ, ∃ P : PeriodicOrbit E3 (MappingTorus A), IsReebOrbit (mappingTorusSH A) P ∧ ∃ γ ∈ P.reps, γ.1 0 = proj (DeckGroup A) (E3.mk 0 0 ((M + 1 : ℕ) : ℝ)⁻¹) := fun M => by
    obtain ⟨N, hN, hf⟩ := exists_isFix_inv A (M + 1)
    obtain ⟨P, h1, -, h2⟩ := exists_orbit_of_isFix hN hf
    exact ⟨P, h1, h2⟩
  choose P hP γ hγ h0 using h
  have key : ∀ M M' : ℕ, (P M).cls = (P M').cls → M' + 1 ∣ M + 1 := fun M M' e => by
    have h1 : γ M' ∈ (P M).reps := by change _ = (P M).cls; rw [e]; exact hγ M'
    obtain ⟨c, hc⟩ := ((P M).mem_reps_iff (hγ M)).1 h1
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective c
    have h2 := hc 0
    have h3 := eq_line (P M).minPeriod_pos (hP M _ (hγ M)) c
    have h4 : proj (DeckGroup A) (lift ((γ M).1 0) + ((P M).minPeriod * c) • dt) = proj _ (E3.mk 0 0 ((M + 1 : ℕ) : ℝ)⁻¹ + ((P M).minPeriod * c) • dt) := by
      rw [h0]; exact fl_proj _ _
    rw [zero_add, h0] at h2
    exact dvd_of_line (h4.symm.trans (h3.symm.trans h2.symm))
  refine infinite_of_injective_forall_mem (f := fun M => (P M).cls) (fun M M' e => ?_) fun M => ⟨P M, hP M, rfl⟩
  have := Nat.dvd_antisymm (key M M' e) (key M' M e.symm)
  omega

end MappingTorus

end SFT
