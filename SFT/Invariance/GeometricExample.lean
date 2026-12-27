import SFT.Invariance.GeometricInverse
import SFT.Algebra.WeylExamples

/-!
# Examples: a cobordism with one plane, and an isomorphism which is not the identity

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3–2.6.

* `planeMon o A`: the monomial `ħ⁻¹ T^A p_o` of a plane with the positive end `o` and the area `A`; it has `ν = -1`. `elementary_plane`: the set `{planeMon o A}` satisfies the conditions `Elementary` for `A > 0`. So arbitrarily many planes occur in the joined monomials, with unbounded negative powers of `ħ`.
* **`planeUnit`**: `U = 1 + ħ⁻¹ T^A p_o`, invertible in `WHat V K`; `planeUnit_ne_one`; **`conj_planeUnit_ne`**: `U⁻¹ q_o U ≠ q_o` for an even letter `o`.
* **`exampleHam`**: with the even letter `0` and the odd letter `1` the element `H⁻ = ħ⁻¹ T q_0 p_1` of a cylinder is odd with `H⁻ H⁻ = 0`; for the plane at the letter `0` the element `H⁺ = U⁻¹ H⁻ U` is different from `H⁻` (**`exampleHam_ne`**). So all hypotheses of `geomIso` hold with `H⁺ ≠ H⁻`: `exampleIso`. `exampleIso_homotopy`: the hypotheses of `geomIso_eq` hold.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl

open Function
open scoped NNReal

variable {O : Type*} {V : Vars O} {K : ℝ≥0}

/-! ## 1. One plane -/

/-- The monomial of a plane. -/
def planeMon (o : O) (A : ℝ) : Mon O := ⟨0, Finsupp.single o 1, -1, A⟩

theorem planeMon_nu (o : O) (A : ℝ) : (planeMon o A).nu = -1 := by simp [planeMon, Mon.nu]

theorem planeMon_isReduced (o : O) (A : ℝ) : (planeMon o A).IsReduced V := by
  classical
  exact fun o' _ => ⟨by simp [planeMon], by simp only [planeMon, Finsupp.single_apply]; split_ifs <;> omega⟩

theorem elementary_plane (o : O) {A : ℝ} (hA : 0 < A) : Elementary V K {planeMon o A} where
  area_nonneg := by rintro _ rfl; exact hA.le
  period := by
    rintro _ rfl
    have h : V.act (planeMon o A).q = 0 := by simp [planeMon, Vars.act]
    rw [h]
    exact add_nonneg (V.act_nonneg _) (mul_nonneg K.2 hA.le)
  nu_pos := by rintro _ rfl h; exact absurd h hA.ne'
  finite _ := (Set.finite_singleton _).subset fun _ h => h.1

/-- The series `ħ⁻¹ T^A p_o` in `W V`. -/
def planeW (V : Vars O) (o : O) (A : ℝ) : W V := mon V (planeMon o A)

variable (V K) in
/-- The series `N = ħ⁻¹ T^A p_o` in the second completion. -/
def planeN (o : O) (A : ℝ) : WHat V K := toHat V K ⟨planeW V o A, mon_mem_hatSub _⟩

open Classical in
theorem planeN_apply (o : O) (A : ℝ) (n : Mon O) : (planeN V K o A).1 n = if n = planeMon o A then 1 else 0 := by
  change (mon V (planeMon o A)).1 n = _
  rw [mon_apply]
  simp only [planeMon_isReduced, and_true]

theorem hasFactors_plane (o : O) {A : ℝ} (hA : 0 < A) : HasFactors {planeMon o A} (planeN V K o A) := by
  classical
  intro n hn
  rw [planeN_apply] at hn
  have h : n = planeMon o A := by by_contra h; exact hn (if_neg h)
  rw [h]
  exact ⟨{planeMon o A}, Multiset.singleton_ne_zero _, (elementary_plane o hA).isJoin rfl⟩

theorem planeN_even {o : O} (ho : ¬ V.odd o) (A : ℝ) : WHat.grade (planeN V K o A) = planeN V K o A := by
  classical
  refine WHat.ext fun n => ?_
  rw [WHat.grade_apply, planeN_apply]
  split_ifs with h
  · have h1 : V.mpar (planeMon o A) = 0 := by
      unfold Vars.mpar planeMon
      simp only [map_zero, zero_add]
      rw [V.par_single, if_neg ho, Finsupp.single_zero, map_zero]
    rw [h, h1, χ_zero, one_mul]
  · rw [mul_zero]

variable (V K) in
/-- **`U = 1 + ħ⁻¹ T^A p_o`.** -/
def planeUnit (o : O) {A : ℝ} (hA : 0 < A) : (WHat V K)ˣ := geomUnit (elementary_plane o hA) (hasFactors_plane o hA)

theorem planeUnit_val (o : O) {A : ℝ} (hA : 0 < A) : (planeUnit V K o hA : WHat V K) = 1 + planeN V K o A := geomUnit_val _ _

theorem planeUnit_even {o : O} (ho : ¬ V.odd o) {A : ℝ} (hA : 0 < A) : (parityHat V K).σ (planeUnit V K o hA) = planeUnit V K o hA := by
  rw [planeUnit_val, map_add, map_one, parityHat_σ, planeN_even ho]

theorem planeUnit_ne_one (o : O) {A : ℝ} (hA : 0 < A) : planeUnit V K o hA ≠ 1 := by
  classical
  intro h
  have h1 : (1 : WHat V K) + planeN V K o A = 1 := by rw [← planeUnit_val o hA, h, Units.val_one]
  have h2 : planeN V K o A = 0 := by simpa using h1
  have h3 : (planeN V K o A).1 (planeMon o A) = 0 := by rw [h2]; rfl
  rw [planeN_apply, if_pos rfl] at h3
  exact one_ne_zero h3

/-- A monomial is the product of a monomial in the letters with the central element `ħ^h T^A`; `N` and `P` stay. -/
theorem mon_eq_central_mul (N P : O →₀ ℕ) (h h' : ℤ) (A A' : ℝ) : mon V ⟨N, P, h' + h, A' + A⟩ = mon V ⟨0, 0, h', A'⟩ * mon V ⟨N, P, h, A⟩ := by
  rw [mon_mul_mon fun _ => Or.inl rfl]
  simp only [map_zero, inv_zero_left, inv_zero_right, add_zero, χ_zero, one_smul]
  congr 1
  ext <;> simp

/-- An element which commutes with `q^N p^P ħ^h T^A` commutes with `q^N p^P`. -/
theorem commute_of_mon {N P : O →₀ ℕ} {h : ℤ} {A : ℝ} {f : W V} (c : Commute f (mon V ⟨N, P, h, A⟩)) : Commute f (mon V ⟨N, P, 0, 0⟩) := by
  have e := mon_eq_central_mul (V := V) N P h (-h) A (-A)
  rw [neg_add_cancel, neg_add_cancel] at e
  rw [e]
  exact Commute.mul_right (show f * _ = _ * f from (mon_central (-h) (-A) f).symm) c

/-- `q_o` does not commute with `p_o` for an even letter. -/
theorem not_commute_q_p {o : O} (ho : ¬ V.odd o) : ¬ Commute (W.q V o) (W.p V o) := by
  classical
  intro h
  have h1 := W.p_mul_q_self (V := V) o
  rw [show sgn V o o = 1 by simp [sgn, ho], one_smul, ← h.eq, left_eq_add] at h1
  rcases smul_eq_zero.1 h1 with h2 | h2
  · exact (V.κ_pos o).ne' (by exact_mod_cast h2)
  · exact W.ħ_ne_zero h2

/-- If conjugation with `U` fixes an element of both completions, then this element commutes with `N`. -/
theorem commute_plane_of_conj {o : O} {A : ℝ} (hA : 0 < A) {f : hatSub V K} (h : conj (planeUnit V K o hA) (toHat V K f) = toHat V K f) : Commute f.1 (planeW V o A) := by
  have h1 : toHat V K f * planeUnit V K o hA = planeUnit V K o hA * toHat V K f := by
    calc toHat V K f * planeUnit V K o hA = planeUnit V K o hA * conj (planeUnit V K o hA) (toHat V K f) := by
          rw [conj_apply, mul_assoc, Units.mul_inv_cancel_left]
      _ = _ := by rw [h]
  rw [planeUnit_val, mul_add, add_mul, mul_one, one_mul, add_right_inj] at h1
  have h2 : f * ⟨planeW V o A, mon_mem_hatSub _⟩ = ⟨planeW V o A, mon_mem_hatSub _⟩ * f :=
    toHat_injective (by rw [map_mul, map_mul]; exact h1)
  exact congrArg Subtype.val h2

/-- **Conjugation with `U` is not the identity**: `U⁻¹ q_o U ≠ q_o`. -/
theorem conj_planeUnit_ne {o : O} (ho : ¬ V.odd o) {A : ℝ} (hA : 0 < A) :
    conj (planeUnit V K o hA) (toHat V K ⟨W.q V o, mon_mem_hatSub _⟩) ≠ toHat V K ⟨W.q V o, mon_mem_hatSub _⟩ :=
  fun h => not_commute_q_p ho (commute_of_mon (commute_plane_of_conj hA h))

/-! ## 2. Two different Hamiltonians -/

theorem not_odd_zero : ¬ exampleVars.odd 0 := by change ¬ Odd 0; decide
theorem odd_one : exampleVars.odd 1 := by change Odd 1; decide

/-- The monomial `ħ⁻¹ T q_0 p_1` of a cylinder. -/
def cylMon : Mon ℕ := ⟨Finsupp.single 0 1, Finsupp.single 1 1, -1, 1⟩

/-- `ħ⁻¹ T q_0 p_1` as an element of both completions. -/
def exampleElt (K : ℝ≥0) : hatSub exampleVars K := ⟨mon exampleVars cylMon, mon_mem_hatSub _⟩

theorem mpar_cylMon : exampleVars.mpar cylMon = 1 := by
  classical
  unfold Vars.mpar cylMon
  simp only
  rw [Vars.par_single, Vars.par_single, if_neg not_odd_zero, if_pos odd_one, Finsupp.single_zero, zero_add]
  simp [tot]

theorem exampleElt_odd : W.IsOdd (exampleElt K).1 := by
  classical
  refine W.ext fun n => ?_
  change χ (exampleVars.mpar n) * (mon exampleVars cylMon).1 n = -(mon exampleVars cylMon).1 n
  rw [mon_apply]
  split_ifs with h
  · rw [h.1, mpar_cylMon, χ_one, neg_one_mul]
  · rw [mul_zero, neg_zero]

theorem exampleElt_sq : (exampleElt K).1 * (exampleElt K).1 = 0 := by
  classical
  change mon exampleVars cylMon * mon exampleVars cylMon = 0
  rw [mon_mul_mon, mon_of_not_reduced, smul_zero]
  · intro h
    have h1 := (h 1 odd_one).2
    simp [cylMon] at h1
  · intro o
    simp only [cylMon, Finsupp.single_apply]
    by_cases h : 1 = o
    · right; rw [if_neg]; omega
    · left; rw [if_neg h]

/-- **`H⁻ = ħ⁻¹ T q_0 p_1`.** -/
def exampleHam (K : ℝ≥0) : Ham (parityHat exampleVars K) := hamHat (exampleElt K) exampleElt_odd exampleElt_sq

/-- `H⁺ = U⁻¹ H⁻ U` for the unit `U` of a plane at the letter `0`. -/
def exampleHam' (K : ℝ≥0) : Ham (parityHat exampleVars K) := (exampleHam K).conj (planeUnit exampleVars K 0 one_pos) (planeUnit_even not_odd_zero one_pos)

theorem p_one_ne_zero : W.p exampleVars 1 ≠ 0 := by
  classical
  intro h
  have h1 : (W.p exampleVars 1).1 ⟨0, Finsupp.single 1 1, 0, 0⟩ = 0 := by rw [h]; rfl
  unfold W.p at h1
  rw [mon_apply, if_pos ⟨rfl, fun o _ => ⟨by simp, by simp only [Finsupp.single_apply]; split_ifs <;> omega⟩⟩] at h1
  exact one_ne_zero h1

/-- **`H⁺ ≠ H⁻`.** -/
theorem exampleHam_ne : (exampleHam' K).H ≠ (exampleHam K).H := by
  classical
  intro h
  have h0 : Commute (mon exampleVars cylMon) (W.p exampleVars 0) := commute_of_mon (commute_plane_of_conj (f := exampleElt K) one_pos h)
  have h1 : Commute (W.p exampleVars 0) (W.q exampleVars 0 * W.p exampleVars 1) := by
    rw [W.q_mul_p]; exact commute_of_mon h0.symm
  have h2 : W.p exampleVars 0 * W.p exampleVars 1 = W.p exampleVars 1 * W.p exampleVars 0 := by
    rw [W.pp, show sgn exampleVars 0 1 = 1 by simp [sgn, not_odd_zero], one_smul]
  have h3 : W.p exampleVars 0 * W.q exampleVars 0 = W.q exampleVars 0 * W.p exampleVars 0 + (exampleVars.κ 0 : ℚ) • W.ħ exampleVars := by
    rw [W.p_mul_q_self, show sgn exampleVars 0 0 = 1 by simp [sgn, not_odd_zero], one_smul]
  have h4 : W.q exampleVars 0 * W.p exampleVars 1 * W.p exampleVars 0 =
      W.q exampleVars 0 * W.p exampleVars 1 * W.p exampleVars 0 + (exampleVars.κ 0 : ℚ) • (W.ħ exampleVars * W.p exampleVars 1) := by
    calc W.q exampleVars 0 * W.p exampleVars 1 * W.p exampleVars 0 = W.p exampleVars 0 * W.q exampleVars 0 * W.p exampleVars 1 := by rw [← h1.eq, mul_assoc]
      _ = _ := by rw [h3, add_mul, smul_mul_assoc, mul_assoc, h2, mul_assoc]
  rcases smul_eq_zero.1 (left_eq_add.1 h4) with h5 | h5
  · exact (exampleVars.κ_pos 0).ne' (by exact_mod_cast h5)
  · refine p_one_ne_zero ?_
    rw [← one_mul (W.p exampleVars 1), ← W.ħinv_mul_ħ, mul_assoc, h5, mul_zero]

theorem example_eq : (exampleHam K).H * (1 + planeN exampleVars K 0 1) = (1 + planeN exampleVars K 0 1) * (exampleHam' K).H := by
  have h := ((exampleHam K).intertwines_conj (planeUnit exampleVars K 0 one_pos) (planeUnit_even not_odd_zero one_pos)).eq
  rwa [planeUnit_val] at h

/-- **All hypotheses of `geomIso` hold with `H⁺ ≠ H⁻`.** -/
def exampleIso (K : ℝ≥0) : (exampleHam K).homology ≃+* (exampleHam' K).homology :=
  geomIso (elementary_plane 0 one_pos) (hasFactors_plane 0 one_pos) (planeN_even not_odd_zero 1) example_eq

/-- The hypotheses of `geomIso_eq` hold, here for `L = 0`. -/
theorem exampleIso_homotopy : geomIso (elementary_plane 0 one_pos) (hasFactors_plane 0 one_pos) (planeN_even not_odd_zero 1) (example_eq (K := K)) = exampleIso K :=
  geomIso_eq (L := 0) _ _ _ _ _ _ _ _ (WHat.ext fun _ => (mul_zero _).trans neg_zero.symm) (by rw [mul_zero, zero_mul, add_zero, add_zero])

end SFT.Weyl
