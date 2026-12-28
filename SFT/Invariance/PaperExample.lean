import SFT.Invariance.PaperConjugation

/-!
# Examples for the Weyl algebra of Eliashberg–Givental–Hofer

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2.

* **`exists_expRel_isPeriodic`**: the hypotheses of `WP.isoOverHbar` hold for `H₀ = ħ⁻¹ T q_0 p_1`, `F = ħ⁻¹ T p_0` and `H₁ = U⁻¹ H₀ U ≠ H₀`, with coefficients which are Laurent polynomials and with the relation `A = T(P) - T(N)` of contact forms.
* **`admP_and_not_admHat`**, **`admHat_and_not_admP`**: neither of the algebras `WP V pol` and `WHat V K` contains the other: the first has series like `∑_k q_o^k ħ^k`, the second has series like `∑_k ħ^{-k} T^k`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl

open Function
open scoped NNReal

/-! ## 1. An example for the invariance -/

namespace WHat

/-- The property of the monomials of the example. -/
def ExMon (m : Mon ℕ) : Prop := m.A = exampleVars.act m.p - exampleVars.act m.q ∧ 0 ≤ m.A

theorem isClosedProp_exMon : IsClosedProp ExMon where
  zero := ⟨(sub_self _).symm, le_rfl⟩
  contr := fun {m m' n} h h' hc => by
    obtain ⟨z, -, z1, z2, -, -⟩ := hc.act (V := exampleVars)
    refine ⟨?_, by rw [hc.A]; exact add_nonneg h.2 h'.2⟩
    rw [hc.A, h.1, h'.1]; linarith

theorem exMon_plane : ExMon (planeMon 0 1) := by
  refine ⟨?_, zero_le_one⟩
  simp [planeMon, Vars.act, exampleVars]

theorem exMon_cyl : ExMon cylMon := by
  refine ⟨?_, zero_le_one⟩
  simp [cylMon, Vars.act, exampleVars]

variable {K : ℝ≥0}

theorem exampleHbar_ne_zero {m : Mon ℕ} (h : (exampleHbar K).H.1 m ≠ 0) : m = cylMon := by
  classical
  change (mon exampleVars cylMon).1 m ≠ 0 at h
  rw [mon_apply] at h
  exact (ite_ne_right_iff.1 h).1.1

/-- The monomials of `H₁` satisfy `A = T(P) - T(N)` and `A ≥ 1`. -/
theorem exampleHbar'_ne_zero {m : Mon ℕ} (h : (exampleHbar' K).H.1 m ≠ 0) : ExMon m ∧ 1 ≤ m.A := by
  have hF := expData_plane (K := K) not_odd_zero one_pos
  have h0 : Has ExMon (planeN exampleVars K 0 1) := fun m hm => by rw [hF.supp m hm]; exact exMon_plane
  obtain ⟨j, l, h1, h2, h3⟩ := exists_of_mul_ne (f := (↑(nexpUnit hF)⁻¹ : WHat exampleVars K) * (exampleHbar K).H) (g := nexpUnit hF) h
  obtain ⟨i, k, h4, h5, h6⟩ := exists_of_mul_ne h1
  rw [nexpUnit_val] at h2
  have a1 := h0.nexp isClosedProp_exMon hF l h2
  have a2 := h0.nexp_inv isClosedProp_exMon hF i h4
  obtain rfl := exampleHbar_ne_zero h5
  refine ⟨isClosedProp_exMon.contr (isClosedProp_exMon.contr a2 exMon_cyl h6) a1 h3, ?_⟩
  rw [h3.A, h6.A]
  change (1 : ℝ) ≤ i.A + 1 + l.A
  linarith [a1.2, a2.2]

/-- **The hypotheses of `WP.isoOverHbar` hold with `H₁ ≠ H₀`**, for coefficients which are Laurent polynomials. -/
theorem exists_expRel_isPeriodic (K : ℝ≥0) : ∃ M₀ : Set (Mon ℕ), IsPeriodic exampleVars True M₀ ∧ ExpRel M₀ (exampleHbar K) (exampleHbar' K) ∧ (exampleHbar' K).H ≠ (exampleHbar K).H := by
  have hF := expData_plane (K := K) not_odd_zero one_pos
  let M₀ : Set (Mon ℕ) := {cylMon, planeMon 0 1} ∪ support (exampleHbar' K).H.1
  have key : ∀ m ∈ M₀, ExMon m ∧ 1 ≤ m.A := by
    rintro m ((rfl | rfl) | h)
    · exact ⟨exMon_cyl, le_rfl⟩
    · exact ⟨exMon_plane, le_rfl⟩
    · exact exampleHbar'_ne_zero h
  have hle : ∀ m ∈ M₀, exampleVars.act m.q ≤ exampleVars.act m.p := fun m hm => by linarith [(key m hm).1.1, (key m hm).2]
  have hM : Elementary exampleVars K M₀ :=
    { area_nonneg := fun m hm => (key m hm).1.2
      period := fun m hm => (hle m hm).trans (le_add_of_nonneg_right (mul_nonneg K.2 (key m hm).1.2))
      nu_pos := fun m hm h => absurd (key m hm).2 (by rw [h]; norm_num)
      finite := fun C => (((Set.toFinite {cylMon, planeMon 0 1}).union ((exampleHbar' K).H.2.2.2 C))).subset fun m hm => hm.1.elim Or.inl fun h => Or.inr ⟨h, hm.2⟩ }
  have hF' : ExpData M₀ (planeN exampleVars K 0 1) := ⟨hM, fun m hm => Or.inl (Or.inr (hF.supp m hm)), hF.even, hF.low⟩
  exact ⟨M₀, ⟨hle, fun _ m hm => (key m hm).1.1⟩, ⟨fun m hm => Or.inl (Or.inl (exampleHbar_ne_zero hm)), fun m hm => Or.inr hm, _, hF', conjHam_eq hF _⟩, exampleHbar_ne⟩

end WHat

/-! ## 2. The two algebras are different -/

variable {O : Type*} (V : Vars O)

/-- **`∑_k q_o^k ħ^k`** for an even letter `o`: the support is admissible for `WP V pol`, and it is the support of an element of the algebra of the source; it is not admissible for `WHat V K`. -/
theorem admP_and_not_admHat {o : O} (ho : ¬ V.odd o) (pol : Prop) (K : ℝ≥0) :
    V.AdmP pol (Set.range fun k : ℕ => (⟨Finsupp.single o k, 0, k, 0⟩ : Mon O)) ∧ ¬ V.AdmHat K (Set.range fun k : ℕ => (⟨Finsupp.single o k, 0, k, 0⟩ : Mon O)) := by
  constructor
  · have h1 : ∀ C, (V.band (Set.range fun k : ℕ => (⟨Finsupp.single o k, 0, k, 0⟩ : Mon O)) C).Finite := fun C => by
      refine ((Set.finite_Iic ⌊C⌋₊).image fun k : ℕ => (⟨Finsupp.single o k, 0, k, 0⟩ : Mon O)).subset ?_
      rintro _ ⟨⟨k, rfl⟩, -, h⟩
      exact ⟨k, Nat.le_floor (by exact_mod_cast h), rfl⟩
    refine ⟨?_, ⟨0, ?_⟩, fun C => ⟨(h1 C).image _, fun A => (h1 C).subset fun _ hm => hm.1, fun _ => h1 C⟩⟩
    · rintro _ ⟨k, rfl⟩ o' ho'
      refine ⟨?_, zero_le_one⟩
      change Finsupp.single o k o' ≤ 1
      have h : o' ≠ o := fun h => ho (by rw [← h]; exact ho')
      rw [Finsupp.single_eq_of_ne h]; exact zero_le_one
    · rintro _ ⟨k, rfl⟩
      simp [Mon.dg]
  · rintro ⟨-, ⟨c, hc⟩, -⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (c / V.T o)
    have h := (hc _ ⟨k, rfl⟩).2
    rw [div_lt_iff₀ (V.T_pos o)] at hk
    simp only [Vars.act, Finsupp.sum_zero_index, mul_zero, add_zero, zero_add, Finsupp.sum_single_index, Nat.cast_zero, zero_mul] at h
    linarith

/-- **`∑_k ħ^{-k} T^k`**: the support is admissible for `WHat V K` and not for `WP V pol`. -/
theorem admHat_and_not_admP (pol : Prop) (K : ℝ≥0) :
    V.AdmHat K (Set.range fun k : ℕ => (⟨0, 0, -k, k⟩ : Mon O)) ∧ ¬ V.AdmP pol (Set.range fun k : ℕ => (⟨0, 0, -k, k⟩ : Mon O)) := by
  constructor
  · refine ⟨?_, ⟨0, ?_⟩, fun C => ?_⟩
    · rintro _ ⟨k, rfl⟩ o _
      exact ⟨zero_le_one, zero_le_one⟩
    · rintro _ ⟨k, rfl⟩
      have h : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      refine ⟨by simp, ?_⟩
      simp only [Vars.act, Finsupp.sum_zero_index, zero_add, add_zero]
      exact mul_nonneg K.2 h
    · refine ((Set.finite_Iic ⌊C⌋₊).image fun k : ℕ => (⟨0, 0, -k, k⟩ : Mon O)).subset ?_
      rintro _ ⟨⟨k, rfl⟩, -, h, -⟩
      exact ⟨k, Nat.le_floor h, rfl⟩
  · rintro ⟨-, ⟨c, hc⟩, -⟩
    have h := hc _ ⟨(-c).toNat + 1, rfl⟩
    simp only [Mon.dg, map_zero, Nat.cast_zero, add_zero] at h
    omega

end SFT.Weyl
