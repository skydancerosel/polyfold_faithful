import SFT.Index.FundamentalArc
import SFT.Index.ReturnSigns

/-!
# The Conley–Zehnder index of a periodic orbit

**Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, 18.24 and §15.3.**  Let `([γ], T, k)` be a
non-degenerate periodic orbit and `φ` special coordinates for it.  The index `μ^φ` is `μ_CZ(Φ)` for the arc
`Φ' = k B^φ(kt) Φ`, `Φ(0) = 1`.

## Main definitions

* `orbitArc`, **`orbitIndex`**: the arc and its index.

## Main results

* `orbitIndex_eq`: the index is that of any solution of `Φ' = k B(kt) Φ`, `Φ(0) = 1`.
* **`orbitIndex_change`**: `μ^ψ = μ^φ + 2 k μ_M(U_{(φ,ψ)})`.
* **`orbitIndex_sign`**: `(-1)^{μ + m}` is the sign of `det(1 - Tφ_T|ξ)`, `2m = rank ξ`.
* **`orbitIndex_parity`**: the parity of the index does not depend on `φ` (nor on `J`).
* **`isBad_iff_parity`**: `([γ], T, k)` is bad iff its index and the index of `([γ], T/k, 1)` have different parity.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module
open scoped Manifold RealInnerProductSpace unitInterval

/-- Smoothness `C^∞`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

/-! ### The determinant of a symplectic map -/

section Det

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {J : ComplexStr F}

/-- The determinant of a symplectic map is positive. -/
theorem Sp.det_pos (A : Sp J) : 0 < LinearMap.det (A : F →L[ℝ] F).toLinearMap := by
  have := pathConnectedSpace_Sp J
  obtain ⟨γ⟩ := PathConnectedSpace.joined (1 : Sp J) A
  have hc : Continuous fun t : I => LinearMap.det (γ t : F →L[ℝ] F).toLinearMap :=
    ContinuousLinearMap.continuous_det.comp (continuous_subtype_val.comp γ.continuous)
  by_contra h
  have h1 : (fun t : I => LinearMap.det (γ t : F →L[ℝ] F).toLinearMap) 1 ≤ 0 := by
    change LinearMap.det (γ 1 : F →L[ℝ] F).toLinearMap ≤ 0
    rw [γ.target]; exact not_lt.1 h
  have h0 : 0 ≤ (fun t : I => LinearMap.det (γ t : F →L[ℝ] F).toLinearMap) 0 := by
    change 0 ≤ LinearMap.det (γ 0 : F →L[ℝ] F).toLinearMap
    rw [γ.source]
    change 0 ≤ LinearMap.det (LinearMap.id : F →ₗ[ℝ] F)
    rw [LinearMap.det_id]; exact zero_le_one
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨1, h1⟩ ⟨0, h0⟩
  exact Sp.det_ne_zero (γ t) ht

end Det

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {n : ℕ} {H : StableHamiltonian E Q n}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {J : H.CompatibleJ} {J₀ : ComplexStr F} {P : PeriodicOrbit E Q}

/-! ### The index -/

theorem exists_orbitArc {φ : SpecialCoord J J₀} (hP : IsReebOrbit H P) (hφ : φ.IsFor P) (hn : P.IsNondegenerate H) :
    ∃ Φ : SpArc J₀, IsFundamental (coverLoop P.k (φ.B P.minPeriod)) Φ :=
  exists_fundamental_arc (isSymmLoop_cover (φ.B_symm (hφ.solves hP)) P.k) fun _ h0 hX =>
    (SpecialCoord.isNondegenerate_iff_special hP hφ h0 hX).1 hn

/-- **The arc `Φ ∈ Σ` of a non-degenerate periodic orbit** in the special coordinates `φ`. -/
def orbitArc {φ : SpecialCoord J J₀} (hP : IsReebOrbit H P) (hφ : φ.IsFor P) (hn : P.IsNondegenerate H) : SpArc J₀ :=
  (exists_orbitArc hP hφ hn).choose

theorem orbitArc_spec {φ : SpecialCoord J J₀} (hP : IsReebOrbit H P) (hφ : φ.IsFor P) (hn : P.IsNondegenerate H) :
    IsFundamental (coverLoop P.k (φ.B P.minPeriod)) (orbitArc hP hφ hn) := (exists_orbitArc hP hφ hn).choose_spec

/-- **The Conley–Zehnder index `μ^φ([γ], T, k)`** relative to the special coordinates `φ`. -/
def orbitIndex {φ : SpecialCoord J J₀} (hP : IsReebOrbit H P) (hφ : φ.IsFor P) (hn : P.IsNondegenerate H) : ℤ :=
  cz (orbitArc hP hφ hn)

variable {φ : SpecialCoord J J₀} (hP : IsReebOrbit H P) (hφ : φ.IsFor P) (hn : P.IsNondegenerate H)

/-- The index is that of the solution of `Φ' = k B(kt) Φ`, `Φ(0) = 1`. -/
theorem orbitIndex_eq {Φ : SpArc J₀} (h : IsFundamental (coverLoop P.k (φ.B P.minPeriod)) Φ) :
    orbitIndex hP hφ hn = cz Φ := by
  rw [orbitIndex, (orbitArc_spec hP hφ hn).unique h]

/-- **The change of the coordinates**: `μ^ψ = μ^φ + 2 k μ_M(U_{(φ,ψ)})`, `U_{(φ,ψ)}` the unitary loop of 18.17. -/
theorem orbitIndex_change {ψ : SpecialCoord J J₀} (hψ : ψ.IsFor P) {c : ℝ} (hc : SpecialCoord.IsPhase φ ψ c) :
    orbitIndex hP hψ hn = orbitIndex hP hφ hn +
      2 * (P.k * maslov (spLoop (SpecialCoord.transLoop hc (hφ.solves hP) P.minPeriod_pos.ne'))) :=
  cz_transform (ψ.B_symm (hψ.solves hP)) _
    (fun t => SpecialCoord.hasDerivAt_transU hc (hφ.solves hP) P.minPeriod_pos.ne' t) P.k (orbitArc_spec hP hφ hn)
    (orbitArc_spec hP hψ hn)

/-- For any two special coordinates for the orbit there is a loop as in `orbitIndex_change`. -/
theorem exists_orbitIndex_change {ψ : SpecialCoord J J₀} (hψ : ψ.IsFor P) : ∃ α : C(S¹, Sp J₀),
    (∀ t, Sp.IsUnitary (α t)) ∧ orbitIndex hP hψ hn = orbitIndex hP hφ hn + 2 * (P.k * maslov α) := by
  obtain ⟨c, hc⟩ := SpecialCoord.exists_phase hφ hψ
  exact ⟨_, fun t => Sp.isUnitary_ofUnitary (UnitaryLoop.complex _ t) (UnitaryLoop.isom _ t),
    orbitIndex_change hP hφ hn hψ hc⟩

/-! ### The parity -/

/-- The return map is conjugate to the end point of the arc. -/
theorem linReturn_conj_arc {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) (t : S¹) :
    ∃ e : F ≃ₗ[ℝ] H.xi (γ.1 t), linReturn H P γ.1 t =
      e.conj ((orbitArc hP hφ hn).path 1 : F →L[ℝ] F).toLinearMap := by
  obtain ⟨X, hX, hX'⟩ := orbitArc_spec hP hφ hn
  have h0 : X 0 = ContinuousLinearMap.id ℝ F := by
    have := hX' 0
    rw [(orbitArc hP hφ hn).zero, Icc.coe_zero] at this; exact this.symm
  have h2 := SpecialCoord.linReturn_conj_special hP hφ h0 hX
  have h1 := hX' 1
  rw [Icc.coe_one] at h1
  obtain ⟨γ', hγ', e'⟩ := id hφ
  rw [e'] at h2
  obtain ⟨e, he⟩ := h2
  obtain ⟨B, hB⟩ := linReturn_conj hP hγ' hγ ((0 : ℝ) : S¹) t
  refine ⟨e.trans B, ?_⟩
  rw [h1, hB, he]; rfl

theorem det_conj_equiv {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] (e : V ≃ₗ[ℝ] W)
    (A : V →ₗ[ℝ] V) : LinearMap.det (e.conj A) = LinearMap.det A := by
  rw [LinearEquiv.conj_apply]; exact LinearMap.det_conj A e

theorem det_conj_poly {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] (e : V ≃ₗ[ℝ] W)
    (A : V →ₗ[ℝ] V) (k : ℕ) : LinearMap.det (1 - e.conj A ^ k) = LinearMap.det (1 - A ^ k) := by
  have h : (1 : W →ₗ[ℝ] W) - e.conj A ^ k = e.conj (1 - A ^ k) := by
    have h1 := map_sub (e.conjAlgEquiv ℝ) 1 (A ^ k)
    rw [map_one, map_pow] at h1; exact h1.symm
  rw [h, det_conj_equiv]

/-- **`(-1)^{μ + m}` is the sign of `det(1 - Tφ_T|ξ)`**, `m` the complex dimension of `ξ` (§15.3). -/
theorem orbitIndex_sign {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) (t : S¹) :
    0 < (-1 : ℝ) ^ (orbitIndex hP hφ hn + J₀.cdim) * LinearMap.det (1 - linReturn H P γ.1 t) := by
  obtain ⟨e, he⟩ := linReturn_conj_arc hP hφ hn hγ t
  have h1 := det_conj_poly e ((orbitArc hP hφ hn).path 1 : F →L[ℝ] F).toLinearMap 1
  rw [pow_one, pow_one] at h1
  rw [he, h1]
  exact cz_parity _

/-- Two exponents which give the same signs have the same parity. -/
theorem parity_eq_iff {a b : ℤ} {d d' : ℝ} (h : 0 < (-1 : ℝ) ^ a * d) (h' : 0 < (-1 : ℝ) ^ b * d') :
    (Even a ↔ Even b) ↔ 0 < d * d' := by
  have key : ∀ {a : ℤ} {d : ℝ}, 0 < (-1 : ℝ) ^ a * d → (Even a ∧ 0 < d) ∨ (¬ Even a ∧ d < 0) := fun {a d} h => by
    rcases Int.even_or_odd a with h1 | h1
    · rw [h1.neg_one_zpow, one_mul] at h; exact Or.inl ⟨h1, h⟩
    · rw [h1.neg_one_zpow] at h; exact Or.inr ⟨Int.not_even_iff_odd.2 h1, by linarith⟩
  rcases key h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases key h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · simp only [h1, h3, true_iff]; exact mul_pos h2 h4
  · simp only [h1, h3, true_iff, false_iff]; exact not_lt.2 (mul_nonpos_of_nonneg_of_nonpos h2.le h4.le)
  · simp only [h1, h3, iff_true, false_iff]; exact not_lt.2 (mul_nonpos_of_nonpos_of_nonneg h2.le h4.le)
  · simp only [h1, h3, true_iff]; exact mul_pos_of_neg_of_neg h2 h4

/-- **The parity of the index does not depend on the special coordinates**, nor on the choice of `J`. -/
theorem orbitIndex_parity {J' : H.CompatibleJ} {J₀' : ComplexStr F} {ψ : SpecialCoord J' J₀'} (hψ : ψ.IsFor P) :
    Even (orbitIndex hP hφ hn) ↔ Even (orbitIndex hP hψ hn) := by
  obtain ⟨γ, hγ⟩ := P.reps_nonempty
  have h1 := orbitIndex_sign hP hφ hn hγ 0
  have h2 := orbitIndex_sign hP hψ hn hγ 0
  have hd : J₀.cdim = J₀'.cdim := by have := J₀.finrank_eq; have := J₀'.finrank_eq; omega
  have hne : LinearMap.det (1 - linReturn H P γ.1 0) ≠ 0 := fun h => by rw [h, mul_zero] at h1; exact lt_irrefl _ h1
  have h3 := (parity_eq_iff h1 h2).2 (mul_self_pos.2 hne)
  rw [hd, Int.even_add, Int.even_add] at h3
  tauto

/-! ### Bad orbits -/

include hP hn in
/-- If `([γ], T, k)` is non-degenerate, so is `([γ], T/k, 1)`. -/
theorem IsReebOrbit.nondegenerate_prime : P.prime.IsNondegenerate H := by
  obtain ⟨γ, hγ⟩ := P.reps_nonempty
  refine (isNondegenerate_iff hP.prime (γ := γ) hγ 0).2 fun h => ?_
  have h1 := (isNondegenerate_iff hP hγ 0).1 hn
  refine h1 ?_
  rw [linReturn_eq_pow hP hγ 0]
  have h2 := spectrum.pow_mem_pow (linReturn H P.prime γ.1 0) P.k h
  rwa [one_pow] at h2

theorem det_pos_of_conj {V : Type*} [AddCommGroup V] [Module ℝ V] (e : F ≃ₗ[ℝ] V) (A : Sp J₀) {B : V →ₗ[ℝ] V}
    (h : B = e.conj (A : F →L[ℝ] F).toLinearMap) : 0 < LinearMap.det B ∧ Even (finrank ℝ V) := by
  refine ⟨by rw [h, det_conj_equiv]; exact Sp.det_pos _, ?_⟩
  rw [← e.finrank_eq, J₀.finrank_eq]; exact even_two_mul _

/-- The comparison of the signs of `det(1 - A^k)` and `det(1 - A)`. -/
theorem parity_iff_of_signs {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V] (A : V →ₗ[ℝ] V)
    (hdet : 0 < LinearMap.det A) (hdim : Even (finrank ℝ V)) {k : ℕ} (hk0 : 0 < k) {a b : ℤ} {m : ℕ}
    (h1 : 0 < (-1 : ℝ) ^ (a + m) * LinearMap.det (1 - A ^ k)) (h2 : 0 < (-1 : ℝ) ^ (b + m) * LinearMap.det (1 - A)) :
    (Even a ↔ Even b) ↔ (Odd k ∨ Even (numNeg A)) := by
  have h3 := parity_eq_iff h1 h2
  have h0 : LinearMap.det (1 - A ^ k) ≠ 0 := fun h => by rw [h, mul_zero] at h1; exact lt_irrefl _ h1
  have h5 : (Even a ↔ Even b) ↔ 0 < LinearMap.det (1 - A ^ k) * LinearMap.det (1 - A) := by
    rw [← h3, Int.even_add, Int.even_add]; tauto
  rw [h5]
  rcases Nat.even_or_odd k with hk | hk
  · have h6 := det_one_sub_pow_even A hdet hdim hk hk0 h0
    rcases Nat.even_or_odd (numNeg A) with h7 | h7
    · rw [h7.neg_one_pow, one_mul] at h6
      exact ⟨fun _ => Or.inr h7, fun _ => h6⟩
    · rw [h7.neg_one_pow] at h6
      refine ⟨fun h8 => absurd h8 (by linarith), fun h8 => ?_⟩
      rcases h8 with h8 | h8
      · exact absurd hk (Nat.not_even_iff_odd.2 h8)
      · exact absurd h8 (Nat.not_even_iff_odd.2 h7)
  · exact ⟨fun _ => Or.inl hk, fun _ => det_one_sub_pow_odd A hk h0⟩

/-- **The parity of the index of the cover**: the indices of `([γ], T, k)` and `([γ], T/k, 1)` have the same parity iff `k`
is odd or the number `e` of eigenvalues of the return map of `([γ], T/k, 1)` in `(-1, 0)` is even. -/
theorem orbitIndex_prime_parity (hn' : P.prime.IsNondegenerate H) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) (t : S¹) :
    (Even (orbitIndex hP hφ hn) ↔ Even (orbitIndex (P := P.prime) hP.prime hφ hn')) ↔
      (Odd P.k ∨ Even (numNeg (linReturn H P.prime γ.1 t))) := by
  have h1 := orbitIndex_sign hP hφ hn hγ t
  have h2 := orbitIndex_sign (P := P.prime) hP.prime hφ hn' (γ := γ) hγ t
  rw [linReturn_eq_pow hP hγ t] at h1
  obtain ⟨e, he⟩ := linReturn_conj_arc (P := P.prime) hP.prime hφ hn' (γ := γ) hγ t
  obtain ⟨h3, h4⟩ := det_pos_of_conj e _ he
  exact parity_iff_of_signs _ h3 h4 P.one_le h1 h2

/-- **Bad orbits** (Definition 15.3): `([γ], T, k)` is bad if and only if the parity of its index differs from the parity
of the index of the underlying orbit `([γ], T/k, 1)`. -/
theorem isBad_iff_parity :
    IsBad H P ↔ ¬ (Even (orbitIndex hP hφ hn) ↔
      Even (orbitIndex (P := P.prime) hP.prime hφ (hP.nondegenerate_prime hn))) := by
  obtain ⟨γ, hγ⟩ := P.reps_nonempty
  rw [isBad_iff hP hγ 0, orbitIndex_prime_parity hP hφ hn _ hγ 0, not_or, Nat.not_odd_iff_even, Nat.not_even_iff_odd]

end SFT
