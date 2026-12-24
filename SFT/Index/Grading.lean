import SFT.Index.OrbitIndex
import SFT.ReebTube

/-!
# The grading and the parity of a periodic orbit

**Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Definition 15.4.**  For a non-degenerate periodic orbit `([γ], T, k)` in `Q`,
`dim Q = 2n - 1`,
`parity([γ], T, k) = CZ([γ], T, k) + n - 3 mod 2`.

* `orbitGrading`: the integer `μ^φ + n - 3`; it depends on the special coordinates `φ`: `orbitGrading_change`.
* **`orbitParity`**: Definition 15.4; **`orbitParity_eq`**: it does not depend on `φ` nor on `J`.
* **`orbitParity_sign`**: `parity = 0` if and only if `det(1 - Tφ_T|ξ) > 0`, that is `(-1)^{parity} = sign det(1 - Tφ_T|ξ)`.
* **`isBad_iff_orbitParity`**: `([γ], T, k)` is bad if and only if its parity is not that of the orbit `([γ], T/k, 1)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module
open scoped Manifold RealInnerProductSpace

/-- Smoothness `C^∞`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : ComplexStr F}
  {P : PeriodicOrbit E Q} {φ : SpecialCoord J J₀} (hP : IsReebOrbit H P) (hφ : φ.IsFor P) (hn : P.IsNondegenerate H)

/-- **The grading** `μ^φ([γ], T, k) + n - 3`. -/
def orbitGrading : ℤ := orbitIndex hP hφ hn + n - 3

/-- **Definition 15.4**: the parity `CZ([γ], T, k) + n - 3 mod 2`. -/
def orbitParity : ZMod 2 := (orbitGrading hP hφ hn : ZMod 2)

/-- The change of the coordinates changes the grading by `2 k μ_M(U_{(φ,ψ)})`. -/
theorem orbitGrading_change {ψ : SpecialCoord J J₀} (hψ : ψ.IsFor P) {c : ℝ} (hc : SpecialCoord.IsPhase φ ψ c) :
    orbitGrading hP hψ hn = orbitGrading hP hφ hn +
      2 * (P.k * maslov (spLoop (SpecialCoord.transLoop hc (hφ.solves hP) P.minPeriod_pos.ne'))) := by
  rw [orbitGrading, orbitGrading, orbitIndex_change hP hφ hn hψ hc]; ring

theorem orbitParity_eq_iff {P' : PeriodicOrbit E Q} {J' : H.CompatibleJ} {J₀' : ComplexStr F} {ψ : SpecialCoord J' J₀'} (hP' : IsReebOrbit H P')
    (hψ : ψ.IsFor P') (hn' : P'.IsNondegenerate H) :
    orbitParity hP hφ hn = orbitParity hP' hψ hn' ↔ (Even (orbitIndex hP hφ hn) ↔ Even (orbitIndex hP' hψ hn')) := by
  rw [orbitParity, orbitParity, ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd, ← Int.even_sub, orbitGrading, orbitGrading]
  rw [show orbitIndex hP hφ hn + n - 3 - (orbitIndex hP' hψ hn' + n - 3) = orbitIndex hP hφ hn - orbitIndex hP' hψ hn' by ring]
  exact even_iff_two_dvd.symm

/-- **The parity depends neither on the special coordinates nor on `J`.** -/
theorem orbitParity_eq {J' : H.CompatibleJ} {J₀' : ComplexStr F} {ψ : SpecialCoord J' J₀'} (hψ : ψ.IsFor P) :
    orbitParity hP hφ hn = orbitParity hP hψ hn := (orbitParity_eq_iff hP hφ hn hP hψ hn).2 (orbitIndex_parity hP hφ hn hψ)

/-- `n - 1` is the complex dimension of `ξ`. -/
theorem cdim_add_one (hP : IsReebOrbit H P) (hφ : φ.IsFor P) (hn : P.IsNondegenerate H) : J₀.cdim + 1 = n := by
  obtain ⟨γ, hγ⟩ := P.reps_nonempty
  obtain ⟨e, -⟩ := linReturn_conj_arc hP hφ hn hγ 0
  have h1 := e.finrank_eq
  have h2 := finrank_xi H (γ.1 0)
  have h3 := J₀.finrank_eq
  have h4 := H.one_le
  omega

/-- **The parity is the sign of `det(1 - Tφ_T|ξ)`** (§15.3 and Definition 15.4). -/
theorem orbitParity_sign {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) (t : S¹) :
    orbitParity hP hφ hn = 0 ↔ 0 < LinearMap.det (1 - linReturn H P γ.1 t) := by
  have h1 := orbitIndex_sign hP hφ hn hγ t
  have h2 := cdim_add_one hP hφ hn
  rw [orbitParity, ZMod.intCast_zmod_eq_zero_iff_dvd, orbitGrading]
  have h3 : ((2 : ℕ) : ℤ) ∣ orbitIndex hP hφ hn + n - 3 ↔ Even (orbitIndex hP hφ hn + J₀.cdim) := by
    rw [even_iff_two_dvd]; push_cast [← h2]; omega
  rw [h3]
  rcases Int.even_or_odd (orbitIndex hP hφ hn + J₀.cdim) with h | h
  · rw [h.neg_one_zpow, one_mul] at h1; exact iff_of_true h h1
  · rw [h.neg_one_zpow] at h1; exact iff_of_false (Int.not_even_iff_odd.2 h) (by linarith)

/-- **Bad orbits and the parity**: `([γ], T, k)` is bad if and only if its parity differs from that of `([γ], T/k, 1)`. -/
theorem isBad_iff_orbitParity :
    IsBad H P ↔ orbitParity hP hφ hn ≠ orbitParity (P := P.prime) hP.prime hφ (hP.nondegenerate_prime hn) := by
  rw [isBad_iff_parity hP hφ hn]
  exact not_congr (orbitParity_eq_iff hP hφ hn (P' := P.prime) hP.prime hφ (hP.nondegenerate_prime hn)).symm

end SFT
