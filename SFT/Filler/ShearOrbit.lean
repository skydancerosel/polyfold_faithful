import SFT.Filler.ShearContracts

/-!
# The shear for the decoration at a periodic orbit

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Theorem 3.28, §11 and §18.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, Definitions 3.1.7 and 3.1.11.

The parameters at a periodic orbit are `v = (r, (c^x, c^y, m, ϑ))`, centred at `(0, p₀)`.

* **`isShearDir_orbit`**: the direction of `ϑ` satisfies `IsShearDir`, for every orbit and every covering number `k`: the loops on the second half have the phase `m + kϑ`, and `a = ρ e^{-2πiϑ}`.
* `a_add_phase`: `m` does not occur in the gluing.
* **`contracts_orbit`**: the filled section after the shear has the estimate `Contracts` on every level with the family `orbLinFill` at `(r, c^x, c^y, m, ϑ₀)`, for all `ϑ = ϑ₀ + θ` with `θ` near `0`, for all weights.
* **`contracts_orbit_vars`**: the same with `m` and `θ` as variables.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Manifold
open Set Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev SFT.Fredholm GWMemoir GWMemoir.SobAlg GWMemoir.Neck SFT.Orbit

noncomputable section

namespace SFT.Filler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ} {P : PeriodicOrbit E Q} {γ : EmbeddedLoop E Q}

/-- The direction of the decoration `ϑ`. -/
def dirϑ : ℝ × Par4 := (0, (0, 0, 0, 1))

/-- The phase `m` as a variable. -/
def phaseDir : ℝ →L[ℝ] ℝ × Par4 := (ContinuousLinearMap.id ℝ ℝ).smulRight (0, (0, 0, 1, 0))

lemma phX_dir (p₀ : Par4) (v : ℝ × Par4) (w : ℝ) : phX p₀ (v + w • dirϑ) = phX p₀ v := by simp [phX, dirϑ]

lemma phY_dir (k : ℤ) (p₀ : Par4) (v : ℝ × Par4) (w : ℝ) : phY k p₀ (v + w • dirϑ) = phY k p₀ v + k * w := by simp [phY, dirϑ]; ring

/-- `a(v + θe) = a(v) e^{-2πiθ}`. -/
lemma coreGl_dir (T : ℝ) (p₀ : Par4) (v : ℝ × Par4) (w : ℝ) : coreGl T (cenPar p₀ (v + w • dirϑ)) = coreGl T (cenPar p₀ v) * Complex.exp (-2 * Real.pi * Complex.I * w) := by
  simp only [coreGl, orbitGluing, cenPar, dirϑ, Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, add_zero]
  rw [mul_assoc (_ : ℂ) (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
  congr 2
  push_cast; ring

/-- `m` does not occur in the gluing. -/
lemma a_add_phase (T : ℝ) (p₀ : Par4) (v : ℝ × Par4) (w : ℝ) : coreGl T (cenPar p₀ (v + phaseDir w)) = coreGl T (cenPar p₀ v) := by
  simp [coreGl, cenPar, phaseDir]

/-- **The direction of `ϑ` at a periodic orbit.** -/
theorem isShearDir_orbit (c : OrbitChart E (γ.1 : S1 → Q) (Fin n)) {A : (Fin n → ℝ) → SFT.Orbit.Tgt (Fin n) →L[ℝ] SFT.Orbit.Tgt (Fin n)} (hA : ContDiff ℝ ∞ A) (p₀ : Par4) :
    IsShearDir (c.neck γ.2 hA (k_ne_zero P) P.T p₀) (c.dataAt γ.2 hA P.k (contDiff_phX p₀)) (c.dataAt γ.2 hA P.k (contDiff_phY P.k p₀)) dirϑ where
  a v w := coreGl_dir P.T p₀ v w
  Dx_J _ _ _ := rfl
  Dx_q v w t := congrArg (fun s => c.hat (P.k * t + s)) (phX_dir p₀ v w)
  Dy := { J := fun _ _ _ => rfl
          q := fun v w t => congrArg c.hat (by change P.k * t + phY P.k p₀ (v + w • dirϑ) = P.k * (t + w) + phY P.k p₀ v; rw [phY_dir]; push_cast; ring) }
  Jx j i v w t := congrArg (fun s => (c.loops γ.2 hA P.k).J j i (((P.k : ℤ) : ℝ) * t + s)) (phX_dir p₀ v w)
  Sx j i v w t := congrArg (fun s => (c.loops γ.2 hA P.k).S j i (((P.k : ℤ) : ℝ) * t + s)) (phX_dir p₀ v w)
  Xx j i v w t := congrArg (fun s => (c.loops γ.2 hA P.k).X j i (((P.k : ℤ) : ℝ) * t + s)) (phX_dir p₀ v w)
  Yx j i v w t := congrArg (fun s => (c.loops γ.2 hA P.k).Y j i (((P.k : ℤ) : ℝ) * t + s)) (phX_dir p₀ v w)
  Jy j i v w t := congrArg ((c.loops γ.2 hA P.k).J j i) (by change ((P.k : ℤ) : ℝ) * t + phY P.k p₀ (v + w • dirϑ) = ((P.k : ℤ) : ℝ) * (t + w) + phY P.k p₀ v; rw [phY_dir]; ring)
  Sy j i v w t := congrArg ((c.loops γ.2 hA P.k).S j i) (by change ((P.k : ℤ) : ℝ) * t + phY P.k p₀ (v + w • dirϑ) = ((P.k : ℤ) : ℝ) * (t + w) + phY P.k p₀ v; rw [phY_dir]; ring)
  Xy j i v w t := congrArg ((c.loops γ.2 hA P.k).X j i) (by change ((P.k : ℤ) : ℝ) * t + phY P.k p₀ (v + w • dirϑ) = ((P.k : ℤ) : ℝ) * (t + w) + phY P.k p₀ v; rw [phY_dir]; ring)
  Yy j i v w t := congrArg ((c.loops γ.2 hA P.k).Y j i) (by change ((P.k : ℤ) : ℝ) * t + phY P.k p₀ (v + w • dirϑ) = ((P.k : ℤ) : ℝ) * (t + w) + phY P.k p₀ v; rw [phY_dir]; ring)

section Main

variable (c : OrbitChart E (γ.1 : S1 → Q) (Fin n)) {A : (Fin n → ℝ) → SFT.Orbit.Tgt (Fin n) →L[ℝ] SFT.Orbit.Tgt (Fin n)} (hA : ContDiff ℝ ∞ A) {δ : ℕ → ℝ}
  (h0 : 0 < δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β) (p₀ : Par4) {h₀ : (pairSc 3 δ h0.le hmono (Option (Fin n))) 0}
  (hh : ∀ m, h₀ ∈ range ((pairSc 3 δ h0.le hmono (Option (Fin n))).toBase m)) {χ : ℝ → ℝ} (hχ : IsShearProfile χ) {L : ℝ} (hL : ∀ s ≤ -L, χ s = 1) (m : ℕ)

variable (P) in
/-- The filled section at the orbit on the level `m`. -/
def orbFillLvl (v : ℝ × Par4) (h : (pairSc 3 δ h0.le hmono (Option (Fin n))) m) : (pairSc 2 δ h0.le hmono (Option (Fin n))) m :=
  fillLvl (ℓ := 2) (c.neck γ.2 hA (k_ne_zero P) P.T p₀) (c.dataAt γ.2 hA P.k (contDiff_phX p₀)) (c.dataAt γ.2 hA P.k (contDiff_phY P.k p₀)) le_rfl δ h0 hmono hβ m v h

include hχ hL

-- The comparison of the two forms of the statement takes some seconds.
set_option maxHeartbeats 800000 in
/-- **The estimate at a periodic orbit after the shear**, `v = (r, p)` near `0` and `θ` near `0`. -/
theorem contracts_orbit : Contracts (fun (q : (ℝ × Par4) × ℝ) k => pairShear 2 δ h0.le hmono (Option (Fin n)) χ (-q.2) m
      (orbFillLvl P c hA h0 hmono hβ p₀ m (q.1 + q.2 • dirϑ) (pairShear 3 δ h0.le hmono (Option (Fin n)) χ q.2 m ((hh m).choose + k)))) (fun q => orbLinFill P c hA h0 hmono hβ p₀ hh q.1 m) (0, 0) := by
  have h1 := (zero_mem_neck c γ.2 hA (k_ne_zero P) P.T_pos p₀).1
  have h2 : (c.neck γ.2 hA (k_ne_zero P) P.T p₀).a 0 = 0 := coreGl_zero P.T (p₀ + 0)
  have h4 := contracts_fillLvl (ℓ := 2) (c.neck γ.2 hA (k_ne_zero P) P.T p₀) (c.dataAt γ.2 hA P.k (contDiff_phX p₀)) (c.dataAt γ.2 hA P.k (contDiff_phY P.k p₀)) le_rfl δ h0 hmono hβ hh h1 h2 m
  have h3 := contracts_shear (ℓ := 2) le_rfl hβ (isShearDir_orbit (P := P) c hA p₀) hχ hL h1 (eventually_length_ge _ h1 h2 L) h4
  exact h3

/-- **The same with the phase `m` and `θ` as variables**, `x = ((w, θ), k)`. -/
theorem contracts_orbit_vars : ∃ K : ℝ × Par4 → (ℝ × ℝ) →L[ℝ] (pairSc 2 δ h0.le hmono (Option (Fin n))) m, StrongAt K 0 ∧
    Contracts (fun v (x : (ℝ × ℝ) × (pairSc 3 δ h0.le hmono (Option (Fin n))) m) => pairShear 2 δ h0.le hmono (Option (Fin n)) χ (-x.1.2) m
      (orbFillLvl P c hA h0 hmono hβ p₀ m (v + phaseDir x.1.1 + x.1.2 • dirϑ) (pairShear 3 δ h0.le hmono (Option (Fin n)) χ x.1.2 m ((hh m).choose + x.2)))) (fun v => (K v).coprod (orbLinFill P c hA h0 hmono hβ p₀ hh v m)) 0 := by
  have h1 := (zero_mem_neck c γ.2 hA (k_ne_zero P) P.T_pos p₀).1
  have h2 : (c.neck γ.2 hA (k_ne_zero P) P.T p₀).a 0 = 0 := coreGl_zero P.T (p₀ + 0)
  exact contracts_shear_vars (ℓ := 2) le_rfl hβ (isShearDir_orbit (P := P) c hA p₀) hχ hL h1 (eventually_length_ge _ h1 h2 L) phaseDir (fun v w => a_add_phase P.T p₀ v w) (contracts_fillLvl _ _ _ le_rfl δ h0 hmono hβ hh h1 h2 m)

end Main

end SFT.Filler
