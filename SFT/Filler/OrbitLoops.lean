import SFT.Filler.LinearChart
import SFT.Fredholm.OrbitFiller

/-!
# The loops of a Reeb orbit in the splicing core

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Definitions 3.2, 3.43; *Lectures on Polyfolds and Symplectic Field Theory*
(arXiv 1808.07147), §11 and Definition 18.21.

`c` is a map `Φ : U ⊂ Q → ℝⁿ` near an embedded loop `γ` (`SFT.Fredholm.OrbitChart`), and `γ̂ = Φ ∘ γ` is injective, for instance because `Φ` is.

* `OrbitChart.hatLoop`: `γ̂` as a loop in `ℝⁿ`; `isLoopEmbedding_hatLoop`.
* **`OrbitChart.orbitRN`**: the weighted periodic orbit `([γ̂], T, k, δ)` in `ℝⁿ` for a periodic orbit `([γ], T, k)` and weights `δ`.
* **`isCoreLoops_loops`**: the loops `X`, `Y` of `OrbitChart.loops` are those of the splicing core of `SFT.Filler.LinearChart`.
* **`linProj_eq_neck`**: so `π_{(r, p₀ + p)}` of the core is the projection of the data `OrbitChart.neck`, which have the filler.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck SFT.Fredholm

noncomputable section

namespace SFT.Filler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}

/-! ## 1. The loop in `ℝⁿ` -/

section Loop

variable {γ : S1 → Q} (c : OrbitChart E γ (Fin n))

/-- `γ̂ = Φ ∘ γ : S¹ → ℝⁿ`. -/
def hatLoop (t : S1) : RN n := WithLp.toLp 2 (c.Φ (γ t))

/-- `ℝ^ι → ℝⁿ`, the identity on coordinates. -/
def toRN (n : ℕ) : (Fin n → ℝ) ≃L[ℝ] RN n := (EuclideanSpace.equiv (Fin n) ℝ).symm

lemma hatLoop_coe (u : ℝ) : hatLoop c (u : S1) = toRN n (c.hat u) := rfl

variable (hγ : IsEmbeddedLoop E γ)
include hγ

lemma contDiff_hatLoop : ContDiff ℝ ∞ fun u : ℝ => hatLoop c (u : S1) := (toRN n).contDiff.comp (c.contDiff_hat hγ)

lemma deriv_hatLoop (u : ℝ) : deriv (fun u : ℝ => hatLoop c (u : S1)) u = toRN n (deriv c.hat u) :=
  ((toRN n).hasFDerivAt.comp_hasDerivAt u ((c.contDiff_hat hγ).differentiable (by simp) u).hasDerivAt).deriv

/-- **`γ̂` is a smooth embedding** if it is injective. -/
theorem isLoopEmbedding_hatLoop (hi : Injective (c.Φ ∘ γ)) : IsLoopEmbedding 𝓘(ℝ, RN n) (hatLoop c) where
  smooth := (contDiff_hatLoop c hγ).contMDiff
  inj a b h := hi ((toRN n).injective h)
  immersion u h := by
    rw [mfderiv_eq_fderiv] at h
    have h1 : deriv (fun u : ℝ => hatLoop c (u : S1)) u = 0 := by rw [← fderiv_apply_one_eq_deriv, h]; rfl
    rw [deriv_hatLoop c hγ] at h1
    exact c.deriv_hat_ne_zero hγ u ((toRN n).map_eq_zero_iff.1 h1)

end Loop

/-! ## 2. The orbit in `ℝⁿ` -/

section Orbit

variable [T2Space Q] {P : PeriodicOrbit E Q} {γ : EmbeddedLoop E Q} (c : OrbitChart E (γ.1 : S1 → Q) (Fin n)) (hi : Injective (c.Φ ∘ γ.1))

variable (P) in
/-- **The weighted periodic orbit `([γ̂], T, k, δ)` in `ℝⁿ`**, for a periodic orbit `P = ([γ], T, k)` and weights `0 < δ₀ < δ₁ < …`. -/
def orbitRN {δ : ℕ → ℝ} (h0 : 0 < δ 0) (hmono : StrictMono δ) : WOrbitRN n where
  toEmbeddedOrbit := EmbeddedOrbit.mk' (isLoopEmbedding_hatLoop c γ.2 hi) P.T_pos P.one_le
  δ := δ
  δ_pos := h0
  δ_mono := hmono

variable {δ : ℕ → ℝ} (h0 : 0 < δ 0) (hmono : StrictMono δ)

/-- `γ̂` is one of the parametrizations of the orbit. -/
lemma hatLoop_mem : hatLoop c ∈ (orbitRN P c hi h0 hmono).cls := ⟨0, shiftLoop_zero _⟩

lemma loopVel_hatLoop (u : ℝ) : loopVel (orbitLoop (hatLoop_mem (P := P) c hi h0 hmono)) u = toRN n (deriv c.hat u) :=
  deriv_hatLoop c γ.2 u

/-- `‖γ̂'‖²` is `velG 0`. -/
lemma velG_hatLoop : velG (orbitLoop (hatLoop_mem (P := P) c hi h0 hmono)) 0 = c.energy := by
  rw [velG, OrbitChart.energy, intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [velAverage_zero, add_zero]
  rw [loopVel_hatLoop, PiLp.inner_apply]
  rfl

/-- **The loops `X = (1, 0), (0, γ̂')`, `Y = (1, 0), (0, γ̂'/‖γ̂'‖²)` along the orbit are those of the splicing core.** -/
theorem isCoreLoops_loops (B : PhaseNorm (orbitLoop (hatLoop_mem (P := P) c hi h0 hmono)))
    {A : (Fin n → ℝ) → SFT.Orbit.Tgt (Fin n) →L[ℝ] SFT.Orbit.Tgt (Fin n)} (hA : ContDiff ℝ ∞ A) (k : ℕ) : IsCoreLoops B (c.loops γ.2 hA k) := by
  have hB : B.ρ 0 = c.energy⁻¹ := by
    have h1 := B.eq 0 (by rw [abs_zero]; exact B.η_pos)
    rw [velG_hatLoop] at h1
    exact eq_inv_of_mul_eq_one_left h1
  refine ⟨fun i u => ?_, fun i u => ?_, fun i u => ?_, fun i u => ?_⟩
  · cases i <;> rfl
  · rw [loopVel_hatLoop]; cases i <;> rfl
  · cases i <;> rfl
  · rw [loopVel_hatLoop, hB]
    cases i with
    | none => exact (mul_zero _).symm
    | some i => rfl

/-- **The splicing core is the one with the filler**: `π_{(r, p₀ + p)}` is `projOp` for the data `OrbitChart.neck` at `(r, p)`, `r ≥ 0`. -/
theorem linProj_eq_neck {β : ℝ → ℝ} (hβ : IsCutoff β) (B : PhaseNorm (orbitLoop (hatLoop_mem (P := P) c hi h0 hmono)))
    {A : (Fin n → ℝ) → SFT.Orbit.Tgt (Fin n) →L[ℝ] SFT.Orbit.Tgt (Fin n)} (hA : ContDiff ℝ ∞ A) (hk : ((orbitRN P c hi h0 hmono).k : ℤ) ≠ 0)
    (p₀ : Par4) {v : ℝ × Par4} (hv : v ∈ (c.neck γ.2 hA (k_ne_zero P) P.T p₀).D) (hr : 0 ≤ v.1) (h : (orbitSc n δ h0.le hmono) 0) :
    projO (hatLoop_mem (P := P) c hi h0 hmono) hβ B hk (cenPar p₀ v) h =
      swapSc n δ h0.le hmono 0 ((c.neck γ.2 hA (k_ne_zero P) P.T p₀).projOp (ℓ := 3) (by norm_num) δ h0.le hmono hβ v 0
        (unswapSc n δ h0.le hmono 0 h)) :=
  linProj_eq_orbitNeck hβ (contDiff_orbitLoop (hatLoop_mem (P := P) c hi h0 hmono)) B hk P.T (isCoreLoops_loops c hi h0 hmono B hA P.k) p₀ hv hr h

end Orbit

end SFT.Filler
