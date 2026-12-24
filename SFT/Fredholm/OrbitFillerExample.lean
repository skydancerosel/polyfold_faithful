import SFT.Fredholm.OrbitFiller
import SFT.EllipsoidOrbits

/-!
# The filled Cauchy–Riemann operator near the orbits of an irrational ellipsoid

`ellSH hb` is the contact form of the ellipsoid with the ratio `b` on `S³`, non-degenerate if `b` is irrational, and `circOrb hb k hk` is the periodic orbit
`[t ↦ (e^{2πit}, 0)]` with the covering number `k` (`SFT.EllipsoidOrbits`).

* **`exists_isFilledVersion_ell`**: the conclusion of `exists_isFilledVersion_orbit` for this orbit, `ι = {1, 2, 3}`, `ℓ = 2`, every `k ≥ 1`; there are weights,
  a tube in `ℝ³` and an extension of `J̃`.
* The examples are `b = √2`, `k = 1` and `k = 2`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology Module
open scoped Manifold ContDiff
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck SFT.Orbit SFT.Filler SFT.Ellipsoid

noncomputable section

namespace SFT.Fredholm

/-- **The filled version near the orbit `z₂ = 0` of an irrational ellipsoid**, with the covering number `k`, at every smooth point with `r = 0`. -/
theorem exists_isFilledVersion_ell {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) (k : ℕ) (hk : 1 ≤ k) :
    ∃ (w : WeightSequence (ellCJ hb)) (c : OrbitChart R3 (circ b) (Fin 3)) (A : (Fin 3 → ℝ) → SFT.Orbit.Tgt (Fin 3) →L[ℝ] SFT.Orbit.Tgt (Fin 3))
      (hA : ContDiff ℝ ∞ A), c.Extends (ellCJ hb) A ∧ ∀ p₀ : Par4,
        let P := circOrb hb k hk
        let hγ := isEmbeddedLoop_circ hb
        let Dx := c.dataAt hγ hA P.k (contDiff_phX p₀)
        let Dy := c.dataAt hγ hA P.k (contDiff_phY P.k p₀)
        let N := c.neck hγ hA (k_ne_zero P) P.T p₀
        let δ : ℕ → ℝ := fun m => (w.δ m).δ (some ⟨P, isReebOrbit_circle hb k hk⟩)
        let h0 : 0 < δ 0 := (w.δ 0).pos _
        let hmono : StrictMono δ := w.strictMono _
        ∃ hF : ∀ v ∈ N.D ∩ N.C, N.a v ≠ 0 → N.IsoAt le_rfl δ h0.le hmono isCutoff_stdCutoff v,
          ∀ {h₀ : (pairSc 3 δ h0.le hmono (Option (Fin 3))) 0} (hh : ∀ m, h₀ ∈ range ((pairSc 3 δ h0.le hmono (Option (Fin 3))).toBase m)),
            IsFilledVersion (SpliceFiller.relOpen (S := N.spliceFiller le_rfl δ h0 hmono isCutoff_stdCutoff hF) h₀ isPartialQuadrant_nonneg isOpen_univ)
              ((N.spliceFiller le_rfl δ h0 hmono isCutoff_stdCutoff hF).isStrongBundleRetraction isPartialQuadrant_nonneg isOpen_univ hh)
              (SpliceFiller.zero_mem (zero_mem_neck c hγ hA (k_ne_zero P) P.T_pos p₀).2 (zero_mem_neck c hγ hA (k_ne_zero P) P.T_pos p₀).1 (mem_univ _)
                (projOp_neck_zero isCutoff_stdCutoff c hγ hA (k_ne_zero P) P.T p₀ h0.le hmono (by omega) h₀))
              (fun x => N.crSec Dx Dy le_rfl δ h0 hmono isCutoff_stdCutoff (SpliceFiller.tr h₀ x))
              ((N.spliceFiller le_rfl δ h0 hmono isCutoff_stdCutoff hF).fill (N.crSec Dx Dy le_rfl δ h0 hmono isCutoff_stdCutoff) h₀) := by
  obtain ⟨w⟩ := exists_weightSequence (ellCJ hb) (isNondegenerate_ell hb hirr)
  let γ : EmbeddedLoop R3 S3 := ⟨circ b, isEmbeddedLoop_circ hb⟩
  have hγ : γ ∈ (circOrb hb k hk).reps := rfl
  have hι : Fintype.card (Fin 3) = finrank ℝ R3 := by simp
  obtain ⟨c, e, A, hA, -, -, -, hE, h⟩ := exists_isFilledVersion_orbit (J := ellCJ hb) (ι := Fin 3) le_rfl w (isReebOrbit_circle hb k hk) hγ hι
  refine ⟨w, c, A, hA, hE, ?_⟩
  intro p₀ P hγ' Dx Dy N δ h0 hmono
  obtain ⟨hF, h1⟩ := (h p₀).2.2 (le_refl 2) isCutoff_stdCutoff
  exact ⟨hF, fun hh => h1 isOpen_univ hh (mem_univ _)⟩

/-- `b = √2`, `k = 1`. -/
example := exists_isFilledVersion_ell (Real.one_le_sqrt.2 (by norm_num) : (1 : ℝ) ≤ √2) irrational_sqrt_two 1 le_rfl

/-- `b = √2`, `k = 2`. -/
example := exists_isFilledVersion_ell (Real.one_le_sqrt.2 (by norm_num) : (1 : ℝ) ≤ √2) irrational_sqrt_two 2 one_le_two

end SFT.Fredholm
