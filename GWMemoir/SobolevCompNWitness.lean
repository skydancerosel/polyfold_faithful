import GWMemoir.SobolevCompNH

/-!
# Witnesses for the several-variable composition on `H^{k,δ}(ℝ × S¹)`

The hypotheses of `GWMemoir.SobolevCompNH` are satisfied by a nondegenerate example: `n = 2`,
`F(y₁, y₂) = y₁ y₂` and `u = (b, b)` for a bump function `b(s, t) = β(s)` on the cylinder
(`β` smooth, `β = 1` on `[-1, 1]`, `β = 0` for `|s| ≥ 2`).

* `sobCompN_toH_ne_zero`: a test function that is nonzero at one point is nonzero in `H^{k,δ}`,
  `k ≥ 2`.
* **`sobCompN_witness`**: `u ≠ 0` and `F(u) = b² ≠ 0` in `H^{k,δ}` (`sobCompN_compH0`).
* **`sobCompN_witness_shift`**: for the constant `c = (1, 1) ≠ 0`,
  `F(c + u) - F(c) = 2b + b² ≠ 0` in `H^{k,δ}` (`sobCompN_compShift`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff
open Set Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.SobAlg

noncomputable section

namespace GWMemoir.SobCompN

/-- A bump on `ℝ`: `1` on `[-1, 1]`, `0` outside `(-2, 2)`. -/
def sobCompN_beta : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

/-- The bump `b(s, t) = β(s)` on the cylinder. -/
def sobCompN_bump (x : ℝ × ℝ) : ℝ := sobCompN_beta x.1

lemma sobCompN_isTest_bump : IsTest sobCompN_bump where
  smooth := sobCompN_beta.contDiff.comp contDiff_fst
  periodic _ _ := rfl
  bddSupp := ⟨2, fun s t h => sobCompN_beta.zero_of_le_dist (by
    rw [Real.dist_eq, sub_zero]; exact h.le)⟩

lemma sobCompN_bump_zero : sobCompN_bump (0, 0) = 1 :=
  sobCompN_beta.one_of_mem_closedBall (by simp [sobCompN_beta])

/-- A test function that is nonzero at one point is nonzero in `H^{k,δ}`, `k ≥ 2`. -/
theorem sobCompN_toH_ne_zero {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ : 0 ≤ δ) {φ : ℝ × ℝ → ℝ}
    (hφ : IsTest φ) {x₀ : ℝ × ℝ} (hx₀ : φ x₀ ≠ 0) : toH k hδ hφ ≠ 0 := by
  intro h
  have hN : Nsq k δ φ = 0 := by rw [← norm_sq_toH k hδ hφ, h, norm_zero]; ring
  have h1 := pD_sq_le hφ (i := 0) (j := 0) (by omega) x₀
  have h2 := Nsq_mono_wt le_rfl hδ k hφ
  simp only [pD_zero] at h1
  have : φ x₀ ^ 2 ≤ 0 := h1.trans (by nlinarith [K0_nonneg, Nsq_nonneg k 0 φ])
  exact hx₀ (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _)))

/-- `F(y₁, y₂) = y₁ y₂`. -/
def sobCompN_Fxy (y : Fin 2 → ℝ) : ℝ := y 0 * y 1

lemma sobCompN_contDiff_Fxy : ContDiff ℝ ∞ sobCompN_Fxy :=
  (contDiff_apply ℝ ℝ (0 : Fin 2)).mul (contDiff_apply ℝ ℝ (1 : Fin 2))

lemma sobCompN_Fxy_zero : sobCompN_Fxy 0 = 0 := by simp [sobCompN_Fxy]

/-- **The hypotheses are satisfiable**: for `k ≥ 3`, `δ ≥ 0`, the tuple `u = (b, b)` is nonzero
and `F(u) = b²` is nonzero in `H^{k,δ}`. -/
theorem sobCompN_witness {k : ℕ} (hk : 3 ≤ k) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ u : Fin 2 → H k hδ, u ≠ 0 ∧
      sobCompN_compH0 hk hδ sobCompN_contDiff_Fxy sobCompN_Fxy_zero u ≠ 0 := by
  have hb := sobCompN_isTest_bump
  have hbb := isTest_mul hb hb
  refine ⟨fun _ => toH k hδ hb, fun h => ?_, ?_⟩
  · exact sobCompN_toH_ne_zero (by omega) hδ hb (x₀ := (0, 0)) (by simp [sobCompN_bump_zero])
      (congrFun h 0)
  · rw [← sobCompN_eq_compH0 hk hδ sobCompN_contDiff_Fxy sobCompN_Fxy_zero
      (w := toH k hδ hbb) ?_]
    · exact sobCompN_toH_ne_zero (by omega) hδ hbb (x₀ := (0, 0))
        (by simp [sobCompN_bump_zero])
    · filter_upwards [val_toH_ae (k := k) hδ hbb, val_toH_ae (k := k) hδ hb] with x h1 h2
      rw [h1]
      simp only [sobCompN_Fxy, h2]

/-- **The shifted composition at a nonzero constant**: for `c = (1, 1)` and `u = (b, b)`,
`F(c + u) - F(c) = 2b + b²` is nonzero in `H^{k,δ}`. -/
theorem sobCompN_witness_shift {k : ℕ} (hk : 3 ≤ k) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ (c : Fin 2 → ℝ) (u : Fin 2 → H k hδ), c ≠ 0 ∧ u ≠ 0 ∧
      sobCompN_compShift hk hδ sobCompN_contDiff_Fxy c u ≠ 0 := by
  have hb := sobCompN_isTest_bump
  have hw : IsTest (fun x => 2 * sobCompN_bump x + sobCompN_bump x * sobCompN_bump x) :=
    (hb.const_mul 2).add (isTest_mul hb hb)
  refine ⟨fun _ => 1, fun _ => toH k hδ hb, fun h => by simpa using congrFun h 0, fun h => ?_, ?_⟩
  · exact sobCompN_toH_ne_zero (by omega) hδ hb (x₀ := (0, 0)) (by simp [sobCompN_bump_zero])
      (congrFun h 0)
  · rw [← sobCompN_eq_compShift hk hδ sobCompN_contDiff_Fxy (w := toH k hδ hw) ?_]
    · exact sobCompN_toH_ne_zero (by omega) hδ hw (x₀ := (0, 0))
        (by norm_num [sobCompN_bump_zero])
    · filter_upwards [val_toH_ae (k := k) hδ hw, val_toH_ae (k := k) hδ hb] with x h1 h2
      rw [h1]
      simp only [sobCompN_Fxy, Pi.add_apply, h2]
      ring

end GWMemoir.SobCompN
