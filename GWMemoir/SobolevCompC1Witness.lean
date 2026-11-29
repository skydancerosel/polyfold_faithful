import GWMemoir.SobolevCompC1Sc
import GWMemoir.NonconstSection

/-!
# Witnesses for the composition theorems: the coefficients of `GWMemoir.NonconstSection`

In `GWMemoir.NonconstSection` the section `f(η) = Γ(η, 0)⁻¹ ∂̄_J(η)` has the coefficient
`Γ(w, 0)⁻¹ = (1 + t²/4)⁻¹ (1 + t²/2, -(t/2)σ; -(t/2)σ, 1)`, `t = w₂` (`ncGinv`).  Its scalar
entries are, after subtracting their values at `t = 0`,

* `ncG t = (1 + t²/4)⁻¹ - 1` (`ncDen t - 1`),
* `ncG₂ t = (1 + t²/4)⁻¹ (1 + t²/2) - 1`,
* `ncG₃ t = (1 + t²/4)⁻¹ (t/2)`.

All three are smooth and vanish at `0` (`contDiff_ncG`, `ncG_zero`, …), so the hypotheses of
`GWMemoir.SobolevCompC1` and `GWMemoir.SobolevCompC1Sc` hold for them:

* `contDiff_compH_ncG`: `u ↦ ncG ∘ u` is `C^∞` on every `H^{k,δ}(ℝ × S¹)`, `k ≥ 3`, `δ ≥ 0`
  (likewise `ncG₂`, `ncG₃`), with derivative `h ↦ ncG'(u) h` (`hasFDerivAt_compH_ncG`).
* `isSc1_compH_ncG`: it is sc¹ on the scale `H^{3+m,m}(ℝ × S¹)` (`δ_m = m`), the scale of the
  sections of `GWMemoir.Skeleton` (`scCylOff_three`) for this choice of weights.
* `ncG_ne_zero`: `ncG` is not the zero function, so the witness is not degenerate.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff
open Set
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.SobAlg.CompC1

/-- `(1 + t²/4)⁻¹ - 1`, the determinant factor of `Γ(w, 0)⁻¹` minus its value at `0`. -/
def ncG (t : ℝ) : ℝ := GWMemoir.ncDen t - 1

/-- `(1 + t²/4)⁻¹ (1 + t²/2) - 1`, a diagonal entry of `Γ(w, 0)⁻¹` minus its value at `0`. -/
def ncG₂ (t : ℝ) : ℝ := GWMemoir.ncDen t * (1 + t ^ 2 / 2) - 1

/-- `(1 + t²/4)⁻¹ (t/2)`, the off-diagonal coefficient of `Γ(w, 0)⁻¹`. -/
def ncG₃ (t : ℝ) : ℝ := GWMemoir.ncDen t * (t / 2)

theorem contDiff_ncG : ContDiff ℝ ∞ ncG := GWMemoir.contDiff_ncDen.sub contDiff_const

theorem contDiff_ncG₂ : ContDiff ℝ ∞ ncG₂ :=
  (GWMemoir.contDiff_ncDen.mul (contDiff_const.add ((contDiff_id.pow 2).div_const 2))).sub
    contDiff_const

theorem contDiff_ncG₃ : ContDiff ℝ ∞ ncG₃ :=
  GWMemoir.contDiff_ncDen.mul (contDiff_id.div_const 2)

theorem ncG_zero : ncG 0 = 0 := by simp [ncG, GWMemoir.ncDen]

theorem ncG₂_zero : ncG₂ 0 = 0 := by simp [ncG₂, GWMemoir.ncDen]

theorem ncG₃_zero : ncG₃ 0 = 0 := by simp [ncG₃]

/-- `ncG 2 = -1/2`: the witness is not the zero function. -/
theorem ncG_two : ncG 2 = -1 / 2 := by norm_num [ncG, GWMemoir.ncDen]

theorem ncG_ne_zero : ncG ≠ 0 := fun h => by
  have := congrFun h 2
  rw [ncG_two] at this
  norm_num at this

/-- **`u ↦ ((1 + u²/4)⁻¹ - 1)` is `C^∞` on `H^{k,δ}(ℝ × S¹)`**, `k ≥ 3`, `δ ≥ 0`. -/
theorem contDiff_compH_ncG {δ : ℝ} {k : ℕ} (hk : 3 ≤ k) (hδ : 0 ≤ δ) :
    ContDiff ℝ ∞ (compH hk hδ contDiff_ncG ncG_zero) :=
  contDiff_compH hk hδ contDiff_ncG ncG_zero

theorem contDiff_compH_ncG₂ {δ : ℝ} {k : ℕ} (hk : 3 ≤ k) (hδ : 0 ≤ δ) :
    ContDiff ℝ ∞ (compH hk hδ contDiff_ncG₂ ncG₂_zero) :=
  contDiff_compH hk hδ contDiff_ncG₂ ncG₂_zero

theorem contDiff_compH_ncG₃ {δ : ℝ} {k : ℕ} (hk : 3 ≤ k) (hδ : 0 ≤ δ) :
    ContDiff ℝ ∞ (compH hk hδ contDiff_ncG₃ ncG₃_zero) :=
  contDiff_compH hk hδ contDiff_ncG₃ ncG₃_zero

/-- The derivative of `u ↦ ncG ∘ u` at `u` is `h ↦ ncG'(u) h`. -/
theorem hasFDerivAt_compH_ncG {δ : ℝ} {k : ℕ} (hk : 3 ≤ k) (hδ : 0 ≤ δ) (u : H k hδ) :
    HasFDerivAt (compH hk hδ contDiff_ncG ncG_zero) (dComp hk hδ contDiff_ncG u) u ∧
      ∀ h : H k hδ, (H.val (dComp hk hδ contDiff_ncG u h) : ℝ × ℝ → ℝ) =ᵐ[cyl]
        fun x => deriv ncG (H.val u x) * H.val h x :=
  ⟨hasFDerivAt_compH hk hδ contDiff_ncG ncG_zero u, val_dComp hk hδ contDiff_ncG u⟩

/-- The weights `δ_m = m`. -/
def wtNat (m : ℕ) : ℝ := m

lemma wtNat_zero : 0 ≤ wtNat 0 := by simp [wtNat]

lemma wtNat_strictMono : StrictMono wtNat := Nat.strictMono_cast

/-- **`u ↦ ncG ∘ u` is sc¹** on the scale `H^{3+m,m}(ℝ × S¹)`. -/
theorem isSc1_compH_ncG :
    IsSc1 (E := Esc 3 wtNat wtNat_zero wtNat_strictMono)
      (F := Esc 3 wtNat wtNat_zero wtNat_strictMono) univ
      (fSc 3 wtNat wtNat_zero wtNat_strictMono le_rfl contDiff_ncG ncG_zero) :=
  isSc1_compH 3 wtNat wtNat_zero wtNat_strictMono le_rfl contDiff_ncG ncG_zero

theorem isSc1_compH_ncG₂ :
    IsSc1 (E := Esc 3 wtNat wtNat_zero wtNat_strictMono)
      (F := Esc 3 wtNat wtNat_zero wtNat_strictMono) univ
      (fSc 3 wtNat wtNat_zero wtNat_strictMono le_rfl contDiff_ncG₂ ncG₂_zero) :=
  isSc1_compH 3 wtNat wtNat_zero wtNat_strictMono le_rfl contDiff_ncG₂ ncG₂_zero

theorem isSc1_compH_ncG₃ :
    IsSc1 (E := Esc 3 wtNat wtNat_zero wtNat_strictMono)
      (F := Esc 3 wtNat wtNat_zero wtNat_strictMono) univ
      (fSc 3 wtNat wtNat_zero wtNat_strictMono le_rfl contDiff_ncG₃ ncG₃_zero) :=
  isSc1_compH 3 wtNat wtNat_zero wtNat_strictMono le_rfl contDiff_ncG₃ ncG₃_zero

end GWMemoir.SobAlg.CompC1
