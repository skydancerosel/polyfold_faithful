import GWMemoir.SobolevCompNCk

/-!
# Composition with smooth functions of several variables is sc-smooth

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Prop 4.12 (2), (3)
(pp. 107, 165–169), on the sc-Banach space `Eⁿ`, `E_m = H^{ℓ+m,δ_m}(ℝ × S¹)`, `ℓ ≥ 3`,
`0 ≤ δ_0 < δ_1 < ⋯`: for `G : ℝⁿ → ℝ` smooth with `G 0 = 0`, every level map
`u ↦ G(u) : (E_m)ⁿ → E_m` is `C^∞` (`sobCompNCk_contDiff`), so **`u ↦ G(u) : Eⁿ → E` is
sc-smooth** (`sobCompNCk_isScSmooth`, by Proposition 1.2.4 of the book in the form
`IsScSmooth.of_contDiffOn_levels`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff
open Set Polyfold Polyfold.CylinderSobolev GWMemoir.SobAlg GWMemoir.SobCompN
open GWMemoir.SobAlg.CompC1 (Esc three_le_lvl)

noncomputable section

namespace GWMemoir.SobCompNC1

variable {n : ℕ}

section Sc

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hℓ : 3 ≤ ℓ)
  {G : (Fin n → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) (hG0 : G 0 = 0)

/-- The level maps `u ↦ G(u) : (E_m)ⁿ → E_m` are `C^∞`. -/
theorem sobCompNCk_contDiff_levelMap (m : ℕ) :
    ContDiff ℝ ∞ (levelMap (sobCompNC1_fSc ℓ δ h0 hmono hℓ hG hG0) m) := by
  rw [funext (sobCompNC1_levelMap ℓ δ h0 hmono hℓ hG hG0 m)]
  exact sobCompNCk_contDiff (three_le_lvl ℓ hℓ m) (GWMemoir.Neck.δ_nonneg δ h0 hmono m) hG hG0

/-- **`u ↦ G(u₁, …, uₙ)` is sc-smooth** from `(H^{ℓ+m,δ_m})ⁿ` to `H^{ℓ+m,δ_m}`, `ℓ ≥ 3`
(Definition 1.1.15 of the book), for `G : ℝⁿ → ℝ` smooth with `G 0 = 0`. -/
theorem sobCompNCk_isScSmooth :
    IsScSmooth (E := EscN n ℓ δ h0 hmono) (F := Esc ℓ δ h0 hmono) univ
      (sobCompNC1_fSc ℓ δ h0 hmono hℓ hG hG0) :=
  IsScSmooth.of_contDiffOn_levels (isScDomain_univ _)
    (sobCompNC1_isSc0 ℓ δ h0 hmono hℓ hG hG0).mem_range
    fun m => (sobCompNCk_contDiff_levelMap ℓ δ h0 hmono hℓ hG hG0 m).contDiffOn

end Sc

end GWMemoir.SobCompNC1
