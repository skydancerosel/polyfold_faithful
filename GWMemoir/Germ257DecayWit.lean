import GWMemoir.Germ257Decay
import GWMemoir.Germ257Wit

/-!
# The hypothesis `germ257_NFGermDecay` for a witness

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57 (2).

For `h ≥ 1`, the restriction of `germ257_sinData` to `Z_a(-h)` (`h257_unshift`) satisfies
`germ257_NFGermDecay` with `r^± = 0` and `C = 0`, so `memoir_theorem_2_57_h_germ_decay` applies to
it (`germ257_sinData_h_decay_theorem`).
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck.Trans257

section H

variable {h : ℝ} (hh : 0 < h)

/-- **The hypothesis `germ257_NFGermDecay`** for the restriction of `germ257_sinData` to
`Z_a(-h)`, `h ≥ 1`. -/
theorem germ257_sinData_nfGermDecay (h1 : 1 ≤ h) :
    germ257_NFGermDecay
      (h257_unshift germ257_sinData hh (h257_ρ_pos hh.le) le_rfl (h257_εs_le_half hh)) := by
  intro v₀ hv₀ Δ hΔ
  set D := h257_unshift germ257_sinData hh (h257_ρ_pos hh.le) le_rfl (h257_εs_le_half hh)
  let w : germ257_Win D.ε D.V := ⟨D.ε, D.V, D.ε_pos, le_rfl, D.isOpen_V, subset_rfl⟩
  have hFp : ∀ p z, (h257_shift (germ257_restrictH D w)).Fp p z = z + (germ257_cp p.2 : ℂ) :=
    fun p z => by
      simp only [D, h257_shift, germ257_restrictH, h257_unshift, germ257_sinData]; ring
  have hFm : ∀ p z, (h257_shift (germ257_restrictH D w)).Fm p z = z - (germ257_cm p.2 : ℂ) :=
    fun p z => by
      simp only [D, h257_shift, germ257_restrictH, h257_unshift, germ257_sinData]; ring
  have hη := wide257_η_pos
  exact ⟨w, hv₀, _, _, Complex.ofRealCLM.contDiff.comp (germ257_contDiff_cp.comp contDiff_snd),
    (Complex.ofRealCLM.contDiff.comp (germ257_contDiff_cm.comp contDiff_snd)).neg,
    fun _ _ => 0, fun _ _ => 0, 0, (germ257_sin_ext _ hFp hFm hΔ).nf,
    wide257_unifDecay_zero _ _, wide257_unifDecay_zero _ _,
    mul_nonneg hη.le (by linarith)⟩

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')

local notation "Ep" => scPair δ h0 hmono

/-- **Theorem 2.57 (2) for the witness, through `memoir_theorem_2_57_h_germ_decay`**. -/
theorem germ257_sinData_h_decay_theorem (hδ : 0 < δ 0) (h1 : 1 ≤ h) :
    ∃ O : Set (ℂ × ℝ), IsOpen O ∧
      O ⊆ (h257_unshift germ257_sinData hh (h257_ρ_pos hh.le) le_rfl (h257_εs_le_half hh)).dom ∧
      (∀ v : ℝ, ((0 : ℂ), v) ∈ O) ∧
      IsScSmooth (famDom Ep O) (h257_Φ δ h0 hmono hβ hβ'
        (h257_unshift germ257_sinData hh (h257_ρ_pos hh.le) le_rfl (h257_εs_le_half hh))) := by
  obtain ⟨O, hO, hOD, h0O, hS⟩ := memoir_theorem_2_57_h_germ_decay δ h0 hmono hβ hβ' hδ h1
    (germ257_sinData_nfGermDecay hh h1)
  exact ⟨O, hO, hOD, fun v => h0O v (mem_univ v), hS⟩

end H

end GWMemoir.Neck.Trans257
