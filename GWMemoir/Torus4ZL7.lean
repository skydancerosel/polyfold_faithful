import GWMemoir.Torus4ZZ1
import GWMemoir.Torus4ZL6

/-!
# Memoir Theorem 1.12 on `Z_{0,4}(T^{2n})`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
`Z = Z_{0,4}(T^{2n})`, `ev = (ev₁, γ) : Z → T^{2n} × M̄_{0,4}`, `τ = vol_Λ ⊗ b`; read through
the 2021 book, Theorem 16.6.6 (p. 739), Theorem 9.5.4 and Definition 9.5.6 (p. 439).

* `t4zl_hint`: for a sign `ε = ±1` and every control pair, the integral of `ev^*τ` over the
  unperturbed solution set `Λ₀ ∘ ∂̄_J` is `ε · covol(Λ) · 1` (`t4zj_integral` with the local
  sheet formula `t4zl_smLocalPt_all`), on the chosen family with the proved inputs.
* **`memoir_theorem_1_12_torus4_complete`**: Theorem 1.12 on the chosen family
  (`memoir_theorem_1_12_torus4_final` with its input `hint` supplied): bump functions,
  `∂Z = ∅`, and `∫_{S(∂̄_{J₀}, P)} ev^*τ = ε · covol(Λ) · 1 ≠ 0` for a sign `ε = ±1`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck
open Polyfold.GroupoidalCategory Polyfold.StrongBundle Polyfold.StrongPolyfoldBundle
open Polyfold.PolyfoldClass Polyfold.SBLocalization GroupoidalCategory.BasicConstruction
open GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]

section Final

variable (L : TorusLattice E) [Fact L.Cocompact] {J₀ : E →L[ℝ] E}
  (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) (c₀ : T4gNode L)
  (k' : ℕ) (δ' : ℝ) (hδs : 0 < δs 0)

local notation "QS" => t4zzQs L hsq c₀
local notation "H0" => t4zf_H0 L hsq hskew As δs h0s hmonos c₀ (t4zzQs L hsq c₀)
local notation "hLK" => t4fHL hskew (t4zf_H0 L hsq hskew As δs h0s hmonos c₀ (t4zzQs L hsq c₀))
local notation "hKK" => t4fH322s hskew (t4zf_H0 L hsq hskew As δs h0s hmonos c₀ (t4zzQs L hsq c₀))
local notation "HTr" => t4zz_trans L hsq hskew As Gs δs h0s hmonos c₀ (t4zzQs L hsq c₀) hδs
local notation "HOR" => t4zzHor L hsq hskew As Gs δs h0s hmonos c₀ (t4zzQs L hsq c₀) k' δ' hδs
local notation "TF" => t4fTF L hsq hskew As δs h0s hmonos (t4zFam L c₀ (QS))
local notation "LF" => t4fLF L hsq hskew As δs h0s hmonos (t4zFam L c₀ (QS))
local notation "FbZ" => t4zbFb L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ (QS)) (hLK) (hKK)
  (HTr)
local notation "PZ" => t4zb_proposition_3_39 L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ (QS))
  (hLK) (hKK) (HTr)
local notation "ιZ" => t4zbFibRep L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ (QS)) (hLK) (hKK)
  (HTr) k' δ'
local notation "hdZ" => t4zbFibRep_dbarInDom L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ (QS))
  (hLK) (hKK) (HTr) k' δ'
local notation "cZ" => t4zbCover L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ (QS)) (hLK) (hKK)
  (HTr)
local notation "hZ" => t4zb_crProps L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ (QS)) (hLK)
  (hKK) (HTr) k' δ' hδs
local notation "OZ" => zsOr L hsq hskew As Gs δs h0s hmonos c₀ (QS) (H0) (HTr) k' δ' hδs (HOR)
local notation "EvZ" => zsEvZ L hsq hskew As Gs δs h0s hmonos c₀ (QS) (H0) (HTr)

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **The value of the integral over the unperturbed solution set**: for a sign `ε = ±1` and
every control pair, `∫_{(Λ₀ ∘ ∂̄_J, T̂)} ev^*τ = ε · covol(Λ) · 1` (`t4zj_integral`,
`t4zl_smLocalPt_all`), the input `hint` of `memoir_theorem_1_12_torus4_final`. -/
theorem t4zl_hint {m₀ : ℕ} (hm₀ : m₀ + 1 = Module.finrank ℝ E) :
    t4zzHyp (memoir_theorem_1_12_torus4_zm L hsq hskew As Gs δs h0s hmonos c₀ (QS) (H0)
      (HTr) k' δ' hδs (t4zz_cover L hsq c₀) (HOR) hm₀) := by
  t4zi_kexact t4zj_integral L hsq hskew As Gs δs h0s hmonos c₀ (QS) (H0) (HTr) k' δ' hδs (HOR)
    hm₀ (t4zl_smLocalPt_all L hsq hskew As Gs δs h0s hmonos c₀ (QS) (H0) (HTr) k' δ' hδs (HOR)
      hm₀)

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **Memoir Theorem 1.12 on `Z_{0,4}(T^{2n})`, `ev = (ev₁, γ)`, `τ = vol_Λ ⊗ b`** (p. 9).

`Z` is built over the nodal family `t4zFam L c₀ t4zzQs` of `t4zc_exists_cover`, with the strong
bundle `W → Z` over all charts, the proved transitions (`t4zz_trans`), Gromov compactness, the
orientation of Definition 16.6.5 (`t4zzHor`), and `ev = (ev₁, γ)` (`zsEvZ`).  The integral of
`ev^*τ` over the unperturbed solution set, the constant maps, is computed from the local sheet
formula (`t4zl_hint`): at `(e₀, κ₀)` the sheet is `{(κ, [ξ_e])}`, and `ev^*τ` is `b(κ)` on the
coordinate frame.

Then the polyfold of `W → Z` admits bump functions, `∂Z = ∅`, and there is a control pair
`(n, U')` such that every admissible perturbation inherited from the orientation gives
`∫_{S(∂̄_{J₀}, P)} ev^*τ = ε · covol(Λ) · 1`, which is not `0`; `ε = ±1` is the sign of the chosen
model orientation against the orientation of `T^{2n} × S²` by `vol_Λ ⊗ b`. -/
theorem memoir_theorem_1_12_torus4_complete {m₀ : ℕ} (hm₀ : m₀ + 1 = Module.finrank ℝ E) :
    (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold.boundary = ∅ ∧
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      T4fValue L hsq hskew As δs h0s hmonos (t4zFam L c₀ (QS)) (hLK) (hKK) (TF) (LF) (FbZ)
        (PZ) (ιZ) (hdZ) (cZ) (hZ) (OZ) (EvZ)
        (ε * (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1)) ∧
      ε * (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1) ≠ 0 := by
  t4zi_kexact memoir_theorem_1_12_torus4_final L hsq hskew As Gs δs h0s hmonos c₀ k' δ' hδs hm₀
    (t4zl_hint L hsq hskew As Gs δs h0s hmonos c₀ k' δ' hδs hm₀)

end Final

end GWMemoir
