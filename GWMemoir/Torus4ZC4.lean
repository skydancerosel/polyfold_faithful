import GWMemoir.Torus4ZC3

/-!
# Memoir Theorem 1.12 on `Z_{0,4}(T^{2n})` with Gromov compactness and the orientation built

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
`Z = Z_{0,4}(T^{2n})`, `ev = (ev₁, γ)` and `τ = vol_Λ ⊗ b`, on the strong bundle `W → Z` over all
charts (`GWMemoir.Torus4ZB5`):

* Gromov compactness is `t4zc_gromovCompactness` (`GWMemoir.Torus4ZC2`), for a family
  `t4zFam L c₀ qs` with the closed covering condition `T4zcCover` (witness `t4zc_exists_cover`);
* the orientation is `t4zcOrientationRep` (`GWMemoir.Torus4ZC3`) from an invariant orientation of
  the model functor (`T4zcModelOrientable`); its representative is the canonical one by `rfl`.

**`memoir_theorem_1_12_torus4_zc`**: the inputs are the chart maps `T4gNodeSmSc`, the bundle
transitions `T4zBTrans`, the covering condition, `T4zcModelOrientable`, the sc-smooth
`ev = (ev₁, γ)` and the sheet formula `T4fSheet` at `τ = vol_Λ ⊗ b` for this orientation.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization
open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {N : ℕ} (c₀ : T4gNode L)
  (qs : Fin N → TorusQ L)
  (H0 : ∀ j, T4gNodeSmSc L hsq As δs h0s hmonos (t4zFam L c₀ qs) j)
  (hT : T4zBTrans L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
    (t4fH322s hskew H0))
  (k' : ℕ) (δ' : ℝ) (hδs : 0 < δs 0)

local notation "TF" => t4fTF L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)
local notation "LF" => t4fLF L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)
local notation "FbZ" => t4zbFb L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
  (t4fH322s hskew H0) hT
local notation "PZ" => t4zb_proposition_3_39 L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs)
  (t4fHL hskew H0) (t4fH322s hskew H0) hT
local notation "ιZ" => t4zbFibRep L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
  (t4fH322s hskew H0) hT k' δ'
local notation "hdZ" => t4zbFibRep_dbarInDom L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs)
  (t4fHL hskew H0) (t4fH322s hskew H0) hT k' δ'
local notation "cZ" => t4zbCover L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
  (t4fH322s hskew H0) hT
local notation "hZ" => t4zb_crProps L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs)
  (t4fHL hskew H0) (t4fH322s hskew H0) hT k' δ' hδs

/-- **Memoir Theorem 1.12 on `Z_{0,4}(T^{2n})`, `ev = (ev₁, γ)`, `τ = vol_Λ ⊗ b`** (p. 9), with
Gromov compactness (`t4zc_gromovCompactness`) and the orientation of Definition 16.6.5
(`t4zcOrientationRep`, representative the canonical one) built on `Z`.

The inputs: the chart maps of `12 | 34` over `a ≠ 0` (`T4gNodeSmSc`), the bundle transitions
(`T4zBTrans`), the covering condition `T4zcCover` on the nodal charts (`t4zc_exists_cover`), an
invariant orientation of the model functor (`T4zcModelOrientable`), an sc-smooth
`ev = (ev₁, γ)`, and the sheet formula at `τ = vol_Λ ⊗ b` (`T4fSheet`).  Then bump functions and
`∂Z = ∅` hold, and there is a control pair `(n, U')` such that every admissible perturbation
inherited from the orientation gives `∫_{S(∂̄_{J₀}, P)} ev^*τ = covol(Λ) · 1`, which is not `0`. -/
theorem memoir_theorem_1_12_torus4_zc [Fact L.Cocompact]
    (hcov : T4zcCover L J₀ hsq (t4zFam L c₀ qs))
    (hor : T4zcModelOrientable L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
      (t4fH322s hskew H0) hT k' δ' hδs)
    (ev : ScMap (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold (t4fTarget L))
    (hev : ∀ z, (ev.toFun z).down =
      t4γEvGamma L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) z)
    {m₀ : ℕ} (hm₀ : m₀ + 1 = Module.finrank ℝ E)
    (hsheet : T4fSheet L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
      (t4fH322s hskew H0) (TF) (LF) (FbZ) (PZ) (ιZ) (hdZ) (cZ) (hZ)
      (t4zcOrientationRep L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs)
        (t4fHL hskew H0) (t4fH322s hskew H0) hT k' δ' hδs hor) ev
      (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1)) :
    (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold.boundary = ∅ ∧
    T4fValue L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
      (t4fH322s hskew H0) (TF) (LF) (FbZ) (PZ) (ιZ) (hdZ) (cZ) (hZ)
      (t4zcOrientationRep L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs)
        (t4fHL hskew H0) (t4fH322s hskew H0) hT k' δ' hδs hor) ev
      (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1) ∧
    ((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1 ≠ 0 :=
  memoir_theorem_1_12_torus4_zb L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs
    (t4zc_gromovCompactness L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
      (t4fH322s hskew H0) hT k' δ' hδs hcov)
    (t4zcOrientationRep L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs)
      (t4fHL hskew H0) (t4fH322s hskew H0) hT k' δ' hδs hor) rfl ev hev hm₀ hsheet

end GWMemoir
