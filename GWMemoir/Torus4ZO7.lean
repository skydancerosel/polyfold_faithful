import GWMemoir.Torus4ZC4
import GWMemoir.Torus4ZO6

/-!
# Memoir Theorem 1.12 on `Z_{0,4}(T^{2n})` with the orientation from the smooth chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
`Z = Z_{0,4}(T^{2n})`, `ev = (ev₁, γ)` and `τ = vol_Λ ⊗ b`.

`memoir_theorem_1_12_torus4_zc` (`GWMemoir.Torus4ZC4`) takes an invariant orientation of the
model functor (`T4zcModelOrientable`) as input.  Here that input is built
(`t4zc_modelOrientable_of_ext`, `GWMemoir.Torus4ZO6`) from the orientation `o_θ` of the summand of
the smooth chart `Λ₀ × E₀ / Λ'`, where `∂̄_J` reads `(c, v) ↦ Dv` in every model chart; it is
extended across the points which are not isomorphic to a point of the smooth chart by
`GWMemoir.OrExt`, under the extension condition `OrExt.ExtCond` there.

* **`memoir_theorem_1_12_torus4_zo`**: Memoir Theorem 1.12 on `Z_{0,4}(T^{2n})` with the input
  `T4zcModelOrientable` replaced by `OrExt.ExtCond` on the model of `Z` (`T4zoExt`).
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

/-- **The extension condition on the model of `Z_{0,4}(T^{2n})`**: at every smooth point of
`X_Ψ` which is not isomorphic to a point of the smooth chart, arbitrarily small open
neighbourhoods `V` contain a preconnected set `D ⊆ X_∞` of smooth points isomorphic to points of
the smooth chart, whose closure contains every smooth point of `V` (`OrExt.ExtCond`). -/
abbrev T4zoExt : Prop :=
  OrExt.ExtCond (t4zoSEP L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
    (t4fH322s hskew H0) hT).X
    (t4zoS L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0) (t4fH322s hskew H0) hT)

/-- **The orientation input of Theorem 1.12 on `Z_{0,4}(T^{2n})` from the extension condition**
(`t4zc_modelOrientable_of_ext`). -/
theorem t4zo_modelOrientable (hext : T4zoExt L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT) :
    T4zcModelOrientable L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
      (t4fH322s hskew H0) hT k' δ' hδs :=
  t4zc_modelOrientable_of_ext L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
    (t4fH322s hskew H0) hT k' δ' hδs hext

/-- **Memoir Theorem 1.12 on `Z_{0,4}(T^{2n})`, `ev = (ev₁, γ)`, `τ = vol_Λ ⊗ b`** (p. 9), with
the orientation of the model functor built from the smooth chart (`t4zo_modelOrientable`): the
inputs are the chart maps `T4gNodeSmSc`, the bundle transitions `T4zBTrans`, the covering
condition `T4zcCover`, the extension condition `T4zoExt`, an sc-smooth `ev = (ev₁, γ)` and the
sheet formula `T4fSheet` at `τ = vol_Λ ⊗ b` for this orientation.  Then bump functions and
`∂Z = ∅` hold, and there is a control pair `(n, U')` such that every admissible perturbation
inherited from the orientation gives `∫_{S(∂̄_{J₀}, P)} ev^*τ = covol(Λ) · 1`, which is not `0`. -/
theorem memoir_theorem_1_12_torus4_zo [Fact L.Cocompact]
    (hcov : T4zcCover L J₀ hsq (t4zFam L c₀ qs))
    (hext : T4zoExt L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT)
    (ev : ScMap (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold (t4fTarget L))
    (hev : ∀ z, (ev.toFun z).down =
      t4γEvGamma L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) z)
    {m₀ : ℕ} (hm₀ : m₀ + 1 = Module.finrank ℝ E)
    (hsheet : T4fSheet L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
      (t4fH322s hskew H0) (TF) (LF) (FbZ) (PZ) (ιZ) (hdZ) (cZ) (hZ)
      (t4zcOrientationRep L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs)
        (t4fHL hskew H0) (t4fH322s hskew H0) hT k' δ' hδs
        (t4zo_modelOrientable L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hext)) ev
      (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1)) :
    (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold.boundary = ∅ ∧
    T4fValue L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
      (t4fH322s hskew H0) (TF) (LF) (FbZ) (PZ) (ιZ) (hdZ) (cZ) (hZ)
      (t4zcOrientationRep L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs)
        (t4fHL hskew H0) (t4fH322s hskew H0) hT k' δ' hδs
        (t4zo_modelOrientable L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hext)) ev
      (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1) ∧
    ((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1 ≠ 0 :=
  memoir_theorem_1_12_torus4_zc L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hcov
    (t4zo_modelOrientable L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hext) ev hev hm₀
    hsheet

end GWMemoir
