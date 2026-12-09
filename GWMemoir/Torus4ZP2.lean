import GWMemoir.Torus4ZO8
import GWMemoir.Torus4ZP1

/-!
# The local condition at the nodal points `a = 0` of `Z_{0,4}(T^{2n})`

The nodal chart `(s, j)` of the model `X_Ψ = Σ_i O_i` of `Z = Z_{0,4}(T^{2n})` is the summand
`O_q = K^S ∩ {‖v‖ < r_q / (K + 1)}` of the splicing `S = (π, H^{3,δ₀}_c, {|a| < a₁})` of
Theorem 2.49 (`saQCoreSet`, `saSplicing`), with `π_0 = id` (`saProj_zero`); its single chart,
pushed into the disjoint union, is a chart of `X_Ψ`.  So `t4zp_nodeExt` (`GWMemoir.Torus4ZP1`)
applies at every smooth nodal point with `a = 0`, and gives the local condition `T4zoNodeExt`
(`t4zo_nodeExt`).  With `t4zoExt_of_nodeExt`, the extension condition `T4zoExt` holds
(`t4zo_ext`).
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

local notation "SEPZ" => t4zoSEP L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
  (t4fH322s hskew H0) hT

/-- **The local condition at the nodal points `a = 0` holds** (`t4zp_nodeExt` in the nodal
chart `(s, j)`). -/
theorem t4zo_nodeExt : T4zoNodeExt L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT := by
  intro s j p ha hs U hU hx
  have hχ := (MPolyfold.isChart_of_mem _ (mem_singleton _)).sigmaChart
    (P := fun i => (((t4zbCover L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
      (t4fH322s hskew H0) hT).Ψ i).1.base.P)) (i := ULift.up (some (s, j)))
  obtain ⟨V, hV, hxV, hVU, D, hD, hDV, hcl⟩ := t4zp_nodeExt _ rfl
    (isOpen_saQBall _ _ _ _ _ _ _ _ _ _ _) (saProj_zero _ _ _ _ _ _ _ _ _ _ _) hχ p ha hs U hU hx
  refine ⟨V, hV, hxV, hVU, D, hD, fun y hy => ⟨(hDV y hy).1, ?_⟩, hcl⟩
  obtain ⟨-, p', hp', ha'⟩ := hDV y hy
  intro s' j' p'' he h0
  have he' : (⟨ULift.up (some (s, j)), p'⟩ : (SEPZ).Obj) = ⟨ULift.up (some (s', j')), p''⟩ :=
    hp'.symm.trans he
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 he'
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Option.some.inj (ULift.up.inj h1))
  exact ha' (eq_of_heq h2 ▸ h0)

/-- **The extension condition `T4zoExt` holds** (`t4zoExt_of_nodeExt`, `t4zo_nodeExt`). -/
theorem t4zo_ext : T4zoExt L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT :=
  t4zoExt_of_nodeExt L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT
    (t4zo_nodeExt L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT)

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
local notation "hextZ" => t4zo_ext L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT

/-- **Memoir Theorem 1.12 on `Z_{0,4}(T^{2n})`, `ev = (ev₁, γ)`, `τ = vol_Λ ⊗ b`** (p. 9), with
the orientation of the model functor built from the smooth chart and extended across the nodal
points `a = 0` (`t4zo_ext`): the inputs are the chart maps `T4gNodeSmSc`, the bundle transitions
`T4zBTrans`, the covering condition `T4zcCover`, an sc-smooth `ev = (ev₁, γ)` and the sheet
formula `T4fSheet` at `τ = vol_Λ ⊗ b` for this orientation.  Then bump functions and `∂Z = ∅`
hold, and there is a control pair `(n, U')` such that every admissible perturbation inherited
from the orientation gives `∫_{S(∂̄_{J₀}, P)} ev^*τ = covol(Λ) · 1`, which is not `0`. -/
theorem memoir_theorem_1_12_torus4_zp [Fact L.Cocompact]
    (hcov : T4zcCover L J₀ hsq (t4zFam L c₀ qs))
    (ev : ScMap (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold (t4fTarget L))
    (hev : ∀ z, (ev.toFun z).down =
      t4γEvGamma L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) z)
    {m₀ : ℕ} (hm₀ : m₀ + 1 = Module.finrank ℝ E)
    (hsheet : T4fSheet L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
      (t4fH322s hskew H0) (TF) (LF) (FbZ) (PZ) (ιZ) (hdZ) (cZ) (hZ)
      (t4zcOrientationRep L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs)
        (t4fHL hskew H0) (t4fH322s hskew H0) hT k' δ' hδs
        (t4zo_modelOrientable L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs (hextZ))) ev
      (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1)) :
    (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold.boundary = ∅ ∧
    T4fValue L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
      (t4fH322s hskew H0) (TF) (LF) (FbZ) (PZ) (ιZ) (hdZ) (cZ) (hZ)
      (t4zcOrientationRep L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs)
        (t4fHL hskew H0) (t4fH322s hskew H0) hT k' δ' hδs
        (t4zo_modelOrientable L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs (hextZ))) ev
      (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1) ∧
    ((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1 ≠ 0 :=
  memoir_theorem_1_12_torus4_zo L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hcov
    (hextZ) ev hev hm₀ hsheet

end GWMemoir
