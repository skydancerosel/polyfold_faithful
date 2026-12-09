import GWMemoir.Torus4ZL3
import GWMemoir.Torus4ZL8

/-!
# The local sheet formula at the smooth constant maps of `Z_{0,4}(T^{2n})`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
`Z = Z_{0,4}(T^{2n})`, `ev = (ev₁, γ)`, `τ = vol_Λ ⊗ b`; read through the 2021 book,
Definition 9.3.5 (p. 426), (9.21) (p. 441), Theorem 15.4.1 (p. 702) and Theorem 16.2.6 (p. 721).

* **`t4zl_smLocalPt_all`**: `T4zjSmLocalPt`, the local sheet formula with a sign at each point
  (`T4zOrient.z_locAt` on the model of the orientation, with `t4zl_ev_form`).
* **`memoir_theorem_1_12_torus4_zl`**: Theorem 1.12 on `Z_{0,4}(T^{2n})` with value
  `ε · covol(Λ)`, `ε = ±1`, from the covering condition and the orientability of the model.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization
open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

universe u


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
local notation "OZ" => zsOr L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs
local notation "EvZ" => zsEvZ L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT

variable (hor : T4zcModelOrientable L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs)
  (t4fHL hskew H0) (t4fH322s hskew H0) hT k' δ' hδs)

local notation "bumpZ" => t4f_admitsBumpFunctions (hL := t4fHL hskew H0)
  (h322 := t4fH322s hskew H0) (hTF := TF) (hLF := LF) (h339 := PZ) (cZ)
local notation "bdZ" => t4f_boundary (hL := t4fHL hskew H0) (h322 := t4fH322s hskew H0)
  (hTF := TF) (hLF := LF) (h339 := PZ) (cZ)
local notation "CIZ" => zs_canonicalInput L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs
local notation "TRZ" => t4zm_isTransversal_zs L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs
local notation "ΦZ" => t4ziPhi L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor
local notation "ωZ" => t4ziω L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor

local notation "GZ" => t4ziG L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **The local sheet formula at the smooth constant maps of `Z_{0,4}(T^{2n})`, with a sign at
each point** (`T4zjSmLocalPt`; Definition 9.3.5, (9.21)): `T4zOrient.z_locAt` on the model of
the orientation, for `Λ₀ ∘ ∂̄_J` with the inherited orientation, the map `(ev₁, γ)` on the orbit
space (`t4ziG`) and the form `ev^*τ` (`t4zl_ev_form`).  At `(e₀, κ₀)` the sheet is
`{(κ, [ξ_e])}` with the graph chart of coordinates `ψ₀(e, κ)`, on whose frame `ev^*τ` is
`b(κ)`. -/
theorem t4zl_smLocalPt_all [Fact L.Cocompact] {m₀ : ℕ} (hm₀ : m₀ + 1 = Module.finrank ℝ E) :
    T4zjSmLocalPt L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor hm₀ := by
  intro n U' hcc e₀ κ₀ hκ₀
  t4zl_kapply (T4zOrient.z_locAt L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0) (t4fH322s hskew H0) hT k' δ' hδs hm₀)
    (t4ziP L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor hcc) (ωZ) (ΦZ)
    (Eq.refl (zeroMultisection (OZ hor).a.S.A)) (OZ hor).hF.2 (OZ hor).hsec (OZ hor).o
    (trivialPerturbation_isCanonical (bumpZ) (bdZ) hcc.1 hcc.2.1 hcc (OZ hor) (CIZ hor)
      (TRZ hor)).2
    (OZ hor).hF.1.1.1
    (t4zi_dbar_obj L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ')
    (fun p : E × ℂ => Eq.refl ((ΦZ p).1))
    (GZ) (continuous_t4ziG L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT) (t4ziG_obj L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT) (t4ziG_injOn L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor)
    (t4zl_ev_form Homeomorph.ulift (OZ hor).a.S
      (toPolyfoldStructure_mem (OZ hor).a.hS) (EvZ) (t4fTau L) rfl (p := gwRep (TF) (cZ))
      (fun z => (ULift.up (t4γEvGamma L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) z) :
        ULift.{1} (TorusQ L × S2))) HEq.rfl HEq.rfl (t4zi_rep_eq L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor).symm)
    e₀ κ₀ hκ₀

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **Memoir Theorem 1.12 on `Z_{0,4}(T^{2n})`, `ev = (ev₁, γ)`, `τ = vol_Λ ⊗ b`** (p. 9), with
the local sheet formula at the smooth constant maps proved (`t4zl_smLocalPt_all`): from the
covering condition and an invariant orientation of the model functor, bump functions and
`∂Z = ∅` hold, and every admissible perturbation inherited from the orientation gives
`∫_{S(∂̄_{J₀}, P)} ev^*τ = ε · covol(Λ)` for a sign `ε = ±1`, which is not `0`. -/
theorem memoir_theorem_1_12_torus4_zl [Fact L.Cocompact]
    (hcov : T4zcCover L J₀ hsq (t4zFam L c₀ qs))
    {m₀ : ℕ} (hm₀ : m₀ + 1 = Module.finrank ℝ E) :
    (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold.boundary = ∅ ∧
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      T4fValue L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
        (t4fH322s hskew H0) (TF) (LF) (FbZ) (PZ) (ιZ) (hdZ) (cZ) (hZ) (OZ hor) (EvZ)
        (ε * (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1)) ∧
      ε * (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1) ≠ 0 := by
  t4zi_kexact memoir_theorem_1_12_torus4_zj L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor hcov hm₀
    (t4zl_smLocalPt_all L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor hm₀)

end GWMemoir
