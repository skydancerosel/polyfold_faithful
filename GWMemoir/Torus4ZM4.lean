import GWMemoir.Torus4ZM3

/-!
# Memoir Theorem 1.12 on `Z_{0,4}(T^{2n})` with transversality and general position proved

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
`Z = Z_{0,4}(T^{2n})`, `ev = (ev₁, γ)`, `τ = vol_Λ ⊗ b`; read through the 2021 book,
Definitions 15.2.1, 15.3.5 and Theorem 16.6.6.

* `t4zm_mor_of_ne`: a nodal point with `a ≠ 0` is the target of a morphism of the model from a
  point of the smooth chart (the chart maps `T4gNodeSmSc`).
* **`t4zm_isTransversal_zs`**, **`t4zm_isInGeneralPosition_zs`**: `(∂̄_J, Λ₀)` is transversal and in
  general position on the model of the orientation `zsOr`.  At the nodal constant maps (`a = 0`)
  the linearization is `∂̄_{J₀}` on the two spheres joined at the node, which is onto.
* **`memoir_theorem_1_12_torus4_zm`**: `memoir_theorem_1_12_torus4_zs` with the sheet formula
  replaced by the integral over the unperturbed solution set `Λ₀ ∘ ∂̄_J` (the constant maps):
  the hypotheses `htr`, `hgp` of `zs_sheet_of_trivial` are now proved.  The sign `ε = ±1` stays,
  since the orientation `t4zcOrientationRep` is a chosen one.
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
local notation "SEPZ" => t4zmSEP L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
  (t4fH322s hskew H0) hT
local notation "PN" => t4gPN L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)
local notation "PS" => t4gPS L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)

/-! ### 1. The nodal points `a ≠ 0` -/

/-- **A nodal point with `a ≠ 0` is the target of a morphism from a point of the smooth chart**:
`Ψ_{s,j}(a, η)` is `Ψ_0(c, ξ)` with `c` the cross-ratio of the glued sphere (the chart maps
`T4gNodeSmSc`, `t4g_node_eq_smooth_rel`, `t4g_sm_rel_iso`). -/
theorem t4zm_mor_of_ne (s : Fin 3) (j : Fin N) (p : (PN s j).O) (ha : p.down.1.1 ≠ 0) :
    ∃ (φ : (SEPZ).Mor) (p' : (PS).O),
      (SEPZ).X.src φ = ⟨ULift.up none, p'⟩ ∧ (SEPZ).X.tgt φ = ⟨ULift.up (some (s, j)), p⟩ := by
  obtain ⟨ξ, g, hξ, -⟩ := H0 j
  obtain ⟨μ, ν, -, hrel⟩ := (t4p_smRel_all s : T4gSmRel L As δs h0s hmonos s)
  obtain ⟨x', hx', hy⟩ := hrel ⟨t4gLam p.down.1.1, t4gLam_mem ha (saQCore_half p.down)⟩
    (ξ p.down)
  have hiso : Nonempty (StableMap.Iso ((PS).obj (t4gMsΛ s
      ⟨t4gLam p.down.1.1, t4gLam_mem ha (saQCore_half p.down)⟩,
        ULift.up (QuotientAddGroup.mk x'))).1 ((PN s j).obj p).1) := by
    rw [t4g_node_eq_smooth_rel s p ha (ξ p.down) (hξ p.down ha)]
    obtain ⟨f⟩ := t4g_sm_rel_iso L hsq hskew s _ (ξ p.down) x' (nodeWeights 0) hy
    exact ⟨f.symm⟩
  obtain ⟨h, -, ht⟩ := (t4g_trans_exists_iff _ p).2 hiso
  refine ⟨⟨(ULift.up none, ULift.up (some (s, j))), h⟩, h.src, rfl, ?_⟩
  change (⟨ULift.up (some (s, j)), h.tgt⟩ : (SEPZ).Obj) = _
  rw [ht]

/-! ### 2. Transversality and general position on the model of the orientation -/

include hδs in
set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **`(∂̄_J, Λ₀)` is transversal on the model of `Z_{0,4}(T^{2n})`** (Definition 15.2.1): at
every zero (a constant map) `T(∂̄_J, Λ₀)` is onto, `a = 0` included. -/
theorem t4zm_isTransversal_model :
    IsTransversal (A := SEPZ) (dbarFunctor (FbZ) (PZ) (ιZ) (hdZ) (cZ))
      (zeroMultisection (SEPZ)) :=
  t4zm_isTransversal_of_mor L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
    (t4fH322s hskew H0) hT k' δ' hδs
    (t4zm_mor_of_ne L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT)

local notation "OZ" => zsOr L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **`htr` of `zs_sheet_of_trivial`**: `(∂̄_J, Λ₀)` is transversal on the model of the
orientation `zsOr`. -/
theorem t4zm_isTransversal_zs (hor : T4zcModelOrientable L hsq hskew As Gs δs h0s hmonos
    (t4zFam L c₀ qs) (t4fHL hskew H0) (t4fH322s hskew H0) hT k' δ' hδs) :
    IsTransversal (OZ hor).a.F (zeroMultisection (OZ hor).a.S.A) :=
  t4zm_isTransversal_model L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **`hgp` of `zs_sheet_of_trivial`**: `(∂̄_J, Λ₀)` is in general position on the model of the
orientation `zsOr` (Definition 15.3.5): the charts at the smooth points have `C = E₀`. -/
theorem t4zm_isInGeneralPosition_zs (hor : T4zcModelOrientable L hsq hskew As Gs δs h0s hmonos
    (t4zFam L c₀ qs) (t4fHL hskew H0) (t4fH322s hskew H0) hT k' δ' hδs) :
    IsInGeneralPosition (OZ hor).a.S.A (OZ hor).a.F (zeroMultisection (OZ hor).a.S.A) :=
  t4zm_isInGeneralPosition_of_mor L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs)
    (t4fHL hskew H0) (t4fH322s hskew H0) hT k' δ' hδs
    (t4zm_isTransversal_model L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs)

/-! ### 3. Memoir Theorem 1.12 on `Z_{0,4}(T^{2n})` from the unperturbed solution set -/

local notation "EvZ" => zsEvZ L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT
local notation "bumpZ" => t4f_admitsBumpFunctions (hL := t4fHL hskew H0)
  (h322 := t4fH322s hskew H0) (hTF := TF) (hLF := LF) (h339 := PZ) (cZ)
local notation "bdZ" => t4f_boundary (hL := t4fHL hskew H0) (h322 := t4fH322s hskew H0)
  (hTF := TF) (hLF := LF) (h339 := PZ) (cZ)
local notation "CIZ" => zs_canonicalInput L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs
local notation "TRZ" => t4zm_isTransversal_zs L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **Memoir Theorem 1.12 on `Z_{0,4}(T^{2n})`, `ev = (ev₁, γ)`, `τ = vol_Λ ⊗ b`** (p. 9), with
transversality and general position of `(∂̄_J, Λ₀)` proved (`t4zm_isTransversal_zs`,
`t4zm_isInGeneralPosition_zs`: the linearization at the constant maps, the nodal ones included,
is onto).

The inputs: the chart maps `T4gNodeSmSc`, the bundle transitions `T4zBTrans`, the covering
condition `T4zcCover`, an invariant orientation of the model functor (`T4zcModelOrientable`), and
the value `ε · covol(Λ)`, `ε = ±1`, of the ep-groupoid integral of `ev^*τ` over the unperturbed
solution set `Λ₀ ∘ ∂̄_J` (the constant maps) with the inherited orientation, for every control
pair.  Then bump functions and `∂Z = ∅` hold, and there is a control pair `(n, U')` such that
every admissible perturbation inherited from the orientation gives
`∫_{S(∂̄_{J₀}, P)} ev^*τ = ε · covol(Λ)`, which is not `0`. -/
theorem memoir_theorem_1_12_torus4_zm [Fact L.Cocompact]
    (hcov : T4zcCover L J₀ hsq (t4zFam L c₀ qs))
    (hor : T4zcModelOrientable L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
      (t4fH322s hskew H0) hT k' δ' hδs)
    {m₀ : ℕ} (hm₀ : m₀ + 1 = Module.finrank ℝ E)
    (hint : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ n U'
      (hcc : (dbarSection (TF) (LF) (FbZ) (PZ) (ιZ) (hdZ) (cZ) (hZ)).1.ControlsCompactness n U'),
      (trivialPerturbation (bumpZ) (bdZ) hcc.1 hcc.2.1 hcc (OZ hor) (CIZ hor) (TRZ hor)).integral
        (ScForm.toStructure (OZ hor).a.S.toPolyfoldStructure
          (toPolyfoldStructure_mem (OZ hor).a.hS)
          (ScMap.pullback (EvZ) (Module.finrank ℝ E + 2) (t4fTau L))) =
        ε * (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1)) :
    (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold.boundary = ∅ ∧
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      T4fValue L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
        (t4fH322s hskew H0) (TF) (LF) (FbZ) (PZ) (ιZ) (hdZ) (cZ) (hZ) (OZ hor) (EvZ)
        (ε * (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1)) ∧
      ε * (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1) ≠ 0 := by
  obtain ⟨ε, hε, hv⟩ := hint
  exact memoir_theorem_1_12_torus4_zs L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hcov
    hor hm₀ ⟨ε, hε, zs_sheet_of_trivial (hZ) (bumpZ) (bdZ) (OZ hor) (CIZ hor) (EvZ) _ (TRZ hor)
      (t4zm_isInGeneralPosition_zs L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor) hv⟩

end GWMemoir
