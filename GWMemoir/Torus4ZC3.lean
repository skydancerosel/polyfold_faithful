import GWMemoir.Torus4ZC2
import GWMemoir.TorusOrientRep

/-!
# The orientation of `∂̄_{J₀}` on `Z_{0,4}(T^{2n})` as an orientation of Definition 16.6.5

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179: Theorem 1.12 (p. 9) takes an
orientation of the Cauchy–Riemann section; in the book this is 2021 Definition 16.6.5 (p. 739):
a representative `(W, F)`, a topology on `O_F` with the properties of Theorem 6.6.17 and an
orientation in the sense of Definition 12.5.4 (p. 594).  For `Z = Z_{0,4}(T^{2n})` with the strong
bundle `W → Z` over all charts (`GWMemoir.Torus4ZB5`):

* `t4zcDbarRep`: the model representative `(W_Ψ̄, F)` of `∂̄_J`;
  `t4zcDbarRep_isTame` (`∂Z = ∅`, `t4f_boundary`) and `t4zcDbarRep_bump`
  (`t4f_admitsBumpFunctions`): the object M-polyfold of the model is tame and has sc-smooth
  bump functions.
* `T4zcModelOrientable`: the model functor `F = ∂̄_J` on `X_Ψ = Σ_i O_i` (the smooth chart and the
  nodal charts of the three splittings) has an orientation in the sense of Definition 6.6.16
  which is invariant under the morphisms of `X_Ψ` (Definition 12.5.4).  The morphisms of `X_Ψ`
  include the transitions between the smooth chart and the nodal charts over `a ≠ 0`; over the
  solutions these read `(a, e) ↦ (m_s(λ(a)), e)` (`t4γ_node`), and the a-direction carries the
  complex orientation.
* **`t4zcOrientationRep`**: an orientation of `∂̄_J` (Definition 16.6.5) on the model
  representative from `T4zcModelOrientable` (`orientationRepOfSectionOrientation`), with
  `t4zcOrientationRep_a` (the hypothesis `ho` of Theorem 1.12 by `rfl`) and
  **`t4zc_index_4_6`** (index `2n + 2`).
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

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {N : ℕ} (c : Fin N → T4gNode L)
  (hL : ∀ i j, i ≠ j → T4gLocalTrans _ _ (t4gZPsi L hsq hskew As δs h0s hmonos c i)
    (t4gZPsi L hsq hskew As δs h0s hmonos c j))
  (h322 : Theorem_3_22 (t4gZUC L hsq hskew As δs h0s hmonos c) (gwTransitionData (t4g_theorem_3_13
    (t4g_hG L hsq hskew As δs h0s hmonos c) hL) t4g_csClosed t4g_pointFinite))
  (hT : T4zBTrans L hsq hskew As Gs δs h0s hmonos c hL h322)
  (k' : ℕ) (δ' : ℝ) (hδs : 0 < δs 0)

local notation "FBZ" => t4zbFb L hsq hskew As Gs δs h0s hmonos c hL h322 hT
local notation "PZ" => t4zb_proposition_3_39 L hsq hskew As Gs δs h0s hmonos c hL h322 hT
local notation "CZ" => t4zbCover L hsq hskew As Gs δs h0s hmonos c hL h322 hT
local notation "IZ" => t4zbFibRep L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ'
local notation "DZ" => t4zbFibRep_dbarInDom L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ'
local notation "RZ" => t4zb_crProps L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' hδs
local notation "TF" => t4fTF L hsq hskew As δs h0s hmonos c
local notation "LF" => t4fLF L hsq hskew As δs h0s hmonos c
local notation "SZT" => gwStructure (TF) (LF) (FBZ) (PZ) (CZ)
local notation "FZ" => dbarFunctor (FBZ) (PZ) (IZ) (DZ) (CZ)
local notation "hfZ" => memoir_theorem_1_11_torus4_zb L hsq hskew As Gs δs h0s hmonos c hL h322 hT
  k' δ' hδs

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **The model representative `(W_Ψ̄, F)` of `∂̄_J`** on `Z_{0,4}(T^{2n})`. -/
abbrev t4zcDbarRep : SectionRep (gwBundle (TF) (LF) (FBZ) (PZ) (CZ)) :=
  sectionRepOfFunctor (SZT) rfl _ (dbarFunctor_mem_fredholm (RZ)).1

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- The object M-polyfold of the model is tame: its degeneracy index vanishes (`∂Z = ∅`,
`t4f_boundary`). -/
theorem t4zcDbarRep_isTame :
    ((ofProposition_3_39 (FBZ) (PZ)).modelSEP (CZ).Ψ).X.PObj.IsTame :=
  ((ofProposition_3_39 (FBZ) (PZ)).modelSEP (CZ).Ψ).X.isTame_of_degIndex_eq_zero
    (degIndex_eq_zero_of_boundary_eq_empty
      (t4f_boundary (hL := hL) (h322 := h322) (hTF := TF) (hLF := LF) (h339 := PZ) (CZ))
      (S := SZT) rfl)

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- The object M-polyfold of the model has sc-smooth bump functions (2021 Definition 16.1.5 (1),
`t4f_admitsBumpFunctions`). -/
theorem t4zcDbarRep_bump :
    ((ofProposition_3_39 (FBZ) (PZ)).modelSEP (CZ).Ψ).X.PObj.AdmitsBumpFunctions :=
  ((gwBundle (TF) (LF) (FBZ) (PZ) (CZ)).polyfold.definition_16_1_5_one).1
    (t4f_admitsBumpFunctions (hL := hL) (h322 := h322) (hTF := TF) (hLF := LF) (h339 := PZ) (CZ))
    (SZT).toPolyfoldStructure (toPolyfoldStructure_mem rfl)

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **The model functor `F = ∂̄_J` of `Z_{0,4}(T^{2n})` is orientable** in the sense of
Definition 6.6.16 (2021 p. 225), invariantly under the morphisms of `X_Ψ` (Definition 12.5.4,
p. 594): a map `y ↦ o_y ∈ Or_y^F` on the smooth points of `X_Ψ = Σ_i O_i`, continuous over every
orientable neighbourhood, with `μ(φ)_* o_{s φ} = o_{t φ}` for every morphism `φ` of `X_Ψ` (in
particular for the transitions between the smooth chart and the nodal charts over `a ≠ 0`). -/
def T4zcModelOrientable : Prop :=
  haveI := paracompactSpace_rn_prod ((ofProposition_3_39 (FBZ) (PZ)).modelSEP (CZ).Ψ).X.PObj
  haveI := paracompactSpace_rn_pullback ((ofProposition_3_39 (FBZ) (PZ)).modelSEP (CZ).Ψ).B
  ∃ o : ∀ x (hs : x ∈ ((ofProposition_3_39 (FBZ) (PZ)).modelSEP (CZ).Ψ).X.PObj.smoothSet),
      Orx (FZ) (hfZ).toIsScFredholmSection x hs,
    IsSectionOrientation (FZ) (hfZ).toIsScFredholmSection o ∧
      ((ofProposition_3_39 (FBZ) (PZ)).modelSEP (CZ).Ψ).E.IsOrInvariant
        (dbarFunctor_mem_fredholm (RZ))
        (t4zcDbarRep_bump L hsq hskew As Gs δs h0s hmonos c hL h322 hT).hasScPlusSectionsThrough o

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **An orientation of `∂̄_J` on `Z_{0,4}(T^{2n})`** (2021 Definition 16.6.5, p. 739) from
`T4zcModelOrientable`: the representative is the model one, the topology of `O_F` is the one of
Theorem 6.6.17 (`isSectionOrientation_iff_continuous`). -/
def t4zcOrientationRep (hor : T4zcModelOrientable L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ'
    hδs) : OrientationRep (dbarSection (TF) (LF) (FBZ) (PZ) (IZ) (DZ) (CZ) (RZ)) :=
  orientationRepOfSectionOrientation (t4zcDbarRep L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ'
      hδs) rfl
    (dbarFunctor_mem_fredholm (RZ))
    (t4zcDbarRep_isTame L hsq hskew As Gs δs h0s hmonos c hL h322 hT)
    (t4zcDbarRep_bump L hsq hskew As Gs δs h0s hmonos c hL h322 hT) (hfZ) hor.choose
    hor.choose_spec.1 hor.choose_spec.2

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- The representative of `t4zcOrientationRep` is the model one (the hypothesis `ho` of
`memoir_theorem_1_12_torus4_zb`). -/
theorem t4zcOrientationRep_a (hor : T4zcModelOrientable L hsq hskew As Gs δs h0s hmonos c hL h322 hT
    k' δ' hδs) :
    (t4zcOrientationRep L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' hδs hor).a =
      sectionRepOfFunctor (SZT) rfl _ (dbarFunctor_mem_fredholm (RZ)).1 :=
  rfl

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **The index of `t4zcOrientationRep` is `2n + 2`** (memoir Theorem 4.6, p. 101). -/
theorem t4zc_index_4_6 (hor : T4zcModelOrientable L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ'
    hδs) :
    Index_4_6 (t4zcOrientationRep L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' hδs hor)
      (Module.finrank ℝ E + 2) :=
  torus4_zb_index_4_6 L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' hδs _
    (t4zcOrientationRep_a L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' hδs hor)

end GWMemoir
