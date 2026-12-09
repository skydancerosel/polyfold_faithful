import GWMemoir.Torus4ZC3
import GWMemoir.Torus4ZO1

/-!
# The orientation of `∂̄_{J₀}` on `Z_{0,4}(T^{2n})` from the smooth chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), read
through the 2021 book, Definitions 6.6.16 (p. 225) and 12.5.4 (p. 594), for the model
`W_Ψ̄ → X_Ψ = Σ_i O_i` of `Z = Z_{0,4}(T^{2n})` over the smooth chart `Λ₀ × E₀ / Λ'` and the nodal
charts of the three splittings (`GWMemoir.Torus4ZC3`).

The objects of the summand of the smooth chart are pairwise non-isomorphic and have no
automorphism (`torus4StableMap_iso_eq`), so every morphism between two of them is a unit
(`t4zo_mor_eq_unit`) and every orientation over that summand is invariant under them
(`t4zo_invOn`).  By `GWMemoir.OrExt`, an orientation of the model functor `F = ∂̄_J` over the
summand of the smooth chart which is continuous there extends to an invariant orientation over
all of `X_Ψ`, provided the extension condition `OrExt.ExtCond` holds at the points which are not
isomorphic to a point of the smooth chart (the nodal points `a = 0`).

* `t4zoS`: the summand of the smooth chart; `isOpen_t4zoS`.
* `t4zo_trans_eq`: an element of a transition set of the model is determined by its source.
* `t4zo_mor_eq_unit`, **`t4zo_invOn`**.
* **`t4zc_modelOrientable_of`**: `T4zcModelOrientable` from a continuous orientation over the
  summand of the smooth chart and `OrExt.ExtCond`.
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
local notation "FZ" => dbarFunctor (FBZ) (PZ) (IZ) (DZ) (CZ)
local notation "hfZ" => memoir_theorem_1_11_torus4_zb L hsq hskew As Gs δs h0s hmonos c hL h322 hT
  k' δ' hδs

/-- **The model `W_Ψ̄ → X_Ψ` of the Gromov–Witten bundle of `Z_{0,4}(T^{2n})`.** -/
abbrev t4zoSEP := (ofProposition_3_39 (FBZ) (PZ)).modelSEP (CZ).Ψ

local notation "SEPZ" => t4zoSEP L hsq hskew As Gs δs h0s hmonos c hL h322 hT

/-- **The summand of the smooth chart** in `X_Ψ = Σ_i O_i`. -/
def t4zoS : Set (SEPZ).Obj := {y | y.1 = ULift.up none}

theorem isOpen_t4zoS : IsOpen (t4zoS L hsq hskew As Gs δs h0s hmonos c hL h322 hT) :=
  isOpen_sigma_fst_preimage {ULift.up none}

/-- **An element of a transition set of the model is determined by its source** (the charts
have trivial groups, `t4g_trans_eq_of_src`). -/
theorem t4zo_trans_eq {i j : (CZ).ι}
    (a b : (gwPolyfoldConstruction (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos c)
      (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos c) hL) t4g_csClosed t4g_pointFinite
      h322 (t4gZ_theorem_1_6_sc L hsq hskew As δs h0s hmonos c _)).Tr
        ((ofProposition_3_39 (FBZ) (PZ)).modelBase (CZ).Ψ i)
        ((ofProposition_3_39 (FBZ) (PZ)).modelBase (CZ).Ψ j)) (h : a.src = b.src) : a = b := by
  have : Subsingleton (t4gZPsi L hsq hskew As δs h0s hmonos c j.down).G :=
    t4g_hG L hsq hskew As δs h0s hmonos c _
  exact t4g_trans_eq_of_src (Φ := t4gZPsi L hsq hskew As δs h0s hmonos c i.down)
    (Φ' := t4gZPsi L hsq hskew As δs h0s hmonos c j.down) h

/-- **A morphism of `X_Ψ` between two points of one summand is a unit.** -/
theorem t4zo_mor_eq_unit (σ : (SEPZ).Mor) (h : ((SEPZ).X.src σ).1 = ((SEPZ).X.tgt σ).1) :
    σ = (SEPZ).X.unit ((SEPZ).X.src σ) := by
  obtain ⟨⟨i, j⟩, a⟩ := σ
  change i = j at h
  subst h
  change (⟨(i, i), a⟩ : (SEPZ).Mor) = ⟨(i, i), GroupoidStr.TransitionSet.unit a.src⟩
  congr 1
  exact t4zo_trans_eq L hsq hskew As Gs δs h0s hmonos c hL h322 hT _ _ rfl

/-- **Every orientation over the summand of the smooth chart is invariant under the morphisms
between its points** (they are units, `orMor_unit`). -/
theorem t4zo_invOn {f : (SEPZ).Obj → (SEPZ).W} (hF : (SEPZ).E.IsScFredholmSectionFunctor f)
    (hsec : (SEPZ).B.HasScPlusSectionsThrough)
    (oS : ∀ y (hy : y ∈ (SEPZ).X.PObj.smoothSet), Orx f hF.2 y hy) :
    OrExt.InvOn (SEPZ).E hF hsec (t4zoS L hsq hskew As Gs δs h0s hmonos c hL h322 hT) oS := by
  intro φ x x' hx hx' hs hs' hxS hx'S
  have hφ := t4zo_mor_eq_unit L hsq hskew As Gs δs h0s hmonos c hL h322 hT φ
    (by rw [hx, hx']; exact hxS.trans hx'S.symm)
  have ht : (SEPZ).X.tgt φ = (SEPZ).X.src φ := by
    conv_lhs => rw [hφ]
    exact (SEPZ).X.tgt_unit _
  have hxx : x = x' := hx.symm.trans (ht.symm.trans hx')
  subst hxx
  rw [(SEPZ).E.orMor_unit hF hsec (hφ.trans (congrArg _ hx)) hx hx' hs]
  rfl

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **`T4zcModelOrientable` from the smooth chart**: a continuous orientation of `F = ∂̄_J` over
the summand of the smooth chart (Part I's `IsContOrOn`) and the extension condition at the points
which are not isomorphic to a point of the smooth chart give an invariant orientation of the
model functor (`OrExt.exists_isSectionOrientation_isOrInvariant`). -/
theorem t4zc_modelOrientable_of
    (oS : ∀ y (hy : y ∈ (SEPZ).X.PObj.smoothSet),
      Orx (FZ) (dbarFunctor_mem_fredholm (RZ)).2 y hy)
    (hoS : haveI := paracompactSpace_rn_prod (SEPZ).X.PObj
      haveI := paracompactSpace_rn_pullback (SEPZ).B
      haveI := paracompactSpace_rn_rn_prod (SEPZ).X.PObj
      haveI := paracompactSpace_rn_rn_pullback (SEPZ).B
      IsContOrOn (orLocalTransport (t4zcDbarRep_isTame L hsq hskew As Gs δs h0s hmonos c hL h322 hT)
        (t4zcDbarRep_bump L hsq hskew As Gs δs h0s hmonos c hL h322 hT) (hfZ)
        (t4zcDbarRep_bump L hsq hskew As Gs δs h0s hmonos c hL h322 hT).hasScPlusSectionsThrough)
        (t4zoS L hsq hskew As Gs δs h0s hmonos c hL h322 hT) oS)
    (hext : OrExt.ExtCond (SEPZ).X (t4zoS L hsq hskew As Gs δs h0s hmonos c hL h322 hT)) :
    T4zcModelOrientable L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' hδs := by
  have := paracompactSpace_rn_prod (SEPZ).X.PObj
  have := paracompactSpace_rn_pullback (SEPZ).B
  have := paracompactSpace_rn_rn_prod (SEPZ).X.PObj
  have := paracompactSpace_rn_rn_pullback (SEPZ).B
  exact OrExt.exists_isSectionOrientation_isOrInvariant hoS
    (t4zo_invOn L hsq hskew As Gs δs h0s hmonos c hL h322 hT _ _ oS) hext

end GWMemoir
