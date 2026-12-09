import GWMemoir.Torus4ZS2

/-!
# `ev = (ev₁, γ) : Z_{0,4}(T^{2n}) → T^{2n} × S²` as an sc-smooth map of polyfolds

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), with the
evaluation at the first marked point and the map `γ : Z → M̄_{0,4} ≅ S²` (Theorem 1.8), read
through the 2021 book, Definition 16.1.8 (sc-smooth maps between polyfolds) and Remark 16.1.9.

* **`zs_evGamma_unif`**: on the parameter M-polyfold of every uniformizer of `Z_{0,4}(T^{2n})` (the
  smooth chart and the nodal charts of the three splittings), `o ↦ (ev₁, γ)(Ψ(o))` is sc-smooth
  into the manifold `T^{2n} × S²` (`zs_ev1_sm_isScSmoothMap`, `zs_ev1_node_isScSmoothMap`,
  `t4γ_isScSmoothMap`, paired by `zs_isScSmoothMap_pair`).
* **`zsEv`**: `ev = (ev₁, γ)` as an `ScMap` from the polyfold of any strong bundle over `Z` into
  `t4fTarget L` (the class of `(F, [Φ])`, `Φ` the functor of the map on the model, as `gwEv`), and
  **`zsEv_toFun`**: its continuous map is `t4γEvGamma` (the hypothesis `hev` of Theorem 1.12).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization
open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`T^{2n} × S²` as a finite-dimensional M-polyfold** (on `ULift`), the M-polyfold of
`t4fTarget L`. -/
abbrev zsTargetPoly (L : TorusLattice E) [Fact L.Cocompact] :
    MPolyfold (ULift.{1} (TorusQ L × S2)) :=
  manifoldMPolyfold (t4fI E) (TorusQ L × S2) Homeomorph.ulift

section Ev

variable (L : TorusLattice E) [Fact L.Cocompact] {J₀ : E →L[ℝ] E}
  (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs) {N : ℕ} (cn : Fin N → T4gNode L)

/-- **`(ev₁, γ)` is sc-smooth on every chart** of `Z_{0,4}(T^{2n})`, into `T^{2n} × S²`. -/
theorem zs_evGamma_chart (i : Option (Fin 3 × Fin N)) :
    (t4gZPsi L hsq hskew As δs h0s hmonos cn i).P.IsScSmoothMap (zsTargetPoly L)
      (fun o => ULift.up (t4γEv1Obj L hsq hskew As δs h0s hmonos cn
          ((t4gZPsi L hsq hskew As δs h0s hmonos cn i).obj o),
        t4γObj L hsq hskew As δs h0s hmonos cn ((t4gZPsi L hsq hskew As δs h0s hmonos cn i).obj o)))
    := by
  have hγ := t4γ_isScSmoothMap L hsq hskew As δs h0s hmonos cn i
  have h1 : (t4gZPsi L hsq hskew As δs h0s hmonos cn i).P.IsScSmoothMap (zsTPoly L)
      (fun o => t4γEv1Obj L hsq hskew As δs h0s hmonos cn
        ((t4gZPsi L hsq hskew As δs h0s hmonos cn i).obj o)) := by
    rcases i with _ | ⟨s, j⟩
    · exact zs_ev1_sm_isScSmoothMap L hsq hskew As δs h0s hmonos cn
    · exact zs_ev1_node_isScSmoothMap L hsq hskew As δs h0s hmonos cn s j
  exact zs_isScSmoothMap_pair Homeomorph.ulift h1 hγ fun _ => rfl

variable {L hsq hskew As δs h0s hmonos cn}
variable {hL : ∀ i j, i ≠ j → T4gLocalTrans _ _ (t4gZPsi L hsq hskew As δs h0s hmonos cn i)
    (t4gZPsi L hsq hskew As δs h0s hmonos cn j)}
  {h322 : Theorem_3_22 (t4gZUC L hsq hskew As δs h0s hmonos cn) (gwTransitionData
    (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos cn) hL) t4g_csClosed t4g_pointFinite)}

variable (hL h322) in
/-- **`(ev₁, γ)` is sc-smooth on every uniformizer of the polyfold construction of `Z`.** -/
theorem zs_evGamma_unif :
    ∀ Ψ : (gwPolyfoldConstruction (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos cn)
        (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos cn) hL) t4g_csClosed
        t4g_pointFinite h322 (t4gZ_theorem_1_6_sc L hsq hskew As δs h0s hmonos cn _)).Unif,
      Ψ.1.P.IsScSmoothMap (zsTargetPoly L)
        (fun o => ULift.up (t4γEv1Obj L hsq hskew As δs h0s hmonos cn (Ψ.1.obj o),
          t4γObj L hsq hskew As δs h0s hmonos cn (Ψ.1.obj o))) := by
  rintro ⟨⟨Ψ, hΨ⟩, α, i, hi, -⟩
  have e : Ψ = t4gZPsi L hsq hskew As δs h0s hmonos cn i := hi
  subst e
  exact zs_evGamma_chart L hsq hskew As δs h0s hmonos cn i

end Ev

section Map

variable {L : TorusLattice E} [Fact L.Cocompact] {J₀ : E →L[ℝ] E}
  {hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E}
  {hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w)}
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  {As : SectionAtlas (E := E) sphere3 (fun _ => q')} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs} {N : ℕ} {cn : Fin N → T4gNode L}
variable {hL : ∀ i j, i ≠ j → T4gLocalTrans _ _ (t4gZPsi L hsq hskew As δs h0s hmonos cn i)
    (t4gZPsi L hsq hskew As δs h0s hmonos cn j)}
  {h322 : Theorem_3_22 (t4gZUC L hsq hskew As δs h0s hmonos cn) (gwTransitionData
    (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos cn) hL) t4g_csClosed t4g_pointFinite)}
  {hTF : ∀ (α : (t4gZCat L hsq hskew As δs h0s hmonos cn).Obj),
    ∀ Ψ ∈ (t4gZUC L hsq hskew As δs h0s hmonos cn).F α, ∀ y : Ψ.P.SmoothLevel,
      IsTangentFaithfulAt Ψ y}
  {hLF : ∀ (α : (t4gZCat L hsq hskew As δs h0s hmonos cn).Obj),
    ∀ Ψ ∈ (t4gZUC L hsq hskew As δs h0s hmonos cn).F α, IsLocallyFaithful Ψ}
  {V : (gwGCT (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos cn)
    (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos cn) hL) t4g_csClosed t4g_pointFinite
    h322 (t4gZ_theorem_1_6_sc L hsq hskew As δs h0s hmonos cn _)).VectorBundle}
  {Fb : V.StrongBundleUniformizerConstruction (gwPolyfoldConstruction
    (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos cn)
    (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos cn) hL) t4g_csClosed t4g_pointFinite
    h322 (t4gZ_theorem_1_6_sc L hsq hskew As δs h0s hmonos cn _))}
  {h339 : Proposition_3_39 Fb}

variable (hTF hLF) in
/-- **`ev = (ev₁, γ) : Z_{0,4}(T^{2n}) → T^{2n} × M̄_{0,4} = T^{2n} × S²` as an sc-smooth map of
polyfolds** (memoir p. 9; 2021 Definition 16.1.8): the class of `(ev, [Φ])` with
`Φ : X_Ψ → (trivial ep-groupoid of T^{2n} × S²)`, `Φ(q_λ) = (ev₁, γ)(Ψ_λ(q_λ))`; `ev₁` and `γ` are
constant along the morphisms of `Z` (`t4γEv1Obj_mor`, `t4γObj_mor`). -/
def zsEv (cb : (ofProposition_3_39 Fb h339).BundleCoveringFamily) :
    ScMap (gwBundle hTF hLF Fb h339 cb).polyfold (t4fTarget L) :=
  toTrivialScMap (gwRep hTF cb) (zsTargetPoly L)
    (f := fun x => ULift.up
      (t4γEv1Obj L hsq hskew As δs h0s hmonos cn
        ((gwPolyfoldConstruction (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos cn)
          (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos cn) hL) t4g_csClosed
          t4g_pointFinite h322 (t4gZ_theorem_1_6_sc L hsq hskew As δs h0s hmonos cn _)).modelObjMap
          cb.base.Ψ x),
       t4γObj L hsq hskew As δs h0s hmonos cn
        ((gwPolyfoldConstruction (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos cn)
          (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos cn) hL) t4g_csClosed
          t4g_pointFinite h322 (t4gZ_theorem_1_6_sc L hsq hskew As δs h0s hmonos cn _)).modelObjMap
          cb.base.Ψ x)))
    ((MPolyfold.isScSmoothMap_sigma_iff _).2 fun _ => zs_evGamma_unif hL h322 _)
    (fun φ => congrArg ULift.up (Prod.ext
      ((congrArg (t4γEv1Obj L hsq hskew As δs h0s hmonos cn)
        (((gwPolyfoldConstruction _ _ _ _ h322 _).modelFunctor cb.base.Ψ).src_mor φ).symm).trans
        ((t4γEv1Obj_mor L hsq hskew As δs h0s hmonos cn _).trans
          (congrArg (t4γEv1Obj L hsq hskew As δs h0s hmonos cn)
            (((gwPolyfoldConstruction _ _ _ _ h322 _).modelFunctor cb.base.Ψ).tgt_mor φ))))
      ((congrArg (t4γObj L hsq hskew As δs h0s hmonos cn)
        (((gwPolyfoldConstruction _ _ _ _ h322 _).modelFunctor cb.base.Ψ).src_mor φ).symm).trans
        ((t4γObj_mor L hsq hskew As δs h0s hmonos cn _).trans
          (congrArg (t4γObj L hsq hskew As δs h0s hmonos cn)
            (((gwPolyfoldConstruction _ _ _ _ h322 _).modelFunctor cb.base.Ψ).tgt_mor φ))))))
    (F := fun z => ULift.up (t4γEvGamma L hsq hskew As δs h0s hmonos cn z)) (fun _ => rfl)
    (gwRep_mem cb)

/-- **The continuous map of `zsEv` is `(ev₁, γ)`** (2021 Remark 16.1.9): the hypothesis `hev` of
Theorem 1.12 on `Z_{0,4}(T^{2n})`. -/
theorem zsEv_toFun (cb : (ofProposition_3_39 Fb h339).BundleCoveringFamily)
    (z : (t4gZCat L hsq hskew As δs h0s hmonos cn).OrbitSpace) :
    ((zsEv (hL := hL) (h322 := h322) (Fb := Fb) hTF hLF cb).toFun z).down =
      t4γEvGamma L hsq hskew As δs h0s hmonos cn z :=
  rfl

end Map

end GWMemoir
