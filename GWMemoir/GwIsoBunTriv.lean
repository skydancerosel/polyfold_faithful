import GWMemoir.GwIsoBunGen
import Polyfold.Chapter17.Subpolyfold
import Polyfold.Chapter6.IntervalEndInclusion

/-!
# A satisfiability witness for the bundle data over any uniformizer

For every uniformizer `Ψ : G ⋉ O → C` the hypotheses `GwIsoBunData Ψ F` of
`GWMemoir.GwIsoBunGen` hold: the trivial line bundle `O × ℝ → O`, read as the pull-back of the
trivial bundle `ℝ × ℝ → ℝ` along the constant map `O → ℝ` at `0`, with `G` acting by
`g ∗ (q, v) = (g ∗ q, v)` and `L(q) = F = ℝ` (lifted to the universe of `O`).

This bundle only shows that the hypotheses can be met; it is not the bundle `W` of the memoir,
whose fibre over `Ψ(a, v)` is the space of `(0,1)`-forms along the map.

* `gwIsoBunTriv_B`: the strong bundle `f*(ℝ × ℝ) → O`, `f ≡ 0`.
* `gwIsoBunTriv_isStrongBundleMap_smul`: every `g ∗ ·` is a strong bundle map covering `g ∗ ·`
  (the universal property of the pull-back).
* **`gwIsoBunTriv_data`**: the bundle data `GwIsoBunData Ψ (ULift ℝ)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function TopologicalSpace

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory TrivialBundle StrongBundle

universe u

variable {C : GroupoidalCategory.{u}} (Ψ : C.Uniformizer)

/-- The constant map `O → ℝ` at `0`. -/
def gwIsoBunTriv_f : Ψ.O → (Fin 1 → ℝ) := fun _ => 0

/-- The total space `f*(ℝ × ℝ) = {(q, (x, v)) : x = 0}`. -/
abbrev gwIsoBunTriv_K : Type u := pullbackSpace (proj 1 1) (gwIsoBunTriv_f Ψ)

instance gwIsoBunTriv_paracompact : ParacompactSpace (gwIsoBunTriv_K Ψ) :=
  (bundle 1 1).paracompactSpace_pullback Ψ.P (gwIsoBunTriv_f Ψ)

theorem gwIsoBunTriv_isScSmoothMap_f :
    Ψ.P.IsScSmoothMap (rnPolyfold 1) (gwIsoBunTriv_f Ψ) :=
  MPolyfold.isScSmoothMap_const GCT.PolyfoldConstruction.rn_one_zero_mem_smoothSet

/-- **The strong bundle `f*(ℝ × ℝ) → O`** (Proposition 2.6.8 of the book). -/
def gwIsoBunTriv_B :
    StrongBundle Ψ.P (pullbackProj (proj 1 1) (gwIsoBunTriv_f Ψ)) :=
  (bundle 1 1).pullback (gwIsoBunTriv_isScSmoothMap_f Ψ)

/-- `g ∗ (q, (x, v)) = (g ∗ q, (x, v))`. -/
instance gwIsoBunTriv_mulAction : MulAction Ψ.G (gwIsoBunTriv_K Ψ) where
  smul g x := ⟨(g • x.1.1, x.1.2), x.2⟩
  one_smul _ := Subtype.ext (Prod.ext (one_smul _ _) rfl)
  mul_smul _ _ _ := Subtype.ext (Prod.ext (mul_smul _ _ _) rfl)

theorem gwIsoBunTriv_isStrongBundleMap_smul (g : Ψ.G) :
    (gwIsoBunTriv_B Ψ).IsStrongBundleMap (gwIsoBunTriv_B Ψ) (fun q => g • q)
      fun x : gwIsoBunTriv_K Ψ => g • x :=
  isStrongBundleMap_pullbackPair (bundle 1 1) (gwIsoBunTriv_isScSmoothMap_f Ψ)
    (Ψ.smooth_smul g)
    ((bundle 1 1).isStrongBundleMap_pullbackProj' (gwIsoBunTriv_isScSmoothMap_f Ψ))

/-- The fibre space `F = ℝ`, in the universe of `O`. -/
abbrev gwIsoBunTriv_F : Type u := ULift.{u} (Fin 1 → ℝ)

/-- `L(q) = F` for every `q`, with `G` acting trivially on `F`. -/
def gwIsoBunTriv_rep : GwIsoBunRep Ψ (gwIsoBunTriv_F.{u}) where
  L _ := ⊤
  isClosed_L _ := by rw [Submodule.top_coe]; exact isClosed_univ
  act _ := ContinuousLinearMap.id ℝ _
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_mem _ _ _ _ := Submodule.mem_top

/-- `F ≃L ⊤`. -/
def gwIsoBunTriv_topCLE : gwIsoBunTriv_F.{u} ≃L[ℝ] (⊤ : Submodule ℝ gwIsoBunTriv_F.{u}) :=
  ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.id ℝ _).codRestrict ⊤ fun _ => Submodule.mem_top)
    (⊤ : Submodule ℝ gwIsoBunTriv_F.{u}).subtypeL (fun _ => rfl) fun _ => rfl

/-- The fibre maps `(q, (0, v)) ↦ v`. -/
def gwIsoBunTriv_fiber (q : Ψ.O) :
    pullbackProj (proj 1 1) (gwIsoBunTriv_f Ψ) ⁻¹' {q} ≃L[ℝ] (gwIsoBunTriv_rep Ψ).L q :=
  (pullbackFiberCLE q).trans ((GCT.VectorBundle.ReflectionBundle.fibCLE _).trans
    (ContinuousLinearEquiv.ulift.symm.trans gwIsoBunTriv_topCLE))

/-- **The bundle data of `GWMemoir.GwIsoBunGen` over any uniformizer**: the trivial line
bundle, with `G` acting on the base only. -/
def gwIsoBunTriv_data : GwIsoBunData Ψ gwIsoBunTriv_F.{u} where
  rep := gwIsoBunTriv_rep Ψ
  K := gwIsoBunTriv_K Ψ
  p := pullbackProj (proj 1 1) (gwIsoBunTriv_f Ψ)
  B := gwIsoBunTriv_B Ψ
  p_smul _ _ := rfl
  isStrongBundleMap_smul := gwIsoBunTriv_isStrongBundleMap_smul Ψ
  fiber := gwIsoBunTriv_fiber Ψ
  fiber_smul _ _ := rfl

end GWMemoir
