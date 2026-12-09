import GWMemoir.Torus4ZH3

/-!
# Sc-smoothness through single charts on open sets, and the change of base of pull-backs

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (pp. 91–98,
Proposition 3.39), read through the 2021 book, Definitions 2.6.4–2.6.8, for the fibre charts of
the nodal charts of `Z_{0,4}(T^{2n})` over `a ≠ 0`.

* `t4zk_isScSmoothOn_amb`: a map between M-polyfolds with single charts of source `univ` is
  sc-smooth on an open set where, read in the charts, it agrees with an ambient map which is
  sc-smooth on a relatively open set containing the chart image (the form of
  `t4zh_isScSmoothOn_amb` for maps defined only near the image, such as the maps of a family of
  sc-operators `a ↦ T(a)` over an open set of parameters).
* `t4zkPb`: for two maps `f₁ : Z₁ → X`, `f₂ : Z₂ → X` and `θ : Z₁ → Z₂` with `f₂ ∘ θ = f₁`, the
  map `(z, y) ↦ (θ z, y)` of the pull-backs `f₁*Y → f₂*Y`.
* **`t4zk_pb_locIso`**: over an sc-diffeomorphism `θ : U → U'` it is a local strong bundle
  isomorphism (`MBLocIso`), on `[0]` and `[1]` (the universal property of the pull-back).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle

/-! ## 1. Sc-smoothness through single charts, on open sets -/

section Amb

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [ParacompactSpace X]
  [T2Space Y] [ParacompactSpace Y] {P : MPolyfold X} {Q : MPolyfold Y}

/-- **Sc-smoothness through single charts with an ambient map on an open set**: if the charts
`φ`, `ψ` have source `univ`, `g` is sc-smooth on a relatively open `W` of the model of `φ`
containing `φ(U)`, and `ψ ∘ f = g ∘ φ` on the open set `U`, then `f` is sc-smooth on `U`. -/
theorem t4zk_isScSmoothOn_amb {φ : MChart X} {ψ : MChart Y} (hφ : P.IsChart φ)
    (hψ : Q.IsChart ψ) (hφs : φ.toPartialEquiv.source = univ)
    (hψs : ψ.toPartialEquiv.source = univ) {f : X → Y} {U : Set X}
    (hU : IsOpen U) {W : Set (φ.model.E 0)} (hW : IsRelOpenInQuadrant φ.model.E φ.model.C W)
    {g : φ.model.E 0 → ψ.model.E 0} (hg : IsScSmooth W g) (hUW : ∀ x ∈ U, φ x ∈ W)
    (hfg : ∀ x ∈ U, ψ (f x) = g (φ x)) :
    P.IsScSmoothOn Q f U := by
  have hgc : ContinuousOn g W := (hg 0).continuousOn_base
  have hφa : ∀ x, x ∈ φ.source := fun x => by
    change x ∈ φ.toPartialEquiv.source; rw [hφs]; trivial
  have hψa : ∀ y, y ∈ ψ.source := fun y => by
    change y ∈ ψ.toPartialEquiv.source; rw [hψs]; trivial
  have hψm : ∀ y, ψ y ∈ ψ.model.O := fun y => ψ.mapsTo_model _ (hψa y)
  have hcont : ContinuousOn f U := by
    have h1 : ContinuousOn (fun x => ψ.symm (g (φ x))) U := by
      refine ψ.continuousOn_invFun.comp (hgc.comp
        (φ.continuousOn_toFun.mono ?_) hUW) ?_
      · rw [hφs]; exact subset_univ _
      · intro x hx
        change g (φ x) ∈ ψ.model.O
        rw [← hfg x hx]
        exact hψm _
    refine h1.congr fun x hx => ?_
    change f x = ψ.symm (g (φ x))
    rw [← hfg x hx, ψ.symm_apply_apply (hψa _)]
  refine MPolyfold.IsScSmoothOn.of_exists_charts hU hcont fun x hx =>
    ⟨φ, ψ, U, hφ, hψ, hU, hx, fun y hy => ⟨hy, hφa y⟩, fun _ _ => hψa _, ?_⟩
  refine (hg.isScSmoothRetractMap_of_subset hW ?_ ?_).congr ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact hUW y hy
  · rintro _ ⟨y, hy, rfl⟩
    rw [← hfg y hy]
    exact hψm _
  · rintro _ ⟨y, hy, rfl⟩
    change g (φ y) = ψ (f (φ.symm (φ y)))
    rw [φ.symm_apply_apply (hφa y), hfg y hy]

end Amb

/-! ## 2. The change of base of a pull-back -/

section Pb

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})]
  {Z₁ : Type*} [TopologicalSpace Z₁] [T2Space Z₁] [ParacompactSpace Z₁] {PZ₁ : MPolyfold Z₁}
  {Z₂ : Type*} [TopologicalSpace Z₂] [T2Space Z₂] [ParacompactSpace Z₂] {PZ₂ : MPolyfold Z₂}
  {f₁ : Z₁ → X} {f₂ : Z₂ → X} [ParacompactSpace (pullbackSpace P f₁)]
  [ParacompactSpace (pullbackSpace P f₂)]

/-- **The change of base** `(z, y) ↦ (θ z, y)` from `f₁*Y` to `f₂*Y`, for `f₂ ∘ θ = f₁`. -/
def t4zkPb (θ : Z₁ → Z₂) (hθ : ∀ z, f₂ (θ z) = f₁ z) (t : pullbackSpace P f₁) :
    pullbackSpace P f₂ :=
  ⟨(θ (t : Z₁ × Y).1, (t : Z₁ × Y).2), by
    change P (t : Z₁ × Y).2 = f₂ (θ (t : Z₁ × Y).1)
    rw [hθ]; exact t.2⟩

lemma t4zkPb_val (θ : Z₁ → Z₂) (hθ : ∀ z, f₂ (θ z) = f₁ z) (t : pullbackSpace P f₁) :
    (t4zkPb θ hθ t : Z₂ × Y) = (θ (t : Z₁ × Y).1, (t : Z₁ × Y).2) := rfl

variable (B : StrongBundle PX P) (hf₁ : PZ₁.IsScSmoothMap PX f₁) (hf₂ : PZ₂.IsScSmoothMap PX f₂)

lemma t4zkPb_mapsTo_one (θ : Z₁ → Z₂) (hθ : ∀ z, f₂ (θ z) = f₁ z) :
    MapsTo (t4zkPb θ hθ) (B.pullback hf₁).oneSet (B.pullback hf₂).oneSet := fun t ht => by
  rw [B.mem_oneSet_pullback_iff hf₂]
  exact (B.mem_oneSet_pullback_iff hf₁ t).1 ht

/-- The change of base on `[0]`, sc-smooth over an open set where `θ` is. -/
lemma t4zkPb_smooth {θ : Z₁ → Z₂} (hθ : ∀ z, f₂ (θ z) = f₁ z) {U : Set Z₁}
    (hs : PZ₁.IsScSmoothOn PZ₂ θ U) :
    (B.pullback hf₁).toMPolyfold0.IsScSmoothOn (B.pullback hf₂).toMPolyfold0 (t4zkPb θ hθ)
      (pullbackProj P f₁ ⁻¹' U) := by
  have hO : IsOpen (pullbackProj P f₁ ⁻¹' U) :=
    hs.isOpen.preimage (B.pullback hf₁).continuous
  refine B.isScSmoothOn_to_pullback hf₂ ?_ ?_
  · exact (MPolyfold.IsScSmoothOn.comp (f := pullbackProj P f₁) hs
      ((B.isScSmoothMap_pullbackProj hf₁).mono hO (subset_univ _)) fun t ht => ht).congr
      fun _ _ => rfl
  · exact (B.isScSmoothMap_pullbackProj' hf₁).mono hO (subset_univ _)

/-- The change of base on `[1]`, sc-smooth over an open set where `θ` is. -/
lemma t4zkPb_smooth_one {θ : Z₁ → Z₂} (hθ : ∀ z, f₂ (θ z) = f₁ z) {U : Set Z₁}
    (hs : PZ₁.IsScSmoothOn PZ₂ θ U) :
    (B.pullback hf₁).toMPolyfold1.IsScSmoothOn (B.pullback hf₂).toMPolyfold1
      (oneRestrict _ _ (t4zkPb θ hθ) (t4zkPb_mapsTo_one B hf₁ hf₂ θ hθ))
      ((pullbackProj P f₁ ∘ (B.pullback hf₁).oneVal) ⁻¹' U) := by
  have hc : Continuous (pullbackProj P f₁ ∘ (B.pullback hf₁).oneVal) :=
    (B.pullback hf₁).continuous.comp (B.pullback hf₁).continuous_oneVal
  have hO : IsOpen ((pullbackProj P f₁ ∘ (B.pullback hf₁).oneVal) ⁻¹' U) :=
    hs.isOpen.preimage hc
  refine B.isScSmoothOn_to_pullback_one hf₂ ?_ ?_
  · have h1 : (B.pullback hf₁).toMPolyfold1.IsScSmoothOn PZ₁
        (pullbackProj P f₁ ∘ (B.pullback hf₁).oneVal)
        ((pullbackProj P f₁ ∘ (B.pullback hf₁).oneVal) ⁻¹' U) :=
      ((B.isScSmoothMap_pullbackProj hf₁).comp (B.pullback hf₁).isScSmoothMap_oneVal).mono hO
        (subset_univ _)
    exact (MPolyfold.IsScSmoothOn.comp (f := pullbackProj P f₁ ∘ (B.pullback hf₁).oneVal) hs h1
      fun t ht => ht).congr fun _ _ => rfl
  · refine ((B.isScSmoothMap_one_pullbackProj' hf₁).mono hO (subset_univ _)).congr fun u _ => ?_
    apply B.oneVal_injective
    rfl

variable {B hf₁ hf₂}

/-- **The change of base of a pull-back over an sc-diffeomorphism is a local strong bundle
isomorphism**: for `f₂ ∘ θ = f₁`, `f₁ ∘ θ' = f₂` and `θ : U → U'` an sc-diffeomorphism with
inverse `θ'`, the map `(z, y) ↦ (θ z, y)` is an `MBLocIso` from `f₁*Y` to `f₂*Y`. -/
theorem t4zk_pb_locIso {θ : Z₁ → Z₂} {θ' : Z₂ → Z₁} {U : Set Z₁} {U' : Set Z₂}
    (hd : PZ₁.IsScDiffeoOn PZ₂ θ θ' U U') (hθ : ∀ z, f₂ (θ z) = f₁ z)
    (hθ' : ∀ z, f₁ (θ' z) = f₂ z) :
    MBLocIso (B.pullback hf₁) (B.pullback hf₂) θ (t4zkPb θ hθ) U U' := by
  refine ⟨fun _ _ => rfl, ⟨θ', hd⟩, ⟨t4zkPb θ' hθ', ?_⟩, ?_⟩
  · exact
      { isScSmoothOn := t4zkPb_smooth B hf₁ hf₂ hθ hd.isScSmoothOn
        isScSmoothOn_inv := t4zkPb_smooth B hf₂ hf₁ hθ' hd.isScSmoothOn_inv
        mapsTo := fun _ ht => hd.mapsTo ht
        mapsTo_inv := fun _ ht => hd.mapsTo_inv ht
        left_inv := fun t ht => Subtype.ext (Prod.ext (hd.left_inv _ ht) rfl)
        right_inv := fun t ht => Subtype.ext (Prod.ext (hd.right_inv _ ht) rfl) }
  · refine ⟨oneRestrict _ _ (t4zkPb θ hθ) (t4zkPb_mapsTo_one B hf₁ hf₂ θ hθ),
      oneRestrict _ _ (t4zkPb θ' hθ') (t4zkPb_mapsTo_one B hf₂ hf₁ θ' hθ'), fun _ _ => rfl, ?_⟩
    exact
      { isScSmoothOn := t4zkPb_smooth_one B hf₁ hf₂ hθ hd.isScSmoothOn
        isScSmoothOn_inv := t4zkPb_smooth_one B hf₂ hf₁ hθ' hd.isScSmoothOn_inv
        mapsTo := fun _ ht => hd.mapsTo ht
        mapsTo_inv := fun _ ht => hd.mapsTo_inv ht
        left_inv := fun u hu => (B.pullback hf₁).oneVal_injective
          (Subtype.ext (Prod.ext (hd.left_inv _ hu) rfl))
        right_inv := fun u hu => (B.pullback hf₂).oneVal_injective
          (Subtype.ext (Prod.ext (hd.right_inv _ hu) rfl)) }

end Pb

end GWMemoir
