import Polyfold.Chapter18.FredholmSectionFunctors
import Polyfold.Chapter15.ProductEp
import Polyfold.Chapter6.CubeReparam
import Polyfold.Chapter6.CubeSections
import Polyfold.Chapter3.ParamPerturbation

/-!
# Sc-Fredholm sections in families, I: the local statements

Memoir, Theorem 1.12 (the independence of the almost complex structure), with 2021 §3.1, §5.5, Corollary 15.3.10 (the
product `[0, 1] × X`).  The Cauchy–Riemann sections of a path of almost complex structures are glued to one section over
`[0, 1] × X`; that it is sc-Fredholm is checked near every point, through local strong bundle isomorphisms whose target
may depend on the point.

## Main results

* `IsTameFredholmAt B f x`: the tame sc-Fredholm property of `f` near one point `x`;
  `isScFredholmSectionTame_of_forall_at` (a section with the property at every point is a tame sc-Fredholm section),
  `isTameFredholmAt_of_tame` (the converse), `IsTameFredholmAt.of_localIso` (transport along a local strong bundle
  isomorphism), `IsTameFredholmAt.congr` (the property is local).
* `StrongBundle.LocalIso.prodParam`: the product of an sc-diffeomorphism of parameters and a local strong bundle
  isomorphism, between the pull-backs along the projections `Λ × X → X` and `Λ' × X' → X'`.
* `isScDiffeoOn_cubeInterior`: the interior of `[0, 1]ⁿ` is an open subset of `ℝⁿ`.
-/

open Set Filter Topology Function Polyfold Polyfold.StrongBundle

noncomputable section

namespace GWMemoir.General

/-! ### The property at one point -/

section Local

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})]
  {X' : Type*} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] {PX' : MPolyfold X'}
  {Y' : Type*} [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y'] {P' : Y' → X'}
  [∀ x, AddCommGroup (P' ⁻¹' {x})] [∀ x, Module ℝ (P' ⁻¹' {x})]

/-- **The tame sc-Fredholm property near a point**: near `x` the map `f` is sc-smooth, it is regularizing at `x`, and, if `x` is
smooth, `f` is a tame sc-Fredholm germ at `x` (2021 Definitions 3.1.16, 3.1.18, 3.6.5, read at one point). -/
structure IsTameFredholmAt (B : StrongBundle PX P) (f : X → Y) (x : X) : Prop where
  smooth : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ PX.IsScSmoothOn B.toMPolyfold0 f U
  regularizing : ∀ m, x ∈ PX.levelSet m → f x ∈ B.doubleLevel m (m + 1) → x ∈ PX.levelSet (m + 1)
  germ : x ∈ PX.smoothSet → B.IsScFredholmGermTame f x

/-- A section is a tame sc-Fredholm section as soon as it is one near every point. -/
theorem isScFredholmSectionTame_of_forall_at {B : StrongBundle PX P} {f : X → Y} (hs : IsSection P f)
    (h : ∀ x, IsTameFredholmAt B f x) : B.IsScFredholmSectionTame f where
  isScSmooth := ⟨hs, MPolyfold.IsScSmoothOn.of_locally isOpen_univ fun x _ => by
    obtain ⟨U, hU, hx, hf⟩ := (h x).smooth
    exact ⟨U, hU, hx, subset_univ _, hf⟩⟩
  regularizing m x := (h x).regularizing m
  germ x hx := ((h x).germ hx).isScFredholmGerm
  germTame x hx := (h x).germ hx

/-- A tame sc-Fredholm section is one near every point. -/
theorem isTameFredholmAt_of_tame {B : StrongBundle PX P} {f : X → Y} (h : B.IsScFredholmSectionTame f)
    (x : X) : IsTameFredholmAt B f x where
  smooth := ⟨univ, isOpen_univ, mem_univ x, h.isScSmooth.2⟩
  regularizing m := h.regularizing m x
  germ := h.germTame x

/-- **The tame sc-Fredholm property is transported by a local strong bundle isomorphism**: if `f = Ψ ∘ f' ∘ ϕ` on `U` and `f'`
is a tame sc-Fredholm section near `ϕ(x)`, then `f` is one near `x`. -/
theorem IsTameFredholmAt.of_localIso {B : StrongBundle PX P} {B' : StrongBundle PX' P'} {U : Set X}
    {U' : Set X'} (L : LocalIso B B' U U') {f : X → Y} {f' : X' → Y'} (hf : EqOn f (L.Ψ ∘ f' ∘ L.ϕ) U)
    (hs : IsSection P f) (hs' : IsSection P' f') {x : X} (hx : x ∈ U)
    (h : IsTameFredholmAt B' f' (L.ϕ x)) : IsTameFredholmAt B f x where
  smooth := by
    obtain ⟨W, hW, hxW, hsm⟩ := h.smooth
    have hO : IsOpen (U ∩ L.ϕ ⁻¹' (W ∩ U')) :=
      L.base.isScSmoothOn.continuousOn.isOpen_inter_preimage L.isOpen_U (hW.inter L.isOpen_U')
    refine ⟨_, hO, ⟨hx, hxW, L.base.mapsTo hx⟩, MPolyfold.IsScSmoothOn.congr ?_
      (fun y hy => (hf hy.1).symm)⟩
    have h1 : PX'.IsScSmoothOn B'.toMPolyfold0 f' (W ∩ U') :=
      hsm.mono (hW.inter L.isOpen_U') inter_subset_left
    have h2 := h1.comp (L.base.isScSmoothOn.mono hO inter_subset_left) fun y hy => hy.2
    exact L.zero.isScSmoothOn_inv.comp h2 fun y hy => by
      show P' (f' (L.ϕ y)) ∈ U'
      rw [hs']; exact hy.2.2
  regularizing m hxm hfx := L.regularizing_at hf hs hs' hx m (h.regularizing m) hxm hfx
  germ hxs := L.isScFredholmGermTame hf hs' hx (h.germ ((L.mem_smoothSet_iff hx).1 hxs))

/-- The property only depends on the section near the point. -/
theorem IsTameFredholmAt.congr {B : StrongBundle PX P} {f f' : X → Y} {U : Set X} (hU : IsOpen U)
    (hf : EqOn f f' U) (hs : IsSection P f) (hs' : IsSection P f') {x : X} (hx : x ∈ U)
    (h : IsTameFredholmAt B f' x) : IsTameFredholmAt B f x := by
  exact h.of_localIso (isStrongBundleIsoOn_id (B := B) hU).toLocalIso (hf.trans fun y hy => by
    have := (isStrongBundleIsoOn_id (B := B) hU).toLocalIso.zero.left_inv (f' y)
      (show P (f' y) ∈ U by rw [hs']; exact hy)
    exact this.symm) hs hs' hx

end Local

/-! ### Parameters -/

section Param

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})]
  {X' : Type*} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] {PX' : MPolyfold X'}
  {Y' : Type*} [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y'] {P' : Y' → X'}
  [∀ x, AddCommGroup (P' ⁻¹' {x})] [∀ x, Module ℝ (P' ⁻¹' {x})]
  {Λ : Type*} [TopologicalSpace Λ] [T2Space Λ] [ParacompactSpace Λ] {PΛ : MPolyfold Λ}
  {Λ' : Type*} [TopologicalSpace Λ'] [T2Space Λ'] [ParacompactSpace Λ'] {PΛ' : MPolyfold Λ'}
  [ParacompactSpace (Λ × X)] [ParacompactSpace (Λ' × X')]
  {B : StrongBundle PX P} {B' : StrongBundle PX' P'}
  [ParacompactSpace (pullbackSpace P (Prod.snd : Λ × X → X))]
  [ParacompactSpace (pullbackSpace P' (Prod.snd : Λ' × X' → X'))]

omit [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [TopologicalSpace Y] [T2Space Y]
  [ParacompactSpace Y] [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] [TopologicalSpace Λ]
  [T2Space Λ] [ParacompactSpace Λ] [ParacompactSpace (Λ × X)]
  [ParacompactSpace (pullbackSpace P (Prod.snd : Λ × X → X))] in
/-- The vector of a point of the pull-back over `Λ × U` lies over `U`. -/
lemma pullbackSnd_mem {U : Set X} (w : pullbackSpace P (Prod.snd : Λ × X → X)) (h : w.1.1.2 ∈ U) :
    P w.1.2 ∈ U := by
  have h1 : P w.1.2 = w.1.1.2 := w.2
  rw [h1]; exact h

/-- The total map `((λ, x), y) ↦ ((ϕ₀ λ, P'(Φ y)), Φ y)` between the pull-backs along the projections. -/
def paramTotal (P : Y → X) (P' : Y' → X') (ϕ₀ : Λ → Λ') (Φ : Y → Y') :
    pullbackSpace P (Prod.snd : Λ × X → X) → pullbackSpace P' (Prod.snd : Λ' × X' → X') :=
  fun w => ⟨((ϕ₀ w.1.1.1, P' (Φ w.1.2)), Φ w.1.2), rfl⟩

variable (B B' PΛ PΛ') in
/-- The total map on the levels `[1]`. -/
def paramTotalOne (ϕ₀ : Λ → Λ') (Φ₁ : B.One → B'.One) :
    (B.pullback (MPolyfold.isScSmoothMap_snd PΛ PX)).One →
      (B'.pullback (MPolyfold.isScSmoothMap_snd PΛ' PX')).One := fun w =>
  let v := B'.oneVal (Φ₁ (B.pullbackProj'One (MPolyfold.isScSmoothMap_snd PΛ PX) w))
  (B'.pullback (MPolyfold.isScSmoothMap_snd PΛ' PX')).oneMk
    ⟨((ϕ₀ ((B.pullback (MPolyfold.isScSmoothMap_snd PΛ PX)).oneVal w).1.1.1, P' v), v), rfl⟩
    ((B'.mem_oneSet_pullback_iff _ _).2 (B'.oneVal_mem _))

lemma paramTotal_smooth {ϕ₀ : Λ → Λ'} {g₀ : Λ' → Λ} {V : Set Λ} {V' : Set Λ'} {U : Set X} {U' : Set X'}
    (h₀ : PΛ.IsScDiffeoOn PΛ' ϕ₀ g₀ V V') (L : LocalIso B B' U U') :
    (B.pullback (MPolyfold.isScSmoothMap_snd PΛ PX)).toMPolyfold0.IsScSmoothOn
      (B'.pullback (MPolyfold.isScSmoothMap_snd PΛ' PX')).toMPolyfold0 (paramTotal P P' ϕ₀ L.Φ)
      (pullbackProj P Prod.snd ⁻¹' (V ×ˢ U)) := by
  have hO : IsOpen (pullbackProj P (Prod.snd : Λ × X → X) ⁻¹' (V ×ˢ U)) :=
    (h₀.isScSmoothOn.isOpen.prod L.isOpen_U).preimage (continuous_pullbackProj _ _)
  have h1 := (h₀.isScSmoothOn.prodMap L.base.isScSmoothOn).comp
    ((B.isScSmoothMap_pullbackProj (MPolyfold.isScSmoothMap_snd PΛ PX)).mono hO (subset_univ _))
    fun w hw => hw
  have h2 := L.zero.isScSmoothOn.comp
    ((B.isScSmoothMap_pullbackProj' (MPolyfold.isScSmoothMap_snd PΛ PX)).mono hO (subset_univ _))
    fun w (hw : w.1.1 ∈ V ×ˢ U) => show P w.1.2 ∈ U from w.2 ▸ hw.2
  refine B'.isScSmoothOn_to_pullback_of_eqOn _ h1 h2 fun w hw => ?_
  have h3 : P w.1.2 = w.1.1.2 := w.2
  refine Prod.ext (Prod.ext rfl ?_) rfl
  show P' (L.Φ w.1.2) = L.ϕ w.1.1.2
  rw [L.covers _ (h3 ▸ hw.2), h3]

lemma paramTotalOne_smooth {ϕ₀ : Λ → Λ'} {g₀ : Λ' → Λ} {V : Set Λ} {V' : Set Λ'} {U : Set X} {U' : Set X'}
    (h₀ : PΛ.IsScDiffeoOn PΛ' ϕ₀ g₀ V V') (L : LocalIso B B' U U') :
    (B.pullback (MPolyfold.isScSmoothMap_snd PΛ PX)).toMPolyfold1.IsScSmoothOn
      (B'.pullback (MPolyfold.isScSmoothMap_snd PΛ' PX')).toMPolyfold1 (paramTotalOne PΛ PΛ' B B' ϕ₀ L.Φ₁)
      ((pullbackProj P Prod.snd ∘ (B.pullback (MPolyfold.isScSmoothMap_snd PΛ PX)).oneVal) ⁻¹'
        (V ×ˢ U)) := by
  set BB := B.pullback (MPolyfold.isScSmoothMap_snd PΛ PX) with hBB
  have hc : Continuous (pullbackProj P (Prod.snd : Λ × X → X) ∘ BB.oneVal) :=
    (continuous_pullbackProj _ _).comp (continuousOn_univ.1 BB.isScSmoothMap_oneVal.continuousOn)
  have hO : IsOpen ((pullbackProj P (Prod.snd : Λ × X → X) ∘ BB.oneVal) ⁻¹' (V ×ˢ U)) :=
    (h₀.isScSmoothOn.isOpen.prod L.isOpen_U).preimage hc
  have hp : BB.toMPolyfold1.IsScSmoothMap (PΛ.prod PX) (pullbackProj P Prod.snd ∘ BB.oneVal) :=
    (B.isScSmoothMap_pullbackProj (MPolyfold.isScSmoothMap_snd PΛ PX)).comp BB.isScSmoothMap_oneVal
  have h1 := (h₀.isScSmoothOn.prodMap L.base.isScSmoothOn).comp (hp.mono hO (subset_univ _))
    fun w hw => hw
  have h2 := L.one.isScSmoothOn.comp
    ((B.isStrongBundleMap_pullbackProj' (MPolyfold.isScSmoothMap_snd PΛ PX)).isScSmoothMap_one.mono hO
      (subset_univ _)) fun w (hw : (BB.oneVal w).1.1 ∈ V ×ˢ U) =>
        show P (BB.oneVal w).1.2 ∈ U from (BB.oneVal w).2 ▸ hw.2
  refine B'.isScSmoothOn_to_pullback_one _ (h1.congr fun w hw => ?_) (h2.congr fun w hw => ?_)
  · have h3 : P (BB.oneVal w).1.2 = (BB.oneVal w).1.1.2 := (BB.oneVal w).2
    refine Prod.ext rfl ?_
    have h4 : P (B.oneVal (B.pullbackProj'One (MPolyfold.isScSmoothMap_snd PΛ PX) w)) ∈ U := by
      show P (BB.oneVal w).1.2 ∈ U
      rw [h3]; exact hw.2
    show L.ϕ (BB.oneVal w).1.1.2 = P' (B'.oneVal (L.Φ₁ (B.pullbackProj'One _ w)))
    rw [L.oneVal_Φ₁ _ h4, L.covers _ h4]
    exact congrArg L.ϕ h3.symm
  · exact B'.oneVal_injective rfl

/-- **The product of a parameter change and a local strong bundle isomorphism**, between the pull-backs along the projections
`Λ × X → X` and `Λ' × X' → X'`. -/
def _root_.Polyfold.StrongBundle.LocalIso.prodParam {ϕ₀ : Λ → Λ'} {g₀ : Λ' → Λ} {V : Set Λ} {V' : Set Λ'}
    {U : Set X} {U' : Set X'} (h₀ : PΛ.IsScDiffeoOn PΛ' ϕ₀ g₀ V V') (L : LocalIso B B' U U') :
    LocalIso (B.pullback (MPolyfold.isScSmoothMap_snd PΛ PX))
      (B'.pullback (MPolyfold.isScSmoothMap_snd PΛ' PX')) (V ×ˢ U) (V' ×ˢ U') where
  ϕ := Prod.map ϕ₀ L.ϕ
  g := Prod.map g₀ L.g
  Φ := paramTotal P P' ϕ₀ L.Φ
  Ψ := paramTotal P' P g₀ L.Ψ
  Φ₁ := paramTotalOne PΛ PΛ' B B' ϕ₀ L.Φ₁
  Ψ₁ := paramTotalOne PΛ' PΛ B' B g₀ L.Ψ₁
  base := h₀.prodMap L.base
  zero :=
    { isScSmoothOn := paramTotal_smooth h₀ L
      isScSmoothOn_inv := paramTotal_smooth h₀.symm L.symm
      mapsTo := fun w hw => ⟨h₀.mapsTo hw.1, L.zero.mapsTo (show P w.1.2 ∈ U from w.2 ▸ hw.2)⟩
      mapsTo_inv := fun w hw =>
        ⟨h₀.mapsTo_inv hw.1, L.zero.mapsTo_inv (show P' w.1.2 ∈ U' from w.2 ▸ hw.2)⟩
      left_inv := fun w hw => by
        have h := L.zero.left_inv w.1.2 (show P w.1.2 ∈ U from w.2 ▸ hw.2)
        exact Subtype.ext (Prod.ext (Prod.ext (h₀.left_inv _ hw.1) ((congrArg P h).trans w.2)) h)
      right_inv := fun w hw => by
        have h := L.zero.right_inv w.1.2 (show P' w.1.2 ∈ U' from w.2 ▸ hw.2)
        exact Subtype.ext (Prod.ext (Prod.ext (h₀.right_inv _ hw.1) ((congrArg P' h).trans w.2)) h) }
  one :=
    { isScSmoothOn := paramTotalOne_smooth h₀ L
      isScSmoothOn_inv := paramTotalOne_smooth h₀.symm L.symm
      mapsTo := fun w hw => ⟨h₀.mapsTo hw.1, L.one.mapsTo
        (pullbackSnd_mem ((B.pullback (MPolyfold.isScSmoothMap_snd PΛ PX)).oneVal w) hw.2)⟩
      mapsTo_inv := fun w hw => ⟨h₀.mapsTo_inv hw.1, L.one.mapsTo_inv
        (pullbackSnd_mem ((B'.pullback (MPolyfold.isScSmoothMap_snd PΛ' PX')).oneVal w) hw.2)⟩
      left_inv := fun w hw => by
        have hw2 := ((B.pullback (MPolyfold.isScSmoothMap_snd PΛ PX)).oneVal w).2
        have h := congrArg B.oneVal (L.one.left_inv
          (B.pullbackProj'One (MPolyfold.isScSmoothMap_snd PΛ PX) w) (pullbackSnd_mem _ hw.2))
        exact StrongBundle.oneVal_injective _ (Subtype.ext
          (Prod.ext (Prod.ext (h₀.left_inv _ hw.1) ((congrArg P h).trans hw2)) h))
      right_inv := fun w hw => by
        have hw2 := ((B'.pullback (MPolyfold.isScSmoothMap_snd PΛ' PX')).oneVal w).2
        have h := congrArg B'.oneVal (L.one.right_inv
          (B'.pullbackProj'One (MPolyfold.isScSmoothMap_snd PΛ' PX') w) (pullbackSnd_mem _ hw.2))
        exact StrongBundle.oneVal_injective _ (Subtype.ext
          (Prod.ext (Prod.ext (h₀.right_inv _ hw.1) ((congrArg P' h).trans hw2)) h)) }
  covers w hw := by
    have h3 : P w.1.2 = w.1.1.2 := w.2
    refine Prod.ext rfl ?_
    show P' (L.Φ w.1.2) = L.ϕ w.1.1.2
    rw [L.covers _ (h3 ▸ hw.2), h3]
  oneVal_Φ₁ w hw := by
    have hw2 : P _ = _ := ((B.pullback (MPolyfold.isScSmoothMap_snd PΛ PX)).oneVal w).2
    have h := L.oneVal_Φ₁ (B.pullbackProj'One (MPolyfold.isScSmoothMap_snd PΛ PX) w)
      (show P _ ∈ U from hw2 ▸ hw.2)
    exact Subtype.ext (Prod.ext (Prod.ext rfl (congrArg P' h)) h)
  fiber_linear z z' hz hz' := by
    subst hz'
    have h := L.fiber_linear z.2 (L.ϕ z.2) hz.2 rfl
    constructor
    · intro a b
      apply (pullbackFiberEquiv P' (Prod.snd : Λ' × X' → X') _).injective
      rw [pullbackFiberEquiv_add]
      have h1 := h.map_add (pullbackFiberEquiv P (Prod.snd : Λ × X → X) z a)
        (pullbackFiberEquiv P (Prod.snd : Λ × X → X) z b)
      rw [← pullbackFiberEquiv_add] at h1
      exact h1
    · intro c a
      apply (pullbackFiberEquiv P' (Prod.snd : Λ' × X' → X') _).injective
      rw [pullbackFiberEquiv_smul]
      have h1 := h.map_smul c (pullbackFiberEquiv P (Prod.snd : Λ × X → X) z a)
      rw [← pullbackFiberEquiv_smul] at h1
      exact h1

end Param

/-! ### The interior of the cube -/

/-- The projection `ℝ → [0, 1]`, on coordinates. -/
def cubeProjIcc (n : ℕ) (r : Fin n → ℝ) : Fin n → unitInterval :=
  fun i => projIcc (0 : ℝ) 1 zero_le_one (r i)

open UnitCube in
/-- **The interior of the cube is an open subset of `ℝⁿ`**: the inclusion `[0, 1]ⁿ → ℝⁿ` is an sc-diffeomorphism from
`{0 < q < 1}` onto `(0, 1)ⁿ`. -/
theorem isScDiffeoOn_cubeInterior (n : ℕ) :
    (cubePolyfold n).IsScDiffeoOn (rnPolyfold n) (fun q i => (q i : ℝ)) (cubeProjIcc n)
      {q | ∀ i, 0 < (q i : ℝ) ∧ (q i : ℝ) < 1} {r | ∀ i, 0 < r i ∧ r i < 1} := by
  have hO : IsOpen {r : Fin n → ℝ | ∀ i, 0 < r i ∧ r i < 1} := by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => (isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_lt (continuous_apply i) continuous_const)
  have hval : Continuous fun (q : Fin n → unitInterval) i => (q i : ℝ) :=
    continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  have hc : Continuous (cubeProjIcc n) :=
    continuous_pi fun i => continuous_projIcc.comp (continuous_apply i)
  have hv : ∀ r : Fin n → ℝ, (∀ i, 0 < r i ∧ r i < 1) → ∀ i, (cubeProjIcc n r i : ℝ) = r i :=
    fun r hr i => by
      show ((projIcc (0 : ℝ) 1 zero_le_one (r i) : unitInterval) : ℝ) = r i
      rw [projIcc_of_mem _ ⟨(hr i).1.le, (hr i).2.le⟩]
  refine ⟨isScSmoothMap_val.mono (hO.preimage hval) (subset_univ _), ?_, fun q hq => hq,
    fun r hr i => by rw [hv r hr i]; exact hr i, fun q _ => funext fun i => projIcc_val _ _,
    fun r hr => funext (hv r hr)⟩
  refine MPolyfold.IsScSmoothOn.of_exists_charts hO hc.continuousOn fun x hx => ?_
  refine ⟨rnChart n 0, chart (fun _ => true), {r | ∀ i, 0 < r i ∧ r i < 1}, isChart_rnChart 0,
    isChart_chart _, hO, hx, fun r hr => ⟨hr, mem_univ _⟩, fun r hr i => ?_, ?_⟩
  · show fl true (cubeProjIcc n r i : ℝ) < 1
    rw [hv r hr i]; exact (hr i).2
  · refine (isScSmoothRetractMap_const_of_contDiff_of_mapsTo (V := Fin n → ℝ) (V' := Fin n → ℝ)
      (g := fun r => r + 0) ((rnChart n 0).isScRetract_image (subset_univ _) hO)
      (contDiff_id.add contDiff_const) ?_).congr ?_
    · rintro _ ⟨r, hr, rfl⟩
      refine mem_modelO.2 fun i => ?_
      show 0 ≤ (r - 0 + 0) i ∧ (r - 0 + 0) i < 1
      rw [sub_add_cancel]; exact ⟨(hr i).1.le, (hr i).2⟩
    · rintro _ ⟨r, hr, rfl⟩
      funext i
      show (r - 0 + 0) i = (cubeProjIcc n (r - 0 + 0) i : ℝ)
      rw [sub_add_cancel, hv r hr i]

end GWMemoir.General
