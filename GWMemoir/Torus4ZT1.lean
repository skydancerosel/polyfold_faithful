import GWMemoir.Torus4ZB1

/-!
# Local strong bundle isomorphisms and the bundle transitions from local data

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (pp. 91–98, the lifted
families and Proposition 3.39), read through the 2021 book, Definitions 8.10 and 17.7.1–17.7.4,
for the multi-chart construction of `GWMemoir.Torus4ZB1`.

`MBTrans` asks that on every transition M-polyfold `M(Ψ_i, Ψ_j)` the map
`(a, k) ↦ T_{ij}(s a, t a)(k)` be a strong bundle map covering `t` and a local strong bundle
isomorphism.  In the examples the transitions are given near each point of `O_i` by a chart map
`θ` and a bundle map `Θ` over an open set only (the chart map of a nodal chart into the smooth
chart lives over `a ≠ 0`).  This file reduces `MBTrans` to such local data.

* `MBLocIso B B' f Φ U U'`: `f : U → U'` is an sc-diffeomorphism, `Φ` covers `f` over `U` and is
  an sc-diffeomorphism `P⁻¹(U) → P'⁻¹(U')` on `[0]` and on `[1]`; no global map is asked for.
  It is stable under composition (`MBLocIso.comp`), restriction (`MBLocIso.restrict`), change
  off `U` (`MBLocIso.congr`), and passing to explicit inverses (`MBLocIso.symm_of`); a local
  strong bundle isomorphism is one (`MBLocIso.of_isoOn`), and an `MBLocIso` of a strong bundle
  map is a local strong bundle isomorphism (`MBLocIso.toIsoOn`).
* `isStrongBundleMap_of_local`: a map covering `f`, linear on the fibres, sc-smooth on `[0]` and
  `[1]` over a neighbourhood of each point of the base, is a strong bundle map.
* **`mb_trans_of_local`**: `MBTrans` from local data `(V, θ, Θ)` at every transition.
* `mbCocycleOfCoords`: the cocycle `T_{ij}(x, y) = r_j(y) ∘ e_i(x)` from linear maps
  `e_i(x) : L_i(x) → W` with left inverses `r_i(x)` and `e_j r_j e_i = e_i` on isomorphic objects;
  `mbCocycleOfCoords_sec`: it carries `g_i` to `g_j` when `e_i(x) g_i(x) = e_j(y) g_j(y)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.StrongBundle

/-! ## 1. Local strong bundle isomorphisms -/

section Loc

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})]
  {X' : Type*} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] {PX' : MPolyfold X'}
  {Y' : Type*} [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y'] {P' : Y' → X'}
  [∀ x, AddCommGroup (P' ⁻¹' {x})] [∀ x, Module ℝ (P' ⁻¹' {x})]
  {X'' : Type*} [TopologicalSpace X''] [T2Space X''] [ParacompactSpace X''] {PX'' : MPolyfold X''}
  {Y'' : Type*} [TopologicalSpace Y''] [T2Space Y''] [ParacompactSpace Y''] {P'' : Y'' → X''}
  [∀ x, AddCommGroup (P'' ⁻¹' {x})] [∀ x, Module ℝ (P'' ⁻¹' {x})]
  {B : StrongBundle PX P} {B' : StrongBundle PX' P'} {B'' : StrongBundle PX'' P''}

/-- **A local strong bundle isomorphism over `U`** (Definition 8.10 of the book, read over an open
set): `f : U → U'` is an sc-diffeomorphism, `Φ` covers `f` over `U` and is an sc-diffeomorphism
`P⁻¹(U) → P'⁻¹(U')` on `[0]` and, through a map `Φ₁` of the `[1]`-parts with
`Φ₁ = Φ` over `U`, on `[1]`.  Nothing is asked of `Φ` off `P⁻¹(U)`. -/
structure MBLocIso (B : StrongBundle PX P) (B' : StrongBundle PX' P') (f : X → X') (Φ : Y → Y')
    (U : Set X) (U' : Set X') : Prop where
  covers : ∀ y, P y ∈ U → P' (Φ y) = f (P y)
  base : ∃ g : X' → X, PX.IsScDiffeoOn PX' f g U U'
  zero : ∃ Ψ : Y' → Y, B.toMPolyfold0.IsScDiffeoOn B'.toMPolyfold0 Φ Ψ (P ⁻¹' U) (P' ⁻¹' U')
  one : ∃ (Φ₁ : B.One → B'.One) (Ψ₁ : B'.One → B.One),
    (∀ u, P (B.oneVal u) ∈ U → B'.oneVal (Φ₁ u) = Φ (B.oneVal u)) ∧
      B.toMPolyfold1.IsScDiffeoOn B'.toMPolyfold1 Φ₁ Ψ₁ ((P ∘ B.oneVal) ⁻¹' U)
        ((P' ∘ B'.oneVal) ⁻¹' U')

namespace MBLocIso

variable {f : X → X'} {Φ : Y → Y'} {U : Set X} {U' : Set X'}

theorem isOpen (h : MBLocIso B B' f Φ U U') : IsOpen U :=
  let ⟨_, hg⟩ := h.base; hg.isOpen_source

theorem isOpen' (h : MBLocIso B B' f Φ U U') : IsOpen U' :=
  let ⟨_, hg⟩ := h.base; hg.isOpen_target

theorem mapsTo (h : MBLocIso B B' f Φ U U') : MapsTo f U U' :=
  let ⟨_, hg⟩ := h.base; hg.mapsTo

/-- `Φ` maps `P⁻¹(U)` into `P'⁻¹(U')`. -/
theorem mapsTo_zero (h : MBLocIso B B' f Φ U U') : MapsTo Φ (P ⁻¹' U) (P' ⁻¹' U') :=
  let ⟨_, hΨ⟩ := h.zero; hΨ.mapsTo

/-- A local strong bundle isomorphism of a strong bundle map is one in this sense. -/
theorem of_isoOn {h : B.IsStrongBundleMap B' f Φ} (hi : B.IsStrongBundleIsoOn B' h U U') :
    MBLocIso B B' f Φ U U' := by
  obtain ⟨Ψ₁, hΨ₁⟩ := hi.isScDiffeoOn_one
  exact ⟨fun y _ => h.covers y, hi.isScDiffeoOn_base, hi.isScDiffeoOn_zero,
    ⟨_, Ψ₁, fun u _ => oneVal_oneRestrict B B' Φ h.mapsTo_oneSet u, hΨ₁⟩⟩

/-- **An `MBLocIso` of a strong bundle map is a local strong bundle isomorphism.** -/
theorem toIsoOn (hl : MBLocIso B B' f Φ U U') (h : B.IsStrongBundleMap B' f Φ) :
    B.IsStrongBundleIsoOn B' h U U' := by
  obtain ⟨Φ₁, Ψ₁, hΦ₁, hd⟩ := hl.one
  refine ⟨hl.base, hl.zero, ⟨Ψ₁, hd.congr fun u hu => B'.oneVal_injective ?_⟩⟩
  rw [oneVal_oneRestrict]
  exact hΦ₁ u hu

/-- **Composition** of local strong bundle isomorphisms `Y|U → Y'|U' → Y''|U''`. -/
theorem comp {f' : X' → X''} {Φ' : Y' → Y''} {U'' : Set X''}
    (h' : MBLocIso B' B'' f' Φ' U' U'') (h : MBLocIso B B' f Φ U U') :
    MBLocIso B B'' (f' ∘ f) (Φ' ∘ Φ) U U'' := by
  obtain ⟨g, hg⟩ := h.base
  obtain ⟨g', hg'⟩ := h'.base
  obtain ⟨Ψ, hΨ⟩ := h.zero
  obtain ⟨Ψ', hΨ'⟩ := h'.zero
  obtain ⟨Φ₁, Ψ₁, hΦ₁, hd⟩ := h.one
  obtain ⟨Φ₁', Ψ₁', hΦ₁', hd'⟩ := h'.one
  refine ⟨fun y hy => ?_, ⟨_, hg'.comp hg⟩, ⟨_, hΨ'.comp hΨ⟩,
    ⟨Φ₁' ∘ Φ₁, Ψ₁ ∘ Ψ₁', fun u hu => ?_, hd'.comp hd⟩⟩
  · have h1 : P' (Φ y) ∈ U' := hΨ.mapsTo hy
    change P'' (Φ' (Φ y)) = f' (f (P y))
    rw [h'.covers _ h1, h.covers y hy]
  · have h1 : P' (B'.oneVal (Φ₁ u)) ∈ U' := hd.mapsTo hu
    change B''.oneVal (Φ₁' (Φ₁ u)) = Φ' (Φ (B.oneVal u))
    rw [hΦ₁' _ h1, hΦ₁ u hu]

/-- **Change off `U`**: the map and its base map may be changed off `P⁻¹(U)` and `U`. -/
theorem congr {f₁ : X → X'} {Φ₁ : Y → Y'} (h : MBLocIso B B' f Φ U U') (hf : EqOn f f₁ U)
    (hΦ : EqOn Φ Φ₁ (P ⁻¹' U)) : MBLocIso B B' f₁ Φ₁ U U' := by
  obtain ⟨g, hg⟩ := h.base
  obtain ⟨Ψ, hΨ⟩ := h.zero
  obtain ⟨Φ₂, Ψ₂, hΦ₂, hd⟩ := h.one
  refine ⟨fun y hy => ?_, ⟨g, hg.congr hf⟩, ⟨Ψ, hΨ.congr hΦ⟩, ⟨Φ₂, Ψ₂, fun u hu => ?_, hd⟩⟩
  · rw [← hΦ hy, ← hf hy]; exact h.covers y hy
  · rw [hΦ₂ u hu]; exact hΦ hu

/-- `P (Ψ y') = g (P' y')` over `U'`, for the inverses `g`, `Ψ` of an `MBLocIso`. -/
theorem P_inv (h : MBLocIso B B' f Φ U U') {g : X' → X} (hg : PX.IsScDiffeoOn PX' f g U U')
    {Ψ : Y' → Y} (hΨ : B.toMPolyfold0.IsScDiffeoOn B'.toMPolyfold0 Φ Ψ (P ⁻¹' U) (P' ⁻¹' U'))
    {y' : Y'} (hy' : P' y' ∈ U') : P (Ψ y') = g (P' y') := by
  have h1 : P (Ψ y') ∈ U := hΨ.mapsTo_inv hy'
  have h2 := hΨ.right_inv y' hy'
  rw [← h2, h.covers _ h1, hg.left_inv _ h1, h2]

theorem P_inv_one (h : MBLocIso B B' f Φ U U') {g : X' → X} (hg : PX.IsScDiffeoOn PX' f g U U')
    {Φ₁ : B.One → B'.One} {Ψ₁ : B'.One → B.One}
    (hΦ₁ : ∀ u, P (B.oneVal u) ∈ U → B'.oneVal (Φ₁ u) = Φ (B.oneVal u))
    (hd : B.toMPolyfold1.IsScDiffeoOn B'.toMPolyfold1 Φ₁ Ψ₁ ((P ∘ B.oneVal) ⁻¹' U)
      ((P' ∘ B'.oneVal) ⁻¹' U')) {w : B'.One} (hw : P' (B'.oneVal w) ∈ U') :
    P (B.oneVal (Ψ₁ w)) = g (P' (B'.oneVal w)) := by
  have h1 : P (B.oneVal (Ψ₁ w)) ∈ U := hd.mapsTo_inv hw
  have h2 := congrArg B'.oneVal (hd.right_inv w hw)
  rw [hΦ₁ _ h1] at h2
  rw [← h2, h.covers _ h1, hg.left_inv _ h1]

/-- **Restriction** to an open `U₀ ⊆ U`: an `MBLocIso` over `U₀` onto `f(U₀)`. -/
theorem restrict (h : MBLocIso B B' f Φ U U') {U₀ : Set X} (hU₀ : IsOpen U₀) (hsub : U₀ ⊆ U) :
    MBLocIso B B' f Φ U₀ (f '' U₀) := by
  obtain ⟨g, hg⟩ := h.base
  obtain ⟨Ψ, hΨ⟩ := h.zero
  obtain ⟨Φ₁, Ψ₁, hΦ₁, hd⟩ := h.one
  have himg : f '' U₀ = U' ∩ g ⁻¹' U₀ := (hg.restrict hU₀ hsub).image_eq
  refine ⟨fun y hy => h.covers y (hsub hy), ⟨g, himg ▸ hg.restrict hU₀ hsub⟩, ⟨Ψ, ?_⟩,
    ⟨Φ₁, Ψ₁, fun u hu => hΦ₁ u (hsub hu), ?_⟩⟩
  · have e := hΨ.restrict (hU₀.preimage B.continuous) (preimage_mono hsub)
    have hset : P' ⁻¹' U' ∩ Ψ ⁻¹' (P ⁻¹' U₀) = P' ⁻¹' (f '' U₀) := by
      rw [himg]
      ext w'
      simp only [mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by rw [← h.P_inv hg hΨ h1]; exact h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by rw [h.P_inv hg hΨ h1]; exact h2⟩
    rwa [hset] at e
  · have hc : Continuous (P ∘ B.oneVal) := B.continuous.comp B.continuous_oneVal
    have e := hd.restrict (hU₀.preimage hc) (preimage_mono hsub)
    have hset : (P' ∘ B'.oneVal) ⁻¹' U' ∩ Ψ₁ ⁻¹' ((P ∘ B.oneVal) ⁻¹' U₀) =
        (P' ∘ B'.oneVal) ⁻¹' (f '' U₀) := by
      rw [himg]
      ext w'
      simp only [mem_inter_iff, mem_preimage, Function.comp_apply]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by rw [← h.P_inv_one hg hΦ₁ hd h1]; exact h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by rw [h.P_inv_one hg hΦ₁ hd h1]; exact h2⟩
    rwa [hset] at e

/-- **Passing to explicit inverses**: if `f g' = id` on `U'` with `g'(U') ⊆ U`, and `Φ Θ = id` on
`P'⁻¹(U')` with `Θ(P'⁻¹ U') ⊆ P⁻¹(U)`, then `(g', Θ)` is an `MBLocIso` over `U'` onto `U`. -/
theorem symm_of (h : MBLocIso B B' f Φ U U') {g' : X' → X} {Θ : Y' → Y}
    (hg'U : MapsTo g' U' U) (hfg' : ∀ x' ∈ U', f (g' x') = x')
    (hΘU : MapsTo Θ (P' ⁻¹' U') (P ⁻¹' U)) (hΦΘ : ∀ y', P' y' ∈ U' → Φ (Θ y') = y') :
    MBLocIso B' B g' Θ U' U := by
  obtain ⟨g, hg⟩ := h.base
  obtain ⟨Ψ, hΨ⟩ := h.zero
  obtain ⟨Φ₁, Ψ₁, hΦ₁, hd⟩ := h.one
  have hgg' : EqOn g g' U' := fun x' hx' => by
    rw [← hfg' x' hx', hg.left_inv _ (hg'U hx'), hfg' x' hx']
  have hΨΘ : EqOn Ψ Θ (P' ⁻¹' U') := fun y' hy' => by
    rw [← hΦΘ y' hy', hΨ.left_inv _ (hΘU hy'), hΦΘ y' hy']
  refine ⟨fun y' hy' => ?_, ⟨f, hg.symm.congr hgg'⟩, ⟨Φ, hΨ.symm.congr hΨΘ⟩,
    ⟨Ψ₁, Φ₁, fun w hw => ?_, hd.symm⟩⟩
  · rw [← hΨΘ hy', ← hgg' hy']; exact h.P_inv hg hΨ hy'
  · have h1 : P (B.oneVal (Ψ₁ w)) ∈ U := hd.mapsTo_inv hw
    have h2 := congrArg B'.oneVal (hd.right_inv w hw)
    rw [hΦ₁ _ h1] at h2
    rw [← hΨΘ hw, ← h2, hΨ.left_inv _ h1]

end MBLocIso

/-- **Being a strong bundle map is local over the base**, with local data on open sets only: a
map `Φ` covering `f`, linear on the fibres, mapping `Y_{0,1}` into `Y'_{0,1}`, and sc-smooth on
`[0]` and `[1]` over an open neighbourhood of every point of the base, is a strong bundle map. -/
theorem isStrongBundleMap_of_local {f : X → X'} {Φ : Y → Y'}
    (hcov : ∀ y, P' (Φ y) = f (P y))
    (hlin : ∀ x, IsLinearMap ℝ (fiberRestrict P P' f Φ hcov x))
    (hmo : MapsTo Φ B.oneSet B'.oneSet)
    (hloc : ∀ x, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      B.toMPolyfold0.IsScSmoothOn B'.toMPolyfold0 Φ (P ⁻¹' V) ∧
      B.toMPolyfold1.IsScSmoothOn B'.toMPolyfold1 (oneRestrict B B' Φ hmo)
        ((P ∘ B.oneVal) ⁻¹' V)) :
    B.IsStrongBundleMap B' f Φ := by
  choose V hVo hxV h0 h1 using hloc
  refine ⟨hcov, hlin, ?_, hmo, ?_⟩
  · refine MPolyfold.IsScSmoothOn.of_locally isOpen_univ fun y _ =>
      ⟨P ⁻¹' V (P y), (hVo _).preimage B.continuous, hxV (P y), subset_univ _, h0 _⟩
  · refine MPolyfold.IsScSmoothOn.of_locally isOpen_univ fun u _ => ?_
    have hU' : IsOpen ((P ∘ B.oneVal) ⁻¹' V (P (B.oneVal u))) :=
      (hVo _).preimage (B.continuous.comp B.continuous_oneVal)
    exact ⟨_, hU', hxV _, subset_univ _, h1 _⟩

end Loc

/-! ## 2. `MBTrans` from local data -/

section Trans

variable {C : GCT.{1}} {ι : Type} {Ψ : ι → C.LocalUniformizer}
  {F : ι → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  {D : ∀ i, GwIsoBunData (Ψ i).toUniformizer (F i)} (T : MBCocycle Ψ D)
  (S : C.PolyfoldConstruction) (hmemS : ∀ i, ∃ α, Ψ i ∈ S.F α)

/-- **Local data for the transitions at `a ∈ M(Ψ_i, Ψ_j)`**: an open `V ∋ s(a)` in `O_i`, a
local strong bundle isomorphism `Θ : K_i|V → K_j|V'` covering `θ`, such that every transition
`b` with `s(b) ∈ V` has `t(b) = θ(s b)` and `Θ(k) = T_{ij}(s b, t b)(k)` over `s(b)`. -/
def MBLocalData (i j : ι) (a : S.Tr (mbU S hmemS i) (mbU S hmemS j)) : Prop :=
  ∃ (V : Set (Ψ i).O) (V' : Set (Ψ j).O) (θ : (Ψ i).O → (Ψ j).O) (Θ : (D i).K → (D j).K),
    IsOpen V ∧ a.src ∈ V ∧ MBLocIso (D i).B (D j).B θ Θ V V' ∧
    ∀ b : S.Tr (mbU S hmemS i) (mbU S hmemS j), b.src ∈ V → b.tgt = θ b.src ∧
      ∀ (k : (D i).K) (hk : (D i).p k = b.src),
        Θ k = (D j).lift b.tgt (T.T i j b.src b.tgt ((D i).fiber _ ⟨k, hk⟩))

variable {T S hmemS}

theorem mbTau_eq_of_local {i j : ι} {V : Set (Ψ i).O} {θ : (Ψ i).O → (Ψ j).O}
    {Θ : (D i).K → (D j).K}
    (hΘ : ∀ b : S.Tr (mbU S hmemS i) (mbU S hmemS j), b.src ∈ V → b.tgt = θ b.src ∧
      ∀ (k : (D i).K) (hk : (D i).p k = b.src),
        Θ k = (D j).lift b.tgt (T.T i j b.src b.tgt ((D i).fiber _ ⟨k, hk⟩)))
    (z : MBPB S hmemS (D := D) i j) (hz : z.1.1.src ∈ V) :
    mbTau T S hmemS i j z = Θ z.1.2 :=
  ((hΘ z.1.1 hz).2 z.1.2 z.2).symm

theorem mbTau_covers (i j : ι) (z : MBPB S hmemS (D := D) i j) :
    (D j).p (mbTau T S hmemS i j z) = (fun a : S.Tr (mbU S hmemS i) (mbU S hmemS j) => a.tgt)
      (pullbackProj (D i).p (fun a : S.Tr (mbU S hmemS i) (mbU S hmemS j) => a.src) z) :=
  (D j).p_lift _ _

theorem mbTau_isLinear (i j : ι) (x : S.Tr (mbU S hmemS i) (mbU S hmemS j)) :
    IsLinearMap ℝ (fiberRestrict (pullbackProj (D i).p
      (fun a : S.Tr (mbU S hmemS i) (mbU S hmemS j) => a.src)) (D j).p
      (fun a : S.Tr (mbU S hmemS i) (mbU S hmemS j) => a.tgt) (mbTau T S hmemS i j)
      (mbTau_covers i j) x) := by
  have hpp := (D i).B.isStrongBundleMap_pullbackProj'
    (S.isLocalScDiffeo_trSrc (mbU S hmemS i) (mbU S hmemS j)).isScSmoothMap
  let L : _ →ₗ[ℝ] (D j).p ⁻¹' {x.tgt} :=
    (((D j).fiber x.tgt).symm.toLinearEquiv.toLinearMap.comp
      ((T.T i j x.src x.tgt).toLinearMap.comp
        ((D i).fiber x.src).toLinearEquiv.toLinearMap)).comp (hpp.fiberLinearMap x)
  refine isLinearMap_fiber_of_eq rfl _ L (fun v => ?_) L.isLinear
  obtain ⟨z, hz⟩ := v
  change _ = x at hz
  subst hz
  rfl

theorem mbTau_mapsTo_one (hloc : ∀ i j a, MBLocalData T S hmemS i j a) (i j : ι) :
    MapsTo (mbTau T S hmemS i j)
      ((D i).B.pullback (S.isLocalScDiffeo_trSrc (mbU S hmemS i)
        (mbU S hmemS j)).isScSmoothMap).oneSet (D j).B.oneSet := by
  have hpp := (D i).B.isStrongBundleMap_pullbackProj'
    (S.isLocalScDiffeo_trSrc (mbU S hmemS i) (mbU S hmemS j)).isScSmoothMap
  intro z hz
  obtain ⟨V, V', θ, Θ, hVo, haV, hl, hΘ⟩ := hloc i j z.1.1
  obtain ⟨Φ₁, Ψ₁, hΦ₁, -⟩ := hl.one
  rw [mbTau_eq_of_local hΘ z haV]
  have h1 := hpp.mapsTo_oneSet hz
  have hu : (D i).p ((D i).B.oneVal ((D i).B.oneMk _ h1)) ∈ V := by
    rw [StrongBundle.oneVal_oneMk]; change (D i).p z.1.2 ∈ V; rw [z.2]; exact haV
  have := hΦ₁ _ hu
  rw [StrongBundle.oneVal_oneMk] at this
  change Θ (pullbackProj' (D i).p (fun a : S.Tr (mbU S hmemS i) (mbU S hmemS j) => a.src) z) ∈ _
  rw [← this]
  exact (D j).B.oneVal_mem _

/-- **`MBTrans` from local data**: if every transition has local data `(V, θ, Θ)`, then every
`mbTau i j` is a strong bundle map covering `t` and a local strong bundle isomorphism. -/
theorem mb_trans_of_local (hloc : ∀ i j a, MBLocalData T S hmemS i j a) : MBTrans T S hmemS := by
  intro i j
  have hsd := S.isLocalScDiffeo_trSrc (mbU S hmemS i) (mbU S hmemS j)
  have hpp := (D i).B.isStrongBundleMap_pullbackProj' hsd.isScSmoothMap
  have hmo := mbTau_mapsTo_one hloc i j
  have h : ((D i).B.pullback hsd.isScSmoothMap).IsStrongBundleMap (D j).B
      (fun a : S.Tr (mbU S hmemS i) (mbU S hmemS j) => a.tgt) (mbTau T S hmemS i j) := by
    refine isStrongBundleMap_of_local (mbTau_covers i j) (mbTau_isLinear i j) hmo fun a => ?_
    obtain ⟨V, V', θ, Θ, hVo, haV, hl, hΘ⟩ := hloc i j a
    obtain ⟨Ψ0, hΨ0⟩ := hl.zero
    obtain ⟨Φ₁, Ψ₁, hΦ₁, hd⟩ := hl.one
    have hWo : IsOpen ((fun b : S.Tr (mbU S hmemS i) (mbU S hmemS j) => b.src) ⁻¹' V) :=
      hVo.preimage hsd.continuous
    refine ⟨_, hWo, haV, ?_, ?_⟩
    · have hpre := hWo.preimage ((D i).B.pullback hsd.isScSmoothMap).continuous
      refine (hΨ0.isScSmoothOn.comp (hpp.isScSmoothMap.mono hpre (subset_univ _))
        fun z hz => ?_).congr fun z hz => (mbTau_eq_of_local hΘ z hz).symm
      change (D i).p z.1.2 ∈ V
      rw [z.2]; exact hz
    · have hpre := hWo.preimage (((D i).B.pullback hsd.isScSmoothMap).continuous.comp
        ((D i).B.pullback hsd.isScSmoothMap).continuous_oneVal)
      refine (hd.isScSmoothOn.comp (hpp.isScSmoothMap_one.mono hpre (subset_univ _))
        fun u hu => ?_).congr fun u hu => ?_
      · change (D i).p ((D i).B.oneVal (oneRestrict _ _ _ hpp.mapsTo_oneSet u)) ∈ V
        rw [oneVal_oneRestrict]
        exact ((((D i).B.pullback hsd.isScSmoothMap).oneVal u).2).symm ▸ hu
      · apply (D j).B.oneVal_injective
        have hu' : (D i).p ((D i).B.oneVal (oneRestrict _ _ _ hpp.mapsTo_oneSet u)) ∈ V := by
          rw [oneVal_oneRestrict]
          exact ((((D i).B.pullback hsd.isScSmoothMap).oneVal u).2).symm ▸ hu
        rw [Function.comp_apply, hΦ₁ _ hu', oneVal_oneRestrict, oneVal_oneRestrict]
        exact (mbTau_eq_of_local hΘ _ hu).symm
  refine ⟨h, fun a => ?_⟩
  obtain ⟨V, V', θ, Θ, hVo, haV, hl, hΘ⟩ := hloc i j a
  obtain ⟨W, W', σ, haW, hd⟩ := hsd a
  have hW₀ : IsOpen (W ∩ (fun b : S.Tr (mbU S hmemS i) (mbU S hmemS j) => b.src) ⁻¹' V) :=
    hd.isOpen_source.inter (hVo.preimage hsd.continuous)
  have hd₀ := hd.restrict hW₀ inter_subset_left
  have hi₁ := MBLocIso.of_isoOn ((D i).B.isStrongBundleIsoOn_pullbackProj' hsd.isScSmoothMap hd₀ a)
  have hsub : W' ∩ σ ⁻¹' (W ∩ (fun b : S.Tr (mbU S hmemS i) (mbU S hmemS j) => b.src) ⁻¹' V) ⊆
      V := fun x hx => by
    have h2 := hx.2.2
    rw [mem_preimage, hd₀.right_inv x hx] at h2
    exact h2
  have hi := (hl.restrict hd₀.isOpen_target hsub).comp hi₁
  have hi' := hi.congr (f₁ := fun b : S.Tr (mbU S hmemS i) (mbU S hmemS j) => b.tgt)
    (Φ₁ := mbTau T S hmemS i j) (fun b hb => ((hΘ b hb.2).1).symm)
    fun z hz => (mbTau_eq_of_local hΘ z hz.2).symm
  exact ⟨W ∩ (fun b : S.Tr (mbU S hmemS i) (mbU S hmemS j) => b.src) ⁻¹' V, _, ⟨haW, haV⟩,
    hi'.toIsoOn h⟩

end Trans

/-! ## 3. The cocycle from coordinates -/

section Coords

variable {C : GCT.{1}} {ι : Type} {Ψ : ι → C.LocalUniformizer}
  {F : ι → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  {D : ∀ i, GwIsoBunData (Ψ i).toUniformizer (F i)}
  {W : Type 1} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (e : ∀ i (x : (Ψ i).O), (D i).rep.L x →L[ℝ] W) (r : ∀ i (x : (Ψ i).O), W →L[ℝ] (D i).rep.L x)
  (hre : ∀ i x v, r i x (e i x v) = v)
  (hproj : ∀ i x j y, MBRel Ψ i x j y → ∀ v, e j y (r j y (e i x v)) = e i x v)

/-- **The cocycle from coordinates**: `T_{ij}(x, y) = r_j(y) ∘ e_i(x)`, for linear maps
`e_i(x) : L_i(x) → W` with left inverses `r_i(x)` and `e_j(y) r_j(y) e_i(x) = e_i(x)` whenever
`Ψ_i(x) ≅ Ψ_j(y)`. -/
def mbCocycleOfCoords : MBCocycle Ψ D where
  T i j x y := (r j y).comp (e i x)
  T_self i x v := hre i x v
  T_comp i j k x y z hxy _ v := by
    change r k z (e j y (r j y (e i x v))) = r k z (e i x v)
    rw [hproj i x j y hxy v]

theorem mbCocycleOfCoords_T (i j : ι) (x : (Ψ i).O) (y : (Ψ j).O) (v : (D i).rep.L x) :
    (mbCocycleOfCoords e r hre hproj).T i j x y v = r j y (e i x v) := rfl

/-- The cocycle carries `g_i` to `g_j` when the coordinates of `g_i(x)` and `g_j(y)` agree. -/
theorem mbCocycleOfCoords_sec (g : ∀ i (x : (Ψ i).O), (D i).rep.L x) {i j : ι} {x : (Ψ i).O}
    {y : (Ψ j).O} (h : e i x (g i x) = e j y (g j y)) :
    (mbCocycleOfCoords e r hre hproj).T i j x y (g i x) = g j y := by
  rw [mbCocycleOfCoords_T, h, hre]

end Coords

end GWMemoir
