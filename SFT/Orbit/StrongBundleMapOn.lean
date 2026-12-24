import SFT.Orbit.Imprinting
import Polyfold.Chapter5.StrongBundleMap
import Polyfold.Chapter2.StrongBundleRestrict

/-!
Preparation for Fish–Hofer, *Polyfold and SFT Notes I* (arXiv 1806.07025), Definition 5.8 and Theorem 5.9.

# Strong bundle maps over open subsets of the base

The definition of an SB-imprinting uses strong bundle maps `P⁻¹(U) → Y'` over an open subset `U` of the base of
a strong bundle `P : Y → X` (HWZ, Definition 2.6.1 for local models).  The book library has the case `U = X`
(`Polyfold.StrongBundle.IsStrongBundleMap`).

* `SFT.IsStrongBundleMapOn B B' f Φ U`: `Φ` is linear from the fibre over `x ∈ U` to the fibre over `f(x)`, sc-smooth
  `Y[0] → Y'[0]` on `P⁻¹(U)`, and sc-smooth `Y[1] → Y'[1]` over `U`.
* `SFT.IsStrongRep c c' Φ t`: the representative of `Φ` in two strong bundle charts is sc-smooth on `[0]` and `[1]` over
  the open set `t`.  `SFT.IsStrongBundleMapOn.isStrongRep` and `SFT.isStrongBundleMapOn_of_rep`: being a strong
  bundle map can be read in charts.
* `mono`, `congr`, `comp`, `of_locally`, `isScSmoothOn_base` (the base map is sc-smooth) and
  `SFT.isStrongBundleMapOn_univ` (comparison with the notion of the library).
* `SFT.strongBundle_atlas_equiv`: two strong bundle structures on `Y` are equal if the identity is a strong bundle
  map in both directions.
-/

set_option autoImplicit false

open Set Filter Topology Function
open Polyfold Polyfold.MPolyfold Polyfold.StrongBundle

noncomputable section

namespace SFT

/-- `Polyfold.MPolyfold.IsScSmoothOn.of_exists_charts` without the continuity, which follows from the charts. -/
theorem isScSmoothOn_of_exists_charts {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    {PX : MPolyfold X} {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {PY : MPolyfold Y}
    {f : X → Y} {U : Set X} (hU : IsOpen U)
    (h : ∀ x ∈ U, ∃ (φ : MChart X) (ψ : MChart Y) (V : Set X), PX.IsChart φ ∧ PY.IsChart ψ ∧
      IsOpen V ∧ x ∈ V ∧ V ⊆ U ∩ φ.source ∧ MapsTo f V ψ.source ∧
      IsScSmoothRetractMap φ.model.E φ.model.C (φ '' V) ψ.model.E ψ.model.C ψ.model.O (ψ ∘ f ∘ φ.symm)) :
    PX.IsScSmoothOn PY f U := by
  refine IsScSmoothOn.of_exists_charts hU (fun x hx => ?_) h
  obtain ⟨φ, ψ, V, -, -, hV, hxV, hVU, hf, hs⟩ := h x hx
  have hVφ : V ⊆ φ.source := fun z hz => (hVU hz).2
  have h1 : ContinuousOn (ψ.symm ∘ (ψ ∘ f ∘ φ.symm) ∘ φ) V :=
    (ψ.continuousOn_invFun.comp (hs.continuousOn (φ.isScRetract_image hVφ hV)) hs.mapsTo).comp
      (φ.continuousOn_toFun.mono hVφ) fun z hz => mem_image_of_mem φ hz
  have h2 : ContinuousOn f V := h1.congr fun z hz => by
    simp only [Function.comp_apply, φ.symm_apply_apply (hVφ hz), ψ.symm_apply_apply (hf hz)]
  exact (h2.continuousAt (hV.mem_nhds hxV)).continuousWithinAt

section Defs

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})]
  {X' : Type*} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] {PX' : MPolyfold X'}
  {Y' : Type*} [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y'] {P' : Y' → X'}
  [∀ x, AddCommGroup (P' ⁻¹' {x})] [∀ x, Module ℝ (P' ⁻¹' {x})]
  {X'' : Type*} [TopologicalSpace X''] [T2Space X''] [ParacompactSpace X''] {PX'' : MPolyfold X''}
  {Y'' : Type*} [TopologicalSpace Y''] [T2Space Y''] [ParacompactSpace Y''] {P'' : Y'' → X''}
  [∀ x, AddCommGroup (P'' ⁻¹' {x})] [∀ x, Module ℝ (P'' ⁻¹' {x})]

/-- **A strong bundle map over the open set `U` of the base**, covering `f`: `Φ` maps the fibre over `x ∈ U` linearly
to the fibre over `f(x)`, `Φ : P⁻¹(U)[0] → Y'[0]` is sc-smooth, `Φ` maps `Y[1]` to `Y'[1]` over `U`, and
`Φ : P⁻¹(U)[1] → Y'[1]` is sc-smooth.  Only the values of `Φ` on `P⁻¹(U)` matter. -/
structure IsStrongBundleMapOn (B : StrongBundle PX P) (B' : StrongBundle PX' P') (f : X → X') (Φ : Y → Y')
    (U : Set X) : Prop where
  isOpen : IsOpen U
  fiber_linear : ∀ x ∈ U, ∃ L : P ⁻¹' {x} →ₗ[ℝ] P' ⁻¹' {f x}, ∀ v, (L v : Y') = Φ v
  isScSmoothOn : B.toMPolyfold0.IsScSmoothOn B'.toMPolyfold0 Φ (P ⁻¹' U)
  exists_one : ∃ Φ₁ : B.One → B'.One, (∀ y, P (B.oneVal y) ∈ U → B'.oneVal (Φ₁ y) = Φ (B.oneVal y)) ∧
    B.toMPolyfold1.IsScSmoothOn B'.toMPolyfold1 Φ₁ ((P ∘ B.oneVal) ⁻¹' U)

/-- The representative `c' ∘ Φ ∘ c⁻¹` of `Φ` in the strong bundle charts `c`, `c'` over the open set `t` is sc-smooth
on `[0]` and on `[1]`, and maps fibre components in `F₁` to fibre components in `F'₁`. -/
structure IsStrongRep (c : StrongBundleChart PX P) (c' : StrongBundleChart PX' P') (Φ : Y → Y')
    (t : Set X) : Prop where
  zero : IsScSmoothRetractMap (c.φ.model.E.prod c.F) (c.φ.model.C ×ˢ univ) (c.toPartialEquiv '' (P ⁻¹' t))
    (c'.φ.model.E.prod c'.F) (c'.φ.model.C ×ˢ univ) c'.K (c' ∘ Φ ∘ c.toPartialEquiv.symm)
  one : IsScSmoothRetractMap (c.φ.model.E.prod c.F.shift) (c.φ.model.C ×ˢ univ)
    (strongShiftOne (c.toPartialEquiv '' (P ⁻¹' t))) (c'.φ.model.E.prod c'.F.shift)
    (c'.φ.model.C ×ˢ univ) (strongShiftOne c'.K) (shiftFiber (c' ∘ Φ ∘ c.toPartialEquiv.symm))
  range : ∀ y, P y ∈ t → (c y).2 ∈ range (c.F.toBase 1) → (c' (Φ y)).2 ∈ range (c'.F.toBase 1)

variable {B : StrongBundle PX P} {B' : StrongBundle PX' P'} {B'' : StrongBundle PX'' P''}
  {f : X → X'} {Φ : Y → Y'} {U : Set X}

omit [T2Space Y] [ParacompactSpace Y] [T2Space Y'] [ParacompactSpace Y'] in
/-- The value of `shiftFiber (c' ∘ Φ ∘ c⁻¹)` at a point `p` with `(p₁, ι p₂) = c(y)`. -/
theorem shiftFiber_rep (c : StrongBundleChart PX P)
    (c' : StrongBundleChart PX' P') (Φ : Y → Y')
    {p : (c.φ.model.E.prod c.F.shift) 0} {y : Y} (hy : y ∈ c.toPartialEquiv.source)
    (hp : c y = (p.1, c.F.toBase 1 p.2)) :
    shiftFiber (c' ∘ Φ ∘ c.toPartialEquiv.symm) p =
      ((c' (Φ y)).1, Function.invFun (c'.F.toBase 1) (c' (Φ y)).2) := by
  change ((c' (Φ (c.toPartialEquiv.symm (p.1, c.F.toBase 1 p.2)))).1, Function.invFun (c'.F.toBase 1)
    (c' (Φ (c.toPartialEquiv.symm (p.1, c.F.toBase 1 p.2)))).2) = _
  rw [← hp, c.toPartialEquiv.left_inv hy]

/-- The part of `Y[1]` over `t` in the chart `Φ[1]`. -/
theorem oneChart_image {c : StrongBundleChart PX P} (hc : c ∈ B.atlas.charts) (y₀ : B.One) {t : Set X}
    (ht : t ⊆ c.φ.source) : oneChart hc y₀ '' ((P ∘ B.oneVal) ⁻¹' t) =
      strongShiftOne (c.toPartialEquiv '' (P ⁻¹' t)) := by
  ext p
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hys : B.oneVal y ∈ c.toPartialEquiv.source := c.mem_source_of_mem_base (ht hy)
    refine ⟨B.oneVal y, hy, ?_⟩
    exact (c.toBase_liftOne ((B.mem_oneSet_iff hc hys).1 (B.oneVal_mem y))).symm
  · rintro ⟨y, hy, hyp⟩
    have hys : y ∈ c.toPartialEquiv.source := c.mem_source_of_mem_base (ht hy)
    have hy1 : y ∈ B.oneSet := (B.mem_oneSet_iff hc hys).2 (by rw [hyp]; exact ⟨p.2, rfl⟩)
    refine ⟨B.oneMk y hy1, hy, ?_⟩
    change ((c y).1, Function.invFun (c.F.toBase 1) (c y).2) = p
    rw [hyp]
    exact Prod.ext rfl (c.F.toBase_injective 1 (Function.invFun_eq ⟨p.2, rfl⟩))

/-- `Φ` covers `f` over `U`. -/
theorem IsStrongBundleMapOn.covers (h : IsStrongBundleMapOn B B' f Φ U) {y : Y} (hy : P y ∈ U) :
    P' (Φ y) = f (P y) := by
  obtain ⟨L, hL⟩ := h.fiber_linear (P y) hy
  have h1 := hL ⟨y, rfl⟩
  have h2 : P' (L ⟨y, rfl⟩ : Y') = f (P y) := (L ⟨y, rfl⟩).2
  rwa [h1] at h2

theorem IsStrongBundleMapOn.mapsTo_oneSet (h : IsStrongBundleMapOn B B' f Φ U) {y : Y} (hy : P y ∈ U)
    (hy1 : y ∈ B.oneSet) : Φ y ∈ B'.oneSet := by
  obtain ⟨Φ₁, h1, -⟩ := h.exists_one
  have := h1 (B.oneMk y hy1) hy
  rw [B.oneVal_oneMk] at this
  rw [← this]; exact B'.oneVal_mem _

/-- **The representative of a strong bundle map in charts** is sc-smooth on `[0]` and `[1]`. -/
theorem IsStrongBundleMapOn.isStrongRep (h : IsStrongBundleMapOn B B' f Φ U)
    {c : StrongBundleChart PX P} (hc : c ∈ B.atlas.charts) {c' : StrongBundleChart PX' P'}
    (hc' : c' ∈ B'.atlas.charts) {t : Set X} (ht : IsOpen t) (htc : t ⊆ c.φ.source) (htU : t ⊆ U)
    (hft : MapsTo f t c'.φ.source) : IsStrongRep c c' Φ t := by
  have hsrc : ∀ y, P y ∈ t → y ∈ c.toPartialEquiv.source := fun y hy =>
    c.mem_source_of_mem_base (htc hy)
  have hΦs : ∀ y, P y ∈ t → Φ y ∈ c'.toPartialEquiv.source := fun y hy =>
    c'.mem_source_of_mem_base (by rw [h.covers (htU hy)]; exact hft hy)
  have hrange : ∀ y, P y ∈ t → (c y).2 ∈ range (c.F.toBase 1) →
      (c' (Φ y)).2 ∈ range (c'.F.toBase 1) := fun y hy hy1 =>
    (B'.mem_oneSet_iff hc' (hΦs y hy)).1
      (h.mapsTo_oneSet (htU hy) ((B.mem_oneSet_iff hc (hsrc y hy)).2 hy1))
  refine ⟨?_, ?_, hrange⟩
  · exact h.isScSmoothOn.smooth (c.toMChart B.continuous) (c'.toMChart B'.continuous)
      (B.isChart_toMChart hc) (B'.isChart_toMChart hc') (P ⁻¹' t) (ht.preimage B.continuous)
      (fun y hy => ⟨htU hy, hsrc y hy⟩) fun y hy => hΦs y hy
  · refine IsScSmoothRetractMap.of_locally ?_ ?_
    · rintro p ⟨y, hy, hyp⟩
      have hyr := hrange y hy (by rw [hyp]; exact ⟨p.2, rfl⟩)
      rw [shiftFiber_rep c c' Φ (hsrc y hy) hyp]
      change ((c' (Φ y)).1, c'.F.toBase 1 (Function.invFun (c'.F.toBase 1) (c' (Φ y)).2)) ∈ c'.K
      rw [Function.invFun_eq hyr, ← c'.image_source]
      exact ⟨Φ y, hΦs y hy, rfl⟩
    · rintro p ⟨y, hy, hyp⟩
      refine ⟨univ, isOpen_univ, mem_univ _, ?_⟩
      rw [inter_univ]
      have hy1 : y ∈ B.oneSet := (B.mem_oneSet_iff hc (hsrc y hy)).2 (by rw [hyp]; exact ⟨p.2, rfl⟩)
      obtain ⟨Φ₁, h1, h2⟩ := h.exists_one
      have hN : IsOpen ((P ∘ B.oneVal) ⁻¹' t) := ht.preimage (B.continuous.comp B.continuous_oneVal)
      have h3 := h2.smooth (oneChart hc (B.oneMk y hy1)) (oneChart hc' (Φ₁ (B.oneMk y hy1)))
        (B.isChart_oneChart hc _) (B'.isChart_oneChart hc' _) _ hN
        (fun z hz => ⟨htU hz, hsrc _ hz⟩) fun z hz => by
          change B'.oneVal (Φ₁ z) ∈ c'.toPartialEquiv.source
          rw [h1 z (htU hz)]; exact hΦs _ hz
      rw [oneChart_image hc _ htc] at h3
      refine h3.congr ?_
      rintro q ⟨z, hz, hzq⟩
      have hqK : q ∈ strongShiftOne c.K := by
        change (q.1, c.F.toBase 1 q.2) ∈ c.K
        rw [← hzq, ← c.image_source]; exact ⟨z, hsrc z hz, rfl⟩
      have hval : B.oneVal ((oneChart hc (B.oneMk y hy1)).symm q) = z := by
        rw [oneChart_symm_apply hc _ hqK, ← hzq, c.toPartialEquiv.left_inv (hsrc z hz)]
      change c'.liftOne (B'.oneVal (Φ₁ ((oneChart hc (B.oneMk y hy1)).symm q))) = _
      rw [h1 _ (by rw [hval]; exact htU hz), hval, shiftFiber_rep c c' Φ (hsrc z hz) hzq]
      rfl

/-- The zero of a fibre lies in `Y[1]`. -/
theorem zero_mem_oneSet (B : StrongBundle PX P) (x : X) : ((0 : P ⁻¹' {x}) : Y) ∈ B.oneSet := by
  obtain ⟨-, g, hg, -⟩ :=
    (B.isScPlusSection_iff (fiberZero P)).1 (StrongBundle.isScPlusSection_fiberZero (B := B))
  have : B.oneVal (g x) = fiberZero P x := congrFun hg x
  change fiberZero P x ∈ B.oneSet
  rw [← this]; exact B.oneVal_mem _

/-- The zero section is sc-smooth into `Y[0]`. -/
theorem isScSmoothMap_fiberZero (B : StrongBundle PX P) :
    PX.IsScSmoothMap B.toMPolyfold0 (fiberZero P) := by
  obtain ⟨-, g, hg, hgs⟩ :=
    (B.isScPlusSection_iff (fiberZero P)).1 (StrongBundle.isScPlusSection_fiberZero (B := B))
  rw [← hg]; exact B.isScSmoothMap_oneVal.comp hgs

/-- **A map which is linear on the fibres and has sc-smooth representatives in strong bundle charts is a strong
bundle map.** -/
theorem isStrongBundleMapOn_of_rep (hU : IsOpen U)
    (hlin : ∀ x ∈ U, ∃ L : P ⁻¹' {x} →ₗ[ℝ] P' ⁻¹' {f x}, ∀ v, (L v : Y') = Φ v)
    (h : ∀ x ∈ U, ∃ c ∈ B.atlas.charts, ∃ c' ∈ B'.atlas.charts, ∃ t : Set X, IsOpen t ∧ x ∈ t ∧
      t ⊆ c.φ.source ∧ t ⊆ U ∧ MapsTo f t c'.φ.source ∧ IsStrongRep c c' Φ t) :
    IsStrongBundleMapOn B B' f Φ U := by
  classical
  have hcov : ∀ y, P y ∈ U → P' (Φ y) = f (P y) := fun y hy => by
    obtain ⟨L, hL⟩ := hlin (P y) hy
    have h1 := hL ⟨y, rfl⟩
    have h2 : P' (L ⟨y, rfl⟩ : Y') = f (P y) := (L ⟨y, rfl⟩).2
    rwa [h1] at h2
  have hone : ∀ y ∈ B.oneSet, P y ∈ U → Φ y ∈ B'.oneSet := fun y hy hyU => by
    obtain ⟨c, hc, c', hc', t, -, hyt, htc, htU, hft, hrep⟩ := h (P y) hyU
    have hys := c.mem_source_of_mem_base (htc hyt)
    exact (B'.mem_oneSet_iff hc' (c'.mem_source_of_mem_base (by rw [hcov y hyU]; exact hft hyt))).2
      (hrep.range y hyt ((B.mem_oneSet_iff hc hys).1 hy))
  refine ⟨hU, hlin, ?_, ?_⟩
  · refine isScSmoothOn_of_exists_charts (hU.preimage B.continuous) fun y hy => ?_
    obtain ⟨c, hc, c', hc', t, ht, hyt, htc, htU, hft, hrep⟩ := h (P y) hy
    exact ⟨c.toMChart B.continuous, c'.toMChart B'.continuous, P ⁻¹' t, B.isChart_toMChart hc,
      B'.isChart_toMChart hc', ht.preimage B.continuous, hyt,
      fun z hz => ⟨htU hz, c.mem_source_of_mem_base (htc hz)⟩,
      fun z hz => c'.mem_source_of_mem_base (by rw [hcov z (htU hz)]; exact hft hz), hrep.zero⟩
  · set Φ₁ : B.One → B'.One := fun y => if hy : P (B.oneVal y) ∈ U then
        B'.oneMk (Φ (B.oneVal y)) (hone _ (B.oneVal_mem y) hy) else
        B'.oneMk _ (zero_mem_oneSet B' (f (P (B.oneVal y)))) with hΦ₁
    have hval : ∀ y, P (B.oneVal y) ∈ U → B'.oneVal (Φ₁ y) = Φ (B.oneVal y) := fun y hy => by
      rw [hΦ₁]; dsimp only; rw [dif_pos hy]; rfl
    refine ⟨Φ₁, hval, isScSmoothOn_of_exists_charts
      (hU.preimage (B.continuous.comp B.continuous_oneVal)) fun y hy => ?_⟩
    obtain ⟨c, hc, c', hc', t, ht, hyt, htc, htU, hft, hrep⟩ := h (P (B.oneVal y)) hy
    refine ⟨oneChart hc y, oneChart hc' (Φ₁ y), (P ∘ B.oneVal) ⁻¹' t, B.isChart_oneChart hc _,
      B'.isChart_oneChart hc' _, ht.preimage (B.continuous.comp B.continuous_oneVal), hyt,
      fun z hz => ⟨htU hz, c.mem_source_of_mem_base (htc hz)⟩, fun z hz => ?_, ?_⟩
    · change B'.oneVal (Φ₁ z) ∈ c'.toPartialEquiv.source
      rw [hval z (htU hz)]
      exact c'.mem_source_of_mem_base (by rw [hcov _ (htU hz)]; exact hft hz)
    · rw [oneChart_image hc _ htc]
      refine hrep.one.congr ?_
      rintro q ⟨z, hz, hzq⟩
      have hzs := c.mem_source_of_mem_base (htc hz)
      have hqK : q ∈ strongShiftOne c.K := by
        change (q.1, c.F.toBase 1 q.2) ∈ c.K
        rw [← hzq, ← c.image_source]; exact ⟨z, hzs, rfl⟩
      have hv : B.oneVal ((oneChart hc y).symm q) = z := by
        rw [oneChart_symm_apply hc _ hqK, ← hzq, c.toPartialEquiv.left_inv hzs]
      change _ = c'.liftOne (B'.oneVal (Φ₁ ((oneChart hc y).symm q)))
      rw [hval _ (by rw [hv]; exact htU hz), hv, shiftFiber_rep c c' Φ hzs hzq]
      rfl

/-! ### Functoriality and locality -/

theorem IsStrongBundleMapOn.mono (h : IsStrongBundleMapOn B B' f Φ U) {U' : Set X} (hU' : IsOpen U')
    (hsub : U' ⊆ U) : IsStrongBundleMapOn B B' f Φ U' := by
  obtain ⟨Φ₁, h1, h2⟩ := h.exists_one
  exact ⟨hU', fun x hx => h.fiber_linear x (hsub hx),
    h.isScSmoothOn.mono (hU'.preimage B.continuous) (preimage_mono hsub), Φ₁,
    fun y hy => h1 y (hsub hy),
    h2.mono (hU'.preimage (B.continuous.comp B.continuous_oneVal)) (preimage_mono hsub)⟩

omit [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [TopologicalSpace Y] [T2Space Y]
  [ParacompactSpace Y] [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] [TopologicalSpace Y']
  [T2Space Y'] [ParacompactSpace Y'] in
/-- Change of the base point of the target fibre. -/
theorem exists_linear_congr {x : X} {a b : X'} (hab : a = b) {Φ Φ' : Y → Y'}
    (hΦ : ∀ y, P y = x → Φ y = Φ' y)
    (h : ∃ L : P ⁻¹' {x} →ₗ[ℝ] P' ⁻¹' {a}, ∀ v, (L v : Y') = Φ v) :
    ∃ L : P ⁻¹' {x} →ₗ[ℝ] P' ⁻¹' {b}, ∀ v, (L v : Y') = Φ' v := by
  subst hab
  obtain ⟨L, hL⟩ := h
  exact ⟨L, fun v => (hL v).trans (hΦ v v.2)⟩

theorem IsStrongBundleMapOn.congr (h : IsStrongBundleMapOn B B' f Φ U) {f' : X → X'} {Φ' : Y → Y'}
    (hf : EqOn f f' U) (hΦ : EqOn Φ Φ' (P ⁻¹' U)) : IsStrongBundleMapOn B B' f' Φ' U := by
  obtain ⟨Φ₁, h1, h2⟩ := h.exists_one
  exact ⟨h.isOpen, fun x hx => exists_linear_congr (hf hx)
      (fun y hy => hΦ (show P y ∈ U by rw [hy]; exact hx)) (h.fiber_linear x hx),
    h.isScSmoothOn.congr hΦ, Φ₁, fun y hy => (h1 y hy).trans (hΦ hy), h2⟩

/-- Composition of strong bundle maps over open sets. -/
theorem IsStrongBundleMapOn.comp {g : X' → X''} {Ψ : Y' → Y''} {W : Set X'}
    (hΨ : IsStrongBundleMapOn B' B'' g Ψ W) (hΦ : IsStrongBundleMapOn B B' f Φ U) (hfW : MapsTo f U W) :
    IsStrongBundleMapOn B B'' (g ∘ f) (Ψ ∘ Φ) U := by
  obtain ⟨Φ₁, h1, h2⟩ := hΦ.exists_one
  obtain ⟨Ψ₁, h3, h4⟩ := hΨ.exists_one
  have hP : ∀ y, P (B.oneVal y) ∈ U → P' (B'.oneVal (Φ₁ y)) ∈ W := fun y hy => by
    rw [h1 y hy, hΦ.covers hy]; exact hfW hy
  refine ⟨hΦ.isOpen, fun x hx => ?_, IsScSmoothOn.comp hΨ.isScSmoothOn hΦ.isScSmoothOn fun y hy => ?_,
    Ψ₁ ∘ Φ₁, fun y hy => ?_, IsScSmoothOn.comp h4 h2 fun y hy => hP y hy⟩
  · obtain ⟨L, hL⟩ := hΦ.fiber_linear x hx
    obtain ⟨M, hM⟩ := hΨ.fiber_linear (f x) (hfW hx)
    exact ⟨M.comp L, fun v => by rw [LinearMap.comp_apply, hM, hL]; rfl⟩
  · change P' (Φ y) ∈ W
    rw [hΦ.covers hy]; exact hfW hy
  · change B''.oneVal (Ψ₁ (Φ₁ y)) = Ψ (Φ (B.oneVal y))
    rw [h3 _ (hP y hy), h1 y hy]

/-- Being a strong bundle map is a local property on the base. -/
theorem IsStrongBundleMapOn.of_locally (hU : IsOpen U)
    (h : ∀ x ∈ U, ∃ U' : Set X, x ∈ U' ∧ IsStrongBundleMapOn B B' f Φ U') :
    IsStrongBundleMapOn B B' f Φ U := by
  refine isStrongBundleMapOn_of_rep hU (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨U', hxU', h'⟩ := h x hx
    exact h'.fiber_linear x hxU'
  · obtain ⟨U', hxU', h'⟩ := h x hx
    obtain ⟨y, rfl⟩ := B.surjective x
    obtain ⟨c, hc, hyc⟩ := B.atlas.cover y
    obtain ⟨c', hc', hyc'⟩ := B'.atlas.cover (Φ y)
    have hfy : f (P y) ∈ c'.φ.source := by
      rw [← h'.covers hxU']; exact c'.mem_base_of_mem_source hyc'
    -- the base map is continuous near `P(y)`: `f = P' ∘ Φ ∘ 0`
    have hfc : ContinuousOn f U' := by
      have h1 : ContinuousOn (P' ∘ Φ ∘ fiberZero P) U' :=
        B'.continuous.comp_continuousOn (h'.isScSmoothOn.continuousOn.comp
          (continuousOn_univ.1 (isScSmoothMap_fiberZero B).continuousOn).continuousOn fun z hz => by
            rw [mem_preimage, proj_fiberZero P]; exact hz)
      refine h1.congr fun z hz => ?_
      simp only [Function.comp_apply]
      rw [h'.covers (by rw [proj_fiberZero P]; exact hz), proj_fiberZero P]
    have ht : IsOpen ((U' ∩ (U ∩ c.φ.source)) ∩ f ⁻¹' c'.φ.source) :=
      (hfc.mono inter_subset_left).isOpen_inter_preimage
        (h'.isOpen.inter (hU.inter c.φ.isOpen_source)) c'.φ.isOpen_source
    exact ⟨c, hc, c', hc', _, ht, ⟨⟨hxU', hx, c.mem_base_of_mem_source hyc⟩, hfy⟩,
      fun z hz => hz.1.2.2, fun z hz => hz.1.2.1, fun z hz => hz.2,
      h'.isStrongRep hc hc' ht (fun z hz => hz.1.2.2) (fun z hz => hz.1.1) fun z hz => hz.2⟩

/-- **The base map of a strong bundle map is sc-smooth**: `f = P' ∘ Φ ∘ 0`. -/
theorem IsStrongBundleMapOn.isScSmoothOn_base (h : IsStrongBundleMapOn B B' f Φ U) :
    PX.IsScSmoothOn PX' f U := by
  refine (IsScSmoothOn.comp B'.isScSmoothMap_proj (IsScSmoothOn.comp h.isScSmoothOn
    ((isScSmoothMap_fiberZero B).mono h.isOpen (subset_univ _)) fun x hx => ?_)
      (mapsTo_univ _ _)).congr fun x hx => ?_
  · rw [mem_preimage, proj_fiberZero P]; exact hx
  · simp only [Function.comp_apply]
    rw [h.covers (by rw [proj_fiberZero P]; exact hx), proj_fiberZero P]

/-- For `U = X` the notion agrees with the strong bundle maps of the book library. -/
theorem isStrongBundleMapOn_univ :
    IsStrongBundleMapOn B B' f Φ univ ↔ B.IsStrongBundleMap B' f Φ := by
  constructor
  · intro h
    have hcov : ∀ y, P' (Φ y) = f (P y) := fun y => h.covers (mem_univ _)
    have hone : MapsTo Φ B.oneSet B'.oneSet := fun y hy => h.mapsTo_oneSet (mem_univ _) hy
    refine ⟨hcov, fun x => ?_, h.isScSmoothOn, hone, ?_⟩
    · obtain ⟨L, hL⟩ := h.fiber_linear x (mem_univ _)
      have : fiberRestrict P P' f Φ hcov x = L := funext fun v => Subtype.ext (hL v).symm
      rw [this]; exact L.isLinear
    · obtain ⟨Φ₁, h1, h2⟩ := h.exists_one
      have : oneRestrict B B' Φ hone = Φ₁ := funext fun y =>
        B'.oneVal_injective ((h1 y (mem_univ _)).symm)
      rw [this]; exact h2
  · intro h
    exact ⟨isOpen_univ, fun x _ => ⟨h.fiberLinearMap x, fun v => rfl⟩, h.isScSmoothMap,
      oneRestrict B B' Φ h.mapsTo_oneSet, fun y _ => rfl, h.isScSmoothMap_one⟩

theorem isStrongBundleMapOn_id (B : StrongBundle PX P) (hU : IsOpen U) :
    IsStrongBundleMapOn B B id id U :=
  (isStrongBundleMapOn_univ.2 (IsStrongBundleMap.id B)).mono hU (subset_univ _)

/-- **Two strong bundle structures on `P : Y → X` are equal** (their atlases are equivalent) if the identity is a
strong bundle map in both directions. -/
theorem strongBundle_atlas_equiv {B B' : StrongBundle PX P} (h : IsStrongBundleMapOn B B' id id univ)
    (h' : IsStrongBundleMapOn B' B id id univ) : B.atlas.Equiv B'.atlas := by
  rw [StrongBundleAtlas.equiv_iff]
  intro c hc c' hc'
  have key : ∀ {B B' : StrongBundle PX P}, IsStrongBundleMapOn B B' id id univ →
      ∀ {c c' : StrongBundleChart PX P}, c ∈ B.atlas.charts → c' ∈ B'.atlas.charts →
      IsScSmoothRetractMap (c.φ.model.E.prod c.F) (c.φ.model.C ×ˢ univ) (c.overlap c')
        (c'.φ.model.E.prod c'.F) (c'.φ.model.C ×ˢ univ) (c'.overlap c) (c.transition c') ∧
      IsScSmoothRetractMap (c.φ.model.E.prod c.F.shift) (c.φ.model.C ×ˢ univ)
        (strongShiftOne (c.overlap c')) (c'.φ.model.E.prod c'.F.shift) (c'.φ.model.C ×ˢ univ)
        (strongShiftOne (c'.overlap c)) (shiftFiber (c.transition c')) ∧
      (∀ x ∈ c.overlap c', x.2 ∈ range (c.F.toBase 1) →
        (c.transition c' x).2 ∈ range (c'.F.toBase 1)) := by
    intro B B' h c c' hc hc'
    have hrep := h.isStrongRep hc hc' (c.φ.isOpen_source.inter c'.φ.isOpen_source) inter_subset_left
      (subset_univ _) fun x hx => hx.2
    have h5 : ∀ x ∈ c.overlap c', x.2 ∈ range (c.F.toBase 1) →
        (c.transition c' x).2 ∈ range (c'.F.toBase 1) := by
      rintro _ ⟨y, hy, rfl⟩ hx
      rw [c.transition_apply c' hy.1]
      exact hrep.range y ⟨c.mem_base_of_mem_source hy.1, c'.mem_base_of_mem_source hy.2⟩ hx
    have h0 := hrep.zero
    have h1 := hrep.one
    rw [← c.overlap_eq_image_preimage c'] at h0 h1
    exact ⟨(h0.mono_target (c.transition_mapsTo c')).congr fun _ _ => rfl,
      (h1.mono_target (c.shiftFiber_transition_mapsTo c' h5)).congr fun _ _ => rfl, h5⟩
  obtain ⟨k1, k3, k5⟩ := key h hc hc'
  obtain ⟨k2, k4, k6⟩ := key h' hc' hc
  exact ⟨k1, k2, k3, k4, k5, k6⟩

/-- If the atlases are equivalent, the identity is a strong bundle map. -/
theorem isStrongBundleMapOn_id_of_atlas_equiv {B B' : StrongBundle PX P} (h : B.atlas.Equiv B'.atlas) :
    IsStrongBundleMapOn B B' id id univ := by
  rw [StrongBundleAtlas.equiv_iff] at h
  refine isStrongBundleMapOn_of_rep isOpen_univ (fun x _ => ⟨LinearMap.id, fun _ => rfl⟩) fun x _ => ?_
  obtain ⟨y, rfl⟩ := B.surjective x
  obtain ⟨c, hc, hyc⟩ := B.atlas.cover y
  obtain ⟨c', hc', hyc'⟩ := B'.atlas.cover y
  have hcc := h c hc c' hc'
  refine ⟨c, hc, c', hc', _, c.φ.isOpen_source.inter c'.φ.isOpen_source,
    ⟨c.mem_base_of_mem_source hyc, c'.mem_base_of_mem_source hyc'⟩, inter_subset_left, subset_univ _,
    fun x hx => hx.2, ?_, ?_, fun z hz hz1 => ?_⟩
  · rw [← c.overlap_eq_image_preimage c']
    exact (hcc.1.mono_target (hcc.1.mapsTo.mono_right (c'.overlap_subset_K c))).congr fun _ _ => rfl
  · rw [← c.overlap_eq_image_preimage c']
    exact (hcc.2.2.1.mono_target (hcc.2.2.1.mapsTo.mono_right
      (strongShiftOne_mono (c'.overlap_subset_K c)))).congr fun _ _ => rfl
  · have hzs := c.mem_source_of_mem_base hz.1
    have := hcc.2.2.2.2.1 (c z) ⟨z, ⟨hzs, c'.mem_source_of_mem_base hz.2⟩, rfl⟩ hz1
    rwa [c.transition_apply c' hzs] at this

end Defs

end SFT
