import GWMemoir.G2C1
import GWMemoir.P1Hm7
import GWMemoir.P1Kt11
import Polyfold.Chapter5.FredholmPullbackIso

/-!
# The chart statements for `∂̄_J` are local and invariant under strong bundle isomorphisms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7, 4.23, 4.25
(pp. 102–121), Theorem 4.6 (p. 101), read through the 2021 book, Definitions 2.6.4, 3.1.4, 3.1.16
and 8.10.

For a section `f` of a strong bundle `B` the statements used for Theorem 1.11 and for the index are
Proposition 4.7 (`Prop_4_7_section`), the chart data at every smooth point (`ChartProps`), and the
filling index `d` at every smooth point (`Index46FFillerIndex`); together `G2cChartStmt B f d`.

* `MBLocIso.toLocalIso`: a local strong bundle isomorphism, linear on the fibres, as `LocalIso`.
* **`g2c_chartProps_iso`**, **`g2c_fillerIndex_iso`**: let `Φ : Y|U → Y'|U'` be a local strong
  bundle isomorphism over `ϕ` with `Φ ∘ f = f' ∘ ϕ` on `U`.  The chart data (the filling index) of
  `f'` at `ϕ(x)` give those of `f` at `x`.
* **`g2c_47_of_local`**: Proposition 4.7 for `f` if near every point `f` corresponds to a section
  with Proposition 4.7.
* **`G2cChartStmt.of_local`**: all three statements pass from `f'` to a section `f` which
  corresponds to `f'` near every point.
* **`G2cChartStmt.descend`**: the statements pass from `X` to `X'` along a surjective map
  `p : X → X'` with a bundle map `π : Y → Y'` which is locally a strong bundle isomorphism over `p`
  and maps `f` to `f'`; this is the case of a quotient `X' = X / Λ` by a discrete group, for `f`
  invariant (`p = g1ydP`).
* **`G2cChartStmt.pull`**: the converse direction, for a covering `p` or an open inclusion.
* **`g2c_stmt_pullback_iff`**: for a surjective local sc-diffeomorphism `p : X → X'` and a bundle
  `Y' → X'` the statements for `f'` are equivalent to those for `f' ∘ p` in `p^* Y'`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.StrongBundle Polyfold.StrongRetr

section Iso

universe u

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})]
  {X' : Type u} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] {PX' : MPolyfold X'}
  {Y' : Type u} [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y'] {P' : Y' → X'}
  [∀ x, AddCommGroup (P' ⁻¹' {x})] [∀ x, Module ℝ (P' ⁻¹' {x})]
  {B : StrongBundle PX P} {B' : StrongBundle PX' P'} {U : Set X} {U' : Set X'}

/-- **Linearity on the fibres over `U`**: `Φ` restricted to the fibre over `x ∈ U` is linear. -/
def G2cFibLin (P : Y → X) (P' : Y' → X') [∀ x, AddCommGroup (P ⁻¹' {x})]
    [∀ x, Module ℝ (P ⁻¹' {x})] [∀ x, AddCommGroup (P' ⁻¹' {x})] [∀ x, Module ℝ (P' ⁻¹' {x})]
    (ϕ : X → X') (Φ : Y → Y') (U : Set X) : Prop :=
  ∀ x ∈ U, ∃ h : ∀ v : P ⁻¹' {x}, P' (Φ v) = ϕ x,
    IsLinearMap ℝ (fiberMapOf P P' Φ (x := x) (x' := ϕ x) h)

/-- A strong bundle map is linear on the fibres. -/
theorem g2c_fibLin_of_map {ϕ : X → X'} {Φ : Y → Y'} (h : B.IsStrongBundleMap B' ϕ Φ) :
    G2cFibLin P P' ϕ Φ U := fun x _ =>
  ⟨fun v => (h.covers v).trans (congrArg ϕ v.2), h.fiber_linear x⟩

/-- **A local strong bundle isomorphism, linear on the fibres, as `LocalIso`.** -/
def MBLocIso.toLocalIso {ϕ : X → X'} {Φ : Y → Y'} (h : MBLocIso B B' ϕ Φ U U')
    (hlin : G2cFibLin P P' ϕ Φ U) : LocalIso B B' U U' where
  ϕ := ϕ
  g := h.base.choose
  Φ := Φ
  Ψ := h.zero.choose
  Φ₁ := h.one.choose
  Ψ₁ := h.one.choose_spec.choose
  base := h.base.choose_spec
  zero := h.zero.choose_spec
  one := h.one.choose_spec.choose_spec.2
  covers := h.covers
  oneVal_Φ₁ := h.one.choose_spec.choose_spec.1
  fiber_linear := fun x x' hx hx' => by
    subst hx'
    obtain ⟨h1, h2⟩ := hlin x hx
    exact h2

variable (L : LocalIso B B' U U') {f : X → Y} {f' : X' → Y'}

/-- `Φ ∘ f = f' ∘ ϕ` on `U` in the form `f = Ψ ∘ f' ∘ ϕ`. -/
theorem g2c_eqOn_of_comm (hs : IsSection P f) (h : ∀ x ∈ U, L.Φ (f x) = f' (L.ϕ x)) :
    EqOn f (L.Ψ ∘ f' ∘ L.ϕ) U := fun x hx => by
  change f x = L.Ψ (f' (L.ϕ x))
  rw [← h x hx]
  exact (L.zero.left_inv _ (show P (f x) ∈ U by rw [hs]; exact hx)).symm

/-- `Φ ∘ f = f' ∘ ϕ` on `U` for the inverse isomorphism. -/
theorem g2c_comm_symm (hs : IsSection P f) (h : ∀ x ∈ U, L.Φ (f x) = f' (L.ϕ x)) :
    ∀ x' ∈ U', L.symm.Φ (f' x') = f (L.symm.ϕ x') := fun x' hx' => by
  have hg : L.g x' ∈ U := L.base.mapsTo_inv hx'
  have h1 := h _ hg
  rw [L.base.right_inv x' hx'] at h1
  change L.Ψ (f' x') = f (L.g x')
  rw [← h1]
  exact L.zero.left_inv _ (show P (f _) ∈ U by rw [hs]; exact hg)

/-- The filling of `f'` in a chart at `ϕ(x)` is one of `f` in the transported chart. -/
theorem g2c_filling_iso (hf : EqOn f (L.Ψ ∘ f' ∘ L.ϕ) U) (hf' : IsSection P' f') {x : X}
    (hx : x ∈ U) {c : StrongBundleChart PX' P'} (hxc : L.ϕ x ∈ c.φ.source)
    (hφ0 : c.φ (L.ϕ x) = 0)
    (h0 : (0 : c.φ.model.E 0) ∈ c.U) {g : c.φ.model.E 0 → c.F 0}
    (hfill : IsFilling2021 c.relOpen c.isRetraction h0 (c.principal f') g) :
    IsFilling2021 (L.transportChart (c.restrictInter L.isOpen_U')
        (c.restrictInter_source_subset L.isOpen_U')).relOpen
      (L.transportChart (c.restrictInter L.isOpen_U')
        (c.restrictInter_source_subset L.isOpen_U')).isRetraction
      (c.zero_mem_restrictInter_U L.isOpen_U' hxc hφ0 (L.base.mapsTo hx))
      ((L.transportChart (c.restrictInter L.isOpen_U')
        (c.restrictInter_source_subset L.isOpen_U')).principal f) g := by
  have hU' := L.isOpen_U'
  have hxU' := L.base.mapsTo hx
  have h0' := c.zero_mem_restrictInter_U hU' hxc hφ0 hxU'
  have hsub := c.restrictInter_source_subset hU'
  have hfill' := hfill.isFillingGerm.of_subset c.relOpen c.isRetraction
    (c.restrictInter hU').relOpen (c.restrictInter hU').isRetraction
    (c.restrictInter_U_subset hU') h0 h0'
  have key : IsFillingGerm (c.restrictInter hU').relOpen (c.restrictInter hU').isRetraction h0'
      ((L.transportChart (c.restrictInter hU') hsub).principal f) g := by
    refine { hfill' with eq_on := ?_ }
    filter_upwards [hfill'.eq_on] with z hz hzO
    rw [← hz hzO]
    exact L.principal_transportChart _ hsub hf hf' ((c.restrictInter hU').r_image ▸ hzO)
  exact key.isFilling2021 (zero_mem_O_of_chart (c := c.restrictInter hU')
    (c.mem_restrictInter_source hU' hxc hxU') hφ0)

/-- **The chart data of Propositions 4.7, 4.23, 4.25 are invariant** under local strong bundle
isomorphisms. -/
theorem g2c_chartProps_iso (hf : EqOn f (L.Ψ ∘ f' ∘ L.ϕ) U) (hf' : IsSection P' f') {x : X}
    (hx : x ∈ U) (h : ChartProps (B := B') f' (L.ϕ x)) : ChartProps (B := B) f x := by
  obtain ⟨c, hc, hxc, hφ0, h0, hUo, g, hfill, A, H, h47, h423, h425, hAH, hA, B₁, X₁, hBX, hB₁,
    hAB, hXH, hker, hint⟩ := h
  have hU' := L.isOpen_U'
  have hxU' := L.base.mapsTo hx
  have h0' := c.zero_mem_restrictInter_U hU' hxc hφ0 hxU'
  have hs := c.restrictInter_U_subset hU'
  have hU₀ := (c.restrictInter hU').relOpen
  have h47' := p1hm_prop_4_7 hU₀ hs h47
  have hr : ContinuousOn (r c.R) c.U :=
    (c.isRetraction.baseRetraction c.relOpen).isSc1.isSc0.continuousOn_base
  have hUo' : IsOpen (c.restrictInter hU').U :=
    hr.isOpen_inter_preimage hUo (c.isOpen_restrictOpen (s := c.φ.source ∩ U')
      inter_subset_left (c.φ.isOpen_source.inter hU'))
  have hd : scDeriv (c.restrictInter hU').U g 0 = scDeriv c.U g 0 :=
    p1hm_scDeriv hU₀ hs h47.1 h47'.1 (by rw [ScBanach.mem_lvlSet, map_zero]; exact h0')
  refine ⟨L.transportChart (c.restrictInter hU') (c.restrictInter_source_subset hU'),
    L.isChart_transportChart _ _ (hc.restrictInter hU'),
    ⟨hx, c.mem_restrictInter_source hU' hxc hxU'⟩, hφ0, h0', hUo', g,
    g2c_filling_iso L hf hf' hx hxc hφ0 h0 hfill, A, H, h47',
    p1hm_prop_4_23 hU₀ hs h47.1 h47'.1 h423, p1hm_prop_4_25 hU₀ hs h47.1 h47'.1 h425, hAH, hA,
    B₁, X₁, hBX, hB₁, hAB, hXH, ?_, hint⟩
  have hk : ∀ T T' : c.φ.model.E 0 →L[ℝ] c.F 0, T = T' →
      LinearMap.ker (T' : c.φ.model.E 0 →ₗ[ℝ] c.F 0) ≤ B₁ →
      LinearMap.ker (T : c.φ.model.E 0 →ₗ[ℝ] c.F 0) ≤ B₁ := by
    rintro T _ rfl h
    exact h
  exact hk _ _ hd hker

/-- **The filling index is invariant** under local strong bundle isomorphisms. -/
theorem g2c_fillerIndex_iso (hf : EqOn f (L.Ψ ∘ f' ∘ L.ϕ) U) (hf' : IsSection P' f') {x : X}
    (hx : x ∈ U) {i : ℤ} (h : Index46FFillerIndex B' f' (L.ϕ x) i) :
    Index46FFillerIndex B f x i := by
  obtain ⟨c, hc, hxc, hφ0, h0, g, hfill, hg, hF, hi⟩ := h
  have hU' := L.isOpen_U'
  have hxU' := L.base.mapsTo hx
  have h0' := c.zero_mem_restrictInter_U hU' hxc hφ0 hxU'
  have hs := c.restrictInter_U_subset hU'
  have hU₀ := (c.restrictInter hU').relOpen
  have hg' : IsScSmooth (c.restrictInter hU').U g := hg.of_subset hU₀.isScDomain hs
  have hd : scDeriv (c.restrictInter hU').U g 0 = scDeriv c.U g 0 :=
    p1hm_scDeriv hU₀ hs hg hg' (by rw [ScBanach.mem_lvlSet, map_zero]; exact h0')
  refine ⟨L.transportChart (c.restrictInter hU') (c.restrictInter_source_subset hU'),
    L.isChart_transportChart _ _ (hc.restrictInter hU'),
    ⟨hx, c.mem_restrictInter_source hU' hxc hxU'⟩, hφ0, h0', g,
    g2c_filling_iso L hf hf' hx hxc hφ0 h0 hfill, hg', ?_⟩
  change (scDeriv (c.restrictInter hU').U g 0).IsFredholm ∧
    fredholmIndex (scDeriv (c.restrictInter hU').U g 0) = i
  rw [hd]
  exact ⟨hF, hi⟩

/-- **Memoir Proposition 4.7 is local** (p. 102) and invariant under local strong bundle
isomorphisms. -/
theorem g2c_47_of_local (hs : IsSection P f)
    (h : ∀ x : X, ∃ (U : Set X) (U' : Set X') (L : LocalIso B B' U U') (f' : X' → Y'),
      x ∈ U ∧ EqOn f (L.Ψ ∘ f' ∘ L.ϕ) U ∧ Prop_4_7_section B' f') : Prop_4_7_section B f := by
  refine ⟨⟨hs, MPolyfold.IsScSmoothOn.of_locally isOpen_univ fun x _ => ?_⟩, fun m x hxm hfx => ?_⟩
  · obtain ⟨U, U', L, f', hxU, heq, hf'⟩ := h x
    refine ⟨U, L.isOpen_U, hxU, subset_univ _, ?_⟩
    have h1 : PX.IsScSmoothOn B'.toMPolyfold0 (f' ∘ L.ϕ) U :=
      (hf'.1.2.mono L.isOpen_U' (subset_univ _)).comp L.base.isScSmoothOn L.base.mapsTo
    refine (L.zero.isScSmoothOn_inv.comp h1 fun y hy => ?_).congr fun y hy => (heq hy).symm
    change P' (f' (L.ϕ y)) ∈ U'
    rw [hf'.1.1]
    exact L.base.mapsTo hy
  · obtain ⟨U, U', L, f', hxU, heq, hf'⟩ := h x
    exact L.regularizing_at heq hs hf'.1.1 hxU m (hf'.2 m _) hxm hfx

end Iso

/-! ## 2. The three statements together -/

section Stmt

universe u

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})]
  {X' : Type u} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] {PX' : MPolyfold X'}
  {Y' : Type u} [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y'] {P' : Y' → X'}
  [∀ x, AddCommGroup (P' ⁻¹' {x})] [∀ x, Module ℝ (P' ⁻¹' {x})]
  {B : StrongBundle PX P} {B' : StrongBundle PX' P'} {f : X → Y} {f' : X' → Y'} {d : ℤ}

variable (B f d) in
/-- **The chart statements for a section** (memoir Propositions 4.7, 4.23, 4.25 and the index of
Theorem 4.6): `f` is sc-smooth and regularizing, and at every smooth point it has the chart data and
the filling index `d`. -/
structure G2cChartStmt : Prop where
  prop47 : Prop_4_7_section B f
  chart : ∀ x ∈ PX.smoothSet, ChartProps (B := B) f x
  index : ∀ x ∈ PX.smoothSet, Index46FFillerIndex B f x d

/-- **The chart statements are local** and invariant under local strong bundle isomorphisms: they
hold for `f` if near every point `f` corresponds to `f'`, for which they hold. -/
theorem G2cChartStmt.of_local (h : G2cChartStmt B' f' d) (hs : IsSection P f)
    (hl : ∀ x : X, ∃ (U : Set X) (U' : Set X') (L : LocalIso B B' U U'), x ∈ U ∧
      ∀ y ∈ U, L.Φ (f y) = f' (L.ϕ y)) : G2cChartStmt B f d := by
  refine ⟨g2c_47_of_local (B' := B') hs fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩ <;>
    obtain ⟨U, U', L, hxU, hL⟩ := hl x <;> have he := g2c_eqOn_of_comm L hs hL
  · exact ⟨U, U', L, f', hxU, he, h.prop47⟩
  · exact g2c_chartProps_iso L he h.prop47.1.1 hxU (h.chart _ ((L.mem_smoothSet_iff hxU).1 hx))
  · exact g2c_fillerIndex_iso L he h.prop47.1.1 hxU (h.index _ ((L.mem_smoothSet_iff hxU).1 hx))

/-- **A bundle map which is locally a strong bundle isomorphism**: near every point of `X`, `π` is
a local strong bundle isomorphism over `p`, linear on the fibres. -/
def G2cLocBd (B : StrongBundle PX P) (B' : StrongBundle PX' P') (p : X → X') (π : Y → Y') : Prop :=
  ∀ x, ∃ U U', x ∈ U ∧ MBLocIso B B' p π U U' ∧ G2cFibLin P P' p π U

/-- **The chart statements pull back** along a bundle map `π` over `p` which is locally a strong
bundle isomorphism, if `π ∘ f = f' ∘ p`. -/
theorem G2cChartStmt.pull {p : X → X'} {π : Y → Y'} (h : G2cChartStmt B' f' d)
    (hπ : G2cLocBd B B' p π) (hs : IsSection P f) (hf : ∀ x, π (f x) = f' (p x)) :
    G2cChartStmt B f d :=
  h.of_local hs fun x =>
    let ⟨_, _, hxU, hl, hlin⟩ := hπ x
    ⟨_, _, hl.toLocalIso hlin, hxU, fun y _ => hf y⟩

/-- **The chart statements descend** along a surjective `p : X → X'` with a bundle map `π` over `p`
which is locally a strong bundle isomorphism, if `π ∘ f = f' ∘ p`: for instance to the quotient
`X' = X / Λ` by a discrete group acting freely and properly, for an invariant section `f`. -/
theorem G2cChartStmt.descend {p : X → X'} {π : Y → Y'} (h : G2cChartStmt B f d)
    (hπ : G2cLocBd B B' p π) (hp : Surjective p) (hs' : IsSection P' f')
    (hf : ∀ x, π (f x) = f' (p x)) : G2cChartStmt B' f' d :=
  h.of_local hs' fun x' => by
    obtain ⟨x, rfl⟩ := hp x'
    obtain ⟨U, U', hxU, hl, hlin⟩ := hπ x
    exact ⟨_, _, (hl.toLocalIso hlin).symm, hl.mapsTo hxU,
      g2c_comm_symm (hl.toLocalIso hlin) h.prop47.1.1 fun y _ => hf y⟩

/-- **The bundle map `p^* Y' → Y'`** of a local sc-diffeomorphism `p : X → X'` is locally a strong
bundle isomorphism. -/
theorem g2c_locBd_pullback {p : X → X'} (hp : PX.IsLocalScDiffeo PX' p)
    [ParacompactSpace (pullbackSpace P' p)] :
    G2cLocBd (B'.pullback hp.isScSmoothMap) B' p (pullbackProj' P' p) := fun x =>
  let ⟨_, _, _, hxU, hd⟩ := hp x
  ⟨_, _, hxU, MBLocIso.of_isoOn (B'.isStrongBundleIsoOn_pullbackProj' hp.isScSmoothMap hd x),
    g2c_fibLin_of_map (B'.isStrongBundleMap_pullbackProj' hp.isScSmoothMap)⟩

/-- **The chart statements on `X' = X / Λ` and on `X`**: for a surjective local sc-diffeomorphism
`p : X → X'` they hold for a section `f'` of `Y'` if and only if they hold for the section
`x ↦ (x, f'(p x))` of `p^* Y'`. -/
theorem g2c_stmt_pullback_iff {p : X → X'} (hp : PX.IsLocalScDiffeo PX' p) (hsj : Surjective p)
    [ParacompactSpace (pullbackSpace P' p)] (hs' : IsSection P' f') :
    G2cChartStmt (B'.pullback hp.isScSmoothMap)
      (fun x => (⟨(x, f' (p x)), hs' (p x)⟩ : pullbackSpace P' p)) d ↔ G2cChartStmt B' f' d :=
  ⟨fun h => h.descend (g2c_locBd_pullback hp) hsj hs' fun _ => rfl,
    fun h => h.pull (g2c_locBd_pullback hp) (fun _ => rfl) fun _ => rfl⟩

end Stmt

end GWMemoir
