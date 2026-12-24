import GWMemoir.G2B7
import GWMemoir.G2C8
import GWMemoir.G2D6
import Polyfold.Chapter12.RestrictionLocalIso

/-!
# The chart statements and the local bundle `U ◁ F`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7, 4.23, 4.25
(pp. 102–121), read through the 2021 book, Definitions 2.6.4, 2.6.5, 3.1.4 and 8.10.

The statements `G2cChartStmt` (Proposition 4.7, the chart data and the filling index at every smooth
point) are invariant under local strong bundle isomorphisms.  `GWMemoir.G2C7` has this for bundles
in one universe; the local bundle `U ◁ F → U` over an open set of an sc-Banach space is in `Type`,
the bundles over the charts are in `Type 1`.

* **`g2b_stmt_of_local`**: `G2cChartStmt.of_local` for two bundles in two universes.
* `g2b_lbTo`, `g2b_lbVal`, `g2b_lbTo0`, `g2b_lbSnd`, `g2b_lbTo1`, `g2b_lbX1_smooth`: maps to and
  from the base and the total spaces `[0]`, `[1]` of `U ◁ F`, by their coordinates.
* **`g2b_locIso`**: let `f : V → V'` be an sc-diffeomorphism from an open set of `O` to an open set
  of `U`, and `S_b : X → F`, `S'_b : F → X` sc-operators, sc-smooth in `b ∈ ℂ`, inverse to each
  other between the fibre `P_{a(q)}(X)` and `F` for `b = b(q)`.  Then `(q, ξ) ↦ (f(q), S_{b(q)} ξ)`
  is a local strong bundle isomorphism from `a^* K_D` to `U ◁ F`, linear on the fibres.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (famDom isScDomain_famDom)
open Polyfold.StrongBundle Polyfold.StrongRetr

/-! ## 1. Local strong bundle isomorphisms between two universes -/

section Iso

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})]
  {X' : Type v} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] {PX' : MPolyfold X'}
  {Y' : Type v} [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y'] {P' : Y' → X'}
  [∀ x, AddCommGroup (P' ⁻¹' {x})] [∀ x, Module ℝ (P' ⁻¹' {x})]
  {B : StrongBundle PX P} {B' : StrongBundle PX' P'} {U : Set X} {U' : Set X'}

/-- **A local strong bundle isomorphism, linear on the fibres, as `LocalIso`.** -/
def g2b_toLocalIso {ϕ : X → X'} {Φ : Y → Y'} (h : MBLocIso B B' ϕ Φ U U')
    (hlin : ∀ x ∈ U, ∃ h : ∀ v : P ⁻¹' {x}, P' (Φ v) = ϕ x,
      IsLinearMap ℝ (fiberMapOf P P' Φ (x := x) (x' := ϕ x) h)) : LocalIso B B' U U' where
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
theorem g2b_eqOn_of_comm (hs : IsSection P f) (h : ∀ x ∈ U, L.Φ (f x) = f' (L.ϕ x)) :
    EqOn f (L.Ψ ∘ f' ∘ L.ϕ) U := fun x hx => by
  change f x = L.Ψ (f' (L.ϕ x))
  rw [← h x hx]
  exact (L.zero.left_inv _ (show P (f x) ∈ U by rw [hs]; exact hx)).symm

/-- The filling of `f'` in a chart at `ϕ(x)` is one of `f` in the transported chart. -/
theorem g2b_filling_iso (hf : EqOn f (L.Ψ ∘ f' ∘ L.ϕ) U) (hf' : IsSection P' f') {x : X}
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
theorem g2b_chartProps_iso (hf : EqOn f (L.Ψ ∘ f' ∘ L.ϕ) U) (hf' : IsSection P' f') {x : X}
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
    g2b_filling_iso L hf hf' hx hxc hφ0 h0 hfill, A, H, h47',
    p1hm_prop_4_23 hU₀ hs h47.1 h47'.1 h423, p1hm_prop_4_25 hU₀ hs h47.1 h47'.1 h425, hAH, hA,
    B₁, X₁, hBX, hB₁, hAB, hXH, ?_, hint⟩
  have hk : ∀ T T' : c.φ.model.E 0 →L[ℝ] c.F 0, T = T' →
      LinearMap.ker (T' : c.φ.model.E 0 →ₗ[ℝ] c.F 0) ≤ B₁ →
      LinearMap.ker (T : c.φ.model.E 0 →ₗ[ℝ] c.F 0) ≤ B₁ := by
    rintro T _ rfl h
    exact h
  exact hk _ _ hd hker

/-- **The filling index is invariant** under local strong bundle isomorphisms. -/
theorem g2b_fillerIndex_iso (hf : EqOn f (L.Ψ ∘ f' ∘ L.ϕ) U) (hf' : IsSection P' f') {x : X}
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
    g2b_filling_iso L hf hf' hx hxc hφ0 h0 hfill, hg', ?_⟩
  change (scDeriv (c.restrictInter hU').U g 0).IsFredholm ∧
    fredholmIndex (scDeriv (c.restrictInter hU').U g 0) = i
  rw [hd]
  exact ⟨hF, hi⟩

/-- **Memoir Proposition 4.7 is local** (p. 102) and invariant under local strong bundle
isomorphisms. -/
theorem g2b_47_of_local (hs : IsSection P f)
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

/-- **The chart statements are local** and invariant under local strong bundle isomorphisms, for
bundles in two universes. -/
theorem g2b_stmt_of_local {d : ℤ} (h : G2cChartStmt B' f' d) (hs : IsSection P f)
    (hl : ∀ x : X, ∃ (U : Set X) (U' : Set X') (L : LocalIso B B' U U'), x ∈ U ∧
      ∀ y ∈ U, L.Φ (f y) = f' (L.ϕ y)) : G2cChartStmt B f d := by
  refine ⟨g2b_47_of_local (B' := B') hs fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩ <;>
    obtain ⟨U, U', L, hxU, hL⟩ := hl x <;> have he := g2b_eqOn_of_comm L hs hL
  · exact ⟨U, U', L, f', hxU, he, h.prop47⟩
  · exact g2b_chartProps_iso L he h.prop47.1.1 hxU (h.chart _ ((L.mem_smoothSet_iff hxU).1 hx))
  · exact g2b_fillerIndex_iso L he h.prop47.1.1 hxU (h.index _ ((L.mem_smoothSet_iff hxU).1 hx))

end Iso

/-! ## 2. Maps to and from `U ◁ F` -/

section Lb

variable {E F : ScBanach} {C U : Set (E 0)} (hU : IsRelOpenInQuadrant E C U) (u₀ : U)
  {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}

local notation "PU" => LocalBundle.basePolyfold hU u₀
local notation "LB" => LocalBundle.bundle F hU u₀

/-- A map into `U` is sc-smooth when it is as a map into `E`. -/
theorem g2b_lbTo {V : Set X} {g : X → U}
    (hg : PX.IsScSmoothOn (g2dSc E) (fun x => (g x : E 0)) V) : PX.IsScSmoothOn (PU) g V :=
  g2d_smooth_of_chart (ψ := LocalBundle.baseChart hU u₀)
    (isChart_retractChart hU.isScRetract u₀) rfl hg

/-- The inclusion `U → E` is sc-smooth. -/
theorem g2b_lbVal : (PU).IsScSmoothMap (g2dSc E) fun x => (x : E 0) :=
  g2d_smooth_chart (ψ := LocalBundle.baseChart hU u₀)
    (isChart_retractChart hU.isScRetract u₀) rfl

/-- A map into `(U ◁ F)[0]` is sc-smooth when its coordinates in `E` and `F` are. -/
theorem g2b_lbTo0 {V : Set X} {g : X → U × F 0}
    (h1 : PX.IsScSmoothOn (g2dSc E) (fun x => ((g x).1 : E 0)) V)
    (h2 : PX.IsScSmoothOn (g2dSc F) (fun x => (g x).2) V) :
    PX.IsScSmoothOn (LB).toMPolyfold0 g V :=
  g2d_smooth_of_chart (ψ := (LocalBundle.chart (F := F) hU u₀).toMChart (LB).continuous)
    ((LB).isChart_toMChart (mem_singleton _)) rfl (g2d_smooth_pair h1 h2)

/-- The coordinate in `F` is sc-smooth on `(U ◁ F)[0]`. -/
theorem g2b_lbSnd : (LB).toMPolyfold0.IsScSmoothMap (g2dSc F) fun y => y.2 :=
  g2d_smooth_op (g2d_smooth_chart
    (ψ := (LocalBundle.chart (F := F) hU u₀).toMChart (LB).continuous)
    ((LB).isChart_toMChart (mem_singleton _)) rfl) (E.prodSndOp F)

variable (F) in
/-- The point `(u₀, 0)` of `(U ◁ F)[1]`. -/
def g2b_lbPt : (LB).One := (LB).oneMk (u₀, 0)
  (((LB).mem_oneSet_iff (c := LocalBundle.chart hU u₀) (mem_singleton _) (mem_univ _)).2
    ⟨0, map_zero _⟩)

/-- The coordinate in `F¹` of a point of `(U ◁ F)[1]`. -/
def g2b_lbX1 (u : (LB).One) : F.shift 0 :=
  ((LocalBundle.chart (F := F) hU u₀).liftOne ((LB).oneVal u)).2

lemma g2b_lbX1_val (u : (LB).One) : F.toBase 1 (g2b_lbX1 hU u₀ u) = ((LB).oneVal u).2 :=
  congrArg Prod.snd ((LocalBundle.chart (F := F) hU u₀).toBase_liftOne
    (((LB).mem_oneSet_iff (c := LocalBundle.chart hU u₀) (mem_singleton _) (mem_univ _)).1
      ((LB).oneVal_mem u)))

/-- `(U ◁ F)_{0,1}` is given by the coordinate in `F¹`. -/
lemma g2b_lb_mem_oneSet (y : U × F 0) : y ∈ (LB).oneSet ↔ y.2 ∈ range (F.toBase 1) :=
  (LB).mem_oneSet_iff (c := LocalBundle.chart hU u₀) (mem_singleton _) (mem_univ _)

/-- The coordinate in `F¹` is sc-smooth on `(U ◁ F)[1]`. -/
theorem g2b_lbX1_smooth : (LB).toMPolyfold1.IsScSmoothMap (g2dSc F.shift) (g2b_lbX1 hU u₀) :=
  g2d_smooth_op (g2d_smooth_chart
    (ψ := oneChart (B := LB) (c := LocalBundle.chart hU u₀) (mem_singleton _) (g2b_lbPt F hU u₀))
    ((LB).isChart_oneChart (mem_singleton _) (g2b_lbPt F hU u₀)) rfl) (E.prodSndOp F.shift)

/-- A map into `(U ◁ F)[1]` is sc-smooth when its coordinates in `E` and `F¹` are. -/
theorem g2b_lbTo1 {V : Set X} {g : X → (LB).One}
    (h1 : PX.IsScSmoothOn (g2dSc E) (fun x => (((LB).oneVal (g x)).1 : E 0)) V)
    (h2 : PX.IsScSmoothOn (g2dSc F.shift) (fun x => g2b_lbX1 hU u₀ (g x)) V) :
    PX.IsScSmoothOn (LB).toMPolyfold1 g V :=
  g2d_smooth_of_chart
    (ψ := oneChart (B := LB) (c := LocalBundle.chart hU u₀) (mem_singleton _) (g2b_lbPt F hU u₀))
    ((LB).isChart_oneChart (mem_singleton _) (g2b_lbPt F hU u₀)) rfl (g2d_smooth_pair h1 h2)

end Lb

/-! ## 3. Local isomorphisms from `a^* K_D` to `U ◁ F` -/

section Loc

variable {Φ : GwIsoFormFam} {O : Type 1} [TopologicalSpace O] [T2Space O] [ParacompactSpace O]
  {PO : MPolyfold O} {a : O → ULift.{1} (gwIsoFB_D Φ)} [ParacompactSpace (g2dK Φ a)]
  (ha : PO.IsScSmoothMap (gwIsoFB_PD Φ) a)
  {E F : ScBanach} {C U : Set (E 0)} (hU : IsRelOpenInQuadrant E C U) (u₀ : U)

local notation "PU" => LocalBundle.basePolyfold hU u₀
local notation "LB" => LocalBundle.bundle F hU u₀
local notation "BB" => g2dB Φ ha

/-- The coordinate `ξ` on the fibre over `q`, as a linear isomorphism onto `P_{a(q)}(X)`. -/
def g2b_fibx (a : O → ULift.{1} (gwIsoFB_D Φ)) (q : O) :
    (g2dp Φ a ⁻¹' {q}) ≃L[ℝ] gwIsoFB_L Φ (a q).down.1 :=
  (pullbackFiberCLE q).trans (gwIsoFB_fibCLE Φ (a q))

lemma g2b_fibx_val (q : O) (v : g2dp Φ a ⁻¹' {q}) :
    (g2b_fibx a q v : Φ.X 0) = g2dx Φ v.1 := rfl

/-- The shifted family is sc-smooth. -/
lemma g2b_fam_shift {X Y : ScBanach} {B : Set ℂ} (hB : IsOpen B) {S : ℂ → ScOperator X Y}
    (hS : IsScSmooth (E := (ScBanach.const ℂ).prod X) (F := Y) (famDom X B)
      fun p => S p.1 0 p.2) :
    IsScSmooth (E := (ScBanach.const ℂ).prod X.shift) (F := Y.shift) (famDom X.shift B)
      fun p => S p.1 1 p.2 := by
  refine (hS.shift (isScDomain_famDom hB)).congr (isScDomain_famDom hB) fun p _ => ?_
  apply levelMap_eq_of_toBase_eq
  exact (S p.1).toBase_comm 1 p.2

/-- **The local isomorphism `(q, ξ) ↦ (f(q), S_{b(q)} ξ)`** from `a^* K_D` to `U ◁ F`. -/
theorem g2b_locIso {V : Set O} {V' : Set U} {f : O → U} {g : U → O}
    (hf : PO.IsScDiffeoOn (PU) f g V V')
    {b : O → ℂ} (hb : PO.IsScSmoothOn (g2dSc (ScBanach.const ℂ)) b V) {B : Set ℂ} (hB : IsOpen B)
    (hbB : MapsTo b V B) {S : ℂ → ScOperator Φ.X F} {S' : ℂ → ScOperator F Φ.X}
    (hS : IsScSmooth (E := (ScBanach.const ℂ).prod Φ.X) (F := F) (famDom Φ.X B)
      fun p => S p.1 0 p.2)
    (hS' : IsScSmooth (E := (ScBanach.const ℂ).prod F) (F := Φ.X) (famDom F B)
      fun p => S' p.1 0 p.2)
    (hm : ∀ q ∈ V, ∀ ξ ∈ gwIsoFB_L Φ (a q).down.1, S' (b q) 0 (S (b q) 0 ξ) = ξ)
    (hm' : ∀ q ∈ V, ∀ η, S' (b q) 0 η ∈ gwIsoFB_L Φ (a q).down.1 ∧ S (b q) 0 (S' (b q) 0 η) = η) :
    ∃ L : LocalIso (BB) (LB) V V', L.ϕ = f ∧
      L.Φ = fun k => (f (g2dp Φ a k), S (b (g2dp Φ a k)) 0 (g2dx Φ k)) := by
  classical
  let Θ : g2dK Φ a → U × F 0 := fun k => (f (g2dp Φ a k), S (b (g2dp Φ a k)) 0 (g2dx Φ k))
  let Ψ : U × F 0 → g2dK Φ a := fun y =>
    if h : S' (b (g y.1)) 0 y.2 ∈ gwIsoFB_L Φ (a (g y.1)).down.1 then g2dMk Φ (g y.1) _ h
    else g2dMk Φ (g y.1) 0 (Submodule.zero_mem _)
  have hΨp : ∀ y, g2dp Φ a (Ψ y) = g y.1 := fun y => by
    change g2dp Φ a (dite _ _ _) = _
    split_ifs <;> rfl
  have hΨx : ∀ y : U × F 0, y.1 ∈ V' → g2dx Φ (Ψ y) = S' (b (g y.1)) 0 y.2 := fun y hy => by
    have h := (hm' (g y.1) (hf.mapsTo_inv hy) y.2).1
    change g2dx Φ (dite _ _ _) = _
    rw [dif_pos h]
    rfl
  have hΘ1 : MapsTo Θ (BB).oneSet (LB).oneSet := fun k hk => by
    obtain ⟨w, hw⟩ := (g2d_mem_oneSet Φ ha k).1 hk
    refine (g2b_lb_mem_oneSet hU u₀ _).2 ⟨S (b (g2dp Φ a k)) 1 w, ?_⟩
    exact ((S (b (g2dp Φ a k))).toBase_comm 1 w).trans (congrArg _ hw)
  have hΨ1 : MapsTo Ψ (LB).oneSet (BB).oneSet := fun y hy => by
    obtain ⟨w, hw⟩ := (g2b_lb_mem_oneSet hU u₀ y).1 hy
    refine (g2d_mem_oneSet Φ ha _).2 ?_
    change g2dx Φ (dite _ _ _) ∈ _
    split_ifs with h
    · exact ⟨S' (b (g y.1)) 1 w, ((S' (b (g y.1))).toBase_comm 1 w).trans (congrArg _ hw)⟩
    · exact ⟨0, map_zero _⟩
  have hfE : PO.IsScSmoothOn (g2dSc E) (fun q => (f q : E 0)) V :=
    MPolyfold.IsScSmoothOn.comp (g2b_lbVal hU u₀) hf.isScSmoothOn (mapsTo_univ _ _)
  have hbg : (PU).IsScSmoothOn (g2dSc (ScBanach.const ℂ)) (fun x => b (g x)) V' :=
    MPolyfold.IsScSmoothOn.comp hb hf.isScSmoothOn_inv hf.mapsTo_inv
  have hSs := g2b_fam_shift hB hS
  have hSs' := g2b_fam_shift hB hS'
  -- the maps on `[0]`
  have h0 : (BB).toMPolyfold0.IsScSmoothOn (LB).toMPolyfold0 Θ (g2dp Φ a ⁻¹' V) := by
    have ho : IsOpen (g2dp Φ a ⁻¹' V) := hf.isOpen_source.preimage (BB).continuous
    have hp := (BB).isScSmoothMap_proj.mono ho (subset_univ _)
    have hfp := MPolyfold.IsScSmoothOn.comp hfE hp fun _ h => h
    refine g2b_lbTo0 hU u₀ hfp ?_
    have h2 := g2d_smooth_pair (MPolyfold.IsScSmoothOn.comp hb hp fun _ h => h)
      ((g2dx_smooth Φ ha).mono ho (subset_univ _))
    exact g2d_smooth_comp h2 (B := famDom Φ.X B) (hB.preimage continuous_fst) hS
      fun k hk => hbB hk
  have h0' : (LB).toMPolyfold0.IsScSmoothOn (BB).toMPolyfold0 Ψ
      (LocalBundle.proj (U := U) (F := F) ⁻¹' V') := by
    have ho : IsOpen (LocalBundle.proj (U := U) (F := F) ⁻¹' V') :=
      hf.isOpen_target.preimage (LB).continuous
    have hp := (LB).isScSmoothMap_proj.mono ho (subset_univ _)
    refine g2d_toK Φ ha ?_ ?_
    · exact (MPolyfold.IsScSmoothOn.comp hf.isScSmoothOn_inv hp fun _ h => h).congr
        fun y _ => (hΨp y).symm
    · have h2 := g2d_smooth_pair (MPolyfold.IsScSmoothOn.comp hbg hp fun _ h => h)
        ((g2b_lbSnd hU u₀).mono ho (subset_univ _))
      exact (g2d_smooth_comp h2 (B := famDom F B) (hB.preimage continuous_fst) hS'
        fun y hy => hbB (hf.mapsTo_inv hy)).congr fun y hy => (hΨx y hy).symm
  -- the maps on `[1]`
  have h1 : (BB).toMPolyfold1.IsScSmoothOn (LB).toMPolyfold1
      (oneRestrict (BB) (LB) Θ hΘ1) ((g2dp Φ a ∘ (BB).oneVal) ⁻¹' V) := by
    have hp0 := (BB).isScSmoothMap_proj1
    have ho : IsOpen ((g2dp Φ a ∘ (BB).oneVal) ⁻¹' V) :=
      hf.isOpen_source.preimage (continuousOn_univ.1 hp0.continuousOn)
    have hp := hp0.mono ho (subset_univ _)
    have hfp := MPolyfold.IsScSmoothOn.comp hfE hp fun _ h => h
    refine g2b_lbTo1 hU u₀ hfp ?_
    have h2 := g2d_smooth_pair (MPolyfold.IsScSmoothOn.comp hb hp fun _ h => h)
      ((g2dx1_smooth Φ ha).mono ho (subset_univ _))
    refine (g2d_smooth_comp h2 (B := famDom Φ.X.shift B) (hB.preimage continuous_fst) hSs
      fun k hk => hbB hk).congr fun u _ => F.toBase_injective 1 ?_
    refine ((S (b (g2dp Φ a ((BB).oneVal u)))).toBase_comm 1 _).trans ?_
    exact (congrArg _ (g2dx1_val Φ ha u)).trans
      (g2b_lbX1_val hU u₀ ((BB).oneRestrict (LB) Θ hΘ1 u)).symm
  have h1' : (LB).toMPolyfold1.IsScSmoothOn (BB).toMPolyfold1
      (oneRestrict (LB) (BB) Ψ hΨ1)
      ((LocalBundle.proj (U := U) (F := F) ∘ (LB).oneVal) ⁻¹' V') := by
    have hp0 := (LB).isScSmoothMap_proj1
    have ho : IsOpen ((LocalBundle.proj (U := U) (F := F) ∘ (LB).oneVal) ⁻¹' V') :=
      hf.isOpen_target.preimage (continuousOn_univ.1 hp0.continuousOn)
    have hp := hp0.mono ho (subset_univ _)
    refine g2d_toK1 Φ ha ?_ ?_
    · exact (MPolyfold.IsScSmoothOn.comp hf.isScSmoothOn_inv hp fun _ h => h).congr
        fun u _ => (hΨp _).symm
    · have h2 := g2d_smooth_pair (MPolyfold.IsScSmoothOn.comp hbg hp fun _ h => h)
        ((g2b_lbX1_smooth hU u₀).mono ho (subset_univ _))
      refine (g2d_smooth_comp h2 (B := famDom F.shift B) (hB.preimage continuous_fst) hSs'
        fun y hy => hbB (hf.mapsTo_inv hy)).congr fun u hu => Φ.X.toBase_injective 1 ?_
      refine ((S' (b (g ((LB).oneVal u).1))).toBase_comm 1 _).trans ?_
      refine (congrArg _ (g2b_lbX1_val hU u₀ u)).trans ?_
      exact (hΨx ((LB).oneVal u) hu).symm.trans
        (g2dx1_val Φ ha ((LB).oneRestrict (BB) Ψ hΨ1 u)).symm
  have hΨΘ : ∀ k, g2dp Φ a k ∈ V → Ψ (Θ k) = k := fun k hk => by
    refine g2dK_ext Φ ((hΨp _).trans (hf.left_inv _ hk)) ?_
    refine (hΨx (Θ k) (hf.mapsTo hk)).trans ?_
    change S' (b (g (f (g2dp Φ a k)))) 0 (S (b (g2dp Φ a k)) 0 (g2dx Φ k)) = _
    rw [hf.left_inv _ hk]
    exact hm _ hk _ (g2dx_mem Φ k)
  have hΘΨ : ∀ y : U × F 0, y.1 ∈ V' → Θ (Ψ y) = y := fun y hy => by
    refine Prod.ext ?_ ?_
    · change f (g2dp Φ a (Ψ y)) = _
      rw [hΨp, hf.right_inv _ hy]
    · change S (b (g2dp Φ a (Ψ y))) 0 (g2dx Φ (Ψ y)) = _
      rw [hΨp, hΨx y hy]
      exact (hm' _ (hf.mapsTo_inv hy) _).2
  have M : MBLocIso (BB) (LB) f Θ V V' :=
    mbLocIso_of_maps hf.mapsTo hf.mapsTo_inv hf.isScSmoothOn hf.isScSmoothOn_inv
      (fun _ _ => rfl) (fun y _ => hΨp y) hΨΘ hΘΨ hf.left_inv hf.right_inv h0 h0'
      (fun _ _ => rfl) (fun _ _ => rfl) h1 h1'
  refine ⟨g2b_toLocalIso M fun q _ => ⟨fun v => congrArg f v.2, ⟨fun v w => ?_, fun r v => ?_⟩⟩,
    rfl, rfl⟩
  · refine (LocalBundle.fibEquiv (f q)).injective ?_
    have hv : ∀ v : g2dp Φ a ⁻¹' {q}, LocalBundle.fibEquiv (F := F) (f q)
        (fiberMapOf (g2dp Φ a) (LocalBundle.proj (U := U) (F := F)) Θ (x := q) (x' := f q)
          (fun v => congrArg f v.2) v) = S (b q) 0 (g2b_fibx a q v) := fun v => by
      change S (b (g2dp Φ a v.1)) 0 (g2dx Φ v.1) = _
      rw [show g2dp Φ a v.1 = q from v.2]
      rfl
    rw [(LocalBundle.isLinearMap_fibEquiv (F := F) (f q)).map_add, hv, hv, hv, map_add]
    exact map_add _ _ _
  · refine (LocalBundle.fibEquiv (f q)).injective ?_
    have hv : ∀ v : g2dp Φ a ⁻¹' {q}, LocalBundle.fibEquiv (F := F) (f q)
        (fiberMapOf (g2dp Φ a) (LocalBundle.proj (U := U) (F := F)) Θ (x := q) (x' := f q)
          (fun v => congrArg f v.2) v) = S (b q) 0 (g2b_fibx a q v) := fun v => by
      change S (b (g2dp Φ a v.1)) 0 (g2dx Φ v.1) = _
      rw [show g2dp Φ a v.1 = q from v.2]
      rfl
    rw [(LocalBundle.isLinearMap_fibEquiv (F := F) (f q)).map_smul, hv, hv, map_smul]
    exact map_smul _ _ _

end Loc

end GWMemoir
