import GWMemoir.P1OrNChart
import GWMemoir.P1BunN
import GWMemoir.P1BunSm
import GWMemoir.SaFibSection
import GWMemoir.Torus4ProdFredholm
import Polyfold.Chapter4.Recentre

/-!
# A strong bundle over the M-polyfold of a retract `O ⊂ V ⊕ W`, and a Fredholm section of it

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4 (the bundle of
`(0,1)`-forms over a chart with gluing parameters, the projection `ρ_a` onto the forms along the
glued map, Propositions 4.7, 4.23, 4.25 and the filled version of the section, pp. 101–121), read
through the 2021 book, Definitions 2.6.1–2.6.6 (strong bundles), 3.1.4 (fillings), 3.1.16
(sc-Fredholm sections), 2.5.1 (re-centring at a smooth point) and 3.6.4 (tame germs).

The setting is that of `GWMemoir.P1OrNChart` (`p1on_retract_exists_sectionOr`): a finite-dimensional
space `V` of gluing parameters, an sc-Banach space `W`, a retract `O ⊂ V ⊕ W` (presentation
`C = univ ×ˢ univ`) and its M-polyfold `saUPolyR hO o₀` on `ULift O`.

## The data

* `P1BgBase O Φ`: an sc-smooth retraction `r` of an open set `U ⊂ V ⊕ W` onto `O` which keeps the
  parameter (`(r u)₁ = u₁`), with `‖u₁‖ < Φ.r` on `U`, for a family `Φ : P1FibFam V` of
  sc-projections `P_a` of a space `X` of forms (`GWMemoir.P1BunN`).
* **`p1bgR_isStrongBundleRetraction`**: `R(u, ξ) = (r u, P_{u₁} ξ)` is a strong bundle retraction
  on `U ◁ X`; its image is `K = {(u, ξ) | u ∈ O, P_{u₁} ξ = ξ}` (`p1bg_mem_K_iff`).
* **`p1bgBundle`**: the strong bundle `K → O` over `saUPolyR hO o₀` (total space `ULift K`), with
  the single chart `p1bgChart`; the fibre over `u` is `P_{u₁}(X)`.
* `p1bgSec g`: for `g : V ⊕ W → X` with `P_{u₁} g(u) = g(u)` on `O`, the section
  `u ↦ (u, g u)`; **`p1bg_prop_4_7_section`**: it is sc-smooth and regularizing when `g` has
  Proposition 4.7 on `U`.

## The Fredholm property

`P1BgPoint D g e` collects, at a smooth point `e ∈ O`, what the memoir proves at the points of a
chart (Propositions 4.7, 4.23, 4.25 and the filled-version conditions (2), (3) of Definition
3.1.4), stated in the coordinates `v ↦ v + e` of `V ⊕ W` and without reference to bundle charts:

* `fixed`: near `e`, a point `y ∈ U` with `P_{y₁} g(y) = g(y)` lies in `O`;
* `kerEquiv`: the linearization at `0` of `v ↦ [1 − P_{(v+e)₁}] g(v + e)`, restricted to the
  kernel of the linearization of `v ↦ r(v + e) − e`, is a topological linear isomorphism onto
  `ker P_{e₁}`;
* `coord`: Propositions 4.7, 4.23, 4.25 for `v ↦ g(v + e)` on `U − e`, with the splittings used
  in `memoir_proposition_4_8_of_4_23`.

**`p1bg_chartProps`**: from these, `ChartProps` at the point, in the strong bundle chart
re-centred at `e` (`StrongBundleChart.recentre`), with filled version `v ↦ g(v + e)`
(`p1bg_isFilledVersion`).  **`p1bg_isScFredholmSectionTame`**: the section is sc-Fredholm and its
germs are tame (`isScFredholmSection_of_chartProps`).  **`p1bg_exists_sectionOr`**: with the
hypotheses of `p1on_retract_exists_sectionOr`, every orientation of the linearization at the
centre extends to an orientation of the section.

## The hypotheses can be met

`GWMemoir.P1BunN2Taut`: for a splicing `(π, X, V_S)` with `π_0 = id` and `O = K^S ∩ {‖η‖ < ρ}`,
the family `π_a` (`p1btFam`), the retraction `(a, η) ↦ (a, π_a η)` (`p1btBase`) and the
tautological section `g(a, η) = η` satisfy all the hypotheses above (`p1bt_point`,
`p1bt_isScFredholmSectionTame`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open Polyfold Polyfold.StrongRetr

noncomputable section

namespace GWMemoir

open StrongBundle

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-! ## 1. The base retraction and the strong bundle retraction -/

/-- **The base retraction**: an sc-smooth retraction `r` of an open set `U ⊂ V ⊕ W` onto `O`,
keeping the parameter `u₁`, with `‖u₁‖ < Φ.r` on `U`. -/
structure P1BgBase {W : ScBanach} (O : Set ((parDom V W) 0)) (Φ : P1FibFam V) where
  /-- The retraction. -/
  r : ScRetraction (parDom V W) (univ ×ˢ univ)
  retract_eq : r.retract = O
  isOpen : IsOpen r.U
  fst : ∀ u ∈ r.U, (r u).1 = u.1
  rad : ∀ u ∈ r.U, ‖u.1‖ < Φ.r

section Retraction

variable {W : ScBanach} {O : Set ((parDom V W) 0)} {Φ : P1FibFam V} (D : P1BgBase O Φ)

/-- The forgetful sc-operator `((a, v), ξ) ↦ (a, ξ)`. -/
def p1bgForget (W X : ScBanach) : ScOperator ((parDom V W).prod X) (parDom V X) where
  lvl _ := ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    (ContinuousLinearMap.snd ℝ _ _)
  incl_comm _ _ := rfl

/-- **The strong bundle retraction** `R(u, ξ) = (r u, P_{u₁} ξ)` of `U ◁ X`. -/
def p1bgR (p : (parDom V W) 0 × Φ.X 0) : (parDom V W) 0 × Φ.X 0 :=
  (D.r p.1, Φ.P p.1.1 0 p.2)

lemma p1bg_mem_O_U {u : (parDom V W) 0} (hu : u ∈ O) : u ∈ D.r.U := by
  rw [← D.retract_eq] at hu; exact D.r.retract_subset hu

lemma p1bg_r_eq_self {u : (parDom V W) 0} (hu : u ∈ O) : D.r u = u := by
  rw [← D.retract_eq] at hu; exact D.r.apply_eq_self_of_mem_retract hu

lemma p1bg_r_mem_O {u : (parDom V W) 0} (hu : u ∈ D.r.U) : D.r u ∈ O := by
  have h := D.r.apply_mem_retract hu
  rwa [D.retract_eq] at h

/-- **`R` is a strong bundle retraction** on `U ◁ X` (Definition 2.6.1 of the book). -/
theorem p1bgR_isStrongBundleRetraction :
    IsStrongBundleRetraction (E := parDom V W) (F := Φ.X) D.r.U (p1bgR D) where
  mapsTo p hp := ⟨D.r.mapsTo hp.1, mem_univ _⟩
  fst_independent _ _ _ _ := rfl
  fiber_linear u _ := ⟨fun h h' => map_add (Φ.P u.1 0) h h', fun c h => map_smul (Φ.P u.1 0) c h⟩
  preserves_filtration m k _ u hu hum h hh := by
    obtain ⟨u', rfl⟩ := hum
    obtain ⟨h', rfl⟩ := hh
    have h1 : IsSc0 (parDom V W) (parDom V W) D.r.U D.r := D.r.isScSmooth 0
    exact ⟨h1.mem_range m u' hu, Φ.P _ k h', (Φ.P _).toBase_comm k h'⟩
  isScSmooth_zero := by
    have hUF := (D.r.relOpen.prod_univ Φ.X).isScDomain
    have hW : IsScDomain (parDom V Φ.X) (parU V Φ.X Φ.r) := isScDomain_parU
    have c1 := IsScSmooth.comp hUF D.r.isScDomain D.r.isScSmooth
      (((parDom V W).prodFstOp Φ.X).isScSmooth hUF) fun p hp => hp.1
    have c2 := IsScSmooth.comp hUF hW Φ.smooth ((p1bgForget W Φ.X).isScSmooth hUF)
      fun p hp => show ‖p.1.1‖ < Φ.r from D.rad _ hp.1
    exact (c1.scPair hUF c2).congr hUF fun _ _ => rfl
  isScSmooth_one := by
    have hUF := (D.r.relOpen.prod_univ Φ.X.shift).isScDomain
    have hW : IsScDomain (parDom V Φ.X.shift) (parU V Φ.X.shift Φ.r) := isScDomain_parU
    have c1 := IsScSmooth.comp hUF D.r.isScDomain D.r.isScSmooth
      (((parDom V W).prodFstOp Φ.X.shift).isScSmooth hUF) fun p hp => hp.1
    have c2 := IsScSmooth.comp hUF hW (p1f_smooth_one Φ)
      ((p1bgForget W Φ.X.shift).isScSmooth hUF)
      fun p hp => show ‖p.1.1‖ < Φ.r from D.rad _ hp.1
    refine IsScSmooth.congr hUF ?_ (c1.scPair hUF c2)
    intro p _
    refine Prod.ext rfl ?_
    change Φ.P p.1.1 1 p.2 = Function.invFun (Φ.X.toBase 1) (Φ.P p.1.1 0 (Φ.X.toBase 1 p.2))
    rw [← (Φ.P p.1.1).toBase_comm 1, Function.leftInverse_invFun (Φ.X.toBase_injective 1)]
  idem p hp := by
    refine Prod.ext (D.r.idem _ hp.1) ?_
    change Φ.P (D.r p.1).1 0 (Φ.P p.1.1 0 p.2) = Φ.P p.1.1 0 p.2
    rw [D.fst _ hp.1]
    exact Φ.idem _ (D.rad _ hp.1) _

/-- The points of `K`: `u ∈ O` and `P_{u₁} ξ = ξ`. -/
def p1bgK : Set ((parDom V W) 0 × Φ.X 0) := {p | p.1 ∈ O ∧ Φ.P p.1.1 0 p.2 = p.2}

/-- **`K = R(U ◁ X)`.** -/
theorem p1bg_mem_K_iff (p : (parDom V W) 0 × Φ.X 0) :
    p ∈ p1bgR D '' (D.r.U ×ˢ univ) ↔ p ∈ p1bgK (O := O) (Φ := Φ) := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨p1bg_r_mem_O D hq.1, ?_⟩
    change Φ.P (D.r q.1).1 0 (Φ.P q.1.1 0 q.2) = Φ.P q.1.1 0 q.2
    rw [D.fst _ hq.1]
    exact Φ.idem _ (D.rad _ hq.1) _
  · rintro ⟨h1, h2⟩
    exact ⟨p, ⟨p1bg_mem_O_U D h1, mem_univ _⟩, Prod.ext (p1bg_r_eq_self D h1) h2⟩

lemma p1bg_image_eq : p1bgR D '' (D.r.U ×ˢ univ) = p1bgK (O := O) (Φ := Φ) :=
  Set.ext (p1bg_mem_K_iff D)

lemma p1bg_baseRetract :
    ((p1bgR_isStrongBundleRetraction D).baseRetraction D.r.relOpen).retract = O :=
  D.retract_eq

end Retraction

/-! ## 2. The strong bundle `K → O` -/

section Bundle

variable {W : ScBanach} {O : Set ((parDom V W) 0)} (hO : IsScRetract (parDom V W) (univ ×ˢ univ) O)
  (o₀ : O) (Φ : P1FibFam V)

/-- The total space `ULift K`. -/
abbrev P1bgY : Type 1 := ULift.{1} (p1bgK (O := O) (Φ := Φ))

/-- The projection `K → O`. -/
def p1bgP (y : P1bgY (O := O) Φ) : ULift.{1} O := ULift.up ⟨y.down.1.1, y.down.2.1⟩

lemma continuous_p1bgP : Continuous (p1bgP (O := O) Φ) :=
  continuous_uliftUp.comp (((continuous_fst.comp continuous_subtype_val).comp
    continuous_uliftDown).subtype_mk _)

/-- The fibre over `x`: `P_{x₁}(X₀)`. -/
abbrev p1bgFib (x : ULift.{1} O) : Submodule ℝ (Φ.X 0) := p1fL Φ x.down.1.1

/-- The fibre `p⁻¹(x) ≃ P_{x₁}(X₀)`. -/
def p1bgFibEquiv (x : ULift.{1} O) : (p1bgP (O := O) Φ ⁻¹' {x}) ≃ p1bgFib Φ x where
  toFun y := ⟨y.1.down.1.2, by
    rw [p1f_mem_L]
    have h := y.1.down.2.2
    have hx : y.1.down.1.1 = x.down.1 := congrArg (fun z : ULift.{1} O => z.down.1) y.2
    rwa [hx] at h⟩
  invFun ξ := ⟨ULift.up ⟨(x.down.1, ξ.1), x.down.2, (p1f_mem_L Φ).1 ξ.2⟩, rfl⟩
  left_inv y := by
    have hx : y.1.down.1.1 = x.down.1 := congrArg (fun z : ULift.{1} O => z.down.1) y.2
    exact Subtype.ext (ULift.ext _ _ (Subtype.ext (Prod.ext hx.symm rfl)))
  right_inv _ := rfl

instance p1bgFibAddCommGroup (x : ULift.{1} O) : AddCommGroup (p1bgP (O := O) Φ ⁻¹' {x}) :=
  (p1bgFibEquiv Φ x).addCommGroup

instance p1bgFibModule (x : ULift.{1} O) : Module ℝ (p1bgP (O := O) Φ ⁻¹' {x}) :=
  (p1bgFibEquiv Φ x).module ℝ

lemma isLinearMap_p1bgFib (x : ULift.{1} O) :
    IsLinearMap ℝ fun v : p1bgP (O := O) Φ ⁻¹' {x} => (v.1.down.1 : (parDom V W) 0 × Φ.X 0).2 :=
  ((p1bgFib Φ x).subtype.comp ((p1bgFibEquiv Φ x).linearEquiv ℝ).toLinearMap).isLinear

lemma p1bg_zero_mem_K : ((o₀ : (parDom V W) 0), (0 : Φ.X 0)) ∈ p1bgK (O := O) (Φ := Φ) :=
  ⟨o₀.2, map_zero _⟩

open scoped Classical in
/-- The bundle chart `ULift K → (V ⊕ W) ⊕ X`, the inclusion. -/
def p1bgChartPE : PartialEquiv (P1bgY (O := O) Φ) ((parDom V W) 0 × Φ.X 0) where
  toFun y := y.down.1
  invFun p := if h : p ∈ p1bgK (O := O) (Φ := Φ) then ULift.up ⟨p, h⟩ else
    ULift.up ⟨_, p1bg_zero_mem_K o₀ Φ⟩
  source := univ
  target := p1bgK (O := O) (Φ := Φ)
  map_source' y _ := y.down.2
  map_target' _ _ := mem_univ _
  left_inv' y _ := by simp [y.down.2]
  right_inv' p hp := by simp [hp]

variable {Φ} (D : P1BgBase O Φ)

/-- **The strong bundle chart of `K → O`**: over the chart `ULift O → O`, the strong bundle
retraction `R` on `U ◁ X` and the inclusion `ULift K → U ◁ X`. -/
def p1bgChart : StrongBundleChart (saUPolyR hO o₀) (p1bgP (O := O) Φ) where
  φ := saURetractChart hO o₀
  isChart := (saUPolyR hO o₀).isChart_of_mem (mem_singleton _)
  F := Φ.X
  U := D.r.U
  R := p1bgR D
  relOpen := D.r.relOpen
  isRetraction := p1bgR_isStrongBundleRetraction D
  base_retract := p1bg_baseRetract D
  toPartialEquiv := p1bgChartPE o₀ Φ
  source_eq := preimage_univ.symm
  target_eq := (p1bg_image_eq D).symm
  continuousOn_toFun := (show Continuous fun y : P1bgY (O := O) Φ =>
      (y.down : (parDom V W) 0 × Φ.X 0) from
    continuous_subtype_val.comp continuous_uliftDown).continuousOn
  continuousOn_invFun := by
    classical
    rw [continuousOn_iff_continuous_domRestrict]
    have e : (p1bgK (O := O) (Φ := Φ)).domRestrict (p1bgChartPE o₀ Φ).symm =
        fun y => ULift.up y := by
      funext y
      change (if h : (y : (parDom V W) 0 × Φ.X 0) ∈ p1bgK (O := O) (Φ := Φ) then
        (ULift.up ⟨y, h⟩ : P1bgY (O := O) Φ) else _) = ULift.up y
      rw [dif_pos y.2]
    change Continuous ((p1bgK (O := O) (Φ := Φ)).domRestrict (p1bgChartPE o₀ Φ).symm)
    rw [e]; exact continuous_uliftUp
  covers _ _ := rfl
  fiber_linear x _ := isLinearMap_p1bgFib Φ x

/-- **The strong bundle `K → O`** (Definition 2.6.5 of the book), with its one chart. -/
def p1bgBundle : StrongBundle (saUPolyR hO o₀) (p1bgP (O := O) Φ) where
  continuous := continuous_p1bgP Φ
  surjective x := ⟨ULift.up ⟨(x.down.1, 0), x.down.2, map_zero _⟩, rfl⟩
  banachable x := by
    have : CompleteSpace (p1bgFib Φ x) := (p1f_isClosed_L Φ _).completeSpace_coe
    exact ⟨p1bgFib Φ x, inferInstance, inferInstance, inferInstance,
      ⟨{ toLinearEquiv := (p1bgFibEquiv Φ x).linearEquiv ℝ
         continuous_toFun := (((continuous_snd.comp continuous_subtype_val).comp
            continuous_uliftDown).comp continuous_subtype_val).subtype_mk _
         continuous_invFun := (continuous_uliftUp.comp
            ((continuous_const.prodMk continuous_subtype_val).subtype_mk _)).subtype_mk _ }⟩⟩
  atlas :=
    { charts := {p1bgChart hO o₀ D}
      compatible := by
        rintro c hc c' hc'
        rw [mem_singleton_iff.1 hc, mem_singleton_iff.1 hc']
        exact StrongBundleChart.compatible_self _
      cover := fun _ => ⟨p1bgChart hO o₀ D, mem_singleton _, mem_univ _⟩ }

lemma isChart_p1bgChart : (p1bgBundle hO o₀ D).IsChart (p1bgChart hO o₀ D) :=
  StrongBundle.isChart_of_mem (B := p1bgBundle hO o₀ D) (mem_singleton _)

end Bundle

/-! ## 3. The section `u ↦ (u, g u)` -/

section Sec

variable {W : ScBanach} {O : Set ((parDom V W) 0)} (hO : IsScRetract (parDom V W) (univ ×ˢ univ) O)
  (o₀ : O) {Φ : P1FibFam V} (D : P1BgBase O Φ) {g : (parDom V W) 0 → Φ.X 0}
  (hgK : ∀ x ∈ O, Φ.P x.1 0 (g x) = g x)

/-- **The section** `u ↦ (u, g u)` of `K → O`, for `g` with `P_{u₁} g(u) = g(u)` on `O`. -/
def p1bgSec (x : ULift.{1} O) : P1bgY (O := O) Φ :=
  ULift.up ⟨(x.down.1, g x.down.1), x.down.2, hgK _ x.down.2⟩

lemma p1bgSec_val (x : ULift.{1} O) :
    ((p1bgSec hgK x).down : (parDom V W) 0 × Φ.X 0) = (x.down.1, g x.down.1) := rfl

lemma p1bg_continuous_sec (hg : IsScSmooth D.r.U g) : Continuous (p1bgSec hgK) := by
  have hc : Continuous fun x : ULift.{1} O => g x.down.1 :=
    (hg.isSc1.isSc0.continuousOn_base.mono fun _ hx => p1bg_mem_O_U D hx).comp_continuous
      (continuous_subtype_val.comp continuous_uliftDown) fun x => x.down.2
  exact continuous_uliftUp.comp
    (((continuous_subtype_val.comp continuous_uliftDown).prodMk hc).subtype_mk _)

include hO hgK in
/-- `u ↦ (u, g u)` is an sc-smooth map from the retract `O` to the retract `K`. -/
theorem p1bg_isScSmoothRetractMap (hg : IsScSmooth D.r.U g) :
    IsScSmoothRetractMap (parDom V W) (univ ×ˢ univ) O ((parDom V W).prod Φ.X)
      ((univ ×ˢ univ) ×ˢ univ) (p1bgR D '' (D.r.U ×ˢ univ)) fun v => (v, g v) := by
  refine (isScSmoothRetractMap_iff_exists hO).2 ⟨fun v hv => (p1bg_mem_K_iff D _).2
    ⟨hv, hgK v hv⟩, D.r, D.retract_eq, ?_⟩
  have hD := D.r.isScDomain
  exact D.r.isScSmooth.scPair hD (IsScSmooth.comp hD hD hg D.r.isScSmooth D.r.mapsTo)

/-- **The section is sc-smooth** (Definition 2.6.6 of the book). -/
theorem p1bgSec_isScSmoothSection (hg : IsScSmooth D.r.U g) :
    (p1bgBundle hO o₀ D).IsScSmoothSection (p1bgSec hgK) := by
  classical
  refine ⟨fun x => rfl, MPolyfold.IsScSmoothOn.of_exists_charts isOpen_univ
    (p1bg_continuous_sec D hgK hg).continuousOn fun x _ => ?_⟩
  refine ⟨saURetractChart hO o₀, (p1bgChart hO o₀ D).toMChart (p1bgBundle hO o₀ D).continuous,
    univ, (saUPolyR hO o₀).isChart_of_mem (mem_singleton _),
    (p1bgBundle hO o₀ D).isChart_toMChart (mem_singleton _), isOpen_univ,
    mem_univ x, fun _ _ => ⟨mem_univ _, mem_univ _⟩, fun _ _ => mem_univ _, ?_⟩
  have himg : (saURetractChart hO o₀) '' univ = O := by
    ext v
    constructor
    · rintro ⟨y, -, rfl⟩; exact y.down.2
    · intro hv; exact ⟨ULift.up ⟨v, hv⟩, mem_univ _, rfl⟩
  rw [himg]
  refine (p1bg_isScSmoothRetractMap hO D hgK hg).congr fun v hv => ?_
  have h1 : (saURetractChart hO o₀).toPartialEquiv.symm v = ULift.up ⟨v, hv⟩ := dif_pos hv
  change (v, g v) = ((p1bgSec hgK ((saURetractChart hO o₀).toPartialEquiv.symm v)).down :
    (parDom V W) 0 × Φ.X 0)
  rw [h1]
  rfl

/-- **The section is regularizing** (Definition 3.1.16 (2) of the book), from Proposition 4.7
for `g` on `U`. -/
theorem p1bgSec_regularizing (h47 : Prop_4_7 D.r.U g) (m : ℕ) (x : ULift.{1} O)
    (hx : x ∈ (saUPolyR hO o₀).levelSet m)
    (hfx : p1bgSec hgK x ∈ (p1bgBundle hO o₀ D).doubleLevel m (m + 1)) :
    x ∈ (saUPolyR hO o₀).levelSet (m + 1) := by
  have hc : (saUPolyR hO o₀).IsChart (saURetractChart hO o₀) :=
    (saUPolyR hO o₀).isChart_of_mem (mem_singleton _)
  rw [(saUPolyR hO o₀).mem_levelSet_iff hc (mem_univ x)] at hx ⊢
  obtain ⟨z, hz⟩ := hx
  have hz' : (parDom V W).toBase m z = x.down.1 := hz
  have h2 := (hfx (p1bgChart hO o₀ D) (mem_singleton _) (mem_univ _)).2
  change g x.down.1 ∈ range (Φ.X.toBase (m + 1)) at h2
  have hzU : z ∈ (parDom V W).lvlSet D.r.U m := by
    show (parDom V W).toBase m z ∈ D.r.U
    rw [hz']; exact p1bg_mem_O_U D x.down.2
  have h3 := h47.2 m z hzU (by rw [hz']; exact h2)
  rw [hz'] at h3
  exact h3

/-- **Proposition 4.7 for the section** (first part, Definition 3.1.16 (1), (2) of the book). -/
theorem p1bg_prop_4_7_section (h47 : Prop_4_7 D.r.U g) :
    Prop_4_7_section (p1bgBundle hO o₀ D) (p1bgSec hgK) :=
  ⟨p1bgSec_isScSmoothSection hO o₀ D hgK h47.1, p1bgSec_regularizing hO o₀ D hgK h47⟩

end Sec

/-! ## 4. The chart re-centred at a smooth point, and the filled version -/

section Centred

/-- Transport of a kernel isomorphism along equalities of the operators. -/
theorem p1bg_kerEquiv_congr {M N : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup N] [NormedSpace ℝ N] {A A' : M →L[ℝ] M} {B B' : N →L[ℝ] N}
    {L L' : M →L[ℝ] N} (hA : A = A') (hB : B = B') (hL : L = L')
    (h : ∃ Ψ : LinearMap.ker (A' : M →ₗ[ℝ] M) ≃L[ℝ] LinearMap.ker (B' : N →ₗ[ℝ] N),
      ∀ v, (Ψ v : N) = L' (v : M)) :
    ∃ Ψ : LinearMap.ker (A : M →ₗ[ℝ] M) ≃L[ℝ] LinearMap.ker (B : N →ₗ[ℝ] N),
      ∀ v, (Ψ v : N) = L (v : M) := by
  subst hA hB hL; exact h

variable {W : ScBanach} {O : Set ((parDom V W) 0)} {Φ : P1FibFam V} (D : P1BgBase O Φ)
  (g : (parDom V W) 0 → Φ.X 0) (e : (parDom V W) 0)

/-- **The hypotheses at a smooth point `e` of `O`** (memoir Propositions 4.7, 4.23, 4.25 and the
conditions (2), (3) of a filled version, Definition 3.1.4 of the book), in the coordinates
`v ↦ v + e`, on `U − e`. -/
structure P1BgPoint : Prop where
  /-- Near `e`, a point `y ∈ U` with `P_{y₁} g(y) = g(y)` lies in `O` (it is fixed by `r`). -/
  fixed : ∀ᶠ y in 𝓝 e, y ∈ D.r.U → Φ.P y.1 0 (g y) = g y → D.r y = y
  /-- The linearization at `0` of `v ↦ [1 − P_{(v+e)₁}] g(v + e)`, on the kernel of the
  linearization of `v ↦ r(v + e) − e`, is a topological linear isomorphism onto `ker P_{e₁}`. -/
  kerEquiv : ∃ Ψ : LinearMap.ker ((scDeriv ((fun v => v + e) ⁻¹' D.r.U)
      (fun v => D.r (v + e) - e) (0 : (parDom V W) 1) : (parDom V W) 0 →L[ℝ] (parDom V W) 0) :
        (parDom V W) 0 →ₗ[ℝ] (parDom V W) 0) ≃L[ℝ]
      LinearMap.ker ((Φ.P e.1 0 : Φ.X 0 →L[ℝ] Φ.X 0) : Φ.X 0 →ₗ[ℝ] Φ.X 0),
    ∀ v, (Ψ v : Φ.X 0) = scDeriv ((fun v => v + e) ⁻¹' D.r.U)
      (fun v => g (v + e) - Φ.P (v + e).1 0 (g (v + e))) 0 (v : (parDom V W) 0)
  /-- Propositions 4.7, 4.23, 4.25 for `v ↦ g(v + e)` on `U − e`, with the splittings of
  `memoir_proposition_4_8_of_4_23`. -/
  coord : ∃ (A H : Submodule ℝ ((parDom V W) 0))
      (h47 : Prop_4_7 ((fun v => v + e) ⁻¹' D.r.U) fun v => g (v + e)),
    Prop_4_23 ((fun v => v + e) ⁻¹' D.r.U) (fun v => g (v + e)) A H h47.1 ∧
      Prop_4_25 ((fun v => v + e) ⁻¹' D.r.U) (fun v => g (v + e)) A H ∧
      (parDom V W).IsScSplitting A H ∧ FiniteDimensional ℝ A ∧
      ∃ B' X' : Submodule ℝ ((parDom V W) 0), (parDom V W).IsScSplitting B' X' ∧
        FiniteDimensional ℝ B' ∧ A ≤ B' ∧ X' ≤ H ∧
        LinearMap.ker (scDeriv ((fun v => v + e) ⁻¹' D.r.U) (fun v => g (v + e)) 0 :
          (parDom V W) 0 →ₗ[ℝ] Φ.X 0) ≤ B'

variable {g e} (hO : IsScRetract (parDom V W) (univ ×ˢ univ) O) (o₀ : O)

/-- The presentation of `C = univ ×ˢ univ` with no corner coordinates. -/
abbrev p1bgT (W : ScBanach) : ScIso (parDom V W) ((ScBanach.const (Fin 0 → ℝ)).prod (parDom V W)) :=
  TrivialBundle.univPres (parDom V W)

lemma p1bg_hT : (p1bgChart hO o₀ D).φ.model.C =
    (p1bgT W) 0 ⁻¹' quadrant 0 (parDom V W) 0 := by
  change (univ ×ˢ univ : Set ((parDom V W) 0)) = _
  rw [univ_prod_univ]
  exact TrivialBundle.univ_eq_univPres (parDom V W)

lemma p1bg_nbhd (e : (parDom V W) 0) : recentreNbhd (p1bgT (V := V) W) e = univ :=
  eq_univ_of_forall fun _ i => i.elim0

variable (he : e ∈ (parDom V W).smooth)

/-- **The strong bundle chart re-centred at `e`** (Definition 2.5.1 of the book). -/
abbrev p1bgCe : StrongBundleChart (saUPolyR hO o₀) (p1bgP (O := O) Φ) :=
  (p1bgChart hO o₀ D).recentre (p1bgT W) (p1bg_hT D hO o₀) e he

/-- The domain `U_e` of the re-centred chart, as a subset of `V ⊕ W`. -/
def p1bgUe : Set ((parDom V W) 0) := (p1bgCe D hO o₀ he).U

/-- The strong bundle retraction `R_e(u, ξ) = (r(u + e) − e, P_{(u+e)₁} ξ)` of the re-centred
chart. -/
def p1bgRe : (parDom V W) 0 × Φ.X 0 → (parDom V W) 0 × Φ.X 0 := (p1bgCe D hO o₀ he).R

/-- The partial quadrant of the re-centred chart. -/
def p1bgCC : Set ((parDom V W) 0) := (p1bgCe D hO o₀ he).φ.model.C

lemma p1bgUe_relOpen : IsRelOpenInQuadrant (parDom V W) (p1bgCC D hO o₀ he) (p1bgUe D hO o₀ he) :=
  (p1bgCe D hO o₀ he).relOpen

lemma p1bgRe_isStrongBundleRetraction :
    IsStrongBundleRetraction (E := parDom V W) (F := Φ.X) (p1bgUe D hO o₀ he) (p1bgRe D hO o₀ he) :=
  (p1bgCe D hO o₀ he).isRetraction

lemma p1bg_mem_Ue {v : (parDom V W) 0} : v ∈ p1bgUe D hO o₀ he ↔ v + e ∈ D.r.U := by
  have hG : ∀ w, w ∈ recentreNbhd (p1bgT (V := V) W) e := fun w => by
    rw [p1bg_nbhd]; exact mem_univ w
  exact ⟨fun hv => hv.1.1, fun hv => ⟨⟨hv, hG _⟩, hG _⟩⟩

lemma p1bg_Ue_eq : p1bgUe D hO o₀ he = (fun v => v + e) ⁻¹' D.r.U :=
  Set.ext fun _ => p1bg_mem_Ue D hO o₀ he

lemma p1bg_isOpen_Ue : IsOpen ((fun v : (parDom V W) 0 => v + e) ⁻¹' D.r.U) :=
  D.isOpen.preimage (continuous_id.add continuous_const)

lemma p1bg_rRe (y : (parDom V W) 0) : r (p1bgRe D hO o₀ he) y = D.r (y + e) - e := rfl

lemma p1bg_ρRe (u : (parDom V W) 0) (ξ : Φ.X 0) :
    ρ (p1bgRe D hO o₀ he) u ξ = Φ.P (u + e).1 0 ξ := rfl

lemma p1bg_CC_eq : p1bgCC D hO o₀ he = univ :=
  eq_univ_of_forall fun v i _ =>
    coord_nonneg (p1bg_hT D hO o₀) (show v ∈ (univ ×ˢ univ : Set ((parDom V W) 0)) from
      ⟨mem_univ _, mem_univ _⟩) i

variable {D}

lemma p1bg_zero_mem_Ue (heO : e ∈ O) : (0 : (parDom V W) 0) ∈ p1bgUe D hO o₀ he :=
  (p1bg_mem_Ue D hO o₀ he).2 (by rw [zero_add]; exact p1bg_mem_O_U D heO)

lemma p1bg_zero_mem_O (heO : e ∈ O) :
    (0 : (parDom V W) 0) ∈ r (p1bgRe D hO o₀ he) '' p1bgUe D hO o₀ he := by
  refine ⟨0, p1bg_zero_mem_Ue hO o₀ he heO, ?_⟩
  rw [p1bg_rRe, zero_add, p1bg_r_eq_self D heO, sub_self]

lemma p1bg_fill_smooth (hg : IsScSmooth D.r.U g) :
    IsScSmooth D.r.U fun x => g x - Φ.P x.1 0 (g x) := by
  have hD := D.r.isScDomain
  have hpair : IsScSmooth (E := parDom V W) (F := parDom V Φ.X) D.r.U fun x => (x.1, g x) :=
    (((ScBanach.const V).prodFstOp W).isScSmooth hD).scPair hD hg
  exact hg.sub hD (IsScSmooth.comp hD isScDomain_parU Φ.smooth hpair
    fun x hx => show ‖x.1‖ < Φ.r from D.rad x hx)

variable (hgK : ∀ x ∈ O, Φ.P x.1 0 (g x) = g x)

variable (D) in
/-- The principal part of the section in the re-centred chart. -/
def p1bgPe : (parDom V W) 0 → Φ.X 0 := (p1bgCe D hO o₀ he).principal (p1bgSec hgK)

variable (D) in
/-- **The principal part on `O − e`**: `v ↦ g(v + e)`. -/
lemma p1bgPe_apply {v : (parDom V W) 0} (hv : v + e ∈ O) : p1bgPe D hO o₀ he hgK v = g (v + e) := by
  have h1 : (saURetractChart hO o₀).toPartialEquiv.symm (v + e) = ULift.up ⟨_, hv⟩ := dif_pos hv
  change ((p1bgChart hO o₀ D) (p1bgSec hgK ((saURetractChart hO o₀).toPartialEquiv.symm
    (v + e)))).2 = g (v + e)
  rw [h1]
  rfl

/-- **The filled version at a smooth point `e`**: `v ↦ g(v + e)` is sc-smooth on `U − e` and
fills the principal part of the section in the chart re-centred at `e` (Definition 3.1.4 of the
book): (1) since the section is `(u, g u)` on `O`; (2) and (3) from `P1BgPoint`. -/
theorem p1bg_isFilledVersion (hg : IsScSmooth D.r.U g) (heO : e ∈ O) (hpt : P1BgPoint D g e) :
    IsFilledVersion (p1bgUe_relOpen D hO o₀ he) (p1bgRe_isStrongBundleRetraction D hO o₀ he)
      (p1bg_zero_mem_Ue hO o₀ he heO) (p1bgPe D hO o₀ he hgK) fun v => g (v + e) := by
  have hUeq := p1bg_Ue_eq D hO o₀ he
  have hcD : IsScDomain (parDom V W) (p1bgUe D hO o₀ he) :=
    (p1bgUe_relOpen D hO o₀ he).isScDomain
  have hmaps : MapsTo (fun v : (parDom V W) 0 => v + e) (p1bgUe D hO o₀ he) D.r.U :=
    fun v hv => (p1bg_mem_Ue D hO o₀ he).1 hv
  have hUe := p1bg_isOpen_Ue (D := D) (e := e)
  have hUeD : IsScDomain (parDom V W) ((fun v => v + e) ⁻¹' D.r.U) :=
    (relOpen_of_isOpen hUe).isScDomain
  have hmaps' : MapsTo (fun v : (parDom V W) 0 => v + e) ((fun v => v + e) ⁻¹' D.r.U) D.r.U :=
    fun _ hv => hv
  have hk := p1bg_fill_smooth (D := D) hg
  have hRR := p1bgRe_isStrongBundleRetraction D hO o₀ he
  have hρr : ∀ y ∈ p1bgUe D hO o₀ he,
      ρ (p1bgRe D hO o₀ he) (r (p1bgRe D hO o₀ he) y) (g (y + e)) =
        Φ.P (y + e).1 0 (g (y + e)) := fun y hy => by
    rw [p1bg_ρRe, p1bg_rRe, sub_add_cancel, D.fst _ (hmaps hy)]
  have hc1 : IsSc1 (p1bgUe D hO o₀ he) fun y =>
      g (y + e) - ρ (p1bgRe D hO o₀ he) (r (p1bgRe D hO o₀ he) y) (g (y + e)) :=
    (IsScSmooth.comp hcD D.r.isScDomain hk (isScSmooth_add_const he hcD)
      hmaps).isSc1.congr fun y hy => by
      change g (y + e) - Φ.P (y + e).1 0 (g (y + e)) = _
      rw [hρr y hy]
  refine ⟨IsScSmooth.comp hcD D.r.isScDomain hg (isScSmooth_add_const he hcD) hmaps,
    ⟨?_, ?_, hc1, ?_⟩⟩
  · -- (1)
    refine Eventually.of_forall fun x hx => ?_
    obtain ⟨u, hu, rfl⟩ := hx
    refine p1bgPe_apply D hO o₀ he hgK ?_
    rw [p1bg_rRe, sub_add_cancel]
    exact p1bg_r_mem_O D (hmaps hu)
  · -- (2)
    have ht : Tendsto (fun v : (parDom V W) 0 => v + e) (𝓝 0) (𝓝 e) :=
      (continuous_id.add continuous_const).tendsto' 0 e (zero_add e)
    filter_upwards [ht.eventually hpt.fixed] with y hy hyU hfix
    have hyU' := hmaps hyU
    have hfix' : Φ.P (y + e).1 0 (g (y + e)) = g (y + e) := by
      rw [← hρr y hyU]; exact hfix.symm
    have hr := hy hyU' hfix'
    refine ⟨y, hyU, ?_⟩
    rw [p1bg_rRe, hr, add_sub_cancel_right]
  · -- (3)
    have hDr : scDeriv (p1bgUe D hO o₀ he) (r (p1bgRe D hO o₀ he)) (0 : (parDom V W) 1) =
        scDeriv ((fun v => v + e) ⁻¹' D.r.U) (fun v => D.r (v + e) - e) 0 := by
      rw [hUeq]; rfl
    have hρ : ρCLM hRR (p1bg_zero_mem_Ue hO o₀ he heO) = Φ.P e.1 0 :=
      ContinuousLinearMap.ext fun k =>
        show Φ.P ((0 : (parDom V W) 0) + e).1 0 k = Φ.P e.1 0 k by rw [zero_add]
    have hk1 : IsSc1 ((fun v => v + e) ⁻¹' D.r.U)
        (fun v => g (v + e) - Φ.P (v + e).1 0 (g (v + e))) :=
      (IsScSmooth.comp hUeD D.r.isScDomain hk (isScSmooth_add_const he hUeD) hmaps').isSc1
    have h0l : (0 : (parDom V W) 1) ∈ (parDom V W).lvlSet (p1bgUe D hO o₀ he) 1 := by
      rw [ScBanach.mem_lvlSet, map_zero]; exact p1bg_zero_mem_Ue hO o₀ he heO
    have hL : scDeriv (p1bgUe D hO o₀ he) (fun y =>
        g (y + e) - ρ (p1bgRe D hO o₀ he) (r (p1bgRe D hO o₀ he) y) (g (y + e)))
        (0 : (parDom V W) 1) = scDeriv ((fun v => v + e) ⁻¹' D.r.U)
          (fun v => g (v + e) - Φ.P (v + e).1 0 (g (v + e))) 0 :=
      scDeriv_eq_of_eqOn_relOpen (p1bgUe_relOpen D hO o₀ he) hc1 hk1 subset_rfl
        (fun v hv => hmaps hv) (fun y hy => by simp only; rw [hρr y hy]) h0l
    exact p1bg_kerEquiv_congr hDr hρ hL hpt.kerEquiv

end Centred

/-! ## 5. `ChartProps` at every smooth point, and the Fredholm property -/

section Main

variable {W : ScBanach} {O : Set ((parDom V W) 0)} (hO : IsScRetract (parDom V W) (univ ×ˢ univ) O)
  (o₀ : O) {Φ : P1FibFam V} (D : P1BgBase O Φ) {g : (parDom V W) 0 → Φ.X 0}
  (hgK : ∀ x ∈ O, Φ.P x.1 0 (g x) = g x)

/-- **`ChartProps` at a smooth point** (memoir Propositions 4.7, 4.23, 4.25 in an interior chart):
in the chart re-centred at the point, with filled version `v ↦ g(v + e)`. -/
theorem p1bg_chartProps (hg : IsScSmooth D.r.U g)
    (hpt : ∀ e ∈ O, e ∈ (parDom V W).smooth → P1BgPoint D g e) (x₀ : ULift.{1} O)
    (hx₀ : x₀ ∈ (saUPolyR hO o₀).smoothSet) :
    ChartProps (B := p1bgBundle hO o₀ D) (p1bgSec hgK) x₀ := by
  obtain ⟨⟨e, heO⟩⟩ := x₀
  have hc : (saUPolyR hO o₀).IsChart (saURetractChart hO o₀) :=
    (saUPolyR hO o₀).isChart_of_mem (mem_singleton _)
  have he : e ∈ (parDom V W).smooth := (MPolyfold.mem_smoothSet_iff hc (mem_univ _)).1 hx₀
  obtain ⟨A, H, h47, h423, h425, hAH, hA, B', X', hBX, hB', hAB, hXH, hker⟩ :=
    (hpt e heO he).coord
  have hfv := p1bg_isFilledVersion hO o₀ he hgK hg heO (hpt e heO he)
  have hUeq := p1bg_Ue_eq D hO o₀ he
  have hcD : IsScDomain (parDom V W) (p1bgUe D hO o₀ he) :=
    (p1bgUe_relOpen D hO o₀ he).isScDomain
  have hsub : p1bgUe D hO o₀ he ⊆ (fun v => v + e) ⁻¹' D.r.U := hUeq.le
  have h47' := h47.of_subset hcD hsub
  have h423' := h423.of_subset hcD hsub h47.1
  have h425' := h425.of_subset hcD hsub h47.1.isSc1
  have hker' : LinearMap.ker (scDeriv (p1bgUe D hO o₀ he) (fun v => g (v + e))
      (0 : (parDom V W) 1) : (parDom V W) 0 →ₗ[ℝ] Φ.X 0) ≤ B' := by
    have h : scDeriv (p1bgUe D hO o₀ he) (fun v => g (v + e)) (0 : (parDom V W) 1) =
        scDeriv ((fun v => v + e) ⁻¹' D.r.U) (fun v => g (v + e)) 0 := by rw [hUeq]
    rw [h]; exact hker
  have hopen : IsOpen (p1bgUe D hO o₀ he) := by rw [hUeq]; exact p1bg_isOpen_Ue D
  have hint : (0 : (parDom V W) 0) ∈ interior (p1bgCC D hO o₀ he) := by
    rw [p1bg_CC_eq, interior_univ]; exact mem_univ _
  refine ⟨p1bgCe D hO o₀ he, (isChart_p1bgChart hO o₀ D).recentre _ _ _ he,
    MChart.mem_recentre_source (saURetractChart hO o₀) (p1bgT W) (p1bg_hT D hO o₀) e he
      (mem_univ _) rfl,
    MChart.recentre_apply_self (saURetractChart hO o₀) (p1bgT W) (p1bg_hT D hO o₀) e he rfl,
    p1bg_zero_mem_Ue hO o₀ he heO, hopen,
    fun v : (parDom V W) 0 => g (v + e), hfv.isFilling2021 (p1bg_zero_mem_O hO o₀ he heO), A, H,
    h47', h423', h425', hAH, ?_, B', X', hBX, ?_, hAB, hXH, hker', hint⟩
  · exact hA
  · exact hB'

/-- **The section `u ↦ (u, g u)` is sc-Fredholm, with tame germs** (memoir Theorem 4.6 on the
chart, through `isScFredholmSection_of_chartProps`), when `g` has Proposition 4.7 on `U` and the
hypotheses `P1BgPoint` hold at every smooth point of `O`. -/
theorem p1bg_isScFredholmSectionTame (h47 : Prop_4_7 D.r.U g)
    (hpt : ∀ e ∈ O, e ∈ (parDom V W).smooth → P1BgPoint D g e) :
    (p1bgBundle hO o₀ D).IsScFredholmSection (p1bgSec hgK) ∧
      (p1bgBundle hO o₀ D).IsScFredholmSectionTame (p1bgSec hgK) :=
  isScFredholmSection_of_chartProps (p1bg_prop_4_7_section hO o₀ D hgK h47)
    fun x₀ hx₀ => p1bg_chartProps hO o₀ D hgK h47.1 hpt x₀ hx₀

/-- **Orientations of the section** (B1 on a chart with a contraction, `GWMemoir.P1OrNChart`):
with the hypotheses of `p1on_retract_exists_sectionOr`, every orientation of the linearization at
the centre `o₀ = 0` extends to an orientation of the section `u ↦ (u, g u)`. -/
theorem p1bg_exists_sectionOr (hW : QuadDominated (W 0)) (hS : P1onScaleStable O)
    (h00 : (o₀ : (parDom V W) 0) = 0) (h47 : Prop_4_7 D.r.U g)
    (hpt : ∀ e ∈ O, e ∈ (parDom V W).smooth → P1BgPoint D g e)
    (a : Orx (p1bgSec hgK)
      (p1bg_isScFredholmSectionTame hO o₀ D hgK h47 hpt).2.toIsScFredholmSection
      (ULift.up o₀) (p1on_up_mem_smoothSet hO o₀ h00)) :
    ∃ o : ∀ y (hy : y ∈ (saUPolyR hO o₀).smoothSet), Orx (p1bgSec hgK)
        (p1bg_isScFredholmSectionTame hO o₀ D hgK h47 hpt).2.toIsScFredholmSection y hy,
      P1onIsSectionOr (p1bg_isScFredholmSectionTame hO o₀ D hgK h47 hpt).2 o ∧
        o (ULift.up o₀) (p1on_up_mem_smoothSet hO o₀ h00) = a :=
  p1on_retract_exists_sectionOr hO o₀ hW hS h00
    (p1bg_isScFredholmSectionTame hO o₀ D hgK h47 hpt).2 a

end Main

end GWMemoir
