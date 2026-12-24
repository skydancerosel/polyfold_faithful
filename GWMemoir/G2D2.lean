import GWMemoir.G2D1
import GWMemoir.G2C1
import Polyfold.Chapter10.StrongBundleEquivalence
import Polyfold.Chapter17.Subpolyfold

/-!
# Pull-backs of the bundle over the disc of gluing parameters, with group actions

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (p. 96), read through the
2021 book, Definition 2.6.1, Proposition 2.6.8, Definitions 8.10 and 17.7.1.

`K_D → D` is the strong bundle of `GWMemoir.GwIsoFormBun`, with fibre `P_a(X)` over `a ∈ D`.  Let
`O` be an M-polyfold with an sc-smooth map `a : O → D`.

* `g2dSc F`: the sc-Banach space `F` as an M-polyfold; `g2d_smooth_pair`, `g2d_smooth_comp`,
  `g2d_smooth_of_chart`: maps into it and into M-polyfolds with one global chart.
* **`g2dB`**: the strong bundle `a^* K_D → O`, `{(q, ξ) : P_{a(q)} ξ = ξ}`.
* `g2d_toK`, `g2d_toK1`: maps into its total space, on `Y[0]` and on `Y[1]`.
* `g2dMap`; **`g2d_locIso`**: let `f : U → U'` be an sc-diffeomorphism between open sets of `O` and
  `O'`, and let `T_b`, `T'_b : X → X` be families of sc-operators depending sc-smoothly on a
  parameter `b ∈ ℂ`, which are inverse to each other between the fibres.  Then
  `(q, ξ) ↦ (f(q), T_{b(q)} ξ)` is a local strong bundle isomorphism (`MBLocIso`): on `Y[0]` and on
  `Y[1]`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle
open Polyfold.GCT BasicConstruction

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. An sc-Banach space as an M-polyfold -/

section Sc

/-- The identity chart of an sc-Banach space. -/
def g2dScChart (F : ScBanach) : MChart (F 0) where
  model := ⟨F, univ, univ, isScRetract_univ F⟩
  toPartialEquiv := PartialEquiv.refl _
  isOpen_source := isOpen_univ
  target_eq := rfl
  continuousOn_toFun := continuousOn_id
  continuousOn_invFun := continuousOn_id

/-- **The sc-Banach space `F` as an M-polyfold.** -/
def g2dSc (F : ScBanach) : MPolyfold (F 0) where
  atlas :=
    { charts := {g2dScChart F}
      compatible := fun φ hφ ψ hψ => by
        rw [mem_singleton_iff.1 hφ, mem_singleton_iff.1 hψ]; exact MChart.compatible_self _
      cover := fun _ => ⟨g2dScChart F, mem_singleton _, mem_univ _⟩ }

lemma g2dSc_isChart (F : ScBanach) : (g2dSc F).IsChart (g2dScChart F) :=
  (g2dSc F).isChart_of_mem (mem_singleton _)

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {Q : MPolyfold Y}
  {F F₁ F₂ F' : ScBanach}

/-- An sc-smooth map on an open set of `F`, as a map of M-polyfolds. -/
theorem g2d_smooth_of {B : Set (F 0)} (hB : IsOpen B) {h : F 0 → F' 0}
    (hh : IsScSmooth (E := F) (F := F') B h) : (g2dSc F).IsScSmoothOn (g2dSc F') h B := by
  have hc : ContinuousOn h B := hh.isSc1.isSc0.continuousOn_base
  refine MPolyfold.IsScSmoothOn.of_exists_charts hB hc fun x hx =>
    ⟨g2dScChart F, g2dScChart F', B, g2dSc_isChart F, g2dSc_isChart F', hB, hx,
      fun y hy => ⟨hy, mem_univ _⟩, fun _ _ => mem_univ _, ⟨fun _ _ => mem_univ _, fun R hR => ?_⟩⟩
  have e : R.retract = B := by
    rw [hR]
    exact image_id B
  exact IsScSmooth.comp R.isScDomain
    (by have := (isScDomain_univ F).inter_isOpen hB; rwa [univ_inter] at this) hh R.isScSmooth
    fun y hy => e ▸ R.apply_mem_retract hy

/-- Constant maps into a finite-dimensional space are sc-smooth. -/
theorem g2d_smooth_const (PX : MPolyfold X) (c : ℂ) :
    PX.IsScSmoothMap (g2dSc (ScBanach.const ℂ)) fun _ => c :=
  MPolyfold.isScSmoothMap_const_of_smoothSet (mem_iInter.2 fun m =>
    ((g2dSc (ScBanach.const ℂ)).mem_levelSet_iff (g2dSc_isChart _) (mem_univ _)).2
      ⟨c, ScBanach.const_toBase _ m _⟩)

/-- **Pairs** of sc-smooth maps into sc-Banach spaces. -/
theorem g2d_smooth_pair {U : Set X} {g₁ : X → F₁ 0} {g₂ : X → F₂ 0}
    (h₁ : PX.IsScSmoothOn (g2dSc F₁) g₁ U) (h₂ : PX.IsScSmoothOn (g2dSc F₂) g₂ U) :
    PX.IsScSmoothOn (g2dSc (F₁.prod F₂)) (fun x => (g₁ x, g₂ x)) U := by
  refine MPolyfold.IsScSmoothOn.of_exists_charts h₁.isOpen
    (h₁.continuousOn.prodMk h₂.continuousOn) fun x hx => ?_
  obtain ⟨φ, hφ, hxφ⟩ := PX.exists_isChart_mem_source x
  have hV : IsOpen (U ∩ φ.source) := h₁.isOpen.inter φ.isOpen_source
  have k₁ := h₁.smooth φ (g2dScChart F₁) hφ (g2dSc_isChart F₁) (U ∩ φ.source) hV
    (fun _ h => h) fun _ _ => mem_univ _
  have k₂ := h₂.smooth φ (g2dScChart F₂) hφ (g2dSc_isChart F₂) (U ∩ φ.source) hV
    (fun _ h => h) fun _ _ => mem_univ _
  exact ⟨φ, g2dScChart _, U ∩ φ.source, hφ, g2dSc_isChart _, hV, ⟨hx, hxφ⟩, fun _ h => h,
    fun _ _ => mem_univ _, k₁.scPair k₂ fun _ _ => mem_univ _⟩

/-- **Composition** with an sc-smooth map on an open set of an sc-Banach space. -/
theorem g2d_smooth_comp {U : Set X} {g : X → F 0} (hg : PX.IsScSmoothOn (g2dSc F) g U)
    {B : Set (F 0)} (hB : IsOpen B) {h : F 0 → F' 0} (hh : IsScSmooth (E := F) (F := F') B h)
    (hm : MapsTo g U B) : PX.IsScSmoothOn (g2dSc F') (h ∘ g) U :=
  MPolyfold.IsScSmoothOn.comp (g2d_smooth_of hB hh) hg hm

/-- Composition with an sc-operator. -/
theorem g2d_smooth_op {U : Set X} {g : X → F 0} (hg : PX.IsScSmoothOn (g2dSc F) g U)
    (T : ScOperator F F') : PX.IsScSmoothOn (g2dSc F') (fun x => T 0 (g x)) U :=
  g2d_smooth_comp hg isOpen_univ (T.isScSmooth (isScDomain_univ _)) (mapsTo_univ _ _)

/-- **Maps into an M-polyfold with a global chart `ψ`**: `g` is sc-smooth when `ψ ∘ g` is. -/
theorem g2d_smooth_of_chart {ψ : MChart Y} (hψ : Q.IsChart ψ) (hs : ψ.source = univ) {U : Set X}
    {g : X → Y} (hg : PX.IsScSmoothOn (g2dSc ψ.model.E) (fun x => ψ (g x)) U) :
    PX.IsScSmoothOn Q g U := by
  have hmem : ∀ y, y ∈ ψ.source := fun y => hs ▸ mem_univ y
  have hc : ContinuousOn g U := by
    have h := ψ.continuousOn_invFun.comp hg.continuousOn
      fun x _ => ψ.mapsTo_model _ (hmem (g x))
    exact h.congr fun x _ => (ψ.symm_apply_apply (hmem (g x))).symm
  refine MPolyfold.IsScSmoothOn.of_exists_charts hg.isOpen hc fun x hx => ?_
  obtain ⟨φ, hφ, hxφ⟩ := PX.exists_isChart_mem_source x
  have hV : IsOpen (U ∩ φ.source) := hg.isOpen.inter φ.isOpen_source
  have k := hg.smooth φ (g2dScChart _) hφ (g2dSc_isChart _) (U ∩ φ.source) hV
    (fun _ h => h) fun _ _ => mem_univ _
  exact ⟨φ, ψ, U ∩ φ.source, hφ, hψ, hV, ⟨hx, hxφ⟩, fun _ h => h, fun _ _ => hmem _,
    ⟨fun z _ => ψ.mapsTo_model _ (hmem _), k.comp_isScSmooth⟩⟩

/-- A global chart is sc-smooth. -/
theorem g2d_smooth_chart {ψ : MChart Y} (hψ : Q.IsChart ψ) (hs : ψ.source = univ) :
    Q.IsScSmoothMap (g2dSc ψ.model.E) fun y => ψ y := by
  have hmem : ∀ y, y ∈ ψ.source := fun y => hs ▸ mem_univ y
  refine MPolyfold.IsScSmoothOn.of_exists_charts isOpen_univ
    (hs ▸ ψ.continuousOn_toFun) fun y _ =>
    ⟨ψ, g2dScChart _, univ, hψ, g2dSc_isChart _, isOpen_univ, mem_univ _,
      fun z _ => ⟨mem_univ _, hmem z⟩, fun _ _ => mem_univ _,
      ⟨fun _ _ => mem_univ _, fun R hR => ?_⟩⟩
  refine R.isScSmooth.congr R.isScDomain fun z hz => ?_
  have h1 : R z ∈ ψ '' univ := hR ▸ R.apply_mem_retract hz
  exact (ψ.apply_symm_apply (ψ.image_subset_model (fun z _ => hmem z) h1)).symm

end Sc

/-! ## 2. The pull-back bundle `a^* K_D` -/

section Bun

variable (Φ : GwIsoFormFam)

local notation "BD" => gwIsoFB_bundleD Φ
local notation "PD" => gwIsoFB_pD Φ

/-- The inclusion `D → ℂ` is sc-smooth. -/
theorem g2d_smooth_val : (gwIsoFB_PD Φ).IsScSmoothMap (g2dSc (ScBanach.const ℂ))
    fun d => d.down.1 :=
  g2d_smooth_chart (ψ := saURetractChart (gwIsoFB_D_relOpen Φ).isScRetract (gwIsoFB_d0 Φ))
    ((gwIsoFB_PD Φ).isChart_of_mem (mem_singleton _)) rfl

/-- A map into `D` is sc-smooth when it is as a map into `ℂ`. -/
theorem g2d_toD {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    {PX : MPolyfold X} {U : Set X} {g : X → ULift.{1} (gwIsoFB_D Φ)}
    (hg : PX.IsScSmoothOn (g2dSc (ScBanach.const ℂ)) (fun x => (g x).down.1) U) :
    PX.IsScSmoothOn (gwIsoFB_PD Φ) g U :=
  g2d_smooth_of_chart (ψ := saURetractChart (gwIsoFB_D_relOpen Φ).isScRetract (gwIsoFB_d0 Φ))
    ((gwIsoFB_PD Φ).isChart_of_mem (mem_singleton _)) rfl hg

/-- A map into `K_D[0]` is sc-smooth when `(d, ξ)` is. -/
theorem g2d_toKD {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    {PX : MPolyfold X} {U : Set X} {g : X → gwIsoFB_KD Φ}
    (hg : PX.IsScSmoothOn (g2dSc ((ScBanach.const ℂ).prod Φ.X))
      (fun x => ((g x).1.1.down.1, (g x).1.2)) U) :
    PX.IsScSmoothOn (BD).toMPolyfold0 g U :=
  g2d_smooth_of_chart (ψ := (gwIsoFB_chart Φ).toMChart (BD).continuous)
    ((BD).isChart_toMChart (gwIsoFB_chart_mem Φ)) rfl hg

/-- The point of `K_D[1]`. -/
def g2dKDpt : (BD).One := (BD).oneMk (gwIsoFB_k0 Φ)
  (((BD).mem_oneSet_iff (gwIsoFB_chart_mem Φ) (mem_univ _)).2 ⟨0, map_zero _⟩)

/-- The coordinate `ξ ∈ X¹` of a point of `K_D[1]`. -/
def g2dKDx (u : (BD).One) : Φ.X.shift 0 := ((gwIsoFB_chart Φ).liftOne ((BD).oneVal u)).2

lemma g2dKDx_val (u : (BD).One) : Φ.X.toBase 1 (g2dKDx Φ u) = ((BD).oneVal u).1.2 :=
  congrArg Prod.snd ((gwIsoFB_chart Φ).toBase_liftOne
    (((BD).mem_oneSet_iff (gwIsoFB_chart_mem Φ) (mem_univ _)).1 ((BD).oneVal_mem u)))

/-- A map into `K_D[1]` is sc-smooth when `(d, ξ)`, `ξ ∈ X¹`, is. -/
theorem g2d_toKD1 {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    {PX : MPolyfold X} {U : Set X} {g : X → (BD).One}
    (hg : PX.IsScSmoothOn (g2dSc ((ScBanach.const ℂ).prod Φ.X.shift))
      (fun x => (((BD).oneVal (g x)).1.1.down.1, g2dKDx Φ (g x))) U) :
    PX.IsScSmoothOn (BD).toMPolyfold1 g U :=
  g2d_smooth_of_chart (ψ := oneChart (gwIsoFB_chart_mem Φ) (g2dKDpt Φ))
    ((BD).isChart_oneChart (gwIsoFB_chart_mem Φ) (g2dKDpt Φ)) rfl hg

theorem g2dKDx_smooth : (BD).toMPolyfold1.IsScSmoothMap (g2dSc Φ.X.shift) (g2dKDx Φ) :=
  g2d_smooth_op (g2d_smooth_chart (ψ := oneChart (gwIsoFB_chart_mem Φ) (g2dKDpt Φ))
    ((BD).isChart_oneChart (gwIsoFB_chart_mem Φ) (g2dKDpt Φ)) rfl)
    ((ScBanach.const ℂ).prodSndOp Φ.X.shift)

theorem g2dKD_smooth : (BD).toMPolyfold0.IsScSmoothMap (g2dSc Φ.X) fun k => k.1.2 :=
  g2d_smooth_op (g2d_smooth_chart (ψ := (gwIsoFB_chart Φ).toMChart (BD).continuous)
    ((BD).isChart_toMChart (gwIsoFB_chart_mem Φ)) rfl) ((ScBanach.const ℂ).prodSndOp Φ.X)

variable {O : Type 1} [TopologicalSpace O] [T2Space O] [ParacompactSpace O] {PO : MPolyfold O}
  {a : O → ULift.{1} (gwIsoFB_D Φ)}

/-- **The total space** `{(q, (d, ξ)) : d = a(q), P_d ξ = ξ}`. -/
abbrev g2dK (a : O → ULift.{1} (gwIsoFB_D Φ)) : Type 1 := pullbackSpace PD a

/-- The projection `K → O`. -/
abbrev g2dp (a : O → ULift.{1} (gwIsoFB_D Φ)) : g2dK Φ a → O := pullbackProj PD a

include PO in
variable (PO) in
lemma g2dK_paracompact (a : O → ULift.{1} (gwIsoFB_D Φ)) : ParacompactSpace (g2dK Φ a) :=
  (BD).paracompactSpace_pullback PO a

/-- The coordinate `ξ ∈ X` of a point of `K`. -/
def g2dx (k : g2dK Φ a) : Φ.X 0 := k.1.2.1.2

/-- `P_{a(q)} ξ = ξ`. -/
lemma g2dx_mem (k : g2dK Φ a) : g2dx Φ k ∈ gwIsoFB_L Φ (a (g2dp Φ a k)).down.1 := by
  have h : k.1.2.1.1 = a k.1.1 := k.2
  exact (gwIsoFB_mem_L Φ).2 (h ▸ k.1.2.2)

/-- The point `(q, ξ)`. -/
def g2dMk (q : O) (ξ : Φ.X 0) (h : ξ ∈ gwIsoFB_L Φ (a q).down.1) : g2dK Φ a :=
  ⟨(q, ⟨(a q, ξ), (gwIsoFB_mem_L Φ).1 h⟩), rfl⟩

lemma g2dK_ext {k k' : g2dK Φ a} (h1 : g2dp Φ a k = g2dp Φ a k') (h2 : g2dx Φ k = g2dx Φ k') :
    k = k' := by
  refine Subtype.ext (Prod.ext h1 (Subtype.ext (Prod.ext ?_ h2)))
  have e1 : k.1.2.1.1 = a k.1.1 := k.2
  have e2 : k'.1.2.1.1 = a k'.1.1 := k'.2
  rw [e1, e2]
  exact congrArg a h1

variable [ParacompactSpace (g2dK Φ a)] (ha : PO.IsScSmoothMap (gwIsoFB_PD Φ) a)

/-- **The strong bundle `a^* K_D → O`** (Proposition 2.6.8 of the book), with fibre `P_{a(q)}(X)`
over `q`. -/
def g2dB : StrongBundle PO (g2dp Φ a) := (BD).pullback ha

local notation "BB" => g2dB Φ ha

/-- The coordinate `ξ` is sc-smooth on `K[0]`. -/
theorem g2dx_smooth : (BB).toMPolyfold0.IsScSmoothMap (g2dSc Φ.X) (g2dx Φ) :=
  (g2dKD_smooth Φ).comp ((BD).isScSmoothMap_pullbackProj' ha)

/-- The coordinate `ξ ∈ X¹` of a point of `K[1]`. -/
def g2dx1 (u : (BB).One) : Φ.X.shift 0 := g2dKDx Φ ((BD).pullbackProj'One ha u)

lemma g2dx1_val (u : (BB).One) : Φ.X.toBase 1 (g2dx1 Φ ha u) = g2dx Φ ((BB).oneVal u) :=
  g2dKDx_val Φ _

/-- The coordinate `ξ ∈ X¹` is sc-smooth on `K[1]`. -/
theorem g2dx1_smooth : (BB).toMPolyfold1.IsScSmoothMap (g2dSc Φ.X.shift) (g2dx1 Φ ha) :=
  (g2dKDx_smooth Φ).comp ((BD).isScSmoothMap_one_pullbackProj' ha)

/-- `K_{0,1}` is given by `ξ ∈ X¹`. -/
lemma g2d_mem_oneSet (k : g2dK Φ a) : k ∈ (BB).oneSet ↔ g2dx Φ k ∈ range (Φ.X.toBase 1) :=
  ((BD).mem_oneSet_pullback_iff ha k).trans
    ((BD).mem_oneSet_iff (gwIsoFB_chart_mem Φ) (mem_univ _))

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}

/-- **Maps into `K[0]`**: sc-smooth when the base component and the coordinate `ξ` are. -/
theorem g2d_toK {U : Set X} {g : X → g2dK Φ a}
    (h1 : PX.IsScSmoothOn PO (fun x => g2dp Φ a (g x)) U)
    (h2 : PX.IsScSmoothOn (g2dSc Φ.X) (fun x => g2dx Φ (g x)) U) :
    PX.IsScSmoothOn (BB).toMPolyfold0 g U := by
  refine (BD).isScSmoothOn_to_pullback ha h1 (g2d_toKD Φ ?_)
  have h3 : PX.IsScSmoothOn (g2dSc (ScBanach.const ℂ)) (fun x => (a (g2dp Φ a (g x))).down.1) U :=
    MPolyfold.IsScSmoothOn.comp (g := fun q => (a q).down.1) (U' := univ)
      ((g2d_smooth_val Φ).comp ha) h1 (mapsTo_univ _ _)
  refine (g2d_smooth_pair h3 h2).congr fun x _ => ?_
  have e : (g x).1.2.1.1 = a (g x).1.1 := (g x).2
  exact Prod.ext (congrArg (fun d : ULift.{1} (gwIsoFB_D Φ) => d.down.1) e).symm rfl

/-- **Maps into `K[1]`**: sc-smooth when the base component and the coordinate `ξ ∈ X¹` are. -/
theorem g2d_toK1 {U : Set X} {g : X → (BB).One}
    (h1 : PX.IsScSmoothOn PO (fun x => g2dp Φ a ((BB).oneVal (g x))) U)
    (h2 : PX.IsScSmoothOn (g2dSc Φ.X.shift) (fun x => g2dx1 Φ ha (g x)) U) :
    PX.IsScSmoothOn (BB).toMPolyfold1 g U := by
  refine (BD).isScSmoothOn_to_pullback_one ha h1 (g2d_toKD1 Φ ?_)
  have h3 : PX.IsScSmoothOn (g2dSc (ScBanach.const ℂ))
      (fun x => (a (g2dp Φ a ((BB).oneVal (g x)))).down.1) U :=
    MPolyfold.IsScSmoothOn.comp (g := fun q => (a q).down.1) (U' := univ)
      ((g2d_smooth_val Φ).comp ha) h1 (mapsTo_univ _ _)
  refine (g2d_smooth_pair h3 h2).congr fun x _ => ?_
  have e : ((BB).oneVal (g x)).1.2.1.1 = a ((BB).oneVal (g x)).1.1 := ((BB).oneVal (g x)).2
  exact Prod.ext (congrArg (fun d : ULift.{1} (gwIsoFB_D Φ) => d.down.1) e).symm rfl

end Bun

/-! ## 3. Local strong bundle isomorphisms -/

section Loc

variable {Φ : GwIsoFormFam}
variable {O : Type 1} [TopologicalSpace O] [T2Space O] [ParacompactSpace O] {PO : MPolyfold O}
  {a : O → ULift.{1} (gwIsoFB_D Φ)} [ParacompactSpace (g2dK Φ a)]
  (ha : PO.IsScSmoothMap (gwIsoFB_PD Φ) a)
variable {O' : Type 1} [TopologicalSpace O'] [T2Space O'] [ParacompactSpace O']
  {PO' : MPolyfold O'} {a' : O' → ULift.{1} (gwIsoFB_D Φ)} [ParacompactSpace (g2dK Φ a')]
  (ha' : PO'.IsScSmoothMap (gwIsoFB_PD Φ) a')

open scoped Classical in
/-- **The map `(q, ξ) ↦ (f(q), T_q ξ)`** over the points where `T_q ξ` lies in the fibre over
`f(q)`, and `(f(q), 0)` elsewhere. -/
def g2dMap (a : O → ULift.{1} (gwIsoFB_D Φ)) (a' : O' → ULift.{1} (gwIsoFB_D Φ)) (f : O → O')
    (T : O → ScOperator Φ.X Φ.X) (k : g2dK Φ a) : g2dK Φ a' :=
  if h : (T (g2dp Φ a k)) 0 (g2dx Φ k) ∈ gwIsoFB_L Φ (a' (f (g2dp Φ a k))).down.1 then
    g2dMk Φ (f (g2dp Φ a k)) _ h
  else g2dMk Φ (f (g2dp Φ a k)) 0 (Submodule.zero_mem _)

variable {f : O → O'} {T : O → ScOperator Φ.X Φ.X}

lemma g2dMap_p (k : g2dK Φ a) : g2dp Φ a' (g2dMap a a' f T k) = f (g2dp Φ a k) := by
  unfold g2dMap
  split_ifs <;> rfl

lemma g2dMap_x {k : g2dK Φ a}
    (h : (T (g2dp Φ a k)) 0 (g2dx Φ k) ∈ gwIsoFB_L Φ (a' (f (g2dp Φ a k))).down.1) :
    g2dx Φ (g2dMap a a' f T k) = (T (g2dp Φ a k)) 0 (g2dx Φ k) := by
  unfold g2dMap
  rw [dif_pos h]
  rfl

lemma g2dMap_oneSet : MapsTo (g2dMap a a' f T) (g2dB Φ ha).oneSet (g2dB Φ ha').oneSet := by
  intro k hk
  rw [g2d_mem_oneSet] at hk ⊢
  obtain ⟨w, hw⟩ := hk
  unfold g2dMap
  split_ifs with h
  · exact ⟨(T (g2dp Φ a k)) 1 w, ((T (g2dp Φ a k)).toBase_comm 1 w).trans
      (congrArg ((T (g2dp Φ a k)) 0) hw)⟩
  · exact ⟨0, map_zero _⟩

/-- The two sc-smoothness statements for `(q, ξ) ↦ (f(q), T_{b(q)} ξ)`. -/
theorem g2dMap_smooth {U : Set O} (hf : PO.IsScSmoothOn PO' f U) {b : O → ℂ}
    (hb : PO.IsScSmoothOn (g2dSc (ScBanach.const ℂ)) b U) {B : Set ℂ} (hB : IsOpen B)
    (hbB : MapsTo b U B) {S : ℂ → ScOperator Φ.X Φ.X}
    (hS : IsScSmooth (E := (ScBanach.const ℂ).prod Φ.X) (F := Φ.X) (famDom Φ.X B)
      fun p => S p.1 0 p.2)
    (hT : ∀ q ∈ U, T q = S (b q))
    (hm : ∀ q ∈ U, ∀ ξ ∈ gwIsoFB_L Φ (a q).down.1, (T q) 0 ξ ∈ gwIsoFB_L Φ (a' (f q)).down.1) :
    (g2dB Φ ha).toMPolyfold0.IsScSmoothOn (g2dB Φ ha').toMPolyfold0 (g2dMap a a' f T)
        (g2dp Φ a ⁻¹' U) ∧
      (g2dB Φ ha).toMPolyfold1.IsScSmoothOn (g2dB Φ ha').toMPolyfold1
        (oneRestrict (g2dB Φ ha) (g2dB Φ ha') _ (g2dMap_oneSet ha ha' (f := f) (T := T)))
        ((g2dp Φ a ∘ (g2dB Φ ha).oneVal) ⁻¹' U) := by
  have hS1 : IsScSmooth (E := (ScBanach.const ℂ).prod Φ.X.shift) (F := Φ.X.shift)
      (famDom Φ.X.shift B) fun p => S p.1 1 p.2 := by
    have h := hS.shift (isScDomain_famDom hB)
    refine h.congr (isScDomain_famDom hB) fun p _ => ?_
    apply levelMap_eq_of_toBase_eq
    exact (S p.1).toBase_comm 1 p.2
  have hx : ∀ k : g2dK Φ a, g2dp Φ a k ∈ U →
      g2dx Φ (g2dMap a a' f T k) = (T (g2dp Φ a k)) 0 (g2dx Φ k) := fun k hk =>
    g2dMap_x (hm _ hk _ (g2dx_mem Φ k))
  constructor
  · have hp := (g2dB Φ ha).isScSmoothMap_proj
    have ho : IsOpen (g2dp Φ a ⁻¹' U) := hf.isOpen.preimage (g2dB Φ ha).continuous
    have hpU := hp.mono ho (subset_univ _)
    refine g2d_toK Φ ha' ?_ ?_
    · exact (MPolyfold.IsScSmoothOn.comp hf hpU fun _ h => h).congr fun k _ => (g2dMap_p k).symm
    · have h1 : (g2dB Φ ha).toMPolyfold0.IsScSmoothOn (g2dSc (ScBanach.const ℂ))
          (fun k => b (g2dp Φ a k)) (g2dp Φ a ⁻¹' U) :=
        MPolyfold.IsScSmoothOn.comp hb hpU fun _ h => h
      have h2 := g2d_smooth_pair h1 ((g2dx_smooth Φ ha).mono ho (subset_univ _))
      refine (g2d_smooth_comp h2 (B := famDom Φ.X B) (hB.preimage continuous_fst) hS
        fun k hk => hbB hk).congr fun k hk => ?_
      exact ((hx k hk).trans (by rw [hT (g2dp Φ a k) hk]; rfl)).symm
  · have hp := (g2dB Φ ha).isScSmoothMap_proj1
    have ho : IsOpen ((g2dp Φ a ∘ (g2dB Φ ha).oneVal) ⁻¹' U) :=
      hf.isOpen.preimage (continuousOn_univ.1 hp.continuousOn)
    have hpU := hp.mono ho (subset_univ _)
    refine g2d_toK1 Φ ha' ?_ ?_
    · exact (MPolyfold.IsScSmoothOn.comp hf hpU fun _ h => h).congr fun k _ => (g2dMap_p _).symm
    · have h1 : (g2dB Φ ha).toMPolyfold1.IsScSmoothOn (g2dSc (ScBanach.const ℂ))
          (fun u => b (g2dp Φ a ((g2dB Φ ha).oneVal u))) ((g2dp Φ a ∘ (g2dB Φ ha).oneVal) ⁻¹' U) :=
        MPolyfold.IsScSmoothOn.comp hb hpU fun _ h => h
      have h2 := g2d_smooth_pair h1 ((g2dx1_smooth Φ ha).mono ho (subset_univ _))
      refine (g2d_smooth_comp h2 (B := famDom Φ.X.shift B) (hB.preimage continuous_fst) hS1
        fun k hk => hbB hk).congr fun u hu => Φ.X.toBase_injective 1 ?_
      refine ((S (b (g2dp Φ a ((g2dB Φ ha).oneVal u)))).toBase_comm 1 _).trans ?_
      have e1 := g2dx1_val Φ ha u
      refine Eq.trans ?_ (g2dx1_val Φ ha' _).symm
      refine Eq.trans ?_ (hx ((g2dB Φ ha).oneVal u) hu).symm
      rw [hT (g2dp Φ a ((g2dB Φ ha).oneVal u)) hu]
      exact congrArg _ e1

/-- **Local strong bundle isomorphisms from operator families in both directions.**  Let
`f : U → U'` be an sc-diffeomorphism with inverse `g`, let `b : U → B`, `b' : U' → B'` be sc-smooth
parameters, and let `S_b`, `b ∈ B`, and `S'_b`, `b ∈ B'`, be families of sc-operators depending
sc-smoothly on the parameter.  If `S_{b(q)}` maps the fibre over `q` to the fibre over `f(q)` and
`S'_{b'(f(q))}` is its inverse there, then `(q, ξ) ↦ (f(q), S_{b(q)} ξ)` is a local strong bundle
isomorphism, on `Y[0]` and on `Y[1]`. -/
theorem g2d_locIso {U : Set O} {U' : Set O'} {g : O' → O} (hf : PO.IsScDiffeoOn PO' f g U U')
    {b : O → ℂ} (hb : PO.IsScSmoothOn (g2dSc (ScBanach.const ℂ)) b U) {B : Set ℂ} (hB : IsOpen B)
    (hbB : MapsTo b U B) {S : ℂ → ScOperator Φ.X Φ.X}
    (hS : IsScSmooth (E := (ScBanach.const ℂ).prod Φ.X) (F := Φ.X) (famDom Φ.X B)
      fun p => S p.1 0 p.2)
    {b' : O' → ℂ} (hb' : PO'.IsScSmoothOn (g2dSc (ScBanach.const ℂ)) b' U') {B' : Set ℂ}
    (hB' : IsOpen B') (hbB' : MapsTo b' U' B') {S' : ℂ → ScOperator Φ.X Φ.X}
    (hS' : IsScSmooth (E := (ScBanach.const ℂ).prod Φ.X) (F := Φ.X) (famDom Φ.X B')
      fun p => S' p.1 0 p.2)
    (hm : ∀ q ∈ U, ∀ ξ ∈ gwIsoFB_L Φ (a q).down.1,
      (S (b q)) 0 ξ ∈ gwIsoFB_L Φ (a' (f q)).down.1 ∧ (S' (b' (f q))) 0 ((S (b q)) 0 ξ) = ξ)
    (hm' : ∀ q ∈ U, ∀ ξ ∈ gwIsoFB_L Φ (a' (f q)).down.1,
      (S' (b' (f q))) 0 ξ ∈ gwIsoFB_L Φ (a q).down.1 ∧ (S (b q)) 0 ((S' (b' (f q))) 0 ξ) = ξ) :
    MBLocIso (g2dB Φ ha) (g2dB Φ ha') f (g2dMap a a' f fun q => S (b q)) U U' := by
  have hm'' : ∀ q' ∈ U', ∀ ξ ∈ gwIsoFB_L Φ (a' q').down.1,
      (S' (b' q')) 0 ξ ∈ gwIsoFB_L Φ (a (g q')).down.1 ∧
        (S (b (g q'))) 0 ((S' (b' q')) 0 ξ) = ξ := fun q' hq' ξ hξ => by
    have h := hm' (g q') (hf.mapsTo_inv hq')
    rw [hf.right_inv q' hq'] at h
    exact h ξ hξ
  obtain ⟨h0, h1⟩ := g2dMap_smooth ha ha' hf.isScSmoothOn hb hB hbB hS (fun _ _ => rfl)
    fun q hq ξ hξ => (hm q hq ξ hξ).1
  obtain ⟨h0', h1'⟩ := g2dMap_smooth ha' ha hf.isScSmoothOn_inv hb' hB' hbB' hS' (fun _ _ => rfl)
    fun q hq ξ hξ => (hm'' q hq ξ hξ).1
  refine mbLocIso_of_maps hf.mapsTo hf.mapsTo_inv hf.isScSmoothOn hf.isScSmoothOn_inv
    (fun k _ => g2dMap_p k) (fun k _ => g2dMap_p k) (fun k hk => ?_) (fun k hk => ?_)
    hf.left_inv hf.right_inv h0 h0' (fun _ _ => rfl) (fun _ _ => rfl) h1 h1'
  · have hk' : f (g2dp Φ a k) ∈ U' := hf.mapsTo hk
    have e1 : g2dx Φ (g2dMap a a' f (fun q => S (b q)) k) = (S (b (g2dp Φ a k))) 0 (g2dx Φ k) :=
      g2dMap_x (hm _ hk _ (g2dx_mem Φ k)).1
    have e2 := g2dMap_p (a' := a') (f := f) (T := fun q => S (b q)) k
    refine g2dK_ext Φ ?_ ?_
    · rw [g2dMap_p, e2]; exact hf.left_inv _ hk
    · have h3 := (hm _ hk _ (g2dx_mem Φ k))
      refine (g2dMap_x ?_).trans ?_
      · exact (hm'' _ (by rw [e2]; exact hk') _ (g2dx_mem Φ _)).1
      · rw [e1, e2]; exact h3.2
  · have hk' : g (g2dp Φ a' k) ∈ U := hf.mapsTo_inv hk
    have e1 : g2dx Φ (g2dMap a' a g (fun q => S' (b' q)) k) =
        (S' (b' (g2dp Φ a' k))) 0 (g2dx Φ k) :=
      g2dMap_x (hm'' _ hk _ (g2dx_mem Φ k)).1
    have e2 := g2dMap_p (a' := a) (f := g) (T := fun q => S' (b' q)) k
    refine g2dK_ext Φ ?_ ?_
    · rw [g2dMap_p, e2]; exact hf.right_inv _ hk
    · have h3 := (hm'' _ hk _ (g2dx_mem Φ k))
      refine (g2dMap_x ?_).trans ?_
      · exact (hm _ (by rw [e2]; exact hk') _ (g2dx_mem Φ _)).1
      · rw [e1, e2]; exact h3.2

end Loc

end GWMemoir
