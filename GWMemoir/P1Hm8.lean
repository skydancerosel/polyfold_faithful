import GWMemoir.P1Hm7
import GWMemoir.P1Hm5
import GWMemoir.P1Zb19

/-!
# The strong bundle `W → Z` and `∂̄_J` from bundle data on the charts, for any index type

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorems 1.8, 1.10, 1.11 and
Proposition 3.39 (p. 98), for a family of charts of stable maps into `S²` with trivial isotropy.

* `P1hmBd Φ`: bundle data over one chart `Φ`: the strong bundle with fibres of `(0,1)`-forms, the
  relation "`k` represents `ξ`" and the section `g`; `P1hmBd.toB`: the bundle chart with forms;
* **`P1hmBd.Ok i`**: the conditions on one chart: the vectors represent forms, `g` represents
  `∂̄_J`, the section is regularizing with `ChartProps` and filling index `i`, its zeros are the
  solutions, the domain has charts with a Hilbert norm and no boundary, and the evaluation maps are
  sc-smooth;
* `P1hmBd.restr`, **`P1hmBd.restr_ok`**, `p1hmBR_loc`: they pass to a nonempty open subset;
* `P1hmBd.ex`, `P1hmBd.ex_ok`: they pass to the category of the images of the charts;
* **`P1hmGl`**: the bundle transitions, and **`p1hm_bundle`**: for a point-finite family with these
  conditions and comparable charts there are the strong bundle `W → Z`, the sc-Fredholm section
  `∂̄_J` of the given index with `∂Z = ∅`, bump functions and sc-smooth evaluation maps.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff
open Set Function Topology
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass

noncomputable section

namespace GWMemoir

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {d : ℝ}

/-! ## 1. Bundle data over one chart -/

section One

variable {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}

/-- **Bundle data over a chart `Φ`**: a strong bundle with fibres `L(x)`, the relation "`k`
represents the form `ξ`", and a section `g`. -/
structure P1hmBd (Φ : (t4gCat Ob haut).Uniformizer) where
  F : Type 1
  [nag : NormedAddCommGroup F]
  [ns : NormedSpace ℝ F]
  [cs : CompleteSpace F]
  D : GwIsoBunData Φ F
  Rep : ∀ k, Form E2 (Φ.obj (D.p k)).1.dom → Prop
  g : ∀ x, D.rep.L x

attribute [instance] P1hmBd.nag P1hmBd.ns P1hmBd.cs

namespace P1hmBd

variable {Φ : (t4gCat Ob haut).Uniformizer} (A : P1hmBd Φ)

/-- The bundle chart with forms. -/
abbrev toB : P1zbB d where
  O := Φ.O
  P := Φ.P
  ob := fun x => (Φ.obj x).1
  K := A.D.K
  p := A.D.p
  B := A.D.B
  Rep := A.Rep

/-- The section `x ↦ lift_x(g(x))` of the strong bundle. -/
abbrev sec (x : Φ.O) : A.D.K := A.D.lift x (A.g x)

/-- **The conditions on the bundle data over one chart.** -/
structure Ok (i : ℤ) : Prop where
  good : A.toB.Good
  rep : ∀ x, A.Rep (A.sec x) ((Φ.obj (A.D.p (A.sec x))).1.dbar jStd)
  h47 : Prop_4_7_section A.D.B A.sec
  hch : ∀ x ∈ Φ.P.smoothSet, ChartProps (B := A.D.B) A.sec x
  hfi : ∀ x ∈ Φ.P.smoothSet, Index46FFillerIndex A.D.B A.sec x i
  hz0 : ∀ x, (Φ.obj x).1.dbar jStd = 0 → A.g x = 0
  hz1 : ∀ x, A.g x = 0 → IsContForm (Φ.obj x).1.u ((Φ.obj x).1.dbar jStd) →
    (Φ.obj x).1.dbar jStd = 0
  chart : P1ChartGood Φ.P
  ev : Φ.P.IsScSmoothMap (powMPolyfold E2 S2 3)
    fun x => ULift.up (evObj (subLabel (⋃ i, Ob i) (t4gOb_finite Ob haut)) (Φ.obj x))

section Restr

variable (V : Set Φ.O) [Nonempty V] (hV : IsOpen V) (hs : Subsingleton Φ.G)

/-- **The restriction of the bundle data** to a nonempty open set. -/
def restr : P1hmBd (p1hmRestr Φ V hV hs) where
  F := A.F
  D := p1hmDat A.D V hV hs
  Rep := fun k ξ => (p1hmBR A.toB V hV).Rep k ξ
  g := fun v : V => A.g v.1

theorem restr_toB : (A.restr V hV hs).toB = p1hmBR A.toB V hV := rfl

variable {A}

/-- **The conditions pass to a nonempty open set.** -/
theorem restr_ok {i : ℤ} (h : A.Ok i) : (A.restr V hV hs).Ok i := by
  obtain ⟨h1, h2, h3⟩ := p1hmDat_chart A.D V hV hs A.g h.h47 h.hch h.hfi
  have hp : ParacompactSpace V := Φ.P.paracompactSpace_subtype V
  refine ⟨p1hmBR_good (A := A.toB) V hV h.good, ?_, h1, h2, h3, fun v => h.hz0 v.1, fun v => h.hz1 v.1,
    p1hm_chartGood hV h.chart, ?_⟩
  · rintro ⟨v, hv⟩
    have key : ∀ (k : A.D.K) (hk : A.D.p k = v), A.Rep k ((Φ.obj (A.D.p k)).1.dbar jStd) →
        A.Rep k (cast (congrArg (fun q => Form E2 (Φ.obj q).1.dom) hk.symm)
          ((Φ.obj v).1.dbar jStd)) := by
      rintro k rfl h
      exact h
    exact key (A.sec v) (A.D.p_lift v _) (h.rep v)
  · have h4 := MPolyfold.IsScSmoothOn.comp h.ev
      (MPolyfold.isScSmoothMap_subtypeVal (P := Φ.P) hV) (mapsTo_univ _ _)
    exact h4

end Restr

end P1hmBd

end One

/-! ## 2. The category of the images -/

section Ex

variable {ι κ : Type} {Ob : ι → Set (StableMap omS2 3 3 d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {Φ : κ → (t4gCat Ob haut).Uniformizer}

/-- **The bundle data on the category of the images of the charts.** -/
def P1hmBd.ex {i : κ} (A : P1hmBd (Φ i)) : P1hmBd (p1hmEP Φ i) where
  F := A.F
  D :=
    { rep :=
        { L := A.D.rep.L
          isClosed_L := A.D.rep.isClosed_L
          act := A.D.rep.act
          act_one := A.D.rep.act_one
          act_mul := A.D.rep.act_mul
          act_mem := A.D.rep.act_mem }
      K := A.D.K
      topK := A.D.topK
      t2K := A.D.t2K
      paraK := A.D.paraK
      p := A.D.p
      addK := A.D.addK
      modK := A.D.modK
      B := A.D.B
      actK := A.D.actK
      p_smul := A.D.p_smul
      isStrongBundleMap_smul := A.D.isStrongBundleMap_smul
      fiber := A.D.fiber
      fiber_smul := A.D.fiber_smul }
  Rep := A.Rep
  g := A.g

theorem P1hmBd.ex_toB {i : κ} (A : P1hmBd (Φ i)) : A.ex.toB = A.toB := rfl

theorem P1hmBd.ex_ok {i : κ} {A : P1hmBd (Φ i)} {n : ℤ} (h : A.Ok n) : A.ex.Ok n :=
  ⟨h.good, h.rep, h.h47, h.hch, h.hfi, h.hz0, h.hz1, h.chart, h.ev⟩

end Ex

/-! ## 3. The bundle -/

section Glue

variable {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {hfin : ∀ i, ∀ α ∈ Ob i, ∀ β ∈ Ob i, Finite (StableMap.Iso α β)}
  {Ψ : ∀ i, (gwSub (Ob i) (hfin i)).Uniformizer}
  (hcov : ∀ α : (t4gCat Ob haut).Obj, ∃ i x, (t4gPsi Ob haut hfin Ψ i).obj x = α)
  (hG : ∀ i, Subsingleton (Ψ i).G) (hne : ∀ i, Nonempty (Ψ i).O)
  (hB : (t4gUC Ob haut hfin Ψ).HasClassUniformizers)
  (H : Theorem_3_13 (t4gUC Ob haut hfin Ψ) (t4gCS Ob haut hfin Ψ))
  (hPF : PointFinite (t4gUC Ob haut hfin Ψ))
  (h322 : Theorem_3_22 (t4gUC Ob haut hfin Ψ) (gwTransitionData H t4g_csClosed hPF))
  (h16 : Theorem_1_6_sc (t4gUC Ob haut hfin Ψ) (gwTransitionData H t4g_csClosed hPF) hB)

/-- The GCT of the family. -/
abbrev p1hmGCT : GCT.{1} := gwGCT hB H t4g_csClosed hPF h322 h16

/-- The polyfold construction of the family. -/
abbrev p1hmSZ : (p1hmGCT hB H hPF h322 h16).PolyfoldConstruction :=
  gwPolyfoldConstruction hB H t4g_csClosed hPF h322 h16

/-- **The chart `i` as a local uniformizer.** -/
abbrev p1hmLU (i : ι) : (p1hmGCT hB H hPF h322 h16).LocalUniformizer :=
  BasicConstruction.toLocalUniformizer (gwMetrizable hB H t4g_csClosed hPF h322 h16)
    (α := (t4gPsi Ob haut hfin Ψ i).obj (hne i).some) ⟨i, rfl, _, rfl⟩

local notation "LU" => p1hmLU hne hB H hPF h322 h16

theorem p1hmLU_mem : ∀ i, ∃ α, LU i ∈ (p1hmSZ hB H hPF h322 h16).F α := fun i =>
  ⟨_, BasicConstruction.toLocalUniformizer_mem (gwMetrizable hB H t4g_csClosed hPF h322 h16)
    (α := (t4gPsi Ob haut hfin Ψ i).obj (hne i).some) ⟨i, rfl, _, rfl⟩⟩

variable (A : ∀ i, P1hmBd (t4gPsi Ob haut hfin Ψ i))

/-- The bundle data over the local uniformizers. -/
abbrev p1hmLD (i : ι) : GwIsoBunData (LU i).toUniformizer (A i).F := (A i).D

local notation "LD" => p1hmLD hne hB H hPF h322 h16 A

theorem p1hmLU_rel (i x j y) : MBRel (LU) i x j y ↔ Nonempty (StableMap.Iso
    ((t4gPsi Ob haut hfin Ψ i).obj x).1 ((t4gPsi Ob haut hfin Ψ j).obj y).1) :=
  p1hm_π_iff (haut := haut) (α := (t4gPsi Ob haut hfin Ψ i).obj x)
    (β := (t4gPsi Ob haut hfin Ψ j).obj y)

include hcov in
theorem p1hmLU_hcov : ∀ α : (p1hmGCT hB H hPF h322 h16).Obj, ∃ i x, (LU i).obj x = α := hcov

include hG in
theorem p1hmLU_hG : ∀ i, Subsingleton (LU i).G := hG

variable {A} {n : ℕ} (hA : ∀ i, (A i).Ok n) (hAL : ∀ i j, P1zbLoc (A i).toB (A j).toB)

/-- **The bundle transitions**: the pull-back of `(0,1)`-forms. -/
def P1hmGl : MBCocycle (LU) (LD) :=
  p1zbT (Ψ := LU) (D := LD) (ob := fun i x => ((t4gPsi Ob haut hfin Ψ i).obj x).1)
    (Rep := fun i => (A i).Rep) (p1hmLU_rel hne hB H hPF h322 h16) (fun i => (hA i).good) hAL

local notation "GG" => P1hmGl hne hB H hPF h322 h16 hA hAL

/-- **Memoir Proposition 3.39 on the transition sets**, and the transitions carry `∂̄_J` to
`∂̄_J`. -/
theorem p1hmGl_spec : MBTrans (GG) (p1hmSZ hB H hPF h322 h16) (p1hmLU_mem hne hB H hPF h322 h16) ∧
    ∀ i j x y, MBRel (LU) i x j y → (GG).T i j x y ((A i).g x) = (A j).g y := by
  refine ⟨p1zbT_trans _ _ _ _ _, fun i j x y h => ?_⟩
  have h' := (p1hmLU_rel hne hB H hPF h322 h16 i x j y).1 h
  exact p1zbGeo_sec (Ψ := LU) (D := LD) (ob := fun i x => ((t4gPsi Ob haut hfin Ψ i).obj x).1)
    (Rep := fun i => (A i).Rep) (hA j).good h' (p1zbT_geo _ _ _ h') ((hA i).rep x) ((hA j).rep y)

local notation "SP" => p1hmGl_spec hne hB H hPF h322 h16 hA hAL
local notation "HC" => p1hmLU_hcov hcov hne hB H hPF h322 h16
local notation "HH" => p1hmLU_hG hG hne hB H hPF h322 h16
local notation "HS" => p1hmLU_mem hne hB H hPF h322 h16
local notation "SZ" => p1hmSZ hB H hPF h322 h16
local notation "LB" => subLabel (⋃ i, Ob i) (t4gOb_finite Ob haut)

/-- The strong bundle uniformizer construction. -/
abbrev p1hmFb := mbFb (HC) (GG) (HH) (SZ) (HS) (SP).1

/-- **Memoir Proposition 3.39.** -/
theorem p1hm_3_39 : Proposition_3_39 (p1hmFb hcov hG hne hB H hPF h322 h16 hA hAL) :=
  mb_proposition_3_39 (HC) (GG) (HH) (SZ) (HS) (SP).1

/-- The covering family of all charts. -/
abbrev p1hmCover := mbCover (HC) (GG) (HH) (SZ) (HS) (SP).1

/-- **The strong bundle `W → Z`** (memoir Theorem 1.10). -/
abbrev p1hmW := gwBundle (t4g_tangentFaithful hG) (t4g_locallyFaithful hG)
  (p1hmFb hcov hG hne hB H hPF h322 h16 hA hAL) (p1hm_3_39 hcov hG hne hB H hPF h322 h16 hA hAL)
  (p1hmCover hcov hG hne hB H hPF h322 h16 hA hAL)

/-- The fibre representation. -/
abbrev p1hmFibRep (k' : ℕ) (δ' : ℝ) := mbFibRep (Jt := jStd) (HC) (GG) (HH) (HS) (SP).1 (LB)
  (fun i => (A i).g) (SP).2 (fun i => (hA i).hz0) (fun i => (hA i).hz1) k' δ'

/-- **`CRProps`** (memoir Propositions 4.7, 4.23, 4.25). -/
theorem p1hm_crProps (k' : ℕ) (δ' : ℝ) :
    CRProps (p1hmFb hcov hG hne hB H hPF h322 h16 hA hAL)
      (p1hm_3_39 hcov hG hne hB H hPF h322 h16 hA hAL)
      (p1hmFibRep hcov hG hne hB H hPF h322 h16 hA hAL k' δ')
      (mbFibRep_dbarInDom _ _ _ _ _ _ _ _ _ _ _ _)
      (p1hmCover hcov hG hne hB H hPF h322 h16 hA hAL) :=
  mb_crProps (HC) (GG) (HH) (HS) (SP).1 (LB) (fun i => (A i).g) (SP).2 (fun i => (hA i).hz0)
    (fun i => (hA i).hz1) k' δ' (fun i => (hA i).h47) (fun i => (hA i).hch)

/-- **The sc-Fredholm section `∂̄_J` of `W → Z`** (memoir Theorem 1.11). -/
abbrev p1hmDbar (k' : ℕ) (δ' : ℝ) : FredholmSection (p1hmW hcov hG hne hB H hPF h322 h16 hA hAL) :=
  dbarSection (t4g_tangentFaithful hG) (t4g_locallyFaithful hG) _ _ _ _ _
    (p1hm_crProps hcov hG hne hB H hPF h322 h16 hA hAL k' δ')

include hA hne in
/-- **The evaluation maps are sc-smooth** (memoir Theorem 1.8). -/
theorem p1hm_evaluation : Evaluation_ScSmooth E2 S2 hB H t4g_csClosed hPF h322 h16 (LB) := by
  rintro ⟨⟨Φ, hΦ⟩, α, i, e, -⟩
  change Φ = _ at e
  subst e
  exact (hA i).ev

/-- **The index of `∂̄_J` is `n`** at every smooth point of the model, for every orientation of the
section of the model (memoir Theorem 4.6, `Index_4_6`). -/
def P1hmIndex (k' : ℕ) (δ' : ℝ) : Prop :=
    ∀ o : OrientationRep (p1hmDbar hcov hG hne hB H hPF h322 h16 hA hAL k' δ'),
      o.a = sectionRepOfFunctor (gwStructure (t4g_tangentFaithful hG) (t4g_locallyFaithful hG)
        (p1hmFb hcov hG hne hB H hPF h322 h16 hA hAL)
        (p1hm_3_39 hcov hG hne hB H hPF h322 h16 hA hAL)
        (p1hmCover hcov hG hne hB H hPF h322 h16 hA hAL)) rfl _
        (dbarFunctor_mem_fredholm (p1hm_crProps hcov hG hne hB H hPF h322 h16 hA hAL k' δ')).1 →
      Index_4_6 o n

/-- **Theorems 1.8, 1.10, 1.11 for a point-finite family with any index type**: the polyfold `Z`
has no boundary and sc-smooth bump functions, the evaluation maps are sc-smooth, `∂̄_J` is an
sc-Fredholm section with tame germs on the model, and its index is `n` for every orientation of
it (`P1hmIndex`). -/
theorem p1hm_bundle (k' : ℕ) (δ' : ℝ) :
    (p1hmW hcov hG hne hB H hPF h322 h16 hA hAL).polyfold.boundary = ∅ ∧
    (p1hmW hcov hG hne hB H hPF h322 h16 hA hAL).polyfold.AdmitsBumpFunctions ∧
    Evaluation_ScSmooth E2 S2 hB H t4g_csClosed hPF h322 h16 (LB) ∧
    (p1zbMX (HC) (GG) (HH) (HS) (SP).1).B.IsScFredholmSectionTame
      (p1zbFF (Jt := jStd) (HC) (GG) (HH) (HS) (SP).1 (LB) (fun i => (A i).g) (SP).2
        (fun i => (hA i).hz0) (fun i => (hA i).hz1) k' δ') ∧
    P1hmIndex hcov hG hne hB H hPF h322 h16 hA hAL k' δ' := by
  have hgood : ∀ α, ∀ Φ ∈ (t4gUC Ob haut hfin Ψ).F α, P1ChartGood Φ.P :=
    p1_chartGood_t4gUC fun i => (hA i).chart
  refine ⟨p1_boundary_of_charts hgood _, p1_admitsBumpFunctions_of_charts hgood _,
    p1hm_evaluation hne hB H hPF h322 h16 hA,
    (memoir_theorem_1_11 (t4g_tangentFaithful hG) (t4g_locallyFaithful hG) _ _ _ _ _
      (p1hm_crProps hcov hG hne hB H hPF h322 h16 hA hAL k' δ')).1, fun o ho => ?_⟩
  exact mb_index_4_6 (HC) (GG) (HH) (HS) (SP).1 (LB) (fun i => (A i).g) (SP).2
    (fun i => (hA i).hz0) (fun i => (hA i).hz1) k' δ' (t4g_tangentFaithful hG)
    (t4g_locallyFaithful hG) (fun i => (hA i).h47) (fun i => (hA i).hch) (fun i => (hA i).hfi) o ho

end Glue

end GWMemoir
