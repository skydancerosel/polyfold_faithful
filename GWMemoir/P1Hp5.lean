import GWMemoir.P1Hp4

/-!
# The natural orientation of `∂̄_J` for a locally finite family with any index type

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(p. 101: `∂̄_J` has a natural orientation), for stable maps of genus `0` with three marked points
and class `[ℙ¹]`; read through the 2021 book, Definitions 6.6.16, 12.5.4 and 16.6.5.

For a point-finite family of charts with bundle data `A_i` (`P1hmBd.Ok`, pairwise comparable), with
any index type, and `P1hpOr` for every chart:

* `P1hpFNat o`: `o` is an orientation of `∂̄_J` on the model of `W → Z` which is complex at every
  smooth object with domain `S²`;
* **`p1hpF_exists`**, **`p1hpF_unique`**: there is exactly one;
* **`p1hpF_inv`**: it is invariant under all morphisms of the model;
* `p1hpF_rd`: it is read over a chart; **`p1hpF_rd_nat`**: the reading is the natural orientation of
  the chart;
* **`p1hpF_rep`**: the orientation of the section `∂̄_J` of `W → Z` (Definition 16.6.5).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint
open Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass

noncomputable section

namespace GWMemoir

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {d : ℝ}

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
  {A : ∀ i, P1hmBd (t4gPsi Ob haut hfin Ψ i)} {n : ℕ}
  (hA : ∀ i, (A i).Ok n) (hAL : ∀ i j, P1zbLoc (A i).toB (A j).toB) (k' : ℕ) (δ' : ℝ)

local notation "LU" => p1hmLU hne hB H hPF h322 h16
local notation "GG" => P1hmGl hne hB H hPF h322 h16 hA hAL
local notation "SP" => p1hmGl_spec hne hB H hPF h322 h16 hA hAL
local notation "HC" => p1hmLU_hcov hcov hne hB H hPF h322 h16
local notation "HH" => p1hmLU_hG hG hne hB H hPF h322 h16
local notation "HS" => p1hmLU_mem hne hB H hPF h322 h16
local notation "SZ" => p1hmSZ hB H hPF h322 h16
local notation "LB" => subLabel (⋃ i, Ob i) (t4gOb_finite Ob haut)

/-! ## 1. The model -/

/-- The model of `W → Z`. -/
abbrev p1hpFM : SEP.{1} := p1zbMX (HC) (GG) (HH) (HS) (SP).1

/-- `∂̄_J` on the model. -/
abbrev p1hpFF := p1zbFF (Jt := jStd) (HC) (GG) (HH) (HS) (SP).1 (LB) (fun i => (A i).g) (SP).2
  (fun i => (hA i).hz0) (fun i => (hA i).hz1) k' δ'

local notation "MM" => p1hpFM hcov hG hne hB H hPF h322 h16 hA hAL
local notation "FF" => p1hpFF hcov hG hne hB H hPF h322 h16 hA hAL k' δ'

theorem p1hpF_bump : (MM).X.PObj.AdmitsBumpFunctions := by
  refine MPolyfold.admitsBumpFunctions_of_quadDominated fun x => ?_
  obtain ⟨i, z⟩ := x
  obtain ⟨-, φ, hφ, hz, hq⟩ := (hA i.down).chart z
  exact ⟨MPolyfold.sigmaChart i φ, MPolyfold.isChart_sigmaChart_iff.2 hφ, ⟨z, hz, rfl⟩, hq⟩

theorem p1hpF_tame : (MM).X.PObj.IsTame :=
  (MPolyfold.isTame_sigma_iff (P := fun i : ULift.{1} ι => (t4gPsi Ob haut hfin Ψ i.down).P)).2
    fun i => (hA i.down).tame

theorem p1hpF_fredholm : (MM).B.IsScFredholmSectionTame (FF) :=
  (p1hm_bundle hcov hG hne hB H hPF h322 h16 hA hAL k' δ').2.2.2.1

theorem p1hpF_mem : FF ∈ (MM).E.fredholmSectionFunctors :=
  dbarFunctor_mem_fredholm (p1hm_crProps hcov hG hne hB H hPF h322 h16 hA hAL k' δ')

local notation "hTm" => p1hpF_tame hcov hG hne hB H hPF h322 h16 hA hAL
local notation "hBm" => p1hpF_bump hcov hG hne hB H hPF h322 h16 hA hAL
local notation "hFr" => p1hpF_fredholm hcov hG hne hB H hPF h322 h16 hA hAL k' δ'
local notation "hMe" => p1hpF_mem hcov hG hne hB H hPF h322 h16 hA hAL k' δ'

/-- The families `x ↦ o_x ∈ Or_x` on the model. -/
abbrev P1hpFOr : Type 1 := ∀ x (hs : x ∈ (MM).X.PObj.smoothSet),
  Orx (FF) (hFr).toIsScFredholmSection x hs

/-! ## 2. The natural orientation -/

/-- The evaluations on the charts. -/
abbrev p1hpFZ (A : ∀ i, P1hmBd (t4gPsi Ob haut hfin Ψ i)) (i : ι) (z : S2)
    (x : (t4gPsi Ob haut hfin Ψ i).O) : E3 := p1hpT (A i).toB z x

/-- The evaluations on the model. -/
abbrev p1hpFT := p1zbMT (HC) (GG) (HH) (HS) (SP).1 (p1hpFZ A)

/-- The structure `ξ ↦ -ξ ∘ j` on the fibres of the model. -/
abbrev p1hpFJ := p1ohJW (HC) (GG) (HH) (SZ) (HS) (SP).1 (fun i => p1hpGJ (A i))

local notation "TT" => p1hpFT hcov hG hne hB H hPF h322 h16 hA hAL
local notation "JW" => p1hpFJ hcov hG hne hB H hPF h322 h16 hA hAL

/-- **`o` is an orientation of `∂̄_J` on the model of `W → Z` which is complex at every smooth
object with domain `S²`.** -/
def P1hpFNat (o : P1hpFOr hcov hG hne hB H hPF h322 h16 hA hAL k' δ') : Prop :=
  P1onIsSectionOr (hFr) o ∧ ∀ i, ∀ x ∈ p1hpGl (A i).toB, ∀ hs,
    P1zbCx (B := (MM).B) (hFr).toIsScFredholmSection (fun w v => crossL w v) (TT) (JW)
      (⟨ULift.up i, x⟩ : (MM).Obj) hs (o _ hs)

/-- **The orientation `o` read over the chart `i`.** -/
def p1hpF_rd (i : ι) (o : P1hpFOr hcov hG hne hB H hPF h322 h16 hA hAL k' δ') :
    P1hpFam (A := (A i).toB) (hA i).fr :=
  p1zbMRs (Jt := jStd) (HC) (GG) (HH) (HS) (SP).1 (LB) (fun i => (A i).g) (SP).2
    (fun i => (hA i).hz0) (fun i => (hA i).hz1) k' δ' (hBm) (hFr) (fun i => (hA i).fr)
    (fun i => (hA i).bump) (fun i => (hne i).some) i o

/-- The structure on the fibres over the charts is `p1hpJ`. -/
theorem p1hpF_cj (i : ι) : p1zbCJ (p1hmLD hne hB H hPF h322 h16 A) (fun i => p1hpGJ (A i)) i =
    p1hpJ (A i).toB := funext fun x => p1hpGJ_cj (A i) x

variable {k' δ'}

/-- **The reading over a chart is the natural orientation of the chart.** -/
theorem p1hpF_rd_nat (i : ι) {o : P1hpFOr hcov hG hne hB H hPF h322 h16 hA hAL k' δ'}
    (h : P1hpFNat hcov hG hne hB H hPF h322 h16 hA hAL k' δ' o) :
    P1hpNat (A := (A i).toB) (hA i).fr
      (p1hpF_rd hcov hG hne hB H hPF h322 h16 hA hAL k' δ' i o) := by
  refine ⟨p1zbMRs_isSectionOr (Jt := jStd) (HC) (GG) (HH) (HS) (SP).1 (LB) (fun i => (A i).g)
    (SP).2 (fun i => (hA i).hz0) (fun i => (hA i).hz1) k' δ' (hTm) (hBm) (hFr)
    (fun i => (hA i).fr) (fun i => (hA i).bump) (fun i => (hne i).some) i h.1, fun x hx hs => ?_⟩
  have k := p1zbMRs_cx (Jt := jStd) (HC) (GG) (HH) (HS) (SP).1 (LB) (fun i => (A i).g)
    (SP).2 (fun i => (hA i).hz0) (fun i => (hA i).hz1) k' δ' (hBm) (hFr)
    (fun i => (hA i).fr) (fun i => (hA i).bump) (fun i => (hne i).some) (fun w v => crossL w v)
    (p1hpFZ A) (fun i => p1hpGJ (A i)) i hs fun hs' => h.2 i x hx hs'
  rw [p1hpF_cj hne hB H hPF h322 h16 i] at k
  exact k

variable (k' δ') in
/-- **The natural orientation of `∂̄_J` on the model of `W → Z` exists**, for every family with
`P1hpOr` for each chart. -/
theorem p1hpF_exists (hO : ∀ i, P1hpOr (A i).toB) :
    ∃ o, P1hpFNat hcov hG hne hB H hPF h322 h16 hA hAL k' δ' o := by
  choose o ho using fun i => p1hpBd_exists (hA i) (hO i)
  refine ⟨p1zbMOr (Jt := jStd) (HC) (GG) (HH) (HS) (SP).1 (LB) (fun i => (A i).g) (SP).2
    (fun i => (hA i).hz0) (fun i => (hA i).hz1) k' δ' (hBm) (hFr) (fun i => (hA i).fr)
    (fun i => (hA i).bump) (fun i => (hne i).some) o,
    p1zbMOr_isSectionOr (Jt := jStd) (HC) (GG) (HH) (HS) (SP).1 (LB) (fun i => (A i).g) (SP).2
      (fun i => (hA i).hz0) (fun i => (hA i).hz1) k' δ' (hTm) (hBm) (hFr) (fun i => (hA i).fr)
      (fun i => (hA i).bump) (fun i => (hne i).some) fun i => (ho i).1, fun i x hx hs => ?_⟩
  refine p1zbMOr_cx (Jt := jStd) (HC) (GG) (HH) (HS) (SP).1 (LB) (fun i => (A i).g) (SP).2
    (fun i => (hA i).hz0) (fun i => (hA i).hz1) k' δ' (hBm) (hFr) (fun i => (hA i).fr)
    (fun i => (hA i).bump) (fun i => (hne i).some) (fun w v => crossL w v) (p1hpFZ A)
    (fun i => p1hpGJ (A i)) i (o := o) (fun hs' => ?_) hs
  rw [p1hpF_cj hne hB H hPF h322 h16 i]
  exact (ho i).2 x hx hs'

/-- **There is at most one natural orientation.** -/
theorem p1hpF_unique (hO : ∀ i, P1hpOr (A i).toB)
    {o o' : P1hpFOr hcov hG hne hB H hPF h322 h16 hA hAL k' δ'}
    (h : P1hpFNat hcov hG hne hB H hPF h322 h16 hA hAL k' δ' o)
    (h' : P1hpFNat hcov hG hne hB H hPF h322 h16 hA hAL k' δ' o') : o = o' :=
  p1zbMRs_ext (Jt := jStd) (HC) (GG) (HH) (HS) (SP).1 (LB) (fun i => (A i).g) (SP).2
    (fun i => (hA i).hz0) (fun i => (hA i).hz1) k' δ' (hBm) (hFr) (fun i => (hA i).fr)
    (fun i => (hA i).bump) (fun i => (hne i).some) fun i =>
      p1hpBd_unique (hA i) (hO i) (p1hpF_rd_nat hcov hG hne hB H hPF h322 h16 hA hAL i h)
        (p1hpF_rd_nat hcov hG hne hB H hPF h322 h16 hA hAL i h')

/-- **The natural orientation is invariant under all morphisms of the model** (2021 Definition
12.5.4). -/
theorem p1hpF_inv (hO : ∀ i, P1hpOr (A i).toB)
    {o : P1hpFOr hcov hG hne hB H hPF h322 h16 hA hAL k' δ'}
    (h : P1hpFNat hcov hG hne hB H hPF h322 h16 hA hAL k' δ' o) :
    (MM).E.IsOrInvariant (hMe) (hBm).hasScPlusSectionsThrough o := by
  refine p1zbM_inv (Jt := jStd) (HC) (GG) (HH) (HS) (SP).1 (LB) (fun i => (A i).g) (SP).2
    (fun i => (hA i).hz0) (fun i => (hA i).hz1) k' δ' (hTm) (hBm) (hFr) (hMe)
    (fun w v => crossL w v) (p1hpFZ A) (fun i => p1hpGJ (A i)) (fun i i' x x' hr z => ?_)
    (fun i i' x x' hr v => ?_) (fun i => (hO i).thin) h.1 fun i x hs hx => h.2 i x hx hs
  · obtain ⟨f⟩ := (p1hmLU_rel hne hB H hPF h322 h16 i x i' x').1 hr
    exact p1olEvS_iso f z
  · have hr' := (p1hmLU_rel hne hB H hPF h322 h16 i x i' x').1 hr
    exact p1hpGJ_geo (hA i).good (hA i').good hr'
      (p1zbT_geo (Ψ := LU) (D := p1hmLD hne hB H hPF h322 h16 A)
        (ob := fun i x => ((t4gPsi Ob haut hfin Ψ i).obj x).1) (Rep := fun i => (A i).Rep)
        (p1hmLU_rel hne hB H hPF h322 h16) (fun i => (hA i).good) hAL hr')
      (p1zbT_geo (Ψ := LU) (D := p1hmLD hne hB H hPF h322 h16 A)
        (ob := fun i x => ((t4gPsi Ob haut hfin Ψ i).obj x).1) (Rep := fun i => (A i).Rep)
        (p1hmLU_rel hne hB H hPF h322 h16) (fun i => (hA i).good) hAL
        (hr'.map StableMap.Iso.symm)) v

/-- **The natural orientation of the sc-Fredholm section `∂̄_J` of `W → Z`** (2021 Definition
16.6.5). -/
def p1hpF_rep (hO : ∀ i, P1hpOr (A i).toB)
    (o : P1hpFOr hcov hG hne hB H hPF h322 h16 hA hAL k' δ')
    (h : P1hpFNat hcov hG hne hB H hPF h322 h16 hA hAL k' δ' o) :
    OrientationRep (p1hmDbar hcov hG hne hB H hPF h322 h16 hA hAL k' δ') :=
  orientationRepOfSectionOrientation
    (sectionRepOfFunctor (gwStructure (t4g_tangentFaithful hG) (t4g_locallyFaithful hG)
      (p1hmFb hcov hG hne hB H hPF h322 h16 hA hAL) (p1hm_3_39 hcov hG hne hB H hPF h322 h16 hA hAL)
      (p1hmCover hcov hG hne hB H hPF h322 h16 hA hAL)) rfl _ (hMe).1) rfl
    (hMe) (hTm) (hBm) (hFr) o h.1 (p1hpF_inv hcov hG hne hB H hPF h322 h16 hA hAL hO h)

end Glue

end GWMemoir
