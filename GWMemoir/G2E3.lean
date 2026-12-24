import GWMemoir.G2E2
import GWMemoir.Torus4ZS2
import GWMemoir.P1Ev
import GWMemoir.GwIsoMixCont

/-!
# The evaluation at the marked point on the null-homotopic stable maps of genus `1` into `E / Λ`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9: the
evaluation maps are sc-smooth), read through the 2021 book, Definition 16.1.8, for the family of
`GWMemoir.G2E2`.

The marked point lies in the core of the glued surface, so the value of `⊕_a η_v` there is
`η_v(m)` for every `a`; it is a bounded linear function of `v`.

* `g2eVal`, `g2eEvObj`: the value of a stable map with one marked point at the marked point, and
  the same on the objects, as a point of `ULift (E / Λ)`; constant on isomorphism classes.
* **`g2e_val_node`**: `ev(a, [v]) = [(⊕_a η_v)(m)]`, `= [η_v(m)]`; **`g2e_val_tor`**:
  `ev(τ, [w]) = [(⊕_c η_w)(0)]`, `= [η_w(m)]`.
* `g2e_ev_node_isScSmoothMap`, `g2e_ev_tor_isScSmoothMap`, **`g2eCharts_ev`**,
  **`g1yfCharts_ev`**: `ev` is sc-smooth on every chart.
* **`g2eEv`**: `ev : Z → E / Λ` as an sc-smooth map of polyfolds for every family of bundles over
  the charts of `g2eCharts` with `G2cData`; `g2eEv_π`, `g2eEv_node`, `g2eEv_tor`: its values.
  `g2eEvFull`: the same over `g1yfCharts`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev Polyfold.PolyfoldClass

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The value at the marked point -/

section Val

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {k : ℕ} {d : ℝ}

/-- The value `u(m)` at the marked point. -/
def g2eVal (α : StableMap om 1 k d) : Q := α.u (α.dom.marked 0)

theorem g2eVal_iso {α β : StableMap om 1 k d} (f : α.Iso β) : g2eVal α = g2eVal β := by
  have h := f.comm (α.dom.marked 0)
  rw [f.φ.marked 0] at h
  exact h.symm

variable {Ob : Set (StableMap om 1 k d)} {hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β)}

/-- The value at the marked point on the objects. -/
def g2eEvObj (α : (gwSub Ob hfin).Obj) : ULift.{1} Q := ULift.up (g2eVal α.1)

/-- It is the evaluation `evObj` of `GWMemoir.Evaluation` for the label of `gwSub`. -/
theorem g2eEvObj_eq (α : (gwSub Ob hfin).Obj) : (g2eEvObj α).down = evObj (subLabel Ob hfin) α 0 :=
  rfl

theorem g2eEvObj_mor (φ : (gwSub Ob hfin).Mor) :
    g2eEvObj ((gwSub Ob hfin).toGroupoidStr.src φ) =
      g2eEvObj ((gwSub Ob hfin).toGroupoidStr.tgt φ) :=
  congrArg ULift.up (g2eVal_iso φ.1.2.2)

end Val

/-! ## 2. The charts -/

section Charts

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β) {c : ℂ}
  (hc0 : c ≠ 0) (hc1 : ‖c‖ < gwIsoKP_a1 A hF)

local notation "NP" => g1ydNP L S j hD hF hδ0 hβ
local notation "NOb" => g1ydNObj L hsq hskew S j hD hS hF hδ0 hδ hβ
local notation "TF" => g1ye_torFam L S j hD hS hF hδ0 hβ hc0 hc1
local notation "PP" => g1ydTP L S j hD hF hδ0 hβ hc1

/-- **The value of the glued map at the marked point is `η_v(m)`**, for every `a ≠ 0`. -/
theorem g2e_G_zero {a : ℂ} (ha0 : a ≠ 0) (hlt : ‖a‖ < 1 / 2)
    (v : (sectionSc A δ h0 hmono hD) 0) :
    g1ya_G hD β ha0 hlt v 0 = gwIsoU_eta hD v (pt 0) := by
  have h : (g1ya_e ha0 hlt).symm (0 : G1yaT) = gwIsoT_mark a := by
    rw [Equiv.symm_apply_eq]
    exact (gwIsoT_Phi_mark (a := a)).symm
  rw [g1ya_G_apply, h]
  exact gwIsoG_u_core _

/-- **`ev(a, [v]) = [η_v(m)]`**, `= [(⊕_a η_v)(m)]` as the marked point is in the core. -/
theorem g2e_val_node (x : gwIsoLF_O S j hD hF hδ0 hβ) :
    g2eVal (NOb (NP x)) = torusPi L (gwIsoU_eta hD x.down.1.2 (pt 0)) := by
  by_cases h : x.down.1.1 = 0
  · exact congrArg g2eVal (g1ydNObj_zero L hsq hskew S j hD hS hF hδ0 hδ hβ x h)
  · exact congrArg g2eVal (g1ydNObj_ne L hsq hskew S j hD hS hF hδ0 hδ hβ x h)

/-- The value at the marked point of `S_a` of the glued map. -/
theorem g2e_val_node_glued (x : gwIsoLF_O S j hD hF hδ0 hβ) :
    g2eVal (NOb (NP x)) =
      torusPi L (gwIsoG_u β x.down.1.1 (gwIsoU_eta hD x.down.1.2) (gwIsoT_mark x.down.1.1)) :=
  g2e_val_node L hsq hskew S j hD hS hF hδ0 hδ hβ x

/-- **`ev(τ, [w]) = [(⊕_c η_w)(0)]`.** -/
theorem g2e_val_tor (q : g1ya_torO S j hD hF hδ0 hβ hc1) :
    g2eVal ((TF).Psi hsq hskew (δ 0) (PP q)) =
      torusPi L (g1ye_fO S j hD hF hδ0 hβ hc0 hc1 q 0) :=
  congrArg g2eVal (g1ye_torFam_Psi L hsq hskew S j hD hS hF hδ0 hβ hc0 hc1 q)

/-- `ev(τ, [w]) = [η_w(m)]`. -/
theorem g2e_val_tor' (q : g1ya_torO S j hD hF hδ0 hβ hc1) :
    g2eVal ((TF).Psi hsq hskew (δ 0) (PP q)) = torusPi L (gwIsoU_eta hD q.down.1.2 (pt 0)) :=
  (g2e_val_tor L hsq hskew S j hD hS hF hδ0 hβ hc0 hc1 q).trans
    (congrArg (torusPi L) (g2e_G_zero hD _ _ _))

variable [Fact L.Cocompact]

/-- **`E / Λ` as a finite-dimensional M-polyfold**, on `ULift (E / Λ)`. -/
abbrev g2eTPoly : MPolyfold (ULift.{1} (TorusQ L)) :=
  manifoldMPolyfold 𝓘(ℝ, E) (TorusQ L) (Homeomorph.ulift.{1})

local notation "MQ" => g2eTPoly L

/-- `ULift.up : E / Λ → ULift (E / Λ)` is sc-smooth. -/
theorem g2e_up_isScSmoothMap :
    (zsTPoly L).IsScSmoothMap MQ (ULift.up : TorusQ L → ULift.{1} (TorusQ L)) :=
  p1ev_isScSmoothMap_of_contMDiff (Homeomorph.refl _) Homeomorph.ulift contMDiff_id

/-- **`ev` is sc-smooth on `{(a, [v])}`.** -/
theorem g2e_ev_node_isScSmoothMap : (g1ydNPoly L S j hD hF hδ0 hβ).IsScSmoothMap MQ
    fun z => ULift.up (g2eVal (NOb z)) := by
  refine g1yd_isScSmoothMap_of_lift (g1ydNP_isLocalScDiffeo L S j hD hF hδ0 hβ)
    (g1ydNP_surjective L S j hD hF hδ0 hβ) ?_
  refine ((g2e_up_isScSmoothMap L).comp (zs_affine_isScSmoothMap L
    (gwIsoLS_isScRetract_core S j hβ hF hD hδ0) (gwIsoLF_o0 S j hD hF hδ0 hβ)
    (gwIsoMix_evalCLM hD (pt 0)) 0)).congr fun x _ => ?_
  refine congrArg ULift.up (Eq.trans ?_ (g2e_val_node L hsq hskew S j hD hS hF hδ0 hδ hβ x).symm)
  exact congrArg (torusPi L) (zero_add _)

/-- **`ev` is sc-smooth on `{(τ, [w])}`.** -/
theorem g2e_ev_tor_isScSmoothMap : (g1ydTPoly L S j hD hF hδ0 hβ hc1).IsScSmoothMap MQ
    fun z => ULift.up (g2eVal ((TF).Psi hsq hskew (δ 0) z)) := by
  refine g1yd_isScSmoothMap_of_lift (g1ydTP_isLocalScDiffeo L S j hD hF hδ0 hβ hc1)
    (g1ydTP_surjective L S j hD hF hδ0 hβ hc1) ?_
  refine ((g2e_up_isScSmoothMap L).comp (zs_affine_isScSmoothMap L
    (g1ya_tor_isScRetract S j hD hF hδ0 hβ hc1) (g1ya_tor_o0 S j hD hF hδ0 hβ hc1)
    (gwIsoMix_evalCLM hD (pt 0)) 0)).congr fun x _ => ?_
  refine congrArg ULift.up
    (Eq.trans ?_ (g2e_val_tor' L hsq hskew S j hD hS hF hδ0 hβ hc0 hc1 x).symm)
  exact congrArg (torusPi L) (zero_add _)

variable {ι : Type} {τ₀ : ι → G1ybSh} {D : ι → Set G1ybSh} (hsl : ∀ i, G1ybIsSlice (τ₀ i) (D i))
  {r : ℝ} (hr : 0 < r)

local notation "CH" => g1yfCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl
local notation "CR" => g2eCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl hr

/-- **`ev` is sc-smooth on the charts over `|a| < a₁`.** -/
theorem g1yfCharts_ev : ∀ i, (CH i).P.IsScSmoothMap MQ fun q => g2eEvObj ((CH i).obj q)
  | none => g2e_ev_node_isScSmoothMap L hsq hskew S j hD hS hF hδ0 hδ hβ
  | some i =>
      haveI := g1ye_torFam_nonempty L S j hD hS hF hδ0 hβ hc0 hc1 ⟨τ₀ i, (hsl i).mem⟩
      (g2e_ev_tor_isScSmoothMap L hsq hskew S j hD hS hF hδ0 hβ hc0 hc1).comp
        (MPolyfold.isScSmoothMap_subtypeVal ((TF).isOpen_OD (hsl i)))

/-- **`ev` is sc-smooth on the charts of the family with radius `r`.** -/
theorem g2eCharts_ev : ∀ i, (CR i).P.IsScSmoothMap MQ fun q => g2eEvObj ((CR i).obj q)
  | none => (g2e_ev_node_isScSmoothMap L hsq hskew S j hD hS hF hδ0 hδ hβ).comp
      (MPolyfold.isScSmoothMap_subtypeVal
        (g2eNodeSl L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl hr).isOpen)
  | some i => g1yfCharts_ev L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl (some i)

/-! ## 3. The map of polyfolds -/

section Map

variable [Countable ι] {Λ : Type*} [Group Λ] [TopologicalSpace Λ] [IsTopologicalGroup Λ]
  [T2Space Λ]
variable {F : Option ι → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]

/-- **The evaluation `ev : Z → E / Λ` as an sc-smooth map of polyfolds** (2021 Definition 16.1.8),
for the bundle of any family with `G2cData` over the charts with radius `r`. -/
def g2eEv {I : G1ycInv (CR) Λ} {DD : ∀ i, GwIsoBunData (CR i) (F i)} {T : G2cCocycle DD}
    (hH : G2cData I T) :
    ScMap (g2eBun hH).polyfold (manifoldClass 𝓘(ℝ, E) (TorusQ L) Homeomorph.ulift.{1}) :=
  g2eFam_ev hH MQ g2eEvObj g2eEvObj_mor
    (g2eCharts_ev L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl hr)

variable {I : G1ycInv (g2eCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl hr) Λ}
  {DD : ∀ i, GwIsoBunData
    (g2eCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl hr i) (F i)}
  {T : G2cCocycle DD} (hH : G2cData I T)

local notation "EV" => g2eEv L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl hr hH

/-- **`ev([α]) = u(m)`.** -/
theorem g2eEv_π (α : (gwSub (g1yfOb L hsq hskew (δ 0)) g1yfOb_finite).Obj) :
    ((EV).toFun ((gwSub (g1yfOb L hsq hskew (δ 0)) g1yfOb_finite).toGroupoidStr.π α)).down =
      α.1.u (α.1.dom.marked 0) := rfl

/-- **`ev(a, [v]) = [(⊕_a η_v)(m)]`** in the node chart. -/
theorem g2eEv_node (x : gwIsoLF_O S j hD hF hδ0 hβ)
    (hx : NP x ∈ (g2eNodeSl L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl hr).V) :
    ((EV).toFun ((gwSub (g1yfOb L hsq hskew (δ 0)) g1yfOb_finite).toGroupoidStr.π
      ((CR none).obj ⟨NP x, hx⟩))).down =
      torusPi L (gwIsoG_u β x.down.1.1 (gwIsoU_eta hD x.down.1.2) (gwIsoT_mark x.down.1.1)) :=
  g2e_val_node_glued L hsq hskew S j hD hS hF hδ0 hδ hβ x

/-- **`ev(τ, [w]) = [(⊕_c η_w)(0)]`** in the torus charts. -/
theorem g2eEv_tor (i : ι) (q : g1ya_torO S j hD hF hδ0 hβ hc1) (hq : PP q ∈ (TF).OD (D i)) :
    ((EV).toFun ((gwSub (g1yfOb L hsq hskew (δ 0)) g1yfOb_finite).toGroupoidStr.π
      ((CR (some i)).obj ⟨PP q, hq⟩))).down =
      torusPi L (g1ye_fO S j hD hF hδ0 hβ hc0 hc1 q 0) :=
  g2e_val_tor L hsq hskew S j hD hS hF hδ0 hβ hc0 hc1 q

end Map

/-- **The evaluation over the family `g1yfCharts`**, `|a| < a₁`. -/
def g2eEvFull [Countable ι] {Λ : Type*} [Group Λ] [TopologicalSpace Λ] [IsTopologicalGroup Λ]
    [T2Space Λ] {F : Option ι → Type 1} [∀ i, NormedAddCommGroup (F i)]
    [∀ i, NormedSpace ℝ (F i)] [∀ i, CompleteSpace (F i)] [∀ i, Nonempty (CH i).O]
    {I : G1ycInv (CH) Λ} {DD : ∀ i, GwIsoBunData (CH i) (F i)} {T : G2cCocycle DD}
    (hH : G2cData I T) :
    ScMap (g2eBun hH).polyfold (manifoldClass 𝓘(ℝ, E) (TorusQ L) Homeomorph.ulift.{1}) :=
  g2eFam_ev hH MQ g2eEvObj g2eEvObj_mor
    (g1yfCharts_ev L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl)

end Charts

end GWMemoir
