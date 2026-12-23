import GWMemoir.P1Hy2
import GWMemoir.P1Hx2
import GWMemoir.P1BunC2

/-!
# The bundle data of a chart at a twisted triple point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorems 1.10, 1.11 and 1.12
(pp. 7–9), Proposition 4.7 and §4.4, for the charts `p1hgUnif` of `GWMemoir.P1Hg4` in a family.

* **`p1hyBd`**: the bundle data `P1hmBd` over the chart: the fibre over `(λ, a, η)` is
  `ρ_a(F_c)`, a vector represents the forms of `GWMemoir.P1Hy2` along the map of the object, and
  the section is `f′ + s_A`;
* **`p1hyBd_good`**, **`p1hyBd_rep`**: every vector represents a form, a form has at most one
  representative, the chart is injective on isomorphism classes, the section represents `∂̄_J`;
* **`p1hyBd_h47`**, **`p1hyBd_chartProps`**, **`p1hyBd_fillerIndex`**, **`p1hyBd_tame`**:
  Proposition 4.7, `ChartProps` and the filling index `6` at every smooth point, and the section is
  sc-Fredholm with tame germs;
* **`p1hyBd_hz0`**: the section vanishes at the holomorphic objects;
* `p1hyBd_chart`, `p1hyBd_ev`: the conditions on the base and the evaluation.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Bd

variable {C : NTChart sphTree2 ntCentre2} {D : P1hgDat} (F : P1hyFit C D)
  (hle : P1NBLe C) (hE : P1TripObjE0 C) (h1 : ∀ j, (ntA2 C).s0 j = 1)
  (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D)
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (hs : p1hgOb C hle hE isCutoff_stdCutoff h ⊆ ⋃ i, Ob i)

local notation "ΦT" => p1bcTFam C
local notation "OT" => p1hgO C isCutoff_stdCutoff D
local notation "HO" => p1hg_isScRetract C isCutoff_stdCutoff D
local notation "O0" => p1hgO0 C isCutoff_stdCutoff D

/-! ## 1. The bundle data -/

variable (Ob) (haut) in
/-- **The chart in the family** of categories. -/
abbrev p1hyPhi : (t4gCat Ob haut).Uniformizer :=
  t4gLiftU (hfin' := t4gOb_finite Ob haut) hs (p1hgUnif C hle hE h1 isCutoff_stdCutoff h)

local notation "ΨT" => p1hyPhi hle hE h1 h Ob haut hs

variable (haut)

lemma p1hyPhi_obj (x : (ΨT).O) : ((ΨT).obj x).1 = p1hyOb hle hE h x.down := rfl

/-- The fibre of the total space over a point. -/
def p1hyFibCLE (x : ULift.{1} OT) :
    (p1bgP (O := OT) (ΦT) ⁻¹' {x}) ≃L[ℝ] p1bgFib (ΦT) x where
  toLinearEquiv := (p1bgFibEquiv (ΦT) x).linearEquiv ℝ
  continuous_toFun := (((continuous_snd.comp continuous_subtype_val).comp
    continuous_uliftDown).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_uliftUp.comp
    ((continuous_const.prodMk continuous_subtype_val).subtype_mk _)).subtype_mk _

/-- **The fibres `L(λ, a, η) = ρ_a(F_c)`**, with the trivial action. -/
def p1hyRep : GwIsoBunRep (ΨT) (ULift.{1} ((ΦT).X 0)) where
  L q := p1fLU (ΦT) q.down.1.1
  isClosed_L _ := (p1f_isClosed_L (ΦT) _).preimage ContinuousLinearEquiv.ulift.continuous
  act _ := ContinuousLinearMap.id ℝ _
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_mem _ _ _ h := h

/-- The trivial action of the group of the chart on the total space. -/
@[instance_reducible] def p1hyAct : MulAction (ΨT).G (P1bgY (O := OT) (ΦT)) where
  smul _ k := k
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- **The strong bundle over the chart** with fibre `ρ_a(F_c)` over `(λ, a, η)`. -/
def p1hyB : GwIsoBunData (ΨT) (ULift.{1} ((ΦT).X 0)) where
  rep := p1hyRep hle hE h1 h haut hs
  K := P1bgY (O := OT) (ΦT)
  p := p1bgP (O := OT) (ΦT)
  addK q := p1bgFibAddCommGroup (O := OT) (ΦT) q
  modK q := p1bgFibModule (O := OT) (ΦT) q
  B := p1bgBundle (HO) (O0) (p1hyDB F)
  actK := p1hyAct hle hE h1 h haut hs
  p_smul _ _ := rfl
  isStrongBundleMap_smul _ :=
    StrongBundle.IsStrongBundleMap.id (p1bgBundle (HO) (O0) (p1hyDB F))
  fiber q := (p1hyFibCLE (show ULift.{1} OT from q)).trans (p1fUpCLE (ΦT) _)
  fiber_smul _ _ := rfl

/-- **The bundle data over the chart at a twisted triple point.** -/
def p1hyBd : P1hmBd (ΨT) where
  F := ULift.{1} ((ΦT).X 0)
  D := p1hyB F hle hE h1 h haut hs
  Rep k ξ := (p1hyAt F hle hE h ((p1hyB F hle hE h1 h haut hs).p k).down).Rep
    ((p1hyB F hle hE h1 h haut hs).fiber _ ⟨k, rfl⟩) ξ
  g x := p1hyg F h x.down

local notation "𝒜" => p1hyBd F hle hE h1 h haut hs

/-- **The section through the fibres** is `x ↦ (x, f′(x) + s_A(x))`. -/
theorem p1hyBd_sec : (𝒜).sec = p1bgSec (p1hySec_fix F h) := by
  funext z
  refine (p1hyB F hle hE h1 h haut hs).ext ((p1hyB F hle hE h1 h haut hs).p_lift z _) ?_
  exact ((p1hyB F hle hE h1 h haut hs).ι_lift z (p1hyg F h z.down)).trans rfl

/-! ## 2. The forms -/

/-- **The conditions on the bundle chart with forms hold.** -/
theorem p1hyBd_good : (𝒜).toB.Good where
  ex k := (p1hyAt F hle hE h _).ex _
  uniq k k' hk f ξ h2 h3 := by
    have key : ∀ (y : (ΨT).O) (e : (p1hyB F hle hE h1 h haut hs).p k' = y)
        (f : (p1hyOb hle hE h y.down).Iso (p1hyOb hle hE h ((p1hyB F hle hE h1 h haut hs).p k').down))
        (ξ : Form E2 (p1hyOb hle hE h y.down).dom) (v : (p1hyB F hle hE h1 h haut hs).rep.L y),
        (p1hyAt F hle hE h y.down).Rep v ξ →
        (p1hyAt F hle hE h ((p1hyB F hle hE h1 h haut hs).p k').down).Rep
          ((p1hyB F hle hE h1 h haut hs).fiber _ ⟨k', rfl⟩) (f.symm.φ.pullbackForm ξ) →
        (v : ULift.{1} ((ΦT).X 0)) = (p1hyB F hle hE h1 h haut hs).ι k' := by
      rintro _ rfl f ξ v h2 h3
      obtain rfl := haut _ ((ΨT).obj ((p1hyB F hle hE h1 h haut hs).p k')).2 f
      have e : (StableMap.Iso.refl (p1hyOb hle hE h
          ((p1hyB F hle hE h1 h haut hs).p k').down)).symm.φ.pullbackForm ξ = ξ :=
        NodalSurface.Iso.pullbackForm_of_eq_id _ (fun _ => rfl) ξ
      exact congrArg Subtype.val ((p1hyAt F hle hE h _).uniq _ _ _ h2 (e ▸ h3))
    exact (p1hyB F hle hE h1 h haut hs).ext hk (key _ hk.symm f ξ _ h2 h3)
  rigid x f := haut _ ((ΨT).obj x).2 f
  inj x y e := ULift.ext _ _ ((p1hg_iso_iff C hle hE h1 isCutoff_stdCutoff h x.down y.down).1 e)

/-- **The section represents `∂̄_J`.** -/
theorem p1hyBd_rep (x : (ΨT).O) :
    (𝒜).Rep ((𝒜).sec x) (((ΨT).obj ((𝒜).D.p ((𝒜).sec x))).1.dbar jStd) := by
  have key : ∀ (k : (p1hyB F hle hE h1 h haut hs).K) (e : (p1hyB F hle hE h1 h haut hs).p k = x),
      (p1hyB F hle hE h1 h haut hs).fiber x ⟨k, e⟩ = p1hyg F h x.down →
      (𝒜).Rep k (((ΨT).obj ((p1hyB F hle hE h1 h haut hs).p k)).1.dbar jStd) := by
    rintro k rfl e
    change (p1hyAt F hle hE h _).Rep ((p1hyB F hle hE h1 h haut hs).fiber _ ⟨k, rfl⟩) _
    rw [e]
    exact (p1hyAt F hle hE h _).sec
  exact key _ ((p1hyB F hle hE h1 h haut hs).p_lift x _)
    (gwIsoBun_fiber_lift (p1hyB F hle hE h1 h haut hs) x _)

/-- **The section vanishes where `∂̄_J` does**: a vector which represents the zero form is
`J`-invariant. -/
theorem p1hyBd_hz0 (x : (ΨT).O) (hx : ((ΨT).obj x).1.dbar jStd = 0) : (𝒜).g x = 0 := by
  have h2 := (p1hyAt F hle hE h x.down).sec
  have e : (p1hyOb hle hE h x.down).dom.dbar jStd (p1hyOb hle hE h x.down).u = 0 := hx
  rw [e] at h2
  have h3 := (p1hyAt F hle hE h x.down).cx _ _ h2
  have e2 : (fun p => ((0 : Form E2 (p1hyOb hle hE h x.down).dom) p).comp
      ((p1hyOb hle hE h x.down).dom.j.J p)) = (0 : Form E2 (p1hyOb hle hE h x.down).dom) :=
    funext fun _ => ContinuousLinearMap.zero_comp _
  rw [e2] at h3
  have h4 := (p1hyAt F hle hE h x.down).uniq _ _ _ h3 h2
  have h5 := p1hyJ_sq (C := C) x.down.1.1 (p1hyg F h x.down)
  rw [h4, h4] at h5
  have h6 : (2 : ℝ) • p1hyg F h x.down = 0 := by
    rw [two_smul]; nth_rewrite 1 [h5]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h6).resolve_left two_ne_zero

/-! ## 3. The Fredholm property -/

/-- **Proposition 4.7** for the section. -/
theorem p1hyBd_h47 : Prop_4_7_section (𝒜).D.B (𝒜).sec := by
  rw [p1hyBd_sec]
  exact p1ho_sec_prop_4_7 (HO) (O0) (p1hyDB F) (p1hyG₀_fix F) (p1hyTw_fix F h)
    (p1hyG₀_prop_4_7 F) (p1hyTw_plus F)

/-- **`ChartProps` at every smooth point.** -/
theorem p1hyBd_chartProps :
    ∀ x ∈ (ΨT).P.smoothSet, ChartProps (B := (𝒜).D.B) (𝒜).sec x := by
  intro x hx
  rw [p1hyBd_sec]
  exact p1ho_chartProps (HO) (O0) (p1hyDB F) (p1hyG₀_fix F) (p1hyTw_fix F h)
    (p1hyG₀_prop_4_7 F).1 (p1hyTw_plus F) (p1hyG₀_point F) x hx

/-- **The filling index is `6`** at every smooth point. -/
theorem p1hyBd_fillerIndex :
    ∀ x ∈ (ΨT).P.smoothSet, Index46FFillerIndex (𝒜).D.B (𝒜).sec x 6 := by
  intro x hx
  rw [p1hyBd_sec]
  exact p1ho_fillerIndex (HO) (O0) (p1hyDB F) (p1hyG₀_fix F) (p1hyTw_fix F h)
    (p1hyG₀_prop_4_7 F).1 (p1hyTw_plus F) (p1hyG₀_point F) (p1hyG₀_idx F) x hx

/-- **The section is sc-Fredholm, with tame germs.** -/
theorem p1hyBd_tame : (𝒜).D.B.IsScFredholmSection (𝒜).sec ∧
    (𝒜).D.B.IsScFredholmSectionTame (𝒜).sec := by
  rw [p1hyBd_sec]
  exact p1ho_tame (HO) (O0) (p1hyDB F) (p1hyG₀_fix F) (p1hyTw_fix F h)
    (p1hyG₀_prop_4_7 F) (p1hyTw_plus F) (p1hyG₀_point F)

/-! ## 4. The base and the evaluation -/

theorem p1hyBd_chart : P1ChartGood (ΨT).P :=
  p1_chartGood_parRetract (V := ℂ × (Fin sphTree2.k → ℂ)) (HO) (quadDominated_ntEuSc C) (O0)

theorem p1hyBd_ev : (ΨT).P.IsScSmoothMap (powMPolyfold E2 S2 3)
    fun x => ULift.up (evObj (subLabel (⋃ i, Ob i) (t4gOb_finite Ob haut)) ((ΨT).obj x)) :=
  p1hx_hg_evObj C hle hE h1 isCutoff_stdCutoff h hs rfl

end Bd

end GWMemoir
