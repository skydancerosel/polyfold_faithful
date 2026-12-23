import GWMemoir.P1Hz6
import GWMemoir.P1Hx2
import GWMemoir.P1Ht11
import GWMemoir.P1Hm9

/-!
# The bundle data with forms over a chart at a twisted centre on the chain

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorems 1.8, 1.10, 1.11
(pp. 8–9), Propositions 3.39, 4.7, 4.23, 4.25 and Theorem 4.6, for the uniformizing family
`p1hhUnif` of `GWMemoir.P1Hh6`.

* `p1hzPhi`: the family `p1hhUnif` on a category of stable maps which contains its objects;
* `p1hzB`: the strong bundle with fibres `P_a(F₀)` over it;
* **`p1hzBd`**: the bundle data with forms (`P1hmBd`), with the section `g + s_A`;
* `p1hzBd_good`, `p1hzBd_rep`: every vector represents a form, a form has at most one
  representative, and the section represents `∂̄_J`;
* `p1hzBd_h47`, `p1hzBd_chartProps`, `p1hzBd_fillerIndex`, `p1hzBd_tame`: Proposition 4.7,
  `ChartProps` and the filling index `6` at every smooth point, tame germs;
* **`p1hzBd_ok`**: all conditions `P1hmBd.Ok` with the index `6`;
* **`p1hz_exists_ok`**: they hold for a chart at every twisted centre of the class `[ℙ¹]`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Bd

variable {C : NTChart chain3 ntCentre3} {D : P1hhDat} (F : P1hzFit C D.r) (h : P1hhOK C D)
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (hs : p1hhOb C isCutoff_stdCutoff h ⊆ ⋃ i, Ob i)

local notation "ΦC" => p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam C)
local notation "OC" => p1hhO C isCutoff_stdCutoff D
local notation "HO" => p1hh_isScRetract C isCutoff_stdCutoff D
local notation "O0" => p1hhO0 C isCutoff_stdCutoff D

/-! ## 1. The bundle data -/

variable (Ob) (haut) in
/-- **The chart in the family** of categories. -/
abbrev p1hzPhi : (t4gCat Ob haut).Uniformizer :=
  t4gLiftU (hfin' := t4gOb_finite Ob haut) hs (p1hhUnif C isCutoff_stdCutoff h F.h1 F.hL)

local notation "ΨC" => p1hzPhi F h Ob haut hs

variable (haut)

theorem p1hzPhi_obj (x : (ΨC).O) : ((ΨC).obj x).1 = p1hhObj h x.down := rfl

/-- **The fibres `L((a₁, a₂), η) = P_a(F₀)`**, with the trivial action. -/
def p1hzRep : GwIsoBunRep (ΨC) (ULift.{1} ((ΦC).X 0)) where
  L q := p1fLU (ΦC) q.down.1.1
  isClosed_L _ := (p1f_isClosed_L (ΦC) _).preimage ContinuousLinearEquiv.ulift.continuous
  act _ := ContinuousLinearMap.id ℝ _
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_mem _ _ _ h := h

/-- The trivial action of the group of the chart on the total space. -/
@[instance_reducible] def p1hzAct : MulAction (ΨC).G (P1bgY (O := OC) (ΦC)) where
  smul _ k := k
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- **The strong bundle over the chart** with fibre `P_a(F₀)` over `((a₁, a₂), η)`. -/
def p1hzB : GwIsoBunData (ΨC) (ULift.{1} ((ΦC).X 0)) where
  rep := p1hzRep F h haut hs
  K := P1bgY (O := OC) (ΦC)
  p := p1bgP (O := OC) (ΦC)
  addK q := p1bgFibAddCommGroup (O := OC) (ΦC) q
  modK q := p1bgFibModule (O := OC) (ΦC) q
  B := p1bgBundle (HO) (O0) (p1hzDB F)
  actK := p1hzAct F h haut hs
  p_smul _ _ := rfl
  isStrongBundleMap_smul _ :=
    StrongBundle.IsStrongBundleMap.id (p1bgBundle (HO) (O0) (p1hzDB F))
  fiber q := (p1htFibCLE (ΦC) (show ULift.{1} OC from q)).trans (p1fUpCLE (ΦC) _)
  fiber_smul _ _ := rfl

/-- **The bundle data over the chart at a twisted centre on the chain.** -/
def p1hzBd : P1hmBd (ΨC) where
  F := ULift.{1} ((ΦC).X 0)
  D := p1hzB F h haut hs
  Rep k ξ := (p1hzAt F h ((p1hzB F h haut hs).p k).down).Rep
    ((p1hzB F h haut hs).fiber _ ⟨k, rfl⟩) ξ
  g x := p1hzg F h x.down

local notation "𝒜" => p1hzBd F h haut hs

/-- **The section through the fibres** is `x ↦ (x, g(x) + s_A(x))`. -/
theorem p1hzBd_sec : (𝒜).sec = p1bgSec (p1hzSec_fix F h) := by
  funext z
  refine (p1hzB F h haut hs).ext ((p1hzB F h haut hs).p_lift z _) ?_
  exact ((p1hzB F h haut hs).ι_lift z (p1hzg F h z.down)).trans rfl

/-! ## 2. The forms -/

/-- **The vectors are exactly the forms of the class.** -/
theorem p1hzBd_good : (𝒜).toB.Good where
  ex k := (p1hzAt F h _).ex _
  uniq k k' hk f ξ h2 h3 := by
    have key : ∀ (y : (ΨC).O) (e : (p1hzB F h haut hs).p k' = y)
        (f : (p1hhObj h y.down).Iso (p1hhObj h ((p1hzB F h haut hs).p k').down))
        (ξ : Form E2 (p1hhObj h y.down).dom) (v : (p1hzB F h haut hs).rep.L y),
        (p1hzAt F h y.down).Rep v ξ →
        (p1hzAt F h ((p1hzB F h haut hs).p k').down).Rep
          ((p1hzB F h haut hs).fiber _ ⟨k', rfl⟩) (f.symm.φ.pullbackForm ξ) →
        (v : ULift.{1} ((ΦC).X 0)) = (p1hzB F h haut hs).ι k' := by
      rintro _ rfl f ξ v h2 h3
      obtain rfl := haut _ ((ΨC).obj ((p1hzB F h haut hs).p k')).2 f
      have e : (StableMap.Iso.refl (p1hhObj h
          ((p1hzB F h haut hs).p k').down)).symm.φ.pullbackForm ξ = ξ :=
        NodalSurface.Iso.pullbackForm_of_eq_id _ (fun _ => rfl) ξ
      exact congrArg Subtype.val ((p1hzAt F h _).uniq _ _ _ h2 (e ▸ h3))
    exact (p1hzB F h haut hs).ext hk (key _ hk.symm f ξ _ h2 h3)
  rigid x f := haut _ ((ΨC).obj x).2 f
  inj x y e := ULift.ext _ _ ((p1hh_iso_iff h F.h1 F.hL x.down y.down).1 e)

/-- **The section represents `∂̄_J`.** -/
theorem p1hzBd_rep (x : (ΨC).O) :
    (𝒜).Rep ((𝒜).sec x) (((ΨC).obj ((𝒜).D.p ((𝒜).sec x))).1.dbar jStd) := by
  have key : ∀ (k : (p1hzB F h haut hs).K) (e : (p1hzB F h haut hs).p k = x),
      (p1hzB F h haut hs).fiber x ⟨k, e⟩ = p1hzg F h x.down →
      (𝒜).Rep k (((ΨC).obj ((p1hzB F h haut hs).p k)).1.dbar jStd) := by
    rintro k rfl e
    change (p1hzAt F h _).Rep ((p1hzB F h haut hs).fiber _ ⟨k, rfl⟩) _
    rw [e]
    exact (p1hzAt F h _).sec
  exact key _ ((p1hzB F h haut hs).p_lift x _)
    (gwIsoBun_fiber_lift (p1hzB F h haut hs) x _)

/-! ## 3. The Fredholm property -/

/-- **Proposition 4.7** for the section. -/
theorem p1hzBd_h47 : Prop_4_7_section (𝒜).D.B (𝒜).sec := by
  rw [p1hzBd_sec]
  exact p1ho_sec_prop_4_7 (HO) (O0) (p1hzDB F) (p1hzG₀_fix F) (p1hzTw_fix F h)
    (p1hzG₀_prop_4_7 F) (p1hzTw_plus F)

/-- **`ChartProps` at every smooth point.** -/
theorem p1hzBd_chartProps :
    ∀ x ∈ (ΨC).P.smoothSet, ChartProps (B := (𝒜).D.B) (𝒜).sec x := by
  intro x hx
  rw [p1hzBd_sec]
  exact p1ho_chartProps (HO) (O0) (p1hzDB F) (p1hzG₀_fix F) (p1hzTw_fix F h)
    (p1hzG₀_prop_4_7 F).1 (p1hzTw_plus F) (p1hzG₀_point F) x hx

/-- **The filling index is `6`** at every smooth point. -/
theorem p1hzBd_fillerIndex :
    ∀ x ∈ (ΨC).P.smoothSet, Index46FFillerIndex (𝒜).D.B (𝒜).sec x 6 := by
  intro x hx
  rw [p1hzBd_sec]
  exact p1ho_fillerIndex (HO) (O0) (p1hzDB F) (p1hzG₀_fix F) (p1hzTw_fix F h)
    (p1hzG₀_prop_4_7 F).1 (p1hzTw_plus F) (p1hzG₀_point F) (p1hzG₀_idx F) x hx

/-- **The section is sc-Fredholm, with tame germs.** -/
theorem p1hzBd_tame : (𝒜).D.B.IsScFredholmSection (𝒜).sec ∧
    (𝒜).D.B.IsScFredholmSectionTame (𝒜).sec := by
  rw [p1hzBd_sec]
  exact p1ho_tame (HO) (O0) (p1hzDB F) (p1hzG₀_fix F) (p1hzTw_fix F h)
    (p1hzG₀_prop_4_7 F) (p1hzTw_plus F) (p1hzG₀_point F)

/-! ## 4. All conditions -/

/-- **All conditions on the bundle data hold, with the index `6`.** -/
theorem p1hzBd_ok : (𝒜).Ok 6 where
  good := p1hzBd_good F h haut hs
  rep := p1hzBd_rep F h haut hs
  h47 := p1hzBd_h47 F h haut hs
  hch := p1hzBd_chartProps F h haut hs
  hfi := p1hzBd_fillerIndex F h haut hs
  hz0 x hx := p1hz_hz0 F h x.down hx
  hz1 x hx hc := p1hz_hz1 F h x.down hx hc
  chart := p1_chartGood_parRetract (V := ℂ × ℂ) (HO) (quadDominated_ntEuSc C) (O0)
  ev := p1hx_hh_evObj C isCutoff_stdCutoff h F.h1 F.hL hs rfl

end Bd

/-! ## 5. Witness -/

/-- **At every twisted centre of the class `[ℙ¹]` on the chain there is a chart with bundle data
which satisfies all conditions**, on the category of its own objects, for one tree chart with the
weights `nodeWeights` and with radii below any `t > 0`. -/
theorem p1hz_exists_ok : ∃ C : NTChart chain3 ntCentre3, (∀ j, C.A.s0 j = 1) ∧ C.L = p1NLoc ∧
    C.δ = nodeWeights ∧ ∀ (A : P1hdTw chain3.X), P1hhCls A →
      ∀ (lab : Equiv.Perm (Fin 3)) (t : ℝ), 0 < t →
        ∃ (D : P1hhDat) (f : (chain3Dom lab).Iso (chain3Dom lab)) (h : P1hhOK C D)
          (F : P1hzFit C D.r)
          (haut : ∀ α ∈ ⋃ _ : Unit, p1hhOb C isCutoff_stdCutoff h,
            ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α),
          D.lab = lab ∧ D.r ≤ t ∧ D.s ≤ t ∧
            (∀ y : chain3.X.S, p1hhV D.A y = p1hhV A (f.φ y)) ∧
            (p1hzBd F h haut (subset_iUnion (fun _ : Unit =>
              p1hhOb C isCutoff_stdCutoff h) ())).Ok 6 := by
  obtain ⟨C, h1, hL, hδ, -, H⟩ := p1hz_exists_all
  refine ⟨C, h1, hL, hδ, fun A hA lab t ht => ?_⟩
  obtain ⟨D, f, hD, hF, hl, hr, hs, hV⟩ := H A hA lab t ht
  refine ⟨D, f, hD, hF, fun α hα => ?_, hl, hr, hs, hV, p1hzBd_ok hF hD _ _⟩
  obtain ⟨_, hα⟩ := mem_iUnion.1 hα
  exact p1hh_haut C isCutoff_stdCutoff hD α hα

end GWMemoir
