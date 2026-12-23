import GWMemoir.P1Zb17
import GWMemoir.P1BunY8
import GWMemoir.P1Ori18

/-!
# Complex structures on the common strong bundle of two families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.4 (p. 101: the fibres of
`W → Z` are spaces of `(0,1)`-forms).

For two families `X`, `Y` below one size the strong bundle `W_{X,Y} → Z_{X,Y}` has on every fibre
the complex structure `ζ ↦ -ζ ∘ j`, and the evaluations of the stable maps give functions on the
charts which do not change along isomorphisms.

* `p1zbRl_cx`: the structure `p1ohJA` represents `ξ ↦ ξ ∘ j`;
* **`p1zb_geo_cx`**: maps of fibres which are the pull-back of forms commute with it;
* `p1zbUJ`, `p1zbUZ`, `p1zbUGl`: the structure, the evaluations and the glued points on the charts
  of `Z_{X,Y}`, with **`p1zbUJ_T`** (the transitions of `W_{X,Y}` are complex linear),
  `p1zbUZ_rel` and `p1zbUGl_thin`;
* `p1zbU_tame`, `p1zbU_bump`, `p1zbU_fredholm`: the model of `W_{X,Y}` is tame, has sc-smooth bump
  functions, and `∂̄_J` on it is an sc-Fredholm section with tame germs.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.StrongRetr Polyfold.StrongBundle

noncomputable section

namespace GWMemoir

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

/-! ## 1. Complex linearity of the pull-back of forms -/

/-- The structure `ξ ↦ ξ ∘ j` on the fibres of the charts of `X`. -/
abbrev p1zbJA (X : P1zbFam) (H : P1zbIn X) := p1ohJA X.CF H.choose H.choose_spec X.hrN X.hrT X.hrC

/-- `p1zbJA` represents `ξ ↦ ξ ∘ j`. -/
theorem p1zbRl_cx (X : P1zbFam) (H : P1zbIn X) (i x v ξ) (h : (p1zbRl X H).Rep i x v ξ) :
    (p1zbRl X H).Rep i x (p1zbJA X H i x v) fun p => (ξ p).comp ((p1bz7Ob X.F i x).dom.j.J p) := by
  have h1 := p1bz13Real_cx X.CF H.choose H.choose_spec X.hrN X.hrT X.hrC
    (p1byCor X.CF H.choose H.choose_spec X.hrC) i x v ξ h
  rw [p1by1_J X.CF H.choose H.choose_spec X.hrN X.hrT X.hrC] at h1
  exact h1

/-- **Maps of fibres which are the pull-back of forms commute with `ξ ↦ ξ ∘ j`**, between charts
of two families. -/
theorem p1zb_geo_cx {X Y : P1zbFam} {HX : P1zbIn X} {HY : P1zbIn Y} {i j}
    {x : (p1gbΨ X.F HX.choose HX.choose_spec i).O} {y : (p1gbΨ Y.F HY.choose HY.choose_spec j).O}
    (h : Nonempty (StableMap.Iso (p1bz7Ob X.F i x) (p1bz7Ob Y.F j y)))
    {t : (p1gbAllB (p1zbNd X HX) i).rep.L x →L[ℝ] (p1gbAllB (p1zbNd Y HY) j).rep.L y}
    (ht : ∀ (f : StableMap.Iso (p1bz7Ob X.F i x) (p1bz7Ob Y.F j y)) v ξ,
      (p1zbRl X HX).Rep i x v ξ → (p1zbRl Y HY).Rep j y (t v) (f.symm.φ.pullbackForm ξ))
    (v) : t (p1zbJA X HX i x v) = p1zbJA Y HY j y (t v) := by
  obtain ⟨f⟩ := h
  obtain ⟨ξ, hξ⟩ := (p1zbRl X HX).ex i x v
  have h1 := ht f _ _ (p1zbRl_cx X HX i x v ξ hξ)
  have h2 := p1zbRl_cx Y HY j y _ _ (ht f v ξ hξ)
  have e : f.symm.φ.pullbackForm (fun p => (ξ p).comp ((p1bz7Ob X.F i x).dom.j.J p)) =
      fun p => (f.symm.φ.pullbackForm ξ p).comp ((p1bz7Ob Y.F j y).dom.j.J p) := by
    funext p
    ext1 w
    simp only [NodalSurface.Iso.pullbackForm, ContinuousLinearMap.comp_apply, f.symm.φ.T_j]
  rw [e] at h1
  exact (p1zbRl Y HY).uniq j y _ _ _ h1 h2

/-- The pull-back relation on the fibres from the one on the total spaces. -/
theorem p1zb_geo_to {X Y : P1zbFam} {HX : P1zbIn X} {HY : P1zbIn Y} {i j}
    {x : (p1gbΨ X.F HX.choose HX.choose_spec i).O} {y : (p1gbΨ Y.F HY.choose HY.choose_spec j).O}
    {t : (p1gbAllB (p1zbNd X HX) i).rep.L x →L[ℝ] (p1gbAllB (p1zbNd Y HY) j).rep.L y}
    (h : ∀ (k : (p1gbAllB (p1zbNd X HX) i).K) (hk : (p1gbAllB (p1zbNd X HX) i).p k = x)
      (k' : (p1gbAllB (p1zbNd Y HY) j).K) (hk' : (p1gbAllB (p1zbNd Y HY) j).p k' = y),
      (p1gbAllB (p1zbNd Y HY) j).fiber y ⟨k', hk'⟩ =
        t ((p1gbAllB (p1zbNd X HX) i).fiber x ⟨k, hk⟩) →
      ∀ (f : ((p1zbW X HX i).ob ((p1zbW X HX i).p k)).Iso
        ((p1zbW Y HY j).ob ((p1zbW Y HY j).p k'))) (ξ), (p1zbW X HX i).Rep k ξ →
          (p1zbW Y HY j).Rep k' (f.symm.φ.pullbackForm ξ))
    (f : StableMap.Iso (p1bz7Ob X.F i x) (p1bz7Ob Y.F j y)) (v ξ)
    (hξ : (p1zbRl X HX).Rep i x v ξ) :
    (p1zbRl Y HY).Rep j y (t v) (f.symm.φ.pullbackForm ξ) := by
  obtain ⟨⟨k, hk⟩, rfl⟩ := ((p1gbAllB (p1zbNd X HX) i).fiber x).surjective v
  subst hk
  obtain ⟨⟨k', hk'⟩, e⟩ := ((p1gbAllB (p1zbNd Y HY) j).fiber y).surjective
    (t ((p1gbAllB (p1zbNd X HX) i).fiber _ ⟨k, rfl⟩))
  subst hk'
  have h1 := h k rfl k' rfl e f ξ hξ
  rw [← e]
  exact h1

/-- **The transitions of a family are complex linear.** -/
theorem P1zbTr.cx {X : P1zbFam} {H : P1zbIn X} (τ : P1zbTr X H) : P1Bu1CxFor (p1zbJA X H) τ.T :=
  ⟨p1ohJA_sq X.CF H.choose H.choose_spec X.hrN X.hrT X.hrC, fun i j x y h v =>
    p1zb_geo_cx ((p1bt_rel_iff x y).1 h) (fun f v ξ hξ => τ.geo i j x y f v ξ hξ) v⟩

/-! ## 2. The charts of `Z_{X,Y}` -/

section Union

variable {σ : P1zbSz} {ρ : P1zfRho} (S : P1zbSys σ ρ) {X Y : P1zbFam}
  (hX : P1zbAdm σ X) (hY : P1zbAdm σ Y) (HX : P1zbIn X) (HY : P1zbIn Y)

local notation "aX" => P1zbSys.adm S hX
local notation "aY" => P1zbSys.adm S hY
local notation "UD" => p1zbUD (aX) (aY) HX HY
local notation "UG" => p1zbUG (aX) (aY) HX HY
local notation "UΨ" => p1zbUΨ (aX) (aY)
local notation "UT" => p1zbUT S hX hY HX HY
local notation "HC" => p1zbU_hcov (aX) (aY)
local notation "HG" => p1zbU_hG (aX) (aY)
local notation "HS" => p1zbU_memS (aX) (aY)
local notation "SP" => p1zbUT_spec S hX hY HX HY

/-- **The structure `ζ ↦ -ζ ∘ j`** on the fibres of the charts of `X` and `Y`. -/
def p1zbUJ : ∀ i (x : (UΨ i).O), (UD i).rep.L x →L[ℝ] (UD i).rep.L x
  | .inl i, x => -p1zbJA X HX i x
  | .inr i, x => -p1zbJA Y HY i x

/-- **The evaluations at `z ∈ S²`** on the charts of `X` and `Y`. -/
def p1zbUZ (i) (z : S2) (x : (UΨ i).O) : E3 := p1olEvS (p1zbUOb X.toP1zfPack Y.toP1zfPack i x) z

/-- **The glued points** of the charts of `X` and `Y`. -/
def p1zbUGl : ∀ i, Set (UΨ i).O
  | .inl i => p1ohGlue X.F i
  | .inr i => p1ohGlue Y.F i

theorem p1zbUGl_thin : ∀ i, P1ohThin (p1zbUGl S hX hY i)
  | .inl i => p1ohGlue_thin X.F i
  | .inr i => p1ohGlue_thin Y.F i

theorem p1zbUZ_rel (i i' x x') (h : MBRel (UΨ) i x i' x') (z : S2) :
    p1zbUZ S hX hY i z x = p1zbUZ S hX hY i' z x' := by
  obtain ⟨f⟩ := (p1zbU_rel_iff (aX) (aY) i x i' x').1 h
  exact p1olEvS_iso f z

/-- **The transitions of `W_{X,Y}` are complex linear.** -/
theorem p1zbUJ_T : ∀ i i' x x', MBRel (UΨ) i x i' x' → ∀ v,
    (UT).T i i' x x' (p1zbUJ S hX hY HX HY i x v) =
      p1zbUJ S hX hY HX HY i' x' ((UT).T i i' x x' v) := by
  intro i i' x x' h v
  have h' := (p1zbU_rel_iff (aX) (aY) i x i' x').1 h
  have hg := p1zbT_geo (p1zbU_rel_iff (aX) (aY)) (p1zbUU_good (aX) (aY) HX HY)
    (p1zbUU_loc S hX hY HX HY) h'
  rcases i with i | i <;> rcases i' with i' | i' <;>
  · refine (map_neg ((UT).T _ _ x x') _).trans (congrArg Neg.neg ?_)
    exact p1zb_geo_cx h' (p1zb_geo_to hg) v

/-! ## 3. The model of `W_{X,Y}` -/

/-- The model of `W_{X,Y} → Z_{X,Y}`. -/
abbrev p1zbUM : SEP.{1} := p1zbMX (HC) (UT) (HG) (HS) (SP).1

/-- `∂̄_J` on the model. -/
abbrev p1zbUFo := p1zbFF (Jt := jStd) (HC) (UT) (HG) (HS) (SP).1 (p1zbULb X Y) (UG) (SP).2
  (p1zbU_hz0 S hX hY HX HY) (p1zbU_hz1 S hX hY HX HY) 2 p1zfd

theorem p1zbU_chartGood : ∀ i, P1ChartGood (UΨ i).P
  | .inl i => p1g2_chartGood X.F i
  | .inr i => p1g2_chartGood Y.F i

theorem p1zbU_bump : (p1zbUM S hX hY HX HY).X.PObj.AdmitsBumpFunctions := by
  refine MPolyfold.admitsBumpFunctions_of_quadDominated fun x => ?_
  obtain ⟨i, z⟩ := x
  obtain ⟨-, φ, hφ, hz, hq⟩ := p1zbU_chartGood S hX hY i.down z
  exact ⟨MPolyfold.sigmaChart i φ, MPolyfold.isChart_sigmaChart_iff.2 hφ, ⟨z, hz, rfl⟩, hq⟩

theorem p1zbU_tame : (p1zbUM S hX hY HX HY).X.PObj.IsTame :=
  (p1zbUM S hX hY HX HY).X.isTame_of_degIndex_eq_zero
    (degIndex_eq_zero_of_boundary_eq_empty (p1_boundary_of_charts
      (hTF := p1zbU_TF X.toP1zfPack Y.toP1zfPack) (hLF := p1zbU_LF X.toP1zfPack Y.toP1zfPack)
      (h339 := p1zbU_3_39 S hX hY HX HY)
      (p1_chartGood_t4gUC (p1zbU_chartGood S hX hY)) (p1zbUCover S hX hY HX HY))
      (S := gwStructure (p1zbU_TF X.toP1zfPack Y.toP1zfPack) (p1zbU_LF X.toP1zfPack Y.toP1zfPack)
        (p1zbUFb S hX hY HX HY) (p1zbU_3_39 S hX hY HX HY) (p1zbUCover S hX hY HX HY)) rfl)

theorem p1zbU_fredholm : (p1zbUM S hX hY HX HY).B.IsScFredholmSectionTame
    (p1zbUFo S hX hY HX HY) :=
  (memoir_theorem_1_11 (p1zbU_TF X.toP1zfPack Y.toP1zfPack) (p1zbU_LF X.toP1zfPack Y.toP1zfPack)
    _ _ _ _ _ (p1zbU_crProps S hX hY HX HY)).1

theorem p1zbU_mem_fredholm : p1zbUFo S hX hY HX HY ∈
    (p1zbUM S hX hY HX HY).E.fredholmSectionFunctors :=
  dbarFunctor_mem_fredholm (p1zbU_crProps S hX hY HX HY)

end Union

end GWMemoir
