import GWMemoir.P1Zb18
import GWMemoir.P1Zb19
import GWMemoir.P1Zb14
import GWMemoir.P1OrjL9

/-!
# The orientations of two families on the common polyfold

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(p. 101); read through the 2021 book, Definitions 6.6.16, 12.5.4 and 16.6.5.

* `P1zbTr.Nat`, **`P1zbTr.nat_exists`**, `P1zbTr.nat_unique`: for a family `X` below the size of a
  system there is exactly one orientation of `∂̄_J` on `W_X → Z_X` which is complex at the smooth
  glued maps, and it satisfies the conditions of `P1OriModel`;
* `P1zbTr.rd`: the orientation read over the charts;
* `P1zbUNat`, **`p1zbUOo_nat`**, `p1zbU_nat_unique`: for two families there is exactly one
  orientation of `∂̄_J` on `W_{X,Y} → Z_{X,Y}` which is complex at the smooth glued maps;
  `p1zbU_nat_inv`: it is invariant under the morphisms; `p1zbURd_oo`: its readings over the charts of
  `X` and of `Y` are those of the orientations of `X` and of `Y`.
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

/-! ## 1. One family -/

/-- The section `∂̄_J` of the chart `i` of `X`. -/
abbrev p1zbChG (X : P1zbFam) (H : P1zbIn X) (i) (z : (p1gbΨ X.F H.choose H.choose_spec i).O) :
    (p1gbAllB (p1zbNd X H) i).K :=
  (p1gbAllB (p1zbNd X H) i).lift z (p1gbAllG (p1zbNd X H) i z)

theorem p1zbCh_fr (X : P1zbFam) (H : P1zbIn X) (i) :
    (p1gbAllB (p1zbNd X H) i).B.IsScFredholmSectionTame (p1zbChG X H i) :=
  (isScFredholmSection_of_chartProps ((p1gbAll_chartCR (p1zbNd X H)).h47 i)
    ((p1gbAll_chartCR (p1zbNd X H)).hch i)).2

theorem p1zbCh_bump (X : P1zbFam) (H : P1zbIn X) (i) :
    (p1gbΨ X.F H.choose H.choose_spec i).P.AdmitsBumpFunctions :=
  MPolyfold.admitsBumpFunctions_of_quadDominated fun z => (p1g2_chartGood X.F i z).2

/-- The structure `ζ ↦ -ζ ∘ j` on the fibres of the charts of `X`. -/
abbrev p1zbJN (X : P1zbFam) (H : P1zbIn X) : ∀ i (x : (p1gbΨ X.F H.choose H.choose_spec i).O),
    (p1gbAllB (p1zbNd X H) i).rep.L x →L[ℝ] (p1gbAllB (p1zbNd X H) i).rep.L x :=
  fun i x => -p1zbJA X H i x

namespace P1zbTr

variable {X : P1zbFam} {H : P1zbIn X} (τ : P1zbTr X H)

/-- The families `x ↦ o_x ∈ Or_x` on the model of `W_X`. -/
abbrev Or := p1ordT.P1Ori7Or X.F H.choose H.choose_spec (p1zbNd X H) τ.T τ.spec 2 X.F.d

/-- **`o` is an orientation of `∂̄_J` which is complex at the smooth glued maps.** -/
abbrev Nat (o : τ.Or) : Prop :=
  p1ordT.P1zbNat X.F H.choose H.choose_spec (p1zbNd X H) τ.T τ.spec 2 X.F.d (p1zbJN X H) o

/-- `o` satisfies the conditions of `P1OriModel`. -/
abbrev Wit (o : τ.Or) : Prop :=
  p1ordT.P1zbWit X.F H.choose H.choose_spec (p1zbNd X H) τ.T τ.spec 2 X.F.d o

theorem nat_unique {o o' : τ.Or} (h : τ.Nat o) (h' : τ.Nat o') : o = o' :=
  p1ordT.p1zbNat_unique X.F H.choose H.choose_spec (p1zbNd X H) τ.T τ.spec 2 X.F.d (p1zbJN X H) h h'

theorem cxN : P1Bu1CxFor (p1zbJN X H) τ.T := by
  refine ⟨fun i x v => ?_, fun i j x y h v => ?_⟩
  · change -(p1zbJA X H i x) (-(p1zbJA X H i x) v) = -v
    rw [map_neg, neg_neg]
    exact τ.cx.1 i x v
  · exact (map_neg (τ.T.T i j x y) _).trans (congrArg Neg.neg (τ.cx.2 i j x y h v))

/-- **The orientation which is complex at the smooth glued maps exists** on every family below the
size of a system. -/
theorem nat_exists {σ : P1zbSz} {ρ : P1zfRho} (S : P1zbSys σ ρ) (hX : P1zbAdm σ X) :
    ∃ o : τ.Or, τ.Nat o ∧ τ.Wit o :=
  p1ordT.p1zbNat_exists X.F H.choose H.choose_spec (p1zbNd X H) τ.T τ.spec 2 X.F.d (p1zbJN X H)
    (p1ordT.p1ohJK_mor X.F H.choose H.choose_spec (p1zbNd X H) τ.T τ.spec (p1zbJN X H) τ.cxN)
    (p1ordT.p1oll_evLoc X.F H.choose H.choose_spec (p1zbNd X H) τ.T τ.spec 2 X.F.d (p1zbJN X H)
      p1olb_main (p1oll_at X.CF H.choose H.choose_spec X.hrN X.hrT X.hrC (S.hemi X hX.fit)
        fun i q _ hq => (S.adm hX).charts i q hq))
    fun y v => by rw [one_smul]; rfl

/-- **The orientation `o` read over the chart `i` of `X`.** -/
def rd (i) (o : τ.Or) : ∀ x (hs : x ∈ (p1gbΨ X.F H.choose H.choose_spec i).P.smoothSet),
    Orx (p1zbChG X H i) (p1zbCh_fr X H i).toIsScFredholmSection x hs :=
  p1zbMRs (Jt := jStd) (p1gb_hcov X.F H.choose H.choose_spec) τ.T
    (p1gb_hG X.F H.choose H.choose_spec) (p1gb_memS X.F H.choose H.choose_spec) τ.spec.1
    (p1gbLabel X.F) (p1gbAllG (p1zbNd X H)) τ.spec.2 (p1gbAll_chartCR (p1zbNd X H)).hz0
    (p1gbAll_chartCR (p1zbNd X H)).hz1 2 X.F.d
    (p1ordT.p1ori_bump X.F H.choose H.choose_spec (p1zbNd X H) τ.T τ.spec)
    (p1ordT.p1ori_fredholmTame X.F H.choose H.choose_spec (p1zbNd X H) τ.T τ.spec 2 X.F.d)
    (p1zbCh_fr X H) (p1zbCh_bump X H) (p1gbPt X.F) i o

/-- The readings of an orientation are orientations. -/
theorem rd_isSectionOr (i) {o : τ.Or} (ho : τ.Nat o) :
    P1onIsSectionOr (p1zbCh_fr X H i) (τ.rd i o) :=
  p1zbMRs_isSectionOr (Jt := jStd) (p1gb_hcov X.F H.choose H.choose_spec) τ.T
    (p1gb_hG X.F H.choose H.choose_spec) (p1gb_memS X.F H.choose H.choose_spec) τ.spec.1
    (p1gbLabel X.F) (p1gbAllG (p1zbNd X H)) τ.spec.2 (p1gbAll_chartCR (p1zbNd X H)).hz0
    (p1gbAll_chartCR (p1zbNd X H)).hz1 2 X.F.d
    (p1ordT.p1ori_isTame X.F H.choose H.choose_spec (p1zbNd X H) τ.T τ.spec)
    (p1ordT.p1ori_bump X.F H.choose H.choose_spec (p1zbNd X H) τ.T τ.spec)
    (p1ordT.p1ori_fredholmTame X.F H.choose H.choose_spec (p1zbNd X H) τ.T τ.spec 2 X.F.d)
    (p1zbCh_fr X H) (p1zbCh_bump X H) (p1gbPt X.F) i ho.1

/-- **The readings are complex at the smooth glued points.** -/
theorem rd_cx (i) {o : τ.Or} (ho : τ.Nat o) {x} (hs) (hx : x ∈ p1ohGlue X.F i) :
    P1zbCx (p1zbCh_fr X H i).toIsScFredholmSection (fun w v => crossL w v)
      (fun z y => p1olEvS (p1bz7Ob X.F i y) z)
      (p1zbCJ (p1gbAllB (p1zbNd X H)) (p1zbJN X H) i) x hs (τ.rd i o x hs) :=
  p1zbMRs_cx (Jt := jStd) (p1gb_hcov X.F H.choose H.choose_spec) τ.T
    (p1gb_hG X.F H.choose H.choose_spec) (p1gb_memS X.F H.choose H.choose_spec) τ.spec.1
    (p1gbLabel X.F) (p1gbAllG (p1zbNd X H)) τ.spec.2 (p1gbAll_chartCR (p1zbNd X H)).hz0
    (p1gbAll_chartCR (p1zbNd X H)).hz1 2 X.F.d
    (p1ordT.p1ori_bump X.F H.choose H.choose_spec (p1zbNd X H) τ.T τ.spec)
    (p1ordT.p1ori_fredholmTame X.F H.choose H.choose_spec (p1zbNd X H) τ.T τ.spec 2 X.F.d)
    (p1zbCh_fr X H) (p1zbCh_bump X H) (p1gbPt X.F) (fun w v => crossL w v)
    (fun i z y => p1olEvS (p1bz7Ob X.F i y) z) (p1zbJN X H) i hs fun hs' => ho.2 _ hs' hx

end P1zbTr

/-! ## 2. Two families -/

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

/-- The section `∂̄_J` of the chart `i` of `Z_{X,Y}`. -/
abbrev p1zbUChG (i) (z : (UΨ i).O) : (UD i).K := (UD i).lift z (UG i z)

theorem p1zbUCh_fr : ∀ i, (UD i).B.IsScFredholmSectionTame (p1zbUChG S hX hY HX HY i)
  | .inl i => p1zbCh_fr X HX i
  | .inr i => p1zbCh_fr Y HY i

theorem p1zbUCh_bump (i) : (UΨ i).P.AdmitsBumpFunctions :=
  MPolyfold.admitsBumpFunctions_of_quadDominated fun z => (p1zbU_chartGood S hX hY i z).2

/-- The families `x ↦ o_x ∈ Or_x` on the model of `W_{X,Y}`. -/
abbrev P1zbUOr : Type 1 := ∀ x (hs : x ∈ (p1zbUM S hX hY HX HY).X.PObj.smoothSet),
  Orx (p1zbUFo S hX hY HX HY) (p1zbU_fredholm S hX hY HX HY).toIsScFredholmSection x hs

/-- The evaluations on the model of `W_{X,Y}`. -/
abbrev p1zbUMT := p1zbMT (HC) (UT) (HG) (HS) (SP).1 (p1zbUZ S hX hY)

/-- The structure `ζ ↦ -ζ ∘ j` on the fibres of the model of `W_{X,Y}`. -/
abbrev p1zbUMJ := p1ohJW (HC) (UT) (HG) (p1zbUSZ (aX) (aY)) (HS) (SP).1 (p1zbUJ S hX hY HX HY)

/-- **`o` is an orientation of `∂̄_J` on `W_{X,Y}` which is complex at the smooth glued maps.** -/
def P1zbUNat (o : P1zbUOr S hX hY HX HY) : Prop :=
  P1onIsSectionOr (p1zbU_fredholm S hX hY HX HY) o ∧
    ∀ i x hs, x ∈ p1zbUGl S hX hY i →
      P1zbCx (B := (p1zbUM S hX hY HX HY).B)
        (p1zbU_fredholm S hX hY HX HY).toIsScFredholmSection (fun w v => crossL w v)
        (p1zbUMT S hX hY HX HY) (p1zbUMJ S hX hY HX HY)
        (⟨ULift.up i, x⟩ : (p1zbUM S hX hY HX HY).Obj) hs (o _ hs)

/-- **The orientation `o` on `W_{X,Y}` read over the chart `i`.** -/
def p1zbURd (i) (o : P1zbUOr S hX hY HX HY) : ∀ x (hs : x ∈ (UΨ i).P.smoothSet),
    Orx (p1zbUChG S hX hY HX HY i) (p1zbUCh_fr S hX hY HX HY i).toIsScFredholmSection x hs :=
  p1zbMRs (Jt := jStd) (HC) (UT) (HG) (HS) (SP).1 (p1zbULb X Y) (UG) (SP).2
    (p1zbU_hz0 S hX hY HX HY) (p1zbU_hz1 S hX hY HX HY) 2 p1zfd (p1zbU_bump S hX hY HX HY)
    (p1zbU_fredholm S hX hY HX HY) (p1zbUCh_fr S hX hY HX HY) (p1zbUCh_bump S hX hY)
    (p1zbUPt X.toP1zfPack Y.toP1zfPack) i o

variable {HX HY} (τX : P1zbTr X HX) (τY : P1zbTr Y HY)

/-- The orientations of `X` and `Y` over the charts of `Z_{X,Y}`. -/
def p1zbUoi (oX : τX.Or) (oY : τY.Or) : ∀ i x (hs : x ∈ (UΨ i).P.smoothSet),
    Orx (p1zbUChG S hX hY HX HY i) (p1zbUCh_fr S hX hY HX HY i).toIsScFredholmSection x hs
  | .inl i => τX.rd i oX
  | .inr i => τY.rd i oY

/-- **The orientation on `W_{X,Y}` of orientations on `W_X` and `W_Y`.** -/
def p1zbUOo (oX : τX.Or) (oY : τY.Or) : P1zbUOr S hX hY HX HY :=
  p1zbMOr (Jt := jStd) (HC) (UT) (HG) (HS) (SP).1 (p1zbULb X Y) (UG) (SP).2
    (p1zbU_hz0 S hX hY HX HY) (p1zbU_hz1 S hX hY HX HY) 2 p1zfd (p1zbU_bump S hX hY HX HY)
    (p1zbU_fredholm S hX hY HX HY) (p1zbUCh_fr S hX hY HX HY) (p1zbUCh_bump S hX hY)
    (p1zbUPt X.toP1zfPack Y.toP1zfPack) (p1zbUoi S hX hY τX τY oX oY)

/-- Its readings over the charts of `X` and `Y` are those of the given orientations. -/
theorem p1zbURd_oo (oX : τX.Or) (oY : τY.Or) (i) :
    p1zbURd S hX hY HX HY i (p1zbUOo S hX hY τX τY oX oY) = p1zbUoi S hX hY τX τY oX oY i :=
  p1zbMRs_mOr (Jt := jStd) (HC) (UT) (HG) (HS) (SP).1 (p1zbULb X Y) (UG) (SP).2
    (p1zbU_hz0 S hX hY HX HY) (p1zbU_hz1 S hX hY HX HY) 2 p1zfd (p1zbU_bump S hX hY HX HY)
    (p1zbU_fredholm S hX hY HX HY) (p1zbUCh_fr S hX hY HX HY) (p1zbUCh_bump S hX hY)
    (p1zbUPt X.toP1zfPack Y.toP1zfPack) (p1zbUoi S hX hY τX τY oX oY) i

theorem p1zbUoi_isSectionOr {oX : τX.Or} {oY : τY.Or} (h : τX.Nat oX) (h' : τY.Nat oY) :
    ∀ i, P1onIsSectionOr (p1zbUCh_fr S hX hY HX HY i) (p1zbUoi S hX hY τX τY oX oY i)
  | .inl i => τX.rd_isSectionOr i h
  | .inr i => τY.rd_isSectionOr i h'

theorem p1zbUoi_cx {oX : τX.Or} {oY : τY.Or} (h : τX.Nat oX) (h' : τY.Nat oY) :
    ∀ i x hs, x ∈ p1zbUGl S hX hY i →
      P1zbCx (p1zbUCh_fr S hX hY HX HY i).toIsScFredholmSection (fun w v => crossL w v)
        (p1zbUZ S hX hY i) (p1zbCJ (UD) (p1zbUJ S hX hY HX HY) i) x hs
        (p1zbUoi S hX hY τX τY oX oY i x hs)
  | .inl i => fun _ hs hx => τX.rd_cx i h hs hx
  | .inr i => fun _ hs hx => τY.rd_cx i h' hs hx

/-- **It is complex at the smooth glued maps.** -/
theorem p1zbUOo_nat {oX : τX.Or} {oY : τY.Or} (h : τX.Nat oX) (h' : τY.Nat oY) :
    P1zbUNat S hX hY HX HY (p1zbUOo S hX hY τX τY oX oY) :=
  ⟨p1zbMOr_isSectionOr (Jt := jStd) (HC) (UT) (HG) (HS) (SP).1 (p1zbULb X Y) (UG) (SP).2
      (p1zbU_hz0 S hX hY HX HY) (p1zbU_hz1 S hX hY HX HY) 2 p1zfd (p1zbU_tame S hX hY HX HY)
      (p1zbU_bump S hX hY HX HY) (p1zbU_fredholm S hX hY HX HY) (p1zbUCh_fr S hX hY HX HY)
      (p1zbUCh_bump S hX hY) (p1zbUPt X.toP1zfPack Y.toP1zfPack)
      (p1zbUoi_isSectionOr S hX hY τX τY h h'),
    fun i x hs hx => p1zbMOr_cx (Jt := jStd) (HC) (UT) (HG) (HS) (SP).1 (p1zbULb X Y) (UG) (SP).2
      (p1zbU_hz0 S hX hY HX HY) (p1zbU_hz1 S hX hY HX HY) 2 p1zfd (p1zbU_bump S hX hY HX HY)
      (p1zbU_fredholm S hX hY HX HY) (p1zbUCh_fr S hX hY HX HY) (p1zbUCh_bump S hX hY)
      (p1zbUPt X.toP1zfPack Y.toP1zfPack) (fun w v => crossL w v) (p1zbUZ S hX hY)
      (p1zbUJ S hX hY HX HY) i (o := p1zbUoi S hX hY τX τY oX oY)
      (fun hs => p1zbUoi_cx S hX hY τX τY h h' i x hs hx) hs⟩

variable (HX HY)

theorem p1zbUGl_thinM : P1ohThin
    {x : (p1zbUM S hX hY HX HY).Obj | x.2 ∈ p1zbUGl S hX hY x.1.down} :=
  P1ohThin.sigma fun i => p1zbUGl_thin S hX hY i.down

/-- **There is at most one orientation on `W_{X,Y}` which is complex at the glued maps.** -/
theorem p1zbU_nat_unique {o o' : P1zbUOr S hX hY HX HY} (h : P1zbUNat S hX hY HX HY o)
    (h' : P1zbUNat S hX hY HX HY o') : o = o' :=
  p1zb_or_eq_of_thin (p1zbU_tame S hX hY HX HY) (p1zbU_bump S hX hY HX HY)
    (p1zbU_fredholm S hX hY HX HY) (p1zbUGl_thinM S hX hY HX HY) h.1 h'.1
    fun ⟨⟨i⟩, x⟩ hx hs => (h.2 i x hs hx).unique (h'.2 i x hs hx)

/-- **It is invariant under the morphisms of the model of `W_{X,Y}`**, in particular under those
between the charts of `X` and the charts of `Y`. -/
theorem p1zbU_nat_inv {o : P1zbUOr S hX hY HX HY} (h : P1zbUNat S hX hY HX HY o) :
    (p1zbUM S hX hY HX HY).E.IsOrInvariant (p1zbU_mem_fredholm S hX hY HX HY)
      (p1zbU_bump S hX hY HX HY).hasScPlusSectionsThrough o :=
  p1zbM_inv (Jt := jStd) (HC) (UT) (HG) (HS) (SP).1 (p1zbULb X Y) (UG) (SP).2
    (p1zbU_hz0 S hX hY HX HY) (p1zbU_hz1 S hX hY HX HY) 2 p1zfd (p1zbU_tame S hX hY HX HY)
    (p1zbU_bump S hX hY HX HY) (p1zbU_fredholm S hX hY HX HY) (p1zbU_mem_fredholm S hX hY HX HY)
    (fun w v => crossL w v) (p1zbUZ S hX hY) (p1zbUJ S hX hY HX HY)
    (fun i i' x x' h z => p1zbUZ_rel S hX hY i i' x x' h z) (p1zbUJ_T S hX hY HX HY)
    (p1zbUGl_thin S hX hY) h.1 h.2

end Union

end GWMemoir
