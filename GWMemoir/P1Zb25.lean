import GWMemoir.P1Zb24

/-!
# The natural orientations of two families correspond

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(p. 101); read through the 2021 book, Definition 16.6.5.

* `P1zbTr.isChart`, `p1zbU_isChart`: the charts of `W_X` and of `W_{X,Y}`, with their orientations;
* **`p1zb_match_inl`**, **`p1zb_match_inr`**: the natural orientations of `X` and of `Y` are those
  of `W_{X,Y}` along the inclusions `|W_X| → |W_{X,Y}|` and `|W_Y| → |W_{X,Y}|`, which are given by
  local strong bundle isomorphisms of the models.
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

/-! ## 1. Common charts -/

section At

universe u

variable {Y Z Y' Z' : Type u} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace Y']
  [TopologicalSpace Z'] {p : Y → Z} {p' : Y' → Z'} {c : StrongPolyfoldBundle p}
  {c' : StrongPolyfoldBundle p'} {s : FredholmSection c} {s' : FredholmSection c'}
  {X₀ : Type u} [TopologicalSpace X₀] [T2Space X₀] [ParacompactSpace X₀] {PX : MPolyfold X₀}
  {Y₀ : Type u} [TopologicalSpace Y₀] [T2Space Y₀] [ParacompactSpace Y₀] {P : Y₀ → X₀}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X₀ → Y₀} {hf : B.IsScFredholmSection f} {hsec : B.HasScPlusSectionsThrough}

/-- The condition of `P1zbOrMatch` at the object `x`: near `x` the maps `L`, `L'` are given by a
local strong bundle isomorphism which carries the section to the section and `o'` to `o`. -/
def P1zbHasCh (r : OrientationRep s) (r' : OrientationRep s') (L : Z → Z') (L' : Y → Y')
    (x : r.a.S.A.Obj) : Prop :=
  ∃ (U : Set r.a.S.A.Obj) (U' : Set r'.a.S.A.Obj)
      (Λ : StrongBundle.LocalIso r.a.S.A.B r'.a.S.A.B U U') (hx : x ∈ U)
      (hf : EqOn r.a.F (Λ.Ψ ∘ r'.a.F ∘ Λ.ϕ) U),
      (∀ y ∈ U, r'.a.S.γ (r'.a.S.A.X.π (Λ.ϕ y)) = L (r.a.S.γ (r.a.S.A.X.π y))) ∧
      (∀ w, r.a.S.A.P w ∈ U → r'.a.S.Γ (r'.a.S.A.E.toEpGroupoid.π (Λ.Φ w)) =
        L' (r.a.S.Γ (r.a.S.A.E.toEpGroupoid.π w))) ∧
      haveI := paracompactSpace_rn_prod r.a.S.A.X.PObj
      haveI := paracompactSpace_rn_pullback r.a.S.A.B
      haveI := paracompactSpace_rn_prod r'.a.S.A.X.PObj
      haveI := paracompactSpace_rn_pullback r'.a.S.A.B
      ∀ hs : x ∈ r.a.S.A.X.PObj.smoothSet, r.o x hs = Λ.orxVia r.hF.2 r'.hF.2 hf r.hsec r'.hsec
        hx hs (r'.o (Λ.ϕ x) ((Λ.mem_smoothSet_iff hx).1 hs))

theorem p1zb_match_of_hasCh {r : OrientationRep s} {r' : OrientationRep s'} {L : Z → Z'}
    {L' : Y → Y'} (h : ∀ x, P1zbHasCh r r' L L' x) : P1zbOrMatch r r' L L' := h

/-- Two oriented sections correspond near the points of a common chart. -/
theorem p1zb_hasCh_of {r : OrientationRep s} {r' : OrientationRep s'} {L : Z → Z'}
    {L' : Y → Y'} {o₀ : ∀ x (hs : x ∈ PX.smoothSet), Orx f hf x hs}
    {q : X₀ → Z} {q' : Y₀ → Y} {q₁ : X₀ → Z'} {q₁' : Y₀ → Y'} {U : Set r.a.S.A.Obj}
    {U' : Set r'.a.S.A.Obj} (h : P1zbIsChart hf hsec o₀ r q q' U)
    (h' : P1zbIsChart hf hsec o₀ r' q₁ q₁' U') (hq : ∀ x, q₁ x = L (q x))
    (hq' : ∀ k, q₁' k = L' (q' k)) (x : r.a.S.A.Obj) (hx : x ∈ U) : P1zbHasCh r r' L L' x :=
  p1zb_match_of_charts h h' hq hq' hx
end At

/-! ## 2. Two families -/

/-- **The charts of a family** are charts of its oriented section. -/
theorem P1zbTr.isChart {X : P1zbFam} {H : P1zbIn X} (τ : P1zbTr X H) (i) {o : τ.Or}
    (w : τ.dat.Wit o) :
    letI := τ.topW
    P1zbIsChart (p1zbCh_fr X H i).toIsScFredholmSection (p1zbCh_bump X H i).hasScPlusSectionsThrough
      (τ.rd i o) (τ.dat.rep o w)
      (fun x => (p1g2Cat X.F).π ((p1gbΨ X.F H.choose H.choose_spec i).obj x))
      (fun k => mbE (p1gb_hcov X.F H.choose H.choose_spec) τ.T i k)
      (range (Sigma.mk (ULift.up i))) :=
  p1zbM_isChart (Jt := jStd) (p1gb_hcov X.F H.choose H.choose_spec) τ.T
    (p1gb_hG X.F H.choose H.choose_spec) (p1gb_memS X.F H.choose H.choose_spec) τ.spec.1
    (p1gbLabel X.F) (p1gbAllG (p1zbNd X H)) τ.spec.2 (p1gbAll_chartCR (p1zbNd X H)).hz0
    (p1gbAll_chartCR (p1zbNd X H)).hz1 2 X.F.d (p1g2TF X.F) (p1g2LF X.F)
    (p1ordT.p1ori_isTame X.F H.choose H.choose_spec (p1zbNd X H) τ.T τ.spec)
    (p1ordT.p1ori_bump X.F H.choose H.choose_spec (p1zbNd X H) τ.T τ.spec)
    (p1ordT.p1ori_fredholmTame X.F H.choose H.choose_spec (p1zbNd X H) τ.T τ.spec 2 X.F.d)
    (dbarFunctor_mem_fredholm
      (p1ordT.p1gb_crProps X.F H.choose H.choose_spec τ.T τ.spec (p1gbAll_chartCR (p1zbNd X H)) 2
        X.F.d))
    (p1zbCh_fr X H) (p1zbCh_bump X H) (p1gbPt X.F)
    (p1ordT.p1gb_crProps X.F H.choose H.choose_spec τ.T τ.spec (p1gbAll_chartCR (p1zbNd X H)) 2
      X.F.d) i o w.1 w.2.1

section Union

variable {σ : P1zbSz} {ρ : P1zfRho} (S : P1zbSys σ ρ) {X Y : P1zbFam}
  (hX : P1zbAdm σ X) (hY : P1zbAdm σ Y) {HX : P1zbIn X} {HY : P1zbIn Y}
  (τX : P1zbTr X HX) (τY : P1zbTr Y HY)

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


/-- **The charts of `X` and of `Y`** are charts of the oriented section on `W_{X,Y}`. -/
theorem p1zbU_isChart (i) {o : P1zbUOr S hX hY HX HY} (h : P1zbUNat S hX hY HX HY o) :
    letI := p1zbUTopW S hX hY HX HY
    P1zbIsChart (p1zbUCh_fr S hX hY HX HY i).toIsScFredholmSection
      (p1zbUCh_bump S hX hY i).hasScPlusSectionsThrough
      (p1zbURd S hX hY HX HY i o) (p1zbUOrRep S hX hY HX HY o h)
      (fun x => (p1zfUcat X.toP1zfPack Y.toP1zfPack).π ((UΨ i).obj x))
      (fun k => mbE (HC) (UT) i k) (range (Sigma.mk (ULift.up i))) :=
  p1zbM_isChart (Jt := jStd) (HC) (UT) (HG) (HS) (SP).1 (p1zbULb X Y) (UG) (SP).2
    (p1zbU_hz0 S hX hY HX HY) (p1zbU_hz1 S hX hY HX HY) 2 p1zfd
    (p1zbU_TF X.toP1zfPack Y.toP1zfPack) (p1zbU_LF X.toP1zfPack Y.toP1zfPack)
    (p1zbU_tame S hX hY HX HY) (p1zbU_bump S hX hY HX HY) (p1zbU_fredholm S hX hY HX HY)
    (p1zbU_mem_fredholm S hX hY HX HY) (p1zbUCh_fr S hX hY HX HY) (p1zbUCh_bump S hX hY)
    (p1zbUPt X.toP1zfPack Y.toP1zfPack) (p1zbU_crProps S hX hY HX HY) i o h.1
    (p1zbU_nat_inv S hX hY HX HY h)

/-- The chart `inl i` of `W_{X,Y}` with the orientation given by `o_X` and `o_Y`. -/
theorem p1zbU_isChart_inl' {oX : τX.Or} {oY : τY.Or} (i)
    (h : P1zbUNat S hX hY HX HY (p1zbUOo S hX hY τX τY oX oY)) :
    letI := p1zbUTopW S hX hY HX HY
    P1zbIsChart (p1zbUCh_fr S hX hY HX HY (.inl i)).toIsScFredholmSection
      (p1zbUCh_bump S hX hY (.inl i)).hasScPlusSectionsThrough
      (p1zbUoi S hX hY τX τY oX oY (.inl i)) (p1zbUOrRep S hX hY HX HY _ h)
      (fun x => (p1zfUcat X.toP1zfPack Y.toP1zfPack).π ((UΨ (.inl i)).obj x))
      (fun k => mbE (HC) (UT) (.inl i) k) (range (Sigma.mk (ULift.up (.inl i)))) :=
  (p1zbURd_oo S hX hY τX τY oX oY (.inl i)) ▸ p1zbU_isChart S hX hY (.inl i) h

/-- **The charts of `X`** with the orientation `o_X` are charts of the oriented section on `W_{X,Y}`,
for the orientation given by `o_X` and `o_Y`. -/
theorem p1zbU_isChart_inl {oX : τX.Or} {oY : τY.Or} (i)
    (h : P1zbUNat S hX hY HX HY (p1zbUOo S hX hY τX τY oX oY)) :
    letI := p1zbUTopW S hX hY HX HY
    P1zbIsChart (p1zbCh_fr X HX i).toIsScFredholmSection
      (p1zbCh_bump X HX i).hasScPlusSectionsThrough
      (τX.rd i oX) (p1zbUOrRep S hX hY HX HY _ h)
      (fun x => (p1zfUcat X.toP1zfPack Y.toP1zfPack).π ((UΨ (.inl i)).obj x))
      (fun k => mbE (HC) (UT) (.inl i) k) (range (Sigma.mk (ULift.up (.inl i)))) :=
  p1zbU_isChart_inl' S hX hY τX τY i h

/-- The chart `inr i` of `W_{X,Y}` with the orientation given by `o_X` and `o_Y`. -/
theorem p1zbU_isChart_inr' {oX : τX.Or} {oY : τY.Or} (i)
    (h : P1zbUNat S hX hY HX HY (p1zbUOo S hX hY τX τY oX oY)) :
    letI := p1zbUTopW S hX hY HX HY
    P1zbIsChart (p1zbUCh_fr S hX hY HX HY (.inr i)).toIsScFredholmSection
      (p1zbUCh_bump S hX hY (.inr i)).hasScPlusSectionsThrough
      (p1zbUoi S hX hY τX τY oX oY (.inr i)) (p1zbUOrRep S hX hY HX HY _ h)
      (fun x => (p1zfUcat X.toP1zfPack Y.toP1zfPack).π ((UΨ (.inr i)).obj x))
      (fun k => mbE (HC) (UT) (.inr i) k) (range (Sigma.mk (ULift.up (.inr i)))) :=
  (p1zbURd_oo S hX hY τX τY oX oY (.inr i)) ▸ p1zbU_isChart S hX hY (.inr i) h

/-- **The charts of `Y`** with the orientation `o_Y` are charts of the oriented section on `W_{X,Y}`,
for the orientation given by `o_X` and `o_Y`. -/
theorem p1zbU_isChart_inr {oX : τX.Or} {oY : τY.Or} (i)
    (h : P1zbUNat S hX hY HX HY (p1zbUOo S hX hY τX τY oX oY)) :
    letI := p1zbUTopW S hX hY HX HY
    P1zbIsChart (p1zbCh_fr Y HY i).toIsScFredholmSection
      (p1zbCh_bump Y HY i).hasScPlusSectionsThrough
      (τY.rd i oY) (p1zbUOrRep S hX hY HX HY _ h)
      (fun x => (p1zfUcat X.toP1zfPack Y.toP1zfPack).π ((UΨ (.inr i)).obj x))
      (fun k => mbE (HC) (UT) (.inr i) k) (range (Sigma.mk (ULift.up (.inr i)))) :=
  p1zbU_isChart_inr' S hX hY τX τY i h

/-- **The orientation of `X` is that of `W_{X,Y}`** along the inclusions `|Z_X| → |Z_{X,Y}|` and
`|W_X| → |W_{X,Y}|`, which are given by local strong bundle isomorphisms. -/
theorem p1zb_match_inl {oX : τX.Or} {oY : τY.Or} (w : τX.dat.Wit oX)
    (h : P1zbUNat S hX hY HX HY (p1zbUOo S hX hY τX τY oX oY)) :
    P1zbOrMatch (τX.dat.rep oX w) (p1zbUOrRep S hX hY HX HY _ h)
      (p1zfUL X.toP1zfPack Y.toP1zfPack) (p1zbJL S hX hY HY τX) := by
  have hq : ∀ (i) (x : (p1gbΨ X.F HX.choose HX.choose_spec i).O),
      (p1zfUcat X.toP1zfPack Y.toP1zfPack).π ((UΨ (.inl i)).obj x) =
        p1zfUL X.toP1zfPack Y.toP1zfPack
          ((p1g2Cat X.F).π ((p1gbΨ X.F HX.choose HX.choose_spec i).obj x)) := fun _ _ => rfl
  have hx : ∀ x : (τX.dat.rep oX w).a.S.A.Obj, ∃ i : P1GIdx X.nN X.nT X.nC,
      x ∈ (range (Sigma.mk (ULift.up i)) : Set (τX.dat.rep oX w).a.S.A.Obj) := by
    rintro ⟨⟨i⟩, x⟩
    exact ⟨i, x, rfl⟩
  refine p1zb_match_of_hasCh fun x => ?_
  obtain ⟨i, hi⟩ := hx x
  exact p1zb_hasCh_of (τX.isChart i w) (p1zbU_isChart_inl S hX hY τX τY i h) (hq i)
    (fun k => (p1zbJL_E S hX hY τX i k).symm) x hi

/-- **The orientation of `Y` is that of `W_{X,Y}`** along the inclusions `|Z_Y| → |Z_{X,Y}|` and
`|W_Y| → |W_{X,Y}|`, which are given by local strong bundle isomorphisms. -/
theorem p1zb_match_inr {oX : τX.Or} {oY : τY.Or} (w : τY.dat.Wit oY)
    (h : P1zbUNat S hX hY HX HY (p1zbUOo S hX hY τX τY oX oY)) :
    P1zbOrMatch (τY.dat.rep oY w) (p1zbUOrRep S hX hY HX HY _ h)
      (p1zfUR X.toP1zfPack Y.toP1zfPack) (p1zbJR S hX hY HX τY) := by
  have hq : ∀ (i) (x : (p1gbΨ Y.F HY.choose HY.choose_spec i).O),
      (p1zfUcat X.toP1zfPack Y.toP1zfPack).π ((UΨ (.inr i)).obj x) =
        p1zfUR X.toP1zfPack Y.toP1zfPack
          ((p1g2Cat Y.F).π ((p1gbΨ Y.F HY.choose HY.choose_spec i).obj x)) := fun _ _ => rfl
  have hx : ∀ x : (τY.dat.rep oY w).a.S.A.Obj, ∃ i : P1GIdx Y.nN Y.nT Y.nC,
      x ∈ (range (Sigma.mk (ULift.up i)) : Set (τY.dat.rep oY w).a.S.A.Obj) := by
    rintro ⟨⟨i⟩, x⟩
    exact ⟨i, x, rfl⟩
  refine p1zb_match_of_hasCh fun x => ?_
  obtain ⟨i, hi⟩ := hx x
  exact p1zb_hasCh_of (τY.isChart i w) (p1zbU_isChart_inr S hX hY τX τY i h) (hq i)
    (fun k => (p1zbJR_E S hX hY τY i k).symm) x hi

end Union

end GWMemoir
