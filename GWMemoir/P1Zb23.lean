import GWMemoir.P1Zb20
import GWMemoir.P1Zb22

/-!
# The natural orientation of a family and of two families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(p. 101); read through the 2021 book, Definition 16.6.5.

* `p1zb_local_match`: the composite of the two embeddings of a chart;
* `P1zbDat.Nat`, `P1zbDat.IsNatural`: the orientation of `∂̄_J` on `W → Z` which is complex at all
  smooth glued maps; there is at most one (`P1zbDat.isNatural_unique`);
* `P1zbDat.agree`: every orientation with the conditions of `P1OriModel` is the natural one over an
  open and closed saturated set of objects which contains the smooth chart;
* `p1zbUOrRep`: the orientation of `∂̄_J` on `W_{X,Y} → Z_{X,Y}` which is complex at the glued maps.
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

/-! ## 1. Two embeddings of a chart -/

section Two

universe u v u₁ v₁ u₂ v₂ w w'

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y}
  {X₁ : Type u₁} [TopologicalSpace X₁] [T2Space X₁] [ParacompactSpace X₁] {PX₁ : MPolyfold X₁}
  {Y₁ : Type v₁} [TopologicalSpace Y₁] [T2Space Y₁] [ParacompactSpace Y₁] {P₁ : Y₁ → X₁}
  [∀ x, AddCommGroup (P₁ ⁻¹' {x})] [∀ x, Module ℝ (P₁ ⁻¹' {x})] {B₁ : StrongBundle PX₁ P₁}
  {f₁ : X₁ → Y₁} {U₁ : Set X₁}
  {X₂ : Type u₂} [TopologicalSpace X₂] [T2Space X₂] [ParacompactSpace X₂] {PX₂ : MPolyfold X₂}
  {Y₂ : Type v₂} [TopologicalSpace Y₂] [T2Space Y₂] [ParacompactSpace Y₂] {P₂ : Y₂ → X₂}
  [∀ x, AddCommGroup (P₂ ⁻¹' {x})] [∀ x, Module ℝ (P₂ ⁻¹' {x})] {B₂ : StrongBundle PX₂ P₂}
  {f₂ : X₂ → Y₂} {U₂ : Set X₂}
  (Λ₁ : StrongBundle.LocalIso B B₁ univ U₁) (Λ₂ : StrongBundle.LocalIso B B₂ univ U₂)
  (hf : B.IsScFredholmSection f) (hf₁ : B₁.IsScFredholmSection f₁)
  (hf₂ : B₂.IsScFredholmSection f₂) (h₁ : EqOn f (Λ₁.Ψ ∘ f₁ ∘ Λ₁.ϕ) univ)
  (h₁' : EqOn f₁ (Λ₁.symm.Ψ ∘ f ∘ Λ₁.symm.ϕ) U₁)
  (h₂ : EqOn f (Λ₂.Ψ ∘ f₂ ∘ Λ₂.ϕ) univ) (hsec : B.HasScPlusSectionsThrough)
  (hsec₁ : B₁.HasScPlusSectionsThrough) (hsec₂ : B₂.HasScPlusSectionsThrough)


include h₁' in
/-- **The composite of the two embeddings of a chart** near the point `Λ₁(x)`: it is `L` and `L'` on
the classes, carries the section to the section, and carries the orientations with the same reading
over the chart to each other. -/
theorem p1zb_local_match {o₁ : ∀ x (hs : x ∈ PX₁.smoothSet), Orx f₁ hf₁ x hs}
    {o₂ : ∀ x (hs : x ∈ PX₂.smoothSet), Orx f₂ hf₂ x hs}
    (h : ∀ x hx, p1zbRes Λ₁ hf hf₁ h₁ hsec hsec₁ o₁ x hx = p1zbRes Λ₂ hf hf₂ h₂ hsec hsec₂ o₂ x hx)
    {Z Z' : Type w} {W W' : Type w'} {q₁ : X₁ → Z} {q₂ : X₂ → Z'} {L : Z → Z'} {Q₁ : Y₁ → W}
    {Q₂ : Y₂ → W'} {L' : W → W'} (hq : ∀ x, q₂ (Λ₂.ϕ x) = L (q₁ (Λ₁.ϕ x)))
    (hQ : ∀ k, Q₂ (Λ₂.Φ k) = L' (Q₁ (Λ₁.Φ k))) {y : X₁} (hy : y ∈ U₁) :
    ∃ (U : Set X₁) (U' : Set X₂) (Λ : StrongBundle.LocalIso B₁ B₂ U U') (hx : y ∈ U)
      (hf : EqOn f₁ (Λ.Ψ ∘ f₂ ∘ Λ.ϕ) U), (∀ z ∈ U, q₂ (Λ.ϕ z) = L (q₁ z)) ∧
      (∀ w, P₁ w ∈ U → Q₂ (Λ.Φ w) = L' (Q₁ w)) ∧
      ∀ hs : y ∈ PX₁.smoothSet, o₁ y hs = Λ.orxVia hf₁ hf₂ hf hsec₁ hsec₂ hx hs
        (o₂ (Λ.ϕ y) ((Λ.mem_smoothSet_iff hx).1 hs)) := by
  have hy' : Λ₁.ϕ (Λ₁.symm.ϕ y) = y := Λ₁.base.right_inv y hy
  refine ⟨_, _, Λ₁.symm.trans Λ₂, ⟨hy, mem_univ _⟩, p1zb_trans_eqOn Λ₁ Λ₂ h₁' h₂, ?_, ?_, ?_⟩
  · rintro z ⟨hz, -⟩
    refine (hq (Λ₁.symm.ϕ z)).trans (congrArg (fun z => L (q₁ z)) ?_)
    exact Λ₁.base.right_inv z hz
  · rintro w ⟨hw, -⟩
    refine (hQ (Λ₁.symm.Φ w)).trans (congrArg (fun z => L' (Q₁ z)) ?_)
    exact Λ₁.zero.right_inv w hw
  · intro hs
    have hs' : Λ₁.symm.ϕ y ∈ PX.smoothSet :=
      (Λ₁.mem_smoothSet_iff (mem_univ _)).2 (hy'.symm ▸ hs)
    exact p1zb_via_of_res Λ₁ Λ₂ hf hf₁ hf₂ h₁ h₁' h₂ hsec hsec₁ hsec₂ hs' (h _ hs') hy'
      ⟨hy, mem_univ _⟩ hs

end Two

/-! ## 2. The natural orientation -/

namespace P1zbDat

variable (e : P1zbDat)

/-- The families `x ↦ o_x ∈ Or_x` on the model of `W`. -/
abbrev Or := p1ordT.P1Ori7Or e.D e.In e.h322 e.nodal e.T e.spec 2 e.D.d

/-- The structure `ζ ↦ -ζ ∘ j` on the fibres of the charts. -/
abbrev J : ∀ i (x : (p1gbΨ e.D e.In e.h322 i).O),
    (p1gbAllB e.nodal i).rep.L x →L[ℝ] (p1gbAllB e.nodal i).rep.L x :=
  fun i x => -p1ohJA e.CF e.In e.h322 e.hrN e.hrT e.hrC i x

/-- **`o` is an orientation of `∂̄_J` which is complex at the smooth glued maps.** -/
abbrev Nat (o : e.Or) : Prop :=
  p1ordT.P1zbNat e.D e.In e.h322 e.nodal e.T e.spec 2 e.D.d e.J o

/-- `o` satisfies the conditions of `P1OriModel`. -/
abbrev Wit (o : e.Or) : Prop := p1ordT.P1zbWit e.D e.In e.h322 e.nodal e.T e.spec 2 e.D.d o

/-- The orientation of the section `∂̄_J` (2021 Definition 16.6.5) given by `o`. -/
abbrev rep (o : e.Or) (h : e.Wit o) : OrientationRep e.dbar :=
  p1ordT.p1zbRep e.D e.In e.h322 e.nodal e.T e.spec 2 e.D.d o h

/-- **`r` is the natural orientation of `∂̄_J`**: it is given by a family on the model of `W → Z`
which is complex at every smooth glued map, for `J` on the tangent spaces and `ζ ↦ -ζ ∘ j` on the
forms, and which is the complex one at the maps `(p, 0)` of the smooth chart. -/
def IsNatural (r : OrientationRep e.dbar) : Prop := ∃ o h, e.Nat o ∧ r = e.rep o h

/-- **There is at most one natural orientation.** -/
theorem isNatural_unique {r r' : OrientationRep e.dbar} (h : e.IsNatural r)
    (h' : e.IsNatural r') : r = r' := by
  obtain ⟨o, w, n, rfl⟩ := h
  obtain ⟨o', w', n', rfl⟩ := h'
  obtain rfl := p1ordT.p1zbNat_unique e.D e.In e.h322 e.nodal e.T e.spec 2 e.D.d e.J n n'
  rfl

/-- The orientation `orient` is given by a family with the conditions of `P1OriModel`. -/
theorem orient_eq (h : e.Oriented) : ∃ o w, e.orient h = e.rep o w :=
  p1ordT.p1oriRep_eq e.D e.In e.h322 e.nodal e.T e.spec 2 e.D.d h

/-- **Two orientations with the conditions of `P1OriModel` agree over an open and closed saturated
set of objects which contains the smooth chart.** -/
theorem agree {o o' : e.Or} (h : e.Wit o) (h' : e.Wit o') :
    ∃ A : Set (e.rep o h).a.S.A.Obj, IsClopen A ∧ range (Sigma.mk (ULift.up P1GIdx.sm)) ⊆ A ∧
      (∀ φ : (e.rep o h).a.S.A.Mor, (e.rep o h).a.S.A.X.src φ ∈ A →
        (e.rep o h).a.S.A.X.tgt φ ∈ A) ∧
      ∀ x ∈ A, ∀ hs, (e.rep o h).o x hs = (e.rep o' h').o x hs :=
  p1ordT.p1zbWit_agree e.D e.In e.h322 e.nodal e.T e.spec 2 e.D.d h h'

end P1zbDat

/-! ## 3. The orientation on `W_{X,Y}` -/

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

/-- **The orientation of `∂̄_J` on `W_{X,Y} → Z_{X,Y}`** (2021 Definition 16.6.5) given by a family
which is complex at the glued maps. -/
def p1zbUOrRep (o : P1zbUOr S hX hY HX HY) (h : P1zbUNat S hX hY HX HY o) :
    OrientationRep (p1zbUDbar S hX hY HX HY) :=
  orientationRepOfSectionOrientation
    (sectionRepOfFunctor (gwStructure (p1zbU_TF X.toP1zfPack Y.toP1zfPack)
      (p1zbU_LF X.toP1zfPack Y.toP1zfPack) (p1zbUFb S hX hY HX HY) (p1zbU_3_39 S hX hY HX HY)
      (p1zbUCover S hX hY HX HY)) rfl _ (p1zbU_mem_fredholm S hX hY HX HY).1) rfl
    (p1zbU_mem_fredholm S hX hY HX HY) (p1zbU_tame S hX hY HX HY) (p1zbU_bump S hX hY HX HY)
    (p1zbU_fredholm S hX hY HX HY) o h.1 (p1zbU_nat_inv S hX hY HX HY h)

end Union

end GWMemoir
