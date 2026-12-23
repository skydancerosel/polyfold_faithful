import GWMemoir.P1Zb23

/-!
# Charts of an oriented section

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(p. 101); read through the 2021 book, Definition 16.6.5.

* `P1zbIsChart`: a strong bundle with a section and an orientation is a chart of an oriented section
  of a polyfold bundle;
* **`p1zb_match_of_charts`**: two oriented sections with common charts correspond;
* `p1zbMRep`, **`p1zbM_isChart`**: the orientation of `∂̄_J` on the bundle of a cocycle given by an
  invariant orientation of the model, and its charts.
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

/-! ## 1. Charts of an oriented section -/

section Chart

universe u

variable {Y Z Y' Z' : Type u} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace Y']
  [TopologicalSpace Z'] {p : Y → Z} {p' : Y' → Z'} {c : StrongPolyfoldBundle p}
  {c' : StrongPolyfoldBundle p'} {s : FredholmSection c} {s' : FredholmSection c'}
  {X₀ : Type u} [TopologicalSpace X₀] [T2Space X₀] [ParacompactSpace X₀] {PX : MPolyfold X₀}
  {Y₀ : Type u} [TopologicalSpace Y₀] [T2Space Y₀] [ParacompactSpace Y₀] {P : Y₀ → X₀}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X₀ → Y₀} (hf : B.IsScFredholmSection f) (hsec : B.HasScPlusSectionsThrough)

/-- **The strong bundle `B` with the section `f` and the orientation `o₀` is a chart of the section
`s` with the orientation `r`**: `Λ` embeds it as an open part `U` of the representative of `s`; the
class of `Λ(x)` is `q(x)`, that of `Λ(k)` is `q'(k)`, the sections correspond, and `o₀` is the
orientation `r` read over the chart. -/
def P1zbIsChart (o₀ : ∀ x (hs : x ∈ PX.smoothSet), Orx f hf x hs) (r : OrientationRep s)
    (q : X₀ → Z) (q' : Y₀ → Y) (U : Set r.a.S.A.Obj) : Prop :=
  haveI := paracompactSpace_rn_prod r.a.S.A.X.PObj
  haveI := paracompactSpace_rn_pullback r.a.S.A.B
  ∃ (Λ : StrongBundle.LocalIso B r.a.S.A.B univ U) (h : EqOn f (Λ.Ψ ∘ r.a.F ∘ Λ.ϕ) univ)
    (_ : EqOn r.a.F (Λ.symm.Ψ ∘ f ∘ Λ.symm.ϕ) U),
    (∀ x, r.a.S.γ (r.a.S.A.X.π (Λ.ϕ x)) = q x) ∧
    (∀ k, r.a.S.Γ (r.a.S.A.E.toEpGroupoid.π (Λ.Φ k)) = q' k) ∧
    ∀ x hs, p1zbRes Λ hf r.hF.2 h hsec r.hsec r.o x hs = o₀ x hs

variable {hf hsec}

/-- **Two oriented sections with common charts correspond.** -/
theorem p1zb_match_of_charts {r : OrientationRep s} {r' : OrientationRep s'} {L : Z → Z'}
    {L' : Y → Y'} {x : r.a.S.A.Obj} {o₀ : ∀ x (hs : x ∈ PX.smoothSet), Orx f hf x hs}
    {q : X₀ → Z} {q' : Y₀ → Y} {q₁ : X₀ → Z'} {q₁' : Y₀ → Y'} {U : Set r.a.S.A.Obj}
    {U' : Set r'.a.S.A.Obj} (h : P1zbIsChart hf hsec o₀ r q q' U)
    (h' : P1zbIsChart hf hsec o₀ r' q₁ q₁' U') (hq : ∀ x, q₁ x = L (q x))
    (hq' : ∀ k, q₁' k = L' (q' k)) (hx : x ∈ U) :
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
        hx hs (r'.o (Λ.ϕ x) ((Λ.mem_smoothSet_iff hx).1 hs)) := by
  have := paracompactSpace_rn_prod r.a.S.A.X.PObj
  have := paracompactSpace_rn_pullback r.a.S.A.B
  have := paracompactSpace_rn_prod r'.a.S.A.X.PObj
  have := paracompactSpace_rn_pullback r'.a.S.A.B
  obtain ⟨Λ₁, h₁, h₁', a1, b1, c1⟩ := h
  obtain ⟨Λ₂, h₂, h₂', a2, b2, c2⟩ := h'
  exact p1zb_local_match Λ₁ Λ₂ hf r.hF.2 r'.hF.2 h₁ h₁' h₂ hsec r.hsec r'.hsec
    (fun x hx => (c1 x hx).trans (c2 x hx).symm)
    (q₁ := fun y => r.a.S.γ (r.a.S.A.X.π y)) (q₂ := fun y => r'.a.S.γ (r'.a.S.A.X.π y)) (L := L)
    (Q₁ := fun w => r.a.S.Γ (r.a.S.A.E.toEpGroupoid.π w))
    (Q₂ := fun w => r'.a.S.Γ (r'.a.S.A.E.toEpGroupoid.π w)) (L' := L')
    (fun x => (a2 x).trans ((hq x).trans (congrArg L (a1 x).symm)))
    (fun k => (b2 k).trans ((hq' k).trans (congrArg L' (b1 k).symm))) hx

end Chart

/-! ## 2. The bundle of a cocycle -/

section Generic

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {δ : ℝ} {Jt : AlmostComplexStructure E Q}

variable {C : GroupoidalCategory.{1}} {U : C.UniformizerConstruction} {CS : CSPred U}
  {h310 : U.HasClassUniformizers} {H : Theorem_3_13 U CS} {hCS : CSClosed U CS}
  {hPF : PointFinite U}
  {h322 : Theorem_3_22 U (gwTransitionData H hCS hPF)}
  {h16 : Theorem_1_6_sc U (gwTransitionData H hCS hPF) h310}

variable {ι : Type} {Ψ : ι → (gwGCT h310 H hCS hPF h322 h16).LocalUniformizer}
  (hcov : ∀ α : (gwGCT h310 H hCS hPF h322 h16).Obj, ∃ i x, (Ψ i).obj x = α)
  {F : ι → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  {D : ∀ i, GwIsoBunData (Ψ i).toUniformizer (F i)} (T : MBCocycle Ψ D)
  (hG : ∀ i, Subsingleton (Ψ i).G)
  (hmemS : ∀ i, ∃ α, Ψ i ∈ (gwPolyfoldConstruction h310 H hCS hPF h322 h16).F α)
  (hB : MBTrans T (gwPolyfoldConstruction h310 H hCS hPF h322 h16) hmemS)
  (Lb : StableMapLabel om m k δ C)
  (g : ∀ i x, (D i).rep.L x)
  (hg : ∀ i j x y, MBRel Ψ i x j y → T.T i j x y (g i x) = g j y)
  (hz0 : ∀ i x, (Lb.obj ((Ψ i).obj x)).dbar Jt = 0 → g i x = 0)
  (hz1 : ∀ i x, g i x = 0 → IsContForm (Lb.obj ((Ψ i).obj x)).u ((Lb.obj ((Ψ i).obj x)).dbar Jt) →
    (Lb.obj ((Ψ i).obj x)).dbar Jt = 0) (k' : ℕ) (δ' : ℝ)

local notation "SG" => gwPolyfoldConstruction h310 H hCS hPF h322 h16
local notation "FB" => mbFb hcov T hG (SG) hmemS hB
local notation "H339" => mb_proposition_3_39 hcov T hG (SG) hmemS hB
local notation "CB" => mbCover hcov T hG (SG) hmemS hB
local notation "ιM" => mbFibRep hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ'
local notation "hdM" => mbFibRep_dbarInDom hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ'

variable (hTF : ∀ (α : C.Obj), ∀ Ψ ∈ U.F α, ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y)
  (hLF : ∀ (α : C.Obj), ∀ Ψ ∈ U.F α, IsLocallyFaithful Ψ)
  (hX : (p1zbMX hcov T hG hmemS hB).X.PObj.IsTame)
  (hb : (p1zbMX hcov T hG hmemS hB).X.PObj.AdmitsBumpFunctions)
  (hf : (p1zbMX hcov T hG hmemS hB).B.IsScFredholmSectionTame
    (p1zbFF hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ'))
  (hF : p1zbFF hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ' ∈
    (p1zbMX hcov T hG hmemS hB).E.fredholmSectionFunctors)
  (hfi : ∀ i, (D i).B.IsScFredholmSectionTame fun z => (D i).lift z (g i z))
  (hbi : ∀ i, (Ψ i).P.AdmitsBumpFunctions) (pt : ∀ i, (Ψ i).O)

local notation "MM" => p1zbMX hcov T hG hmemS hB
local notation "FF" => p1zbFF hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ'

set_option maxHeartbeats 2000000 in -- the model of the cocycle
/-- The orientation of `∂̄_J` on the bundle of a cocycle given by an invariant orientation of the
model. -/
def p1zbMRep (hCR : CRProps (FB) (H339) (ιM) (hdM) (CB))
    (o : ∀ x (hs : x ∈ (MM).X.PObj.smoothSet), Orx (FF) hf.toIsScFredholmSection x hs)
    (ho : P1onIsSectionOr hf o) (hi : (MM).E.IsOrInvariant hF
      hb.hasScPlusSectionsThrough o) :
    OrientationRep (dbarSection hTF hLF (FB) (H339) (ιM) (hdM) (CB) hCR) :=
  orientationRepOfSectionOrientation
    (sectionRepOfFunctor (gwStructure hTF hLF (FB) (H339) (CB)) rfl _
      (dbarFunctor_mem_fredholm hCR).1) rfl (dbarFunctor_mem_fredholm hCR) hX hb hf o ho hi

set_option maxHeartbeats 2000000 in -- the model of the cocycle
/-- **The charts of the bundle of a cocycle** are charts of the oriented section `∂̄_J`. -/
theorem p1zbM_isChart (hCR : CRProps (FB) (H339) (ιM) (hdM) (CB)) (i : ι)
    (o : ∀ x (hs : x ∈ (MM).X.PObj.smoothSet), Orx (FF) hf.toIsScFredholmSection x hs)
    (ho : P1onIsSectionOr hf o) (hi : (MM).E.IsOrInvariant hF
      hb.hasScPlusSectionsThrough o) :
    letI := mbTopE hcov T
    P1zbIsChart (hfi i).toIsScFredholmSection (hbi i).hasScPlusSectionsThrough
      (p1zbMRs hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ' hb hf hfi hbi pt i o)
      (p1zbMRep hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ' hTF hLF hX hb hf hF hCR o ho hi)
      (fun x => (gwGCT h310 H hCS hPF h322 h16).toGroupoidStr.π ((Ψ i).obj x))
      (fun k => mbE hcov T i k) (range (Sigma.mk (ULift.up i))) := by
  have e := p1zbFF_eq hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ'
  exact ⟨p1zbSg (fun i : ULift.{1} ι => (D i.down).B) (fun i => pt i.down) (ULift.up i),
    p1zbSg_eqOn (fun i : ULift.{1} ι => (D i.down).B) (fun i => pt i.down) e (ULift.up i),
    p1zbSg_eqOn' (fun i : ULift.{1} ι => (D i.down).B) (fun i => pt i.down) e (ULift.up i),
    fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

end Generic

end GWMemoir
