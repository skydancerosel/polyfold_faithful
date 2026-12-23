import GWMemoir.P1Zb16

/-!
# The orientation of `∂̄_J` on the bundle of a cocycle from orientations over the charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(p. 101) and Proposition 3.39 (p. 98); read through the 2021 book, Definitions 6.6.16 and 12.5.4.

* `p1zb_orMor_of_cx`: a morphism carries the complex orientation at its source to the complex
  orientation at its target, when the functions `T_z` are invariant and the fibre structures
  commute with the action;
* `p1zbMX`, `p1zbFF`: the model `W_Ψ̄ → X_Ψ` of the strong bundle of a cocycle and the section `∂̄_J`;
* **`p1zbMOr`**, **`p1zbMOr_isSectionOr`**, **`p1zbM_inv`**: orientations over the charts which are
  complex at the points of sets with thin complement give one orientation of `∂̄_J` on the model,
  invariant under all morphisms.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint

noncomputable section

namespace GWMemoir

universe u

/-! ## 1. Morphisms -/

section Ep

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {W : Type u} [TopologicalSpace W] [T2Space W] [ParacompactSpace W] {P : W → Obj}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle X.PObj P}
  [ParacompactSpace (pullbackSpace P X.src)] (E : EpStrongBundle X B) {f : Obj → W}
  (hF : E.IsScFredholmSectionFunctor f) (hsec : B.HasScPlusSectionsThrough)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {S : Type}
  {j : V → V → V} {T : S → Obj → V} {J : ∀ x, (P ⁻¹' {x}) →L[ℝ] (P ⁻¹' {x})}

/-- **Morphisms carry complex orientations to complex orientations.** -/
theorem p1zb_orMor_of_cx (hT : ∀ z (τ : Mor), T z (X.tgt τ) = T z (X.src τ))
    (hJ : ∀ (σ : Mor) {x x' : Obj} (hx : X.src σ = x) (hx' : X.tgt σ = x') (v : P ⁻¹' {x})
      (v' : P ⁻¹' {x'}), E.μ ⟨(σ, v), (show P v = x from v.2).trans hx.symm⟩ = v' →
      E.μ ⟨(σ, J x v), (show P (J x v) = x from (J x v).2).trans hx.symm⟩ = J x' v')
    (σ : Mor) {x x' : Obj} (hx : X.src σ = x) (hx' : X.tgt σ = x') (hs : x ∈ X.PObj.smoothSet)
    (hs' : x' ∈ X.PObj.smoothSet) {o : Orx f hF.2 x hs} {o' : Orx f hF.2 x' hs'}
    (h : P1zbCx hF.2 j T J x hs o) (h' : P1zbCx hF.2 j T J x' hs' o') :
    E.orMor hF hsec σ hx hx' hs hs' o = o' := by
  obtain ⟨JT, hE, hJT, hJK, hD, rfl⟩ := h
  obtain ⟨JT', hE', hJT', hJK', hD', rfl⟩ := h'
  refine p1ohOr_orMor E hF hsec σ hx hx' hs hs' hJT hJK hJT' hJK' (fun v => ?_)
    (p1ohJKg_mor E J σ hx hx' (fun v v' => hJ σ hx hx' v v') hs hs') hD hD'
  refine hE'.sep _ _ fun z L hL => ?_
  obtain ⟨L₀, hL₀⟩ := hE.ex z
  have k := p1olEv_mor E isOpen_univ (g := T z) (fun τ _ _ => hT z τ) σ hx hx' hs hs' (mem_univ _)
    (mem_univ _) hL₀ hL
  rw [hE'.isJ z L hL, k, k, hE.isJ z _ hL₀]
  congr 1
  have := hT z σ
  rw [hx, hx'] at this
  exact this.symm

end Ep

/-! ## 2. The model of a cocycle -/

open Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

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

/-- The model `W_Ψ̄ → X_Ψ` of the bundle of the cocycle `T`. -/
abbrev p1zbMX : SEP.{1} := (ofProposition_3_39 (FB) (H339)).modelSEP (CB).Ψ

/-- The section `∂̄_J` on the model. -/
abbrev p1zbFF : (p1zbMX hcov T hG hmemS hB).Obj → (p1zbMX hcov T hG hmemS hB).W :=
  dbarFunctor (FB) (H339) (ιM) (hdM) (CB)

/-- **`∂̄_J` on the model is the family of the sections `x ↦ lift_x(g_i(x))`.** -/
theorem p1zbFF_eq : p1zbFF hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ' =
    StrongBundle.sigmaSection fun (i : ULift.{1} ι) z => (D i.down).lift z (g i.down z) := by
  have h1 : p1zbFF hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ' =
      StrongBundle.sigmaSection fun i => dbarPiece (FB) (H339) (ιM) (hdM) (CB) i :=
    eq_sigmaSection_pieces (p := fun i => ((CB).Ψ i).1.p) (dbarFunctor (FB) (H339) (ιM) (hdM) (CB))
      (isSection_modelSection (ofProposition_3_39 (FB) (H339)) (CB).Ψ ((ιM).dbar (hdM)))
  refine h1.trans ?_
  congr 1
  funext i
  exact mb_dbarPiece_eq hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ' i

variable (hX : (p1zbMX hcov T hG hmemS hB).X.PObj.IsTame)
  (hb : (p1zbMX hcov T hG hmemS hB).X.PObj.AdmitsBumpFunctions)
  (hf : (p1zbMX hcov T hG hmemS hB).B.IsScFredholmSectionTame
    (p1zbFF hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ'))
  (hF : p1zbFF hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ' ∈
    (p1zbMX hcov T hG hmemS hB).E.fredholmSectionFunctors)
  (hfi : ∀ i, (D i).B.IsScFredholmSectionTame fun z => (D i).lift z (g i z))
  (hbi : ∀ i, (Ψ i).P.AdmitsBumpFunctions) (pt : ∀ i, (Ψ i).O)

/-- **The orientation of the model of given orientations over the charts.** -/
def p1zbMOr (o : ∀ i x (hs : x ∈ (Ψ i).P.smoothSet),
      Orx (fun z => (D i).lift z (g i z)) (hfi i).toIsScFredholmSection x hs) :
    ∀ x (hs : x ∈ (p1zbMX hcov T hG hmemS hB).X.PObj.smoothSet),
      Orx (p1zbFF hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ') hf.toIsScFredholmSection x hs :=
  p1zbGlu (fun i : ULift.{1} ι => (D i.down).B) (fun i => pt i.down)
    (p1zbFF_eq hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ') hf (fun i => hfi i.down) hb
    (fun i => hbi i.down) fun i => o i.down

/-- An orientation of the model read over the chart `i`. -/
def p1zbMRs (i : ι) (o : ∀ x (hs : x ∈ (p1zbMX hcov T hG hmemS hB).X.PObj.smoothSet),
      Orx (p1zbFF hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ') hf.toIsScFredholmSection x hs) :
    ∀ x (hs : x ∈ (Ψ i).P.smoothSet),
      Orx (fun z => (D i).lift z (g i z)) (hfi i).toIsScFredholmSection x hs :=
  p1zbRs (fun i : ULift.{1} ι => (D i.down).B) (fun i => pt i.down)
    (p1zbFF_eq hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ') hf (fun i => hfi i.down) hb
    (fun i => hbi i.down) (ULift.up i) o

local notation "MM" => p1zbMX hcov T hG hmemS hB
local notation "FF" => p1zbFF hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ'
local notation "OO" => p1zbMOr hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ' hb hf hfi hbi pt
local notation "RO" => p1zbMRs hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ' hb hf hfi hbi pt

include hX in
/-- The charts of the model are tame. -/
theorem p1zbM_tame (i : ι) : (Ψ i).P.IsTame :=
  (MPolyfold.isTame_sigma_iff (P := fun i : ULift.{1} ι => (Ψ i.down).P)).1 hX (ULift.up i)

include hf in
/-- The sections over the charts are tame sc-Fredholm sections. -/
theorem p1zbM_fredholm (i : ι) : (D i).B.IsScFredholmSectionTame fun z => (D i).lift z (g i z) := by
  have h : (StrongBundle.sigma fun i : ULift.{1} ι => (D i.down).B).IsScFredholmSectionTame
      (FF) := hf
  rw [p1zbFF_eq hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ'] at h
  exact (StrongBundle.isScFredholmSectionTame_sigma_iff _ _).1 h (ULift.up i)

include hX in
/-- The orientation of the model of orientations over the charts is an orientation. -/
theorem p1zbMOr_isSectionOr {o : ∀ i x (hs : x ∈ (Ψ i).P.smoothSet),
      Orx (fun z => (D i).lift z (g i z)) (hfi i).toIsScFredholmSection x hs}
    (ho : ∀ i, P1onIsSectionOr (hfi i) (o i)) : P1onIsSectionOr hf ((OO) o) :=
  p1zbGlu_isSectionOr (fun i : ULift.{1} ι => (D i.down).B) (fun i => pt i.down)
    (p1zbFF_eq hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ') hf (fun i => hfi i.down) hX hb
    (fun i => p1zbM_tame hcov T hG hmemS hB hX i.down) (fun i => hbi i.down) fun i => ho i.down

/-- Its readings over the charts are the given orientations. -/
theorem p1zbMRs_mOr (o : ∀ i x (hs : x ∈ (Ψ i).P.smoothSet),
      Orx (fun z => (D i).lift z (g i z)) (hfi i).toIsScFredholmSection x hs) (i : ι) :
    (RO) i ((OO) o) = o i :=
  p1zbRs_glu (fun i : ULift.{1} ι => (D i.down).B) (fun i => pt i.down)
    (p1zbFF_eq hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ') hf (fun i => hfi i.down) hb
    (fun i => hbi i.down) (fun i => o i.down) (ULift.up i)

/-- An orientation of the model is determined by its readings. -/
theorem p1zbMRs_ext {o o' : ∀ x (hs : x ∈ (MM).X.PObj.smoothSet),
      Orx (FF) hf.toIsScFredholmSection x hs} (h : ∀ i, (RO) i o = (RO) i o') : o = o' :=
  p1zbRs_ext (fun i : ULift.{1} ι => (D i.down).B) (fun i => pt i.down)
    (p1zbFF_eq hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ') hf (fun i => hfi i.down) hb
    (fun i => hbi i.down) fun i => h i.down

include hX in
/-- The readings of an orientation are orientations. -/
theorem p1zbMRs_isSectionOr (i : ι) {o : ∀ x (hs : x ∈ (MM).X.PObj.smoothSet),
      Orx (FF) hf.toIsScFredholmSection x hs} (ho : P1onIsSectionOr hf o) :
    P1onIsSectionOr (hfi i) ((RO) i o) :=
  p1zbRs_isSectionOr (fun i : ULift.{1} ι => (D i.down).B) (fun i => pt i.down)
    (p1zbFF_eq hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ') hf (fun i => hfi i.down) hX hb
    (fun i => p1zbM_tame hcov T hG hmemS hB hX i.down) (fun i => hbi i.down) (ULift.up i) ho

/-! ## 3. Complex orientations on the model -/

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {S : Type}
  (j : V → V → V) (τ : ∀ i, S → (Ψ i).O → V)
  (J : ∀ i (x : (Ψ i).O), (D i).rep.L x →L[ℝ] (D i).rep.L x)

/-- The functions `T_z(i, x) = τ_i(z, x)` on the model. -/
def p1zbMT (z : S) (x : (MM).Obj) : V := τ x.1.down z x.2

variable (D) in
/-- The structure `J_i(x)` on the fibre of `K_i → O_i` over `x`. -/
def p1zbCJ (i : ι) (x : (Ψ i).O) : ((D i).p ⁻¹' {x}) →L[ℝ] ((D i).p ⁻¹' {x}) :=
  p1ohCj ((D i).fiber x).symm (J i x)

local notation "JW" => p1ohJW hcov T hG (SG) hmemS hB J
local notation "TT" => p1zbMT hcov T hG hmemS hB τ

theorem p1zbM_hJ (i : ULift.{1} ι) (x : (Ψ i.down).O) (v : (D i.down).p ⁻¹' {x})
    (w : (MM).P ⁻¹' {(⟨i, x⟩ : (MM).Obj)}) (hw : w.1 = (⟨i, v.1⟩ : (MM).W)) :
    ((JW) ⟨i, x⟩ w).1 = (⟨i, (p1zbCJ D J i.down x v).1⟩ : (MM).W) := by
  obtain ⟨w, hw'⟩ := w
  change w = _ at hw
  subst hw
  rfl

/-- The readings of a complex orientation are complex. -/
theorem p1zbMRs_cx (i : ι) {o : ∀ x (hs : x ∈ (MM).X.PObj.smoothSet),
      Orx (FF) hf.toIsScFredholmSection x hs} {x : (Ψ i).O} (hs : x ∈ (Ψ i).P.smoothSet)
    (h : ∀ hs', P1zbCx (B := (MM).B) hf.toIsScFredholmSection j (TT) (JW) (⟨ULift.up i, x⟩ : (MM).Obj)
      hs' (o _ hs')) :
    P1zbCx (hfi i).toIsScFredholmSection j (τ i) (p1zbCJ D J i) x hs ((RO) i o x hs) :=
  p1zbRs_cx (fun i : ULift.{1} ι => (D i.down).B) (fun i => pt i.down)
    (p1zbFF_eq hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ') hf (fun i => hfi i.down) hb
    (fun i => hbi i.down) (T := TT) (Ti := fun i => τ i.down) (J := JW)
    (Ji := fun i => p1zbCJ D J i.down) (fun _ _ _ => rfl)
    (p1zbM_hJ hcov T hG hmemS hB J) (ULift.up i) hs h

/-- The orientation of the model is complex where the orientations over the charts are. -/
theorem p1zbMOr_cx (i : ι) {o : ∀ i x (hs : x ∈ (Ψ i).P.smoothSet),
      Orx (fun z => (D i).lift z (g i z)) (hfi i).toIsScFredholmSection x hs} {x : (Ψ i).O}
    (h : ∀ hs, P1zbCx (hfi i).toIsScFredholmSection j (τ i) (p1zbCJ D J i) x hs (o i x hs))
    (hs' : (⟨ULift.up i, x⟩ : (MM).Obj) ∈ (MM).X.PObj.smoothSet) :
    P1zbCx (B := (MM).B) hf.toIsScFredholmSection j (TT) (JW) (⟨ULift.up i, x⟩ : (MM).Obj) hs'
      ((OO) o _ hs') :=
  p1zbGlu_cx (fun i : ULift.{1} ι => (D i.down).B) (fun i => pt i.down)
    (p1zbFF_eq hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ') hf (fun i => hfi i.down) hb
    (fun i => hbi i.down) (T := TT) (Ti := fun i => τ i.down) (J := JW)
    (Ji := fun i => p1zbCJ D J i.down) (fun _ _ _ => rfl)
    (p1zbM_hJ hcov T hG hmemS hB J) (ULift.up i) (o := fun i => o i.down) h hs'

variable (hτ : ∀ i i' x x', MBRel Ψ i x i' x' → ∀ z, τ i z x = τ i' z x')
  (hJT : ∀ i i' x x', MBRel Ψ i x i' x' → ∀ v, T.T i i' x x' (J i x v) =
    J i' x' (T.T i i' x x' v))

include hX hτ hJT in
/-- **An orientation of the model which is complex off thin sets of the charts is invariant under
all morphisms** (2021 Definition 12.5.4). -/
theorem p1zbM_inv {R : ∀ i, Set (Ψ i).O} (hR : ∀ i, P1ohThin (R i))
    {o : ∀ x (hs : x ∈ (MM).X.PObj.smoothSet), Orx (FF) hF.2 x hs}
    (ho : P1onIsSectionOr hf o)
    (hc : ∀ i x hs, x ∈ R i → P1zbCx (B := (MM).B) hF.2 j (TT) (JW)
      (⟨ULift.up i, x⟩ : (MM).Obj) hs (o _ hs)) :
    (MM).E.IsOrInvariant hF hb.hasScPlusSectionsThrough o := by
  have := paracompactSpace_rn_prod (MM).X.PObj
  have := paracompactSpace_rn_pullback (MM).B
  have := paracompactSpace_rn_rn_prod (MM).X.PObj
  have := paracompactSpace_rn_rn_pullback (MM).B
  have hc' : ∀ (x : (MM).Obj) hs, x.2 ∈ R x.1.down → P1zbCx (B := (MM).B) hF.2 j (TT) (JW) x hs
      (o x hs) := fun ⟨⟨i⟩, x⟩ hs hx => hc i x hs hx
  refine p1oh_isOrInvariant (MM).E hF hb.hasScPlusSectionsThrough hX hb hf
    ((p1on_isSectionOr_iff hX hb hf o).1 ho)
    (R := {x : (MM).Obj | x.2 ∈ R x.1.down}) (P1ohThin.sigma fun i => hR i.down)
    fun φ x x' hx hx' hs hs' hxR hx'R => ?_
  refine p1zb_orMor_of_cx (MM).E hF hb.hasScPlusSectionsThrough (j := j) (T := TT) (J := JW)
    (fun z σ => ?_) (fun σ x x' hx hx' v v' h => ?_) φ hx hx' hs hs' (hc' x hs hxR) (hc' x' hs' hx'R)
  · obtain ⟨hr, -⟩ := p1oh_transAct hcov T hG (SG) hmemS hB σ rfl rfl 0
      ⟨(MM).E.μ ⟨(σ, ((0 : (MM).P ⁻¹' {(MM).X.src σ}) : (MM).W)),
        (0 : (MM).P ⁻¹' {(MM).X.src σ}).2⟩, (MM).E.P_μ _⟩ rfl
    exact (hτ _ _ _ _ hr z).symm
  · exact p1ohJW_mor hcov T hG (SG) hmemS hB J hJT σ hx hx' v v' h

end Generic

end GWMemoir
