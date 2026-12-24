import GWMemoir.G2F1
import GWMemoir.G2C9
import GWMemoir.P1Zb17
import GWMemoir.TorusOrientRep

/-!
# The orientation of the section `∂̄_J` from orientations over the charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), read
through the 2021 book, Definitions 6.6.16, 12.5.4, 16.6.5 and Theorem 12.5.3.

For a family of uniformizers with bundle data, a cocycle `T` and values `g_i` as in
`GWMemoir.G2C6`, let `o_i` be orientations (Definition 6.6.16) of the sections
`f_i(q) = lift_q(g_i(q))` of `K_i → O_i`, invariant under the groups `G_i` (`G2fGrp`) and in
agreement along the transitions (`G2fAgr`).

* `g2fMX`, `g2fFF`: the model `W_Ψ̄ → X_Ψ` and the model functor; `g2fFF_eq`: it is the family of
  the sections `f_i`.
* `g2f_near`: near a transition `h` in the transition space every transition is `A(q)`, for a family
  `A` through `h` along which the invariant is continuous.
* `g2fMOr`: the orientation of the model whose reading over the chart `i` is `o_i`
  (`g2fMRs_mOr`, `g2fMRs_ext`).
* **`g2fMOr_inv`**: it is invariant under all morphisms of the model, the isotropy included.
* **`g2fOrRep`**: the orientation of `∂̄_J` in the sense of Definition 16.6.5, on the
  representative `g2cRep` (`g2fOrRep_a`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.StrongBundle
open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction
open Polyfold.StrongBundle.LocalIso Polyfold.EpStrongBundle

open GroupoidStr (TransitionSet)

universe u

/-! ## 1. Bump functions on a disjoint union -/

theorem g2f_bump_sigma {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, T2Space (X i)] [∀ i, ParacompactSpace (X i)] {P : ∀ i, MPolyfold (X i)}
    (h : ∀ i, (P i).AdmitsBumpFunctions) : (MPolyfold.sigma P).AdmitsBumpFunctions := by
  classical
  rintro ⟨i, x⟩ U hU hx
  obtain ⟨f, hf, h1, h2⟩ := h i x (Sigma.mk i ⁻¹' U) (hU.preimage continuous_sigmaMk) hx
  let f' : (Σ i, X i) → ℝ := fun y => if h : y.1 = i then f (h ▸ y.2) else 0
  have e1 : ∀ y, f' ⟨i, y⟩ = f y := fun y => dif_pos rfl
  have e2 : ∀ j, j ≠ i → ∀ y, f' ⟨j, y⟩ = 0 := fun j hj y => dif_neg hj
  refine ⟨f', (MPolyfold.isScSmoothMap_sigma_iff P).2 fun j => ?_, by rw [e1]; exact h1, ?_⟩
  · by_cases hj : j = i
    · subst hj
      exact hf.congr fun y _ => (e1 y).symm
    · refine MPolyfold.IsScSmoothOn.congr
        (isScSmoothMap_real_const (0 : ℝ)) fun y _ => (e2 j hj y).symm
  · have hc : IsClosed (Sigma.mk i '' tsupport f) :=
      isClosedMap_sigmaMk _ (isClosed_tsupport f)
    refine (closure_minimal ?_ hc).trans (image_subset_iff.2 h2)
    rintro ⟨j, y⟩ hy
    by_cases hj : j = i
    · subst hj
      exact ⟨y, subset_tsupport _ (by rw [mem_support, ← e1]; exact hy), rfl⟩
    · exact absurd (e2 j hj y) hy

/-! ## The action of a morphism on orientations -/

/-- `σ_* : Or_{s(σ)} → Or_{t(σ)}` is the orientation map of the local isomorphism of `σ`. -/
theorem g2f_orMor_eq {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj]
    [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor]
    {X : EpGroupoid Obj Mor} {W : Type u} [TopologicalSpace W] [T2Space W] [ParacompactSpace W]
    {P : W → Obj} [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})]
    {B : StrongBundle X.PObj P} [ParacompactSpace (pullbackSpace P X.src)]
    (E : EpStrongBundle X B) {f : Obj → W} (hF : E.IsScFredholmSectionFunctor f)
    (hsec : B.HasScPlusSectionsThrough) (σ : Mor) {x x' : Obj} (hx : X.src σ = x)
    (hx' : X.tgt σ = x') (hs : x ∈ X.PObj.smoothSet) (hs' : x' ∈ X.PObj.smoothSet)
    (a : Orx f hF.2 x hs) :
    E.orMor hF hsec σ hx hx' hs hs' a = (E.morIso σ).orxViaAt hF.2 hF.2
      (E.eqOn_morIso_of_functor hF σ) hsec hsec (mem_tgtSet hx') hs' (E.morIso_ϕ_eq hx hx') a := by
  have hϕ : (E.morIso σ).ϕ x' = x := E.morIso_ϕ_eq hx hx'
  subst hϕ
  rw [orxViaAt_rfl, orxVia_eq_morVia _ _ _ _ _ _ _ _
    (restrPt B _ (isOpen_srcSet σ) (mem_srcSet hx) hs) (restrPt_sub _ _ _ _)]
  rfl

section Fam

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {δ : ℝ} {J : AlmostComplexStructure E Q}

variable {C : GroupoidalCategory.{1}} {κ : Type} [Countable κ] {Φ : κ → C.Uniformizer}
  [∀ i, Nonempty (Φ i).O] {Λ : Type*} [Group Λ] [TopologicalSpace Λ] [IsTopologicalGroup Λ]
  [T2Space Λ] {I : G1ycInv Φ Λ}

/-! ## 2. Transitions near a given one -/

/-- **Near `h` every transition is `A(q)`**: for a family `A(q)`, `q ∈ V`, of transitions with
`s(A(q)) = q`, continuous target and continuous invariant, and `A(s(h)) = h`. -/
theorem g2f_near (H : G1ycData Φ I) (i j : G2cIx Φ) (h : (Φ i.1).Trans (Φ j.1))
    {V : Set (Φ i.1).O} (hV : IsOpen V) (hhV : h.src ∈ V)
    {A : (Φ i.1).O → (Φ i.1).Trans (Φ j.1)} (hs : ∀ q ∈ V, (A q).src = q)
    (ht : ContinuousOn (fun q => (A q).tgt) V)
    (hc : ContinuousOn (fun q => I.lam i.1 j.1 (A q)) V) (hA : A h.src = h) :
    ∃ N : Set ((g2cS H).Tr (mbU (g2cS H) (g2cLU_mem' H) i) (mbU (g2cS H) (g2cLU_mem' H) j)),
      IsOpen N ∧ h ∈ N ∧ ∀ b : (Φ i.1).Trans (Φ j.1), b ∈ N → b.src ∈ V ∧ b = A b.src := by
  obtain ⟨V₂, hV₂, haV₂, hm, hs₂, -, -, ht₂, hc₂⟩ :=
    g2cTD_germ H (Ψ := g2cUi Φ i.1) (Ψ' := g2cUi Φ j.1) h
  have hc₂' : ContinuousOn (fun q => I.lam i.1 j.1
      ((g2cTD H).map (g2cUi Φ i.1) (g2cUi Φ j.1) h q)) V₂ :=
    hc₂.congr fun q _ => (g2c_lam_eq I i j _).symm
  obtain ⟨W, hW, haW, hWs, hE⟩ := g1yc_germ_unique (I := I) hV hV₂ hs hs₂
    ht ht₂ hc hc₂' hhV haV₂ (hA.trans hm.symm)
  let dom := (g2cTD H).dom (g2cUi Φ i.1) (g2cUi Φ j.1) h
  have hdo : IsOpen dom := (g2cTD H).isOpen_dom _ _ _
  have had : h.src ∈ dom := (g2cTD H).mem_dom _ _ _
  have hNo := (g2cTD H).isOpen_image_map (g2cUi Φ i.1) (g2cUi Φ j.1) h (hW.inter hdo)
    inter_subset_right
  refine ⟨(g2cTD H).map (g2cUi Φ i.1) (g2cUi Φ j.1) h '' (W ∩ dom),
    ((basicOf (g1ycUC Φ) (g2cTD H)).isOpen_M_iff (F := g2cTD H) rfl).2 hNo,
    ⟨h.src, ⟨haW, had⟩, hm⟩, ?_⟩
  rintro _ ⟨q, ⟨hq, -⟩, rfl⟩
  have e : (g2cTD H).map (g2cUi Φ i.1) (g2cUi Φ j.1) h q = A q := (hE hq).symm
  have key : ∀ b : (Φ i.1).Trans (Φ j.1), b = A q → b.src ∈ V ∧ b = A b.src := by
    rintro _ rfl
    have := hs q (hWs hq).1
    rw [this]
    exact ⟨(hWs hq).1, rfl⟩
  exact key _ e

variable {F : κ → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)] {D : ∀ i, GwIsoBunData (Φ i) (F i)} {T : G2cCocycle D}
  (hH : G2cData I T)
  {Lb : StableMapLabel om m k δ C} {g : ∀ i q, (D i).rep.L q} (hs : G2cSec Lb J T g)
  (k' : ℕ) (δ' : ℝ)

/-! ## 3. The model -/

/-- **The model `W_Ψ̄ → X_Ψ`** of the strong polyfold bundle of the family. -/
abbrev g2fMX : SEP.{1} :=
  (ofProposition_3_39 (g2cBdlF hH) (g2c_339 hH)).modelSEP (g2cBdlC hH).Ψ

/-- **The model functor** of `∂̄_J`. -/
abbrev g2fFF : (g2fMX hH).Obj → (g2fMX hH).W :=
  g2cDbar (g2cBdlF hH) (g2c_339 hH) (g2cRepOf hH hs k' δ') (g2cRepOf_dbarInDom hH hs k' δ')
    (g2cBdlC hH)

/-- The model functor is the family of the sections `f_i`. -/
theorem g2fFF_eq : g2fFF hH hs k' δ' =
    sigmaSection fun (i : ULift.{1} (G2cIx Φ)) => g2fS g i.down.1 := by
  refine g2cDbar_eq_pieces.trans ?_
  congr 1
  funext i
  exact g2cPiece_eq _ _ _ _ _ _ k' δ' i

local notation "MM" => g2fMX hH
local notation "FF" => g2fFF hH hs k' δ'

/-- **The structure map of the model is `T`**: `μ((a), k) = L_a(k)` for a transition `a` from
`p(k)`. -/
theorem g2f_transAct (σ : (MM).Mor) (w : (MM).W) (hw : (MM).P w = (MM).X.src σ)
    (i j : ULift.{1} (G2cIx Φ)) (a : (Φ i.down.1).Trans (Φ j.down.1))
    (hσ : σ = (⟨(i, j), a⟩ : (MM).Mor)) (y : (D i.down.1).K) (hy : w = (⟨i, y⟩ : (MM).W))
    (hya : (D i.down.1).p y = a.src) :
    (MM).E.μ ⟨(σ, w), hw⟩ = (⟨j, (D j.down.1).lift a.tgt
      (T.T i.down.1 j.down.1 a ((D i.down.1).fiber _ ⟨y, hya⟩))⟩ : (MM).W) := by
  subst hσ hy
  have h := congrFun (g2c_transT_eq (g2cLU_cov hH.base) (g2cT hH.base T) (g2cS hH.base)
    (g2cLU_mem' hH.base) (g2c_trans hH) i.down j.down ((g2cBdlC hH).Ψ i).2
    ((g2cBdlC hH).Ψ j).2) ⟨(a, y), hya⟩
  exact congrArg (Sigma.mk j) h

/-! ## 4. The orientation of the model -/

variable (hft : ∀ i, (D i).B.IsScFredholmSectionTame (g2fS g i))
  (hX : ∀ i, (Φ i).P.IsTame) (hb : ∀ i, (Φ i).P.AdmitsBumpFunctions)

include hX in
theorem g2fMX_tame : (MM).X.PObj.IsTame :=
  (MPolyfold.isTame_sigma_iff (P := fun i : ULift.{1} (G2cIx Φ) => (Φ i.down.1).P)).2
    fun i => hX i.down.1

include hb in
theorem g2fMX_bump : (MM).X.PObj.AdmitsBumpFunctions :=
  g2f_bump_sigma (P := fun i : ULift.{1} (G2cIx Φ) => (Φ i.down.1).P) fun i => hb i.down.1

include hft in
theorem g2fFF_tame : (MM).B.IsScFredholmSectionTame (FF) := by
  rw [g2fFF_eq]
  exact (isScFredholmSectionTame_sigma_iff (fun i : ULift.{1} (G2cIx Φ) => (D i.down.1).B) _).2
    fun i => hft i.down.1

/-- **The orientation of the model of given orientations over the charts.** -/
def g2fMOr (o : ∀ i q (hs : q ∈ (Φ i).P.smoothSet),
      Orx (g2fS g i) (hft i).toIsScFredholmSection q hs) :
    ∀ x (hx : x ∈ (MM).X.PObj.smoothSet),
      Orx (FF) (g2fFF_tame hH hs k' δ' hft).toIsScFredholmSection x hx :=
  p1zbGlu (fun i : ULift.{1} (G2cIx Φ) => (D i.down.1).B) (fun _ => Classical.arbitrary _)
    (g2fFF_eq hH hs k' δ') (g2fFF_tame hH hs k' δ' hft) (fun i => hft i.down.1) (g2fMX_bump hH hb)
    (fun i => hb i.down.1) fun i => o i.down.1

/-- An orientation of the model read over the chart `i`. -/
def g2fMRs (i : G2cIx Φ) (o : ∀ x (hx : x ∈ (MM).X.PObj.smoothSet),
      Orx (FF) (g2fFF_tame hH hs k' δ' hft).toIsScFredholmSection x hx) :
    ∀ q (hq : q ∈ (Φ i.1).P.smoothSet),
      Orx (g2fS g i.1) (hft i.1).toIsScFredholmSection q hq :=
  p1zbRs (fun i : ULift.{1} (G2cIx Φ) => (D i.down.1).B) (fun _ => Classical.arbitrary _)
    (g2fFF_eq hH hs k' δ') (g2fFF_tame hH hs k' δ' hft) (fun i => hft i.down.1) (g2fMX_bump hH hb)
    (fun i => hb i.down.1) (ULift.up i) o

local notation "OO" => g2fMOr hH hs k' δ' hft hb
local notation "RO" => g2fMRs hH hs k' δ' hft hb

/-- Its readings over the charts are the given orientations. -/
theorem g2fMRs_mOr (o : ∀ i q (hs : q ∈ (Φ i).P.smoothSet),
      Orx (g2fS g i) (hft i).toIsScFredholmSection q hs) (i : G2cIx Φ) : (RO) i ((OO) o) = o i.1 :=
  p1zbRs_glu (fun i : ULift.{1} (G2cIx Φ) => (D i.down.1).B) (fun _ => Classical.arbitrary _)
    (g2fFF_eq hH hs k' δ') (g2fFF_tame hH hs k' δ' hft) (fun i => hft i.down.1) (g2fMX_bump hH hb)
    (fun i => hb i.down.1) (fun i => o i.down.1) (ULift.up i)

/-- An orientation of the model is determined by its readings. -/
theorem g2fMRs_ext {o o' : ∀ x (hx : x ∈ (MM).X.PObj.smoothSet),
      Orx (FF) (g2fFF_tame hH hs k' δ' hft).toIsScFredholmSection x hx}
    (h : ∀ i, (RO) i o = (RO) i o') : o = o' :=
  p1zbRs_ext (fun i : ULift.{1} (G2cIx Φ) => (D i.down.1).B) (fun _ => Classical.arbitrary _)
    (g2fFF_eq hH hs k' δ') (g2fFF_tame hH hs k' δ' hft) (fun i => hft i.down.1) (g2fMX_bump hH hb)
    (fun i => hb i.down.1) fun i => h i.down

include hX in
/-- **It is an orientation** (Definition 6.6.16) when the given ones are. -/
theorem g2fMOr_isSectionOr {o : ∀ i q (hs : q ∈ (Φ i).P.smoothSet),
      Orx (g2fS g i) (hft i).toIsScFredholmSection q hs}
    (ho : ∀ i, P1onIsSectionOr (hft i) (o i)) :
    P1onIsSectionOr (g2fFF_tame hH hs k' δ' hft) ((OO) o) :=
  p1zbGlu_isSectionOr (fun i : ULift.{1} (G2cIx Φ) => (D i.down.1).B)
    (fun _ => Classical.arbitrary _)
    (g2fFF_eq hH hs k' δ') (g2fFF_tame hH hs k' δ' hft) (fun i => hft i.down.1)
    (g2fMX_tame hH hX) (g2fMX_bump hH hb)
    (fun i => hX i.down.1) (fun i => hb i.down.1) fun i => ho i.down.1

/-! ## 5. Invariance -/

include hs in
theorem g2f_eq : G2fEq T g := hs.equiv

/-- The chart `O_i` in the model. -/
abbrev g2fSg (i : G2cIx Φ) : LocalIso (D i.1).B (MM).B univ
    (range (Sigma.mk (β := fun i : ULift.{1} (G2cIx Φ) => (Φ i.down.1).O) (ULift.up i))) :=
  p1zbSg (fun i : ULift.{1} (G2cIx Φ) => (D i.down.1).B)
  (fun _ => Classical.arbitrary _) (ULift.up i)

theorem g2fSg_eqOn (i : G2cIx Φ) : EqOn (g2fS g i.1)
    ((g2fSg hH i).Ψ ∘ (FF) ∘ (g2fSg hH i).ϕ) univ :=
  p1zbSg_eqOn (fun i : ULift.{1} (G2cIx Φ) => (D i.down.1).B) (fun _ => Classical.arbitrary _)
    (g2fFF_eq hH hs k' δ') (ULift.up i)

/-- The orientation of the model at `(i, q)`, read at `q`. -/
theorem g2fMOr_read (o : ∀ i q (hs : q ∈ (Φ i).P.smoothSet),
      Orx (g2fS g i) (hft i).toIsScFredholmSection q hs) (i : G2cIx Φ) (q : (Φ i.1).O)
    (hq : q ∈ (Φ i.1).P.smoothSet)
    (hq' : (⟨ULift.up i, q⟩ : (MM).Obj) ∈ (MM).X.PObj.smoothSet) :
    (g2fSg hH i).orxViaAt (hft i.1).toIsScFredholmSection
      (g2fFF_tame hH hs k' δ' hft).toIsScFredholmSection (g2fSg_eqOn hH hs k' δ' i)
      (hb i.1).hasScPlusSectionsThrough (g2fMX_bump hH hb).hasScPlusSectionsThrough (mem_univ q)
      hq rfl ((OO) o ⟨ULift.up i, q⟩ hq') = o i.1 q hq :=
  congrFun (congrFun (g2fMRs_mOr hH hs k' δ' hft hb o i) q) hq

/-- **The local isomorphism of a morphism `(i, b, j)`** in the charts: near `t(b)` it is the germ
of `L`, for `L` given by transitions `A` through `b⁻¹`. -/
theorem g2f_germAgree (i j : ULift.{1} (G2cIx Φ)) (b : (Φ i.down.1).Trans (Φ j.down.1))
    {V : Set (Φ j.down.1).O} {V' : Set (Φ i.down.1).O}
    {L : LocalIso (D j.down.1).B (D i.down.1).B V V'}
    {A : (Φ j.down.1).O → (Φ j.down.1).Trans (Φ i.down.1)} (hV : b.tgt ∈ V)
    (hAh : A b.tgt = b.inv) (hAc : G2fCov I T L A) :
    GermAgree₄ ((MM).E.morIso (⟨(i, j), b⟩ : (MM).Mor)) (g2fSg hH j.down)
      (g2fSg hH i.down) L b.tgt := by
  have hVo := L.isOpen_U
  have hAt : ContinuousOn (fun q => (A q).tgt) V :=
    L.base.isScSmoothOn.continuousOn.congr hAc.tgt
  obtain ⟨N, hNo, hbN, hNA⟩ := g2f_near hH.base j.down i.down b.inv hVo hV hAc.src hAt hAc.cont hAh
  let φ : (MM).Mor := ⟨(i, j), b⟩
  let N' : Set (MM).Mor := Sigma.mk (j, i) '' N
  have hN' : IsOpen N' := isOpenMap_sigmaMk _ hNo
  have hφ : morInvSec (MM).X φ ((MM).X.tgt φ) = (⟨(j, i), b.inv⟩ : (MM).Mor) := by
    rw [morInvSec, tgtInv_tgt]
    rfl
  have hcI := (isScSmoothOn_morInvSec (X := (MM).X) φ).continuousOn
  have hWo := hcI.isOpen_inter_preimage ((MM).E.morIso φ).isOpen_U hN'
  let j' : (Φ j.down.1).O → (MM).Obj := fun y => ⟨j, y⟩
  have hj' : Continuous j' := by
    have h0 : Continuous (Sigma.mk (β := fun i : ULift.{1} (G2cIx Φ) => (Φ i.down.1).O) j) :=
      continuous_sigmaMk
    exact h0
  have key : ∀ y ∈ V ∩ j' ⁻¹' (((MM).X.sheetAt φ).tgtSet ∩ morInvSec (MM).X φ ⁻¹' N'),
      morInvSec (MM).X φ (j' y) = (⟨(j, i), A y⟩ : (MM).Mor) := by
    rintro y ⟨-, hy1, a, haN, ha⟩
    have h1 : (MM).X.src (morInvSec (MM).X φ (j' y)) = j' y := src_morInvSec φ hy1
    rw [← ha] at h1 ⊢
    have h2 : a.src = y := eq_of_heq (Sigma.mk.inj_iff.1 h1).2
    have h3 := (hNA a haN).2
    rw [h2] at h3
    exact congrArg (Sigma.mk (β := fun p : ULift.{1} (G2cIx Φ) × ULift.{1} (G2cIx Φ) =>
      (Φ p.1.down.1).Trans (Φ p.2.down.1)) (j, i)) h3
  refine ⟨V ∩ j' ⁻¹' (((MM).X.sheetAt φ).tgtSet ∩ morInvSec (MM).X φ ⁻¹' N'),
    hVo.inter (hWo.preimage hj'), ⟨hV, tgt_mem_morIso φ, ?_⟩, fun _ _ => mem_univ _,
    fun _ h => h.1, fun y hy => ?_, fun k hk => ?_⟩
  · change morInvSec (MM).X φ ((MM).X.tgt φ) ∈ N'
    rw [hφ]
    exact ⟨_, hbN, rfl⟩
  · have h1 : ((MM).E.morIso φ).ϕ (j' y) = (MM).X.tgt (morInvSec (MM).X φ (j' y)) :=
      ((MM).X.tgt_inv _).symm
    refine h1.trans ?_
    rw [key y hy]
    exact congrArg (Sigma.mk i) (hAc.tgt y hy.1)
  · have hy := key _ hk
    have hkA : (D j.down.1).p k = (A ((D j.down.1).p k)).src := (hAc.src _ hk.1).symm
    have hw : (MM).P (⟨j, k⟩ : (MM).W) = (MM).X.src (morInvSec (MM).X φ
        ((MM).P (⟨j, k⟩ : (MM).W))) := (src_morInvSec φ hk.2.1).symm
    refine ((MM).E.sectionAct_of_eq _ hw).trans ?_
    refine (g2f_transAct hH _ _ hw j i (A ((D j.down.1).p k)) hy k rfl hkA).trans ?_
    refine congrArg (Sigma.mk i) (g2c_eq_lift hkA ?_ (hAc.fib _ hk.1 k hkA)).symm
    rw [L.covers k hk.1, hAc.tgt _ hk.1]

/-- **The orientation of the model is invariant under all morphisms** (Definition 12.5.4). -/
theorem g2fMOr_inv (hF : (MM).E.IsScFredholmSectionFunctor (FF))
    {o : ∀ i q (hs : q ∈ (Φ i).P.smoothSet),
      Orx (g2fS g i) (hft i).toIsScFredholmSection q hs}
    (hG : G2fGrp (fun i => (hft i).toIsScFredholmSection)
      (fun i => (hb i).hasScPlusSectionsThrough) o)
    (hA : ∀ i j, i ≠ j → G2fAgr I T (fun i => (hft i).toIsScFredholmSection)
        (fun i => (hb i).hasScPlusSectionsThrough) o i j ∨
      G2fAgr I T (fun i => (hft i).toIsScFredholmSection)
        (fun i => (hb i).hasScPlusSectionsThrough) o j i) :
    (MM).E.IsOrInvariant hF (g2fMX_bump hH hb).hasScPlusSectionsThrough ((OO) o) := by
  intro φ x x' hx hx' hsx hsx'
  subst hx hx'
  obtain ⟨⟨i, j⟩, b⟩ := φ
  let b' : (Φ i.down.1).Trans (Φ j.down.1) := b
  have hge : G2fEq T g := hs.equiv
  obtain ⟨V, V', L, A, hV, hAh, hAc, hN⟩ :=
    g2f_germ_all hge hG hA j.down.1 i.down.1 b'.inv
  have hG4 := g2f_germAgree hH i j b' (L := L) (A := A) hV hAh hAc
  have hq : b'.src ∈ (Φ i.down.1).P.smoothSet :=
    ((g2fSg hH i.down).mem_smoothSet_iff (mem_univ _)).2 hsx
  have hq' : b'.tgt ∈ (Φ j.down.1).P.smoothSet :=
    ((g2fSg hH j.down).mem_smoothSet_iff (mem_univ _)).2 hsx'
  have hLb : L.ϕ b'.tgt = b'.src :=
    (hAc.tgt _ hV).symm.trans (congrArg TransitionSet.tgt hAh)
  have hFT := (g2fFF_tame hH hs k' δ' hft).toIsScFredholmSection
  have hsec : (MM).B.HasScPlusSectionsThrough := (g2fMX_bump hH hb).hasScPlusSectionsThrough
  refine (g2f_orMor_eq (MM).E hF hsec _ rfl rfl hsx hsx' _).trans ?_
  refine ((g2fSg hH j.down).orxViaAt (hft j.down.1).toIsScFredholmSection hFT
    (g2fSg_eqOn hH hs k' δ' j.down) (hb j.down.1).hasScPlusSectionsThrough hsec (mem_univ b'.tgt)
    hq' rfl).injective ?_
  refine Eq.trans ?_ (g2fMOr_read hH hs k' δ' hft hb o j.down b'.tgt hq' hsx').symm
  rw [hN (hAc.eqOn hge) b'.tgt hV hq' b'.src hq hLb,
    ← g2fMOr_read hH hs k' δ' hft hb o i.down b'.src hq hsx]
  exact DFunLike.congr_fun (orxViaAt_square
    (L := (MM).E.morIso (⟨(i, j), b⟩ : (MM).Mor)) (L₂ := g2fSg hH j.down)
    (M := g2fSg hH i.down) (M₂ := L) (hft j.down.1).toIsScFredholmSection hFT
    (hft i.down.1).toIsScFredholmSection hFT ((MM).E.eqOn_morIso_of_functor hF _)
    (g2fSg_eqOn hH hs k' δ' j.down) (g2fSg_eqOn hH hs k' δ' i.down) (hAc.eqOn hge)
    (hb j.down.1).hasScPlusSectionsThrough hsec (hb i.down.1).hasScPlusSectionsThrough hsec
    (mem_univ _) hV hq' rfl hLb (mem_tgtSet rfl) (mem_univ _)
    ((MM).E.morIso_ϕ_eq rfl rfl) rfl hG4) ((OO) o _ hsx)

/-! ## 6. The orientation of `∂̄_J` -/

/-- The representative of `∂̄_J` on the model functor. -/
abbrev g2fRepM (hcr : G2cCRProps (g2cBdlF hH) (g2c_339 hH) (g2cRepOf hH hs k' δ')
      (g2cRepOf_dbarInDom hH hs k' δ') (g2cBdlC hH)) :=
  g2cRep (g2cS_isZhou hH.base) (g2cS_isEffective hH.base) (g2cBdlF hH) (g2c_339 hH)
    (g2cRepOf hH hs k' δ') (g2cRepOf_dbarInDom hH hs k' δ') (g2cBdlC hH) hcr

/-- **The orientation of `∂̄_J`** (Definition 16.6.5) from orientations over the charts which are
invariant under the groups and agree along the transitions.  The topology of `O_F` is the one of
Theorem 6.6.17, and sc⁺-sections through every point exist by the bump functions. -/
def g2fOrRep (hcr : G2cCRProps (g2cBdlF hH) (g2c_339 hH) (g2cRepOf hH hs k' δ')
      (g2cRepOf_dbarInDom hH hs k' δ') (g2cBdlC hH))
    (o : ∀ i q (hs : q ∈ (Φ i).P.smoothSet), Orx (g2fS g i) (hft i).toIsScFredholmSection q hs)
    (ho : ∀ i, P1onIsSectionOr (hft i) (o i))
    (hG : G2fGrp (fun i => (hft i).toIsScFredholmSection)
      (fun i => (hb i).hasScPlusSectionsThrough) o)
    (hA : ∀ i j, i ≠ j → G2fAgr I T (fun i => (hft i).toIsScFredholmSection)
        (fun i => (hb i).hasScPlusSectionsThrough) o i j ∨
      G2fAgr I T (fun i => (hft i).toIsScFredholmSection)
        (fun i => (hb i).hasScPlusSectionsThrough) o j i) :
    OrientationRep (g2cSecOf hH hs k' δ' hcr) :=
  orientationRepOfSectionOrientation (g2fRepM hH hs k' δ' hcr) rfl (g2cDbar_mem_fredholm hcr)
    (g2fMX_tame hH hX) (g2fMX_bump hH hb) (g2fFF_tame hH hs k' δ' hft) ((OO) o)
    (g2fMOr_isSectionOr hH hs k' δ' hft hX hb ho)
    (g2fMOr_inv hH hs k' δ' hft hb (g2cDbar_mem_fredholm hcr) hG hA)

variable {hcr : G2cCRProps (g2cBdlF hH) (g2c_339 hH) (g2cRepOf hH hs k' δ')
      (g2cRepOf_dbarInDom hH hs k' δ') (g2cBdlC hH)}
  {o : ∀ i q (hs : q ∈ (Φ i).P.smoothSet), Orx (g2fS g i) (hft i).toIsScFredholmSection q hs}
  (ho : ∀ i, P1onIsSectionOr (hft i) (o i))
  (hG : G2fGrp (fun i => (hft i).toIsScFredholmSection)
    (fun i => (hb i).hasScPlusSectionsThrough) o)
  (hA : ∀ i j, i ≠ j → G2fAgr I T (fun i => (hft i).toIsScFredholmSection)
      (fun i => (hb i).hasScPlusSectionsThrough) o i j ∨
    G2fAgr I T (fun i => (hft i).toIsScFredholmSection)
      (fun i => (hb i).hasScPlusSectionsThrough) o j i)

/-- Its representative is the model functor: the hypothesis `ho` of `g2cCR_theorem_1_12`. -/
theorem g2fOrRep_a : (g2fOrRep hH hs k' δ' hft hX hb hcr o ho hG hA).a =
    g2fRepM hH hs k' δ' hcr := rfl

/-- Its readings over the charts are the given orientations. -/
theorem g2fOrRep_read (i : G2cIx Φ) :
    (RO) i (g2fOrRep hH hs k' δ' hft hX hb hcr o ho hG hA).o = o i.1 :=
  g2fMRs_mOr hH hs k' δ' hft hb o i

/-- **The index of `∂̄_J` for this orientation** is the filling index of the charts. -/
theorem g2fOrRep_index {d : ℕ} (hfi : ∀ i, ∀ x ∈ (Φ i).P.smoothSet,
      Index46FFillerIndex (D i).B (g2fS g i) x d) :
    G2cIndex (g2fOrRep hH hs k' δ' hft hX hb hcr o ho hG hA) d :=
  g2c_index_4_6 hH hs k' δ' hcr hfi _ rfl

end Fam

end GWMemoir
