import GWMemoir.P1Hq6

/-!
# The models over cocycles of bundle charts with forms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.

* `p1hqMB`: the bundle charts of a cocycle as bundle charts with forms;
* **`p1hq_ch_mb`**: the model of the bundle of a cocycle is a model over these charts (`P1hqCh`);
* **`p1hq_ch_fam`**, **`p1hq_ch_small`**: the case of the bundle `W → Z` of a family of charts, and
  of a small family;
* `p1hq_iso_mb`, `p1hq_iso_fam`: the isotropy groups of the model of `W → Z` are trivial;
* `p1hqT_rd_nat`: the orientation of a small family is the natural one over the charts.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint
open Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass

noncomputable section

namespace GWMemoir

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

/-! ## 1. The model of a cocycle -/

section Generic

variable {δ : ℝ}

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
  (Lb : StableMapLabel omS2 3 3 δ C)
  (g : ∀ i x, (D i).rep.L x)
  (hg : ∀ i j x y, MBRel Ψ i x j y → T.T i j x y (g i x) = g j y)
  (hz0 : ∀ i x, (Lb.obj ((Ψ i).obj x)).dbar jStd = 0 → g i x = 0)
  (hz1 : ∀ i x, g i x = 0 → IsContForm (Lb.obj ((Ψ i).obj x)).u
    ((Lb.obj ((Ψ i).obj x)).dbar jStd) → (Lb.obj ((Ψ i).obj x)).dbar jStd = 0) (k' : ℕ) (δ' : ℝ)

local notation "SG" => gwPolyfoldConstruction h310 H hCS hPF h322 h16
local notation "FB" => mbFb hcov T hG (SG) hmemS hB
local notation "H339" => mb_proposition_3_39 hcov T hG (SG) hmemS hB
local notation "CB" => mbCover hcov T hG (SG) hmemS hB

variable (hTF : ∀ (α : C.Obj), ∀ Ψ ∈ U.F α, ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y)
  (hLF : ∀ (α : C.Obj), ∀ Ψ ∈ U.F α, IsLocallyFaithful Ψ)
  (hb : (p1zbMX hcov T hG hmemS hB).X.PObj.AdmitsBumpFunctions)
  (hf : (p1zbMX hcov T hG hmemS hB).B.IsScFredholmSectionTame
    (p1zbFF hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ'))
  (hfi : ∀ i, (D i).B.IsScFredholmSectionTame fun z => (D i).lift z (g i z))
  (hbi : ∀ i, (Ψ i).P.AdmitsBumpFunctions) (pt : ∀ i, (Ψ i).O)
  (R : ∀ i k, Form E2 (Lb.obj ((Ψ i).obj ((D i).p k))).dom → Prop)

local notation "MM" => p1zbMX hcov T hG hmemS hB
local notation "FF" => p1zbFF hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ'

/-- **The bundle charts of a cocycle as bundle charts with forms.** -/
abbrev p1hqMB (Lb : StableMapLabel omS2 3 3 δ C)
    (R : ∀ i k, Form E2 (Lb.obj ((Ψ i).obj ((D i).p k))).dom → Prop) (i : ι) : P1zbB δ where
  O := (Ψ i).O
  P := (Ψ i).P
  ob := fun x => Lb.obj ((Ψ i).obj x)
  K := (D i).K
  p := (D i).p
  B := (D i).B
  Rep := R i

set_option maxHeartbeats 2000000 in -- the model of the cocycle
/-- **The model of the bundle of a cocycle is a model over bundle charts with forms.** -/
theorem p1hq_ch_mb
    (hrel : ∀ i x j y, MBRel Ψ i x j y ↔
      Nonempty ((Lb.obj ((Ψ i).obj x)).Iso (Lb.obj ((Ψ j).obj y))))
    (hz : ∀ i x, g i x = 0 → (Lb.obj ((Ψ i).obj x)).dbar jStd = 0)
    (o : ∀ x (hs : x ∈ (MM).X.PObj.smoothSet), Orx (FF) hf.toIsScFredholmSection x hs) :
    P1hqChFor (gwStructure hTF hLF (FB) (H339) (CB)) (p1EvF hTF hLF (FB) (H339) Lb (CB))
      (FF) o (p1hqMB (D := D) Lb R) hfi hbi
      (fun i => p1zbMRs hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ' hb hf hfi hbi pt i o)
      (fun i z => ⟨ULift.up i, z⟩) := by
  intro hfF hsec oo hoo
  have hoo' := eq_of_heq hoo
  subst hoo'
  exact {
  surj := fun x => ⟨x.1.down, x.2, rfl⟩
  rel := fun i z j w => by
    refine Iff.trans ?_ (hrel i z j w)
    exact ((gwStructure hTF hLF (FB) (H339) (CB)).γ.injective.eq_iff).symm
  ev := fun _ _ => rfl
  zero := fun i z => (mb_dbarFunctor_eq_zero_iff hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ'
    ⟨ULift.up i, z⟩).trans ⟨hz i z, hz0 i z⟩
  chart := fun i => by
    have e := p1zbFF_eq hcov T hG hmemS hB Lb g hg hz0 hz1 k' δ'
    exact ⟨_, p1zbSg (fun i : ULift.{1} ι => (D i.down).B) (fun i => pt i.down) (ULift.up i),
      p1zbSg_eqOn (fun i : ULift.{1} ι => (D i.down).B) (fun i => pt i.down) e (ULift.up i),
      p1zbSg_eqOn' (fun i : ULift.{1} ι => (D i.down).B) (fun i => pt i.down) e (ULift.up i),
      fun _ => rfl, fun _ _ => rfl⟩ }

set_option maxHeartbeats 1000000 in -- the model of the cocycle
/-- **The isotropy groups of the model are trivial** if the elements of the transition sets are
determined by their sources. -/
theorem p1hq_iso_mb
    (htr : ∀ (i j : (CB).ι) (a b : (SG).Tr ((ofProposition_3_39 (FB) (H339)).modelBase (CB).Ψ i)
      ((ofProposition_3_39 (FB) (H339)).modelBase (CB).Ψ j)), a.src = b.src → a = b)
    (y : (gwStructure hTF hLF (FB) (H339) (CB)).A.Obj) :
    Nat.card ((gwStructure hTF hLF (FB) (H339) (CB)).A.X.Isotropy y) = 1 := by
  have key : ∀ (σ : (gwStructure hTF hLF (FB) (H339) (CB)).A.Mor)
      (_ : ((gwStructure hTF hLF (FB) (H339) (CB)).A.X.src σ).1 =
        ((gwStructure hTF hLF (FB) (H339) (CB)).A.X.tgt σ).1),
      σ = (gwStructure hTF hLF (FB) (H339) (CB)).A.X.unit
        ((gwStructure hTF hLF (FB) (H339) (CB)).A.X.src σ) := by
    intro σ h
    obtain ⟨⟨i, j⟩, a⟩ := σ
    change i = j at h
    subst h
    exact congrArg (Sigma.mk (i, i)) (htr i i a (GroupoidStr.TransitionSet.unit a.src) rfl)
  have : Subsingleton ((gwStructure hTF hLF (FB) (H339) (CB)).A.X.Isotropy y) :=
    ⟨fun g h => GroupoidStr.Isotropy.ext (by
      have hg := key g.val (by rw [g.src_val, g.tgt_val])
      have hh := key h.val (by rw [h.src_val, h.tgt_val])
      rw [hg, hh, g.src_val, h.src_val])⟩
  have : Nonempty ((gwStructure hTF hLF (FB) (H339) (CB)).A.X.Isotropy y) := ⟨1⟩
  exact Nat.card_unique

end Generic

/-! ## 2. The bundle over a family of charts -/

section Fam

variable {d : ℝ} {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {hfin : ∀ i, ∀ α ∈ Ob i, ∀ β ∈ Ob i, Finite (StableMap.Iso α β)}
  {Ψ : ∀ i, (gwSub (Ob i) (hfin i)).Uniformizer}
  (hcov : ∀ α : (t4gCat Ob haut).Obj, ∃ i x, (t4gPsi Ob haut hfin Ψ i).obj x = α)
  (hG : ∀ i, Subsingleton (Ψ i).G) (hne : ∀ i, Nonempty (Ψ i).O)
  (hB : (t4gUC Ob haut hfin Ψ).HasClassUniformizers)
  (H : Theorem_3_13 (t4gUC Ob haut hfin Ψ) (t4gCS Ob haut hfin Ψ))
  (hPF : PointFinite (t4gUC Ob haut hfin Ψ))
  (h322 : Theorem_3_22 (t4gUC Ob haut hfin Ψ) (gwTransitionData H t4g_csClosed hPF))
  (h16 : Theorem_1_6_sc (t4gUC Ob haut hfin Ψ) (gwTransitionData H t4g_csClosed hPF) hB)
  {A : ∀ i, P1hmBd (t4gPsi Ob haut hfin Ψ i)} {n : ℕ}
  (hA : ∀ i, (A i).Ok n) (hAL : ∀ i j, P1zbLoc (A i).toB (A j).toB) (k' : ℕ) (δ' : ℝ)

local notation "LU" => p1hmLU hne hB H hPF h322 h16
local notation "GG" => P1hmGl hne hB H hPF h322 h16 hA hAL
local notation "SP" => p1hmGl_spec hne hB H hPF h322 h16 hA hAL
local notation "HC" => p1hmLU_hcov hcov hne hB H hPF h322 h16
local notation "HH" => p1hmLU_hG hG hne hB H hPF h322 h16
local notation "HS" => p1hmLU_mem hne hB H hPF h322 h16
local notation "LB" => subLabel (⋃ i, Ob i) (t4gOb_finite Ob haut)

/-- The structure of the bundle `W → Z`. -/
abbrev p1hqFS := gwStructure (t4g_tangentFaithful hG) (t4g_locallyFaithful hG)
  (p1hmFb hcov hG hne hB H hPF h322 h16 hA hAL) (p1hm_3_39 hcov hG hne hB H hPF h322 h16 hA hAL)
  (p1hmCover hcov hG hne hB H hPF h322 h16 hA hAL)

/-- The evaluation maps on the objects of the model. -/
abbrev p1hqFE := p1EvF (t4g_tangentFaithful hG) (t4g_locallyFaithful hG)
  (p1hmFb hcov hG hne hB H hPF h322 h16 hA hAL) (p1hm_3_39 hcov hG hne hB H hPF h322 h16 hA hAL)
  (LB) (p1hmCover hcov hG hne hB H hPF h322 h16 hA hAL)

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **The model of `W → Z` is a model over the bundle charts with forms**, if `g_i(x) = 0` only at
the maps with `∂̄_J u = 0`. -/
theorem p1hq_ch_fam (hz : ∀ i x, (A i).g x = 0 → ((A i).toB.ob x).dbar jStd = 0)
    (o : P1hpFOr hcov hG hne hB H hPF h322 h16 hA hAL k' δ') :
    P1hqChFor (p1hqFS hcov hG hne hB H hPF h322 h16 hA hAL)
      (p1hqFE hcov hG hne hB H hPF h322 h16 hA hAL)
      (p1hpFF hcov hG hne hB H hPF h322 h16 hA hAL k' δ') o (fun i => (A i).toB)
      (fun i => (hA i).fr) (fun i => (hA i).bump)
      (fun i => p1hpF_rd hcov hG hne hB H hPF h322 h16 hA hAL k' δ' i o)
      (fun i z => ⟨ULift.up i, z⟩) :=
  p1hq_ch_mb (HC) (GG) (HH) (HS) (SP).1 (LB) (fun i => (A i).g) (SP).2 (fun i => (hA i).hz0)
    (fun i => (hA i).hz1) k' δ' (t4g_tangentFaithful hG) (t4g_locallyFaithful hG)
    (p1hpF_bump hcov hG hne hB H hPF h322 h16 hA hAL)
    (p1hpF_fredholm hcov hG hne hB H hPF h322 h16 hA hAL k' δ') (fun i => (hA i).fr)
    (fun i => (hA i).bump) (fun i => (hne i).some) (fun i => (A i).Rep)
    (p1hmLU_rel hne hB H hPF h322 h16) hz o

local notation "FS" => p1hqFS hcov hG hne hB H hPF h322 h16 hA hAL

/-- An element of a transition set of the model is determined by its source: the charts have
trivial groups. -/
theorem p1hq_trans_eq {i j : (p1hmCover hcov hG hne hB H hPF h322 h16 hA hAL).ι}
    (a b : (gwPolyfoldConstruction hB H t4g_csClosed hPF h322 h16).Tr
      ((ofProposition_3_39 (p1hmFb hcov hG hne hB H hPF h322 h16 hA hAL)
        (p1hm_3_39 hcov hG hne hB H hPF h322 h16 hA hAL)).modelBase
          (p1hmCover hcov hG hne hB H hPF h322 h16 hA hAL).Ψ i)
      ((ofProposition_3_39 (p1hmFb hcov hG hne hB H hPF h322 h16 hA hAL)
        (p1hm_3_39 hcov hG hne hB H hPF h322 h16 hA hAL)).modelBase
          (p1hmCover hcov hG hne hB H hPF h322 h16 hA hAL).Ψ j)) (h : a.src = b.src) : a = b := by
  have : Subsingleton (t4gPsi Ob haut hfin Ψ j.down).G := hG _
  exact t4g_trans_eq_of_src (Φ := t4gPsi Ob haut hfin Ψ i.down)
    (Φ' := t4gPsi Ob haut hfin Ψ j.down) h

/-- **The isotropy groups of the model are trivial.** -/
theorem p1hq_iso_fam (y : (FS).A.Obj) : Nat.card ((FS).A.X.Isotropy y) = 1 :=
  p1hq_iso_mb (HC) (GG) (HH) (HS) (SP).1 (t4g_tangentFaithful hG) (t4g_locallyFaithful hG)
    (fun _ _ a b h => p1hq_trans_eq hcov hG hne hB H hPF h322 h16 hA hAL a b h) y

end Fam

/-! ## 3. The bundle over a small family -/

section Small

variable {X : P1zbFam} {HX : P1zbIn X} (τ : P1zbTr X HX)

/-- **The orientation of a small family is the natural one over the charts.** -/
theorem p1hqT_rd_nat {σ : P1zbSz} {ρ : P1zfRho} (S : P1zbSys σ ρ) (hX : P1zbAdm σ X) (i)
    {o : τ.Or} (ho : τ.Nat o) :
    P1hpNat (A := p1zbW X HX i) (p1zbCh_fr X HX i) (τ.rd i o) := by
  refine ⟨τ.rd_isSectionOr i ho, fun x hx hs => ?_⟩
  rw [p1hp_glue_eq S hX HX i] at hx
  have h := τ.rd_cx i ho hs hx
  rw [show p1zbCJ (p1gbAllB (p1zbNd X HX)) (p1zbJN X HX) i = p1hpJ (p1zbW X HX i) from
    funext fun x => (p1hpJ_eq (p1zbW_good HX i) (p1hpW_isJ X HX i x)).symm] at h
  exact h

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **The model of a small family is a model over the bundle charts with forms.** -/
theorem p1hq_ch_small {o : τ.Or} (w : τ.dat.Wit o)
    (hz : ∀ i x, p1gbAllG (p1zbNd X HX) i x = 0 → ((p1zbW X HX i).ob x).dbar jStd = 0) :
    P1hqChFor (p1hqStr τ.dat) (p1hqEvF τ.dat) (p1hqFun τ.dat) (τ.dat.rep o w).o (p1zbW X HX)
      (p1zbCh_fr X HX) (p1zbCh_bump X HX) (fun i => τ.rd i o) (fun i z => ⟨ULift.up i, z⟩) :=
  p1hq_ch_mb (p1gb_hcov X.F HX.choose HX.choose_spec) τ.T
    (p1gb_hG X.F HX.choose HX.choose_spec) (p1gb_memS X.F HX.choose HX.choose_spec) τ.spec.1
    (p1gbLabel X.F) (p1gbAllG (p1zbNd X HX)) τ.spec.2 (p1gbAll_chartCR (p1zbNd X HX)).hz0
    (p1gbAll_chartCR (p1zbNd X HX)).hz1 2 X.F.d (p1g2TF X.F) (p1g2LF X.F)
    (p1ordT.p1ori_bump X.F HX.choose HX.choose_spec (p1zbNd X HX) τ.T τ.spec)
    (p1ordT.p1ori_fredholmTame X.F HX.choose HX.choose_spec (p1zbNd X HX) τ.T τ.spec 2 X.F.d)
    (p1zbCh_fr X HX) (p1zbCh_bump X HX) (p1gbPt X.F) (fun i => (p1zbW X HX i).Rep)
    (fun _ x _ y => p1bt_rel_iff x y) hz o

/-- For a small family with the inputs of Theorem 1.12 the zeros on the charts are solutions. -/
theorem p1hq_small_sol {o : τ.Or} {w : τ.dat.Wit o} (h : P1hqGood τ.dat o w) (i)
    (x : (p1zbW X HX i).O) (hx : p1gbAllG (p1zbNd X HX) i x = 0) :
    P1soSol ((p1zbW X HX i).ob x) :=
  h.sol ⟨ULift.up i, x⟩ ((mb_dbarFunctor_eq_zero_iff (p1gb_hcov X.F HX.choose HX.choose_spec) τ.T
    (p1gb_hG X.F HX.choose HX.choose_spec) (p1gb_memS X.F HX.choose HX.choose_spec) τ.spec.1
    (p1gbLabel X.F) (p1gbAllG (p1zbNd X HX)) τ.spec.2 (p1gbAll_chartCR (p1zbNd X HX)).hz0
    (p1gbAll_chartCR (p1zbNd X HX)).hz1 2 X.F.d ⟨ULift.up i, x⟩).2 hx)

end Small

end GWMemoir
