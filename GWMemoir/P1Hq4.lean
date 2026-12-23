import GWMemoir.P1Hq3
import GWMemoir.P1Na2

/-!
# The family of solutions in the models

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
`Z̄_{0,3}(ℙ¹, [ℙ¹])`; read through the 2021 book, Theorem 15.4.1 and Definition 15.4.2
(pp. 701–702).

* `p1hq_exists_sheet`: near every solution the solution set is a smooth submanifold with the tangent
  spaces of the sheets of a kernel branching;
* **`p1hq_small`**: the family of solutions of the smooth chart satisfies `P1hqSmall`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization Polyfold.EpGroupoid Polyfold.StrongRetr GWMemoir.Neck

noncomputable section

namespace GWMemoir

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

/-! ## 1. The sheet through a solution -/

section Sheet

variable {k : ℕ} {δ : ℝ} {k' : ℕ} {δ' : ℝ}
variable {C : GroupoidalCategory.{1}} {U : C.UniformizerConstruction} {CS : CSPred U}
  {h310 : U.HasClassUniformizers} {H : Theorem_3_13 U CS} {hCS : CSClosed U CS}
  {hPF : PointFinite U}
  {h322 : Theorem_3_22 U (gwTransitionData H hCS hPF)}
  {h16 : Theorem_1_6_sc U (gwTransitionData H hCS hPF) h310}
  {hTF : ∀ (α : C.Obj), ∀ Ψ ∈ U.F α, ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y}
  {hLF : ∀ (α : C.Obj), ∀ Ψ ∈ U.F α, IsLocallyFaithful Ψ}
  {V : (gwGCT h310 H hCS hPF h322 h16).VectorBundle}
  {Fb : V.StrongBundleUniformizerConstruction (gwPolyfoldConstruction h310 H hCS hPF h322 h16)}
  {h339 : Proposition_3_39 Fb} {L : StableMapLabel omS2 3 k δ C}
  {ιV : FibreRepresentation omS2 3 k δ L V.toBanachFunctor jStd k' δ'} {hd : DbarInDom ιV}
  {c : (ofProposition_3_39 Fb h339).BundleCoveringFamily}

set_option maxHeartbeats 1000000 in -- the model of the orientation
/-- **The sheet through a solution** (2021 Theorem 15.4.1 for `Λ₀`): for a transversal oriented
section of index `6` with a control pair, every solution `x` has, inside every neighbourhood, an
open neighbourhood `U` in which the solution set is a smooth submanifold with the tangent spaces of
the sheets of a kernel branching at `x`. -/
theorem p1hq_exists_sheet (h : CRProps Fb h339 ιV hd c)
    (hbump : (gwBundle hTF hLF Fb h339 c).polyfold.AdmitsBumpFunctions)
    (hbd : (gwBundle hTF hLF Fb h339 c).polyfold.boundary = ∅)
    (o : OrientationRep (dbarSection hTF hLF Fb h339 ιV hd c h))
    (ho : o.a = sectionRepOfFunctor (gwStructure hTF hLF Fb h339 c) rfl _
      (dbarFunctor_mem_fredholm h).1)
    (hidx : Index_4_6 o 6)
    (htr : IsTransversal (A := (gwStructure hTF hLF Fb h339 c).A) (dbarFunctor Fb h339 ιV hd c)
      (zeroMultisection (gwStructure hTF hLF Fb h339 c).A))
    (hcc : ∃ n V, (dbarSection hTF hLF Fb h339 ιV hd c h).1.ControlsCompactness n V)
    {x : (gwStructure hTF hLF Fb h339 c).A.Obj} (hx : x ∈ p1Zeros hTF hLF Fb h339 L ιV hd c)
    {W : Set (gwStructure hTF hLF Fb h339 c).A.Obj} (hW : IsOpen W) (hxW : x ∈ W) :
    ∃ (K : KernelBranching (gwStructure hTF hLF Fb h339 c).A (dbarFunctor Fb h339 ιV hd c)
        (zeroMultisection (gwStructure hTF hLF Fb h339 c).A) x)
      (O : Set (gwStructure hTF hLF Fb h339 c).A.Obj), IsOpen O ∧ x ∈ O ∧ O ⊆ W ∧ O ⊆ K.U ∧
      (gwStructure hTF hLF Fb h339 c).A.X.PObj.IsSmoothSubmanifold
        (p1Zeros hTF hLF Fb h339 L ιV hd c ∩ O) ∧
      ∀ y ∈ p1Zeros hTF hLF Fb h339 L ιV hd c ∩ O, ∃ j, y ∈ K.M j ∧
        (gwStructure hTF hLF Fb h339 c).A.X.PObj.submanifoldTangent
          (p1Zeros hTF hLF Fb h339 L ιV hd c ∩ O) y =
        (gwStructure hTF hLF Fb h339 c).A.X.PObj.submanifoldTangent (K.M j) y := by
  obtain ⟨n, V', hcc⟩ := hcc
  cases o with
  | mk a ha' hF hsec t hot oo hoo =>
  dsimp only at ho
  subst ho
  set o : OrientationRep (dbarSection hTF hLF Fb h339 ιV hd c h) :=
    ⟨_, ha', hF, hsec, t, hot, oo, hoo⟩ with hodef
  have HI : CanonicalInput_all o (5 + 1) :=
    ⟨(memoir_theorem_1_11 hTF hLF Fb h339 ιV hd c h).1, hidx⟩
  have hsupp := (Set.ext_iff.1
    (supp_trivialPerturbation hbump hbd hcc.1 hcc.2.1 hcc o HI htr) x).2 hx
  obtain ⟨K, hc, hn, hR⟩ :=
    (trivialPerturbation_isCanonical hbump hbd hcc.1 hcc.2.1 hcc o HI htr).2 x hsupp
  obtain ⟨C, -, -, hCW, hCU, hM, hσ, -, htan⟩ := t4zl_exists_structure rfl hF.2 hsec oo K hc hn hR
    ((gwStructure hTF hLF Fb h339 c).A.baseEP.epFormsInftyEval (5 + 1))
    (t4zl_theta_indicator hF.1.1.1) hx hW hxW
  let _ := C.fintype
  have hi : Nonempty C.ι := by
    by_contra hne
    have hemp : IsEmpty C.ι := not_nonempty_iff.1 hne
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hσ
    exact zero_ne_one hσ
  obtain ⟨i⟩ := hi
  have hs := (C.isSubmanifoldOfDim i).1
  rw [hM i] at hs
  exact ⟨K, C.U, C.isOpen_U, C.mem_U, hCW, hCU, hs, htan⟩

end Sheet

/-! ## 2. The family of the smooth chart -/

/-- `P1hqSmall` for the orientation `w`, given as a family `o_x ∈ Or_x`. -/
def P1hqSmallFor {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As)
    (GS : GlueData As) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {rs : ℝ}
    (hrs : 0 < rs) (hrR : rs ≤ p1SmRad hAs δs h0s hmonos) (ds : ℝ) (hδs : 0 < δs 0)
    (hrS : rs ≤ s2RegRad As) {Y Z : Type 1} [TopologicalSpace Y] [TopologicalSpace Z] {pr : Y → Z}
    (S : StrongPolyfoldBundleStructure pr)
    {f : S.toPolyfoldStructure.X.Obj → ULift.{1} (Fin 3 → S2)}
    (hf : S.toPolyfoldStructure.X.X.PObj.IsScSmoothMap (powMPolyfold E2 S2 3) f)
    (fS : S.A.Obj → S.A.W) {T : Type 1} (w : T) (obj : (Fin 3 → E2) → S.A.Obj) : Prop :=
  ∀ (hfF : S.A.B.IsScFredholmSection fS) (hsec : S.A.B.HasScPlusSectionsThrough)
    (o : ∀ y (hy : y ∈ S.A.X.PObj.smoothSet), Orx fS hfF y hy), HEq o w →
    P1hqSmall hAs GS δs h0s hmonos hrs hrR ds hδs hrS S hf hfF hsec o obj

section Gen

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)

local notation "C0" => p1gbAll_chartCR N
local notation "FB" => p1gbFb D In h322 hT
local notation "H39" => p1gb_proposition_3_39 D In h322 hT
local notation "IV" => p1gbFibRep D In h322 hT (C0) k' δ'
local notation "HD" => p1gbFibRep_dbarInDom D In h322 hT (C0) k' δ'
local notation "CV" => p1gbCover D In h322 hT
local notation "CR" => p1gb_crProps D In h322 hT (C0) k' δ'
local notation "SS" => p1inpS hT
local notation "FF" => dbarFunctor (FB) (H39) (IV) (HD) (CV)
local notation "EV" => p1inp_evaluation D In h322
local notation "hEV" => p1EvF_isScSmoothMap (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (CV) (EV)

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **The family of solutions of the smooth chart satisfies `P1hqSmall`**, for every orientation
with the conditions of `P1OriModel`. -/
theorem p1hq_small (hnf : P1InpNF D In h322 N hT k' δ') (htg : P1OrieTrGP D In h322 N hT k' δ')
    (o : P1Ori7Or D In h322 N hT k' δ') (h : P1zbWit D In h322 N hT k' δ' o)
    (hbump : (gwBundle (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).polyfold.AdmitsBumpFunctions)
    (hbd : (gwBundle (p1g2TF D) (p1g2LF D) (FB) (H39) (CV)).polyfold.boundary = ∅)
    (hidx : Index_4_6 (p1zbRep D In h322 N hT k' δ' o h) 6)
    (hcc : ∃ n V, (dbarSection (p1g2TF D) (p1g2LF D) (FB) (H39) (IV) (HD) (CV)
      (CR)).1.ControlsCompactness n V) :
    P1hqSmallFor D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d D.hδs D.rSm_le_reg (SS)
      (hEV) (FF) (p1zbRep D In h322 N hT k' δ' o h).o (p1inpObj D In h322 N hT) :=
  fun hfF hsec oo hoo => {
  zero := p1inp_obj_mem_zeros D In h322 N hT k' δ'
  ev _ hy := p1inp_obj_ev D In h322 N hT hy
  cont := p1inr_obj_continuousOn D In h322 N hT
  cover := p1inp_solCover D In h322 N hT k' δ' hnf
  graph := by
    intro y₀ hy₀ ε hε O hO hyO
    obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 p1inr_isOpen_inj y₀ hy₀
    have hr : 0 < min ε r₀ := lt_min hε hr₀
    have hinj : ∀ p ∈ ball y₀ (min ε r₀), Injective p := fun p hp =>
      hball (ball_subset_ball (min_le_right _ _) hp)
    obtain ⟨K, W, hW, hyW, hWO, hWK, hsm, htan⟩ := p1hq_exists_sheet (L := p1gbLabel D) (CR) hbump
      hbd _ (p1na_rep_a D In h322 N hT k' δ' o h) hidx htg.1 hcc
      (p1inp_obj_mem_zeros D In h322 N hT k' δ' y₀)
      (hO.inter (p1inpW_isOpen D In h322 N hT y₀ (min ε r₀)))
      ⟨hyO, p1inp_obj_mem_W D In h322 N hT hy₀ hr⟩
    obtain ⟨c, hc1, hc2⟩ := p1inr_smChartAt D In h322 N hT k' δ' hinj K W hW hyW
      (hWO.trans inter_subset_right) hWK htan
    exact ⟨_, hr, min_le_left _ _, W, hW, hyW, hWO.trans inter_subset_left,
      fun y hy => p1inp_zeros_W D In h322 N hT k' δ' y₀ _ y ⟨hy.1, (hWO hy.2).2⟩, hsm, c,
      fun p hp hpW => hc1 p hp hpW.2, fun p hp hpW => hc2 p hp hpW.2⟩
  carried := p1na_carried D In h322 N hT k' δ' o h hfF hsec oo hoo }

end Gen

set_option maxHeartbeats 0 in -- the variants of the chain are checked in one command
p1ord_translate GWMemoir.p1hq_small

end GWMemoir
