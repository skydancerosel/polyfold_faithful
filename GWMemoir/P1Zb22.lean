import GWMemoir.P1Zb21

/-!
# The natural orientation as an orientation of the section `∂̄_J`, and the other orientations

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(p. 101); read through the 2021 book, Definitions 12.5.4 and 16.6.5.

* `p1zbRep o`: the orientation (Definition 16.6.5) of the section `∂̄_J` given by a family `o` with
  the conditions of `P1OriModel`; `p1oriRep` is of this form (`p1oriRep_eq`);
* `p1zb_agree`: two invariant orientations over an ep-groupoid which agree over an open set `S`
  agree over an open and closed set which contains `S` and is saturated;
* **`p1zbWit_agree`**: two families with the conditions of `P1OriModel` agree over an open and
  closed saturated set of objects which contains the smooth chart; its image in `|Z|` is open and
  closed and contains the classes of all maps of the smooth chart and their limits.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint
open Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass

noncomputable section

namespace GWMemoir

universe u

section Ep

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {W : Type u} [TopologicalSpace W] [T2Space W] [ParacompactSpace W] {P : W → Obj}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle X.PObj P}
  [ParacompactSpace (pullbackSpace P X.src)] {E : EpStrongBundle X B} {f : Obj → W}

/-- **Two invariant orientations which agree over an open set `S` agree over an open and closed
saturated set which contains `S`.** -/
theorem p1zb_agree (hF : E.IsScFredholmSectionFunctor f) (hsec : B.HasScPlusSectionsThrough)
    (L : LocalTransport X.PObj fun x hs => Orx f hF.2 x hs)
    {o o' : ∀ x (hs : x ∈ X.PObj.smoothSet), Orx f hF.2 x hs} (ho : IsContOrOn L univ o)
    (ho' : IsContOrOn L univ o') (hi : E.IsOrInvariant hF hsec o)
    (hi' : E.IsOrInvariant hF hsec o') {S : Set Obj} (hS : IsOpen S)
    (h : ∀ x ∈ S, ∀ hs, o x hs = o' x hs) :
    ∃ A : Set Obj, IsClopen A ∧ S ⊆ A ∧ (∀ φ : Mor, X.src φ ∈ A → X.tgt φ ∈ A) ∧
      ∀ x ∈ A, ∀ hs, o x hs = o' x hs := by
  have hAo : IsOpen {x | ∀ᶠ y in 𝓝 x, ∀ hs, o y hs = o' y hs} := isOpen_setOfPred_eventually_nhds
  refine ⟨{x | ∀ᶠ y in 𝓝 x, ∀ hs, o y hs = o' y hs}, ⟨⟨?_⟩, hAo⟩, ?_, ?_, ?_⟩
  · refine isOpen_iff_forall_mem_open.2 fun x hx => ?_
    obtain ⟨C, hCo, hxC, -, hCc⟩ := (p1ohThin_univ X.PObj).conn x univ isOpen_univ (mem_univ x)
    rw [inter_univ] at hCc
    refine ⟨C, fun y hy hyA => hx ?_, hCo, hxC⟩
    obtain ⟨V, hV, hVo, hyV⟩ := eventually_nhds_iff.1 hyA
    obtain ⟨z, hz⟩ := p1oh_exists_smooth (PX := X.PObj) (hCo.inter hVo) ⟨y, hy, hyV⟩
    exact eventually_nhds_iff.2 ⟨C, fun w hw hs => p1oh_or_eq_of_eq L ho ho' hCo hCc
      (subset_univ _) (subset_univ _) hz.1 hw (X.PObj.smoothVal_mem z) hs (hV _ hz.2 _), hCo, hxC⟩
  · exact fun x hx => eventually_nhds_iff.2 ⟨S, h, hS, hx⟩
  · intro φ hφ
    have hop : IsOpenMap X.tgt := X.isLocalScDiffeo_tgt.isLocalHomeomorph.isOpenMap
    refine eventually_nhds_iff.2 ⟨_, ?_, hop _ (hAo.preimage X.continuous_src), φ, hφ, rfl⟩
    rintro _ ⟨τ, hτ, rfl⟩ hs'
    have hs : X.src τ ∈ X.PObj.smoothSet :=
      (X.isLocalScDiffeo_src.mem_smoothSet_iff τ).2
        ((X.isLocalScDiffeo_tgt.mem_smoothSet_iff τ).1 hs')
    rw [← hi τ rfl rfl hs hs', ← hi' τ rfl rfl hs hs', (Filter.Eventually.self_of_nhds hτ) hs]
  · exact fun x hx => hx.self_of_nhds

end Ep

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

section Model

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)

local notation "MX" => p1ohMX D In h322 N hT
local notation "CR" => p1gb_crProps D In h322 hT (p1gbAll_chartCR N) k' δ'
local notation "FT" => p1ori_fredholmTame D In h322 N hT k' δ'
local notation "LM" => p1onL (p1ori_isTame D In h322 N hT) (p1ori_bump D In h322 N hT) (FT)
local notation "SM" => p1okSm D In h322 N hT

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **The orientation of `∂̄_J`** (2021 Definition 16.6.5, p. 739) given by a family `o` with the
conditions of `P1OriModel`. -/
def p1zbRep (o : P1Ori7Or D In h322 N hT k' δ') (h : P1zbWit D In h322 N hT k' δ' o) :
    OrientationRep (dbarSection (p1g2TF D) (p1g2LF D) (p1gbFb D In h322 hT)
      (p1gb_proposition_3_39 D In h322 hT) (p1gbFibRep D In h322 hT (p1gbAll_chartCR N) k' δ')
      (p1gbFibRep_dbarInDom D In h322 hT (p1gbAll_chartCR N) k' δ') (p1gbCover D In h322 hT)
      (CR)) :=
  orientationRepOfSectionOrientation
    (sectionRepOfFunctor (gwStructure (p1g2TF D) (p1g2LF D) (p1gbFb D In h322 hT)
      (p1gb_proposition_3_39 D In h322 hT) (p1gbCover D In h322 hT)) rfl _
      (dbarFunctor_mem_fredholm (CR)).1) rfl
    (dbarFunctor_mem_fredholm (CR)) (p1ori_isTame D In h322 N hT) (p1ori_bump D In h322 N hT)
    (FT) o h.1 h.2.1

/-- The orientation `p1oriRep` is of this form. -/
theorem p1oriRep_eq (hor : P1OriModel D In h322 N hT k' δ') :
    ∃ o h, p1oriRep D In h322 N hT k' δ' hor = p1zbRep D In h322 N hT k' δ' o h :=
  ⟨hor.choose, hor.choose_spec, rfl⟩

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **Two families with the conditions of `P1OriModel` agree over the smooth chart.** -/
theorem p1zbWit_sm {o o' : P1Ori7Or D In h322 N hT k' δ'} (h : P1zbWit D In h322 N hT k' δ' o)
    (h' : P1zbWit D In h322 N hT k' δ' o') : ∀ x ∈ SM, ∀ hs, o x hs = o' x hs := by
  have hX := p1ori_isTame D In h322 N hT
  have hb := p1ori_bump D In h322 N hT
  have hS := p1ok_isClopen_sm D In h322 N hT
  have c := (p1on_isSectionOr_iff hX hb (FT) o).1 h.1
  have c' := (p1on_isSectionOr_iff hX hb (FT) o').1 h'.1
  obtain ⟨-, -, os, e1, e2⟩ := h
  obtain ⟨-, -, os', e1', e2'⟩ := h'
  intro x hx hs
  refine p1oh_sm_eq D In h322 N hT k' δ' (c.mono_or hS.isOpen (subset_univ _))
    (c'.mono_or hS.isOpen (subset_univ _)) (fun p hp => ?_) x hx hs
  rw [e2 _ (p1ohMz_mem D In h322 N hT p) hp, e2' _ (p1ohMz_mem D In h322 N hT p) hp]
  congr 1
  have key : ∀ y, y = p1Mz D.hAs D.δs D.h0s D.hmonos D.rSm_pos p → ∀ hy, os y hy = os' y hy := by
    rintro _ rfl hy
    exact (e1 p).trans (e1' p).symm
  exact key _ (p1oriL_ϕ D In h322 N hT _) _

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **Two families with the conditions of `P1OriModel` agree over an open and closed saturated set
of objects which contains the smooth chart.** -/
theorem p1zbWit_agree {o o' : P1Ori7Or D In h322 N hT k' δ'}
    (h : P1zbWit D In h322 N hT k' δ' o) (h' : P1zbWit D In h322 N hT k' δ' o') :
    ∃ A : Set (MX).Obj, IsClopen A ∧ SM ⊆ A ∧
      (∀ φ : (MX).Mor, (MX).X.src φ ∈ A → (MX).X.tgt φ ∈ A) ∧
      ∀ x ∈ A, ∀ hs, o x hs = o' x hs :=
  p1zb_agree (E := (MX).E) (dbarFunctor_mem_fredholm (CR))
    (p1ori_bump D In h322 N hT).hasScPlusSectionsThrough (LM)
    ((p1on_isSectionOr_iff (p1ori_isTame D In h322 N hT) (p1ori_bump D In h322 N hT) (FT) o).1 h.1)
    ((p1on_isSectionOr_iff (p1ori_isTame D In h322 N hT) (p1ori_bump D In h322 N hT) (FT)
      o').1 h'.1) h.2.1 h'.2.1 (p1ok_isClopen_sm D In h322 N hT).isOpen
    (p1zbWit_sm D In h322 N hT k' δ' h h')

end Model

p1ord_translate GWMemoir.p1zbWit_agree GWMemoir.p1oriRep_eq

end GWMemoir
