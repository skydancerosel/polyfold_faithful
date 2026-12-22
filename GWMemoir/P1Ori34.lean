import GWMemoir.P1Ori33

/-!
# The orientation over the glued points from complex structures over all glued points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(p. 101: the natural orientation) and Theorem 1.12 (p. 9), on the model of a family of charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.

`P1okNodal 𝒥` (`GWMemoir.P1Ori32`) asks for an orientation over the glued points `R`, equal to the
complex orientation for `𝒥` on `O_sm`, continuous over the glued points of the nodal charts and
preserved by the morphisms.  Here it is deduced from complex structures `𝒦` over *all* glued points
(`P1ohCxStr` over `R`): the complex orientation for `𝒦` is invariant under all morphisms
(`p1oh_exists_family`), so what is left is its continuity.

* `p1ol_or_congr`: the complex orientation depends only on `J_T`, `J_K`;
* `P1olAgree 𝒥 𝒦`: `𝒦` restricts to `𝒥` on `O_sm`;
* `P1olContG`, `P1olCont 𝒦 x`: near `x` the complex orientation for `𝒦` is a continuous orientation;
* `p1ol_nodal_gen`: the reduction for a general section of a strong bundle over an ep-groupoid;
* **`p1ol_nodal_of`**: `P1okNodal 𝒥` from `𝒦` with `P1olAgree 𝒥 𝒦` and `P1olCont 𝒦` at the
  smooth glued points of the nodal charts;
* `p1olRes`, `p1ol_witness`: on the family with the smooth chart alone such a `𝒦` exists.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint

noncomputable section

namespace GWMemoir

section Gen

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y} {x : X} (p : ChartPoint B x)

/-- **The complex orientation depends only on the structures `J_T`, `J_K`.** -/
theorem p1ol_or_congr (hf : B.IsScFredholmSection f) {JT JT' : ↥p.T →L[ℝ] ↥p.T}
    {JK JK' : ↥p.K →L[ℝ] ↥p.K} (eT : JT = JT') (eK : JK = JK') (hT : ∀ v, JT (JT v) = -v)
    (hK : ∀ v, JK (JK v) = -v) (hT' : ∀ v, JT' (JT' v) = -v) (hK' : ∀ v, JK' (JK' v) = -v)
    (h : ∃ D ∈ p.linSet f, ∀ v, D (JT v) = JK (D v))
    (h' : ∃ D ∈ p.linSet f, ∀ v, D (JT' v) = JK' (D v)) :
    p1ohOr p hf hT hK h = p1ohOr p hf hT' hK' h' := by
  subst eT eK
  rfl

end Gen

section Ep

universe u

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {W : Type u} [TopologicalSpace W] [T2Space W] [ParacompactSpace W] {P : W → Obj}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle X.PObj P}
  [ParacompactSpace (pullbackSpace P X.src)] {E : EpStrongBundle X B} {f : Obj → W}

/-- Complex structures over `R` restricted to `R' ⊆ R`. -/
def p1olRes {R R' : Set Obj} (𝒦 : P1ohCxStr E f R) (h : R' ⊆ R) : P1ohCxStr E f R' where
  JT := 𝒦.JT
  JK := 𝒦.JK
  JT_sq x hs hx := 𝒦.JT_sq x hs (h hx)
  JK_sq x hs hx := 𝒦.JK_sq x hs (h hx)
  lin x hs hx := 𝒦.lin x hs (h hx)
  morT σ _ _ hx hx' hs hs' hR hR' := 𝒦.morT σ hx hx' hs hs' (h hR) (h hR')
  morK σ _ _ hx hx' hs hs' hR hR' := 𝒦.morK σ hx hx' hs hs' (h hR) (h hR')

/-- The complex orientation over `R` for `𝒦`, near `x`, is a continuous orientation. -/
def P1olContG {R : Set Obj} (hF : E.IsScFredholmSectionFunctor f)
    (L : LocalTransport X.PObj fun x hs => Orx f hF.2 x hs) (𝒦 : P1ohCxStr E f R) (x : Obj) : Prop :=
  ∃ U : Set Obj, x ∈ U ∧ ∃ o : ∀ y (hs : y ∈ X.PObj.smoothSet), Orx f hF.2 y hs,
    IsContOrOn L U o ∧ ∀ (y : Obj) (_ : y ∈ U) (hy : y ∈ R) (hs : y ∈ X.PObj.smoothSet) h,
      o y hs = p1ohOr (orPt B y hs) hF.2 (𝒦.JT_sq y hs hy) (𝒦.JK_sq y hs hy) h

/-- **The orientation from complex structures over `R`**, `S ⊆ R` closed and open: with the complex
values for `𝒥` over `S`, continuous over `R \ S`, preserved by the morphisms over `R`. -/
theorem p1ol_nodal_gen {R S : Set Obj} (hF : E.IsScFredholmSectionFunctor f)
    (hsec : B.HasScPlusSectionsThrough) (L : LocalTransport X.PObj fun x hs => Orx f hF.2 x hs)
    (hR : IsOpen R) (hS : IsClosed S) (hSR : S ⊆ R) (𝒥 : P1ohCxStr E f S) (𝒦 : P1ohCxStr E f R)
    (ha : ∀ (x : Obj) (hs : x ∈ X.PObj.smoothSet), x ∈ S →
      𝒦.JT x hs = 𝒥.JT x hs ∧ 𝒦.JK x hs = 𝒥.JK x hs)
    (hc : ∀ x ∈ R ∩ Sᶜ, x ∈ X.PObj.smoothSet → P1olContG hF L 𝒦 x) :
    ∃ o : ∀ y (hs : y ∈ X.PObj.smoothSet), Orx f hF.2 y hs,
      (∀ (x : Obj) (hx : x ∈ S) (hs : x ∈ X.PObj.smoothSet) h,
        o x hs = p1ohOr (orPt B x hs) hF.2 (𝒥.JT_sq x hs hx) (𝒥.JK_sq x hs hx) h) ∧
      IsContOrOn L (R ∩ Sᶜ) o ∧
      ∀ (φ : Mor) {x x' : Obj} (hx : X.src φ = x) (hx' : X.tgt φ = x')
        (hs : x ∈ X.PObj.smoothSet) (hs' : x' ∈ X.PObj.smoothSet), x ∈ R → x' ∈ R →
        E.orMor hF hsec φ hx hx' hs hs' (o x hs) = o x' hs' := by
  obtain ⟨o, ho, hinv⟩ := p1oh_exists_family hF hsec 𝒦
  have hv : ∀ (y : Obj) (hy : y ∈ R) (hs : y ∈ X.PObj.smoothSet) h,
      o y hs = p1ohOr (orPt B y hs) hF.2 (𝒦.JT_sq y hs hy) (𝒦.JK_sq y hs hy) h := by
    intro y hy hs h
    obtain ⟨T, hT, hTJ⟩ := id h
    exact (p1ohOr_eq_iff (orPt B y hs) _ (𝒦.JT_sq y hs hy) (𝒦.JK_sq y hs hy) h hT hTJ _).2
      (ho y hs hy T hT hTJ)
  refine ⟨o, fun x hx hs h => ?_, ?_, hinv⟩
  · obtain ⟨eT, eK⟩ := ha x hs hx
    exact (hv x (hSR hx) hs (p1ok_ex_cx 𝒦 x hs (hSR hx))).trans
      (p1ol_or_congr _ _ eT eK _ _ _ _ _ _)
  · refine isContOrOn_of_local_or (hR.inter hS.isOpen_compl) fun x hx hxs => ?_
    obtain ⟨U, hxU, o', ho', he⟩ := hc x hx hxs
    refine ⟨U ∩ R, ⟨hxU, hx.1⟩, ?_⟩
    refine (ho'.mono_or (ho'.1.inter hR) inter_subset_left).congr_or fun y hy hs => ?_
    have h := p1ok_ex_cx 𝒦 y hs hy.2
    exact (he y hy.1 hy.2 hs h).trans (hv y hy.2 hs h).symm

end Ep

open Polyfold.GroupoidalCategory
open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

section Model

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)

local notation "MX" => p1ohMX D In h322 N hT
local notation "CR" => p1gb_crProps D In h322 hT (p1gbAll_chartCR N) k' δ'
local notation "FF" => dbarFunctor (p1gbFb D In h322 hT) (p1gb_proposition_3_39 D In h322 hT)
  (p1gbFibRep D In h322 hT (p1gbAll_chartCR N) k' δ')
  (p1gbFibRep_dbarInDom D In h322 hT (p1gbAll_chartCR N) k' δ') (p1gbCover D In h322 hT)
local notation "LM" => p1onL (p1ori_isTame D In h322 N hT) (p1ori_bump D In h322 N hT)
  (p1ori_fredholmTame D In h322 N hT k' δ')
local notation "SM" => p1okSm D In h322 N hT
local notation "RR" => p1ohR D In h322 N hT

/-- **Complex structures for `∂̄_J` over all glued points of the model.** -/
abbrev P1olCxT : Type 1 := P1ohCxStr (MX).E (FF) (RR)

/-- **`𝒦` restricts to `𝒥` over `O_sm`.** -/
def P1olAgree (𝒥 : P1okCxT D In h322 N hT k' δ') (𝒦 : P1olCxT D In h322 N hT k' δ') : Prop :=
  ∀ (x : (MX).Obj) (hs : x ∈ (MX).X.PObj.smoothSet), x ∈ SM →
    𝒦.JT x hs = 𝒥.JT x hs ∧ 𝒦.JK x hs = 𝒥.JK x hs

/-- **Near `x` the complex orientation for `𝒦` is a continuous orientation.** -/
abbrev P1olCont (𝒦 : P1olCxT D In h322 N hT k' δ') (x : (MX).Obj) : Prop :=
  P1olContG (dbarFunctor_mem_fredholm (CR)) (LM) 𝒦 x

/-- **The orientation over the glued points from complex structures over the glued points**: if
`𝒦` extends `𝒥` and its complex orientation is continuous near the glued points of the nodal
charts, then `P1okNodal 𝒥`.  Only the smooth points enter: every point of an sc-smooth path is
smooth. -/
theorem p1ol_nodal_of (𝒥 : P1okCxT D In h322 N hT k' δ') (𝒦 : P1olCxT D In h322 N hT k' δ')
    (ha : P1olAgree D In h322 N hT k' δ' 𝒥 𝒦)
    (hc : ∀ x ∈ (RR) ∩ (SM)ᶜ, x ∈ (MX).X.PObj.smoothSet → P1olCont D In h322 N hT k' δ' 𝒦 x) :
    P1okNodal D In h322 N hT k' δ' 𝒥 := by
  obtain ⟨o, h1, h2, h3⟩ := p1ol_nodal_gen (dbarFunctor_mem_fredholm (CR))
    (p1ori_bump D In h322 N hT).hasScPlusSectionsThrough (LM)
    (p1oh_thin D In h322 N hT).isOpen (p1ok_isClopen_sm D In h322 N hT).1
    (p1oh_sm_subset D In h322 N hT) 𝒥 𝒦 ha hc
  exact ⟨o, h1, h2, fun φ x x' hx hx' hs hs' h h' _ => h3 φ hx hx' hs hs' h h'⟩

end Model

/-- On the family with the smooth chart alone all glued points lie in `O_sm`. -/
theorem p1ol_nil_subset (D : P1GData2 0 0 0) (In : P1G2TransIn D)
    (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
    (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) :
    p1ohR D In h322 N hT ⊆ p1okSm D In h322 N hT := by
  rintro ⟨⟨i⟩, x⟩ -
  cases i with
  | sm => exact ⟨x, rfl⟩
  | N s j => exact j.elim0
  | T j => exact j.elim0
  | C s j => exact j.elim0

/-- **The hypotheses of `p1ol_nodal_of` can be met**: on the family with the smooth chart alone. -/
theorem p1ol_witness (D : P1GData2 0 0 0) (In : P1G2TransIn D)
    (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
    (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)
    (𝒥 : P1okCxT D In h322 N hT k' δ') :
    ∃ 𝒦 : P1olCxT D In h322 N hT k' δ', P1olAgree D In h322 N hT k' δ' 𝒥 𝒦 ∧
      ∀ x ∈ p1ohR D In h322 N hT ∩ (p1okSm D In h322 N hT)ᶜ,
        x ∈ (p1ohMX D In h322 N hT).X.PObj.smoothSet → P1olCont D In h322 N hT k' δ' 𝒦 x :=
  ⟨p1olRes 𝒥 (p1ol_nil_subset D In h322 N hT), fun _ _ _ => ⟨rfl, rfl⟩,
    fun _ hx _ => absurd (p1ol_nil_subset D In h322 N hT hx.1) hx.2⟩

end GWMemoir
