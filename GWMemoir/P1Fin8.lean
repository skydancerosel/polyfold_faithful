import GWMemoir.P1Fin7
import GWMemoir.P1TTa11
import GWMemoir.P1TCa17
import GWMemoir.P1BunX27
import GWMemoir.P1BunT58
import GWMemoir.P1Ori33

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`, from four properties of small families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9),
Theorem 1.11 = Theorem 4.6 (p. 101) and Theorem 1.10.

`memoir_theorem_1_12_p1_main7` speaks of one family of charts `F : P1FinFam` with its transitions,
the bundle transitions `(T, hTr)` and an orientation as inputs.  Here these are produced.  The
hypotheses are four properties of families, each asked on the families of small size only
(`P1faSmall`), with no family, no sizes and no other data:

* (A) `P1g10NCZero` for all ghost-bubble charts and corner charts;
* (B) `P1tcCC10` for all ordered pairs of corner charts;
* (C) `P1bx27HalvesC`, the local pull-backs of `(0,1)`-forms at the pairs with a corner chart;
* (D) `P1fbOri`, the orientation over the glued points of the nodal charts.

## The order of the choices

Each of (A)–(D) and of the properties proved before gives a size `ρ`, a function of the centres,
before any family is chosen; the minimum of these sizes is a size, and one family `F` fits it
(`p1fa_exists_fit`).  The transitions of the charts (`P1fbIn F`) are then propositions about `F`;
`T` is chosen after `F`, from (C); `k'`, `δ'` and the forms are arbitrary and come last.  In (D)
the transitions `T` are therefore quantified inside `P1faSmall`: the size of (D) does not depend
on `T`.  (D) is asked only for those `T` which are complex linear, and for one fibre class
`(k', δ')`, since the orientation does not depend on it (`p1fb_nodalOr_all`).

## Main results

* `P1fbIn F`: the five nodal parts of the transitions; `P1fbIn.trans`, `P1fbIn.h322`,
  `P1fbIn.nodal`: the transition data, Theorem 3.22 and the bundle data they give;
  **`p1fb_small_in`**: they are small from (A), (B);
* `P1fbTr`, **`p1fb_small_trans`**: complex linear bundle transitions exist, from (A), (B), (C);
* **`p1fb_nodalOr_iff`**: the orientation over the glued points of the nodal charts is equivalent
  to the natural orientation of `∂̄_J`, so (D) asks no more than the conclusion needs;
* `P1fbOri` (D), `p1fb_ori_of`; `P1fbOriEx`: the same for some `T` only; `p1fb_oriEx_of`;
* `P1fbConcl`: the conclusion of `memoir_theorem_1_12_p1_main7`; **`p1fb_concl`**;
* **`memoir_theorem_1_12_p1_main8`**: from (A)–(D), below all sizes there is a family `F` for which
  complex linear bundle transitions exist and the conclusion holds for all of them;
* `p1fb_main8_small`: the same on every family of small size;
* `p1fb_main8_ex`: the existence statement from the weaker form `P1fbOriEx` of (D).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass

noncomputable section

namespace GWMemoir

/-! ## 1. The transitions of the charts -/

/-- **The five nodal parts of the transitions** between the charts of `F`. -/
structure P1fbIn (F : P1FinFam) : Prop where
  NN : ∀ s j j', j < j' → P1g2NNZero F.D s j j'
  NC : ∀ s j s' j', P1g10NCZero F.D s j s' j'
  TT : ∀ j j', j < j' → P1g2TTZero F.D j j'
  TC : ∀ j s j', P1g2TCZero F.D j s j'
  CC : ∀ s j s' j', P1g2CLt s j s' j' → P1g10CCZero F.D s j s' j'

/-- **The nodal parts of the transitions are small**, from (A) and (B). -/
theorem p1fb_small_in
    (hNC : P1faSmall fun F => ∀ s j s' j', P1g10NCZero F.D s j s' j')
    (hCC : P1faSmall fun F => ∀ s j s' j', P1g2CLt s j s' j' → P1tcCC10 F.D s j s' j') :
    P1faSmall P1fbIn :=
  (p1fa_small_NN.and (hNC.and (p1tt_small_TT.and
    (p1tc1_small_TC.and (p1tc1_small_CC hCC))))).mono fun _ H =>
      ⟨fun s j j' _ => H.1 s j j', H.2.1, H.2.2.1, H.2.2.2.1, H.2.2.2.2⟩

section Fam

variable {F : P1FinFam} (H : P1fbIn F)

include H in
/-- The transition data of the charts of `F`. -/
theorem P1fbIn.trans : P1G2TransIn F.D := p1fin_transIn F H.NN H.NC H.TT H.TC H.CC

/-- Theorem 3.22 on `F`. -/
theorem P1fbIn.h322 : Theorem_3_22 (p1g2UC F.D) (p1g2TD F.D H.trans) :=
  p1pq_h322_fin F H.NN H.NC H.TT H.TC H.CC

/-- The bundle data and the Cauchy–Riemann section on the nodal charts of `F`. -/
abbrev P1fbIn.nodal : P1GBNodal F.D H.trans H.h322 :=
  p1bw13Nodal F.CF H.trans H.h322 F.hrN F.hrT F.hrC

/-- **Bundle transitions over `F`**: linear maps between the fibres over isomorphic objects which
form a cocycle. -/
abbrev P1fbCoc : Type 1 := MBCocycle (p1gbΨ F.D H.trans H.h322) (p1gbAllB H.nodal)

/-- **`T` is a system of strong bundle transitions for `∂̄_J`** (memoir Proposition 3.39). -/
abbrev P1fbSpec (T : P1fbCoc H) : Prop :=
  P1ordTrans F.D H.trans H.h322 (p1gbAllB H.nodal) (p1gbAllG H.nodal) T

/-- **`T` is complex linear** for `ξ ↦ ξ ∘ j` on the `(0,1)`-forms. -/
abbrev P1fbCx (T : P1fbCoc H) : Prop :=
  P1Bu1CxFor (p1ohJA F.CF H.trans H.h322 F.hrN F.hrT F.hrC) T

end Fam

/-- **Complex linear bundle transitions exist over `F`.** -/
def P1fbTr (F : P1FinFam) : Prop := ∀ H : P1fbIn F, ∃ T, P1fbSpec H T ∧ P1fbCx H T

/-- **Complex linear bundle transitions exist on families of small size**, from (C). -/
theorem p1fb_small_trans
    (hC : P1faSmall fun F => ∀ (In : P1G2TransIn F.D)
      (h322 : Theorem_3_22 (p1g2UC F.D) (p1g2TD F.D In)),
      P1bx27HalvesC (NF := F.NF) (TF := F.TF) F.CF In h322 F.hrN F.hrT F.hrC) :
    P1faSmall P1fbTr :=
  (p1bx_small_loc.and hC).mono fun F h H => by
    obtain ⟨T, h1, h2, -⟩ := p1bv_fin_ordTrans F H.trans H.h322
      (h.1 H.trans H.h322 (h.2 H.trans H.h322))
    exact ⟨T, h1, h2⟩

/-! ## 2. The orientation -/

section Ori

variable {F : P1FinFam} (H : P1fbIn F) (T : P1fbCoc H) (hTr : P1fbSpec H T) (k' : ℕ) (δ' : ℝ)

/-- **The orientation over the glued points of the nodal charts of `F`**: `p1ordT.P1okNodal` for
the complex structures `p1okCxF` over the smooth chart (`J_T = j ⊕ C_ξ⁻¹ j C_ξ`,
`J_K ζ = -ζ ∘ j`). -/
abbrev P1fbNodalOr : Prop :=
  p1ordT.P1okNodal F.D H.trans H.h322 H.nodal T hTr k' δ'
    (p1okCxF F H.NN H.NC H.TT H.TC H.CC (p1pq_nodZ_fin F H.NN H.NC H.TT H.TC H.CC) T hTr k' δ')

/-- **The orientation of `∂̄_J`** on the model of `F` and `T`: continuous, invariant under the
morphisms, and complex at the unperturbed maps `(p, 0)` of the smooth chart. -/
abbrev P1fbOrM : Prop := p1ordT.P1OriModel F.D H.trans H.h322 H.nodal T hTr k' δ'

/-- **The orientation over the glued points of the nodal charts asks exactly for the natural
orientation of `∂̄_J`** (`p1ok_glued_fam`, `p1ordT.p1oh_glued_iff`). -/
theorem p1fb_nodalOr_iff : P1fbNodalOr H T hTr k' δ' ↔ P1fbOrM H T hTr k' δ' :=
  (p1ok_glued_fam F H.NN H.NC H.TT H.TC H.CC (p1pq_nodZ_fin F H.NN H.NC H.TT H.TC H.CC)
    T hTr k' δ').symm.trans (p1ordT.p1oh_glued_iff F.D H.trans H.h322 H.nodal T hTr k' δ')

/-- **The orientation does not depend on the fibre class `(k', δ')`**, which enters the fibre
representation only through its injectivity on the fibre elements of that class. -/
theorem p1fb_orM_congr (k'' : ℕ) (δ'' : ℝ) :
    P1fbOrM H T hTr k' δ' = P1fbOrM H T hTr k'' δ'' := by
  p1ord_kernel_rfl

variable {k' δ'}

/-- **An orientation over the glued points for one `(k', δ')` gives one for all.** -/
theorem p1fb_nodalOr_all (h : ∃ (k' : ℕ) (δ' : ℝ), P1fbNodalOr H T hTr k' δ') (k'' : ℕ)
    (δ'' : ℝ) : P1fbNodalOr H T hTr k'' δ'' := by
  obtain ⟨k', δ', h⟩ := h
  exact (p1fb_nodalOr_iff H T hTr k'' δ'').2
    ((p1fb_orM_congr H T hTr k' δ' k'' δ'').mp ((p1fb_nodalOr_iff H T hTr k' δ').1 h))

theorem p1fb_orM_of (h : P1fbNodalOr H T hTr k' δ') : P1fbOrM H T hTr k' δ' :=
  (p1fb_nodalOr_iff H T hTr k' δ').1 h

end Ori

/-- **(D), the orientation input on `F`**: for the nodal parts of the transitions of `F` and all
complex linear bundle transitions `T`, an orientation over the glued points of the nodal charts,
for one fibre class `(k', δ')`. -/
def P1fbOri (F : P1FinFam) : Prop :=
  ∀ (H : P1fbIn F) (T : P1fbCoc H) (hTr : P1fbSpec H T), P1fbCx H T →
    ∃ (k' : ℕ) (δ' : ℝ), P1fbNodalOr H T hTr k' δ'

/-- **(D) with the notation of `GWMemoir.P1Ori33` written out.** -/
theorem p1fb_ori_of {F : P1FinFam}
    (h : ∀ (hNN : ∀ s j j', j < j' → P1g2NNZero F.D s j j')
      (hNC : ∀ s j s' j', P1g10NCZero F.D s j s' j')
      (hTT : ∀ j j', j < j' → P1g2TTZero F.D j j') (hTC : ∀ j s j', P1g2TCZero F.D j s j')
      (hCC : ∀ s j s' j', P1g2CLt s j s' j' → P1g10CCZero F.D s j s' j') (hZ : P1p15NodZ F.D)
      (T : MBCocycle (p1gbΨ F.D (p1fin_transIn F hNN hNC hTT hTC hCC)
        (p1fin_h322 F hNN hNC hTT hTC hCC (p1p13_nodal F (p1p19_nod F hZ))))
        (p1gbAllB (p1finNN F hNN hNC hTT hTC hCC (p1p13_nodal F (p1p19_nod F hZ)))))
      (hTr : P1ordTrans F.D (p1fin_transIn F hNN hNC hTT hTC hCC)
        (p1fin_h322 F hNN hNC hTT hTC hCC (p1p13_nodal F (p1p19_nod F hZ)))
        (p1gbAllB (p1finNN F hNN hNC hTT hTC hCC (p1p13_nodal F (p1p19_nod F hZ))))
        (p1gbAllG (p1finNN F hNN hNC hTT hTC hCC (p1p13_nodal F (p1p19_nod F hZ)))) T)
      (k' : ℕ) (δ' : ℝ), P1Bu1CxFor (p1ohJA F.CF (p1fin_transIn F hNN hNC hTT hTC hCC)
        (p1fin_h322 F hNN hNC hTT hTC hCC (p1p13_nodal F (p1p19_nod F hZ))) F.hrN F.hrT F.hrC) T →
      p1ordT.P1okNodal F.D (p1fin_transIn F hNN hNC hTT hTC hCC)
        (p1fin_h322 F hNN hNC hTT hTC hCC (p1p13_nodal F (p1p19_nod F hZ)))
        (p1finNN F hNN hNC hTT hTC hCC (p1p13_nodal F (p1p19_nod F hZ))) T hTr k' δ'
        (p1okCxF F hNN hNC hTT hTC hCC hZ T hTr k' δ')) : P1fbOri F := fun H T hTr hJ =>
  ⟨2, F.D.d, h H.NN H.NC H.TT H.TC H.CC (p1pq_nodZ_fin F H.NN H.NC H.TT H.TC H.CC) T hTr 2 F.D.d hJ⟩

/-- **The orientation input for some transitions only**: for the nodal parts of the transitions
of `F` there is one system of complex linear bundle transitions with an orientation over the
glued points of the nodal charts. -/
def P1fbOriEx (F : P1FinFam) : Prop :=
  ∀ H : P1fbIn F, ∃ (T : P1fbCoc H) (hTr : P1fbSpec H T), P1fbCx H T ∧
    ∃ (k' : ℕ) (δ' : ℝ), P1fbNodalOr H T hTr k' δ'

/-- Where bundle transitions exist, `P1fbOri` gives `P1fbOriEx`. -/
theorem p1fb_oriEx_of {F : P1FinFam} (h : P1fbTr F) (hO : P1fbOri F) : P1fbOriEx F := fun H => by
  obtain ⟨T, hTr, hJ⟩ := h H
  exact ⟨T, hTr, hJ, hO H T hTr hJ⟩

/-! ## 3. Theorem 1.12 -/

section Concl

variable {F : P1FinFam} (H : P1fbIn F) (T : P1fbCoc H) (hTr : P1fbSpec H T) (k' : ℕ) (δ' : ℝ)

local notation "C0" => p1gbAll_chartCR (P1fbIn.nodal H)
local notation "FB" => p1ordT.p1gbFb F.D (P1fbIn.trans H) (P1fbIn.h322 H) T hTr
local notation "H39" => p1ordT.p1gb_proposition_3_39 F.D (P1fbIn.trans H) (P1fbIn.h322 H) T hTr
local notation "CV" => p1ordT.p1gbCover F.D (P1fbIn.trans H) (P1fbIn.h322 H) T hTr
local notation "CR" => p1ordT.p1gb_crProps F.D (P1fbIn.trans H) (P1fbIn.h322 H) T hTr (C0) k' δ'
local notation "EV" => p1inp_evaluation F.D (P1fbIn.trans H) (P1fbIn.h322 H)

/-- **The conclusion of `memoir_theorem_1_12_p1_main7`** for the family `F`, the bundle transitions
`T` and the disc data `τD`: `Z` has sc-smooth bump functions, `∂Z = ∅`, `∂̄_J` has the natural
orientation, and with it the invariant at `τ = pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃` is `1`. -/
def P1fbConcl (τD : P1DiscData) : Prop :=
  (gwBundle (p1g2TF F.D) (p1g2LF F.D) (FB) (H39) (CV)).polyfold.AdmitsBumpFunctions ∧
  (gwBundle (p1g2TF F.D) (p1g2LF F.D) (FB) (H39) (CV)).polyfold.boundary = ∅ ∧
  ∃ hor : P1fbOrM H T hTr k' δ',
    P1Value (CR) (p1ordT.p1oriRep F.D (P1fbIn.trans H) (P1fbIn.h322 H) (P1fbIn.nodal H) T hTr k' δ'
      hor) (gwEv (EV) (CV)) τD 1 ∧ (1 : ℝ) ≠ 0

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **The conclusion from the orientation over the glued points of the nodal charts**, on every
`F` with `P1IjNear F.D`. -/
theorem p1fb_concl (hW : P1IjNear F.D) (h : P1fbNodalOr H T hTr k' δ') (τD : P1DiscData) :
    P1fbConcl H T hTr k' δ' τD := by
  have hor := p1fb_orM_of H T hTr h
  have key := memoir_theorem_1_12_p1_main6 F H.NN H.NC H.TT H.TC H.CC T hTr k' δ' hW τD
    ((p1ordT.p1oh_glued_iff F.D H.trans H.h322 H.nodal T hTr k' δ').2 hor)
  exact ⟨key.1, key.2.1, hor, key.2.2⟩

end Concl

/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])` on every family of small size**, from (A)–(D):
the nodal parts of the transitions hold, complex linear bundle transitions exist, and for all of
them, all `k'`, `δ'` and all disc data the conclusion of `memoir_theorem_1_12_p1_main7` holds. -/
theorem p1fb_main8_small
    (hNC : P1faSmall fun F => ∀ s j s' j', P1g10NCZero F.D s j s' j')
    (hCC : P1faSmall fun F => ∀ s j s' j', P1g2CLt s j s' j' → P1tcCC10 F.D s j s' j')
    (hC : P1faSmall fun F => ∀ (In : P1G2TransIn F.D)
      (h322 : Theorem_3_22 (p1g2UC F.D) (p1g2TD F.D In)),
      P1bx27HalvesC (NF := F.NF) (TF := F.TF) F.CF In h322 F.hrN F.hrT F.hrC)
    (hO : P1faSmall P1fbOri) :
    P1faSmall fun F => ∃ H : P1fbIn F, (∃ T, P1fbSpec H T ∧ P1fbCx H T) ∧
      ∀ (T : P1fbCoc H) (hTr : P1fbSpec H T), P1fbCx H T →
        ∀ (k' : ℕ) (δ' : ℝ) (τD : P1DiscData), P1fbConcl H T hTr k' δ' τD :=
  (p1fa_small_near.and ((p1fb_small_in hNC hCC).and ((p1fb_small_trans hC).and hO))).mono
    fun _ h => ⟨h.2.1, h.2.2.1 h.2.1, fun T hTr hJ k' δ' τD =>
      p1fb_concl h.2.1 T hTr k' δ' h.1
        (p1fb_nodalOr_all h.2.1 T hTr (h.2.2.2 h.2.1 T hTr hJ) k' δ') τD⟩

/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`, with the value `1`** (p. 9), from
four properties of families of small size: (A) `hNC`, (B) `hCC`, (C) `hC`, (D) `hO`.

Below all sizes `ρ` there is a family of charts `F`, with the nodal parts `H` of its transitions,
over which complex linear bundle transitions exist, and for every such `T`, every `k'`, `δ'` and
all disc data `τD`: the polyfold `Z` of `F` has sc-smooth bump functions and no boundary, `∂̄_J`
has the natural orientation, and the invariant is `1` (`P1fbConcl`). -/
theorem memoir_theorem_1_12_p1_main8
    (hNC : P1faSmall fun F => ∀ s j s' j', P1g10NCZero F.D s j s' j')
    (hCC : P1faSmall fun F => ∀ s j s' j', P1g2CLt s j s' j' → P1tcCC10 F.D s j s' j')
    (hC : P1faSmall fun F => ∀ (In : P1G2TransIn F.D)
      (h322 : Theorem_3_22 (p1g2UC F.D) (p1g2TD F.D In)),
      P1bx27HalvesC (NF := F.NF) (TF := F.TF) F.CF In h322 F.hrN F.hrT F.hrC)
    (hO : P1faSmall P1fbOri) (ρ : P1faSize) :
    ∃ F : P1FinFam, P1faFit ρ F ∧ ∃ H : P1fbIn F, (∃ T, P1fbSpec H T ∧ P1fbCx H T) ∧
      ∀ (T : P1fbCoc H) (hTr : P1fbSpec H T), P1fbCx H T →
        ∀ (k' : ℕ) (δ' : ℝ) (τD : P1DiscData), P1fbConcl H T hTr k' δ' τD :=
  (p1fb_main8_small hNC hCC hC hO).exists_fit ρ

/-- **The existence statement from the weaker orientation input `P1fbOriEx`**: (C) is not needed,
since the bundle transitions are part of `P1fbOriEx`. -/
theorem p1fb_main8_ex
    (hNC : P1faSmall fun F => ∀ s j s' j', P1g10NCZero F.D s j s' j')
    (hCC : P1faSmall fun F => ∀ s j s' j', P1g2CLt s j s' j' → P1tcCC10 F.D s j s' j')
    (hO : P1faSmall P1fbOriEx) (ρ : P1faSize) :
    ∃ F : P1FinFam, P1faFit ρ F ∧ ∃ (H : P1fbIn F) (T : P1fbCoc H) (hTr : P1fbSpec H T),
      P1fbCx H T ∧ ∀ (k' : ℕ) (δ' : ℝ) (τD : P1DiscData), P1fbConcl H T hTr k' δ' τD := by
  obtain ⟨F, hF, h1, h2, h3⟩ :=
    (p1fa_small_near.and ((p1fb_small_in hNC hCC).and hO)).exists_fit ρ
  obtain ⟨T, hTr, hJ, h4⟩ := h3 h2
  exact ⟨F, hF, h2, T, hTr, hJ, fun k' δ' τD =>
    p1fb_concl h2 T hTr k' δ' h1 (p1fb_nodalOr_all h2 T hTr h4 k' δ') τD⟩

end GWMemoir
