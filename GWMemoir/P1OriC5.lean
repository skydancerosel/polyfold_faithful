import GWMemoir.P1Ori1

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`: transversality and general position from a
surjective filling at an isomorphic zero

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9); read
through the 2021 book, Definitions 15.2.1 (p. 688), 15.3.5 (p. 693) and Theorem 15.1.1 (the
linearization along morphisms).

`GWMemoir.p1ori_isTransversal` and `GWMemoir.p1ori_isInGeneralPosition` ask a surjective filling
of the nodal section at every nodal zero outside the smooth normal form (`P1OriNodalOnto`).  Both
`T(F, Λ₀)` onto and general position are carried along morphisms of the model
(`t4zm_onto_tgt`, `isInGeneralPositionAt_of_mor`), and two points of the model with isomorphic
labels are joined by a morphism (`p1cls_pi_eq_of_iso`, the label reflects isomorphisms).  So it
suffices that every such zero `x` has a zero `y` of a nodal section, with label isomorphic to
that of `x`, at which the filling is onto (`P1OrieNodalOnto`); `y = x` is the old hypothesis.

## Main results

* `P1OrieNodalOnto N`, **`p1orie_of_nodalOnto`** (`P1OriNodalOnto N` gives it with `y = x`),
  `p1orieNodalOnto_nil`;
* `p1orie_zero_cases`: every smooth zero of `F` is the target of a morphism from a zero
  `(sm, (p, 0))`, or from a zero with a surjective filling;
* **`p1orie_isTransversal`**, **`p1orie_isInGeneralPosition`**: `(∂̄_J, Λ₀)` is transversal and
  in general position on the model, from `P1InpNF` and `P1OrieNodalOnto`;
* `P1OrieTrGP`, **`p1orie_trGP`**: the two together.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization GWMemoir.Neck

noncomputable section

namespace GWMemoir

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

/-! ## 1. The hypothesis -/

section Hyp

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {In : P1G2TransIn D}
  {h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)}

/-- **A surjective filling at an isomorphic nodal zero**: for every smooth zero `x` of `g_i` on a
nodal chart `i` whose stable map is not in the smooth normal form, there is a zero `y` of `g_{i'}`
on a nodal chart `i'` whose stable map is isomorphic to that of `x`, with a surjective filling of
`z ↦ lift_z(g_{i'} z)` at `y` when `y` is smooth. -/
def P1OrieNodalOnto (N : P1GBNodal D In h322) : Prop :=
  ∀ i, i ≠ P1GIdx.sm → ∀ x ∈ (p1gbΨ D In h322 i).P.smoothSet, N.g i x = 0 →
    (∀ p, ¬ P1ClsSmNF ((p1g2Psi D i).obj x).1 p) →
      ∃ (i' : P1GIdx nN nT nC) (y : (p1gbΨ D In h322 i').O), i' ≠ P1GIdx.sm ∧ N.g i' y = 0 ∧
        Nonempty (((p1g2Psi D i').obj y).1.Iso ((p1g2Psi D i).obj x).1) ∧
        (y ∈ (p1gbΨ D In h322 i').P.smoothSet →
          T4zmFillerOnto (N.B i').B (fun z => (N.B i').lift z (N.g i' z)) y)

/-- **`P1OriNodalOnto` gives `P1OrieNodalOnto`** with `y = x`. -/
theorem p1orie_of_nodalOnto {N : P1GBNodal D In h322} (h : P1OriNodalOnto N) :
    P1OrieNodalOnto N :=
  fun i hi x hx h0 hnf =>
    ⟨i, x, hi, h0, ⟨StableMap.Iso.refl _⟩, fun _ => h i hi x hx h0 hnf⟩

/-- **`P1OrieNodalOnto` can be met**: on a family with no nodal chart it holds. -/
theorem p1orieNodalOnto_nil {D : P1GData2 0 0 0} {In : P1G2TransIn D}
    {h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)} (N : P1GBNodal D In h322) :
    P1OrieNodalOnto N :=
  p1orie_of_nodalOnto (p1oriNodalOnto_nil N)

end Hyp

/-! ## 2. Transversality and general position -/

section Final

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
local notation "SA" => p1inpA hT
local notation "FF" => dbarFunctor (FB) (H39) (IV) (HD) (CV)
local notation "ZS" => p1Zeros (p1g2TF D) (p1g2LF D) (FB) (H39) (p1gbLabel D) (IV) (HD) (CV)
local notation "LB" => p1clsLab (hTF := p1g2TF D) (hLF := p1g2LF D) (p1gbLabel D) (CV)

/-- On a nodal chart, the data `N.B`, `N.g` are `p1gbAllB N`, `p1gbAllG N`. -/
theorem p1orie_all_g (i : P1GIdx nN nT nC) (hi : i ≠ .sm) (y : (p1gbΨ D In h322 i).O) :
    (p1gbAllG N i y = 0 ↔ N.g i y = 0) ∧
      (T4zmFillerOnto (N.B i).B (fun z => (N.B i).lift z (N.g i z)) y →
        T4zmFillerOnto (p1gbAllB N i).B (fun z => (p1gbAllB N i).lift z (p1gbAllG N i z)) y) := by
  cases i with
  | sm => exact absurd rfl hi
  | N s j => exact ⟨Iff.rfl, id⟩
  | T j => exact ⟨Iff.rfl, id⟩
  | C s j => exact ⟨Iff.rfl, id⟩

/-- **A zero of a nodal section with a surjective filling at its smooth points has `T(F, Λ₀)`
onto and is in general position.** -/
theorem p1orie_good (i : P1GIdx nN nT nC) (hi : i ≠ .sm) (y : (p1gbΨ D In h322 i).O)
    (h0 : N.g i y = 0)
    (hfo : y ∈ (p1gbΨ D In h322 i).P.smoothSet →
      T4zmFillerOnto (N.B i).B (fun z => (N.B i).lift z (N.g i z)) y) :
    0 < zeroMultisection (SA) ((FF) (⟨ULift.up i, y⟩ : (SA).Obj)) ∧
      (∀ (w : (SA).Obj) (_ : w = ⟨ULift.up i, y⟩) (hw1 : w ∈ (SA).X.PObj.levelSet 1),
        IsOntoAtLevel (FF) (zeroMultisection (SA)) ((SA).X.PObj.levelMk 1 w hw1)) ∧
      ∀ w : (SA).Obj, w = ⟨ULift.up i, y⟩ →
        IsInGeneralPositionAt (FF) (zeroMultisection (SA)) w := by
  have hft := (memoir_theorem_1_11 (p1g2TF D) (p1g2LF D) (FB) (H39) (IV) (HD) (CV) (CR)).1
  have hf := dbarFunctor_mem_fredholm (CR)
  have hΛ := isScPlusMultisection_zeroMultisection (SA)
  have hz : (FF) (⟨ULift.up i, y⟩ : (SA).Obj) = fiberZero (SA).P ⟨ULift.up i, y⟩ :=
    (p1inp_zero_iff D In h322 N hT k' δ' _).2 ((p1orie_all_g D In h322 N i hi y).1.2 h0)
  have hpos : 0 < zeroMultisection (SA) ((FF) (⟨ULift.up i, y⟩ : (SA).Obj)) := by
    have hP : (SA).P ((FF) (⟨ULift.up i, y⟩ : (SA).Obj)) = ⟨ULift.up i, y⟩ := hf.1.1.1 _
    refine (zeroMultisection_pos_iff _).2 ?_
    rw [hP]; exact hz
  have hs := mem_smoothSet_of_pos hft hΛ hpos
  have hfo' : T4zmFillerOnto (SA).B (FF) ⟨ULift.up i, y⟩ :=
    t4zm_model_fillerOnto (p1ori_piece_eq D In h322 N hT k' δ' ⟨i⟩)
      ((p1orie_all_g D In h322 N i hi y).2 (hfo (t4zm_model_smooth hs)))
  have hy1 := mem_levelSet_one_of_pos hf hΛ hpos
  refine ⟨hpos, fun w hw hy1' => ?_, fun w hw => ?_⟩
  · subst hw; exact t4zm_onto_of_fillerOnto hf hy1' hpos hfo'
  · subst hw
    refine ⟨hy1, p1ori_reducedOnto_of_chartUniv (t4zm_onto_of_fillerOnto hf hy1 hpos hfo') ?_⟩
    obtain ⟨c, hc, hxV, -, hC, -⟩ := hfo'
    exact ⟨c, hc, hxV, hC⟩

/-- **The zeros of `F`**: every smooth zero is the target of a morphism from a zero
`(sm, (p, 0))`, or from a zero `(i', y)` of a nodal section with a surjective filling at its
smooth points. -/
theorem p1orie_zero_cases (hnf : P1InpNF D In h322 N hT k' δ') (hnod : P1OrieNodalOnto N)
    (x : (SA).Obj) (hx : x ∈ ZS) (hs : x ∈ (SA).X.PObj.smoothSet) :
    (∃ (φ : (SA).Mor) (p : p1Conf3), (SA).X.src φ = ⟨ULift.up .sm, p1inpSm D p⟩ ∧
      (SA).X.tgt φ = x) ∨
    ∃ (φ : (SA).Mor) (i : P1GIdx nN nT nC) (y : (p1gbΨ D In h322 i).O), i ≠ .sm ∧
      N.g i y = 0 ∧ (SA).X.src φ = ⟨ULift.up i, y⟩ ∧ (SA).X.tgt φ = x ∧
      (y ∈ (p1gbΨ D In h322 i).P.smoothSet →
        T4zmFillerOnto (N.B i).B (fun z => (N.B i).lift z (N.g i z)) y) := by
  by_cases hsm : ∃ p, P1ClsSmNF (LB x) p
  · obtain ⟨p, hp⟩ := hsm
    obtain ⟨φ, h1, h2⟩ := p1ori_mor_of_smNF D In h322 N hT hp
    exact Or.inl ⟨φ, p, h1, h2⟩
  · push Not at hsm
    right
    obtain ⟨⟨i⟩, z⟩ := x
    have h0 : p1gbAllG N i z = 0 := (p1inp_zero_iff D In h322 N hT k' δ' _).1 hx
    have hi : i ≠ .sm := by
      rintro rfl
      rcases hnf _ hx with (⟨p, hp⟩ | ⟨s, c, hc⟩) | hd
      · exact hsm p hp
      · obtain ⟨-, hg⟩ := p1cls_NNF_val hc
        have e : p1Pt z.1 (p1NGhost s 0) = p1Pt z.1 (p1NGhost s 1) := by
          have h0' := hg 0
          have h1' := hg 1
          rw [p1cls_V_objEv] at h0' h1'
          have hv := p1inp_ev_sm D In h322 N hT z
          rw [← congrFun hv, ← congrFun hv]
          exact h0'.trans h1'.symm
        exact p1inp_ghost_ne s (p1Pt_injective z.1 e)
      · obtain ⟨h1, -⟩ := p1cls_DNF_diag hd
        have hv := p1inp_ev_sm D In h322 N hT z
        have e : p1Pt z.1 1 = p1Pt z.1 0 := by
          rw [← congrFun hv, ← congrFun hv]; exact h1
        exact absurd (p1Pt_injective z.1 e) (by decide)
    have h0' : N.g i z = 0 := (p1orie_all_g D In h322 N i hi z).1.1 h0
    obtain ⟨i', y, hi', hy0, ⟨f⟩, hfo⟩ :=
      hnod i hi z (t4zm_model_smooth hs) h0' hsm
    have hπ : (SA).X.π (⟨ULift.up i', y⟩ : (SA).Obj) = (SA).X.π ⟨ULift.up i, z⟩ := by
      refine p1cls_pi_eq_of_iso (p1inp_labelReflIso D) ?_
      exact ⟨f⟩
    obtain ⟨φ, h1, h2⟩ := (GroupoidStr.π_eq_π_iff _).1 hπ
    exact ⟨φ, i', y, hi', hy0, h1, h2, hfo⟩

/-- **`(∂̄_J, Λ₀)` is transversal on the model** (Definition 15.2.1), from the normal forms of
the zeros and `P1OrieNodalOnto`: `T(F, Λ₀)` is onto at `(sm, (p, 0))` and at the nodal zeros
with a surjective filling, and it is carried along morphisms (Theorem 15.1.1). -/
theorem p1orie_isTransversal (hnf : P1InpNF D In h322 N hT k' δ')
    (hnod : P1OrieNodalOnto N) :
    IsTransversal (A := SA) (FF) (zeroMultisection (SA)) := by
  have hft := (memoir_theorem_1_11 (p1g2TF D) (p1g2LF D) (FB) (H39) (IV) (HD) (CV) (CR)).1
  have hf := dbarFunctor_mem_fredholm (CR)
  refine t4zm_isTransversal_of hft fun x hpos hs hx1 => ?_
  have hx : x ∈ ZS := t4zm_zero_of_pos hf.1.1.1 hpos
  rcases p1orie_zero_cases D In h322 N hT k' δ' hnf hnod x hx hs with
    ⟨φ, p, hsrc, htgt⟩ | ⟨φ, i, y, hi, hy0, hsrc, htgt, hfo⟩
  · subst htgt
    exact t4zm_onto_tgt hf hft φ hpos
      (fun _ hx1' => p1ori_onto_eq D In h322 N hT k' δ' p hsrc hx1') hx1
  · subst htgt
    obtain ⟨-, H, -⟩ := p1orie_good D In h322 N hT k' δ' i hi y hy0 hfo
    exact t4zm_onto_tgt hf hft φ hpos (fun _ hx1' => H _ hsrc hx1') hx1

/-- **`(∂̄_J, Λ₀)` is in general position on the model** (Definition 15.3.5), from the normal
forms of the zeros and `P1OrieNodalOnto`: general position holds at `(sm, (p, 0))` and at the
nodal zeros with a surjective filling, and it is carried along morphisms
(`isInGeneralPositionAt_of_mor`). -/
theorem p1orie_isInGeneralPosition (hnf : P1InpNF D In h322 N hT k' δ')
    (hnod : P1OrieNodalOnto N) :
    IsInGeneralPosition (SA) (FF) (zeroMultisection (SA)) := by
  have hft := (memoir_theorem_1_11 (p1g2TF D) (p1g2LF D) (FB) (H39) (IV) (HD) (CV) (CR)).1
  have hf := dbarFunctor_mem_fredholm (CR)
  have hΛ := isScPlusMultisection_zeroMultisection (SA)
  refine (isInGeneralPosition_iff_forall_at hf hΛ).2 fun x hpos => ?_
  have hx : x ∈ ZS := t4zm_zero_of_pos hf.1.1.1 hpos
  have hs := mem_smoothSet_of_pos hft hΛ hpos
  rcases p1orie_zero_cases D In h322 N hT k' δ' hnf hnod x hx hs with
    ⟨φ, p, hsrc, htgt⟩ | ⟨φ, i, y, hi, hy0, hsrc, htgt, hfo⟩
  · subst htgt
    exact isInGeneralPositionAt_of_mor hf hΛ φ (p1ori_gpAt_eq D In h322 N hT k' δ' p hsrc)
  · subst htgt
    obtain ⟨-, -, H⟩ := p1orie_good D In h322 N hT k' δ' i hi y hy0 hfo
    exact isInGeneralPositionAt_of_mor hf hΛ φ (H _ hsrc)

/-- **Transversality and general position of `(∂̄_J, Λ₀)` on the model** (Definitions 15.2.1,
15.3.5). -/
def P1OrieTrGP : Prop :=
  IsTransversal (A := SA) (FF) (zeroMultisection (SA)) ∧
    IsInGeneralPosition (SA) (FF) (zeroMultisection (SA))

/-- **`P1OrieTrGP` from the normal forms of the zeros and `P1OrieNodalOnto`.** -/
theorem p1orie_trGP (hnf : P1InpNF D In h322 N hT k' δ') (hnod : P1OrieNodalOnto N) :
    P1OrieTrGP D In h322 N hT k' δ' :=
  ⟨p1orie_isTransversal D In h322 N hT k' δ' hnf hnod,
    p1orie_isInGeneralPosition D In h322 N hT k' δ' hnf hnod⟩

end Final

end GWMemoir
