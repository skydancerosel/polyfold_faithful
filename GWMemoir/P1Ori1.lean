import GWMemoir.P1Inp4
import GWMemoir.Torus4ZM3
import GWMemoir.P1OrSm2Pt

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`: transversality and general position of
`(∂̄_J, Λ₀)` on the model

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
the polyfold of a family `D : P1GData2` with `P1GBNodal` and `P1GBTrans`; read through the 2021
book, Definitions 15.2.1 (p. 688) and 15.3.5 (p. 693), and Theorem 15.1.1 (the linearization
along morphisms).

The model is `X_Ψ = Σ_i O_i` over the smooth chart `O_sm` and the nodal charts.

* At a zero `(sm, (p, 0))` of the smooth chart the linearization is onto: in the chart
  `p1OrC p` the section reads `(c, ξ) ↦ s2F ξ`, whose linearization at `(p, 0)` is onto
  (`p1Mz_isLinSurjAt`, from `p1D_onto`: a holomorphic vector field along the identity vanishing at
  `e₀, e₁, e₂` is `0`); the chart has `C = E₀`.
* A zero in the smooth normal form `P1ClsSmNF p` (a Möbius map with three distinct marked points)
  is isomorphic to `(sm, (p, 0))`, so it is the target of a morphism of the model from that point,
  and both `T(F, Λ₀)` onto and general position are carried along morphisms
  (`isOntoAtLevel_of_mor`, `isInGeneralPositionAt_of_mor`).
* By the normal forms of the zeros (`P1InpNF`) the other zeros lie on the nodal charts, at the
  ghost-bubble stratum or over the small diagonal; there the linearization of the nodal section is
  onto by the standard surjectivity of `∂̄` at holomorphic maps of genus `0` into `ℙ¹` (each
  component carries `H¹(ℙ¹, u*Tℙ¹) = 0`, `u*Tℙ¹ = O(2)` or trivial), which needs the
  linearization of the Cauchy–Riemann section on the nodal charts.  The chart data `P1GBNodal`
  do not describe that linearization, so it enters as the hypothesis `P1OriNodalOnto`: a
  surjective filling (`T4zmFillerOnto`) of the nodal section at its zeros outside the smooth normal
  form.

## Main results

* `p1ori_isLinSurjAt_sigmaSection` (generic): `f'(x)` onto for a piece gives it for the disjoint
  union;
* `p1ori_reducedOnto_of_chartUniv` (generic): onto and a chart with `C = E₀` give general position
  at a point;
* `p1ori_piece_eq`, `p1ori_isLinSurjAt_sm`, `p1ori_onto_sm`, `p1ori_gpAt_sm`: at `(sm, (p, 0))`;
* `p1ori_mor_of_smNF`: a zero in the smooth normal form is the target of a morphism from a zero
  `(sm, (p, 0))`;
* `P1OriNodalOnto`, with `p1oriNodalOnto_nil` (no nodal chart);
* **`p1ori_isTransversal`**: `(∂̄_J, Λ₀)` is transversal (Definition 15.2.1), from `P1InpNF` and
  `P1OriNodalOnto`;
* **`p1ori_isInGeneralPosition`**: `(∂̄_J, Λ₀)` is in general position (Definition 15.3.5), from
  the same hypotheses.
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

/-! ## 1. Generic facts -/

section Sigma

open StrongBundle

universe u

variable {ι : Type*} {X : ι → Type u} [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
  [∀ i, ParacompactSpace (X i)] {PX : ∀ i, MPolyfold (X i)}
  {Y : ι → Type u} [∀ i, TopologicalSpace (Y i)] [∀ i, T2Space (Y i)]
  [∀ i, ParacompactSpace (Y i)] {p : ∀ i, Y i → X i}
  [∀ i x, AddCommGroup (p i ⁻¹' {x})] [∀ i x, Module ℝ (p i ⁻¹' {x})]
  {B : ∀ i, StrongBundle (PX i) (p i)}

/-- **`f'(x)` onto for a piece gives `f'(i, x)` onto for the disjoint union**, in the pushed
chart. -/
theorem p1ori_isLinSurjAt_sigmaSection (g : ∀ i, X i → Y i) {i : ι} {x : X i}
    (h : (B i).IsLinSurjAt (g i) x) :
    (StrongBundle.sigma B).IsLinSurjAt (sigmaSection g) (⟨i, x⟩ : Σ i, X i) := by
  obtain ⟨c, hc, hxV, z, hz, hk⟩ := h
  refine ⟨c.sigmaPush (B i).continuous, isChart_sigmaPush hc, ⟨x, hxV, rfl⟩, z, ?_, ?_⟩
  · change _ = MPolyfold.sigmaChart i c.φ ⟨i, x⟩
    rw [MPolyfold.sigmaChart_apply]; exact hz
  · intro k hk'
    have e : (c.sigmaPush (B i).continuous).φ ⟨i, x⟩ = c.φ x := MPolyfold.sigmaChart_apply _ _ _
    rw [e] at hk'
    change ∃ v, linAt c.U c.R ((c.sigmaPush (B i).continuous).principal (sigmaSection g)) z v = k
    rw [principal_sigmaPush]
    exact hk k hk'

end Sigma

section Reduced

open MPolyfold

universe u

variable {A : SEP.{u}} {f : A.Obj → A.W} {Λ : A.W → ℚ≥0}

/-- **General position at a point from onto and a chart with `C = E₀`** (Definition 15.3.5): in
such a chart the reduced tangent space is the tangent space. -/
theorem p1ori_reducedOnto_of_chartUniv {x : A.X.PObj.Level 1} (hon : IsOntoAtLevel f Λ x)
    (hC : ∃ c : StrongBundleChart A.X.PObj A.P, A.B.IsChart c ∧
      A.X.PObj.levelVal 1 x ∈ c.φ.source ∧ c.φ.model.C = univ) :
    IsReducedOntoAtLevel f Λ x := by
  intro L hL ψ hψ hxψ k' V' T' hT'
  obtain ⟨c, -, hx, hCu⟩ := hC
  obtain ⟨k, V, Tp, hT⟩ := c.φ.model.isPartialQuadrant
  have e := reducedTangentFiber_eq (hφ := c.isChart) (hx := hx) (T := Tp) (hψ := hψ)
    (hx' := hxψ) (T' := T') hT hT'
  rw [← e]
  intro w
  obtain ⟨α, hα⟩ := hon L hL w
  exact ⟨⟨α, AffOrient.mem_reducedTangentFiber_of_C_univ c.isChart hx Tp hT hCu α⟩, hα⟩

end Reduced

/-! ## 2. The zeros of the smooth chart -/

section Model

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

/-- **The piece of `F = ∂̄_J` on the chart `i`** is `x ↦ lift_x(g_i(x))` (`mb_dbarPiece_eq`). -/
theorem p1ori_piece_eq (i : (CV).ι) :
    dbarPiece (FB) (H39) (IV) (HD) (CV) i =
      fun z => (p1gbAllB N i.down).lift z (p1gbAllG N i.down z) :=
  mb_dbarPiece_eq (p1gb_hcov D In h322) hT.choose (p1gb_hG D In h322) (p1gb_memS D In h322)
    hT.choose_spec.1 (p1gbLabel D) (p1gbAllG N) hT.choose_spec.2 (C0).hz0 (C0).hz1 k' δ' i

/-- `F` is the family of its pieces on `X_Ψ = Σ_i O_i`. -/
theorem p1ori_F_eq :
    FF = StrongBundle.sigmaSection fun i => dbarPiece (FB) (H39) (IV) (HD) (CV) i :=
  eq_sigmaSection_pieces (p := fun i => ((CV).Ψ i).1.p) (FF)
    (isSection_modelSection (ofProposition_3_39 (FB) (H39)) (CV).Ψ ((IV).dbar (HD)))

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **`f'(sm, (p, 0))` is onto** (`p1Mz_isLinSurjAt` on the summand of `Ψ_sm`). -/
theorem p1ori_isLinSurjAt_sm (p : p1Conf3) :
    (SA).B.IsLinSurjAt (FF) (⟨ULift.up .sm, p1inpSm D p⟩ : (SA).Obj) := by
  change (StrongBundle.sigma fun i => ((CV).Ψ i).1.B).IsLinSurjAt (FF) ⟨ULift.up .sm, _⟩
  rw [p1ori_F_eq D In h322 N hT k' δ']
  apply p1ori_isLinSurjAt_sigmaSection
  erw [p1ori_piece_eq D In h322 N hT k' δ']
  exact p1Mz_isLinSurjAt D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d D.hδs p

/-- `(sm, (p, 0))` is a zero of `F`. -/
theorem p1ori_zero_sm (p : p1Conf3) :
    (FF) (⟨ULift.up .sm, p1inpSm D p⟩ : (SA).Obj) =
      fiberZero (SA).P (⟨ULift.up .sm, p1inpSm D p⟩ : (SA).Obj) :=
  (p1inp_zero_iff D In h322 N hT k' δ' _).2 (p1inp_sm_zero D In h322 p)

/-- **`T(F, Λ₀)` is onto at `(sm, (p, 0))`** (Definition 15.2.1). -/
theorem p1ori_onto_sm (p : p1Conf3)
    (hx1 : (⟨ULift.up .sm, p1inpSm D p⟩ : (SA).Obj) ∈ (SA).X.PObj.levelSet 1) :
    IsOntoAtLevel (FF) (zeroMultisection (SA)) ((SA).X.PObj.levelMk 1 _ hx1) := by
  exact t4zm_isOntoAtLevel_of_isLinSurjAt (dbarFunctor_mem_fredholm (CR))
    (p1ori_zero_sm D In h322 N hT k' δ' p) (p1ori_isLinSurjAt_sm D In h322 N hT k' δ' p)

/-- **A chart of the model with `C = E₀` at `(sm, (p, 0))`**: the chart `p1OrC p` of the
summand. -/
theorem p1ori_chartUniv_sm (p : p1Conf3) :
    ∃ c : StrongBundleChart (SA).X.PObj (SA).P, (SA).B.IsChart c ∧
      (⟨ULift.up .sm, p1inpSm D p⟩ : (SA).Obj) ∈ c.φ.source ∧ c.φ.model.C = univ :=
  t4zm_model_chartUniv (Fb := FB) (h339 := H39) (c := CV) (i := ULift.up .sm)
    ⟨p1OrC D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d p,
      p1OrC_isChart D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d p,
      mem_p1SmChart_source D.hAs D.δs D.h0s D.hmonos D.rSm_pos (p1inpSm D p),
      p1SmChart_model_C D.hAs D.δs D.h0s D.hmonos D.rSm_pos p⟩

/-- **`(F, Λ₀)` is in general position at `(sm, (p, 0))`** (Definition 15.3.5 at one point). -/
theorem p1ori_gpAt_sm (p : p1Conf3) :
    IsInGeneralPositionAt (FF) (zeroMultisection (SA))
      (⟨ULift.up .sm, p1inpSm D p⟩ : (SA).Obj) := by
  have hpos : 0 < zeroMultisection (SA) ((FF) (⟨ULift.up .sm, p1inpSm D p⟩ : (SA).Obj)) := by
    rw [p1ori_zero_sm D In h322 N hT k' δ' p]
    exact (zeroMultisection_pos_iff _).2 rfl
  have hx1 := mem_levelSet_one_of_pos (dbarFunctor_mem_fredholm (CR))
    (isScPlusMultisection_zeroMultisection _) hpos
  exact ⟨hx1, p1ori_reducedOnto_of_chartUniv (p1ori_onto_sm D In h322 N hT k' δ' p hx1)
    (p1ori_chartUniv_sm D In h322 N hT p)⟩

/-- `p1ori_onto_sm` at a point equal to `(sm, (p, 0))`. -/
theorem p1ori_onto_eq (p : p1Conf3) {y : (SA).Obj} (hy : y = ⟨ULift.up .sm, p1inpSm D p⟩)
    (hy1 : y ∈ (SA).X.PObj.levelSet 1) :
    IsOntoAtLevel (FF) (zeroMultisection (SA)) ((SA).X.PObj.levelMk 1 y hy1) := by
  subst hy
  exact p1ori_onto_sm D In h322 N hT k' δ' p hy1

/-- `p1ori_gpAt_sm` at a point equal to `(sm, (p, 0))`. -/
theorem p1ori_gpAt_eq (p : p1Conf3) {y : (SA).Obj} (hy : y = ⟨ULift.up .sm, p1inpSm D p⟩) :
    IsInGeneralPositionAt (FF) (zeroMultisection (SA)) y := by
  subst hy
  exact p1ori_gpAt_sm D In h322 N hT k' δ' p

/-- **A zero in the smooth normal form `P1ClsSmNF p` is the target of a morphism of the model
from `(sm, (p, 0))`**: the labels are isomorphic (`p1cls_iso_sm`), so the classes agree
(`p1cls_pi_eq_of_iso`). -/
theorem p1ori_mor_of_smNF {x : (SA).Obj} {p : p1Conf3} (hp : P1ClsSmNF (LB x) p) :
    ∃ φ : (SA).Mor, (SA).X.src φ = ⟨ULift.up .sm, p1inpSm D p⟩ ∧ (SA).X.tgt φ = x := by
  have h : (SA).X.π (⟨ULift.up .sm, p1inpSm D p⟩ : (SA).Obj) = (SA).X.π x := by
    refine p1cls_pi_eq_of_iso (p1inp_labelReflIso D) ?_
    change Nonempty (((p1g2Psi D .sm).obj (p1inpSm D p)).1.Iso (LB x))
    exact p1cls_iso_sm (p1inp_sm_nf D p) hp
  exact (GroupoidStr.π_eq_π_iff _).1 h

end Model

/-! ## 3. The nodal zeros -/

section Nodal

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {In : P1G2TransIn D}
  {h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)}

/-- **The linearization of the nodal sections is onto at their zeros outside the smooth normal
form** (the ghost-bubble zeros at `a = 0` on `N_{s,j}` and the zeros over the small diagonal on
`T_j`, `C_{s,j}`): at every smooth zero `x` of `g_i` on a nodal chart `i` whose stable map is not
a Möbius map with three distinct marked points, there is a surjective filling of
`z ↦ lift_z(g_i z)` (`T4zmFillerOnto`: a chart centred at `x` with `C = E₀` and a filling with
onto derivative). -/
def P1OriNodalOnto (N : P1GBNodal D In h322) : Prop :=
  ∀ i, i ≠ P1GIdx.sm → ∀ x ∈ (p1gbΨ D In h322 i).P.smoothSet, N.g i x = 0 →
    (∀ p, ¬ P1ClsSmNF ((p1g2Psi D i).obj x).1 p) →
      T4zmFillerOnto (N.B i).B (fun z => (N.B i).lift z (N.g i z)) x

/-- **`P1OriNodalOnto` can be met**: on a family with no nodal chart it holds. -/
theorem p1oriNodalOnto_nil {D : P1GData2 0 0 0} {In : P1G2TransIn D}
    {h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)} (N : P1GBNodal D In h322) :
    P1OriNodalOnto N := by
  intro i hi
  cases i with
  | sm => exact absurd rfl hi
  | N s j => exact j.elim0
  | T j => exact j.elim0
  | C s j => exact j.elim0

end Nodal

/-! ## 4. Transversality and general position -/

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

/-- On a nodal chart, `P1OriNodalOnto` reads in the data `p1gbAllB`, `p1gbAllG`. -/
theorem p1ori_nodal_all (hnod : P1OriNodalOnto N) (i : P1GIdx nN nT nC) (hi : i ≠ .sm)
    (x : (p1gbΨ D In h322 i).O) (hs : x ∈ (p1gbΨ D In h322 i).P.smoothSet)
    (h0 : p1gbAllG N i x = 0) (hnf : ∀ p, ¬ P1ClsSmNF ((p1g2Psi D i).obj x).1 p) :
    T4zmFillerOnto (p1gbAllB N i).B (fun z => (p1gbAllB N i).lift z (p1gbAllG N i z)) x := by
  cases i with
  | sm => exact absurd rfl hi
  | N s j => exact hnod _ hi x hs h0 hnf
  | T j => exact hnod _ hi x hs h0 hnf
  | C s j => exact hnod _ hi x hs h0 hnf

/-- **The zeros of `F`**: every smooth zero is the target of a morphism from a zero
`(sm, (p, 0))`, or `F` has a surjective filling there. -/
theorem p1ori_zero_cases (hnf : P1InpNF D In h322 N hT k' δ') (hnod : P1OriNodalOnto N)
    (x : (SA).Obj) (hx : x ∈ ZS) (hs : x ∈ (SA).X.PObj.smoothSet) :
    (∃ (φ : (SA).Mor) (p : p1Conf3), (SA).X.src φ = ⟨ULift.up .sm, p1inpSm D p⟩ ∧
      (SA).X.tgt φ = x) ∨ T4zmFillerOnto (SA).B (FF) x := by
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
      -- on the smooth chart the marked values are distinct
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
    refine t4zm_model_fillerOnto (p1ori_piece_eq D In h322 N hT k' δ' ⟨i⟩) ?_
    exact p1ori_nodal_all D In h322 N hnod i hi z (t4zm_model_smooth hs) h0 hsm

/-- **`(∂̄_J, Λ₀)` is transversal on the model** (Definition 15.2.1), from the normal forms of
the zeros and `P1OriNodalOnto`: at `(sm, (p, 0))` the linearization is onto, it is carried along
morphisms to the zeros in the smooth normal form (Theorem 15.1.1), and the other zeros have a
surjective filling. -/
theorem p1ori_isTransversal (hnf : P1InpNF D In h322 N hT k' δ') (hnod : P1OriNodalOnto N) :
    IsTransversal (A := SA) (FF) (zeroMultisection (SA)) := by
  have hft := (memoir_theorem_1_11 (p1g2TF D) (p1g2LF D) (FB) (H39) (IV) (HD) (CV) (CR)).1
  have hf := dbarFunctor_mem_fredholm (CR)
  refine t4zm_isTransversal_of hft fun x hpos hs hx1 => ?_
  have hx : x ∈ ZS := t4zm_zero_of_pos hf.1.1.1 hpos
  rcases p1ori_zero_cases D In h322 N hT k' δ' hnf hnod x hx hs with ⟨φ, p, hsrc, htgt⟩ | hfo
  · subst htgt
    exact t4zm_onto_tgt hf hft φ hpos
      (fun _ hx1' => p1ori_onto_eq D In h322 N hT k' δ' p hsrc hx1') hx1
  · exact t4zm_onto_of_fillerOnto hf hx1 hpos hfo

/-- **`(∂̄_J, Λ₀)` is in general position on the model** (Definition 15.3.5), from the normal
forms of the zeros and `P1OriNodalOnto`: at `(sm, (p, 0))` the chart `p1OrC p` has `C = E₀`, general
position is carried along morphisms (`isInGeneralPositionAt_of_mor`), and a surjective filling
comes with a chart with `C = E₀`. -/
theorem p1ori_isInGeneralPosition (hnf : P1InpNF D In h322 N hT k' δ')
    (hnod : P1OriNodalOnto N) :
    IsInGeneralPosition (SA) (FF) (zeroMultisection (SA)) := by
  have hft := (memoir_theorem_1_11 (p1g2TF D) (p1g2LF D) (FB) (H39) (IV) (HD) (CV) (CR)).1
  have hf := dbarFunctor_mem_fredholm (CR)
  have hΛ := isScPlusMultisection_zeroMultisection (SA)
  refine (isInGeneralPosition_iff_forall_at hf hΛ).2 fun x hpos => ?_
  have hx : x ∈ ZS := t4zm_zero_of_pos hf.1.1.1 hpos
  have hs := mem_smoothSet_of_pos hft hΛ hpos
  rcases p1ori_zero_cases D In h322 N hT k' δ' hnf hnod x hx hs with ⟨φ, p, hsrc, htgt⟩ | hfo
  · subst htgt
    exact isInGeneralPositionAt_of_mor hf hΛ φ (p1ori_gpAt_eq D In h322 N hT k' δ' p hsrc)
  · have hx1 := mem_levelSet_one_of_pos hf hΛ hpos
    refine ⟨hx1, p1ori_reducedOnto_of_chartUniv (t4zm_onto_of_fillerOnto hf hx1 hpos hfo) ?_⟩
    obtain ⟨c, hc, hxV, -, hC, -⟩ := hfo
    exact ⟨c, hc, hxV, hC⟩

end Final

end GWMemoir
