import GWMemoir.P1Ori42

/-!
# The orientation of the nodal charts from the evaluations

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(p. 101: the natural orientation) and Theorem 1.12 (p. 9), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

* **`p1ol_evSm`**: on `O_sm` the structure `j ⊕ C_ξ⁻¹ j C_ξ` is the one of the evaluations;
* **`p1ol_nodal_of_evLoc`**: so `P1okNodal` follows from `P1olEvLoc`, the local data at the smooth
  glued points of the nodal charts;
* `P1olEvIn F`: `P1olEvLoc` for a finite family of charts;
* **`p1ol_small_ori`**: the orientation input `P1fbOri` for families of small size from `P1olEvIn`
  for families of small size.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint
open Polyfold.GroupoidalCategory Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

universe u v

/-! ## 1. Evaluation structures carried along a local bundle isomorphism -/

section Pull

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {W : Type u} [TopologicalSpace W] [T2Space W] [ParacompactSpace W] {P : W → Obj}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle X.PObj P}
  {X' : Type u} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] {PX' : MPolyfold X'}
  {Y' : Type u} [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y'] {P' : Y' → X'}
  [∀ x, AddCommGroup (P' ⁻¹' {x})] [∀ x, Module ℝ (P' ⁻¹' {x})] {B' : StrongBundle PX' P'}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {S : Type}
  {U : Set Obj} {U' : Set X'} (Λ : StrongBundle.LocalIso B B' U U')

/-- **The structure of the evaluations is natural**: if `J` is the one of the functions `T'_z` at
`ϕ(a)`, then the operator carried along `Λ` is the one of `T_z = T'_z ∘ ϕ` at `a`. -/
theorem p1ol_isEv_pull {j : V → V → V} {T : S → Obj → V} {T' : S → X' → V} (hU : IsOpen U)
    (hT : ∀ z, ∀ b ∈ U, T z b = T' z (Λ.ϕ b)) {x' : X'} {a : Obj} (p : ChartPoint B' x')
    (hsub : p.c.φ.source ⊆ U') (ha : a ∈ U) (hϕ : Λ.ϕ a = x') (hs : a ∈ X.PObj.smoothSet)
    (JT : ↥p.T →L[ℝ] ↥p.T) (ex : ∀ z, ∃ L : ↥p.T → V, P1olEv p (T' z) L)
    (isJ : ∀ z (L : ↥p.T → V), P1olEv p (T' z) L → ∀ v, L (JT v) = j (T' z x') (L v))
    (sep : ∀ w w' : ↥p.T, (∀ z (L : ↥p.T → V), P1olEv p (T' z) L → L w = L w') → w = w') :
    P1olIsEv (B := B) j T a hs (p1okLT Λ p hsub ha hϕ (orPt B a hs) JT) := by
  set τ := (Λ.mpullPt p hsub ha hϕ).transferT (orPt B a hs) with hτ
  have key : ∀ z (L : ↥p.T → V), P1olEv p (T' z) L →
      P1olEv (orPt B a hs) (T z) fun w => L (τ.symm w) := fun z L hL => by
    have h1 := (hL.pull Λ hsub ha hϕ).congr_of hU ha (hT z)
    exact h1.transfer (orPt B a hs)
  refine ⟨fun z => ?_, fun w w' h => ?_, fun z L hL v => ?_⟩
  · obtain ⟨L, hL⟩ := ex z
    exact ⟨_, key z L hL⟩
  · exact τ.symm.injective (sep _ _ fun z L hL => h z _ (key z L hL))
  · obtain ⟨L₀, hL₀⟩ := ex z
    rw [hL.unique (key z L₀ hL₀), hT z a ha, hϕ]
    exact (congrArg L₀ (τ.symm_apply_apply (JT (τ.symm v)))).trans (isJ z L₀ hL₀ (τ.symm v))

end Pull

/-! ## 2. The smooth chart in the model -/

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

section Model

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)

local notation "MX" => p1ohMX D In h322 N hT
local notation "SM" => p1okSm D In h322 N hT

/-- `T_z(sm, (p, ξ)) = M_p(ex_z ξ(z))`. -/
theorem p1olT_sm (z : S2) (y : p1SmO D.hAs D.δs D.h0s D.hmonos D.rSm) :
    p1olT D In h322 N hT z ⟨ULift.up P1GIdx.sm, y⟩ = p1olSmT D.hAs D.δs D.h0s D.hmonos z y :=
  p1olEvS_eq (α := p1SmMap D.hAs D.δs D.h0s D.hmonos D.rSm_le D.d y)
    (NodalSurface.Iso.refl sphere3) z

theorem p1olT_sm_aux (z : S2) (y y' : p1SmO D.hAs D.δs D.h0s D.hmonos D.rSm) (h : y' = y) :
    p1olT D In h322 N hT z ⟨ULift.up P1GIdx.sm, y⟩ =
      p1olSmT D.hAs D.δs D.h0s D.hmonos z y' := by
  subst h
  exact p1olT_sm D In h322 N hT z y'

variable {N hT In h322} in
/-- The evaluations at a smooth point of `O_sm`, in the chart point `p1okPy`. -/
theorem p1olPy (y : p1SmO D.hAs D.δs D.h0s D.hmonos D.rSm)
    (hy : y ∈ (p1SmUnif D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d).P.smoothSet) :
    (∀ z, ∃ L : ↥(p1okPy D y hy).T → E3,
      P1olEv (p1okPy D y hy) (p1olSmT D.hAs D.δs D.h0s D.hmonos z) L) ∧
    (∀ z (L : ↥(p1okPy D y hy).T → E3),
      P1olEv (p1okPy D y hy) (p1olSmT D.hAs D.δs D.h0s D.hmonos z) L →
      ∀ v, L (p1okJTy D 1 y hy v) = crossL (p1olSmT D.hAs D.δs D.h0s D.hmonos z y) (L v)) ∧
    ∀ w w' : ↥(p1okPy D y hy).T, (∀ z (L : ↥(p1okPy D y hy).T → E3),
      P1olEv (p1okPy D y hy) (p1olSmT D.hAs D.δs D.h0s D.hmonos z) L → L w = L w') → w = w' :=
  ⟨fun z => (p1ol_sm_ev D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d y.1
      (mem_p1SmChart_source D.hAs D.δs D.h0s D.hmonos D.rSm_pos y) hy z).elim
        fun _ hM => ⟨_, hM.1⟩,
    fun z _ hL v => p1ol_sm_isJ D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d D.rSm_le_reg y.1
      (mem_p1SmChart_source D.hAs D.δs D.h0s D.hmonos D.rSm_pos y) hy z hL v,
    fun _ _ h => p1ol_sm_sep D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d D.rSm_le_reg y.1
      (mem_p1SmChart_source D.hAs D.δs D.h0s D.hmonos D.rSm_pos y) hy h⟩

variable (J : ∀ i (x : (p1gbΨ D In h322 i).O),
    (p1gbAllB N i).rep.L x →L[ℝ] (p1gbAllB N i).rep.L x)
  (hJ : ∀ y v, J .sm y v = -((1 : ℝ) • p1ordJL D In h322 y v))

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **On `O_sm` the complex structure `j ⊕ C_ξ⁻¹ j C_ξ` is the one of the evaluations.** -/
theorem p1ol_evSm : P1olEvSm D In h322 N hT k' δ' J hJ := by
  intro x hs hx
  have hys := ((p1oriL D In h322 N hT).mem_smoothSet_iff hx).1 hs
  have e : (p1okCxSm D In h322 N hT k' δ' J 1 (one_mul 1) hJ).JT x hs =
      p1okLT (p1oriL D In h322 N hT) (p1okPy D _ hys) (subset_univ _) hx rfl (orPt (MX).B x hs)
        (p1okJTy D 1 _ hys) :=
    p1okJTg_of (p1oriL D In h322 N hT) (p1okPy D) (p1okJTy D 1) hx hs
  rw [e]
  refine p1ol_isEv_pull (p1oriL D In h322 N hT) (T' := p1olSmT D.hAs D.δs D.h0s D.hmonos)
    (p1ok_isClopen_sm D In h322 N hT).2 ?_ (p1okPy D _ hys) (subset_univ _) hx rfl hs
    (p1okJTy D 1 _ hys) (fun z => ?_) (fun z L hL v => ?_) fun w w' h => ?_
  · rintro z _ ⟨y, rfl⟩
    exact p1olT_sm_aux D In h322 N hT z y _ (p1oriL_ϕ D In h322 N hT y)
  · exact (p1olPy D _ hys).1 z
  · exact (p1olPy D _ hys).2.1 z L hL v
  · exact (p1olPy D _ hys).2.2 w w' h

/-- **The orientation over the glued points of the nodal charts from local data for the
evaluations.** -/
theorem p1ol_nodal_of_evLoc (hM : P1ohMorK D In h322 N hT J)
    (hA : P1olEvLoc D In h322 N hT k' δ' J) :
    P1okNodal D In h322 N hT k' δ' (p1okCxSm D In h322 N hT k' δ' J 1 (one_mul 1) hJ) :=
  p1ol_nodal_of_ev D In h322 N hT k' δ' J hJ hM (p1ol_evSm D In h322 N hT k' δ' J hJ) hA

end Model

/-! ## 3. The covering families -/

p1ord_translate GWMemoir.p1ol_nodal_of_evLoc

section Fam

variable {F : P1FinFam} (H : P1fbIn F) (T : P1fbCoc H) (hTr : P1fbSpec H T) (k' : ℕ) (δ' : ℝ)

/-- The structures `ζ ↦ -ζ ∘ j` on the fibres of the nodal data of `F`. -/
abbrev p1olJF := p1okJF F H.NN H.NC H.TT H.TC H.CC (p1pq_nodZ_fin F H.NN H.NC H.TT H.TC H.CC)

/-- **Local data for the evaluations on `F`**: `P1olAt` at the smooth glued points of the nodal
charts. -/
abbrev P1olEvLocF : Prop :=
  p1ordT.P1olEvLoc F.D H.trans H.h322 H.nodal T hTr k' δ' (p1olJF H)

variable {k' δ'}

/-- **The orientation over the glued points of the nodal charts of `F` from the evaluations.** -/
theorem p1ol_nodalOr_of_ev (hT : P1fbCx H T) (hA : P1olEvLocF H T hTr k' δ') :
    P1fbNodalOr H T hTr k' δ' :=
  p1ordT.p1ol_nodal_of_evLoc F.D H.trans H.h322 H.nodal T hTr k' δ' (p1olJF H)
    (p1okJF_sm F H.NN H.NC H.TT H.TC H.CC (p1pq_nodZ_fin F H.NN H.NC H.TT H.TC H.CC))
    (p1okJF_mor F H.NN H.NC H.TT H.TC H.CC (p1pq_nodZ_fin F H.NN H.NC H.TT H.TC H.CC)
      T hTr hT) hA

end Fam

/-- **The evaluations of the glued stable maps of `F` carry local complex linear data.** -/
def P1olEvIn (F : P1FinFam) : Prop :=
  ∀ (H : P1fbIn F) (T : P1fbCoc H) (hTr : P1fbSpec H T), P1fbCx H T →
    ∃ (k' : ℕ) (δ' : ℝ), P1olEvLocF H T hTr k' δ'

theorem p1ol_ori_of_ev {F : P1FinFam} (h : P1olEvIn F) : P1fbOri F := fun H T hTr hT => by
  obtain ⟨k', δ', hA⟩ := h H T hTr hT
  exact ⟨k', δ', p1ol_nodalOr_of_ev H T hTr hT hA⟩

/-- **The orientation input for families of small size** follows from `P1olEvIn` for families of
small size. -/
theorem p1ol_small_ori (h : P1faSmall P1olEvIn) : P1faSmall P1fbOri :=
  h.mono fun _ => p1ol_ori_of_ev

end GWMemoir
