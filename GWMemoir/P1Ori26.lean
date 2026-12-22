import GWMemoir.P1Ori25

/-!
# A complex linear member of `Lin(f, x)` at every smooth point of the smooth chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(p. 101), read through the 2021 book, Definition 6.2.1, for `Z̄_{0,3}(ℙ¹, [ℙ¹])` and the smooth
chart `O_sm = Conf₃ × B_r`.

* **`p1ok_mem_linSet`**: an operator `T_xX → Y_x` which is `f̂'(z)` plus an sc-operator into `F¹`
  belongs to `Lin(f, x)`; no sc⁺-section enters the statement.
* `p1okRT`, `p1okRK`, `p1okRD`: operators of the model spaces `E₀`, `F₀` on `T_xX`, `Y_x`, for a
  chart point with `T_xX = E₀`, `Y_x = F₀`.
* `p1okX0 x = ξ` for `x = (p, ξ) ∈ O_sm`; at the smooth points of `O_sm`, in the chart `p1OrC q`:
  **`p1okTp`** (`J_T = j ⊕ C_ξ⁻¹ j C_ξ`), **`p1okKp`** (`J_K ζ = j ∘ ζ = -ζ ∘ j`), **`p1okDp`**
  (`D_ξ = D f_id(0) ∘ C_ξ ∘ P`);
* **`p1okDp_mem`**: `D_ξ ∈ Lin(f, x)`; **`p1okDp_J`**: `D_ξ J_T = J_K D_ξ`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle

noncomputable section

namespace GWMemoir

universe u v

/-! ## 1. Membership in `Lin(f, x)` -/

section Gen

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y} {x : X} (p : ChartPoint B x)

/-- The difference of two sc-operators is an sc-operator. -/
theorem p1ok_isScOperator_sub {E F : ScBanach} {S T : E 0 →L[ℝ] F 0} (hS : IsScOperator S)
    (hT : IsScOperator T) : IsScOperator (S - T) := fun m => by
  obtain ⟨Sm, hSm⟩ := hS m
  obtain ⟨Tm, hTm⟩ := hT m
  exact ⟨Sm - Tm, fun x => by simp [hSm, hTm]⟩

/-- **An operator `T_xX → Y_x` of the form `f̂'(z) + ι ∘ D`**, `D : E → F¹` an sc-operator, belongs
to `Lin(f, x)`. -/
theorem p1ok_mem_linSet (hf : B.IsScFredholmSection f) (hx : x ∈ PX.smoothSet)
    (hsec : B.HasScPlusSectionsThrough) {L : ↥p.T →L[ℝ] ↥p.K}
    {D : p.c.φ.model.E 0 →L[ℝ] p.c.F.shift 0}
    (hD : IsScOperator (E := p.c.φ.model.E) (F := p.c.F.shift) D)
    (hL : ∀ v : p.T, (L v : p.c.F 0) =
      scDeriv p.c.U (p.c.principal f ∘ r p.c.R) p.z v + p.c.F.toBase 1 (D v)) :
    L ∈ p.linSet f := by
  obtain ⟨-, s, hs, hz, -⟩ := p.linSet_nonempty hf hx hsec
  have hfs := hf.isScSmooth
  have hg := hfs.sectionAdd hs
  have hlift : IsScSmooth (F := p.c.F.shift) p.c.U (p.c.principalLift s ∘ r p.c.R) :=
    (((hs.isScSmoothRetractMap_one p.isChart).comp_isScSmooth
      (p.c.isRetraction.baseRetraction p.c.relOpen) p.c.base_retract).snd
      p.c.relOpen.isScDomain).congr p.c.relOpen.isScDomain fun _ _ => rfl
  have hder : ∀ v, scDeriv p.c.U (p.c.principal (sectionAdd P f s) ∘ r p.c.R) p.z v =
      scDeriv p.c.U (p.c.principal f ∘ r p.c.R) p.z v +
        p.c.F.toBase 1 (scDeriv (F := p.c.F.shift) p.c.U (p.c.principalLift s ∘ r p.c.R) p.z v) :=
    scDeriv_add_toBase_one_apply p.c.relOpen (hfs.isSc1_principal_comp_r p.isChart)
      (hg.isSc1_principal_comp_r p.isChart) hlift.isSc1 (fun u hu => by
        have hO := p.c.r_mem_O hu
        simp only [Function.comp_apply]
        rw [p.c.principal_sectionAdd hfs.1 hs.1 hO, hs.toBase_principalLift p.isChart hO])
      p.mem_U
  set D₁ := scDeriv (F := p.c.F.shift) p.c.U (p.c.principalLift s ∘ r p.c.R) p.z with hD₁
  have hD₁op : IsScOperator (E := p.c.φ.model.E) (F := p.c.F.shift) D₁ :=
    hlift.isSc1.isSc1With_scDeriv.scOperator_deriv p.mem_U (p.z_mem_smoothLvl hx)
  have hsum : ∀ v : p.T, (L v : p.c.F 0) =
      scDeriv p.c.U (p.c.principal (sectionAdd P f s) ∘ r p.c.R) p.z v +
        p.c.F.toBase 1 ((D - D₁) v) := fun v => by
    rw [hL, hder, sub_apply, map_sub]
    abel
  have hDK : ∀ v ∈ p.T, p.c.F.toBase 1 ((D - D₁) v) ∈ p.K := fun v hv => by
    have h := sub_mem (L ⟨v, hv⟩).2 (p.scDeriv_mem_K hg hz v)
    rwa [show (L ⟨v, hv⟩ : p.c.F 0) - _ = _ from sub_eq_of_eq_add' (hsum ⟨v, hv⟩)] at h
  let b : ↥p.T →L[ℝ] ↥p.K :=
    (((p.c.F.toBase 1).comp (D - D₁)).comp p.T.subtypeL).codRestrict p.K fun v => hDK v v.2
  exact ⟨s, hs, hz, b, p.isScPlusOp_of_shift (p.isScSubspace_T hx) (p.isScSubspace_K hx)
    (p1ok_isScOperator_sub hD hD₁op) hDK (fun v => rfl), fun v => hsum v⟩

variable (hT : ∀ v, v ∈ p.T) (hK : ∀ k, k ∈ p.K)

/-- An operator of `E₀` on `T_xX = E₀`. -/
def p1okRT (J : p.c.φ.model.E 0 →L[ℝ] p.c.φ.model.E 0) : ↥p.T →L[ℝ] ↥p.T :=
  (J.comp p.T.subtypeL).codRestrict p.T fun _ => hT _

/-- An operator of `F₀` on `Y_x = F₀`. -/
def p1okRK (J : p.c.F 0 →L[ℝ] p.c.F 0) : ↥p.K →L[ℝ] ↥p.K :=
  (J.comp p.K.subtypeL).codRestrict p.K fun _ => hK _

/-- An operator `E₀ → F₀` on `T_xX = E₀` with values in `Y_x = F₀`. -/
def p1okRD (D : p.c.φ.model.E 0 →L[ℝ] p.c.F 0) : ↥p.T →L[ℝ] ↥p.K :=
  (D.comp p.T.subtypeL).codRestrict p.K fun _ => hK _

theorem p1okRT_coe (J) (v : p.T) : (p1okRT p hT J v : p.c.φ.model.E 0) = J v := rfl

theorem p1okRK_coe (J) (v : p.K) : (p1okRK p hK J v : p.c.F 0) = J v := rfl

theorem p1okRD_coe (D) (v : p.T) : (p1okRD p hK D v : p.c.F 0) = D v := rfl

theorem p1okRT_sq {J : p.c.φ.model.E 0 →L[ℝ] p.c.φ.model.E 0} (h : ∀ v, J (J v) = -v) (v : p.T) :
    p1okRT p hT J (p1okRT p hT J v) = -v := Subtype.ext (h v)

theorem p1okRK_sq {J : p.c.F 0 →L[ℝ] p.c.F 0} (h : ∀ v, J (J v) = -v) (v : p.K) :
    p1okRK p hK J (p1okRK p hK J v) = -v := Subtype.ext (h v)

end Gen

/-! ## 2. The smooth points of `O_sm` -/

section Sm

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {r : ℝ} (hr : 0 < r)
  (hrR : r ≤ p1SmRad hA δ h0 hmono) (d : ℝ) (hδ : 0 < δ 0) (hrS : r ≤ s2RegRad A)

local notation "ΨS" => p1SmUnif hA δ h0 hmono hr hrR d

/-- The section `ξ` of `x = (p, ξ) ∈ O_sm`, in the section space. -/
def p1okX0 (x : p1SmO hA δ h0 hmono r) : (s2SecSc hA δ h0 hmono) 0 := x.2.down.1.1

theorem p1okX0_eq (q : p1Conf3) (x : p1SmO hA δ h0 hmono r) :
    p1SmP hA δ h0 hmono 0 (p1SmChart hA δ h0 hmono hr q x) = p1okX0 hA δ h0 hmono x := rfl

theorem p1okX0_mz (p : p1Conf3) :
    p1okX0 hA δ h0 hmono (p1Mz hA δ h0 hmono hr p) = 0 := rfl

variable {x : p1SmO hA δ h0 hmono r}

theorem p1okX0_norm : ‖(p1okX0 hA δ h0 hmono x).1‖ < r :=
  mem_ball_zero_iff.1 x.2.down.2

include hrS in
theorem p1okX0_eta : ‖(p1okX0 hA δ h0 hmono x).1‖ < s2EtaRad jStd A :=
  (p1okX0_norm hA δ h0 hmono).trans_le (hrS.trans (min_le_left _ _))

include hrS in
theorem p1okX0_ball : p1okX0 hA δ h0 hmono x ∈ ball 0 (s2Rad jStd A) :=
  mem_ball_zero_iff.2 ((p1okX0_eta hA δ h0 hmono hrS).trans_le (s2EtaRad_le _ _))

theorem p1okX0_smooth (hs : x ∈ (ΨS).P.smoothSet) :
    p1okX0 hA δ h0 hmono x ∈ (s2SecSc hA δ h0 hmono).smooth := by
  have h := (MPolyfold.mem_smoothSet_iff (p1SmChart_isChart hA δ h0 hmono hr x.1)
    (mem_p1SmChart_source hA δ h0 hmono hr x)).1 hs
  rw [ScScale.mem_smooth_iff] at h ⊢
  intro m
  obtain ⟨w, hw⟩ := h m
  exact ⟨p1SmP hA δ h0 hmono m w, ((p1SmP hA δ h0 hmono).toBase_comm m w).trans
    (congrArg (p1SmP hA δ h0 hmono 0) hw)⟩

theorem p1ok_negJF_sq (v : (s2FibSc jStd hA δ h0 hmono) 0) :
    (-p1ordJF δ h0 hmono hA) ((-p1ordJF δ h0 hmono hA) v) = -v := by
  rw [neg_apply, neg_apply, map_neg, neg_neg]
  exact p1ordJF_sq δ h0 hmono hA v

/-- The chart point of `p1OrC q` over the smooth point `x`. -/
abbrev p1okPt (q : p1Conf3) (hq : x ∈ (p1SmChart hA δ h0 hmono hr q).source)
    (hs : x ∈ (ΨS).P.smoothSet) : ChartPoint (p1OrBun hA δ h0 hmono hr hrR d) x :=
  chartPtOf (p1OrC hA δ h0 hmono hr hrR d q) (p1OrC_isChart hA δ h0 hmono hr hrR d q) hq hs

variable (q : p1Conf3) (hq : x ∈ (p1SmChart hA δ h0 hmono hr q).source)
  (hs : x ∈ (p1SmUnif hA δ h0 hmono hr hrR d).P.smoothSet)

local notation "PT" => p1okPt hA δ h0 hmono hr hrR d q hq hs

theorem p1okPt_T : ∀ v : (PT).c.φ.model.E 0, v ∈ (PT).T := fun v =>
  p1OrC_mem_T hA δ h0 hmono hr hrR d q (PT).mem_U v

theorem p1okPt_K : ∀ k : (PT).c.F 0, k ∈ (PT).K := fun k => ⟨k, rfl⟩

local notation "HX" => p1okX0_smooth hA δ h0 hmono hr hrR d hs
local notation "HN" => p1okX0_eta hA δ h0 hmono hrS (x := x)

/-- **`J_T = j ⊕ C_ξ⁻¹ j C_ξ`** on `T_x O_sm`, `x = (p, ξ)`, in the chart `p1OrC q`. -/
def p1okTp : ↥(PT).T →L[ℝ] ↥(PT).T :=
  p1okRT (PT) (p1okPt_T hA δ h0 hmono hr hrR d q hq hs) (p1okJT hA δ h0 hmono (HX) (HN) q)

/-- **`J_K ζ = -ζ ∘ j = j ∘ ζ`** on the fibre over `x`, in the chart `p1OrC q`. -/
def p1okKp : ↥(PT).K →L[ℝ] ↥(PT).K :=
  p1okRK (PT) (p1okPt_K hA δ h0 hmono hr hrR d q hq hs) (-p1ordJF δ h0 hmono hA)

/-- **`D_ξ = D f_id(0) ∘ C_ξ ∘ P`** from `T_x O_sm` to the fibre over `x`. -/
def p1okDp : ↥(PT).T →L[ℝ] ↥(PT).K :=
  p1okRD (PT) (p1okPt_K hA δ h0 hmono hr hrR d q hq hs) (p1okDD hA G δ h0 hmono (HX) (HN))

theorem p1okTp_sq (v) : p1okTp hA δ h0 hmono hr hrR d hrS q hq hs
    (p1okTp hA δ h0 hmono hr hrR d hrS q hq hs v) = -v :=
  p1okRT_sq _ _ (p1okJT_sq hA δ h0 hmono (HX) (HN) q) v

theorem p1okKp_sq (k) : p1okKp hA δ h0 hmono hr hrR d q hq hs
    (p1okKp hA δ h0 hmono hr hrR d q hq hs k) = -k :=
  p1okRK_sq _ _ (p1ok_negJF_sq hA δ h0 hmono) k

/-- **`D_ξ` is complex linear.** -/
theorem p1okDp_J (v) : p1okDp hA G δ h0 hmono hr hrR d hrS q hq hs
      (p1okTp hA δ h0 hmono hr hrR d hrS q hq hs v) =
    p1okKp hA δ h0 hmono hr hrR d q hq hs (p1okDp hA G δ h0 hmono hr hrR d hrS q hq hs v) :=
  Subtype.ext (p1okDD_J hA G δ h0 hmono (HX) (HN) q v.1)

include hδ in
/-- **`D_ξ ∈ Lin(f, x)`** at every smooth point `x = (p, ξ)` of `O_sm`. -/
theorem p1okDp_mem : p1okDp hA G δ h0 hmono hr hrR d hrS q hq hs ∈
    (PT).linSet (p1OrSec hA G δ h0 hmono hr hrR d) := by
  have hb : p1okX0 hA δ h0 hmono x ∈ ball 0 (s2Rad jStd A) := p1okX0_ball hA δ h0 hmono hrS
  obtain ⟨S, hS⟩ := p1okC_scPlus hA G δ h0 hmono (HX) (HN) hb
  have hgs := p1OrC_isScSmooth hA G δ h0 hmono hr hrR d q
  have heq : EqOn (p1SmF hA G δ h0 hmono)
      ((p1OrC hA δ h0 hmono hr hrR d q).principal (p1OrSec hA G δ h0 hmono hr hrR d) ∘
        StrongRetr.r (p1OrC hA δ h0 hmono hr hrR d q).R)
      (p1OrC hA δ h0 hmono hr hrR d q).U := fun u hu =>
    (p1OrC_principal hA G δ h0 hmono hr hrR d q hu).symm
  have h1 : IsSc1 (p1OrC hA δ h0 hmono hr hrR d q).U
      ((p1OrC hA δ h0 hmono hr hrR d q).principal (p1OrSec hA G δ h0 hmono hr hrR d) ∘
        StrongRetr.r (p1OrC hA δ h0 hmono hr hrR d q).R) := (hgs 1).isSc1.congr heq
  have hz : (p1SmX hA δ h0 hmono).toBase 1 (PT).z = p1SmChart hA δ h0 hmono hr q x :=
    (PT).toBase_z
  have hbz : p1SmP hA δ h0 hmono 0 ((p1SmX hA δ h0 hmono).toBase 1 (PT).z) =
      p1okX0 hA δ h0 hmono x := (congrArg _ hz).trans (p1okX0_eq hA δ h0 hmono hr q x)
  have hFd : HasFDerivAt (p1SmF hA G δ h0 hmono)
      ((s2DFv jStd hA G δ h0 hmono hb).comp (p1SmP hA δ h0 hmono 0))
      ((p1SmX hA δ h0 hmono).toBase 1 (PT).z) := by
    have h2 : ∀ y, y = p1okX0 hA δ h0 hmono x → HasFDerivAt (s2F jStd hA G δ h0 hmono)
        (s2DFv jStd hA G δ h0 hmono hb) y := by
      rintro _ rfl
      exact hasFDerivAt_s2F_at jStd hA G δ h0 hmono hb
    have h3 := (h2 _ hbz).comp ((p1SmX hA δ h0 hmono).toBase 1 (PT).z)
      (p1SmP hA δ h0 hmono 0).hasFDerivAt
    exact h3
  have key : scDeriv (p1OrC hA δ h0 hmono hr hrR d q).U
      ((p1OrC hA δ h0 hmono hr hrR d q).principal (p1OrSec hA G δ h0 hmono hr hrR d) ∘
        StrongRetr.r (p1OrC hA δ h0 hmono hr hrR d q).R) (PT).z =
      (s2DFv jStd hA G δ h0 hmono hb).comp (p1SmP hA δ h0 hmono 0) :=
    (scDeriv_eq_of_eqOn_relOpen (p1OrC hA δ h0 hmono hr hrR d q).relOpen h1 (hgs 1).isSc1
      subset_rfl subset_rfl (fun u hu => (heq hu).symm) (PT).mem_U).trans
      (scDeriv_eq_of_hasFDerivAt (p1OrC hA δ h0 hmono hr hrR d q).relOpen (hgs 1).isSc1
        (PT).mem_U hFd)
  refine p1ok_mem_linSet (PT)
    (p1Or_fredholmTame hA G δ h0 hmono hr hrR d hδ hrS).toIsScFredholmSection hs
    (p1Or_bump hA δ h0 hmono hr hrR d).hasScPlusSectionsThrough
    (D := (S.comp (p1SmP hA δ h0 hmono) : ScOperator _ _) 0)
    ((S.comp (p1SmP hA δ h0 hmono) : ScOperator _ _).isScOperator) fun v => ?_
  refine (hS (p1SmP hA δ h0 hmono 0 v.1)).trans ?_
  refine congrArg₂ (· + ·) (DFunLike.congr_fun key v.1).symm ?_
  rfl

end Sm

end GWMemoir
