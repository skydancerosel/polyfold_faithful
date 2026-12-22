import GWMemoir.P1OrjB3
import GWMemoir.P1Ori28

/-!
# The complex linear operators at the smooth points of a smooth centre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.23 (1) and
4.25 (pp. 118–121), (4.2) (p. 102), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

Let `ξ` be a smooth point of the section space at the centre `u` with `‖ξ‖ < p1olbRad C`, and
`C_ξ = Γ⁻¹ ∘ D ex(u, ·)(ξ)`.  With `g : TS² ≅ u*TS²` and the linearization `D₀` at the identity we
take

  `L_ξ = K ∘ D₀ ∘ I ∘ C_ξ`,  `L_ξ v = g ∘ D₀(g⁻¹ C_ξ v)`.

* `p1olbEt`, `p1olbCz`: the smooth section represented by `ξ`, and `C_ξ` as an sc-isomorphism;
* `p1olbAl`, **`p1olbL`**, **`p1olbJ`**: `I ∘ C_ξ`, `L_ξ` and `J_ξ = (I C_ξ)⁻¹ j (I C_ξ)`;
* **`p1olbL_onto`** (`0 < δ₀`), `p1olbJ_sq`, **`p1olbL_J`** (`L_ξ J_ξ = -(L_ξ ·) ∘ j`);
* `p1olbJ_rep`: `C_ξ (J_ξ v) = j_u (C_ξ v)`;
* **`p1olbL_scPlus`**: `L_ξ - D f_u(ξ)` is an sc⁺-operator.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

section Pt

variable (C : P1ggCentre)

/-- Gluing data for the atlas at the identity. -/
def p1olbG0 : GlueData (p1olbA0 C) := (exists_glueData sphere3_chartsOnto (p1olbA0 C) rfl).some

/-- A smooth `ζ : S² → ℂ²` with `x₀` represented by `Ψ_u⁻¹ ζ`. -/
def p1olbZe {x₀ : C.W 0} (hx : x₀ ∈ C.W.smooth) : sphere3.S → C2 :=
  (S2DegLin.s2_smooth_rep C.hu C.hA C.δ C.h0 C.hmono x₀ hx).choose

/-- The continuous section represented by the smooth point `x₀`. -/
def p1olbEt {x₀ : C.W 0} (hx : x₀ ∈ C.W.smooth) : Section E2 sphere3 :=
  fun y => s2PsiInv (C.u y) (p1olbZe C hx y)

variable {x₀ : C.W 0} (hx : x₀ ∈ C.W.smooth)

theorem p1olbZe_smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, C2) ∞ (p1olbZe C hx) :=
  (S2DegLin.s2_smooth_rep C.hu C.hA C.δ C.h0 C.hmono x₀ hx).choose_spec.1

theorem p1olbEt_smooth (z : S2) :
    ContDiffOn ℝ ∞ (S2DegLin.s2C C.u z (p1olbEt C hx)) (S2DegLin.s2UDom C.u z) :=
  S2DegLin.contDiffOn_s2C_psi C.hu (p1olbZe_smooth C hx) z

theorem p1olbEt_cont : IsContSection C.u (p1olbEt C hx) :=
  S2DegLin.isContSection_psi C.hu (p1olbZe_smooth C hx)

theorem p1olbEt_isRep : IsRep (p1olbEt C hx) x₀.1 :=
  (S2DegLin.s2_smooth_rep C.hu C.hA C.δ C.h0 C.hmono x₀ hx).choose_spec.2

theorem p1olbEt_ev (y : S2) : p1olbEv C y x₀ = p1olbEt C hx y :=
  p1olbEv_eq C (p1olbEt_cont C hx) (p1olbEt_isRep C hx) y

variable (hn : ‖x₀.1‖ < p1olbRad C)

include hn in
theorem p1olbEt_small : S2DegLin.S2EtaSmall jStd C.hu C.hA (p1olbEt C hx) :=
  S2DegLin.s2_small_of_etaRad jStd C.hu C.hA (p1olbEt_cont C hx) (p1olbEt_isRep C hx) hn

include hn in
theorem p1olb_mem_ball : x₀ ∈ Metric.ball (0 : C.W 0) (S2DegLin.s2Rad C.hu C.hA jStd) :=
  mem_ball_zero_iff.2 (lt_of_lt_of_le hn (S2DegLin.s2EtaRad_le jStd C.hu C.hA))

/-- **`C_ξ`** as an sc-isomorphism. -/
def p1olbCz : ScIso C.W C.W :=
  S2DegLin.s2MIso C.hu C.hA C.δ C.h0 C.hmono (p1olbEt_smooth C hx) (p1olbEt_small C hx hn)

theorem p1olbCz_isRep {η : Section E2 sphere3} {v : C.W 0} (hr : IsRep η v.1) :
    IsRep (fun y => S2DegLin.s2Cg jStd C.u (p1olbEt C hx) y (η y)) (p1olbCz C hx hn 0 v).1 :=
  S2DegLin.s2MIso_isRep C.hu C.hA C.δ C.h0 C.hmono _ _ hr

variable (Γ : P1olbGg C)

/-- `I ∘ C_ξ`. -/
def p1olbAl : C.W 0 ≃L[ℝ] (p1olbW0 C) 0 := (p1olbCz C hx hn 0).trans (Γ.I 0)

/-- **`L_ξ = K ∘ D₀ ∘ I ∘ C_ξ`.** -/
def p1olbL : C.W 0 →L[ℝ] (p1olbFb C) 0 :=
  (Γ.K 0 : (p1olbF0 C) 0 →L[ℝ] (p1olbFb C) 0).comp
    ((s2DF jStd (p1olb_hA0 C) (p1olbG0 C) C.δ C.h0 C.hmono).comp
      (p1olbAl C hx hn Γ : C.W 0 →L[ℝ] (p1olbW0 C) 0))

/-- **`J_ξ = (I C_ξ)⁻¹ j (I C_ξ)`.** -/
def p1olbJ : C.W 0 →L[ℝ] C.W 0 :=
  ((p1olbAl C hx hn Γ).symm : (p1olbW0 C) 0 →L[ℝ] C.W 0).comp
    ((p1okJs (p1olb_hA0 C) C.δ C.h0 C.hmono 0).comp
      (p1olbAl C hx hn Γ : C.W 0 →L[ℝ] (p1olbW0 C) 0))

theorem p1olbAl_apply (v : C.W 0) : p1olbAl C hx hn Γ v = Γ.I 0 (p1olbCz C hx hn 0 v) := rfl

theorem p1olbL_apply (v : C.W 0) : p1olbL C hx hn Γ v =
    Γ.K 0 (s2DF jStd (p1olb_hA0 C) (p1olbG0 C) C.δ C.h0 C.hmono (p1olbAl C hx hn Γ v)) := rfl

theorem p1olbJ_apply (v : C.W 0) : p1olbAl C hx hn Γ (p1olbJ C hx hn Γ v) =
    p1okJs (p1olb_hA0 C) C.δ C.h0 C.hmono 0 (p1olbAl C hx hn Γ v) :=
  (p1olbAl C hx hn Γ).apply_symm_apply _

theorem p1olbJ_sq (v : C.W 0) : p1olbJ C hx hn Γ (p1olbJ C hx hn Γ v) = -v :=
  (p1olbAl C hx hn Γ).injective (by rw [p1olbJ_apply, p1olbJ_apply, p1okJs_sq, map_neg])

/-- **`L_ξ` is onto** (`0 < δ₀`). -/
theorem p1olbL_onto (hδ : 0 < C.δ 0) : Surjective (p1olbL C hx hn Γ) := by
  have h := (p1D_onto (p1olb_hA0 C) (p1olbG0 C) C.δ C.h0 C.hmono hδ).1
  rw [p1D_zero_eq] at h
  intro w
  obtain ⟨a, ha⟩ := h ((Γ.K 0).symm w)
  refine ⟨(p1olbAl C hx hn Γ).symm a, ?_⟩
  rw [p1olbL_apply, ContinuousLinearEquiv.apply_symm_apply, ha,
    ContinuousLinearEquiv.apply_symm_apply]

/-- `K` intertwines the complex structures of the fibres. -/
theorem p1olbK_J (w : (p1olbF0 C) 0) :
    Γ.K 0 (-p1ordJF C.δ C.h0 C.hmono (p1olb_hA0 C) w) = p1olbI C (Γ.K 0 w) := by
  obtain ⟨ζ, hr⟩ : ∃ ζ : Form E2 sphere3, IsFormRep (A := p1olbA0 C) ζ w.1 := by
    have h : ∀ v ∈ fibreSpace jStd (p1olbA0 C) C.δ C.h0 C.hmono,
        ∃ ζ : Form E2 sphere3, IsFormRep (A := p1olbA0 C) ζ v := fun v hv => by
      rw [fibreSpace_eq_formsSub] at hv
      obtain ⟨ζ, -, h⟩ := hv
      exact ⟨ζ, h⟩
    exact h w.1 w.2
  have h1 : IsFormRep (A := p1olbA0 C) (fun y => -(ζ y).comp (sphere3.j.J y))
      (-p1ordJF C.δ C.h0 C.hmono (p1olb_hA0 C) w).1 := by
    have h2 := (p1ord_isFormRep_j C.δ C.h0 C.hmono hr).smul (-1)
    have e1 : ((-1 : ℝ) • (fun y => (ζ y).comp (sphere3.j.J y)) : Form E2 sphere3) =
        fun y => -(ζ y).comp (sphere3.j.J y) := funext fun y => neg_one_smul ℝ _
    have e2 : (-p1ordJF C.δ C.h0 C.hmono (p1olb_hA0 C) w).1 =
        (-1 : ℝ) • p1ordJ0 C.δ C.h0 C.hmono w.1 := (neg_one_smul ℝ _).symm
    rw [e2, ← e1]
    exact h2
  have h3 := Γ.hK _ _ h1
  have h4 := p1olbI_isRep C (Γ.hK _ _ hr)
  have e : (fun y => (Γ.g y).comp (-(ζ y).comp (sphere3.j.J y))) =
      fun y => -((Γ.g y).comp (ζ y)).comp (sphere3.j.J y) := funext fun y => by
    ext1 v
    simp only [ContinuousLinearMap.comp_apply, neg_apply, map_neg]
  rw [e] at h3
  exact Subtype.ext (h3.unique h4)

/-- **`L_ξ` is complex linear.** -/
theorem p1olbL_J (v : C.W 0) :
    p1olbL C hx hn Γ (p1olbJ C hx hn Γ v) = p1olbI C (p1olbL C hx hn Γ v) := by
  rw [p1olbL_apply, p1olbJ_apply, p1okD_J, p1olbL_apply, ← p1olbK_J]

/-- **`C_ξ (J_ξ v) = j_u (C_ξ v)`** at every point. -/
theorem p1olbJ_rep (v : C.W 0) (y : S2) :
    S2DegLin.s2Cg jStd C.u (p1olbEt C hx) y (p1olbEv C y (p1olbJ C hx hn Γ v)) =
      jStdMap (C.u y) (S2DegLin.s2Cg jStd C.u (p1olbEt C hx) y (p1olbEv C y v)) := by
  have hrep : ∀ v : C.W 0, IsRep (A := p1olbA0 C) (fun y => Ring.inverse (Γ.g y)
      (S2DegLin.s2Cg jStd C.u (p1olbEt C hx) y (p1olbEv C y v))) (p1olbAl C hx hn Γ v).1 :=
    fun v => Γ.hI _ _ (p1olbCz_isRep C hx hn (p1olbSn_spec C v).2)
  have h1 := hrep (p1olbJ C hx hn Γ v)
  rw [p1olbJ_apply] at h1
  have hs := Γ.fr.symm contMDiff_ncMU C.hu
  have hcont : ∀ v : C.W 0, IsContSection ncMU (fun y => Ring.inverse (Γ.g y)
      (S2DegLin.s2Cg jStd C.u (p1olbEt C hx) y (p1olbEv C y v))) := fun v =>
    isCont_bunD C.hu.continuous (hs.bunSmoothD C.hu contMDiff_ncMU)
      (S2DegLin.s2_isCont_Cg C.hu C.hA (p1olbEt_smooth C hx) (p1olbEt_small C hx hn)
        (p1olbSn_spec C v).1)
  have h2 := p1h0_rep_eq C.δ C.h0 C.hmono (hcont _) h1 (p1ok_isCont_j (hcont v))
    (p1okJs_isRep (hrep v))
  have h3 := congrFun h2 y
  have h4 := congrArg (Γ.g y) h3
  have h5 := Γ.fr.cx y (Ring.inverse (Γ.g y)
      (S2DegLin.s2Cg jStd C.u (p1olbEt C hx) y (p1olbEv C y v)))
  exact (p1olb_ig Γ.fr y _).symm.trans (h4.trans (h5.trans
    (congrArg (jStdMap (C.u y)) (p1olb_ig Γ.fr y _))))

end Pt

/-! ## The difference from the linearization -/

section Plus

variable (C : P1ggCentre) (G : GlueData C.A) {x₀ : C.W 0} (hx : x₀ ∈ C.W.smooth)
  (hn : ‖x₀.1‖ < p1olbRad C) (Γ : P1olbGg C)

local notation "Z₁" => iokZ (jC2.J (0 : C2)) (projK 2)

local notation "hZ₁" => iok_isDiscSmooth_Z jC2 (isHoloProj_projK 2)

local notation "hZa₁" => iok_isAntiZ_Z jC2 (isHoloProj_projK 2)

/-- The coefficient of order zero at `u` is smooth. -/
theorem p1olb_hZ : IsDiscSmooth (p1olbZ Z₁ C.u Γ.g) := p1olbZ_smooth Γ.fr C.hu _ hZ₁

/-- The term of order zero at `ξ`. -/
def p1olbZo : (blocks C.A C.δ C.h0 C.hmono) 0 →L[ℝ] (fibreBlocks C.A C.δ C.h0 C.hmono) 0 :=
  S2DegLin.s2EtaB C.hu C.hA G C.δ C.h0 C.hmono (p1olb_hZ C Γ) (p1olbEt_smooth C hx)
    (p1olbEt_small C hx hn)

/-- **`K (D_{Z₁} (I C_ξ v)) = D f_u(ξ) v - B v`.** -/
theorem p1olb_CR_eq (v : C.W 0) :
    (Γ.K 0 (s2CR (p1olb_hA0 C) (p1olbG0 C) C.δ C.h0 C.hmono hZ₁ hZa₁ 0
      (p1olbAl C hx hn Γ v))).1 =
    (S2DegLin.s2DFv jStd C.hu C.hA G C.δ C.h0 C.hmono (p1olb_mem_ball C hn) v).1 -
      p1olbZo C G hx hn Γ v.1 := by
  have hcl : ∀ v ∈ (C.W.smooth : Set (C.W 0)), (Γ.K 0 (s2CR (p1olb_hA0 C) (p1olbG0 C) C.δ C.h0
      C.hmono hZ₁ hZa₁ 0 (p1olbAl C hx hn Γ v))).1 =
    (S2DegLin.s2DFv jStd C.hu C.hA G C.δ C.h0 C.hmono (p1olb_mem_ball C hn) v).1 -
      p1olbZo C G hx hn Γ v.1 := by
    intro v hv
    set η := p1olbEt C hv with hη
    set θ : Section E2 sphere3 := fun y => S2DegLin.s2Cg jStd C.u (p1olbEt C hx) y (η y) with hθ
    have hθs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, C2) ∞ fun y : sphere3.S => s2Psi (C.u y) (θ y) := by
      have h1 := ContMDiff.clm_apply (S2DegLin.isSmoothMat_s2KM C.hu C.hA (p1olbEt_smooth C hx)
        (p1olbEt_small C hx hn)) (p1olbZe_smooth C hv)
      have h2 := ContMDiff.clm_apply (S2DegLin.isSmoothMat_P2u C.hu) (p1olbZe_smooth C hv)
      have e : (fun y : sphere3.S => s2Psi (C.u y) (θ y)) = fun y =>
          S2DegLin.s2KM C.u (p1olbEt C hx) y (p1olbZe C hv y) - P2 (C.u y) (p1olbZe C hv y) := by
        funext y
        simp only [S2DegLin.s2KM, _root_.add_apply, ContinuousLinearMap.comp_apply,
          add_sub_cancel_right]
        rfl
      rw [e]
      exact h1.sub h2
    have hr := p1olbEt_isRep C hv
    have hθc : IsContSection C.u θ := S2DegLin.s2_isCont_Cg C.hu C.hA (p1olbEt_smooth C hx)
      (p1olbEt_small C hx hn) (p1olbEt_cont C hv)
    have h1 := S2DegLin.s2_isFormRep_DFv_sub C.hu C.hA G C.δ C.h0 C.hmono (p1olb_hZ C Γ)
      (p1olbEt_smooth C hx) (p1olbEt_small C hx hn) (p1olb_mem_ball C hn) (p1olbEt_cont C hx)
      (p1olbEt_isRep C hx) (p1olbEt_cont C hv) hr
    have hs := Γ.fr.symm contMDiff_ncMU C.hu
    have h2 := s2CR_isFormRep (p1olb_hA0 C) (p1olbG0 C) C.δ C.h0 C.hmono hZ₁ hZa₁
      (isCont_bunD C.hu.continuous (hs.bunSmoothD C.hu contMDiff_ncMU) hθc)
      (v := p1olbAl C hx hn Γ v) (Γ.hI _ _ (p1olbCz_isRep C hx hn hr))
    have h3 := Γ.hK _ _ h2
    have e : (fun y => (Γ.g y).comp ((s2PsiInv (ncMU y)).comp (s2CRForm Z₁
        (fun y => s2Psi (ncMU y) (Ring.inverse (Γ.g y) (θ y))) y))) = _ :=
      funext fun y => p1olb_CR Γ.fr C.hu Z₁ hθs y
    exact ((congrArg (fun a : Form E2 sphere3 => IsFormRep (A := C.A) a _) e).mp h3).unique h1
  have hd : Dense (C.W.smooth : Set (C.W 0)) := by
    have h := C.W.dense_smooth 0
    have e : C.W.smoothLvl 0 = (C.W.smooth : Set (C.W 0)) := by
      ext x; exact Iff.rfl
    rwa [e] at h
  have hc1 : Continuous fun v : C.W 0 => (Γ.K 0 (s2CR (p1olb_hA0 C) (p1olbG0 C) C.δ C.h0
      C.hmono hZ₁ hZa₁ 0 (p1olbAl C hx hn Γ v))).1 :=
    continuous_subtype_val.comp ((Γ.K 0).continuous.comp
      ((s2CR (p1olb_hA0 C) (p1olbG0 C) C.δ C.h0 C.hmono hZ₁ hZa₁ 0).continuous.comp
        (p1olbAl C hx hn Γ).continuous))
  have hc2 : Continuous fun v : C.W 0 =>
      (S2DegLin.s2DFv jStd C.hu C.hA G C.δ C.h0 C.hmono (p1olb_mem_ball C hn) v).1 -
        p1olbZo C G hx hn Γ v.1 :=
    (continuous_subtype_val.comp (S2DegLin.s2DFv jStd C.hu C.hA G C.δ C.h0 C.hmono
      (p1olb_mem_ball C hn)).continuous).sub
      ((p1olbZo C G hx hn Γ).continuous.comp continuous_subtype_val)
  exact congrFun (Continuous.ext_on hd hc1 hc2 hcl) v

theorem p1olbZo_mem (v : C.W 0) :
    p1olbZo C G hx hn Γ v.1 ∈ fibreSpace jStd C.A C.δ C.h0 C.hmono := by
  have h := p1olb_CR_eq C G hx hn Γ v
  have e : p1olbZo C G hx hn Γ v.1 =
      (S2DegLin.s2DFv jStd C.hu C.hA G C.δ C.h0 C.hmono (p1olb_mem_ball C hn) v).1 -
        (Γ.K 0 (s2CR (p1olb_hA0 C) (p1olbG0 C) C.δ C.h0 C.hmono hZ₁ hZa₁ 0
          (p1olbAl C hx hn Γ v))).1 := by rw [h]; abel
  rw [e]
  exact sub_mem (S2DegLin.s2DFv jStd C.hu C.hA G C.δ C.h0 C.hmono (p1olb_mem_ball C hn) v).2
    (Γ.K 0 _).2

/-- The term of order zero on level `m`, into level `m + 1`. -/
def p1olbBl (m : ℕ) : C.W m →L[ℝ] (p1olbFb C) (m + 1) :=
  ((S2DegLin.s2MulL C.hu C.hA G C.δ C.h0 C.hmono
      (S2DegLin.contDiff_s2EtaCoef C.hu C.hA (p1olb_hZ C Γ) (p1olbEt_smooth C hx)
        (p1olbEt_small C hx hn)) (S2DegLin.tsupport_s2EtaCoef C.hu C.hA) m).comp
    ((blocks C.A C.δ C.h0 C.hmono).levelSub
      (sectionSpace C.A C.δ C.h0 C.hmono) m).subtypeL).codRestrict
    ((fibreBlocks C.A C.δ C.h0 C.hmono).levelSub (fibreSpace jStd C.A C.δ C.h0 C.hmono) (m + 1))
    fun x => by
      change (fibreBlocks C.A C.δ C.h0 C.hmono).toBase (m + 1)
        (S2DegLin.s2MulL C.hu C.hA G C.δ C.h0 C.hmono
          (S2DegLin.contDiff_s2EtaCoef C.hu C.hA (p1olb_hZ C Γ) (p1olbEt_smooth C hx)
            (p1olbEt_small C hx hn)) (S2DegLin.tsupport_s2EtaCoef C.hu C.hA) m x.1) ∈
        fibreSpace jStd C.A C.δ C.h0 C.hmono
      rw [S2DegLin.toBase_s2MulL, ← S2DegLin.s2Sec_coe_toBase C.hu C.hA C.δ C.h0 C.hmono m x]
      exact p1olbZo_mem C G hx hn Γ _

theorem p1olb_toBase_Bl (m : ℕ) (x : C.W m) :
    (fibreBlocks C.A C.δ C.h0 C.hmono).toBase (m + 1) (p1olbBl C G hx hn Γ m x).1 =
      p1olbZo C G hx hn Γ ((blocks C.A C.δ C.h0 C.hmono).toBase m x.1) :=
  S2DegLin.toBase_s2MulL C.hu C.hA G C.δ C.h0 C.hmono _ _ m x.1

/-- **The term of order zero is an sc⁺-operator.** -/
def p1olbBs : ScPlus C.W (p1olbFb C) where
  lvl m := p1olbBl C G hx hn Γ m
  incl_comm m x := (p1olbFb C).toBase_injective (m + 1) (Subtype.ext (by
    rw [S2DegLin.s2Fib_coe_toBase, S2DegLin.s2Fib_coe_toBase]
    change (fibreBlocks C.A C.δ C.h0 C.hmono).toBase (m + 1 + 1)
        (p1olbBl C G hx hn Γ (m + 1) x).1 =
      (fibreBlocks C.A C.δ C.h0 C.hmono).toBase (m + 1)
        (p1olbBl C G hx hn Γ m (C.W.incl m x)).1
    rw [p1olb_toBase_Bl, p1olb_toBase_Bl]
    rfl))

theorem p1olbBs_val (v : C.W 0) :
    ((p1olbFb C).incl 0 (p1olbBs C G hx hn Γ 0 v)).1 = p1olbZo C G hx hn Γ v.1 := rfl

/-- **`L_ξ - D f_u(ξ)` is an sc⁺-operator.** -/
theorem p1olbL_scPlus : ∃ S : ScOperator C.W (p1olbFb C).shift, ∀ v,
    p1olbL C hx hn Γ v = S2DegLin.s2DFv jStd C.hu C.hA G C.δ C.h0 C.hmono (p1olb_mem_ball C hn) v +
      (p1olbFb C).toBase 1 (S 0 v) := by
  let S₀ : ScOperator (p1olbW0 C) (p1olbF0 C).shift :=
    s2DfSc (p1olb_hA0 C) (p1olbG0 C) C.δ C.h0 C.hmono hZ₁ hZa₁
  let S₁ : ScOperator C.W (p1olbFb C).shift := p1olbBs C G hx hn Γ
  let A₁ : ScOperator C.W (p1olbW0 C) := Γ.I.toScOperator.comp (p1olbCz C hx hn).toScOperator
  let K₁ : ScOperator (p1olbF0 C) (p1olbFb C) := Γ.K.toScOperator
  let S : ScOperator C.W (p1olbFb C).shift :=
    { lvl := fun m => (K₁ (m + 1)).comp ((S₀ m).comp (A₁ m)) - S₁ m
      incl_comm := fun m x => by
        have h1 := S₁.incl_comm m x
        have h2 := A₁.incl_comm m x
        have h3 := S₀.incl_comm m (A₁ (m + 1) x)
        have h4 := K₁.incl_comm (m + 1) (S₀ (m + 1) (A₁ (m + 1) x))
        rw [sub_apply, sub_apply, map_sub, h1]
        refine congrArg (· - _) ?_
        refine h4.trans ?_
        change K₁ (m + 1) ((p1olbF0 C).incl (m + 1) (S₀ (m + 1) (A₁ (m + 1) x))) =
          K₁ (m + 1) (S₀ m (A₁ m (C.W.incl m x)))
        rw [← h2]
        exact congrArg (K₁ (m + 1)) h3 }
  refine ⟨S, fun v => ?_⟩
  have h1 := s2DF_eq_add (p1olb_hA0 C) (p1olbG0 C) C.δ C.h0 C.hmono hZ₁ hZa₁
    (p1olbAl C hx hn Γ v)
  have h2 := p1olb_CR_eq C G hx hn Γ v
  rw [p1olbL_apply, h1, map_add]
  have h3 : Γ.K 0 ((s2DfSc (p1olb_hA0 C) (p1olbG0 C) C.δ C.h0 C.hmono hZ₁ hZa₁).toScOperator 0
      (p1olbAl C hx hn Γ v)) = (p1olbFb C).incl 0 (K₁ 1 (S₀ 0 (A₁ 0 v))) :=
    (K₁.incl_comm 0 (S₀ 0 (A₁ 0 v))).symm
  have h4 : (p1olbFb C).toBase 1 (S 0 v) = (p1olbFb C).incl 0 (K₁ 1 (S₀ 0 (A₁ 0 v))) -
      (p1olbFb C).incl 0 (p1olbBs C G hx hn Γ 0 v) :=
    map_sub ((p1olbFb C).incl 0) (K₁ 1 (S₀ 0 (A₁ 0 v))) (S₁ 0 v)
  rw [h3, h4]
  have h5 : Γ.K 0 (s2CR (p1olb_hA0 C) (p1olbG0 C) C.δ C.h0 C.hmono hZ₁ hZa₁ 0
      (p1olbAl C hx hn Γ v)) =
      S2DegLin.s2DFv jStd C.hu C.hA G C.δ C.h0 C.hmono (p1olb_mem_ball C hn) v -
        (p1olbFb C).incl 0 (p1olbBs C G hx hn Γ 0 v) := Subtype.ext h2
  rw [h5]
  abel

end Plus

end GWMemoir
