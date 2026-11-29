import GWMemoir.NcAnyLocMap
import GWMemoir.NcJGenLin

/-!
# The linearization of the section near the diagonal

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1), (3)
(p. 118) and (4.29) (p. 124), for the section `f_u` of `GWMemoir.NcAnyLocMap`.

In the frame `Ψ = Q(u)` the section is `g(η) = Ψ⁻¹ f_u(η) = P(u) C(w, u) ∂̄_J(w)` (`Fg`),
`w = u + η`.  Its derivative along `ξ` at a smooth `η` (`hasDerivAt_Fg`) is

  `D g(η) ξ = C ∂̄_{J(w)} ξ + Z ξ`,  `C = P(u) C(w, u)`,
  `Z e = P(u) ((∂₁C(w, u) e) ∂̄_J(w) + ½ C(w, u) (DJ(w) e) dw j)`

(`uLin`), as in `GWMemoir.NcAnyLin`.  When `‖η(y)‖ < ε` for all `y`, `C` has the smooth inverse
`Γ(w, u) Ψ` (`uC'_uC`, `uC_uC'`), and `D g(η)` is the operator `dbarCR` of
`GWMemoir.VarCoeffCRFredholm` (`uD3`), sc-Fredholm of index `dim E` and regularizing.

## Main results

* **`derivOpAt_uF_smooth`**: at a smooth point over the blocks of a smooth `η` with
  `‖η(y)‖ < ε`, the linearization of `f_u` is `Ψ ∘ D g(η)`;
* **`derivOpAt_uF_isScFredholm`**: at such a smooth point the linearization of `f_u` is
  sc-Fredholm of index `dim E`, every level is Fredholm of index `dim E`, and it is regularizing;
* **`prop_4_23_3_uF`**: bullet (3) of Proposition 4.23 for limit points over small sections.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace NcLocData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (D : NcLocData E)

/-! ## 1. Derivatives of the coefficients -/

section Deriv

/-- `∂₁C(w, u)`, the derivative of `C` in its first variable. -/
def CD1 (w u : E) : E →L[ℝ] E →L[ℝ] E :=
  (fderiv ℝ (Function.uncurry D.C) (w, u)).comp (ContinuousLinearMap.inl ℝ E E)

/-- `DJ(w)`. -/
def JD (w : E) : E →L[ℝ] E →L[ℝ] E := fderiv ℝ D.acs.J w

theorem hasFDerivAt_C1 (w u : E) : HasFDerivAt (fun w' => D.C w' u) (D.CD1 w u) w := by
  have h := (D.contDiff_C.differentiable (by simp) (w, u)).hasFDerivAt
  have hi : HasFDerivAt (fun w' : E => (w', u)) (ContinuousLinearMap.inl ℝ E E) w :=
    (hasFDerivAt_id w).prodMk (hasFDerivAt_const u w)
  exact h.comp w hi

theorem hasFDerivAt_J (w : E) : HasFDerivAt D.acs.J (D.JD w) w :=
  (D.contDiff_J.differentiable (by simp) w).hasFDerivAt

theorem contDiff_CD1 : ContDiff ℝ ∞ (Function.uncurry D.CD1) :=
  (D.contDiff_C.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const

theorem contDiff_JD : ContDiff ℝ ∞ D.JD := D.contDiff_J.fderiv_right (m := ∞) (by simp)

lemma contDiff_C_comp {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : X → E}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun x => D.C (f x) (g x) :=
  D.contDiff_C.comp (hf.prodMk hg)

lemma contDiff_CD1_comp {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : X → E}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun x => D.CD1 (f x) (g x) :=
  D.contDiff_CD1.comp (hf.prodMk hg)

end Deriv

/-! ## 2. The section in the frame and its linearization -/

section Coef

/-- **The section at `u` in the frame `Ψ = Q(u)`**: `g(η) = Ψ⁻¹ f_u(η)`. -/
def Fg (u η : Section E sphere3) : Form E sphere3 :=
  fun y => D.PsiInvv u y ∘L D.Fu u η y

/-- **`g(η)` is anti-linear for `(j, J₀)`.** -/
theorem Fg_mem (u η : Section E sphere3) (y : sphere3.S) :
    D.Fg u η y ∈ sphere3.antiLinearForms D.acs 0 y :=
  D.PsiInv_mem (D.Fu_mem u η y)

variable {u η : Section E sphere3} (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
  (hη : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ η)

variable (u η) in
/-- The leading coefficient `C = P(u) C(w, u)`, `w = u + η`. -/
def uC (y : sphere3.S) : E →L[ℝ] E := D.PsiInvv u y ∘L D.C ((u + η) y) (u y)

variable (u η) in
/-- Its inverse `Γ(w, u) Ψ` where `η` is small. -/
def uC' (y : sphere3.S) : E →L[ℝ] E := gammaFlat D.acs ((u + η) y) (u y) ∘L D.Psiv u y

include hus hη in
lemma isSmoothMat_uC : IsSmoothMat (D.uC u η) := by
  have hw : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (u + η) := hus.add hη
  have hp : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E × E) ∞ fun y => ((u + η) y, u y) :=
    hw.prodMk_space hus
  have h : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E →L[ℝ] E) ∞ (Function.uncurry D.C ∘ fun y =>
      ((u + η) y, u y)) := D.contDiff_C.comp_contMDiff hp
  exact (D.isSmoothMat_PsiInvv hus).clm_comp h

include hus hη in
lemma isSmoothMat_uC' : IsSmoothMat (D.uC' u η) := by
  have hw : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (u + η) := hus.add hη
  have hp : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E × E) ∞ fun y => ((u + η) y, u y) :=
    hw.prodMk_space hus
  have h : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E →L[ℝ] E) ∞ ((fun p : E × E => gammaFlat D.acs p.1 p.2) ∘
      fun y => ((u + η) y, u y)) := (contDiff_gammaFlat D.acs).comp_contMDiff hp
  exact h.clm_comp (D.isSmoothMat_Psiv hus)

lemma reg_pt (hreg : ∀ y, ‖η y‖ < D.eps) (y : sphere3.S) : ‖(u + η) y - u y‖ < D.eps := by
  rw [Pi.add_apply, add_sub_cancel_left]; exact hreg y

lemma uC'_uC (hreg : ∀ y, ‖η y‖ < D.eps) (y : sphere3.S) :
    (D.uC' u η y).comp (D.uC u η y) = ContinuousLinearMap.id ℝ E := by
  ext1 v
  simp only [uC, uC', Psiv, PsiInvv, ContinuousLinearMap.comp_apply, Q_P_apply,
    ContinuousLinearMap.id_apply]
  exact D.gam_C_apply (D.reg_pt hreg y) v

lemma uC_uC' (hreg : ∀ y, ‖η y‖ < D.eps) (y : sphere3.S) :
    (D.uC u η y).comp (D.uC' u η y) = ContinuousLinearMap.id ℝ E := by
  ext1 v
  simp only [uC, uC', Psiv, PsiInvv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply]
  rw [D.C_gam_apply (D.reg_pt hreg y), P_Q_apply]

/-- **`J₀ C = C J(w)`**. -/
theorem uC_conj (y : sphere3.S) :
    (D.acs.J 0).comp (D.uC u η y) = (D.uC u η y).comp (D.acs.J ((u + η) y)) := by
  ext1 v
  simp only [uC, PsiInvv, ContinuousLinearMap.comp_apply]
  rw [← P_conj_apply, ← C_conj_apply]

variable (u η) in
/-- **The zeroth-order term**:
`Z(y) e = P(u) ((∂₁C(w, u) e) ∂̄_J(w)(y) + ½ C(w, u) (DJ(w) e) dw(y) j)`. -/
def uZ (y : sphere3.S) : E →L[ℝ] E2 →L[ℝ] E :=
  (ContinuousLinearMap.compL ℝ E2 E E (D.PsiInvv u y)).comp
    (((ContinuousLinearMap.compL ℝ E2 E E).flip (sphere3.dbar D.acs (u + η) y)).comp
        (D.CD1 ((u + η) y) (u y)) +
      (1 / 2 : ℝ) • ((ContinuousLinearMap.compL ℝ E2 E E (D.C ((u + η) y) (u y))).comp
        (((ContinuousLinearMap.compL ℝ E2 E E).flip
          (dForm (X := sphere3) (u + η) y ∘L sphere3.j.J y)).comp (D.JD ((u + η) y)))))

lemma uZ_apply (y : sphere3.S) (e : E) :
    D.uZ u η y e = D.PsiInvv u y ∘L ((D.CD1 ((u + η) y) (u y) e) ∘L
      sphere3.dbar D.acs (u + η) y + (1 / 2 : ℝ) • (D.C ((u + η) y) (u y) ∘L
        D.JD ((u + η) y) e ∘L dForm (X := sphere3) (u + η) y ∘L sphere3.j.J y)) := by
  simp only [uZ, ContinuousLinearMap.comp_apply, add_apply,
    smul_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply]

variable (u η) in
/-- **The linearization of `g` at `η`**: `ξ ↦ C ∂̄_{J(w)} ξ + Z ξ`. -/
def uLin (ξ : Section E sphere3) : Form E sphere3 :=
  fun y => (D.uC u η y).comp (dbarVar (fun y => D.acs.J ((u + η) y)) ξ y) + D.uZ u η y (ξ y)

include hus hη in
/-- `g(η + sξ)(y)` in terms of `s`. -/
lemma Fg_add_smul {ξ : Section E sphere3} (hξ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ ξ)
    (y : sphere3.S) :
    (fun s : ℝ => D.Fg u (η + s • ξ) y) = fun s => D.PsiInvv u y ∘L
      (D.C ((u + η) y + s • ξ y) (u y) ∘L ((1 / 2 : ℝ) • ((dForm (X := sphere3) (u + η) y +
        s • dForm (X := sphere3) ξ y) + D.acs.J ((u + η) y + s • ξ y) ∘L
          ((dForm (X := sphere3) (u + η) y + s • dForm (X := sphere3) ξ y) ∘L
            sphere3.j.J y)))) := by
  funext s
  have e : u + (η + s • ξ) = (u + η) + s • ξ := (add_assoc _ _ _).symm
  simp only [Fg, Fu_apply]
  rw [e]
  simp only [NodalSurface.dbar, NcJData.tu_add_smul (hus.add hη) hξ s y]
  simp only [Pi.add_apply, Pi.smul_apply, add_assoc]

include hus hη in
/-- **The derivative of `g` along a smooth direction** (Memoir (4.29), in the frame): for smooth
`η`, `ξ`, `d/ds g(η + sξ)(y)` at `s = 0` is `uLin u η ξ y`. -/
theorem hasDerivAt_Fg {ξ : Section E sphere3}
    (hξ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ ξ) (y : sphere3.S) :
    HasDerivAt (fun s : ℝ => D.Fg u (η + s • ξ) y) (D.uLin u η ξ y) 0 := by
  rw [D.Fg_add_smul hus hη hξ y]
  set T := dForm (X := sphere3) (u + η) y
  set T' := dForm (X := sphere3) ξ y
  set j := sphere3.j.J y
  set a := (u + η) y
  have hp : HasDerivAt (fun s : ℝ => a + s • ξ y) (ξ y) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ξ y)).const_add a
  have hC := (D.hasFDerivAt_C1 a (u y)).comp_hasDerivAt_of_eq (0 : ℝ) hp (by simp)
  have hJ := (D.hasFDerivAt_J a).comp_hasDerivAt_of_eq (0 : ℝ) hp (by simp)
  have hL : HasDerivAt (fun s : ℝ => T + s • T') T' 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const T').const_add T
  have hM := (hL.add (hJ.clm_comp (hL.clm_comp (hasDerivAt_const (0 : ℝ) j)))).const_smul
    (1 / 2 : ℝ)
  have hF := (hasDerivAt_const (0 : ℝ) (D.PsiInvv u y)).clm_comp (hC.clm_comp hM)
  simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, zero_smul, add_zero, zero_add,
    ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp] at hF
  refine hF.congr_deriv ?_
  ext v : 1
  simp only [uLin, uC, uZ_apply, dbarVar, NodalSurface.dbar, NcJData.tu_eq_dForm,
    add_apply, smul_apply, ContinuousLinearMap.comp_apply, map_add, map_smul, T, T', j, a]
  module

include hus hη in
/-- **`Z` is anti-linear** for `(j, J₀)`: `g(η + s e)` is anti-linear for every `s`
(`Fg_mem`), so is its derivative in `s`, which is `Z e`. -/
theorem isAntiZ_u : IsAntiZ (D.acs.J 0) (D.uZ u η) := by
  intro y e v
  have hξ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (fun _ : sphere3.S => e) := contMDiff_const
  have hF := D.hasDerivAt_Fg hus hη hξ y
  have hL : D.uLin u η (fun _ => e) y = D.uZ u η y e := by
    simp only [uLin, dbarVar, NcJData.dForm_const, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_zero, add_zero, smul_zero, zero_add]
  rw [hL] at hF
  have H1 := (hasDerivAt_const (0 : ℝ) (D.acs.J 0)).clm_comp hF
  have H2 := (hF.clm_comp (hasDerivAt_const (0 : ℝ) (sphere3.j.J y))).neg
  have e1 : (fun s : ℝ => (D.acs.J 0).comp (D.Fg u (η + s • fun _ => e) y)) =
      fun s => -((D.Fg u (η + s • fun _ => e) y).comp (sphere3.j.J y)) := by
    funext s
    ext1 w
    exact (NodalSurface.mem_antiLinearForms D.acs sphere3).1 (D.Fg_mem u _ y) w
  rw [e1] at H1
  have hu := congrArg (fun L => L v) (H1.unique H2)
  simpa using hu

include hus hη in
/-- **`Z` is smooth in the disc charts.** -/
theorem isDiscSmooth_uZ : IsDiscSmooth (D.uZ u η) := by
  intro c ε hε e w
  have hw := hus.add hη
  set F : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] E := fderiv ℝ fun p => (u + η) (sphere3.discPt c ε p)
  have hwd := contDiff_comp_discPt' hw c ε
  have hF : ContDiff ℝ ∞ F := (contDiff_infty_iff_fderiv.1 hwd).2
  have hm : ∀ p (w' : E2), dForm (X := sphere3) (u + η) (sphere3.discPt c ε p)
      (tangentCoordChange 𝓘(ℝ, E2) c (sphere3.discPt c ε p) (sphere3.discPt c ε p) w') =
        ∑ d : Fin 2, w' d • (ε⁻¹ • F p (dir2 d)) := by
    intro p w'
    have hd : DifferentiableAt ℝ (fun p => (u + η) (sphere3.discPt c ε p)) p :=
      hwd.differentiable (by simp) _
    obtain ⟨-, h⟩ := mfderiv_of_disc (f := u + η) sphere3_chartsOnto hε.ne' hd
    have hexp := clm_E2_expand ((dForm (X := sphere3) (u + η) (sphere3.discPt c ε p)).comp
      (tangentCoordChange 𝓘(ℝ, E2) c (sphere3.discPt c ε p) (sphere3.discPt c ε p))) w'
    simp only [ContinuousLinearMap.comp_apply] at hexp
    rw [hexp]
    exact Finset.sum_congr rfl fun d _ => congrArg (w' d • ·) (h d)
  set ga : ℝ × ℝ → E := fun p => (u + η) (sphere3.discPt c ε p)
  set gb : ℝ × ℝ → E := fun p => u (sphere3.discPt c ε p)
  have hgb : ContDiff ℝ ∞ gb := contDiff_comp_discPt' hus c ε
  set S : ℝ × ℝ → E2 → E := fun p w' => ∑ d : Fin 2, w' d • (ε⁻¹ • F p (dir2 d))
  have heq : (fun p => D.uZ u η (sphere3.discPt c ε p) e (tangentCoordChange 𝓘(ℝ, E2) c
      (sphere3.discPt c ε p) (sphere3.discPt c ε p) w)) = fun p => D.P (gb p)
        (D.CD1 (ga p) (gb p) e ((1 / 2 : ℝ) • (S p w +
          D.acs.J (ga p) (S p (jMat c (sphere3.discPt c ε p) w)))) +
          (1 / 2 : ℝ) • D.C (ga p) (gb p)
            (D.JD (ga p) e (S p (jMat c (sphere3.discPt c ε p) w)))) := by
    funext p
    have hj := tcc_jMat (discPt_mem_source sphere3_chartsOnto c ε p) w
    simp only [uZ_apply, NodalSurface.dbar, NcJData.tu_eq_dForm, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, map_add, map_smul, ← hj, hm, S, ga, gb, PsiInvv]
  rw [heq]
  have hj : ContDiff ℝ ∞ fun p => jMat c (sphere3.discPt c ε p) w :=
    (contDiff_jMat sphere3_chartsOnto c ε).clm_apply contDiff_const
  have hS : ∀ {W : ℝ × ℝ → E2}, ContDiff ℝ ∞ W → ContDiff ℝ ∞ fun p => S p (W p) := fun hW =>
    ContDiff.sum fun d _ => ((EuclideanSpace.proj d : E2 →L[ℝ] ℝ).contDiff.comp hW).smul
      ((hF.clm_apply (contDiff_const (c := dir2 d))).const_smul (ε⁻¹ : ℝ))
  have hPsi : ContDiff ℝ ∞ fun p => D.P (gb p) := D.contDiff_P.comp hgb
  have hCab : ContDiff ℝ ∞ fun p => D.C (ga p) (gb p) := D.contDiff_C_comp hwd hgb
  have hCD : ContDiff ℝ ∞ fun p => D.CD1 (ga p) (gb p) := D.contDiff_CD1_comp hwd hgb
  have h1 : ContDiff ℝ ∞ fun p => D.CD1 (ga p) (gb p) e ((1 / 2 : ℝ) • (S p w +
      D.acs.J (ga p) (S p (jMat c (sphere3.discPt c ε p) w)))) :=
    (hCD.clm_apply contDiff_const).clm_apply (((hS contDiff_const).add
      ((D.contDiff_J.comp hwd).clm_apply (hS hj))).const_smul (1 / 2 : ℝ))
  have h2 : ContDiff ℝ ∞ fun p => D.C (ga p) (gb p)
      (D.JD (ga p) e (S p (jMat c (sphere3.discPt c ε p) w))) :=
    hCab.clm_apply (((D.contDiff_JD.comp hwd).clm_apply contDiff_const).clm_apply (hS hj))
  exact hPsi.clm_apply (h1.add (h2.const_smul (1 / 2 : ℝ)))
end Coef

/-! ## 3. The section in the frame on the blocks -/

section Blocks

variable {A : SectionAtlas (E := E) sphere3 (fun _ => (0 : E))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {u : Section E sphere3} (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)

/-- `g = Ψ⁻¹ f_u` on the blocks of level `n`. -/
def uGL (n : ℕ) (v : (blocks A δ h0 hmono) n) : (fibreBlocks A δ h0 hmono) n :=
  D.mulPsiInv hus A δ h0 hmono n (D.uFL G δ h0 hmono hus n v)

theorem isFormRep_uGL {η : Section E sphere3}
    (hc : IsContSection (fun _ : sphere3.S => (0 : E)) η) {v : (blocks A δ h0 hmono) 0}
    (hr : IsRep η v) : IsFormRep (D.Fg u η) (D.uGL G δ h0 hmono hus 0 v) :=
  ncGen_isFormRep_mulF δ h0 hmono (D.isSmoothMat_PsiInvv hus)
    (D.isFormRep_uFL G δ h0 hmono hus hc hr)

theorem contDiff_uGL (n : ℕ) : ContDiff ℝ ∞ (D.uGL G δ h0 hmono hus n) :=
  (D.mulPsiInv hus A δ h0 hmono n).contDiff.comp (D.contDiff_uFL G δ h0 hmono hus n)

/-- On the section space, `f_u = Ψ g`. -/
lemma uFL_eq_mulPsi_uGL {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono) :
    D.uFL G δ h0 hmono hus 0 v = D.mulPsi hus A δ h0 hmono 0 (D.uGL G δ h0 hmono hus 0 v) :=
  (D.mulPsi_mulPsiInv hus A δ h0 hmono (D.uFL_mem G δ h0 hmono hus hv)).symm

end Blocks

/-! ## 4. The linearization as an sc-operator -/

section Op

variable {A : SectionAtlas (E := E) sphere3 (fun _ => (0 : E))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {u : Section E sphere3} (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
  {η : Section E sphere3} (hη : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ η)
  (hreg : ∀ y, ‖η y‖ < D.eps)

/-- **The linearization of `g` at a smooth `η`** as an sc-operator
`H^{3,δ₀}_c(S², u*TQ) → H^{2,δ₀}` (fibre at `0`): `ξ ↦ C ∂̄_{J(w)} ξ + Z ξ`. -/
def uD3 : ScOperator (secSc A δ h0 hmono) (fibSc D.acs A δ h0 hmono) :=
  dbarCR D.acs G δ h0 hmono (D.isSmoothMat_uC hus hη) (D.isSmoothMat_uC' hus hη)
    (D.uC'_uC hreg) (D.uC_uC' hreg) (D.isDiscSmooth_uZ hus hη)
    (D.isAntiZ_u hus hη)

/-- `uD3 η` represents `D g(η)` on the smooth sections. -/
theorem isFormRep_uD3 {ξ : Section E sphere3} (hξ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ ξ) :
    IsFormRep (D.uLin u η ξ) (D.uD3 G δ h0 hmono hus hη hreg 0
      ⟨smoothBlocks A δ h0 hmono hξ, smoothBlocks_mem A δ h0 hmono hξ⟩).1 :=
  isFormRep_varCR_dbar D.acs G δ h0 hmono (D.isSmoothMat_uC hus hη) (D.isSmoothMat_uC' hus hη)
    (D.uC'_uC hreg) (D.uC_uC' hreg) (D.isDiscSmooth_uZ hus hη)
    (D.isAntiZ_u hus hη) D.uC_conj hξ

/-- **`uD3 η` is sc-Fredholm of index `dim E`**, every level map is Fredholm of index `dim E`,
and it is regularizing. -/
theorem uD3_isScFredholm (hδ : 0 < δ 0) :
    IsScFredholm (D.uD3 G δ h0 hmono hus hη hreg) ∧ scIndex (D.uD3 G δ h0 hmono hus hη hreg) =
        Module.finrank ℝ E ∧
      (∀ m, (D.uD3 G δ h0 hmono hus hη hreg m).IsFredholm ∧
        fredholmIndex (D.uD3 G δ h0 hmono hus hη hreg m) = Module.finrank ℝ E) ∧
      (D.uD3 G δ h0 hmono hus hη hreg).IsRegularizing :=
  dbarCR_isScFredholm D.acs G δ h0 hmono (D.isSmoothMat_uC hus hη)
    (D.isSmoothMat_uC' hus hη) (D.uC'_uC hreg) (D.uC_uC' hreg)
    (D.isDiscSmooth_uZ hus hη) (D.isAntiZ_u hus hη) hδ

include hη in
/-- **The derivative of the level map of `g` represents `D g(η)`** at the blocks of a smooth
`η`, along smooth `ξ`. -/
theorem isFormRep_DuGL {ξ : Section E sphere3}
    (hξ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ ξ) :
    IsFormRep (D.uLin u η ξ) (fderiv ℝ (D.uGL G δ h0 hmono hus 0)
      (smoothBlocks A δ h0 hmono hη) (smoothBlocks A δ h0 hmono hξ)) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  set v := smoothBlocks A δ h0 hmono hη
  set w := smoothBlocks A δ h0 hmono hξ
  set s : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hs_def
  have hs0 : ∀ n, s n ≠ 0 := fun n => by positivity
  have hs : Tendsto s atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall hs0⟩
  have hl : HasDerivAt (fun t : ℝ => v + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
  have hF : HasFDerivAt (D.uGL G δ h0 hmono hus 0)
      (fderiv ℝ (D.uGL G δ h0 hmono hus 0) v) (v + (0 : ℝ) • w) := by
    rw [zero_smul, add_zero]
    exact ((D.contDiff_uGL G δ h0 hmono hus 0).differentiable (by simp) v).hasFDerivAt
  have hW := ((hF.comp_hasDerivAt (0 : ℝ) hl).tendsto_slope_zero).comp hs
  simp only [Function.comp_def, zero_add, zero_smul, add_zero] at hW
  refine ncFull_isFormRep_of_tendsto hnn hW
    (ξs := fun n => (s n)⁻¹ • (D.Fg u (η + s n • ξ) - D.Fg u η)) (fun n => ?_) (fun y => ?_)
  · have hrv := isRep_smoothBlocks A δ h0 hmono hη
    have hrw := isRep_smoothBlocks A δ h0 hmono hξ
    have h1 := D.isFormRep_uGL G δ h0 hmono hus
      (ncJ_isContSection (hη.continuous.add (hξ.continuous.const_smul (s n))))
      (hrv.add (hrw.smul (s n)))
    have h2 := D.isFormRep_uGL G δ h0 hmono hus (ncJ_isContSection hη.continuous) hrv
    exact (h1.sub h2).smul (s n)⁻¹
  · have hd := ((D.hasDerivAt_Fg hus hη hξ y).tendsto_slope_zero).comp hs
    simp only [Function.comp_def, zero_add, zero_smul, add_zero] at hd
    refine hd.congr fun n => ?_
    simp only [Pi.smul_apply, Pi.sub_apply]

include hη in
/-- **At the blocks of a smooth `η` the derivative of `g` is `uD3 η`** on
`H^{3,δ₀}_c(S², u*TQ)`. -/
theorem DuGL_eq (x : (secSc A δ h0 hmono) 0) :
    fderiv ℝ (D.uGL G δ h0 hmono hus 0) (smoothBlocks A δ h0 hmono hη) x.1 =
      (D.uD3 G δ h0 hmono hus hη hreg 0 x).1 := by
  set L₁ : (secSc A δ h0 hmono) 0 →L[ℝ] (fibreBlocks A δ h0 hmono) 0 :=
    (fderiv ℝ (D.uGL G δ h0 hmono hus 0) (smoothBlocks A δ h0 hmono hη)).comp
      (sectionSpace A δ h0 hmono).subtypeL
  set L₂ : (secSc A δ h0 hmono) 0 →L[ℝ] (fibreBlocks A δ h0 hmono) 0 :=
    (fibreSpace D.acs A δ h0 hmono).subtypeL.comp (D.uD3 G δ h0 hmono hus hη hreg 0)
  set s : Set ((secSc A δ h0 hmono) 0) := {x | x.1 ∈ ncFull_smoothSet A δ h0 hmono}
  have hd : Dense s := by
    refine Subtype.dense_iff.2 fun x hx => ?_
    refine closure_mono (fun v hv => ?_) (ncFull_sectionSpace_sub_closure A δ h0 hmono hx)
    obtain ⟨ξ, hξ, rfl⟩ := hv
    exact ⟨⟨smoothBlocks A δ h0 hmono hξ, smoothBlocks_mem A δ h0 hmono hξ⟩, ⟨ξ, hξ, rfl⟩, rfl⟩
  have hL : L₁ = L₂ := by
    refine ContinuousLinearMap.ext_on (hd.mono Submodule.subset_span) fun x hx => ?_
    obtain ⟨ξ, hξ, hxξ⟩ := hx
    have e : x = ⟨smoothBlocks A δ h0 hmono hξ, smoothBlocks_mem A δ h0 hmono hξ⟩ :=
      Subtype.ext hxξ
    subst e
    exact (D.isFormRep_DuGL G δ h0 hmono hus hη hξ).unique
      (D.isFormRep_uD3 G δ h0 hmono hus hη hreg hξ)
  exact congrArg (fun L : (secSc A δ h0 hmono) 0 →L[ℝ] (fibreBlocks A δ h0 hmono) 0 => L x) hL

/-- **The linearization of `f_u` at a smooth `η`**: `Ψ ∘ D g(η)`, as an sc-operator from
`H^{3,δ₀}_c(S², u*TQ)` to the fibre at `u`. -/
abbrev uDF : ScOperator (secSc A δ h0 hmono) (D.fibScU hus A δ h0 hmono) :=
  (D.fibIso hus A δ h0 hmono).toScOperator.comp (D.uD3 G δ h0 hmono hus hη hreg)

include hη in
/-- The derivative of `f_u` at the blocks of a smooth `η` is `uDF η` on level `0`. -/
theorem hasFDerivAt_uF :
    HasFDerivAt (D.uF G δ h0 hmono hus) (D.uDF G δ h0 hmono hus hη hreg 0)
      (ncJ_pt δ h0 hmono hη) := by
  apply ncBlock_hasFDerivAt_subtype (C := D.fibreSpaceU u A δ h0 hmono)
  have e : (fun x : (secSc A δ h0 hmono) 0 => D.uFL G δ h0 hmono hus 0 x.1) =
      fun x : (secSc A δ h0 hmono) 0 =>
        D.mulPsi hus A δ h0 hmono 0 (D.uGL G δ h0 hmono hus 0 x.1) :=
    funext fun x => D.uFL_eq_mulPsi_uGL G δ h0 hmono hus x.2
  change HasFDerivAt (fun x : (secSc A δ h0 hmono) 0 => D.uFL G δ h0 hmono hus 0 x.1) _ _
  rw [e]
  have hG := ((D.contDiff_uGL G δ h0 hmono hus 0).differentiable (by simp)
    (smoothBlocks A δ h0 hmono hη)).hasFDerivAt
  have h := ((D.mulPsi hus A δ h0 hmono 0).hasFDerivAt.comp _ hG).comp
    (ncJ_pt δ h0 hmono hη) (sectionSpace A δ h0 hmono).subtypeL.hasFDerivAt
  refine h.congr_fderiv ?_
  ext x : 1
  exact congrArg (D.mulPsi hus A δ h0 hmono 0) (D.DuGL_eq G δ h0 hmono hus hη hreg x)

include hη in
/-- **At a point over the blocks of a smooth `η`, `Df_u = Ψ D g(η)`.** -/
theorem scDeriv_uF_smooth {x : (secSc A δ h0 hmono) 1}
    (hx : (secSc A δ h0 hmono).toBase 1 x = ncJ_pt δ h0 hmono hη) :
    scDeriv univ (D.uF G δ h0 hmono hus) x = D.uDF G δ h0 hmono hus hη hreg 0 :=
  scDeriv_eq_of_hasFDerivAt (relOpen_of_isOpen isOpen_univ)
    (D.isScSmooth_uF G δ h0 hmono hus).isSc1 (mem_univ _)
    (by rw [hx]; exact D.hasFDerivAt_uF G δ h0 hmono hus hη hreg)

include hη in
/-- **The linearization of `f_u` at a smooth point over the blocks of a smooth `η`** is
`Ψ ∘ D g(η)`, as an sc-operator. -/
theorem derivOpAt_uF_smooth {x : (secSc A δ h0 hmono) 1}
    (hx : x ∈ (secSc A δ h0 hmono).lvlSet univ 1) (hs : x ∈ (secSc A δ h0 hmono).smoothLvl 1)
    (hxη : (secSc A δ h0 hmono).toBase 1 x = ncJ_pt δ h0 hmono hη) :
    derivOpAt (D.isScSmooth_uF G δ h0 hmono hus) hx hs = D.uDF G δ h0 hmono hus hη hreg :=
  ScOperator.ext_base (by rw [derivOpAt_zero, D.scDeriv_uF_smooth G δ h0 hmono hus hη hreg hxη])

/-- `uDF η` is sc-Fredholm of index `dim E`, every level map is Fredholm of index `dim E`, and it
is regularizing. -/
theorem uDF_isScFredholm (hδ : 0 < δ 0) :
    IsScFredholm (D.uDF G δ h0 hmono hus hη hreg) ∧ scIndex (D.uDF G δ h0 hmono hus hη hreg) =
        Module.finrank ℝ E ∧
      (∀ m, (D.uDF G δ h0 hmono hus hη hreg m).IsFredholm ∧
        fredholmIndex (D.uDF G δ h0 hmono hus hη hreg m) = Module.finrank ℝ E) ∧
      (D.uDF G δ h0 hmono hus hη hreg).IsRegularizing := by
  obtain ⟨h1, h2, h3, -⟩ := D.uD3_isScFredholm G δ h0 hmono hus hη hreg hδ
  obtain ⟨k1, k2⟩ := isScFredholm_scIso_comp h1 (D.fibIso hus A δ h0 hmono)
  refine ⟨k1, k2.trans h2, fun m => ?_, (isScFredholm_iff.1 k1).2⟩
  obtain ⟨l1, l2⟩ := ncGen_isFredholm_equiv_comp (h3 m).1 (D.fibIso hus A δ h0 hmono m)
  exact ⟨l1, l2.trans (h3 m).2⟩

/-- **At a smooth point over a small section the linearization of `f_u` is sc-Fredholm of index
`dim E`**, every level map is Fredholm of index `dim E`, and it is regularizing.  The smooth
point is the tuple of blocks of a smooth section (`ncJ_smoothPts`), here with `‖η(y)‖ < ε`. -/
theorem derivOpAt_uF_isScFredholm (hδ : 0 < δ 0) {x : (secSc A δ h0 hmono) 1}
    (hx : x ∈ (secSc A δ h0 hmono).lvlSet univ 1) (hs : x ∈ (secSc A δ h0 hmono).smoothLvl 1)
    (hsm : ∀ (η : Section E sphere3) (hη : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ η),
      (secSc A δ h0 hmono).toBase 1 x = ncJ_pt δ h0 hmono hη → ∀ y, ‖η y‖ < D.eps) :
    IsScFredholm (derivOpAt (D.isScSmooth_uF G δ h0 hmono hus) hx hs) ∧
      scIndex (derivOpAt (D.isScSmooth_uF G δ h0 hmono hus) hx hs) = Module.finrank ℝ E ∧
      (∀ m, (derivOpAt (D.isScSmooth_uF G δ h0 hmono hus) hx hs m).IsFredholm ∧
        fredholmIndex (derivOpAt (D.isScSmooth_uF G δ h0 hmono hus) hx hs m) =
          Module.finrank ℝ E) ∧
      (derivOpAt (D.isScSmooth_uF G δ h0 hmono hus) hx hs).IsRegularizing := by
  obtain ⟨η', hη', he⟩ := ncJ_smoothPts δ h0 hmono _ hs
  rw [D.derivOpAt_uF_smooth G δ h0 hmono hus hη' (hsm η' hη' he) hx hs he]
  exact D.uDF_isScFredholm G δ h0 hmono hus hη' (hsm η' hη' he) hδ

end Op

/-! ## 5. Bullet (3) of Proposition 4.23 -/

section Prop423

variable {A : SectionAtlas (E := E) sphere3 (fun _ => (0 : E))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {u : Section E sphere3} (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)

/-- On level `m`, at a point over the blocks of a smooth `η`, `Df_u = (Ψ D g(η))_m`. -/
theorem fderiv_uF_smooth {η : Section E sphere3} (hη : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ η)
    (hreg : ∀ y, ‖η y‖ < D.eps) {m : ℕ} {y : (secSc A δ h0 hmono) m}
    (hy : (secSc A δ h0 hmono).toBase m y = ncJ_pt δ h0 hmono hη) :
    fderiv ℝ (levelMap (D.uF G δ h0 hmono hus) m) y = D.uDF G δ h0 hmono hus hη hreg m :=
  ncGen_fderiv_level_eq (D.mapsTo_level_uF G δ h0 hmono hus)
    (D.contDiff_levelMap_uF G δ h0 hmono hus) _ y (by
      rw [hy, funext (levelMap_zero (D.uF G δ h0 hmono hus))]
      exact (D.hasFDerivAt_uF G δ h0 hmono hus hη hreg).fderiv.symm)

/-- **Bullet (3) of Proposition 4.23 at the centre `u`** (`A = 0`, `H` the section space), for
limit points in a set `V` over small sections. -/
theorem prop_4_23_3_uF (hδ : 0 < δ 0) (V : Set ((secSc A δ h0 hmono) 0))
    (hV : ∀ (η : Section E sphere3) (hη : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ η),
      ncJ_pt δ h0 hmono hη ∈ V → ∀ y, ‖η y‖ < D.eps) :
    ∀ (K : Submodule ℝ ((secSc A δ h0 hmono) 0)), FiniteDimensional ℝ K → K ≤ ⊤ →
      K ≤ (secSc A δ h0 hmono).smooth →
    ∀ (m : ℕ) (p : ℕ → (secSc A δ h0 hmono) (m + 1)) (p₀ : (secSc A δ h0 hmono) m)
      (h : ℕ → (secSc A δ h0 hmono) m) (y : ℕ → (D.fibScU hus A δ h0 hmono) m)
      (z : ℕ → (D.fibScU hus A δ h0 hmono) (m + 1)),
      (∀ j, (secSc A δ h0 hmono).toBase (m + 1) (p j) ∈ ⊥ ⊔ K ∧
        p j ∈ (secSc A δ h0 hmono).lvlSet univ (m + 1)) →
      (secSc A δ h0 hmono).toBase m p₀ ∈ V →
      Tendsto (fun j => (secSc A δ h0 hmono).incl m (p j)) atTop (𝓝 p₀) →
      (∀ j, h j ∈ (secSc A δ h0 hmono).levelSub ⊤ m) → (∃ M : ℝ, ∀ j, ‖h j‖ ≤ M) →
      (∀ j, levelDeriv (scDeriv univ (D.uF G δ h0 hmono hus)) m (p j) (h j) =
        y j + (D.fibScU hus A δ h0 hmono).incl m (z j)) →
      Tendsto y atTop (𝓝 0) → (∃ M : ℝ, ∀ j, ‖z j‖ ≤ M) →
      ∃ (h₀ : (secSc A δ h0 hmono) m) (φ : ℕ → ℕ), StrictMono φ ∧
        Tendsto (h ∘ φ) atTop (𝓝 h₀) := by
  intro K _ _ hKs m p p₀ h y z hp hp0V hpt _ hhb hD hy hz
  have hp0K : (secSc A δ h0 hmono).toBase m p₀ ∈ K := by
    refine K.closed_of_finiteDimensional.mem_of_tendsto
      ((((secSc A δ h0 hmono).toBase m).continuous.tendsto p₀).comp hpt)
      (Eventually.of_forall fun j => ?_)
    have := (hp j).1
    rw [bot_sup_eq] at this
    exact this
  obtain ⟨η₀, hη₀, he⟩ := ncJ_smoothPts δ h0 hmono _ (hKs hp0K)
  have hr₀ := hV η₀ hη₀ (he ▸ hp0V)
  set Dl := fderiv ℝ (levelMap (D.uF G δ h0 hmono hus) m)
  set T₀ := Dl p₀
  have hF : T₀.IsFredholm := by
    rw [show T₀ = D.uDF G δ h0 hmono hus hη₀ hr₀ m from
      D.fderiv_uF_smooth G δ h0 hmono hus hη₀ hr₀ he]
    exact ((D.uDF_isScFredholm G δ h0 hmono hus hη₀ hr₀ hδ).2.2.1 m).1
  set T : ℕ → (secSc A δ h0 hmono) m →L[ℝ] (D.fibScU hus A δ h0 hmono) m :=
    fun j => Dl ((secSc A δ h0 hmono).incl m (p j))
  have hconv : Tendsto T atTop (𝓝 T₀) :=
    (((D.contDiff_levelMap_uF G δ h0 hmono hus m).continuous_fderiv (by simp)).tendsto
      p₀).comp hpt
  have hTj : ∀ j, T j (h j) = y j + (D.fibScU hus A δ h0 hmono).incl m (z j) := fun j => by
    rw [← hD j, D.levelDeriv_eq_uF]
  obtain ⟨Mh, hMh⟩ := hhb
  have herr : Tendsto (fun j => (T₀ - T j) (h j)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun j => ((T₀ - T j).le_opNorm (h j)).trans
      (mul_le_mul_of_nonneg_left ((hMh j).trans (le_max_left Mh 0)) (norm_nonneg _))) ?_
    have := ((tendsto_const_nhds (x := T₀)).sub hconv).norm.mul_const (max Mh 0)
    simpa using this
  obtain ⟨M, hM⟩ := hz
  obtain ⟨Kc, hKc, hsub⟩ :=
    ((D.fibScU hus A δ h0 hmono).incl_isCompactOperator m).image_closedBall_subset_compact
      (f := ((D.fibScU hus A δ h0 hmono).incl m).toLinearMap) M
  have hmem : ∀ j, (D.fibScU hus A δ h0 hmono).incl m (z j) ∈ Kc := fun j =>
    hsub ⟨z j, by rw [Metric.mem_closedBall, dist_zero_right]; exact hM j, rfl⟩
  obtain ⟨c, -, φ, hφ, hlim⟩ := hKc.tendsto_subseq hmem
  have hc : Tendsto (fun j => T₀ ((h ∘ φ) j)) atTop (𝓝 (0 + c + 0)) := by
    have e : ∀ j, T₀ ((h ∘ φ) j) = y (φ j) + (D.fibScU hus A δ h0 hmono).incl m (z (φ j)) +
        (T₀ - T (φ j)) (h (φ j)) := fun j => by
      rw [← hTj, Function.comp_apply, sub_apply]; abel
    simp only [e]
    exact ((hy.comp hφ.tendsto_atTop).add hlim).add (herr.comp hφ.tendsto_atTop)
  obtain ⟨h₀, ψ, hψ, hlim'⟩ :=
    exists_tendsto_subseq_of_isFredholm hF ⟨Mh, fun j => hMh (φ j)⟩ hc
  exact ⟨h₀, φ ∘ ψ, hφ.comp hψ, hlim'⟩

end Prop423

end NcLocData

end GWMemoir
