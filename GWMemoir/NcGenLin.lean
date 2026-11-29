import GWMemoir.NcGenMap
import GWMemoir.GlueFilledFibre

/-!
# The linearization at an arbitrary smooth centre `u`: sc-Fredholm of index `4`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1), (3)
(p. 118) and (4.29) (p. 124), for the section `f_u` of `GWMemoir.NcGenMap` (`sphere3`,
`Q = ℝ⁴`, `J = jR4`, `ex = +`, `u` smooth with no condition on `u₂`).

## The linearization in the frame

In the frame `Φ_{u₂}` the section is `g(η) = Γ(t)⁻¹ Φ_a⁻¹ ∂̄_J(u + η)` (`ncGen_g`), `a = u₂`,
`t = η₂`.  Its derivative along `ξ` at a smooth `η` (`hasDerivAt_ncGen_g`) is

  `D g(η) ξ = C ∂̄_{J(u + η)} ξ + Z ξ`,  `C = Γ(t)⁻¹ Φ_a⁻¹`,
  `Z e = e₂ (DΓ⁻¹(t) Φ_a⁻¹ ∂̄_J(u + η) + ½ Γ(t)⁻¹ Φ_a⁻¹ DJ(a + t) d(u + η) j)`

(`ncGen_lin`).  `C` is smooth with smooth inverse `Φ_a Γ(t)`, and `J(0) C = C J(u + η)`
(`ncGen_C_conj`: `Φ_a⁻¹ J(a + t) = J(t) Φ_a⁻¹` and `J(0) Γ(t)⁻¹ = Γ(t)⁻¹ J(t)`).  `Z` is smooth in
the disc charts and anti-linear for `J(0)`.  So `D g(η)` is the operator `dbarCR` of
`GWMemoir.VarCoeffCRFredholm` (`ncGen_D3`): sc-Fredholm of index `4` and regularizing.

## Main results

* `ncGen_isFormRep_DGL`: the derivative of the level map of `g` at the blocks of a smooth `η`
  represents `D g(η) ξ` on smooth `ξ`; `ncGen_DGL_eq`: it is `ncGen_D3 η` on the section space
  (density of the smooth blocks).
* **`ncGen_derivOpAt_smooth`**: at a smooth point over the blocks of a smooth `η`, the
  linearization of `f_u` is `Φ_{u₂} ∘ D g(η)` (`ncGen_fibIso` after `ncGen_D3 η`).
* **`ncGen_derivOpAt_isScFredholm`**: at every smooth point the linearization of `f_u` is
  sc-Fredholm of index `4`, every level is Fredholm of index `4`, and it is regularizing.
* `ncGen_fderiv_level_eq`, **`ncGen_prop_4_23_3`**: bullet (3) of Proposition 4.23.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The coefficients of the linearization -/

section Coef

variable {u η : Section Euc4 sphere3} (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ u)
  (hη : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ η)

variable (u η) in
/-- The leading coefficient `C = Γ(η₂)⁻¹ Φ_{u₂}⁻¹`. -/
def ncGen_C (y : sphere3.S) : Euc4 →L[ℝ] Euc4 := ncGinv (η y 2) ∘L ncMap_PhiInv (u y 2)

variable (u η) in
/-- Its inverse `C' = Φ_{u₂} Γ(η₂)`. -/
def ncGen_C' (y : sphere3.S) : Euc4 →L[ℝ] Euc4 := ncMap_Phi (u y 2) ∘L ncGam (η y 2)

include hus hη in
lemma ncGen_isSmoothMat_C : IsSmoothMat (ncGen_C u η) :=
  (contDiff_ncGinv.comp_contMDiff ((pr4 2).contDiff.contMDiff.comp hη)).clm_comp
    (ncGen_isSmoothMat_PhiInv hus)

include hus hη in
lemma ncGen_isSmoothMat_C' : IsSmoothMat (ncGen_C' u η) :=
  (ncGen_isSmoothMat_Phi hus).clm_comp
    (contDiff_ncGam.comp_contMDiff ((pr4 2).contDiff.contMDiff.comp hη))

lemma ncGen_C'_C (y : sphere3.S) :
    (ncGen_C' u η y).comp (ncGen_C u η y) = ContinuousLinearMap.id ℝ Euc4 := by
  ext1 v
  simp only [ncGen_C, ncGen_C', ContinuousLinearMap.comp_apply, ncMap_ncGam_ncGinv_apply,
    ncMap_Phi_PhiInv_apply, ContinuousLinearMap.id_apply]

lemma ncGen_C_C' (y : sphere3.S) :
    (ncGen_C u η y).comp (ncGen_C' u η y) = ContinuousLinearMap.id ℝ Euc4 := by
  ext1 v
  simp only [ncGen_C, ncGen_C', ContinuousLinearMap.comp_apply, ncMap_PhiInv_Phi_apply,
    ncMap_ncGinv_ncGam_apply, ContinuousLinearMap.id_apply]

/-- `Φ_a⁻¹ J(a + t) = J(t) Φ_a⁻¹`. -/
lemma ncGen_PhiInv_jmat_add (a t : ℝ) (x : Euc4) :
    ncMap_PhiInv a (jmat (a + t) x) = jmat t (ncMap_PhiInv a x) := by
  rw [ncMap_jmat_conj]
  simp only [ContinuousLinearMap.comp_apply, ncMap_PhiInv_Phi_apply]

/-- **`J(0) C = C J(u + η)`.** -/
theorem ncGen_C_conj (y : sphere3.S) :
    (jR4.J 0).comp (ncGen_C u η y) = (ncGen_C u η y).comp (ncJv (u + η) y) := by
  ext1 v
  have hc := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L (ncMap_PhiInv (u y 2) v))
    (ncGinv_conj (η y 2))
  simp only [ContinuousLinearMap.comp_apply] at hc
  rw [jR4_J_zero]
  simp only [ncGen_C, ncJv, ContinuousLinearMap.comp_apply, jR4_J_apply,
    Pi.add_apply, PiLp.add_apply, ncGen_PhiInv_jmat_add, hc]

variable (u η) in
/-- **The zeroth-order term**:
`Z(y) e = e₂ (DΓ⁻¹(t) Φ_a⁻¹ ∂̄_J(u + η)(y) + ½ Γ(t)⁻¹ Φ_a⁻¹ DJ(a + t) d(u + η)(y) j)`. -/
def ncGen_Z (y : sphere3.S) : Euc4 →L[ℝ] E2 →L[ℝ] Euc4 :=
  (pr4 2).smulRight (ncGinvD (η y 2) ∘L ncMap_PhiInv (u y 2) ∘L sphere3.dbar jR4 (u + η) y +
    (1 / 2 : ℝ) • (ncGinv (η y 2) ∘L ncMap_PhiInv (u y 2) ∘L ncJD (u y 2 + η y 2) ∘L
      dForm (X := sphere3) (u + η) y ∘L sphere3.j.J y))

variable (u η) in
/-- **The linearization of `g` at `η`**: `ξ ↦ C ∂̄_{J(u + η)} ξ + Z ξ`. -/
def ncGen_lin (ξ : Section Euc4 sphere3) : Form Euc4 sphere3 :=
  fun y => (ncGen_C u η y).comp (dbarVar (ncJv (u + η)) ξ y) + ncGen_Z u η y (ξ y)

include hus hη in
/-- `g(η + sξ)(y)` in terms of `s`. -/
lemma ncGen_g_add_smul {ξ : Section Euc4 sphere3} (hξ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ ξ)
    (y : sphere3.S) :
    (fun s : ℝ => ncGen_g u (η + s • ξ) y) = fun s => ncGinv (η y 2 + s * ξ y 2) ∘L
      ncMap_PhiInv (u y 2) ∘L ((1 / 2 : ℝ) • ((dForm (X := sphere3) (u + η) y +
        s • dForm (X := sphere3) ξ y) + jmat (u y 2 + η y 2 + s * ξ y 2) ∘L
          ((dForm (X := sphere3) (u + η) y + s • dForm (X := sphere3) ξ y) ∘L sphere3.j.J y))) := by
  funext s
  have e : u + (η + s • ξ) = (u + η) + s • ξ := (add_assoc _ _ _).symm
  simp only [ncGen_g]
  rw [e]
  simp only [NodalSurface.dbar, tu_add_smul (hus.add hη) hξ s y, jR4_J_apply,
    Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

include hus hη in
/-- **The derivative of `g` along a smooth direction** (Memoir (4.29), in the frame): for smooth
`η`, `ξ`, `d/ds g(η + sξ)(y)` at `s = 0` is `ncGen_lin u η ξ y`. -/
theorem hasDerivAt_ncGen_g {ξ : Section Euc4 sphere3}
    (hξ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ ξ) (y : sphere3.S) :
    HasDerivAt (fun s : ℝ => ncGen_g u (η + s • ξ) y) (ncGen_lin u η ξ y) 0 := by
  rw [ncGen_g_add_smul hus hη hξ y]
  set T := dForm (X := sphere3) (u + η) y
  set T' := dForm (X := sphere3) ξ y
  set j := sphere3.j.J y
  have hτ : HasDerivAt (fun s : ℝ => η y 2 + s * ξ y 2) (ξ y 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ξ y 2)).const_add (η y 2)
  have hτ' : HasDerivAt (fun s : ℝ => u y 2 + η y 2 + s * ξ y 2) (ξ y 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ξ y 2)).const_add (u y 2 + η y 2)
  have hG := (hasDerivAt_ncGinv (η y 2)).scomp_of_eq (0 : ℝ) hτ (by simp)
  have hK := (hasDerivAt_jmat (u y 2 + η y 2)).scomp_of_eq (0 : ℝ) hτ' (by simp)
  have hL : HasDerivAt (fun s : ℝ => T + s • T') T' 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const T').const_add T
  have hM := (hL.add (hK.clm_comp (hL.clm_comp (hasDerivAt_const (0 : ℝ) j)))).const_smul
    (1 / 2 : ℝ)
  have hP := (hasDerivAt_const (0 : ℝ) (ncMap_PhiInv (u y 2))).clm_comp hM
  have hF := hG.clm_comp hP
  simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, zero_mul, add_zero, zero_smul,
    ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp] at hF
  refine hF.congr_deriv ?_
  ext v : 1
  simp only [ncGen_lin, ncGen_C, ncGen_Z, ncJv, dbarVar, NodalSurface.dbar, tu_eq_dForm,
    jR4_J_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul, T, T', j, PiLp.proj_apply,
    Pi.add_apply, PiLp.add_apply, zero_apply, zero_add]
  module

lemma ncGen_dForm_const (e : Euc4) (y : sphere3.S) :
    dForm (X := sphere3) (fun _ : sphere3.S => e) y = 0 :=
  mfderiv_const (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, Euc4)) (c := e)

include hus hη in
/-- **`Z` is anti-linear** for `(j, J(0))`: `g(η + s e)` is anti-linear for every `s`
(`ncGen_g_mem`), so is its derivative in `s`, which is `Z e`. -/
theorem ncGen_isAntiZ : IsAntiZ (jR4.J 0) (ncGen_Z u η) := by
  intro y e v
  have hξ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ (fun _ : sphere3.S => e) := contMDiff_const
  have hF := hasDerivAt_ncGen_g hus hη hξ y
  have hL : ncGen_lin u η (fun _ => e) y = ncGen_Z u η y e := by
    simp only [ncGen_lin, dbarVar, ncGen_dForm_const, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_zero, add_zero, smul_zero, zero_add]
  rw [hL] at hF
  have H1 := (hasDerivAt_const (0 : ℝ) (jR4.J 0)).clm_comp hF
  have H2 := (hF.clm_comp (hasDerivAt_const (0 : ℝ) (sphere3.j.J y))).neg
  have e1 : (fun s : ℝ => (jR4.J 0).comp (ncGen_g u (η + s • fun _ => e) y)) =
      fun s => -((ncGen_g u (η + s • fun _ => e) y).comp (sphere3.j.J y)) := by
    funext s
    ext1 w
    exact (NodalSurface.mem_antiLinearForms jR4 sphere3).1 (ncGen_g_mem u _ y) w
  rw [e1] at H1
  have hu := congrArg (fun L => L v) (H1.unique H2)
  simpa using hu

include hus hη in
/-- **`Z` is smooth in the disc charts.** -/
theorem ncGen_isDiscSmooth_Z : IsDiscSmooth (ncGen_Z u η) := by
  intro c ε hε e w
  have hw := hus.add hη
  set F : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] Euc4 := fderiv ℝ fun p => (u + η) (sphere3.discPt c ε p)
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
  set gt : ℝ × ℝ → ℝ := fun p => η (sphere3.discPt c ε p) 2
  set ga : ℝ × ℝ → ℝ := fun p => u (sphere3.discPt c ε p) 2
  have hgt : ContDiff ℝ ∞ gt := (pr4 2).contDiff.comp (contDiff_comp_discPt' hη c ε)
  have hga : ContDiff ℝ ∞ ga := (pr4 2).contDiff.comp (contDiff_comp_discPt' hus c ε)
  set S : ℝ × ℝ → E2 → Euc4 := fun p w' => ∑ d : Fin 2, w' d • (ε⁻¹ • F p (dir2 d))
  have heq : (fun p => ncGen_Z u η (sphere3.discPt c ε p) e (tangentCoordChange 𝓘(ℝ, E2) c
      (sphere3.discPt c ε p) (sphere3.discPt c ε p) w)) = fun p => e 2 •
        (ncGinvD (gt p) (ncMap_PhiInv (ga p) ((1 / 2 : ℝ) • (S p w +
          jmat (ga p + gt p) (S p (jMat c (sphere3.discPt c ε p) w))))) +
          (1 / 2 : ℝ) • ncGinv (gt p) (ncMap_PhiInv (ga p)
            (ncJD (ga p + gt p) (S p (jMat c (sphere3.discPt c ε p) w))))) := by
    funext p
    have hj := tcc_jMat (discPt_mem_source sphere3_chartsOnto c ε p) w
    simp only [ncGen_Z, NodalSurface.dbar, tu_eq_dForm, ContinuousLinearMap.smulRight_apply,
      add_apply, smul_apply, ContinuousLinearMap.comp_apply, map_add, map_smul, PiLp.proj_apply,
      jR4_J_apply, ← hj, hm, S, gt, ga, Pi.add_apply, PiLp.add_apply]
  rw [heq]
  have hj : ContDiff ℝ ∞ fun p => jMat c (sphere3.discPt c ε p) w :=
    (contDiff_jMat sphere3_chartsOnto c ε).clm_apply contDiff_const
  have hS : ∀ {W : ℝ × ℝ → E2}, ContDiff ℝ ∞ W → ContDiff ℝ ∞ fun p => S p (W p) := fun hW =>
    ContDiff.sum fun d _ => ((EuclideanSpace.proj d : E2 →L[ℝ] ℝ).contDiff.comp hW).smul
      ((hF.clm_apply (contDiff_const (c := dir2 d))).const_smul (ε⁻¹ : ℝ))
  have hPhiInv : ContDiff ℝ ∞ fun p => ncMap_PhiInv (ga p) :=
    contDiff_const.sub (hga.smul contDiff_const)
  have h1 : ContDiff ℝ ∞ fun p => ncGinvD (gt p) (ncMap_PhiInv (ga p) ((1 / 2 : ℝ) • (S p w +
      jmat (ga p + gt p) (S p (jMat c (sphere3.discPt c ε p) w))))) :=
    (contDiff_ncGinvD.comp hgt).clm_apply (hPhiInv.clm_apply (((hS contDiff_const).add
      ((contDiff_jmat.comp (hga.add hgt)).clm_apply (hS hj))).const_smul (1 / 2 : ℝ)))
  have h2 : ContDiff ℝ ∞ fun p => ncGinv (gt p) (ncMap_PhiInv (ga p)
      (ncJD (ga p + gt p) (S p (jMat c (sphere3.discPt c ε p) w)))) :=
    (contDiff_ncGinv.comp hgt).clm_apply (hPhiInv.clm_apply
      ((contDiff_ncJD.comp (hga.add hgt)).clm_apply (hS hj)))
  exact (h1.add (h2.const_smul (1 / 2 : ℝ))).const_smul (e 2)

end Coef

/-! ## 2. The linearization as an sc-operator -/

section Op

variable {A : SectionAtlas (E := Euc4) sphere3 (fun _ => (0 : Euc4))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {u : Section Euc4 sphere3} (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ u)
  {η : Section Euc4 sphere3} (hη : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ η)

/-- **The linearization of `g` at a smooth `η`** as an sc-operator
`H^{3,δ₀}_c(S², u*TQ) → H^{2,δ₀}` (fibre at `0`): `ξ ↦ C ∂̄_{J(u + η)} ξ + Z ξ`. -/
def ncGen_D3 : ScOperator (secSc A δ h0 hmono) (fibSc jR4 A δ h0 hmono) :=
  dbarCR jR4 G δ h0 hmono (ncGen_isSmoothMat_C hus hη) (ncGen_isSmoothMat_C' hus hη)
    (ncGen_C'_C (u := u) (η := η)) (ncGen_C_C' (u := u) (η := η)) (ncGen_isDiscSmooth_Z hus hη)
    (ncGen_isAntiZ hus hη)

/-- `ncGen_D3 η` represents `D g(η)` on the smooth sections. -/
theorem ncGen_isFormRep_D3 {ξ : Section Euc4 sphere3} (hξ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ ξ) :
    IsFormRep (ncGen_lin u η ξ) (ncGen_D3 G δ h0 hmono hus hη 0
      ⟨smoothBlocks A δ h0 hmono hξ, smoothBlocks_mem A δ h0 hmono hξ⟩).1 :=
  isFormRep_varCR_dbar jR4 G δ h0 hmono (ncGen_isSmoothMat_C hus hη) (ncGen_isSmoothMat_C' hus hη)
    (ncGen_C'_C (u := u) (η := η)) (ncGen_C_C' (u := u) (η := η)) (ncGen_isDiscSmooth_Z hus hη)
    (ncGen_isAntiZ hus hη) ncGen_C_conj hξ

/-- **`ncGen_D3 η` is sc-Fredholm of index `4`**, every level map is Fredholm of index `4`, and it
is regularizing. -/
theorem ncGen_D3_isScFredholm (hδ : 0 < δ 0) :
    IsScFredholm (ncGen_D3 G δ h0 hmono hus hη) ∧ scIndex (ncGen_D3 G δ h0 hmono hus hη) = 4 ∧
      (∀ m, (ncGen_D3 G δ h0 hmono hus hη m).IsFredholm ∧
        fredholmIndex (ncGen_D3 G δ h0 hmono hus hη m) = 4) ∧
      (ncGen_D3 G δ h0 hmono hus hη).IsRegularizing := by
  obtain ⟨h1, h2, h3, h4⟩ := dbarCR_isScFredholm jR4 G δ h0 hmono (ncGen_isSmoothMat_C hus hη)
    (ncGen_isSmoothMat_C' hus hη) (ncGen_C'_C (u := u) (η := η)) (ncGen_C_C' (u := u) (η := η))
    (ncGen_isDiscSmooth_Z hus hη) (ncGen_isAntiZ hus hη) hδ
  rw [finrank_euc4] at h2 h3
  exact ⟨h1, by exact_mod_cast h2, fun m => ⟨(h3 m).1, by exact_mod_cast (h3 m).2⟩, h4⟩

include hη in
/-- **The derivative of the level map of `g` represents `D g(η)`** at the blocks of a smooth
`η`, along smooth `ξ`. -/
theorem ncGen_isFormRep_DGL {ξ : Section Euc4 sphere3}
    (hξ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ ξ) :
    IsFormRep (ncGen_lin u η ξ) (fderiv ℝ (ncGen_GL G δ h0 hmono hus 0)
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
  have hF : HasFDerivAt (ncGen_GL G δ h0 hmono hus 0)
      (fderiv ℝ (ncGen_GL G δ h0 hmono hus 0) v) (v + (0 : ℝ) • w) := by
    rw [zero_smul, add_zero]
    exact ((ncGen_contDiff_GL G δ h0 hmono hus 0).differentiable (by simp) v).hasFDerivAt
  have hW := ((hF.comp_hasDerivAt (0 : ℝ) hl).tendsto_slope_zero).comp hs
  simp only [Function.comp_def, zero_add, zero_smul, add_zero] at hW
  refine ncFull_isFormRep_of_tendsto hnn hW
    (ξs := fun n => (s n)⁻¹ • (ncGen_g u (η + s n • ξ) - ncGen_g u η)) (fun n => ?_) (fun y => ?_)
  · have hrv := isRep_smoothBlocks A δ h0 hmono hη
    have hrw := isRep_smoothBlocks A δ h0 hmono hξ
    have h1 := ncGen_isFormRep_GL G δ h0 hmono hus
      (ncFull_isContSection (hη.continuous.add (hξ.continuous.const_smul (s n))))
      (hrv.add (hrw.smul (s n)))
    have h2 := ncGen_isFormRep_GL G δ h0 hmono hus (ncFull_isContSection hη.continuous) hrv
    exact (h1.sub h2).smul (s n)⁻¹
  · have hd := ((hasDerivAt_ncGen_g hus hη hξ y).tendsto_slope_zero).comp hs
    simp only [Function.comp_def, zero_add, zero_smul, add_zero] at hd
    refine hd.congr fun n => ?_
    simp only [Pi.smul_apply, Pi.sub_apply]

include hη in
/-- **At the blocks of a smooth `η` the derivative of `g` is `ncGen_D3 η`** on
`H^{3,δ₀}_c(S², u*TQ)`. -/
theorem ncGen_DGL_eq (x : (secSc A δ h0 hmono) 0) :
    fderiv ℝ (ncGen_GL G δ h0 hmono hus 0) (smoothBlocks A δ h0 hmono hη) x.1 =
      (ncGen_D3 G δ h0 hmono hus hη 0 x).1 := by
  set L₁ : (secSc A δ h0 hmono) 0 →L[ℝ] (fibreBlocks A δ h0 hmono) 0 :=
    (fderiv ℝ (ncGen_GL G δ h0 hmono hus 0) (smoothBlocks A δ h0 hmono hη)).comp
      (sectionSpace A δ h0 hmono).subtypeL
  set L₂ : (secSc A δ h0 hmono) 0 →L[ℝ] (fibreBlocks A δ h0 hmono) 0 :=
    (fibreSpace jR4 A δ h0 hmono).subtypeL.comp (ncGen_D3 G δ h0 hmono hus hη 0)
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
    exact (ncGen_isFormRep_DGL G δ h0 hmono hus hη hξ).unique
      (ncGen_isFormRep_D3 G δ h0 hmono hus hη hξ)
  exact congrArg (fun L : (secSc A δ h0 hmono) 0 →L[ℝ] (fibreBlocks A δ h0 hmono) 0 => L x) hL

/-- **The linearization of `f_u` at a smooth `η`**: `Φ_{u₂} ∘ D g(η)`, as an sc-operator from
`H^{3,δ₀}_c(S², u*TQ)` to the fibre at `u`. -/
abbrev ncGen_DF : ScOperator (secSc A δ h0 hmono) (ncGen_fibSc hus A δ h0 hmono) :=
  (ncGen_fibIso hus A δ h0 hmono).toScOperator.comp (ncGen_D3 G δ h0 hmono hus hη)

include hη in
/-- The derivative of `f_u` at the blocks of a smooth `η` is `ncGen_DF η` on level `0`. -/
theorem ncGen_hasFDerivAt_F :
    HasFDerivAt (ncGen_F G δ h0 hmono hus) (ncGen_DF G δ h0 hmono hus hη 0)
      (ncFull_pt δ h0 hmono hη) := by
  apply ncBlock_hasFDerivAt_subtype (C := ncGen_fibreSpace u A δ h0 hmono)
  have hG := ((ncGen_contDiff_GL G δ h0 hmono hus 0).differentiable (by simp)
    (smoothBlocks A δ h0 hmono hη)).hasFDerivAt
  have h := ((ncGen_mulPhi hus A δ h0 hmono 0).hasFDerivAt.comp _ hG).comp
    (ncFull_pt δ h0 hmono hη) (sectionSpace A δ h0 hmono).subtypeL.hasFDerivAt
  refine h.congr_fderiv ?_
  ext x : 1
  exact congrArg (ncGen_mulPhi hus A δ h0 hmono 0) (ncGen_DGL_eq G δ h0 hmono hus hη x)

include hη in
/-- **At a point over the blocks of a smooth `η`, `Df_u = Φ_{u₂} D g(η)`.** -/
theorem ncGen_scDeriv_smooth {x : (secSc A δ h0 hmono) 1}
    (hx : (secSc A δ h0 hmono).toBase 1 x = ncFull_pt δ h0 hmono hη) :
    scDeriv univ (ncGen_F G δ h0 hmono hus) x = ncGen_DF G δ h0 hmono hus hη 0 :=
  scDeriv_eq_of_hasFDerivAt (relOpen_of_isOpen isOpen_univ)
    (ncGen_isScSmooth G δ h0 hmono hus).isSc1 (mem_univ _)
    (by rw [hx]; exact ncGen_hasFDerivAt_F G δ h0 hmono hus hη)

include hη in
/-- **The linearization of `f_u` at a smooth point over the blocks of a smooth `η`** is
`Φ_{u₂} ∘ D g(η)`, as an sc-operator. -/
theorem ncGen_derivOpAt_smooth {x : (secSc A δ h0 hmono) 1}
    (hx : x ∈ (secSc A δ h0 hmono).lvlSet univ 1) (hs : x ∈ (secSc A δ h0 hmono).smoothLvl 1)
    (hxη : (secSc A δ h0 hmono).toBase 1 x = ncFull_pt δ h0 hmono hη) :
    derivOpAt (ncGen_isScSmooth G δ h0 hmono hus) hx hs = ncGen_DF G δ h0 hmono hus hη :=
  ScOperator.ext_base (by rw [derivOpAt_zero, ncGen_scDeriv_smooth G δ h0 hmono hus hη hxη])

/-- **An isomorphism after a Fredholm operator**, on one level. -/
lemma ncGen_isFredholm_equiv_comp {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {T : X →L[ℝ] Y} (hT : T.IsFredholm) (S : Y ≃L[ℝ] Z) :
    ((S : Y →L[ℝ] Z).comp T).IsFredholm ∧ fredholmIndex ((S : Y →L[ℝ] Z).comp T) =
      fredholmIndex T := by
  have h := isFredholm_equiv_comp_equiv hT (ContinuousLinearEquiv.refl ℝ X) S
  have e : (S : Y →L[ℝ] Z).comp (T.comp ((ContinuousLinearEquiv.refl ℝ X : X ≃L[ℝ] X) :
      X →L[ℝ] X)) = (S : Y →L[ℝ] Z).comp T := by
    ext x; simp
  rw [e] at h
  exact h

/-- `ncGen_DF η` is sc-Fredholm of index `4`, every level map is Fredholm of index `4`, and it is
regularizing. -/
theorem ncGen_DF_isScFredholm (hδ : 0 < δ 0) :
    IsScFredholm (ncGen_DF G δ h0 hmono hus hη) ∧ scIndex (ncGen_DF G δ h0 hmono hus hη) = 4 ∧
      (∀ m, (ncGen_DF G δ h0 hmono hus hη m).IsFredholm ∧
        fredholmIndex (ncGen_DF G δ h0 hmono hus hη m) = 4) ∧
      (ncGen_DF G δ h0 hmono hus hη).IsRegularizing := by
  obtain ⟨h1, h2, h3, -⟩ := ncGen_D3_isScFredholm G δ h0 hmono hus hη hδ
  obtain ⟨k1, k2⟩ := isScFredholm_scIso_comp h1 (ncGen_fibIso hus A δ h0 hmono)
  refine ⟨k1, k2.trans h2, fun m => ?_, (isScFredholm_iff.1 k1).2⟩
  obtain ⟨l1, l2⟩ := ncGen_isFredholm_equiv_comp (h3 m).1 (ncGen_fibIso hus A δ h0 hmono m)
  exact ⟨l1, l2.trans (h3 m).2⟩

/-- **At every smooth point the linearization of `f_u` is sc-Fredholm of index
`4 = 2n + 2c₁(u*TQ) − 6 + 6`** (`n = 2`, `u*TQ` trivial), every level map is Fredholm of index
`4`, and it is regularizing.  The smooth point is the tuple of blocks of a smooth section
(`ncFull_smoothPts`). -/
theorem ncGen_derivOpAt_isScFredholm (hδ : 0 < δ 0) {x : (secSc A δ h0 hmono) 1}
    (hx : x ∈ (secSc A δ h0 hmono).lvlSet univ 1) (hs : x ∈ (secSc A δ h0 hmono).smoothLvl 1) :
    IsScFredholm (derivOpAt (ncGen_isScSmooth G δ h0 hmono hus) hx hs) ∧
      scIndex (derivOpAt (ncGen_isScSmooth G δ h0 hmono hus) hx hs) = 4 ∧
      (∀ m, (derivOpAt (ncGen_isScSmooth G δ h0 hmono hus) hx hs m).IsFredholm ∧
        fredholmIndex (derivOpAt (ncGen_isScSmooth G δ h0 hmono hus) hx hs m) = 4) ∧
      (derivOpAt (ncGen_isScSmooth G δ h0 hmono hus) hx hs).IsRegularizing := by
  obtain ⟨η', hη', he⟩ := ncFull_smoothPts δ h0 hmono _ hs
  rw [ncGen_derivOpAt_smooth G δ h0 hmono hus hη' hx hs he]
  exact ncGen_DF_isScFredholm G δ h0 hmono hus hη' hδ

end Op

/-! ## 3. Bullet (3) of Proposition 4.23 -/

section Bullet3

variable {E F : ScBanach} {f : E 0 → F 0}
  (hmem : ∀ m (x : E m), f (E.toBase m x) ∈ range (F.toBase m))
  (hcd : ∀ m, ContDiff ℝ ∞ (levelMap f m))

include hmem hcd in
/-- **The derivative of a level map is the level of an sc-operator with the same base**: if
`T 0 = Df_0(ι y)`, then `Df_m(y) = T m`. -/
theorem ncGen_fderiv_level_eq (T : ScOperator E F) {m : ℕ} (y : E m)
    (hT : T 0 = fderiv ℝ (levelMap f 0) (E.toBase m y)) :
    fderiv ℝ (levelMap f m) y = T m := by
  have e : (F.toBase m) ∘ levelMap f m = levelMap f 0 ∘ E.toBase m := funext fun x => by
    simp only [Function.comp_apply, levelMap_zero, toBase_levelMap (hmem m x)]
  have h1 := (F.toBase m).hasFDerivAt.comp y
    (((hcd m).differentiable (by simp) y).hasFDerivAt)
  have h2 := (((hcd 0).differentiable (by simp) (E.toBase m y)).hasFDerivAt).comp y
    (E.toBase m).hasFDerivAt
  rw [e] at h1
  have h3 := h1.unique h2
  ext h : 1
  apply F.toBase_injective m
  have := congrArg (fun L : E m →L[ℝ] F 0 => L h) h3
  simp only [ContinuousLinearMap.comp_apply] at this
  rw [this, T.toBase_comm, hT]

end Bullet3

section Prop423

variable {A : SectionAtlas (E := Euc4) sphere3 (fun _ => (0 : Euc4))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {u : Section Euc4 sphere3} (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ u)

/-- On level `m`, at a point over the blocks of a smooth `η`, `Df_u = (Φ_{u₂} D g(η))_m`. -/
theorem ncGen_fderiv_smooth {η : Section Euc4 sphere3} (hη : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ η)
    {m : ℕ} {y : (secSc A δ h0 hmono) m}
    (hy : (secSc A δ h0 hmono).toBase m y = ncFull_pt δ h0 hmono hη) :
    fderiv ℝ (levelMap (ncGen_F G δ h0 hmono hus) m) y = ncGen_DF G δ h0 hmono hus hη m :=
  ncGen_fderiv_level_eq (ncGen_mapsTo_level G δ h0 hmono hus)
    (ncGen_contDiff_levelMap G δ h0 hmono hus) _ y (by
      rw [hy, funext (levelMap_zero (ncGen_F G δ h0 hmono hus))]
      exact (ncGen_hasFDerivAt_F G δ h0 hmono hus hη).fderiv.symm)

/-- **Bullet (3) of Proposition 4.23 at the centre `u`** (`A = 0`, `H` the section space).
`Df_m(p_j) → Df_m(p₀)` in the operator norm, `p₀` is a smooth point (the limit stays in the
finite-dimensional `K`), `Df_m(p₀)` is Fredholm, and the inclusion of the fibre levels is
compact. -/
theorem ncGen_prop_4_23_3 (hδ : 0 < δ 0) :
    ∀ (K : Submodule ℝ ((secSc A δ h0 hmono) 0)), FiniteDimensional ℝ K → K ≤ ⊤ →
      K ≤ (secSc A δ h0 hmono).smooth →
    ∀ (m : ℕ) (p : ℕ → (secSc A δ h0 hmono) (m + 1)) (p₀ : (secSc A δ h0 hmono) m)
      (h : ℕ → (secSc A δ h0 hmono) m) (y : ℕ → (ncGen_fibSc hus A δ h0 hmono) m)
      (z : ℕ → (ncGen_fibSc hus A δ h0 hmono) (m + 1)),
      (∀ j, (secSc A δ h0 hmono).toBase (m + 1) (p j) ∈ ⊥ ⊔ K ∧
        p j ∈ (secSc A δ h0 hmono).lvlSet univ (m + 1)) →
      (secSc A δ h0 hmono).toBase m p₀ ∈ univ →
      Tendsto (fun j => (secSc A δ h0 hmono).incl m (p j)) atTop (𝓝 p₀) →
      (∀ j, h j ∈ (secSc A δ h0 hmono).levelSub ⊤ m) → (∃ M : ℝ, ∀ j, ‖h j‖ ≤ M) →
      (∀ j, levelDeriv (scDeriv univ (ncGen_F G δ h0 hmono hus)) m (p j) (h j) =
        y j + (ncGen_fibSc hus A δ h0 hmono).incl m (z j)) →
      Tendsto y atTop (𝓝 0) → (∃ M : ℝ, ∀ j, ‖z j‖ ≤ M) →
      ∃ (h₀ : (secSc A δ h0 hmono) m) (φ : ℕ → ℕ), StrictMono φ ∧
        Tendsto (h ∘ φ) atTop (𝓝 h₀) := by
  intro K _ _ hKs m p p₀ h y z hp _ hpt _ hhb hD hy hz
  have hp0K : (secSc A δ h0 hmono).toBase m p₀ ∈ K := by
    refine K.closed_of_finiteDimensional.mem_of_tendsto
      ((((secSc A δ h0 hmono).toBase m).continuous.tendsto p₀).comp hpt)
      (Eventually.of_forall fun j => ?_)
    have := (hp j).1
    rw [bot_sup_eq] at this
    exact this
  obtain ⟨η₀, hη₀, he⟩ := ncFull_smoothPts δ h0 hmono _ (hKs hp0K)
  set D := fderiv ℝ (levelMap (ncGen_F G δ h0 hmono hus) m)
  set T₀ := D p₀
  have hF : T₀.IsFredholm := by
    rw [show T₀ = ncGen_DF G δ h0 hmono hus hη₀ m from ncGen_fderiv_smooth G δ h0 hmono hus hη₀ he]
    exact ((ncGen_DF_isScFredholm G δ h0 hmono hus hη₀ hδ).2.2.1 m).1
  set T : ℕ → (secSc A δ h0 hmono) m →L[ℝ] (ncGen_fibSc hus A δ h0 hmono) m :=
    fun j => D ((secSc A δ h0 hmono).incl m (p j))
  have hconv : Tendsto T atTop (𝓝 T₀) :=
    (((ncGen_contDiff_levelMap G δ h0 hmono hus m).continuous_fderiv (by simp)).tendsto p₀).comp hpt
  have hTj : ∀ j, T j (h j) = y j + (ncGen_fibSc hus A δ h0 hmono).incl m (z j) := fun j => by
    rw [← hD j, ncGen_levelDeriv_eq]
  obtain ⟨Mh, hMh⟩ := hhb
  have herr : Tendsto (fun j => (T₀ - T j) (h j)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun j => ((T₀ - T j).le_opNorm (h j)).trans
      (mul_le_mul_of_nonneg_left ((hMh j).trans (le_max_left Mh 0)) (norm_nonneg _))) ?_
    have := ((tendsto_const_nhds (x := T₀)).sub hconv).norm.mul_const (max Mh 0)
    simpa using this
  obtain ⟨M, hM⟩ := hz
  obtain ⟨Kc, hKc, hsub⟩ :=
    ((ncGen_fibSc hus A δ h0 hmono).incl_isCompactOperator m).image_closedBall_subset_compact
      (f := ((ncGen_fibSc hus A δ h0 hmono).incl m).toLinearMap) M
  have hmem : ∀ j, (ncGen_fibSc hus A δ h0 hmono).incl m (z j) ∈ Kc := fun j =>
    hsub ⟨z j, by rw [Metric.mem_closedBall, dist_zero_right]; exact hM j, rfl⟩
  obtain ⟨c, -, φ, hφ, hlim⟩ := hKc.tendsto_subseq hmem
  have hc : Tendsto (fun j => T₀ ((h ∘ φ) j)) atTop (𝓝 (0 + c + 0)) := by
    have e : ∀ j, T₀ ((h ∘ φ) j) = y (φ j) + (ncGen_fibSc hus A δ h0 hmono).incl m (z (φ j)) +
        (T₀ - T (φ j)) (h (φ j)) := fun j => by
      rw [← hTj, Function.comp_apply, sub_apply]; abel
    simp only [e]
    exact ((hy.comp hφ.tendsto_atTop).add hlim).add (herr.comp hφ.tendsto_atTop)
  obtain ⟨h₀, ψ, hψ, hlim'⟩ :=
    exists_tendsto_subseq_of_isFredholm hF ⟨Mh, fun j => hMh (φ j)⟩ hc
  exact ⟨h₀, φ ∘ ψ, hφ.comp hψ, hlim'⟩

end Prop423

end GWMemoir
