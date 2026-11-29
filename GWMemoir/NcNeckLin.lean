import GWMemoir.NcNeckWitness
import GWMemoir.NcNodeDerCoef

/-!
# The linearization near the node at a map nonconstant there

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.8 (p. 104),
on two spheres joined at a node with the standard neck charts, `Q = E`.

Near the node the section at `u`, read in the frame `C = 1 + c`, `C(y) = Γ(u(y), 0)⁻¹`, is
`½ (C dw + J₀ C dw j)`, `w = u + η` (`GWMemoir.NcNeckWitness`), so its linearization in `η` is

  `L ξ = ½ (C dξ + J₀ C dξ j) = D((1 + c)ξ) − Z_c ξ`,   `Z_c = ½ (dc + J₀ dc j)`

(the product rule `d(cξ) = (dc) ξ + c dξ`, `ncDer_dForm_mul`).

* `ncNeck_ZC_discSmooth`, `ncNeck_ZC_anti`: for `c` smooth, `Z_c` is smooth in the disc charts
  and anti-linear for `(j, J₀)` when `J₀² = −1`.
* **`ncNeck_ZC_neck`**: on the necks, `Z_c(σ)(·)(∂_s σ) = ½ (∂_s (c ∘ σ) + J₀ ∂_t (c ∘ σ))`, and
  with `c̃ = c ∘ σ₋₁⁻¹` this is `M(w) = ½ (dc̃_w(−2πw) + J₀ dc̃_w(−2πi w))`, smooth in `w` with
  `M(0) = 0`; so `Z_c` and `−Z_c` have decay on the necks (`NcNeckZ`).
* `ncNeckZ_neg`, `ncNeckAnti_neg`: decay on the necks and anti-linearity pass to `−Z`.
* `ncNeck_projF_frame`: `½ (C dη + J₀ C dη j) = D((1 + c)η) − Z_c η` at a differentiable `η`.
* **`ncNeck_isFormRep_lin`**: for a smooth section `η` with representative `v`,
  `D(v + M_c v) + K_{−Z_c} v` represents `½ (C dη + J₀ C dη j)`.
* **`ncNeck_lin_witness`**: for the witness of `GWMemoir.NcNeckWitness` (`u` nonconstant on every
  neck, arbitrarily close to the node), the operators `ncNeckFam a` with `c = Γ(u, 0)⁻¹ − 1` and
  `Z = −Z_c` are sc-Fredholm of index `2`; outside `0 < |a| < a₀`, on level `0`, they are
  `T_a ξ + D(cξ) + K_{−Z_c} ξ` (`ncNeckFam_zero_val_not`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open NcNodeData (ncDerdC ncDerZC ncDerZC_apply ncDer_mfderiv_apply_const
  ncDer_contDiff_comp_discPt ncDer_dForm_mul ncDer_projF_apply)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. `Z_c` in the disc charts -/

section Disc

variable (J₀ : E →L[ℝ] E) {c : twoSpheres.S → E →L[ℝ] E}
  (hc : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E →L[ℝ] E) ∞ c)

include hc in
lemma ncNeck_ZC_discSmooth : NcFrDiscSmooth (ncDerZC J₀ c) := by
  intro x ε hε e w
  set F : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] E := fderiv ℝ fun p => c (twoSpheres.discPt x ε p) e
  have hF : ContDiff ℝ ∞ F :=
    (contDiff_infty_iff_fderiv.1 ((ncDer_contDiff_comp_discPt hc x ε).clm_apply
      contDiff_const)).2
  have hm : ∀ p (w' : E2), ncDerdC c (twoSpheres.discPt x ε p) e
      (tangentCoordChange 𝓘(ℝ, E2) x (twoSpheres.discPt x ε p) (twoSpheres.discPt x ε p) w') =
        ∑ d : Fin 2, w' d • (ε⁻¹ • F p (dir2 d)) := by
    intro p w'
    have hd : DifferentiableAt ℝ (fun p => c (twoSpheres.discPt x ε p) e) p :=
      ((ncDer_contDiff_comp_discPt hc x ε).clm_apply contDiff_const).differentiable (by simp) _
    obtain ⟨-, h⟩ := mfderiv_of_disc (f := fun y' => c y' e) twoSpheres_chartsOnto
      hε.ne' hd
    have hexp := clm_E2_expand ((ncDerdC c (twoSpheres.discPt x ε p) e).comp
      (tangentCoordChange 𝓘(ℝ, E2) x (twoSpheres.discPt x ε p) (twoSpheres.discPt x ε p))) w'
    simp only [ContinuousLinearMap.comp_apply] at hexp
    rw [hexp]
    exact Finset.sum_congr rfl fun d _ =>
      congrArg (w' d • ·) ((ncDer_mfderiv_apply_const hc _ e _).symm.trans (h d))
  have heq : (fun p => ncDerZC J₀ c (twoSpheres.discPt x ε p) e
      (tangentCoordChange 𝓘(ℝ, E2) x (twoSpheres.discPt x ε p) (twoSpheres.discPt x ε p) w)) =
      fun p => (1 / 2 : ℝ) • (∑ d : Fin 2, w d • (ε⁻¹ • F p (dir2 d)) + J₀ (∑ d : Fin 2,
        (jMat x (twoSpheres.discPt x ε p) w) d • (ε⁻¹ • F p (dir2 d)))) := by
    funext p
    rw [ncDerZC_apply, ← tcc_jMat (discPt_mem_source twoSpheres_chartsOnto x ε p), hm, hm]
  rw [heq]
  have hj : ContDiff ℝ ∞ fun p => jMat x (twoSpheres.discPt x ε p) w :=
    (contDiff_jMat twoSpheres_chartsOnto x ε).clm_apply contDiff_const
  refine contDiff_const.smul (ContDiff.add (ContDiff.sum fun d _ => contDiff_const.smul
    (contDiff_const.smul (hF.clm_apply contDiff_const))) (J₀.contDiff.comp
      (ContDiff.sum fun d _ => ?_)))
  exact ((EuclideanSpace.proj d : E2 →L[ℝ] ℝ).contDiff.comp hj).smul
    (contDiff_const.smul (hF.clm_apply contDiff_const))

/-- **`Z_c` is anti-linear** for `(j, J₀)` when `J₀² = −1`. -/
lemma ncNeck_ZC_anti (hJ : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E) :
    NcFrAntiZ J₀ (ncDerZC J₀ c) := by
  intro y e v
  have h1 := congrArg (fun L : E →L[ℝ] E => L (ncDerdC c y e (twoSpheres.j.J y v))) hJ
  have h2 := congrArg (fun L : E2 →L[ℝ] E2 => L v) (twoSpheres.j.sq y)
  simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply, ContinuousLinearMap.id_apply]
    at h1 h2
  simp only [ncDerZC_apply, h2, map_neg, map_smul, map_add, h1]
  module

end Disc

/-! ## 2. `Z_c` on the necks -/

section Neck

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {q : Q} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hA : IsStdNeck A)
  (hsm : NeckSmooth A) (J₀ : E →L[ℝ] E) {c : twoSpheres.S → E →L[ℝ] E}
  (hc : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E →L[ℝ] E) ∞ c)

include hA hsm hc in
/-- On a neck, `Z_c(σ)(·)(∂_s σ) = ½ (∂_s (c ∘ σ) + J₀ ∂_t (c ∘ σ))`. -/
lemma ncNeck_ZC_polar (j : Fin A.nn) (p : ℝ × ℝ) (e : E) :
    ncDerZC J₀ c (twoSpheres.polar (A.hol j) p) e
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (twoSpheres.polar (A.hol j)) p (1, 0)) =
      (1 / 2 : ℝ) • (fderiv ℝ (fun q => c (twoSpheres.polar (A.hol j) q) e) p (1, 0) +
        J₀ (fderiv ℝ (fun q => c (twoSpheres.polar (A.hol j) q) e) p (0, 1))) := by
  have ht : (A.hol j).target = univ := by rw [hA j]; exact NcNodeData.nodeChart_target _
  have hp : expPolar p ∈ (A.hol j).target := by rw [ht]; trivial
  obtain ⟨hσ, hj⟩ := polar_deriv (A.isHol j) hp (hsm j _ hp)
  have hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun y' => c y' e)
      (twoSpheres.polar (A.hol j) p) :=
    ((hc.clm_apply contMDiff_const) _).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp p hd hσ
  rw [mfderiv_eq_fderiv] at hcomp
  have h10 : fderiv ℝ (fun q => c (twoSpheres.polar (A.hol j) q) e) p (1, 0) =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun y' => c y' e) (twoSpheres.polar (A.hol j) p)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (twoSpheres.polar (A.hol j)) p (1, 0)) :=
    congrArg (fun L => L (1, 0)) hcomp
  have h01 : fderiv ℝ (fun q => c (twoSpheres.polar (A.hol j) q) e) p (0, 1) =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun y' => c y' e) (twoSpheres.polar (A.hol j) p)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (twoSpheres.polar (A.hol j)) p (0, 1)) :=
    congrArg (fun L => L (0, 1)) hcomp
  rw [h10, h01, hj, ncDer_mfderiv_apply_const hc]
  erw [ncDer_mfderiv_apply_const hc]
  rfl

/-- `c̃ = c ∘ σ₋₁⁻¹` on the sphere of the nodal point `j`. -/
def ncNeckCt (c : twoSpheres.S → E →L[ℝ] E) (j : Fin A.nn) (w : ℂ) : E →L[ℝ] E :=
  c (ncNeckSide (A.node j) (ncNeckTau w))

include hc in
lemma contDiff_ncNeckCt (j : Fin A.nn) : ContDiff ℝ ∞ (ncNeckCt (A := A) c j) :=
  contMDiff_iff_contDiff.1 (hc.comp ((contMDiff_ncNeckSide _).comp contMDiff_ncNeckTau))

/-- `M(w) = ½ (dc̃_w(−2πw) + J₀ dc̃_w(−2πi w))`. -/
def ncNeckZM (c : twoSpheres.S → E →L[ℝ] E) (j : Fin A.nn) (w : ℂ) : E →L[ℝ] E :=
  (1 / 2 : ℝ) • (fderiv ℝ (ncNeckCt (A := A) c j) w (-2 * (Real.pi : ℂ) * w) +
    J₀.comp (fderiv ℝ (ncNeckCt (A := A) c j) w (-2 * (Real.pi : ℂ) * Complex.I * w)))

include hc in
lemma contDiff_ncNeckZM (j : Fin A.nn) : ContDiff ℝ ∞ (ncNeckZM (A := A) J₀ c j) := by
  have hF := (contDiff_infty_iff_fderiv.1 (contDiff_ncNeckCt hc (A := A) j)).2
  have h1 : ContDiff ℝ ∞ fun w : ℂ => -2 * (Real.pi : ℂ) * w := contDiff_const.mul contDiff_id
  have h2 : ContDiff ℝ ∞ fun w : ℂ => -2 * (Real.pi : ℂ) * Complex.I * w :=
    contDiff_const.mul contDiff_id
  exact (contDiff_const (c := (1 / 2 : ℝ))).smul ((hF.clm_apply h1).add
    ((contDiff_const (c := J₀)).clm_comp (hF.clm_apply h2)))

lemma ncNeckZM_zero (j : Fin A.nn) : ncNeckZM (A := A) J₀ c j 0 = 0 := by
  simp [ncNeckZM]

include hA hsm hc in
/-- **`Z_c` on the necks is `M(e^{-2π(s+it)})`.** -/
theorem ncNeck_ZC_neck (j : Fin A.nn) (p : ℝ × ℝ) :
    ncFrZEval (ncDerZC J₀ c) (twoSpheres.polar (A.hol j) p)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (twoSpheres.polar (A.hol j)) p (1, 0)) =
      ncNeckZM (A := A) J₀ c j (expPolar p) := by
  have hCt := contDiff_ncNeckCt hc (A := A) j
  have eP : ∀ q : ℝ × ℝ, ePol 0 q = expPolar q := fun q => by simp [ePol]
  have hfun : ∀ e : E, (fun q => c (twoSpheres.polar (A.hol j) q) e) =
      fun q => ncNeckCt (A := A) c j (ePol 0 q) e := fun e => by
    funext q
    rw [eP, ncNeck_polar hA]
    rfl
  ext1 e
  have hD : HasFDerivAt (fun q => ncNeckCt (A := A) c j (ePol 0 q) e)
      ((ContinuousLinearMap.apply ℝ E e).comp ((fderiv ℝ (ncNeckCt (A := A) c j) (ePol 0 p)).comp
        (fderiv ℝ (ePol 0) p))) p := by
    have h1 := ((hCt.differentiable (by simp)) (ePol 0 p)).hasFDerivAt.comp p
      (((contDiff_ePol 0).differentiable (by simp)) p).hasFDerivAt
    exact (ContinuousLinearMap.apply ℝ E e).hasFDerivAt.comp p h1
  change ncDerZC J₀ c _ e _ = _
  rw [ncNeck_ZC_polar hA hsm J₀ hc, hfun e, hD.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, fderiv_ePol_s,
    fderiv_ePol_t, eP, ncNeckZM, _root_.smul_apply, _root_.add_apply]

include hA hsm hc in
/-- **`Z_c` has decay on the necks.** -/
theorem ncNeck_ZC_ncNeckZ : NcNeckZ A (ncDerZC J₀ c) := by
  refine ⟨ncNeck_ZC_discSmooth J₀ hc, fun j k l => ⟨fun w => Jc (ncNeckZM (A := A) J₀ c j w) k l,
    (crdL k).contDiff.comp ((contDiff_ncNeckZM J₀ hc j).clm_apply contDiff_const), ?_,
    fun p _ => ?_⟩⟩
  · simp [ncNeckZM_zero, Jc]
  · simp only [ncNeckZEnt]
    rw [ncNeck_ZC_neck hA hsm J₀ hc]

end Neck

/-! ## 3. The sign of `Z_c` and the representation -/

section Rep

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {q : Q} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}

/-- With `Z`, `−Z` has decay on the necks. -/
lemma ncNeckZ_neg {Z : twoSpheres.S → E →L[ℝ] E2 →L[ℝ] E} (hZ : NcNeckZ A Z) :
    NcNeckZ A (-Z) := by
  refine ⟨fun x ε hε e w => ?_, fun j k l => ⟨fun w => -hZ.G j k l w, (hZ.smooth j k l).neg,
    by simp [hZ.zero], fun p hp => ?_⟩⟩
  · simpa using (hZ.1 x ε hε e w).neg
  · have h := hZ.eq j k l hp
    simp only [ncNeckZEnt, ncFrZEval, Jc] at h ⊢
    simp only [ContinuousLinearMap.comp_apply, Pi.neg_apply, _root_.neg_apply, map_neg]
      at h ⊢
    rw [h]

/-- With `Z` anti-linear, so is `−Z`. -/
lemma ncNeckAnti_neg {J₀ : E →L[ℝ] E} {Z : twoSpheres.S → E →L[ℝ] E2 →L[ℝ] E}
    (hZa : NcFrAntiZ J₀ Z) : NcFrAntiZ J₀ (-Z) := fun y e v => by
  simp [hZa y e v]

variable (J : AlmostComplexStructure E Q) (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hA : IsStdNeck A)
  (hδ : ∀ m, δ m < 2 * Real.pi) {c : twoSpheres.S → E →L[ℝ] E} (hc : NcNeckMat c)

include hc in
/-- `ξ ↦ ½ (C dξ + J₀ C dξ j)` splits as `D((1 + c)ξ) − Z_c ξ` at a differentiable section. -/
lemma ncNeck_projF_frame {η : Section E twoSpheres}
    (hd : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) η y) :
    projF (J.J q) (fun y => (ContinuousLinearMap.id ℝ E + c y).comp (dForm η y)) =
      projF (J.J q) (dForm (η + fun y => c y (η y))) +
        ncFrZerForm (-ncDerZC (J.J q) c) η := by
  funext y
  have hcd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun y => c y (η y)) y :=
    ((hc.1.mdifferentiable (by simp)) y).clm_apply (hd y)
  have hadd : dForm (X := twoSpheres) (η + fun y => c y (η y)) y =
      dForm (X := twoSpheres) η y + dForm (X := twoSpheres) (fun y => c y (η y)) y :=
    mfderiv_add (hd y) hcd
  have hpr := ncDer_dForm_mul hc.1 (hd y)
  ext w
  simp only [Pi.add_apply, ncDer_projF_apply, hadd, hpr, ncFrZerForm, Pi.neg_apply,
    _root_.neg_apply, ncDerZC_apply, ContinuousLinearMap.comp_apply, _root_.add_apply,
    _root_.smul_apply, map_add, ContinuousLinearMap.id_apply]
  module

include hsm hA in
/-- **The linearization on representatives**: for a smooth section `η` with representative `v`,
`D(v + M_c v) + K_{−Z_c} v` represents `½ (C dη + J₀ C dη j)`, `C = 1 + c`. -/
theorem ncNeck_isFormRep_lin {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) 0}
    (hη : IsContSection (fun _ => q) η) (hd : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) η y)
    (hr : IsRep η v) :
    IsFormRep (projF (J.J q) (fun y => (ContinuousLinearMap.id ℝ E + c y).comp (dForm η y)))
      (linOpN twoSpheres_chartsOnto G δ h0 hmono (J.J q)
          (v + ncNeckMulL A δ h0 hmono hδ hc 0 v) +
        ncNeckZerB A δ h0 hmono hδ (ncNeckZ_neg (ncNeck_ZC_ncNeckZ hA hsm (J.J q) hc.1)) v) := by
  rw [ncNeck_projF_frame J hc hd]
  exact (ncNeck_isFormRep_linOp_mul (J := J) (G := G) (δ := δ) (h0 := h0) (hmono := hmono)
    (hδ := hδ) (hc := hc) hsm hA hη hr).add (ncNeck_isFormRep_zer hr)

end Rep

/-! ## 4. The witness -/

/-- **Witness for the linearization**: for the data of `ncNeck_witness` (`u` nonconstant on every
neck, arbitrarily close to the node), the operators `ncNeckFam a` with `c = Γ(u, 0)⁻¹ − 1` and
the zeroth-order term `−Z_c` are sc-Fredholm of index `2` for every `a`. -/
theorem ncNeck_lin_witness :
    ∃ (A : SectionAtlas (E := NcJR2) twoSpheres (fun _ => (0 : NcJR2))) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A)
      (hc : NcNeckMat (ncNeckFrame ncNeckJ ncNeckU))
      (hc' : NcNeckMat (ncNeckFrameInv ncNeckJ ncNeckU)),
      (∀ j (S : ℝ), ∃ p : ℝ × ℝ, S ≤ p.1 ∧ ncNeckU (twoSpheres.polar (A.hol j) p) ≠ 0 ∧
        ncNeckFrame ncNeckJ ncNeckU (twoSpheres.polar (A.hol j) p) ≠ 0) ∧
      ∀ a : ℂ,
        IsScFredholm (ncNeckFam ncNeckJ.acs hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG hc hc'
          (ncNeckFrame_inv ncNeckJ) (ncNeckFrame_inv' ncNeckJ)
          (ncNeckZ_neg (ncNeck_ZC_ncNeckZ hA hsm (ncNeckJ.acs.J 0) hc.1))
          (ncNeckAnti_neg (ncNeck_ZC_anti _ (ncNeckJ.acs.sq 0))) a) ∧
        scIndex (ncNeckFam ncNeckJ.acs hsm G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG hc hc'
          (ncNeckFrame_inv ncNeckJ) (ncNeckFrame_inv' ncNeckJ)
          (ncNeckZ_neg (ncNeck_ZC_ncNeckZ hA hsm (ncNeckJ.acs.J 0) hc.1))
          (ncNeckAnti_neg (ncNeck_ZC_anti _ (ncNeckJ.acs.sq 0))) a) = 2 := by
  obtain ⟨A, hsm, G, hA, hG, -⟩ := ncNode_witness
  have hc := ncNeckFrame_mat ncNeckJ contMDiff_ncNeckU ncNeckU_nodal
  have hc' := ncNeckFrameInv_mat ncNeckJ contMDiff_ncNeckU ncNeckU_nodal
  refine ⟨A, hsm, G, hA, hG, hc, hc', fun j S => ncNeckFrame_neck_ne hA j S, fun a => ?_⟩
  obtain ⟨h1, h2⟩ := ncNeckFam_isScFredholm ncNeckJ.acs hsm G nodeWeights nodeWeights_spec.1.le
    nodeWeights_spec.2.1 hA nodeWeights_spec.2.2 nodeWeights_spec.1 hG hc hc'
    (ncNeckFrame_inv ncNeckJ) (ncNeckFrame_inv' ncNeckJ)
    (ncNeckZ_neg (ncNeck_ZC_ncNeckZ hA hsm (ncNeckJ.acs.J 0) hc.1))
    (ncNeckAnti_neg (ncNeck_ZC_anti _ (ncNeckJ.acs.sq 0))) a
  exact ⟨h1, h2.trans (by simp)⟩

end GWMemoir
