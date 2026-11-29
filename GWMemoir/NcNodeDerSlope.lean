import GWMemoir.NcNodeDerCoef

/-!
# The derivative of the nonlinear part near a nonconstant nodal map, on the blocks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118) and (4.29) (p. 124), on two spheres joined at a node, for the data `NcNodeData`: the
derivative of the block map `Ñ` (`NcNodeData.NL`) at the tuple of blocks of a section `ζ` which
is smooth on the core.

* `ncDer_discRep_of_tendsto`: representatives are closed under limits on the disc blocks (a
  common a.e. subsequence).
* **`ncDer_fderiv_NL`**: if `v` is the tuple of blocks of a continuous section `ζ` with `ζ = ζ̃`
  near the support of `χ`, `ζ̃` smooth, and `χ = 0` near the polar regions and the nodal points,
  then on `H^{3,δ₀}_c`

    `DÑ(v) h = D(M_c h) + K_Z h`,

  with `c`, `Z` the coefficients of `GWMemoir.NcNodeDerCoef` built from `ζ̃`.  The difference
  quotients of `Ñ` along `v + s h` represent those of the section along `ζ + sξ`, which converge
  at every point to `L(ξ)` (`ncDer_hasDerivAt`); `D(M_c h) + K_Z h` represents `L(ξ)` as well, and
  both have neck blocks `0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace NcNodeData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}

/-! ## 1. Limits of representatives on the disc blocks -/

section Limit

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

lemma ncDer_tendsto_formDiscRep {ξs : ℕ → Form E twoSpheres} {ξ : Form E twoSpheres}
    (h : ∀ y, Tendsto (fun n => ξs n y) atTop (𝓝 (ξ y))) (i : Fin A.nd) (d : Fin 2)
    (k : Fin (Module.finrank ℝ E)) (x : ℝ × ℝ) :
    Tendsto (fun n => formDiscRep A i d k (ξs n) x) atTop (𝓝 (formDiscRep A i d k ξ x)) := by
  unfold formDiscRep formAt
  set y := twoSpheres.discPt (A.center i) (A.ε i) x
  have hc : Continuous fun L : E2 →L[ℝ] E => discCut x * crd k
      (((tangentCoordChange 𝓘(ℝ, E) ((fun _ : twoSpheres.S => (0 : E)) y)
        ((fun _ : twoSpheres.S => (0 : E)) (A.center i)) ((fun _ : twoSpheres.S => (0 : E)) y)).comp
        (L.comp (tangentCoordChange 𝓘(ℝ, E2) (A.center i) y y))) (EuclideanSpace.single d 1)) :=
    continuous_const.mul ((crd k).continuous_of_finiteDimensional.comp
      ((continuous_const.clm_comp (continuous_id.clm_comp continuous_const)).clm_apply
        continuous_const))
  exact (hc.tendsto _).comp (h y)

/-- **On the disc blocks the representatives are closed under limits.** -/
theorem ncDer_discRep_of_tendsto {ws : ℕ → (fibreBlocks A δ h0 hmono) 0}
    {w : (fibreBlocks A δ h0 hmono) 0} (hw : Tendsto ws atTop (𝓝 w)) {ξs : ℕ → Form E twoSpheres}
    {ξ : Form E twoSpheres} (hr : ∀ n, IsFormRep (ξs n) (ws n))
    (h : ∀ y, Tendsto (fun n => ξs n y) atTop (𝓝 (ξ y))) (i : Fin A.nd) (d : Fin 2)
    (k : Fin (Module.finrank ℝ E)) :
    (H.val (w.1 (i, d, k)) : ℝ × ℝ → ℝ) =ᵐ[cyl] formDiscRep A i d k ξ := by
  have hL : ∀ o : Fin A.nd × Fin 2 × Fin (Module.finrank ℝ E),
      Tendsto (fun n => H.val ((ws n).1 o)) atTop (𝓝 (H.val (w.1 o))) := fun o =>
    ((valCLM 2 (Neck.δ_nonneg δ h0 hmono 0)).continuous.tendsto _).comp
      ((((continuous_apply o).comp continuous_fst).tendsto w).comp hw)
  obtain ⟨ns, hns, hae⟩ := exists_subseq_ae_fintype hL
  filter_upwards [hae, ae_all_iff.2 fun n => (hr (ns n)).1 i d k] with x hx1 hx2
  have hF := (ncDer_tendsto_formDiscRep (A := A) h i d k x).comp hns.tendsto_atTop
  exact tendsto_nhds_unique (hx1 (i, d, k)) (hF.congr fun n => (hx2 n).symm)

end Limit

/-! ## 2. The derivative of `Ñ` on the blocks -/

section Slope

variable (N : NcNodeData E A) (hsm : NeckSmooth A) (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi)

lemma ncDer_exists_contSection {v : (blocks A δ h0 hmono) 0}
    (hv : v ∈ sectionSpace A δ h0 hmono) :
    ∃ η : Section E twoSpheres, IsContSection (fun _ : twoSpheres.S => (0 : E)) η ∧ IsRep η v := by
  rw [sectionSpace_eq_sectionsSub continuous_const A δ h0 hmono] at hv
  obtain ⟨η, hc, -, hr⟩ := hv
  exact ⟨η, hc, hr⟩

include hsm in
/-- The neck blocks of `DÑ(v) h` vanish. -/
lemma ncDer_fderiv_NL_snd (v h : (blocks A δ h0 hmono) 0) :
    (fderiv ℝ (N.NL G δ h0 hmono hA hδ 0) v h).2 = 0 := by
  have hd : HasFDerivAt (N.NL G δ h0 hmono hA hδ 0) (fderiv ℝ (N.NL G δ h0 hmono hA hδ 0) v) v :=
    ((N.contDiff_NL G δ h0 hmono hA hδ 0).differentiable (by simp) v).hasFDerivAt
  have h1 := (ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.comp v hd
  have h2 := (hasFDerivAt_const (𝕜 := ℝ) (0 : (finPiSc fun _ : Fin A.nn × Fin (Module.finrank ℝ E) =>
      Neck.scCylOff 2 δ h0 hmono) 0) v).congr_of_eventuallyEq
    (f₁ := (ContinuousLinearMap.snd ℝ _ _) ∘ N.NL G δ h0 hmono hA hδ 0)
    (Eventually.of_forall fun w => N.NL_snd hsm G δ h0 hmono hA hδ w)
  have h3 := h1.unique h2
  exact congrArg (fun L => L h) h3

variable {N} {Zt : Section E twoSpheres} (hZt : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ Zt)
  (hχ : ∀ y ∈ ncFrPol A, ∀ᶠ y' in 𝓝 y, N.chi y' = 0)

include hsm hZt hχ in
/-- **The derivative of `Ñ` at the blocks of a section smooth on the core**:
`DÑ(v) h = D(M_c h) + K_Z h` on `H^{3,δ₀}_c`. -/
theorem ncDer_fderiv_NL {ζ : Section E twoSpheres}
    (hζc : IsContSection (fun _ : twoSpheres.S => (0 : E)) ζ) {v : (blocks A δ h0 hmono) 0}
    (hζr : IsRep ζ v) (hloc : ∀ y ∈ tsupport N.chi, ζ =ᶠ[𝓝 y] Zt) {h : (blocks A δ h0 hmono) 0}
    (hh : h ∈ sectionSpace A δ h0 hmono) :
    fderiv ℝ (N.NL G δ h0 hmono hA hδ 0) v h =
      linOpN twoSpheres_chartsOnto G δ h0 hmono N.J0
          (ncFrMulL A δ h0 hmono (N.ncDerC_core hZt hχ).1 0 h) +
        ncFrZerB A δ h0 hmono (N.ncDerZ_core hZt hχ).1 h := by
  obtain ⟨ξ, hξc, hξr⟩ := ncDer_exists_contSection δ h0 hmono hh
  have hc := N.ncDerC_core hZt hχ
  have hZ := N.ncDerZ_core hZt hχ
  -- the right side represents `L(ξ)`
  have hR : IsFormRep (N.ncDerL Zt ξ) (linOpN twoSpheres_chartsOnto G δ h0 hmono N.J0
      (ncFrMulL A δ h0 hmono hc.1 0 h) + ncFrZerB A δ h0 hmono hZ.1 h) :=
    (isFormRep_linOpN twoSpheres_chartsOnto hsm G (ncFr_isContSection_mul hc.1 hξc)
      (ncFr_isRep_mul hc hξr) N.J0).add (ncFr_isFormRep_zer hZ hξr)
  have hRs : (linOpN twoSpheres_chartsOnto G δ h0 hmono N.J0
      (ncFrMulL A δ h0 hmono hc.1 0 h) + ncFrZerB A δ h0 hmono hZ.1 h).2 = 0 := by
    change (linOpN twoSpheres_chartsOnto G δ h0 hmono N.J0
      (ncFrMulL A δ h0 hmono hc.1 0 h)).2 + (ncFrZerB A δ h0 hmono hZ.1 h).2 = 0
    rw [ncFr_linOp_mul_snd δ h0 hmono hsm G hc N.J0 hh, ncFrZerB_snd, add_zero]
  -- the left side, as a limit of difference quotients
  set F := N.NL G δ h0 hmono hA hδ 0
  set s : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hs0 : ∀ n, s n ≠ 0 := fun n => by positivity
  have hst : Tendsto s atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => hs0 n⟩
  have hd : HasFDerivAt F (fderiv ℝ F v) v :=
    ((N.contDiff_NL G δ h0 hmono hA hδ 0).differentiable (by simp) v).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => F (v + t • h)) (fderiv ℝ F v h) 0 := by
    have hl : HasDerivAt (fun t : ℝ => v + t • h) h 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add v
    exact hd.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have hW : Tendsto (fun n => (s n)⁻¹ • (F (v + s n • h) - F v)) atTop
      (𝓝 (fderiv ℝ F v h)) := by
    have := (hasDerivAt_iff_tendsto_slope.1 hline).comp hst
    refine this.congr fun n => ?_
    simp only [Function.comp_apply, slope_def_module, sub_zero, zero_smul, add_zero]
  have hrep : ∀ n, IsFormRep ((s n)⁻¹ • (N.Nform (ζ + s n • ξ) - N.Nform ζ))
      ((s n)⁻¹ • (F (v + s n • h) - F v)) := fun n =>
    ((N.isFormRep_NL hsm G δ h0 hmono hA hδ (hζc.add (hξc.smul (s n))) (hζr.add (hξr.smul (s n)))).sub
      (N.isFormRep_NL hsm G δ h0 hmono hA hδ hζc hζr)).smul _
  have hξd : ∀ y ∈ tsupport N.chi, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ξ y := fun y hy =>
    ncDer_mdiff_disc (continuous_of_isContSection (X := twoSpheres) (fun _ => rfl) hξc) hξr N.i0
      (N.chi_disc hy)
  have hpt : ∀ y, Tendsto (fun n => ((s n)⁻¹ • (N.Nform (ζ + s n • ξ) - N.Nform ζ)) y) atTop
      (𝓝 (N.ncDerL Zt ξ y)) := by
    intro y
    have hD := N.ncDer_hasDerivAt hZt (ζ := ζ) (ξ := ξ) (y := y) (hloc y) (hξd y)
    have := (hasDerivAt_iff_tendsto_slope.1 hD).comp hst
    refine this.congr fun n => ?_
    simp only [Function.comp_apply, slope_def_module, sub_zero, zero_smul, add_zero,
      Pi.smul_apply, Pi.sub_apply]
  refine Prod.ext (funext fun o => H_ext_ae ?_) ?_
  · obtain ⟨i, d, k⟩ := o
    exact (ncDer_discRep_of_tendsto hW hrep hpt i d k).trans (hR.1 i d k).symm
  · rw [hRs]
    exact N.ncDer_fderiv_NL_snd hsm G δ h0 hmono hA hδ v h

end Slope

end NcNodeData

end GWMemoir
