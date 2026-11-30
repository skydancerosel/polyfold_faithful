import GWMemoir.NcNeckSecWitness
import GWMemoir.NcNeckZeroRep

/-!
# Proposition 4.7 for the filled section nonconstant near the node, without `UnNearCore`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.7 (p. 102),
for the filled section `f̃(a, η) = S_a η + Ñ_c(η) + G_n` of `GWMemoir.NcNeckSecFilled`.

`GWMemoir.NcNeckSecReg` proves Proposition 4.7 when `u_n` vanishes near the support of `χ`
(`UnNearCore`).  The hypothesis is not needed: the data already have `u_n = 0` on the open set
`{χ ≠ 0}` (`NcNeckSecData.un_core`), so `c' = 0` near every point where `χ ≠ 0`, and where
`χ = 0` the nonlinear part `Ñ_c` vanishes for every section (`ncDer_Nform_eq_zero`).  So
`Ñ_c(η + c'η) = Ñ_c(η)` for every section (`Nform_loc_core`), and the argument of
`GWMemoir.NcNeckSecReg` goes through as it is.

* `c'_eventually`: `c' = 0` near every point where `χ ≠ 0`.
* `Nform_loc_core`, `NL_loc_core`, `nS_symm_core`: `Ñ_c(M⁻¹ ξ) = Ñ_c(ξ)` for every `ξ`.
* **`memoir_proposition_4_7_ncNeckZero`**: `Prop_4_7 U f̃`, sc-smooth and regularizing, when `χ`
  vanishes near the closure of the polar regions and the nodal points; no condition on `u_n`.
* **`ncNeckZero_witness`**: for the data of `ncNeckSec_witness` (`u_n` nonconstant on every
  neck, arbitrarily close to the node), `f̃(0, η)` represents `G(η)` for every continuous `η`
  with a representative, and Proposition 4.7 holds.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

namespace NcNeckSecData

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} (S : NcNeckSecData E A)

/-! ## 1. Locality of the nonlinear part -/

/-- `c' = 0` near every point where `χ ≠ 0`. -/
lemma c'_eventually {y : twoSpheres.S} (hy : S.N.chi y ≠ 0) : ∀ᶠ y' in 𝓝 y, S.c' y' = 0 := by
  filter_upwards [S.un_eventually hy] with y' h'
  simp [c', ncNeckFrameInv, h', ncNeck_gammaFlat_zero]

/-- **`Ñ_c(η + c'η) = Ñ_c(η)`** for every section `η`: `c' = 0` near every point where
`χ ≠ 0`, and `Ñ_c = 0` where `χ = 0`. -/
theorem Nform_loc_core (η : Section E twoSpheres) :
    S.N.Nform (fun y => η y + S.c' y (η y)) = S.N.Nform η := by
  funext y
  by_cases hχ : S.N.chi y = 0
  · rw [S.N.ncDer_Nform_eq_zero hχ, S.N.ncDer_Nform_eq_zero hχ]
  · have hev : (fun y => η y + S.c' y (η y)) =ᶠ[𝓝 y] η := by
      filter_upwards [S.c'_eventually hχ] with y' hy'
      simp [hy']
    have e0 : η y + S.c' y (η y) = η y := hev.self_of_nhds
    have e1 : dForm (X := twoSpheres) (fun y => η y + S.c' y (η y)) y =
        dForm (X := twoSpheres) η y := hev.mfderiv_eq
    have hev2 : S.N.wv (fun y => η y + S.c' y (η y)) =ᶠ[𝓝 y] S.N.wv η := by
      filter_upwards [hev] with y' hy'
      exact congrArg (· + S.N.u y') hy'
    have e2 : dForm (X := twoSpheres) (S.N.wv (fun y => η y + S.c' y (η y))) y =
        dForm (X := twoSpheres) (S.N.wv η) y := hev2.mfderiv_eq
    have e3 : S.N.chiEta (fun y => η y + S.c' y (η y)) y = S.N.chiEta η y := by
      change S.N.chi y • (η y + S.c' y (η y)) = S.N.chi y • η y
      rw [e0]
    have hG : S.N.G (fun y => η y + S.c' y (η y)) y = S.N.G η y := by
      dsimp only [NcNodeData.G]
      rw [e2, e3]
    change S.N.G _ y - projF S.N.J0 (dForm _) y = S.N.G η y - projF S.N.J0 (dForm η) y
    rw [NcNodeData.ncDer_projF_apply, NcNodeData.ncDer_projF_apply, e1, hG]

variable (hsm : NeckSmooth A) (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi)

include hsm in
/-- **`Ñ_c(v + M_{c'} v) = Ñ_c(v)`** on the blocks of level `0`, for every `v ∈ H^{3,δ₀}_c`. -/
theorem NL_loc_core {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono) :
    S.N.NL G δ h0 hmono hA hδ 0 (v + ncNeckMulL A δ h0 hmono hδ S.c'_mat 0 v) =
      S.N.NL G δ h0 hmono hA hδ 0 v := by
  rw [sectionSpace_eq_sectionsSub continuous_const A δ h0 hmono] at hv
  obtain ⟨η, hc, -, hr⟩ := hv
  have h1 := S.N.isFormRep_NL hsm G δ h0 hmono hA hδ
    (hc.add (ncFr_isContSection_mul (c := S.c') S.c'_mat.1 hc))
    (hr.add (ncNeck_isRep_mul (hc := S.c'_mat) (hδ := hδ) hA hr))
  have h2 := S.N.isFormRep_NL hsm G δ h0 hmono hA hδ hc hr
  have e : (η + fun y => S.c' y (η y)) = fun y => η y + S.c' y (η y) := rfl
  rw [e, S.Nform_loc_core η] at h1
  exact ncFr_isFormRep_unique A δ h0 hmono h1 h2

/-! ## 2. Proposition 4.7 -/

variable (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "SE" => secScN S.N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SF" => fibScN S.N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
local notation "UU" => glueU S.N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
local notation "MM" => ncNeckM S.N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG S.c_mat S.c'_mat
  (ncNeckFrame_inv S.N.D) (ncNeckFrame_inv' S.N.D)

/-- **`Ñ_c(M⁻¹ ξ) = Ñ_c(ξ)`** for every `ξ`. -/
theorem nS_symm_core (ξ : SE 0) :
    S.N.nS hsm G δ h0 hmono hA hδ hδ0 hG (((MM) 0).symm ξ) =
      S.N.nS hsm G δ h0 hmono hA hδ hδ0 hG ξ :=
  Subtype.ext (S.NL_loc_core hsm G δ h0 hmono hA hδ ξ.2)

/-- **Memoir Proposition 4.7, p. 102, for the filled section nonconstant near the node**, on
`U = {|a| < a₀} ⊂ ℂ ⊕ H^{3,δ₀}_c`: `f̃` is sc-smooth and regularizing, when `χ` vanishes near the
closure of the polar regions and the nodal points.  No condition on `u_n` beyond the data. -/
theorem memoir_proposition_4_7_ncNeckZero
    (hχc : ∀ y ∈ closure (ncFrPol A), ∀ᶠ y' in 𝓝 y, S.N.chi y' = 0) :
    Prop_4_7 UU (S.fS hsm G δ h0 hmono hA hδ hδ0 hG) := by
  refine ⟨S.isScSmooth_fS hsm G δ h0 hmono hA hδ hδ0 hG, fun m x _ hx => ?_⟩
  obtain ⟨a, z⟩ := x
  rw [linFamDom_toBase] at hx ⊢
  change S.fS hsm G δ h0 hmono hA hδ hδ0 hG (a, (SE).toBase m z) ∈
    range ((SF).toBase (m + 1)) at hx
  have h1 := S.reg_reduce hsm G δ h0 hmono hA hδ hδ0 hG a m z hx
  have e : (MM) 0 ((SE).toBase m z) = (SE).toBase m ((MM) m z) := ((MM).toBase_comm m z).symm
  have hN : S.N.nS hsm G δ h0 hmono hA hδ hδ0 hG ((SE).toBase m z) =
      S.N.nS hsm G δ h0 hmono hA hδ hδ0 hG ((MM) 0 ((SE).toBase m z)) := by
    have h := S.nS_symm_core hsm G δ h0 hmono hA hδ hδ0 hG ((MM) 0 ((SE).toBase m z))
    rw [ContinuousLinearEquiv.symm_apply_apply] at h
    exact h
  rw [hN, e] at h1
  obtain ⟨w, hw⟩ := S.N.nreg_regular hsm G δ h0 hmono hA hδ hδ0 hG hχc m ((MM) m z) h1
  refine ⟨(a, ((MM) (m + 1)).symm w), ?_⟩
  rw [linFamDom_toBase]
  refine Prod.ext rfl ?_
  change (SE).toBase (m + 1) (((MM) (m + 1)).symm w) = (SE).toBase m z
  rw [(MM).symm_toBase_comm, hw, ← e, ContinuousLinearEquiv.symm_apply_apply]

end NcNeckSecData

/-! ## 3. The witness -/

open NcNodeData NcNeckSecData in
/-- **Witness**: on `E = ℝ²`, for the almost complex structure `ncNeckJ` and the weights
`nodeWeights`, the data of `ncNeckSec_witness` (`u_n` and `c` nonzero on every neck, arbitrarily
close to the node) have `f̃(0, η)` representing `G(η)` at every continuous section `η` with a
representative, and satisfy Proposition 4.7 with only the condition on `χ`. -/
theorem ncNeckZero_witness :
    ∃ (A : SectionAtlas (E := NcJR2) twoSpheres (fun _ => (0 : NcJR2))) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A) (S : NcNeckSecData NcJR2 A),
      S.N.D = ncNeckJ ∧
      (∀ (j : Fin A.nn) (R : ℝ), ∃ p : ℝ × ℝ, R ≤ p.1 ∧
        S.un (twoSpheres.polar (A.hol j) p) ≠ 0 ∧ S.c (twoSpheres.polar (A.hol j) p) ≠ 0) ∧
      (∀ y ∈ closure (ncFrPol A), ∀ᶠ y' in 𝓝 y, S.N.chi y' = 0) ∧
      (∀ {η : Section NcJR2 twoSpheres}
        (_ : IsContSection (fun _ : twoSpheres.S => (0 : NcJR2)) η)
        (x : (secScN S.N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG) 0), IsRep η x.1 →
        IsFormRep (S.Gs η) (S.fS hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG ((0 : ℂ), x)).1) ∧
      Prop_4_7 (glueU S.N.D.acs hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG)
        (S.fS hsm G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 hG) := by
  obtain ⟨A, hsm, G, hA, hG, S, hND, -, hne, hχc, -, -, -, -, -, -, -⟩ := ncNeckSec_witness
  exact ⟨A, hsm, G, hA, hG, S, hND, hne, hχc,
    fun hc x hr => S.fS_zero_rep_cont hsm G _ _ _ hA _ _ hG hc x hr,
    S.memoir_proposition_4_7_ncNeckZero hsm G _ _ _ hA _ _ hG hχc⟩

end GWMemoir
