import GWMemoir.NcNeckSecDer
import GWMemoir.NcNodeRegMain

/-!
# Proposition 4.7 for the filled section nonconstant near the node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.7 (p. 102),
for the filled section `f̃(a, η) = S_a η + Ñ_c(η) + G_n` of `GWMemoir.NcNeckSecFilled`.

The argument, for `η` of class `(3+m, δ_m)` with `f̃(a, η)` of class `(3+m, δ_{m+1})`:

1. `G_n` is smooth, `Θ̂_a` is an sc-isomorphism and `K_a`, `K_Z` are sc⁺-operators, so
   `D(Mη) + Ñ_c(η)` is of class `(3+m, δ_{m+1})`, `M = 1 + M_c`.
2. With `u_n = 0` near the support of `χ` (`UnNearCore`), the inverse `M⁻¹ = 1 + M_{c'}` is the
   identity near the support of `χ`, and `Ñ_c` only sees `η` there: `Ñ_c(M⁻¹ ξ) = Ñ_c(ξ)`
   (`nS_symm`).  So `ξ = Mη` has `D ξ + Ñ_c(ξ)` of class `(3+m, δ_{m+1})`.
3. The regularity of `D + Ñ_c` (`GWMemoir.NcNodeRegMain`, for `χ` vanishing near the closure of
   the polar regions and the nodal points) gives `ξ`, hence `η = M⁻¹ ξ`, of class
   `(4+m, δ_{m+1})`.

* **`memoir_proposition_4_7_ncNeckSec`**: `Prop_4_7 U f̃`, sc-smooth and regularizing, in memoir
  form.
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

/-- **`u_n` vanishes near the support of the cut-off of the core.** -/
def UnNearCore : Prop := ∀ y ∈ tsupport S.N.chi, ∀ᶠ y' in 𝓝 y, S.un y' = 0

/-! ## 1. Locality of the nonlinear part -/

section Loc

variable {S} (hun : S.UnNearCore)

include hun in
lemma c'_near {y : twoSpheres.S} (hy : y ∈ tsupport S.N.chi) : ∀ᶠ y' in 𝓝 y, S.c' y' = 0 := by
  filter_upwards [hun y hy] with y' h'
  simp [c', ncNeckFrameInv, h', ncNeck_gammaFlat_zero]

include hun in
/-- **`Ñ_c(η + c'η) = Ñ_c(η)`**: `c' = 0` near the support of `χ`. -/
theorem Nform_loc (η : Section E twoSpheres) :
    S.N.Nform (fun y => η y + S.c' y (η y)) = S.N.Nform η := by
  funext y
  by_cases hy : y ∈ tsupport S.N.chi
  · have hev : (fun y => η y + S.c' y (η y)) =ᶠ[𝓝 y] η := by
      filter_upwards [c'_near hun hy] with y' hy'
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
  · have h0 : S.N.chi y = 0 := image_eq_zero_of_notMem_tsupport hy
    rw [S.N.ncDer_Nform_eq_zero h0, S.N.ncDer_Nform_eq_zero h0]

variable (hsm : NeckSmooth A) (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi)

include hsm hun in
/-- **`Ñ_c(v + M_{c'} v) = Ñ_c(v)`** on the blocks of level `0`, for every `v ∈ H^{3,δ₀}_c`. -/
theorem NL_loc {v : (blocks A δ h0 hmono) 0} (hv : v ∈ sectionSpace A δ h0 hmono) :
    S.N.NL G δ h0 hmono hA hδ 0 (v + ncNeckMulL A δ h0 hmono hδ S.c'_mat 0 v) =
      S.N.NL G δ h0 hmono hA hδ 0 v := by
  rw [sectionSpace_eq_sectionsSub continuous_const A δ h0 hmono] at hv
  obtain ⟨η, hc, -, hr⟩ := hv
  have h1 := S.N.isFormRep_NL hsm G δ h0 hmono hA hδ
    (hc.add (ncFr_isContSection_mul (c := S.c') S.c'_mat.1 hc))
    (hr.add (ncNeck_isRep_mul (hc := S.c'_mat) (hδ := hδ) hA hr))
  have h2 := S.N.isFormRep_NL hsm G δ h0 hmono hA hδ hc hr
  have e : (η + fun y => S.c' y (η y)) = fun y => η y + S.c' y (η y) := rfl
  rw [e, Nform_loc hun η] at h1
  exact ncFr_isFormRep_unique A δ h0 hmono h1 h2

end Loc

/-! ## 2. Proposition 4.7 -/

variable (hsm : NeckSmooth A) (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "SE" => secScN S.N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SF" => fibScN S.N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
local notation "DD" => crScN S.N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
local notation "UU" => glueU S.N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG
local notation "MM" => ncNeckM S.N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG S.c_mat S.c'_mat
  (ncNeckFrame_inv S.N.D) (ncNeckFrame_inv' S.N.D)

/-- **`Ñ_c(M⁻¹ ξ) = Ñ_c(ξ)`.** -/
theorem nS_symm (hun : S.UnNearCore) (ξ : SE 0) :
    S.N.nS hsm G δ h0 hmono hA hδ hδ0 hG (((MM) 0).symm ξ) =
      S.N.nS hsm G δ h0 hmono hA hδ hδ0 hG ξ :=
  Subtype.ext (NL_loc hun hsm G δ h0 hmono hA hδ ξ.2)

/-- **The reduction**: if `f̃(a, η)` is of class `(3+m, δ_{m+1})`, so is `D(Mη) + Ñ_c(η)`. -/
theorem reg_reduce (a : ℂ) (m : ℕ) (z : SE m)
    (hx : S.fS hsm G δ h0 hmono hA hδ hδ0 hG (a, (SE).toBase m z) ∈ range ((SF).toBase (m + 1))) :
    DD 0 ((MM) 0 ((SE).toBase m z)) + S.N.nS hsm G δ h0 hmono hA hδ hδ0 hG ((SE).toBase m z) ∈
      range ((SF).toBase (m + 1)) := by
  set x := (SE).toBase m z
  set K := ncNeckK S.N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG (S.hZ hsm hA) S.hZa
  set Ka := glueKPlus S.N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG a
  -- remove `G_n`
  have h1 : S.fam hsm G δ h0 hmono hA hδ hδ0 hG a 0 x + S.N.nS hsm G δ h0 hmono hA hδ hδ0 hG x ∈
      range ((SF).toBase (m + 1)) := by
    obtain ⟨y, hy⟩ := hx
    refine ⟨y - S.gN hsm G δ h0 hmono hA hδ hδ0 hG (m + 1), ?_⟩
    rw [map_sub, hy, S.toBase_gN]
    change (S.fam hsm G δ h0 hmono hA hδ hδ0 hG a 0 x +
      (S.N.nS hsm G δ h0 hmono hA hδ hδ0 hG x + S.gN hsm G δ h0 hmono hA hδ hδ0 hG 0)) -
        S.gN hsm G δ h0 hmono hA hδ hδ0 hG 0 = _
    abel
  -- remove `Θ̂_a`
  have h2 : ncSecS S.N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG S.c_mat S.c'_mat
      (ncNeckFrame_inv S.N.D) (ncNeckFrame_inv' S.N.D) (S.hZ hsm hA) S.hZa a 0 x +
        S.N.nS hsm G δ h0 hmono hA hδ hδ0 hG x ∈ range ((SF).toBase (m + 1)) := by
    by_cases hs : GlueSmall hG a
    · set Θ := hatScale S.N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG hs.1 hs.2
      obtain ⟨y, hy⟩ := h1
      refine ⟨(Θ (m + 1)).symm y, ?_⟩
      rw [Θ.symm_toBase_comm, hy]
      have e : S.fam hsm G δ h0 hmono hA hδ hδ0 hG a 0 x +
          S.N.nS hsm G δ h0 hmono hA hδ hδ0 hG x = Θ 0 (ncSecS S.N.D.acs hsm G δ h0 hmono hA hδ
            hδ0 hG S.c_mat S.c'_mat (ncNeckFrame_inv S.N.D) (ncNeckFrame_inv' S.N.D)
            (S.hZ hsm hA) S.hZa a 0 x + S.N.nS hsm G δ h0 hmono hA hδ hδ0 hG x) := by
        rw [map_add, S.hatScale_nS hsm G δ h0 hmono hA hδ hδ0 hG hs]
        change ncSecFam S.N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG S.c_mat S.c'_mat
          (ncNeckFrame_inv S.N.D) (ncNeckFrame_inv' S.N.D) (S.hZ hsm hA) S.hZa a 0 x + _ = _
        rw [ncSecFam, dif_pos hs, ScOperator.comp_apply, ScIso.toScOperator_apply]
      rw [e, ContinuousLinearEquiv.symm_apply_apply]
    · have e : S.fam hsm G δ h0 hmono hA hδ hδ0 hG a 0 x = ncSecS S.N.D.acs hsm G δ h0 hmono hA hδ
          hδ0 hG S.c_mat S.c'_mat (ncNeckFrame_inv S.N.D) (ncNeckFrame_inv' S.N.D)
          (S.hZ hsm hA) S.hZa a 0 x := by
        change ncSecFam S.N.D.acs hsm G δ h0 hmono hA hδ hδ0 hG S.c_mat S.c'_mat
          (ncNeckFrame_inv S.N.D) (ncNeckFrame_inv' S.N.D) (S.hZ hsm hA) S.hZa a 0 x = _
        rw [ncSecFam, dif_neg hs]
      rwa [e] at h1
  -- remove `K_a ∘ M` and `K_Z`
  have hK : K.toScOperator 0 x ∈ range ((SF).toBase (m + 1)) :=
    ⟨K m z, by rw [← K.toScOperator.toBase_comm m z, ScPlus.toScOperator_apply]; rfl⟩
  have hKa : Ka.toScOperator 0 ((MM) 0 x) ∈ range ((SF).toBase (m + 1)) := by
    refine ⟨Ka m ((MM) m z), ?_⟩
    rw [← (MM).toBase_comm m z, ← Ka.toScOperator.toBase_comm m, ScPlus.toScOperator_apply]
    rfl
  obtain ⟨y1, hy1⟩ := h2
  obtain ⟨y2, hy2⟩ := hK
  obtain ⟨y3, hy3⟩ := hKa
  refine ⟨y1 - y2 - y3, ?_⟩
  rw [map_sub, map_sub, hy1, hy2, hy3, ncSecS, ScOperator.add_apply, ScOperator.comp_apply,
    ScIso.toScOperator_apply, gluePOp, ScOperator.add_apply]
  abel

/-- **Memoir Proposition 4.7, p. 102, for the filled section nonconstant near the node**, on
`U = {|a| < a₀} ⊂ ℂ ⊕ H^{3,δ₀}_c`: `f̃` is sc-smooth and regularizing, when `χ` vanishes near the
closure of the polar regions and the nodal points and `u_n` vanishes near the support of `χ`. -/
theorem memoir_proposition_4_7_ncNeckSec
    (hχc : ∀ y ∈ closure (ncFrPol A), ∀ᶠ y' in 𝓝 y, S.N.chi y' = 0) (hun : S.UnNearCore) :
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
    have h := S.nS_symm hsm G δ h0 hmono hA hδ hδ0 hG hun ((MM) 0 ((SE).toBase m z))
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

end GWMemoir
