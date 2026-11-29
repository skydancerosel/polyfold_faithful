import GWMemoir.NcNodeFrFred

/-!
# The compactness of the variable-coefficient family near the nodal constant map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (3)
(p. 118), on two spheres joined at a node, for the operators
`ncFrFam a ξ = T_a ξ + D(M_c ξ) + K_Z ξ` of `GWMemoir.NcNodeFrFred`.

## The argument

`M_c ξ` has neck blocks `0`, and `K_a` only reads the neck blocks, so `T_a(M_c ξ) = D(M_c ξ)`:
with `M = 1 + M_c`,

  `ncFrFam a = T_a ∘ M + K_Z`

on every level (`ncDer_ncFrFam_eq`).  If `ncFrFam a_j h_j = y_j + z_j` with `h_j` bounded in
`E_m`, `y_j → 0` in `F_m` and `z_j` bounded in `F_{m+1}`, then
`T_{a_j}(M h_j) = y_j + (z_j − K_Z h_j)`, `M h_j` is bounded and `K_Z h_j` is bounded in
`F_{m+1}`; the compactness of the family `T_a` gives a convergent subsequence of `M h_j`, and
`M⁻¹` a convergent subsequence of `h_j`.

## Main results

* `ncDer_glKL_of_snd`: `K_a` vanishes on the section tuples with neck blocks `0`.
* `ncDer_ncFrFam_eq`: `ncFrFam a = T_a ∘ M + K_Z` on every level.
* **`ncDer_ncFrFam_compact`**: the family `a ↦ ncFrFam a` has the compactness property
  (`LinFamCompact`) on `{|a| < a₀}`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (isCutoff_stdCutoff glLength glTwist IsCutoff)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. `K_a` reads only the neck blocks -/

section Neck

variable {q : Q} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (R ϑ : ℝ) (jx jy : Fin A.nn) (n : ℕ)

/-- **`K_a` vanishes on the section tuples with neck blocks `0`.** -/
lemma ncDer_glKL_of_snd {w : (blocks A δ h0 hmono) n} (hw : w.2 = 0) :
    glKL δ h0 hmono hβ R ϑ jx jy n w = 0 := by
  have hN : ∀ jk, neckWL δ h0 hmono n jk w = 0 := fun jk => by
    change (w.2 jk).2 = 0
    rw [hw]; rfl
  refine Prod.ext rfl (funext fun jk => ?_)
  change glKBlk δ h0 hmono hβ R ϑ jx jy n jk w = 0
  have hP : ∀ k, glKP δ h0 hmono hβ R ϑ jx jy n k w = 0 := fun k => by
    simp only [glKP, glWP, glWN, glC, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smul_apply, hN, map_zero, add_zero, smul_zero, zero_smul]
  have hM : ∀ k, glKN δ h0 hmono hβ R ϑ jx jy n k w = 0 := fun k => by
    simp only [glKN, glWP, glWN, glC, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smul_apply, hN, map_zero, add_zero, smul_zero, zero_smul]
  unfold glKBlk
  split_ifs
  · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hP, map_zero, map_zero]
  · rw [ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, hM, map_zero, map_zero, neg_zero]
  · rfl

end Neck

/-! ## 2. `ncFrFam a = T_a ∘ M + K_Z` -/

section Fam

variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SF" => fibScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "DD" => crScN J hsm G δ h0 hmono hA hδ hδ0 hG

variable {c c' : twoSpheres.S → E →L[ℝ] E} (hc : NcFrCoreMat A c) (hc' : NcFrCoreMat A c')
  (hcc : ∀ y, (ContinuousLinearMap.id ℝ E + c' y).comp (ContinuousLinearMap.id ℝ E + c y) =
    ContinuousLinearMap.id ℝ E)
  (hcc' : ∀ y, (ContinuousLinearMap.id ℝ E + c y).comp (ContinuousLinearMap.id ℝ E + c' y) =
    ContinuousLinearMap.id ℝ E)
  {Z : twoSpheres.S → E →L[ℝ] E2 →L[ℝ] E} (hZ : NcFrCoreZ A Z) (hZa : NcFrAntiZ (J.J q) Z)

/-- `K_a` vanishes on the section tuples with neck blocks `0`, as an sc⁺-operator. -/
lemma ncDer_glueKPlus_of_snd (a : ℂ) {v : SE 0} (hv : v.1.2 = 0) :
    (glueKPlus J hsm G δ h0 hmono hA hδ hδ0 hG a).toScOperator 0 v = 0 := by
  by_cases h : GlueSmall hG a
  · rw [glueKPlus_of J hsm G δ h0 hmono hA hδ hδ0 hG h]
    apply Subtype.ext
    change (fibreBlocks A δ h0 hmono).incl 0 (glKL δ h0 hmono isCutoff_stdCutoff (glLength a)
      (glTwist a) (glNodeX A) (glNodeY A) 0 v.1) = 0
    rw [ncDer_glKL_of_snd δ h0 hmono isCutoff_stdCutoff _ _ _ _ 0 hv, map_zero]
  · exact glueKPlus_of_not J hsm G δ h0 hmono hA hδ hδ0 hG h 0 v

/-- **`T_a (M_c ξ) = D (M_c ξ)`** on level `0`. -/
lemma ncDer_glueFam_mul (a : ℂ) (x : SE 0) :
    (glueFam J hsm G δ h0 hmono hA hδ hδ0 hG a 0
        ((ncFrM J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc') 0 x - x)).1 =
      linOpN twoSpheres_chartsOnto G δ h0 hmono (J.J q) (ncFrMulL A δ h0 hmono hc.1 0 x.1) := by
  set v := (ncFrM J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc') 0 x - x
  have hv1 : v.1 = ncFrMulL A δ h0 hmono hc.1 0 x.1 := by
    change (x.1 + ncFrMulL A δ h0 hmono hc.1 0 x.1) - x.1 = _
    abel
  have hv2 : v.1.2 = 0 := by rw [hv1]; exact ncFrMulL_snd A δ h0 hmono hc.1 0 x.1
  have hD : (DD 0 v).1 =
      linOpN twoSpheres_chartsOnto G δ h0 hmono (J.J q) (ncFrMulL A δ h0 hmono hc.1 0 x.1) := by
    change linOpNL twoSpheres_chartsOnto G δ h0 hmono 0 (J.J q) v.1 = _
    rw [linOpNL_zero, hv1]
  have hP : gluePOp J hsm G δ h0 hmono hA hδ hδ0 hG a 0 v = 0 + DD 0 v := by
    change DD 0 v + (glueKPlus J hsm G δ h0 hmono hA hδ hδ0 hG a).toScOperator 0 v = _
    rw [ncDer_glueKPlus_of_snd J hsm G δ h0 hmono hA hδ hδ0 hG a hv2, add_zero, zero_add]
  by_cases h : GlueSmall hG a
  · rw [glueFam_eq_hatScale J hsm G δ h0 hmono hA hδ hδ0 hG h, hP]
    have hw : (DD 0 v).1.2 = 0 := by
      rw [hD]; exact ncFr_linOp_mul_snd δ h0 hmono hsm G hc (J.J q) x.2
    rw [ncFr_hatScale_of_snd J hsm G δ h0 hmono hA hδ hδ0 hG h.1 h.2 0 (DD 0 v) hw, map_zero, hD]
    exact zero_add _
  · rw [glueFam_eq_of_not J hsm G δ h0 hmono hA hδ hδ0 hG h, hP, ← hD]
    exact zero_add _

/-- **`ncFrFam a = T_a ∘ M + K_Z`** on level `0`. -/
lemma ncDer_ncFrFam_eq_zero (a : ℂ) (x : SE 0) :
    ncFrFam J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a 0 x =
      glueFam J hsm G δ h0 hmono hA hδ hδ0 hG a 0
          ((ncFrM J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc') 0 x) +
        (ncFrK J hsm G δ h0 hmono hA hδ hδ0 hG hZ hZa).toScOperator 0 x := by
  apply Subtype.ext
  rw [ncFrFam_zero_val]
  have e : (ncFrM J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc') 0 x =
      x + ((ncFrM J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc') 0 x - x) := by abel
  rw [e, map_add]
  change _ = ((glueFam J hsm G δ h0 hmono hA hδ hδ0 hG a 0 x).1 +
      (glueFam J hsm G δ h0 hmono hA hδ hδ0 hG a 0
        ((ncFrM J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc') 0 x - x)).1) +
    ((ncFrK J hsm G δ h0 hmono hA hδ hδ0 hG hZ hZa).toScOperator 0 x).1
  rw [ncDer_glueFam_mul J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' a x, ncFrZerSc_zero_val,
    add_assoc]

/-- **`ncFrFam a = T_a ∘ M + K_Z`** on every level. -/
theorem ncDer_ncFrFam_eq (a : ℂ) (m : ℕ) (x : SE m) :
    ncFrFam J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a m x =
      glueFam J hsm G δ h0 hmono hA hδ hδ0 hG a m
          ((ncFrM J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc') m x) +
        (SF).incl m ((ncFrK J hsm G δ h0 hmono hA hδ hδ0 hG hZ hZa) m x) := by
  apply (SF).toBase_injective m
  rw [ScOperator.toBase_comm, ncDer_ncFrFam_eq_zero, map_add, ScOperator.toBase_comm,
    ScIso.toBase_comm, ← ScPlus.toScOperator_apply, ScOperator.toBase_comm]

/-- **The compactness of the family `ncFrFam`** on `{|a| < a₀}`: along `a_j → a₀`, a bounded
sequence `h_j` with `ncFrFam a_j h_j = y_j + z_j`, `y_j → 0` on level `m` and `z_j` bounded on
level `m + 1`, has a convergent subsequence. -/
theorem ncDer_ncFrFam_compact :
    LinFamCompact (ncFrFam J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa) (glA0 hG) := by
  have hT := glueCompact_of_kEstimate J hsm G δ h0 hmono hA hδ hδ0 hG
    (glueKScSmooth_std J hsm G δ h0 hmono hA hδ hδ0 hG)
    (glueThetaScSmooth_std J hsm G δ h0 hmono hA hδ hδ0 hG)
    (glueKEstimate_uncond J hsm G δ h0 hmono hA hδ hδ0 hG)
  intro a₀ ha₀ m a h y z ha hat hhb hD hy hz
  set M := ncFrM J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc'
  set K := ncFrK J hsm G δ h0 hmono hA hδ hδ0 hG hZ hZa
  obtain ⟨Mh, hMh⟩ := hhb
  obtain ⟨Mz, hMz⟩ := hz
  have hD' : ∀ j, glueFam J hsm G δ h0 hmono hA hδ hδ0 hG (a j) m (M m (h j)) =
      y j + (SF).incl m (z j - K m (h j)) := fun j => by
    have e := hD j
    rw [ncDer_ncFrFam_eq] at e
    rw [map_sub, ← add_sub_assoc, ← e, add_sub_cancel_right]
  obtain ⟨w₀, φ, hφ, hlim⟩ := hT a₀ ha₀ m a (fun j => M m (h j)) y
    (fun j => z j - K m (h j)) ha hat
    ⟨‖(M m : (SE) m →L[ℝ] (SE) m)‖ * Mh, fun j =>
      ((M m : (SE) m →L[ℝ] (SE) m).le_opNorm (h j)).trans
        (mul_le_mul_of_nonneg_left (hMh j) (norm_nonneg _))⟩ hD' hy
    ⟨Mz + ‖K m‖ * Mh, fun j => (norm_sub_le _ _).trans (add_le_add (hMz j)
      (((K m).le_opNorm (h j)).trans (mul_le_mul_of_nonneg_left (hMh j) (norm_nonneg _))))⟩
  refine ⟨(M m).symm w₀, φ, hφ, ?_⟩
  have e : h ∘ φ = fun j => (M m).symm (M m (h (φ j))) :=
    funext fun j => ((M m).symm_apply_apply (h (φ j))).symm
  rw [e]
  exact ((M m).symm.continuous.tendsto w₀).comp hlim

end Fam

end GWMemoir
