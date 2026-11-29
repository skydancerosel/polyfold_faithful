import GWMemoir.NcNeckLin
import GWMemoir.GlueKGlued

/-!
# The filled linear family read in a frame with neck coefficients

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (p. 116) and
Proposition 4.23 (p. 118), on two spheres joined at a node, for the operators
`D ∘ (1 + M_c) + K_Z` of `GWMemoir.NcNeckFred` (`c` smooth and `0` at the nodal points, `Z` with
decay on the necks).

## The family

With `T_a` the family of the nodal constant map (`glueFam`, `T_a = Θ̂_a (D + K_a)` for
`0 < |a| < a₀`, `D` otherwise) and `M = 1 + M_c`,

  `S_a = T_a ∘ M + Θ̂_a ∘ K_Z = Θ̂_a ((D + K_a) ∘ M + K_Z)`   (`ncSecFam`):

the operator `ξ ↦ D(Cξ) + Zξ`, `C = 1 + c`, filled as in (4.18), with `Cξ` in place of `ξ`.

## Main results

* **`ncSecFam_isScFredholm`**: every `S_a` is sc-Fredholm of index `dim E`;
* `ncSecFam_apply`: `S_a ξ = T_a(Mξ) + K_Z ξ + (Θ̂_a − 1) K_Z ξ` on every level;
* **`ncSecFam_compact`**: the family has the compactness property on `{|a| < a₀}`: from that of
  `a ↦ T_a` (`glueCompact_of_kEstimate`) and the bound on `Θ̂_a` on level `m + 1` near every
  parameter;
* **`isScSmooth_ncSecFam`**: `(a, ξ) ↦ S_a ξ` is sc-smooth on `{|a| < a₀}`;
* **`memoir_proposition_4_23_ncSecLin`**, **`memoir_proposition_4_25_ncSecLin`**,
  **`memoir_proposition_4_8_ncSecLin`**: Propositions 4.23, 4.25 and 4.8 for the family.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

section Fam

variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SF" => fibScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "DD" => crScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "UU" => glueU J hsm G δ h0 hmono hA hδ hδ0 hG

variable {c c' : twoSpheres.S → E →L[ℝ] E} (hc : NcNeckMat c) (hc' : NcNeckMat c')
  (hcc : ∀ y, (ContinuousLinearMap.id ℝ E + c' y).comp (ContinuousLinearMap.id ℝ E + c y) =
    ContinuousLinearMap.id ℝ E)
  (hcc' : ∀ y, (ContinuousLinearMap.id ℝ E + c y).comp (ContinuousLinearMap.id ℝ E + c' y) =
    ContinuousLinearMap.id ℝ E)
  {Z : twoSpheres.S → E →L[ℝ] E2 →L[ℝ] E} (hZ : NcNeckZ A Z) (hZa : NcFrAntiZ (J.J q) Z)

local notation "MM" => ncNeckM J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc'
local notation "KK" => ncNeckK J hsm G δ h0 hmono hA hδ hδ0 hG hZ hZa

/-! ## 1. The family and its Fredholm property -/

/-- `(D + K_a) ∘ M + K_Z`. -/
def ncSecS (a : ℂ) : ScOperator SE SF :=
  (gluePOp J hsm G δ h0 hmono hA hδ hδ0 hG a).comp (MM).toScOperator + (KK).toScOperator

open scoped Classical in
/-- **The family** `S_a = Θ̂_a ((D + K_a) ∘ M + K_Z)` for `0 < |a| < a₀`, `D ∘ M + K_Z`
otherwise. -/
def ncSecFam (a : ℂ) : ScOperator SE SF :=
  if h : GlueSmall hG a then
    (hatScale J hsm G δ h0 hmono hA hδ hδ0 hG h.1 h.2).toScOperator.comp
      (ncSecS J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a)
  else ncSecS J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a

lemma ncSecS_isScFredholm (a : ℂ) :
    IsScFredholm (ncSecS J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a) ∧
      scIndex (ncSecS J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a) =
        Module.finrank ℝ E := by
  obtain ⟨hP, hPi⟩ := ncFr_gluePOp_isScFredholm J hsm G δ h0 hmono hA hδ hδ0 hG a
  obtain ⟨h1, h2⟩ := isScFredholm_comp_scIso hP MM
  refine ⟨proposition_1_1_11_preprint h1 _, ?_⟩
  rw [ncSecS, proposition_1_1_11_index h1, h2, hPi]

/-- **Every operator of the family is sc-Fredholm of index `dim E`**, uniformly in `a`. -/
theorem ncSecFam_isScFredholm (a : ℂ) :
    IsScFredholm (ncSecFam J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a) ∧
      scIndex (ncSecFam J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a) =
        Module.finrank ℝ E := by
  obtain ⟨h1, h2⟩ := ncSecS_isScFredholm J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a
  unfold ncSecFam
  split_ifs with h
  · obtain ⟨h3, h4⟩ := isScFredholm_scIso_comp h1 (hatScale J hsm G δ h0 hmono hA hδ hδ0 hG h.1 h.2)
    exact ⟨h3, h4.trans h2⟩
  · exact ⟨h1, h2⟩

/-! ## 2. The family on every level -/

lemma ncSec_hatScale_eq {a : ℂ} (h : GlueSmall hG a) (m : ℕ) (y : SF m) :
    hatScale J hsm G δ h0 hmono hA hδ hδ0 hG h.1 h.2 m y =
      y + glueThetaLvl J hsm G δ h0 hmono hA hδ hδ0 hG m a y := by
  rw [glueThetaLvl, dif_pos h]
  simp

/-- **On every level**, `S_a ξ = T_a(Mξ) + K_Z ξ + (Θ̂_a − 1) K_Z ξ`. -/
lemma ncSecFam_apply (a : ℂ) (m : ℕ) (x : SE m) :
    ncSecFam J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a m x =
      glueFam J hsm G δ h0 hmono hA hδ hδ0 hG a m ((MM) m x) +
        ((KK).toScOperator m x +
          glueThetaLvl J hsm G δ h0 hmono hA hδ hδ0 hG m a ((KK).toScOperator m x)) := by
  unfold ncSecFam
  split_ifs with h
  · rw [ScOperator.comp_apply, ScIso.toScOperator_apply, ncSecS, ScOperator.add_apply,
      ScOperator.comp_apply, ScIso.toScOperator_apply, map_add,
      glueFam_eq_hatScale J hsm G δ h0 hmono hA hδ hδ0 hG h,
      ncSec_hatScale_eq J hsm G δ h0 hmono hA hδ hδ0 hG h m ((KK).toScOperator m x)]
  · have hT : glueThetaLvl J hsm G δ h0 hmono hA hδ hδ0 hG m a = 0 := by
      rw [glueThetaLvl, dif_neg h]
    rw [ncSecS, ScOperator.add_apply, ScOperator.comp_apply, ScIso.toScOperator_apply,
      glueFam_eq_of_not J hsm G δ h0 hmono hA hδ hδ0 hG h, hT, zero_apply, add_zero]

lemma ncSec_thetaLvl_incl (m : ℕ) (a : ℂ) (w : SF (m + 1)) :
    glueThetaLvl J hsm G δ h0 hmono hA hδ hδ0 hG m a ((SF).incl m w) =
      (SF).incl m (glueThetaLvl J hsm G δ h0 hmono hA hδ hδ0 hG (m + 1) a w) := by
  unfold glueThetaLvl
  split_ifs with h
  · simp only [sub_apply, ContinuousLinearMap.id_apply, map_sub]
    congr 1
    exact ((hatScale J hsm G δ h0 hmono hA hδ hδ0 hG h.1 h.2).incl_comm m w).symm
  · simp

/-- On every level, the sc⁺ part read on level `m + 1`. -/
lemma ncSecFam_apply' (a : ℂ) (m : ℕ) (x : SE m) :
    ncSecFam J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a m x =
      glueFam J hsm G δ h0 hmono hA hδ hδ0 hG a m ((MM) m x) +
        (SF).incl m ((KK) m x + glueThetaLvl J hsm G δ h0 hmono hA hδ hδ0 hG (m + 1) a
          ((KK) m x)) := by
  rw [ncSecFam_apply, ScPlus.toScOperator_apply, ncSec_thetaLvl_incl, map_add]

/-- On level `0` at `a = 0`: `S_0 ξ = D(ξ + M_c ξ) + K_Z ξ`. -/
lemma ncSecFam_zero_val (x : SE 0) :
    (ncSecFam J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa 0 0 x).1 =
      linOpN twoSpheres_chartsOnto G δ h0 hmono (J.J q)
          (x.1 + ncNeckMulL A δ h0 hmono hδ hc 0 x.1) +
        ncNeckZerB A δ h0 hmono hδ hZ x.1 := by
  have hn : ¬ GlueSmall hG 0 := fun h => h.1 rfl
  rw [ncSecFam_apply, glueFam_of_not J hsm G δ h0 hmono hA hδ hδ0 hG hn]
  have hT : glueThetaLvl J hsm G δ h0 hmono hA hδ hδ0 hG 0 0 = 0 := by
    rw [glueThetaLvl, dif_neg hn]
  rw [hT, zero_apply, add_zero]
  change linOpNL twoSpheres_chartsOnto G δ h0 hmono 0 (J.J q) ((MM) 0 x).1 +
    ncNeckZerB A δ h0 hmono hδ hZ x.1 = _
  rw [linOpNL_zero]
  rfl

/-! ## 3. Compactness -/

/-- **The compactness of the family** on `{|a| < a₀}`: along `a_j → a₀`, a bounded sequence `h_j`
with `S_{a_j} h_j = y_j + z_j`, `y_j → 0` on level `m` and `z_j` bounded on level `m + 1`, has a
convergent subsequence. -/
theorem ncSecFam_compact :
    LinFamCompact (ncSecFam J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa) (glA0 hG) := by
  have hT := glueCompact_of_kEstimate J hsm G δ h0 hmono hA hδ hδ0 hG
    (glueKScSmooth_std J hsm G δ h0 hmono hA hδ hδ0 hG)
    (glueThetaScSmooth_std J hsm G δ h0 hmono hA hδ hδ0 hG)
    (glueKEstimate_uncond J hsm G δ h0 hmono hA hδ hδ0 hG)
  intro a₀ ha₀ m a h y z ha hat hhb hD hy hz
  obtain ⟨C, hC0, hev⟩ := glueThetaLvl_bound J hsm G δ h0 hmono hA hδ hδ0 hG
    (glueThetaScSmooth_std J hsm G δ h0 hmono hA hδ hδ0 hG) (m + 1) ha₀
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hat.eventually hev)
  set Θ := glueThetaLvl J hsm G δ h0 hmono hA hδ hδ0 hG (m + 1)
  obtain ⟨Mh, hMh⟩ := hhb
  obtain ⟨Mz, hMz⟩ := hz
  set K : SE m →L[ℝ] SF (m + 1) := (KK) m
  set s : ℕ → ℕ := fun j => j + N₀
  have hs : Tendsto s atTop atTop := tendsto_add_atTop_nat N₀
  have hD' : ∀ j, glueFam J hsm G δ h0 hmono hA hδ hδ0 hG (a (s j)) m ((MM) m (h (s j))) =
      y (s j) + (SF).incl m (z (s j) - (K (h (s j)) + Θ (a (s j)) (K (h (s j))))) := fun j => by
    have e := hD (s j)
    rw [ncSecFam_apply'] at e
    rw [map_sub, ← add_sub_assoc, ← e, add_sub_cancel_right]
  have hK : ∀ j, ‖K (h (s j)) + Θ (a (s j)) (K (h (s j)))‖ ≤ (1 + C) * (‖K‖ * Mh) := fun j => by
    have hk : ‖K (h (s j))‖ ≤ ‖K‖ * Mh :=
      (K.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hMh _) (norm_nonneg _))
    have hθ : ‖Θ (a (s j)) (K (h (s j)))‖ ≤ C * (‖K‖ * Mh) :=
      ((Θ (a (s j))).le_opNorm _).trans (mul_le_mul (hN₀ _ (Nat.le_add_left N₀ j)) hk
        (norm_nonneg _) hC0)
    exact (norm_add_le _ _).trans (by nlinarith)
  obtain ⟨w₀, φ, hφ, hlim⟩ := hT a₀ ha₀ m (a ∘ s) (fun j => (MM) m (h (s j))) (y ∘ s)
    (fun j => z (s j) - (K (h (s j)) + Θ (a (s j)) (K (h (s j))))) (fun j => ha (s j))
    (hat.comp hs)
    ⟨‖((MM) m : (SE) m →L[ℝ] (SE) m)‖ * Mh, fun j =>
      (((MM) m : (SE) m →L[ℝ] (SE) m).le_opNorm (h (s j))).trans
        (mul_le_mul_of_nonneg_left (hMh _) (norm_nonneg _))⟩ hD' (hy.comp hs)
    ⟨Mz + (1 + C) * (‖K‖ * Mh), fun j => (norm_sub_le _ _).trans (add_le_add (hMz _) (hK j))⟩
  refine ⟨((MM) m).symm w₀, s ∘ φ, (strictMono_id.add_const N₀).comp hφ, ?_⟩
  have e : h ∘ (s ∘ φ) = fun j => ((MM) m).symm ((MM) m (h (s (φ j)))) :=
    funext fun j => (((MM) m).symm_apply_apply (h (s (φ j)))).symm
  rw [e]
  exact ((((MM) m).symm.continuous.tendsto w₀).comp hlim)

/-! ## 4. sc-smoothness -/

lemma linFamMap_ncSecFam (p : (linFamDom SE) 0) :
    linFamMap (ncSecFam J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa) p =
      fGlue J hsm G δ h0 hmono hA hδ hδ0 hG (p.1, (MM) 0 p.2) + (KK).toScOperator 0 p.2 +
        glueThetaMap J hsm G δ h0 hmono hA hδ hδ0 hG (p.1, (KK).toScOperator 0 p.2) := by
  rw [linFamMap, ncSecFam_apply, add_assoc]
  congr 2
  unfold glueThetaLvl glueThetaMap
  split_ifs <;> simp

/-- **`(a, ξ) ↦ S_a ξ` is sc-smooth** on `{|a| < a₀} ⊂ ℂ ⊕ H^{3,δ₀}_c`. -/
theorem isScSmooth_ncSecFam :
    IsScSmooth UU
      (linFamMap (ncSecFam J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa)) := by
  have hU : IsScDomain (linFamDom SE) UU := isScDomain_linFamU
  have hfst : IsScSmooth UU fun p : (linFamDom SE) 0 => p.1 :=
    ((ScBanach.const ℂ).prodFstOp SE).isScSmooth hU
  have hM : IsScSmooth UU fun p : (linFamDom SE) 0 => (MM) 0 p.2 :=
    ((MM).toScOperator.comp ((ScBanach.const ℂ).prodSndOp SE)).isScSmooth hU
  have hK : IsScSmooth UU fun p : (linFamDom SE) 0 => (KK).toScOperator 0 p.2 :=
    ((KK).toScOperator.comp ((ScBanach.const ℂ).prodSndOp SE)).isScSmooth hU
  have h1 : IsScSmooth UU fun p : (linFamDom SE) 0 =>
      fGlue J hsm G δ h0 hmono hA hδ hδ0 hG (p.1, (MM) 0 p.2) :=
    (isScSmooth_fGlue_std J hsm G δ h0 hmono hA hδ hδ0 hG).comp hU hU (hfst.scPair hU hM)
      fun p hp => hp
  have h3 : IsScSmooth UU fun p : (linFamDom SE) 0 =>
      glueThetaMap J hsm G δ h0 hmono hA hδ hδ0 hG (p.1, (KK).toScOperator 0 p.2) :=
    (glueThetaScSmooth_std J hsm G δ h0 hmono hA hδ hδ0 hG).comp hU isScDomain_linFamU
      (hfst.scPair hU hK) fun p hp => hp
  exact ((h1.add hU hK).add hU h3).congr hU fun p _ =>
    (linFamMap_ncSecFam J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa p).symm

/-! ## 5. Propositions 4.23, 4.25 and 4.8 for the family -/

/-- **Proposition 4.23 for the family** `(a, ξ) ↦ S_a ξ`, with `A = ℂ × 0`,
`H = 0 × H^{3,δ₀}_c`. -/
theorem memoir_proposition_4_23_ncSecLin :
    Prop_4_23 UU (linFamMap (ncSecFam J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa))
      (linFamA SE) (linFamH SE)
      (isScSmooth_ncSecFam J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa) :=
  prop_4_23_linFam _
    (fun a _ => (ncSecFam_isScFredholm J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a).1)
    (fun a _ => (ncSecFam_isScFredholm J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a).2)
    (ncSecFam_compact J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa)

/-- **Proposition 4.25 for the family.** -/
theorem memoir_proposition_4_25_ncSecLin :
    Prop_4_25 UU (linFamMap (ncSecFam J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa))
      (linFamA SE) (linFamH SE) :=
  prop_4_25_linFam (isScSmooth_ncSecFam J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa)

/-- **Proposition 4.8 for the family.** -/
theorem memoir_proposition_4_8_ncSecLin :
    Prop_4_8 UU (linFamMap (ncSecFam J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa)) :=
  prop_4_8_linFam (glA0_pos hG)
    (isScSmooth_ncSecFam J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa)
    (fun a _ => (ncSecFam_isScFredholm J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a).1)
    (fun a _ => (ncSecFam_isScFredholm J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa a).2)
    (ncSecFam_compact J hsm G δ h0 hmono hA hδ hδ0 hG hc hc' hcc hcc' hZ hZa)

end Fam

end GWMemoir
