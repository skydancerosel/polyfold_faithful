import GWMemoir.SaFredNe

/-!
# The Cauchy–Riemann section of `K → O` is an sc-Fredholm section

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 3.1.11 and 3.1.16 (pp. 94–97),
and HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.8
(p. 104), on the strong bundle `K → O` of `GWMemoir.SaFredBundle`.

* The sc⁺-section `s(v) = fGlue((v₁, 0) + e) = T_{v₁ + a₀}η₀` (`saPlusSec`) at a smooth
  `e = (a₀, η₀) ∈ O` (`isScSmooth_saPlusSec_of`), and
  `fGlue(v + e) - s(v) = T_{v₁ + a₀}v₂` (**`fGlue_add_sub_shift`**), the family
  `b ↦ T_{b + a₀}` (`saShFam`).
* **`saShFam_prop_4_8`**: Proposition 4.8 for `b ↦ T_{b + a₀}` on `|b| < a₀' - |a₀|`
  (`prop_4_8_linFam`): every `T_a` is sc-Fredholm of index `dim E`, and the compactness of
  Proposition 4.23 (3) for `a ↦ T_a` on the whole disc (`glueCompact_of_kEstimate`) is
  re-centred at `a₀`.
* **`saSec_isScFredholmGerm2021_of_fst_ne_zero`**: the section is an sc-Fredholm germ at every
  smooth `(a₀, η₀) ∈ O` with `a₀ ≠ 0`.
* **`saSec_isScFredholmGerm2021`**: at every smooth point of `O` (with
  `saSec_isScFredholmGerm2021_of_fst_eq_zero` on `a₀ = 0`).
* **`saSec_isScFredholmSection2021`**: the Cauchy–Riemann section of `K → O` is an sc-Fredholm
  section (Definition 3.1.16), through `saSec_isScFredholmSection2021_iff`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev Polyfold.StrongRetr

noncomputable section

namespace GWMemoir

open Neck (isCutoff_stdCutoff)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "SE" => secScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SF" => fibScN J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "FG" => fGlue J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "GF" => glueFam J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "OO" => saO J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "UU" => saBU J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "BB" => saBundle J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "CC" => saChart J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "SS" => saSec J hsm G δ h0 hmono hA hδ hδ0 hG

/-! ## 1. The sc⁺-section `s(v) = T_{v₁ + a₀}η₀` -/

lemma saPlusSec_mem_of {e : (linFamDom SE) 0} {e₁ : (linFamDom SE) 1}
    (he₁ : (linFamDom SE).toBase 1 e₁ = e) (v : (linFamDom SE) 0) (hv : v + e ∈ UU) :
    saLinA1 J hsm G δ h0 hmono hA hδ hδ0 hG 0 v + e₁ ∈ (linFamDom SE).lvlSet UU 1 := by
  rw [ScBanach.mem_lvlSet, map_add, toBase_saLinA1, he₁]
  exact hv

lemma toBase_saPlusSec_of {e : (linFamDom SE) 0} {e₁ : (linFamDom SE) 1}
    (he₁ : (linFamDom SE).toBase 1 e₁ = e) (v : (linFamDom SE) 0) (hv : v + e ∈ UU) :
    (SF).toBase 1 (saPlusSec J hsm G δ h0 hmono hA hδ hδ0 hG e₁ v) = FG ((v.1, 0) + e) := by
  have hFG : IsScSmooth UU (FG) :=
    (memoir_proposition_4_8_saBU_std J hsm G δ h0 hmono hA hδ hδ0 hG).1
  rw [saPlusSec, hFG.isSc1.isSc0.toBase_levelMap
    (saPlusSec_mem_of J hsm G δ h0 hmono hA hδ hδ0 hG he₁ v hv), map_add, toBase_saLinA1, he₁]

/-- **`s` is an sc⁺-section** on every sc-domain `U'` with `U' + e ⊆ U`. -/
theorem isScSmooth_saPlusSec_of {e : (linFamDom SE) 0} (he : e ∈ (linFamDom SE).smooth)
    {e₁ : (linFamDom SE) 1} (he₁ : (linFamDom SE).toBase 1 e₁ = e)
    {U : Set ((linFamDom SE) 0)} (hU : IsScDomain (linFamDom SE) U) (hUU : ∀ v ∈ U, v + e ∈ UU) :
    IsScSmooth (E := linFamDom SE) (F := (SF).shift) U
      (saPlusSec J hsm G δ h0 hmono hA hδ hδ0 hG e₁) := by
  have hFG : IsScSmooth UU (FG) :=
    (memoir_proposition_4_8_saBU_std J hsm G δ h0 hmono hA hδ hδ0 hG).1
  have hFG1 := hFG.shift isScDomain_linFamU
  have he₁s : e₁ ∈ (linFamDom SE).shift.smooth := mem_shift_smooth (by rw [he₁]; exact he)
  have hh : IsScSmooth (E := linFamDom SE) (F := (linFamDom SE).shift) U
      fun v => saLinA1 J hsm G δ h0 hmono hA hδ hδ0 hG 0 v + e₁ :=
    IsScSmooth.add hU ((saLinA1 J hsm G δ h0 hmono hA hδ hδ0 hG).isScSmooth hU)
      (isScSmooth_const_of_mem_smooth hU he₁s)
  exact IsScSmooth.comp hU isScDomain_linFamU.shift hFG1 hh fun v hv =>
    saPlusSec_mem_of J hsm G δ h0 hmono hA hδ hδ0 hG he₁ v (hUU v hv)

/-! ## 2. Proposition 4.8 for the translated family `b ↦ T_{b + a₀}` -/

/-- The family `b ↦ T_{b + a₀}`. -/
def saShFam (a₀ : ℂ) (b : ℂ) : ScOperator SE SF := GF (b + a₀)

/-- `fGlue(v + e) - fGlue((v₁, 0) + e) = T_{v₁ + a₀}v₂`: `fGlue` is linear in `η`. -/
lemma fGlue_add_sub_shift (e v : (linFamDom SE) 0) :
    FG (v + e) - FG ((v.1, 0) + e) = linFamMap (saShFam J hsm G δ h0 hmono hA hδ hδ0 hG e.1) v := by
  simp only [fGlue, linFamMap, saShFam, Prod.fst_add, Prod.snd_add, zero_add]
  rw [← map_sub, add_sub_cancel_right]

/-- **Proposition 4.8 for `b ↦ T_{b + a₀}`** on `|b| < a₀' - |a₀|` (`prop_4_8_linFam`). -/
theorem saShFam_prop_4_8 {a₀ : ℂ} (ha : ‖a₀‖ < glA0 hG) :
    Prop_4_8 (linFamU SE (glA0 hG - ‖a₀‖))
      (linFamMap (saShFam J hsm G δ h0 hmono hA hδ hδ0 hG a₀)) := by
  have hr : 0 < glA0 hG - ‖a₀‖ := sub_pos.2 ha
  have hbd : ∀ b : ℂ, ‖b‖ < glA0 hG - ‖a₀‖ → ‖b + a₀‖ < glA0 hG := fun b hb =>
    (norm_add_le b a₀).trans_lt (by linarith)
  -- sc-smoothness: `fGlue` after the translation by `(a₀, 0)`
  set ca : (linFamDom SE) 0 := ((a₀ : ℂ), 0) with hca
  have hcas : ca ∈ (linFamDom SE).smooth := by
    refine (linFamDom SE).mem_smooth_iff.2 fun m => ⟨((a₀ : ℂ), 0), ?_⟩
    rw [linFamDom_toBase, map_zero]
  have hmaps : MapsTo (fun v : (linFamDom SE) 0 => v + ca) (linFamU SE (glA0 hG - ‖a₀‖))
      (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) := fun v hv => hbd v.1 hv
  have hf : IsScSmooth (linFamU SE (glA0 hG - ‖a₀‖))
      (linFamMap (saShFam J hsm G δ h0 hmono hA hδ hδ0 hG a₀)) := by
    refine IsScSmooth.congr isScDomain_linFamU (fun v _ => ?_)
      (IsScSmooth.comp isScDomain_linFamU isScDomain_linFamU
        (isScSmooth_fGlue_std J hsm G δ h0 hmono hA hδ hδ0 hG)
        (isScSmooth_add_const hcas isScDomain_linFamU) hmaps)
    change GF (v.1 + a₀) 0 (v.2 + 0) = GF (v.1 + a₀) 0 v.2
    rw [add_zero]
  -- the compactness, re-centred
  have hcomp := glueCompact_of_kEstimate J hsm G δ h0 hmono hA hδ hδ0 hG
    (glueKScSmooth_std J hsm G δ h0 hmono hA hδ hδ0 hG)
    (glueThetaScSmooth_std J hsm G δ h0 hmono hA hδ hδ0 hG)
    (glueKEstimate_uncond J hsm G δ h0 hmono hA hδ hδ0 hG)
  have hc : LinFamCompact (saShFam J hsm G δ h0 hmono hA hδ hδ0 hG a₀) (glA0 hG - ‖a₀‖) :=
    fun b₀ hb₀ m a h y z ha' ht =>
      hcomp (b₀ + a₀) (hbd b₀ hb₀) m (fun j => a j + a₀) h y z (fun j => hbd _ (ha' j))
        (ht.add_const a₀)
  exact prop_4_8_linFam hr hf
    (fun b _ => (glueFam_isScFredholm J hsm G δ h0 hmono hA hδ hδ0 hG (b + a₀)).1)
    (fun b _ => (glueFam_isScFredholm J hsm G δ h0 hmono hA hδ hδ0 hG (b + a₀)).2) hc

/-! ## 3. The sc-Fredholm germ at `(a₀, η₀)`, `a₀ ≠ 0`, and the section -/

/-- **The Cauchy–Riemann section is an sc-Fredholm germ at every smooth point `(a₀, η₀)` of `O`
with `a₀ ≠ 0`** (Definition 3.1.11 of the book, with the 2021 filling): in the chart of `K → O`
re-centred at `e = (a₀, η₀)`, `v ↦ fGlue(v + e)` fills the section
(`saCentred_isFilledVersion_ne`), the sc⁺-section is `s(v) = T_{v₁ + a₀}η₀` (`saPlusSec`), and
`fGlue(v + e) - s(v) = T_{v₁ + a₀}v₂` is conjugated near `0` to a basic germ
(`saShFam_prop_4_8`). -/
theorem saSec_isScFredholmGerm2021_of_fst_ne_zero (x : OO)
    (hxs : x ∈ (saBase J hsm G δ h0 hmono hA hδ hδ0 hG).smoothSet)
    (hx1 : (x : (linFamDom SE) 0).1 ≠ 0) : (BB).IsScFredholmGerm2021 (SS) x := by
  set e : (linFamDom SE) 0 := (x : (linFamDom SE) 0) with hedef
  have he : e ∈ (linFamDom SE).smooth :=
    (MPolyfold.mem_smoothSet_iff (isChart_retractChart _ _) (mem_univ _)).1 hxs
  have heO : e ∈ OO := x.2
  have heU := mem_saBU_of_mem_saO J hsm G δ h0 hmono hA hδ hδ0 hG heO
  have ha0 : ‖e.1‖ < glA0 hG := (heU : ‖e.1‖ < saA2 hG).trans_le (saA2_le_a0 hG)
  obtain ⟨n, W, T, hT⟩ := (CC).relOpen.isPartialQuadrant
  have h0c := zero_mem_saUe_of J hsm G δ h0 hmono hA hδ hδ0 hG hT he heO
  have hUe := mem_saUe_iff_add J hsm G δ h0 hmono hA hδ hδ0 hG hT he
  have hcUo := isOpen_saUe J hsm G δ h0 hmono hA hδ hδ0 hG hT he
  have hfill := (saCentred_isFilledVersion_ne J hsm G δ h0 hmono hA hδ hδ0 hG hT he heO
    hx1).isFilling2021 (zero_mem_saUe_O_of J hsm G δ h0 hmono hA hδ hδ0 hG hT he heO)
  obtain ⟨e₁, he₁⟩ := (linFamDom SE).mem_smooth_iff.1 he 1
  have hs := isScSmooth_saPlusSec_of J hsm G δ h0 hmono hA hδ hδ0 hG he he₁
    (saUe_relOpen J hsm G δ h0 hmono hA hδ hδ0 hG hT he).isScDomain fun v hv => (hUe v).1 hv
  have hιs : ∀ v ∈ saUe J hsm G δ h0 hmono hA hδ hδ0 hG hT he,
      (SF).toBase 1 (saPlusSec J hsm G δ h0 hmono hA hδ hδ0 hG e₁ v) = FG ((v.1, 0) + e) :=
    fun v hv => toBase_saPlusSec_of J hsm G δ h0 hmono hA hδ hδ0 hG he₁ v ((hUe v).1 hv)
  have hs0 : (SF).toBase 1 (saPlusSec J hsm G δ h0 hmono hA hδ hδ0 hG e₁ 0) = FG (0 + e) := by
    rw [hιs 0 h0c]
    rfl
  obtain ⟨-, V, hVo, h0V, hconjG⟩ := saShFam_prop_4_8 J hsm G δ h0 hmono hA hδ hδ0 hG ha0
  have hr0 : (0 : (linFamDom SE) 0) ∈ linFamU SE (glA0 hG - ‖e.1‖) := by
    change ‖(0 : ℂ)‖ < glA0 hG - ‖e.1‖
    rw [norm_zero]; linarith
  have hT0 : linFamMap (saShFam J hsm G δ h0 hmono hA hδ hδ0 hG e.1) 0 = 0 :=
    map_zero ((saShFam J hsm G δ h0 hmono hA hδ hδ0 hG e.1 (0 : ℂ)) 0)
  have hV'o : IsOpen (V ∩ linFamU SE (glA0 hG - ‖e.1‖)) := hVo.inter isOpen_linFamU
  have hconj : IsConjugateToBasicGerm (saUe J hsm G δ h0 hmono hA hδ hδ0 hG hT he ∩
      (V ∩ linFamU SE (glA0 hG - ‖e.1‖))) fun u =>
      FG (u + e) - (SF).toBase 1 (saPlusSec J hsm G δ h0 hmono hA hδ hδ0 hG e₁ u) := by
    refine (hconjG.of_subset (relOpen_of_isOpen (isOpen_linFamU.inter hVo)) ⟨hr0, h0V⟩
      (relOpen_of_isOpen (hcUo.inter hV'o)) (fun u hu => ⟨hu.2.2, hu.2.1⟩)
      ⟨h0c, h0V, hr0⟩).congr fun u hu => ?_
    rw [hιs u hu.1, fGlue_add_sub_shift J hsm G δ h0 hmono hA hδ hδ0 hG, hT0, sub_zero]
  exact isScFredholmGerm2021_of_conj (c := saCentred J hsm G δ h0 hmono hA hδ hδ0 hG hT he)
    ((isChart_saChart J hsm G δ h0 hmono hA hδ hδ0 hG).recentre T hT e he) hxs
    ((CC).φ.mem_recentre_source T hT e he (mem_univ x) rfl)
    ((CC).φ.recentre_apply_self T hT e he rfl) h0c hfill hs hs0 hV'o ⟨h0V, hr0⟩ hconj

/-- **The Cauchy–Riemann section is an sc-Fredholm germ at every smooth point of `O`.** -/
theorem saSec_isScFredholmGerm2021 (x : OO)
    (hxs : x ∈ (saBase J hsm G δ h0 hmono hA hδ hδ0 hG).smoothSet) :
    (BB).IsScFredholmGerm2021 (SS) x := by
  by_cases hx1 : (x : (linFamDom SE) 0).1 = 0
  · exact saSec_isScFredholmGerm2021_of_fst_eq_zero J hsm G δ h0 hmono hA hδ hδ0 hG x hxs hx1
  · exact saSec_isScFredholmGerm2021_of_fst_ne_zero J hsm G δ h0 hmono hA hδ hδ0 hG x hxs hx1

/-- **The Cauchy–Riemann section of `K → O` is an sc-Fredholm section** (Definition 3.1.16 of the
book, with the 2021 filling): it is sc-smooth, regularizing, and an sc-Fredholm germ at every
smooth point. -/
theorem saSec_isScFredholmSection2021 : (BB).IsScFredholmSection2021 (SS) :=
  (saSec_isScFredholmSection2021_iff J hsm G δ h0 hmono hA hδ hδ0 hG).2 fun x hx _ =>
    saSec_isScFredholmGerm2021 J hsm G δ h0 hmono hA hδ hδ0 hG x hx

end GWMemoir
