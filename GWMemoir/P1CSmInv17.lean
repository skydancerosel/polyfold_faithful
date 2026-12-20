import GWMemoir.P1CSmInv16

/-!
# The neck families with the reinsertion cut a parameter

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 (pp. 72–74) and
Theorem 2.55 (the splicing isomorphism), for the inverse of the corner chart map
`τ_C : C → Ψ_sm` of `GWMemoir.P1CSmTo1`.

The neck families `p1nse_exists_neckFam` (`GWMemoir.P1NSmInv12`) and `p1ci_exists_neckFam`
(`GWMemoir.P1CSmInv5`) hold near every `a₀` with `|a₀| < saA1 hG`.  Here they are restated with
the projection `p1gPOp` of `GWMemoir.P1CSmInv16`, whose cut `σ ≥ 1` is a parameter: for a far
bound `σ₁ ≤ σ` of the discs of the atlas they hold near every `a₀ ∈ Λ` with
`|a₀| < glSmall (2σ + 6)`.  For the chart on the chain and `σ = ntSpSig C` this bound is the
smallness `ntSpA1 C` of the corner charts.

* **`p1cg_exists_neckFam1`**: the family into `p1NAtlas` (`p1nse_exists_neckFam`);
* **`p1cg_exists_neckFam2`**: the family in the chart at `e₂` (`p1ci_exists_neckFam`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

section Neck

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (h1 : ∀ j, A.s0 j = 1) (hG : GlueCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hδ : 0 < δ 0)
  {Bs : SectionAtlas (E := E2) sphere3 (fun _ => (0 : E2))} (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)
  {σ : ℝ} (hσ : 1 ≤ σ) {σ₁ : ℝ} (hFB : FarBound A σ₁) (hσ₁ : σ₁ ≤ σ)

include hA h1 hG hδ hσ hFB hσ₁ in
/-- **The neck family in the chart at `e₂`, with the cut `σ`**: as `p1ci_exists_neckFam`, near
every `a₀ ∈ Λ` with `|a₀| < glSmall (2σ + 6)`. -/
theorem p1cg_exists_neckFam2 {a₀ : ℂ} (ha₀ : a₀ ∈ t4kΛ) (ha₀' : ‖a₀‖ < glSmall (2 * σ + 6)) :
    ∃ B : Set ℂ, IsOpen B ∧ a₀ ∈ B ∧ (∀ a ∈ B, a ∈ t4kΛ ∧ ‖a‖ < glSmall (2 * σ + 6)) ∧
      ∃ Γ : ℂ → ScOperator (blocks Bs δs h0s hmonos) (blocks (p1nsCst E2 A) δ h0 hmono),
        (∀ n, IsScFam n ℂ (blocks Bs δs h0s hmonos) (blocks (p1nsCst E2 A) δ h0 hmono) B Γ) ∧
        ∀ a ∈ B, ∀ (Z : S2 → E2) (v : (blocks Bs δs h0s hmonos) 0), IsRep (A := Bs) Z v →
          Continuous Z →
            IsRep (A := p1nsCst E2 A) (t4mEta stdCutoff a Z) (Γ a 0 v) ∧
            SaK A δ h0 hmono isCutoff_stdCutoff a (Γ a 0 v) ∧
            Continuous (t4mEta stdCutoff a Z) ∧
            IsMatchingSection twoSpheres (t4mEta stdCutoff a Z) ∧
            nodeSec_G stdCutoff a (t4mEta stdCutoff a Z) = Z := by
  have hAc : IsStdNeck (p1nsCst E2 A) := p1nsCst_isStdNeck hA
  have hGc : GlueCharts (p1nsCst E2 A) := p1nsCst_glueCharts hG
  have h1c : ∀ j, (p1nsCst E2 A).s0 j = 1 := h1
  set R₀ := glLength a₀ + 5
  set Λ := t4kΛR (glSmall (2 * σ + 6)) (glLength a₀ + 1)
  have hΛo : IsOpen Λ := isOpen_t4kΛR _ _
  have ha₀Λ : a₀ ∈ Λ := ⟨ha₀, ha₀', by linarith⟩
  obtain ⟨G₁, G₂, hGt⟩ := t4kk_transIn (As := Bs) (δs := δs) (h0s := h0s) (hmonos := hmonos)
    (A := p1nsCst E2 A) (δ := δ) (h0 := h0) (hmono := hmono) hAc (t4kGs R₀)
    (t4kG_eventually_zero R₀)
  obtain ⟨B₁, hB₁o, ha₀B₁, hB₁Λ, F, hF, hrF⟩ := t4r4_exists_blockFam (X := sphere3) rfl
    sphere3_chartsOnto (fun _ => rfl) hΛo (Nf := t4kIf) (N := t4kI)
    (fun κ hκ y => t4kIf_contMDiffAt hκ.1 y) (fun κ hκ y => t4kI_apply_f hκ.1 y)
    Bs δs h0s hmonos ha₀Λ
  have hB2 : B₁ ⊆ ballπ (ContinuousLinearMap.id ℝ ℂ) := fun a ha => by
    have := (hB₁Λ ha).1.2
    change ‖a‖ < 1 / 2
    exact this
  set P := p1gPOp (A := p1nsCst E2 A) δ h0 hmono isCutoff_stdCutoff hσ
  refine ⟨B₁, hB₁o, ha₀B₁, fun a ha => ⟨(hB₁Λ ha).1, (hB₁Λ ha).2.1⟩,
    fun a => (P a).comp (G₁ + G₂.comp (F a)), fun n => ?_, fun a ha Z v hv hZ => ?_⟩
  · have hΓ' : IsScFam n ℂ _ _ B₁ fun a => G₁ + G₂.comp (F a) :=
      (isScFam_const n B₁ G₁).add (IsScFam.comp hB₁o (isScFam_const n B₁ G₂) (hF n))
    have hP : IsScFam n ℂ _ _ B₁ P :=
      (p1gPOp_isScFam (A := p1nsCst E2 A) δ h0 hmono isCutoff_stdCutoff hσ hδ n).mono hB2
    exact IsScFam.comp hB₁o hP hΓ'
  have haΛ : a ∈ Λ := hB₁Λ ha
  have ha0 : a ≠ 0 := haΛ.1.1
  have haA : ‖a‖ < glSmall (2 * σ + 6) := haΛ.2.1
  have haH : ‖a‖ < 1 / 2 := lt_of_lt_of_le haA (min_le_left _ _)
  have hRσ : σ + 3 ≤ glLength a / 2 := by have := lt_glLength ha0 haA; linarith
  have hR : glLength a + 4 ≤ R₀ := by have := haΛ.2.2; linarith
  -- the section of the inverse gluing
  set ηr : Section E2 twoSpheres := t4kEtaInv R₀ a (fun y => Z ((t4kM a).symm y)) with hηr
  have hrF' := hrF a ha Z v hv
  have hc2 : Continuous (Z ∘ t4kI a) := hZ.comp (t4kI a).continuous
  obtain ⟨hg1, -⟩ := hGt Z v hv hZ
  obtain ⟨-, hg2⟩ := hGt (Z ∘ t4kI a) (F a 0 v) hrF' hc2
  have hrw : IsRep (A := p1nsCst E2 A) ηr ((G₁ + G₂.comp (F a)) 0 v) := by
    rw [hηr, p1nse_etaInv_eq]; exact hg1.add hg2
  have hcw : Continuous ηr := by
    have hφ : Continuous (t4kG R₀) := (t4kG_contMDiff R₀).continuous
    rw [hηr, p1nse_etaInv_eq]
    refine Continuous.add ?_ ?_
    · exact (hφ.smul hZ).sumElim continuous_const
    · exact continuous_const.sumElim (hφ.smul hc2)
  have hmw : IsMatchingSection twoSpheres ηr := by
    refine isMatchingSection_twoSpheres ?_
    simp [hηr, t4kEtaInv, t4kG_pt2]
  have hgw : nodeSec_G stdCutoff a ηr = Z := by
    funext y
    rw [hηr, t4k_glue_inv haΛ.1 hR, Diffeomorph.symm_apply_apply]
  -- the splicing projection
  have e := p1g5_inv_eq (δ := δ) (h0 := h0) (hmono := hmono) isCutoff_stdCutoff ha0 haH hAc h1c hGc
    hσ (σ₁ := σ₁) hFB hσ₁ hRσ hcw hmw hrw
  obtain ⟨-, hK, hc, hm, hr, hg⟩ := t4mBlk_spec (δ := δ) (h0 := h0) (hmono := hmono)
    isCutoff_stdCutoff ha0 haH hAc h1c (nodeSec_G stdCutoff a ηr)
    (t4m5_G_hloc isCutoff_stdCutoff ha0 hAc (ha := haH) hcw hrw)
  have hPw : P a 0 ((G₁ + G₂.comp (F a)) 0 v) = _ := e
  rw [← hPw] at hK hr
  rw [hgw] at hc hm hr hg
  exact ⟨hr, p1nse_saK_congr (A := A) rfl hK, hc, hm, hg⟩


variable {θ : S2 → ℝ} (hθ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ θ) (hθ0 : ∀ y, p1nsHt y ≤ -1 / 2 → θ y = 0)
  (hθ1 : ∀ y, 9 / 10 ≤ p1nsHt y → θ y = 1)

include hA h1 hG hδ hσ hFB hσ₁ hθ hθ0 hθ1 in
/-- **The neck family into `p1NAtlas`, with the cut `σ`**: as `p1nse_exists_neckFam`, near
every `a₀ ∈ Λ` with `|a₀| < glSmall (2σ + 6)`. -/
theorem p1cg_exists_neckFam1 {a₀ : ℂ} (ha₀ : a₀ ∈ t4kΛ) (ha₀' : ‖a₀‖ < glSmall (2 * σ + 6)) :
    ∃ B : Set ℂ, IsOpen B ∧ a₀ ∈ B ∧ (∀ a ∈ B, a ∈ t4kΛ ∧ ‖a‖ < glSmall (2 * σ + 6)) ∧
      ∃ Γ : ℂ → ScOperator (blocks Bs δs h0s hmonos) (blocks (p1NAtlas A hA) δ h0 hmono),
        (∀ n, IsScFam n ℂ (blocks Bs δs h0s hmonos) (blocks (p1NAtlas A hA) δ h0 hmono) B Γ) ∧
        ∀ a ∈ B, ∀ (Z : S2 → E2) (v : (blocks Bs δs h0s hmonos) 0), IsRep (A := Bs) Z v →
          Continuous Z →
            IsRep (A := p1NAtlas A hA) (p1nseZinv θ (t4mEta stdCutoff a Z)) (Γ a 0 v) ∧
            SaK A δ h0 hmono isCutoff_stdCutoff a (Γ a 0 v) ∧
            Continuous (t4mEta stdCutoff a Z) ∧
            IsMatchingSection twoSpheres (t4mEta stdCutoff a Z) ∧
            nodeSec_G stdCutoff a (t4mEta stdCutoff a Z) = Z := by
  have hAc : IsStdNeck (p1nsCst E2 A) := p1nsCst_isStdNeck hA
  have hGc : GlueCharts (p1nsCst E2 A) := p1nsCst_glueCharts hG
  have h1c : ∀ j, (p1nsCst E2 A).s0 j = 1 := h1
  set R₀ := glLength a₀ + 5
  set Λ := t4kΛR (glSmall (2 * σ + 6)) (glLength a₀ + 1)
  have hΛo : IsOpen Λ := isOpen_t4kΛR _ _
  have ha₀Λ : a₀ ∈ Λ := ⟨ha₀, ha₀', by linarith⟩
  obtain ⟨G₁, G₂, hGt⟩ := t4kk_transIn (As := Bs) (δs := δs) (h0s := h0s) (hmonos := hmonos)
    (A := p1nsCst E2 A) (δ := δ) (h0 := h0) (hmono := hmono) hAc (t4kGs R₀)
    (t4kG_eventually_zero R₀)
  obtain ⟨B₁, hB₁o, ha₀B₁, hB₁Λ, F, hF, hrF⟩ := t4r4_exists_blockFam (X := sphere3) rfl
    sphere3_chartsOnto (fun _ => rfl) hΛo (Nf := t4kIf) (N := t4kI)
    (fun κ hκ y => t4kIf_contMDiffAt hκ.1 y) (fun κ hκ y => t4kI_apply_f hκ.1 y)
    Bs δs h0s hmonos ha₀Λ
  have hB2 : B₁ ⊆ ballπ (ContinuousLinearMap.id ℝ ℂ) := fun a ha => by
    have := (hB₁Λ ha).1.2
    change ‖a‖ < 1 / 2
    exact this
  set P := p1gPOp (A := p1nsCst E2 A) δ h0 hmono isCutoff_stdCutoff hσ
  set Mθ := p1nseMt hA δ h0 hmono hθ hθ0
  refine ⟨B₁, hB₁o, ha₀B₁, fun a ha => ⟨(hB₁Λ ha).1, (hB₁Λ ha).2.1⟩,
    fun a => Mθ.comp ((P a).comp (G₁ + G₂.comp (F a))), fun n => ?_, fun a ha Z v hv hZ => ?_⟩
  · have hΓ' : IsScFam n ℂ _ _ B₁ fun a => G₁ + G₂.comp (F a) :=
      (isScFam_const n B₁ G₁).add (IsScFam.comp hB₁o (isScFam_const n B₁ G₂) (hF n))
    have hP : IsScFam n ℂ _ _ B₁ P := (p1gPOp_isScFam (A := p1nsCst E2 A) δ h0 hmono isCutoff_stdCutoff hσ hδ n).mono hB2
    exact IsScFam.comp hB₁o (isScFam_const n B₁ Mθ) (IsScFam.comp hB₁o hP hΓ')
  have haΛ : a ∈ Λ := hB₁Λ ha
  have ha0 : a ≠ 0 := haΛ.1.1
  have haA : ‖a‖ < glSmall (2 * σ + 6) := haΛ.2.1
  have haH : ‖a‖ < 1 / 2 := lt_of_lt_of_le haA (min_le_left _ _)
  have hRσ : σ + 3 ≤ glLength a / 2 := by have := lt_glLength ha0 haA; linarith
  have hR : glLength a + 4 ≤ R₀ := by have := haΛ.2.2; linarith
  -- the section of the inverse gluing
  set ηr : Section E2 twoSpheres := t4kEtaInv R₀ a (fun y => Z ((t4kM a).symm y)) with hηr
  have hrF' := hrF a ha Z v hv
  have hc2 : Continuous (Z ∘ t4kI a) := hZ.comp (t4kI a).continuous
  obtain ⟨hg1, -⟩ := hGt Z v hv hZ
  obtain ⟨-, hg2⟩ := hGt (Z ∘ t4kI a) (F a 0 v) hrF' hc2
  have hrw : IsRep (A := p1nsCst E2 A) ηr ((G₁ + G₂.comp (F a)) 0 v) := by
    rw [hηr, p1nse_etaInv_eq]; exact hg1.add hg2
  have hcw : Continuous ηr := by
    have hφ : Continuous (t4kG R₀) := (t4kG_contMDiff R₀).continuous
    rw [hηr, p1nse_etaInv_eq]
    refine Continuous.add ?_ ?_
    · exact (hφ.smul hZ).sumElim continuous_const
    · exact continuous_const.sumElim (hφ.smul hc2)
  have hmw : IsMatchingSection twoSpheres ηr := by
    refine isMatchingSection_twoSpheres ?_
    simp [hηr, t4kEtaInv, t4kG_pt2]
  have hgw : nodeSec_G stdCutoff a ηr = Z := by
    funext y
    rw [hηr, t4k_glue_inv haΛ.1 hR, Diffeomorph.symm_apply_apply]
  -- the splicing projection
  have e := p1g5_inv_eq (δ := δ) (h0 := h0) (hmono := hmono) isCutoff_stdCutoff ha0 haH hAc h1c hGc
    hσ (σ₁ := σ₁) hFB hσ₁ hRσ hcw hmw hrw
  obtain ⟨-, hK, hc, hm, hr, hg⟩ := t4mBlk_spec (δ := δ) (h0 := h0) (hmono := hmono)
    isCutoff_stdCutoff ha0 haH hAc h1c (nodeSec_G stdCutoff a ηr)
    (t4m5_G_hloc isCutoff_stdCutoff ha0 hAc (ha := haH) hcw hrw)
  have hPw : P a 0 ((G₁ + G₂.comp (F a)) 0 v) = _ := e
  rw [← hPw] at hK hr
  rw [hgw] at hc hm hr hg
  refine ⟨p1nseMt_isRep hA δ h0 hmono hθ hθ0 h1 hθ1 hr, ?_, hc, hm, hg⟩
  exact p1nse_saK_congr (A := A) (p1nseMt_snd hA δ h0 hmono hθ hθ0 _).symm hK


end Neck

end GWMemoir
