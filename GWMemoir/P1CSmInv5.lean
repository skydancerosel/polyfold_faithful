import GWMemoir.P1CSmInv4

/-!
# The inverse of the corner chart map into the smooth chart: the neck family at the second node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 (pp. 72–74) and
Theorem 2.55 (the splicing isomorphism), for the inverse of the chart map `τ_C : C → Ψ_sm` of
`GWMemoir.P1CSmTo1`.

At the second node of the chain both spheres are ghosts, and the section of the inverse there is
read in the chart at `e₂` on both spheres: the neck family of `GWMemoir.P1NSmInv12` without the
transfer into `p1NAtlas` (**`p1ci_exists_neckFam`**).  For `v` representing `Z`, `Γ(a) v` lies in
the core `K_a` and represents `t4mEta a Z`, the point of the core whose glued map is `Z`.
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

include hA h1 hδ in
/-- **The neck family in the chart at `e₂`**: as `p1nse_exists_neckFam`, without the transfer
into `p1NAtlas`: near every `a₀ ∈ Λ` with `|a₀| < a₁`, an open `B ∋ a₀` and a family `Γ(a)` of
sc-operators from the blocks of a constant atlas of `sphere3` to the blocks of the constant atlas
of `A` with values in `ℝ²`, in the class `IsScFam n` for every `n`, such that for `v`
representing a continuous `Z`, `Γ(a) v` lies in the core `K_a` and represents `t4mEta a Z`,
which is continuous, matching, and glues to `Z`. -/
theorem p1ci_exists_neckFam {a₀ : ℂ} (ha₀ : a₀ ∈ t4kΛ) (ha₀' : ‖a₀‖ < saA1 hG) :
    ∃ B : Set ℂ, IsOpen B ∧ a₀ ∈ B ∧ (∀ a ∈ B, a ∈ t4kΛ ∧ ‖a‖ < saA1 hG) ∧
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
  set Λ := t4kΛR (saA1 hG) (glLength a₀ + 1)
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
  set P := t4mPOp δ h0 hmono isCutoff_stdCutoff hGc
  refine ⟨B₁, hB₁o, ha₀B₁, fun a ha => ⟨(hB₁Λ ha).1, (hB₁Λ ha).2.1⟩,
    fun a => (P a).comp (G₁ + G₂.comp (F a)), fun n => ?_, fun a ha Z v hv hZ => ?_⟩
  · have hΓ' : IsScFam n ℂ _ _ B₁ fun a => G₁ + G₂.comp (F a) :=
      (isScFam_const n B₁ G₁).add (IsScFam.comp hB₁o (isScFam_const n B₁ G₂) (hF n))
    have hP : IsScFam n ℂ _ _ B₁ P :=
      (t4mPOp_isScFam δ h0 hmono isCutoff_stdCutoff hGc hδ n).mono hB2
    exact IsScFam.comp hB₁o hP hΓ'
  have haΛ : a ∈ Λ := hB₁Λ ha
  have ha0 : a ≠ 0 := haΛ.1.1
  have haA : ‖a‖ < saA1 hGc := haΛ.2.1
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
  have e := t4m5_inv_eq (δ := δ) (h0 := h0) (hmono := hmono) isCutoff_stdCutoff ha0 hAc h1c hGc
    haA hcw hmw hrw
  obtain ⟨-, hK, hc, hm, hr, hg⟩ := t4mBlk_spec (δ := δ) (h0 := h0) (hmono := hmono)
    isCutoff_stdCutoff ha0 (saA1_half hGc haA) hAc h1c (nodeSec_G stdCutoff a ηr)
    (t4m5_G_hloc isCutoff_stdCutoff ha0 hAc (ha := saA1_half hGc haA) hcw hrw)
  have hPw : P a 0 ((G₁ + G₂.comp (F a)) 0 v) = _ := e
  rw [← hPw] at hK hr
  rw [hgw] at hc hm hr hg
  exact ⟨hr, p1nse_saK_congr (A := A) rfl hK, hc, hm, hg⟩

end Neck

end GWMemoir
