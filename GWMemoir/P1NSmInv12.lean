import GWMemoir.P1NSmInv11

/-!
# The inverse chart map `Ψ_sm → N_s`: the neck family

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 (pp. 72–74) and
Theorem 2.55 (the splicing isomorphism), for the inverse of the chart map `τ : N_s → Ψ_sm` of
`GWMemoir.P1NSmTo2`.

For a map `Z : S² → ℝ²` represented by blocks of a constant atlas of `sphere3`, the section of the
inverse near the node is the point of the splicing core over `a` whose glued map is `Z`, read on
the first sphere in the chart at `e₂`.  This file gives it as a family of sc-operators in `a`
(**`p1nse_exists_neckFam`**):

* `(t4kG·Z, t4kG·Z ∘ I_a)` from the constant transfer `t4kk_transIn` and the Möbius family of
  `I_a` (`t4r4_exists_blockFam`); its glued map is `Z` (`t4k_glue_inv`);
* the splicing projection `t4mPOp a` of the constant atlas with values in `ℝ²` (`t4m5_inv_eq`,
  `t4mBlk_spec`): the result is in the core `K_a` and represents `t4mEta a Z`, whose glued map is
  `Z`;
* the transfer `p1nseMt` from the chart at `e₂` into `p1NAtlas`, the identity on the necks, so
  that the core condition `SaK` is kept.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The node pairs read only the necks -/

section Pair

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {q : Q} {A : SectionAtlas (E := E) twoSpheres (fun _ => q)}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- The node pairs of a block vector depend only on its neck blocks. -/
lemma p1nse_saPair_congr {v w : (blocks A δ h0 hmono) 0} (h : v.2 = w.2)
    (k : Fin (Module.finrank ℝ E)) : saPair δ h0 hmono k v = saPair δ h0 hmono k w := by
  have e : ∀ x : (blocks A δ h0 hmono) 0, saPair δ h0 hmono k x =
      ((x.2 (glNodeX A, k)).1, (qPo 3 δ h0 hmono 0 (x.2 (glNodeX A, k)).2,
        qNo 3 δ h0 hmono 0 (reflH 0 0 (x.2 (glNodeY A, k)).2))) := fun x => rfl
  rw [e, e, h]

/-- The core condition depends only on the neck blocks. -/
lemma p1nse_saK_congr {β : ℝ → ℝ} {hβ : IsCutoff β} {a : ℂ} {v w : (blocks A δ h0 hmono) 0}
    (h : v.2 = w.2) (hv : SaK A δ h0 hmono hβ a v) : SaK A δ h0 hmono hβ a w := fun k => by
  rw [← p1nse_saPair_congr h k]; exact hv k

end Pair

/-! ## 2. The neck family -/

section Neck

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (h1 : ∀ j, A.s0 j = 1) (hG : GlueCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hδ : 0 < δ 0)
  {Bs : SectionAtlas (E := E2) sphere3 (fun _ => (0 : E2))} (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)
  {θ : S2 → ℝ} (hθ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ θ) (hθ0 : ∀ y, p1nsHt y ≤ -1 / 2 → θ y = 0)
  (hθ1 : ∀ y, 9 / 10 ≤ p1nsHt y → θ y = 1)

lemma p1nseMt_snd (v : (blocks (p1nsCst E2 A) δ h0 hmono) 0) :
    (p1nseMt hA δ h0 hmono hθ hθ0 0 v).2 = v.2 := by
  funext jk
  change (p1nsMul δ h0 hmono (p1nseMta A hA θ) (contDiff_p1nseMta hA hθ hθ0)
    (tsupport_p1nseMta hA) 0 v).2 jk + v.2 jk = v.2 jk
  rw [p1nsMul_neck (A := p1nsCst E2 A) (A' := p1NAtlas A hA) (δ := δ) (h0 := h0)
    (hmono := hmono) (p1nseMta A hA θ) (contDiff_p1nseMta hA hθ hθ0) (tsupport_p1nseMta hA) v]
  exact zero_add _

/-- The section `(t4kG·Z, t4kG·Z ∘ I_a)` of the inverse gluing. -/
lemma p1nse_etaInv_eq {a : ℂ} (R₀ : ℝ) (Z : S2 → E2) :
    t4kEtaInv R₀ a (fun y => Z ((t4kM a).symm y)) =
      (Sum.elim (fun y => t4kGs R₀ y • Z y) 0 : S22 → E2) +
        (Sum.elim 0 (fun y => t4kGs R₀ y • (Z ∘ t4kI a) y) : S22 → E2) := by
  funext x
  rcases x with y | y
  · simp only [t4kEtaInv, Pi.add_apply, Sum.elim_inl, Pi.zero_apply,
      Diffeomorph.symm_apply_apply]
    rfl
  · simp only [t4kEtaInv, Pi.add_apply, Sum.elim_inr, Pi.zero_apply,
      Diffeomorph.symm_apply_apply]
    rfl

include hA h1 hδ hθ hθ0 hθ1 in
/-- **The neck family**: near every `a₀ ∈ Λ` with `|a₀| < a₁`, an open `B ∋ a₀` and a family
`Γ(a)` of sc-operators from the blocks of a constant atlas of `sphere3` to the blocks of
`p1NAtlas`, in the class `IsScFam n` for every `n`, such that for `v` representing a continuous
`Z`, `Γ(a) v` lies in the core `K_a` and represents `p1nseZinv θ (t4mEta a Z)`, where
`t4mEta a Z` is continuous, matching, and glues to `Z`. -/
theorem p1nse_exists_neckFam {a₀ : ℂ} (ha₀ : a₀ ∈ t4kΛ) (ha₀' : ‖a₀‖ < saA1 hG) :
    ∃ B : Set ℂ, IsOpen B ∧ a₀ ∈ B ∧ (∀ a ∈ B, a ∈ t4kΛ ∧ ‖a‖ < saA1 hG) ∧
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
    show ‖a‖ < 1 / 2
    exact this
  set P := t4mPOp δ h0 hmono isCutoff_stdCutoff hGc
  set Mθ := p1nseMt hA δ h0 hmono hθ hθ0
  refine ⟨B₁, hB₁o, ha₀B₁, fun a ha => ⟨(hB₁Λ ha).1, (hB₁Λ ha).2.1⟩,
    fun a => Mθ.comp ((P a).comp (G₁ + G₂.comp (F a))), fun n => ?_, fun a ha Z v hv hZ => ?_⟩
  · have hΓ' : IsScFam n ℂ _ _ B₁ fun a => G₁ + G₂.comp (F a) :=
      (isScFam_const n B₁ G₁).add (IsScFam.comp hB₁o (isScFam_const n B₁ G₂) (hF n))
    have hP : IsScFam n ℂ _ _ B₁ P := (t4mPOp_isScFam δ h0 hmono isCutoff_stdCutoff hGc hδ n).mono hB2
    exact IsScFam.comp hB₁o (isScFam_const n B₁ Mθ) (IsScFam.comp hB₁o hP hΓ')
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
  refine ⟨p1nseMt_isRep hA δ h0 hmono hθ hθ0 h1 hθ1 hr, ?_, hc, hm, hg⟩
  exact p1nse_saK_congr (A := A) (p1nseMt_snd hA δ h0 hmono hθ hθ0 _).symm hK

end Neck

/-! ## 3. Witness -/

/-- **Witness** for the hypotheses of `p1nse_exists_neckFam` (and of `p1nseMt_isRep`): an atlas
of `twoSpheres` with the standard necks, `s₀ = 1` and glueing charts, a weight sequence with
`δ₀ > 0`, a parameter `a₀ ∈ Λ` with `|a₀| < a₁`, an atlas of `sphere3` (hence its constant atlas
with values in `ℝ²`), and the cut-off `cut(1/2, 4/5)` of the height, vanishing at height
`≤ -1/2` and equal to `1` at height `≥ 9/10`. -/
theorem p1nse_neckFam_witness :
    ∃ (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) (_ : IsStdNeck A)
      (_ : ∀ j, A.s0 j = 1) (hG : GlueCharts A) (a₀ : ℂ), a₀ ∈ t4kΛ ∧ ‖a₀‖ < saA1 hG ∧
      0 < (fun n : ℕ => (n : ℝ) + 1) 0 ∧ StrictMono (fun n : ℕ => (n : ℝ) + 1) ∧
      Nonempty (SectionAtlas (E := E2) sphere3 ncMU) ∧
      ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ (p1nsCut (1 / 2) (4 / 5)) ∧
      (∀ y, p1nsHt y ≤ -1 / 2 → p1nsCut (1 / 2) (4 / 5) y = 0) ∧
      (∀ y, 9 / 10 ≤ p1nsHt y → p1nsCut (1 / 2) (4 / 5) y = 1) := by
  obtain ⟨A, hA, h1, hG, -⟩ := p1n_exists_atlas
  obtain ⟨As, -⟩ := exists_atlas_openCores
  have hp := saA1_pos hG
  have hh := saA1_le_half hG
  refine ⟨A, hA, h1, hG, ((saA1 hG / 2 : ℝ) : ℂ), ⟨?_, ?_⟩, ?_, by norm_num,
    fun x y h => by simpa using h, ⟨As⟩, contMDiff_p1nsCut _ _,
    fun y hy => p1nsCut_eq_zero (by norm_num) (by linarith),
    fun y hy => p1nsCut_eq_one (by norm_num) (by linarith)⟩
  · exact_mod_cast (by linarith : saA1 hG / 2 ≠ 0)
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith

end GWMemoir
