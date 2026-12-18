import GWMemoir.P1NN17

/-!
# Two ghost-bubble charts of one stratum: the section near the node moved by the domain map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 (the
transitions between charts of the same type) and Theorem 2.55 (p. 56), for the ghost-bubble
charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

On the near part of the neck at the node `inl e₂` (polar coordinate `s ∈ [1, 5/2]` of the new
section, `s ∈ [5/8, 23/8]` after the domain map `D_q`), the transition reads the section `η` in
the chart of `S²` at `e₂`: `Γ η(D y)`, `Γ = Γ_{u₀(D y) → e₂}` (`GWMemoir.P1NNFarRead`).  This
file moves that reading by `μ_q`, as an sc-smooth function of the moved point, with the second
multiplier of `GWMemoir.P1NSmTo6` (the section `ζ = χ̃ Γ η` of the first sphere, `χ̃` a cut-off in
the height) and the transfer to `sphere3` with a cut-off `φ` vanishing near `e₂`:

  `Z_{(κ, x)}(y) = φ(μ y) ζ_x(inl(μ y)) + (1 − φ(μ y)) ζ_x(inl e₂)`,  `μ = μ_{Q_f(κ)}`.

* **`p1nn_exists_muZInputs`**: `(κ, x) ↦` blocks of `Z_{(κ, x)}` in a constant atlas of
  `sphere3`, sc-smooth on `{κ ∈ B}`;
* `p1nn_moved_comp`: an sc-smooth map on `{κ ∈ B} ⊆ ℂ ⊕ E_{u₀}` composed with
  `x ↦ (ι⁻¹(κ₀ + G x), x)` is sc-smooth on `{‖x‖ < r, ι⁻¹(κ₀ + G x) ∈ B}`;
* **`p1nn_muZInputs_moved`**: the same along the moved point `q = ψ_z⁻¹(κ₀ + G x)` of the
  transition;
* `p1nnZq_far`, `p1nnZq_near`: `Z(y) = Γ_{μ y → e₂} η(inl μ y)` where `φ(μ y) = 1` and the
  height of `μ y` is `≥ 0`; `Z(y) = η(inl e₂)` where `φ(μ y) = 0`;
* `p1nnPhiB`, `p1nnPhiB_near`, `p1nnPhiB_polar`: a cut-off `φ` vanishing near `e₂` and equal to
  `1` at the points `χ⁻¹(w)` with `|w| ≥ e^{−6π}` (polar coordinate `≤ 3`), so that
  `Z = Γ η ∘ μ` on the near part of the neck.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Polyfold MeasureTheory
open Polyfold.CylinderSobolev
open GWMemoir.Neck (IsScFam isScFam_const famDom famMap isScDomain_famDom)

noncomputable section

namespace GWMemoir

/-! ## 1. The cut-off near the node -/

section Cut

/-- The height `(1 − e^{−12π})/(1 + e^{−12π})` of the points with polar coordinate `3`. -/
def p1nnH1 : ℝ := (1 - Real.exp (-12 * Real.pi)) / (1 + Real.exp (-12 * Real.pi))

lemma p1nnH1_lt_one : p1nnH1 < 1 := by
  have he := Real.exp_pos (-12 * Real.pi)
  rw [p1nnH1, div_lt_one (by linarith)]
  linarith

/-- **The cut-off near the node**: `1` at height `≤ h₁`, `0` at height `≥ (1 + h₁)/2`. -/
def p1nnPhiB : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯ := p1nsCutS' p1nnH1 ((1 + p1nnH1) / 2)

lemma p1nnPhiB_lohi : p1nnH1 < (1 + p1nnH1) / 2 := by linarith [p1nnH1_lt_one]

/-- `φ` vanishes near `e₂`. -/
lemma p1nnPhiB_near : ∀ᶠ y in 𝓝 (pt 2), p1nnPhiB y = 0 := by
  have hc : Continuous p1nsHt := contMDiff_p1nsHt.continuous
  have hm : ∀ᶠ y in 𝓝 (pt 2), (1 + p1nnH1) / 2 < p1nsHt y :=
    hc.continuousAt.eventually (lt_mem_nhds (by rw [p1nsHt_pt2]; linarith [p1nnH1_lt_one]))
  filter_upwards [hm] with y hy
  change 1 - p1nsCut p1nnH1 ((1 + p1nnH1) / 2) y = 0
  rw [p1nsCut_eq_one p1nnPhiB_lohi hy.le, sub_self]

/-- **`φ = 1` at polar coordinate `≤ 3`**: at `χ⁻¹(w)` with `|w| ≥ e^{−6π}`. -/
lemma p1nnPhiB_polar {w : ℂ} (hw : Real.exp (-6 * Real.pi) ≤ ‖w‖) :
    p1nnPhiB (nodeU_chart.symm w) = 1 := by
  change 1 - p1nsCut p1nnH1 ((1 + p1nnH1) / 2) (nodeU_chart.symm w) = 1
  rw [p1nsCut_eq_zero p1nnPhiB_lohi, sub_zero]
  rw [p1nsHt_symm, p1nnH1]
  have he := Real.exp_pos (-12 * Real.pi)
  have h12 : Real.exp (-12 * Real.pi) = Real.exp (-6 * Real.pi) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  have hsq : Real.exp (-12 * Real.pi) ≤ ‖w‖ ^ 2 := by
    rw [h12]; exact pow_le_pow_left₀ (Real.exp_pos _).le hw 2
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  nlinarith

end Cut

/-! ## 2. The moved section near the node -/

section Inputs

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1)
  (As : SectionAtlas (E := E2) sphere3 ncMU) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)
  {Qf : ℂ → S2} (hQ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ Qf)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

variable (Qf) in
/-- **The section `Z = φ ζ_x ∘ μ + (1 − φ ∘ μ) ζ_x(inl e₂)`**, `ζ_x = p1nsZeta χ̃ η_x`,
`μ = μ_{Q_f(κ)}`, at `(κ, x)`. -/
def p1nnZq (φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (q : ((ScBanach.const ℂ).prod EU) 0) (y : S2) :
    E2 :=
  φ (p1nnMuQ Qf q.1 y) • p1nsZeta p1nsChit (p1NEta hA δ h0 hmono hD q.2)
      (Sum.inl (p1nnMuQ Qf q.1 y)) +
    (1 - φ (p1nnMuQ Qf q.1 y)) • p1nsZeta p1nsChit (p1NEta hA δ h0 hmono hD q.2) (Sum.inl (pt 2))

include hG h1 hQ in
/-- **The moved section near the node as an sc-smooth map**: for `φ` smooth and vanishing near
`e₂`, near every `κ₀` with `Q_f(κ₀) ≠ e₀, e₂`, an open `B ∋ κ₀` and a map `X` into the blocks of
the constant atlas of `sphere3` with values in `ℝ²`, sc-smooth on `{(κ, x) : κ ∈ B}`, with
`X(κ, x)` representing `Z_{(κ, x)}`. -/
theorem p1nn_exists_muZInputs (φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯)
    (hφ : ∀ᶠ y in 𝓝 (pt 2), φ y = 0) {κ₀ : ℂ} (hκ₀ : κ₀ ∈ p1nnLamQ Qf) :
    ∃ B : Set ℂ, IsOpen B ∧ κ₀ ∈ B ∧ B ⊆ p1nnLamQ Qf ∧
      ∃ X : ((ScBanach.const ℂ).prod EU) 0 → (blocks (p1nsCst E2 As) δs h0s hmonos) 0,
        IsScSmooth (famDom EU B) X ∧
        ∀ q : ((ScBanach.const ℂ).prod EU) 0, q.1 ∈ B →
          IsRep (A := p1nsCst E2 As) (p1nnZq hA δ h0 hmono hD Qf φ q) (X q) := by
  obtain ⟨B, hBo, hκ₀B, hBΛ, Ac, hAc, hAcr⟩ := p1nn_exists_muAFam hQ (p1nsCst E2 As) δs h0s
    hmonos (p1nsCst E2 A) δ h0 hmono (p1nsCst_isStdNeck hA) (p1nsCst_glueCharts hG) φ hφ hκ₀
  set iEU := (p1n_isScSubspace_Eu hA δ h0 hmono hD).inclOp
  have hχ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ p1nsChit := contMDiff_p1nsCut _ _
  have hχ0 : ∀ y, p1nsHt y ≤ -1 / 2 → p1nsChit y = 0 := fun y hy => p1nsChit_eq_zero hy
  set M2 := p1nsMul2 hA δ h0 hmono hχ hχ0
  set F : ℂ → ScOperator EU (blocks (p1nsCst E2 As) δs h0s hmonos) :=
    fun κ => (ScOperator.id _).comp ((Ac κ).comp (M2.comp iEU))
  have hs : IsScSmooth (famDom EU B) (famMap F) := fun n =>
    ((hAc n).sandwich (ScOperator.id _) (M2.comp iEU)).isSck hBo
  refine ⟨B, hBo, hκ₀B, hBΛ, famMap F, hs, fun q hq => ?_⟩
  have hv := (p1NEta_spec hA δ h0 hmono hD q.2).2.2.1
  have h1r := p1ns_mul2_isRep hA δ h0 hmono hχ hχ0 h1
    (fun y hy => p1nsChit_eq_one (by linarith)) hv
  exact hAcr q.1 hq _ _ h1r

/-- **Where `φ(μ y) = 1` and `μ y` has height `≥ 0`**, `Z(y) = Γ_{μ y → e₂} η(inl μ y)`. -/
lemma p1nnZq_far (φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (q : ((ScBanach.const ℂ).prod EU) 0)
    {y : S2} (hφ1 : φ (p1nnMuQ Qf q.1 y) = 1) (hh : 0 ≤ p1nsHt (p1nnMuQ Qf q.1 y)) :
    p1nnZq hA δ h0 hmono hD Qf φ q y =
      p1nnGm (Sum.inl (p1nnMuQ Qf q.1 y))
        (p1NEta hA δ h0 hmono hD q.2 (Sum.inl (p1nnMuQ Qf q.1 y))) := by
  rw [p1nnZq, hφ1, one_smul, sub_self, zero_smul, add_zero]
  change p1nsChit _ • _ = _
  rw [p1nsChit_eq_one hh, one_smul]
  rfl

/-- **Where `φ(μ y) = 0`**, `Z(y) = η(inl e₂)`. -/
lemma p1nnZq_near (φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (q : ((ScBanach.const ℂ).prod EU) 0)
    {y : S2} (hφ0 : φ (p1nnMuQ Qf q.1 y) = 0) :
    p1nnZq hA δ h0 hmono hD Qf φ q y = p1NEta hA δ h0 hmono hD q.2 (Sum.inl (pt 2)) := by
  rw [p1nnZq, hφ0, zero_smul, zero_add, sub_zero, one_smul]
  change p1nsChit (pt 2) • tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2) _ = _
  rw [p1nsChit_eq_one (by rw [p1nsHt_pt2]; norm_num), one_smul,
    tangentCoordChange_self (mem_extChartAt_source _)]

/-! ## 3. Along the moved point of the transition -/

/-- **Composition with the moved parameter**: for `X` sc-smooth on `{κ ∈ B} ⊆ ℂ ⊕ E_{u₀}` and
`G` continuous and sc-smooth on `{‖x‖ < r}`, `x ↦ X(ι⁻¹(κ₀ + G x), x)` is sc-smooth on the open
set `{‖x‖ < r, ι⁻¹(κ₀ + G x) ∈ B}`. -/
theorem p1nn_moved_comp {Z : ScBanach} {B : Set ℂ} (hBo : IsOpen B)
    {X : ((ScBanach.const ℂ).prod EU) 0 → Z 0} (hXs : IsScSmooth (famDom EU B) X)
    (κ₀ : E2) {r : ℝ} {G : EU 0 → E2} (hGc : ContinuousOn G {x | ‖x‖ < r})
    (hGs : IsScSmooth (F := ScBanach.const E2) {x : EU 0 | ‖x‖ < r} G) :
    IsOpen {x : EU 0 | ‖x‖ < r ∧ t4zlR.symm (κ₀ + G x) ∈ B} ∧
      IsScSmooth {x : EU 0 | ‖x‖ < r ∧ t4zlR.symm (κ₀ + G x) ∈ B}
        (fun x => X ((t4zlR.symm (κ₀ + G x) : (ScBanach.const ℂ) 0), x)) := by
  set kf : (ScBanach.const E2) 0 → (ScBanach.const ℂ) 0 := fun w => t4zlR.symm (κ₀ + w) with hkf
  have hkf_s : IsScSmooth (E := ScBanach.const E2) (F := ScBanach.const ℂ) univ kf :=
    IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _)
      ((t4zlR.symm : E2 →L[ℝ] ℂ).contDiff.comp (contDiff_const.add contDiff_id)).contDiffOn
  set U : Set (EU 0) := {x | ‖x‖ < r} with hUdef
  have hUo : IsOpen U := isOpen_lt continuous_norm continuous_const
  set V : Set (EU 0) := {x | ‖x‖ < r ∧ t4zlR.symm (κ₀ + G x) ∈ B} with hVdef
  have hkc : ContinuousOn (fun x => t4zlR.symm (κ₀ + G x)) U :=
    (t4zlR.symm : E2 →L[ℝ] ℂ).continuous.comp_continuousOn (continuousOn_const.add hGc)
  have hVo : IsOpen V := hkc.isOpen_inter_preimage hUo hBo
  have hVd : IsScDomain EU V := p1nsi_isScDomain hVo
  have hk : IsScSmooth V (kf ∘ G) :=
    IsScSmooth.comp hVd (isScDomain_univ _) hkf_s
      (IsScSmooth.of_subset hVd (fun x hx => hx.1) hGs) (mapsTo_univ _ _)
  have hι : IsScSmooth V (scPair (kf ∘ G) id) := IsScSmooth.scPair hVd hk (isScSmooth_id hVd)
  exact ⟨hVo, IsScSmooth.comp hVd (isScDomain_famDom hBo) hXs hι fun x hx => hx.2⟩

include hG h1 in
/-- **The moved section near the node along the moved point of the transition**: for `G`
continuous and sc-smooth on `{‖x‖ < r}` and a chart point `κ₀ + G x₀` whose point is not
`e₀, e₂`, there is an open `B` around `ι⁻¹(κ₀ + G x₀)` such that `x ↦ X(ι⁻¹(κ₀ + G x), x)` is
sc-smooth on the open set `{‖x‖ < r, ι⁻¹(κ₀ + G x) ∈ B}`, its values representing
`Z_{(ι⁻¹(κ₀ + G x), x)}`, and the point `q = ψ_z⁻¹(κ₀ + G x)` is not `e₀, e₂` there. -/
theorem p1nn_muZInputs_moved (φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯)
    (hφ : ∀ᶠ y in 𝓝 (pt 2), φ y = 0) (z : S2) (κ₀ : E2) {r : ℝ}
    {G : EU 0 → E2} (hGc : ContinuousOn G {x | ‖x‖ < r})
    (hGs : IsScSmooth (F := ScBanach.const E2) {x : EU 0 | ‖x‖ < r} G) {x₀ : EU 0}
    (hx₀ : t4zlR.symm (κ₀ + G x₀) ∈ p1nnLamQ (p1nnQc z)) :
    ∃ B : Set ℂ, IsOpen B ∧ t4zlR.symm (κ₀ + G x₀) ∈ B ∧
      ∃ Y : EU 0 → (blocks (p1nsCst E2 As) δs h0s hmonos) 0,
        IsOpen {x : EU 0 | ‖x‖ < r ∧ t4zlR.symm (κ₀ + G x) ∈ B} ∧
        IsScSmooth {x : EU 0 | ‖x‖ < r ∧ t4zlR.symm (κ₀ + G x) ∈ B} Y ∧
        ∀ x : EU 0, ‖x‖ < r → t4zlR.symm (κ₀ + G x) ∈ B →
          (extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + G x) ≠ pt 0 ∧
          (extChartAt 𝓘(ℝ, E2) z).symm (κ₀ + G x) ≠ pt 2 ∧
          IsRep (A := p1nsCst E2 As)
            (p1nnZq hA δ h0 hmono hD (p1nnQc z) φ ((t4zlR.symm (κ₀ + G x) : ℂ), x)) (Y x) := by
  obtain ⟨B, hBo, hB₀, hBΛ, X, hXs, hXr⟩ := p1nn_exists_muZInputs hA δ h0 hmono hD hG h1 As δs
    h0s hmonos (contMDiff_p1nnQc z) φ hφ hx₀
  obtain ⟨hVo, hVs⟩ := p1nn_moved_comp hA δ h0 hmono hD hBo hXs κ₀ hGc hGs
  refine ⟨B, hBo, hB₀, _, hVo, hVs, fun x hx hxB => ?_⟩
  have hΛ := hBΛ hxB
  rw [p1nnLamQ, mem_ofPred_eq, p1nnQc_symm] at hΛ
  exact ⟨hΛ.1, hΛ.2, hXr ((t4zlR.symm (κ₀ + G x) : ℂ), x) hxB⟩

/-- On the moved point, `p1nnMuQ` is `μ_q`, `q = ψ_z⁻¹(κ₀ + G x)`. -/
lemma p1nnMuQ_moved (z : S2) (w : E2) (h0' : (extChartAt 𝓘(ℝ, E2) z).symm w ≠ pt 0)
    (h2' : (extChartAt 𝓘(ℝ, E2) z).symm w ≠ pt 2) (y : S2) :
    p1nnMuQ (p1nnQc z) (t4zlR.symm w) y = p1nnMu ((extChartAt 𝓘(ℝ, E2) z).symm w) h0' h2' y := by
  have h0'' : p1nnQc z (t4zlR.symm w) ≠ pt 0 := by rw [p1nnQc_symm]; exact h0'
  have h2'' : p1nnQc z (t4zlR.symm w) ≠ pt 2 := by rw [p1nnQc_symm]; exact h2'
  rw [p1nnMuQ_eq h0'' h2'']
  congr 1
  exact p1nnQc_symm z w

end Inputs

/-! ## 4. Witness -/

/-- **Witness**: the cut-off `p1nnPhiB` vanishes near `e₂` and is `1` at the points of polar
coordinate `≤ 3`, e.g. at `χ⁻¹(e^{−6π})`; the parameter hypothesis holds at the chart point of
`e₁` (`p1nn_muInputs_witness`). -/
theorem p1nn_muZInputs_witness :
    (∀ᶠ y in 𝓝 (pt 2), p1nnPhiB y = 0) ∧
      p1nnPhiB (nodeU_chart.symm (Real.exp (-6 * Real.pi) : ℂ)) = 1 ∧
      t4zlR.symm (extChartAt 𝓘(ℝ, E2) (pt 1 : S2) (pt 1) + 0) ∈ p1nnLamQ (p1nnQc (pt 1)) := by
  refine ⟨p1nnPhiB_near, p1nnPhiB_polar ?_, p1nn_muInputs_witness⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

end GWMemoir
