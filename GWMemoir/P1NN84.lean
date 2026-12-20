import GWMemoir.P1NN83
import GWMemoir.P1NN18

/-!
# Two ghost-bubble charts of one stratum: the section near the node moved by a smooth family of
# Möbius maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 (the
transitions between charts of the same type) and Theorem 2.55 (p. 56), for the ghost-bubble
charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

`GWMemoir.P1NN18` moves the reading `ζ = χ̃ Γ η` of the section in the chart of `S²` at `e₂` by
the Möbius maps `μ_{Q_f(κ)}`, `κ ∈ ℂ`.  Here the same for a family `M_{p(κ)}`, `p : Pa → Conf₃`
smooth on an open `Λ` (`GWMemoir.P1NN83`):

  `Z_{(κ, x)}(y) = φ(M y) ζ_x(inl(M y)) + (1 − φ(M y)) ζ_x(inl e₂)`,  `M = M_{p(κ)}`.

* `p1nf4Zq`, **`p1nf4_exists_muZInputs`**: `(κ, x) ↦` blocks of `Z_{(κ, x)}` in a constant
  atlas of `sphere3`, sc-smooth on `{κ ∈ B}`;
* `p1nf4Zq_far`, `p1nf4Zq_near`: `Z(y) = Γ_{M y → e₂} η(inl M y)` where `φ(M y) = 1` and the
  height of `M y` is `≥ 0`; `Z(y) = η(inl e₂)` where `φ(M y) = 0`;
* **`p1nf4_moved_comp`**: an sc-smooth map on `{κ ∈ B} ⊆ Pa ⊕ E_{u₀}` composed with
  `x ↦ (κf x, x)`, `κf` sc-smooth on an open `U`, is sc-smooth on `{x ∈ U, κf x ∈ B}`;
* **`p1nf4_muZInputs_moved`**: the moved section near the node along `κf`;
* `p1nf4_muZInputs_witness`: the hypotheses hold for `p1nnPhiB` and the constant family.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Polyfold MeasureTheory
open Polyfold.CylinderSobolev
open GWMemoir.Neck (IsScFam isScFam_const famDom famMap isScDomain_famDom)

noncomputable section

namespace GWMemoir

variable {Pa : Type} [NormedAddCommGroup Pa] [NormedSpace ℝ Pa] [FiniteDimensional ℝ Pa]

/-! ## 1. The moved section near the node -/

section Inputs

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1)
  (As : SectionAtlas (E := E2) sphere3 ncMU) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)
  {Λ : Set Pa} (hΛ : IsOpen Λ) {cf : Pa → p1Conf3}
  (hcf : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cf κ)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

variable (cf) in
/-- **The section `Z = φ ζ_x ∘ M + (1 − φ ∘ M) ζ_x(inl e₂)`**, `ζ_x = p1nsZeta χ̃ η_x`,
`M = M_{p(κ)}`, at `(κ, x)`. -/
def p1nf4Zq (φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (q : ((ScBanach.const Pa).prod EU) 0) (y : S2) :
    E2 :=
  φ (p1nf4Mu cf q.1 y) • p1nsZeta p1nsChit (p1NEta hA δ h0 hmono hD q.2)
      (Sum.inl (p1nf4Mu cf q.1 y)) +
    (1 - φ (p1nf4Mu cf q.1 y)) • p1nsZeta p1nsChit (p1NEta hA δ h0 hmono hD q.2) (Sum.inl (pt 2))

include hG h1 hΛ hcf in
/-- **The moved section near the node as an sc-smooth map**: for `φ` smooth and vanishing near
`e₂`, near every `κ₀ ∈ Λ`, an open `B ∋ κ₀` and a map `X` into the blocks of the constant atlas
of `sphere3` with values in `ℝ²`, sc-smooth on `{(κ, x) : κ ∈ B}`, with `X(κ, x)` representing
`Z_{(κ, x)}`. -/
theorem p1nf4_exists_muZInputs (φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯)
    (hφ : ∀ᶠ y in 𝓝 (pt 2), φ y = 0) {κ₀ : Pa} (hκ₀ : κ₀ ∈ Λ) :
    ∃ B : Set Pa, IsOpen B ∧ κ₀ ∈ B ∧ B ⊆ Λ ∧
      ∃ X : ((ScBanach.const Pa).prod EU) 0 → (blocks (p1nsCst E2 As) δs h0s hmonos) 0,
        IsScSmooth (famDom EU B) X ∧
        ∀ q : ((ScBanach.const Pa).prod EU) 0, q.1 ∈ B →
          IsRep (A := p1nsCst E2 As) (p1nf4Zq hA δ h0 hmono hD cf φ q) (X q) := by
  obtain ⟨B, hBo, hκ₀B, hBΛ, Ac, hAc, hAcr⟩ := p1nf4_exists_muAFam hΛ hcf (p1nsCst E2 As) δs
    h0s hmonos (p1nsCst E2 A) δ h0 hmono (p1nsCst_isStdNeck hA) (p1nsCst_glueCharts hG) φ hφ hκ₀
  set iEU := (p1n_isScSubspace_Eu hA δ h0 hmono hD).inclOp
  have hχ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ p1nsChit := contMDiff_p1nsCut _ _
  have hχ0 : ∀ y, p1nsHt y ≤ -1 / 2 → p1nsChit y = 0 := fun y hy => p1nsChit_eq_zero hy
  set M2 := p1nsMul2 hA δ h0 hmono hχ hχ0
  set F : Pa → ScOperator EU (blocks (p1nsCst E2 As) δs h0s hmonos) :=
    fun κ => (ScOperator.id _).comp ((Ac κ).comp (M2.comp iEU))
  have hs : IsScSmooth (famDom EU B) (famMap F) := fun n =>
    ((hAc n).sandwich (ScOperator.id _) (M2.comp iEU)).isSck hBo
  refine ⟨B, hBo, hκ₀B, hBΛ, famMap F, hs, fun q hq => ?_⟩
  have hv := (p1NEta_spec hA δ h0 hmono hD q.2).2.2.1
  have h1r := p1ns_mul2_isRep hA δ h0 hmono hχ hχ0 h1
    (fun y hy => p1nsChit_eq_one (by linarith)) hv
  exact hAcr q.1 hq _ _ h1r

/-- **Where `φ(M y) = 1` and `M y` has height `≥ 0`**, `Z(y) = Γ_{M y → e₂} η(inl M y)`. -/
lemma p1nf4Zq_far (φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (q : ((ScBanach.const Pa).prod EU) 0)
    {y : S2} (hφ1 : φ (p1nf4Mu cf q.1 y) = 1) (hh : 0 ≤ p1nsHt (p1nf4Mu cf q.1 y)) :
    p1nf4Zq hA δ h0 hmono hD cf φ q y =
      p1nnGm (Sum.inl (p1nf4Mu cf q.1 y))
        (p1NEta hA δ h0 hmono hD q.2 (Sum.inl (p1nf4Mu cf q.1 y))) := by
  rw [p1nf4Zq, hφ1, one_smul, sub_self, zero_smul, add_zero]
  change p1nsChit _ • _ = _
  rw [p1nsChit_eq_one hh, one_smul]
  rfl

/-- **Where `φ(M y) = 0`**, `Z(y) = η(inl e₂)`. -/
lemma p1nf4Zq_near (φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (q : ((ScBanach.const Pa).prod EU) 0)
    {y : S2} (hφ0 : φ (p1nf4Mu cf q.1 y) = 0) :
    p1nf4Zq hA δ h0 hmono hD cf φ q y = p1NEta hA δ h0 hmono hD q.2 (Sum.inl (pt 2)) := by
  rw [p1nf4Zq, hφ0, zero_smul, zero_add, sub_zero, one_smul]
  change p1nsChit (pt 2) • tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2) _ = _
  rw [p1nsChit_eq_one (by rw [p1nsHt_pt2]; norm_num), one_smul,
    tangentCoordChange_self (mem_extChartAt_source _)]

/-! ## 2. Along an sc-smooth parameter map -/

/-- **Composition with an sc-smooth parameter map**: for `X` sc-smooth on `{κ ∈ B} ⊆ Pa ⊕ E_{u₀}`
and `κf` continuous and sc-smooth on an open `U`, `x ↦ X(κf x, x)` is sc-smooth on the open set
`{x ∈ U, κf x ∈ B}`. -/
theorem p1nf4_moved_comp {Z : ScBanach} {B : Set Pa} (hBo : IsOpen B)
    {X : ((ScBanach.const Pa).prod EU) 0 → Z 0} (hXs : IsScSmooth (famDom EU B) X)
    {U : Set (EU 0)} (hUo : IsOpen U) {κf : EU 0 → Pa} (hκc : ContinuousOn κf U)
    (hκs : IsScSmooth (F := ScBanach.const Pa) U κf) :
    IsOpen {x : EU 0 | x ∈ U ∧ κf x ∈ B} ∧
      IsScSmooth {x : EU 0 | x ∈ U ∧ κf x ∈ B}
        (fun x => X ((κf x : (ScBanach.const Pa) 0), x)) := by
  set V : Set (EU 0) := {x | x ∈ U ∧ κf x ∈ B} with hVdef
  have hVo : IsOpen V := hκc.isOpen_inter_preimage hUo hBo
  have hVd : IsScDomain EU V := p1nsi_isScDomain hVo
  have hk : IsScSmooth (F := ScBanach.const Pa) V κf :=
    IsScSmooth.of_subset hVd (fun x hx => hx.1) hκs
  set ι : EU 0 → ((ScBanach.const Pa).prod EU) 0 := scPair κf id with hιdef
  have hι : IsScSmooth V ι := IsScSmooth.scPair hVd hk (isScSmooth_id hVd)
  exact ⟨hVo, IsScSmooth.comp hVd (isScDomain_famDom hBo) hXs hι fun x hx => hx.2⟩

include hG h1 hΛ hcf in
/-- **The moved section near the node along an sc-smooth parameter map**: for `κf` continuous
and sc-smooth on an open `U` and `x₀ ∈ U` with `κf x₀ ∈ Λ`, there is an open `B ∋ κf x₀`,
`B ⊆ Λ`, such that `x ↦ X(κf x, x)` is sc-smooth on the open set `{x ∈ U, κf x ∈ B}`, its values
representing `Z_{(κf x, x)}`. -/
theorem p1nf4_muZInputs_moved (φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯)
    (hφ : ∀ᶠ y in 𝓝 (pt 2), φ y = 0) {U : Set (EU 0)} (hUo : IsOpen U) {κf : EU 0 → Pa}
    (hκc : ContinuousOn κf U) (hκs : IsScSmooth (F := ScBanach.const Pa) U κf) {x₀ : EU 0}
    (hx₀ : κf x₀ ∈ Λ) :
    ∃ B : Set Pa, IsOpen B ∧ κf x₀ ∈ B ∧ B ⊆ Λ ∧
      ∃ Y : EU 0 → (blocks (p1nsCst E2 As) δs h0s hmonos) 0,
        IsOpen {x : EU 0 | x ∈ U ∧ κf x ∈ B} ∧
        IsScSmooth {x : EU 0 | x ∈ U ∧ κf x ∈ B} Y ∧
        ∀ x : EU 0, x ∈ U → κf x ∈ B →
          IsRep (A := p1nsCst E2 As) (p1nf4Zq hA δ h0 hmono hD cf φ (κf x, x)) (Y x) := by
  obtain ⟨B, hBo, hB₀, hBΛ, X, hXs, hXr⟩ := p1nf4_exists_muZInputs hA δ h0 hmono hD hG h1 As δs
    h0s hmonos hΛ hcf φ hφ hx₀
  obtain ⟨hVo, hVs⟩ := p1nf4_moved_comp hA δ h0 hmono hD hBo hXs hUo hκc hκs
  exact ⟨B, hBo, hB₀, hBΛ, _, hVo, hVs, fun x _ hxB => hXr (κf x, x) hxB⟩

end Inputs

/-! ## 3. Witness -/

/-- **Witness**: the cut-off `p1nnPhiB` vanishes near `e₂`; the constant family `p = p1Std` on
`Λ = univ ⊆ ℂ × ℝ²` satisfies the smoothness hypothesis, and the constant parameter map is
continuous on `univ`. -/
theorem p1nf4_muZInputs_witness {X : ScBanach} :
    (∀ᶠ y in 𝓝 (pt 2), p1nnPhiB y = 0) ∧
      (∀ κ ∈ (univ : Set (ℂ × E2)),
        ContMDiffAt 𝓘(ℝ, ℂ × E2) p1I3 ∞ (fun _ : ℂ × E2 => p1Std) κ) ∧
      ContinuousOn (fun _ : X 0 => (0 : ℂ × E2)) univ :=
  ⟨p1nnPhiB_near, fun _ _ => contMDiffAt_const, continuousOn_const⟩

end GWMemoir
