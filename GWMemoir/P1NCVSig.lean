import GWMemoir.P1NCRgOp

/-!
# The operator along the nodal centre on level `0`: the condition at the stabilization point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (1)
(p. 118) and Theorem 1.12 (p. 9), for genus `0`, three marked points, `Q = ℙ¹ = S²`,
`J = jStd`, for the operator `D' = p1ncoD : E_{u₀} → F_{u₀}` along the centre `u₀ = p1NFold`
(`GWMemoir.P1NCOOp`).

The space `E_{u₀}` is the subspace `η(σ) = 0` of `H^{3,δ₀}_c(u₀*TS²) = p1NFu`, and `D'` is the
restriction of `p1nclOp`, which is defined on all the blocks.  The holomorphic fields along
`u₀` are in the kernel of `p1nclOp` on `p1NFu`, and their values at `σ = e₁` exhaust `T_{e₁}S²`
(the constant fields `a ∂_z`).  Hence ontoness of `D'` on level `0` is ontoness of the operator
on `H^{3,δ₀}_c(u₀*TS²)` without the condition at `σ`.

## Main results

* `p1ncvForm_hol`: `p1ncoForm η = 0` for a holomorphic field `η` along `u₀` (`P1NCHol`);
* `p1ncvOp_hol`: `p1nclOp v = 0` for the blocks `v` of a continuous holomorphic field;
* `p1ncvField_exists`: for `w ∈ T_{e₁}S²` there is `k ∈ H^{3,δ₀}_c(u₀*TS²)` with
  `p1nclOp k = 0` whose section takes the value `w` at `σ` (`δ₀ < 2π`);
* `P1NCVFree`: every form of `F_{u₀}` on level `0` is `p1nclOp v` for some
  `v ∈ H^{3,δ₀}_c(u₀*TS²)`;
* **`p1ncv_onto_iff_free`**: `Surjective (D' 0) ↔ P1NCVFree`;
* **`p1ncv_onto_of_free`**: under `GWMemoir.P1NCRRemainders`, `P1NCVFree` gives ontoness of `D'`
  on every level and the sc-Fredholm property of index `4`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The holomorphic fields have `∂̄ = 0` -/

lemma p1ncv_mfderiv_inr (f : S2 ⊕ S2 → E2) (c : E2) (hf : ∀ y, f (Sum.inr y) = c) (y : S2) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f (Sum.inr y) = 0 := by
  rw [mfderiv_inr, show f ∘ Sum.inr = fun _ => c from funext hf]
  exact mfderiv_const

/-- **The form of a holomorphic field along `u₀` vanishes.** -/
theorem p1ncvForm_hol {η : Section E2 twoSpheres} (h : P1NCHol η) : p1ncoForm η = 0 := by
  obtain ⟨hFp, hFm, hgh⟩ := h
  have hread : ∀ (s : ℝ) (hs : s ^ 2 = 1), Differentiable ℂ (p1kF s hs (p1ncMain η)) → ∀ z y : S2,
      y ∈ (holChart s hs).source → y ∈ (extChartAt 𝓘(ℝ, E2) z).source →
      fderiv ℝ (s2C z (p1ncMain η)) (extChartAt 𝓘(ℝ, E2) z y) ∘L
          s2J jStd z (extChartAt 𝓘(ℝ, E2) z y) =
        s2J jStd z (extChartAt 𝓘(ℝ, E2) z y) ∘L
          fderiv ℝ (s2C z (p1ncMain η)) (extChartAt 𝓘(ℝ, E2) z y) := by
    intro s hs hF z y hys hy
    have hl : (holChart s hs).symm (holChart s hs y) = y := (holChart s hs).left_inv hys
    have h := (p1nck_F_iff (p1ncMain η) s hs (holChart s hs y) z (by rw [hl]; exact hy)).1 (hF _)
    rw [hl] at h
    exact h.2
  have hmain : ∀ y : S2,
      fderiv ℝ (s2C y (p1ncMain η)) (extChartAt 𝓘(ℝ, E2) y y) ∘L
          s2J jStd y (extChartAt 𝓘(ℝ, E2) y y) =
        s2J jStd y (extChartAt 𝓘(ℝ, E2) y y) ∘L
          fderiv ℝ (s2C y (p1ncMain η)) (extChartAt 𝓘(ℝ, E2) y y) := by
    intro y
    have hy := mem_extChartAt_source (I := 𝓘(ℝ, E2)) y
    by_cases h1 : y ∈ (holChart 1 (by norm_num)).source
    · exact hread 1 _ hFp y y h1 hy
    · have h3 : (1 : ℝ) * (y : E3) 2 = 1 := not_not.1 h1
      have h' : y ∈ (holChart (-1) (by norm_num)).source := by
        change (-1 : ℝ) * (y : E3) 2 ≠ 1
        intro h4; linarith
      exact hread (-1) _ hFm y y h' hy
  funext x
  rcases x with y | y
  · rw [p1ncoForm_inl]
    ext1 w
    have hc := congrArg (fun T : E2 →L[ℝ] E2 => T w) (hmain y)
    simp only [ContinuousLinearMap.comp_apply] at hc
    simp only [p1ncoTwS, smul_apply, add_apply, ContinuousLinearMap.comp_apply, hc,
      p1nck_s2J_sq, add_neg_cancel, smul_zero]
    rfl
  · rw [p1ncoForm_inr]
    have hd : dForm η (Sum.inr y : twoSpheres.S) = 0 :=
      p1ncv_mfderiv_inr η _ hgh y
    ext1 w
    have h := p1nco_projF_apply p1ncJ0 (dForm η) (Sum.inr y : twoSpheres.S) w
    rw [hd] at h
    simp only [zero_apply, map_zero, add_zero, smul_zero] at h
    exact h

section Op

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (N : P1NCLData A)
  (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **`p1nclOp` vanishes on the blocks of a continuous holomorphic field along `u₀`.** -/
theorem p1ncvOp_hol {η : Section E2 twoSpheres} {v : (blocks A δ h0 hmono) 0}
    (hc : IsContSection p1NFold η)
    (hr : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v)
    (h : P1NCHol η) : p1nclOp N hA δ h0 hmono 0 v = 0 := by
  have h1 := p1ncoForm_isFormRep N hA δ h0 hmono hc hr
  rw [p1ncvForm_hol h] at h1
  exact IsFormRep.unique (A := p1NAtlas A hA) h1
    (isFormRep_zero (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono))

/-- The constant field `a ∂_z` in the chart `σ` takes every value at `e₁`. -/
lemma p1ncvPoly_pt1 (w : E2) :
    p1ncPoly (DsigS 1 (by norm_num) (pt 1) w) 0 0 (pt 1) = w := by
  have hne : (pt 1 : S2) ≠ pt 2 := fun h' => absurd (pt_injective h') (by decide)
  have hsrc : (pt 1 : S2) ∈ sig.source := (mem_sig_source_iff _).2 hne
  rw [p1ncPoly_of_ne _ _ _ hne]
  have h := DtauS_DsigS 1 (by norm_num) (sig (pt 1)) w
  rw [sig.left_inv hsrc] at h
  simpa using h

/-- **A field of `H^{3,δ₀}_c(u₀*TS²)` in the kernel of `p1nclOp` with a prescribed value at
`σ`**, for `δ₀ < 2π`: the field along `u₀` of `a ∂_z`. -/
theorem p1ncvField_exists (hδ0 : δ 0 < 2 * Real.pi) (w : E2) :
    ∃ k ∈ p1NFu hA δ h0 hmono, ∃ η : Section E2 twoSpheres, IsContSection p1NFold η ∧
      IsMatchingSection twoSpheres η ∧
      IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η k ∧
      η (Sum.inl (pt 1)) = w ∧ p1nclOp N hA δ h0 hmono 0 k = 0 := by
  obtain ⟨χ, hχs, hχ⟩ := p1nd_exists_cut hA
  have hsm := p1ncPoly_sm (DsigS 1 (by norm_num) (pt 1) w) 0 0
  have hr := p1ncBlk_isRep hA hχs hχ δ h0 hmono hsm hδ0
  have hc := p1ncExt_cont hsm
  refine ⟨_, (mem_p1NFu_iff hA δ h0 hmono).2 ⟨_, hc, p1ncExt_matching _, hr⟩, _, hc,
    p1ncExt_matching _, hr, p1ncvPoly_pt1 w, ?_⟩
  exact p1ncvOp_hol N hA δ h0 hmono hc hr (p1ncPoly_hol _ _ _)

end Op

/-! ## 2. The condition at `σ` -/

section Onto

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (N : P1NCLData A)
  (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : P1NDense hA δ h0 hmono) (hG : GlueCharts A) (hδ : ∀ m, δ m < 2 * Real.pi)
  (hδ0 : 0 < δ 0)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "FU" => p1ncgFib hA δ h0 hmono hG hδ hδ0
local notation "FB" => fibreBlocks (p1NAtlas A hA) δ h0 hmono
local notation "DU" => p1ncoD N hA δ h0 hmono hD hG hδ hδ0

/-- **Ontoness without the condition at `σ`**: every element `y` of level `0` of the fibre
`F_{u₀}` (an anti-linear form of class `(2, δ₀)` along `u₀`) is `p1nclOp v` for the blocks `v`
of a continuous section of class `(3, δ₀)` along `u₀` with matching values at the node. -/
def P1NCVFree : Prop :=
  ∀ y : FU 0, ∃ v ∈ p1NFu hA δ h0 hmono, p1nclOp N hA δ h0 hmono 0 v = (y.1 : FB 0)

/-- **The condition at `σ` is absorbed by the holomorphic fields**: `D'` is onto on level `0`
if and only if the operator on `H^{3,δ₀}_c(u₀*TS²)` reaches every element of `F_{u₀}`. -/
theorem p1ncv_onto_iff_free :
    Surjective (DU 0) ↔ P1NCVFree N hA δ h0 hmono hG hδ hδ0 := by
  constructor
  · intro hs y
    obtain ⟨x, hx⟩ := hs y
    refine ⟨x.1, p1NEu_le hA δ h0 hmono x.2, ?_⟩
    rw [← p1ncoD_coe N hA δ h0 hmono hD hG hδ hδ0 0 x, hx]
  · intro hF y
    obtain ⟨v, hv, hvy⟩ := hF y
    obtain ⟨η, hc, hm, hr⟩ := (mem_p1NFu_iff hA δ h0 hmono).1 hv
    obtain ⟨k, -, η', hc', hm', hr', hσ, hk⟩ :=
      p1ncvField_exists N hA δ h0 hmono (hδ 0) (η (Sum.inl (pt 1)))
    have hmem : v + (-1 : ℝ) • k ∈ p1NEu hA δ h0 hmono := by
      refine (mem_p1NEu_iff hA δ h0 hmono).2 ⟨η + (-1 : ℝ) • η', hc.add (hc'.smul _),
        fun a b hab => ?_, ?_, ?_⟩
      · change (η a : E2) + (-1 : ℝ) • η' a = η b + (-1 : ℝ) • η' b
        rw [hm a b hab, hm' a b hab]
      · exact hr.add (hr'.smul (-1))
      · change η (Sum.inl (pt 1)) + (-1 : ℝ) • η' (Sum.inl (pt 1)) = 0
        rw [hσ]; simp
    refine ⟨⟨v + (-1 : ℝ) • k, hmem⟩, Subtype.ext ?_⟩
    change p1nclOp N hA δ h0 hmono 0 (v + (-1 : ℝ) • k) = y.1
    rw [map_add, map_smul, hvy, hk, smul_zero]
    exact add_zero (y.1 : FB 0)

/-- **All levels and the index from `P1NCVFree`**: under `P1NCRRemainders`, `P1NCVFree` gives
ontoness of `D'` on every level, and `D'` is sc-Fredholm of index `4`. -/
theorem p1ncv_onto_of_free (G : GlueDataN A) (hs0 : ∀ j, 1 ≤ A.s0 j)
    (hR : P1NCRRemainders N hA δ h0 hmono hD G hG hδ hδ0 hs0)
    (hF : P1NCVFree N hA δ h0 hmono hG hδ hδ0) :
    (∀ m, Surjective (DU m)) ∧ IsScFredholm (DU) ∧ scIndex (DU) = 4 := by
  have h0' := (p1ncv_onto_iff_free N hA δ h0 hmono hD hG hδ hδ0).2 hF
  obtain ⟨e, hi⟩ := p1ncr_onto_iff N hA δ h0 hmono hD G hG hδ hδ0 hs0 hR
  exact ⟨e.2 h0', hi h0'⟩

end Onto

end GWMemoir
