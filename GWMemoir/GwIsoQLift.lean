import GWMemoir.GwIsoQIn
import GWMemoir.GwIsoQShear

/-!
# The glued lift on the band as a sum of three translates

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the gluing and the
splicing isomorphism, pp. 43–47) and Theorem 3.13 (pp. 69–70), at the self-node of `sphereNode`,
for the locally uniform bound behind Theorem 3.13 (`GwIsoMixU_PreBound`).

Let `0 < |a₀| < 1/2` and `b ∈ W`.  Write `L₀ = R(a₀) + 2`, `L = R(b) + 2`, `λ̃_b = L + iθ(b)`,
`ξ = C_b ζ` (`gwIsoMixA_xi`) and `Ĥ_η(ζ) = η(χ⁻¹(e^{-2πζ}))` (`gwIsoQ_Hhat`).  The lift to `ℂ`
of `⊕_b η ∘ φ_b⁻¹ : S_{a₀} → E` is, on the strip `-L₀ ≤ Re ζ < L₀`,

  `Σ_{n ∈ {-1, 0, 1}} γ_L(Re ξ + nL) · Ĥ_η(ξ + nλ̃_b)`,

with the telescoping partition `γ_L(x) = β(x - L/2) - β(x + L/2)` (`gwIsoQ_gam`).

On `0 ≤ Re ζ < L₀` this is the explicit form of the glued map (`gwIsoG_lift_eq`), with the
`σ`-reading turned into the `χ`-reading by `σ⁻¹(w) = χ⁻¹(1/w)` and `λ_b` replaced by `λ̃_b`
(they differ by an integer multiple of `i`, and `Ĥ` is `i`-periodic).  On `-L₀ ≤ Re ζ < 0` it
follows from the `λ₀`-periodicity of the lift, since `C_b λ₀ = λ̃_b + mi` for an integer `m`.

* `gwIsoQ_liftSum`: the three-term sum.
* `gwIsoQ_liftSum_pos`, `gwIsoQ_liftSum_neg`: the sum on `[0, 3L/2 - 1]` and on
  `[1 - 3L/2, L/2 - 1]`.
* `gwIsoQ_lift_Gl`: the lift of `⊕_b η` on `-1 < Re ξ < L` in terms of `Ĥ`.
* `gwIsoQ_xi_add_lam`: `C_b(ζ + λ₀) = C_b ζ + λ̃_b + mi`.
* **`gwIsoQ_lift_strip`**, **`gwIsoQ_lift_band`**: the formula on `-L₀ ≤ Re ζ < L₀`, and on the
  band `|Re ζ| ≤ R(a₀)/2 + 3`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The three-term sum -/

section Sum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The three-term sum** `Σ_{n ∈ {-1, 0, 1}} γ_L(Re ξ + nL) · Ĥ_η(ξ + nλ)`. -/
def gwIsoQ_liftSum (β : ℝ → ℝ) (L : ℝ) (lam : ℂ) (η : S2 → E) (ξ : ℂ) : E :=
  ∑ n ∈ ({-1, 0, 1} : Finset ℤ), gwIsoQ_gam β L (ξ.re + n * L) • gwIsoQ_Hhat η (ξ + n * lam)

lemma gwIsoQ_liftSum_eq (β : ℝ → ℝ) (L : ℝ) (lam : ℂ) (η : S2 → E) (ξ : ℂ) :
    gwIsoQ_liftSum β L lam η ξ =
      gwIsoQ_gam β L (ξ.re - L) • gwIsoQ_Hhat η (ξ - lam) +
        gwIsoQ_gam β L ξ.re • gwIsoQ_Hhat η ξ +
          gwIsoQ_gam β L (ξ.re + L) • gwIsoQ_Hhat η (ξ + lam) := by
  rw [gwIsoQ_liftSum, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, neg_mul, one_mul, zero_mul, add_zero,
    ← sub_eq_add_neg]
  abel

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

include hβ in
/-- **On `0 ≤ Re ξ ≤ 3L/2 - 1`** the sum is `β(x - L/2) Ĥ(ξ) + (1 - β(x - L/2)) Ĥ(ξ - λ)`. -/
lemma gwIsoQ_liftSum_pos {L : ℝ} (hL : 2 ≤ L) (lam : ℂ) (η : S2 → E) {ξ : ℂ}
    (h0 : 0 ≤ ξ.re) (h1 : ξ.re ≤ 3 * L / 2 - 1) :
    gwIsoQ_liftSum β L lam η ξ =
      β (ξ.re - L / 2) • gwIsoQ_Hhat η ξ + (1 - β (ξ.re - L / 2)) • gwIsoQ_Hhat η (ξ - lam) := by
  rw [gwIsoQ_liftSum_eq]
  simp only [gwIsoQ_gam_eq]
  have e1 : β (ξ.re - L - L / 2) = 1 := hβ.one_of_le _ (by linarith)
  have e2 : β (ξ.re + L / 2) = 0 := hβ.zero_of_ge (by linarith)
  have e3 : β (ξ.re + L - L / 2) = 0 := hβ.zero_of_ge (by linarith)
  have e4 : β (ξ.re + L + L / 2) = 0 := hβ.zero_of_ge (by linarith)
  rw [show ξ.re - L + L / 2 = ξ.re - L / 2 by ring, e1, e2, e3, e4]
  simp only [sub_zero, sub_self, zero_smul, add_zero]
  abel

include hβ in
/-- **On `1 - 3L/2 ≤ Re ξ ≤ L/2 - 1`** the sum is
`β(x + L/2) Ĥ(ξ + λ) + (1 - β(x + L/2)) Ĥ(ξ)`. -/
lemma gwIsoQ_liftSum_neg {L : ℝ} (lam : ℂ) (η : S2 → E) {ξ : ℂ}
    (h0 : 1 - 3 * L / 2 ≤ ξ.re) (h1 : ξ.re ≤ L / 2 - 1) :
    gwIsoQ_liftSum β L lam η ξ =
      β (ξ.re + L / 2) • gwIsoQ_Hhat η (ξ + lam) + (1 - β (ξ.re + L / 2)) • gwIsoQ_Hhat η ξ := by
  rw [gwIsoQ_liftSum_eq]
  simp only [gwIsoQ_gam_eq]
  have e1 : β (ξ.re - L - L / 2) = 1 := hβ.one_of_le _ (by linarith)
  have e2 : β (ξ.re - L + L / 2) = 1 := hβ.one_of_le _ (by linarith)
  have e3 : β (ξ.re - L / 2) = 1 := hβ.one_of_le _ (by linarith)
  have e4 : β (ξ.re + L + L / 2) = 0 := hβ.zero_of_ge (by linarith)
  rw [show ξ.re + L - L / 2 = ξ.re + L / 2 by ring, e1, e2, e3, e4]
  simp only [sub_zero, sub_self, zero_smul, zero_add]
  abel

end Sum

/-! ## 2. The lift of `⊕_b η` in terms of `Ĥ` -/

section Gl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ} (ha0 : a₀ ≠ 0)

/-- `η(σ⁻¹(e^{-2π(λ - ξ)})) = Ĥ_η(ξ - λ)`. -/
lemma gwIsoQ_sig_Hhat (η : S2 → E) (lam ξ : ℂ) :
    η (sig.symm (Complex.exp (-2 * Real.pi * (lam - ξ)))) = gwIsoQ_Hhat η (ξ - lam) := by
  rw [gwIsoG_sig_symm_eq (Complex.exp_ne_zero _), ← Complex.exp_neg, gwIsoQ_Hhat]
  congr 3
  ring

/-- `Ĥ` is invariant under adding `mi` and an arbitrary further shift. -/
lemma gwIsoQ_Hhat_add_intI' (η : S2 → E) (ζ : ℂ) (m : ℤ) {ζ' : ℂ}
    (h : ζ' = ζ + m * Complex.I) : gwIsoQ_Hhat η ζ' = gwIsoQ_Hhat η ζ := by
  rw [h, gwIsoQ_Hhat_add_intI]

include hβ ha0 in
/-- **The lift of `⊕_b η` on `-1 < Re ξ < L`**:
`β(Re ξ - L/2) Ĥ(ξ) + (1 - β(Re ξ - L/2)) Ĥ(ξ - λ̃_b)`, `L = R(b) + 2`. -/
lemma gwIsoQ_lift_Gl {b : ℂ} (hb0 : b ≠ 0) (hb : ‖b‖ < 1 / 2) (η : S2 → E) {ξ : ℂ}
    (h1 : -1 < ξ.re) (h2 : ξ.re < glLength b + 2) :
    gwIsoG_lift β hb0 hb η ξ =
      β (ξ.re - (glLength b + 2) / 2) • gwIsoQ_Hhat η ξ +
        (1 - β (ξ.re - (glLength b + 2) / 2)) • gwIsoQ_Hhat η (ξ - gwIsoMixA_lam a₀ b) := by
  rw [gwIsoG_lift_eq hβ hb0 hb h1 (by rw [gwIsoT_P_L hb0 hb]; exact h2), gwIsoG_Gl,
    gwIsoQ_sig_Hhat η, show ξ.re - 1 - glLength b / 2 = ξ.re - (glLength b + 2) / 2 by ring]
  obtain ⟨m, hm⟩ := gwIsoMixA_lam_int ha0 hb0 hb
  rw [gwIsoQ_Hhat_add_intI' η (ξ - gwIsoMixA_lam a₀ b) (-m) (by rw [hm]; push_cast; ring)]
  rfl

end Gl

/-! ## 3. The lift of `⊕_b η ∘ φ_b⁻¹` on the strip -/

section Strip

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ} (ha0 : a₀ ≠ 0) (ha : ‖a₀‖ < 1 / 2)

include ha0 ha in
/-- `Re C_b ζ = Re ζ · L / L₀`. -/
lemma gwIsoQ_xi_re {b : ℂ} (hW : b ∈ gwIsoPa_W a₀) (ζ : ℂ) :
    (gwIsoMixA_xi a₀ b ζ).re = ζ.re * (glLength b + 2) / (glLength a₀ + 2) := by
  have hLQ : (gwIsoO_P a₀ (gwIsoPa_shape a₀ b)).L = glLength b + 2 := by
    rw [gwIsoO_P_L ha0 ha hW.2.2, gwIsoPa_shape_re]; ring
  rw [gwIsoMixA_xi, gwIsoO_C_re, hLQ, gwIsoT_P_L ha0 ha]

include ha0 ha in
/-- **`C_b(ζ + λ₀) = C_b ζ + λ̃_b + mi`** for an integer `m` independent of `ζ`. -/
lemma gwIsoQ_xi_add_lam {b : ℂ} (hW : b ∈ gwIsoPa_W a₀) :
    ∃ m : ℤ, ∀ ζ : ℂ, gwIsoMixA_xi a₀ b (ζ + gwIsoG_lam a₀) =
      gwIsoMixA_xi a₀ b ζ + gwIsoMixA_lam a₀ b + (m : ℂ) * Complex.I := by
  obtain ⟨m, hm⟩ := gwIsoMixA_lam_int ha0 ha0 ha
  have hmi : (gwIsoT_P a₀).ϑ = gwIsoPa_theta a₀ a₀ + m := by
    have := congrArg Complex.im hm
    simpa [gwIsoG_lam, gwIsoMixA_lam] using this
  have hL0 : (gwIsoT_P a₀).L = glLength a₀ + 2 := gwIsoT_P_L ha0 ha
  have hR0 := four_lt_glLength ha0 ha
  have hLQ : (gwIsoO_P a₀ (gwIsoPa_shape a₀ b)).L = glLength b + 2 := by
    rw [gwIsoO_P_L ha0 ha hW.2.2, gwIsoPa_shape_re]; ring
  have hϑ : (gwIsoO_P a₀ (gwIsoPa_shape a₀ b)).ϑ - (gwIsoT_P a₀).ϑ =
      gwIsoPa_theta a₀ b - gwIsoPa_theta a₀ a₀ := by
    change (gwIsoT_P a₀).ϑ + (gwIsoPa_shape a₀ b).im - (gwIsoT_P a₀).ϑ = _
    rw [gwIsoPa_shape_im]; ring
  refine ⟨m, fun ζ => Complex.ext ?_ ?_⟩
  · simp only [gwIsoMixA_xi, gwIsoO_C_re, Complex.add_re, hLQ, hL0, gwIsoMixA_lam,
      Complex.mul_re, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
      mul_zero, sub_zero, zero_mul, add_zero]
    have hlr : (gwIsoG_lam a₀).re = glLength a₀ + 2 := gwIsoG_lam_re ha0 ha
    rw [hlr]
    field_simp
  · simp only [gwIsoMixA_xi, gwIsoO_C_im, Complex.add_re, Complex.add_im, hL0, hϑ,
      gwIsoMixA_lam, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, add_zero]
    have hlr : (gwIsoG_lam a₀).re = glLength a₀ + 2 := gwIsoG_lam_re ha0 ha
    have hli : (gwIsoG_lam a₀).im = gwIsoPa_theta a₀ a₀ + m := hmi
    rw [hlr, hli]
    field_simp
    ring

include hβ ha0 ha in
/-- On `0 ≤ Re ζ < L₀` the lift of `⊕_b η ∘ φ_b⁻¹` is
`β(Re ξ - L/2) Ĥ(ξ) + (1 - β(Re ξ - L/2)) Ĥ(ξ - λ̃_b)`, `ξ = C_b ζ`. -/
lemma gwIsoQ_lift_pos {b : ℂ} (hW : b ∈ gwIsoPa_W a₀) (η : S2 → E) {ζ : ℂ}
    (h0 : 0 ≤ ζ.re) (h1 : ζ.re < glLength a₀ + 2) :
    gwIsoIS_W ha0 ha (gwIsoMix_pull (β := β) ha0 ha (gwIsoPa_W_ne hW) hW.2.1 η) ζ =
      β ((gwIsoMixA_xi a₀ b ζ).re - (glLength b + 2) / 2) •
          gwIsoQ_Hhat η (gwIsoMixA_xi a₀ b ζ) +
        (1 - β ((gwIsoMixA_xi a₀ b ζ).re - (glLength b + 2) / 2)) •
          gwIsoQ_Hhat η (gwIsoMixA_xi a₀ b ζ - gwIsoMixA_lam a₀ b) := by
  have hR0 := four_lt_glLength ha0 ha
  have hRb := four_lt_glLength (gwIsoPa_W_ne hW) hW.2.1
  have hre := gwIsoQ_xi_re ha0 ha hW ζ
  have hx0 : 0 ≤ (gwIsoMixA_xi a₀ b ζ).re := by rw [hre]; positivity
  have hx1 : (gwIsoMixA_xi a₀ b ζ).re < glLength b + 2 := by
    rw [hre, div_lt_iff₀ (by linarith)]
    nlinarith
  change gwIsoMix_pull (β := β) ha0 ha (gwIsoPa_W_ne hW) hW.2.1 η
    ((gwIsoT_e ha0 ha).symm (gwIsoT_pi (gwIsoT_P a₀) ζ)) = _
  rw [gwIsoMix_lift_pull ha0 ha (gwIsoPa_W_ne hW) hW.2.1 η ζ]
  exact gwIsoQ_lift_Gl hβ ha0 (gwIsoPa_W_ne hW) hW.2.1 η
    (lt_of_lt_of_le (by norm_num) hx0) hx1

include hβ ha0 ha in
/-- **The glued lift on the strip `-L₀ ≤ Re ζ < L₀`**: the lift of `⊕_b η ∘ φ_b⁻¹` at `ζ` is
`Σ_{n ∈ {-1, 0, 1}} γ_L(Re ξ + nL) Ĥ(ξ + nλ̃_b)`, `ξ = C_b ζ`, `L = R(b) + 2`. -/
theorem gwIsoQ_lift_strip {b : ℂ} (hW : b ∈ gwIsoPa_W a₀) (η : S2 → E) {ζ : ℂ}
    (h0 : -(glLength a₀ + 2) ≤ ζ.re) (h1 : ζ.re < glLength a₀ + 2) :
    gwIsoIS_W ha0 ha (gwIsoMix_pull (β := β) ha0 ha (gwIsoPa_W_ne hW) hW.2.1 η) ζ =
      gwIsoQ_liftSum β (glLength b + 2) (gwIsoMixA_lam a₀ b) η (gwIsoMixA_xi a₀ b ζ) := by
  have hR0 := four_lt_glLength ha0 ha
  have hRb := four_lt_glLength (gwIsoPa_W_ne hW) hW.2.1
  rcases le_or_gt 0 ζ.re with hz | hz
  · have hre := gwIsoQ_xi_re ha0 ha hW ζ
    have hx0 : 0 ≤ (gwIsoMixA_xi a₀ b ζ).re := by rw [hre]; positivity
    have hx1 : (gwIsoMixA_xi a₀ b ζ).re < glLength b + 2 := by
      rw [hre, div_lt_iff₀ (by linarith)]
      nlinarith
    rw [gwIsoQ_lift_pos hβ ha0 ha hW η hz h1,
      gwIsoQ_liftSum_pos hβ (by linarith) _ η hx0 (by linarith)]
  · set ζ' := ζ + gwIsoG_lam a₀ with hζ'
    have hlr : (gwIsoG_lam a₀).re = glLength a₀ + 2 := gwIsoG_lam_re ha0 ha
    have hz're : ζ'.re = ζ.re + (glLength a₀ + 2) := by rw [hζ', Complex.add_re, hlr]
    have hW' : gwIsoIS_W ha0 ha (gwIsoMix_pull (β := β) ha0 ha (gwIsoPa_W_ne hW) hW.2.1 η) ζ =
        gwIsoIS_W ha0 ha (gwIsoMix_pull (β := β) ha0 ha (gwIsoPa_W_ne hW) hW.2.1 η) ζ' := by
      rw [← gwIsoIS_W_sub_lam _ ζ', hζ', add_sub_cancel_right]
    rw [hW', gwIsoQ_lift_pos hβ ha0 ha hW η (by linarith) (by linarith)]
    obtain ⟨m, hm⟩ := gwIsoQ_xi_add_lam ha0 ha hW
    rw [hm ζ]
    set ξ := gwIsoMixA_xi a₀ b ζ
    set lb := gwIsoMixA_lam a₀ b
    have hlbre : lb.re = glLength b + 2 := rfl
    have hre' := gwIsoQ_xi_re ha0 ha hW ζ'
    rw [hm ζ, hz're] at hre'
    have hξre : (ξ + lb + (m : ℂ) * Complex.I).re = ξ.re + (glLength b + 2) := by
      simp [hlbre]
    rw [hξre] at hre'
    have hx' : 0 ≤ ξ.re + (glLength b + 2) := by
      rw [hre']; exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have hx'' : ξ.re + (glLength b + 2) < glLength b + 2 := by
      rw [hre', div_lt_iff₀ (by linarith)]
      nlinarith
    rw [hξre, gwIsoQ_Hhat_add_intI' η (ξ + lb) m rfl,
      gwIsoQ_Hhat_add_intI' η ξ m (ζ' := ξ + lb + (m : ℂ) * Complex.I - lb) (by ring),
      gwIsoQ_liftSum_neg hβ _ η (by linarith) (by linarith),
      show ξ.re + (glLength b + 2) - (glLength b + 2) / 2 = ξ.re + (glLength b + 2) / 2 by ring]

include hβ ha0 ha in
/-- **The glued lift on the band** `|Re ζ| ≤ R(a₀)/2 + 3`:
`(⊕_b η ∘ φ_b⁻¹)^~(ζ) = Σ_{n ∈ {-1, 0, 1}} γ_L(Re C_b ζ + nL) · Ĥ_η(C_b ζ + nλ̃_b)`,
`L = R(b) + 2`, `λ̃_b = L + iθ(b)`. -/
theorem gwIsoQ_lift_band {b : ℂ} (hW : b ∈ gwIsoPa_W a₀) (η : S2 → E) {ζ : ℂ}
    (hζ : |ζ.re| ≤ glLength a₀ / 2 + 3) :
    gwIsoIS_W ha0 ha (gwIsoMix_pull (β := β) ha0 ha (gwIsoPa_W_ne hW) hW.2.1 η) ζ =
      ∑ n ∈ ({-1, 0, 1} : Finset ℤ),
        gwIsoQ_gam β (glLength b + 2) ((gwIsoMixA_xi a₀ b ζ).re + n * (glLength b + 2)) •
          gwIsoQ_Hhat η (gwIsoMixA_xi a₀ b ζ + n * gwIsoMixA_lam a₀ b) := by
  have hR0 := four_lt_glLength ha0 ha
  have h := abs_le.1 hζ
  exact gwIsoQ_lift_strip hβ ha0 ha hW η (by linarith) (by linarith)

end Strip

end GWMemoir
