import GWMemoir.P1CSmInv6

/-!
# The inverse of the corner chart map into the smooth chart: the glued map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.55 and
Lemma 3.17 (pp. 56, 72–74), for the inverse of the chart map `τ_C : C → Ψ_sm` of
`GWMemoir.P1CSmTo1`.

For the section `η = p1ciSec a₁ a₂ T` of `GWMemoir.P1CSmInv6`, with `ζ₁`, `ζ₂` gluing to the neck
fields (the conclusions of the neck families), the glued map of type `11` of `exp_{u_c}(η)` is
`T ∘ S_{a₁}` (**`p1ci_gl`**):

* where `‖χ(y)‖ ≥ 1` (and at `-e₂`) it is the map of type `10`, `⊕_{a₁}(u_A, u_B) ∘ S_{a₁}`;
  there `u_B` is read at points of height `≥ 0`, where `η_B = ζ₁ ∘ inr`, and the gluing identity
  of the first node (`p1ne_gl`) applies;
* where `‖χ(y)‖ ≤ 1` it is `φ⁻¹(nodeSec_G a₂ (η_B ∘ r, η_C))`; there `η_B ∘ r` and `ζ₂ ∘ inl`
  agree (`p1ci_band`: on the band where both nodes contribute, `ζ₁(r y) = φ(T(S_{a₁} y)) =
  ζ₂(y)`), and `nodeSec_G a₂ ζ₂ = Z₂`, `Z₂(y) = φ(T(S_{a₁} y))` there.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. Auxiliary facts -/

section Aux

lemma p1ci_norm_c_half {a : ℂ} (ha : a ∈ t4kΛ) :
    ‖nodeSa_c a‖ ≤ Real.exp (-2 * Real.pi * (glLength a / 2 + 2)) := by
  rw [nodeSa_norm_c]
  have := two_le_glLength ha.1 ha.2
  exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])

lemma p1ci_norm_c_le {a : ℂ} (ha : a ∈ t4kΛ) : ‖nodeSa_c a‖ ≤ Real.exp (-2 * Real.pi) := by
  rw [nodeSa_norm_c]
  have := two_le_glLength ha.1 ha.2
  exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])

lemma p1ci_exp_le_one {a : ℂ} (ha : a ∈ t4kΛ) : Real.exp (-Real.pi * glLength a) ≤ 1 := by
  have := two_le_glLength ha.1 ha.2
  exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])

lemma p1ci_ht_nonneg_symm {w : ℂ} (h : ‖w‖ ≤ 1) : 0 ≤ p1nsHt (nodeU_chart.symm w) := by
  rw [p1nsHt_symm]
  apply div_nonneg <;> nlinarith [norm_nonneg w]

/-- `χ(S_a y) = c(a) χ(y)`. -/
lemma p1ci_chi_S {a : ℂ} (ha : a ∈ t4kΛ) {y : S2} (hy : y ≠ -pt 2) :
    p1tsS a y = nodeU_chart.symm (nodeSa_c a * nodeU_chart y) := by
  conv_lhs => rw [← nodeSa_chi_symm_chi hy]
  exact p1tsS_chi ha _

/-- On `‖χ‖ ≤ 1`, `S_a` lands at height `≥ 9/10`. -/
lemma p1ci_ht_S {a : ℂ} (ha : a ∈ t4kΛ) {y : S2} (hy : y ≠ -pt 2) (h1 : ‖nodeU_chart y‖ ≤ 1) :
    9 / 10 ≤ p1nsHt (p1tsS a y) := by
  rw [p1ci_chi_S ha hy]
  refine p1ns_ht_neck ?_
  rw [norm_mul]
  calc ‖nodeSa_c a‖ * ‖nodeU_chart y‖ ≤ ‖nodeSa_c a‖ * 1 :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ ≤ Real.exp (-2 * Real.pi) := by rw [mul_one]; exact p1ci_norm_c_le ha

/-- **`Θ_a ∘ S_a = r`** off `±e₂`. -/
lemma p1ci_theta_S {a : ℂ} (ha : a ∈ t4kΛ) {y : S2} (hy : y ≠ -pt 2)
    (h0 : nodeU_chart y ≠ 0) : p1cgTheta a (p1tsS a y) = gwIso_R y := by
  have hc := nodeSa_c_ne_zero a
  rw [p1ci_chi_S ha hy, p1cgTheta_chi a (mul_ne_zero hc h0), div_mul_cancel_left₀ hc,
    ← p1cg_R_chi h0, nodeSa_chi_symm_chi hy]

/-- `χ(r y) = 1/χ(y)` off `±e₂`. -/
lemma p1ci_chi_R {y : S2} (hy : y ≠ -pt 2) (h0 : nodeU_chart y ≠ 0) :
    nodeU_chart (gwIso_R y) = (nodeU_chart y)⁻¹ := by
  conv_lhs => rw [← nodeSa_chi_symm_chi hy, p1cg_R_chi h0]
  exact nodeSa_chi_chi_symm _

/-- **Glued maps agreeing at the two points read.** -/
lemma p1ci_gl_congr {β : ℝ → ℝ} (a : ℂ) {W W' : twoSpheres.S → S2} {y : S2}
    (h1 : W (Sum.inl y) = W' (Sum.inl y))
    (h2 : y ≠ -pt 2 → W (Sum.inr (p1cgTheta a y)) = W' (Sum.inr (p1cgTheta a y))) :
    p1NGl β a W y = p1NGl β a W' y := by
  unfold p1NGl
  split_ifs with h
  · exact h1
  · have hy : y ≠ -pt 2 := fun e => h (Or.inl e)
    rw [p1cg_G_eq β a _ hy, p1cg_G_eq β a _ hy]
    simp only [h1, h2 hy]

/-- **Glued sections agreeing at the two points read.** -/
lemma p1ci_G_congr {β : ℝ → ℝ} (a : ℂ) {f g : twoSpheres.S → E2} {y : S2} (hy : y ≠ -pt 2)
    (h1 : f (Sum.inl y) = g (Sum.inl y))
    (h2 : f (Sum.inr (p1cgTheta a y)) = g (Sum.inr (p1cgTheta a y))) :
    nodeSec_G β a f y = nodeSec_G β a g y := by
  rw [p1cg_G_eq β a f hy, p1cg_G_eq β a g hy, h1, h2]

end Aux

/-! ## 2. The band and the glued map -/

section Gl

variable {a₁ a₂ : ℂ} {T : S2 → S2}

/-- **The field of the second neck on `‖χ‖ ≤ 1`, away from `e₂`'s side cut-offs**:
`Z₂(y) = φ(T(S_{a₁} y))` at height `≥ -1/2` with `‖χ(y)‖ ≤ 1`. -/
lemma p1ci_Z2_eq (ha₁ : a₁ ∈ t4kΛ) {y : S2} (hy : y ≠ -pt 2) (h1 : ‖nodeU_chart y‖ ≤ 1) :
    p1ciZ2f a₁ T y = extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (T (p1tsS a₁ y)) := by
  have hS := p1ci_ht_S ha₁ hy h1
  have hh : 0 ≤ p1nsHt y := by
    rw [← nodeSa_chi_symm_chi hy]; exact p1ci_ht_nonneg_symm h1
  have hθ : p1neTh' (p1tsS a₁ y) = 1 := p1nsCut_eq_one (by norm_num) (by linarith)
  rw [p1ciZ2f, p1cvWT, Diffeomorph.symm_apply_apply, p1csTh1_one (by linarith), hθ, one_mul,
    one_smul]

/-- **The band identity**: off `±e₂` with `‖χ(y)‖ ≤ 1` and `‖χ(y)‖ ≥ e^{-πR₂}`,
`ζ₁(inr (r y)) = ζ₂(inl y)`. -/
lemma p1ci_band (ha₁ : a₁ ∈ t4kΛ) {y : S2} (hy : y ≠ -pt 2) (h0 : nodeU_chart y ≠ 0)
    (h1 : ‖nodeU_chart y‖ ≤ 1) (h2 : Real.exp (-Real.pi * glLength a₂) ≤ ‖nodeU_chart y‖) :
    p1ciZ1 a₁ T (Sum.inr (gwIso_R y)) = p1ciZ2 a₁ a₂ T (Sum.inl y) := by
  have hc := nodeSa_c_ne_zero a₁
  have hR0 : gwIso_R y ≠ -pt 2 := by
    intro h
    have : gwIso_R (gwIso_R y) = gwIso_R (-pt 2) := by rw [h]
    rw [gwIso_R_R, gwIso_R_neg_pt2] at this
    exact h0 ((nodeSa_chi_eq_zero_iff hy).2 this)
  have hχR := p1ci_chi_R hy h0
  have hR1 : nodeU_chart (gwIso_R y) ≠ 0 := by rw [hχR]; exact inv_ne_zero h0
  have hq : nodeSa_c a₁ / nodeU_chart (gwIso_R y) = nodeSa_c a₁ * nodeU_chart y := by
    rw [hχR, div_inv_eq_mul]
  have hsm : ‖nodeSa_c a₁ * nodeU_chart y‖ ≤ ‖nodeSa_c a₁‖ := by
    rw [norm_mul]
    calc ‖nodeSa_c a₁‖ * ‖nodeU_chart y‖ ≤ ‖nodeSa_c a₁‖ * 1 :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = _ := mul_one _
  have hb0 : nodeSec_b stdCutoff (glLength a₁) (nodeSa_c a₁ * nodeU_chart y) = 0 :=
    nodeSec_b_eq_zero isCutoff_stdCutoff (hsm.trans (p1ci_norm_c_half ha₁))
  have hS : p1tsS a₁ y = nodeU_chart.symm (nodeSa_c a₁ * nodeU_chart y) := p1ci_chi_S ha₁ hy
  have hSn : p1tsS a₁ y ≠ -pt 2 := by rw [hS]; exact nodeSa_chi_symm_ne _
  -- the left side
  have eL : p1ciZ1 a₁ T (Sum.inr (gwIso_R y)) =
      extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (T (p1tsS a₁ y)) := by
    change t4mG2 stdCutoff a₁ (p1neZtT a₁ T) (gwIso_R y) = _
    have hθ : p1neTh' (p1tsS a₁ y) = 1 :=
      p1nsCut_eq_one (by norm_num) (by linarith [p1ci_ht_S ha₁ hy h1])
    rw [t4mG2, if_neg hR0, if_neg hR1, hq, hb0, t4m_F4_zero, one_smul, add_sub_cancel, ← hS,
      p1neZtT, hθ, one_smul]
    have hχS : nodeU_chart (p1tsS a₁ y) = nodeSa_c a₁ * nodeU_chart y := by
      rw [hS, nodeSa_chi_chi_symm]
    rw [hχS, hb0, zero_smul, sub_zero]
  -- the right side
  have hb1 : nodeSec_b stdCutoff (glLength a₂) (nodeU_chart y) = 1 :=
    nodeSec_b_eq_one isCutoff_stdCutoff h0 h2
  have eR : p1ciZ2 a₁ a₂ T (Sum.inl y) = p1ciZ2f a₁ T y := by
    change t4mG1 stdCutoff a₂ (p1ciZ2f a₁ T) y = _
    rw [t4mG1, if_neg hy, hb1, t4m_F3_one, one_smul, add_sub_cancel]
  rw [eL, eR, p1ci_Z2_eq ha₁ hy h1]

/-- **The glued map of type `11`**: for `0 < |a₁|, |a₂| < 1/2`, `1 + ⟪c(y), T(y)⟫ ≠ 0` and
`ζ₁`, `ζ₂` gluing to the two neck fields, the glued map of `exp_{u_c}(p1ciSec a₁ a₂ T)` is
`T ∘ S_{a₁}`. -/
theorem p1ci_gl (ha₁ : a₁ ∈ t4kΛ) (ha₂ : a₂ ∈ t4kΛ) (hmar : ∀ y, T y ∈ p1NLocImg y)
    (hg₁ : nodeSec_G stdCutoff a₁ (p1ciZ1 a₁ T) = p1neZtT a₁ T)
    (hg₂ : nodeSec_G stdCutoff a₂ (p1ciZ2 a₁ a₂ T) = p1ciZ2f a₁ T) (y : S2) :
    p1cgGl11 (ntExp ntCentre3 p1NLoc (p1ciSec a₁ a₂ T)) stdCutoff a₁ a₂ y = T (p1tsS a₁ y) := by
  set η := p1ciSec a₁ a₂ T with hη
  by_cases hcase : y = -pt 2 ∨ 1 ≤ ‖nodeU_chart y‖
  · have hfar : y = -pt 2 ∨ Real.exp (-Real.pi * glLength a₂) ≤ ‖nodeU_chart y‖ :=
      hcase.imp_right fun h => (p1ci_exp_le_one ha₂).trans h
    rw [p1cg11_eq_10 _ isCutoff_stdCutoff hfar, p1cgGl10_inl, p1cgSc_eq_S ha₁]
    refine (p1ci_gl_congr a₁ (W' := p1NPre p1NLoc (p1neSec T (p1ciZ1 a₁ T))) ?_ ?_).trans
      (p1ne_gl ha₁ hmar hg₁ _)
    · change p1NLoc.ex ⟨ntCentre3.fold (NTSph.comp chain3.k 0 (p1tsS a₁ y)),
        η (NTSph.comp chain3.k 0 (p1tsS a₁ y))⟩ =
          p1NLoc.ex ⟨p1tsS a₁ y, p1neSec T (p1ciZ1 a₁ T) (Sum.inl (p1tsS a₁ y))⟩
      rw [hη, p1ciSec_A, p1cs_fold_A]
    · intro hSy
      have hy : y ≠ -pt 2 := fun h => hSy (by rw [h, ← p1cgSc_eq_S ha₁, p1cgSc_neg])
      have h1 : 1 ≤ ‖nodeU_chart y‖ := hcase.resolve_left hy
      have h0 : nodeU_chart y ≠ 0 := fun h => by rw [h, norm_zero] at h1; norm_num at h1
      have hRy : gwIso_R y = nodeU_chart.symm (nodeU_chart y)⁻¹ := by
        conv_lhs => rw [← nodeSa_chi_symm_chi hy]
        exact p1cg_R_chi h0
      have hht : 0 ≤ p1nsHt (gwIso_R y) := by
        rw [hRy]
        exact p1ci_ht_nonneg_symm (by rw [norm_inv]; exact inv_le_one_of_one_le₀ h1)
      rw [p1ci_theta_S ha₁ hy h0]
      change p1NLoc.ex ⟨ntCentre3.fold (NTSph.comp chain3.k 1 (gwIso_R y)),
        η (NTSph.comp chain3.k 1 (gwIso_R y))⟩ =
          p1NLoc.ex ⟨pt 2, p1neSec T (p1ciZ1 a₁ T) (Sum.inr (gwIso_R y))⟩
      rw [p1cec_fold_ghost (v := 1) (by decide), hη, p1ciSec_B, p1nsChit_one hht, one_smul,
        sub_self, zero_smul, add_zero, p1neSec_inr]
  · push Not at hcase
    obtain ⟨hy, h1⟩ := hcase
    rw [p1cg11_neck2 (L := p1NLoc) (hR := p1cgRead_loc η) isCutoff_stdCutoff ha₁.1 ha₁.2 a₂
      hy h1.le]
    have e1 : p1cgZeta2 η (Sum.inl y) = p1ciZ2 a₁ a₂ T (Sum.inl y) := by
      change η (NTSph.comp chain3.k 1 (rotS ntFlip y)) = _
      rw [← p1cs_R_eq_rot, hη, p1ciSec_B, gwIso_R_R]
      by_cases hb : ‖nodeU_chart y‖ ≤ Real.exp (-2 * Real.pi)
      · have hh : 9 / 10 ≤ p1nsHt y := by
          rw [← nodeSa_chi_symm_chi hy]; exact p1ns_ht_neck hb
        rw [p1nsChit_zero (by rw [p1nsHt_R]; linarith), zero_smul, zero_add, sub_zero,
          one_smul]
      · push Not at hb
        have h0 : nodeU_chart y ≠ 0 := fun h => by
          rw [h, norm_zero] at hb; exact absurd hb (not_lt.2 (Real.exp_pos _).le)
        have h2 : Real.exp (-Real.pi * glLength a₂) ≤ ‖nodeU_chart y‖ := by
          refine le_trans (Real.exp_le_exp.2 ?_) hb.le
          have := two_le_glLength ha₂.1 ha₂.2
          nlinarith [Real.pi_pos]
        rw [p1ci_band ha₁ hy h0 h1.le h2, ← add_smul, add_sub_cancel, one_smul]
    have e2 : p1cgZeta2 η (Sum.inr (p1cgTheta a₂ y)) =
        p1ciZ2 a₁ a₂ T (Sum.inr (p1cgTheta a₂ y)) := by
      change η (NTSph.comp chain3.k 2 _) = _
      rw [hη, p1ciSec_C]
    rw [p1ci_G_congr a₂ hy e1 e2, hg₂, p1ci_Z2_eq ha₁ hy h1.le]
    have hT := p1ne_T_ne (hmar (p1tsS a₁ y)) (by linarith [p1ci_ht_S ha₁ hy h1.le])
    exact (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).left_inv (p1ng_mem_source hT)

end Gl

end GWMemoir
