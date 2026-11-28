import GWMemoir.SobolevAlgebraComp

/-!
# Composition with smooth functions on `H^{k,δ}(ℝ × S¹)`, `k ≥ 3`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179: in the charts of the
nonlinear Cauchy–Riemann section (Lemmas 3.32–3.34, the smoothness statements of §4 and
Appendix 5), sections of class `(3+m, δ_m)` are composed with smooth functions.  For a smooth
`G : ℝ → ℝ` with `G 0 = 0` and `k ≥ 3`, `δ ≥ 0`:

* `compH G u ∈ H^{k,δ}` represents `G ∘ u` (`val_compH`); the weight is preserved because
  `G 0 = 0`.
* **`lipschitz_compH`**: on every ball, `‖G ∘ u - G ∘ v‖_{k,δ} ≤ C ‖u - v‖_{k,δ}`.
* **`bounded_compH`**: `G ∘ ·` is bounded on bounded sets, and **`continuous_compH`**: it is
  continuous.

The proof passes the estimate `comp_lip` of `GWMemoir.SobolevAlgebraComp` to limits of test
functions (`dense_test`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff
open Set Filter Topology MeasureTheory Finset
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.SobAlg

variable {δ : ℝ} {k : ℕ} (hk : 3 ≤ k) (hδ : 0 ≤ δ) {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G)
  (hG0 : G 0 = 0)

include hk hG hG0 in
/-- The Lipschitz estimate for test functions, in norms. -/
lemma norm_toH_comp_sub_le (R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ {φ ψ : ℝ × ℝ → ℝ} (hφ : IsTest φ)
    (hψ : IsTest ψ), ‖toH k hδ hφ‖ ≤ R → ‖toH k hδ hψ‖ ≤ R →
      ‖toH k hδ (isTest_comp hG hG0 hφ) - toH k hδ (isTest_comp hG hG0 hψ)‖ ≤
        C * ‖toH k hδ hφ - toH k hδ hψ‖ := by
  obtain ⟨C, hC0, hC⟩ := comp_lip k hδ hG hG0 (R ^ 2)
  have hmax : max k 3 = k := max_eq_left hk
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun {φ ψ} hφ hψ hRφ hRψ => ?_⟩
  have hR : 0 ≤ R := (norm_nonneg _).trans hRφ
  have h1 : Nsq (max k 3) δ φ ≤ R ^ 2 := by
    rw [hmax, ← norm_sq_toH k hδ hφ]; exact pow_le_pow_left₀ (norm_nonneg _) hRφ 2
  have h2 : Nsq (max k 3) δ ψ ≤ R ^ 2 := by
    rw [hmax, ← norm_sq_toH k hδ hψ]; exact pow_le_pow_left₀ (norm_nonneg _) hRψ 2
  have h3 := hC hφ hψ h1 h2
  rw [hmax, ← norm_sq_toH k hδ (isTest_sub (isTest_comp hG hG0 hφ) (isTest_comp hG hG0 hψ)),
    ← norm_sq_toH k hδ (isTest_sub hφ hψ),
    toH_sub_eq hδ (isTest_comp hG hG0 hφ) (isTest_comp hG hG0 hψ), toH_sub_eq hδ hφ hψ] at h3
  have e : C * ‖toH k hδ hφ - toH k hδ hψ‖ ^ 2 =
      (Real.sqrt C * ‖toH k hδ hφ - toH k hδ hψ‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC0]
  rw [e] at h3
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h3

include hk hG hG0 in
/-- For test functions `φₙ → u` in `H^{k,δ}`, the compositions `G ∘ φₙ` converge in `H^{k,δ}` to
an element representing `G ∘ u`. -/
theorem exists_lim_comp {φ : ℕ → ℝ × ℝ → ℝ} (hφ : ∀ n, IsTest (φ n)) {u : H k hδ}
    (h : Tendsto (fun n => toH k hδ (hφ n)) atTop (𝓝 u)) : ∃ w : H k hδ,
      Tendsto (fun n => toH k hδ (isTest_comp hG hG0 (hφ n))) atTop (𝓝 w) ∧
      (H.val w : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => G (H.val u x) := by
  obtain ⟨A, -, hA⟩ := exists_norm_bound h
  obtain ⟨C, hC0, hC⟩ := norm_toH_comp_sub_le hk hδ hG hG0 A
  have hP : CauchySeq (fun n => toH k hδ (isTest_comp hG hG0 (hφ n))) := by
    refine cauchySeq_of_dist_le (a := fun n => toH k hδ (hφ n))
      (b := fun n => toH k hδ (hφ n)) hC0 (fun n l => ?_) h.cauchySeq h.cauchySeq
    rw [dist_eq_norm, dist_eq_norm]
    have := hC (hφ n) (hφ l) (hA n) (hA l)
    nlinarith [mul_nonneg hC0 (norm_nonneg (toH k hδ (hφ n) - toH k hδ (hφ l)))]
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hP
  refine ⟨w, hw, ?_⟩
  obtain ⟨g, -, hgu, hdg, -⟩ := exists_unif_limit (a := 0) (b := 0) (by omega) hδ hφ h
  have hL := ae_eq_of_tendsto_Lp (((valCLM k hδ).continuous.tendsto w).comp hw)
    (F := fun n x => G (φ n x)) (fun n => val_toH_ae (k := k) hδ (isTest_comp hG hG0 (hφ n)))
    (ae_of_all _ fun x => (hG.continuous.tendsto _).comp (hgu.tendsto_at x))
  have hu' : (H.val u : ℝ × ℝ → ℝ) =ᵐ[cyl] g := (dv_idx0 (H.toSub u)).symm.trans hdg
  filter_upwards [hL, hu'] with x h1 h2
  rw [show H.val w x = (valCLM k hδ w : ℝ × ℝ → ℝ) x from rfl, h1, h2]

/-- **`G ∘ u`** for `u ∈ H^{k,δ}`, `k ≥ 3`, `G` smooth with `G 0 = 0`. -/
def compH (u : H k hδ) : H k hδ :=
  (exists_lim_comp hk hδ hG hG0 (exists_test_seq hδ u).choose_spec.choose
    (exists_test_seq hδ u).choose_spec.choose_spec).choose

lemma val_compH (u : H k hδ) :
    (H.val (compH hk hδ hG hG0 u) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => G (H.val u x) :=
  (exists_lim_comp hk hδ hG hG0 (exists_test_seq hδ u).choose_spec.choose
    (exists_test_seq hδ u).choose_spec.choose_spec).choose_spec.2

include hk hG hG0 in
lemma eq_compH {u w : H k hδ} (hw : (H.val w : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => G (H.val u x)) :
    w = compH hk hδ hG hG0 u :=
  valCLM_injective (Lp.ext (hw.trans (val_compH hk hδ hG hG0 u).symm))

include hk hG hG0 in
lemma tendsto_compH {φ : ℕ → ℝ × ℝ → ℝ} (hφ : ∀ n, IsTest (φ n)) {u : H k hδ}
    (h : Tendsto (fun n => toH k hδ (hφ n)) atTop (𝓝 u)) :
    Tendsto (fun n => toH k hδ (isTest_comp hG hG0 (hφ n))) atTop
      (𝓝 (compH hk hδ hG hG0 u)) := by
  obtain ⟨w, hw, hwu⟩ := exists_lim_comp hk hδ hG hG0 hφ h
  rwa [← eq_compH hk hδ hG hG0 hwu]

include hk hG hG0 in
/-- **Lipschitz on balls**: for every `R` there is `C` with
`‖G ∘ u - G ∘ v‖_{k,δ} ≤ C ‖u - v‖_{k,δ}` for `‖u‖, ‖v‖ ≤ R`. -/
theorem lipschitz_compH (R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ u v : H k hδ, ‖u‖ ≤ R → ‖v‖ ≤ R →
    ‖compH hk hδ hG hG0 u - compH hk hδ hG hG0 v‖ ≤ C * ‖u - v‖ := by
  obtain ⟨C, hC0, hC⟩ := norm_toH_comp_sub_le hk hδ hG hG0 (R + 1)
  refine ⟨C, hC0, fun u v hu hv => ?_⟩
  obtain ⟨φ, hφ, hφu⟩ := exists_test_seq hδ u
  obtain ⟨ψ, hψ, hψv⟩ := exists_test_seq hδ v
  have e1 : ∀ᶠ n in atTop, ‖toH k hδ (hφ n)‖ ≤ R + 1 :=
    hφu.norm.eventually (Iic_mem_nhds (by linarith))
  have e2 : ∀ᶠ n in atTop, ‖toH k hδ (hψ n)‖ ≤ R + 1 :=
    hψv.norm.eventually (Iic_mem_nhds (by linarith))
  refine le_of_tendsto_of_tendsto
    (((tendsto_compH hk hδ hG hG0 hφ hφu).sub (tendsto_compH hk hδ hG hG0 hψ hψv)).norm)
    ((hφu.sub hψv).norm.const_mul C) ?_
  filter_upwards [e1, e2] with n h1 h2
  exact hC (hφ n) (hψ n) h1 h2

include hk hG hG0 in
lemma compH_zero : compH hk hδ hG hG0 0 = 0 := by
  refine (eq_compH hk hδ hG hG0 ?_).symm
  filter_upwards [val_zero_ae (k := k) (hd := hδ)] with x hx
  rw [hx]; simp [hG0]

include hk hG hG0 in
/-- **Bounded on bounded sets**: `‖G ∘ u‖_{k,δ} ≤ C` for `‖u‖ ≤ R`. -/
theorem bounded_compH (R : ℝ) : ∃ C, ∀ u : H k hδ, ‖u‖ ≤ R → ‖compH hk hδ hG hG0 u‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := lipschitz_compH hk hδ hG hG0 R
  refine ⟨C * R, fun u hu => ?_⟩
  have hR : 0 ≤ R := (norm_nonneg _).trans hu
  have := hC u 0 hu (by rw [norm_zero]; exact hR)
  rw [compH_zero, sub_zero, sub_zero] at this
  exact this.trans (mul_le_mul_of_nonneg_left hu hC0)

include hk hG hG0 in
/-- **Continuity** of `u ↦ G ∘ u` on `H^{k,δ}`. -/
theorem continuous_compH : Continuous (compH hk hδ hG hG0) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  obtain ⟨C, hC0, hC⟩ := lipschitz_compH hk hδ hG hG0 (‖u‖ + 1)
  refine ⟨min 1 (ε / (C + 1)), by positivity, fun v hv => ?_⟩
  have hv1 : dist v u < 1 := lt_of_lt_of_le hv (min_le_left _ _)
  have hv2 : dist v u < ε / (C + 1) := lt_of_lt_of_le hv (min_le_right _ _)
  rw [dist_eq_norm] at hv1 hv2 ⊢
  have hvn : ‖v‖ ≤ ‖u‖ + 1 := by
    have := norm_le_insert' v u
    linarith [norm_sub_rev v u]
  have h := hC v u hvn (by linarith)
  calc ‖compH hk hδ hG hG0 v - compH hk hδ hG hG0 u‖ ≤ C * ‖v - u‖ := h
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hv2.le hC0
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith

end GWMemoir.SobAlg
