import GWMemoir.P1NN30

/-!
# Two ghost-bubble charts of one stratum: the height of the moved points and two auxiliary facts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 (the
transitions between charts of the same type), for the ghost-bubble charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.

The representation of the new section on the main sphere (`GWMemoir.p1nn_main_rep_new`) asks,
wherever the cut-off `χ = p1nnChiN` is nonzero, that the moved point `μ_q(y)` has height at most
`h₁ = H(3)`.  In the chart `χ` at the node, `μ_q` is the Möbius map `m_λ(ζ) = λζ/(1 + (λ − 1)ζ)`
(`GWMemoir.p1nn_chi_mu`); for `|λ − 1| ≤ 1/8` it moves `|ζ|` by a bounded factor, so a point at
height `< H(21/8)` (`|ζ| > e^{−21π/4}`) goes to a point at height `≤ H(3)` (`|ζ| ≥ e^{−6π}`).

* `p1nn_chiN_ht`: `χ(y) ≠ 0` gives `ht(y) < H(21/8)`;
* **`p1nn_mu_ht`**: for `q ≠ e₀, e₂, −e₂` with `|λ(χ(q)) − 1| ≤ 1/8`, `χ(y) ≠ 0` gives
  `ht(μ_q(y)) ≤ h₁`; `p1nn_mu_ht_witness`: the hypothesis holds at `q = e₁`;
* `p1nn_neck_eq_of_node`: in the constant atlas of standard necks with `s₀ = 1`, two neck charts
  at the same nodal point give the same neck blocks;
* `p1nn_exists_bump`: a smooth function on `ℝ²` equal to `1` near a point of an open set and
  supported in it (the function `ρ` of `GWMemoir.p1nn_main_rep_new`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Polyfold MeasureTheory
open Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The height of the moved points -/

section Height

/-- `χ(y) ≠ 0` gives `ht(y) < H(21/8)`. -/
lemma p1nn_chiN_ht {y : S2} (hy : p1nnChiN y ≠ 0) : p1nsHt y < p1nnHs (21 / 8) := by
  by_contra h
  apply hy
  change 1 - p1nsCut (p1nnHs (5 / 2)) (p1nnHs (21 / 8)) y = 0
  rw [p1nsCut_eq_one p1nnChiN_lohi (not_lt.1 h), sub_self]

/-- The height `(1 − t²)/(1 + t²)` decreases in `t ≥ 0`. -/
lemma p1nn_ht_frac_le {a e : ℝ} (he : 0 ≤ e) (hea : e ≤ a) :
    (1 - a ^ 2) / (1 + a ^ 2) ≤ (1 - e ^ 2) / (1 + e ^ 2) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma p1nn_lt_of_ht_frac_lt {a e : ℝ} (ha : 0 ≤ a)
    (h : (1 - a ^ 2) / (1 + a ^ 2) < (1 - e ^ 2) / (1 + e ^ 2)) : e < a := by
  by_contra hc
  exact absurd (p1nn_ht_frac_le ha (not_lt.1 hc)) (not_le.2 h)

lemma p1nn_h1_pos : 0 < p1nnH1 := by
  have := p1nn_nineteen_twentieths_lt_h1
  linarith

lemma p1nn_exp_three_quarters : Real.exp (-2 * Real.pi * (3 / 8)) ≤ 1 / 2 := by
  have h1 := Real.add_one_le_exp (2 * Real.pi * (3 / 8))
  have hp := Real.pi_gt_three
  have h2 : (2 : ℝ) ≤ Real.exp (2 * Real.pi * (3 / 8)) := by nlinarith
  have e : Real.exp (-2 * Real.pi * (3 / 8)) = (Real.exp (2 * Real.pi * (3 / 8)))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [e]
  rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

/-- **The moved point stays at height `≤ h₁` on the support of `χ`**: for `q ≠ e₀, e₂, −e₂` with
`|λ(χ(q)) − 1| ≤ 1/8` and `χ(y) ≠ 0` (`χ = p1nnChiN`), `ht(μ_q(y)) ≤ h₁`. -/
theorem p1nn_mu_ht {q : S2} (hq0 : q ≠ pt 0) (hq2 : q ≠ pt 2) (hqn : q ≠ -pt 2)
    (hl : ‖p1nnLam (nodeU_chart q) - 1‖ ≤ 1 / 8) {y : S2} (hy : p1nnChiN y ≠ 0) :
    p1nsHt (p1nnMu q hq0 hq2 y) ≤ p1nnH1 := by
  set l := p1nnLam (nodeU_chart q) with hldef
  have hl7 : 7 / 8 ≤ ‖l‖ := by
    have h := norm_sub_norm_le (1 : ℂ) l
    rw [norm_one, norm_sub_rev] at h
    linarith
  have hH := p1nn_h1_pos
  by_cases hyn : y = -pt 2
  · subst hyn
    by_cases hq1 : q = pt 1
    · subst hq1
      rw [p1nnMu_one, p1nsHt_neg_two]; linarith
    have h1 := p1nn_chi_ne_one hqn hq0
    have hl1 : l ≠ 1 := fun h => hq1 ((nodeSa_chi_eq_I_iff hqn).1 (p1nnLam_eq_one h1 h))
    have hl1' : 0 < ‖l - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hl1)
    rw [p1nn_mu_eq hqn hq1, nodeSaMfd_mob_neg, p1nsHt_symm]
    have hw : 1 ≤ ‖l / (l - 1)‖ := by
      rw [norm_div, one_le_div hl1']
      linarith
    have : (1 - ‖l / (l - 1)‖ ^ 2) / (1 + ‖l / (l - 1)‖ ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
    linarith
  by_cases hμn : p1nnMu q hq0 hq2 y = -pt 2
  · rw [hμn, p1nsHt_neg_two]; linarith
  obtain ⟨hd, hχ⟩ := p1nn_chi_mu (hq0 := hq0) (hq2 := hq2) hqn hyn hμn
  set ζ := nodeU_chart y with hζ
  set a := ‖ζ‖ with ha
  set e := Real.exp (-2 * Real.pi * (21 / 8)) with he
  set e3 := Real.exp (-2 * Real.pi * 3) with he3
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  have he3e : e3 = e * Real.exp (-2 * Real.pi * (3 / 8)) := by
    rw [he3, he, ← Real.exp_add]; ring_nf
  have ht3 := p1nn_exp_three_quarters
  have he3le : e3 ≤ e / 2 := by
    rw [he3e]; nlinarith [Real.exp_pos (-2 * Real.pi * (3 / 8))]
  -- the height of `y`
  have hyH := p1nn_chiN_ht hy
  rw [← nodeSa_chi_symm_chi hyn, p1nsHt_symm] at hyH
  have hea : e < a := p1nn_lt_of_ht_frac_lt (norm_nonneg _) (by
    have := hyH; rw [p1nnHs] at this; exact this)
  -- the height of `μ y`
  rw [← nodeSa_chi_symm_chi hμn, p1nsHt_symm, hχ, p1nnH1_eq, p1nnHs]
  refine p1nn_ht_frac_le (Real.exp_pos _).le ?_
  change e3 ≤ ‖p1nnM l ζ‖
  have hdn : 0 < ‖1 + (l - 1) * ζ‖ := norm_pos_iff.2 hd
  have hdle : ‖1 + (l - 1) * ζ‖ ≤ 1 + a / 8 := by
    calc ‖1 + (l - 1) * ζ‖ ≤ ‖(1 : ℂ)‖ + ‖(l - 1) * ζ‖ := norm_add_le _ _
      _ = 1 + ‖l - 1‖ * a := by rw [norm_one, norm_mul]
      _ ≤ 1 + 1 / 8 * a := by gcongr
      _ = 1 + a / 8 := by ring
  rw [p1nnM, norm_div, norm_mul, le_div_iff₀ hdn]
  have ha0 : 0 ≤ a := norm_nonneg _
  have hla : 7 / 8 * a ≤ ‖l‖ * a := mul_le_mul_of_nonneg_right hl7 ha0
  have h3 : e3 * (1 + a / 8) ≤ 7 / 8 * a := by nlinarith
  calc e3 * ‖1 + (l - 1) * ζ‖ ≤ e3 * (1 + a / 8) :=
        mul_le_mul_of_nonneg_left hdle (Real.exp_pos _).le
    _ ≤ 7 / 8 * a := h3
    _ ≤ ‖l‖ * a := hla

/-- **Witness**: at `q = e₁`, `λ(χ(e₁)) = 1`, so the hypothesis of `p1nn_mu_ht` holds. -/
theorem p1nn_mu_ht_witness :
    (pt 1 : S2) ≠ -pt 2 ∧ ‖p1nnLam (nodeU_chart (pt 1)) - 1‖ ≤ 1 / 8 := by
  refine ⟨fun h => ?_, ?_⟩
  · have := p1nsHt_pt1
    rw [h, p1nsHt_neg_two] at this
    norm_num at this
  · rw [nodeU_chart_pt1, p1nnLam_I, sub_self, norm_zero]; norm_num

end Height

/-! ## 2. Neck blocks at the same nodal point -/

section Node

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)

include hA in
/-- **Two neck charts at the same nodal point give the same neck blocks** in the constant atlas
(standard necks, `s₀ = 1`). -/
lemma p1nn_neck_eq_of_node (hs : ∀ j, A.s0 j = 1) {j j' : Fin A.nn}
    (h : A.node j = A.node j') (k : Fin (Module.finrank ℝ E2)) (ζ : Section E2 twoSpheres) :
    neckConst (p1nsCst E2 A) j k ζ = neckConst (p1nsCst E2 A) j' k ζ ∧
      neckRep (p1nsCst E2 A) j k ζ = neckRep (p1nsCst E2 A) j' k ζ := by
  have hh : A.hol j = A.hol j' := by rw [hA j, hA j', h]
  refine ⟨?_, funext fun p => ?_⟩
  · change crd k (ζ (A.node j)) = crd k (ζ (A.node j'))
    rw [h]
  · rw [p1ns_neckRep_cst, p1ns_neckRep_cst, hh, hs j, hs j', h]

end Node

/-! ## 3. A bump function -/

/-- **A smooth bump**: for an open `U ∋ p` in `ℝ²` there is a smooth `ρ` with
`tsupport ρ ⊆ U` and `ρ = 1` near `p`. -/
theorem p1nn_exists_bump {U : Set (Fin 2 → ℝ)} (hU : IsOpen U) {p : Fin 2 → ℝ} (hp : p ∈ U) :
    ∃ ρ : (Fin 2 → ℝ) → ℝ, ContDiff ℝ ∞ ρ ∧ tsupport ρ ⊆ U ∧ ∀ᶠ l in 𝓝 p, ρ l = 1 := by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hU p hp
  let f : ContDiffBump p := ⟨R / 4, R / 2, by positivity, by linarith⟩
  refine ⟨f, f.contDiff, ?_, ?_⟩
  · rw [f.tsupport_eq]
    exact (closedBall_subset_ball (by change R / 2 < R; linarith)).trans hball
  · filter_upwards [ball_mem_nhds p (by positivity : (0 : ℝ) < R / 4)] with l hl
    exact f.one_of_mem_closedBall (ball_subset_closedBall hl)

end GWMemoir
