import GWMemoir.P1BunT50

/-!
# The two gluings of a form on the chain as a sum of one-node gluings

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52) and Lemma 3.17 (pp. 72–74).  Let `G` be a form on the chain `A ∪ B ∪ C`, `S = M_{c(a₁)}`
the dilation with `I_{a₁} ∘ S = r`.  The cut-off `θ` of the component `B` is `0` where the second
neck is, `1 - θ` is `0` where the first neck is.  Hence:

* **`p1bv_glu_split`**:
  `⊕̂_{a₁}(G_A, r^* ⊕̂_{a₂}(r^* G_B, G_C)) = ⊕̂_{a₁}(R₁ G) + (S⁻¹)^* ⊕̂_{a₂}(R₂ G)`;
* **`p1bv_cut_split`**: the splitting at both nodes of `ψ` is
  `S₁ (cut_{a₁} ψ) + S₂ (cut_{a₂} (S^* ψ))`.

Each summand depends on one gluing parameter through a one-node gluing or splitting and on the other
through a pull-back only.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Cut

variable {a : ℂ} (ha : a ∈ t4kΛ)

include ha in
/-- **`b_a = 1` at height `≤ 9/10`.** -/
lemma p1bv_b_far' {y : S2} (hy : p1nsHt y ≤ 9 / 10) : zyB a y = 1 := by
  by_cases h2 : y = -pt 2
  · rw [h2]; exact t4kG_neg _
  rw [zyB, t4kG_of h2]
  have hR := Neck.four_lt_glLength ha.1 ha.2
  have he : Real.exp (-Real.pi * glLength a) ≤ Real.exp (-2 * Real.pi) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  have h3 : Real.exp (-2 * Real.pi) ≤ ‖nodeU_chart y‖ := by
    by_contra h
    have h4 := p1ns_ht_neck (not_le.1 h).le
    have h5 := p1nsHt_symm (nodeU_chart y)
    rw [nodeSa_chi_symm_chi h2] at h4 h5
    have hn : ‖nodeU_chart y‖ < 1 / 7 := (not_le.1 h).trans p1ns_exp_lt
    have hp : (0 : ℝ) < 1 + ‖nodeU_chart y‖ ^ 2 := by positivity
    have h6 : p1nsHt y * (1 + ‖nodeU_chart y‖ ^ 2) = 1 - ‖nodeU_chart y‖ ^ 2 := by
      rw [h5]; field_simp
    nlinarith [norm_nonneg (nodeU_chart y)]
  exact nodeSec_b_eq_one isCutoff_stdCutoff
    (norm_pos_iff.1 (lt_of_lt_of_le (Real.exp_pos _) h3)) (he.trans h3)

/-- A scalar multiple at a point where the scalar is `1` or the form is `0`. -/
lemma p1bv_smul_or {L : E2 →L[ℝ] E2} {c : ℝ} (h : c = 1 ∨ L = 0) : c • L = L := by
  rcases h with rfl | rfl
  exacts [one_smul _ _, smul_zero _]

lemma p1bv_rot_add (ζ ζ' : Form E2 sphere3) :
    p1byRot (ζ + ζ') = p1byRot ζ + p1byRot ζ' :=
  funext fun w : S2 => ContinuousLinearMap.add_comp (ζ (gwIso_R w)) (ζ' (gwIso_R w)) _

/-- The half-turn exchanges the discs at `±e₂`. -/
lemma p1bv_nr_not {z : S2} (h : ¬ P1byNr z) : 0 ≤ p1nsHt (gwIso_R z) := by
  rw [p1bv_ht_R]
  by_contra hc
  exact h (p1by_nr_ht (by linarith))

end Cut

/-! ## 1. The gluing -/

section Glu

variable {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ t4kΛ) (ha₂ : a₂ ∈ t4kΛ)

lemma p1bv_glu_apply (a : ℂ) (ν : Form E2 twoSpheres) (z : S2) :
    p1bu1Glu a ν z = zyB a z • p1byL ν z + (1 - zyB a z) • zwPull (t4kI a) (p1byR ν) z := rfl

/-- The part of the second gluing near the second node is `0` off the unit disc. -/
lemma p1bv_g2_zero (ha₂ : a₂ ∈ t4kΛ) (G : Form E2 chain3.X) {z : S2} (h : ¬ P1byNr z) :
    p1bu1Glu a₂ (p1bvR2 G) z = 0 := by
  have h0 := p1bv_nr_not h
  have h1 : p1nsHt z ≤ 9 / 10 := by rw [p1bv_ht_R] at h0; linarith
  rw [p1bv_glu_apply, p1bv_b_far' ha₂ h1, sub_self, zero_smul, add_zero, one_smul]
  change p1byRot (zwM p1bvKap (p1byCmp 1 G)) z = 0
  rw [p1bv_rot_mul]
  change p1bvKap (gwIso_R z) • _ = _
  rw [p1bvKap_of_ge (by linarith), zero_smul]

/-- The second gluing: the part of `B` away from the second node is unchanged. -/
lemma p1bv_glu2 (ha₂ : a₂ ∈ t4kΛ) (G : Form E2 chain3.X) :
    p1byRot (p1bu1Glu a₂ (p1byPull1 G)) =
      zwM p1csTh1 (p1byCmp 1 G) + p1byRot (p1bu1Glu a₂ (p1bvR2 G)) := by
  have e : p1bu1Glu a₂ (p1byPull1 G) =
      p1byRot (zwM p1csTh1 (p1byCmp 1 G)) + p1bu1Glu a₂ (p1bvR2 G) := by
    rw [p1bv_rot_mul]
    refine funext fun z : S2 => ?_
    change p1bu1Glu a₂ (p1byPull1 G) z = p1csTh1 (gwIso_R z) • p1byRot (p1byCmp 1 G) z +
      p1bu1Glu a₂ (p1bvR2 G) z
    rw [p1bv_glu_apply, p1bv_glu_apply, ← add_assoc]
    congr 1
    have e2 : p1byL (p1bvR2 G) z = p1bvKap (gwIso_R z) • p1byRot (p1byCmp 1 G) z :=
      congrFun (p1bv_rot_mul p1bvKap (p1byCmp 1 G)) z
    rw [e2, smul_smul, ← add_smul]
    change zyB a₂ z • p1byRot (p1byCmp 1 G) z = _
    congr 1
    rw [p1bvKap]
    by_cases h : p1nsHt z ≤ 9 / 10
    · rw [p1bv_b_far' ha₂ h]; ring
    · rw [p1csTh1_zero (by rw [p1bv_ht_R]; linarith)]; ring
  rw [e]
  rw [p1bv_rot_add, p1byRot_rot]

/-- The gluing of a form on the second sphere which is `0` off the unit disc after the
half-turn. -/
lemma p1bv_glu1_inr (ha₁ : a₁ ∈ t4kΛ) {g : Form E2 sphere3} (hg : ∀ z, ¬ P1byNr z → g z = 0)
    (y : S2) : (1 - zyB a₁ y) • zwPull (t4kI a₁) (p1byRot g) y =
      zwPull (p1byS2 a₁).symm g y := by
  have e : zwPull (t4kI a₁) (p1byRot g) = zwPull (p1byS2 a₁).symm g := by
    rw [← p1by_pull_I_S ha₁, zwPull_I_I ha₁]
  rw [e]
  refine p1bv_smul_or ?_
  by_cases h : P1byNr ((p1byS2 a₁).symm y)
  · refine Or.inl ?_
    have h1 := p1by_b_S ha₁ h
    rw [Diffeomorph.apply_symm_apply] at h1
    rw [h1, sub_zero]
  · refine Or.inr ?_
    change (g ((p1byS2 a₁).symm y)).comp _ = 0
    rw [hg _ h]
    exact ContinuousLinearMap.zero_comp _

include ha₁ ha₂ in
/-- **The gluing at both nodes as a sum of two one-node gluings.** -/
theorem p1bv_glu_split (G : Form E2 chain3.X) :
    p1bu1Glu a₁ (p1byTwo (p1byCmp 0 G) (p1byRot (p1bu1Glu a₂ (p1byPull1 G)))) =
      p1bu1Glu a₁ (p1bvR1 G) + zwPull (p1byS2 a₁).symm (p1bu1Glu a₂ (p1bvR2 G)) := by
  rw [p1bv_glu2 ha₂]
  refine funext fun y : S2 => ?_
  have h2 := p1bv_glu1_inr ha₁ (g := p1bu1Glu a₂ (p1bvR2 G)) (fun z hz => p1bv_g2_zero ha₂ G hz) y
  change _ = p1bu1Glu a₁ (p1bvR1 G) y + zwPull (p1byS2 a₁).symm (p1bu1Glu a₂ (p1bvR2 G)) y
  rw [← h2, p1bv_glu_apply, p1bv_glu_apply, add_assoc]
  congr 1
  rw [← smul_add]
  congr 1

end Glu

/-! ## 2. The splitting -/

section Spl

variable {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ t4kΛ) (ha₂ : a₂ ∈ t4kΛ)

include ha₁ in
/-- The second component of the splitting at the first node, after the half-turn. -/
lemma p1bv_cut_rot (ψ : Form E2 sphere3) (z : S2) :
    p1byRot (p1byR (p1bu1Cut a₁ ψ)) z =
      Neck.F4 (zyB a₁ (p1byS2 a₁ z)) • zwPull (p1byS2 a₁) ψ z := by
  have e : p1byR (p1bu1Cut a₁ ψ) =
      zwPull (t4kI a₁) (zwM (fun z => Neck.F4 (zyB a₁ z)) ψ) :=
    funext fun w : S2 => p1bu1Cut_inr a₁ ψ w
  rw [e, ← p1by_pull_S_I ha₁, zwPull_I_I ha₁, zwPull_zwMul]
  rfl

include ha₁ in
lemma p1bv_cut_rot_nr (ψ : Form E2 sphere3) {z : S2} (h : P1byNr z) :
    p1byRot (p1byR (p1bu1Cut a₁ ψ)) z = zwPull (p1byS2 a₁) ψ z := by
  rw [p1bv_cut_rot ha₁, p1by_b_S ha₁ h, show Neck.F4 0 = 1 by simp [Neck.F4], one_smul]

include ha₁ ha₂ in
/-- **The splitting at both nodes as a sum of two one-node splittings.** -/
theorem p1bv_cut_split (ψ : Form E2 sphere3) :
    p1bvcUp a₂ (p1bu1Cut a₁ ψ) =
      p1bvS1 (p1bu1Cut a₁ ψ) + p1bvS2 (p1bu1Cut a₂ (zwPull (p1byS2 a₁) ψ)) := by
  set μ := p1bu1Cut a₁ ψ with hμ
  refine p1by_ext3 ?_ ?_ ?_
  · refine funext fun z : S2 => ?_
    exact (add_zero (p1byL μ z)).symm
  · -- the component `B`
    have e : p1byL (p1bu1Cut a₂ (p1byRot (p1byR μ))) = p1byRot (zwM p1csTh1 (p1byR μ)) +
        zwM (p1bvKap ∘ gwIso_R) (p1byL (p1bu1Cut a₂ (zwPull (p1byS2 a₁) ψ))) := by
      rw [p1bv_rot_mul]
      refine funext fun z : S2 => ?_
      change p1bu1Cut a₂ (p1byRot (p1byR μ)) (Sum.inl z) =
        p1csTh1 (gwIso_R z) • p1byRot (p1byR μ) z +
          p1bvKap (gwIso_R z) • p1bu1Cut a₂ (zwPull (p1byS2 a₁) ψ) (Sum.inl z)
      rw [p1bu1Cut_inl, p1bu1Cut_inl]
      by_cases h : P1byNr z
      · rw [hμ, p1bv_cut_rot_nr ha₁ ψ h, smul_smul, ← add_smul]
        congr 1
        rw [p1bvKap]
        by_cases h2 : p1nsHt z ≤ 9 / 10
        · rw [p1bv_b_far' ha₂ h2, P1Bu1Tr.F3_one]; ring
        · rw [p1csTh1_zero (by rw [p1bv_ht_R]; linarith)]; ring
      · have h0 := p1bv_nr_not h
        have h1 : p1nsHt z ≤ 9 / 10 := by rw [p1bv_ht_R] at h0; linarith
        rw [p1bvKap_of_ge (by linarith), p1csTh1_one (by linarith), p1bv_b_far' ha₂ h1,
          P1Bu1Tr.F3_one, zero_smul, add_zero]
    have h3 : p1byRot (p1byL (p1bu1Cut a₂ (p1byRot (p1byR μ)))) = zwM p1csTh1 (p1byR μ) +
        zwM p1bvKap (p1byRot (p1byL (p1bu1Cut a₂ (zwPull (p1byS2 a₁) ψ)))) := by
      rw [e]
      have k : (p1bvKap ∘ gwIso_R) ∘ gwIso_R = p1bvKap :=
        funext fun w => congrArg p1bvKap (gwIso_R_R w)
      rw [p1bv_rot_add, p1byRot_rot, p1bv_rot_mul, k]
    exact h3
  · -- the component `C`
    refine funext fun w : S2 => ?_
    change p1bu1Cut a₂ (p1byRot (p1byR μ)) (Sum.inr w) =
      0 + p1bu1Cut a₂ (zwPull (p1byS2 a₁) ψ) (Sum.inr w)
    rw [zero_add, p1bu1Cut_inr, p1bu1Cut_inr]
    change (Neck.F4 (zyB a₂ (t4kI a₂ w)) • p1byRot (p1byR μ) (t4kI a₂ w)).comp _ =
      (Neck.F4 (zyB a₂ (t4kI a₂ w)) • zwPull (p1byS2 a₁) ψ (t4kI a₂ w)).comp _
    congr 1
    set z := t4kI a₂ w
    by_cases h : P1byNr z
    · rw [hμ, p1bv_cut_rot_nr ha₁ ψ h]
    · have h0 := p1bv_nr_not h
      have h1 : p1nsHt z ≤ 9 / 10 := by rw [p1bv_ht_R] at h0; linarith
      rw [p1bv_b_far' ha₂ h1, P1Bu1Tr.F4_one, zero_smul, zero_smul]

end Spl

end GWMemoir
