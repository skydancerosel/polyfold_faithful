import GWMemoir.P1BunX9

/-!
# The filled gluing of forms where the cut-off is constant

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.55,
pp. 57–60) and Lemma 3.17 (pp. 72–74).  `G = G_a(η)` is the glued map of `exp(η)`, `H = H_{a, η}` the
filled gluing of forms and `B` its inverse, `I_a` the gluing identification and `b_a` the cut-off.

* `p1bx10_G`: the chart reading of `G` is the glued reading of `exp(η)`;
* `p1bx10_G_one`, `p1bx10_G_zero`: `G = exp(η) ∘ inl` where `b_a = 1`, `G ∘ I_a = exp(η) ∘ inr` where
  `b_a ∘ I_a = 0`;
* `p1bx10_H_one`, `p1bx10_H_zero`, `p1bx10_B_one`, `p1bx10_B_zero`: `H` and `B` are the transports of the
  two components there;
* **`p1bx10_crit`**: `H F = ϖ` from the values of `F₁` where `b_a ≠ 0` and of `F₂` where
  `b_a ∘ I_a ≠ 1`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck MeasureTheory

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-- `exp(η)` on the two spheres. -/
abbrev p1bxPre (η : Section E2 twoSpheres) : S2 ⊕ S2 → S2 := p1NPre p1NLoc η

/-- The transport on the second sphere, from `e₂` to `exp(η)`. -/
def p1bxKM (η : Section E2 twoSpheres) (w : S2) : E2 →L[ℝ] E2 :=
  tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (p1bxPre η (Sum.inr w)) (p1bxPre η (Sum.inr w))

/-- Its inverse. -/
def p1bxKMi (η : Section E2 twoSpheres) (w : S2) : E2 →L[ℝ] E2 :=
  tangentCoordChange 𝓘(ℝ, E2) (p1bxPre η (Sum.inr w)) (pt 2 : S2) (p1bxPre η (Sum.inr w))

lemma p1bxPre_inr_source (η : Section E2 twoSpheres) (w : S2) :
    p1bxPre η (Sum.inr w) ∈ (φp).source := by
  have h2 : (1 / 2 : ℝ) ≤ p1nsHt (pt 2) := by rw [p1nsHt_pt2]; norm_num
  have e : p1bxPre η (Sum.inr w) = _ := p1NLoc_chart (mem_extChartAt_source _) (p1ns_cen_eq h2)
    (η (Sum.inr w))
  rw [e]; exact s2_symm_mem_source _ _

lemma p1bxPre_inl_source (η : Section E2 twoSpheres) {z : S2} (hz : 1 / 2 ≤ p1nsHt z) :
    p1bxPre η (Sum.inl z) ∈ (φp).source := by
  rw [p1bxPre, p1ns_pre_inl η hz]; exact s2_symm_mem_source _ _

lemma p1bxKM_KMi (η : Section E2 twoSpheres) (w : S2) :
    (p1bxKM η w).comp (p1bxKMi η w) = ContinuousLinearMap.id ℝ E2 :=
  ContinuousLinearMap.ext fun v => s2_tcc_inv _ _ (p1bxPre_inr_source η w) v

lemma p1bxKMi_KM (η : Section E2 twoSpheres) (w : S2) :
    (p1bxKMi η w).comp (p1bxKM η w) = ContinuousLinearMap.id ℝ E2 :=
  ContinuousLinearMap.ext fun v => s2_tcc_inv' _ _ (p1bxPre_inr_source η w) v

/-- **`M = K Γ` at height `≥ 1/2`**, along `exp(η)`. -/
lemma p1bx10_M (η : Section E2 twoSpheres) {z : S2} (hz : 1 / 2 ≤ p1nsHt z) :
    p1bu1M η z = (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (p1bxPre η (Sum.inl z))
      (p1bxPre η (Sum.inl z))).comp (tangentCoordChange 𝓘(ℝ, E2) z (pt 2 : S2) z) :=
  nt_transport_chart (L := p1NLoc) (Eventually.of_forall fun v =>
    ⟨p1bu1_source hz, p1NLoc_chart (p1bu1_source hz) (p1ns_cen_eq hz) v⟩)

section Glue

variable {a : ℂ} (ha : a ∈ t4kΛ) (η : Section E2 twoSpheres)

include ha in
/-- `b_a ≠ 1` only at height `> 43/50`. -/
lemma p1bx10_ht {z : S2} (h : zyB a z ≠ 1) : 43 / 50 < p1nsHt z := by
  by_contra hc
  exact h (p1bu1_b_far ha (not_lt.1 hc))

include ha in
/-- **The chart reading of the glued map** at height `≥ 1/2`. -/
theorem p1bx10_G {z : S2} (hz : 1 / 2 ≤ p1nsHt z) : φp (p1bu1G a η z) =
    zyB a z • φp (p1bxPre η (Sum.inl z)) + (1 - zyB a z) • φp (p1bxPre η (Sum.inr (t4kI a z))) := by
  set ζ : twoSpheres.S → E2 :=
    Sum.elim (fun y => tangentCoordChange 𝓘(ℝ, E2) y (pt 2 : S2) y (η (Sum.inl y)))
      fun w => η (Sum.inr w) with hζ
  have h := p1ns_gl_neck stdCutoff a η (ζ := ζ) (fun _ _ => rfl) (fun _ => rfl) hz
  have hn : z ≠ -pt 2 := p1ns_ne_neg_of_ht (by linarith)
  have hr : φp (p1bxPre η (Sum.inr (t4kI a z))) = ζ (Sum.inr (t4kI a z)) := p1ns_pre_inr η _
  have hl : φp (p1bxPre η (Sum.inl z)) = φp z + ζ (Sum.inl z) := by
    rw [p1bxPre, p1ns_pre_inl η hz, p1ng_phi_symm]; rfl
  have hb : zyB a z = nodeSec_b stdCutoff (glLength a) (nodeU_chart z) := t4kG_of hn
  rw [p1bu1G, h, p1ng_phi_symm, hr, hl, hb]
  by_cases h0 : nodeU_chart z = 0
  · have h2 : z = pt 2 := (nodeSa_chi_eq_zero_iff hn).1 h0
    have e1 : nodeSec_G stdCutoff a ζ z = ζ (Sum.inr (-pt 2)) := by
      rw [nodeSec_G, if_neg hn, if_pos h0]
    rw [e1, h2, t4kI_pt2 ha, ← h2, h0, nodeSec_b, if_pos rfl, zero_smul, zero_smul, sub_zero,
      one_smul]
  · have e1 : nodeSec_G stdCutoff a ζ z =
        nodeSec_b stdCutoff (glLength a) (nodeU_chart z) • ζ (Sum.inl z) +
          (1 - nodeSec_b stdCutoff (glLength a) (nodeU_chart z)) • ζ (Sum.inr (t4kI a z)) := by
      rw [nodeSec_G, if_neg hn, if_neg h0, t4kI_of ha hn h0]
    rw [e1, smul_add, add_assoc]

/-- **`G = exp(η) ∘ inl` where `b_a = 1`.** -/
lemma p1bx10_G_one {z : S2} (h : zyB a z = 1) : p1bu1G a η z = p1bxPre η (Sum.inl z) := by
  by_cases hn : z = -pt 2
  · exact if_pos (Or.inl hn)
  · exact if_pos (Or.inr (by rw [← h]; exact (t4kG_of hn).symm))

include ha in
/-- **`G ∘ I_a = exp(η) ∘ inr` where `b_a ∘ I_a = 0`.** -/
lemma p1bx10_G_zero {w : S2} (h : zyB a (t4kI a w) = 0) :
    p1bu1G a η (t4kI a w) = p1bxPre η (Sum.inr w) := by
  have hz : (1 / 2 : ℝ) ≤ p1nsHt (t4kI a w) := by
    linarith [p1bx10_ht ha (z := t4kI a w) (by rw [h]; exact zero_ne_one)]
  have e := p1bx10_G ha η hz
  rw [h, zero_smul, zero_add, sub_zero, one_smul, t4kI_invol ha] at e
  exact (φp).injOn (p1bu1G_source η hz) (p1bxPre_inr_source η w) e

local notation "TN" => p1bu1TrN ha η (p1bu1_hU η)

/-- `H F = M F₁` where `b_a = 1`. -/
lemma p1bx10_H_one {z : S2} (h : zyB a z = 1) (F : Form E2 twoSpheres) :
    (TN).H F z = (p1bu1M η z).comp (F (Sum.inl z)) := by
  by_cases hc : (TN).χ z = 1
  · have hz : (1 / 2 : ℝ) ≤ p1nsHt z := by
      have : p1bu1Chi z ≠ 0 := by change p1bu1Chi z = 1 at hc; rw [hc]; exact one_ne_zero
      linarith [p1bu1Chi_ht this]
    rw [P1Bu1Tr.H_of_eq _ hc, P1Bu1Tr.glu_of_b h, p1bx10_M η hz, ← p1bx10_G_one η h]
    change (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (p1bu1G a η z) (p1bu1G a η z)).comp
      ((TN).χ z • (tangentCoordChange 𝓘(ℝ, E2) z (pt 2 : S2) z).comp (F (Sum.inl z))) = _
    rw [hc, one_smul, ContinuousLinearMap.comp_assoc]
  · exact P1Bu1Tr.H_of_ne _ hc F

/-- **`I_a^*(H F) = K F₂` where `b_a ∘ I_a = 0`.** -/
lemma p1bx10_H_zero {w : S2} (h : zyB a (t4kI a w) = 0) (F : Form E2 twoSpheres) :
    zwPull (t4kI a) ((TN).H F) w = (p1bxKM η w).comp (F (Sum.inr w)) := by
  have hne : zyB a (t4kI a w) ≠ 1 := by rw [h]; exact zero_ne_one
  have hc : (TN).χ (t4kI a w) = 1 := (TN).hχ _ hne
  refine ContinuousLinearMap.ext fun v => ?_
  change (TN).H F (t4kI a w) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) w v) = _
  rw [P1Bu1Tr.H_of_eq _ hc]
  have e1 : p1bu1Glu a ((TN).Q F) (t4kI a w) = zyQ a ((TN).Q F) (t4kI a w) := by
    change zyB a (t4kI a w) • zyP ((TN).Q F) (t4kI a w) +
      (1 - zyB a (t4kI a w)) • zyQ a ((TN).Q F) (t4kI a w) = _
    rw [h, zero_smul, sub_zero, one_smul, zero_add]
  rw [e1]
  have e2 : zyQ a ((TN).Q F) (t4kI a w) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) w v) =
      F (Sum.inr w) v :=
    congrArg (fun T : E2 →L[ℝ] E2 => T v) (congrFun (zwPull_I_I ha (zwSide Sum.inr ((TN).Q F))) w)
  change tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (p1bu1G a η (t4kI a w)) (p1bu1G a η (t4kI a w))
    (zyQ a ((TN).Q F) (t4kI a w) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) w v)) = _
  rw [e2, p1bx10_G_zero ha η h]
  rfl

/-- `M (B g)₁ = g` where `b_a = 1`. -/
lemma p1bx10_B_one {z : S2} (h : zyB a z = 1) (g : Form E2 sphere3) :
    (p1bu1M η z).comp ((TN).B g (Sum.inl z)) = g z := by
  rw [← p1bx10_H_one ha η h, P1Bu1Tr.HB _ ha]

lemma p1bx10_B_van {z : S2} {g : Form E2 sphere3} (hg : g z = 0) :
    (TN).B g (Sum.inl z) = 0 := by
  by_cases hc : (TN).χ z = 1
  · rw [P1Bu1Tr.B_inl_of_eq _ hc, hg]; simp
  · rw [P1Bu1Tr.B_inl_of_ne _ hc, hg]; simp

/-- `(B g)₁ = 0` where `b_a = 0`. -/
lemma p1bx10_B_van' {z : S2} (h : zyB a z = 0) (g : Form E2 sphere3) :
    (TN).B g (Sum.inl z) = 0 := by
  have hc : (TN).χ z = 1 := (TN).hχ _ (by rw [h]; exact zero_ne_one)
  rw [P1Bu1Tr.B_inl_of_eq _ hc, h]
  simp [Neck.F3]

/-- `K (B g)₂ = I_a^* g` where `b_a ∘ I_a = 0`. -/
lemma p1bx10_B_zero {w : S2} (h : zyB a (t4kI a w) = 0) (g : Form E2 sphere3) :
    (p1bxKM η w).comp ((TN).B g (Sum.inr w)) = zwPull (t4kI a) g w := by
  rw [← p1bx10_H_zero ha η h, P1Bu1Tr.HB _ ha]

/-- `(B g)₂ = 0` where `g ∘ I_a = 0` or `b_a ∘ I_a = 1`. -/
lemma p1bx10_B_van2 {w : S2} {g : Form E2 sphere3}
    (h : g (t4kI a w) = 0 ∨ zyB a (t4kI a w) = 1) : (TN).B g (Sum.inr w) = 0 := by
  rw [P1Bu1Tr.B_inr, p1bu1Cut_inr]
  refine ContinuousLinearMap.ext fun v => ?_
  change Neck.F4 (zyB a (t4kI a w)) • (TN).Ki (t4kI a w) (g (t4kI a w) _) = 0
  rcases h with h | h
  · rw [h]
    change Neck.F4 (zyB a (t4kI a w)) • (TN).Ki (t4kI a w) (0 : E2) = 0
    rw [map_zero, smul_zero]
  · rw [h, P1Bu1Tr.F4_one, zero_smul]

/-- **The criterion for `H F = ϖ`.** -/
theorem p1bx10_crit {F : Form E2 twoSpheres} {om : Form E2 sphere3}
    (h1 : ∀ z, p1bu1Chi z ≠ 1 → (p1bu1M η z).comp (F (Sum.inl z)) = om z)
    (h2 : ∀ z, p1bu1Chi z = 1 → zyB a z ≠ 0 →
      (tangentCoordChange 𝓘(ℝ, E2) z (pt 2 : S2) z).comp (F (Sum.inl z)) =
        (tangentCoordChange 𝓘(ℝ, E2) (p1bu1G a η z) (pt 2 : S2) (p1bu1G a η z)).comp (om z))
    (h3 : ∀ w, zyB a (t4kI a w) ≠ 1 → F (Sum.inr w) =
      (tangentCoordChange 𝓘(ℝ, E2) (p1bu1G a η (t4kI a w)) (pt 2 : S2)
        (p1bu1G a η (t4kI a w))).comp (zwPull (t4kI a) om w)) :
    (TN).H F = om := by
  refine funext fun z : S2 => ?_
  by_cases hc : (TN).χ z = 1
  · have hc' : p1bu1Chi z = 1 := hc
    have hne : p1bu1Chi z ≠ 0 := by rw [hc']; exact one_ne_zero
    rw [P1Bu1Tr.H_of_eq _ hc]
    have key : p1bu1Glu a ((TN).Q F) z = ((TN).Ki z).comp (om z) := by
      change zyB a z • ((TN).χ z • (tangentCoordChange 𝓘(ℝ, E2) z (pt 2 : S2) z).comp
        (F (Sum.inl z))) + (1 - zyB a z) • zyQ a ((TN).Q F) z = _
      have e1 : zyB a z • ((TN).χ z • (tangentCoordChange 𝓘(ℝ, E2) z (pt 2 : S2) z).comp
          (F (Sum.inl z))) = zyB a z • ((TN).Ki z).comp (om z) := by
        by_cases h0 : zyB a z = 0
        · rw [h0, zero_smul, zero_smul]
        · rw [hc, one_smul, h2 z hc' h0]; rfl
      have e2 : (1 - zyB a z) • zyQ a ((TN).Q F) z =
          (1 - zyB a z) • ((TN).Ki z).comp (om z) := by
        by_cases h0 : zyB a z = 1
        · rw [h0, sub_self, zero_smul, zero_smul]
        · congr 1
          refine ContinuousLinearMap.ext fun v => ?_
          have h3' := h3 (t4kI a z) (by rw [t4kI_invol ha]; exact h0)
          change F (Sum.inr (t4kI a z)) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI a) z v) = _
          rw [h3', t4kI_invol ha]
          exact congrArg _ (congrArg (fun T : E2 →L[ℝ] E2 => T v)
            (congrFun (zwPull_I_I ha om) z))
      rw [e1, e2, ← add_smul, add_sub_cancel, one_smul]
    rw [key, ← ContinuousLinearMap.comp_assoc, (TN).hK z hne, ContinuousLinearMap.id_comp]
  · rw [P1Bu1Tr.H_of_ne _ hc]
    exact h1 z hc

end Glue

end GWMemoir
