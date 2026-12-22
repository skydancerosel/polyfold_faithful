import GWMemoir.P1BunU5
import GWMemoir.P1BunY8

/-!
# The gluing of forms along a pair of maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the hat gluing,
Theorem 2.50, pp. 49–52) and (4.18) (p. 116).

For a pair of maps `W` on two spheres and a pair `Φ` of forms along `W` let `Γ` be the change of
charts to the chart at `e₂`.  The glued form over `b ≠ 0`,

`Γ⁻¹ (β Γ Φ₁ + (1 - β) I_b^*(Γ Φ₂))`,

depends only on `W`, `Φ` at `z` and `I_b z`, and the maps `H` of the charts are of this form.

* `p1bucPm`, `p1bucMm`: the glued map on the two spheres; `p1bucPf`, `p1bucMf`: the glued form;
* **`p1buc6_H`**: `H F` for the transports `p1byTr`; **`p1buc6_WP`, `p1buc6_WM`**: the forms
  `p1bxWP`, `p1bxWM` of a chart on two spheres;
* `p1buc6_congr`: the dependence on `W`, `Φ`; `p1buc6_far`, `p1buc6_far'`: the values away from the
  neck; **`p1buc6_crit`**: the condition at one point for `⊕_b Φ = R`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The definitions -/

section Defs

variable (b : ℂ) (W : twoSpheres.S → S2) (Φ : Form E2 twoSpheres)

/-- The two forms in the chart at `e₂`. -/
def p1bucTp : Form E2 sphere3 := fun z => (p1bxTo (W (Sum.inl z))).comp (Φ (Sum.inl z))
def p1bucTm : Form E2 sphere3 := fun w => (p1bxTo (W (Sum.inr w))).comp (Φ (Sum.inr w))

open Classical in
/-- **The glued map**, on the first sphere. -/
def p1bucPm (z : S2) : S2 := if b = 0 then W (Sum.inl z) else p1NGl stdCutoff b W z

open Classical in
/-- The glued map, on the second sphere. -/
def p1bucMm (w : S2) : S2 := if b = 0 then W (Sum.inr w) else p1NGl stdCutoff b W (t4kI b w)

open Classical in
/-- **The glued form**, on the first sphere. -/
def p1bucPf : Form E2 sphere3 := fun z =>
  if b = 0 ∨ zyB b z = 1 then Φ (Sum.inl z) else
    (p1bxFr (p1NGl stdCutoff b W z)).comp (zyB b z • p1bucTp W Φ z +
      (1 - zyB b z) • zwPull (t4kI b) (p1bucTm W Φ) z)

open Classical in
/-- The glued form, on the second sphere. -/
def p1bucMf : Form E2 sphere3 :=
  if b = 0 then zwSide Sum.inr Φ else zwPull (t4kI b) (p1bucPf b W Φ)

variable {b W Φ}

lemma p1buc6_far {z : S2} (h : b = 0 ∨ zyB b z = 1) : p1bucPf b W Φ z = Φ (Sum.inl z) := if_pos h

lemma p1buc6_ne {z : S2} (h0 : b ≠ 0) (h : zyB b z ≠ 1) : p1bucPf b W Φ z =
    (p1bxFr (p1NGl stdCutoff b W z)).comp (zyB b z • p1bucTp W Φ z +
      (1 - zyB b z) • zwPull (t4kI b) (p1bucTm W Φ) z) := if_neg (not_or.2 ⟨h0, h⟩)

lemma p1buc6_Pm0 (h : b = 0) (z : S2) : p1bucPm b W z = W (Sum.inl z) := if_pos h
lemma p1buc6_Pm1 (h : b ≠ 0) (z : S2) : p1bucPm b W z = p1NGl stdCutoff b W z := if_neg h
lemma p1buc6_Mm0 (h : b = 0) (z : S2) : p1bucMm b W z = W (Sum.inr z) := if_pos h
lemma p1buc6_Mm1 (h : b ≠ 0) (z : S2) : p1bucMm b W z = p1NGl stdCutoff b W (t4kI b z) := if_neg h
lemma p1buc6_Mf0 (h : b = 0) : p1bucMf b W Φ = zwSide Sum.inr Φ := if_pos h
lemma p1buc6_Mf1 (h : b ≠ 0) : p1bucMf b W Φ = zwPull (t4kI b) (p1bucPf b W Φ) := if_neg h

lemma p1buc6_mfar {z : S2} (h : b = 0 ∨ zyB b z = 1) : p1bucPm b W z = W (Sum.inl z) := by
  by_cases h0 : b = 0
  · exact p1buc6_Pm0 h0 z
  · rw [p1buc6_Pm1 h0]
    by_cases hn : z = -pt 2
    · exact if_pos (Or.inl hn)
    · exact p1NGl_of_one W (by rw [← h.resolve_left h0]; exact (t4kG_of hn).symm)

/-- **The chart reading of the glued map** where `b_b ≠ 1`. -/
lemma p1buc6_gl (hb : b ∈ t4kΛ) {z : S2} (h : zyB b z ≠ 1) : p1NGl stdCutoff b W z =
    (φp).symm (zyB b z • φp (W (Sum.inl z)) + (1 - zyB b z) • φp (W (Sum.inr (t4kI b z)))) := by
  have hn : z ≠ -pt 2 := fun hn => h (by rw [hn]; exact t4kG_neg _)
  have e : zyB b z = nodeSec_b stdCutoff (glLength b) (nodeU_chart z) := t4kG_of hn
  rw [p1NGl, if_neg (not_or.2 ⟨hn, by rw [← e]; exact h⟩), nodeSec_G, if_neg hn]
  by_cases h0 : nodeU_chart z = 0
  · have h2 : z = pt 2 := (nodeSa_chi_eq_zero_iff hn).1 h0
    have e0 : zyB b z = 0 := by rw [h2]; exact t4kG_pt2 _
    rw [if_pos h0, e0, zero_smul, zero_add, sub_zero, one_smul, h2, t4kI_pt2 hb]
  · rw [if_neg h0, e, t4kI_of hb hn h0]

lemma p1buc6_gl_src (hb : b ∈ t4kΛ) {z : S2} (h : zyB b z ≠ 1) :
    p1NGl stdCutoff b W z ∈ (φp).source := by
  rw [p1buc6_gl hb h]; exact s2_symm_mem_source _ _

/-- **The glued map depends on the values at `z` and `I_b z`.** -/
lemma p1buc6_mcongr (hb : ‖b‖ < 1 / 2) {W' : twoSpheres.S → S2} {z : S2}
    (h1 : W (Sum.inl z) = W' (Sum.inl z))
    (h2 : b ≠ 0 → zyB b z ≠ 1 → W (Sum.inr (t4kI b z)) = W' (Sum.inr (t4kI b z))) :
    p1bucPm b W z = p1bucPm b W' z := by
  by_cases h : b = 0 ∨ zyB b z = 1
  · rw [p1buc6_mfar h, p1buc6_mfar h, h1]
  · obtain ⟨h0, h⟩ := not_or.1 h
    rw [p1buc6_Pm1 h0, p1buc6_Pm1 h0, p1buc6_gl ⟨h0, hb⟩ h, p1buc6_gl ⟨h0, hb⟩ h, h1, h2 h0 h]

/-- **The glued form depends on the values at `z` and `I_b z`.** -/
lemma p1buc6_congr (hb : ‖b‖ < 1 / 2) {W' : twoSpheres.S → S2} {Φ' : Form E2 twoSpheres} {z : S2}
    (h1 : W (Sum.inl z) = W' (Sum.inl z)) (h1' : Φ (Sum.inl z) = Φ' (Sum.inl z))
    (h2 : b ≠ 0 → zyB b z ≠ 1 → W (Sum.inr (t4kI b z)) = W' (Sum.inr (t4kI b z)) ∧
      Φ (Sum.inr (t4kI b z)) = Φ' (Sum.inr (t4kI b z))) :
    p1bucPf b W Φ z = p1bucPf b W' Φ' z := by
  by_cases h : b = 0 ∨ zyB b z = 1
  · rw [p1buc6_far h, p1buc6_far h, h1']
  · obtain ⟨h0, h⟩ := not_or.1 h
    have hm := p1buc6_mcongr hb h1 fun h0 h => (h2 h0 h).1
    rw [p1buc6_Pm1 h0, p1buc6_Pm1 h0] at hm
    rw [p1buc6_ne h0 h, p1buc6_ne h0 h, hm]
    have e1 : p1bucTp W Φ z = p1bucTp W' Φ' z := by
      change (p1bxTo (W (Sum.inl z))).comp (Φ (Sum.inl z)) =
        (p1bxTo (W' (Sum.inl z))).comp (Φ' (Sum.inl z))
      rw [h1, h1']
    have e2 : zwPull (t4kI b) (p1bucTm W Φ) z = zwPull (t4kI b) (p1bucTm W' Φ') z := by
      refine congrArg (fun L : E2 →L[ℝ] E2 => L.comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI b) z : E2 →L[ℝ] E2)) ?_
      change (p1bxTo (W (Sum.inr (t4kI b z)))).comp (Φ (Sum.inr (t4kI b z))) =
        (p1bxTo (W' (Sum.inr (t4kI b z)))).comp (Φ' (Sum.inr (t4kI b z)))
      rw [(h2 h0 h).1, (h2 h0 h).2]
    rw [e1, e2]

lemma p1buc6_mfar' (hb : ‖b‖ < 1 / 2) {w : S2} (hw : W (Sum.inr w) ∈ (φp).source)
    (h : b = 0 ∨ zyB b (t4kI b w) = 0) : p1bucMm b W w = W (Sum.inr w) := by
  by_cases h0 : b = 0
  · exact p1buc6_Mm0 h0 w
  · have h' := h.resolve_left h0
    rw [p1buc6_Mm1 h0, p1buc6_gl ⟨h0, hb⟩ (by rw [h']; exact zero_ne_one), h', zero_smul, zero_add,
      sub_zero, one_smul, t4kI_invol ⟨h0, hb⟩, (φp).left_inv hw]

lemma p1buc6_far' (hb : ‖b‖ < 1 / 2) {w : S2} (hw : W (Sum.inr w) ∈ (φp).source)
    (h : b = 0 ∨ zyB b (t4kI b w) = 0) : p1bucMf b W Φ w = Φ (Sum.inr w) := by
  by_cases h0 : b = 0
  · rw [p1buc6_Mf0 h0]; rfl
  · have h' := h.resolve_left h0
    have hm := p1buc6_mfar' (W := W) hb hw h
    rw [p1buc6_Mm1 h0] at hm
    rw [p1buc6_Mf1 h0]
    refine ContinuousLinearMap.ext fun v => ?_
    change p1bucPf b W Φ (t4kI b w) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI b) w v) = _
    rw [p1buc6_ne h0 (by rw [h']; exact zero_ne_one), h', zero_smul, zero_add, sub_zero, one_smul,
      hm]
    have e := congrArg (fun T : E2 →L[ℝ] E2 => T v)
      (congrFun (zwPull_I_I ⟨h0, hb⟩ (p1bucTm W Φ)) w)
    exact (congrArg (p1bxFr (W (Sum.inr w))) e).trans
      (congrArg (fun T : E2 →L[ℝ] E2 => T (Φ (Sum.inr w) v)) (p1bxFr_To hw))

end Defs

/-! ## 2. The maps `H` of the charts -/

section HF

variable {a : ℂ} (ha : a ∈ t4kΛ)

include ha in
/-- **`H F` for transports along a glued map.** -/
theorem p1buc6_H (T : P1Bu1Tr E2 a) {W : twoSpheres.S → S2} {Φ F : Form E2 twoSpheres}
    (hK : ∀ z, T.K z = p1bxFr (p1NGl stdCutoff a W z)) (hχ : T.χ = p1bu1Chi)
    (hΓ : ∀ z : S2, 1 / 2 ≤ p1nsHt z → T.Γ z = (p1bxTo (W (Sum.inl z))).comp (T.M z))
    (hs : ∀ z : S2, 1 / 2 ≤ p1nsHt z → W (Sum.inl z) ∈ (φp).source)
    (h1 : ∀ z, Φ (Sum.inl z) = (T.M z).comp (F (Sum.inl z)))
    (h2 : ∀ w, (p1bxTo (W (Sum.inr w))).comp (Φ (Sum.inr w)) = F (Sum.inr w)) :
    T.H F = p1bucPf a W Φ := by
  refine funext fun z : S2 => ?_
  by_cases hc : T.χ z = 1
  · have hz : 1 / 2 ≤ p1nsHt z := by
      have : p1bu1Chi z ≠ 0 := by rw [← hχ, hc]; exact one_ne_zero
      linarith [p1bu1Chi_ht this]
    rw [P1Bu1Tr.H_of_eq _ hc, hK]
    by_cases hb : zyB a z = 1
    · rw [p1buc6_far (Or.inr hb), P1Bu1Tr.glu_of_b hb, h1]
      change (p1bxFr _).comp (T.χ z • (T.Γ z).comp (F (Sum.inl z))) = _
      have hm := p1buc6_mfar (W := W) (Or.inr hb)
      rw [p1buc6_Pm1 ha.1] at hm
      rw [hc, one_smul, hΓ z hz, hm, ← ContinuousLinearMap.comp_assoc,
        ← ContinuousLinearMap.comp_assoc, p1bxFr_To (hs z hz), ContinuousLinearMap.id_comp]
    · rw [p1buc6_ne ha.1 hb]
      congr 1
      change zyB a z • (T.χ z • (T.Γ z).comp (F (Sum.inl z))) + (1 - zyB a z) • zyQ a (T.Q F) z = _
      have e2 : p1bucTm W Φ = zwSide Sum.inr (T.Q F) := funext h2
      have e1 : p1bucTp W Φ z = ((p1bxTo (W (Sum.inl z))).comp (T.M z)).comp (F (Sum.inl z)) := by
        change (p1bxTo (W (Sum.inl z))).comp (Φ (Sum.inl z)) = _
        rw [h1, ContinuousLinearMap.comp_assoc]
      rw [hc, one_smul, hΓ z hz, e2, e1]
  · rw [P1Bu1Tr.H_of_ne _ hc, p1buc6_far (Or.inr (T.b_eq hc)), h1]

/-- The pair of forms along `exp(η)` of a pair of forms along `(id, e₂)`. -/
def p1bucOm (η : Section E2 twoSpheres) (F : Form E2 twoSpheres) : Form E2 twoSpheres :=
  p1byTwo (fun z => (p1bu1M η z).comp (F (Sum.inl z)))
    fun w => (p1bxKM η w).comp (F (Sum.inr w))

lemma p1buc6_To_KM (η : Section E2 twoSpheres) (w : S2) (L : E2 →L[ℝ] E2) :
    (p1bxTo (p1bxPre η (Sum.inr w))).comp ((p1bxKM η w).comp L) = L := by
  rw [← ContinuousLinearMap.comp_assoc]
  exact (congrArg (fun T : E2 →L[ℝ] E2 => T.comp L) (p1bxTo_Fr (p1bxPre_inr_source η w))).trans
    (ContinuousLinearMap.id_comp _)

/-- `To ∘ M = To` at height `≥ 1/2`. -/
lemma p1buc6_To_M (η : Section E2 twoSpheres) {z : S2} (hz : 1 / 2 ≤ p1nsHt z) :
    (p1bxTo (p1bxPre η (Sum.inl z))).comp (p1bu1M η z) = p1bxTo z := by
  rw [p1bx10_M η hz, ← ContinuousLinearMap.comp_assoc]
  exact (congrArg (fun T : E2 →L[ℝ] E2 => T.comp (p1bxTo z))
    (p1bxTo_Fr (p1bxPre_inl_source η hz))).trans (ContinuousLinearMap.id_comp _)

variable {b : ℂ} (hb : ‖b‖ < 1 / 2) (η : Section E2 twoSpheres) (F : Form E2 twoSpheres)

include hb in
/-- **`W⁺` of a chart on two spheres.** -/
theorem p1buc6_WP : p1bxWP b η F = p1bucPf b (p1bxPre η) (p1bucOm η F) := by
  by_cases h0 : b = 0
  · refine funext fun z : S2 => ?_
    exact (p1bx11_WP_far η hb (Or.inl h0) F).trans
      (p1buc6_far (W := p1bxPre η) (Φ := p1bucOm η F) (Or.inl h0)).symm
  · have ha := p1bx11_mem hb h0
    rw [p1bxWP, dif_pos ha]
    exact p1buc6_H ha _ (fun _ => rfl) rfl (fun z hz => (p1buc6_To_M η hz).symm)
      (fun z hz => p1bxPre_inl_source η hz) (fun _ => rfl) fun w => p1buc6_To_KM η w _

include hb in
/-- **`W⁻` of a chart on two spheres.** -/
theorem p1buc6_WM : p1bxWM b η F = p1bucMf b (p1bxPre η) (p1bucOm η F) := by
  by_cases h0 : b = 0
  · refine funext fun z : S2 => ?_
    exact (p1bx11_WM_far η hb (Or.inl h0) F).trans
      (congrFun (p1buc6_Mf0 (W := p1bxPre η) (Φ := p1bucOm η F) h0) z).symm
  · have ha := p1bx11_mem hb h0
    have h := p1buc6_WP hb η F
    rw [p1bxWP, dif_pos ha] at h
    rw [p1bxWM, dif_pos ha, p1buc6_Mf1 h0, h]

lemma p1buc6_MP : p1bxMP b η = p1bucPm b (p1bxPre η) := rfl
lemma p1buc6_MM : p1bxMM b η = p1bucMm b (p1bxPre η) := rfl

end HF

/-! ## 3. The condition at one point -/

section Crit

variable {b : ℂ} {W : twoSpheres.S → S2} {Φ : Form E2 twoSpheres}

/-- **`⊕_b Φ = R` at `z`.** -/
theorem p1buc6_crit (hb : ‖b‖ < 1 / 2) {R : Form E2 sphere3} {z : S2}
    (h1 : z ∈ p1bxWp b → (Φ (Sum.inl z) = R z ∧ (b = 0 ∨ zyB b z = 1)) ∨
      (W (Sum.inl z) ∈ (φp).source ∧ (p1bxTo (W (Sum.inl z))).comp (Φ (Sum.inl z)) =
        (p1bxTo (p1bucPm b W z)).comp (R z)))
    (h2 : b ≠ 0 → zyB b z ≠ 1 →
      (p1bxTo (W (Sum.inr (t4kI b z)))).comp (Φ (Sum.inr (t4kI b z))) =
        (p1bxTo (p1bucMm b W (t4kI b z))).comp (zwPull (t4kI b) R (t4kI b z))) :
    p1bucPf b W Φ z = R z := by
  by_cases h : b = 0 ∨ zyB b z = 1
  · rw [p1buc6_far h]
    have hW : z ∈ p1bxWp b := h.imp_right fun h => by rw [h]; exact one_ne_zero
    rcases h1 hW with h3 | ⟨h3, h4⟩
    · exact h3.1
    · rw [p1buc6_mfar h] at h4
      have h5 := congrArg (fun T : E2 →L[ℝ] E2 => (p1bxFr (W (Sum.inl z))).comp T) h4
      rwa [← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc, p1bxFr_To h3,
        ContinuousLinearMap.id_comp, ContinuousLinearMap.id_comp] at h5
  · obtain ⟨h0, h⟩ := not_or.1 h
    have ha : b ∈ t4kΛ := ⟨h0, hb⟩
    have e1 : zyB b z • p1bucTp W Φ z =
        zyB b z • (p1bxTo (p1NGl stdCutoff b W z)).comp (R z) := by
      by_cases hz : zyB b z = 0
      · rw [hz, zero_smul, zero_smul]
      · rcases h1 (Or.inr hz) with h3 | ⟨-, h4⟩
        · exact absurd h3.2 (not_or.2 ⟨h0, h⟩)
        · rw [p1buc6_Pm1 h0] at h4
          exact congrArg _ h4
    have e2 : zwPull (t4kI b) (p1bucTm W Φ) z = (p1bxTo (p1NGl stdCutoff b W z)).comp (R z) := by
      refine ContinuousLinearMap.ext fun v => ?_
      have h3 := h2 h0 h
      rw [p1buc6_Mm1 h0, t4kI_invol ha] at h3
      change ((p1bxTo (W (Sum.inr (t4kI b z)))).comp (Φ (Sum.inr (t4kI b z))))
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI b) z v) = _
      rw [h3]
      exact congrArg _ (congrArg (fun T : E2 →L[ℝ] E2 => T v) (congrFun (zwPull_I_I ha R) z))
    rw [p1buc6_ne h0 h, e1, e2, ← add_smul, add_sub_cancel, one_smul,
      ← ContinuousLinearMap.comp_assoc, p1bxFr_To (p1buc6_gl_src ha h), ContinuousLinearMap.id_comp]

/-- **The value of the first form**: `Γ Φ₁ = Γ' R` where `⊕_b Φ = R` near `W` for `b = 0`. -/
lemma p1buc6_eq_of_To {p : S2} (hp : p ∈ (φp).source) {A B : E2 →L[ℝ] E2}
    (h : (p1bxTo p).comp A = (p1bxTo p).comp B) : A = B := by
  have h5 := congrArg (fun T : E2 →L[ℝ] E2 => (p1bxFr p).comp T) h
  rwa [← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc, p1bxFr_To hp,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.id_comp] at h5

/-- `b_b(z) ≠ 0` implies that `I_b z` is near `e₂`. -/
lemma p1buc6_ht_I (hb : b ∈ t4kΛ) {z : S2} (h : zyB b z ≠ 0) : 43 / 50 < p1nsHt (t4kI b z) := by
  by_contra hc
  have := (p1bz11_far_ht hb (not_lt.1 hc)).2
  rw [t4kI_invol hb] at this
  exact h this

end Crit

end GWMemoir
