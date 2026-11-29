import GWMemoir.Prop411Terms

/-!
# Proposition 4.11: the extra terms on representatives

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Appendix 5.5 (pp. 160–164).

For `0 < |a| < 1/2` and a representative `(c, u, v)`:
* `p411_XDs_eq`: the four terms `p411_tDs` give `Φ̂_a⁻¹([β_a'(u - τv)], 0)`;
* `p411_XCs_eq`: the twelve terms `p411_tCm`, `p411_tCP`, `p411_tCN` give
  `Φ̂_a⁻¹(0, β_a'(u + τv) - 2c'β_a')`, `c' = ½([u]_{R/2} + [v]_{-R/2})`.
-/

open Set Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

noncomputable section

namespace GWMemoir.Neck

section Psi

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {R : ℝ} (hR2 : 2 ≤ R) (ϑ : ℝ) (m : ℕ)

lemma p411_psiHat_inl (w : H (2 + m) (δ_nonneg δ h0 hmono m)) :
    PsiHat 2 δ h0 hmono hβ hR2 ϑ m (qZo 2 δ h0 hmono (R := R) m w, 0) =
      (qPo 2 δ h0 hmono m (mulHL _ (m3 hβ R (2 + m)) w),
        qNo 2 δ h0 hmono m (shH (-R) (-ϑ) (mulHL _ (m4 hβ R (2 + m)) w))) := by
  refine Prod.ext ?_ ?_
  · change PPh 2 δ h0 hmono hβ hR2 m (qZo 2 δ h0 hmono (R := R) m w) -
      WPh 2 δ h0 hmono hβ (R := R) m 0 = _
    rw [map_zero, sub_zero]; rfl
  · change PNh 2 δ h0 hmono hβ hR2 ϑ m (qZo 2 δ h0 hmono (R := R) m w) +
      WNh 2 δ h0 hmono hβ (R := R) ϑ m 0 = _
    rw [map_zero, add_zero]; rfl

lemma p411_psiHat_inr (w : (scCylOff 2 δ h0 hmono) m) :
    PsiHat 2 δ h0 hmono hβ hR2 ϑ m (0, w) =
      (-qPo 2 δ h0 hmono m (mulHL _ (m4 hβ R (2 + m)) w),
        qNo 2 δ h0 hmono m (shH (-R) (-ϑ) (mulHL _ (m3 hβ R (2 + m)) w))) := by
  refine Prod.ext ?_ ?_
  · change PPh 2 δ h0 hmono hβ hR2 m 0 - WPh 2 δ h0 hmono hβ (R := R) m w = _
    rw [map_zero, zero_sub]; rfl
  · change PNh 2 δ h0 hmono hβ hR2 ϑ m 0 + WNh 2 δ h0 hmono hβ (R := R) ϑ m w = _
    rw [map_zero, zero_add]; rfl

lemma p411_psiHat_inr' (w : (scCylOff 2 δ h0 hmono) m) :
    PsiHat 2 δ h0 hmono hβ hR2 ϑ m (0, w) =
      -ePo 2 δ h0 hmono m (mulHL _ (m4 hβ R (2 + m)) w) +
        eNo 2 δ h0 hmono m (shH (-R) (-ϑ) (mulHL _ (m3 hβ R (2 + m)) w)) := by
  rw [p411_psiHat_inr]
  refine Prod.ext ?_ ?_
  · change _ = -qPo 2 δ h0 hmono m _ + 0
    rw [add_zero]
  · change _ = -0 + qNo 2 δ h0 hmono m _
    rw [neg_zero, zero_add]

end Psi

section Pair

variable {P N : Type*} [AddCommGroup P] [Module ℝ P] [AddCommGroup N] [Module ℝ N]

lemma p411_pair4 (x₁ x₂ : P) (y₁ y₂ : N) :
    ((x₁ - x₂, y₁ - y₂) : P × N) = (x₁, 0) + (-1 : ℝ) • (x₂, 0) + (0, y₁) + (-1 : ℝ) • (0, y₂) := by
  ext <;> simp <;> abel

lemma p411_pair12 (A B T : P) (A' B' T' : N) (c p₁ p₂ p₃ p₄ : ℝ)
    (hc : c = 1 / 2 * (p₁ + p₂) + 1 / 2 * (p₃ + p₄)) :
    ((-(A + B + c • (-2 : ℝ) • T), A' + B' + c • (-2 : ℝ) • T') : P × N) =
      (-1 : ℝ) • (A, 0) + (-1 : ℝ) • (B, 0) + (0, A') + (0, B') +
        ((p₁ • T, 0) + (p₂ • T, 0) + (p₃ • T, 0) + (p₄ • T, 0)) +
        ((-1 : ℝ) • (0, p₁ • T') + (-1 : ℝ) • (0, p₂ • T') + (-1 : ℝ) • (0, p₃ • T') +
          (-1 : ℝ) • (0, p₄ • T')) := by
  subst hc
  ext <;> simp <;> module

end Pair

section Match

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {a : ℂ} (h : P411Par a) (m : ℕ)

local notation "hdm" m => δ_nonneg δ h0 hmono m

include h in
theorem p411_XDs_eq (c₀ : ℝ) (u v : H (3 + m) (hdm m)) :
    p411_XDs δ h0 hmono hβ a m (c₀, (u, v)) =
      PsiHat 2 δ h0 hmono hβ (two_le_glLength h.1 h.2) (glTwist a) m
        (qZo 2 δ h0 hmono (R := glLength a) m
          (p411_eZ δ h0 hmono hβ (R := glLength a) (glTwist a) m u v), 0) := by
  have ha : a ∈ omgA := h
  rw [p411_psiHat_inl]
  simp only [p411_XDs, p411_sum4]
  rw [Polyfold.ScOperator.add_apply, Polyfold.ScOperator.add_apply, Polyfold.ScOperator.add_apply]
  set R := glLength a
  set ϑ := glTwist a
  have e0 : fam0K (p411_tDs δ h0 hmono hβ 0) a m (c₀, (u, v)) =
      (qPo 2 δ h0 hmono m (mulHL (kq β R F3) (mult_kq hβ contDiff_F3 _) (p411_lo δ h0 hmono m u)),
        0) := by
    rw [fam0K_of_mem _ ha]
    exact congrArg (fun w => ((qPo 2 δ h0 hmono m w, 0) : (scFHat 2 δ h0 hmono) m))
      (p411_stK_AB hβ contDiff_F3 (cc a) _)
  have e1 : fam0K (p411_tDs δ h0 hmono hβ 1) a m (c₀, (u, v)) =
      (-1 : ℝ) • (qPo 2 δ h0 hmono m (mulHL (kq β R F3) (mult_kq hβ contDiff_F3 _)
        (shH R ϑ (p411_lo δ h0 hmono m v))), 0) := by
    rw [fam0K_of_mem _ ha]
    exact congrArg (fun w => (-1 : ℝ) • ((qPo 2 δ h0 hmono m w, 0) : (scFHat 2 δ h0 hmono) m))
      (p411_stK_AC hβ contDiff_F3 (cc a) _)
  have e2 : fam0K (p411_tDs δ h0 hmono hβ 2) a m (c₀, (u, v)) =
      (0, qNo 2 δ h0 hmono m (shH (-R) (-ϑ)
        (mulHL (kq β R F4) (mult_kq hβ contDiff_F4 _) (p411_lo δ h0 hmono m u)))) := by
    rw [fam0K_of_mem _ ha]
    exact congrArg (fun w => ((0, qNo 2 δ h0 hmono m w) : (scFHat 2 δ h0 hmono) m))
      (p411_stK_DB hβ contDiff_F4 (cc a) _)
  have e3 : fam0K (p411_tDs δ h0 hmono hβ 3) a m (c₀, (u, v)) =
      (-1 : ℝ) • (0, qNo 2 δ h0 hmono m (shH (-R) (-ϑ)
        (mulHL (kq β R F4) (mult_kq hβ contDiff_F4 _) (shH R ϑ (p411_lo δ h0 hmono m v))))) := by
    rw [fam0K_of_mem _ ha]
    exact congrArg (fun w => (-1 : ℝ) • ((0, qNo 2 δ h0 hmono m w) : (scFHat 2 δ h0 hmono) m))
      (p411_stK_DC hβ contDiff_F4 (cc a) _)
  rw [e0, e1, e2, e3]
  simp only [p411_eZ, map_sub, p411_mul_dβ hβ contDiff_F3, p411_mul_dβ hβ contDiff_F4]
  exact (p411_pair4 _ _ _ _).symm

end Match

section MatchC

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {a : ℂ} (h : P411Par a) (m : ℕ)

local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "Fm" => (scFHat 2 δ h0 hmono) m

lemma p411_fst_add (x y : Fm) : (x + y).1 = x.1 + y.1 := rfl
lemma p411_snd_add (x y : Fm) : (x + y).2 = x.2 + y.2 := rfl
lemma p411_fst_smul (r : ℝ) (x : Fm) : (r • x).1 = r • x.1 := rfl
lemma p411_snd_smul (r : ℝ) (x : Fm) : (r • x).2 = r • x.2 := rfl

lemma p411_incl_rk2 {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) (c : ℝ × ℝ)
    (w : H (3 + m) (hdm m)) :
    gkInclSc δ h0 hmono m (stK (gkRk2 hβ hF) α γ (3 + m) (hdm m) c w) =
      pairing gkK2 memLp_gkK2 (valCLM (3 + m) (hdm m) (shH (γ c).1 (γ c).2 w)) •
        shH (α c).1 (α c).2 (toH (2 + m) (hdm m) (isTest_kq (R := 0) hβ hF)) := by
  rw [p411_stK_rk2 hβ hF]
  change inclH (hdm m) (hdm m) _ le_rfl _ = _
  rw [map_smul, inclH_shH, inclH_toH]

include h in
theorem p411_XCs_eq (c₀ : ℝ) (u v : H (3 + m) (hdm m)) :
    p411_XCs δ h0 hmono hβ a m (c₀, (u, v)) =
      PsiHat 2 δ h0 hmono hβ (two_le_glLength h.1 h.2) (glTwist a) m
        (0, p411_eC δ h0 hmono hβ (R := glLength a) (glTwist a) m
          ((1 / 2 : ℝ) * trH (hm3 m) (glLength a / 2) u +
            (1 / 2 : ℝ) * trH (hm3 m) (-(glLength a / 2)) v) u v) := by
  have ha : a ∈ omgA := h
  have hc : cc a = (glLength a, glTwist a) := rfl
  rw [p411_psiHat_inr]
  simp only [p411_XCs, p411_sum4]
  repeat rw [Polyfold.ScOperator.add_apply]
  set R := glLength a
  set ϑ := glTwist a
  set lu := p411_lo δ h0 hmono m u
  set lv := p411_lo δ h0 hmono m v
  set T4 := shH (R / 2) 0 (toH (2 + m) (hdm m) (isTest_kq (R := 0) hβ contDiff_F4))
  set T3 := shH (-(R / 2)) (-ϑ) (toH (2 + m) (hdm m) (isTest_kq (R := 0) hβ contDiff_F3))
  set p1 := pairing gkK1 memLp_gkK1 (valCLM (2 + m) (hdm m) (shH (-(R / 2)) 0
    (p411_d3 δ h0 hmono m false u)))
  set p2 := pairing gkK2 memLp_gkK2 (valCLM (3 + m) (hdm m) (shH (-(R / 2)) 0 u))
  set p3 := pairing gkK1 memLp_gkK1 (valCLM (2 + m) (hdm m) (shH (R / 2) 0
    (p411_d3 δ h0 hmono m false v)))
  set p4 := pairing gkK2 memLp_gkK2 (valCLM (3 + m) (hdm m) (shH (R / 2) 0 v))
  set QP := qPo 2 δ h0 hmono m
  set QN := qNo 2 δ h0 hmono m
  set A := mulHL (kq β R F4) (mult_kq hβ contDiff_F4 (2 + m)) lu
  set B := mulHL (kq β R F4) (mult_kq hβ contDiff_F4 (2 + m)) (shH R ϑ lv)
  set A' := shH (-R) (-ϑ) (mulHL (kq β R F3) (mult_kq hβ contDiff_F3 (2 + m)) lu)
  set B' := shH (-R) (-ϑ) (mulHL (kq β R F3) (mult_kq hβ contDiff_F3 (2 + m)) (shH R ϑ lv))
  have q0 : fam0K (p411_tCm δ h0 hmono hβ 0) a m (c₀, (u, v)) = (-1 : ℝ) • ((QP A, 0) : Fm) := by
    rw [fam0K_of_mem _ ha]
    exact congrArg (fun w => (-1 : ℝ) • ((QP w, 0) : Fm)) (p411_stK_AB hβ contDiff_F4 _ _)
  have q1 : fam0K (p411_tCm δ h0 hmono hβ 1) a m (c₀, (u, v)) = (-1 : ℝ) • ((QP B, 0) : Fm) := by
    rw [fam0K_of_mem _ ha]
    exact congrArg (fun w => (-1 : ℝ) • ((QP w, 0) : Fm)) (p411_stK_AC hβ contDiff_F4 _ _)
  have q2 : fam0K (p411_tCm δ h0 hmono hβ 2) a m (c₀, (u, v)) = ((0, QN A') : Fm) := by
    rw [fam0K_of_mem _ ha]
    exact congrArg (fun w => ((0, QN w) : Fm)) (p411_stK_DB hβ contDiff_F3 _ _)
  have q3 : fam0K (p411_tCm δ h0 hmono hβ 3) a m (c₀, (u, v)) = ((0, QN B') : Fm) := by
    rw [fam0K_of_mem _ ha]
    exact congrArg (fun w => ((0, QN w) : Fm)) (p411_stK_DC hβ contDiff_F3 _ _)
  have r0 : fam0K (p411_tCP δ h0 hmono hβ 0) a m (c₀, (u, v)) = ((p1 • QP T4, 0) : Fm) := by
    have X : stK (gkRk1 hβ contDiff_F4) lA lB (2 + m) (hdm m) (cc a) (p411_d3 δ h0 hmono m false u) = p1 • T4 := by
      rw [p411_stK_rk1 hβ contDiff_F4, hc, lA_apply, lB_apply]
    rw [fam0K_of_mem _ ha, ← map_smul]
    exact congrArg (fun w => ((QP w, 0) : Fm)) X
  have r1 : fam0K (p411_tCP δ h0 hmono hβ 1) a m (c₀, (u, v)) = ((p2 • QP T4, 0) : Fm) := by
    have X : gkInclSc δ h0 hmono m (stK (gkRk2 hβ contDiff_F4) lA lB (3 + m) (hdm m) (cc a) u) = p2 • T4 := by
      rw [p411_incl_rk2 δ h0 hmono hβ m contDiff_F4, hc, lA_apply, lB_apply]
    rw [fam0K_of_mem _ ha, ← map_smul]
    exact congrArg (fun w => ((QP w, 0) : Fm)) X
  have r2 : fam0K (p411_tCP δ h0 hmono hβ 2) a m (c₀, (u, v)) = ((p3 • QP T4, 0) : Fm) := by
    have X : stK (gkRk1 hβ contDiff_F4) lA lA (2 + m) (hdm m) (cc a) (p411_d3 δ h0 hmono m false v) = p3 • T4 := by
      rw [p411_stK_rk1 hβ contDiff_F4, hc, lA_apply]
    rw [fam0K_of_mem _ ha, ← map_smul]
    exact congrArg (fun w => ((QP w, 0) : Fm)) X
  have r3 : fam0K (p411_tCP δ h0 hmono hβ 3) a m (c₀, (u, v)) = ((p4 • QP T4, 0) : Fm) := by
    have X : gkInclSc δ h0 hmono m (stK (gkRk2 hβ contDiff_F4) lA lA (3 + m) (hdm m) (cc a) v) = p4 • T4 := by
      rw [p411_incl_rk2 δ h0 hmono hβ m contDiff_F4, hc, lA_apply]
    rw [fam0K_of_mem _ ha, ← map_smul]
    exact congrArg (fun w => ((QP w, 0) : Fm)) X
  have n0 : fam0K (p411_tCN δ h0 hmono hβ 0) a m (c₀, (u, v)) = (-1 : ℝ) • ((0, p1 • QN T3) : Fm) := by
    have X : stK (gkRk1 hβ contDiff_F3) lD lB (2 + m) (hdm m) (cc a) (p411_d3 δ h0 hmono m false u) = p1 • T3 := by
      rw [p411_stK_rk1 hβ contDiff_F3, hc, lD_apply, lB_apply]
    rw [fam0K_of_mem _ ha, ← map_smul]
    exact congrArg (fun w => (-1 : ℝ) • ((0, QN w) : Fm)) X
  have n1 : fam0K (p411_tCN δ h0 hmono hβ 1) a m (c₀, (u, v)) = (-1 : ℝ) • ((0, p2 • QN T3) : Fm) := by
    have X : gkInclSc δ h0 hmono m (stK (gkRk2 hβ contDiff_F3) lD lB (3 + m) (hdm m) (cc a) u) = p2 • T3 := by
      rw [p411_incl_rk2 δ h0 hmono hβ m contDiff_F3, hc, lD_apply, lB_apply]
    rw [fam0K_of_mem _ ha, ← map_smul]
    exact congrArg (fun w => (-1 : ℝ) • ((0, QN w) : Fm)) X
  have n2 : fam0K (p411_tCN δ h0 hmono hβ 2) a m (c₀, (u, v)) = (-1 : ℝ) • ((0, p3 • QN T3) : Fm) := by
    have X : stK (gkRk1 hβ contDiff_F3) lD lA (2 + m) (hdm m) (cc a) (p411_d3 δ h0 hmono m false v) = p3 • T3 := by
      rw [p411_stK_rk1 hβ contDiff_F3, hc, lD_apply, lA_apply]
    rw [fam0K_of_mem _ ha, ← map_smul]
    exact congrArg (fun w => (-1 : ℝ) • ((0, QN w) : Fm)) X
  have n3 : fam0K (p411_tCN δ h0 hmono hβ 3) a m (c₀, (u, v)) = (-1 : ℝ) • ((0, p4 • QN T3) : Fm) := by
    have X : gkInclSc δ h0 hmono m (stK (gkRk2 hβ contDiff_F3) lD lA (3 + m) (hdm m) (cc a) v) = p4 • T3 := by
      rw [p411_incl_rk2 δ h0 hmono hβ m contDiff_F3, hc, lD_apply, lA_apply]
    rw [fam0K_of_mem _ ha, ← map_smul]
    exact congrArg (fun w => (-1 : ℝ) • ((0, QN w) : Fm)) X
  rw [q0, q1, q2, q3, r0, r1, r2, r3, n0, n1, n2, n3]
  have hu := p411_trH_eq δ h0 hmono m (R / 2) u
  have hv := p411_trH_eq δ h0 hmono m (-(R / 2)) v
  rw [neg_neg] at hv
  have e4 := p411_mul_toH (n := 2 + m) (hd := hdm m) hβ contDiff_F4 R
  have e3 := p411_mul_toH (n := 2 + m) (hd := hdm m) hβ contDiff_F3 R
  have hsh : shH (-R) (-ϑ) (shH (R / 2) 0 (toH (2 + m) (hdm m) (isTest_kq (R := 0) hβ contDiff_F3)))
      = T3 := by
    rw [shH_comp_shH]; exact shH_congr (by ring) (by ring) _
  have hc' : (1 / 2 : ℝ) * trH (hm3 m) (R / 2) u + (1 / 2 : ℝ) * trH (hm3 m) (-(R / 2)) v =
      1 / 2 * (p1 + p2) + 1 / 2 * (p3 + p4) := by rw [hu, hv]
  set c' := (1 / 2 : ℝ) * trH (hm3 m) (R / 2) u + (1 / 2 : ℝ) * trH (hm3 m) (-(R / 2)) v
  have E4 : QP (mulHL _ (m4 hβ R (2 + m)) (p411_eC δ h0 hmono hβ (R := R) ϑ m c' u v)) =
      QP A + QP B + c' • (-2 : ℝ) • QP T4 := by
    change QP (mulHL _ (m4 hβ R (2 + m)) ((_ : H (2 + m) (hdm m)) + _ + _)) = _
    simp only [map_add, map_smul, p411_mul_dβ hβ contDiff_F4, e4]
    rfl
  have E3 : QN (shH (-R) (-ϑ) (mulHL _ (m3 hβ R (2 + m))
      (p411_eC δ h0 hmono hβ (R := R) ϑ m c' u v))) =
      QN A' + QN B' + c' • (-2 : ℝ) • QN T3 := by
    change QN (shH (-R) (-ϑ) (mulHL _ (m3 hβ R (2 + m)) ((_ : H (2 + m) (hdm m)) + _ + _))) = _
    simp only [map_add, map_smul, p411_mul_dβ hβ contDiff_F3, e3, hsh]
    rfl
  rw [E4, E3]
  exact (p411_pair12 _ _ _ _ _ _ _ _ _ _ _ hc').symm

end MatchC

end GWMemoir.Neck
