import SFT.Filler.AntiGluing
import SFT.Orbit.CoretractionFormula

/-!
# The values of the projection of the splicing

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; *Polyfold and SFT Notes II* (arXiv 1808.04939),
(3.27).  For `N : NeckData`, `a = a(p) ≠ 0`, `R = φ(|a|)`, `ℓ = 3` and maps into `ℝ × ℝᴺ`:

* **`lam_mid`**: `λ_j(p, h) = ∮ ⟨Y_j(t), w(t)⟩ dt`, `w = ½ [h^x(R/2, ·) + h^y(-R/2, · - ϑ)]` the middle value (`midVal`).
* **`valP_projOp`**, **`valN_projOp`**: `π_p h = (F(s - R/2) (⊕_a h - ∑ λ_j X_j), F(-s' - R/2) (⊕_a h - ∑ λ_j X_j))` on `0 ≤ s ≤ R` and
  `-R ≤ s' ≤ 0`, and `0` elsewhere; `F = F3 ∘ β`, `F3(b) = b / (b² + (1 - b)²)`.
* `beta_F3_add`: `β(x) F(x) + β(-x) F(-x) = 1`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff RealInnerProductSpace
open Set Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT.Filler

variable {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  (N : NeckData P (Option (Fin n)) κ) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β)

lemma F3_one_sub (b : ℝ) : F4 b = F3 (1 - b) := by
  rw [F3, F4, show (1 - b) ^ 2 + (1 - (1 - b)) ^ 2 = b ^ 2 + (1 - b) ^ 2 by ring]

include hβ in
/-- `β(x) F(β(x)) + β(-x) F(β(-x)) = 1`. -/
lemma beta_F3_add (x : ℝ) : β x * F3 (β x) + β (-x) * F3 (β (-x)) = 1 := by
  have h1 : β (-x) = 1 - β x := by have := hβ.symm x; linarith
  rw [h1, ← F3_one_sub]
  linarith [e42_31 (β x)]

/-! ## 1. The functional `λ` -/

section Lam

variable {p : P} (ha0 : N.a p ≠ 0) (ha : ‖N.a p‖ < 1 / 4)

include ha0 ha in
private lemma avX_mulT (Y : LoopMat P κ (Option (Fin n))) (u : Option (Fin n) → H (3 + 0) (δ_nonneg δ h0 hmono 0)) (j : κ) :
    (show ℝ from avX 3 δ h0 hmono (by norm_num) (N.a p) 0 (qPo 3 δ h0 hmono 0 (mulT (by norm_num) Y p u j))) =
      ∫ t in (0 : ℝ)..1, ∑ i, Y.B j i (p, t) * repC (two_le_three_add 0) (u i) (glLength (N.a p) / 2, (t : S1)) := by
  have hr := fun i => repC_periodic (two_le_three_add 0) (u i)
  refine (loopAvg_apply 0 _).trans (intervalIntegral.integral_congr fun t _ => ?_)
  refine trX_coe (ℓ := 3) (h0 := h0) (hmono := hmono) (hℓ := by norm_num) ha0 (by linarith) 0 (mulT (by norm_num) Y p u j)
    (g := fun y : ℝ × ℝ => ∑ i, Y.B j i (p, y.2) * repC (two_le_three_add 0) (u i) (y.1, (y.2 : S1))) ?_ ?_ ?_ t
  · exact continuous_finsetSum _ fun i _ => ((Y.smooth j i).continuous.comp (continuous_const.prodMk continuous_snd)).mul (hr i).1
  · intro s t; simp only [Y.periodic, (hr _).2.1]
  · filter_upwards [val_mulT (by norm_num) Y p u j, ae_all_iff.2 fun i => (hr i).2.2] with y e1 e2
    exact e1.trans (Finset.sum_congr rfl fun i _ => congrArg _ (e2 i))

include ha0 ha in
private lemma avY_mulT (Y : LoopMat P κ (Option (Fin n))) (v : Option (Fin n) → H (3 + 0) (δ_nonneg δ h0 hmono 0)) (j : κ) :
    (show ℝ from avY 3 δ h0 hmono (by norm_num) (N.a p) 0 (qNo 3 δ h0 hmono 0 (mulT (by norm_num) Y p v j))) =
      ∫ t in (0 : ℝ)..1, ∑ i, Y.B j i (p, t - glTwist (N.a p)) *
        repC (two_le_three_add 0) (v i) (-(glLength (N.a p) / 2), ((t - glTwist (N.a p) : ℝ) : S1)) := by
  have hr := fun i => repC_periodic (two_le_three_add 0) (v i)
  refine (loopAvg_apply 0 _).trans (intervalIntegral.integral_congr fun t _ => ?_)
  refine trY_coe (ℓ := 3) (h0 := h0) (hmono := hmono) (hℓ := by norm_num) ha0 (by linarith) 0 (mulT (by norm_num) Y p v j)
    (g := fun y : ℝ × ℝ => ∑ i, Y.B j i (p, y.2) * repC (two_le_three_add 0) (v i) (y.1, (y.2 : S1))) ?_ ?_ ?_ t
  · exact continuous_finsetSum _ fun i _ => ((Y.smooth j i).continuous.comp (continuous_const.prodMk continuous_snd)).mul (hr i).1
  · intro s t; simp only [Y.periodic, (hr _).2.1]
  · filter_upwards [val_mulT (by norm_num) Y p v j, ae_all_iff.2 fun i => (hr i).2.2] with y e1 e2
    exact e1.trans (Finset.sum_congr rfl fun i _ => congrArg _ (e2 i))

/-- **`λ_j(p, h) = ∮ ⟨Y_j(t), w(t)⟩ dt`**, `w` the middle value of `h`. -/
theorem lam_mid (hm : ∀ i j t, N.Yx.B j i (p, t) = N.Yy.B j i (p, t - glTwist (N.a p))) (h : (orbitSc n δ h0 hmono) 0) (j : κ) :
    N.lam (ℓ := 3) (by norm_num) δ h0 hmono p 0 (unswapSc n δ h0 hmono 0 h) j =
      ∫ t in (0 : ℝ)..1, ∑ i, N.Yx.B j i (p, t) * crd i (midVal ha0 ha h (t : S1)) := by
  obtain ⟨u, v, rfl⟩ := exists_reps h
  have e : unswapSc n δ h0 hmono 0 (swapSc n δ h0 hmono 0 (pairMk 0 u v)) = pr 0 u v := rfl
  rw [e, N.lam_apply, N.yOp_pr]
  have hY : ∀ i, Continuous fun t : ℝ => N.Yx.B j i (p, t) := fun i => (N.Yx.smooth j i).continuous.comp (Continuous.prodMk_right p)
  have c1 : Continuous fun t : ℝ => ∑ i, N.Yx.B j i (p, t) * repC (two_le_three_add 0) (u i) (glLength (N.a p) / 2, (t : S1)) :=
    continuous_finsetSum _ fun i _ => (hY i).mul
      ((repC_periodic (two_le_three_add 0) (u i)).1.comp (continuous_const.prodMk continuous_id))
  have c2 : Continuous fun t : ℝ => ∑ i, N.Yx.B j i (p, t) *
      repC (two_le_three_add 0) (v i) (-(glLength (N.a p) / 2), ((t - glTwist (N.a p) : ℝ) : S1)) :=
    continuous_finsetSum _ fun i _ => (hY i).mul
      ((repC_periodic (two_le_three_add 0) (v i)).1.comp (continuous_const.prodMk (continuous_id.sub continuous_const)))
  have e1 := avX_mulT N (h0 := h0) (hmono := hmono) ha0 ha N.Yx u j
  have e2 := avY_mulT N (h0 := h0) (hmono := hmono) ha0 ha N.Yy v j
  simp only [← hm] at e2
  refine (congrArg₂ (fun x y : ℝ => 1 / 2 * (x + y)) e1 e2).trans ?_
  rw [← intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [midVal, crd_smul, crd_add, valP_mk, valN_mk]
  simp only [midP, midN, AddCircle.coe_sub]
  ring

end Lam

/-! ## 2. The values of `π̂_a` and of the plateau -/

section Rho

variable {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 4)

include ha0 ha in
private lemma rhoOp_pr (u v : Option (Fin n) → H (3 + 0) (δ_nonneg δ h0 hmono 0)) :
    rhoOp 3 δ h0 hmono hβ a 0 (pr 0 u v) = pr 0
      (fun i => mulHL _ (m3 hβ (glLength a) (3 + 0)) (plusRep hβ (glLength a) (glTwist a) (u i) (v i)))
      (fun i => shH (-glLength a) (-glTwist a) (mulHL _ (m4 hβ (glLength a) (3 + 0)) (plusRep hβ (glLength a) (glTwist a) (u i) (v i)))) := by
  have ha' : ‖a‖ < 1 / 2 := by linarith
  have key : ∀ i, piHatOp 3 δ h0 hmono hβ a 0 (qPo 3 δ h0 hmono 0 (u i), qNo 3 δ h0 hmono 0 (v i)) =
      (qPo 3 δ h0 hmono 0 (mulHL _ (m3 hβ (glLength a) (3 + 0)) (plusRep hβ (glLength a) (glTwist a) (u i) (v i))),
        qNo 3 δ h0 hmono 0 (shH (-glLength a) (-glTwist a) (mulHL _ (m4 hβ (glLength a) (3 + 0))
          (plusRep hβ (glLength a) (glTwist a) (u i) (v i))))) := fun i => by
    have e1 : ∀ y, piHatOp 3 δ h0 hmono hβ a 0 y = piHatLvl 3 δ h0 hmono hβ (two_le_glLength ha0 ha') (glTwist a) 0 y := fun y => by
      change piHatT 3 δ h0 hmono hβ 0 a y = _
      unfold piHatT
      rw [dif_pos ⟨ha0, ha'⟩]
    refine (e1 _).trans (Prod.ext ?_ ?_)
    · exact (sub_eq_self (a := qPo 3 δ h0 hmono 0 (mulHL _ (m3 hβ (glLength a) (3 + 0)) (plusRep hβ (glLength a) (glTwist a) (u i) (v i))))).2
        (map_zero (WPh 3 δ h0 hmono hβ (R := glLength a) 0))
    · exact (add_eq_left (a := qNo 3 δ h0 hmono 0 (shH (-glLength a) (-glTwist a) (mulHL _ (m4 hβ (glLength a) (3 + 0))
        (plusRep hβ (glLength a) (glTwist a) (u i) (v i)))))).2 (map_zero (WNh 3 δ h0 hmono hβ (R := glLength a) (glTwist a) 0))
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact congrArg Prod.fst (key i)
  · exact congrArg Prod.snd (key i)

include ha0 ha in
/-- `π̂_a h = F(s - R/2) ⊕_a h` on `ℝ⁺ × S¹`. -/
lemma valP_rhoOp (h : (orbitSc n δ h0 hmono) 0) (z : HalfP) (i : Option (Fin n)) :
    crd i (valP (swapSc n δ h0 hmono 0 (rhoOp 3 δ h0 hmono hβ a 0 (unswapSc n δ h0 hmono 0 h))) z) =
      if hz : z.1.1 ≤ glLength a then F3 (β (z.1.1 - glLength a / 2)) * crd i (glueVal β a h z hz) else 0 := by
  obtain ⟨u, v, rfl⟩ := exists_reps h
  have e : unswapSc n δ h0 hmono 0 (swapSc n δ h0 hmono 0 (pairMk 0 u v)) = pr 0 u v := rfl
  have h3 := three_lt_half ha0 ha
  rw [e, rhoOp_pr hβ ha0 ha]
  refine (valP_mk _ _ z i).trans ?_
  rw [repC_mulHL]
  split_ifs with hz
  · rw [glueVal_mk hβ u v z hz i]; rfl
  · refine mul_eq_zero_of_left ?_ _
    change F3 (β (z.1.1 - glLength a / 2)) = 0
    rw [hβ.zero_of_ge (by push Not at hz; linarith), F3_zero]

include ha0 ha in
/-- `π̂_a h = F(-s' - R/2) ⊕_a h` on `ℝ⁻ × S¹`. -/
lemma valN_rhoOp (h : (orbitSc n δ h0 hmono) 0) (z : HalfN) (i : Option (Fin n)) :
    crd i (valN (swapSc n δ h0 hmono 0 (rhoOp 3 δ h0 hmono hβ a 0 (unswapSc n δ h0 hmono 0 h))) z) =
      if hz : -glLength a ≤ z.1.1 then F3 (β (-z.1.1 - glLength a / 2)) *
        crd i (glueVal β a h (upPt (glLength a) (glTwist a : S1) z hz) (upPt_le hz)) else 0 := by
  obtain ⟨u, v, rfl⟩ := exists_reps h
  have e : unswapSc n δ h0 hmono 0 (swapSc n δ h0 hmono 0 (pairMk 0 u v)) = pr 0 u v := rfl
  have h3 := three_lt_half ha0 ha
  rw [e, rhoOp_pr hβ ha0 ha]
  refine (valN_mk _ _ z i).trans ?_
  rw [repC_shH', repC_mulHL]
  have e1 : F4 (βa β (glLength a) (z.1.1 - -glLength a)) = F3 (β (-z.1.1 - glLength a / 2)) := by
    rw [F3_one_sub, βa, show z.1.1 - -glLength a - glLength a / 2 = -(-z.1.1 - glLength a / 2) by ring]
    congr 1
    have := hβ.symm (-z.1.1 - glLength a / 2)
    linarith
  split_ifs with hz
  · rw [glueVal_mk hβ u v _ (upPt_le hz) i, e1]
    simp only [upPt, AddCircle.coe_neg, sub_neg_eq_add]
  · refine mul_eq_zero_of_left ?_ _
    rw [e1, hβ.zero_of_ge (by push Not at hz; linarith), F3_zero]

end Rho

section Plat

variable (p : P)

/-- `plat p c = F(s - R/2) ∑ c_j X_j` on `ℝ⁺ × S¹`. -/
lemma valP_plat (c : κ → ℝ) (z : HalfP) {t : ℝ} (ht : z.2 = (t : S1)) (i : Option (Fin n)) :
    crd i (valP (swapSc n δ h0 hmono 0 (N.plat (ℓ := 3) (by norm_num) δ h0 hmono hβ p 0 c)) z) =
      F3 (β (z.1.1 - glLength (N.a p) / 2)) * ∑ j, c j * N.Xx.B i j (p, t) := by
  obtain ⟨s, t'⟩ := z
  obtain rfl : t' = (t : S1) := ht
  rw [NeckData.plat, N.platF_eq_pr]
  refine (valP_mk _ _ _ i).trans ?_
  have hp : Function.Periodic (fun t : ℝ => ∑ j, c j * N.Xx.B i j (p, t)) 1 := fun t => by simp only [N.Xx.periodic]
  have hc : Continuous fun t : ℝ => ∑ j, c j * N.Xx.B i j (p, t) :=
    continuous_finsetSum _ fun j _ => continuous_const.mul ((N.Xx.smooth i j).continuous.comp (Continuous.prodMk_right p))
  have hF : Continuous fun s : ℝ => F3 (β (s - glLength (N.a p) / 2)) :=
    (contDiff_F3.comp hβ.smooth).continuous.comp (continuous_id.sub continuous_const)
  set w := mulT (by norm_num : 2 ≤ 3 + 0) N.Xx p (fun j => c j • stepVec (isStep_F3 hβ) (3 + 0) (δ_nonneg δ h0 hmono 0)
    (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) (glLength (N.a p) / 2)) i with hw
  have h1 := congrFun (fnC_eq_of_ae halfPos (modP δ h0 hmono) (two_le_three_add 0) ((modP δ h0 hmono).π 0 w)
    (G := fun z : HalfP => F3 (β (z.1.1 - glLength (N.a p) / 2)) * hp.lift z.2)
    ((hF.comp (continuous_subtype_val.comp continuous_fst)).mul ((continuous_of_comp_coeCircle hc).comp continuous_snd)) (by
      have e2 : ∀ᵐ y ∂cyl, ∀ j, H.val (c j • stepVec (isStep_F3 hβ) (3 + 0) (δ_nonneg δ h0 hmono 0)
          (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) (glLength (N.a p) / 2)) y = c j • H.val (stepVec (isStep_F3 hβ) (3 + 0)
            (δ_nonneg δ h0 hmono 0) (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) (glLength (N.a p) / 2)) y :=
        ae_all_iff.2 fun j => val_smul_ae _ _
      filter_upwards [(modP δ h0 hmono).fn_π (m := 0) w, val_mulT (by norm_num : 2 ≤ 3 + 0) N.Xx p (fun j => c j • stepVec (isStep_F3 hβ)
        (3 + 0) (δ_nonneg δ h0 hmono 0) (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) (glLength (N.a p) / 2)) i, e2,
        val_stepVec (isStep_F3 hβ) (n := 3 + 0) (hd := δ_nonneg δ h0 hmono 0) (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1)
          (glLength (N.a p) / 2)] with y f1 f2 f3 f4 hy
      have f5 : H.val (stepVec (isStep_F3 hβ) (3 + 0) (δ_nonneg δ h0 hmono 0) (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1)
          (glLength (N.a p) / 2)) y = F3 (β (y.1 - glLength (N.a p) / 2)) := by
        refine (f4 (by simpa using hy)).trans ?_
        rw [one_mul]
      refine (f1 hy).trans (f2.trans ?_)
      simp only [f3, f5, Function.Periodic.lift_coe, smul_eq_mul]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring)) (s, (t : S1))
  have h2 := congrFun (fnC_π (modP δ h0 hmono) halfPos (m := 0) (two_le_three_add 0) w) (s, (t : S1))
  exact h2.symm.trans (h1.trans (congrArg _ (hp.lift_coe t)))

/-- `plat p c = F(-s' - R/2) ∑ c_j X_j` on `ℝ⁻ × S¹`. -/
lemma valN_plat (c : κ → ℝ) (z : HalfN) {t : ℝ} (ht : z.2 = (t : S1)) (i : Option (Fin n)) :
    crd i (valN (swapSc n δ h0 hmono 0 (N.plat (ℓ := 3) (by norm_num) δ h0 hmono hβ p 0 c)) z) =
      F3 (β (-z.1.1 - glLength (N.a p) / 2)) * ∑ j, c j * N.Xy.B i j (p, t) := by
  obtain ⟨s, t'⟩ := z
  obtain rfl : t' = (t : S1) := ht
  rw [NeckData.plat, N.platF_eq_pr]
  refine (valN_mk _ _ _ i).trans ?_
  have hp : Function.Periodic (fun t : ℝ => ∑ j, c j * N.Xy.B i j (p, t)) 1 := fun t => by simp only [N.Xy.periodic]
  have hc : Continuous fun t : ℝ => ∑ j, c j * N.Xy.B i j (p, t) :=
    continuous_finsetSum _ fun j _ => continuous_const.mul ((N.Xy.smooth i j).continuous.comp (Continuous.prodMk_right p))
  have hF : Continuous fun s : ℝ => F3 (β (-s - glLength (N.a p) / 2)) :=
    (contDiff_F3.comp hβ.smooth).continuous.comp (continuous_neg.sub continuous_const)
  set w := mulT (by norm_num : 2 ≤ 3 + 0) N.Xy p (fun j => c j • stepVec (isStep_F3 hβ) (3 + 0) (δ_nonneg δ h0 hmono 0)
    (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) (glLength (N.a p) / 2)) i with hw
  have h1 := congrFun (fnC_eq_of_ae halfNeg (modN δ h0 hmono) (two_le_three_add 0) ((modN δ h0 hmono).π 0 w)
    (G := fun z : HalfN => F3 (β (-z.1.1 - glLength (N.a p) / 2)) * hp.lift z.2)
    ((hF.comp (continuous_subtype_val.comp continuous_fst)).mul ((continuous_of_comp_coeCircle hc).comp continuous_snd)) (by
      have e2 : ∀ᵐ y ∂cyl, ∀ j, H.val (c j • stepVec (isStep_F3 hβ) (3 + 0) (δ_nonneg δ h0 hmono 0)
          (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) (glLength (N.a p) / 2)) y = c j • H.val (stepVec (isStep_F3 hβ) (3 + 0)
            (δ_nonneg δ h0 hmono 0) (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) (glLength (N.a p) / 2)) y :=
        ae_all_iff.2 fun j => val_smul_ae _ _
      filter_upwards [(modN δ h0 hmono).fn_π (m := 0) w, val_mulT (by norm_num : 2 ≤ 3 + 0) N.Xy p (fun j => c j • stepVec (isStep_F3 hβ)
        (3 + 0) (δ_nonneg δ h0 hmono 0) (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) (glLength (N.a p) / 2)) i, e2,
        val_stepVec (isStep_F3 hβ) (n := 3 + 0) (hd := δ_nonneg δ h0 hmono 0) (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)
          (glLength (N.a p) / 2)] with y f1 f2 f3 f4 hy
      have f5 : H.val (stepVec (isStep_F3 hβ) (3 + 0) (δ_nonneg δ h0 hmono 0) (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)
          (glLength (N.a p) / 2)) y = F3 (β (-y.1 - glLength (N.a p) / 2)) := by
        refine (f4 (by simpa using hy)).trans ?_
        rw [neg_one_mul]
      refine (f1 hy).trans (f2.trans ?_)
      simp only [f3, f5, Function.Periodic.lift_coe, smul_eq_mul]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring)) (s, (t : S1))
  have h2 := congrFun (fnC_π (modN δ h0 hmono) halfNeg (m := 0) (two_le_three_add 0) w) (s, (t : S1))
  exact h2.symm.trans (h1.trans (congrArg _ (hp.lift_coe t)))

end Plat

/-! ## 3. The values of `π_p` -/

section Proj

variable {p : P} (ha0 : N.a p ≠ 0) (ha : ‖N.a p‖ < 1 / 4) (h : (orbitSc n δ h0 hmono) 0)

/-- `swapSc (π_p h) + swapSc (plat λ) = swapSc (π̂_a h)`. -/
private lemma swap_proj : swapSc n δ h0 hmono 0 (N.projOp (ℓ := 3) (by norm_num) δ h0 hmono hβ p 0 (unswapSc n δ h0 hmono 0 h)) +
    swapSc n δ h0 hmono 0 (N.plat (ℓ := 3) (by norm_num) δ h0 hmono hβ p 0
      (N.lam (ℓ := 3) (by norm_num) δ h0 hmono p 0 (unswapSc n δ h0 hmono 0 h))) =
      swapSc n δ h0 hmono 0 (rhoOp 3 δ h0 hmono hβ (N.a p) 0 (unswapSc n δ h0 hmono 0 h)) := by
  rw [N.projOp_eq, ← map_add, sub_add_cancel]

include ha0 ha in
/-- **The values of `π_p h` on `ℝ⁺ × S¹`.** -/
theorem valP_projOp (z : HalfP) {t : ℝ} (ht : z.2 = (t : S1)) (i : Option (Fin n)) :
    crd i (valP (swapSc n δ h0 hmono 0 (N.projOp (ℓ := 3) (by norm_num) δ h0 hmono hβ p 0 (unswapSc n δ h0 hmono 0 h))) z) =
      if hz : z.1.1 ≤ glLength (N.a p) then F3 (β (z.1.1 - glLength (N.a p) / 2)) * (crd i (glueVal β (N.a p) h z hz) -
        ∑ j, N.lam (ℓ := 3) (by norm_num) δ h0 hmono p 0 (unswapSc n δ h0 hmono 0 h) j * N.Xx.B i j (p, t)) else 0 := by
  have h1 := congrArg (fun w => crd i (valP w z)) (swap_proj N hβ (p := p) h)
  simp only [valP_add_sc, crd_add] at h1
  rw [valP_plat N hβ p _ z ht, valP_rhoOp hβ ha0 ha] at h1
  have h3 := three_lt_half ha0 ha
  split_ifs at h1 ⊢ with hz
  · linear_combination h1
  · rw [hβ.zero_of_ge (by push Not at hz; linarith : 1 ≤ z.1.1 - glLength (N.a p) / 2), F3_zero, zero_mul, add_zero] at h1
    exact h1

include ha0 ha in
/-- **The values of `π_p h` on `ℝ⁻ × S¹`.** -/
theorem valN_projOp (z : HalfN) {t : ℝ} (ht : z.2 = (t : S1)) (i : Option (Fin n)) :
    crd i (valN (swapSc n δ h0 hmono 0 (N.projOp (ℓ := 3) (by norm_num) δ h0 hmono hβ p 0 (unswapSc n δ h0 hmono 0 h))) z) =
      if hz : -glLength (N.a p) ≤ z.1.1 then F3 (β (-z.1.1 - glLength (N.a p) / 2)) *
        (crd i (glueVal β (N.a p) h (upPt (glLength (N.a p)) (glTwist (N.a p) : S1) z hz) (upPt_le hz)) -
          ∑ j, N.lam (ℓ := 3) (by norm_num) δ h0 hmono p 0 (unswapSc n δ h0 hmono 0 h) j * N.Xy.B i j (p, t)) else 0 := by
  have h1 := congrArg (fun w => crd i (valN w z)) (swap_proj N hβ (p := p) h)
  simp only [valN_add_sc, crd_add] at h1
  rw [valN_plat N hβ p _ z ht, valN_rhoOp hβ ha0 ha] at h1
  have h3 := three_lt_half ha0 ha
  split_ifs at h1 ⊢ with hz
  · linear_combination h1
  · rw [hβ.zero_of_ge (by push Not at hz; linarith : 1 ≤ -z.1.1 - glLength (N.a p) / 2), F3_zero, zero_mul, add_zero] at h1
    exact h1

end Proj

end SFT.Filler
