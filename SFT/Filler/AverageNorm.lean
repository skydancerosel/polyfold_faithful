import SFT.Filler.AntiGluing

/-!
# The norm of the mean value over the middle loop

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §3.2 and §4; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4.

The projection `π_p` of a neck contains the coefficients `λ(p, h) = ½ [∮ ⟨Y_i, h^x(R/2, ·)⟩ + ∮ ⟨Y_i, h^y(-R/2, ·)⟩]`.  With exponential weights the norm of the mean value over the middle loop tends to `0` for `a → 0`, on every level.

* **`tendsto_norm_avX`, `tendsto_norm_avY`**: the norms of `avX a`, `avY a` tend to `0` for `a → 0`.
* `lamAv`, `NeckData.lam_eq_lamAv`: `λ(p, h) = lamAv (a(p)) (Y_p h)`, where `Y_p` is the multiplication with the loops `Y`; **`tendsto_norm_lamAv`**; `lamAv_congr`: the mean values depend on `|a|` only.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped ContDiff
open Set Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg GWMemoir.Neck GWMemoir.Neck.Glue249 SFT.Orbit

noncomputable section

namespace SFT.Filler

variable {ℓ : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hℓ : 2 ≤ ℓ}

/-- A functional on a quotient is bounded by the bound on the representatives. -/
lemma norm_le_of_mkQ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Submodule ℝ V} (T : (V ⧸ K) → ℝ) {C : ℝ} (hC : 0 ≤ C) (h : ∀ u : V, ‖T (K.mkQ u)‖ ≤ C * ‖u‖) (x : V ⧸ K) : ‖T x‖ ≤ C * ‖x‖ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨u, rfl, hu⟩ := Submodule.Quotient.norm_mk_lt x (show 0 < ε / (C + 1) by positivity)
  have h1 : C * (ε / (C + 1)) ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  exact (h u).trans ((mul_le_mul_of_nonneg_left hu.le hC).trans (by rw [mul_add]; linarith))

/-- `e^{-δ(R/2 - 1)} → 0` for `a → 0`, `a ≠ 0`. -/
lemma tendsto_exp_glLength {d : ℝ} (hd : 0 < d) (K : ℝ) : Tendsto (fun a : ℂ => K * Real.exp (-(d * (glLength a / 2 - 1)))) (𝓝[≠] 0) (𝓝 0) := by
  have h1 : Tendsto (fun a : ℂ => glLength a) (𝓝[≠] 0) atTop :=
    tendsto_atTop_add_const_right _ (-Real.exp 1) (Real.tendsto_exp_atTop.comp (tendsto_inv_nhdsGT_zero.comp (tendsto_norm_nhdsNE_zero (E := ℂ))))
  have h2 : Tendsto (fun a : ℂ => -(d * (glLength a / 2 - 1))) (𝓝[≠] 0) atBot :=
    tendsto_neg_atTop_atBot.comp ((tendsto_atTop_add_const_right _ (-1) (h1.atTop_div_const two_pos)).const_mul_atTop hd)
  simpa using (Real.tendsto_exp_atBot.comp h2).const_mul K

/-- The norm of a family of functionals which vanishes at `a = 0` and has the bound `K e^{-d(R/2 - 1)}`. -/
lemma tendsto_norm_of_exp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {T : ℂ → V →L[ℝ] ℝ} (hT : T 0 = 0) {K d : ℝ} (hd : 0 < d) (hK : 0 ≤ K) (h : ∀ a : ℂ, a ≠ 0 → ‖a‖ < 1 / 2 → ∀ x, ‖T a x‖ ≤ K * Real.exp (-(d * (glLength a / 2 - 1))) * ‖x‖) :
    Tendsto (fun a => ‖T a‖) (𝓝 0) (𝓝 0) := by
  have h1 : Tendsto (fun a => ‖T a‖) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (tendsto_exp_glLength hd K)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num))] with a ha ha'
    exact (T a).opNorm_le_bound (by positivity) (h a ha (mem_ball_zero_iff.1 ha'))
  have h2 : Tendsto (fun a => ‖T a‖) (pure 0) (𝓝 0) := by rw [tendsto_pure_left]; intro s hs; rw [hT, norm_zero]; exact mem_of_mem_nhds hs
  have h3 := h1.sup h2
  rwa [nhdsNE_sup_pure] at h3

variable (ℓ δ h0 hmono hℓ) in
/-- **The norm of the mean value over the loop `s = R/2`** tends to `0`, on every level. -/
theorem tendsto_norm_avX (hδ : 0 < δ 0) (m : ℕ) : Tendsto (fun a => ‖(show (scHalfPosOff ℓ δ h0 hmono) m →L[ℝ] ℝ from avX ℓ δ h0 hmono hℓ a m)‖) (𝓝 0) (𝓝 0) := by
  have hd : 0 < δ m := hδ.trans_le (hmono.monotone (Nat.zero_le m))
  obtain ⟨K, hK, h⟩ := trH_abs_le (hd := δ_nonneg δ h0 hmono m) (show 1 ≤ ℓ + m by omega)
  refine tendsto_norm_of_exp (ContinuousLinearMap.ext fun x => avX_zero m x) hd hK fun a ha ha' x => ?_
  refine norm_le_of_mkQ (fun x => (show (scHalfPosOff ℓ δ h0 hmono) m →L[ℝ] ℝ from avX ℓ δ h0 hmono hℓ a m) x) (by positivity) (fun u => ?_) x
  have h1 := h (glLength a / 2) u
  rw [abs_of_pos (glLength_half_pos ha ha')] at h1
  exact (congrArg norm (avX_mk ha ha' m u)).trans_le h1

variable (ℓ δ h0 hmono hℓ) in
/-- **The norm of the mean value over the loop `s = -R/2`** tends to `0`, on every level. -/
theorem tendsto_norm_avY (hδ : 0 < δ 0) (m : ℕ) : Tendsto (fun a => ‖(show (scHalfNegOff ℓ δ h0 hmono) m →L[ℝ] ℝ from avY ℓ δ h0 hmono hℓ a m)‖) (𝓝 0) (𝓝 0) := by
  have hd : 0 < δ m := hδ.trans_le (hmono.monotone (Nat.zero_le m))
  obtain ⟨K, hK, h⟩ := trH_abs_le (hd := δ_nonneg δ h0 hmono m) (show 1 ≤ ℓ + m by omega)
  refine tendsto_norm_of_exp (ContinuousLinearMap.ext fun x => avY_zero m x) hd hK fun a ha ha' x => ?_
  refine norm_le_of_mkQ (fun x => (show (scHalfNegOff ℓ δ h0 hmono) m →L[ℝ] ℝ from avY ℓ δ h0 hmono hℓ a m) x) (by positivity) (fun u => ?_) x
  have h1 := h (-(glLength a / 2)) u
  rw [abs_neg, abs_of_pos (glLength_half_pos ha ha')] at h1
  exact (congrArg norm (avY_mk ha ha' m u)).trans_le h1

variable {κ : Type} [Fintype κ]

variable (ℓ δ h0 hmono hℓ κ) in
/-- The mean values `½ [∮ h^x_j(R/2, ·) + ∮ h^y_j(-R/2, ·)]`. -/
def lamAv (a : ℂ) (m : ℕ) (j : κ) : (pairSc ℓ δ h0 hmono κ) m →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • ((show _ →L[ℝ] ℝ from avX ℓ δ h0 hmono hℓ a m).comp ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ _ _)) +
    (show _ →L[ℝ] ℝ from avY ℓ δ h0 hmono hℓ a m).comp ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ _ _)))

/-- **The mean values depend on `|a|` only**: the twist does not occur. At a periodic orbit `|a|` depends on the gluing parameter and on `c^x`, `c^y`, but not on the phase and the angle. -/
theorem lamAv_congr {a a' : ℂ} (h : ‖a‖ = ‖a'‖) (ha : ‖a‖ < 1 / 2) (m : ℕ) (j : κ) : lamAv ℓ δ h0 hmono hℓ κ a m j = lamAv ℓ δ h0 hmono hℓ κ a' m j := by
  by_cases h0' : a = 0
  · subst h0'
    rw [norm_zero] at h
    rw [norm_eq_zero.1 h.symm]
  have h0'' : a' ≠ 0 := norm_ne_zero_iff.1 (h ▸ norm_ne_zero_iff.2 h0')
  have hg : glLength a = glLength a' := congrArg expProfile h
  have e1 : ∀ u, avX ℓ δ h0 hmono hℓ a m u = avX ℓ δ h0 hmono hℓ a' m u := fun u => by
    obtain ⟨u, rfl⟩ : ∃ v, qPo ℓ δ h0 hmono m v = u := Submodule.mkQ_surjective _ u
    rw [avX_mk h0' ha, avX_mk h0'' (h ▸ ha), hg]
  have e2 : ∀ u, avY ℓ δ h0 hmono hℓ a m u = avY ℓ δ h0 hmono hℓ a' m u := fun u => by
    obtain ⟨u, rfl⟩ : ∃ v, qNo ℓ δ h0 hmono m v = u := Submodule.mkQ_surjective _ u
    rw [avY_mk h0' ha, avY_mk h0'' (h ▸ ha), hg]
  refine ContinuousLinearMap.ext fun x => ?_
  change (1 / 2 : ℝ) • (avX ℓ δ h0 hmono hℓ a m (x.1 j) + avY ℓ δ h0 hmono hℓ a m (x.2 j)) = (1 / 2 : ℝ) • (avX ℓ δ h0 hmono hℓ a' m (x.1 j) + avY ℓ δ h0 hmono hℓ a' m (x.2 j))
  rw [e1, e2]

/-- **The coefficients of the projection of a neck**: the parameter `a(p)` occurs in the mean value, the phase in the multiplication with the loops `Y`. -/
theorem NeckData.lam_eq_lamAv {ι P : Type} [Fintype ι] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [DecidableEq κ] (N : NeckData P ι κ) (p : P) (m : ℕ) (x : (pairSc ℓ δ h0 hmono ι) m) (j : κ) :
    N.lam hℓ δ h0 hmono p m x j = lamAv ℓ δ h0 hmono hℓ κ (N.a p) m j (N.yOp hℓ δ h0 hmono p m x) := rfl

/-- **The norm of these mean values tends to `0`** for `a → 0`, on every level. -/
theorem tendsto_norm_lamAv (hδ : 0 < δ 0) (m : ℕ) (j : κ) : Tendsto (fun a => ‖lamAv ℓ δ h0 hmono hℓ κ a m j‖) (𝓝 0) (𝓝 0) := by
  let A : (pairSc ℓ δ h0 hmono κ) m →L[ℝ] (scHalfPosOff ℓ δ h0 hmono) m := (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ _ _)
  let B : (pairSc ℓ δ h0 hmono κ) m →L[ℝ] (scHalfNegOff ℓ δ h0 hmono) m := (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ _ _)
  have h1 := (((tendsto_norm_avX ℓ δ h0 hmono hℓ hδ m).mul_const ‖A‖).add ((tendsto_norm_avY ℓ δ h0 hmono hℓ hδ m).mul_const ‖B‖)).const_mul (1 / 2 : ℝ)
  simp only [zero_mul, add_zero, mul_zero] at h1
  refine squeeze_zero (fun _ => norm_nonneg _) (fun a => ?_) h1
  rw [lamAv, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _))) (by norm_num)

end SFT.Filler
