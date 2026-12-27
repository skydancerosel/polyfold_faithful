import SFT.Fredholm.CylinderIndex
import GWMemoir.ScSmoothHatTwoShift

/-!
# Shifts on the cylinder and cut-off functions: the exponential estimates

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4 and §4.3: on `H^{k,δ}(ℝ × S¹)` with the weight `e^{δ|s|}` a shift by `R` has a norm of order `e^{δR}`. It is of order `e^{-δR}` if a cut-off function restricts the
result to the side which was near the middle of the neck.

* `norm_cut_shH_le`: `‖χ(s) u(s - a)‖ ≤ C M ‖u‖` if `|χ^{(i)}(s)| e^{δ|s|} ≤ C M e^{δ|s - a|}`.
* `shN a`: the shift `u ↦ u(s - a, t)` of tuples, an isomorphism; `shZ a Z`: the shift of coefficients; **`shN_dOp`**: `∂_s + J ∂_t + Z` under shifts.
* `B R (u₁, u₂) = (u₁(s + R), u₂(s - R))`: the shift which brings the middle of the neck of length `2R` to `s = 0`.
* `cut₂ χ₁ χ₂`; **`norm_cut₂_B_le`**: `‖(χ₁, χ₂) B_R‖ ≤ C e^{-δR}` if `χ₁ = 0` for `s < -3` and `χ₂ = 0` for `s > 3`; `norm_cut₂_B_symm_le`: the same for `B_R⁻¹`, with the sides exchanged; `norm_B_symm_le`: `‖B_R⁻¹‖ ≤ C e^{δR}`.
* **`norm_loc_le`**: `‖B_R⁻¹ ψ N ψ B_R‖ ≤ C ‖N‖`, the constant independent of `R ≥ 0`, if `ψ` vanishes for `|s| > 3`.
* **`tendsto_loc`**: `B_R⁻¹ N ψ B_R → 0` strongly.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology ENNReal
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg SFT.Fredholm

noncomputable section

namespace SFT.Orientation

variable {n k : ℕ} {δ : ℝ} {hδ : 0 ≤ δ}

/-! ## 1. One function -/

theorem mulF_eq_mulHL {χ : ℝ → ℝ} (hχ : ∀ l, Mult l χ) (u : H k hδ) : mulF k hδ _ (isCoef_of_s hχ) u = mulHL χ (hχ k) u := H.ext_ae (by
  filter_upwards [val_mulF (isCoef_of_s hχ) u, val_mulHL χ (hχ k) u] with x h1 h2
  rw [h1, h2])

/-- **The estimate for a shift followed by a cut-off function.** -/
theorem norm_cut_shH_le {χ : ℝ → ℝ} (hχ : Mult k χ) {a C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (h : ∀ i ≤ k, ∀ s, |iteratedDeriv i χ s| * Real.exp (δ * |s|) ≤ C * (M * Real.exp (δ * |s - a|))) (u : H k hδ) :
    ‖mulHL χ hχ (shH a 0 u)‖ ≤ multK k C * M * Fintype.card (idx k) * ‖u‖ := by
  have hm : Measurable fun s => M * guE δ s := measurable_const.mul (measurable_guE δ)
  have h1 : guSum (guE δ) (mulHL χ hχ (shH a 0 u)) ≤ ENNReal.ofReal (multK k C) * guSum (fun s => M * guE δ (s - a)) (shH a 0 u) := guSum_mulHL (hm.comp (measurable_id.sub_const a)) hχ hC (fun i hi s => by
    change |guE δ s * iteratedDeriv i χ s| ≤ C * |M * guE δ (s - a)|
    rw [abs_mul, abs_mul, abs_of_pos (guE_pos _ _), abs_of_nonneg hM, abs_of_pos (guE_pos _ _), mul_comm]
    exact h i hi s) (shH a 0 u)
  have h2 : guSum (fun s => M * guE δ (s - a)) (shH a 0 u) ≤ guSum (fun s => M * guE δ s) u := guSum_shH hm (fun s => le_rfl) 0 u
  have h3 : guSum (fun s => M * guE δ s) u = ENNReal.ofReal M * guSum (guE δ) u := by
    rw [guSum, guSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => guDv_const_mul hM u p
  have hK := multK_nonneg k hC
  have h5 : ENNReal.ofReal ‖mulHL χ hχ (shH a 0 u)‖ ≤ ENNReal.ofReal (multK k C * M * Fintype.card (idx k) * ‖u‖) := by
    refine (ofReal_norm_le_guSum _).trans (h1.trans ?_)
    have h4 : guSum (fun s => M * guE δ (s - a)) (shH a 0 u) ≤ ENNReal.ofReal M * ((Fintype.card (idx k) : ℝ≥0∞) * ENNReal.ofReal ‖u‖) := (h2.trans h3.le).trans (by gcongr; exact guSum_guE_le u)
    refine (mul_le_mul_right h4 _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hK]
    congr 1; ring
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h5

theorem abs_right {s R : ℝ} (hR : 0 ≤ R) (hs : s ≤ 3) : |s| ≤ |s - R| + 6 - R := by
  rcases abs_cases s with h | h <;> rcases abs_cases (s - R) with h' | h' <;> linarith

theorem iteratedDeriv_zero_of {χ : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (h : ∀ s ∈ U, χ s = 0) (i : ℕ) {s : ℝ} (hs : s ∈ U) : iteratedDeriv i χ s = 0 := by
  have : χ =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by filter_upwards [hU.mem_nhds hs] with t ht using h t ht
  rw [this.iteratedDeriv_eq]; simp

/-- **The cut-off function on the left side**: `‖χ(s) u(s - R)‖ ≤ C e^{-δR} ‖u‖` if `χ = 0` for `s > 3`. -/
theorem exists_cut_right (k : ℕ) (hδ : 0 ≤ δ) {χ : ℝ → ℝ} (hχ : Mult k χ) (h0 : ∀ s, 3 < s → χ s = 0) : ∃ C, 0 ≤ C ∧ ∀ R, 0 ≤ R → ∀ u : H k hδ, ‖mulHL χ hχ (shH R 0 u)‖ ≤ C * Real.exp (-(δ * R)) * ‖u‖ := by
  obtain ⟨C, hC⟩ := hχ.bdd
  refine ⟨multK k |C| * Real.exp (6 * δ) * Fintype.card (idx k), by have := multK_nonneg k (abs_nonneg C); positivity, fun R hR u => ?_⟩
  refine (norm_cut_shH_le hχ (a := R) (abs_nonneg C) (Real.exp_pos (δ * (6 - R))).le (fun i hi s => ?_) u).trans (le_of_eq ?_)
  · rcases lt_or_ge 3 s with hs | hs
    · rw [iteratedDeriv_zero_of isOpen_Ioi h0 i hs, abs_zero, zero_mul]; positivity
    · refine mul_le_mul ((hC i hi s).trans (le_abs_self C)) ?_ (Real.exp_pos _).le (abs_nonneg C)
      rw [← Real.exp_add, Real.exp_le_exp, ← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith [abs_right hR hs]) hδ
  · have : Real.exp (δ * (6 - R)) = Real.exp (6 * δ) * Real.exp (-(δ * R)) := by rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring

/-- **The cut-off function on the right side**: `‖χ(s) u(s + R)‖ ≤ C e^{-δR} ‖u‖` if `χ = 0` for `s < -3`. -/
theorem exists_cut_left (k : ℕ) (hδ : 0 ≤ δ) {χ : ℝ → ℝ} (hχ : Mult k χ) (h0 : ∀ s, s < -3 → χ s = 0) : ∃ C, 0 ≤ C ∧ ∀ R, 0 ≤ R → ∀ u : H k hδ, ‖mulHL χ hχ (shH (-R) 0 u)‖ ≤ C * Real.exp (-(δ * R)) * ‖u‖ := by
  obtain ⟨C, hC⟩ := hχ.bdd
  refine ⟨multK k |C| * Real.exp (6 * δ) * Fintype.card (idx k), by have := multK_nonneg k (abs_nonneg C); positivity, fun R hR u => ?_⟩
  refine (norm_cut_shH_le hχ (a := -R) (abs_nonneg C) (Real.exp_pos (δ * (6 - R))).le (fun i hi s => ?_) u).trans (le_of_eq ?_)
  · rcases lt_or_ge s (-3) with hs | hs
    · rw [iteratedDeriv_zero_of isOpen_Iio h0 i hs, abs_zero, zero_mul]; positivity
    · refine mul_le_mul ((hC i hi s).trans (le_abs_self C)) ?_ (Real.exp_pos _).le (abs_nonneg C)
      rw [← Real.exp_add, Real.exp_le_exp, ← mul_add]
      have := abs_right (s := -s) hR (by linarith)
      rw [abs_neg, ← abs_neg (-s - R), neg_sub, sub_neg_eq_add, add_comm R s] at this
      exact mul_le_mul_of_nonneg_left (by rw [sub_neg_eq_add]; linarith) hδ
  · have : Real.exp (δ * (6 - R)) = Real.exp (6 * δ) * Real.exp (-(δ * R)) := by rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring

/-! ## 2. Tuples -/

variable (n k hδ) in
/-- The shift `u ↦ u(s - a, t)` of tuples. -/
def shL (a : ℝ) : (Fin n → H k hδ) →L[ℝ] (Fin n → H k hδ) := ContinuousLinearMap.pi fun i => (shH a 0).comp (ContinuousLinearMap.proj i)

theorem shL_apply (a : ℝ) (u : Fin n → H k hδ) (i : Fin n) : shL n k hδ a u i = shH a 0 (u i) := rfl

theorem shL_shL (a b : ℝ) (u : Fin n → H k hδ) : shL n k hδ a (shL n k hδ b u) = shL n k hδ (a + b) u := funext fun i => by
  rw [shL_apply, shL_apply, shL_apply, shH_comp_shH, add_zero]

theorem shL_zero (u : Fin n → H k hδ) : shL n k hδ 0 u = u := funext fun i => shH_zero_zero (u i)

variable (n k hδ) in
/-- The shift as an isomorphism. -/
def shN (a : ℝ) : (Fin n → H k hδ) ≃L[ℝ] (Fin n → H k hδ) :=
  ContinuousLinearEquiv.equivOfInverse (shL n k hδ a) (shL n k hδ (-a)) (fun u => by rw [shL_shL, neg_add_cancel, shL_zero]) fun u => by rw [shL_shL, add_neg_cancel, shL_zero]

theorem shN_apply (a : ℝ) (u : Fin n → H k hδ) (i : Fin n) : shN n k hδ a u i = shH a 0 (u i) := rfl

theorem shN_symm (a : ℝ) (u : Fin n → H k hδ) : (shN n k hδ a).symm u = shN n k hδ (-a) u := rfl

theorem shN_shN (a b : ℝ) (u : Fin n → H k hδ) : shN n k hδ a (shN n k hδ b u) = shN n k hδ (a + b) u := shL_shL a b u

theorem shN_zero (u : Fin n → H k hδ) : shN n k hδ 0 u = u := shL_zero u

theorem norm_shN_le (a : ℝ) (u : Fin n → H k hδ) : ‖shN n k hδ a u‖ ≤ Fintype.card (idx k) * Real.exp (δ * |a|) * ‖u‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (norm_shH_le a 0 (u i)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (by positivity))

/-! ### The operator under shifts -/

/-- The shift of coefficients. -/
def shZ (a : ℝ) (Z : Fin n → Fin n → ℝ × ℝ → ℝ) (i l : Fin n) (x : ℝ × ℝ) : ℝ := Z i l (x.1 - a, x.2)

theorem Ds_shift (a : ℝ) (A : ℝ × ℝ → ℝ) : Ds (fun x : ℝ × ℝ => A (x.1 - a, x.2)) = fun x => Ds A (x.1 - a, x.2) := funext fun x => by
  have e : (fun x : ℝ × ℝ => A (x.1 - a, x.2)) = fun x => A (x + (-a, 0)) := funext fun x => by congr 1; exact Prod.ext (sub_eq_add_neg _ _) (add_zero _).symm
  have e' : (x.1 - a, x.2) = x + (-a, 0) := Prod.ext (sub_eq_add_neg _ _) (add_zero _).symm
  rw [Ds, Ds, e, fderiv_comp_add_right, e']

theorem Dt_shift (a : ℝ) (A : ℝ × ℝ → ℝ) : Dt (fun x : ℝ × ℝ => A (x.1 - a, x.2)) = fun x => Dt A (x.1 - a, x.2) := funext fun x => by
  have e : (fun x : ℝ × ℝ => A (x.1 - a, x.2)) = fun x => A (x + (-a, 0)) := funext fun x => by congr 1; exact Prod.ext (sub_eq_add_neg _ _) (add_zero _).symm
  have e' : (x.1 - a, x.2) = x + (-a, 0) := Prod.ext (sub_eq_add_neg _ _) (add_zero _).symm
  rw [Dt, Dt, e, fderiv_comp_add_right, e']

/-- The derivatives of a shifted function. -/
theorem pD_shift (a : ℝ) (A : ℝ × ℝ → ℝ) (i j : ℕ) (x : ℝ × ℝ) : pD i j (fun x : ℝ × ℝ => A (x.1 - a, x.2)) x = pD i j A (x.1 - a, x.2) := by
  have e1 : ∀ (j : ℕ) (f : ℝ × ℝ → ℝ), Dt^[j] (fun x : ℝ × ℝ => f (x.1 - a, x.2)) = fun x => Dt^[j] f (x.1 - a, x.2) := fun j => by
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih => intro f; rw [iterate_succ_apply, iterate_succ_apply, Dt_shift, ih (Dt f)]
  have e2 : ∀ (i : ℕ) (f : ℝ × ℝ → ℝ), Ds^[i] (fun x : ℝ × ℝ => f (x.1 - a, x.2)) = fun x => Ds^[i] f (x.1 - a, x.2) := fun j => by
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih => intro f; rw [iterate_succ_apply, iterate_succ_apply, Ds_shift, ih (Ds f)]
  change Ds^[i] (Dt^[j] _) x = Ds^[i] (Dt^[j] _) _
  rw [e1, e2]

theorem isCoef_shift (a : ℝ) {A : ℝ × ℝ → ℝ} (hA : IsCoef A) : IsCoef fun x : ℝ × ℝ => A (x.1 - a, x.2) := by
  refine ⟨⟨hA.smPer.1.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd), fun s t => hA.smPer.2 (s - a) t⟩, fun i j => ?_⟩
  obtain ⟨C, hC⟩ := hA.bdd i j
  exact ⟨C, fun x => by rw [pD_shift]; exact hC _⟩

theorem isCoef_shZ (a : ℝ) {Z : Fin n → Fin n → ℝ × ℝ → ℝ} (hZ : IsCoefMat Z) : IsCoefMat (shZ a Z) := fun i l => isCoef_shift a (hZ i l)

theorem shH_mulF (a : ℝ) {A : ℝ × ℝ → ℝ} (hA : IsCoef A) (u : H k hδ) : shH a 0 (mulF k hδ A hA u) = mulF k hδ _ (isCoef_shift a hA) (shH a 0 u) := H.ext_ae (by
  have hq := (measurePreserving_shT a 0).quasiMeasurePreserving
  filter_upwards [val_shH a 0 (mulF k hδ A hA u), hq.ae_eq_comp (val_mulF hA u), val_mulF (isCoef_shift a hA) (shH a 0 u), val_shH a 0 u] with x h1 h2 h3 h4
  simp only [Function.comp] at h2
  rw [h1, h2, h3, h4]
  congr 1
  obtain ⟨j, hj⟩ := rot_int 0 x.2
  have hp : Function.Periodic (fun t => A (x.1 - a, t)) 1 := fun t => hA.smPer.2 (x.1 - a) t
  change A (x.1 - a, rot 0 x.2) = _
  rw [hj, sub_zero]
  have := hp.int_mul j x.2
  rwa [mul_one] at this)

theorem shN_dOp (a : ℝ) {J' : Fin n → Fin n → ℝ} {Z : Fin n → Fin n → ℝ × ℝ → ℝ} (hZ : IsCoefMat Z) (u : Fin n → H (k + 1) hδ) :
    shN n k hδ a (dOp k hδ J' Z hZ u) = dOp k hδ J' (shZ a Z) (isCoef_shZ a hZ) (shN n (k + 1) hδ a u) := funext fun i => by
  have hl : ∀ v : H (k + 1) hδ, shH a 0 (lowH k hδ v) = lowH k hδ (shH a 0 v) := fun v => valCLM_injective rfl
  rw [shN_apply, dOp_apply, dOp_apply, tOp_apply, tOp_apply, map_add, map_sum, shN_apply, dsH_shH]
  refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  rw [map_add, map_smul, shN_apply, dtH_shH, shH_mulF, hl]; rfl

/-! ## 3. Pairs of tuples -/

variable (n k hδ) in
/-- `H^{k,δ}(ℝ × S¹, ℝⁿ)²`. -/
abbrev P := (Fin n → H k hδ) × (Fin n → H k hδ)

variable (n k hδ) in
/-- **The shift to the middle of the neck**: `(u₁, u₂) ↦ (u₁(s + R), u₂(s - R))`. -/
def B (R : ℝ) : P n k hδ ≃L[ℝ] P n k hδ := (shN n k hδ (-R)).prodCongr (shN n k hδ R)

theorem B_apply (R : ℝ) (u : P n k hδ) : B n k hδ R u = (shN n k hδ (-R) u.1, shN n k hδ R u.2) := rfl

theorem B_symm_apply (R : ℝ) (u : P n k hδ) : (B n k hδ R).symm u = (shN n k hδ R u.1, shN n k hδ (-R) u.2) := Prod.ext (by
  change (shN n k hδ (-R)).symm u.1 = _; rw [shN_symm, neg_neg]) rfl

variable (n k hδ) in
/-- `(u₁, u₂) ↦ (χ₁ u₁, χ₂ u₂)`. -/
def cut₂ (χ₁ χ₂ : ℝ → ℝ) (h₁ : ∀ l, Mult l χ₁) (h₂ : ∀ l, Mult l χ₂) : P n k hδ →L[ℝ] P n k hδ := (cutN n k hδ χ₁ h₁).prodMap (cutN n k hδ χ₂ h₂)

theorem cut₂_apply {χ₁ χ₂ : ℝ → ℝ} (h₁ : ∀ l, Mult l χ₁) (h₂ : ∀ l, Mult l χ₂) (u : P n k hδ) : cut₂ n k hδ χ₁ χ₂ h₁ h₂ u = (cutN n k hδ χ₁ h₁ u.1, cutN n k hδ χ₂ h₂ u.2) := rfl

variable (n k hδ) in
theorem exists_cutN_shN {χ : ℝ → ℝ} (h : ∀ l, Mult l χ) (h0 : ∀ s, 3 < s → χ s = 0) : ∃ C, 0 ≤ C ∧ ∀ R, 0 ≤ R → ∀ u, ‖cutN n k hδ χ h (shN n k hδ R u)‖ ≤ C * Real.exp (-(δ * R)) * ‖u‖ := by
  obtain ⟨C, hC, hC'⟩ := exists_cut_right k hδ (h k) h0
  refine ⟨C, hC, fun R hR u => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩
  rw [cutN_apply, mulF_eq_mulHL, shN_apply]
  exact (hC' R hR (u i)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (by positivity))

variable (n k hδ) in
theorem exists_cutN_shN_neg {χ : ℝ → ℝ} (h : ∀ l, Mult l χ) (h0 : ∀ s, s < -3 → χ s = 0) : ∃ C, 0 ≤ C ∧ ∀ R, 0 ≤ R → ∀ u, ‖cutN n k hδ χ h (shN n k hδ (-R) u)‖ ≤ C * Real.exp (-(δ * R)) * ‖u‖ := by
  obtain ⟨C, hC, hC'⟩ := exists_cut_left k hδ (h k) h0
  refine ⟨C, hC, fun R hR u => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩
  rw [cutN_apply, mulF_eq_mulHL, shN_apply]
  exact (hC' R hR (u i)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (by positivity))

theorem norm_pair_le {X Y X' Y' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] {L : X × Y →L[ℝ] X' × Y'} {C C' q : ℝ} (hC : 0 ≤ C)
    (hC' : 0 ≤ C') (hq : 0 ≤ q) (h1 : ∀ u, ‖(L u).1‖ ≤ C * q * ‖u.1‖) (h2 : ∀ u, ‖(L u).2‖ ≤ C' * q * ‖u.2‖) : ‖L‖ ≤ (C + C') * q := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  rw [Prod.norm_def]
  have a1 := norm_fst_le u
  have a2 := norm_snd_le u
  refine max_le ((h1 u).trans ?_) ((h2 u).trans ?_)
  · exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hq) a1 (norm_nonneg _) (by positivity)
  · exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hq) a2 (norm_nonneg _) (by positivity)

variable (n k hδ) in
/-- **Cut-off functions after the shift.** -/
theorem norm_cut₂_B_le {χ₁ χ₂ : ℝ → ℝ} (h₁ : ∀ l, Mult l χ₁) (h₂ : ∀ l, Mult l χ₂) (z₁ : ∀ s, s < -3 → χ₁ s = 0) (z₂ : ∀ s, 3 < s → χ₂ s = 0) :
    ∃ C, 0 ≤ C ∧ ∀ R, 0 ≤ R → ‖cut₂ n k hδ χ₁ χ₂ h₁ h₂ ∘L (B n k hδ R : P n k hδ →L[ℝ] P n k hδ)‖ ≤ C * Real.exp (-(δ * R)) := by
  obtain ⟨C, hC, hC'⟩ := exists_cutN_shN_neg n k hδ h₁ z₁
  obtain ⟨D, hD, hD'⟩ := exists_cutN_shN n k hδ h₂ z₂
  exact ⟨C + D, by positivity, fun R hR => norm_pair_le hC hD (Real.exp_pos _).le (fun u => hC' R hR u.1) fun u => hD' R hR u.2⟩

variable (n k hδ) in
/-- **Cut-off functions after the inverse shift.** -/
theorem norm_cut₂_B_symm_le {χ₁ χ₂ : ℝ → ℝ} (h₁ : ∀ l, Mult l χ₁) (h₂ : ∀ l, Mult l χ₂) (z₁ : ∀ s, 3 < s → χ₁ s = 0) (z₂ : ∀ s, s < -3 → χ₂ s = 0) :
    ∃ C, 0 ≤ C ∧ ∀ R, 0 ≤ R → ‖cut₂ n k hδ χ₁ χ₂ h₁ h₂ ∘L ((B n k hδ R).symm : P n k hδ →L[ℝ] P n k hδ)‖ ≤ C * Real.exp (-(δ * R)) := by
  obtain ⟨C, hC, hC'⟩ := exists_cutN_shN n k hδ h₁ z₁
  obtain ⟨D, hD, hD'⟩ := exists_cutN_shN_neg n k hδ h₂ z₂
  refine ⟨C + D, by positivity, fun R hR => norm_pair_le hC hD (Real.exp_pos _).le (fun u => ?_) fun u => ?_⟩
  · change ‖cutN n k hδ χ₁ h₁ ((B n k hδ R).symm u).1‖ ≤ _
    rw [B_symm_apply]; exact hC' R hR u.1
  · change ‖cutN n k hδ χ₂ h₂ ((B n k hδ R).symm u).2‖ ≤ _
    rw [B_symm_apply]; exact hD' R hR u.2

theorem norm_B_symm_le {R : ℝ} (hR : 0 ≤ R) : ‖((B n k hδ R).symm : P n k hδ →L[ℝ] P n k hδ)‖ ≤ (Fintype.card (idx k) + Fintype.card (idx k)) * Real.exp (δ * R) := by
  refine norm_pair_le (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Real.exp_pos _).le (fun u => ?_) fun u => ?_
  · change ‖((B n k hδ R).symm u).1‖ ≤ _
    rw [B_symm_apply]
    have := norm_shN_le (hδ := hδ) R u.1
    rwa [abs_of_nonneg hR] at this
  · change ‖((B n k hδ R).symm u).2‖ ≤ _
    rw [B_symm_apply]
    have := norm_shN_le (hδ := hδ) (-R) u.2
    rwa [abs_neg, abs_of_nonneg hR] at this

/-! ## 4. Operators in the neck -/

/-- `N` in the middle of the neck, `B_R⁻¹ N B_R`. -/
def loc {k k' : ℕ} (R : ℝ) (N : P n k hδ →L[ℝ] P n k' hδ) : P n k hδ →L[ℝ] P n k' hδ := ((B n k' hδ R).symm : P n k' hδ →L[ℝ] P n k' hδ) ∘L N ∘L (B n k hδ R : P n k hδ →L[ℝ] P n k hδ)

theorem loc_apply {k k' : ℕ} (R : ℝ) (N : P n k hδ →L[ℝ] P n k' hδ) (u : P n k hδ) : loc R N u = (B n k' hδ R).symm (N (B n k hδ R u)) := rfl

theorem loc_comp {k k' k'' : ℕ} (R : ℝ) (N : P n k hδ →L[ℝ] P n k' hδ) (N' : P n k' hδ →L[ℝ] P n k'' hδ) : loc R N' ∘L loc R N = loc R (N' ∘L N) := ContinuousLinearMap.ext fun u => by
  change (B n k'' hδ R).symm (N' (B n k' hδ R ((B n k' hδ R).symm (N (B n k hδ R u))))) = _
  rw [(B n k' hδ R).apply_symm_apply]; rfl

variable {χ₁ χ₂ : ℝ → ℝ} (h₁ : ∀ l, Mult l χ₁) (h₂ : ∀ l, Mult l χ₂)

variable (n k hδ) in
/-- **An operator in the middle of the neck is bounded independently of the length of the neck.** -/
theorem norm_loc_le (z₁ : ∀ s, s < -3 → χ₁ s = 0) (z₂ : ∀ s, 3 < s → χ₂ s = 0) : ∃ C, 0 ≤ C ∧ ∀ (k' : ℕ) (N : P n k hδ →L[ℝ] P n k' hδ) (R : ℝ), 0 ≤ R → ‖loc R (N ∘L cut₂ n k hδ χ₁ χ₂ h₁ h₂)‖ ≤ C * Fintype.card (idx k') * ‖N‖ := by
  obtain ⟨C, hC, hC'⟩ := norm_cut₂_B_le n k hδ h₁ h₂ z₁ z₂
  refine ⟨2 * C, by positivity, fun k' N R hR => ?_⟩
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul (norm_B_symm_le hR) ((ContinuousLinearMap.opNorm_comp_le N _).trans (mul_le_mul_of_nonneg_left (hC' R hR) (norm_nonneg N))) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_))
  have : Real.exp (δ * R) * Real.exp (-(δ * R)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination (2 * C * Fintype.card (idx k') * ‖N‖) * this

/-- A cut-off function with bounded support and a shift, on test functions. -/
theorem cut_shH_toH {χ : ℝ → ℝ} (hχ : ∀ l, Mult l χ) {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) {r : ℝ} (hr : ∀ s t, r < |s| → φ (s, t) = 0) {a : ℝ} (h : ∀ s, χ s ≠ 0 → r < |s - a|) : mulF k hδ _ (isCoef_of_s hχ) (shH a 0 (toH k hδ hφ)) = 0 := H.ext_ae (by
  have hq := (measurePreserving_shT a 0).quasiMeasurePreserving
  rw [map_zero]
  filter_upwards [val_mulF (isCoef_of_s hχ) (shH a 0 (toH k hδ hφ)), val_shH a 0 (toH k hδ hφ), hq.ae_eq_comp (Neck.val_toH (m := k) (hδ := hδ) hφ), Lp.coeFn_zero ℝ 2 cyl] with x h1 h2 h3 h4
  simp only [Function.comp] at h3
  rw [h1, h2, h3, h4]
  by_cases h0 : χ x.1 = 0
  · rw [h0, zero_mul]; rfl
  · have : φ (shT a 0 x) = 0 := hr (x.1 - a) _ (h _ h0)
    rw [this, mul_zero]; rfl)

/-- **An operator in the middle of the neck converges strongly to `0`.** -/
theorem tendsto_loc (z₁ : ∀ s, 3 < |s| → χ₁ s = 0) (z₂ : ∀ s, 3 < |s| → χ₂ s = 0) {k' : ℕ} (N : P n k hδ →L[ℝ] P n k' hδ) (u : P n k hδ) : Tendsto (fun R => loc R (N ∘L cut₂ n k hδ χ₁ χ₂ h₁ h₂) u) atTop (𝓝 0) := by
  have m1 : ∀ s, χ₁ s ≠ 0 → |s| ≤ 3 := fun s hs => not_lt.1 fun h => hs (z₁ s h)
  have m2 : ∀ s, χ₂ s ≠ 0 → |s| ≤ 3 := fun s hs => not_lt.1 fun h => hs (z₂ s h)
  obtain ⟨C, hC, hC'⟩ := norm_loc_le n k hδ h₁ h₂ (fun s hs => z₁ s (by rw [abs_of_neg (by linarith)]; linarith)) fun s hs => z₂ s (hs.trans_le (le_abs_self s))
  set C₀ := C * Fintype.card (idx k') * ‖N‖
  have hC₀ : 0 ≤ C₀ := by positivity
  have hD := (dense_toHn n k hδ).prod (dense_toHn n k hδ)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨v, hv, hd⟩ := hD.exists_dist_lt u (show 0 < ε / (C₀ + 1) by positivity)
  obtain ⟨⟨φ, hφ, e1⟩, ⟨φ', hφ', e2⟩⟩ := hv
  choose r hr using fun i => (hφ i).bddSupp
  choose r' hr' using fun i => (hφ' i).bddSupp
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_gt_atTop (∑ i, |r i| + 3), eventually_gt_atTop (∑ i, |r' i| + 3)] with R hR hR1 hR2
  have key : ∀ {φ : Fin n → ℝ × ℝ → ℝ} {r : Fin n → ℝ} (_ : R > ∑ i, |r i| + 3) (i : Fin n) (s : ℝ) (_ : |s| ≤ 3), r i < |s + R| ∧ r i < |s - R| := fun {φ r} h i s hs => by
    have a1 : |r i| ≤ ∑ i, |r i| := Finset.single_le_sum (f := fun i => |r i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have a2 := le_abs_self (r i)
    have a3 := abs_le.1 hs
    exact ⟨lt_of_lt_of_le (by linarith) (le_abs_self _), lt_of_lt_of_le (by linarith) (neg_le_abs _)⟩
  have h0 : loc R (N ∘L cut₂ n k hδ χ₁ χ₂ h₁ h₂) v = 0 := by
    have : cut₂ n k hδ χ₁ χ₂ h₁ h₂ (B n k hδ R v) = 0 := by
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · change mulF k hδ _ (isCoef_of_s h₁) (shH (-R) 0 (v.1 i)) = 0
        rw [e1]
        exact cut_shH_toH h₁ (hφ i) (hr i) fun s hs => by rw [sub_neg_eq_add]; exact (key (φ := φ) hR1 i s (m1 s hs)).1
      · change mulF k hδ _ (isCoef_of_s h₂) (shH R 0 (v.2 i)) = 0
        rw [e2]
        exact cut_shH_toH h₂ (hφ' i) (hr' i) fun s hs => (key (φ := φ) hR2 i s (m2 s hs)).2
    rw [loc_apply]
    change (B n k' hδ R).symm (N (cut₂ n k hδ χ₁ χ₂ h₁ h₂ (B n k hδ R v))) = 0
    rw [this, map_zero, map_zero]
  have h3 : loc R (N ∘L cut₂ n k hδ χ₁ χ₂ h₁ h₂) u = loc R (N ∘L cut₂ n k hδ χ₁ χ₂ h₁ h₂) (u - v) := by rw [map_sub, h0, sub_zero]
  rw [dist_zero_right, h3]
  rw [dist_eq_norm] at hd
  calc _ ≤ C₀ * ‖u - v‖ := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hC' k' N R hR) (norm_nonneg _))
    _ ≤ C₀ * (ε / (C₀ + 1)) := mul_le_mul_of_nonneg_left hd.le hC₀
    _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith

end SFT.Orientation
