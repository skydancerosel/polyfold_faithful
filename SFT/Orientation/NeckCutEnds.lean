import SFT.Orientation.NeckDecay
import SFT.Orientation.ModelBounds

/-!
# The model of a neck with cut-off functions for the ends beyond its middle

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4, §4.3–4.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §11 and §18.3.

The operator which is joined to the operator of the glued cylinder in the total gluing acts on the parts of the two half-cylinders beyond the middle of the neck, up to their ends: the projection along the glued sections is the identity there. A change of this operator does not have its support in the middle of
the neck. So the cut-off functions `ψ_R` of `isNeckModel_const`, with support `|s| ≤ 3` in the coordinates of the middle, are replaced by functions which are `1` on these parts.

* `IsEndCut a χ₁ χ₂`: `χ₁ = 1` for `|s| ≤ 3` and `0` for `s < -a`; `χ₂ = 1` for `|s| ≤ 3` and `0` for `s > a`. No condition is put on `χ₁` for `s → ∞` and `χ₂` for `s → -∞`. So functions with support in the middle are allowed, and also functions which are `1` up to the ends.
* `cutE R`: the cut-off operator in the coordinates of the ends. `norm_loc_cut_le`: `‖B_R⁻¹ N χ B_R‖ ≤ C ‖N‖`, with `C` independent of `R`.
* **`isNeckModel_cut`**: the cylinder with the constants `a, b ∈ ker A` satisfies `IsNeckModel` with these cut-off functions; **`tendsto_functional_cutE`**: and the hypothesis on functionals for the transport on a surface.
* `endCut`: functions with `χ₁ = 1` for `s ≥ -4`, `χ₂ = 1` for `s ≤ 4`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology RealInnerProductSpace
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg SFT.Fredholm

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

/-! ## 1. The cut-off functions -/

/-- **Cut-off functions for the ends beyond the middle of the neck.** -/
structure IsEndCut (a : ℝ) (χ₁ χ₂ : ℝ → ℝ) : Prop where
  nonneg : 0 ≤ a
  mult₁ : ∀ l, Mult l χ₁
  mult₂ : ∀ l, Mult l χ₂
  one₁ : ∀ s, |s| ≤ 3 → χ₁ s = 1
  one₂ : ∀ s, |s| ≤ 3 → χ₂ s = 1
  zero₁ : ∀ s, s < -a → χ₁ s = 0
  zero₂ : ∀ s, a < s → χ₂ s = 0

/-- `β(-5 - s)`: it is `1` for `s ≥ -4` and `0` for `s ≤ -6`. -/
def endCut₁ (s : ℝ) : ℝ := stdCutoff (-5 - s)

/-- `β(-5 + s)`: it is `1` for `s ≤ 4` and `0` for `s ≥ 6`. -/
def endCut₂ (s : ℝ) : ℝ := stdCutoff (-5 + s)

theorem endCut₁_one {s : ℝ} (hs : -4 ≤ s) : endCut₁ s = 1 := isCutoff_stdCutoff.one_of_le _ (by linarith)
theorem endCut₂_one {s : ℝ} (hs : s ≤ 4) : endCut₂ s = 1 := isCutoff_stdCutoff.one_of_le _ (by linarith)

/-- **They are `1` up to the ends.** -/
theorem isEndCut_endCut : IsEndCut 6 endCut₁ endCut₂ where
  nonneg := by norm_num
  mult₁ := mult_cutP isCutoff_stdCutoff (-5)
  mult₂ := mult_cutM isCutoff_stdCutoff (-5)
  one₁ := fun s hs => endCut₁_one (by linarith [(abs_le.1 hs).1])
  one₂ := fun s hs => endCut₂_one (by linarith [(abs_le.1 hs).2])
  zero₁ := fun s hs => isCutoff_stdCutoff.zero_of_ge (by linarith)
  zero₂ := fun s hs => isCutoff_stdCutoff.zero_of_ge (by linarith)

/-! ## 2. The bounds -/

section Bounds

variable {k : ℕ} {δ : ℝ}

theorem abs_right_of {a s R : ℝ} (ha : 0 ≤ a) (hR : 0 ≤ R) (hs : s ≤ a) : |s| ≤ |s - R| + 2 * a - R := by
  rcases abs_cases s with h | h <;> rcases abs_cases (s - R) with h' | h' <;> linarith

/-- `‖χ(s) u(s - R)‖ ≤ C e^{-δR} ‖u‖` if `χ = 0` for `s > a`. -/
theorem exists_cut_right_of (k : ℕ) (hδ : 0 ≤ δ) {a : ℝ} (ha : 0 ≤ a) {χ : ℝ → ℝ} (hχ : Mult k χ) (h0 : ∀ s, a < s → χ s = 0) : ∃ C, 0 ≤ C ∧ ∀ R, 0 ≤ R → ∀ u : H k hδ, ‖mulHL χ hχ (shH R 0 u)‖ ≤ C * Real.exp (-(δ * R)) * ‖u‖ := by
  obtain ⟨C, hC⟩ := hχ.bdd
  refine ⟨multK k |C| * Real.exp (2 * a * δ) * Fintype.card (idx k), by have := multK_nonneg k (abs_nonneg C); positivity, fun R hR u => ?_⟩
  refine (norm_cut_shH_le hχ (a := R) (abs_nonneg C) (Real.exp_pos (δ * (2 * a - R))).le (fun i hi s => ?_) u).trans (le_of_eq ?_)
  · rcases lt_or_ge a s with hs | hs
    · rw [iteratedDeriv_zero_of isOpen_Ioi h0 i hs, abs_zero, zero_mul]; positivity
    · refine mul_le_mul ((hC i hi s).trans (le_abs_self C)) ?_ (Real.exp_pos _).le (abs_nonneg C)
      rw [← Real.exp_add, Real.exp_le_exp, ← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith [abs_right_of ha hR hs]) hδ
  · have : Real.exp (δ * (2 * a - R)) = Real.exp (2 * a * δ) * Real.exp (-(δ * R)) := by rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring

/-- `‖χ(s) u(s + R)‖ ≤ C e^{-δR} ‖u‖` if `χ = 0` for `s < -a`. -/
theorem exists_cut_left_of (k : ℕ) (hδ : 0 ≤ δ) {a : ℝ} (ha : 0 ≤ a) {χ : ℝ → ℝ} (hχ : Mult k χ) (h0 : ∀ s, s < -a → χ s = 0) : ∃ C, 0 ≤ C ∧ ∀ R, 0 ≤ R → ∀ u : H k hδ, ‖mulHL χ hχ (shH (-R) 0 u)‖ ≤ C * Real.exp (-(δ * R)) * ‖u‖ := by
  obtain ⟨C, hC⟩ := hχ.bdd
  refine ⟨multK k |C| * Real.exp (2 * a * δ) * Fintype.card (idx k), by have := multK_nonneg k (abs_nonneg C); positivity, fun R hR u => ?_⟩
  refine (norm_cut_shH_le hχ (a := -R) (abs_nonneg C) (Real.exp_pos (δ * (2 * a - R))).le (fun i hi s => ?_) u).trans (le_of_eq ?_)
  · rcases lt_or_ge s (-a) with hs | hs
    · rw [iteratedDeriv_zero_of isOpen_Iio h0 i hs, abs_zero, zero_mul]; positivity
    · refine mul_le_mul ((hC i hi s).trans (le_abs_self C)) ?_ (Real.exp_pos _).le (abs_nonneg C)
      rw [← Real.exp_add, Real.exp_le_exp, ← mul_add]
      have := abs_right_of (s := -s) ha hR (by linarith)
      rw [abs_neg, ← abs_neg (-s - R), neg_sub, sub_neg_eq_add, add_comm R s] at this
      exact mul_le_mul_of_nonneg_left (by rw [sub_neg_eq_add]; linarith) hδ
  · have : Real.exp (δ * (2 * a - R)) = Real.exp (2 * a * δ) * Real.exp (-(δ * R)) := by rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring

end Bounds

variable {n k : ℕ} {δ : ℝ} {hδ : 0 ≤ δ} {a : ℝ} {χ₁ χ₂ : ℝ → ℝ} (hχ : IsEndCut a χ₁ χ₂)

variable (n k hδ) in
/-- `(u₁, u₂) ↦ (χ₁ u₁, χ₂ u₂)`, in the coordinates of the middle of the neck. -/
def cutM (hχ : IsEndCut a χ₁ χ₂) : P n k hδ →L[ℝ] P n k hδ := cut₂ n k hδ χ₁ χ₂ hχ.mult₁ hχ.mult₂

variable (n k hδ) in
/-- **The cut-off operator in the coordinates of the ends**, `B_R⁻¹ χ B_R`. -/
def cutE (hχ : IsEndCut a χ₁ χ₂) (R : ℝ) : P n k hδ →L[ℝ] P n k hδ := loc R (cutM n k hδ hχ)

variable (n k hδ) in
/-- `‖χ B_R‖ ≤ C e^{-δR}`. -/
theorem norm_cutM_B_le : ∃ C, 0 ≤ C ∧ ∀ R, 0 ≤ R → ‖cutM n k hδ hχ ∘L (B n k hδ R : P n k hδ →L[ℝ] P n k hδ)‖ ≤ C * Real.exp (-(δ * R)) := by
  obtain ⟨C, hC, hC'⟩ := exists_cut_left_of k hδ hχ.nonneg (hχ.mult₁ k) hχ.zero₁
  obtain ⟨D, hD, hD'⟩ := exists_cut_right_of k hδ hχ.nonneg (hχ.mult₂ k) hχ.zero₂
  refine ⟨C + D, by positivity, fun R hR => norm_pair_le hC hD (Real.exp_pos _).le (fun u => ?_) fun u => ?_⟩
  · change ‖cutN n k hδ χ₁ hχ.mult₁ (shN n k hδ (-R) u.1)‖ ≤ _
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [cutN_apply, mulF_eq_mulHL, shN_apply]
    exact (hC' R hR (u.1 i)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm u.1 i) (by positivity))
  · change ‖cutN n k hδ χ₂ hχ.mult₂ (shN n k hδ R u.2)‖ ≤ _
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [cutN_apply, mulF_eq_mulHL, shN_apply]
    exact (hD' R hR (u.2 i)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm u.2 i) (by positivity))

variable (n k hδ) in
/-- **An operator after the cut-off functions is bounded independently of the length of the neck.** -/
theorem norm_loc_cut_le (k' : ℕ) : ∃ C, 0 ≤ C ∧ ∀ (N : P n k hδ →L[ℝ] P n k' hδ) (R : ℝ), 0 ≤ R → ‖loc R (N ∘L cutM n k hδ hχ)‖ ≤ C * ‖N‖ := by
  obtain ⟨C, hC, hC'⟩ := norm_cutM_B_le n k hδ hχ
  refine ⟨2 * C * Fintype.card (idx k'), by positivity, fun N R hR => ?_⟩
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul (norm_B_symm_le hR) ((ContinuousLinearMap.opNorm_comp_le N _).trans (mul_le_mul_of_nonneg_left (hC' R hR) (norm_nonneg N))) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_))
  have : Real.exp (δ * R) * Real.exp (-(δ * R)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination (2 * C * Fintype.card (idx k') * ‖N‖) * this

variable (n k hδ) in
theorem norm_cutE_le : ∃ C, 0 ≤ C ∧ ∀ R, 0 ≤ R → ‖cutE n k hδ hχ R‖ ≤ C := by
  obtain ⟨C, hC, hC'⟩ := norm_loc_cut_le n k hδ hχ k
  refine ⟨C * ‖ContinuousLinearMap.id ℝ (P n k hδ)‖, by positivity, fun R hR => ?_⟩
  have := hC' (ContinuousLinearMap.id ℝ _) R hR
  rwa [ContinuousLinearMap.id_comp] at this

/-! ## 3. The cut-off functions move to the ends -/

/-- In the coordinates of the ends the operator multiplies by `χ₁(s - R)` and `χ₂(s + R)`. -/
theorem cutE_fst (R : ℝ) (u : P n k hδ) (i : Fin n) : (cutE n k hδ hχ R u).1 i = mulHL _ (mult_shift_all hχ.mult₁ R k) (u.1 i) := by
  refine Eq.trans ?_ (shH_cut_shH hχ.mult₁ R (u.1 i))
  change ((B n k hδ R).symm (cutM n k hδ hχ (B n k hδ R u))).1 i = _
  rw [B_symm_apply]; rfl

theorem cutE_snd (R : ℝ) (u : P n k hδ) (i : Fin n) : (cutE n k hδ hχ R u).2 i = mulHL _ (mult_shift_all hχ.mult₂ (-R) k) (u.2 i) := by
  have := shH_cut_shH (k := k) (hδ := hδ) hχ.mult₂ (-R) (u.2 i)
  rw [neg_neg] at this
  refine Eq.trans ?_ this
  change ((B n k hδ R).symm (cutM n k hδ hχ (B n k hδ R u))).2 i = _
  rw [B_symm_apply]; rfl

/-- **The cut-off functions, seen by a functional.** -/
theorem tendsto_functional_cutE (g : P n k hδ →L[ℝ] ℝ) : Tendsto (fun R => ‖g ∘L cutE n k hδ hχ R‖) atTop (𝓝 0) := by
  classical
  obtain ⟨C₀, hC₀, hC'⟩ := norm_cutE_le n k hδ hχ
  let f₁ : Fin n → H k hδ →L[ℝ] ℝ := fun i => g ∘L ContinuousLinearMap.inl ℝ (Fin n → H k hδ) (Fin n → H k hδ) ∘L ContinuousLinearMap.single ℝ (fun _ : Fin n => H k hδ) i
  let f₂ : Fin n → H k hδ →L[ℝ] ℝ := fun i => g ∘L ContinuousLinearMap.inr ℝ (Fin n → H k hδ) (Fin n → H k hδ) ∘L ContinuousLinearMap.single ℝ (fun _ : Fin n => H k hδ) i
  have hg : ∀ w : P n k hδ, g w = ∑ i, f₁ i (w.1 i) + ∑ i, f₂ i (w.2 i) := fun w => by
    have e1 : w = (w.1, 0) + (0, w.2) := Prod.ext (add_zero _).symm (zero_add _).symm
    conv_lhs => rw [e1, map_add]
    have s1 : g (w.1, 0) = ∑ i, f₁ i (w.1 i) := by
      conv_lhs => rw [show g (w.1, 0) = (g ∘L ContinuousLinearMap.inl ℝ (Fin n → H k hδ) (Fin n → H k hδ)) w.1 from rfl, ← Finset.univ_sum_single w.1, map_sum]
      rfl
    have s2 : g (0, w.2) = ∑ i, f₂ i (w.2 i) := by
      conv_lhs => rw [show g (0, w.2) = (g ∘L ContinuousLinearMap.inr ℝ (Fin n → H k hδ) (Fin n → H k hδ)) w.2 from rfl, ← Finset.univ_sum_single w.2, map_sum]
      rfl
    rw [s1, s2]
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε' := ε / (2 * (2 * n + 1) * (C₀ + 1)) with hε'
  have hp : 0 < ε' := by positivity
  choose r₁ hr₁ using fun i => exists_tail (f₁ i) hp
  choose r₂ hr₂ using fun i => exists_tail (f₂ i) hp
  refine ⟨∑ i, |r₁ i| + ∑ i, |r₂ i| + a, fun R hR => ?_⟩
  have ha := hχ.nonneg
  have s0 : 0 ≤ ∑ i, |r₁ i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have s0' : 0 ≤ ∑ i, |r₂ i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hR0 : 0 ≤ R := by linarith
  have b1 : ∀ i, r₁ i + a ≤ R := fun i => by
    have := Finset.single_le_sum (f := fun i => |r₁ i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    exact (add_le_add_left ((le_abs_self (r₁ i)).trans this) a).trans (by linarith)
  have b2 : ∀ i, r₂ i + a ≤ R := fun i => by
    have := Finset.single_le_sum (f := fun i => |r₂ i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    exact (add_le_add_left ((le_abs_self (r₂ i)).trans this) a).trans (by linarith)
  have hn : ∀ u, ‖cutE n k hδ hχ R u‖ ≤ C₀ * ‖u‖ := fun u => (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hC' R hR0) (norm_nonneg _))
  have q1 : ∀ i s, |s| < r₁ i → χ₁ (s - R) = 0 := fun i s hs => hχ.zero₁ _ (by linarith [(abs_lt.1 hs).2, b1 i])
  have q2 : ∀ i s, |s| < r₂ i → χ₂ (s - -R) = 0 := fun i s hs => hχ.zero₂ _ (by linarith [(abs_lt.1 hs).1, b2 i])
  rw [dist_zero_right, norm_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (show 0 ≤ 2 * n * (ε' * C₀) by positivity) fun u => ?_) ?_
  · change ‖g (cutE n k hδ hχ R u)‖ ≤ _
    rw [hg, Real.norm_eq_abs]
    have k1 : ∀ i, |f₁ i ((cutE n k hδ hχ R u).1 i)| ≤ ε' * (C₀ * ‖u‖) := fun i => by
      refine Eq.trans_le (by rw [cutE_fst hχ]) ((hr₁ i _ (mult_shift_all hχ.mult₁ R k) (q1 i) (u.1 i)).trans (mul_le_mul_of_nonneg_left ?_ hp.le))
      rw [← cutE_fst hχ]; exact ((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans (hn u)
    have k2 : ∀ i, |f₂ i ((cutE n k hδ hχ R u).2 i)| ≤ ε' * (C₀ * ‖u‖) := fun i => by
      refine Eq.trans_le (by rw [cutE_snd hχ]) ((hr₂ i _ (mult_shift_all hχ.mult₂ (-R) k) (q2 i) (u.2 i)).trans (mul_le_mul_of_nonneg_left ?_ hp.le))
      rw [← cutE_snd hχ]; exact ((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans (hn u)
    have j1 := (Finset.abs_sum_le_sum_abs (fun i => f₁ i ((cutE n k hδ hχ R u).1 i)) Finset.univ).trans (Finset.sum_le_sum fun i _ => k1 i)
    have j2 := (Finset.abs_sum_le_sum_abs (fun i => f₂ i ((cutE n k hδ hχ R u).2 i)) Finset.univ).trans (Finset.sum_le_sum fun i _ => k2 i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at j1 j2
    refine (abs_add_le _ _).trans ((add_le_add j1 j2).trans (le_of_eq (by ring)))
  · have e : 2 * n * (ε' * C₀) = ε * (2 * n * C₀ / (2 * (2 * n + 1) * (C₀ + 1))) := by rw [hε']; ring
    rw [e]
    refine mul_lt_of_lt_one_right hε ?_
    rw [div_lt_one (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [mul_nonneg this hC₀]

/-- **`‖L χ_R‖ → 0` for a compact operator `L`.** -/
theorem tendsto_compact_cutE {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {L : P n k hδ →L[ℝ] Z} (hL : IsCompactOperator L) : Tendsto (fun R => ‖L ∘L cutE n k hδ hχ R‖) atTop (𝓝 0) := by
  obtain ⟨C, hC, hC'⟩ := norm_cutE_le n k hδ hχ
  exact tendsto_comp_compact (C := C) (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR using hC' R hR) (tendsto_functional_cutE hχ) hL

/-- **The cut-off operators converge strongly to `0`.** -/
theorem tendsto_cutE (u : P n k hδ) : Tendsto (fun R => cutE n k hδ hχ R u) atTop (𝓝 0) := by
  obtain ⟨C₀, hC₀, hC'⟩ := norm_cutE_le n k hδ hχ
  have hD := (dense_toHn n k hδ).prod (dense_toHn n k hδ)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨v, hv, hd⟩ := hD.exists_dist_lt u (show 0 < ε / (C₀ + 1) by positivity)
  obtain ⟨⟨φ, hφ, e1⟩, ⟨φ', hφ', e2⟩⟩ := hv
  choose r hr using fun i => (hφ i).bddSupp
  choose r' hr' using fun i => (hφ' i).bddSupp
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_gt_atTop (∑ i, |r i| + a), eventually_gt_atTop (∑ i, |r' i| + a)] with R hR hR1 hR2
  have key : ∀ {r : Fin n → ℝ} (_ : R > ∑ i, |r i| + a) (i : Fin n), r i + a < R := fun {r} h i => by
    have a1 : |r i| ≤ ∑ i, |r i| := Finset.single_le_sum (f := fun i => |r i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    linarith [le_abs_self (r i)]
  have h0 : cutE n k hδ hχ R v = 0 := by
    have : cutM n k hδ hχ (B n k hδ R v) = 0 := by
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · change mulF k hδ _ (isCoef_of_s hχ.mult₁) (shH (-R) 0 (v.1 i)) = 0
        rw [e1]
        refine cut_shH_toH hχ.mult₁ (hφ i) (hr i) fun s hs => ?_
        have h1 : -a ≤ s := not_lt.1 fun h => hs (hχ.zero₁ s h)
        have := key hR1 i
        exact lt_of_lt_of_le (by linarith) (le_abs_self _)
      · change mulF k hδ _ (isCoef_of_s hχ.mult₂) (shH R 0 (v.2 i)) = 0
        rw [e2]
        refine cut_shH_toH hχ.mult₂ (hφ' i) (hr' i) fun s hs => ?_
        have h1 : s ≤ a := not_lt.1 fun h => hs (hχ.zero₂ s h)
        have := key hR2 i
        exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
    rw [cutE, loc_apply, this, map_zero]
  have h3 : cutE n k hδ hχ R u = cutE n k hδ hχ R (u - v) := by rw [map_sub, h0, sub_zero]
  rw [dist_zero_right, h3]
  rw [dist_eq_norm] at hd
  calc _ ≤ C₀ * ‖u - v‖ := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hC' R hR) (norm_nonneg _))
    _ ≤ C₀ * (ε / (C₀ + 1)) := mul_le_mul_of_nonneg_left hd.le hC₀
    _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith

/-! ## 4. The model -/

variable (n k hδ) in
theorem psi₂_cutM (u : P n k hδ) : psi₂ n k hδ (cutM n k hδ hχ u) = psi₂ n k hδ u ∧ cutM n k hδ hχ (psi₂ n k hδ u) = psi₂ n k hδ u := by
  have h : ∀ {χ : ℝ → ℝ} (_ : ∀ s, |s| ≤ 3 → χ s = 1) (s : ℝ), psi s * χ s = psi s := fun {χ} h1 s => by
    rcases le_or_gt |s| 3 with h | h
    · rw [h1 s h, mul_one]
    · rw [psi_zero s h, zero_mul]
  exact ⟨Prod.ext (cutN_cutN mult_psi hχ.mult₁ mult_psi (h hχ.one₁) u.1) (cutN_cutN mult_psi hχ.mult₂ mult_psi (h hχ.one₂) u.2),
    Prod.ext (cutN_cutN hχ.mult₁ mult_psi mult_psi (fun s => by rw [mul_comm]; exact h hχ.one₁ s) u.1) (cutN_cutN hχ.mult₂ mult_psi mult_psi (fun s => by rw [mul_comm]; exact h hχ.one₂ s) u.2)⟩

section Model

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {b : OrthonormalBasis (Fin n) ℝ V} {J : ComplexStr V}
variable {S : C(S¹, V →L[ℝ] V)} (hs : IsLoopSmooth S) [FiniteDimensional ℝ (kerLoops J S)] {ρ θ : ℝ → ℝ} (h : NeckMatrix ρ θ) {μ : (ℝ → ℝ) → ℝ}
variable (hδ0 : 0 < δ) (h0 : ∀ ν ∈ specSet (asymOp J S), |ν| ≤ δ → ν = 0) (hS : IsSymm S)

/-- The operator in the neck sees only the part where the cut-off functions are `1`. -/
theorem nN_cutM {lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S} (hl : IsAverage (b := b) hs lam μ) (y : P n (k + 1) hδ) : nN h b hs lam (cutM n (k + 1) hδ hχ y) = nN h b hs lam y := by
  rw [← nN_psi hs h hl, (psi₂_cutM n (k + 1) hδ hχ y).1, nN_psi hs h hl]

theorem cutM_nN (lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S) (y : P n (k + 1) hδ) : cutM n k hδ hχ (nN h b hs lam y) = nN h b hs lam y := by
  conv_lhs => rw [← psi_nN hs h lam y]
  rw [(psi₂_cutM n k hδ hχ _).2, psi_nN]

/-- The inverse of the model, from the ends beyond the middle to the ends before the neck. -/
theorem exists_decay_cut : ∃ C : ℝ, ∀ R, 4 ≤ R →
    ‖(eta₂ n (k + 1) hδ ∘L ContinuousLinearMap.fst ℝ (P n (k + 1) hδ) (kerLoops J S × kerLoops J S) ∘L isoInv (isIso_cModel₀ (J := J) (b := b) (k := k) (hδ := hδ) hs hδ0 h0 hS)) ∘L cutE n k hδ hχ R‖ ≤ C * Real.exp (-(δ * R)) ∧
    ‖(ContinuousLinearMap.snd ℝ (P n (k + 1) hδ) (kerLoops J S × kerLoops J S) ∘L isoInv (isIso_cModel₀ (J := J) (b := b) (k := k) (hδ := hδ) hs hδ0 h0 hS)) ∘L cutE n k hδ hχ R‖ ≤ C * Real.exp (-(δ * R)) := by
  set Q := isoInv (isIso_cModel₀ (J := J) (b := b) (k := k) (hδ := hδ) hs hδ0 h0 hS) with hQ
  obtain ⟨C₁, hC₁, hC₁'⟩ := norm_cut₂_B_symm_le n (k + 1) hδ (mult_cutM isCutoff_stdCutoff (-2)) (mult_cutP isCutoff_stdCutoff (-2)) (fun s hs => isCutoff_stdCutoff.zero_of_ge (by linarith)) fun s hs => isCutoff_stdCutoff.zero_of_ge (by linarith)
  obtain ⟨D, hD, hD'⟩ := norm_cutM_B_le n k hδ hχ
  set K : kerLoops J S × kerLoops J S →L[ℝ] P n (k + 1) hδ := (cutC b J (k + 1) hδ hs test_K1).prodMap (cutC b J (k + 1) hδ hs test_K2) with hK
  have a1 : 0 ≤ C₁ + ‖K‖ := add_nonneg hC₁ (norm_nonneg _)
  refine ⟨(C₁ + ‖K‖ + 1) * (‖Q‖ * D), fun R hR => ?_⟩
  have hR0 : 0 ≤ R := by linarith
  have hE := Real.exp_pos (-(δ * R))
  have hQy : ∀ f : P n k hδ, ‖Q (cutM n k hδ hχ (B n k hδ R f))‖ ≤ ‖Q‖ * D * Real.exp (-(δ * R)) * ‖f‖ := fun f => by
    have hy : ‖cutM n k hδ hχ (B n k hδ R f)‖ ≤ D * Real.exp (-(δ * R)) * ‖f‖ := (ContinuousLinearMap.le_opNorm (cutM n k hδ hχ ∘L (B n k hδ R : P n k hδ →L[ℝ] P n k hδ)) f).trans (mul_le_mul_of_nonneg_right (hD' R hR0) (norm_nonneg _))
    refine ((Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))).trans_eq (by ring)
  have e : ∀ f : P n k hδ, Q (cutE n k hδ hχ R f) = (sigE b J (k + 1) hδ hs R).symm (Q (cutM n k hδ hχ (B n k hδ R f))) := fun f => isoInv_B hs hδ0 h0 hS R (cutM n k hδ hχ (B n k hδ R f))
  constructor
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
    set q := Q (cutM n k hδ hχ (B n k hδ R f)) with hq
    have e1 : ((eta₂ n (k + 1) hδ ∘L ContinuousLinearMap.fst ℝ (P n (k + 1) hδ) (kerLoops J S × kerLoops J S) ∘L Q) ∘L cutE n k hδ hχ R) f = eta₂ n (k + 1) hδ ((B n (k + 1) hδ R).symm q.1) - K q.2 := by
      change eta₂ n (k + 1) hδ (Q (cutE n k hδ hχ R f)).1 = _
      rw [e, sigE_symm_apply]
      change eta₂ n (k + 1) hδ ((B n (k + 1) hδ R).symm (q.1 - sT b J (k + 1) hδ hs R q.2)) = _
      rw [map_sub, map_sub, eta_sT hs hR]; rfl
    have h1 : Real.exp (-(δ * R)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have n1 : ‖eta₂ n (k + 1) hδ ((B n (k + 1) hδ R).symm q.1)‖ ≤ C₁ * ‖q‖ :=
      (ContinuousLinearMap.le_opNorm (eta₂ n (k + 1) hδ ∘L ((B n (k + 1) hδ R).symm : P n (k + 1) hδ →L[ℝ] P n (k + 1) hδ)) q.1).trans (mul_le_mul ((hC₁' R hR0).trans (mul_le_of_le_one_right hC₁ h1)) (norm_fst_le _) (norm_nonneg _) hC₁)
    have n2 : ‖K q.2‖ ≤ ‖K‖ * ‖q‖ := (K.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_snd_le _) (norm_nonneg _))
    rw [e1]
    calc _ ≤ (C₁ + ‖K‖) * ‖q‖ := (norm_sub_le _ _).trans ((add_le_add n1 n2).trans_eq (add_mul _ _ _).symm)
      _ ≤ (C₁ + ‖K‖ + 1) * ‖q‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ (C₁ + ‖K‖ + 1) * (‖Q‖ * D * Real.exp (-(δ * R)) * ‖f‖) := mul_le_mul_of_nonneg_left (hQy f) (by linarith)
      _ = _ := by ring
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
    have e1 : ((ContinuousLinearMap.snd ℝ (P n (k + 1) hδ) (kerLoops J S × kerLoops J S) ∘L Q) ∘L cutE n k hδ hχ R) f = (Q (cutM n k hδ hχ (B n k hδ R f))).2 := by
      change (Q (cutE n k hδ hχ R f)).2 = _
      rw [e, sigE_symm_apply]
    rw [e1]
    calc _ ≤ 1 * ‖Q (cutM n k hδ hχ (B n k hδ R f))‖ := (norm_snd_le _).trans_eq (one_mul _).symm
      _ ≤ (C₁ + ‖K‖ + 1) * ‖Q (cutM n k hδ hχ (B n k hδ R f))‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ (C₁ + ‖K‖ + 1) * (‖Q‖ * D * Real.exp (-(δ * R)) * ‖f‖) := mul_le_mul_of_nonneg_left (hQy f) (by linarith)
      _ = _ := by ring

include hδ0 h0 in
/-- **The cylinder with the constants `a`, `b ∈ ker A` is a model for a neck, with cut-off functions for the ends beyond the middle.** -/
theorem isNeckModel_cut {lam : (Fin n → H (k + 1) hδ) →L[ℝ] kerLoops J S} (hl : IsAverage (b := b) hs lam μ) :
    IsNeckModel (modL (J := J) b k hδ hS hs) (fun R => loc R (nN h b hs lam)) (cutE n (k + 1) hδ hχ) (cutE n k hδ hχ) (eta₂ n (k + 1) hδ) where
  isCompact := isCompact_locN hs h lam
  iso := (isNeckModel_const hs h hδ0 h0 hS hl).iso
  right := fun R y => by
    refine (DFunLike.congr_fun (loc_comp R (cutM n (k + 1) hδ hχ) (nN h b hs lam)) y).trans ?_
    exact congrArg (B n k hδ R).symm (nN_cutM hχ hs h hl (B n (k + 1) hδ R y))
  left := fun R y => by
    refine (DFunLike.congr_fun (loc_comp R (nN h b hs lam) (cutM n k hδ hχ)) y).trans ?_
    exact congrArg (B n k hδ R).symm (cutM_nN hχ hs h lam (B n (k + 1) hδ R y))
  bound := by
    obtain ⟨M₁, h₁⟩ := exists_bound₁ hs h hl
    obtain ⟨C₂, hC₂, hC₂'⟩ := norm_cutE_le n (k + 1) hδ hχ
    obtain ⟨C, hC, hC'⟩ := norm_cutE_le n k hδ hχ
    obtain ⟨D, hD, hD'⟩ := norm_loc_cut_le n k hδ hχ k
    set Q₁ := isoInv (isIso_cModel₁ (J := J) (b := b) (k := k) (hδ := hδ) hs h hδ0 h0 hS hl) with hQ₁
    obtain ⟨c1, c2, c3, c4⟩ := le_four (abs_nonneg M₁) hC₂ hC (mul_nonneg hD (norm_nonneg (nE h b hs lam ∘L Q₁)))
    refine ⟨|M₁| + C₂ + C + D * ‖nE h b hs lam ∘L Q₁‖, (abs_nonneg M₁).trans c1, fun R hR => ?_⟩
    have hR0 : 0 ≤ R := by linarith
    refine ⟨((h₁ R hR0).trans (le_abs_self _)).trans c1, (hC₂' R hR0).trans c2, (hC' R hR0).trans c3, fun G hG => ?_⟩
    have u := unitTr_cModelR (b := b) (k := k) (hδ := hδ) hs h hδ0 h0 hS hl hR
    have g : (noStab (CSp hδ n J S (k + 1)) (P n k hδ)).Good (cModelR (J := J) (b := b) hs h hδ0 h0 hS lam R) := noStab_good u.choose_spec.choose
    have e : Stab.G g = G := noStab_G g hG
    have e2 : (loc R (nN h b hs lam) ∘L ContinuousLinearMap.fst ℝ (P n (k + 1) hδ) (kerLoops J S × kerLoops J S) ∘L G) ∘L cutE n k hδ hχ R = loc R ((nE h b hs lam ∘L Q₁) ∘L cutM n k hδ hχ) := ContinuousLinearMap.ext fun f => by
      rw [← e]
      refine (congrArg (kapR b hs h lam R) (G_cModelR hs h hδ0 h0 hS hl hR g _)).trans ?_
      rw [kapR_eq hs h hl hR, ContinuousLinearEquiv.apply_symm_apply]
      exact congrArg (fun z => (B n k hδ R).symm (nN h b hs lam (extL b hs (Q₁ z)))) ((B n k hδ R).apply_symm_apply (cutM n k hδ hχ (B n k hδ R f)))
    rw [e2]
    exact (hD' _ R hR0).trans c4
  tendsto := tendsto_cutE hχ
  decay := fun Q hQ => by
    have e : Q = isoInv (isIso_cModel₀ (J := J) (b := b) (k := k) (hδ := hδ) hs hδ0 h0 hS) := ContinuousLinearMap.ext fun f => by
      obtain ⟨x, rfl⟩ := (isIso_cModel₀ (J := J) (b := b) (k := k) (hδ := hδ) hs hδ0 h0 hS).2 f
      rw [isoInv_left]; exact hQ x
    obtain ⟨C, hC⟩ := exists_decay_cut (b := b) (k := k) (hδ := hδ) hχ hs hδ0 h0 hS
    have hexp : Tendsto (fun R : ℝ => Real.exp (-(δ * R))) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ0)
    have hlim := hexp.const_mul C
    rw [mul_zero] at hlim
    rw [e]
    exact ⟨squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (by filter_upwards [eventually_ge_atTop (4 : ℝ)] with R hR using (hC R hR).1) hlim,
      squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (by filter_upwards [eventually_ge_atTop (4 : ℝ)] with R hR using (hC R hR).2) hlim⟩

end Model

end SFT.Orientation
