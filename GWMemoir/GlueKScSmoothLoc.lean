import GWMemoir.GlueKScSmoothZero
import GWMemoir.GlueFilledOps

/-!
# Localized middle operators: the decay and the uniform bound

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) (p. 116) and the
estimates of §4.3 (pp. 107–108).

A middle operator `P` is **localized** (`MidK.Loc`) if `‖P u‖_{ω'} ≤ C (W'/W) ‖u‖_ω` for all weights
with `ω' ≤ W'` and `W ≤ ω` on `|s| ≤ 4`.  Then `S(c) = τ_{α c} ∘ P ∘ τ_{γ c}` with
`|(α c)₁| = |(γ c)₁| = R/2` lives where `|s| ≈ R/2` (`guSum_stK_le`), which gives the decay
`StK.Dec` (weights `δ_{m+1} → δ_m`) and the uniform bound `StK.Unif` (weight `δ_m`).

Two kinds of localized operators occur in `K_a`:
* `mulMidK χ`: multiplication by `χ(s)`, `χ = 0` for `|s| ≥ 3` (`loc_mulMidK`);
* `rkMidK k χ`: the rank-one map `u ↦ (∫ u k) · χ`, with `k` and `χ` carried by `|s| ≤ 2`
  (`loc_rkMidK`); with the kernels of the circle average this is `u ↦ [u]_0 · χ`.
-/

open Set Filter Topology Polyfold Polyfold.CylinderSobolev Asymptotics MeasureTheory
open scoped ContDiff ENNReal

set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck

/-! ## 1. Localized middle operators -/

/-- **`P` is localized in `|s| ≤ 4`.** -/
def MidK.Loc (M : MidK) : Prop :=
  ∀ n, ∃ C, 0 ≤ C ∧ ∀ {d : ℝ} (hd : 0 ≤ d) (wo wq : ℝ → ℝ), Measurable wo → (∀ s, 0 ≤ wq s) →
    ∀ W W' : ℝ, 0 < W → (∀ s, |s| ≤ 4 → wq s ≤ W') → (∀ s, |s| ≤ 4 → W ≤ wo s) →
    ∀ u : H n hd, guSum wq (M.P n hd u) ≤ ENNReal.ofReal (C * (W' / W)) * guSum wo u

section Est

variable {M : MidK}

/-- **The weighted estimate of a term**: `S(c)` maps the weight `e^{d'|s|}` to `e^{d|s|}` with the
factor `C e^{d(|(α c)₁| + 4)} / e^{d'(|(γ c)₁| - 4)}`. -/
theorem guSum_stK_le (hM : M.Loc) (n : ℕ) : ∃ C, 0 ≤ C ∧ ∀ {d d' : ℝ} (hd : 0 ≤ d) (hd' : 0 ≤ d')
    (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) (c : ℝ × ℝ) (u : H n hd),
    guSum (guE d) (stK M α γ n hd c u) ≤ ENNReal.ofReal (C * (Real.exp (d * (|(α c).1| + 4)) /
      Real.exp (d' * (|(γ c).1| - 4)))) * guSum (guE d') u := by
  obtain ⟨C, hC, hL⟩ := hM n
  refine ⟨C, hC, fun {d d'} hd hd' α γ c u => ?_⟩
  set a₁ := (α c).1
  set g₁ := (γ c).1
  set wo₁ : ℝ → ℝ := fun s => guE d (s + a₁)
  set wo₂ : ℝ → ℝ := fun s => guE d' (s - g₁)
  have hm₁ : Measurable wo₁ := (measurable_guE d).comp (measurable_id.add_const _)
  have hm₂ : Measurable wo₂ := (measurable_guE d').comp (measurable_id.sub_const _)
  have h1 : guSum (guE d) (stK M α γ n hd c u) ≤ guSum wo₁ (M.P n hd (shH g₁ (γ c).2 u)) := by
    refine guSum_shH hm₁ (fun s => ?_) (α c).2 _
    simp only [wo₁]; rw [show s - (α c).1 + a₁ = s from sub_add_cancel _ _]
  have h3 : guSum wo₂ (shH g₁ (γ c).2 u) ≤ guSum (guE d') u :=
    guSum_shH (measurable_guE d') (fun s => le_refl _) (γ c).2 u
  have hW' : ∀ s, |s| ≤ 4 → wo₁ s ≤ Real.exp (d * (|a₁| + 4)) := fun s hs => by
    simp only [wo₁, guE]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hd)
    linarith [abs_add_le s a₁]
  have hW : ∀ s, |s| ≤ 4 → Real.exp (d' * (|g₁| - 4)) ≤ wo₂ s := fun s hs => by
    simp only [wo₂, guE]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hd')
    have := abs_sub_abs_le_abs_sub g₁ s
    rw [abs_sub_comm g₁ s] at this
    linarith
  have h2 := hL hd wo₂ wo₁ hm₂ (fun s => (guE_pos _ _).le) _ _ (Real.exp_pos _) hW' hW
    (shH g₁ (γ c).2 u)
  exact h1.trans (h2.trans (by gcongr))

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The shifts of the four kinds of terms have length `R/2`. -/
def HalfShift (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) : Prop :=
  ∀ c : ℝ × ℝ, 0 ≤ c.1 → |(α c).1| = c.1 / 2 ∧ |(γ c).1| = c.1 / 2

/-- **The decay** from a localized middle operator. -/
theorem dec_of_loc (hM : M.Loc) {α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hαγ : HalfShift α γ) :
    StK.Dec δ h0 hmono ⟨M, α, γ⟩ := by
  intro m k
  obtain ⟨C, hC, hb⟩ := guSum_stK_le hM k
  set A := Real.exp (3 * δ m + 3 * δ (m + 1))
  refine ⟨C * A * Fintype.card (CylinderSobolev.idx k), by positivity, fun c hc x x' hx => ?_⟩
  have hb' := hb (δ_nonneg δ h0 hmono m) (δ_nonneg δ h0 hmono (m + 1)) α γ c x
  obtain ⟨e1, e2⟩ := hαγ c (by linarith)
  rw [e1, e2] at hb'
  have e : C * (Real.exp (δ m * (c.1 / 2 + 4)) / Real.exp (δ (m + 1) * (c.1 / 2 - 4))) =
      C * A * decayB δ m c.1 := by
    rw [← Real.exp_sub, mul_assoc, decayB, ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  rw [e] at hb'
  have := norm_le_of_guSum (X := stK M α γ k (δ_nonneg δ h0 hmono m) c x) hx
    (by have := decayB_pos δ m c.1; positivity) hb'
  exact this.trans_eq (by ring)

/-- **The uniform bound** from a localized middle operator. -/
theorem unif_of_loc (hM : M.Loc) {α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hαγ : HalfShift α γ) :
    StK.Unif δ h0 hmono ⟨M, α, γ⟩ := by
  intro m k
  obtain ⟨C, hC, hb⟩ := guSum_stK_le hM k
  refine ⟨C * Real.exp (8 * δ m) * Fintype.card (CylinderSobolev.idx k), by positivity,
    fun c hc x => ?_⟩
  have hb' := hb (δ_nonneg δ h0 hmono m) (δ_nonneg δ h0 hmono m) α γ c x
  obtain ⟨e1, e2⟩ := hαγ c (by linarith)
  rw [e1, e2] at hb'
  have e : C * (Real.exp (δ m * (c.1 / 2 + 4)) / Real.exp (δ m * (c.1 / 2 - 4))) =
      C * Real.exp (8 * δ m) := by
    rw [← Real.exp_sub]; congr 2; ring
  rw [e] at hb'
  exact norm_le_of_guSum (X := stK M α γ k (δ_nonneg δ h0 hmono m) c x) rfl (by positivity) hb'

end Est

/-! ## 2. The four kinds of shifts -/

lemma halfShift_AB : HalfShift lA lB := fun c hc => by
  rw [lA_apply, lB_apply]; simp only [abs_neg, abs_div, abs_two, abs_of_nonneg hc]; simp
lemma halfShift_AC : HalfShift lA lC := fun c hc => by
  rw [lA_apply, lC_apply]; simp only [abs_div, abs_two, abs_of_nonneg hc]; simp
lemma halfShift_DB : HalfShift lD lB := fun c hc => by
  rw [lD_apply, lB_apply]; simp only [abs_neg, abs_div, abs_two, abs_of_nonneg hc]; simp
lemma halfShift_DC : HalfShift lD lC := fun c hc => by
  rw [lD_apply, lC_apply]; simp only [abs_neg, abs_div, abs_two, abs_of_nonneg hc]; simp

section Per

variable (M : MidK)

lemma per_AB : StK.Per ⟨M, lA, lB⟩ := by
  intro c j n d hd x
  simp only [stK, ContinuousLinearMap.comp_apply, lA_apply, lB_apply]

lemma per_AC : StK.Per ⟨M, lA, lC⟩ := by
  intro c j n d hd x
  simp only [stK, ContinuousLinearMap.comp_apply, lA_apply, lC_apply, shH_int]

lemma per_DB : StK.Per ⟨M, lD, lB⟩ := by
  intro c j n d hd x
  simp only [stK, ContinuousLinearMap.comp_apply, lD_apply, lB_apply, neg_add,
    ← Int.cast_neg, shH_int]

lemma per_DC : StK.Per ⟨M, lD, lC⟩ := by
  intro c j n d hd x
  simp only [stK, ContinuousLinearMap.comp_apply, lD_apply, lC_apply, neg_add,
    ← Int.cast_neg, shH_int]

end Per

/-! ## 3. Multiplications -/

section Mul

/-- Multiplication by `χ(s)` as a middle operator. -/
def mulMidK (χ : ℝ → ℝ) (hχ : ∀ n, Mult n χ) : MidK where
  P n _ hd := mulHL (hδ := hd) χ (hχ n)
  hval u u' h := val_mulHL_eq χ (hχ _) (hχ _) u u' h

lemma mulMidK_P (χ : ℝ → ℝ) (hχ : ∀ n, Mult n χ) (n : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    (mulMidK χ hχ).P n hd = mulHL (hδ := hd) χ (hχ n) := rfl

/-- **Multiplications by functions carried by `|s| < 3` are localized.** -/
theorem loc_mulMidK {χ : ℝ → ℝ} (hχ : ∀ n, Mult n χ) (hz : ∀ s, 3 ≤ |s| → χ s = 0) :
    (mulMidK χ hχ).Loc := by
  intro n
  obtain ⟨C₀, hC₀⟩ := (hχ n).bdd
  set C₁ := max C₀ 0
  refine ⟨Fintype.card (CylinderSobolev.idx n) * (2 ^ n * C₁), by positivity,
    fun {d} hd wo wq hwo hwq W W' hW hW' hWwo u => ?_⟩
  have hW'0 : 0 ≤ W' := (hwq 0).trans (hW' 0 (by norm_num))
  have hM : 0 ≤ C₁ * (W' / W) := by positivity
  have h := guSum_mulHL (ω' := wq) hwo (hχ n) hM (fun i hi s => ?_) u
  · refine h.trans_eq ?_
    congr 2
    unfold multK; ring
  · by_cases hs : |s| ≤ 4
    · have h1 : |iteratedDeriv i χ s| ≤ C₁ := (hC₀ i hi s).trans (le_max_left _ _)
      have h2 := hW' s hs
      have h3 := hWwo s hs
      rw [abs_mul, abs_of_nonneg (hwq s)]
      calc wq s * |iteratedDeriv i χ s| ≤ W' * C₁ :=
            mul_le_mul h2 h1 (abs_nonneg _) hW'0
        _ = C₁ * (W' / W) * W := by field_simp
        _ ≤ C₁ * (W' / W) * |wo s| :=
            mul_le_mul_of_nonneg_left (h3.trans (le_abs_self _)) hM
    · rw [win_deriv_zero hz i (by linarith : (3 : ℝ) < |s|), mul_zero, abs_zero]
      positivity

end Mul

/-! ## 4. Rank-one maps -/

section Rank

/-- `‖c • u‖_wo = |c| ‖u‖_wo`. -/
lemma guSum_smul {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (wo : ℝ → ℝ) (c : ℝ) (u : H k hd) :
    guSum wo (c • u) = ENNReal.ofReal |c| * guSum wo u := by
  unfold guSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold guDv
  have e : (fun x : ℝ × ℝ => wo x.1 * dv (H.toSub (c • u)) p x) =ᵐ[cyl]
      c • fun x : ℝ × ℝ => wo x.1 * dv (H.toSub u) p x := by
    filter_upwards [dv_smul c (H.toSub u) p] with x hx
    change wo x.1 * dv (c • H.toSub u) p x = c • (wo x.1 * dv (H.toSub u) p x)
    rw [hx, smul_eq_mul]; ring
  rw [eLpNorm_congr_ae e, eLpNorm_const_smul, Real.enorm_eq_ofReal_abs]

/-- `‖u‖_{L²} ≤ ‖u‖_1`. -/
lemma ofReal_norm_val_le {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (u : H k hd) :
    ENNReal.ofReal ‖valCLM k hd u‖ ≤ guSum (fun _ => 1) u := by
  have e1 : ENNReal.ofReal ‖valCLM k hd u‖ = eLpNorm (valCLM k hd u : ℝ × ℝ → ℝ) 2 cyl := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  have e2 : eLpNorm (valCLM k hd u : ℝ × ℝ → ℝ) 2 cyl = guDv (fun _ => 1) u (idx0 k) := by
    unfold guDv
    refine eLpNorm_congr_ae ?_
    filter_upwards [dv_idx0 (H.toSub u)] with x hx
    rw [one_mul, hx]; rfl
  rw [e1, e2]
  exact Finset.single_le_sum (f := fun p => guDv (fun _ => 1) u p) (fun _ _ => bot_le)
    (Finset.mem_univ _)

lemma guSum_one_lt_top {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (u : H k hd) : guSum (fun _ => 1) u < ⊤ := by
  have e : (fun _ : ℝ => (1 : ℝ)) = guE 0 := funext fun s => by simp [guE]
  have : guSum (fun _ => 1) u ≤ guSum (guE d) u := by
    unfold guSum
    refine Finset.sum_le_sum fun p _ => ?_
    unfold guDv
    refine eLpNorm_mono fun x => ?_
    simp only [one_mul, Real.norm_eq_abs, abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) (by
      rw [abs_of_pos (guE_pos _ _)]; exact Real.one_le_exp (by positivity))
  refine this.trans_lt ((guSum_guE_le u).trans_lt ?_)
  exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top

/-- The rank-one map `u ↦ (∫ u k) · χ` as a middle operator. -/
def rkMidK (k : ℝ × ℝ → ℝ) (hk : MemLp k 2 cyl) {χ : ℝ × ℝ → ℝ} (hχ : IsTest χ) : MidK where
  P n _ hd := ((pairing k hk).comp (valCLM n hd)).smulRight (toH n hd hχ)
  hval u u' h := by
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, map_smul, h]
    rfl

lemma rkMidK_P (k : ℝ × ℝ → ℝ) (hk : MemLp k 2 cyl) {χ : ℝ × ℝ → ℝ} (hχ : IsTest χ) (n : ℕ)
    {d : ℝ} (hd : 0 ≤ d) (u : H n hd) :
    (rkMidK k hk hχ).P n hd u = pairing k hk (valCLM n hd u) • toH n hd hχ := rfl

/-- The cut-off `ψ = 1` on `[-2, 2]`, `0` for `|s| ≥ 4`. -/
def winK : ℝ → ℝ := (exists_win (ρ := 2) (by norm_num)).choose

lemma contDiff_winK : ContDiff ℝ ∞ winK := (exists_win (ρ := 2) (by norm_num)).choose_spec.1

lemma winK_zero {s : ℝ} (hs : 4 ≤ |s|) : winK s = 0 :=
  (exists_win (ρ := 2) (by norm_num)).choose_spec.2.1 s (by norm_num; linarith)

lemma winK_one {s : ℝ} (hs : |s| ≤ 2) : winK s = 1 :=
  (exists_win (ρ := 2) (by norm_num)).choose_spec.2.2 s (abs_le.1 hs)

lemma hasCompactSupport_winK : HasCompactSupport winK :=
  HasCompactSupport.intro (isCompact_Icc (a := -4) (b := 4)) fun s hs => winK_zero (by
    simp only [mem_Icc, not_and_or, not_le] at hs
    rcases hs with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith)

lemma mult_winK (n : ℕ) : Mult n winK := mult_of_hasCompactSupport contDiff_winK hasCompactSupport_winK n

/-- `guSum` of `ψ u` against a weight bounded below on `|s| ≤ 4`. -/
lemma guSum_winK_le {n : ℕ} {d : ℝ} {hd : 0 ≤ d} {wo wq : ℝ → ℝ} (hwo : Measurable wo)
    (hwq : ∀ s, 0 ≤ wq s) {W W' : ℝ} (hW : 0 < W) (hW' : ∀ s, |s| ≤ 4 → wq s ≤ W')
    (hWwo : ∀ s, |s| ≤ 4 → W ≤ wo s) (u : H n hd) :
    guSum wq (mulHL winK (mult_winK n) u) ≤
      ENNReal.ofReal (Fintype.card (CylinderSobolev.idx n) * (2 ^ n * (max (mult_winK n).bdd.choose 0 * (W' / W))))
        * guSum wo u := by
  set C₁ := max (mult_winK n).bdd.choose 0
  have hC₀ := (mult_winK n).bdd.choose_spec
  have hW'0 : 0 ≤ W' := (hwq 0).trans (hW' 0 (by norm_num))
  have hM : 0 ≤ C₁ * (W' / W) := by positivity
  have h := guSum_mulHL (ω' := wq) hwo (mult_winK n) hM (fun i hi s => ?_) u
  · exact h.trans_eq (by unfold multK; rfl)
  · by_cases hs : |s| ≤ 4
    · have h1 : |iteratedDeriv i winK s| ≤ C₁ := (hC₀ i hi s).trans (le_max_left _ _)
      have h2 := hW' s hs
      have h3 := hWwo s hs
      rw [abs_mul, abs_of_nonneg (hwq s)]
      calc wq s * |iteratedDeriv i winK s| ≤ W' * C₁ :=
            mul_le_mul h2 h1 (abs_nonneg _) hW'0
        _ = C₁ * (W' / W) * W := by field_simp
        _ ≤ C₁ * (W' / W) * |wo s| :=
            mul_le_mul_of_nonneg_left (h3.trans (le_abs_self _)) hM
    · rw [win_deriv_zero (fun s hs => winK_zero hs) i (by linarith : (4 : ℝ) < |s|), mul_zero,
        abs_zero]
      positivity

/-- **Rank-one maps carried by `|s| ≤ 2` are localized.** -/
theorem loc_rkMidK {k : ℝ × ℝ → ℝ} (hk : MemLp k 2 cyl) (hks : ∀ x : ℝ × ℝ, 2 < |x.1| → k x = 0)
    {χ : ℝ × ℝ → ℝ} (hχ : IsTest χ) (hχs : ∀ x : ℝ × ℝ, 2 < |x.1| → χ x = 0) :
    (rkMidK k hk hχ).Loc := by
  intro n
  set C₁ := max (mult_winK n).bdd.choose 0
  set N : ℝ := Fintype.card (CylinderSobolev.idx n) * (2 ^ n * C₁)
  set G := (guSum (fun _ => 1) (toH n (le_refl (0 : ℝ)) hχ)).toReal
  refine ⟨‖hk.toLp k‖ * N * N * G, by positivity, fun {d} hd wo wq hwo hwq W W' hW hW' hWwo u => ?_⟩
  have hW'0 : 0 ≤ W' := (hwq 0).trans (hW' 0 (by norm_num))
  rw [rkMidK_P, guSum_smul]
  -- the vector part
  have hφ : toH n hd hχ = mulHL winK (mult_winK n) (toH n hd hχ) := by
    apply valCLM_injective
    apply Lp.ext
    filter_upwards [val_mulHL winK (mult_winK n) (toH n hd hχ),
      val_toH (m := n) (hδ := hd) hχ] with x h1 h2
    rw [h1, h2]
    by_cases hx : |x.1| ≤ 2
    · rw [winK_one hx, one_mul]
    · rw [hχs x (by linarith), mul_zero]
  have hv : guSum wq (toH n hd hχ) ≤ ENNReal.ofReal (N * W') * ENNReal.ofReal G := by
    rw [hφ]
    have h1 := guSum_winK_le (wo := fun _ => 1) measurable_const hwq one_pos hW'
      (fun s _ => le_refl _) (toH n hd hχ)
    rw [div_one] at h1
    have h2 : guSum (fun _ => 1) (toH n hd hχ) = ENNReal.ofReal G := by
      rw [ENNReal.ofReal_toReal (guSum_one_lt_top _).ne]
      exact guSum_congr_val _ _ _ rfl
    rw [h2] at h1
    refine h1.trans_eq ?_
    congr 2; ring
  -- the scalar part
  have hc : ENNReal.ofReal |pairing k hk (valCLM n hd u)| ≤
      ENNReal.ofReal ‖hk.toLp k‖ * (ENNReal.ofReal (N * (1 / W)) * guSum wo u) := by
    have e : pairing k hk (valCLM n hd u) =
        pairing k hk (valCLM n hd (mulHL winK (mult_winK n) u)) := by
      rw [pairing_apply, pairing_apply]
      refine integral_congr_ae ?_
      filter_upwards [val_mulHL winK (mult_winK n) u] with x h1
      rw [h1]
      by_cases hx : |x.1| ≤ 2
      · rw [winK_one hx, one_mul]
      · rw [hks x (by linarith), mul_zero, mul_zero]
    have h1 : |pairing k hk (valCLM n hd (mulHL winK (mult_winK n) u))| ≤
        ‖hk.toLp k‖ * ‖valCLM n hd (mulHL winK (mult_winK n) u)‖ := by
      rw [pairing, innerSL_apply_apply, ← Real.norm_eq_abs]
      exact norm_inner_le_norm _ _
    have h2 := ofReal_norm_val_le (mulHL winK (mult_winK n) u)
    have h3 := guSum_winK_le (wq := fun _ => 1) hwo (fun _ => zero_le_one) hW
      (fun s _ => le_refl _) hWwo u
    rw [e]
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [ENNReal.ofReal_mul (norm_nonneg _)]
    refine mul_le_mul_right (h2.trans (h3.trans_eq ?_)) _
    congr 2; ring
  calc ENNReal.ofReal |pairing k hk (valCLM n hd u)| * guSum wq (toH n hd hχ)
      ≤ (ENNReal.ofReal ‖hk.toLp k‖ * (ENNReal.ofReal (N * (1 / W)) * guSum wo u)) *
          (ENNReal.ofReal (N * W') * ENNReal.ofReal G) := mul_le_mul' hc hv
    _ = ENNReal.ofReal (‖hk.toLp k‖ * N * N * G * (W' / W)) * guSum wo u := by
        rw [show ‖hk.toLp k‖ * N * N * G * (W' / W) =
            ‖hk.toLp k‖ * (N * (1 / W)) * (N * W') * G by field_simp]
        have hA := norm_nonneg (hk.toLp k)
        have hB : 0 ≤ N * (1 / W) := by positivity
        have hC : 0 ≤ N * W' := by positivity
        rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hA hB) hC),
          ENNReal.ofReal_mul (mul_nonneg hA hB), ENNReal.ofReal_mul hA]
        ring

end Rank

end GWMemoir.Neck
