import GWMemoir.GlueKScSmoothLoc
import SFT.Orbit.FamilyTools

/-!
# Cut-offs which are not compactly supported: the terms on the full cylinder

Fish–Hofer, *Polyfold and SFT Notes II: Local-Local M-Polyfold Constructions*, the Fundamental
Lemma, (M4) and (M5) of §1.2, and the operator `β_{-2} · ⊕_a` of §2.

A cut-off of the sources is a smooth `f : ℝ → ℝ` which is constant outside a compact set and has
`f(+∞) = 0` (`IsStep f c N`: `f = c` on `(-∞, -N]` and `f = 0` on `[N, ∞)`).  The four
families of operators on `H^{ℓ,δ}(ℝ × S¹)`, `R = φ(|a|)`,

* `h ↦ (f(s - R/2) - c) h`, `h ↦ f(s - R/2) h(s - R, t - ϑ)`,
* `h ↦ (f(-s - R/2) - c) h`, `h ↦ f(-s - R/2) h(s + R, t + ϑ)`,

are of the form `τ_{α(R,ϑ)} ∘ χ ∘ τ_{γ(R,ϑ)}` with a fixed multiplier `χ`.  The multiplier is not
compactly supported, but on its support the weights compare: `|s| ≤ |s'| + C` and
`R/2 - C ≤ |s'|`, where `s` is the variable of the output and `s'` the one of the input
(`Reach`).  This gives the decay and the uniform bound of `GWMemoir.Neck.Term0K`
(`dec_of_reach`, `unif_of_reach`), so that the families `GWMemoir.Neck.fam0K` of these terms,
equal to `0` at `a = 0`, are in the class `IsScFam n` for every `n`.
-/

open Set Filter Topology Polyfold Polyfold.CylinderSobolev MeasureTheory
open GWMemoir GWMemoir.Neck
open scoped ContDiff

set_option linter.unusedSectionVars false

noncomputable section

namespace SFT

/-! ## 1. The cut-offs -/

/-- **A cut-off of the Fundamental Lemma**: smooth, `f = c` for `s ≤ -N`, and `f = 0` for `s ≥ N`.
For `c = 0` it has compact support. -/
structure IsStep (f : ℝ → ℝ) (c N : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  left : ∀ s ≤ -N, f s = c
  right : ∀ s, N ≤ s → f s = 0

namespace IsStep

variable {f g : ℝ → ℝ} {c c' N N' : ℝ}

/-- The cut-off `β` of the gluing. -/
lemma of_cutoff {β : ℝ → ℝ} (hβ : IsCutoff β) : IsStep β 1 1 :=
  ⟨hβ.smooth, fun s hs => hβ.one_of_le s hs, fun _ hs => hβ.zero_of_ge hs⟩

/-- An example: the standard cut-off. -/
lemma std : IsStep stdCutoff 1 1 := of_cutoff isCutoff_stdCutoff

/-- A smooth function with compact support. -/
lemma of_hasCompactSupport (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ N, IsStep f 0 N := by
  obtain ⟨N, hN⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have h : ∀ s, N + 1 ≤ |s| → f s = 0 := fun s hs => by
    by_contra h
    have := hN (subset_tsupport f h)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    linarith
  exact ⟨N + 1, hf, fun s hs => h s ((by linarith : N + 1 ≤ -s).trans (neg_le_abs s)),
    fun s hs => h s (hs.trans (le_abs_self s))⟩

/-- The number `N` can be made larger. -/
lemma mono (hf : IsStep f c N) (h : N ≤ N') : IsStep f c N' :=
  ⟨hf.smooth, fun s hs => hf.left s (by linarith), fun s hs => hf.right s (h.trans hs)⟩

/-- The translate `f(· - e)`. -/
lemma translate (hf : IsStep f c N) (e : ℝ) : IsStep (fun s => f (s - e)) c (N + |e|) :=
  ⟨hf.smooth.comp (contDiff_id.sub contDiff_const),
    fun s hs => hf.left _ (by linarith [neg_abs_le e]),
    fun s hs => hf.right _ (by linarith [le_abs_self e])⟩

lemma mul (hf : IsStep f c N) (hg : IsStep g c' N) : IsStep (fun s => f s * g s) (c * c') N :=
  ⟨hf.smooth.mul hg.smooth, fun s hs => by rw [hf.left s hs, hg.left s hs],
    fun s hs => by rw [hf.right s hs, zero_mul]⟩

lemma add (hf : IsStep f c N) (hg : IsStep g c' N) : IsStep (fun s => f s + g s) (c + c') N :=
  ⟨hf.smooth.add hg.smooth, fun s hs => by rw [hf.left s hs, hg.left s hs],
    fun s hs => by rw [hf.right s hs, hg.right s hs, add_zero]⟩

lemma const_mul (hf : IsStep f c N) (e : ℝ) : IsStep (fun s => e * f s) (e * c) N :=
  ⟨contDiff_const.mul hf.smooth, fun s hs => by rw [hf.left s hs],
    fun s hs => by rw [hf.right s hs, mul_zero]⟩

end IsStep

/-- A smooth function which is constant near `-∞` and near `+∞` is a multiplier of every order. -/
lemma mult_of_ends {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {c c' N : ℝ} (hl : ∀ s ≤ -N, f s = c)
    (hr : ∀ s, N ≤ s → f s = c') (m : ℕ) : Mult m f := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -N) (b := N)).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  refine mult_of_deriv hf (C := max C (max |c| |c'|)) (fun s => ?_)
    (hasCompactSupport_deriv_of_locConst (a := -N) (b := N) fun s hs => ?_) m
  · by_cases h1 : s ≤ -N
    · rw [hl s h1]; exact (le_max_left _ _).trans (le_max_right _ _)
    by_cases h2 : N ≤ s
    · rw [hr s h2]; exact (le_max_right _ _).trans (le_max_right _ _)
    · exact (hC s ⟨(not_le.1 h1).le, (not_le.1 h2).le⟩).trans (le_max_left _ _)
  · simp only [mem_Icc, not_and_or, not_le] at hs
    rcases hs with h | h
    · filter_upwards [Iio_mem_nhds h] with y hy
      rw [hl y (le_of_lt hy), hl s h.le]
    · filter_upwards [Ioi_mem_nhds h] with y hy
      rw [hr y (le_of_lt hy), hr s h.le]

section Mults

variable {f : ℝ → ℝ} {c N : ℝ}

lemma IsStep.mult (hf : IsStep f c N) (m : ℕ) : Mult m f := mult_of_ends hf.smooth hf.left hf.right m

lemma IsStep.mult_shift (hf : IsStep f c N) (e : ℝ) (m : ℕ) : Mult m fun s => f (s - e) :=
  (hf.translate e).mult m

lemma IsStep.mult_refl (hf : IsStep f c N) (e : ℝ) (m : ℕ) : Mult m fun s => f (-s - e) :=
  mult_of_ends (c := 0) (c' := c) (N := N + |e|)
    (hf.smooth.comp ((contDiff_neg).sub contDiff_const))
    (fun s hs => hf.right _ (by linarith [le_abs_self e]))
    (fun s hs => hf.left _ (by linarith [neg_abs_le e])) m

lemma IsStep.mult_neg (hf : IsStep f c N) (m : ℕ) : Mult m fun s => f (-s) := by
  simpa using hf.mult_refl 0 m

lemma IsStep.mult_sub (hf : IsStep f c N) (m : ℕ) : Mult m fun s => f s - c :=
  mult_of_ends (c := 0) (c' := -c) (N := N) (hf.smooth.sub contDiff_const)
    (fun s hs => by rw [hf.left s hs, sub_self]) (fun s hs => by rw [hf.right s hs, zero_sub]) m

lemma IsStep.mult_sub_neg (hf : IsStep f c N) (m : ℕ) : Mult m fun s => f (-s) - c :=
  mult_of_ends (c := -c) (c' := 0) (N := N) ((hf.smooth.comp contDiff_neg).sub contDiff_const)
    (fun s hs => by simp only [Function.comp, hf.right (-s) (by linarith), zero_sub])
    (fun s hs => by simp only [Function.comp, hf.left (-s) (by linarith), sub_self]) m

end Mults

/-! ## 2. The weights on the support of the multiplier -/

/-- **The weights compare on the support of `χ`**: with `s` the variable of `χ`, `s + (α c)₁` the
variable of the output and `s - (γ c)₁` the one of the input, `c = (R, ϑ)`. -/
def Reach (χ : ℝ → ℝ) (α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ) : Prop :=
  ∃ C, 0 ≤ C ∧ ∀ c : ℝ × ℝ, 2 ≤ c.1 → ∀ s, ¬ χ =ᶠ[𝓝 s] 0 →
    |s + (α c).1| ≤ |s - (γ c).1| + C ∧ c.1 / 2 - C ≤ |s - (γ c).1|

section Weights

variable {χ : ℝ → ℝ} (hχ : ∀ n, Mult n χ) {α γ : ℝ × ℝ →L[ℝ] ℝ × ℝ}

/-- The weighted bound of `τ_α ∘ χ ∘ τ_γ` from a comparison of the weights on the support of `χ`. -/
theorem guSum_stK_mul_le (n : ℕ) : ∃ C, 0 ≤ C ∧ ∀ {d d' : ℝ} (hd : 0 ≤ d) (_ : 0 ≤ d')
    (c : ℝ × ℝ) (B : ℝ), 0 ≤ B →
    (∀ s, ¬ χ =ᶠ[𝓝 s] 0 → guE d (s + (α c).1) ≤ B * guE d' (s - (γ c).1)) → ∀ u : H n hd,
    guSum (guE d) (stK (mulMidK χ hχ) α γ n hd c u) ≤
      ENNReal.ofReal (C * B) * guSum (guE d') u := by
  obtain ⟨C₀, hC₀⟩ := (hχ n).bdd
  set C₁ := max C₀ 0
  refine ⟨Fintype.card (CylinderSobolev.idx n) * (2 ^ n * C₁), by positivity,
    fun {d d'} hd hd' c B hB hw u => ?_⟩
  set a₁ := (α c).1
  set g₁ := (γ c).1
  set wo₁ : ℝ → ℝ := fun s => guE d (s + a₁)
  set wo₂ : ℝ → ℝ := fun s => guE d' (s - g₁)
  have hm₁ : Measurable wo₁ := (measurable_guE d).comp (measurable_id.add_const _)
  have hm₂ : Measurable wo₂ := (measurable_guE d').comp (measurable_id.sub_const _)
  have h1 : guSum (guE d) (stK (mulMidK χ hχ) α γ n hd c u) ≤
      guSum wo₁ (mulHL χ (hχ n) (shH g₁ (γ c).2 u)) := by
    refine guSum_shH hm₁ (fun s => ?_) (α c).2 _
    simp only [wo₁]; rw [show s - (α c).1 + a₁ = s from sub_add_cancel _ _]
  have h3 : guSum wo₂ (shH g₁ (γ c).2 u) ≤ guSum (guE d') u :=
    guSum_shH (measurable_guE d') (fun s => le_refl _) (γ c).2 u
  have h2 := guSum_mulHL (ω' := wo₁) hm₂ (hχ n) (mul_nonneg (le_max_right C₀ 0 : 0 ≤ C₁) hB)
    (fun i hi s => ?_) (shH g₁ (γ c).2 u)
  · refine h1.trans (h2.trans ?_)
    have e : multK n (C₁ * B) = Fintype.card (CylinderSobolev.idx n) * (2 ^ n * C₁) * B := by
      unfold multK; ring
    rw [e]; gcongr
  · by_cases hs : χ =ᶠ[𝓝 s] 0
    · have : iteratedDeriv i χ s = 0 := by
        rw [hs.iteratedDeriv_eq]
        change iteratedDeriv i (fun _ => (0 : ℝ)) s = 0
        simp
      rw [this, mul_zero, abs_zero]
      exact mul_nonneg (mul_nonneg (le_max_right _ _) hB) (abs_nonneg _)
    · have h4 := hw s hs
      have h5 : |iteratedDeriv i χ s| ≤ C₁ := (hC₀ i hi s).trans (le_max_left _ _)
      rw [abs_mul, abs_of_pos (guE_pos _ _ : 0 < wo₁ s), abs_of_pos (guE_pos _ _ : 0 < wo₂ s)]
      calc wo₁ s * |iteratedDeriv i χ s| ≤ (B * wo₂ s) * C₁ :=
            mul_le_mul h4 h5 (abs_nonneg _) (mul_nonneg hB (guE_pos _ _).le)
        _ = C₁ * B * wo₂ s := by ring

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The decay** from the weight `δ_{m+1}` to `δ_m`. -/
theorem dec_of_reach (hR : Reach χ α γ) : StK.Dec δ h0 hmono ⟨mulMidK χ hχ, α, γ⟩ := by
  intro m k
  obtain ⟨C, hC, hR⟩ := hR
  obtain ⟨K, hK, hb⟩ := guSum_stK_mul_le hχ (α := α) (γ := γ) k
  have hdm := δ_nonneg δ h0 hmono m
  have hΔ : 0 ≤ δ (m + 1) - δ m := sub_nonneg.2 (hmono (Nat.lt_succ_self m)).le
  set A := Real.exp (δ (m + 1) * C)
  refine ⟨K * A * Fintype.card (CylinderSobolev.idx k), by positivity, fun c hc x x' hx => ?_⟩
  have hdB := decayB_pos δ m c.1
  have hb' := hb hdm (δ_nonneg δ h0 hmono (m + 1)) c (A * decayB δ m c.1) (by positivity)
    (fun s hs => ?_) x
  · rw [← mul_assoc] at hb'
    exact (norm_le_of_guSum (X := stK (mulMidK χ hχ) α γ k hdm c x) hx (by positivity)
      hb').trans_eq (by ring)
  · obtain ⟨h1, h2⟩ := hR c hc s hs
    simp only [guE, A, decayB]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have e1 := mul_le_mul_of_nonneg_left h1 hdm
    have e2 := mul_le_mul_of_nonneg_left h2 hΔ
    nlinarith

/-- **The uniform bound** on the weight `δ_m`. -/
theorem unif_of_reach (hR : Reach χ α γ) : StK.Unif δ h0 hmono ⟨mulMidK χ hχ, α, γ⟩ := by
  intro m k
  obtain ⟨C, hC, hR⟩ := hR
  obtain ⟨K, hK, hb⟩ := guSum_stK_mul_le hχ (α := α) (γ := γ) k
  have hdm := δ_nonneg δ h0 hmono m
  refine ⟨K * Real.exp (δ m * C) * Fintype.card (CylinderSobolev.idx k), by positivity,
    fun c hc x => ?_⟩
  have hb' := hb hdm hdm c (Real.exp (δ m * C)) (by positivity) (fun s hs => ?_) x
  · exact norm_le_of_guSum (X := stK (mulMidK χ hχ) α γ k hdm c x) rfl (by positivity) hb'
  · obtain ⟨h1, -⟩ := hR c hc s hs
    simp only [guE]
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have e1 := mul_le_mul_of_nonneg_left h1 hdm
    nlinarith

end Weights

/-! ## 3. The four kinds of terms -/

section Kinds

variable (M : MidK)

lemma per_BA : StK.Per ⟨M, lB, lA⟩ := by
  intro c j n d hd x
  simp only [stK, ContinuousLinearMap.comp_apply, lA_apply, lB_apply]

lemma per_BD : StK.Per ⟨M, lB, lD⟩ := by
  intro c j n d hd x
  simp only [stK, ContinuousLinearMap.comp_apply, lB_apply, lD_apply, neg_add,
    ← Int.cast_neg, shH_int]

variable {f : ℝ → ℝ} {c N : ℝ}

lemma ge_of_not_ev_left {χ : ℝ → ℝ} {N s : ℝ} (h : ∀ s ≤ N, χ s = 0) (hs : ¬ χ =ᶠ[𝓝 s] 0) :
    N ≤ s := by
  by_contra h'
  exact hs (by filter_upwards [Iio_mem_nhds (not_le.1 h')] with y hy using h y (le_of_lt hy))

lemma le_of_not_ev_right {χ : ℝ → ℝ} {N s : ℝ} (h : ∀ s, N ≤ s → χ s = 0)
    (hs : ¬ χ =ᶠ[𝓝 s] 0) : s ≤ N := by
  by_contra h'
  exact hs (by filter_upwards [Ioi_mem_nhds (not_le.1 h')] with y hy using h y (le_of_lt hy))

lemma reach_AB (hf : IsStep f c N) : Reach (fun s => f s - c) lA lB := by
  refine ⟨|N|, abs_nonneg _, fun e he s hs => ?_⟩
  have h := ge_of_not_ev_left (N := -N) (fun s hs => by rw [hf.left s hs, sub_self]) hs
  rw [lA_apply, lB_apply]
  simp only [sub_neg_eq_add]
  exact ⟨by linarith [abs_nonneg N], by linarith [le_abs_self (s + e.1 / 2), le_abs_self N]⟩

lemma reach_BA (hf : IsStep f c N) : Reach (fun s => f (-s) - c) lB lA := by
  refine ⟨|N|, abs_nonneg _, fun e he s hs => ?_⟩
  have h := le_of_not_ev_right (N := N)
    (fun s hs => by rw [hf.left (-s) (by linarith), sub_self]) hs
  rw [lA_apply, lB_apply]
  simp only [← sub_eq_add_neg]
  exact ⟨by linarith [abs_nonneg N], by linarith [neg_le_abs (s - e.1 / 2), le_abs_self N]⟩

lemma reach_AC (hf : IsStep f c N) : Reach f lA lC := by
  refine ⟨2 * |N|, by positivity, fun e he s hs => ?_⟩
  have h := le_of_not_ev_right hf.right hs
  rw [lA_apply, lC_apply]
  have h1 := le_abs_self N
  have h2 := neg_le_abs (s - e.1 / 2)
  simp only
  refine ⟨abs_le.2 ⟨?_, ?_⟩, ?_⟩ <;> linarith [abs_nonneg N]

lemma reach_BD (hf : IsStep f c N) : Reach (fun s => f (-s)) lB lD := by
  refine ⟨2 * |N|, by positivity, fun e he s hs => ?_⟩
  have h := ge_of_not_ev_left (N := -N) (fun s hs => hf.right (-s) (by linarith)) hs
  rw [lB_apply, lD_apply]
  have h1 := le_abs_self N
  have h2 := le_abs_self (s + e.1 / 2)
  simp only [sub_neg_eq_add]
  refine ⟨abs_le.2 ⟨?_, ?_⟩, ?_⟩ <;> linarith [abs_nonneg N]

end Kinds

section Terms

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {f : ℝ → ℝ} {c N : ℝ} (hf : IsStep f c N)

/-- `h ↦ (f(s - R/2) - c) h`. -/
def tAB : Term0K δ h0 hmono (Zs δ h0 hmono ℓ) (Zs δ h0 hmono ℓ) where
  s := ⟨mulMidK _ hf.mult_sub, lA, lB⟩
  hdec := dec_of_reach _ δ h0 hmono (reach_AB hf)
  hunif := unif_of_reach _ δ h0 hmono (reach_AB hf)
  hper := per_AB _
  k := ℓ
  L := ScOperator.id _
  R := ScOperator.id _

/-- `h ↦ (f(-s - R/2) - c) h`. -/
def tBA : Term0K δ h0 hmono (Zs δ h0 hmono ℓ) (Zs δ h0 hmono ℓ) where
  s := ⟨mulMidK _ hf.mult_sub_neg, lB, lA⟩
  hdec := dec_of_reach _ δ h0 hmono (reach_BA hf)
  hunif := unif_of_reach _ δ h0 hmono (reach_BA hf)
  hper := per_BA _
  k := ℓ
  L := ScOperator.id _
  R := ScOperator.id _

/-- `h ↦ f(s - R/2) h(s - R, t - ϑ)`. -/
def tAC : Term0K δ h0 hmono (Zs δ h0 hmono ℓ) (Zs δ h0 hmono ℓ) where
  s := ⟨mulMidK _ hf.mult, lA, lC⟩
  hdec := dec_of_reach _ δ h0 hmono (reach_AC hf)
  hunif := unif_of_reach _ δ h0 hmono (reach_AC hf)
  hper := per_AC _
  k := ℓ
  L := ScOperator.id _
  R := ScOperator.id _

/-- `h ↦ f(-s - R/2) h(s + R, t + ϑ)`. -/
def tBD : Term0K δ h0 hmono (Zs δ h0 hmono ℓ) (Zs δ h0 hmono ℓ) where
  s := ⟨mulMidK _ hf.mult_neg, lB, lD⟩
  hdec := dec_of_reach _ δ h0 hmono (reach_BD hf)
  hunif := unif_of_reach _ δ h0 hmono (reach_BD hf)
  hper := per_BD _
  k := ℓ
  L := ScOperator.id _
  R := ScOperator.id _

end Terms

/-! ## 4. The values of the terms -/

section Values

variable {n : ℕ} {d : ℝ} {hd : 0 ≤ d}

/-- `τ_e ∘ χ ∘ τ_{(e', θ)} = χ(· - e) τ_{(e + e', θ)}`. -/
lemma shH_mulHL_shH {χ ρ : ℝ → ℝ} (hχ : Mult n χ) (hρ : Mult n ρ) (e e' θ : ℝ)
    (h : ∀ s, ρ s = χ (s - e)) (u : H n hd) :
    shH e 0 (mulHL χ hχ (shH e' θ u)) = mulHL ρ hρ (shH (e + e') θ u) := by
  apply valCLM_injective
  apply Lp.ext
  have hq := (measurePreserving_shT e 0).quasiMeasurePreserving
  have e1 : shH (e + e') θ u = shH e 0 (shH e' θ u) := by rw [shH_comp_shH, zero_add]
  filter_upwards [val_mulHL ρ hρ (shH (e + e') θ u), val_shH e 0 (mulHL χ hχ (shH e' θ u)),
    hq.ae_eq_comp (val_mulHL χ hχ (shH e' θ u)), val_shH e 0 (shH e' θ u)] with x h1 h2 h3 h4
  simp only [Function.comp] at h3
  rw [h1, h2, h3, e1, h4, h]; rfl

lemma shH_zero_zero (u : H n hd) : shH 0 0 u = u := by
  have h1 := shH_comp_shH (hd := hd) 0 0 0 0 (shH (-0) (-0) u)
  have h2 := shH_shH (hδ := hd) 0 0 u
  have h3 := shH_comp_shH (hd := hd) (-0) (-0) 0 0 u
  rw [h2] at h3
  simpa using h3.symm

/-- Two multiplications. -/
lemma mulHL_mulHL {χ ψ ρ : ℝ → ℝ} (hχ : Mult n χ) (hψ : Mult n ψ) (hρ : Mult n ρ)
    (h : ∀ s, χ s * ψ s = ρ s) (u : H n hd) :
    mulHL χ hχ (mulHL ψ hψ u) = mulHL ρ hρ u := by
  apply valCLM_injective
  apply Lp.ext
  filter_upwards [val_mulHL χ hχ (mulHL ψ hψ u), val_mulHL ψ hψ u, val_mulHL _ hρ u]
    with x h1 h2 h3
  rw [h1, h2, h3, ← h]; ring

lemma mulHL_congr {χ ψ : ℝ → ℝ} (hχ : Mult n χ) (hψ : Mult n ψ) (h : ∀ s, χ s = ψ s)
    (u : H n hd) : mulHL χ hχ u = mulHL ψ hψ u := by
  obtain rfl : χ = ψ := funext h
  rfl

/-- `(χ - c) u = χ u - c u`. -/
lemma mulHL_sub_const {χ ψ : ℝ → ℝ} (hχ : Mult n χ) (hψ : Mult n ψ) (c : ℝ)
    (h : ∀ s, ψ s = χ s - c) (u : H n hd) : mulHL ψ hψ u = mulHL χ hχ u - c • u := by
  apply valCLM_injective
  rw [map_sub, map_smul]
  apply Lp.ext
  filter_upwards [val_mulHL χ hχ u, val_mulHL ψ hψ u, Lp.coeFn_sub (valCLM n hd (mulHL χ hχ u))
    (c • valCLM n hd u), Lp.coeFn_smul c (valCLM n hd u)] with x h1 h2 h3 h4
  rw [h2, h3, Pi.sub_apply, h1, h4, Pi.smul_apply, smul_eq_mul, h]; ring

variable {f : ℝ → ℝ} {c N : ℝ} (hf : IsStep f c N) (e : ℝ × ℝ) (u : H n hd)

lemma stK_AB : stK (mulMidK _ hf.mult_sub) lA lB n hd e u =
    mulHL _ (hf.mult_shift (e.1 / 2) n) u - c • u := by
  have hm : Mult n fun s => f (s - e.1 / 2) - c := (hf.translate (e.1 / 2)).mult_sub n
  simp only [stK, ContinuousLinearMap.comp_apply, lA_apply, lB_apply, mulMidK_P]
  rw [shH_mulHL_shH _ hm _ _ _ fun s => rfl, add_neg_cancel, shH_zero_zero]
  exact mulHL_sub_const _ _ _ (fun s => rfl) u

lemma stK_BA : stK (mulMidK _ hf.mult_sub_neg) lB lA n hd e u =
    mulHL _ (hf.mult_refl (e.1 / 2) n) u - c • u := by
  have hm : Mult n fun s => f (-s - e.1 / 2) - c := by
    have h := (hf.translate (e.1 / 2)).mult_sub_neg n
    exact h
  simp only [stK, ContinuousLinearMap.comp_apply, lA_apply, lB_apply, mulMidK_P]
  rw [shH_mulHL_shH _ hm _ _ _ fun s => by ring_nf, neg_add_cancel, shH_zero_zero]
  exact mulHL_sub_const _ _ _ (fun s => rfl) u

lemma stK_AC : stK (mulMidK _ hf.mult) lA lC n hd e u =
    mulHL _ (hf.mult_shift (e.1 / 2) n) (shH e.1 e.2 u) := by
  simp only [stK, ContinuousLinearMap.comp_apply, lA_apply, lC_apply, mulMidK_P]
  rw [shH_mulHL_shH _ (hf.mult_shift (e.1 / 2) n) _ _ _ fun s => rfl, add_halves]

lemma stK_BD : stK (mulMidK _ hf.mult_neg) lB lD n hd e u =
    mulHL _ (hf.mult_refl (e.1 / 2) n) (shH (-e.1) (-e.2) u) := by
  simp only [stK, ContinuousLinearMap.comp_apply, lB_apply, lD_apply, mulMidK_P]
  rw [shH_mulHL_shH _ (hf.mult_refl (e.1 / 2) n) _ _ _ fun s => by ring_nf, ← neg_add, add_halves]

end Values

end SFT
