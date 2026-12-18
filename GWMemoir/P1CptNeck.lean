import GWMemoir.SobolevAlgebraH
import GWMemoir.Gluing
import GWMemoir.CokernelNodesNeck

/-!
# The neck tail lemma

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (pp. 45–49: the
splicing `⊕_a`, the cut-off `β_a(s) = β(s - R/2)` of (2.2)) and §3.1 (p. 66: the neck semi-norms
`H^{3,δ₀}` on the half-cylinder).  The estimate behind the continuity at `a = 0` of the
coordinates of a family of holomorphic maps on a nodal chart.

On a ghost component with positive polar coordinates `w = e^{-2π(s+it)}` at its nodal point, the
main coordinate of the glued surface is `z = c / w = c e^{2π(s+it)}`, `|c| = e^{-2πR}`.  A map `g`
of the main component read on the ghost neck is `g(c e^{2π(s+it)})`; cut off to its value `g(0)` at
the node from `s = m + 1` on, its neck block is

  `ρ_{c,g}(s, t) = (g(c e^{2π(s+it)}) - g(0)) · st(s) β(s - m)`

(`ntTail`), `st` the smooth transition of the neck blocks (`neckRep`), `β` a cut-off of (2.1)
(`IsCutoff`).  For `m = R/2` this is the cut-off `β_a` of (2.2).

## Contents

* `ntE c (s, t) = c e^{2π(s+it)}` (`ntE_expPolar`: `= e^{-2π((R-s) + i(ϑ-t))}` for
  `c = e^{-2π(R+iϑ)}`); `∂_s` and `∂_t` act on `H ∘ ntE c` as `w ↦ dH(w)(2π w)` and
  `w ↦ dH(w)(2πi w)` (`pD_comp_ntE`, `ntDir`).
* `ntTailCut β m s = st(s) β(s - m)`, supported in `[0, m + 1]`, with derivatives bounded
  independently of `m` (`ntTailCut_deriv_bound`).
* `En_le_of_exp_bound`: `∫ (e^{ν|s|} f)² ≤ B² e^{(2ν+4π)L} / (2ν+4π)` if `|f| ≤ B e^{2πs}` on
  `[0, L]` and `f = 0` off `[0, L]`.
* **`nt_neck_tail_bound`**: if `|∂^{(a,b)}(g - g(0))(w)| ≤ M |w|` on `|w| ≤ r` for `a + b ≤ 3`
  (in the sense of `ntDir`), and `|c| e^{2π(m+1)} ≤ r`, then
  `‖ρ_{c,g}‖_{H^{3,δ}} ≤ C M |c| e^{(δ+2π)(m+1)}`, `C` depending on `β` and `δ` only.  For
  `|c| = e^{-2πR}`, `m = R/2` this is `C e^{δ+2π} M e^{(δ-2π)R/2}`
  (**`nt_neck_tail_bound_R`**).  `ntDirBound_zero`: a witness of `NTDirBound`; every smooth `g`
  satisfies it for some `M` (`exists_ntDirBound` in `GWMemoir.P1CptNeckCont`).

The uniform form over compact families and the continuity in `(c, g)` are in
`GWMemoir.P1CptNeckCont`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open SobAlg Neck

/-! ## 1. The map `c e^{2π(s+it)}` -/

section Exp

/-- `ntE c (s, t) = c e^{2π(s+it)}`: the main coordinate `c / w` read in the polar coordinates
`w = e^{-2π(s+it)}` of a ghost component. -/
def ntE (c : ℂ) (x : ℝ × ℝ) : ℂ :=
  c * Complex.exp (2 * Real.pi * ((x.1 : ℂ) + (x.2 : ℂ) * Complex.I))

/-- The derivative of the exponent, `(a, b) ↦ 2π (a + ib)`. -/
def ntEL : ℝ × ℝ →L[ℝ] ℂ :=
  ((2 * Real.pi : ℝ) : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))

lemma hasFDerivAt_ntE (c : ℂ) (p : ℝ × ℝ) : HasFDerivAt (ntE c) (ntE c p • ntEL) p := by
  have a := (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).hasFDerivAt (x := p)
  have b := ((Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).hasFDerivAt
    (x := p)).const_smul Complex.I
  have h := (((a.add b).const_smul (((2 * Real.pi : ℝ) : ℂ))).cexp).const_mul c
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  · ext <;> simp [ntE, ntEL] <;> ring_nf
  · simp only [ntE]
    congr 2
    simp [mul_comm]

lemma contDiff_ntE (c : ℂ) : ContDiff ℝ ∞ (ntE c) :=
  contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul
    ((Complex.ofRealCLM.contDiff.comp contDiff_fst).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const))))

lemma fderiv_ntE_s (c : ℂ) (p : ℝ × ℝ) :
    fderiv ℝ (ntE c) p (1, 0) = 2 * Real.pi * ntE c p := by
  rw [(hasFDerivAt_ntE c p).fderiv]; simp [ntEL]; ring

lemma fderiv_ntE_t (c : ℂ) (p : ℝ × ℝ) :
    fderiv ℝ (ntE c) p (0, 1) = 2 * Real.pi * Complex.I * ntE c p := by
  rw [(hasFDerivAt_ntE c p).fderiv]; simp [ntEL]; ring

lemma norm_ntE (c : ℂ) (p : ℝ × ℝ) : ‖ntE c p‖ = ‖c‖ * Real.exp (2 * Real.pi * p.1) := by
  rw [ntE, norm_mul, Complex.norm_exp]
  congr 2
  simp

lemma ntE_add_one (c : ℂ) (s t : ℝ) : ntE c (s, t + 1) = ntE c (s, t) := by
  simp only [ntE]
  congr 1
  rw [show 2 * (Real.pi : ℂ) * ((s : ℂ) + ((t + 1 : ℝ) : ℂ) * Complex.I) =
    2 * Real.pi * ((s : ℂ) + (t : ℂ) * Complex.I) + 1 * (2 * Real.pi * Complex.I) by
      push_cast; ring]
  rw [Complex.exp_add, one_mul, Complex.exp_two_pi_mul_I, mul_one]

lemma ntE_zero (x : ℝ × ℝ) : ntE 0 x = 0 := by simp [ntE]

/-- **`c e^{2π(s+it)} = e^{-2π((R - s) + i(ϑ - t))}` for `c = e^{-2π(R + iϑ)}`**: the reading
`ntE` is the main coordinate `e^{-2π(s' + it')}` at the point `(s', t') = (R - s, ϑ - t)`. -/
lemma ntE_expPolar (R ϑ : ℝ) (x : ℝ × ℝ) :
    ntE (expPolar (R, ϑ)) x = expPolar (R - x.1, ϑ - x.2) := by
  simp only [ntE, expPolar, ← Complex.exp_add]
  congr 1
  push_cast; ring

lemma norm_expPolar' (R ϑ : ℝ) : ‖expPolar (R, ϑ)‖ = Real.exp (-2 * Real.pi * R) :=
  norm_expPolar _

/-- `∂_s (H ∘ ntE c) = (w ↦ dH(w)(2π w)) ∘ ntE c`. -/
lemma Ds_comp_ntE {H : ℂ → ℝ} (hH : Differentiable ℝ H) (c : ℂ) :
    Ds (H ∘ ntE c) = dirH (2 * Real.pi) H ∘ ntE c := by
  funext p
  simp only [Ds, Function.comp_apply, dirH]
  rw [fderiv_comp p (hH _) (hasFDerivAt_ntE c p).differentiableAt,
    ContinuousLinearMap.comp_apply, fderiv_ntE_s]

/-- `∂_t (H ∘ ntE c) = (w ↦ dH(w)(2πi w)) ∘ ntE c`. -/
lemma Dt_comp_ntE {H : ℂ → ℝ} (hH : Differentiable ℝ H) (c : ℂ) :
    Dt (H ∘ ntE c) = dirH (2 * Real.pi * Complex.I) H ∘ ntE c := by
  funext p
  simp only [Dt, Function.comp_apply, dirH]
  rw [fderiv_comp p (hH _) (hasFDerivAt_ntE c p).differentiableAt,
    ContinuousLinearMap.comp_apply, fderiv_ntE_t]

lemma contDiff_dirH {H : ℂ → ℝ} (hH : ContDiff ℝ ∞ H) (c : ℂ) : ContDiff ℝ ∞ (dirH c H) :=
  (hH.fderiv_right (m := ∞) le_rfl).clm_apply (contDiff_const.mul contDiff_id)

/-- The operators `∂_s^a ∂_t^b` read on the main coordinate:
`(w ↦ dH(w)(2π w))^a ∘ (w ↦ dH(w)(2πi w))^b`. -/
def ntDir (a b : ℕ) (H : ℂ → ℝ) : ℂ → ℝ :=
  (dirH (2 * Real.pi))^[a] ((dirH (2 * Real.pi * Complex.I))^[b] H)

lemma contDiff_iterate_dirH {H : ℂ → ℝ} (hH : ContDiff ℝ ∞ H) (c : ℂ) :
    ∀ n, ContDiff ℝ ∞ ((dirH c)^[n] H)
  | 0 => hH
  | n + 1 => by
    rw [Function.iterate_succ_apply']; exact contDiff_dirH (contDiff_iterate_dirH hH c n) c

lemma contDiff_ntDir {H : ℂ → ℝ} (hH : ContDiff ℝ ∞ H) (a b : ℕ) : ContDiff ℝ ∞ (ntDir a b H) :=
  contDiff_iterate_dirH (contDiff_iterate_dirH hH _ b) _ a

/-- **`∂_s^a ∂_t^b (H ∘ ntE c) = ntDir a b H ∘ ntE c`.** -/
lemma pD_comp_ntE {H : ℂ → ℝ} (hH : ContDiff ℝ ∞ H) (c : ℂ) (a b : ℕ) :
    pD a b (H ∘ ntE c) = ntDir a b H ∘ ntE c := by
  have ht : ∀ b, Dt^[b] (H ∘ ntE c) = (dirH (2 * Real.pi * Complex.I))^[b] H ∘ ntE c := by
    intro b
    induction b with
    | zero => rfl
    | succ b ih =>
      rw [Function.iterate_succ_apply', ih, Dt_comp_ntE
        ((contDiff_iterate_dirH hH _ b).differentiable (by simp)), Function.iterate_succ_apply']
  induction a with
  | zero => exact ht b
  | succ a ih =>
    rw [pD, Function.iterate_succ_apply', ← pD, ih, Ds_comp_ntE
      ((contDiff_ntDir hH a b).differentiable (by simp))]
    simp only [ntDir, Function.iterate_succ_apply']

end Exp

/-! ## 2. Functions of `s` and the cut-off `st(s) β(s - m)` -/

section Cut

/-- `∂_s^a ∂_t^b` of a function of `s`: `χ^{(a)}` for `b = 0`, and `0` otherwise. -/
lemma pD_fn_s {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (a b : ℕ) :
    pD a b (fun x : ℝ × ℝ => χ x.1) = fun x => if b = 0 then iteratedDeriv a χ x.1 else 0 := by
  have hDs : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ →
      Ds (fun x : ℝ × ℝ => ψ x.1) = fun x => deriv ψ x.1 := by
    intro ψ hψ
    have hd : Differentiable ℝ ψ := hψ.differentiable (by simp)
    funext ⟨s, t⟩
    exact (hasDerivAt_s (φ := fun x : ℝ × ℝ => ψ x.1) (hd.comp differentiable_fst) s t).unique
      (hd s).hasDerivAt
  have hDt : Dt (fun x : ℝ × ℝ => χ x.1) = fun _ => 0 := by
    have hd : Differentiable ℝ χ := hχ.differentiable (by simp)
    funext ⟨s, t⟩
    exact (hasDerivAt_t (φ := fun x : ℝ × ℝ => χ x.1) (hd.comp differentiable_fst) s t).unique
      (hasDerivAt_const t (χ s))
  rcases b with _ | b
  · simp only [if_true]
    induction a with
    | zero => rfl
    | succ a ih =>
      rw [pD, Function.iterate_succ_apply', ← pD, ih, hDs _ (contDiff_iteratedDeriv hχ a)]
      funext x
      rw [iteratedDeriv_succ]
  · have h0 : Dt^[b + 1] (fun x : ℝ × ℝ => χ x.1) = 0 := by
      rw [Function.iterate_succ_apply, hDt]
      exact iterate_Dv_zero (0, 1) b
    simp only [Nat.succ_ne_zero, if_false]
    change Ds^[a] (Dt^[b + 1] (fun x : ℝ × ℝ => χ x.1)) = _
    rw [h0]
    exact iterate_Dv_zero (1, 0) a

/-- A smooth function, constant on `s < a` and on `s > b`, has bounded derivatives. -/
lemma bdd_iteratedDeriv_of_const {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {a b c₁ c₂ : ℝ}
    (h₁ : ∀ s, s < a → f s = c₁) (h₂ : ∀ s, b < s → f s = c₂) (n : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ i ≤ n, ∀ s, |iteratedDeriv i f s| ≤ K := by
  have hb : ∀ i, ∃ C, ∀ s, |iteratedDeriv i f s| ≤ C := by
    intro i
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
      (contDiff_iteratedDeriv hf i).continuous.continuousOn
    refine ⟨|C| + |c₁| + |c₂|, fun s => ?_⟩
    have hconst : ∀ c : ℝ, |iteratedDeriv i (fun _ : ℝ => c) s| ≤ |c| := by
      intro c; rw [iteratedDeriv_const]; split_ifs <;> simp
    rcases lt_or_ge s a with hs | hs
    · have hE : EqOn f (fun _ => c₁) (Iio a) := fun x hx => h₁ x hx
      rw [hE.iteratedDeriv_of_isOpen isOpen_Iio i hs]
      linarith [hconst c₁, abs_nonneg C, abs_nonneg c₂]
    rcases lt_or_ge b s with hs' | hs'
    · have hE : EqOn f (fun _ => c₂) (Ioi b) := fun x hx => h₂ x hx
      rw [hE.iteratedDeriv_of_isOpen isOpen_Ioi i hs']
      linarith [hconst c₂, abs_nonneg C, abs_nonneg c₁]
    · have := hC s ⟨hs, hs'⟩
      rw [Real.norm_eq_abs] at this
      linarith [le_abs_self C, abs_nonneg c₁, abs_nonneg c₂]
  choose C hC using hb
  refine ⟨∑ i ∈ Finset.range (n + 1), |C i|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun i hi s => ?_⟩
  calc |iteratedDeriv i f s| ≤ |C i| := (hC i s).trans (le_abs_self _)
    _ ≤ _ := Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (by omega))

variable {β : ℝ → ℝ}

/-- **The cut-off of the neck tail**: `st(s) β(s - m)`, supported in `[0, m + 1]`. -/
def ntTailCut (β : ℝ → ℝ) (m s : ℝ) : ℝ := Real.smoothTransition s * β (s - m)

lemma contDiff_ntTailCut (hβ : IsCutoff β) (m : ℝ) : ContDiff ℝ ∞ (ntTailCut β m) :=
  (Real.smoothTransition.contDiff (n := ⊤)).mul (hβ.smooth.comp (contDiff_id.sub contDiff_const))

lemma ntTailCut_of_neg (m : ℝ) {s : ℝ} (hs : s < 0) : ntTailCut β m s = 0 := by
  simp [ntTailCut, Real.smoothTransition.zero_of_nonpos hs.le]

lemma ntTailCut_of_gt (hβ : IsCutoff β) {m s : ℝ} (hs : m + 1 < s) : ntTailCut β m s = 0 := by
  simp [ntTailCut, hβ.zero_of_ge (show 1 ≤ s - m by linarith)]

lemma iteratedDeriv_ntTailCut_eq_zero (hβ : IsCutoff β) (m : ℝ) (i : ℕ) {s : ℝ}
    (hs : s < 0 ∨ m + 1 < s) : iteratedDeriv i (ntTailCut β m) s = 0 := by
  have hE : EqOn (ntTailCut β m) (fun _ => (0 : ℝ)) (Iio 0 ∪ Ioi (m + 1)) := by
    rintro x (hx | hx)
    · exact ntTailCut_of_neg m hx
    · exact ntTailCut_of_gt hβ hx
  rw [hE.iteratedDeriv_of_isOpen (isOpen_Iio.union isOpen_Ioi) i hs, iteratedDeriv_const]
  split_ifs <;> rfl

/-- **The derivatives of `st(s) β(s - m)` up to order `3` are bounded independently of `m`.** -/
theorem ntTailCut_deriv_bound (hβ : IsCutoff β) :
    ∃ K, 0 ≤ K ∧ ∀ m : ℝ, ∀ i ≤ 3, ∀ s, |iteratedDeriv i (ntTailCut β m) s| ≤ K := by
  obtain ⟨K₁, hK₁0, hK₁⟩ := bdd_iteratedDeriv_of_const (f := Real.smoothTransition)
    (Real.smoothTransition.contDiff (n := ⊤)) (a := 0) (b := 1) (c₁ := 0) (c₂ := 1)
    (fun s hs => Real.smoothTransition.zero_of_nonpos hs.le)
    (fun s hs => Real.smoothTransition.one_of_one_le hs.le) 3
  obtain ⟨K₂, hK₂0, hK₂⟩ := bdd_iteratedDeriv_of_const (f := β) hβ.smooth (a := -1) (b := 1)
    (c₁ := 1) (c₂ := 0) (fun s hs => hβ.one_of_le s hs.le) (fun s hs => hβ.zero_of_ge hs.le) 3
  refine ⟨8 * (K₁ * K₂), by positivity, fun m i hi s => ?_⟩
  have hmul := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := ∞)
    (Real.smoothTransition.contDiff (n := ⊤))
    (hβ.smooth.comp (contDiff_id.sub contDiff_const) : ContDiff ℝ ∞ fun s => β (s - m)) s
    (n := i) (by exact_mod_cast le_top)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hmul
  change |iteratedDeriv i (fun y => Real.smoothTransition y * β (y - m)) s| ≤ _
  rw [← Real.norm_eq_abs]
  refine hmul.trans ?_
  have hterm : ∀ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
      ‖iteratedFDeriv ℝ j Real.smoothTransition s‖ *
      ‖iteratedFDeriv ℝ (i - j) (fun s => β (s - m)) s‖ ≤ (i.choose j : ℝ) * (K₁ * K₂) := by
    intro j hj
    have hj' : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_comp_sub_const, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hK₁ j (by omega) s) (hK₂ _ (by omega) _)
      (abs_nonneg _) hK₁0) (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hsum : (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ)) = 2 ^ i := by
    exact_mod_cast Nat.sum_range_choose i
  rw [hsum]
  have h8 : (2 : ℝ) ^ i ≤ 8 := by
    calc (2 : ℝ) ^ i ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hi
      _ = 8 := by norm_num
  exact mul_le_mul_of_nonneg_right h8 (by positivity)

end Cut

/-! ## 3. A weighted energy on `[0, L] × S¹` -/

section Energy

/-- **`∫ (e^{ν|s|} f)² ≤ B² e^{(2ν+4π)L} / (2ν+4π)`** if `|f| ≤ B e^{2πs}` on `[0, L] × ℝ` and
`f = 0` off `[0, L] × ℝ`. -/
theorem En_le_of_exp_bound {ν B L : ℝ} (hν : 0 ≤ ν) {f : ℝ × ℝ → ℝ}
    (h0 : ∀ x : ℝ × ℝ, x.1 < 0 ∨ L < x.1 → f x = 0)
    (hb : ∀ x : ℝ × ℝ, 0 ≤ x.1 → x.1 ≤ L → |f x| ≤ B * Real.exp (2 * Real.pi * x.1)) :
    En ν f ≤ B ^ 2 * Real.exp ((2 * ν + 4 * Real.pi) * L) / (2 * ν + 4 * Real.pi) := by
  set κ := 2 * ν + 4 * Real.pi with hκdef
  have hκ : 0 < κ := by have := Real.pi_pos; positivity
  set g : ℝ → ℝ := (Icc 0 L).indicator (fun s => B ^ 2 * Real.exp (κ * s)) with hgdef
  have hcont : Continuous fun s : ℝ => B ^ 2 * Real.exp (κ * s) := by fun_prop
  have hg : Integrable g volume :=
    hcont.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hpt : ∀ x : ℝ × ℝ, (wt ν x * f x) ^ 2 ≤ g x.1 := by
    intro x
    by_cases hx : x.1 ∈ Icc 0 L
    · rw [hgdef, indicator_of_mem hx]
      have hb' := hb x hx.1 hx.2
      have hw : wt ν x = Real.exp (ν * x.1) := by rw [wt, abs_of_nonneg hx.1]
      rw [hw, mul_pow]
      have hsq : f x ^ 2 ≤ (B * Real.exp (2 * Real.pi * x.1)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb' 2
      have he : Real.exp (κ * x.1) =
          Real.exp (ν * x.1) ^ 2 * Real.exp (2 * Real.pi * x.1) ^ 2 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, hκdef]
        congr 1; push_cast; ring
      rw [he]
      calc Real.exp (ν * x.1) ^ 2 * f x ^ 2
          ≤ Real.exp (ν * x.1) ^ 2 * (B * Real.exp (2 * Real.pi * x.1)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
        _ = _ := by ring
    · rw [hgdef, indicator_of_notMem hx]
      have : f x = 0 := h0 x (by
        simp only [mem_Icc, not_and_or, not_le] at hx
        rcases hx with h | h
        · exact Or.inl h
        · exact Or.inr h)
      simp [this]
  have hfst : Integrable (fun x : ℝ × ℝ => g x.1) cyl := by
    unfold cyl; exact hg.comp_fst _
  calc En ν f ≤ ∫ x, g x.1 ∂cyl :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hfst (ae_of_all _ hpt)
    _ = ∫ s, g s := by
        rw [cyl, integral_fun_fst]
        simp [Measure.real]
    _ = ∫ s in Icc 0 L, B ^ 2 * Real.exp (κ * s) := integral_indicator measurableSet_Icc
    _ ≤ B ^ 2 * Real.exp (κ * L) / κ := by
        rcases lt_or_ge L 0 with hL | hL
        · rw [Icc_eq_empty (by linarith), Measure.restrict_empty, integral_zero_measure]
          positivity
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL,
          intervalIntegral.integral_const_mul]
        have hd : ∀ x ∈ uIcc 0 L,
            HasDerivAt (fun s => Real.exp (κ * s) / κ) (Real.exp (κ * x)) x := by
          intro x _
          have := (((hasDerivAt_id x).const_mul κ).exp).div_const κ
          refine this.congr_deriv ?_
          field_simp
          simp
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((by fun_prop : Continuous fun s => Real.exp (κ * s)).intervalIntegrable _ _)]
        have h1 : Real.exp (κ * L) / κ - Real.exp (κ * 0) / κ ≤ Real.exp (κ * L) / κ := by
          have : 0 ≤ Real.exp (κ * 0) / κ := by positivity
          linarith
        calc B ^ 2 * (Real.exp (κ * L) / κ - Real.exp (κ * 0) / κ)
            ≤ B ^ 2 * (Real.exp (κ * L) / κ) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
          _ = _ := by ring

end Energy

/-! ## 4. The neck tail -/

section Tail

variable {β : ℝ → ℝ}

/-- **The neck tail** `ρ_{c,g}(s, t) = (g(c e^{2π(s+it)}) - g(0)) st(s) β(s - m)`: the neck block
of the reading of `g` on a ghost component, cut off to `g(0)` from `s = m + 1` on. -/
def ntTail (β : ℝ → ℝ) (m : ℝ) (c : ℂ) (g : ℂ → ℝ) (x : ℝ × ℝ) : ℝ :=
  (g (ntE c x) - g 0) * ntTailCut β m x.1

lemma ntTail_zero (m : ℝ) (g : ℂ → ℝ) : ntTail β m 0 g = 0 := by
  funext x; simp [ntTail, ntE_zero]

lemma ntTail_isTest (hβ : IsCutoff β) {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (m : ℝ) (c : ℂ) :
    IsTest (ntTail β m c g) where
  smooth := ((hg.comp (contDiff_ntE c)).sub contDiff_const).mul
    ((contDiff_ntTailCut hβ m).comp contDiff_fst)
  periodic s t := by simp only [ntTail, ntE_add_one]
  bddSupp := ⟨|m| + 1, fun s t hs => by
    simp only [ntTail]
    rcases lt_abs.1 hs with h | h
    · rw [ntTailCut_of_gt hβ (by linarith [le_abs_self m])]; ring
    · rw [ntTailCut_of_neg m (by linarith [abs_nonneg m])]; ring⟩

/-- The neck tail as an element of `H^{3,δ}(ℝ × S¹)`. -/
def ntTailH {δ : ℝ} (hδ : 0 ≤ δ) (hβ : IsCutoff β) {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (m : ℝ)
    (c : ℂ) : H 3 hδ :=
  toH 3 hδ (ntTail_isTest hβ hg m c)

lemma ntTailH_zero {δ : ℝ} (hδ : 0 ≤ δ) (hβ : IsCutoff β) {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g)
    (m : ℝ) : ntTailH hδ hβ hg m 0 = 0 := by
  have h := norm_sq_toH 3 hδ (ntTail_isTest hβ hg m 0)
  have e : Nsq 3 δ (ntTail β m 0 g) = 0 := by
    rw [ntTail_zero, Nsq]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [pD_zero_fun]
    simp [En]
  rw [e] at h
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h)

/-- **The bound on the main coordinate**: `|∂^{(a,b)}(g - g(0))(w)| ≤ M |w|` on `|w| ≤ r` for
`a + b ≤ 3`, the derivatives `∂_s`, `∂_t` read on the main coordinate (`ntDir`). -/
def NTDirBound (r M : ℝ) (g : ℂ → ℝ) : Prop :=
  ∀ a b, a + b ≤ 3 → ∀ w : ℂ, ‖w‖ ≤ r → |ntDir a b (fun w => g w - g 0) w| ≤ M * ‖w‖

/-- The zero map satisfies `NTDirBound` (witness). -/
lemma ntDirBound_zero (r : ℝ) : NTDirBound r 0 (fun _ => 0) := by
  intro a b _ w _
  have : (fun w : ℂ => (fun _ : ℂ => (0 : ℝ)) w - (fun _ : ℂ => (0 : ℝ)) 0) = fun _ => 0 := by
    funext w; simp
  have hz : ∀ c : ℂ, dirH c (fun _ : ℂ => (0 : ℝ)) = fun _ => 0 := by
    intro c; funext w; simp [dirH]
  have hit : ∀ c : ℂ, ∀ n, (dirH c)^[n] (fun _ : ℂ => (0 : ℝ)) = fun _ => 0 := by
    intro c n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hz]
  rw [this, ntDir, hit, hit]
  simp

/-- **The neck tail lemma, quantitative form.**  There is `C`, depending on `β` and `δ ≥ 0`
only, such that for every smooth `g` with `NTDirBound r M g`, every `m ≥ -1` and every `c` with
`|c| e^{2π(m+1)} ≤ r`:
`‖ρ_{c,g}‖_{H^{3,δ}} ≤ C M |c| e^{(δ+2π)(m+1)}`. -/
theorem nt_neck_tail_bound (hβ : IsCutoff β) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ C, 0 ≤ C ∧ ∀ (g : ℂ → ℝ) (hg : ContDiff ℝ ∞ g) (r M m : ℝ) (c : ℂ), 0 ≤ M → -1 ≤ m →
      NTDirBound r M g → ‖c‖ * Real.exp (2 * Real.pi * (m + 1)) ≤ r →
      ‖ntTailH hδ hβ hg m c‖ ≤ C * M * ‖c‖ * Real.exp ((δ + 2 * Real.pi) * (m + 1)) := by
  obtain ⟨K, hK0, hK⟩ := ntTailCut_deriv_bound hβ
  set κ := 2 * δ + 4 * Real.pi with hκdef
  have hκ : 0 < κ := by have := Real.pi_pos; positivity
  refine ⟨Real.sqrt (KL 3 / κ) * K, by positivity, ?_⟩
  intro g hg r M m c hM hm hB hcr
  set g₀ : ℂ → ℝ := fun w => g w - g 0 with hg₀def
  have hg₀ : ContDiff ℝ ∞ g₀ := hg.sub contDiff_const
  set F : ℝ × ℝ → ℝ := g₀ ∘ ntE c with hFdef
  set G : ℝ × ℝ → ℝ := fun x => ntTailCut β m x.1 with hGdef
  have hF : SmPer F := ⟨hg₀.comp (contDiff_ntE c), fun s t => by
    simp only [hFdef, Function.comp_apply, ntE_add_one]⟩
  have hG : IsTest G := isTest_of_s (contDiff_ntTailCut hβ m) (R := |m| + 2) (fun s hs => by
    rcases le_abs'.1 hs with h | h
    · exact ntTailCut_of_neg m (by linarith [abs_nonneg m])
    · exact ntTailCut_of_gt hβ (by linarith [le_abs_self m]))
  have htail : ntTail β m c g = fun x => F x * G x := rfl
  set B := M * K * ‖c‖ with hBdef
  set Mt := B ^ 2 * Real.exp (κ * (m + 1)) / κ with hMtdef
  have hMt0 : 0 ≤ Mt := by positivity
  have hterm : ∀ a b i j, a + b ≤ 3 → i ≤ a → j ≤ b →
      En δ (fun x => pD i j F x * pD (a - i) (b - j) G x) ≤ Mt := by
    intro a b i j hab hi hj
    rw [hGdef, pD_fn_s (contDiff_ntTailCut hβ m), hFdef, pD_comp_ntE hg₀]
    by_cases hbj : b - j = 0
    · simp only [hbj, if_true]
      refine En_le_of_exp_bound (L := m + 1) hδ (fun x hx => ?_) (fun x hx0 hx1 => ?_)
      · simp [iteratedDeriv_ntTailCut_eq_zero hβ m _ hx]
      · have hw : ‖ntE c x‖ ≤ r := by
          rw [norm_ntE]
          refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg c)) hcr
          exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
        have h1 := hB i j (by omega) (ntE c x) hw
        have h2 := hK m (a - i) (by omega) x.1
        rw [norm_ntE] at h1
        rw [Function.comp_apply, abs_mul]
        calc |ntDir i j g₀ (ntE c x)| * |iteratedDeriv (a - i) (ntTailCut β m) x.1|
            ≤ (M * (‖c‖ * Real.exp (2 * Real.pi * x.1))) * K :=
              mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          _ = B * Real.exp (2 * Real.pi * x.1) := by rw [hBdef]; ring
    · simp only [hbj, if_false, mul_zero]
      simpa [En] using hMt0
  have hN := Nsq_mul_le hF hG hδ (k := 3) hterm
  rw [← htail] at hN
  have hsq : ‖ntTailH hδ hβ hg m c‖ ^ 2 ≤
      (Real.sqrt (KL 3 / κ) * K * M * ‖c‖ * Real.exp ((δ + 2 * Real.pi) * (m + 1))) ^ 2 := by
    rw [ntTailH, norm_sq_toH]
    refine hN.trans (le_of_eq ?_)
    have hs : Real.sqrt (KL 3 / κ) ^ 2 = KL 3 / κ :=
      Real.sq_sqrt (div_nonneg (KL_nonneg 3) hκ.le)
    have he : Real.exp ((δ + 2 * Real.pi) * (m + 1)) ^ 2 = Real.exp (κ * (m + 1)) := by
      rw [← Real.exp_nat_mul, hκdef]; congr 1; push_cast; ring
    rw [hMtdef, hBdef, show (Real.sqrt (KL 3 / κ) * K * M * ‖c‖ *
        Real.exp ((δ + 2 * Real.pi) * (m + 1))) ^ 2 = Real.sqrt (KL 3 / κ) ^ 2 * K ^ 2 * M ^ 2 *
        ‖c‖ ^ 2 * Real.exp ((δ + 2 * Real.pi) * (m + 1)) ^ 2 by ring, hs, he]
    ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- **The neck tail lemma for `|c| = e^{-2πR}` and the cut-off `β(s - R/2)`**:
`‖ρ_{c,g}‖_{H^{3,δ}} ≤ C' M e^{(δ - 2π)R/2}`, if `e^{-π R + 2π} ≤ r`. -/
theorem nt_neck_tail_bound_R (hβ : IsCutoff β) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ C, 0 ≤ C ∧ ∀ (g : ℂ → ℝ) (hg : ContDiff ℝ ∞ g) (r M R : ℝ) (c : ℂ), 0 ≤ M → 0 ≤ R →
      NTDirBound r M g → ‖c‖ = Real.exp (-2 * Real.pi * R) →
      Real.exp (-Real.pi * R + 2 * Real.pi) ≤ r →
      ‖ntTailH hδ hβ hg (R / 2) c‖ ≤ C * M * Real.exp ((δ - 2 * Real.pi) * R / 2) := by
  obtain ⟨C, hC0, hC⟩ := nt_neck_tail_bound hβ hδ
  refine ⟨C * Real.exp (δ + 2 * Real.pi), by positivity, ?_⟩
  intro g hg r M R c hM hR hB hc hr
  have hcr : ‖c‖ * Real.exp (2 * Real.pi * (R / 2 + 1)) ≤ r := by
    rw [hc, ← Real.exp_add]; convert hr using 2; ring
  refine (hC g hg r M (R / 2) c hM (by linarith) hB hcr).trans (le_of_eq ?_)
  have he : Real.exp (-2 * Real.pi * R) * Real.exp ((δ + 2 * Real.pi) * (R / 2 + 1)) =
      Real.exp (δ + 2 * Real.pi) * Real.exp ((δ - 2 * Real.pi) * R / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc C * M * ‖c‖ * Real.exp ((δ + 2 * Real.pi) * (R / 2 + 1))
      = C * M * (Real.exp (-2 * Real.pi * R) * Real.exp ((δ + 2 * Real.pi) * (R / 2 + 1))) := by
        rw [hc]; ring
    _ = _ := by rw [he]; ring

end Tail

end GWMemoir
