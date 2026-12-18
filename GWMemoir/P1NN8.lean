import GWMemoir.P1NN7
import GWMemoir.Embed257Class

/-!
# Two ghost-bubble charts of one stratum: decay of all derivatives of the neck correction

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 (the
transitions between charts of the same type) and Appendix 5.1, (5.4)–(5.5) (the normal form of
the embeddings of Theorem 2.57), for the ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

`GWMemoir.p1nn_neck_mu` writes the domain map `μ_q` in the neck at the node as
`z ↦ z + d(λ) + r(λ, z)` with `r(λ, z) = log(1 + (λ − 1)E(z)) / 2π`, `E(z) = e^{−2πz}`.  The
normal form (5.5) asks that every derivative of the correction decays like `e^{−ε s}` on the
half-cylinder `s ≥ 0`, for every `ε < 2π`, locally uniformly in the parameter
(`GWMemoir.Neck.Trans257.em257_Decay`).  Here this is proved for `r(Λ(p), z)` with any smooth
parameter map `Λ` with `|Λ − 1| < 1/2`, in fact with the rate `2π` itself.

**The argument.**  `r = g ∘ ψ` with `g(u) = log(1 + u)/2π` and `ψ(p, z) = (Λ(p) − 1)E(z)`.  The
`j`-th derivative of `E` at `z` is `E(z)` times that at `0` (`E(z + w) = E(z)E(w)`), so every
derivative of `ψ` is `O(e^{−2π s})` (Leibniz rule).  For `k ≥ 1`, the Faà di Bruno bound
`‖D^k(g ∘ ψ)‖ ≤ k! C D^k` with `D = M e^{−2π s/k}` (which dominates `‖D^i ψ‖ ≤ M^i e^{−2π s}` for
`1 ≤ i ≤ k`) gives `‖D^k r‖ ≤ k! C M^k e^{−2π s}`; for `k = 0` it is `GWMemoir.p1nn_norm_R_le`.

## Main results

* `p1nn_norm_iteratedFDeriv_E`: `‖D^j E(z)‖ ≤ ‖D^j E(0)‖ e^{−2π Re z}`.
* **`p1nn_R_decay`**: `em257_Decay B em257_halfP 1 (fun p z => r(Λ p, z))` for `Λ` smooth on an
  open set `O ⊇ B` with `|Λ − 1| < 1/2` on `B`.
* `p1nn_R_decay_witness`: the hypotheses hold for `Λ = 1` (and `r = 0`), and for every smooth
  `Λ` on the open set `{|Λ − 1| < 1/2}` itself.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

open Neck.Trans257 (em257_Decay em257_halfP)

section Decay

lemma p1nnE_contDiff : ContDiff ℝ ∞ p1nnE :=
  (contDiff_const.mul contDiff_id).cexp

/-- **The derivatives of `E` decay like `E`**: `‖D^j E(z)‖ ≤ ‖D^j E(0)‖ e^{−2π Re z}`. -/
lemma p1nn_norm_iteratedFDeriv_E (j : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ j p1nnE z‖ ≤
      ‖iteratedFDeriv ℝ j p1nnE 0‖ * Real.exp (-2 * Real.pi * z.re) := by
  set L : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (p1nnE z)
  have hf : ContDiff ℝ ∞ (fun w : ℂ => p1nnE (w - z)) :=
    p1nnE_contDiff.comp (contDiff_id.sub contDiff_const)
  have heq : p1nnE = L ∘ (fun w : ℂ => p1nnE (w - z)) := by
    funext w
    simp only [comp_apply, L, ContinuousLinearMap.mul_apply']
    rw [← p1nnE_add]; congr 1; ring
  have h1 : ‖iteratedFDeriv ℝ j (L ∘ (fun w : ℂ => p1nnE (w - z))) z‖ ≤
      ‖L‖ * ‖iteratedFDeriv ℝ j (fun w : ℂ => p1nnE (w - z)) z‖ :=
    L.norm_iteratedFDeriv_comp_left hf.contDiffAt (by exact_mod_cast le_top)
  rw [iteratedFDeriv_comp_sub, sub_self] at h1
  have hL : ‖L‖ ≤ Real.exp (-2 * Real.pi * z.re) :=
    (ContinuousLinearMap.opNorm_mul_apply_le _ _ _).trans (p1nn_norm_E z).le
  calc ‖iteratedFDeriv ℝ j p1nnE z‖
      = ‖iteratedFDeriv ℝ j (L ∘ (fun w : ℂ => p1nnE (w - z))) z‖ := by rw [← heq]
    _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ j p1nnE 0‖ := h1
    _ ≤ Real.exp (-2 * Real.pi * z.re) * ‖iteratedFDeriv ℝ j p1nnE 0‖ :=
        mul_le_mul_of_nonneg_right hL (norm_nonneg _)
    _ = _ := mul_comm _ _

lemma p1nn_norm_E_le_one {z : ℂ} (hz : 0 ≤ z.re) : ‖p1nnE z‖ ≤ 1 := by
  rw [p1nn_norm_E, Real.exp_le_one_iff]
  nlinarith [Real.pi_pos]

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- `g(u) = log(1 + u)/2π` is smooth on `|u| < 1`. -/
lemma p1nn_logG_contDiffOn :
    ContDiffOn ℝ ∞ (fun u : ℂ => Complex.log (1 + u) / (2 * Real.pi)) (ball (0 : ℂ) 1) := by
  intro u hu
  have hs : 1 + u ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_of_norm_lt_one (by simpa using hu)
  have hlog : ContDiffAt ℝ ∞ Complex.log (1 + u) :=
    (Complex.contDiffAt_log hs).restrict_scalars ℝ
  exact ((hlog.comp u (contDiffAt_const.add contDiffAt_id)).div_const _).contDiffWithinAt

/-- **Exponential decay of all derivatives of the neck correction** (the normal form (5.5) for
`μ_q`): for `Λ` smooth on an open `O ⊇ B` with `|Λ(p) − 1| < 1/2` on `B`, the correction
`r(Λ(p), z) = log(1 + (Λ(p) − 1)E(z))/2π` decays with all derivatives on `s ≥ 0`, locally
uniformly in `p ∈ B`, in the sense of `em257_Decay`. -/
theorem p1nn_R_decay {Λ : ℂ × W → ℂ} {O B : Set (ℂ × W)} (hO : IsOpen O)
    (hΛ : ContDiffOn ℝ ∞ Λ O) (hBO : B ⊆ O) (hB : ∀ p ∈ B, ‖Λ p - 1‖ < 1 / 2) :
    em257_Decay B em257_halfP 1 (fun p z => p1nnR (Λ p) z) := by
  intro ε hε k p₀ hp₀
  have hpi := Real.pi_pos
  -- the rate `2π` dominates `ε`
  have hrate : ∀ C : ℝ, 0 ≤ C → ∀ z : ℂ, 0 ≤ z.re →
      C * Real.exp (-2 * Real.pi * z.re) ≤ C * Real.exp (-(ε * (1 * z.re))) := by
    intro C hC z hz
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
    nlinarith
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · -- `k = 0`: the bound of `p1nn_norm_R_le`
    subst hk0
    refine ⟨univ, univ_mem, 3 / (4 * Real.pi), fun p hp z hz => ?_⟩
    have hz' : 0 ≤ z.re := hz
    rw [norm_iteratedFDeriv_zero]
    have hE1 : Real.exp (-2 * Real.pi * z.re) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith
    have hl := (hB p hp.2).le
    have hR := p1nn_norm_R_le (l := Λ p) (z := z)
      (by nlinarith [Real.exp_pos (-2 * Real.pi * z.re), norm_nonneg (Λ p - 1)])
    refine le_trans ?_ (hrate _ (by positivity) z hz')
    calc ‖p1nnR (Λ p) z‖ ≤ 3 / (4 * Real.pi) * ‖Λ p - 1‖ * Real.exp (-2 * Real.pi * z.re) := hR
      _ ≤ 3 / (4 * Real.pi) * 1 * Real.exp (-2 * Real.pi * z.re) := by
          gcongr; linarith
      _ = _ := by ring
  -- `k ≥ 1`
  set ν : ℂ × W → ℂ := fun p => Λ p - 1 with hν_def
  have hν : ContDiffOn ℝ ∞ ν O := hΛ.sub contDiffOn_const
  set a : ℕ → ℝ := fun i => ‖iteratedFDerivWithin ℝ i ν O p₀‖ + 1 with ha_def
  have hU : ∀ᶠ p in 𝓝 p₀, p ∈ O ∧ ∀ i ∈ Finset.range (k + 1),
      ‖iteratedFDerivWithin ℝ i ν O p‖ < a i := by
    refine (hO.eventually_mem (hBO hp₀)).and ?_
    rw [Filter.eventually_all_finset]
    intro i _
    have hc := (hν.continuousOn_iteratedFDerivWithin (m := i) (by exact_mod_cast le_top)
      hO.uniqueDiffOn).continuousAt (hO.mem_nhds (hBO hp₀))
    exact hc.norm.eventually_lt continuousAt_const (lt_add_one _)
  set c : ℕ → ℝ := fun j => ‖iteratedFDeriv ℝ j p1nnE 0‖ with hc_def
  set Mf : ℕ → ℝ := fun n => ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * a i * c (n - i)
    with hMf_def
  have ha0 : ∀ i, 0 ≤ a i := fun i => by positivity
  have hc0 : ∀ j, 0 ≤ c j := fun j => norm_nonneg _
  have hMf0 : ∀ n, 0 ≤ Mf n := fun n =>
    Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by positivity) (ha0 i)) (hc0 _)
  set M' : ℝ := 1 + ∑ i ∈ Finset.range (k + 1), Mf i with hM'_def
  have hM'1 : 1 ≤ M' := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.range (k + 1)) => hMf0 i
    linarith
  have hMfM' : ∀ i ≤ k, Mf i ≤ M' := by
    intro i hi
    have := Finset.single_le_sum (fun j (_ : j ∈ Finset.range (k + 1)) => hMf0 j)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    linarith
  -- the outer function
  set g : ℂ → ℂ := fun u => Complex.log (1 + u) / (2 * Real.pi) with hg_def
  set t : Set ℂ := ball (0 : ℂ) 1 with ht_def
  have hg : ContDiffOn ℝ ∞ g t := p1nn_logG_contDiffOn
  have hK : IsCompact (closedBall (0 : ℂ) (1 / 2)) := isCompact_closedBall _ _
  have hKt : closedBall (0 : ℂ) (1 / 2) ⊆ t := closedBall_subset_ball (by norm_num)
  have hCg : ∀ i : ℕ, ∃ C : ℝ, ∀ u ∈ closedBall (0 : ℂ) (1 / 2),
      ‖iteratedFDerivWithin ℝ i g t u‖ ≤ C := by
    intro i
    exact hK.exists_bound_of_continuousOn ((hg.continuousOn_iteratedFDerivWithin
      (m := i) (by exact_mod_cast le_top) isOpen_ball.uniqueDiffOn).mono hKt)
  choose Cg hCg using hCg
  set C : ℝ := ∑ i ∈ Finset.range (k + 1), |Cg i| with hC_def
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ => abs_nonneg _
  -- the inner function and its domain
  set ψ : (ℂ × W) × ℂ → ℂ := fun x => ν x.1 * p1nnE x.2 with hψ_def
  have hψc : ContinuousOn ψ (Prod.fst ⁻¹' O) :=
    (hν.continuousOn.comp continuous_fst.continuousOn (fun x hx => hx)).mul
      (p1nnE_contDiff.continuous.comp continuous_snd).continuousOn
  set s : Set ((ℂ × W) × ℂ) := Prod.fst ⁻¹' O ∩ ψ ⁻¹' t with hs_def
  have hsO : IsOpen s := hψc.isOpen_inter_preimage (hO.preimage continuous_fst) isOpen_ball
  have hA : ContDiffOn ℝ ∞ (fun x : (ℂ × W) × ℂ => ν x.1) s :=
    hν.comp contDiff_fst.contDiffOn (fun x hx => hx.1)
  have hEs : ContDiffOn ℝ ∞ (fun x : (ℂ × W) × ℂ => p1nnE x.2) s :=
    (p1nnE_contDiff.comp contDiff_snd).contDiffOn
  have hψ : ContDiffOn ℝ ∞ ψ s := hA.mul hEs
  have hst : MapsTo ψ s t := fun x hx => hx.2
  have hF : (fun q : (ℂ × W) × ℂ => p1nnR (Λ q.1) q.2) = g ∘ ψ := by
    funext x; rfl
  have hfst : ‖ContinuousLinearMap.fst ℝ (ℂ × W) ℂ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simpa using norm_fst_le x
  have hsnd : ‖ContinuousLinearMap.snd ℝ (ℂ × W) ℂ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simpa using norm_snd_le x
  refine ⟨{p | p ∈ O ∧ ∀ i ∈ Finset.range (k + 1), ‖iteratedFDerivWithin ℝ i ν O p‖ < a i},
    hU, k.factorial * C * M' ^ k, fun p hp z hz => ?_⟩
  have hz' : 0 ≤ z.re := hz
  obtain ⟨⟨hpO, hpa⟩, hpB⟩ := hp
  set ex : ℝ := Real.exp (-2 * Real.pi * z.re) with hex_def
  have hex0 : 0 < ex := Real.exp_pos _
  have hE1 : ‖p1nnE z‖ ≤ 1 := p1nn_norm_E_le_one hz'
  have hψx : ‖ψ (p, z)‖ ≤ 1 / 2 := by
    simp only [hψ_def, norm_mul]
    nlinarith [hB p hpB, norm_nonneg (p1nnE z), norm_nonneg (ν p)]
  have hx : (p, z) ∈ s := ⟨hpO, by simp only [mem_preimage, ht_def, mem_ball_zero_iff]; linarith⟩
  -- derivatives of the two factors of `ψ`
  have hAb : ∀ i ≤ k, ‖iteratedFDerivWithin ℝ i (fun x : (ℂ × W) × ℂ => ν x.1) s (p, z)‖ ≤
      a i := by
    intro i hi
    rw [iteratedFDerivWithin_of_isOpen i hsO hx,
      ← iteratedFDerivWithin_of_isOpen i (hO.preimage continuous_fst) (show (p, z) ∈
        Prod.fst ⁻¹' O from hpO)]
    have := (ContinuousLinearMap.fst ℝ (ℂ × W) ℂ).iteratedFDerivWithin_comp_right hν
      hO.uniqueDiffOn (hO.preimage continuous_fst).uniqueDiffOn (x := (p, z)) hpO
      (i := i) (by exact_mod_cast le_top)
    refine le_trans (le_of_eq (congrArg norm this)) ?_
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hprod : ∏ _j : Fin i, ‖ContinuousLinearMap.fst ℝ (ℂ × W) ℂ‖ ≤ 1 :=
      Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => hfst
    calc ‖iteratedFDerivWithin ℝ i ν O p‖ * ∏ _j : Fin i,
          ‖ContinuousLinearMap.fst ℝ (ℂ × W) ℂ‖
        ≤ ‖iteratedFDerivWithin ℝ i ν O p‖ * 1 :=
          mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      _ ≤ a i := by
          rw [mul_one]
          exact (hpa i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))).le
  have hEb : ∀ j, ‖iteratedFDerivWithin ℝ j (fun x : (ℂ × W) × ℂ => p1nnE x.2) s (p, z)‖ ≤
      c j * ex := by
    intro j
    rw [iteratedFDerivWithin_of_isOpen j hsO hx]
    have := (ContinuousLinearMap.snd ℝ (ℂ × W) ℂ).iteratedFDeriv_comp_right
      (f := p1nnE) p1nnE_contDiff (p, z) (i := j) (by exact_mod_cast le_top)
    refine le_trans (le_of_eq (congrArg norm this)) ?_
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hprod : ∏ _j : Fin j, ‖ContinuousLinearMap.snd ℝ (ℂ × W) ℂ‖ ≤ 1 :=
      Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => hsnd
    calc ‖iteratedFDeriv ℝ j p1nnE z‖ * ∏ _j : Fin j, ‖ContinuousLinearMap.snd ℝ (ℂ × W) ℂ‖
        ≤ ‖iteratedFDeriv ℝ j p1nnE z‖ * 1 :=
          mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      _ ≤ c j * ex := by rw [mul_one]; exact p1nn_norm_iteratedFDeriv_E j z
  -- derivatives of `ψ`
  have hψb : ∀ i ≤ k, ‖iteratedFDerivWithin ℝ i ψ s (p, z)‖ ≤ Mf i * ex := by
    intro i hi
    refine (norm_iteratedFDerivWithin_mul_le hA hEs hsO.uniqueDiffOn hx
      (by exact_mod_cast le_top)).trans ?_
    rw [hMf_def, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    calc (i.choose j : ℝ) * ‖iteratedFDerivWithin ℝ j (fun x : (ℂ × W) × ℂ => ν x.1) s (p, z)‖ *
          ‖iteratedFDerivWithin ℝ (i - j) (fun x : (ℂ × W) × ℂ => p1nnE x.2) s (p, z)‖
        ≤ (i.choose j : ℝ) * a j * (c (i - j) * ex) := by
          gcongr
          · exact hAb j (hj'.trans hi)
          · exact hEb _
      _ = (i.choose j : ℝ) * a j * c (i - j) * ex := by ring
  -- Faà di Bruno
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hkpos.ne'
  set D : ℝ := M' * Real.exp (-2 * Real.pi * z.re / k) with hD_def
  have hD : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDerivWithin ℝ i ψ s (p, z)‖ ≤ D ^ i := by
    intro i hi1 hik
    refine (hψb i hik).trans ?_
    rw [hD_def, mul_pow, ← Real.exp_nat_mul]
    have h1 : Mf i ≤ M' ^ i :=
      (hMfM' i hik).trans (le_self_pow₀ hM'1 (by omega))
    have h2 : ex ≤ Real.exp (i * (-2 * Real.pi * z.re / k)) := by
      rw [hex_def, Real.exp_le_exp]
      have hik' : (i : ℝ) ≤ k := by exact_mod_cast hik
      have hkp : (0 : ℝ) < k := by exact_mod_cast hkpos
      rw [mul_div_assoc', le_div_iff₀ hkp]
      nlinarith [mul_nonneg hpi.le hz']
    exact mul_le_mul h1 h2 hex0.le (by positivity)
  have hCb : ∀ i, i ≤ k → ‖iteratedFDerivWithin ℝ i g t (ψ (p, z))‖ ≤ C := by
    intro i hi
    refine (hCg i _ (mem_closedBall_zero_iff.2 hψx)).trans ((le_abs_self _).trans ?_)
    exact Finset.single_le_sum (f := fun i => |Cg i|) (fun j _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  have hFdB := norm_iteratedFDerivWithin_comp_le hg hψ (n := k) (by exact_mod_cast le_top)
    isOpen_ball.uniqueDiffOn hsO.uniqueDiffOn hst hx hCb hD
  have hDk : D ^ k = M' ^ k * ex := by
    rw [hD_def, mul_pow, ← Real.exp_nat_mul, hex_def]
    congr 2
    field_simp
  rw [hF, ← iteratedFDerivWithin_of_isOpen k hsO hx]
  refine hFdB.trans ?_
  rw [hDk, ← mul_assoc]
  exact hrate _ (by positivity) z hz'

/-- **Witness for `p1nn_R_decay`**: its hypotheses hold for `Λ = 1` (where `r = 0`) and, for
any `Λ` smooth on all of `ℂ × W`, with `O = B = {p | |Λ(p) − 1| < 1/2}`. -/
theorem p1nn_R_decay_witness :
    (IsOpen (univ : Set (ℂ × W)) ∧ ContDiffOn ℝ ∞ (fun _ : ℂ × W => (1 : ℂ)) univ ∧
      ∀ p ∈ (univ : Set (ℂ × W)), ‖(fun _ : ℂ × W => (1 : ℂ)) p - 1‖ < 1 / 2) ∧
    ∀ Λ : ℂ × W → ℂ, ContDiff ℝ ∞ Λ →
      IsOpen {p | ‖Λ p - 1‖ < 1 / 2} ∧ ContDiffOn ℝ ∞ Λ {p | ‖Λ p - 1‖ < 1 / 2} ∧
        ∀ p ∈ {p | ‖Λ p - 1‖ < 1 / 2}, ‖Λ p - 1‖ < 1 / 2 := by
  refine ⟨⟨isOpen_univ, contDiffOn_const, fun p _ => by norm_num⟩, fun Λ hΛ =>
    ⟨isOpen_lt (hΛ.continuous.sub continuous_const).norm continuous_const, hΛ.contDiffOn,
      fun p hp => hp⟩⟩

end Decay

end GWMemoir
