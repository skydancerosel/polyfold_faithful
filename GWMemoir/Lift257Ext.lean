import GWMemoir.Pull257Wit
import GWMemoir.Embed257Class

/-!
# Theorem 2.57: lifts of the normal form (5.5) to the whole cylinder

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57 (p. 58),
and Appendix 5.1: the normal form (5.4)–(5.5) and the hypotheses of Theorem 5.1.

`GWMemoir.Neck.Trans257.memoir_theorem_2_57_of_lifts` proves Theorem 2.57 for families with lifts
`Ψ^±` of `φ^±` to the whole cylinder satisfying the hypotheses of Theorem 5.1
(`pull257_Lifts`).  This file builds the lifts for families in the normal form
`em257_NormalForm` (formulas (5.4)–(5.5)).

**The lifts.**  In the normal form, `φ^± = id + d^± + r^±` on the windows of (5.4), with
`r^± : ℂ × W → ℂ → ℂ` jointly smooth on all of `(ℂ × W) × ℂ`; only the values of `r^±` on the
closed half-planes are determined by `φ`.  The lift is the same formula on the whole plane,
written in real coordinates,

  `Ψ^±(p, x) = x + d^±(p) + r^±(p)(s + it)`,  `x = (s, t)`.

**The hypotheses** (`lift257_Ext`), besides `em257_NormalForm`:
* `d^±` is smooth on all of `ℂ × W`.  The memoir's disc `D_ε` is closed and `d` is smooth there;
  `em257_NormalForm` asks smoothness on the open domain only.
* The remainder vanishes beyond the boundary circle: `r⁺(p)(z) = 0` for `Re z < -S`, and
  `r⁻(p)(z) = 0` for `Re z > S`.  This is the cut-off extension to `id + d`.
* The remainder, in real coordinates, has Lipschitz constant at most `q₀ = min (1/8) ε₀` on the
  whole plane (`ε₀` as in `pull257_ε₀`).

The decay of `r` on the half-plane (`em257_Decay`), together with these, gives the hypotheses of
Theorem 5.1 for `Ψ^±` (`c51_NormalForm`):
* bounded derivatives of all orders, locally uniformly in `p` (`lift257_bdd_of`): from the decay
  on the half-plane, from compactness on the collar `-S ≤ s ≤ 0`, and from vanishing beyond it;
* `D_x r → 0` as `|s| → ∞`, locally uniformly in `p`: from the decay of the first derivative;
* injectivity modulo `ℤ(0,1)` and invertibility of the derivative: from the Lipschitz bound.

`Ψ⁺` maps `{s > 0}` into `{s > 0}` because `φ⁺` maps the closed half-plane into itself
(`extP_maps` at `s = 0`) and the Lipschitz bound is less than `1`; the same on the `-` side.

**About the Lipschitz bound.**  With the embeddings defined on all of `Z_a` (`h = 0`, the reading
of `tr257_Data`), the setup (1)–(3) of the memoir gives no control of `r` near the boundary circle
`s = 0`, and an extension past `s = 0` with the hypotheses of Theorem 5.1 needs some such control.
For data on `Z_a(-h)` with `h` large, as in the memoir's (2), the decay of `r` gives it on
`s ≥ h`.  The file `GWMemoir/Lift257Cut.lean` derives the hypotheses of this file from a
`C¹`-smallness of `r` on `s ≥ -1`, by a cut-off.

## Main results

* `lift257_Ext`: the hypotheses (a named proposition about the data).
* `lift257_nfσ`: the real form of such a remainder is a `c51_NormalForm` (Theorem 5.1).
* **`lift257_lifts`**: `lift257_Ext` gives `pull257_Lifts` with the lifts `lift257_Ψ`.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck.Trans257

/-! ## 1. Real coordinates -/

section Real

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- `(s, t) ↦ s + it`. -/
def lift257_toC : ℝ × ℝ →L[ℝ] ℂ := (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)

lemma lift257_toC_apply (x : ℝ × ℝ) : lift257_toC x = (x.1 : ℂ) + (x.2 : ℂ) * Complex.I :=
  Complex.equivRealProdCLM_symm_apply x

@[simp] lemma lift257_toC_re (x : ℝ × ℝ) : (lift257_toC x).re = x.1 := by
  simp [lift257_toC_apply]

@[simp] lemma lift257_toC_im (x : ℝ × ℝ) : (lift257_toC x).im = x.2 := by
  simp [lift257_toC_apply]

/-- `(p, x) ↦ (p, s + it)`. -/
def lift257_L : (ℂ × W) × (ℝ × ℝ) →L[ℝ] (ℂ × W) × ℂ :=
  (ContinuousLinearMap.fst ℝ (ℂ × W) (ℝ × ℝ)).prod
    (lift257_toC.comp (ContinuousLinearMap.snd ℝ (ℂ × W) (ℝ × ℝ)))

lemma lift257_L_apply (q : (ℂ × W) × (ℝ × ℝ)) : lift257_L q = (q.1, lift257_toC q.2) := rfl

/-- The constant `d(p)` in real coordinates. -/
def lift257_vecD (d : ℂ × W → ℂ) (p : ℂ × W) : ℝ × ℝ := pull257_vec (d p)

/-- The remainder `r(p)(s + it)` in real coordinates. -/
def lift257_vecR (r : ℂ × W → ℂ → ℂ) (q : (ℂ × W) × (ℝ × ℝ)) : ℝ × ℝ :=
  pull257_vec (r q.1 (lift257_toC q.2))

/-- **The lift** `Ψ(p, x) = x + d(p) + r(p)(s + it)`. -/
abbrev lift257_Ψ (d : ℂ × W → ℂ) (r : ℂ × W → ℂ → ℂ) : (ℂ × W) × (ℝ × ℝ) → ℝ × ℝ :=
  GWMemoir.Comp51.c51_nf (lift257_vecD d) (lift257_vecR r)

lemma lift257_vec_eq : pull257_vec = ⇑(Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) := by
  funext u; simp [pull257_vec]

lemma lift257_vecR_eq (r : ℂ × W → ℂ → ℂ) :
    lift257_vecR r = (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) ∘
      ((fun q : (ℂ × W) × ℂ => r q.1 q.2) ∘ lift257_L) := by
  funext q; simp [lift257_vecR, lift257_L_apply, lift257_vec_eq]

variable {r : ℂ × W → ℂ → ℂ} {d : ℂ × W → ℂ}

lemma lift257_contDiff_vecR (hr : ContDiff ℝ ∞ fun q : (ℂ × W) × ℂ => r q.1 q.2) :
    ContDiff ℝ ∞ (lift257_vecR r) := by
  rw [lift257_vecR_eq]
  exact (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).contDiff.comp
    (hr.comp (ContinuousLinearMap.contDiff (lift257_L (W := W))))

lemma lift257_contDiff_vecD (hd : ContDiff ℝ ∞ d) : ContDiff ℝ ∞ (lift257_vecD d) :=
  pull257_contDiff_vec.comp hd

lemma lift257_vecR_per (hper : ∀ p z, r p (z + Complex.I) = r p z) (p : ℂ × W) (s t : ℝ) :
    lift257_vecR r (p, (s, t + 1)) = lift257_vecR r (p, (s, t)) := by
  simp only [lift257_vecR, lift257_toC_apply]
  rw [show ((s : ℂ) + ((t + 1 : ℝ) : ℂ) * Complex.I) = ((s : ℂ) + (t : ℂ) * Complex.I) +
    Complex.I by push_cast; ring, hper]

/-- **Iterated derivatives in real and in complex coordinates.** -/
lemma lift257_iter_le (hr : ContDiff ℝ ∞ fun q : (ℂ × W) × ℂ => r q.1 q.2) (n : ℕ)
    (q : (ℂ × W) × (ℝ × ℝ)) :
    ‖iteratedFDeriv ℝ n (lift257_vecR r) q‖ ≤
      ‖(Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)‖ *
        (‖iteratedFDeriv ℝ n (fun q : (ℂ × W) × ℂ => r q.1 q.2) (q.1, lift257_toC q.2)‖ *
          ‖(lift257_L : (ℂ × W) × (ℝ × ℝ) →L[ℝ] (ℂ × W) × ℂ)‖ ^ n) := by
  rw [lift257_vecR_eq, ContinuousLinearMap.iteratedFDeriv_comp_left _
    (hr.comp (ContinuousLinearMap.contDiff (lift257_L (W := W)))).contDiffAt
    (GWMemoir.Comp51.le_inf_nat n)]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [lift257_L.iteratedFDeriv_comp_right hr q (GWMemoir.Comp51.le_inf_nat n)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, lift257_L_apply]

/-- The derivative in `x` is bounded by the full derivative. -/
lemma lift257_norm_slice_le {G : (ℂ × W) × (ℝ × ℝ) → ℝ × ℝ} (hG : ContDiff ℝ ∞ G)
    (z : (ℂ × W) × (ℝ × ℝ)) :
    ‖_root_.fderiv ℝ (fun y => G (z.1, y)) z.2‖ ≤ ‖_root_.fderiv ℝ G z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
  rw [GWMemoir.Comp51.c51_fderiv_slice hG z w]
  refine ((_root_.fderiv ℝ G z).le_opNorm _).trans (le_of_eq ?_)
  congr 1
  simp [Prod.norm_def]

end Real

/-! ## 2. Bounded derivatives -/

section Bdd

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Bounded derivatives from three regions**: bounds on a set `A`, vanishing on an open set `O`,
and the rest inside `|s| ≤ T`, where periodicity and compactness give a bound. -/
lemma lift257_bdd_of {B : Set (ℂ × W)} {G : (ℂ × W) × (ℝ × ℝ) → ℝ × ℝ} (hG : ContDiff ℝ ∞ G)
    (hper : ∀ p s t, G (p, (s, t + 1)) = G (p, (s, t))) {A O : Set (ℝ × ℝ)} (hO : IsOpen O)
    {T : ℝ} (hcov : ∀ x, x ∉ A → x ∉ O → |x.1| ≤ T)
    (hA : ∀ n : ℕ, ∀ p₀ ∈ B, ∃ C, ∀ᶠ p in 𝓝 p₀, ∀ x ∈ A, ‖iteratedFDeriv ℝ n G (p, x)‖ ≤ C)
    (hvan : ∀ p, ∀ x ∈ O, G (p, x) = 0) : GWMemoir.Comp51.c51_Bdd B G := by
  intro n p₀ hp₀
  obtain ⟨C₁, h₁⟩ := hA n p₀ hp₀
  have hper' : ∀ z, iteratedFDeriv ℝ n G (z + ((0 : ℂ × W), ((0 : ℝ), (1 : ℝ)))) =
      iteratedFDeriv ℝ n G z := by
    intro z
    have e : (fun w => G (w + ((0 : ℂ × W), ((0 : ℝ), (1 : ℝ))))) = G := by
      funext w
      obtain ⟨p, s, t⟩ := w
      simpa using hper p s t
    rw [← iteratedFDeriv_comp_add_right, e]
  have hz : ∀ p, ∀ x ∈ O, iteratedFDeriv ℝ n G (p, x) = 0 := by
    intro p x hx
    have ho : IsOpen {z : (ℂ × W) × (ℝ × ℝ) | z.2 ∈ O} := hO.preimage continuous_snd
    have hev : G =ᶠ[𝓝 (p, x)] fun _ => 0 := by
      filter_upwards [ho.mem_nhds hx] with z hz using hvan z.1 z.2 hz
    rw [(hev.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_fun_zero]
    rfl
  have hc : IsCompact (Metric.closedBall p₀ 1 ×ˢ (Icc (-T) T ×ˢ Icc (0 : ℝ) 1)) :=
    (isCompact_closedBall p₀ 1).prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨C₂, h₂⟩ := hc.exists_bound_of_continuousOn
    (hG.continuous_iteratedFDeriv (GWMemoir.Comp51.le_inf_nat n)).continuousOn
  refine ⟨max C₁ (max C₂ 0), ?_⟩
  filter_upwards [h₁, Metric.ball_mem_nhds p₀ one_pos] with p hp hpb x
  by_cases hxA : x ∈ A
  · exact (hp x hxA).trans (le_max_left _ _)
  by_cases hxO : x ∈ O
  · rw [hz p x hxO, norm_zero]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hT := abs_le.1 (hcov x hxA hxO)
  have hP : Function.Periodic (iteratedFDeriv ℝ n G) ((0 : ℂ × W), ((0 : ℝ), (1 : ℝ))) := hper'
  have e : iteratedFDeriv ℝ n G (p, x) = iteratedFDeriv ℝ n G (p, (x.1, Int.fract x.2)) := by
    have := hP.zsmul ⌊x.2⌋ (p, (x.1, Int.fract x.2))
    rw [← this]
    congr 1
    ext <;> simp [Int.fract_add_floor]
  rw [e]
  exact (h₂ _ ⟨Metric.ball_subset_closedBall hpb, ⟨hT.1, hT.2⟩, Int.fract_nonneg _,
    (Int.fract_lt_one _).le⟩).trans ((le_max_left _ _).trans (le_max_right _ _))

end Bdd

/-! ## 3. The hypotheses of Theorem 5.1 -/

section NF

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The Lipschitz bound `q₀ = min (1/8) ε₀`. -/
def lift257_q : ℝ := min (1 / 8) pull257_ε₀

lemma lift257_q_nonneg : 0 ≤ lift257_q := le_min (by norm_num) pull257_ε₀_pos.le

lemma lift257_q_le : lift257_q ≤ 1 / 8 := min_le_left _ _

variable {B : Set (ℂ × W)} {d : ℂ × W → ℂ} {r : ℂ × W → ℂ → ℂ}

/-- Injectivity modulo `ℤ(0,1)` from the Lipschitz bound. -/
lemma lift257_inj (hper : ∀ p z, r p (z + Complex.I) = r p z) {p : ℂ × W}
    (hlip : ∀ x y, ‖lift257_vecR r (p, x) - lift257_vecR r (p, y)‖ ≤ lift257_q * ‖x - y‖) :
    GWMemoir.Comp51.c51_InjMod fun x =>
      GWMemoir.Comp51.c51_nf (lift257_vecD d) (lift257_vecR r) (p, x) := by
  intro x y k h
  refine ⟨k, ?_⟩
  set R := lift257_vecR r
  set dd := lift257_vecD d
  have hP : Function.Periodic (fun x => R (p, x)) ((0 : ℝ), (1 : ℝ)) := fun x => by
    obtain ⟨s, t⟩ := x; simpa using lift257_vecR_per hper p s t
  have e : (k : ℤ) • ((0 : ℝ), (1 : ℝ)) = (0, (k : ℝ)) := by ext <;> simp
  have hy : R (p, y + (0, (k : ℝ))) = R (p, y) := by
    have := hP.zsmul k y
    rw [e] at this
    exact this
  have h' : x + dd p + R (p, x) = y + dd p + R (p, y) + (0, (k : ℝ)) := h
  have h2 : x - (y + (0, (k : ℝ))) = R (p, y + (0, (k : ℝ))) - R (p, x) := by
    rw [hy]
    have := congrArg (fun v => v - (dd p + R (p, x)) - (y + (0, (k : ℝ)))) h'
    rw [show x + dd p + R (p, x) - (dd p + R (p, x)) - (y + (0, (k : ℝ))) =
      x - (y + (0, (k : ℝ))) by abel] at this
    rw [this]
    abel
  have h3 : ‖x - (y + (0, (k : ℝ)))‖ ≤ (1 / 8) * ‖x - (y + (0, (k : ℝ)))‖ :=
    calc ‖x - (y + (0, (k : ℝ)))‖ = ‖R (p, y + (0, (k : ℝ))) - R (p, x)‖ := by rw [h2]
      _ ≤ lift257_q * ‖y + (0, (k : ℝ)) - x‖ := hlip _ _
      _ ≤ _ := by
        rw [norm_sub_rev (y + _) x]
        exact mul_le_mul_of_nonneg_right lift257_q_le (norm_nonneg _)
  exact sub_eq_zero.1 (pull257_eq_of_le2 (by norm_num) h3)

/-- The derivative is invertible, from the Lipschitz bound. -/
lemma lift257_det_ne (hr : ContDiff ℝ ∞ fun q : (ℂ × W) × ℂ => r q.1 q.2) {p : ℂ × W}
    (hlip : ∀ x y, ‖lift257_vecR r (p, x) - lift257_vecR r (p, y)‖ ≤ lift257_q * ‖x - y‖)
    (x : ℝ × ℝ) :
    (_root_.fderiv ℝ (fun y => GWMemoir.Comp51.c51_nf (lift257_vecD d) (lift257_vecR r) (p, y))
      x).det ≠ 0 := by
  rw [GWMemoir.Comp51.c51_fderiv_nf_slice (lift257_contDiff_vecR hr) p x]
  have hL : LipschitzWith lift257_q.toNNReal (fun y => lift257_vecR r (p, y)) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ lift257_q_nonneg]
      exact hlip x y
  have hA := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hL
  rw [Real.coe_toNNReal _ lift257_q_nonneg] at hA
  have := pull257_det _ (hA.trans (min_le_right _ _))
  intro h0
  rw [h0, abs_zero] at this
  norm_num at this

/-- **The real form of a remainder is a normal form of Theorem 5.1** (`c51_NormalForm`), on the
side `σ = 1` (`+`) or `σ = -1` (`-`): from the decay on the half-plane `σ s ≥ 0`, vanishing for
`σ s < -S`, and the Lipschitz bound. -/
theorem lift257_nfσ (hB : IsOpen B) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hd : ContDiff ℝ ∞ d)
    (hr : ContDiff ℝ ∞ fun q : (ℂ × W) × ℂ => r q.1 q.2)
    (hper : ∀ p z, r p (z + Complex.I) = r p z)
    (hdec : em257_Decay B {z | 0 ≤ σ * z.re} σ r) {S : ℝ}
    (hvan : ∀ p z, σ * z.re < -S → r p z = 0)
    (hlip : ∀ p ∈ B, ∀ x y, ‖lift257_vecR r (p, x) - lift257_vecR r (p, y)‖ ≤
      lift257_q * ‖x - y‖) :
    GWMemoir.Comp51.c51_NormalForm B (lift257_vecD d) (lift257_vecR r) := by
  have hG := lift257_contDiff_vecR hr
  have hσa : ∀ u : ℝ, |σ * u| = |u| := fun u => by
    rcases hσ with rfl | rfl <;> simp [abs_neg]
  have hO : IsOpen {x : ℝ × ℝ | σ * x.1 < -S} :=
    isOpen_lt (continuous_const.mul continuous_fst) continuous_const
  have hvan' : ∀ p, ∀ x ∈ {x : ℝ × ℝ | σ * x.1 < -S}, lift257_vecR r (p, x) = 0 := by
    intro p x hx
    have : r p (lift257_toC x) = 0 := hvan p _ (by simpa using hx)
    simp [lift257_vecR, this, pull257_vec_zero]
  set Kv := ‖(Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)‖
  set KL := ‖(lift257_L : (ℂ × W) × (ℝ × ℝ) →L[ℝ] (ℂ × W) × ℂ)‖
  refine
    { isOpen := hB
      smooth_d := lift257_contDiff_vecD hd
      smooth_r := hG
      per_r := lift257_vecR_per hper
      bdd_r := ?_
      decay := ?_
      inj := fun p hp => lift257_inj hper (hlip p hp)
      det_ne := fun p hp x => lift257_det_ne hr (hlip p hp) x }
  · refine lift257_bdd_of hG (lift257_vecR_per hper) (A := {x | 0 ≤ σ * x.1}) hO (T := |S|)
      (fun x hxA hxO => ?_) (fun n p₀ hp₀ => ?_) hvan'
    · simp only [mem_ofPred_eq, not_le, not_lt] at hxA hxO
      rw [← hσa]
      exact abs_le.2 ⟨by linarith [le_abs_self S], by linarith [le_abs_self S]⟩
    · obtain ⟨U, hU, C, hC⟩ := hdec 0 (by positivity) n p₀ hp₀
      refine ⟨Kv * (C * KL ^ n), ?_⟩
      filter_upwards [inter_mem hU (hB.mem_nhds hp₀)] with p hp x hx
      refine (lift257_iter_le hr n (p, x)).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity))
          (norm_nonneg _))
      have := hC p hp (lift257_toC x) (by simpa using hx)
      simpa using this
  · intro p₀ hp₀ ε hε
    obtain ⟨U, hU, C, hC⟩ := hdec 1 (by linarith [Real.pi_gt_three]) 1 p₀ hp₀
    set K₀ := Kv * (|C| * KL)
    have hK₀ : 0 ≤ K₀ := by positivity
    refine ⟨max |S| (Real.log ((K₀ + 1) / ε)), ?_⟩
    filter_upwards [inter_mem hU (hB.mem_nhds hp₀)] with p hp x hx
    have hx' : max |S| (Real.log ((K₀ + 1) / ε)) < |σ * x.1| := by rw [hσa]; exact hx
    by_cases hs : 0 ≤ σ * x.1
    · rw [abs_of_nonneg hs] at hx'
      have hlog : Real.log ((K₀ + 1) / ε) < σ * x.1 := (le_max_right _ _).trans_lt hx'
      have h1 := hC p hp (lift257_toC x) (by simpa using hs)
      simp only [lift257_toC_re, one_mul] at h1
      have h2 : ‖iteratedFDeriv ℝ 1 (lift257_vecR r) (p, x)‖ ≤ K₀ * Real.exp (-(σ * x.1)) := by
        refine (lift257_iter_le hr 1 (p, x)).trans ?_
        rw [pow_one]
        calc Kv * (‖iteratedFDeriv ℝ 1 (fun q : (ℂ × W) × ℂ => r q.1 q.2)
              ((p, x).1, lift257_toC (p, x).2)‖ * KL)
            ≤ Kv * ((|C| * Real.exp (-(σ * x.1))) * KL) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (h1.trans ?_) (norm_nonneg _)) (norm_nonneg _)
              exact mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
          _ = K₀ * Real.exp (-(σ * x.1)) := by simp only [K₀]; ring
      rw [norm_iteratedFDeriv_one] at h2
      have h3 : Real.exp (-(σ * x.1)) ≤ ε / (K₀ + 1) := by
        have e : Real.exp (-Real.log ((K₀ + 1) / ε)) = ε / (K₀ + 1) := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
        rw [← e]
        exact Real.exp_le_exp.2 (by linarith)
      calc ‖_root_.fderiv ℝ (fun y => lift257_vecR r (p, y)) x‖
          ≤ ‖_root_.fderiv ℝ (lift257_vecR r) (p, x)‖ := lift257_norm_slice_le hG (p, x)
        _ ≤ K₀ * Real.exp (-(σ * x.1)) := h2
        _ ≤ K₀ * (ε / (K₀ + 1)) := mul_le_mul_of_nonneg_left h3 hK₀
        _ ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith)]
          nlinarith
    · push Not at hs
      rw [abs_of_neg hs] at hx'
      have hxO : σ * x.1 < -S := by
        linarith [le_abs_self S, le_max_left |S| (Real.log ((K₀ + 1) / ε))]
      have hev : (fun y => lift257_vecR r (p, y)) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hO.mem_nhds hxO] with y hy using hvan' p y hy
      rw [hev.fderiv_eq]
      simpa using hε.le

end NF

/-! ## 4. The lifts -/

section Lifts

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **The hypotheses for the lifts**: the normal form (5.4)–(5.5), with `d^±` smooth on all of
`ℂ × W`, remainders vanishing beyond the boundary circles, and the Lipschitz bound `q₀` on the
remainders in real coordinates. -/
structure lift257_Ext (D : tr257_Data W) (Δ : ℝ) (dp dm : ℂ × W → ℂ)
    (rp rm : ℂ × W → ℂ → ℂ) : Prop where
  nf : em257_NormalForm D Δ dp dm rp rm
  dp_smooth : ContDiff ℝ ∞ dp
  dm_smooth : ContDiff ℝ ∞ dm
  rp_van : ∃ S, ∀ p z, z.re < -S → rp p z = 0
  rm_van : ∃ S, ∀ p z, S < z.re → rm p z = 0
  rp_lip : ∀ p ∈ D.dom, ∀ x y : ℝ × ℝ,
    ‖lift257_vecR rp (p, x) - lift257_vecR rp (p, y)‖ ≤ lift257_q * ‖x - y‖
  rm_lip : ∀ p ∈ D.dom, ∀ x y : ℝ × ℝ,
    ‖lift257_vecR rm (p, x) - lift257_vecR rm (p, y)‖ ≤ lift257_q * ‖x - y‖

variable {D : tr257_Data W} {Δ : ℝ} {dp dm : ℂ × W → ℂ} {rp rm : ℂ × W → ℂ → ℂ}

lemma lift257_halfP_eq : em257_halfP = {z : ℂ | 0 ≤ (1 : ℝ) * z.re} := by
  ext z; simp [em257_halfP]

lemma lift257_halfM_eq : em257_halfM = {z : ℂ | 0 ≤ (-1 : ℝ) * z.re} := by
  ext z; simp [em257_halfM]

/-- The `+` lift satisfies the normal-form hypotheses of Theorem 5.1. -/
theorem lift257_Ext.nfP (hE : lift257_Ext D Δ dp dm rp rm) :
    GWMemoir.Comp51.c51_NormalForm D.dom (lift257_vecD dp) (lift257_vecR rp) := by
  obtain ⟨S, hS⟩ := hE.rp_van
  refine lift257_nfσ D.isOpen_dom (σ := 1) (Or.inl rfl) hE.dp_smooth hE.nf.rp_smooth
    hE.nf.rp_per (lift257_halfP_eq ▸ hE.nf.rp_decay) (S := S) (fun p z hz => hS p z ?_) hE.rp_lip
  linarith

/-- The `-` lift satisfies the normal-form hypotheses of Theorem 5.1. -/
theorem lift257_Ext.nfM (hE : lift257_Ext D Δ dp dm rp rm) :
    GWMemoir.Comp51.c51_NormalForm D.dom (lift257_vecD dm) (lift257_vecR rm) := by
  obtain ⟨S, hS⟩ := hE.rm_van
  refine lift257_nfσ D.isOpen_dom (σ := -1) (Or.inr rfl) hE.dm_smooth hE.nf.rm_smooth
    hE.nf.rm_per (lift257_halfM_eq ▸ hE.nf.rm_decay) (S := S) (fun p z hz => hS p z ?_) hE.rm_lip
  linarith

lemma lift257_Ψ_fst (d : ℂ × W → ℂ) (r : ℂ × W → ℂ → ℂ) (p : ℂ × W) (x : ℝ × ℝ) :
    (lift257_Ψ d r (p, x)).1 = (lift257_toC x + d p + r p (lift257_toC x)).re := by
  simp [GWMemoir.Comp51.c51_nf, lift257_vecD, lift257_vecR, pull257_vec]

lemma lift257_Ψ_eq (d : ℂ × W → ℂ) (r : ℂ × W → ℂ → ℂ) (p : ℂ × W) (x : ℝ × ℝ) :
    lift257_Ψ d r (p, x) = pull257_vec (lift257_toC x + d p + r p (lift257_toC x)) := by
  ext <;> simp [GWMemoir.Comp51.c51_nf, lift257_vecD, lift257_vecR, pull257_vec]

/-- `Ψ⁺` maps `{s > 0}` into `{s > 0}`. -/
lemma lift257_Ext.pos (hE : lift257_Ext D Δ dp dm rp rm) {p : ℂ × W} (hp : p ∈ D.dom)
    {x : ℝ × ℝ} (hx : 0 < x.1) : 0 < (lift257_Ψ dp rp (p, x)).1 := by
  have h0 := hE.nf.extP_maps p hp (lift257_toC (0, x.2)) (by simp [em257_halfP])
  have hl := hE.rp_lip p hp x (0, x.2)
  have hn : ‖x - ((0 : ℝ), x.2)‖ = x.1 := by
    simp [Prod.norm_def, abs_of_pos hx, hx.le]
  rw [hn] at hl
  have hfst := GWMemoir.Comp51.abs_fst_le_norm'
    (lift257_vecR rp (p, x) - lift257_vecR rp (p, (0, x.2)))
  simp only [Prod.fst_sub, lift257_vecR, pull257_vec] at hfst
  simp only [em257_halfP, mem_ofPred_eq, Complex.add_re, lift257_toC_re] at h0
  rw [lift257_Ψ_fst]
  simp only [Complex.add_re, lift257_toC_re]
  have hq := lift257_q_le
  have hq0 := lift257_q_nonneg
  have := (abs_le.1 (hfst.trans hl)).1
  nlinarith

/-- `Ψ⁻` maps `{s < 0}` into `{s < 0}`. -/
lemma lift257_Ext.neg (hE : lift257_Ext D Δ dp dm rp rm) {p : ℂ × W} (hp : p ∈ D.dom)
    {x : ℝ × ℝ} (hx : x.1 < 0) : (lift257_Ψ dm rm (p, x)).1 < 0 := by
  have h0 := hE.nf.extM_maps p hp (lift257_toC (0, x.2)) (by simp [em257_halfM])
  have hl := hE.rm_lip p hp x (0, x.2)
  have hn : ‖x - ((0 : ℝ), x.2)‖ = -x.1 := by
    simp [Prod.norm_def, abs_of_neg hx, hx.le]
  rw [hn] at hl
  have hfst := GWMemoir.Comp51.abs_fst_le_norm'
    (lift257_vecR rm (p, x) - lift257_vecR rm (p, (0, x.2)))
  simp only [Prod.fst_sub, lift257_vecR, pull257_vec] at hfst
  simp only [em257_halfM, mem_ofPred_eq, Complex.add_re, lift257_toC_re] at h0
  rw [lift257_Ψ_fst]
  simp only [Complex.add_re, lift257_toC_re]
  have hq := lift257_q_le
  have hq0 := lift257_q_nonneg
  have := (abs_le.1 (hfst.trans hl)).2
  nlinarith

/-- **The lifts of the normal form**: `Ψ^± = id + d^± + r^±` on the whole cylinder satisfy the
hypotheses of Theorem 5.1 and agree with `φ^±` on the windows. -/
theorem lift257_lifts (hE : lift257_Ext D Δ dp dm rp rm) :
    pull257_Lifts D (lift257_Ψ dp rp) (lift257_Ψ dm rm) where
  pos := ⟨hE.nfP.mapHyp, fun p hp x hx => hE.pos hp hx⟩
  neg := ⟨hE.nfM.mapHyp, fun p hp x hx => hE.neg hp hx⟩
  eqP p hp x hx h := by
    have hΔ := hE.nf.one_lt_Δ
    have hz : lift257_toC x ∈ em257_winP p.1 Δ := by
      refine ⟨⟨by simpa using hx, ?_⟩, ?_⟩
      · rcases h with h | h
        · exact Or.inl h
        · by_cases ha : p.1 = 0
          · exact Or.inl ha
          have := four_lt_glLength ha (tr257_lt_half hp)
          right; simp only [lift257_toC_re]; linarith
      · rcases h with h | h
        · exact Or.inl h
        · right; simp only [lift257_toC_re]; linarith
    have e := hE.nf.Fp_eq p hp _ hz
    rw [lift257_toC_apply] at e
    rw [lift257_Ψ_eq, lift257_toC_apply, ← e]
    rfl
  eqM p hp x hx h := by
    have hΔ := hE.nf.one_lt_Δ
    have hz : lift257_toC x ∈ em257_winM p.1 Δ := by
      refine ⟨⟨by simpa using hx, ?_⟩, ?_⟩
      · rcases h with h | h
        · exact Or.inl h
        · by_cases ha : p.1 = 0
          · exact Or.inl ha
          have := four_lt_glLength ha (tr257_lt_half hp)
          right; simp only [lift257_toC_re]; linarith
      · rcases h with h | h
        · exact Or.inl h
        · right; simp only [lift257_toC_re]; linarith
    have e := hE.nf.Fm_eq p hp _ hz
    rw [lift257_toC_apply] at e
    rw [lift257_Ψ_eq, lift257_toC_apply, ← e]
    rfl

end Lifts

end GWMemoir.Neck.Trans257
