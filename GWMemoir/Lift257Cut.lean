import GWMemoir.Lift257Wit

/-!
# Theorem 2.57: the cut-off extension of `C¹`-small remainders

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57 (p. 58),
and Appendix 5.1, (5.4)–(5.5).

`GWMemoir.Neck.Trans257.Lift257Ext` builds the lifts of `φ^± = id + d^± + r^±` from remainders
that vanish beyond the boundary circle and have Lipschitz constant at most `q₀`.  This file
produces such remainders by a cut-off, from remainders that are `C¹`-small near and beyond the
half-cylinder.

**The cut-off.**  `κ(σ) = β(-4σ - 3)` with `β = stdCutoff`: `κ = 1` on `[-1/2, ∞)`, `κ = 0` on
`(-∞, -1]`, and `|κ'| ≤ K_κ` (`lift257_κ_bound`).  For a remainder `r` of the normal form,

  `r_cut(p)(z) = κ(Re z) r(p)(z)`  (`+` side),  `r_cut(p)(z) = κ(-Re z) r(p)(z)`  (`-` side).

So `φ = id + d + r_cut` is `id + d` for `s ≤ -1` (`s ≥ 1` on the `-` side), and `r_cut = r` near
the closed half-plane: the normal form (5.4)–(5.5) is unchanged (`lift257_cut_nf`).

**The smallness** (`lift257_C1Small`).  `‖r⁺(p)(z)‖ ≤ η` and `‖Dr⁺(p)(z)‖ ≤ η` for `Re z ≥ -1`, and
the same for `r⁻` on `Re z ≤ 1`, with the constant `η = q₀ / (K_κ + ‖ι‖ + 1)`
(`ι(s, t) = s + it`).  Then `κ r` has Lipschitz constant at most `q₀` (`lift257_cut_lip`).

**How this relates to the memoir.**  With the embeddings defined on all of `Z_a` (`h = 0`), the
memoir's setup gives no control of `r` near `s = 0`.  For data on `Z_a(-h)`, the decay of `r`
(`em257_Decay`) gives `‖r‖, ‖Dr‖ ≤ C e^{-s}` on `s ≥ 0`, locally uniformly in the parameter; so a
`C¹`-smallness of this kind holds on `s ≥ h - 1` once `h` is large, which is how we read the
memoir's "for sufficiently large `h`" in (2).  The translation of the half-cylinders by `h` that
turns data on `Z_a(-h)` into data on `Z_{a'}` is not carried out here.

## Main results

* `lift257_C1Small`: the smallness (a named proposition about the data).
* `lift257_ext_of_small`: it gives `lift257_Ext` for the cut-off remainders.
* **`memoir_theorem_2_57_smallNormalForm`**: Theorem 2.57 for families in the normal form with
  `d^±` smooth, `C¹`-small remainders and `|Re d⁺ + Re d⁻| ≤ 1/2`.
* `lift257_shiftData_small`: the hypotheses hold for the translation family `em257_shiftData 1`
  (with `c ≠ 0`).
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck.Trans257

/-! ## 1. The cut-off -/

section Kappa

/-- The cut-off `κ(σ) = β(-4σ - 3)`: `1` on `[-1/2, ∞)`, `0` on `(-∞, -1]`. -/
def lift257_κ (σ : ℝ) : ℝ := stdCutoff (-4 * σ - 3)

lemma lift257_contDiff_κ : ContDiff ℝ ∞ lift257_κ :=
  isCutoff_stdCutoff.smooth.comp (by fun_prop)

lemma lift257_κ_one {σ : ℝ} (h : -1 / 2 ≤ σ) : lift257_κ σ = 1 :=
  isCutoff_stdCutoff.one_of_le _ (by linarith)

lemma lift257_κ_zero {σ : ℝ} (h : σ ≤ -1) : lift257_κ σ = 0 :=
  isCutoff_stdCutoff.zero_of_ge (by linarith)

lemma lift257_κ_mem (σ : ℝ) : lift257_κ σ ∈ Icc (0 : ℝ) 1 := isCutoff_stdCutoff.mem _

lemma lift257_deriv_κ_zero {σ : ℝ} (h : σ < -1 ∨ -1 / 2 < σ) : deriv lift257_κ σ = 0 := by
  rcases h with h | h
  · have hev : lift257_κ =ᶠ[𝓝 σ] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with y hy using lift257_κ_zero (le_of_lt hy)
    rw [hev.deriv_eq]; simp
  · have hev : lift257_κ =ᶠ[𝓝 σ] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h] with y hy using lift257_κ_one (le_of_lt hy)
    rw [hev.deriv_eq]; simp

/-- A bound for `κ'`. -/
lemma lift257_κ_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ σ, |deriv lift257_κ σ| ≤ K := by
  have hc : Continuous (deriv lift257_κ) := lift257_contDiff_κ.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := -1 / 2)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun σ => ?_⟩
  by_cases h : σ ∈ Icc (-1 : ℝ) (-1 / 2)
  · rw [← Real.norm_eq_abs]; exact (hC σ h).trans (le_max_left _ _)
  · rw [lift257_deriv_κ_zero (by
      simp only [mem_Icc, not_and_or, not_le] at h
      exact h), abs_zero]
    exact le_max_right _ _

/-- The bound `K_κ`. -/
def lift257_Kκ : ℝ := Classical.choose lift257_κ_bound

lemma lift257_Kκ_nonneg : 0 ≤ lift257_Kκ := (Classical.choose_spec lift257_κ_bound).1

lemma lift257_deriv_κ_le (σ : ℝ) : |deriv lift257_κ σ| ≤ lift257_Kκ :=
  (Classical.choose_spec lift257_κ_bound).2 σ

/-- The smallness constant `η = q₀ / (K_κ + ‖ι‖ + 1)`. -/
def lift257_η : ℝ := lift257_q / (lift257_Kκ + ‖(lift257_toC : ℝ × ℝ →L[ℝ] ℂ)‖ + 1)

lemma lift257_η_nonneg : 0 ≤ lift257_η := by
  have := lift257_q_nonneg; have := lift257_Kκ_nonneg
  unfold lift257_η; positivity

lemma lift257_η_mul_le :
    lift257_η * (lift257_Kκ + ‖(lift257_toC : ℝ × ℝ →L[ℝ] ℂ)‖) ≤ lift257_q := by
  have := lift257_q_nonneg; have := lift257_Kκ_nonneg
  have h0 : 0 ≤ ‖(lift257_toC : ℝ × ℝ →L[ℝ] ℂ)‖ := norm_nonneg _
  unfold lift257_η
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

lemma lift257_η_le : lift257_η ≤ lift257_q := by
  have := lift257_q_nonneg; have := lift257_Kκ_nonneg
  have h0 : 0 ≤ ‖(lift257_toC : ℝ × ℝ →L[ℝ] ℂ)‖ := norm_nonneg _
  unfold lift257_η
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end Kappa

/-! ## 2. The cut-off remainders -/

section Cut

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The cut-off remainder `κ(σ Re z) r(p)(z)` (`σ = 1` on the `+` side, `σ = -1` on the `-`
side). -/
def lift257_cut (σ : ℝ) (r : ℂ × W → ℂ → ℂ) (p : ℂ × W) (z : ℂ) : ℂ :=
  lift257_κ (σ * z.re) • r p z

variable {r : ℂ × W → ℂ → ℂ} {σ : ℝ}

lemma lift257_contDiff_cut (hr : ContDiff ℝ ∞ fun q : (ℂ × W) × ℂ => r q.1 q.2) :
    ContDiff ℝ ∞ fun q : (ℂ × W) × ℂ => lift257_cut σ r q.1 q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : (ℂ × W) × ℂ => lift257_κ (σ * q.2.re) :=
    lift257_contDiff_κ.comp (contDiff_const.mul (Complex.reCLM.contDiff.comp contDiff_snd))
  exact h1.smul hr

lemma lift257_cut_per (hper : ∀ p z, r p (z + Complex.I) = r p z) (p : ℂ × W) (z : ℂ) :
    lift257_cut σ r p (z + Complex.I) = lift257_cut σ r p z := by
  simp [lift257_cut, hper]

lemma lift257_cut_eq {p : ℂ × W} {z : ℂ} (h : -1 / 2 ≤ σ * z.re) : lift257_cut σ r p z = r p z := by
  simp [lift257_cut, lift257_κ_one h]

lemma lift257_cut_zero {p : ℂ × W} {z : ℂ} (h : σ * z.re ≤ -1) : lift257_cut σ r p z = 0 := by
  simp [lift257_cut, lift257_κ_zero h]

/-- The decay of the cut-off remainder on a set where `σ s ≥ 0`: it agrees with `r` near
there. -/
lemma lift257_cut_decay {B : Set (ℂ × W)} {S : Set ℂ} (hS : ∀ z ∈ S, 0 ≤ σ * z.re)
    (h : em257_Decay B S σ r) : em257_Decay B S σ (lift257_cut σ r) := by
  intro ε hε k p₀ hp₀
  obtain ⟨U, hU, C, hC⟩ := h ε hε k p₀ hp₀
  refine ⟨U, hU, C, fun p hp z hz => ?_⟩
  have ho : IsOpen {q : (ℂ × W) × ℂ | -1 / 2 < σ * q.2.re} :=
    isOpen_lt continuous_const (continuous_const.mul (Complex.continuous_re.comp continuous_snd))
  have hev : (fun q : (ℂ × W) × ℂ => lift257_cut σ r q.1 q.2) =ᶠ[𝓝 (p, z)]
      fun q : (ℂ × W) × ℂ => r q.1 q.2 := by
    filter_upwards [ho.mem_nhds (show -1 / 2 < σ * z.re by linarith [hS z hz])] with q hq
    exact lift257_cut_eq hq.le
  rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
  exact hC p hp z hz

/-- **The cut-off remainder has Lipschitz constant at most `q₀`**, if `r` is `C¹`-small on
`σ s ≥ -1`. -/
lemma lift257_cut_lip (hσ : σ = 1 ∨ σ = -1)
    (hr : ContDiff ℝ ∞ fun q : (ℂ × W) × ℂ => r q.1 q.2) {p : ℂ × W}
    (hsm : ∀ z : ℂ, -1 ≤ σ * z.re → ‖r p z‖ ≤ lift257_η ∧ ‖_root_.fderiv ℝ (r p) z‖ ≤ lift257_η)
    (x y : ℝ × ℝ) :
    ‖lift257_vecR (lift257_cut σ r) (p, x) - lift257_vecR (lift257_cut σ r) (p, y)‖ ≤
      lift257_q * ‖x - y‖ := by
  set h : ℝ × ℝ → ℂ := fun x => lift257_κ (σ * x.1) • r p (lift257_toC x) with h_def
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hrp : ContDiff ℝ ∞ (r p) := hr.comp (contDiff_const.prodMk contDiff_id)
  have hc : ContDiff ℝ ∞ fun x : ℝ × ℝ => lift257_κ (σ * x.1) :=
    lift257_contDiff_κ.comp (contDiff_const.mul contDiff_fst)
  have hh : ContDiff ℝ ∞ h := hc.smul (hrp.comp lift257_toC.contDiff)
  have hdiff : ∀ x, DifferentiableAt ℝ h x := fun x => (hh.differentiable (by simp)) x
  have hbound : ∀ x, ‖_root_.fderiv ℝ h x‖ ≤ lift257_q := by
    intro x
    by_cases hx : σ * x.1 < -1
    · have ho : IsOpen {y : ℝ × ℝ | σ * y.1 < -1} :=
        isOpen_lt (continuous_const.mul continuous_fst) continuous_const
      have hev : h =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [ho.mem_nhds hx] with y hy
        simp [h_def, lift257_κ_zero hy.le]
      rw [hev.fderiv_eq]
      simpa using lift257_q_nonneg
    push Not at hx
    obtain ⟨h1, h2⟩ := hsm (lift257_toC x) (by simpa using hx)
    have hk : HasDerivAt lift257_κ (deriv lift257_κ (σ * x.1)) (σ * x.1) :=
      ((lift257_contDiff_κ.differentiable (by simp)) _).hasDerivAt
    have hl : HasFDerivAt (fun y : ℝ × ℝ => σ * y.1)
        (σ • ContinuousLinearMap.fst ℝ ℝ ℝ) x := (hasFDerivAt_fst).const_mul σ
    have hcd := hk.comp_hasFDerivAt x hl
    have hrd : HasFDerivAt (fun y => r p (lift257_toC y))
        ((_root_.fderiv ℝ (r p) (lift257_toC x)).comp lift257_toC) x :=
      ((hrp.differentiable (by simp)) _).hasFDerivAt.comp x lift257_toC.hasFDerivAt
    have hd := hcd.smul hrd
    rw [show h = (lift257_κ ∘ fun y : ℝ × ℝ => σ * y.1) • fun y => r p (lift257_toC y) from rfl,
      hd.fderiv]
    have hκ := lift257_κ_mem (σ * x.1)
    have e1 : ‖(lift257_κ ∘ fun y : ℝ × ℝ => σ * y.1) x •
        (_root_.fderiv ℝ (r p) (lift257_toC x)).comp lift257_toC‖ ≤
        lift257_η * ‖(lift257_toC : ℝ × ℝ →L[ℝ] ℂ)‖ := by
      rw [norm_smul, Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg hκ.1]
      calc lift257_κ (σ * x.1) * ‖(_root_.fderiv ℝ (r p) (lift257_toC x)).comp lift257_toC‖
          ≤ 1 * (‖_root_.fderiv ℝ (r p) (lift257_toC x)‖ * ‖(lift257_toC : ℝ × ℝ →L[ℝ] ℂ)‖) :=
            mul_le_mul hκ.2 (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
              zero_le_one
        _ ≤ lift257_η * ‖(lift257_toC : ℝ × ℝ →L[ℝ] ℂ)‖ := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    have e2 : ‖(deriv lift257_κ (σ * x.1) • σ • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
        (r p (lift257_toC x))‖ ≤ lift257_Kκ * lift257_η := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, hσ1, one_mul]
      have hf : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ
      calc |deriv lift257_κ (σ * x.1)| * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ *
            ‖r p (lift257_toC x)‖
          ≤ lift257_Kκ * 1 * lift257_η := by
            refine mul_le_mul (mul_le_mul (lift257_deriv_κ_le _) hf (norm_nonneg _)
              lift257_Kκ_nonneg) h1 (norm_nonneg _) (by have := lift257_Kκ_nonneg; positivity)
        _ = _ := by ring
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ lift257_η * ‖(lift257_toC : ℝ × ℝ →L[ℝ] ℂ)‖ + lift257_Kκ * lift257_η := add_le_add e1 e2
      _ = lift257_η * (lift257_Kκ + ‖(lift257_toC : ℝ × ℝ →L[ℝ] ℂ)‖) := by ring
      _ ≤ lift257_q := lift257_η_mul_le
  have hlip : ‖h x - h y‖ ≤ lift257_q * ‖x - y‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hdiff z)
      (fun z _ => hbound z) (mem_univ y) (mem_univ x)
  have e : ∀ z, lift257_vecR (lift257_cut σ r) (p, z) = pull257_vec (h z) := fun z => by
    simp [lift257_vecR, lift257_cut, h_def]
  rw [e, e, pull257_vec_sub]
  exact (pull257_norm_vec _).trans hlip

end Cut

/-! ## 3. The hypotheses of `Lift257Ext` from `C¹`-smallness -/

section Small

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable {D : tr257_Data W} {Δ : ℝ} {dp dm : ℂ × W → ℂ} {rp rm : ℂ × W → ℂ → ℂ}

/-- **`C¹`-small remainders**: `‖r⁺‖, ‖Dr⁺‖ ≤ η` on `Re z ≥ -1` and `‖r⁻‖, ‖Dr⁻‖ ≤ η` on
`Re z ≤ 1`, for every parameter in `D_ε × V`. -/
structure lift257_C1Small (D : tr257_Data W) (rp rm : ℂ × W → ℂ → ℂ) : Prop where
  rp_small : ∀ p ∈ D.dom, ∀ z : ℂ, -1 ≤ z.re →
    ‖rp p z‖ ≤ lift257_η ∧ ‖_root_.fderiv ℝ (rp p) z‖ ≤ lift257_η
  rm_small : ∀ p ∈ D.dom, ∀ z : ℂ, z.re ≤ 1 →
    ‖rm p z‖ ≤ lift257_η ∧ ‖_root_.fderiv ℝ (rm p) z‖ ≤ lift257_η

lemma lift257_cutP_eq {p : ℂ × W} {z : ℂ} (hz : 0 ≤ z.re) : lift257_cut 1 rp p z = rp p z :=
  lift257_cut_eq (by linarith)

lemma lift257_cutM_eq {p : ℂ × W} {z : ℂ} (hz : z.re ≤ 0) : lift257_cut (-1) rm p z = rm p z :=
  lift257_cut_eq (by linarith)

/-- **The normal form is unchanged by the cut-off.** -/
theorem lift257_cut_nf (hN : em257_NormalForm D Δ dp dm rp rm) :
    em257_NormalForm D Δ dp dm (lift257_cut 1 rp) (lift257_cut (-1) rm) where
  one_lt_Δ := hN.one_lt_Δ
  dp_smooth := hN.dp_smooth
  dm_smooth := hN.dm_smooth
  rp_smooth := lift257_contDiff_cut hN.rp_smooth
  rm_smooth := lift257_contDiff_cut hN.rm_smooth
  rp_per := lift257_cut_per hN.rp_per
  rm_per := lift257_cut_per hN.rm_per
  rp_decay := lift257_cut_decay (fun z (hz : 0 ≤ z.re) => by simpa using hz) hN.rp_decay
  rm_decay := lift257_cut_decay (fun z (hz : z.re ≤ 0) => by simpa using hz) hN.rm_decay
  extP_maps p hp z hz := by rw [lift257_cutP_eq hz]; exact hN.extP_maps p hp z hz
  extM_maps p hp z hz := by rw [lift257_cutM_eq hz]; exact hN.extM_maps p hp z hz
  extP_inj p hp z hz w hw h := by
    rw [lift257_cutP_eq hz, lift257_cutP_eq hw] at h
    exact hN.extP_inj p hp z hz w hw h
  extM_inj p hp z hz w hw h := by
    rw [lift257_cutM_eq hz, lift257_cutM_eq hw] at h
    exact hN.extM_inj p hp z hz w hw h
  Fp_eq p hp z hz := by rw [lift257_cutP_eq hz.1.1.le]; exact hN.Fp_eq p hp z hz
  Fm_eq p hp z hz := by rw [lift257_cutM_eq hz.1.1.le]; exact hN.Fm_eq p hp z hz

/-- **`C¹`-small remainders give the hypotheses of the lifts**, after the cut-off. -/
theorem lift257_ext_of_small (hN : em257_NormalForm D Δ dp dm rp rm) (hdp : ContDiff ℝ ∞ dp)
    (hdm : ContDiff ℝ ∞ dm) (hS : lift257_C1Small D rp rm) :
    lift257_Ext D Δ dp dm (lift257_cut 1 rp) (lift257_cut (-1) rm) where
  nf := lift257_cut_nf hN
  dp_smooth := hdp
  dm_smooth := hdm
  rp_van := ⟨1, fun p z hz => lift257_cut_zero (by linarith)⟩
  rm_van := ⟨1, fun p z hz => lift257_cut_zero (by linarith)⟩
  rp_lip p hp := lift257_cut_lip (Or.inl rfl) hN.rp_smooth
    (fun z hz => hS.rp_small p hp z (by simpa using hz))
  rm_lip p hp := lift257_cut_lip (Or.inr rfl) hN.rm_smooth
    (fun z hz => hS.rm_small p hp z (by linarith))

/-- The middle condition for the cut-off remainders. -/
theorem lift257_mid_of_small (hS : lift257_C1Small D rp rm)
    (hd : ∀ p ∈ D.dom, |(dp p).re + (dm p).re| ≤ 1 / 2) :
    lift257_MidHyp D dp dm (lift257_cut 1 rp) (lift257_cut (-1) rm) where
  rp_re p hp z hz := by
    have hz' : 0 ≤ z.re := hz
    rw [lift257_cutP_eq hz']
    exact (Complex.abs_re_le_norm _).trans (((hS.rp_small p hp z (by linarith)).1.trans
      lift257_η_le).trans lift257_q_le)
  rm_re p hp z hz := by
    have hz' : z.re ≤ 0 := hz
    rw [lift257_cutM_eq hz']
    exact (Complex.abs_re_le_norm _).trans (((hS.rm_small p hp z (by linarith)).1.trans
      lift257_η_le).trans lift257_q_le)
  d_re := hd

end Small

/-! ## 4. Theorem 2.57 for `C¹`-small normal forms -/

section Thm

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable {D : tr257_Data W} {Δ : ℝ} {dp dm : ℂ × W → ℂ} {rp rm : ℂ × W → ℂ → ℂ}

/-- **Theorem 2.57 for normal-form families with `C¹`-small remainders**
(HWZ, *Applications of Polyfold Theory I*, Theorem 2.57, for families with `h = 0` in the normal
form (5.4)–(5.5)): if `φ^± = id + d^± + r^±` on the windows of (5.4) (`em257_NormalForm`), with
`d^±` smooth on `ℂ × W`, `‖r^±‖, ‖Dr^±‖ ≤ η` on `±Re z ≥ -1` (`lift257_C1Small`), and
`|Re d⁺ + Re d⁻| ≤ 1/2`, then the transition map `Φ` is sc-smooth, for any two cut-offs `β`,
`β'` and `0 < δ₀`. -/
theorem memoir_theorem_2_57_smallNormalForm (hδ : 0 < δ 0)
    (hN : em257_NormalForm D Δ dp dm rp rm) (hdp : ContDiff ℝ ∞ dp) (hdm : ContDiff ℝ ∞ dm)
    (hS : lift257_C1Small D rp rm) (hd : ∀ p ∈ D.dom, |(dp p).re + (dm p).re| ≤ 1 / 2) :
    MemoirTheorem257 δ h0 hmono hβ hβ' D :=
  memoir_theorem_2_57_lipNormalForm δ h0 hmono hβ hβ' hδ (lift257_ext_of_small hN hdp hdm hS)
    (lift257_mid_of_small hS hd)

end Thm

/-! ## 5. A family satisfying the hypotheses -/

section Shift

/-- **The translation family `em257_shiftData 1`** (`φ⁺ = z + c(a)`, `φ⁻ = z' - c(a)`, `c(0) = 1`)
satisfies the hypotheses of `memoir_theorem_2_57_smallNormalForm`, with `r = 0`. -/
theorem lift257_shiftData_small :
    em257_NormalForm (em257_shiftData 1 one_pos) 2
        (fun p => (em257_c 1 p.1 : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)
        (fun p => -(em257_c 1 p.1 : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) (fun _ _ => 0) (fun _ _ => 0) ∧
      ContDiff ℝ ∞ (fun p : ℂ × ℝ => (em257_c 1 p.1 : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) ∧
      ContDiff ℝ ∞ (fun p : ℂ × ℝ => -(em257_c 1 p.1 : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) ∧
      lift257_C1Small (em257_shiftData 1 one_pos) (fun _ _ => 0) (fun _ _ => 0) ∧
      ∀ p ∈ (em257_shiftData 1 one_pos).dom,
        |((em257_c 1 p.1 : ℂ) + ((0 : ℝ) : ℂ) * Complex.I).re +
          (-(em257_c 1 p.1 : ℂ) + ((0 : ℝ) : ℂ) * Complex.I).re| ≤ 1 / 2 := by
  have hc : ContDiff ℝ ∞ fun p : ℂ × ℝ => (em257_c 1 p.1 : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (em257_contDiff_c.comp contDiff_fst)
  refine ⟨em257_normalForm_of_transRot (em257_shiftData_isTransRot one_pos),
    hc.add contDiff_const, hc.neg.add contDiff_const, ⟨?_, ?_⟩, fun p _ => by simp⟩ <;>
  · intro p _ z _
    simp [lift257_η_nonneg]

/-- **Theorem 2.57 for `em257_shiftData 1` through `memoir_theorem_2_57_smallNormalForm`**, with
`δ_m = m + 1`, `β = stdCutoff`, `β' = cc257_altCutoff`. -/
theorem lift257_shiftData_theorem :
    MemoirTheorem257 (fun m : ℕ => (m : ℝ) + 1) (by positivity)
      (fun i j h => by simp only; exact_mod_cast Nat.add_lt_add_right h 1)
      isCutoff_stdCutoff cc257_isCutoff_alt (em257_shiftData 1 one_pos) := by
  obtain ⟨hN, hdp, hdm, hS, hd⟩ := lift257_shiftData_small
  exact memoir_theorem_2_57_smallNormalForm _ _ _ isCutoff_stdCutoff cc257_isCutoff_alt
    (by norm_num) hN hdp hdm hS hd

end Shift

end GWMemoir.Neck.Trans257
