import GWMemoir.Lift257Mid

/-!
# A normal-form family with `r ≠ 0` satisfying the hypotheses of `Lift257Ext` and `Lift257Mid`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.57 (p. 58), and
Appendix 5.1, (5.4)–(5.5).

The family `pull257_witData` of `GWMemoir.Pull257Wit` (`φ⁺(z) = z + c(a) + λ(a) e^{-2πz}`, with
`λ` a small bump in `a` and `c(a) ≥ 1`) is in the normal form (5.4)–(5.5) with `Δ = 2`:

* `d⁺ = c(a)`, `d⁻ = -c(a)`;
* `r⁺(a)(z) = λ(a) κ(s) e^{-2πz}` and `r⁻(a)(z') = λ(a) (a/|a|) κ(s' + R(a)) e^{-2π(z' + R(a))}`,
  with the cut-off `κ` of `pull257_κ`, equal to `1` on `[0, e⁶]`.  On the windows of (5.4) these
  are `φ^± - id - d^±`.

We prove `em257_NormalForm` for this choice, including the decay of all derivatives
(`em257_Decay`; the remainders are carried by a bounded range of `s`), and the hypotheses
`lift257_Ext` and `lift257_MidHyp`.  So the hypotheses of
`memoir_theorem_2_57_lipNormalForm` are satisfiable with a remainder that is not zero
(`pull257_witData_r_ne`).

## Main results

* `lift257_decay_of_bdd`: smooth remainders with bounded derivatives, carried by `|s| ≤ K`,
  decay in the sense of `em257_Decay`.
* `lift257_witNF`: the normal form of `pull257_witData`.
* `lift257_witExt`, `lift257_witMid`: the hypotheses of `Lift257Ext` and `Lift257Mid`.
* **`lift257_witData_theorem`**: Theorem 2.57 for this family, through
  `memoir_theorem_2_57_lipNormalForm`.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck.Trans257

/-! ## 1. Decay of remainders with bounded support in `s` -/

section Decay

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- `z ↦ (Re z, Im z)`. -/
def lift257_ofC : ℂ →L[ℝ] ℝ × ℝ := (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)

@[simp] lemma lift257_ofC_apply (z : ℂ) : lift257_ofC z = (z.re, z.im) := by
  simp [lift257_ofC]

@[simp] lemma lift257_toC_ofC (z : ℂ) : lift257_toC (lift257_ofC z) = z := by
  simp [lift257_toC_apply]

@[simp] lemma lift257_ofC_toC (x : ℝ × ℝ) : lift257_ofC (lift257_toC x) = x := by
  simp

@[simp] lemma lift257_vec_toC (x : ℝ × ℝ) : pull257_vec (lift257_toC x) = x := by
  simp [pull257_vec]

@[simp] lemma lift257_toC_vec (u : ℂ) : lift257_toC (pull257_vec u) = u := by
  simp [pull257_vec, lift257_toC_apply]

/-- The complex form `r(p)(z) = G(p, (Re z, Im z))` of a remainder given in real coordinates. -/
def lift257_cplx (G : (ℂ × W) × (ℝ × ℝ) → ℝ × ℝ) (p : ℂ × W) (z : ℂ) : ℂ :=
  lift257_toC (G (p, lift257_ofC z))

/-- `(p, z) ↦ (p, (Re z, Im z))`. -/
def lift257_M : (ℂ × W) × ℂ →L[ℝ] (ℂ × W) × (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ (ℂ × W) ℂ).prod
    (lift257_ofC.comp (ContinuousLinearMap.snd ℝ (ℂ × W) ℂ))

variable {G : (ℂ × W) × (ℝ × ℝ) → ℝ × ℝ}

lemma lift257_cplx_eq (G : (ℂ × W) × (ℝ × ℝ) → ℝ × ℝ) :
    (fun q : (ℂ × W) × ℂ => lift257_cplx G q.1 q.2) = lift257_toC ∘ (G ∘ lift257_M) := by
  funext q; rfl

lemma lift257_contDiff_cplx (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ fun q : (ℂ × W) × ℂ => lift257_cplx G q.1 q.2 := by
  rw [lift257_cplx_eq]
  exact lift257_toC.contDiff.comp (hG.comp (ContinuousLinearMap.contDiff (lift257_M (W := W))))

lemma lift257_vecR_cplx (G : (ℂ × W) × (ℝ × ℝ) → ℝ × ℝ) (q : (ℂ × W) × (ℝ × ℝ)) :
    lift257_vecR (lift257_cplx G) q = G q := by
  simp [lift257_vecR, lift257_cplx]

/-- **Decay of remainders carried by `|s| ≤ K`**: a smooth real-form remainder with bounded
derivatives (`c51_Bdd`), zero for `|s| > K`, decays on any set where `σ s ≥ 0`. -/
lemma lift257_decay_of_bdd {B : Set (ℂ × W)} (hG : ContDiff ℝ ∞ G)
    (hb : GWMemoir.Comp51.c51_Bdd B G) {K : ℝ} (hK : ∀ p x, K < |x.1| → G (p, x) = 0)
    {S : Set ℂ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hS : ∀ z ∈ S, 0 ≤ σ * z.re) :
    em257_Decay B S σ (lift257_cplx G) := by
  intro ε hε k p₀ hp₀
  obtain ⟨C₀, hC₀⟩ := hb k p₀ hp₀
  have hF := lift257_contDiff_cplx hG
  set Kt := ‖(lift257_toC : ℝ × ℝ →L[ℝ] ℂ)‖
  set KM := ‖(lift257_M : (ℂ × W) × ℂ →L[ℝ] (ℂ × W) × (ℝ × ℝ))‖
  refine ⟨{p | ∀ x, ‖iteratedFDeriv ℝ k G (p, x)‖ ≤ C₀}, hC₀,
    Kt * (|C₀| * KM ^ k) * Real.exp (2 * Real.pi * |K|), fun p hp z hz => ?_⟩
  have hbound : ‖iteratedFDeriv ℝ k (fun q : (ℂ × W) × ℂ => lift257_cplx G q.1 q.2) (p, z)‖ ≤
      Kt * (|C₀| * KM ^ k) := by
    rw [lift257_cplx_eq, ContinuousLinearMap.iteratedFDeriv_comp_left _
      (hG.comp (ContinuousLinearMap.contDiff (lift257_M (W := W)))).contDiffAt
      (GWMemoir.Comp51.le_inf_nat k)]
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [lift257_M.iteratedFDeriv_comp_right hG (p, z) (GWMemoir.Comp51.le_inf_nat k)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right ((hp.1 _).trans (le_abs_self _)) (by positivity)
  by_cases hz' : K < |z.re|
  · have ho : IsOpen {q : (ℂ × W) × ℂ | K < |q.2.re|} :=
      isOpen_lt continuous_const (continuous_abs.comp (Complex.continuous_re.comp continuous_snd))
    have hev : (fun q : (ℂ × W) × ℂ => lift257_cplx G q.1 q.2) =ᶠ[𝓝 (p, z)] fun _ => 0 := by
      filter_upwards [ho.mem_nhds hz'] with q hq
      have := hK q.1 (q.2.re, q.2.im) hq
      simp [lift257_cplx, this]
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_fun_zero]
    change ‖(0 : ContinuousMultilinearMap ℝ (fun _ : Fin k => (ℂ × W) × ℂ) ℂ)‖ ≤ _
    rw [norm_zero]
    positivity
  · push Not at hz'
    have h0 := hS z hz
    have h1 : σ * z.re ≤ |K| := by
      rcases hσ with rfl | rfl
      · linarith [le_abs_self z.re, le_abs_self K]
      · linarith [neg_abs_le z.re, le_abs_self K]
    have h2 : 1 ≤ Real.exp (2 * Real.pi * |K|) * Real.exp (-(ε * (σ * z.re))) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp_iff.2 ?_
      rcases le_or_gt ε 0 with he | he
      · nlinarith [Real.pi_pos, abs_nonneg K]
      · nlinarith [Real.pi_pos, abs_nonneg K]
    calc _ ≤ Kt * (|C₀| * KM ^ k) := hbound
      _ ≤ Kt * (|C₀| * KM ^ k) * (Real.exp (2 * Real.pi * |K|) * Real.exp (-(ε * (σ * z.re)))) :=
          le_mul_of_one_le_right (by positivity) h2
      _ = _ := by ring

end Decay

/-! ## 2. The normal form of the family `pull257_witData` -/

section Wit

/-- `d⁺(a) = c(a)`. -/
def lift257_wdp (p : ℂ × ℝ) : ℂ := (em257_c 1 p.1 : ℂ)

/-- `d⁻(a) = -c(a)`. -/
def lift257_wdm (p : ℂ × ℝ) : ℂ := -(em257_c 1 p.1 : ℂ)

/-- `r⁺(a)(z) = λ(a) κ(s) e^{-2πz}`. -/
def lift257_wrp : ℂ × ℝ → ℂ → ℂ := lift257_cplx pull257_rP

/-- `r⁻(a)(z') = λ(a) (a/|a|) κ(s' + R(a)) e^{-2π(z' + R(a))}`. -/
def lift257_wrm : ℂ × ℝ → ℂ → ℂ := lift257_cplx pull257_rM

lemma lift257_contDiff_wdp : ContDiff ℝ ∞ lift257_wdp :=
  Complex.ofRealCLM.contDiff.comp (em257_contDiff_c.comp contDiff_fst)

lemma lift257_contDiff_wdm : ContDiff ℝ ∞ lift257_wdm :=
  (Complex.ofRealCLM.contDiff.comp (em257_contDiff_c.comp contDiff_fst)).neg

lemma lift257_cplx_per {G : (ℂ × ℝ) × (ℝ × ℝ) → ℝ × ℝ}
    (hper : ∀ p s t, G (p, (s, t + 1)) = G (p, (s, t))) (p : ℂ × ℝ) (z : ℂ) :
    lift257_cplx G p (z + Complex.I) = lift257_cplx G p z := by
  simp only [lift257_cplx, lift257_ofC_apply, Complex.add_re, Complex.I_re, add_zero,
    Complex.add_im, Complex.I_im]
  rw [hper]

lemma lift257_wrp_re (p : ℂ × ℝ) (z : ℂ) : |(lift257_wrp p z).re| ≤ 1 / 8 := by
  have := GWMemoir.Comp51.abs_fst_le_norm' (pull257_rP (p, lift257_ofC z))
  simp only [lift257_wrp, lift257_cplx, lift257_toC_re]
  exact this.trans (pull257_norm_rP _ _)

lemma lift257_wrm_re (p : ℂ × ℝ) (z : ℂ) : |(lift257_wrm p z).re| ≤ 1 / 8 := by
  have := GWMemoir.Comp51.abs_fst_le_norm' (pull257_rM (p, lift257_ofC z))
  simp only [lift257_wrm, lift257_cplx, lift257_toC_re]
  exact this.trans (pull257_norm_rM _ _)

/-- Injectivity on the whole plane from the Lipschitz bound, in complex form. -/
lemma lift257_injC {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {d : ℂ × W → ℂ} {r : ℂ × W → ℂ → ℂ} (hper : ∀ p z, r p (z + Complex.I) = r p z)
    {p : ℂ × W}
    (hlip : ∀ x y, ‖lift257_vecR r (p, x) - lift257_vecR r (p, y)‖ ≤ lift257_q * ‖x - y‖)
    (z w : ℂ) (h : ∃ k : ℤ, z + d p + r p z = w + d p + r p w + k * Complex.I) :
    ∃ k : ℤ, z = w + k * Complex.I := by
  obtain ⟨k, hk⟩ := h
  have hi := lift257_inj (d := d) hper hlip (lift257_ofC z) (lift257_ofC w) k (by
    change lift257_Ψ d r (p, lift257_ofC z) = lift257_Ψ d r (p, lift257_ofC w) + (0, (k : ℝ))
    rw [lift257_Ψ_eq, lift257_Ψ_eq, lift257_toC_ofC, lift257_toC_ofC, hk]
    ext <;> simp [pull257_vec])
  obtain ⟨k', hk'⟩ := hi
  refine ⟨k', ?_⟩
  have := congrArg lift257_toC hk'
  rw [lift257_toC_ofC, map_add, lift257_toC_ofC, lift257_toC_apply] at this
  rw [this]
  push_cast
  ring

lemma lift257_wlipP (p : ℂ × ℝ) (x y : ℝ × ℝ) :
    ‖lift257_vecR lift257_wrp (p, x) - lift257_vecR lift257_wrp (p, y)‖ ≤ lift257_q * ‖x - y‖ := by
  simp only [lift257_wrp, lift257_vecR_cplx]
  exact pull257_lip_rP p x y

lemma lift257_wlipM (p : ℂ × ℝ) (x y : ℝ × ℝ) :
    ‖lift257_vecR lift257_wrm (p, x) - lift257_vecR lift257_wrm (p, y)‖ ≤ lift257_q * ‖x - y‖ := by
  simp only [lift257_wrm, lift257_vecR_cplx]
  exact pull257_lip_rM p x y

lemma lift257_wrp_win (p : ℂ × ℝ) {z : ℂ} (hz : z ∈ em257_winP p.1 2) :
    lift257_wrp p z = (pull257_lam p.1 : ℂ) * pull257_e z := by
  simp only [lift257_wrp, lift257_cplx, pull257_rP, lift257_toC_vec]
  by_cases hl : pull257_lam p.1 = 0
  · simp [hl]
  have hne := (pull257_lam_ne hl).1
  have hR := pull257_len_lt hl
  have hR4 := four_lt_glLength hne (pull257_lam_ne hl).2.2
  have h1 := hz.2.resolve_left hne
  have h0 := hz.1.1
  rw [pull257_g_one (by simpa using h0.le) (by simp; linarith)]
  simp only [lift257_ofC_apply, Complex.re_add_im]

lemma lift257_wrm_win (p : ℂ × ℝ) {z : ℂ} (hz : z ∈ em257_winM p.1 2) :
    lift257_wrm p z = pull257_Lf p.1 * pull257_e z := by
  simp only [lift257_wrm, lift257_cplx, pull257_rM, lift257_toC_vec]
  by_cases hl : pull257_lam p.1 = 0
  · simp [pull257_Lm_of hl, pull257_Lf_of hl]
  have hne := (pull257_lam_ne hl).1
  have hR := pull257_len_lt hl
  have hR4 := four_lt_glLength hne (pull257_lam_ne hl).2.2
  have h1 := hz.2.resolve_left hne
  have h0 := hz.1.1
  rw [pull257_g_one (by simp; linarith) (by simp; linarith), pull257_Lf, mul_assoc]
  congr 1
  rw [pull257_e, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  simp only [lift257_ofC_apply]
  have e := Complex.re_add_im z
  push_cast
  linear_combination (-(2 * (Real.pi : ℂ))) * e

/-- **The normal form of `pull257_witData`**, with `Δ = 2`. -/
theorem lift257_witNF :
    em257_NormalForm pull257_witData 2 lift257_wdp lift257_wdm lift257_wrp lift257_wrm where
  one_lt_Δ := by norm_num
  dp_smooth := lift257_contDiff_wdp.contDiffOn
  dm_smooth := lift257_contDiff_wdm.contDiffOn
  rp_smooth := lift257_contDiff_cplx pull257_contDiff_rP
  rm_smooth := lift257_contDiff_cplx pull257_contDiff_rM
  rp_per := lift257_cplx_per pull257_rP_per
  rm_per := lift257_cplx_per pull257_rM_per
  rp_decay := lift257_decay_of_bdd pull257_contDiff_rP
    (pull257_bdd _ pull257_contDiff_rP pull257_rP_per pull257_rP_zero) pull257_rP_zero
    (Or.inl rfl) (fun z hz => by simpa [em257_halfP] using hz)
  rm_decay := lift257_decay_of_bdd pull257_contDiff_rM
    (pull257_bdd _ pull257_contDiff_rM pull257_rM_per pull257_rM_zero) pull257_rM_zero
    (Or.inr rfl) (fun z hz => by simpa [em257_halfM] using hz)
  extP_maps p _ z hz := by
    have hc := pull257_one_le_c p.1
    have hr := abs_le.1 (lift257_wrp_re p z)
    have hz' : 0 ≤ z.re := hz
    change 0 ≤ (z + lift257_wdp p + lift257_wrp p z).re
    simp only [Complex.add_re, lift257_wdp, Complex.ofReal_re]
    linarith
  extM_maps p _ z hz := by
    have hc := pull257_one_le_c p.1
    have hr := abs_le.1 (lift257_wrm_re p z)
    have hz' : z.re ≤ 0 := hz
    change (z + lift257_wdm p + lift257_wrm p z).re ≤ 0
    simp only [Complex.add_re, lift257_wdm, Complex.neg_re, Complex.ofReal_re]
    linarith
  extP_inj p _ z _ w _ h :=
    lift257_injC (lift257_cplx_per pull257_rP_per) (lift257_wlipP p) z w h
  extM_inj p _ z _ w _ h :=
    lift257_injC (lift257_cplx_per pull257_rM_per) (lift257_wlipM p) z w h
  Fp_eq p _ z hz := by
    rw [lift257_wrp_win p hz]
    rfl
  Fm_eq p _ z hz := by
    rw [lift257_wrm_win p hz]
    simp only [lift257_wdm]
    change pull257_Fm p z = _
    rw [pull257_Fm]
    ring

/-- **The hypotheses of the lifts** hold for `pull257_witData`. -/
theorem lift257_witExt :
    lift257_Ext pull257_witData 2 lift257_wdp lift257_wdm lift257_wrp lift257_wrm where
  nf := lift257_witNF
  dp_smooth := lift257_contDiff_wdp
  dm_smooth := lift257_contDiff_wdm
  rp_van := ⟨pull257_K + 2, fun p z hz => by
    simp only [lift257_wrp, lift257_cplx]
    rw [pull257_rP_zero p _ (by simp only [lift257_ofC_apply]; rw [lt_abs]; right; linarith),
      map_zero]⟩
  rm_van := ⟨2 * pull257_K + 2, fun p z hz => by
    simp only [lift257_wrm, lift257_cplx]
    rw [pull257_rM_zero p _ (by simp only [lift257_ofC_apply]; rw [lt_abs]; left; linarith),
      map_zero]⟩
  rp_lip p _ := lift257_wlipP p
  rm_lip p _ := lift257_wlipM p

/-- **The middle condition** holds for `pull257_witData`. -/
theorem lift257_witMid :
    lift257_MidHyp pull257_witData lift257_wdp lift257_wdm lift257_wrp lift257_wrm where
  rp_re p _ z _ := lift257_wrp_re p z
  rm_re p _ z _ := lift257_wrm_re p z
  d_re p _ := by simp [lift257_wdp, lift257_wdm]

/-- **Theorem 2.57 for `pull257_witData` through the normal form**
(HWZ, *Applications of Polyfold Theory I*, Theorem 2.57): the hypotheses of
`memoir_theorem_2_57_lipNormalForm` hold for a family whose remainder is not zero
(`pull257_witData_r_ne`), with `δ_m = m + 1`, `β = cc257_altCutoff`, `β' = stdCutoff`. -/
theorem lift257_witData_theorem :
    MemoirTheorem257 (fun m : ℕ => (m : ℝ) + 1) (by positivity)
      (fun i j h => by simp only; exact_mod_cast Nat.add_lt_add_right h 1)
      cc257_isCutoff_alt isCutoff_stdCutoff pull257_witData :=
  memoir_theorem_2_57_lipNormalForm _ _ _ cc257_isCutoff_alt isCutoff_stdCutoff (by norm_num)
    lift257_witExt lift257_witMid

end Wit

end GWMemoir.Neck.Trans257
