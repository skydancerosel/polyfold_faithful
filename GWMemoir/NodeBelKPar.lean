import GWMemoir.NodeBelKChart

/-!
# Step 7 begun: Lipschitz dependence on a parameter

For a smooth family k(t, z) of complex structures on ℂ, equal to i outside a disc, the Beltrami
coefficients μ_t = μ_{k(t, ·)} depend Lipschitz on t in C^m, and so ψ_{μ_t} depends Lipschitz
on t in the sup norm, through `nodeBel_psi_C1_partial` of `GWMemoir.NodeBelDiff`.

* `nodeBelK_iter_slice`: the i-th derivative of a slice z ↦ F(t, z) is D^i F restricted to the
  ℂ directions.
* `nodeBelK_slice_lip`: for F smooth on ℝ × ℂ and zero for ‖z‖ > R, the i-th derivatives of the
  slices satisfy ‖D^i F(t, ·)(z) − D^i F(t', ·)(z)‖ ≤ C |t − t'| on t, t' ∈ [−1, 1] (mean value
  theorem with a bound for D^{i+1} F on a compact set).
* **`nodeBelK_Cm_lip`**: ‖μ_t − μ_{t'}‖_{C^m} ≤ C |t − t'| for μ_t = F(t, ·).
* `nodeBelK_psi_lip_partial`: ‖ψ_{μ'} − ψ_μ‖_∞ ≤ C ‖μ' − μ‖_{C^m} for μ, μ' supported in a disc
  and small in C^m.
* `nodeBelK_contDiff_muK`: for a smooth family k(p) inducing the orientation, p ↦ μ_{k(p)} is
  smooth.
* **`nodeBelK_step7_lip_partial`**: for a smooth family k(t, z) inducing the orientation and equal
  to i outside the disc of radius R, with μ_t small in C^m, both ‖μ_t − μ_{t'}‖_{C^m} and
  ‖ψ_{μ_t} − ψ_{μ_{t'}}‖_∞ are at most C |t − t'| on [−1, 1]; witness `nodeBelK_step7_witness`
  (k(t, z) = k_{sin t · μ₀(z)}).
-/

set_option linter.unusedSectionVars false

open scoped Topology ContDiff Manifold NNReal SchwartzMap
open Set Function Filter Metric Complex

noncomputable section

namespace GWMemoir

/-! ## 1. `C^m` estimates for a smooth family -/

/-- The `i`-th derivative of a slice `z ↦ F(t, z)` is the `i`-th derivative of `F` restricted to
the `ℂ` directions. -/
lemma nodeBelK_iter_slice {F : ℝ × ℂ → ℂ} (hF : ContDiff ℝ ∞ F) (t : ℝ) (i : ℕ) (z : ℂ) :
    iteratedFDeriv ℝ i (fun z => F (t, z)) z =
      (iteratedFDeriv ℝ i F (t, z)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ ℝ ℂ) := by
  have e : (fun z => F (t, z)) =
      (fun p : ℝ × ℂ => F ((t, 0) + p)) ∘ ContinuousLinearMap.inr ℝ ℝ ℂ := by
    funext w; simp
  have hF' : ContDiff ℝ ∞ (fun p : ℝ × ℂ => F ((t, 0) + p)) :=
    hF.comp (contDiff_const.add contDiff_id)
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right _ hF' z (by exact_mod_cast le_top),
    iteratedFDeriv_comp_add_left]
  simp

/-- **The slices of a smooth family vanishing outside a disc are Lipschitz in `C^i`**: for
`t, t' ∈ [-1, 1]`, `‖D^i F(t, ·)(z) - D^i F(t', ·)(z)‖ ≤ C |t - t'|`. -/
lemma nodeBelK_slice_lip {F : ℝ × ℂ → ℂ} (hF : ContDiff ℝ ∞ F) {R : ℝ}
    (hR : ∀ t z, R < ‖z‖ → F (t, z) = 0) (i : ℕ) :
    ∃ C ≥ 0, ∀ t t' : ℝ, t ∈ Icc (-1 : ℝ) 1 → t' ∈ Icc (-1 : ℝ) 1 → ∀ z : ℂ,
      ‖iteratedFDeriv ℝ i (fun z => F (t, z)) z -
        iteratedFDeriv ℝ i (fun z => F (t', z)) z‖ ≤ C * |t - t'| := by
  have hKc : IsCompact (Icc (-1 : ℝ) 1 ×ˢ closedBall (0 : ℂ) R) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hc : Continuous fun p => iteratedFDeriv ℝ (i + 1) F p :=
    hF.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn hc.continuousOn
  have hzero : ∀ p : ℝ × ℂ, R < ‖p.2‖ → ∀ n, iteratedFDeriv ℝ n F p = 0 := fun p hp n => by
    have hU : IsOpen {q : ℝ × ℂ | R < ‖q.2‖} :=
      isOpen_lt continuous_const (continuous_norm.comp continuous_snd)
    have hev : F =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [hU.mem_nhds hp] with q hq
      simpa using hR q.1 q.2 hq
    rw [(hev.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds, iteratedFDeriv_fun_zero]; rfl
  have hbd : ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ (univ : Set ℂ),
      ‖fderiv ℝ (fun p => iteratedFDeriv ℝ i F p) p‖ ≤ max B 0 := fun p hp => by
    rw [norm_fderiv_iteratedFDeriv]
    by_cases hp2 : ‖p.2‖ ≤ R
    · exact (hB p ⟨hp.1, mem_closedBall_zero_iff.2 hp2⟩).trans (le_max_left _ _)
    · rw [hzero p (lt_of_not_ge hp2), norm_zero]; exact le_max_right _ _
  have hdiff : Differentiable ℝ fun p => iteratedFDeriv ℝ i F p :=
    hF.differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top i)
  have hconv : Convex ℝ (Icc (-1 : ℝ) 1 ×ˢ (univ : Set ℂ)) := (convex_Icc _ _).prod convex_univ
  have hinr : ∀ A : ContinuousMultilinearMap ℝ (fun _ : Fin i => ℝ × ℂ) ℂ,
      ‖A.compContinuousLinearMap (fun _ => ContinuousLinearMap.inr ℝ ℝ ℂ)‖ ≤ ‖A‖ := fun A => by
    refine (A.norm_compContinuousLinearMap_le _).trans ?_
    calc ‖A‖ * ∏ _j : Fin i, ‖ContinuousLinearMap.inr ℝ ℝ ℂ‖ ≤ ‖A‖ * 1 := by
          gcongr
          exact Finset.prod_le_one (fun _ _ => norm_nonneg _)
            (fun _ _ => ContinuousLinearMap.norm_inr_le_one ℝ ℝ ℂ)
      _ = ‖A‖ := mul_one _
  refine ⟨max B 0, le_max_right _ _, fun t t' ht ht' z => ?_⟩
  rw [nodeBelK_iter_slice hF, nodeBelK_iter_slice hF]
  have hsub : (iteratedFDeriv ℝ i F (t, z)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ ℝ ℂ) -
      (iteratedFDeriv ℝ i F (t', z)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ ℝ ℂ) =
      (iteratedFDeriv ℝ i F (t, z) - iteratedFDeriv ℝ i F (t', z)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ ℝ ℂ) := by
    ext v; simp
  rw [hsub]
  refine (hinr _).trans ?_
  have h := hconv.norm_image_sub_le_of_norm_fderiv_le (fun p _ => hdiff p) hbd
    (x := (t', z)) (y := (t, z)) ⟨ht', mem_univ _⟩ ⟨ht, mem_univ _⟩
  have hn : ‖((t, z) : ℝ × ℂ) - (t', z)‖ = |t - t'| := by
    simp [Prod.norm_def, Real.norm_eq_abs]
  rwa [hn] at h

/-- **`C^m` Lipschitz estimate for a smooth family**: if `F` is smooth on `ℝ × ℂ` and vanishes
for `‖z‖ > R`, the Schwartz maps `μ_t = F(t, ·)` satisfy `‖μ_t - μ_{t'}‖_{C^m} ≤ C |t - t'|`
for `t, t' ∈ [-1, 1]`. -/
theorem nodeBelK_Cm_lip {F : ℝ × ℂ → ℂ} (hF : ContDiff ℝ ∞ F) {R : ℝ}
    (hR : ∀ t z, R < ‖z‖ → F (t, z) = 0) (m : ℕ) :
    ∃ C ≥ 0, ∀ μ μ' : 𝓢(ℂ, ℂ), ∀ t t' : ℝ, t ∈ Icc (-1 : ℝ) 1 → t' ∈ Icc (-1 : ℝ) 1 →
      ⇑μ = (fun z => F (t, z)) → ⇑μ' = (fun z => F (t', z)) →
      nodeBel_Cm m (μ - μ') ≤ C * |t - t'| := by
  choose C hC0 hC using fun i => nodeBelK_slice_lip hF hR i
  refine ⟨∑ i ∈ Finset.range (m + 1), C i, Finset.sum_nonneg fun i _ => hC0 i,
    fun μ μ' t t' ht ht' hμ hμ' => ?_⟩
  rw [nodeBel_Cm, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  refine SchwartzMap.seminorm_le_bound ℝ 0 i _ (by positivity [hC0 i]) fun z => ?_
  have e : ⇑(μ - μ') = ⇑μ - ⇑μ' := rfl
  rw [pow_zero, one_mul, e,
    iteratedFDeriv_sub_apply ((μ.smooth i).contDiffAt) ((μ'.smooth i).contDiffAt), hμ, hμ']
  exact hC i t t' ht ht' z

lemma nodeBelK_Cm_sub_le (m : ℕ) (μ μ' : 𝓢(ℂ, ℂ)) :
    nodeBel_Cm m (μ - μ') ≤ nodeBel_Cm m μ + nodeBel_Cm m μ' := by
  rw [nodeBel_Cm, nodeBel_Cm, nodeBel_Cm, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => map_sub_le_add _ _ _

lemma nodeBelK_tsupport_sub {μ μ' : 𝓢(ℂ, ℂ)} {R : ℝ} (h : tsupport μ ⊆ closedBall 0 R)
    (h' : tsupport μ' ⊆ closedBall 0 R) : tsupport ⇑(μ - μ') ⊆ closedBall 0 R := by
  refine closure_minimal (fun z hz => ?_) isClosed_closedBall
  have e : ⇑(μ - μ') = ⇑μ - ⇑μ' := rfl
  rw [e] at hz
  rcases support_sub _ _ hz with hz | hz
  · exact h (subset_tsupport _ hz)
  · exact h' (subset_tsupport _ hz)

/-! ## 2. Composition with the dependence of `ψ_μ` on `μ` -/

/-- **`μ ↦ ψ_μ` is Lipschitz from `C^m` to the sup norm** near `0`
(from `nodeBel_psi_C1_partial`). -/
theorem nodeBelK_psi_lip_partial {s : ℝ≥0} (hs : 2 < (s : ℝ)) {m : ℕ} (hm : (s : ℝ) + 2 < m)
    (R : ℝ) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ μ μ' : 𝓢(ℂ, ℂ), tsupport μ ⊆ closedBall 0 R →
      tsupport μ' ⊆ closedBall 0 R → nodeBel_Cm m μ < δ / 2 → nodeBel_Cm m μ' < δ / 2 →
      ∀ z, ‖nodeBel_psi s μ' z - nodeBel_psi s μ z‖ ≤ C * nodeBel_Cm m (μ' - μ) := by
  obtain ⟨δ, hδ, C, hC, H⟩ := nodeBel_psi_C1_partial (m := m) hs hm R
  refine ⟨δ, hδ, C * (δ + 1), by positivity, fun μ μ' hμ hμ' hμδ hμδ' z => ?_⟩
  set ν := μ' - μ
  have hν := nodeBelK_tsupport_sub hμ' hμ
  have hνδ : nodeBel_Cm m ν < δ := lt_of_le_of_lt (nodeBelK_Cm_sub_le m μ' μ) (by linarith)
  have h0 : 0 ≤ nodeBel_Cm m ν := Finset.sum_nonneg fun i _ => apply_nonneg _ _
  obtain ⟨h1, h2, -⟩ := H μ μ ν hμ hμ hν (by linarith) (by linarith) hνδ
  have e : μ + ν = μ' := by simp [ν]
  rw [e] at h1
  have := norm_sub_le_norm_sub_add_norm_sub (nodeBel_psi s μ' z) (nodeBel_psi s μ z
    + nodeBel_psiD s μ ν z) (nodeBel_psi s μ z)
  have h3 : ‖nodeBel_psi s μ' z - (nodeBel_psi s μ z + nodeBel_psiD s μ ν z)‖ ≤
      C * nodeBel_Cm m ν ^ 2 := by
    have := h1 z; rwa [sub_sub] at this
  have h4 : ‖nodeBel_psi s μ z + nodeBel_psiD s μ ν z - nodeBel_psi s μ z‖ ≤
      C * nodeBel_Cm m ν := by
    rw [add_sub_cancel_left]; exact h2 z
  have h5 : C * nodeBel_Cm m ν ^ 2 ≤ C * δ * nodeBel_Cm m ν := by
    rw [sq, ← mul_assoc]
    have : C * nodeBel_Cm m ν ≤ C * δ := by gcongr
    nlinarith
  nlinarith

/-! ## 3. Smooth families of complex structures -/

/-- For a smooth family `k(p)` of complex structures inducing the orientation, the Beltrami
coefficient `p ↦ μ_{k(p)}` is smooth. -/
lemma nodeBelK_contDiff_muK {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : E → ℂ →L[ℝ] ℂ} (hk : ContDiff ℝ ∞ k) (hp : ∀ p, 0 < (k p 1).im) :
    ContDiff ℝ ∞ (fun p => nodeBel_muK (k p)) := by
  have h1 : ContDiff ℝ ∞ (fun p => k p 1) := hk.clm_apply contDiff_const
  have h2 : ContDiff ℝ ∞ (fun p => I - Complex.conjCLE (k p 1)) :=
    contDiff_const.sub (Complex.conjCLE.contDiff.comp h1)
  have e : (fun p => nodeBel_muK (k p)) =
      fun p => (k p 1 - I) * (fun p => I - Complex.conjCLE (k p 1))⁻¹ p := by
    funext p; simp [nodeBel_muK, div_eq_mul_inv]
  rw [e]
  exact (h1.sub contDiff_const).mul
    (h2.inv fun p => by simpa using nodeBel_conj_ne (nodeBel_ne_negI_of_im (hp p)))

/-- **Step 7, Lipschitz dependence on a parameter.** Let `k(t, z)` be a smooth family of complex
structures on `ℂ` inducing the orientation and equal to `i` for `‖z‖ > R`, and let `μ_t` be
the Schwartz maps with `μ_t = μ_{k(t, ·)}`, supported in the disc and with
`‖μ_t‖_{C^m} < δ/2` for `t ∈ [-1, 1]`. Then `‖μ_t - μ_{t'}‖_{C^m} ≤ C |t - t'|` and
`‖ψ_{μ_t} - ψ_{μ_{t'}}‖_∞ ≤ C |t - t'|`. -/
theorem nodeBelK_step7_lip_partial {s : ℝ≥0} (hs : 2 < (s : ℝ)) {m : ℕ}
    (hm : (s : ℝ) + 2 < m) (R : ℝ) :
    ∃ δ > 0, ∀ k : ℝ × ℂ → ℂ →L[ℝ] ℂ, ContDiff ℝ ∞ k → (∀ p, 0 < (k p 1).im) →
      (∀ t z, R < ‖z‖ → k (t, z) = nodeBel_Jc) →
      ∃ C ≥ 0, ∀ μ : ℝ → 𝓢(ℂ, ℂ),
        (∀ t ∈ Icc (-1 : ℝ) 1, ⇑(μ t) = fun z => nodeBel_muK (k (t, z))) →
        (∀ t ∈ Icc (-1 : ℝ) 1, tsupport (μ t) ⊆ closedBall 0 R) →
        (∀ t ∈ Icc (-1 : ℝ) 1, nodeBel_Cm m (μ t) < δ / 2) →
        ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1,
          nodeBel_Cm m (μ t - μ t') ≤ C * |t - t'| ∧
          ∀ z, ‖nodeBel_psi s (μ t) z - nodeBel_psi s (μ t') z‖ ≤ C * |t - t'| := by
  obtain ⟨δ, hδ, C₁, hC₁, H⟩ := nodeBelK_psi_lip_partial hs hm R
  refine ⟨δ, hδ, fun k hk hp hfar => ?_⟩
  have hF := nodeBelK_contDiff_muK hk hp
  have hFR : ∀ t z, R < ‖z‖ → nodeBel_muK (k (t, z)) = 0 := fun t z hz => by
    rw [hfar t z hz, nodeBel_muK_Jc]
  obtain ⟨C₂, hC₂, H₂⟩ := nodeBelK_Cm_lip (F := fun p => nodeBel_muK (k p)) hF hFR m
  refine ⟨max C₂ (C₁ * C₂), le_max_of_le_left hC₂, fun μ hμ hμR hμδ t ht t' ht' => ?_⟩
  have hlip := H₂ (μ t) (μ t') t t' ht ht' (hμ t ht) (hμ t' ht')
  refine ⟨hlip.trans (by gcongr; exact le_max_left _ _), fun z => ?_⟩
  have h := H (μ t') (μ t) (hμR t' ht') (hμR t ht) (hμδ t' ht') (hμδ t ht) z
  calc ‖nodeBel_psi s (μ t) z - nodeBel_psi s (μ t') z‖ ≤ C₁ * nodeBel_Cm m (μ t - μ t') := h
    _ ≤ C₁ * (C₂ * |t - t'|) := by gcongr
    _ ≤ max C₂ (C₁ * C₂) * |t - t'| := by
      rw [← mul_assoc]; gcongr; exact le_max_right _ _

/-- `p ↦ k_{μ(p)}` is smooth for smooth `μ` with `|μ| < 1`. -/
lemma nodeBelK_contDiff_kOf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : E → ℂ} (hμ : ContDiff ℝ ∞ μ) (hsup : ∀ p, ‖μ p‖ < 1) :
    ContDiff ℝ ∞ (fun p => nodeBel_kOf (μ p)) := by
  have hn : ContDiff ℝ ∞ (fun p => (Complex.normSq (μ p) : ℂ)) := by
    have e : (fun p => (Complex.normSq (μ p) : ℂ)) =
        fun p => μ p * Complex.conjCLE (μ p) := funext fun p => by
      simp [nodeBel_mul_conj]
    rw [e]
    exact hμ.mul (Complex.conjCLE.contDiff.comp hμ)
  have hd : ∀ p, (fun p => 1 - (Complex.normSq (μ p) : ℂ)) p ≠ 0 := fun p =>
    nodeBel_normSq_ne (hsup p)
  have hdi := (contDiff_const.sub hn).inv hd
  have ha : ContDiff ℝ ∞ (fun p => I * (1 + (Complex.normSq (μ p) : ℂ)) /
      (1 - (Complex.normSq (μ p) : ℂ))) := by
    simp only [div_eq_mul_inv]
    exact (contDiff_const.mul (contDiff_const.add hn)).mul hdi
  have hb : ContDiff ℝ ∞ (fun p => 2 * I * μ p / (1 - (Complex.normSq (μ p) : ℂ))) := by
    simp only [div_eq_mul_inv]
    exact (contDiff_const.mul hμ).mul hdi
  exact (ha.smul contDiff_const).add (hb.smul contDiff_const)

/-- **Witness** for `nodeBelK_step7_lip_partial` (`m = 6`, `R = 2`): for every `δ > 0`, the
family `k(t, z) = k_{sin t · μ₀(z)}` for a small nonzero `μ₀ ∈ C_c^∞` meets the hypotheses, with
`μ_t = sin t · μ₀` of `C^6` norm below `δ`, and `μ_1 ≠ μ_0`. -/
lemma nodeBelK_step7_witness {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℝ × ℂ → ℂ →L[ℝ] ℂ, ContDiff ℝ ∞ k ∧ (∀ p, 0 < (k p 1).im) ∧
      (∀ t z, 2 < ‖z‖ → k (t, z) = nodeBel_Jc) ∧
      ∃ μ : ℝ → 𝓢(ℂ, ℂ), (∀ t, ⇑(μ t) = fun z => nodeBel_muK (k (t, z))) ∧
        (∀ t, tsupport (μ t) ⊆ closedBall 0 2) ∧ (∀ t, nodeBel_Cm 6 (μ t) < δ) ∧
        μ 1 ≠ μ 0 := by
  obtain ⟨μ₀, h0, hR, hC⟩ := nodeBel_small_nbhd_witness_partial 6 le_rfl (lt_min hδ one_pos)
  have hsup : ∀ z, ‖μ₀ z‖ < 1 := fun z => by
    have h1 := SchwartzMap.norm_le_seminorm ℝ μ₀ z
    have h2 : SchwartzMap.seminorm ℝ 0 0 μ₀ ≤ nodeBel_Cm 6 μ₀ :=
      Finset.single_le_sum (f := fun i => SchwartzMap.seminorm ℝ 0 i μ₀)
        (fun i _ => apply_nonneg _ _) (Finset.mem_range.2 (by norm_num))
    linarith [min_le_right δ 1]
  set F : ℝ × ℂ → ℂ := fun p => (Real.sin p.1 : ℂ) * μ₀ p.2
  have hFs : ∀ p, ‖F p‖ < 1 := fun p => by
    simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |Real.sin p.1| * ‖μ₀ p.2‖ ≤ 1 * ‖μ₀ p.2‖ := by
          gcongr; exact Real.abs_sin_le_one _
      _ < 1 := by rw [one_mul]; exact hsup _
  have hF : ContDiff ℝ ∞ F :=
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp contDiff_fst)).mul
      ((μ₀.smooth ⊤).comp contDiff_snd)
  have hz0 : ∀ z : ℂ, 2 < ‖z‖ → μ₀ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h' => by
      have := hR h'; rw [mem_closedBall, dist_zero_right] at this; linarith
  refine ⟨fun p => nodeBel_kOf (F p), nodeBelK_contDiff_kOf hF hFs,
    fun p => nodeBel_kOf_im (hFs p), fun t z hz => ?_, fun t => Real.sin t • μ₀, ?_, ?_, ?_, ?_⟩
  · simp only [F, hz0 z hz, mul_zero, nodeBel_kOf_zero]
  · intro t
    funext z
    rw [nodeBel_muK_kOf (hFs _)]
    simp [F, Complex.real_smul]
  · intro t
    exact (tsupport_smul_subset_right (fun _ : ℂ => Real.sin t) ⇑μ₀).trans hR
  · intro t
    have e : nodeBel_Cm 6 (Real.sin t • μ₀) = |Real.sin t| * nodeBel_Cm 6 μ₀ := by
      rw [nodeBel_Cm, nodeBel_Cm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul_eq_mul, Real.norm_eq_abs]
    rw [e]
    have h0' : 0 ≤ nodeBel_Cm 6 μ₀ := Finset.sum_nonneg fun i _ => apply_nonneg _ _
    calc |Real.sin t| * nodeBel_Cm 6 μ₀ ≤ 1 * nodeBel_Cm 6 μ₀ := by
          gcongr; exact Real.abs_sin_le_one _
      _ < δ := by rw [one_mul]; linarith [min_le_left δ 1]
  · intro h
    apply h0
    have h1 : Real.sin 1 ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi one_pos
      (by linarith [Real.pi_gt_three])).ne'
    simp only [Real.sin_zero, zero_smul] at h
    exact (smul_eq_zero.1 h).resolve_left h1

end GWMemoir
