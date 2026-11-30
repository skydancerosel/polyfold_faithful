import GWMemoir.NodeBelKPar

/-!
# Step 7: differentiable dependence on a parameter

For a smooth family F(t, z) on ℝ × ℂ, zero for ‖z‖ > R, the slices μ_t = F(t, ·) depend
differentiably on t in C^m, and the normalized solutions ψ_{μ_t} and the cross-ratio coordinate
κ(t) = Nψ_{μ_t}(κ₀) depend C¹ on t, through the first-order expansion of
`nodeBel_psi_C1_partial` in `GWMemoir.NodeBelDiff`.

* `nodeBelP_comm`: ∂_t D_z^i F(t, ·)(z) = D_z^i (∂_tF)(t, ·)(z), by induction on i from the
  symmetry of the second derivative.
* `nodeBelP_dt`, `nodeBelP_dt_iter`: the t-derivative ∂_tF; all ∂_t^n F are smooth and zero for
  ‖z‖ > R. `nodeBelP_sl`: the slices as Schwartz maps.
* **`nodeBelP_Cm_deriv`** (item 1): ‖μ_{t'} − μ_t − (t' − t) μ̇_t‖_{C^m} ≤ C |t' − t|² and
  ‖μ̇_{t'} − μ̇_t‖_{C^m} ≤ C |t' − t| on [−1, 1], with μ̇_t = ∂_tF(t, ·).
  **`nodeBelP_Cm_smooth`**: the same for every ∂_t^n F, so t ↦ μ_t is C^∞ into C^m.
* `nodeBelP_psiD_bound`: the linear bounds on D_μψ hold for all ν supported in the disc.
* **`nodeBelP_psi_t_partial`** (item 2): ‖ψ_{μ_{t'}} − ψ_{μ_t} − (t' − t) D_{μ_t}ψ(μ̇_t)‖_∞ ≤
  C |t' − t|² and ‖D_{μ_{t'}}ψ(μ̇_{t'}) − D_{μ_t}ψ(μ̇_t)‖_∞ ≤ C |t' − t|;
  `nodeBelP_psi_hasDerivAt_partial`: pointwise derivative and Lipschitz derivative.
* **`nodeBelP_kappa_C1_partial`** (item 3): κ(t) = Nψ_{μ_t}(κ₀) is defined on [−1, 1] and C¹
  on (−1, 1).
* **`nodeBelP_step7_partial`**: the same for μ_t = μ_{k(t, ·)}, k a smooth family of complex
  structures equal to i outside the disc.
* Witnesses `nodeBelP_witness`, `nodeBelP_step7_witness`: F(t, z) = sin t · μ₀(z),
  k(t, z) = k_{sin t · μ₀(z)}, with μ̇_0 = μ₀ ≠ 0.
-/

set_option linter.unusedSectionVars false

open scoped Topology ContDiff Manifold NNReal SchwartzMap
open Set Function Filter Metric Complex

noncomputable section

namespace GWMemoir

/-! ## 1. `∂_t` commutes with `D_z^i` -/

/-- The derivative of a slice `w ↦ F(t, w)` is `DF(t, w)` restricted to the `ℂ` directions. -/
lemma nodeBelP_fderiv_slice {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : ℝ × ℂ → X} (hF : ContDiff ℝ ∞ F) (t : ℝ) (w : ℂ) :
    fderiv ℝ (fun w => F (t, w)) w =
      (fderiv ℝ F (t, w)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ) :=
  (((hF.differentiable (by simp)) (t, w)).hasFDerivAt.comp w
    (hasFDerivAt_prodMk_right t w)).fderiv

/-- **Symmetry of the mixed derivative**: `∂_t (∂_w F) = ∂_w (∂_t F)`. -/
lemma nodeBelP_mixed {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : ℝ × ℂ → X} (hF : ContDiff ℝ ∞ F) (p : ℝ × ℂ) :
    fderiv ℝ (fun q : ℝ × ℂ => fderiv ℝ (fun w => F (q.1, w)) q.2) p (1, 0) =
      fderiv ℝ (fun w => fderiv ℝ F (p.1, w) (1, 0)) p.2 := by
  have hF1 : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  have e1 : (fun q : ℝ × ℂ => fderiv ℝ (fun w => F (q.1, w)) q.2) =
      fun q => (fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ ℝ ℂ) := by
    funext q; exact nodeBelP_fderiv_slice hF q.1 q.2
  have hd2 : DifferentiableAt ℝ (fderiv ℝ F) p := hF1.differentiable (by simp) p
  have hA : HasFDerivAt (fun q => (fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ ℝ ℂ))
      (((ContinuousLinearMap.compL ℝ ℂ (ℝ × ℂ) X).flip (ContinuousLinearMap.inr ℝ ℝ ℂ)).comp
        (fderiv ℝ (fderiv ℝ F) p)) p :=
    (((ContinuousLinearMap.compL ℝ ℂ (ℝ × ℂ) X).flip
      (ContinuousLinearMap.inr ℝ ℝ ℂ)).hasFDerivAt).comp p hd2.hasFDerivAt
  have hG : ContDiff ℝ ∞ (fun q => fderiv ℝ F q (1, 0)) := hF1.clm_apply contDiff_const
  rw [e1, hA.fderiv, nodeBelP_fderiv_slice hG]
  have hsym := (hF.contDiffAt (x := p)).isSymmSndFDerivAt
    (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  have hB : HasFDerivAt (fun q => fderiv ℝ F q (1, 0))
      ((ContinuousLinearMap.apply ℝ X ((1 : ℝ), (0 : ℂ))).comp (fderiv ℝ (fderiv ℝ F) p)) p :=
    (ContinuousLinearMap.apply ℝ X ((1 : ℝ), (0 : ℂ))).hasFDerivAt.comp p hd2.hasFDerivAt
  rw [show ((p.1, p.2) : ℝ × ℂ) = p from rfl, hB.fderiv]
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.inr_apply]
  exact hsym _ _

/-- **`∂_t D_z^i F(t, ·)(z) = D_z^i (∂_t F)(t, ·)(z)`** for smooth `F` on `ℝ × ℂ`. -/
theorem nodeBelP_comm (i : ℕ) : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : ℝ × ℂ → X}, ContDiff ℝ ∞ F → ∀ (t : ℝ) (z : ℂ),
    HasDerivAt (fun s => iteratedFDeriv ℝ i (fun w => F (s, w)) z)
      (iteratedFDeriv ℝ i (fun w => fderiv ℝ F (t, w) (1, 0)) z) t := by
  induction i with
  | zero =>
    intro X _ _ F hF t z
    have h1 : HasDerivAt (fun s : ℝ => ((s, z) : ℝ × ℂ)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
    have h2 := ((hF.differentiable (by simp)) (t, z)).hasFDerivAt.comp_hasDerivAt t h1
    exact (continuousMultilinearCurryFin0 ℝ ℂ X).symm.hasFDerivAt.comp_hasDerivAt t h2
  | succ i ih =>
    intro X _ _ F hF t z
    set F₁ : ℝ × ℂ → ℂ →L[ℝ] X := fun q => fderiv ℝ (fun w => F (q.1, w)) q.2
    have hF₁ : ContDiff ℝ ∞ F₁ := by
      have e1 : F₁ = fun q => (fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ ℝ ℂ) := by
        funext q; exact nodeBelP_fderiv_slice hF q.1 q.2
      rw [e1]
      exact (hF.fderiv_right (by simp)).clm_comp contDiff_const
    have h := ih hF₁ t z
    have e2 : ∀ s, iteratedFDeriv ℝ (i + 1) (fun w => F (s, w)) z =
        (continuousMultilinearCurryRightEquiv' ℝ i ℂ X).symm
          (iteratedFDeriv ℝ i (fun w => F₁ (s, w)) z) := fun s => by
      rw [iteratedFDeriv_succ_eq_comp_right]; rfl
    have e3 : iteratedFDeriv ℝ (i + 1) (fun w => fderiv ℝ F (t, w) (1, 0)) z =
        (continuousMultilinearCurryRightEquiv' ℝ i ℂ X).symm
          (iteratedFDeriv ℝ i (fun w => fderiv ℝ F₁ (t, w) (1, 0)) z) := by
      rw [iteratedFDeriv_succ_eq_comp_right]
      congr 2
      funext w
      exact (nodeBelP_mixed hF (t, w)).symm
    simp only [e2, e3]
    exact (continuousMultilinearCurryRightEquiv' ℝ i ℂ X).symm.hasFDerivAt.comp_hasDerivAt t h


/-! ## 2. The `t`-derivative of a family and its slices -/

/-- The `t`-derivative `∂_t F(t, z)` of a family on `ℝ × ℂ`. -/
def nodeBelP_dt (F : ℝ × ℂ → ℂ) (p : ℝ × ℂ) : ℂ := fderiv ℝ F p (1, 0)

lemma nodeBelP_dt_smooth {F : ℝ × ℂ → ℂ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (nodeBelP_dt F) :=
  (hF.fderiv_right (by simp)).clm_apply contDiff_const

lemma nodeBelP_dt_far {F : ℝ × ℂ → ℂ} {R : ℝ} (hR : ∀ t z, R < ‖z‖ → F (t, z) = 0)
    (t : ℝ) (z : ℂ) (hz : R < ‖z‖) : nodeBelP_dt F (t, z) = 0 := by
  have hU : IsOpen {q : ℝ × ℂ | R < ‖q.2‖} :=
    isOpen_lt continuous_const (continuous_norm.comp continuous_snd)
  have hev : F =ᶠ[𝓝 (t, z)] fun _ => 0 := by
    filter_upwards [hU.mem_nhds (show R < ‖((t, z) : ℝ × ℂ).2‖ from hz)] with q hq
    simpa using hR q.1 q.2 hq
  rw [nodeBelP_dt, hev.fderiv_eq]; simp

/-- All `t`-derivatives `∂_t^n F` are smooth and vanish for `‖z‖ > R`. -/
lemma nodeBelP_dt_iter {F : ℝ × ℂ → ℂ} (hF : ContDiff ℝ ∞ F) {R : ℝ}
    (hR : ∀ t z, R < ‖z‖ → F (t, z) = 0) (n : ℕ) :
    ContDiff ℝ ∞ (nodeBelP_dt^[n] F) ∧ ∀ t z, R < ‖z‖ → (nodeBelP_dt^[n] F) (t, z) = 0 := by
  induction n with
  | zero => exact ⟨hF, hR⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨nodeBelP_dt_smooth ih.1, nodeBelP_dt_far ih.2⟩

lemma nodeBelP_slice_cs {F : ℝ × ℂ → ℂ} {R : ℝ} (hR : ∀ t z, R < ‖z‖ → F (t, z) = 0)
    (t : ℝ) : HasCompactSupport (fun z => F (t, z)) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) R) fun z hz => hR t z ?_
  rw [mem_closedBall, dist_zero_right] at hz; linarith

/-- The slice `z ↦ F(t, z)` as a Schwartz map. -/
def nodeBelP_sl {F : ℝ × ℂ → ℂ} (hF : ContDiff ℝ ∞ F) {R : ℝ}
    (hR : ∀ t z, R < ‖z‖ → F (t, z) = 0) (t : ℝ) : 𝓢(ℂ, ℂ) :=
  (nodeBelP_slice_cs hR t).toSchwartzMap (hF.comp (contDiff_const.prodMk contDiff_id))

lemma nodeBelP_sl_coe {F : ℝ × ℂ → ℂ} (hF : ContDiff ℝ ∞ F) {R : ℝ}
    (hR : ∀ t z, R < ‖z‖ → F (t, z) = 0) (t : ℝ) :
    ⇑(nodeBelP_sl hF hR t) = fun z => F (t, z) := rfl

lemma nodeBelP_tsupport {μ : 𝓢(ℂ, ℂ)} {F : ℝ × ℂ → ℂ} {R : ℝ}
    (hR : ∀ t z, R < ‖z‖ → F (t, z) = 0) {t : ℝ} (hμ : ⇑μ = fun z => F (t, z)) :
    tsupport μ ⊆ closedBall 0 R := by
  refine closure_minimal (fun z hz => ?_) isClosed_closedBall
  rw [mem_closedBall, dist_zero_right]
  by_contra h
  exact hz (by rw [hμ]; exact hR t z (lt_of_not_ge h))

/-! ## 3. Item 1: `t ↦ μ_t` is differentiable into `C^m` -/

/-- **First-order expansion in `C^i`**: for `t, t' ∈ [-1, 1]`,
`‖D^i μ_{t'} - D^i μ_t - (t' - t) D^i ∂_tμ_t‖ ≤ C |t' - t|²`, pointwise in `z`. -/
lemma nodeBelP_slice_expand {F : ℝ × ℂ → ℂ} (hF : ContDiff ℝ ∞ F) {R : ℝ}
    (hR : ∀ t z, R < ‖z‖ → F (t, z) = 0) (i : ℕ) :
    ∃ C ≥ 0, ∀ t t' : ℝ, t ∈ Icc (-1 : ℝ) 1 → t' ∈ Icc (-1 : ℝ) 1 → ∀ z : ℂ,
      ‖iteratedFDeriv ℝ i (fun z => F (t', z)) z - iteratedFDeriv ℝ i (fun z => F (t, z)) z -
        (t' - t) • iteratedFDeriv ℝ i (fun z => nodeBelP_dt F (t, z)) z‖ ≤
        C * |t' - t| ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := nodeBelK_slice_lip (nodeBelP_dt_smooth hF) (nodeBelP_dt_far hR) i
  refine ⟨C, hC0, fun t t' ht ht' z => ?_⟩
  set g : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin i => ℂ) ℂ :=
    fun s => iteratedFDeriv ℝ i (fun z => F (s, z)) z
  set g' : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin i => ℂ) ℂ :=
    fun s => iteratedFDeriv ℝ i (fun z => nodeBelP_dt F (s, z)) z
  have hg : ∀ s, HasDerivAt g (g' s) s := fun s => nodeBelP_comm i hF s z
  set φ := fun s => g s - (s - t) • g' t
  have hφ : ∀ s, HasDerivAt φ (g' s - g' t) s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => (s - t) • g' t) ((1 : ℝ) • g' t) s :=
      ((hasDerivAt_id s).sub_const t).smul_const (g' t)
    rw [one_smul] at h1
    exact (hg s).sub h1
  have hsub : uIcc t t' ⊆ Icc (-1 : ℝ) 1 := uIcc_subset_Icc ht ht'
  have hbd : ∀ s ∈ uIcc t t', ‖g' s - g' t‖ ≤ C * |t' - t| := fun s hs => by
    exact (hC s t (hsub hs) ht z).trans
      (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hs) hC0)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hφ s).hasDerivWithinAt) hbd (convex_uIcc t t') left_mem_uIcc right_mem_uIcc
  have e : φ t' - φ t = g t' - g t - (t' - t) • g' t := by
    change (g t' - (t' - t) • g' t) - (g t - (t - t) • g' t) = _
    have h0 : (t - t) • g' t = 0 := by rw [sub_self]; exact zero_smul ℝ (g' t)
    rw [h0]
    abel
  rw [e, Real.norm_eq_abs] at h
  calc _ = ‖g t' - g t - (t' - t) • g' t‖ := rfl
    _ ≤ C * |t' - t| * |t' - t| := h
    _ = C * |t' - t| ^ 2 := by ring

/-- **Item 1: `t ↦ μ_t` is differentiable into `C^m`.** For `F` smooth on `ℝ × ℂ` and zero for
`‖z‖ > R`, with Schwartz maps `μ_t = F(t, ·)` and `μ̇_t = ∂_tF(t, ·)`:
`‖μ_{t'} - μ_t - (t' - t) μ̇_t‖_{C^m} ≤ C |t' - t|²` and `‖μ̇_{t'} - μ̇_t‖_{C^m} ≤ C |t' - t|`
on `[-1, 1]`. -/
theorem nodeBelP_Cm_deriv {F : ℝ × ℂ → ℂ} (hF : ContDiff ℝ ∞ F) {R : ℝ}
    (hR : ∀ t z, R < ‖z‖ → F (t, z) = 0) (m : ℕ) :
    ∃ C ≥ 0, ∀ μ μ' ν ν' : 𝓢(ℂ, ℂ), ∀ t t' : ℝ, t ∈ Icc (-1 : ℝ) 1 → t' ∈ Icc (-1 : ℝ) 1 →
      ⇑μ = (fun z => F (t, z)) → ⇑μ' = (fun z => F (t', z)) →
      ⇑ν = (fun z => nodeBelP_dt F (t, z)) → ⇑ν' = (fun z => nodeBelP_dt F (t', z)) →
      nodeBel_Cm m (μ' - μ - (t' - t) • ν) ≤ C * |t' - t| ^ 2 ∧
      nodeBel_Cm m (ν' - ν) ≤ C * |t' - t| := by
  choose C hC0 hC using fun i => nodeBelP_slice_expand hF hR i
  obtain ⟨C₂, hC₂, H₂⟩ := nodeBelK_Cm_lip (nodeBelP_dt_smooth hF) (nodeBelP_dt_far hR) m
  set C₁ := ∑ i ∈ Finset.range (m + 1), C i
  have hC₁ : 0 ≤ C₁ := Finset.sum_nonneg fun i _ => hC0 i
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun μ μ' ν ν' t t' ht ht' hμ hμ' hν hν' => ⟨?_, ?_⟩⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    rw [nodeBel_Cm, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    refine SchwartzMap.seminorm_le_bound ℝ 0 i _ (by positivity [hC0 i]) fun z => ?_
    have e : ⇑(μ' - μ - (t' - t) • ν) = ⇑μ' - ⇑μ - (t' - t) • ⇑ν := rfl
    have a1 : ContDiffAt ℝ i (⇑μ' - ⇑μ) z := ((μ'.smooth i).sub (μ.smooth i)).contDiffAt
    have a2 : ContDiffAt ℝ i ((t' - t) • ⇑ν) z := ((ν.smooth i).const_smul (t' - t)).contDiffAt
    rw [pow_zero, one_mul, e, iteratedFDeriv_sub_apply a1 a2,
      iteratedFDeriv_sub_apply ((μ'.smooth i).contDiffAt) ((μ.smooth i).contDiffAt),
      iteratedFDeriv_const_smul_apply ((ν.smooth i).contDiffAt), hμ, hμ', hν]
    exact hC i t t' ht ht' z
  · refine (H₂ ν' ν t' t ht' ht hν' hν).trans ?_
    gcongr
    exact le_max_right _ _

/-- **`t ↦ μ_t` is `C^∞` into `C^m`**: every `t`-derivative `∂_t^n F` is again smooth and zero for
`‖z‖ > R`, and its slices satisfy the first-order expansion of `nodeBelP_Cm_deriv` with derivative
the slices of `∂_t^{n+1} F`. -/
theorem nodeBelP_Cm_smooth {F : ℝ × ℂ → ℂ} (hF : ContDiff ℝ ∞ F) {R : ℝ}
    (hR : ∀ t z, R < ‖z‖ → F (t, z) = 0) (m n : ℕ) :
    ∃ C ≥ 0, ∀ μ μ' ν ν' : 𝓢(ℂ, ℂ), ∀ t t' : ℝ, t ∈ Icc (-1 : ℝ) 1 → t' ∈ Icc (-1 : ℝ) 1 →
      ⇑μ = (fun z => (nodeBelP_dt^[n] F) (t, z)) →
      ⇑μ' = (fun z => (nodeBelP_dt^[n] F) (t', z)) →
      ⇑ν = (fun z => (nodeBelP_dt^[n + 1] F) (t, z)) →
      ⇑ν' = (fun z => (nodeBelP_dt^[n + 1] F) (t', z)) →
      nodeBel_Cm m (μ' - μ - (t' - t) • ν) ≤ C * |t' - t| ^ 2 ∧
      nodeBel_Cm m (ν' - ν) ≤ C * |t' - t| := by
  obtain ⟨h1, h2⟩ := nodeBelP_dt_iter hF hR n
  rw [Function.iterate_succ_apply']
  exact nodeBelP_Cm_deriv h1 h2 m


/-! ## 4. Item 2: `t ↦ ψ_{μ_t}` is `C¹` into the sup norm -/

lemma nodeBelP_ofReal_smul (c : ℝ) (ν : 𝓢(ℂ, ℂ)) : ((c : ℂ) • ν) = c • ν := by
  ext z
  change (c : ℂ) * ν z = c • ν z
  rw [Complex.real_smul]

lemma nodeBelP_Cm_smul (m : ℕ) (c : ℝ) (ν : 𝓢(ℂ, ℂ)) :
    nodeBel_Cm m (c • ν) = |c| * nodeBel_Cm m ν := by
  rw [nodeBel_Cm, nodeBel_Cm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul_eq_mul, Real.norm_eq_abs]

lemma nodeBelP_tsupport_smul {ν : 𝓢(ℂ, ℂ)} {R : ℝ} (h : tsupport ν ⊆ closedBall 0 R)
    (c : ℝ) : tsupport (c • ν) ⊆ closedBall 0 R :=
  (tsupport_smul_subset_right (fun _ : ℂ => c) ⇑ν).trans h

/-- **Linear bounds for `D_μψ` on the whole disc space**: the bounds of
`nodeBel_psi_C1_partial` on `D_μ ν` hold for every `ν` supported in the disc, by scaling. -/
lemma nodeBelP_psiD_bound {s : ℝ≥0} (hs : 2 < (s : ℝ)) {m : ℕ} (hm : (s : ℝ) + 2 < m)
    (R : ℝ) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ μ μ' ν : 𝓢(ℂ, ℂ), tsupport μ ⊆ closedBall 0 R →
      tsupport μ' ⊆ closedBall 0 R → tsupport ν ⊆ closedBall 0 R →
      nodeBel_Cm m μ < δ → nodeBel_Cm m μ' < δ →
      (nodeBel_Cm m ν < δ → ∀ z, ‖nodeBel_psi s (μ + ν) z - nodeBel_psi s μ z -
        nodeBel_psiD s μ ν z‖ ≤ C * nodeBel_Cm m ν ^ 2) ∧
      (∀ z, ‖nodeBel_psiD s μ ν z‖ ≤ C * nodeBel_Cm m ν) ∧
      (∀ z, ‖nodeBel_psiD s μ ν z - nodeBel_psiD s μ' ν z‖ ≤
        C * nodeBel_Cm m (μ - μ') * nodeBel_Cm m ν) := by
  obtain ⟨δ, hδ, C, hC, H⟩ := nodeBel_psi_C1_partial (m := m) hs hm R
  refine ⟨δ, hδ, C, hC, fun μ μ' ν hμ hμ' hν hμδ hμδ' => ⟨fun hνδ => (H μ μ' ν hμ hμ' hν hμδ
    hμδ' hνδ).1, ?_⟩⟩
  have hν0 := nodeBel_Cm_nonneg m ν
  set c : ℝ := δ / (2 * (nodeBel_Cm m ν + 1))
  have hc : 0 < c := by positivity
  have hcν : nodeBel_Cm m (c • ν) < δ := by
    rw [nodeBelP_Cm_smul, abs_of_pos hc]
    have h2 : c * nodeBel_Cm m ν ≤ δ / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  obtain ⟨-, h2, h3⟩ := H μ μ' (c • ν) hμ hμ' (nodeBelP_tsupport_smul hν c) hμδ hμδ' hcν
  have e : ∀ μ₁ z, nodeBel_psiD s μ₁ (c • ν) z = c * nodeBel_psiD s μ₁ ν z := fun μ₁ z => by
    rw [← nodeBelP_ofReal_smul, nodeBel_psiD_smul]
  have hn : ∀ w : ℂ, ‖(c : ℂ) * w‖ = c * ‖w‖ := fun w => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  rw [nodeBelP_Cm_smul, abs_of_pos hc] at h2 h3
  refine ⟨fun z => ?_, fun z => ?_⟩
  · have := h2 z
    rw [e, hn] at this
    nlinarith
  · have := h3 z
    rw [e, e, ← mul_sub, hn] at this
    have h0 := nodeBel_Cm_nonneg m (μ - μ')
    nlinarith [norm_nonneg (nodeBel_psiD s μ ν z - nodeBel_psiD s μ' ν z)]

/-- A quadratic remainder on a neighbourhood gives a derivative. -/
lemma nodeBelP_hasDerivAt_of_quad {f : ℝ → ℂ} {f' : ℂ} {t C : ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 t)
    (h : ∀ t' ∈ U, ‖f t' - f t - ((t' - t : ℝ) : ℂ) * f'‖ ≤ C * |t' - t| ^ 2) :
    HasDerivAt f f' t := by
  rw [hasDerivAt_iff_isLittleO]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun x => ‖x - t‖ ^ 2) ?_
    (Asymptotics.isLittleO_pow_sub_sub t one_lt_two)
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hU] with x hx
  have := h x hx
  simp only [Complex.real_smul, norm_pow, Real.norm_eq_abs, abs_abs]
  exact this


/-- **Item 2: `t ↦ ψ_{μ_t}` is `C¹` into the sup norm.** For `F` smooth on `ℝ × ℂ`, zero for
`‖z‖ > R`, with `μ_t = F(t, ·)` small in `C^m` and `μ̇_t = ∂_tF(t, ·)`, on `[-1, 1]`:
`‖ψ_{μ_{t'}} - ψ_{μ_t} - (t' - t) D_{μ_t}ψ(μ̇_t)‖_∞ ≤ C |t' - t|²` and
`‖D_{μ_{t'}}ψ(μ̇_{t'}) - D_{μ_t}ψ(μ̇_t)‖_∞ ≤ C |t' - t|`. -/
theorem nodeBelP_psi_t_partial {s : ℝ≥0} (hs : 2 < (s : ℝ)) {m : ℕ} (hm : (s : ℝ) + 2 < m)
    (R : ℝ) :
    ∃ δ > 0, ∀ F : ℝ × ℂ → ℂ, ContDiff ℝ ∞ F → (∀ t z, R < ‖z‖ → F (t, z) = 0) →
      ∃ C ≥ 0, ∀ μ ν : ℝ → 𝓢(ℂ, ℂ),
        (∀ t ∈ Icc (-1 : ℝ) 1, ⇑(μ t) = fun z => F (t, z)) →
        (∀ t ∈ Icc (-1 : ℝ) 1, ⇑(ν t) = fun z => nodeBelP_dt F (t, z)) →
        (∀ t ∈ Icc (-1 : ℝ) 1, nodeBel_Cm m (μ t) < δ) →
        ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1, ∀ z,
          ‖nodeBel_psi s (μ t') z - nodeBel_psi s (μ t) z -
            ((t' - t : ℝ) : ℂ) * nodeBel_psiD s (μ t) (ν t) z‖ ≤ C * |t' - t| ^ 2 ∧
          ‖nodeBel_psiD s (μ t') (ν t') z - nodeBel_psiD s (μ t) (ν t) z‖ ≤
            C * |t' - t| := by
  obtain ⟨δ₀, hδ₀, C₀, hC₀, H⟩ := nodeBelP_psiD_bound hs hm R
  have hd0 := nodeBel_d0_pos s m R
  refine ⟨min (δ₀ / 2) (nodeBel_d0 s m R), lt_min (by positivity) hd0, fun F hF hR => ?_⟩
  have hG := nodeBelP_dt_smooth hF
  have hGR := nodeBelP_dt_far hR
  obtain ⟨C₁, hC₁, H₁⟩ := nodeBelP_Cm_deriv hF hR m
  obtain ⟨C₂, hC₂, H₂⟩ := nodeBelK_Cm_lip hF hR m
  set ν0 := nodeBelP_sl hG hGR 0
  set B := nodeBel_Cm m ν0 + C₁
  have hB : 0 ≤ B := add_nonneg (nodeBel_Cm_nonneg m ν0) hC₁
  refine ⟨C₀ * C₂ ^ 2 + C₀ * C₁ + C₀ * C₂ * B, by positivity,
    fun μ ν hμ hν hμδ t ht t' ht' z => ?_⟩
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hμR : ∀ t ∈ Icc (-1 : ℝ) 1, tsupport (μ t) ⊆ closedBall 0 R := fun t ht =>
    nodeBelP_tsupport hR (hμ t ht)
  have hνR : ∀ t ∈ Icc (-1 : ℝ) 1, tsupport (ν t) ⊆ closedBall 0 R := fun t ht =>
    nodeBelP_tsupport hGR (hν t ht)
  have hμ0 : ∀ t ∈ Icc (-1 : ℝ) 1, nodeBel_Cm m (μ t) < δ₀ / 2 := fun t ht =>
    lt_of_lt_of_le (hμδ t ht) (min_le_left _ _)
  have hμd : ∀ t ∈ Icc (-1 : ℝ) 1, nodeBel_Cm m (μ t) ≤ nodeBel_d0 s m R := fun t ht =>
    (hμδ t ht).le.trans (min_le_right _ _)
  have hμ1 : ∀ t ∈ Icc (-1 : ℝ) 1, nodeBel_Cm m (μ t) < δ₀ := fun t ht => by
    linarith [hμ0 t ht]
  set Δ := t' - t
  have hΔ : 0 ≤ |Δ| := abs_nonneg _
  obtain ⟨hE1, hE2⟩ := H₁ (μ t) (μ t') (ν t) (ν t') t t' ht ht' (hμ t ht) (hμ t' ht')
    (hν t ht) (hν t' ht')
  have hW := H₂ (μ t') (μ t) t' t ht' ht (hμ t' ht') (hμ t ht)
  set w := μ t' - μ t
  set u := Δ • ν t
  have hwR : tsupport w ⊆ closedBall 0 R := nodeBelK_tsupport_sub (hμR t' ht') (hμR t ht)
  have huR : tsupport u ⊆ closedBall 0 R := nodeBelP_tsupport_smul (hνR t ht) Δ
  have hwuR : tsupport (w - u) ⊆ closedBall 0 R := nodeBelK_tsupport_sub hwR huR
  have hwδ : nodeBel_Cm m w < δ₀ := lt_of_le_of_lt (nodeBelK_Cm_sub_le m _ _)
    (by linarith [hμ0 t ht, hμ0 t' ht'])
  have hu : ∀ μ₁, nodeBel_psiD s μ₁ u z = (Δ : ℂ) * nodeBel_psiD s μ₁ (ν t) z := fun μ₁ => by
    change nodeBel_psiD s μ₁ (Δ • ν t) z = _
    rw [← nodeBelP_ofReal_smul, nodeBel_psiD_smul]
  constructor
  · obtain ⟨hq, -, -⟩ := H (μ t) (μ t) w (hμR t ht) (hμR t ht) hwR (hμ1 t ht) (hμ1 t ht)
    have hq' := hq hwδ z
    obtain ⟨-, hl, -⟩ := H (μ t) (μ t) (w - u) (hμR t ht) (hμR t ht) hwuR (hμ1 t ht)
      (hμ1 t ht)
    have hl' := hl z
    have ea : μ t + w = μ t' := by simp [w]
    have eb : nodeBel_psiD s (μ t) w z = nodeBel_psiD s (μ t) (w - u) z +
        nodeBel_psiD s (μ t) u z := by
      rw [← nodeBel_psiD_add (by linarith) hm (hμR t ht) hwuR huR (hμd t ht), sub_add_cancel]
    rw [ea, eb, hu] at hq'
    have hsplit : nodeBel_psi s (μ t') z - nodeBel_psi s (μ t) z -
          (Δ : ℂ) * nodeBel_psiD s (μ t) (ν t) z =
        (nodeBel_psi s (μ t') z - nodeBel_psi s (μ t) z -
          (nodeBel_psiD s (μ t) (w - u) z + (Δ : ℂ) * nodeBel_psiD s (μ t) (ν t) z)) +
        nodeBel_psiD s (μ t) (w - u) z := by ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have hw0 := nodeBel_Cm_nonneg m w
    have k1 : C₀ * nodeBel_Cm m w ^ 2 ≤ C₀ * C₂ ^ 2 * |Δ| ^ 2 := by
      rw [mul_assoc, ← mul_pow]; gcongr
    have k2 : C₀ * nodeBel_Cm m (w - u) ≤ C₀ * C₁ * |Δ| ^ 2 := by
      rw [mul_assoc]; gcongr
    nlinarith [mul_nonneg (mul_nonneg hC₀ hC₂) hB, sq_nonneg |Δ|]
  · obtain ⟨-, hl, -⟩ := H (μ t') (μ t') (ν t' - ν t) (hμR t' ht') (hμR t' ht')
      (nodeBelK_tsupport_sub (hνR t' ht') (hνR t ht)) (hμ1 t' ht') (hμ1 t' ht')
    obtain ⟨-, -, hd⟩ := H (μ t') (μ t) (ν t) (hμR t' ht') (hμR t ht) (hνR t ht)
      (hμ1 t' ht') (hμ1 t ht)
    have hl' := hl z
    have hd' := hd z
    have ea : nodeBel_psiD s (μ t') (ν t') z = nodeBel_psiD s (μ t') (ν t' - ν t) z +
        nodeBel_psiD s (μ t') (ν t) z := by
      rw [← nodeBel_psiD_add (by linarith) hm (hμR t' ht')
        (nodeBelK_tsupport_sub (hνR t' ht') (hνR t ht)) (hνR t ht) (hμd t' ht'), sub_add_cancel]
    have hsplit : nodeBel_psiD s (μ t') (ν t') z - nodeBel_psiD s (μ t) (ν t) z =
        nodeBel_psiD s (μ t') (ν t' - ν t) z +
          (nodeBel_psiD s (μ t') (ν t) z - nodeBel_psiD s (μ t) (ν t) z) := by
      rw [ea]; ring
    have hνB : nodeBel_Cm m (ν t) ≤ B := by
      have h := (H₁ (nodeBelP_sl hF hR 0) (μ t) ν0 (ν t) 0 t h0 ht rfl (hμ t ht) rfl
        (hν t ht)).2
      have ht1 : |t - 0| ≤ 1 := by rw [sub_zero, abs_le]; exact ⟨ht.1, ht.2⟩
      have e : ν t = (ν t - ν0) + ν0 := (sub_add_cancel _ _).symm
      calc nodeBel_Cm m (ν t) ≤ nodeBel_Cm m (ν t - ν0) + nodeBel_Cm m ν0 := by
            conv_lhs => rw [e]
            exact nodeBel_Cm_add m _ _
        _ ≤ C₁ * 1 + nodeBel_Cm m ν0 := by gcongr; exact h.trans (by gcongr)
        _ = B := by ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have hν0' := nodeBel_Cm_nonneg m (ν t)
    have k1 : C₀ * nodeBel_Cm m (ν t' - ν t) ≤ C₀ * C₁ * |Δ| := by
      rw [mul_assoc]; gcongr
    have k2 : C₀ * nodeBel_Cm m (μ t' - μ t) * nodeBel_Cm m (ν t) ≤ C₀ * C₂ * B * |Δ| := by
      calc C₀ * nodeBel_Cm m (μ t' - μ t) * nodeBel_Cm m (ν t) ≤ C₀ * (C₂ * |Δ|) * B := by
            gcongr
        _ = C₀ * C₂ * B * |Δ| := by ring
    nlinarith [mul_nonneg hC₀ (sq_nonneg C₂)]


/-- **`t ↦ ψ_{μ_t}(z)` is `C¹`**: under the hypotheses of `nodeBelP_psi_t_partial`, for every
`z` the map `t ↦ ψ_{μ_t}(z)` has derivative `D_{μ_t}ψ(μ̇_t)(z)` on `(-1, 1)`, and this derivative
is Lipschitz (hence continuous) in `t` on `[-1, 1]`, uniformly in `z`. -/
theorem nodeBelP_psi_hasDerivAt_partial {s : ℝ≥0} (hs : 2 < (s : ℝ)) {m : ℕ}
    (hm : (s : ℝ) + 2 < m) (R : ℝ) :
    ∃ δ > 0, ∀ F : ℝ × ℂ → ℂ, ContDiff ℝ ∞ F → (∀ t z, R < ‖z‖ → F (t, z) = 0) →
      ∃ C ≥ 0, ∀ μ ν : ℝ → 𝓢(ℂ, ℂ),
        (∀ t ∈ Icc (-1 : ℝ) 1, ⇑(μ t) = fun z => F (t, z)) →
        (∀ t ∈ Icc (-1 : ℝ) 1, ⇑(ν t) = fun z => nodeBelP_dt F (t, z)) →
        (∀ t ∈ Icc (-1 : ℝ) 1, nodeBel_Cm m (μ t) < δ) → ∀ z,
          (∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun t => nodeBel_psi s (μ t) z)
            (nodeBel_psiD s (μ t) (ν t) z) t) ∧
          LipschitzOnWith (Real.toNNReal C) (fun t => nodeBel_psiD s (μ t) (ν t) z)
            (Icc (-1 : ℝ) 1) := by
  obtain ⟨δ, hδ, H⟩ := nodeBelP_psi_t_partial hs hm R
  refine ⟨δ, hδ, fun F hF hR => ?_⟩
  obtain ⟨C, hC, H'⟩ := H F hF hR
  refine ⟨C, hC, fun μ ν hμ hν hμδ z => ⟨fun t ht => ?_, ?_⟩⟩
  · have ht' : t ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self ht
    exact nodeBelP_hasDerivAt_of_quad (Icc_mem_nhds ht.1 ht.2)
      fun t' ht'' => (H' μ ν hμ hν hμδ t ht' t' ht'' z).1
  · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ hC]
    exact (H' μ ν hμ hν hμδ y hy x hx z).2

/-- **Item 3: `t ↦ κ(t) = Nψ_{μ_t}(κ₀)` is `C¹`.** Under the hypotheses of
`nodeBelP_psi_t_partial`, with `μ_t` also small for `nodeBel_psi_data_partial`, for every `κ₀`
the normalized cross-ratio coordinate `κ(t) = (ψ_{μ_t}(κ₀) - ψ_{μ_t}(0)) /
(ψ_{μ_t}(1) - ψ_{μ_t}(0))` is well defined on `[-1, 1]` and `C¹` on `(-1, 1)`. -/
theorem nodeBelP_kappa_C1_partial {s : ℝ≥0} (hs : 2 < (s : ℝ)) {m : ℕ}
    (hm : (s : ℝ) + 2 < m) (R : ℝ) :
    ∃ δ > 0, ∀ F : ℝ × ℂ → ℂ, ContDiff ℝ ∞ F → (∀ t z, R < ‖z‖ → F (t, z) = 0) →
      ∀ μ ν : ℝ → 𝓢(ℂ, ℂ),
        (∀ t ∈ Icc (-1 : ℝ) 1, ⇑(μ t) = fun z => F (t, z)) →
        (∀ t ∈ Icc (-1 : ℝ) 1, ⇑(ν t) = fun z => nodeBelP_dt F (t, z)) →
        (∀ t ∈ Icc (-1 : ℝ) 1, nodeBel_Cm m (μ t) < δ) → ∀ κ₀ : ℂ,
          (∀ t ∈ Icc (-1 : ℝ) 1, nodeBel_psi s (μ t) 1 ≠ nodeBel_psi s (μ t) 0) ∧
          ContDiffOn ℝ 1 (fun t => nodeBel_N (nodeBel_psi s (μ t)) κ₀) (Ioo (-1 : ℝ) 1) := by
  obtain ⟨δ₁, hδ₁, H₁⟩ := nodeBelP_psi_hasDerivAt_partial hs hm R
  obtain ⟨δ₂, hδ₂, H₂⟩ := nodeBel_psi_data_partial hs hm R
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun F hF hR μ ν hμ hν hμδ κ₀ => ?_⟩
  obtain ⟨C, -, H⟩ := H₁ F hF hR
  have hne : ∀ t ∈ Icc (-1 : ℝ) 1, nodeBel_psi s (μ t) 1 ≠ nodeBel_psi s (μ t) 0 := by
    intro t ht h
    obtain ⟨-, ⟨e, he, -⟩, -⟩ := H₂ (μ t) (nodeBelP_tsupport hR (hμ t ht))
      (lt_of_lt_of_le (hμδ t ht) (min_le_right _ _))
    rw [← he] at h
    exact one_ne_zero (e.injective h)
  refine ⟨hne, ?_⟩
  have hδ' : ∀ t ∈ Icc (-1 : ℝ) 1, nodeBel_Cm m (μ t) < δ₁ := fun t ht =>
    lt_of_lt_of_le (hμδ t ht) (min_le_left _ _)
  set f : ℂ → ℝ → ℂ := fun z t => nodeBel_psi s (μ t) z
  set f' : ℂ → ℝ → ℂ := fun z t => nodeBel_psiD s (μ t) (ν t) z
  have hd : ∀ z, ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (f z) (f' z t) t := fun z =>
    (H μ ν hμ hν hδ' z).1
  have hc' : ∀ z, ContinuousOn (f' z) (Ioo (-1 : ℝ) 1) := fun z =>
    ((H μ ν hμ hν hδ' z).2.continuousOn).mono Ioo_subset_Icc_self
  have hc : ∀ z, ContinuousOn (f z) (Ioo (-1 : ℝ) 1) := fun z t ht =>
    (hd z t ht).continuousAt.continuousWithinAt
  set A := fun t => f κ₀ t - f 0 t
  set D := fun t => f 1 t - f 0 t
  set A' := fun t => f' κ₀ t - f' 0 t
  set D' := fun t => f' 1 t - f' 0 t
  have hD : ∀ t ∈ Ioo (-1 : ℝ) 1, D t ≠ 0 := fun t ht =>
    sub_ne_zero.2 (hne t (Ioo_subset_Icc_self ht))
  set κ' := fun t => (A' t * D t - A t * D' t) / D t ^ 2
  have e : (fun t => nodeBel_N (nodeBel_psi s (μ t)) κ₀) = fun t => A t / D t := by
    funext t; simp only [nodeBel_N, A, D, f, inv_mul_eq_div]
  have hk : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun t => A t / D t) (κ' t) t := fun t ht =>
    (((hd κ₀ t ht).sub (hd 0 t ht))).div ((hd 1 t ht).sub (hd 0 t ht)) (hD t ht)
  have hkc : ContinuousOn κ' (Ioo (-1 : ℝ) 1) := by
    refine ContinuousOn.div ?_ ((((hc 1).sub (hc 0))).pow 2) fun t ht => pow_ne_zero 2 (hD t ht)
    exact (((hc' κ₀).sub (hc' 0)).mul ((hc 1).sub (hc 0))).sub
      (((hc κ₀).sub (hc 0)).mul ((hc' 1).sub (hc' 0)))
  rw [e, show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun t ht => (hk t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact hkc.congr fun t ht => (hk t ht).deriv


/-! ## 5. Witnesses -/

/-- `∂_t (sin t · μ₀(z)) = cos t · μ₀(z)`. -/
lemma nodeBelP_dt_sin (μ₀ : 𝓢(ℂ, ℂ)) (t : ℝ) (z : ℂ) :
    nodeBelP_dt (fun p : ℝ × ℂ => (Real.sin p.1 : ℂ) * μ₀ p.2) (t, z) =
      (Real.cos t : ℂ) * μ₀ z := by
  have hF : ContDiff ℝ ∞ (fun p : ℝ × ℂ => (Real.sin p.1 : ℂ) * μ₀ p.2) :=
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp contDiff_fst)).mul
      ((μ₀.smooth ⊤).comp contDiff_snd)
  have h1 : HasDerivAt (fun s : ℝ => ((s, z) : ℝ × ℂ)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
  have h2 := ((hF.differentiable (by simp)) (t, z)).hasFDerivAt.comp_hasDerivAt t h1
  have h3 : HasDerivAt (fun s : ℝ => (Real.sin s : ℂ) * μ₀ z) ((Real.cos t : ℂ) * μ₀ z) t :=
    (Real.hasDerivAt_sin t).ofReal_comp.mul_const (μ₀ z)
  exact h2.unique h3

/-- **Witness** for `nodeBelP_comm`, `nodeBelP_Cm_deriv`, `nodeBelP_Cm_smooth`,
`nodeBelP_psi_t_partial`, `nodeBelP_psi_hasDerivAt_partial` and `nodeBelP_kappa_C1_partial`
(with `s = 3`, `m = 6`, `R = 2`, see `nodeBel_psi_C1_witness`): for every `δ > 0` the family
`F(t, z) = sin t · μ₀(z)` for a small nonzero `μ₀ ∈ C_c^∞` is smooth, zero for `‖z‖ > 2`, with
`μ_t = sin t · μ₀` of `C^6` norm below `δ`, `μ̇_t = cos t · μ₀`, and `μ̇_0 ≠ 0`. -/
lemma nodeBelP_witness {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : ℝ × ℂ → ℂ, ContDiff ℝ ∞ F ∧ (∀ t z, 2 < ‖z‖ → F (t, z) = 0) ∧
      ∃ μ ν : ℝ → 𝓢(ℂ, ℂ), (∀ t, ⇑(μ t) = fun z => F (t, z)) ∧
        (∀ t, ⇑(ν t) = fun z => nodeBelP_dt F (t, z)) ∧ (∀ t, nodeBel_Cm 6 (μ t) < δ) ∧
        ν 0 ≠ 0 := by
  obtain ⟨μ₀, h0, hR, hC⟩ := nodeBel_small_nbhd_witness_partial 6 le_rfl hδ
  have hF : ContDiff ℝ ∞ (fun p : ℝ × ℂ => (Real.sin p.1 : ℂ) * μ₀ p.2) :=
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp contDiff_fst)).mul
      ((μ₀.smooth ⊤).comp contDiff_snd)
  have hz0 : ∀ z : ℂ, 2 < ‖z‖ → μ₀ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h' => by
      have := hR h'; rw [mem_closedBall, dist_zero_right] at this; linarith
  refine ⟨_, hF, fun t z hz => by simp [hz0 z hz], fun t => Real.sin t • μ₀,
    fun t => Real.cos t • μ₀, fun t => ?_, fun t => ?_, fun t => ?_, ?_⟩
  · funext z
    change Real.sin t • μ₀ z = _
    rw [Complex.real_smul]
  · funext z
    change Real.cos t • μ₀ z = _
    rw [nodeBelP_dt_sin, Complex.real_smul]
  · rw [nodeBelP_Cm_smul]
    have h0' := nodeBel_Cm_nonneg 6 μ₀
    calc |Real.sin t| * nodeBel_Cm 6 μ₀ ≤ 1 * nodeBel_Cm 6 μ₀ := by
          gcongr; exact Real.abs_sin_le_one _
      _ < δ := by rw [one_mul]; exact hC
  · simpa using h0


/-! ## 6. Step 7 for a smooth family of complex structures -/

/-- **Step 7, differentiable dependence on a parameter.** Let `k(t, z)` be a smooth family of
complex structures on `ℂ` inducing the orientation and equal to `i` for `‖z‖ > R`, let
`μ_t = μ_{k(t, ·)}` and `μ̇_t = ∂_tμ_{k(t, ·)}` as Schwartz maps, with `μ_t` small in `C^m` on
`[-1, 1]`. Then for every `z`, `t ↦ ψ_{μ_t}(z)` has derivative `D_{μ_t}ψ(μ̇_t)(z)` on `(-1, 1)`,
and for every `κ₀`, `t ↦ κ(t) = Nψ_{μ_t}(κ₀)` is `C¹` on `(-1, 1)`. -/
theorem nodeBelP_step7_partial {s : ℝ≥0} (hs : 2 < (s : ℝ)) {m : ℕ} (hm : (s : ℝ) + 2 < m)
    (R : ℝ) :
    ∃ δ > 0, ∀ k : ℝ × ℂ → ℂ →L[ℝ] ℂ, ContDiff ℝ ∞ k → (∀ p, 0 < (k p 1).im) →
      (∀ t z, R < ‖z‖ → k (t, z) = nodeBel_Jc) → ∀ μ ν : ℝ → 𝓢(ℂ, ℂ),
        (∀ t ∈ Icc (-1 : ℝ) 1, ⇑(μ t) = fun z => nodeBel_muK (k (t, z))) →
        (∀ t ∈ Icc (-1 : ℝ) 1,
          ⇑(ν t) = fun z => nodeBelP_dt (fun p => nodeBel_muK (k p)) (t, z)) →
        (∀ t ∈ Icc (-1 : ℝ) 1, nodeBel_Cm m (μ t) < δ) →
        (∀ z, ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun t => nodeBel_psi s (μ t) z)
          (nodeBel_psiD s (μ t) (ν t) z) t) ∧
        ∀ κ₀ : ℂ,
          ContDiffOn ℝ 1 (fun t => nodeBel_N (nodeBel_psi s (μ t)) κ₀) (Ioo (-1 : ℝ) 1) := by
  obtain ⟨δ₁, hδ₁, H₁⟩ := nodeBelP_psi_hasDerivAt_partial hs hm R
  obtain ⟨δ₂, hδ₂, H₂⟩ := nodeBelP_kappa_C1_partial hs hm R
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun k hk hp hfar μ ν hμ hν hμδ => ?_⟩
  have hF := nodeBelK_contDiff_muK hk hp
  have hFR : ∀ t z, R < ‖z‖ → nodeBel_muK (k (t, z)) = 0 := fun t z hz => by
    rw [hfar t z hz, nodeBel_muK_Jc]
  obtain ⟨C, -, H⟩ := H₁ _ hF hFR
  refine ⟨fun z => (H μ ν hμ hν (fun t ht => lt_of_lt_of_le (hμδ t ht) (min_le_left _ _))
    z).1, fun κ₀ => (H₂ _ hF hFR μ ν hμ hν
      (fun t ht => lt_of_lt_of_le (hμδ t ht) (min_le_right _ _)) κ₀).2⟩

/-- **Witness** for `nodeBelP_step7_partial` (`m = 6`, `R = 2`): for every `δ > 0`, the family
`k(t, z) = k_{sin t · μ₀(z)}` for a small nonzero `μ₀ ∈ C_c^∞` meets the hypotheses, with
`μ_t = sin t · μ₀`, `μ̇_t = cos t · μ₀` and `μ̇_0 ≠ 0`. -/
lemma nodeBelP_step7_witness {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℝ × ℂ → ℂ →L[ℝ] ℂ, ContDiff ℝ ∞ k ∧ (∀ p, 0 < (k p 1).im) ∧
      (∀ t z, 2 < ‖z‖ → k (t, z) = nodeBel_Jc) ∧
      ∃ μ ν : ℝ → 𝓢(ℂ, ℂ), (∀ t, ⇑(μ t) = fun z => nodeBel_muK (k (t, z))) ∧
        (∀ t, ⇑(ν t) = fun z => nodeBelP_dt (fun p => nodeBel_muK (k p)) (t, z)) ∧
        (∀ t, nodeBel_Cm 6 (μ t) < δ) ∧ ν 0 ≠ 0 := by
  obtain ⟨F, hF, hR, μ, ν, hμ, hν, hC, h0⟩ := nodeBelP_witness (lt_min hδ one_pos)
  have hsup : ∀ p, ‖F p‖ < 1 := fun p => by
    have e : F p = μ p.1 p.2 := by rw [hμ]
    have h1 := SchwartzMap.norm_le_seminorm ℝ (μ p.1) p.2
    have h2 : SchwartzMap.seminorm ℝ 0 0 (μ p.1) ≤ nodeBel_Cm 6 (μ p.1) :=
      Finset.single_le_sum (f := fun i => SchwartzMap.seminorm ℝ 0 i (μ p.1))
        (fun i _ => apply_nonneg _ _) (Finset.mem_range.2 (by norm_num))
    rw [e]
    linarith [hC p.1, min_le_right δ 1]
  have eF : (fun p => nodeBel_muK (nodeBel_kOf (F p))) = F := funext fun p =>
    nodeBel_muK_kOf (hsup p)
  refine ⟨fun p => nodeBel_kOf (F p), nodeBelK_contDiff_kOf hF hsup,
    fun p => nodeBel_kOf_im (hsup p),
    fun t z hz => by beta_reduce; rw [hR t z hz, nodeBel_kOf_zero],
    μ, ν, fun t => ?_, fun t => ?_, fun t => lt_of_lt_of_le (hC t) (min_le_left _ _), h0⟩
  · rw [hμ]; funext z; exact (nodeBel_muK_kOf (hsup _)).symm
  · rw [hν, eF]

end GWMemoir
