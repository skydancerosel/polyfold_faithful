import GWMemoir.NodeBelJCJoint

/-!
# Φ_t at ∞, and joint C^k of (t, y) ↦ Φ_t(y) on (-1, 1) × S²

For s > 2, m > s + 2 and a smooth family μ_t supported in a closed disc and small in C^m,
t ↦ h_{μ_t} is C^∞ into H^s (`nodeBelQ_hsol_smooth`) and (t, z) ↦ ψ_{μ_t}(z) is C^k on
(-1, 1) × ℂ for k + 1 < s (`nodeBelJC_psi_joint_partial`).

* `nodeBelI_lam`: Λ(w) = ∫ (w/(π(1 − wa))) cut(a) · (x ↦ x̃(a)) dA(a), the Cauchy transform at
  ∞ as a map into the dual of H^s. `nodeBelI_lam_smooth`: it is holomorphic, hence C^∞, on
  ‖w‖ < 1/(2(R + 1)) (`nodeBelI_hasDerivAt_invInt`, differentiation under the integral sign for
  vector-valued g; the evaluations x ↦ x̃(a) are Lipschitz in a, `nodeBelI_ev_lip`).
  `nodeBelI_lam_apply`: Λ(w)x = C x̃(1/w) for w ≠ 0 and x̃ supported in the disc.
* **`nodeBelI_psi_infty_joint_partial`** (item 1): Ψ(t, w) = w/(1 + wΛ(w)h_{μ_t}) is C^∞ on an
  open set containing (-1, 1) × {0}, with Ψ(t, 0) = 0 and Ψ(t, w) = 1/ψ_{μ_t}(1/w) for w ≠ 0.
* `nodeBelI_lift_joint`: a family F(t, ·) of maps of ℂ, jointly C^k, with 1/F(t, 1/w) jointly
  C^k near w = 0 and vanishing there, lifts to a C^k map (t, y) ↦ F(t, ·)(y) on T × S².
* **`nodeBelI_Phi_joint_partial`** (item 2): (t, y) ↦ Φ_t(y), with Φ_t the lift of Nψ_{μ_t},
  is C^k on (-1, 1) × S² for k + 1 < s; **`nodeBelI_step7_Phi_partial`**: the same for a jointly
  smooth family K_t on S², each j outside χ⁻¹ of a disc.
* Witness `nodeBelI_witness_concl` (s = 7/2, m = 6, k = 2; the family with chart forms
  k_{sin t · μ₀(z)}).
-/

set_option linter.unusedSectionVars false

open MeasureTheory
open scoped Real Topology ContDiff Manifold NNReal SchwartzMap BoundedContinuousFunction
open Set Function Filter Metric Complex

noncomputable section

namespace GWMemoir

variable {s : ℝ≥0}

/-! ## 1. The Cauchy transform at `∞` as an operator-valued holomorphic map -/

lemma nodeBelI_meas {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {g : ℂ → V}
    (hg : Continuous g) (w : ℂ) : AEStronglyMeasurable (fun a => invKer w a • g a) volume := by
  refine (Measurable.aestronglyMeasurable ?_).smul hg.aestronglyMeasurable
  unfold invKer
  exact measurable_const.mul (measurable_const.mul
    (measurable_const.sub (measurable_const.mul measurable_id))).inv

/-- Integrability of `a ↦ (w/(π(1 − wa))) g(a)` for `g` continuous with support in the disc of
radius `R > 0` and `‖w‖ < 1/(2R)`. -/
lemma nodeBelI_integrable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {g : ℂ → V} (hg : Continuous g) {R : ℝ} (hR : 0 < R) (hgR : support g ⊆ closedBall 0 R)
    {w : ℂ} (hw : ‖w‖ < 1 / (2 * R)) : Integrable fun a => invKer w a • g a := by
  have hgc : HasCompactSupport g := HasCompactSupport.intro (isCompact_closedBall 0 R)
    fun x hx => by_contra fun h => hx (hgR h)
  have hgi : Integrable g := hg.integrable_of_hasCompactSupport hgc
  refine (hgi.norm.const_mul (‖w‖ * (2 / π))).mono' (nodeBelI_meas hg w)
    (ae_of_all _ fun a => ?_)
  by_cases h0 : g a = 0
  · simp [h0]
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right
    (nodeBel_norm_invKer_le hR hw (by simpa using hgR h0)) (norm_nonneg _)

/-- `nodeBel_hasDerivAt_invInt` for vector-valued `g`. -/
lemma nodeBelI_hasDerivAt_invInt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] {g : ℂ → V} (hg : Continuous g) {R : ℝ} (hR : 0 < R)
    (hgR : support g ⊆ closedBall 0 R) {w : ℂ} (hw : ‖w‖ < 1 / (2 * R)) :
    HasDerivAt (fun x => ∫ a, invKer x a • g a) (∫ a, nodeBel_invD w a • g a) w := by
  have hgc : HasCompactSupport g := HasCompactSupport.intro (isCompact_closedBall 0 R)
    fun x hx => by_contra fun h => hx (hgR h)
  have hgi : Integrable g := hg.integrable_of_hasCompactSupport hgc
  have hsn : ball (0 : ℂ) (1 / (2 * R)) ∈ nhds w := isOpen_ball.mem_nhds (by simpa using hw)
  have hmeas' : AEStronglyMeasurable (fun a => nodeBel_invD w a • g a) volume := by
    refine (Measurable.aestronglyMeasurable ?_).smul hg.aestronglyMeasurable
    unfold nodeBel_invD
    exact (measurable_const.mul ((measurable_const.sub
      (measurable_const.mul measurable_id)).pow_const 2)).inv
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun a => 4 / π * ‖g a‖)
    (F' := fun x a => nodeBel_invD x a • g a)
    hsn (Filter.Eventually.of_forall (nodeBelI_meas hg)) (nodeBelI_integrable hg hR hgR hw) hmeas'
    (ae_of_all _ fun a x hx => ?_) (hgi.norm.const_mul _) (ae_of_all _ fun a x hx => ?_)).2
  · by_cases h0 : g a = 0
    · simp [h0]
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right
      (nodeBel_norm_invD_le hR (by simpa using hx) (by simpa using hgR h0)) (norm_nonneg _)
  · by_cases h0 : g a = 0
    · simp only [h0, smul_zero]; exact hasDerivAt_const x 0
    have h := nodeBel_half_le hR (by simpa using hx) (by simpa using hgR h0)
    have hne : 1 - x * a ≠ 0 := fun e => by rw [e, norm_zero] at h; norm_num at h
    exact (nodeBel_hasDerivAt_invKer hne).smul_const (g a)

/-- The evaluations `x ↦ x̃(a)` are Lipschitz in `a` in the operator norm, for `s > 2`. -/
lemma nodeBelI_ev_lip (hs1 : 1 < (s : ℝ)) (hs : 2 < (s : ℝ)) (a b : ℂ) :
    ‖nodeBelJC_ev hs1 a - nodeBelJC_ev hs1 b‖ ≤ nodeBel_sobC s 1 * ‖a - b‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (nodeBel_sobC_nonneg s 1) (norm_nonneg _)) fun x => ?_
  have h1 : ((1 : ℕ) : ℝ) + 1 < s := by push_cast; linarith
  have hd : Differentiable ℝ (nodeBel_rep s x) :=
    (nodeBel_sobolev_partial h1 x).1.differentiable one_ne_zero
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z _ => hd z)
    (fun z _ => nodeBel_norm_fderiv_rep_le hs x z) convex_univ (mem_univ b) (mem_univ a)
  change ‖nodeBel_rep s x a - nodeBel_rep s x b‖ ≤ _
  calc _ ≤ nodeBel_sobC s 1 * ‖x‖ * ‖a - b‖ := this
    _ = _ := by ring

lemma nodeBelI_ev_cont (hs1 : 1 < (s : ℝ)) (hs : 2 < (s : ℝ)) :
    Continuous fun a => nodeBelJC_ev (s := s) hs1 a :=
  (LipschitzWith.of_dist_le_mul (K := ⟨_, nodeBel_sobC_nonneg s 1⟩) fun a b => by
    rw [dist_eq_norm, dist_eq_norm]; exact nodeBelI_ev_lip hs1 hs a b).continuous

/-- The cut-off evaluations `a ↦ cut(a) · (x ↦ x̃(a))`. -/
def nodeBelI_G (hs1 : 1 < (s : ℝ)) (R : ℝ) (a : ℂ) : nodeBel_H s →L[ℂ] ℂ :=
  (nodeBelQ_cut R a : ℂ) • nodeBelJC_ev hs1 a

lemma nodeBelI_G_cont (hs1 : 1 < (s : ℝ)) (hs : 2 < (s : ℝ)) (R : ℝ) :
    Continuous (nodeBelI_G hs1 R) :=
  (Complex.continuous_ofReal.comp (nodeBelQ_cut_cont R)).smul (nodeBelI_ev_cont hs1 hs)

lemma nodeBelI_G_supp (hs1 : 1 < (s : ℝ)) (R : ℝ) :
    support (nodeBelI_G hs1 R) ⊆ closedBall 0 (R + 1) := fun a ha => by
  rw [mem_closedBall, dist_zero_right]
  by_contra h
  refine ha (ContinuousLinearMap.ext fun x => ?_)
  rw [nodeBelI_G, nodeBelQ_cut_zero (lt_of_not_ge h), Complex.ofReal_zero]
  simp

/-- **`Λ(w) = ∫ (w/(π(1 − wa))) cut(a) · (x ↦ x̃(a)) dA(a)`**, a bounded linear functional on
`H^s`; on `x` with `x̃` supported in the disc of radius `R` and `w ≠ 0`, `Λ(w)x = C x̃(1/w)`. -/
def nodeBelI_lam (hs1 : 1 < (s : ℝ)) (R : ℝ) (w : ℂ) : nodeBel_H s →L[ℂ] ℂ :=
  ∫ a, invKer w a • nodeBelI_G hs1 R a

/-- **`w ↦ Λ(w)` is `C^∞` into the dual of `H^s`** on `‖w‖ < 1/(2(R + 1))`, being holomorphic
there. -/
lemma nodeBelI_lam_smooth (hs1 : 1 < (s : ℝ)) (hs : 2 < (s : ℝ)) {R : ℝ} (hR : 0 ≤ R) :
    ContDiffOn ℝ ∞ (nodeBelI_lam hs1 R) (ball 0 (1 / (2 * (R + 1)))) := by
  have hd : DifferentiableOn ℂ (nodeBelI_lam hs1 R) (ball 0 (1 / (2 * (R + 1)))) :=
    fun w hw => (nodeBelI_hasDerivAt_invInt (nodeBelI_G_cont hs1 hs R) (by linarith)
      (nodeBelI_G_supp hs1 R) (by simpa using hw)).differentiableAt.differentiableWithinAt
  exact (hd.contDiffOn isOpen_ball).restrict_scalars ℝ

lemma nodeBelI_lam_apply (hs1 : 1 < (s : ℝ)) (hs : 2 < (s : ℝ)) {R : ℝ} (hR : 0 ≤ R) {w : ℂ}
    (hw : ‖w‖ < 1 / (2 * (R + 1))) {x : nodeBel_H s}
    (hx : support (nodeBel_rep s x) ⊆ closedBall 0 R) :
    nodeBelI_lam hs1 R w x = ∫ a, invKer w a * nodeBel_rep s x a := by
  rw [nodeBelI_lam, ContinuousLinearMap.integral_apply (nodeBelI_integrable
    (nodeBelI_G_cont hs1 hs R) (by linarith) (nodeBelI_G_supp hs1 R) hw) x]
  congr 1; funext a
  rw [smul_apply, smul_eq_mul, nodeBelI_G, smul_apply, smul_eq_mul]
  change invKer w a * ((nodeBelQ_cut R a : ℂ) * nodeBel_rep s x a) = _
  by_cases ha : a ∈ support (nodeBel_rep s x)
  · have := hx ha
    rw [mem_closedBall, dist_zero_right] at this
    rw [nodeBelQ_cut_one this, Complex.ofReal_one, one_mul]
  · rw [notMem_support.1 ha, mul_zero]


/-! ## 2. `(t, w) ↦ 1/ψ_{μ_t}(1/w)` near `w = 0` -/

/-- **`ψ_{μ_t}` at `∞`, jointly in `(t, w)`.** Let `s > 2`, `m > s + 2` and `R` be given. There
is `δ > 0` with the following property. Let `F` be smooth on `ℝ × ℂ` and zero for `‖z‖ > R`, with
Schwartz maps `μ_t = F(t, ·)` and `‖μ_t‖_{C^m} < δ` on `[-1, 1]`. Then there are an open set `U`
containing `(-1, 1) × {0}` and a `C^∞` map `Ψ` on `U` with `Ψ(t, 0) = 0` and
`Ψ(t, w) = 1/ψ_{μ_t}(1/w)` for `w ≠ 0`. Here `Ψ(t, w) = w/(1 + wΛ(w)h_{μ_t})`, with `Λ` the
Cauchy transform at `∞` (`nodeBelI_lam`). -/
theorem nodeBelI_psi_infty_joint_partial (hs : 2 < (s : ℝ)) {m : ℕ} (hm : (s : ℝ) + 2 < m)
    (R : ℝ) :
    ∃ δ > 0, ∀ F : ℝ × ℂ → ℂ, ContDiff ℝ ∞ F → (∀ t z, R < ‖z‖ → F (t, z) = 0) →
      ∀ μ : ℝ → 𝓢(ℂ, ℂ), (∀ t ∈ Icc (-1 : ℝ) 1, ⇑(μ t) = fun z => F (t, z)) →
        (∀ t ∈ Icc (-1 : ℝ) 1, nodeBel_Cm m (μ t) < δ) →
        ∃ U : Set (ℝ × ℂ), IsOpen U ∧ U ⊆ Ioo (-1 : ℝ) 1 ×ˢ univ ∧
          (∀ t ∈ Ioo (-1 : ℝ) 1, (t, 0) ∈ U) ∧
          ∃ Ψ : ℝ × ℂ → ℂ, ContDiffOn ℝ ∞ Ψ U ∧ (∀ t ∈ Ioo (-1 : ℝ) 1, Ψ (t, 0) = 0) ∧
            ∀ p ∈ U, p.2 ≠ 0 → nodeBel_psi s (μ p.1) p.2⁻¹ ≠ 0 ∧
              Ψ p = (nodeBel_psi s (μ p.1) p.2⁻¹)⁻¹ := by
  have hs1 : 1 < (s : ℝ) := by linarith
  refine ⟨nodeBel_d0 s m R, nodeBel_d0_pos s m R, fun F hF hR μ hμ hμδ => ?_⟩
  have e : ∀ t ∈ Icc (-1 : ℝ) 1, μ t = nodeBelP_sl hF hR t := fun t ht =>
    SchwartzMap.ext fun z => by rw [hμ t ht]; rfl
  have hδ : ∀ t ∈ Ioo (-1 : ℝ) 1, nodeBel_Cm m (nodeBelP_sl hF hR t) ≤ nodeBel_d0 s m R :=
    fun t ht => by
      rw [← e t (Ioo_subset_Icc_self ht)]; exact (hμδ t (Ioo_subset_Icc_self ht)).le
  set X := fun t => nodeBel_hsol s (nodeBelP_sl hF hR t)
  have hX : ContDiffOn ℝ ∞ X (Ioo (-1 : ℝ) 1) := nodeBelQ_hsol_smooth hm hF hR hδ
  set R₁ := max R 0
  have hR₁ : 0 ≤ R₁ := le_max_right R 0
  have hsupp : ∀ t ∈ Ioo (-1 : ℝ) 1, support (nodeBel_rep s (X t)) ⊆ closedBall 0 R₁ :=
    fun t ht => (nodeBel_support_rep_hsol hs1 hm (nodeBelP_tsupport hR rfl) (hδ t ht)).trans
      (closedBall_subset_closedBall (le_max_left R 0))
  set r₀ := 1 / (2 * (R₁ + 1))
  have hr₀ : 0 < r₀ := by positivity
  set E : ℝ × ℂ → ℂ := fun p => nodeBelI_lam hs1 R₁ p.2 (X p.1)
  have hE : ContDiffOn ℝ ∞ E (Ioo (-1 : ℝ) 1 ×ˢ ball 0 r₀) := by
    have hB : ContDiff ℝ ∞ (fun q : (nodeBel_H s →L[ℂ] ℂ) × nodeBel_H s => q.1 q.2) :=
      (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := nodeBel_H s) (F := ℂ)).contDiff.restrict_scalars
        ℝ
    exact hB.comp_contDiffOn (((nodeBelI_lam_smooth hs1 hs hR₁).comp contDiff_snd.contDiffOn
      fun p hp => hp.2).prodMk (hX.comp contDiff_fst.contDiffOn fun p hp => hp.1))
  set D : ℝ × ℂ → ℂ := fun p => 1 + p.2 * E p
  have hD : ContDiffOn ℝ ∞ D (Ioo (-1 : ℝ) 1 ×ˢ ball 0 r₀) :=
    contDiffOn_const.add (contDiff_snd.contDiffOn.mul hE)
  set U := (Ioo (-1 : ℝ) 1 ×ˢ ball (0 : ℂ) r₀) ∩ D ⁻¹' {0}ᶜ
  have hUo : IsOpen U :=
    hD.continuousOn.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_ball) isOpen_compl_singleton
  refine ⟨U, hUo, fun p hp => ⟨hp.1.1, mem_univ _⟩,
    fun t ht => ⟨⟨ht, mem_ball_self hr₀⟩, by simp [D]⟩, fun p => p.2 * (D p)⁻¹,
    contDiff_snd.contDiffOn.mul ((hD.mono inter_subset_left).inv fun p hp => hp.2),
    fun t ht => by simp, fun p hp hp0 => ?_⟩
  have hw : ‖p.2‖ < r₀ := by simpa using hp.1.2
  have hψ : nodeBel_psi s (μ p.1) p.2⁻¹ = D p / p.2 := by
    rw [e p.1 (Ioo_subset_Icc_self hp.1.1), nodeBel_psi, ← nodeBel_invInt_eq hp0,
      ← nodeBelI_lam_apply hs1 hs hR₁ hw (hsupp p.1 hp.1.1)]
    change _ = (1 + p.2 * E p) / p.2
    field_simp
    rfl
  rw [hψ]
  exact ⟨div_ne_zero hp.2 hp0, by rw [inv_div, div_eq_mul_inv]⟩


/-! ## 3. Joint smoothness of the lifts to `S²` -/

/-- **Lifts of a family of maps of `ℂ` to `S²`, jointly.** Let `T ⊆ ℝ` be open, `F` jointly `C^k`
on `T × ℂ`, and `Ψ` jointly `C^k` on an open `U ⊇ T × {0}` with `Ψ(t, 0) = 0` and
`Ψ(t, w) = 1/F(t, 1/w)` for `w ≠ 0`. Then `(t, y) ↦` (the lift of `F(t, ·)`)`(y)` is `C^k` on
`T × S²`. -/
theorem nodeBelI_lift_joint {k : ℕ} {T : Set ℝ} (hT : IsOpen T) {F : ℝ × ℂ → ℂ}
    (hF : ContDiffOn ℝ k F (T ×ˢ univ)) {U : Set (ℝ × ℂ)} (hU : IsOpen U)
    (hU0 : ∀ t ∈ T, (t, 0) ∈ U) {Ψ : ℝ × ℂ → ℂ} (hΨ : ContDiffOn ℝ k Ψ U)
    (hΨ0 : ∀ t ∈ T, Ψ (t, 0) = 0)
    (hΨe : ∀ p ∈ U, p.2 ≠ 0 → F (p.1, p.2⁻¹) ≠ 0 ∧ Ψ p = (F (p.1, p.2⁻¹))⁻¹) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) k
      (fun p : ℝ × S2 => nodeKT_lift (fun z => F (p.1, z)) p.2) (T ×ˢ univ) := by
  have hk : ((k : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  rintro ⟨t, y⟩ ⟨ht, -⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  by_cases hy : y = -pt 2
  · subst hy
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU _ (hU0 t ht)
    have hs : -pt 2 ∈ sig.source := (mem_sig_source_iff _).2 nodeSa_pt2_ne_neg.symm
    have hΨa : ContDiffAt ℝ k Ψ (t, sig (-pt 2)) := by
      rw [nodeSa_sig_neg_pt2]; exact hΨ.contDiffAt (hU.mem_nhds (hU0 t ht))
    have hG : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) k
        (fun p : ℝ × S2 => sig.symm (Ψ (p.1, sig p.2))) (t, -pt 2) :=
      ((contMDiff_holChart_symm 1 (by norm_num)).of_le hk).contMDiffAt.comp (t, -pt 2)
        (hΨa.contMDiffAt.comp (t, -pt 2) (contMDiffAt_fst.prodMk_space
          ((((contMDiffAt_holChart 1 (by norm_num) hs).of_le hk)).comp (t, -pt 2)
            contMDiffAt_snd)))
    refine hG.congr_of_eventuallyEq ?_
    have h1 : ∀ᶠ p : ℝ × S2 in 𝓝 (t, -pt 2), p.1 ∈ T ∩ ball t ε :=
      continuousAt_fst.preimage_mem_nhds ((hT.inter isOpen_ball).mem_nhds ⟨ht, mem_ball_self hε⟩)
    have h2 : ∀ᶠ p : ℝ × S2 in 𝓝 (t, -pt 2), p.2 ≠ pt 2 ∧ sig p.2 ∈ ball (0 : ℂ) ε :=
      Tendsto.eventually (p := fun y' : S2 => y' ≠ pt 2 ∧ sig y' ∈ ball (0 : ℂ) ε)
        continuousAt_snd (nodeSaMfd_sig_ev nodeSa_pt2_ne_neg.symm isOpen_ball
        (by rw [nodeSa_sig_neg_pt2]; exact mem_ball_self hε))
    filter_upwards [h1, h2] with p ⟨hpT, hpt⟩ ⟨hp2, hpb⟩
    refine nodeBel_lift_eq_sig (Ψ := fun w => Ψ (p.1, w)) (r := ε) (hΨ0 p.1 hpT)
      (fun w hw hw0 => hΨe (p.1, w) (hεU ?_) hw0) hp2 hpb
    rw [mem_ball, Prod.dist_eq]
    exact max_lt hpt hw
  · have hys : y ∈ nodeU_chart.source := (nodeSa_mem_chi_source_iff y).2 hy
    have hFa : ContDiffAt ℝ k F (t, nodeU_chart y) :=
      hF.contDiffAt ((hT.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩)
    have hG : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) k
        (fun p : ℝ × S2 => nodeU_chart.symm (F (p.1, nodeU_chart p.2))) (t, y) :=
      ((contMDiff_holChart_symm (-1) (by norm_num)).of_le hk).contMDiffAt.comp (t, y)
        (hFa.contMDiffAt.comp (t, y) (contMDiffAt_fst.prodMk_space
          (((contMDiffAt_holChart (-1) (by norm_num) hys).of_le hk).comp (t, y)
            contMDiffAt_snd)))
    refine hG.congr_of_eventuallyEq ?_
    filter_upwards [Tendsto.eventually (p := fun y' : S2 => y' ≠ -pt 2 ∧ nodeU_chart y' ∈ univ)
      continuousAt_snd (nodeSaMfd_chi_ev hy isOpen_univ (mem_univ _))] with p ⟨hp, _⟩
    exact if_neg hp


/-! ## 4. `(t, y) ↦ Φ_t(y)` is jointly `C^k` on `(-1, 1) × S²` -/

/-- **Joint `C^k` of the normalizing diffeomorphisms.** Let `s > 2`, `m > s + 2` and `R` be
given. There is `δ > 0` with the following property. Let `F` be smooth on `ℝ × ℂ` and zero for
`‖z‖ > R`, with Schwartz maps `μ_t = F(t, ·)` and `‖μ_t‖_{C^m} < δ` on `[-1, 1]`. Then for every
`k` with `k + 1 < s`, `(t, y) ↦ Φ_t(y)`, with `Φ_t` the lift of `Nψ_{μ_t}` to `S²`, is `C^k` on
`(-1, 1) × S²`. -/
theorem nodeBelI_Phi_joint_partial (hs : 2 < (s : ℝ)) {m : ℕ} (hm : (s : ℝ) + 2 < m)
    (R : ℝ) :
    ∃ δ > 0, ∀ F : ℝ × ℂ → ℂ, ContDiff ℝ ∞ F → (∀ t z, R < ‖z‖ → F (t, z) = 0) →
      ∀ μ : ℝ → 𝓢(ℂ, ℂ), (∀ t ∈ Icc (-1 : ℝ) 1, ⇑(μ t) = fun z => F (t, z)) →
        (∀ t ∈ Icc (-1 : ℝ) 1, nodeBel_Cm m (μ t) < δ) →
        ∀ k : ℕ, (k : ℝ) + 1 < s →
          ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) k
            (fun p : ℝ × S2 => nodeKT_lift (nodeBel_N (nodeBel_psi s (μ p.1))) p.2)
            (Ioo (-1 : ℝ) 1 ×ˢ univ) := by
  obtain ⟨δ₁, hδ₁, H₁⟩ := nodeBelJC_psi_joint_partial hs hm R
  obtain ⟨δ₂, hδ₂, H₂⟩ := nodeBelI_psi_infty_joint_partial hs hm R
  obtain ⟨δ₃, hδ₃, H₃⟩ := nodeBel_psi_data_partial hs hm R
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun F hF hR μ hμ hμδ k hk => ?_⟩
  have h1 := fun t ht => lt_of_lt_of_le (hμδ t ht) (min_le_left _ _)
  have h2 := fun t ht => lt_of_lt_of_le (lt_of_lt_of_le (hμδ t ht) (min_le_right _ _))
    (min_le_left _ _)
  have h3 := fun t ht => lt_of_lt_of_le (lt_of_lt_of_le (hμδ t ht) (min_le_right _ _))
    (min_le_right _ _)
  set T := Ioo (-1 : ℝ) 1
  set G : ℝ × ℂ → ℂ := fun p => nodeBel_psi s (μ p.1) p.2
  have hG : ContDiffOn ℝ k G (T ×ˢ univ) := H₁ F hF hR μ hμ h1 k hk
  obtain ⟨U, hUo, hUT, hU0, Ψ, hΨ, hΨ0, hΨe⟩ := H₂ F hF hR μ hμ h2
  have hpt : ∀ c : ℂ, ContDiffOn ℝ k (fun p : ℝ × ℂ => G (p.1, c)) (T ×ˢ univ) := fun c =>
    hG.comp (contDiff_fst.prodMk contDiff_const).contDiffOn fun p hp => ⟨hp.1, mem_univ _⟩
  have hne : ∀ t ∈ T, G (t, 1) - G (t, 0) ≠ 0 := fun t ht h' => by
    obtain ⟨-, ⟨e, he, -⟩, -⟩ := H₃ (μ t) (nodeBelP_tsupport hR (hμ t (Ioo_subset_Icc_self ht)))
      (h3 t (Ioo_subset_Icc_self ht))
    rw [sub_eq_zero] at h'
    change nodeBel_psi s (μ t) 1 = nodeBel_psi s (μ t) 0 at h'
    rw [← he] at h'
    exact one_ne_zero (e.injective h')
  set c : ℝ × ℂ → ℂ := fun p => G (p.1, 1) - G (p.1, 0)
  set FN : ℝ × ℂ → ℂ := fun p => (c p)⁻¹ * (G p - G (p.1, 0))
  have hFN : ContDiffOn ℝ k FN (T ×ˢ univ) :=
    (((hpt 1).sub (hpt 0)).inv fun p hp => hne p.1 hp.1).mul (hG.sub (hpt 0))
  have hUc : ContDiffOn ℝ k Ψ U := hΨ.of_le (by exact_mod_cast le_top)
  set B : ℝ × ℂ → ℂ := fun p => 1 - G (p.1, 0) * Ψ p
  have hB : ContDiffOn ℝ k B U :=
    contDiffOn_const.sub (((hpt 0).mono hUT).mul hUc)
  set U' := U ∩ B ⁻¹' {0}ᶜ
  have hU'o : IsOpen U' := hB.continuousOn.isOpen_inter_preimage hUo isOpen_compl_singleton
  refine (nodeBelI_lift_joint (F := FN) (U := U') (Ψ := fun p => c p * Ψ p * (B p)⁻¹)
    isOpen_Ioo hFN hU'o (fun t ht => ⟨hU0 t ht, by simp [B, hΨ0 t ht]⟩)
    ((((hpt 1).sub (hpt 0)).mono (hUT.trans' inter_subset_left)).mul
      (hUc.mono inter_subset_left) |>.mul ((hB.mono inter_subset_left).inv fun p hp => hp.2))
    (fun t ht => by simp [hΨ0 t ht]) fun p hp hp0 => ?_).congr fun p _ => rfl
  obtain ⟨hψ, hΨp⟩ := hΨe p hp.1 hp0
  have hBp : B p ≠ 0 := hp.2
  have hc : c p ≠ 0 := hne p.1 (hUT hp.1).1
  change (c p)⁻¹ * (G (p.1, p.2⁻¹) - G (p.1, 0)) ≠ 0 ∧
    c p * Ψ p * (B p)⁻¹ = ((c p)⁻¹ * (G (p.1, p.2⁻¹) - G (p.1, 0)))⁻¹
  change G (p.1, p.2⁻¹) ≠ 0 at hψ
  change Ψ p = (G (p.1, p.2⁻¹))⁻¹ at hΨp
  change 1 - G (p.1, 0) * Ψ p ≠ 0 at hBp
  change (c p)⁻¹ * (G (p.1, p.2⁻¹) - G (p.1, 0)) ≠ 0 ∧
    c p * Ψ p * (1 - G (p.1, 0) * Ψ p)⁻¹ = ((c p)⁻¹ * (G (p.1, p.2⁻¹) - G (p.1, 0)))⁻¹
  rw [hΨp] at hBp ⊢
  generalize G (p.1, p.2⁻¹) = g at *
  generalize G (p.1, 0) = a at *
  have hd : g - a ≠ 0 := fun h => by
    rw [sub_eq_zero] at h
    subst h
    exact hBp (by rw [mul_inv_cancel₀ hψ, sub_self])
  refine ⟨mul_ne_zero (inv_ne_zero hc) hd, ?_⟩
  field_simp

/-- **The same for a family on `S²`.** Let `s > 2`, `m > s + 2` and `R` be given. There is
`δ > 0` with the following property. Let `t ↦ K_t` be a jointly smooth family of almost complex
structures on `S²`, each `j` outside `χ⁻¹` of the disc of radius `R`, and let the Schwartz maps
`μ_t = μ_{k_t}` have `‖μ_t‖_{C^m} < δ` on `[-1, 1]`. Then for `k + 1 < s`, `(t, y) ↦ Φ_t(y)` is
`C^k` on `(-1, 1) × S²`. -/
theorem nodeBelI_step7_Phi_partial (hs : 2 < (s : ℝ)) {m : ℕ} (hm : (s : ℝ) + 2 < m)
    (R : ℝ) :
    ∃ δ > 0, ∀ K : ℝ → AlmostComplexStructure E2 S2, nodeBelF_Smooth K →
      (∀ t, ∀ y : S2, y ≠ -pt 2 → R < ‖nodeU_chart y‖ → (K t).J y = jStdMap y) →
      ∀ μ : ℝ → 𝓢(ℂ, ℂ),
        (∀ t ∈ Icc (-1 : ℝ) 1, ⇑(μ t) = fun z => nodeBel_muK (nodeBel_kChart (K t) z)) →
        (∀ t ∈ Icc (-1 : ℝ) 1, nodeBel_Cm m (μ t) < δ) →
        ∀ k : ℕ, (k : ℝ) + 1 < s →
          ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) k
            (fun p : ℝ × S2 => nodeKT_lift (nodeBel_N (nodeBel_psi s (μ p.1))) p.2)
            (Ioo (-1 : ℝ) 1 ×ˢ univ) := by
  obtain ⟨δ, hδ, H⟩ := nodeBelI_Phi_joint_partial hs hm R
  refine ⟨δ, hδ, fun K hK hKR μ hμ hμδ => ?_⟩
  have hfar := nodeBelF_far hKR
  have hF := nodeBelK_contDiff_muK (nodeBelF_kChart_smooth hK)
    (fun p => nodeBelK_orient (hfar p.1) p.2)
  have hFR : ∀ t z, R < ‖z‖ → nodeBel_muK (nodeBel_kChart (K (t, z).1) (t, z).2) = 0 :=
    fun t z hz => by
      change nodeBel_muK (nodeBel_kChart (K t) z) = 0
      rw [hfar t z hz, nodeBel_muK_Jc]
  exact H _ hF hFR μ hμ hμδ

/-- **Witness for the conclusion** of `nodeBelI_step7_Phi_partial` (`s = 7/2`, `m = 6`, `R = 2`,
so `k ≤ 2`): there is a jointly smooth family `K_t` on `S²` (chart forms `k_{sin t · μ₀(z)}`,
`μ̇_0 ≠ 0`) for which `(t, y) ↦ Φ_t(y)` is `C²` on `(-1, 1) × S²`. -/
lemma nodeBelI_witness_concl :
    ∃ K : ℝ → AlmostComplexStructure E2 S2, nodeBelF_Smooth K ∧
      ∃ μ ν : ℝ → 𝓢(ℂ, ℂ), (∀ t, ⇑(μ t) = fun z => nodeBel_muK (nodeBel_kChart (K t) z)) ∧
        (∀ t, ⇑(ν t) = fun z =>
          nodeBelP_dt (fun p => nodeBel_muK (nodeBel_kChart (K p.1) p.2)) (t, z)) ∧
        ν 0 ≠ 0 ∧ ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) 2
          (fun p : ℝ × S2 => nodeKT_lift (nodeBel_N (nodeBel_psi (7 / 2) (μ p.1))) p.2)
          (Ioo (-1 : ℝ) 1 ×ˢ univ) := by
  have h72 : ((7 / 2 : ℝ≥0) : ℝ) = 7 / 2 := by norm_num
  obtain ⟨δ, hδ, H⟩ := nodeBelI_step7_Phi_partial (s := 7 / 2) (m := 6)
    (by rw [h72]; norm_num) (by rw [h72]; norm_num) 2
  obtain ⟨K, hK, hKR, μ, ν, hμ, hν, hC, h0⟩ := nodeBelF_witness hδ
  exact ⟨K, hK, μ, ν, hμ, hν, h0, H K hK hKR μ (fun t _ => hμ t) (fun t _ => hC t) 2
    (by rw [h72]; norm_num)⟩

end GWMemoir
