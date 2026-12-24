import GWMemoir.General.DeformationGood

/-!
# Stability and holomorphic vector fields

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, Propositions 2.5 and 2.7, pp. 15–16.

The memoir's stability of `α` is the finiteness of its automorphism group.  A holomorphic vector field `V` which
vanishes at the marked and the nodal points has a flow `F_t`, by isomorphisms of `α`: the flow of a holomorphic
field on a disc of `ℂ` is holomorphic in the initial value, as `|α(x + h, t) - α(x, t) - h e(t)| ≤ C |h|²` with
`e' = f'(α(x, ·)) e`, `e(0) = 1`, by Grönwall's inequality.  If `V ≠ 0` then infinitely many of the `F_t` are
different.  So for a stable `α` the operator `∂̄` is injective on `Γ₀(α)`.

## Main results

* `hasDerivAt_flow`: the flow of a holomorphic field is holomorphic in the initial value.
* `exists_local_flow`, **`exists_global_flow`**: the flow of a holomorphic vector field on `S`.
* **`holomorphic_field_eq_zero_of_stable`**: for a stable `α`, a holomorphic vector field in `Γ₀(α)` is zero.
* **`finiteDimensional_H1_of_stable`**, **`exists_goodDeformation_of_stable`**: `H¹(α)` is finite-dimensional, and
  Proposition 2.7 holds, for every stable `α`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter Complex Metric

noncomputable section

namespace GWMemoir.General

/-! ## 1. Flows of holomorphic fields on discs -/

section Disc

variable {f : ℂ → ℂ} {z₀ : ℂ} {a R : ℝ}

/-- Lipschitz bound and Taylor's formula to first order on a smaller disc. -/
lemma exists_taylor (hf : DifferentiableOn ℂ f (ball z₀ R)) {a' : ℝ} (ha' : a' < R) :
    ∃ (K : ℝ≥0) (M : ℝ), 0 ≤ M ∧ LipschitzOnWith K f (closedBall z₀ a') ∧
      ∀ u ∈ closedBall z₀ a', ∀ y ∈ closedBall z₀ a',
        ‖f y - f u - deriv f u * (y - u)‖ ≤ M * ‖y - u‖ ^ 2 := by
  have hsub : closedBall z₀ a' ⊆ ball z₀ R := closedBall_subset_ball ha'
  have hf' : DifferentiableOn ℂ (deriv f) (ball z₀ R) := hf.deriv isOpen_ball
  have hf'' : DifferentiableOn ℂ (deriv (deriv f)) (ball z₀ R) := hf'.deriv isOpen_ball
  have hd : ∀ y ∈ closedBall z₀ a', HasDerivAt f (deriv f y) y := fun y hy =>
    ((hf y (hsub hy)).differentiableAt (isOpen_ball.mem_nhds (hsub hy))).hasDerivAt
  have hd' : ∀ y ∈ closedBall z₀ a', HasDerivAt (deriv f) (deriv (deriv f) y) y := fun y hy =>
    ((hf' y (hsub hy)).differentiableAt (isOpen_ball.mem_nhds (hsub hy))).hasDerivAt
  obtain ⟨K, hK⟩ := (isCompact_closedBall z₀ a').exists_bound_of_continuousOn
    (hf'.continuousOn.mono hsub)
  obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ a').exists_bound_of_continuousOn
    (hf''.continuousOn.mono hsub)
  have hc : Convex ℝ (closedBall z₀ a') := convex_closedBall _ _
  refine ⟨K.toNNReal, max M 0, le_max_right _ _, ?_, fun u hu y hy => ?_⟩
  · refine hc.lipschitzOnWith_of_nnnorm_hasDerivWithin_le (f' := deriv f)
      (fun y hy => (hd y hy).hasDerivWithinAt) fun y hy => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    exact (hK y hy).trans (Real.le_coe_toNNReal K)
  · have h1 : ∀ w ∈ closedBall z₀ a' ∩ closedBall u ‖y - u‖,
        ‖deriv f w - deriv f u‖ ≤ max M 0 * ‖y - u‖ := fun w hw => by
      refine (hc.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := deriv (deriv f))
        (fun y hy => (hd' y hy).hasDerivWithinAt)
        (fun y hy => (hM y hy).trans (le_max_left M 0)) hu hw.1).trans ?_
      exact mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hw.2) (le_max_right _ _)
    have h2 := (hc.inter (convex_closedBall u ‖y - u‖)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun w => f w - deriv f u * w) (f' := fun w => deriv f w - deriv f u)
      (fun w hw => ((hd w hw.1).sub ((hasDerivAt_id w).const_mul (deriv f u) |>.congr_deriv
        (mul_one _))).hasDerivWithinAt) h1
      ⟨hu, mem_closedBall_self (norm_nonneg _)⟩ ⟨hy, mem_closedBall_iff_norm.2 le_rfl⟩
    refine (le_of_eq ?_).trans (h2.trans (le_of_eq (by ring)))
    congr 1; ring

lemma gronwallBound_zero_mul (K δ x : ℝ) :
    gronwallBound 0 K δ x = δ * gronwallBound 0 K 1 x := by
  unfold gronwallBound; split_ifs <;> ring

/-- A family of integral curves in a disc. -/
structure DiscFlow (f : ℂ → ℂ) (z₀ : ℂ) (a r ε : ℝ) (α : ℂ → ℝ → ℂ) : Prop where
  zero : ∀ x ∈ ball z₀ r, α x 0 = x
  cont : ∀ x ∈ ball z₀ r, Continuous (α x)
  mem : ∀ x ∈ ball z₀ r, ∀ t, α x t ∈ closedBall z₀ a
  deriv : ∀ x ∈ ball z₀ r, ∀ t ∈ Ioo (-ε) ε, HasDerivAt (α x) (f (α x t)) t

lemma DiscFlow.neg {r ε : ℝ} {α : ℂ → ℝ → ℂ} (h : DiscFlow f z₀ a r ε α) :
    DiscFlow (fun z => -f z) z₀ a r ε (fun x t => α x (-t)) where
  zero x hx := by rw [neg_zero]; exact h.zero x hx
  cont x hx := (h.cont x hx).comp continuous_neg
  mem x hx t := h.mem x hx _
  deriv x hx t ht := by
    have := (h.deriv x hx (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).scomp t (hasDerivAt_neg t)
    refine this.congr_deriv ?_
    rw [neg_smul, one_smul]

/-- **The flow of a holomorphic field is holomorphic in the initial value**, for positive times. -/
theorem hasDerivAt_flow_pos (hf : DifferentiableOn ℂ f (ball z₀ R)) (haR : a < R) {r ε : ℝ}
    {α : ℂ → ℝ → ℂ} (h : DiscFlow f z₀ a r ε α) {x : ℂ} (hx : x ∈ ball z₀ r) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t < ε) : DifferentiableAt ℂ (fun x => α x t) x := by
  obtain ⟨a', ha1, ha2⟩ := exists_between haR
  obtain ⟨K, M, hM, hK, hT⟩ := exists_taylor hf ha2
  have hsub : closedBall z₀ a ⊆ closedBall z₀ a' := closedBall_subset_closedBall ha1.le
  set v := α x
  have hdc : Continuous fun s => deriv f (v s) :=
    ((hf.deriv isOpen_ball).continuousOn.mono (closedBall_subset_ball haR)).comp_continuous
      (h.cont x hx) (h.mem x hx)
  let e : ℝ → ℂ := fun s => Complex.exp (∫ τ in (0 : ℝ)..s, deriv f (v τ))
  have he : ∀ s, HasDerivAt e (deriv f (v s) * e s) s := fun s => by
    have := (intervalIntegral.integral_hasDerivAt_right (hdc.intervalIntegrable 0 s)
      hdc.stronglyMeasurable.stronglyMeasurableAtFilter hdc.continuousAt).cexp
    rwa [mul_comm] at this
  have he0 : e 0 = 1 := by simp [e]
  have hec : Continuous e := continuous_iff_continuousAt.2 fun s => (he s).continuousAt
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := 0) (b := t)).exists_bound_of_continuousOn hec.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, ht0⟩)
  have hs : ∀ᶠ k : ℂ in 𝓝 0, x + k ∈ ball z₀ r ∧ ‖k‖ * B < a' - a := by
    refine Filter.Eventually.and ?_ ?_
    · have : Tendsto (fun k : ℂ => x + k) (𝓝 0) (𝓝 x) := by
        simpa using (continuous_const.add continuous_id).tendsto (0 : ℂ) (f := fun k : ℂ => x + k)
      exact this.eventually (isOpen_ball.mem_nhds hx)
    · have : Tendsto (fun k : ℂ => ‖k‖ * B) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_norm.mul continuous_const).tendsto (0 : ℂ)
          (f := fun k : ℂ => ‖k‖ * B)
      exact this.eventually (gt_mem_nhds (sub_pos.2 ha1))
  have hbd : ∀ᶠ k : ℂ in 𝓝 0, ‖α (x + k) t - v t - k • e t‖ ≤
      (M * B ^ 2 * gronwallBound 0 K 1 t) * ‖k ^ 2‖ := by
    filter_upwards [hs] with k ⟨hk1, hk2⟩
    have hmem : ∀ s ∈ Icc 0 t, v s + k * e s ∈ closedBall z₀ a' := fun s hs' => by
      rw [mem_closedBall_iff_norm]
      have h1 := mem_closedBall_iff_norm.1 (h.mem x hx s)
      have h2 : ‖k * e s‖ ≤ ‖k‖ * B := by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB s hs') (norm_nonneg _)
      calc ‖v s + k * e s - z₀‖ = ‖(v s - z₀) + k * e s‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
        _ ≤ a' := by linarith
    have hG := dist_le_of_approx_trajectories_ODE_of_mem (v := fun _ => f)
      (s := fun _ => closedBall z₀ a') (K := K) (a := 0) (b := t) (δ := 0) (εf := 0)
      (εg := M * (‖k‖ * B) ^ 2) (f := α (x + k)) (f' := fun s => f (α (x + k) s))
      (g := fun s => v s + k * e s) (g' := fun s => f (v s) + k * (deriv f (v s) * e s))
      (fun _ _ => hK) (h.cont _ hk1).continuousOn
      (fun s hs' => (h.deriv _ hk1 s ⟨by linarith [hs'.1], hs'.2.trans ht⟩).hasDerivWithinAt)
      (fun s _ => (dist_self _).le) (fun s _ => hsub (h.mem _ hk1 s))
      ((h.cont x hx).add (continuous_const.mul hec)).continuousOn
      (fun s hs' => ((h.deriv x hx s ⟨by linarith [hs'.1], hs'.2.trans ht⟩).add
        ((he s).const_mul k)).hasDerivWithinAt)
      (fun s hs' => by
        have h1 := hT _ (hsub (h.mem x hx s)) _ (hmem s (Ico_subset_Icc_self hs'))
        rw [dist_comm, dist_eq_norm]
        have h2 : f (v s + k * e s) - (f (v s) + k * (deriv f (v s) * e s)) =
            f (v s + k * e s) - f (v s) - deriv f (v s) * (v s + k * e s - v s) := by ring
        rw [h2]
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ hM)
        rw [add_sub_cancel_left, norm_mul]
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
          (hB s (Ico_subset_Icc_self hs')) (norm_nonneg _)) 2)
      (fun s hs' => hmem s (Ico_subset_Icc_self hs'))
      (by
        have h1 : v 0 = x := h.zero x hx
        rw [h.zero _ hk1, h1, he0, mul_one, dist_self]) t ⟨ht0, le_rfl⟩
    rw [dist_eq_norm, zero_add, gronwallBound_zero_mul, sub_zero] at hG
    rw [sub_sub, norm_pow, smul_eq_mul]
    exact hG.trans (le_of_eq (by ring))
  refine HasDerivAt.differentiableAt (f' := e t) ?_
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  exact (Asymptotics.IsBigO.of_bound _ hbd).trans_isLittleO (Asymptotics.isLittleO_pow_id one_lt_two)

/-- **The flow of a holomorphic field is holomorphic in the initial value.** -/
theorem hasDerivAt_flow (hf : DifferentiableOn ℂ f (ball z₀ R)) (haR : a < R) {r ε : ℝ}
    {α : ℂ → ℝ → ℂ} (h : DiscFlow f z₀ a r ε α) {t : ℝ} (ht : t ∈ Ioo (-ε) ε) :
    DifferentiableOn ℂ (fun x => α x t) (ball z₀ r) := fun x hx => by
  refine DifferentiableAt.differentiableWithinAt ?_
  rcases le_total 0 t with h0 | h0
  · exact hasDerivAt_flow_pos hf haR h hx h0 ht.2
  · have := hasDerivAt_flow_pos (f := fun z => -f z) hf.neg haR h.neg hx (t := -t)
      (by linarith) (by linarith [ht.1])
    simpa only [neg_neg] using this

/-- **Local flows**: there is a family of integral curves, in a given disc. -/
theorem exists_discFlow (hf : DifferentiableOn ℂ f (ball z₀ R)) (hR : 0 < R) :
    ∃ a r ε : ℝ, a < R ∧ 0 < r ∧ 0 < ε ∧ ∃ α, DiscFlow f z₀ a r ε α := by
  have h0 : ContDiffAt ℝ 1 f z₀ :=
    ((hf.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hR))).contDiffAt (n := 1)).restrict_scalars ℝ
  obtain ⟨ε, hε, a, r, L, K, hr, hpl⟩ := IsPicardLindelof.of_contDiffAt_one h0
  have har : (0 : ℝ) < a := by
    have h1 := (hpl 0).mul_max_le
    have h2 : (0 : ℝ) ≤ L * max (0 + ε - 0) (0 - (0 - ε)) :=
      mul_nonneg L.2 (le_max_of_le_left (by linarith))
    have h3 : (0 : ℝ) < r := hr
    have h4 := h2.trans h1
    linarith
  let a' : ℝ≥0 := min a (R / 2).toNNReal
  have ha' : 0 < a' := lt_min har (Real.toNNReal_pos.2 (by linarith))
  have haR : (a' : ℝ) < R := by
    have : (a' : ℝ) ≤ (R / 2).toNNReal := NNReal.coe_le_coe.2 (min_le_right _ _)
    rw [Real.coe_toNNReal _ (by linarith)] at this
    linarith
  obtain ⟨ε', hε', hP⟩ := (hpl 0).exists_shrink_radius hε (a' := a') (r' := a' / 2)
    (min_le_left _ _) (NNReal.half_lt_self ha'.ne')
  have key : ∀ x : ℂ, ∃ c : ℝ → ℂ, x ∈ ball z₀ (a' / 2 : ℝ≥0) → c 0 = x ∧ Continuous c ∧
      (∀ t, c t ∈ closedBall z₀ a') ∧ ∀ t ∈ Ioo (-ε') ε', HasDerivAt c (f (c t)) t := by
    intro x
    by_cases hx : x ∈ ball z₀ (a' / 2 : ℝ≥0)
    · obtain ⟨β, hβ⟩ := ODE.FunSpace.exists_isFixedPt_next hP (ball_subset_closedBall hx)
      refine ⟨β.compProj, fun _ => ⟨?_, β.continuous_compProj,
        fun t => β.compProj_mem_closedBall hP.mul_max_le, fun t ht => ?_⟩⟩
      · have : β.compProj ((⟨0, by simp [hε'.le]⟩ : Icc (0 - ε') (0 + ε')) : ℝ) = x := by
          rw [ODE.FunSpace.compProj_val, ← hβ, ODE.FunSpace.next_apply₀]
        exact this
      · have ht' : t ∈ Ioo (0 - ε') (0 + ε') := by simpa using ht
        refine HasDerivWithinAt.hasDerivAt (s := Icc (0 - ε') (0 + ε')) ?_
          (Icc_mem_nhds ht'.1 ht'.2)
        refine (ODE.hasDerivWithinAt_picard_Icc
          (⟨0, by simp [hε'.le]⟩ : Icc (0 - ε') (0 + ε')).2 hP.continuousOn_uncurry
          β.continuous_compProj.continuousOn
          (fun _ _ => β.compProj_mem_closedBall hP.mul_max_le) x
          (Ioo_subset_Icc_self ht')).congr_of_mem ?_ (Ioo_subset_Icc_self ht')
        intro t' ht''
        nth_rw 1 [← hβ]
        rw [ODE.FunSpace.compProj_of_mem ht'', ODE.FunSpace.next_apply]
    · exact ⟨fun _ => 0, fun h => absurd h hx⟩
  choose α hα using key
  exact ⟨a', (a' / 2 : ℝ≥0), ε', haR, NNReal.coe_pos.2 (half_pos ha'), hε', α,
    ⟨fun x hx => (hα x hx).1, fun x hx => (hα x hx).2.1, fun x hx => (hα x hx).2.2.1,
      fun x hx => (hα x hx).2.2.2⟩⟩

end Disc

/-! ## 2. The flow on the surface -/

variable {m : ℕ} {X : NodalSurface m} {V : X.S → E2}

/-- A map which is smooth at `x` and has a complex linear differential there. -/
def HolAt (X : NodalSurface m) (g : X.S → X.S) (x : X.S) : Prop :=
  ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g x ∧ (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g x).comp (X.j.J x) =
    (X.j.J (g x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g x)

lemma HolAt.congr {g g' : X.S → X.S} {x : X.S} (h : HolAt X g x) (h' : g' =ᶠ[𝓝 x] g) :
    HolAt X g' x := by
  refine ⟨h.1.congr_of_eventuallyEq h', ?_⟩
  have h1 := h.2
  have h2 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g' x = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g x := h'.mfderiv_eq
  rw [← h'.self_of_nhds] at h1
  exact h2 ▸ h1

/-- An integral curve of `V`, at the time `t`. -/
def CurveAt (V : X.S → E2) (γ : ℝ → X.S) (t : ℝ) : Prop :=
  HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (V (γ t)) : ℝ →L[ℝ] E2)

/-- **The local flow** of a holomorphic vector field. -/
theorem exists_local_flow (h : IsHolField X V) (p : X.S) : ∃ W ∈ 𝓝 p, ∃ ε > (0 : ℝ),
    ∃ G : X.S → ℝ → X.S, ∀ x ∈ W, G x 0 = x ∧ ∀ t ∈ Ioo (-ε) ε, CurveAt V (G x) t ∧
      HolAt X (fun x => G x t) x := by
  obtain ⟨φ, hφ, hp, -⟩ := p1so_exists_holChart X p
  have hφ' := holChart_of X hφ
  have hs := hφ'.smoothChart
  obtain ⟨R, hR, hRt⟩ := Metric.isOpen_iff.1 φ.open_target _ (φ.map_source hp)
  have hf : DifferentiableOn ℂ (readV φ V) (ball (φ p) R) := fun z hz => by
    have := h.analytic hφ (φ.map_target (hRt hz))
    rw [φ.right_inv (hRt hz)] at this
    exact this.differentiableAt.differentiableWithinAt
  obtain ⟨a, r, ε, haR, hr, hε, α, hα⟩ := exists_discFlow hf hR
  have hat : closedBall (φ p) a ⊆ φ.target := (closedBall_subset_ball haR).trans hRt
  refine ⟨φ.source ∩ φ ⁻¹' ball (φ p) r, (φ.isOpen_inter_preimage isOpen_ball).mem_nhds
    ⟨hp, mem_ball_self hr⟩, ε, hε, fun x t => φ.symm (α (φ x) t), fun x hx => ⟨?_, fun t ht => ?_⟩⟩
  · change φ.symm (α (φ x) 0) = x
    rw [hα.zero _ hx.2, φ.left_inv hx.1]
  · have hct : α (φ x) t ∈ φ.target := hat (hα.mem _ hx.2 t)
    set y := φ.symm (α (φ x) t) with hy
    have hys : y ∈ φ.source := φ.map_target hct
    have hyc : φ y = α (φ x) t := φ.right_inv hct
    have hsy : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm (α (φ x) t) (dci φ y) := by
      have := hs.hasMFDerivAt_symm hys
      rwa [hyc] at this
    constructor
    · have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (α (φ x)) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (readV φ V (α (φ x) t)) : ℝ →L[ℝ] ℂ) :=
        (hα.deriv _ hx.2 t ht).hasFDerivAt.hasMFDerivAt
      have h2 := hsy.comp t h1
      have h3 : (dci φ y).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (readV φ V (α (φ x) t)) : ℝ →L[ℝ] ℂ) =
          ((1 : ℝ →L[ℝ] ℝ).smulRight (V y) : ℝ →L[ℝ] E2) := by
        ext1
        change dci φ y ((1 : ℝ) • readV φ V (α (φ x) t)) = (1 : ℝ) • V y
        rw [one_smul, one_smul]
        exact hs.dci_dc hys (V y)
      exact h2.congr_mfderiv h3
    · have hd := hasDerivAt_flow hf haR hα ht
      have hx2 := isOpen_ball.mem_nhds hx.2
      have hd1 := (hd _ hx.2).differentiableAt hx2
      have hg : ContDiffAt ℝ ∞ (fun z => α z t) (φ x) :=
        ((hd.analyticAt hx2).contDiffAt (n := ∞)).restrict_scalars ℝ
      have hm : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun x => φ.symm (α (φ x) t)) x :=
        ContMDiffAt.comp x (g := φ.symm) (f := fun x => α (φ x) t) (hs.smooth_symm _ hct)
          (ContMDiffAt.comp x (g := fun z => α z t) (f := φ) hg.contMDiffAt (hs.smooth x hx.1))
      refine ⟨hm, ?_⟩
      set c := deriv (fun z => α z t) (φ x)
      have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => α z t) (φ x)
          (ContinuousLinearMap.mul ℝ ℂ c) := by
        refine HasFDerivAt.hasMFDerivAt ?_
        refine (hd1.hasDerivAt.hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
        ext1 w
        change w • c = c * w
        rw [smul_eq_mul, mul_comm]
      have h2 := hsy.comp x (h1.comp x (hs.hasMFDerivAt hx.1))
      have h3 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun x => φ.symm (α (φ x) t)) x =
          (dci φ y).comp ((ContinuousLinearMap.mul ℝ ℂ c).comp (dc φ x)) := h2.mfderiv
      rw [h3]
      ext1 w
      change dci φ y (c * dc φ x (X.j.J x w)) = X.j.J y (dci φ y (c * dc φ x w))
      have h4 : dc φ x (X.j.J x w) = I * dc φ x w := hφ'.holo x hx.1 w
      rw [h4, ← hφ'.dci_I hys]
      congr 1; ring

/-- A smooth vector field is a smooth section of the tangent bundle. -/
lemma SmoothVectorField.section (h : SmoothVectorField V) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2).tangent 1
      (fun x => (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E2) X.S)) := fun x₀ => by
  refine (Bundle.contMDiffAt_section (F := E2) (E := TangentSpace 𝓘(ℝ, E2)) (s := V) x₀).2 ?_
  exact (h x₀).of_le (by simp)

/-- **The flow of a holomorphic vector field** `V` on `S`: a one-parameter group `F_t`, whose maps are
holomorphic for small `t`. -/
theorem exists_global_flow (h : IsHolField X V) : ∃ F : ℝ → X.S → X.S,
    (∀ x, F 0 x = x) ∧ (∀ s t x, F (s + t) x = F t (F s x)) ∧
      (∀ x t, CurveAt V (fun t => F t x) t) ∧
        ∃ ε > (0 : ℝ), ∀ t ∈ Ioo (-ε) ε, ∀ x, HolAt X (F t) x := by
  have hV := h.smooth.section
  choose W hW ε hε G hG using exists_local_flow h
  obtain ⟨T, hT⟩ := isCompact_univ.elim_nhds_subcover (fun x => interior (W x))
    fun x _ => interior_mem_nhds.2 (hW x)
  have hcov : ∀ x, ∃ p ∈ T, x ∈ interior (W p) := fun x => by
    simpa using hT.2 (mem_univ x)
  obtain ⟨ε₀, hε₀, hε₁⟩ : ∃ ε₀ > (0 : ℝ), ∀ p ∈ T, ε₀ ≤ ε p := by
    have : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ p ∈ T, e ≤ ε p := (T.eventually_all).2 fun p _ =>
      nhdsWithin_le_nhds (Iic_mem_nhds (hε p))
    obtain ⟨e, he, he'⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨e, he', he⟩
  have hsub : ∀ p ∈ T, Ioo (-ε₀) ε₀ ⊆ Ioo (-ε p) (ε p) := fun p hp =>
    Ioo_subset_Ioo (neg_le_neg (hε₁ p hp)) (hε₁ p hp)
  have hloc : ∀ x : X.S, ∃ γ : ℝ → X.S, γ 0 = x ∧
      IsMIntegralCurveOn (I := 𝓘(ℝ, E2)) γ V (Ioo (-ε₀) ε₀) := fun x => by
    obtain ⟨p, hp, hx'⟩ := hcov x
    have hx := interior_subset hx'
    exact ⟨G p x, (hG p x hx).1, fun t ht =>
      ((hG p x hx).2 t (hsub p hp ht)).1.hasMFDerivWithinAt⟩
  choose γ hγ0 hγ using exists_isMIntegralCurve_of_isMIntegralCurveOn hV hε₀ hloc
  refine ⟨fun t x => γ x t, hγ0, fun s t x => ?_, fun x t => hγ x t, ε₀, hε₀, fun t ht x => ?_⟩
  · have h1 : IsMIntegralCurve (I := 𝓘(ℝ, E2)) (γ x ∘ (· + s)) V := (hγ x).comp_add s
    have h2 := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) hV h1 (hγ (γ x s))
      (by rw [comp_apply, zero_add, hγ0])
    have h3 := congrFun h2 t
    rw [comp_apply, add_comm] at h3
    exact h3
  · -- the global and the local flow agree on a neighbourhood of `x`
    obtain ⟨p, hp, hx⟩ := hcov x
    refine ((hG p x (interior_subset hx)).2 t (hsub p hp ht)).2.congr ?_
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0)
      ⟨by linarith, hε₀⟩ hV ((hγ y).isMIntegralCurveOn _)
      (fun s hs => ((hG p y (interior_subset hy)).2 s (hsub p hp hs)).1.hasMFDerivWithinAt)
      (by rw [hγ0, (hG p y (interior_subset hy)).1]) ht

/-! ## 3. Stable surfaces -/

open MarkedSurface

/-- **For a stable `α` a holomorphic vector field which vanishes at the marked and the nodal points is
zero.** -/
theorem holomorphic_field_eq_zero_of_stable {L : Type} {α : MarkedSurface L} (hst : α.IsStable)
    {V : α.X.S → E2} (h : IsHolField α.X V) (h0 : ∀ x ∈ α.Z, V x = 0) : V = 0 := by
  by_contra hne
  obtain ⟨p, hp⟩ : ∃ p, V p ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hne (funext hcon)
  obtain ⟨F, hF0, hFa, hFc, ε, hε, hF⟩ := exists_global_flow h
  have hV := h.smooth.section
  have hfix : ∀ t, ∀ x ∈ α.Z, F t x = x := fun t x hx => by
    have h1 : IsMIntegralCurve (I := 𝓘(ℝ, E2)) (fun _ : ℝ => x) V := by
      have := isMIntegralCurve_const (I := 𝓘(ℝ, E2)) (v := V) (h0 x hx)
      exact this
    exact congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) hV
      (fun t => hFc x t) h1 (hF0 x)) t
  have hinv : ∀ t x, F (-t) (F t x) = x := fun t x => by
    rw [← hFa, add_neg_cancel, hF0]
  -- the isomorphisms
  let g : Ioo (-ε) ε → α.Aut := fun t =>
    ⟨{ φ := { toFun := F t
              invFun := F (-t)
              left_inv := hinv t
              right_inv := fun x => by simpa using hinv (-t) x
              contMDiff_toFun := fun x => (hF t t.2 x).1
              contMDiff_invFun := fun x => (hF (-t)
                ⟨by linarith [t.2.2], by linarith [t.2.1]⟩ x).1 }
       holo := fun x => (hF t t.2 x).2
       marked := fun i => i.elim0
       nodes := by
        have h1 : ∀ q ∈ α.X.nodes, Sym2.map (F t) q = q := fun q hq => by
          refine (Sym2.map_congr fun x hx => ?_).trans (congrFun Sym2.map_id q)
          exact hfix t x (Or.inr ⟨q, hq, hx⟩)
        change Sym2.map (F t) '' α.X.nodes = α.X.nodes
        rw [image_congr h1, image_id'] },
      fun l => by
        change F t '' α.P l = α.P l
        rw [image_congr fun x hx => hfix t x (Or.inl (mem_iUnion.2 ⟨l, hx⟩)), image_id']⟩
  have hg : ∀ (t : Ioo (-ε) ε) x, (autIso (g t)).φ x = F t x := fun t x => rfl
  -- the orbit of `p` leaves `p`
  obtain ⟨φ, hφ, hps, -⟩ := p1so_exists_holChart α.X p
  have hs := (holChart_of α.X hφ).smoothChart
  have hd : HasDerivAt (fun t => φ (F t p)) (dc φ p (V p)) 0 := by
    have h1 := hFc p 0
    have h2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ (F 0 p) (dc φ (F 0 p)) :=
      hs.hasMFDerivAt (by rw [hF0]; exact hps)
    have h3 : HasFDerivAt (fun t => φ (F t p)) ((dc φ (F 0 p)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (V (F 0 p)) : ℝ →L[ℝ] E2)) 0 :=
      hasMFDerivAt_iff_hasFDerivAt.1 (h2.comp (0 : ℝ) h1)
    have h4 := h3.hasDerivAt
    refine h4.congr_deriv ?_
    change dc φ (F 0 p) ((1 : ℝ) • V (F 0 p)) = _
    rw [one_smul, hF0]
  have hd0 : dc φ p (V p) ≠ 0 := fun h => hp (by
    rw [← hs.dci_dc hps (V p), h, map_zero])
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), F t p ≠ p := by
    filter_upwards [hd.eventually_ne hd0 (c := φ p)] with t ht h
    exact ht (congrArg φ h)
  obtain ⟨δ, hδ, hδF⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  -- infinitely many of them are different
  have : Finite α.Aut := hst
  have hι : Injective fun n : ℕ => g ⟨min ε δ / (n + 2), by
      have h1 : 0 < min ε δ := lt_min hε hδ
      constructor
      · have : 0 < min ε δ / ((n : ℝ) + 2) := by positivity
        linarith
      · have : min ε δ / ((n : ℝ) + 2) < min ε δ := div_lt_self h1 (by linarith [n.cast_nonneg (α := ℝ)])
        exact this.trans_le (min_le_left _ _)⟩ := by
    intro n k hnk
    by_contra hne
    have h1 : 0 < min ε δ := lt_min hε hδ
    set a := min ε δ / ((n : ℝ) + 2) with ha
    set b := min ε δ / ((k : ℝ) + 2) with hb
    have ha0 : 0 < a := by positivity
    have hb0 : 0 < b := by positivity
    have ha1 : a < min ε δ := div_lt_self h1 (by linarith [n.cast_nonneg (α := ℝ)])
    have hb1 : b < min ε δ := div_lt_self h1 (by linarith [k.cast_nonneg (α := ℝ)])
    have hab : a ≠ b := fun h => hne (by
      rw [ha, hb, div_eq_div_iff (by positivity) (by positivity)] at h
      exact_mod_cast add_right_cancel (mul_left_cancel₀ h1.ne' h).symm)
    have h2 : F a p = F b p := congrArg (fun u : α.Aut => (autIso u).φ p) hnk
    have h3 : F (a - b) p = p := by
      rw [sub_eq_add_neg, hFa, h2, hinv]
    refine hδF ?_ (sub_ne_zero.2 hab) h3
    rw [Real.dist_eq, sub_zero, abs_lt]
    have := min_le_right ε δ
    constructor <;> linarith
  exact not_injective_infinite_finite _ hι

namespace MarkedSurface

variable {L : Type} {α : MarkedSurface L}

/-- **`∂̄` is injective on `Γ₀(α)` for a stable `α`** (Proposition 2.5). -/
theorem dbar_injective_of_stable (hst : α.IsStable) {V : α.X.S → E2} (hV : V ∈ Gamma0 α.Z)
    (hd : IsDbar α.X.j V (0 : Omega01 α.X.j).val) : V = 0 :=
  holomorphic_field_eq_zero_of_stable hst ⟨hV.1, hd⟩ hV.2

/-- **`H¹(α)` is finite-dimensional for a stable `α`** (Proposition 2.5). -/
theorem finiteDimensional_H1_of_stable (h : α.Admissible) (hst : α.IsStable) :
    FiniteDimensional ℂ α.H1 := by
  obtain ⟨𝒜⟩ := exists_discAtlas α.X.j (finite_Z h)
  exact 𝒜.finiteDimensional_H1 fun V hV hd => dbar_injective_of_stable hst hV hd

end MarkedSurface

/-- **Proposition 2.7**: every stable noded Riemann surface, with ordered, unordered or partially ordered
marked points, has a good complex deformation. -/
theorem exists_goodDeformation_of_stable {L : Type} (α : MarkedSurface L) (h : α.Admissible)
    (hst : α.IsStable) : ∃ 𝔡 : GoodDeformation α, 𝔡.IsStronglyComplex := by
  have : Finite α.Aut := hst
  exact exists_goodDeformation_of_injective h fun V hV hd => dbar_injective_of_stable hst hV hd

end GWMemoir.General
