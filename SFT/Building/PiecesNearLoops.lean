import SFT.Orbit.CylinderDecayTarget

/-!
# Holomorphic cylinders near a periodic orbit: from `C⁰`-near loops to `C¹`-near loops

Hofer–Wysocki–Zehnder, *Finite energy cylinders of small area*, Ergodic Theory Dynam. Systems 22 (2002); Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in
symplectic field theory*, Geom. Topol. 7 (2003), §§5, 10; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, arXiv 1808.07147, §18.3.  The argument is ours.

* `landau`: a function which is `ε`-small, with a derivative of Lipschitz constant `M`, has a derivative `≤ (2 + M) √ε`.
* `OrbitLoop.exists_lipschitz`: a solution with bounded gradient, near the loops, has a derivative which is Lipschitz in `t`; one compares the solution with its translates.
* **`OrbitLoop.exists_near_of_C0`**: a solution with bounded gradient and loops `ε`-near in `C⁰` has loops `K √ε`-near in `C¹`.
* `LoopsNear₀`, **`exists_loopsNear_of_C0`**, **`exists_cylinder_decay_C0`**: the same, and the exponential decay, for `J̃`-holomorphic cylinders in `ℝ × Q` near a periodic orbit.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Module Metric
open scoped RealInnerProductSpace ContDiff Manifold
open GWMemoir GWMemoir.General SFT.Fredholm SFT.Filler

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT

/-! ## 1. Interpolation -/

/-- **Interpolation.** -/
theorem landau {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {g g' : ℝ → X} {ε M t : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) (hg : ∀ x, HasDerivAt g (g' x) x) (h0 : ∀ x, ‖g x‖ ≤ ε)
    (h1 : ∀ h, 0 ≤ h → h ≤ √ε → ‖g' (t + h) - g' t‖ ≤ M * h) : ‖g' t‖ ≤ (2 + M) * √ε := by
  set h := √ε with hh
  have hh0 : 0 < h := Real.sqrt_pos.2 hε
  have hh2 : h * h = ε := Real.mul_self_sqrt hε.le
  have k1 : ∀ x ∈ Icc t (t + h), HasDerivWithinAt (fun x => g x - (x - t) • g' t) (g' x - g' t) (Icc t (t + h)) x := fun x _ => by
    refine ((hg x).sub (((hasDerivAt_id x).sub_const t).smul_const (g' t))).hasDerivWithinAt.congr_deriv ?_
    rw [one_smul]
  have k2 := (convex_Icc t (t + h)).norm_image_sub_le_of_norm_hasDerivWithin_le k1 (C := M * h) (fun x hx => by
    have := h1 (x - t) (by linarith [hx.1]) (by linarith [hx.2])
    rw [add_sub_cancel] at this
    exact this.trans (mul_le_mul_of_nonneg_left (by linarith [hx.2]) hM)) (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
  rw [sub_self, zero_smul, sub_zero, add_sub_cancel_left, Real.norm_of_nonneg hh0.le] at k2
  have k3 : ‖h • g' t‖ ≤ 2 * ε + M * h * h := by
    have e : h • g' t = g (t + h) - g t - (g (t + h) - h • g' t - g t) := by abel
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) k2)
    linarith [h0 (t + h), h0 t]
  rw [norm_smul, Real.norm_of_nonneg hh0.le] at k3
  refine le_of_mul_le_mul_left (k3.trans (le_of_eq ?_)) hh0
  rw [← hh2]; ring

namespace OrbitLoop

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {J₀ : ComplexStr E} {S : C(S¹, E →L[ℝ] E)} (Γ : OrbitLoop E F J₀ S)

/-! ## 2. The derivative is Lipschitz -/

/-- **A solution with bounded gradient near the loops has a derivative which is Lipschitz in `t`.** -/
theorem exists_lipschitz (B : ℝ) : ∃ ρ, 0 < ρ ∧ ∃ h₀, 0 < h₀ ∧ ∃ M, 0 ≤ M ∧ ∀ (w : ℝ × ℝ → F) (p : ℝ × ℝ), Γ.IsSol (ball p.1 (1 / 2)) w →
    (∀ x ∈ ball p.1 (1 / 2) ×ˢ (univ : Set ℝ), ‖fderiv ℝ w x‖ ≤ B) → (∀ s, |s - p.1| < 1 / 2 → ∃ c, ∀ t, ‖w (s, t) - Γ.Z c (s, t)‖ ≤ ρ) →
    ∀ h, 0 ≤ h → h ≤ h₀ → ‖fderiv ℝ w (p.1, p.2 + h) (0, 1) - fderiv ℝ w p (0, 1)‖ ≤ M * h := by
  let φ : ℂ →L[ℝ] ℝ × ℝ := Complex.reCLM.prod Complex.imCLM
  let ψ : ℝ × ℝ →L[ℝ] ℂ := (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)
  have hφψ : ∀ x, φ (ψ x) = x := fun x => Complex.equivRealProdCLM.apply_symm_apply x
  let W : Set F := ⋃ t, ball (Γ.q t) Γ.ε
  have hW : IsOpen W := isOpen_iUnion fun _ => isOpen_ball
  have hsq : ∀ y ∈ W, ∀ v, Γ.J y (Γ.J y v) = -v := fun y hy v => by
    obtain ⟨t, ht⟩ := mem_iUnion.1 hy
    have := Γ.sq t (y - Γ.q t) (by rw [← dist_eq_norm]; exact ht) v
    rwa [add_sub_cancel] at this
  have hKq : IsCompact (Γ.q '' Icc (0 : ℝ) 1) := isCompact_Icc.image Γ.smooth_q.continuous
  obtain ⟨ρ₀, hρ₀, hKW⟩ := hKq.exists_cthickening_subset_open hW (by rintro _ ⟨t, -, rfl⟩; exact mem_iUnion.2 ⟨t, mem_ball_self Γ.ε_pos⟩)
  set B₁ := |B| + 1 with hB₁
  have hB₁0 : 0 < B₁ := by positivity
  have hBB : B ≤ B₁ := by rw [hB₁]; linarith [le_abs_self B]
  obtain ⟨ρ₁, hρ₁, h⟩ := CylDecay.exists_compare_bound Γ.smooth_J hW hsq hKq.cthickening hKW (B₁ * ‖φ‖) (R := 1 / 2) (by norm_num)
  obtain ⟨C, hC0, hC⟩ := h 1
  have hεp := Γ.ε_pos
  refine ⟨min ρ₀ (Γ.ε / 2), lt_min hρ₀ (half_pos Γ.ε_pos), ρ₁ / B₁, by positivity, C * B₁, by positivity, fun w p hw hB hd h h0 hh => ?_⟩
  rcases h0.eq_or_lt with rfl | h0
  · simp
  obtain ⟨c, hc⟩ := hd p.1 (by simp)
  set τ : ℝ := Γ.T * p.1 + c.1
  have hball : ∀ z ∈ ball (ψ p) (1 / 2 : ℝ), (φ z).1 ∈ ball p.1 (1 / 2) := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have h1 := (Complex.abs_re_le_norm (z - ψ p)).trans_lt hz
    rw [Complex.sub_re] at h1; exact h1
  have hop : IsOpen (ball p.1 (1 / 2 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_ball.prod isOpen_univ
  have hdw : ∀ s ∈ ball p.1 (1 / 2 : ℝ), ∀ t, HasFDerivAt w (fderiv ℝ w (s, t)) (s, t) := fun s hs t =>
    ((hw.smooth.contDiffAt (hop.mem_nhds ⟨hs, mem_univ _⟩)).differentiableAt (by simp)).hasFDerivAt
  -- the solution and its translates
  let f : ℝ → ℂ → F := fun k z => w ((φ z).1, (φ z).2 + k) - τ • Γ.e
  have hdf : ∀ k, ∀ z ∈ ball (ψ p) (1 / 2 : ℝ), HasFDerivAt (f k) ((fderiv ℝ w ((φ z).1, (φ z).2 + k)).comp φ) z := fun k z hz => by
    have a1 : HasFDerivAt (fun z : ℂ => ((φ z).1, (φ z).2 + k)) φ z := by
      have := φ.hasFDerivAt (x := z) |>.add_const ((0 : ℝ), k)
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      ext <;> simp
    exact (HasFDerivAt.comp (g := w) (f := fun z : ℂ => ((φ z).1, (φ z).2 + k)) z (hdw _ (hball z hz) _) a1).sub_const _
  have hcurve : ∀ k, IsLocalCurve Γ.J (ball (ψ p) (1 / 2)) (f k) := fun k => by
    refine ⟨((hw.smooth.comp (t := ball p.1 (1 / 2 : ℝ) ×ˢ (univ : Set ℝ)) (s := ball (ψ p) (1 / 2)) (g := w) (f := fun z : ℂ => ((φ z).1, (φ z).2 + k)) ?_ fun z hz => ⟨hball z hz, mem_univ _⟩).sub contDiffOn_const), fun z hz => ?_⟩
    · exact ((contDiff_fst.comp φ.contDiff).prodMk ((contDiff_snd.comp φ.contDiff).add contDiff_const)).contDiffOn
    · rw [(hdf k z hz).fderiv]
      have e1 : φ 1 = (1, 0) := rfl
      have e2 : φ Complex.I = (0, 1) := rfl
      have h1 := hw.eq ((φ z).1, (φ z).2 + k) ⟨hball z hz, mem_univ _⟩
      have h2 : Γ.J (f k z) = Γ.J (w ((φ z).1, (φ z).2 + k)) := by
        change Γ.J (w _ - τ • Γ.e) = _
        rw [sub_eq_add_neg, ← neg_smul, Γ.inv]
      obtain ⟨c', hc'⟩ := hd (φ z).1 (by have := hball z hz; rwa [mem_ball, Real.dist_eq] at this)
      have h3 := Γ.J_sq c' ((φ z).1, (φ z).2 + k) (z := w ((φ z).1, (φ z).2 + k) - Γ.Z c' ((φ z).1, (φ z).2 + k))
        (((hc' _).trans (min_le_right _ _)).trans_lt (by linarith)) (fderiv ℝ w ((φ z).1, (φ z).2 + k) (0, 1))
      rw [add_sub_cancel] at h3
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, e1, e2, h2, eq_neg_of_add_eq_zero_left h1, map_neg, h3, neg_neg]
  have hBf : ∀ k, ∀ z ∈ ball (ψ p) (1 / 2 : ℝ), ‖fderiv ℝ (f k) z‖ ≤ B₁ * ‖φ‖ := fun k z hz => by
    rw [(hdf k z hz).fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (hB ((φ z).1, (φ z).2 + k) ⟨hball z hz, mem_univ _⟩).trans hBB
  have hψp : ψ p ∈ ball (ψ p) (1 / 2 : ℝ) := mem_ball_self (by norm_num)
  have key := hC (f 0) (f h) (ψ p) (B₁ * h) (by positivity) (by rw [le_div_iff₀ hB₁0] at hh; linarith) (hcurve 0) (hcurve h) (hBf 0) (hBf h) (by
      refine mem_cthickening_of_dist_le _ (Γ.q (p.2 + c.2)) _ _ (Γ.q_mem _) ?_
      rw [dist_eq_norm]
      have e : f 0 (ψ p) - Γ.q (p.2 + c.2) = w (p.1, p.2) - Γ.Z c (p.1, p.2) := by
        change w ((φ (ψ p)).1, (φ (ψ p)).2 + 0) - τ • Γ.e - _ = _
        rw [hφψ, add_zero]; simp only [Z]; abel
      rw [e]; exact (hc _).trans (min_le_left _ _)) fun z hz => by
    have e : f h z - f 0 z = w ((φ z).1, (φ z).2 + h) - w ((φ z).1, (φ z).2) := by
      change w _ - τ • Γ.e - (w ((φ z).1, (φ z).2 + 0) - τ • Γ.e) = _
      rw [add_zero]; abel
    rw [e]
    have a1 : ∀ t ∈ (univ : Set ℝ), HasDerivWithinAt (fun t => w ((φ z).1, t)) (fderiv ℝ w ((φ z).1, t) (0, 1)) univ t := fun t _ =>
      (HasFDerivAt.comp_hasDerivAt (l := w) t (hdw _ (hball z hz) t) ((hasDerivAt_const t _).prodMk (hasDerivAt_id t))).hasDerivWithinAt
    have a2 := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le a1 (C := B₁) (fun t _ => by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (by simp [Prod.norm_def])).trans ?_)
      exact (hB ((φ z).1, t) ⟨hball z hz, mem_univ _⟩).trans hBB) (mem_univ (φ z).2) (mem_univ ((φ z).2 + h))
    rwa [add_sub_cancel_left, Real.norm_of_nonneg h0.le] at a2
  rw [norm_iteratedFDeriv_one] at key
  have e3 : fderiv ℝ (fun z => f h z - f 0 z) (ψ p) = (fderiv ℝ w (p.1, p.2 + h)).comp φ - (fderiv ℝ w p).comp φ := by
    have a1 := ((hdf h _ hψp).sub (hdf 0 _ hψp)).fderiv
    rw [hφψ, add_zero] at a1; exact a1
  rw [e3] at key
  have e4 := (ContinuousLinearMap.le_opNorm ((fderiv ℝ w (p.1, p.2 + h)).comp φ - (fderiv ℝ w p).comp φ) Complex.I).trans
    (mul_le_mul_of_nonneg_right key (norm_nonneg _))
  rw [Complex.norm_I, mul_one] at e4
  refine le_trans (le_of_eq ?_) (e4.trans (le_of_eq (by ring)))
  rfl

/-- **From `C⁰` to `C¹`.** -/
theorem exists_near_of_C0 (B : ℝ) : ∃ ρ, 0 < ρ ∧ ∃ K, 1 ≤ K ∧ ∀ (w : ℝ × ℝ → F) (I I' : Set ℝ) (ε : ℝ), 0 < ε → ε ≤ ρ → (∀ s ∈ I', ∀ y, |y - s| < 1 / 2 → y ∈ I) → Γ.IsSol I w →
    (∀ x ∈ I ×ˢ (univ : Set ℝ), ‖fderiv ℝ w x‖ ≤ B) → (∀ s ∈ I, ∃ c, ∀ t, ‖w (s, t) - Γ.Z c (s, t)‖ ≤ ε) → Γ.Near I' w (K * √ε) := by
  obtain ⟨ρ, hρ, h₀, hh₀, M, hM, hL⟩ := Γ.exists_lipschitz B
  obtain ⟨M', hM'0, hM'⟩ := exists_bound_q (f := deriv (deriv Γ.q)) ((contDiff_infty_iff_deriv.1 (contDiff_infty_iff_deriv.1 Γ.smooth_q).2).2.continuous) fun t => by
    have h1 : (fun t => deriv Γ.q (t + 1)) = deriv Γ.q := funext Γ.per_dq
    rw [← deriv_comp_add_const, h1]
  refine ⟨min 1 (min ρ (h₀ ^ 2)), by positivity, 2 + (M + M'), by linarith, fun w I I' ε hε hερ hI hw hB hd s hs => ?_⟩
  have hε1 : ε ≤ 1 := hερ.trans (min_le_left _ _)
  obtain ⟨c, hc⟩ := hd s (hI s hs s (by simp))
  have hb : ball s (1 / 2 : ℝ) ⊆ I := fun y hy => hI s hs y (by rwa [mem_ball, Real.dist_eq] at hy)
  have hsm : IsOpen (ball s (1 / 2 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_ball.prod isOpen_univ
  have hdg : ∀ t, HasDerivAt (fun t => w (s, t) - Γ.Z c (s, t)) (fderiv ℝ w (s, t) (0, 1) - deriv Γ.q (t + c.2)) t := fun t => by
    have d1 := (((hw.mono hb).smooth.contDiffAt (hsm.mem_nhds (show (s, t) ∈ _ from ⟨mem_ball_self (by norm_num), mem_univ _⟩))).differentiableAt (by simp)).hasFDerivAt
    have d2 := d1.sub (((Γ.contDiff_Z c).differentiable (by simp)) (s, t)).hasFDerivAt
    have d3 : HasDerivAt (fun t : ℝ => (s, t)) ((0 : ℝ), (1 : ℝ)) t := (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
    refine (HasFDerivAt.comp_hasDerivAt (l := fun p => w p - Γ.Z c p) t d2 d3).congr_deriv ?_
    rw [sub_apply, Γ.fderiv_Z]; simp
  refine ⟨c, fun t => ⟨(hc t).trans ?_, ?_⟩⟩
  · have h1 : ε ≤ √ε := Real.le_sqrt_of_sq_le (by nlinarith)
    exact h1.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) (by linarith))
  · refine landau hε (by linarith) hdg hc fun h h1 h2 => ?_
    have h3 : h ≤ h₀ := h2.trans ((Real.sqrt_le_sqrt (hερ.trans ((min_le_right _ _).trans (min_le_right _ _)))).trans_eq (Real.sqrt_sq hh₀.le))
    have h4 := hL w (s, t) (hw.mono hb) (fun x hx => hB x ⟨hb hx.1, hx.2⟩) (fun y hy => by
      obtain ⟨c', hc'⟩ := hd y (hI s hs y hy)
      exact ⟨c', fun t => (hc' t).trans (hερ.trans ((min_le_right _ _).trans (min_le_left _ _)))⟩) h h1 h3
    have h5 := convex_univ.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := deriv Γ.q) (fun x _ => (contDiff_infty_iff_deriv.1 Γ.smooth_q).2.differentiable (by simp) x) (fun x _ => hM' x)
      (mem_univ (t + c.2)) (mem_univ (t + h + c.2))
    rw [show t + h + c.2 - (t + c.2) = h by ring, Real.norm_of_nonneg h1] at h5
    have e : fderiv ℝ w (s, t + h) (0, 1) - deriv Γ.q (t + h + c.2) - (fderiv ℝ w (s, t) (0, 1) - deriv Γ.q (t + c.2)) =
      (fderiv ℝ w (s, t + h) (0, 1) - fderiv ℝ w (s, t) (0, 1)) - (deriv Γ.q (t + h + c.2) - deriv Γ.q (t + c.2)) := by abel
    rw [e, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add h4 h5)

end OrbitLoop

/-! ## 3. Cylinders in `ℝ × Q` -/

/-- The ends moved inwards by `1`. -/
def inL (s₁ : WithBot ℝ) : WithBot ℝ := WithBot.map (· + 1) s₁

/-- The ends moved inwards by `1`. -/
def inR (s₂ : WithTop ℝ) : WithTop ℝ := WithTop.map (· - 1) s₂

theorem cylI_in {s₁ : WithBot ℝ} {s₂ : WithTop ℝ} {s y : ℝ} (hs : s ∈ cylI (inL s₁) (inR s₂)) (hy : |y - s| < 1) : y ∈ cylI s₁ s₂ := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hy
  constructor
  · induction s₁ using WithBot.recBotCoe with
    | bot => exact WithBot.bot_lt_coe y
    | coe r => have := WithBot.coe_lt_coe.1 (show ((r + 1 : ℝ) : WithBot ℝ) < (s : WithBot ℝ) from hs.1); exact WithBot.coe_lt_coe.2 (by linarith)
  · induction s₂ using WithTop.recTopCoe with
    | top => exact WithTop.coe_lt_top y
    | coe r => have := WithTop.coe_lt_coe.1 (show (s : WithTop ℝ) < ((r - 1 : ℝ) : WithTop ℝ) from hs.2); exact WithTop.coe_lt_coe.2 (by linarith)

theorem inn_in {s₁ : WithBot ℝ} {s₂ : WithTop ℝ} {a x : ℝ} (hx : x ∈ inn (a + 1) s₁ s₂) : x ∈ inn a (inL s₁) (inR s₂) := by
  constructor
  · induction s₁ using WithBot.recBotCoe with
    | bot => exact bot_le
    | coe r => have := WithBot.coe_le_coe.1 hx.1; exact WithBot.coe_le_coe.2 (by simp only; linarith)
  · induction s₂ using WithTop.recTopCoe with
    | top => exact le_top
    | coe r => have := WithTop.coe_le_coe.1 hx.2; exact WithTop.coe_le_coe.2 (by simp only; linarith)

theorem wL_inL (μ : ℝ) (s₁ : WithBot ℝ) (x : ℝ) : wL μ (inL s₁) x = Real.exp μ * wL μ s₁ x := by
  induction s₁ using WithBot.recBotCoe with
  | bot => exact (mul_zero _).symm
  | coe r => change Real.exp _ = _ * Real.exp _; rw [← Real.exp_add]; congr 1; ring

theorem wR_inR (μ : ℝ) (s₂ : WithTop ℝ) (x : ℝ) : wR μ (inR s₂) x = Real.exp μ * wR μ s₂ x := by
  induction s₂ using WithTop.recTopCoe with
  | top => exact (mul_zero _).symm
  | coe r => change Real.exp _ = _ * Real.exp _; rw [← Real.exp_add]; congr 1; ring

theorem IsJCyl.mono {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I I' : Set ℝ} {a : ℝ × ℝ → ℝ} {u : ℝ × ℝ → Q}
    (h : IsJCyl J I a u) (hI : I' ⊆ I) : IsJCyl J I' a u :=
  ⟨h.smooth_a.mono (prod_mono hI Subset.rfl), h.smooth_u.mono (prod_mono hI Subset.rfl), h.per_a, h.per_u, fun p hp => h.eq p ⟨hI hp.1, hp.2⟩⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {ι : Type} [Fintype ι]

/-- **Every loop of the cylinder is `C⁰`-near the loop of a trivial cylinder**, which may depend on the loop. -/
def LoopsNear₀ (b : Bool) (P : PeriodicOrbit E Q) (Ψ : Q → ι → ℝ) (γ : S¹ → Q) (I : Set ℝ) (a : ℝ × ℝ → ℝ) (u : ℝ × ℝ → Q) (ε : ℝ) : Prop :=
  ∀ s ∈ I, ∃ c : ℝ × ℝ, ∀ t, ‖((a (s, t), Ψ (u (s, t))) : SFT.Orbit.Tgt ι) - trivCyl b P Ψ γ c (s, t)‖ ≤ ε

variable [DecidableEq ι] {J : H.CompatibleJ} {P : PeriodicOrbit E Q}

/-- **Loops which are `C⁰`-near a periodic orbit are `C¹`-near**, if the gradient is bounded. -/
theorem exists_loopsNear_of_C0 [T2Space Q] (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) (c : OrbitChart E (γ.1 : S¹ → Q) ι) (hι : Fintype.card ι = finrank ℝ E)
    {A : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} (hA : ContDiff ℝ ∞ A) (hE : c.Extends J A) {Ψ : Q → ι → ℝ} (hΨ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) ∞ Ψ) {O : Set Q}
    (hγO : ∀ t, γ.1 t ∈ O) (hΨc : ∀ q ∈ O, Ψ q = c.Φ q) (hAJ : ∀ q ∈ O, ∀ w, A (Ψ q) (hatV E Ψ q w) = hatV E Ψ q (J.Jtilde q w))
    {d : ℝ} (hd : IsAdmissibleWeight J P d) (h2 : d < 2 * Real.pi) (b : Bool) (B : ℝ) :
    ∃ ρ, 0 < ρ ∧ ∃ K, 1 ≤ K ∧ ∀ (a : ℝ × ℝ → ℝ) (u : ℝ × ℝ → Q) (I I' : Set ℝ) (ε : ℝ), 0 < ε → ε ≤ ρ → IsOpen I → (∀ s ∈ I', ∀ y, |y - s| < 1 / 2 → y ∈ I) →
      IsJCyl J I a u → (∀ p ∈ I ×ˢ (univ : Set ℝ), u p ∈ O) → (∀ p ∈ I ×ˢ (univ : Set ℝ), ‖fderiv ℝ (fun x => ((a x, Ψ (u x)) : SFT.Orbit.Tgt ι)) p‖ ≤ B) →
      LoopsNear₀ b P Ψ γ.1 I a u ε → LoopsNear b P Ψ γ.1 I' a u (K * √ε) := by
  obtain ⟨S, Δ, Γ, hΔ, hS, hs, h0, hJ, hq, he, hT⟩ := exists_orbitLoop hP hγ c hι hA hE hd h2 b
  obtain ⟨ρ, hρ, K, hK, h⟩ := Γ.exists_near_of_C0 B
  have hZ : ∀ c₀, trivCyl b P Ψ γ.1 c₀ = Γ.Z c₀ := fun c₀ => funext fun p => by
    rw [OrbitLoop.Z, hq, he, hT, trivCyl, hΨc _ (hγO _)]
    ext <;> simp
  refine ⟨ρ, hρ, K, hK, fun a u I I' ε hε hερ hI hII hu hO hB hn s hs' => ?_⟩
  have hop : IsOpen (I ×ˢ (univ : Set ℝ)) := hI.prod isOpen_univ
  have hsol : Γ.IsSol I fun x => ((a x, Ψ (u x)) : SFT.Orbit.Tgt ι) :=
    { smooth := hu.smooth_a.prodMk (hΨ.comp_contMDiffOn hu.smooth_u).contDiffOn
      per := fun s t => by simp only [hu.per_a, hu.per_u]
      eq := fun p hp => by
        obtain ⟨-, h3⟩ := hasFDerivAt_read hΨ ((hu.smooth_a.contDiffAt (hop.mem_nhds hp)).differentiableAt (by simp))
          ((hu.smooth_u.contMDiffAt (hop.mem_nhds hp)).mdifferentiableAt (by simp))
        rw [h3, h3, hJ, hAJ _ (hO p hp), ← map_add, hu.eq p hp, map_zero] }
  obtain ⟨c₀, h4⟩ := h _ I I' ε hε hερ hII hsol hB (fun s hs => by
    obtain ⟨c₀, h5⟩ := hn s hs
    exact ⟨c₀, fun t => by rw [← hZ]; exact h5 t⟩) s hs'
  refine ⟨c₀, fun t => ⟨by rw [hZ]; exact (h4 t).1, ?_⟩⟩
  rw [hZ, Γ.fderiv_Z]
  simpa using (h4 t).2

/-- **Uniform exponential decay from `C⁰`-nearness and a gradient bound**, in the coordinates of a tube, which exist by `exists_tubeFun`. -/
theorem exists_cylinder_decay_C0 [T2Space Q] (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) (c : OrbitChart E (γ.1 : S¹ → Q) ι) (hι : Fintype.card ι = finrank ℝ E)
    {A : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} (hA : ContDiff ℝ ∞ A) (hE : c.Extends J A) {Ψ : Q → ι → ℝ} (hΨ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) ∞ Ψ) {O : Set Q}
    (hγO : ∀ t, γ.1 t ∈ O) (hΨc : ∀ q ∈ O, Ψ q = c.Φ q) (hAJ : ∀ q ∈ O, ∀ w, A (Ψ q) (hatV E Ψ q w) = hatV E Ψ q (J.Jtilde q w))
    {d : ℝ} (hd : IsAdmissibleWeight J P d) (h2 : d < 2 * Real.pi) (b : Bool) (B : ℝ) :
    ∃ μ, d < μ ∧ ∃ ρ, 0 < ρ ∧ ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧ ∀ (a : ℝ × ℝ → ℝ) (u : ℝ × ℝ → Q) (s₁ : WithBot ℝ) (s₂ : WithTop ℝ) (ε : ℝ), 0 < ε → ε ≤ ρ →
      IsJCyl J (cylI s₁ s₂) a u → (∀ p ∈ cylI s₁ s₂ ×ˢ (univ : Set ℝ), u p ∈ O) →
      (∀ p ∈ cylI s₁ s₂ ×ˢ (univ : Set ℝ), ‖fderiv ℝ (fun x => ((a x, Ψ (u x)) : SFT.Orbit.Tgt ι)) p‖ ≤ B) → LoopsNear₀ b P Ψ γ.1 (cylI s₁ s₂) a u ε →
      ∃ c₀ : ℝ × ℝ, ∀ (j : ℕ) (p : ℝ × ℝ), p.1 ∈ inn 4 s₁ s₂ →
        ‖iteratedFDeriv ℝ j (fun x => ((a x, Ψ (u x)) : SFT.Orbit.Tgt ι) - trivCyl b P Ψ γ.1 c₀ x) p‖ ≤ C j * √ε * (wL μ s₁ p.1 + wR μ s₂ p.1) := by
  obtain ⟨μ, hμ, ρ, hρ, C, hC, h⟩ := exists_cylinder_decay hP hγ c hι hA hE hΨ hγO hΨc hAJ hd h2 b
  obtain ⟨ρ', hρ', K, hK, h'⟩ := exists_loopsNear_of_C0 hP hγ c hι hA hE hΨ hγO hΨc hAJ hd h2 b B
  have hK0 : 0 < K := by linarith
  refine ⟨μ, hμ, min ρ' ((ρ / K) ^ 2), by positivity, fun j => C j * K * Real.exp μ, fun j => mul_nonneg (mul_nonneg (hC j) hK0.le) (Real.exp_pos _).le,
    fun a u s₁ s₂ ε hε hερ hu hO hB hn => ?_⟩
  have hsub : cylI (inL s₁) (inR s₂) ⊆ cylI s₁ s₂ := fun s hs => cylI_in hs (by simp)
  have h1 := h' a u _ (cylI (inL s₁) (inR s₂)) ε hε (hερ.trans (min_le_left _ _)) (isOpen_cylI s₁ s₂) (fun s hs y hy => cylI_in hs (by linarith)) hu hO hB hn
  have h3 : K * √ε ≤ ρ := by
    have := (Real.sqrt_le_sqrt (hερ.trans (min_le_right _ _))).trans_eq (Real.sqrt_sq (by positivity))
    rw [le_div_iff₀ hK0] at this; linarith
  obtain ⟨c₀, h4⟩ := h a u _ _ (K * √ε) (mul_pos hK0 (Real.sqrt_pos.2 hε)) h3 (hu.mono hsub) (fun p hp => hO p ⟨hsub hp.1, hp.2⟩) h1
  refine ⟨c₀, fun j p hp => (h4 j p (inn_in (by norm_num; exact hp))).trans (le_of_eq ?_)⟩
  rw [wL_inL, wR_inR]; ring

end SFT
