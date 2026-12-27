import SFT.Orbit.CylinderDecayStep

/-!
# Holomorphic cylinders near a loop: the estimate at the centre of a window

Hofer–Wysocki–Zehnder, *Finite energy cylinders of small area*, Ergodic Theory Dynam. Systems 22 (2002); Fish–Hofer, *Lectures on Polyfolds and Symplectic
Field Theory*, arXiv 1808.07147, §18.3.  The argument below is ours.

* **`OrbitLoop.exists_core`**: if `|w - Z_0| ≤ β e^{μ|s - s₀|}` for `|s - s₀| ≤ L + 1`, then `|w - Z_c| ≤ θ β` for `|s - s₀| ≤ 1` and some constant `c`.  Here `θ > 0` is
  given, `L` depends on `θ`, and `β` has to be small.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Module Metric
open scoped RealInnerProductSpace ContDiff
open GWMemoir GWMemoir.General SFT.Fredholm

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT.OrbitLoop

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {J₀ : ComplexStr E} {S : C(S¹, E →L[ℝ] E)} (Γ : OrbitLoop E F J₀ S)

/-- The part of the solution on a window, in the frame. -/
def loc (w : ℝ × ℝ → F) (s₀ L : ℝ) (p : ℝ × ℝ) : E := cut s₀ L p.1 • Γ.L p.2 (w p - Γ.Z 0 p)

variable {Γ}

theorem contDiffOn_eta {I : Set ℝ} {w : ℝ × ℝ → F} (hw : Γ.IsSol I w) : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Γ.L p.2 (w p - Γ.Z 0 p)) (I ×ˢ univ) :=
  (Γ.smooth_L.comp contDiff_snd).contDiffOn.clm_apply (hw.smooth.sub (Γ.contDiff_Z 0).contDiffOn)

theorem isCpt_loc {w : ℝ × ℝ → F} {s₀ L : ℝ} (hw : Γ.IsSol (ball s₀ (L + 2)) w) : CylDecay.IsCpt (Γ.loc w s₀ L) where
  smooth := contDiff_iff_contDiffAt.2 fun p => by
    by_cases hp : p.1 ∈ ball s₀ (L + 2)
    · exact ((contDiff_cut s₀ L).comp contDiff_fst).contDiffAt.smul ((contDiffOn_eta hw).contDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩))
    · have ho : IsOpen {p : ℝ × ℝ | L < |p.1 - s₀|} := isOpen_lt continuous_const (by fun_prop)
      have hp' : L < |p.1 - s₀| := by
        rw [mem_ball, Real.dist_eq, not_lt] at hp; linarith
      refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [ho.mem_nhds hp'] with x hx
      rw [loc, cut_eq_zero (le_of_lt hx), zero_smul]
  per s t := by
    have h1 := ((Γ.isSol_Z 0).per s t)
    simp only [loc, hw.per, h1, Γ.per_L]
  supp := ⟨|s₀| + |L|, fun s t hs => by
    have h1 : L ≤ |s - s₀| := by
      have := abs_sub_abs_le_abs_sub s s₀
      linarith [le_abs_self L]
    rw [loc, cut_eq_zero h1, zero_smul]⟩

/-- The operator on the part of the solution. -/
theorem lin_loc {w : ℝ × ℝ → F} {s₀ L : ℝ} (hw : Γ.IsSol (ball s₀ (L + 2)) w) {p : ℝ × ℝ} (hp : p.1 ∈ ball s₀ (L + 2)) :
    CylDecay.lin J₀ S (Γ.loc w s₀ L) p = deriv (cut s₀ L) p.1 • Γ.L p.2 (w p - Γ.Z 0 p) +
      cut s₀ L p.1 • CylDecay.lin J₀ S (fun p => Γ.L p.2 (w p - Γ.Z 0 p)) p := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => cut s₀ L p.1) ((ContinuousLinearMap.toSpanSingleton ℝ (deriv (cut s₀ L) p.1)).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
    HasFDerivAt.comp (g := cut s₀ L) (f := Prod.fst) p (((contDiff_cut s₀ L).differentiable (by simp) p.1).hasDerivAt.hasFDerivAt) hasFDerivAt_fst
  have h2 := (((contDiffOn_eta hw).contDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)).differentiableAt (by simp)).hasFDerivAt
  have h3 : ∀ v, fderiv ℝ (Γ.loc w s₀ L) p v = cut s₀ L p.1 • fderiv ℝ (fun p : ℝ × ℝ => Γ.L p.2 (w p - Γ.Z 0 p)) p v +
      (v.1 * deriv (cut s₀ L) p.1) • Γ.L p.2 (w p - Γ.Z 0 p) := fun v => congrArg (fun T : ℝ × ℝ →L[ℝ] E => T v) (h1.smul h2).fderiv
  rw [CylDecay.lin, CylDecay.lin, h3, h3, loc]
  simp only [one_mul, zero_mul, zero_smul, add_zero, map_smul, smul_add]
  abel

variable (Γ)

set_option maxHeartbeats 1000000 in
/-- **The estimate at the centre of a window.** -/
theorem exists_core (hS : IsSymm S) (hs : IsLoopSmooth S) {μ δ : ℝ} (hμ0 : 0 < μ) (hμ : μ < δ) (h0 : ∀ ν ∈ specSet (SFT.Fredholm.asymOp J₀ S), |ν| ≤ δ → ν = 0) (B : ℝ)
    {θ : ℝ} (hθ : 0 < θ) : ∃ L : ℝ, 2 ≤ L ∧ ∃ ρ, 0 < ρ ∧ ∀ (w : ℝ × ℝ → F) (s₀ β : ℝ), 0 < β → β ≤ ρ → Γ.IsSol (ball s₀ (L + 2)) w →
      (∀ x ∈ ball s₀ (L + 2) ×ˢ (univ : Set ℝ), ‖fderiv ℝ w x‖ ≤ B) → (∀ s t, |s - s₀| ≤ L + 1 → ‖w (s, t) - Γ.Z 0 (s, t)‖ ≤ β * Real.exp (μ * |s - s₀|)) →
      ∃ c, Γ.Win w s₀ c (θ * β) := by
  set μ' := (μ + δ) / 2 with hμ'
  have hμμ' : μ < μ' := by rw [hμ']; linarith
  have hμ'δ : μ' < δ := by rw [hμ']; linarith
  obtain ⟨Cg, hCg, hgrow⟩ := CylDecay.exists_growth_estimate hS hs (hμ0.trans hμμ').le hμ'δ h0
  obtain ⟨ρc, hρc, hρc1, hρcε, hcmp⟩ := Γ.exists_compare B
  obtain ⟨C₃, hC₃, hcmp1⟩ := hcmp 1
  obtain ⟨CT, hCT, hT⟩ := Γ.exists_taylor
  obtain ⟨Cq, hCq, hTq⟩ := Γ.exists_taylor_q
  obtain ⟨Bq, hBq, hdq⟩ := exists_bound_q Γ.smooth_dq.continuous Γ.per_dq
  obtain ⟨CG, hCG, hG⟩ := exists_bound_q Γ.smooth_G.continuous Γ.per_G
  obtain ⟨CL, hCL, hL⟩ := exists_bound_q Γ.smooth_L.continuous Γ.per_L
  obtain ⟨Cs, hCs, hcut⟩ := exists_cut_bound
  -- the choice of the constants
  set ϑ := θ / (2 * (CG * Cg * Real.exp δ + 1)) with hϑ
  have hϑ0 : 0 < ϑ := by positivity
  have hϑ1 : CG * Cg * Real.exp δ * ϑ ≤ θ / 2 := by
    rw [hϑ, mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [mul_nonneg (mul_nonneg hCG hCg.le) (Real.exp_pos δ).le]
  set C₉ := CG * (CL + Cg * ϑ) / Γ.ind with hC₉
  have hC₉0 : 0 ≤ C₉ := div_nonneg (by positivity) Γ.ind_pos.le
  obtain ⟨L, hL2, hLϑ⟩ : ∃ L : ℝ, 2 ≤ L ∧ 2 * Cs * CL * Real.exp (-((μ' - μ) * (L - 1))) ≤ ϑ / 2 := by
    have h1 : Tendsto (fun L : ℝ => 2 * Cs * CL * Real.exp (-((μ' - μ) * (L - 1)))) atTop (𝓝 (2 * Cs * CL * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_atTop_add_const_right _ (-1) tendsto_id).const_mul_atTop (sub_pos.2 hμμ'))).const_mul _
    rw [mul_zero] at h1
    obtain ⟨L, h2, h3⟩ := ((h1.eventually_le_const (half_pos hϑ0)).and (eventually_ge_atTop 2)).exists
    exact ⟨L, h3, h2⟩
  set X := Real.exp (μ * (L + 1)) with hX
  have hX0 : 0 < X := Real.exp_pos _
  set C₅ := CL * CT * (C₃ + Bq) with hC₅
  have hC₅0 : 0 ≤ C₅ := by positivity
  refine ⟨L, hL2, min (ρc / X) (min (ϑ / (2 * (C₅ + 1) * X)) (θ / (2 * (Cq * C₉ ^ 2 + 1)))), by positivity, fun w s₀ β hβ hβρ hw hB hh => ?_⟩
  have b1 : β * X ≤ ρc := (le_div_iff₀ hX0).1 (hβρ.trans (min_le_left _ _))
  have b2 : C₅ * (β * X) ≤ ϑ / 2 := by
    have := (le_div_iff₀ (by positivity)).1 (hβρ.trans ((min_le_right _ _).trans (min_le_left _ _)))
    nlinarith [mul_pos hβ hX0]
  have b3 : Cq * C₉ ^ 2 * β ≤ θ / 2 := by
    have := (le_div_iff₀ (by positivity)).1 (hβρ.trans ((min_le_right _ _).trans (min_le_right _ _)))
    nlinarith
  -- the values and the derivatives of `h`
  have hle : ∀ s, |s - s₀| ≤ L + 1 → β * Real.exp (μ * |s - s₀|) ≤ β * X := fun s hs =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs hμ0.le)) hβ.le
  have hder : ∀ p : ℝ × ℝ, |p.1 - s₀| ≤ L + 1 / 2 → ‖fderiv ℝ (fun p => w p - Γ.Z 0 p) p (0, 1)‖ ≤ C₃ * (β * X) := fun p hp => by
    have hsub : ball p.1 (1 / 2) ⊆ ball s₀ (L + 2) := fun s hs' => by
      rw [mem_ball, Real.dist_eq] at hs' ⊢
      have := abs_add_le (s - p.1) (p.1 - s₀)
      rw [sub_add_sub_cancel] at this; linarith
    have h1 := hcmp1 w 0 p (β * X) (by positivity) b1 (hw.mono hsub) (fun x hx => hB x ⟨hsub hx.1, hx.2⟩) fun s t hs' => by
      have h2 : |s - s₀| ≤ L + 1 := by
        have := abs_add_le (s - p.1) (p.1 - s₀)
        rw [sub_add_sub_cancel] at this; linarith
      exact (hh s t h2).trans (hle s h2)
    rw [norm_iteratedFDeriv_one] at h1
    refine ((ContinuousLinearMap.le_opNorm _ _).trans ?_).trans h1
    exact mul_le_of_le_one_right (norm_nonneg _) (by simp [Prod.norm_def])
  -- the equation
  have hlin : ∀ p : ℝ × ℝ, ‖CylDecay.lin J₀ S (Γ.loc w s₀ L) p‖ ≤ β * ϑ * Real.exp (μ' * |p.1 - s₀|) := fun p => by
    by_cases hp : |p.1 - s₀| ≤ L
    swap
    · have h1 : Γ.loc w s₀ L =ᶠ[𝓝 p] fun _ => 0 := by
        have ho : IsOpen {p : ℝ × ℝ | L < |p.1 - s₀|} := isOpen_lt continuous_const (by fun_prop)
        filter_upwards [ho.mem_nhds (not_le.1 hp)] with x hx
        rw [loc, cut_eq_zero (le_of_lt hx), zero_smul]
      rw [CylDecay.lin, h1.fderiv_eq, h1.eq_of_nhds]
      simp only [fderiv_const_apply, zero_apply, map_zero, add_zero, norm_zero]
      positivity
    have hpb : p.1 ∈ ball s₀ (L + 2) := by rw [mem_ball, Real.dist_eq]; linarith
    set x := |p.1 - s₀| with hx
    have hx0 : 0 ≤ x := abs_nonneg _
    set h := w p - Γ.Z 0 p with hh0
    have n1 : ‖h‖ ≤ β * Real.exp (μ * x) := hh p.1 p.2 (by linarith)
    have n1' : ‖h‖ ≤ β * X := n1.trans (hle p.1 (by linarith))
    have n2 : ‖h‖ ≤ 1 := n1'.trans (b1.trans hρc1)
    have n3 := hder p (by linarith)
    obtain ⟨-, t1, t2⟩ := hT p.2 h n2
    have hdw : DifferentiableAt ℝ w p := (hw.smooth.contDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨hpb, mem_univ _⟩)).differentiableAt (by simp)
    have e1 := Γ.G_lin hdw (hw.eq p ⟨hpb, mem_univ _⟩)
    have e2 : ‖CylDecay.lin J₀ S (fun p => Γ.L p.2 (w p - Γ.Z 0 p)) p‖ ≤ C₅ * (β * X) * (β * Real.exp (μ * x)) := by
      rw [← Γ.L_G p.2 (CylDecay.lin J₀ S _ p), e1]
      refine ((Γ.L p.2).le_opNorm _).trans ?_
      have m1 : ‖(Γ.J (Γ.q p.2 + h) - Γ.J (Γ.q p.2)) (fderiv ℝ (fun p => w p - Γ.Z 0 p) p (0, 1))‖ ≤ CT * (β * Real.exp (μ * x)) * (C₃ * (β * X)) :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (t1.trans (by gcongr)) n3 (norm_nonneg _) (by positivity))
      have m2 : ‖(Γ.J (Γ.q p.2 + h) - Γ.J (Γ.q p.2) - fderiv ℝ Γ.J (Γ.q p.2) h) (deriv Γ.q p.2)‖ ≤ CT * ((β * Real.exp (μ * x)) * (β * X)) * Bq := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (t2.trans ?_) (hdq _) (norm_nonneg _) (by positivity))
        rw [sq]; gcongr
      have m3 := (norm_sub_le _ _).trans (add_le_add ((norm_neg _).trans_le m1) m2)
      calc _ ≤ CL * (CT * (β * Real.exp (μ * x)) * (C₃ * (β * X)) + CT * ((β * Real.exp (μ * x)) * (β * X)) * Bq) :=
            mul_le_mul (hL _) m3 (norm_nonneg _) hCL
        _ = _ := by rw [hC₅]; ring
    have e3 : Real.exp (μ * x) ≤ Real.exp (μ' * x) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hμμ'.le hx0)
    have e4 : ‖deriv (cut s₀ L) p.1 • Γ.L p.2 h‖ ≤ β * (ϑ / 2) * Real.exp (μ' * x) := by
      obtain ⟨g1, g2⟩ := deriv_cut hcut s₀ L p.1
      by_cases hxL : x < L - 1
      · rw [g2 hxL, zero_smul, norm_zero]; positivity
      · have g3 : Real.exp (μ * x) ≤ Real.exp (-((μ' - μ) * (L - 1))) * Real.exp (μ' * x) := by
          rw [← Real.exp_add, Real.exp_le_exp]
          nlinarith [not_lt.1 hxL]
        rw [norm_smul, Real.norm_eq_abs]
        calc _ ≤ 2 * Cs * (CL * (β * (Real.exp (-((μ' - μ) * (L - 1))) * Real.exp (μ' * x)))) := by
              refine mul_le_mul g1 (((Γ.L p.2).le_opNorm _).trans (mul_le_mul (hL _) (n1.trans (by gcongr)) (norm_nonneg _) hCL)) (norm_nonneg _) (by positivity)
          _ = β * (2 * Cs * CL * Real.exp (-((μ' - μ) * (L - 1)))) * Real.exp (μ' * x) := by ring
          _ ≤ _ := by gcongr
    have e5 : ‖cut s₀ L p.1 • CylDecay.lin J₀ S (fun p => Γ.L p.2 (w p - Γ.Z 0 p)) p‖ ≤ β * (ϑ / 2) * Real.exp (μ' * x) := by
      rw [norm_smul, Real.norm_of_nonneg (cut_mem _ _ _).1]
      refine (mul_le_of_le_one_left (norm_nonneg _) (cut_mem _ _ _).2).trans (e2.trans ?_)
      calc C₅ * (β * X) * (β * Real.exp (μ * x)) ≤ ϑ / 2 * (β * Real.exp (μ' * x)) := by gcongr
        _ = _ := by ring
    rw [lin_loc hw hpb]
    refine (norm_add_le _ _).trans ((add_le_add e4 e5).trans (le_of_eq (by ring)))
  obtain ⟨κ, hκ, hκb⟩ := hgrow s₀ (Γ.loc w s₀ L) (β * ϑ) (isCpt_loc hw) (by positivity) hlin
  obtain ⟨r, ρ, hrρ⟩ := Γ.ker κ hκ
  have hloc : ∀ s t, |s - s₀| ≤ 1 → Γ.loc w s₀ L (s, t) = Γ.L t (w (s, t) - Γ.Z 0 (s, t)) := fun s t hs => by
    rw [loc, cut_eq_one (by linarith), one_smul]
  have hρ : |ρ| ≤ C₉ * β := by
    have k1 := hκb (s₀, 0)
    simp only [sub_self, abs_zero, mul_zero, Real.exp_zero, mul_one] at k1
    rw [hloc s₀ 0 (by simp)] at k1
    have k2 : ‖Γ.L 0 (w (s₀, 0) - Γ.Z 0 (s₀, 0))‖ ≤ CL * β := by
      refine ((Γ.L 0).le_opNorm _).trans (mul_le_mul (hL _) ?_ (norm_nonneg _) hCL)
      have := hh s₀ 0 (by simp; linarith)
      simpa using this
    have k3 : ‖κ ((0 : ℝ) : S¹)‖ ≤ (CL + Cg * ϑ) * β := by
      have := norm_sub_norm_le (κ ((0 : ℝ) : S¹)) (Γ.L 0 (w (s₀, 0) - Γ.Z 0 (s₀, 0)))
      rw [norm_sub_rev] at this
      calc _ ≤ Cg * (β * ϑ) + CL * β := by linarith
        _ = _ := by ring
    have k4 : Γ.ind * (|r| + |ρ|) ≤ CG * ((CL + Cg * ϑ) * β) := by
      refine (Γ.le_ind r ρ 0).trans ?_
      rw [← hrρ 0]
      exact ((Γ.G 0).le_opNorm _).trans (mul_le_mul (hG _) k3 (norm_nonneg _) hCG)
    rw [hC₉, div_mul_eq_mul_div, le_div_iff₀ Γ.ind_pos]
    nlinarith [abs_nonneg r, Γ.ind_pos]
  refine ⟨(r, ρ), fun s t hs => ?_⟩
  have e : w (s, t) - Γ.Z (r, ρ) (s, t) = Γ.G t (Γ.loc w s₀ L (s, t) - κ (t : S¹)) - (Γ.q (t + ρ) - Γ.q t - ρ • deriv Γ.q t) := by
    rw [hloc s t hs, map_sub, Γ.G_L, hrρ]
    simp only [Z, Prod.fst_zero, Prod.snd_zero, add_zero]; module
  rw [e]
  have f1 : ‖Γ.G t (Γ.loc w s₀ L (s, t) - κ (t : S¹))‖ ≤ θ / 2 * β := by
    have f2 : Real.exp (δ * |s - s₀|) ≤ Real.exp δ := Real.exp_le_exp.2 (mul_le_of_le_one_right (hμ0.trans hμ).le hs)
    calc _ ≤ CG * (Cg * (β * ϑ) * Real.exp δ) := ((Γ.G t).le_opNorm _).trans (mul_le_mul (hG _) ((hκb (s, t)).trans (by gcongr)) (norm_nonneg _) hCG)
      _ = CG * Cg * Real.exp δ * ϑ * β := by ring
      _ ≤ _ := by gcongr
  have f3 : ‖Γ.q (t + ρ) - Γ.q t - ρ • deriv Γ.q t‖ ≤ θ / 2 * β := by
    refine (hTq t ρ).trans ?_
    have : ρ ^ 2 ≤ (C₉ * β) ^ 2 := by rw [← sq_abs ρ]; exact pow_le_pow_left₀ (abs_nonneg _) hρ 2
    calc _ ≤ Cq * (C₉ * β) ^ 2 := by gcongr
      _ = Cq * C₉ ^ 2 * β * β := by ring
      _ ≤ _ := by gcongr
  exact (norm_sub_le _ _).trans ((add_le_add f1 f3).trans (le_of_eq (by ring)))

end SFT.OrbitLoop
