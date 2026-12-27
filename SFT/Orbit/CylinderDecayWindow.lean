import SFT.Orbit.CylinderDecayCore

/-!
# Holomorphic cylinders near a loop: decay from both ends of a finite cylinder

Hofer–Wysocki–Zehnder, *Finite energy cylinders of small area*, Ergodic Theory Dynam. Systems 22 (2002); Fish–Hofer, *Lectures on Polyfolds and Symplectic
Field Theory*, arXiv 1808.07147, §18.3.  The argument below is ours.

* `chain_le`: a function on `[0, U]` whose variation over intervals of length one is at most `A e^{μ u}`.
* **`OrbitLoop.exists_step`**: the improvement by the factor `1/2` at the centre of a long window.
* **`OrbitLoop.exists_windows`**: if a solution on `(s₁, s₂) × S¹` is `ε`-near some `Z_c` on every window of length two, with `c` depending on the window, then on the window
  at `x` it is near some `Z_c` up to `C ε (e^{-μ(x - s₁)} + e^{-μ(s₂ - x)})`.  The constants do not depend on `s₁, s₂`.
* **`OrbitLoop.exists_const`**: the same with one constant `c` for the whole cylinder.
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

/-! ## 1. Chains -/

/-- A function whose variation over intervals of length one grows at most exponentially. -/
theorem chain_le {X : Type*} [NormedAddCommGroup X] {f : ℝ → X} {U A μ : ℝ} (hμ : 0 < μ) (hA : 0 ≤ A)
    (h : ∀ u u', 0 ≤ u' → u' ≤ u → u ≤ U → u - u' ≤ 1 → ‖f u - f u'‖ ≤ A * Real.exp (μ * u)) {u : ℝ} (h0 : 0 ≤ u) (hu : u ≤ U) :
    ‖f u - f 0‖ ≤ A * (1 - Real.exp (-μ))⁻¹ * Real.exp (μ * u) := by
  have hlt : Real.exp (-μ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set D := (1 - Real.exp (-μ))⁻¹ with hD
  have hD1 : 1 ≤ D := (one_le_inv₀ (by linarith)).2 (by linarith [Real.exp_pos (-μ)])
  have hDe : 1 + D * Real.exp (-μ) = D := by
    have : D * (1 - Real.exp (-μ)) = 1 := inv_mul_cancel₀ (by linarith)
    linarith
  obtain ⟨n, hn⟩ := exists_nat_ge u
  induction n generalizing u with
  | zero =>
    have : u = 0 := le_antisymm (by simpa using hn) h0
    subst this; rw [sub_self, norm_zero]; positivity
  | succ n ih =>
    by_cases h1 : u ≤ 1
    · refine (h u 0 le_rfl h0 hu (by linarith)).trans ?_
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hA hD1) (Real.exp_pos _).le
    · have h2 := ih (u := u - 1) (by linarith) (by linarith) (by push_cast at hn; linarith)
      have h3 := h u (u - 1) (by linarith) (by linarith) hu (by linarith)
      have h4 : Real.exp (μ * (u - 1)) = Real.exp (-μ) * Real.exp (μ * u) := by rw [← Real.exp_add]; congr 1; ring
      rw [h4] at h2
      have h5 := norm_add_le (f u - f (u - 1)) (f (u - 1) - f 0)
      rw [sub_add_sub_cancel] at h5
      calc _ ≤ A * Real.exp (μ * u) + A * D * (Real.exp (-μ) * Real.exp (μ * u)) := h5.trans (add_le_add h3 h2)
        _ = A * (1 + D * Real.exp (-μ)) * Real.exp (μ * u) := by ring
        _ = _ := by rw [hDe]

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {J₀ : ComplexStr E} {S : C(S¹, E →L[ℝ] E)} (Γ : OrbitLoop E F J₀ S)

variable {Γ} in
/-- Two constants on overlapping windows. -/
theorem Win.compare {w : ℝ × ℝ → F} {x x' : ℝ} {c c' : ℝ × ℝ} {b b' : ℝ} (h : Γ.Win w x c b) (h' : Γ.Win w x' c' b') (hx : |x - x'| ≤ 1) (s t : ℝ) :
    ‖Γ.Z c (s, t) - Γ.Z c' (s, t)‖ ≤ b + b' := by
  rw [Γ.Z_sub c c' s x t]
  have h1 := h x t (by simp)
  have h2 := h' x t hx
  rw [norm_sub_rev] at h1
  have := norm_add_le (Γ.Z c (x, t) - w (x, t)) (w (x, t) - Γ.Z c' (x, t))
  rw [sub_add_sub_cancel] at this
  linarith

/-! ## 2. The constants can be moved to zero -/

/-- The solution `w(s, t - m) - a e`. -/
def mv (c : ℝ × ℝ) (w : ℝ × ℝ → F) (p : ℝ × ℝ) : F := w (p.1, p.2 - c.2) - c.1 • Γ.e

theorem mv_sub_Z (c c' : ℝ × ℝ) (w : ℝ × ℝ → F) (p : ℝ × ℝ) : Γ.mv c w p - Γ.Z c' p = w (p.1, p.2 - c.2) - Γ.Z (c' + c) (p.1, p.2 - c.2) := by
  simp only [mv, Z, Prod.fst_add, Prod.snd_add]
  rw [show p.2 - c.2 + (c'.2 + c.2) = p.2 + c'.2 by ring]; module

variable {Γ} in
theorem hasFDerivAt_mv {I : Set ℝ} (hI : IsOpen I) {w : ℝ × ℝ → F} (hw : Γ.IsSol I w) (c : ℝ × ℝ) {p : ℝ × ℝ} (hp : p.1 ∈ I) :
    HasFDerivAt (Γ.mv c w) (fderiv ℝ w (p.1, p.2 - c.2)) p := by
  have h1 := ((hw.smooth.contDiffAt ((hI.prod isOpen_univ).mem_nhds (show (p.1, p.2 - c.2) ∈ I ×ˢ (univ : Set ℝ) from ⟨hp, mem_univ _⟩))).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => (p.1, p.2 - c.2)) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p :=
    (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.sub_const c.2)).congr_fderiv (by ext <;> simp)
  exact (HasFDerivAt.comp (g := w) (f := fun p : ℝ × ℝ => (p.1, p.2 - c.2)) p h1 h2).sub_const _

variable {Γ} in
theorem IsSol.mv {I : Set ℝ} (hI : IsOpen I) {w : ℝ × ℝ → F} (hw : Γ.IsSol I w) (c : ℝ × ℝ) : Γ.IsSol I (Γ.mv c w) where
  smooth := (hw.smooth.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contDiffOn fun p hp => ⟨hp.1, mem_univ _⟩).sub contDiffOn_const
  per s t := by simp only [OrbitLoop.mv]; rw [show t + 1 - c.2 = t - c.2 + 1 by ring, hw.per]
  eq p hp := by
    have e : Γ.J (Γ.mv c w p) = Γ.J (w (p.1, p.2 - c.2)) := by rw [OrbitLoop.mv, sub_eq_add_neg _ (c.1 • Γ.e), ← neg_smul, Γ.inv]
    rw [(hasFDerivAt_mv hI hw c hp.1).fderiv, e]
    exact hw.eq _ ⟨hp.1, mem_univ _⟩

/-- **The improvement at the centre of a window.** -/
theorem exists_step (hS : IsSymm S) (hs : IsLoopSmooth S) {μ δ : ℝ} (hμ0 : 0 < μ) (hμ : μ < δ) (h0 : ∀ ν ∈ specSet (SFT.Fredholm.asymOp J₀ S), |ν| ≤ δ → ν = 0) (B : ℝ) :
    ∃ L : ℝ, 2 ≤ L ∧ ∃ ρ, 0 < ρ ∧ ∀ (w : ℝ × ℝ → F) (s₀ β : ℝ), 0 < β → β ≤ ρ → Γ.IsSol (ball s₀ (L + 2)) w →
      (∀ x ∈ ball s₀ (L + 2) ×ˢ (univ : Set ℝ), ‖fderiv ℝ w x‖ ≤ B) → (∀ x, |x - s₀| ≤ L + 1 → ∃ c, Γ.Win w x c (β * Real.exp (μ * |x - s₀|))) →
      ∃ c, Γ.Win w s₀ c (β / 2) := by
  have hlt : Real.exp (-μ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set D := 2 * (1 - Real.exp (-μ))⁻¹ + 1 with hD
  have hD0 : 0 < D := by have : 0 < (1 - Real.exp (-μ))⁻¹ := inv_pos.2 (by linarith)
                         positivity
  obtain ⟨L, hL, ρ, hρ, h⟩ := Γ.exists_core hS hs hμ0 hμ h0 B (θ := 1 / (2 * D)) (by positivity)
  refine ⟨L, hL, ρ / D, by positivity, fun w s₀ β hβ hβρ hw hB hwin => ?_⟩
  choose! c hc using hwin
  have key : ∀ s t, |s - s₀| ≤ L + 1 → ‖w (s, t) - Γ.Z (c s₀) (s, t)‖ ≤ D * β * Real.exp (μ * |s - s₀|) := fun s t hs' => by
    obtain ⟨σ, hσ, hσs⟩ : ∃ σ : ℝ, |σ| = 1 ∧ s = s₀ + σ * |s - s₀| := by
      rcases abs_cases (s - s₀) with ⟨e, -⟩ | ⟨e, -⟩
      · exact ⟨1, by simp, by rw [e]; ring⟩
      · exact ⟨-1, by simp, by rw [e]; ring⟩
    have ha : ∀ u, 0 ≤ u → |s₀ + σ * u - s₀| = u := fun u hu => by rw [add_sub_cancel_left, abs_mul, hσ, one_mul, abs_of_nonneg hu]
    have h1 := chain_le (f := fun u => Γ.Z (c (s₀ + σ * u)) (s, t)) (U := L + 1) (A := 2 * β) hμ0 (by positivity) (fun u u' h1 h2 h3 h4 => by
      have w1 := hc (s₀ + σ * u) (by rw [ha u (h1.trans h2)]; exact h3)
      have w2 := hc (s₀ + σ * u') (by rw [ha u' h1]; exact h2.trans h3)
      rw [ha u (h1.trans h2)] at w1
      rw [ha u' h1] at w2
      refine (w1.compare w2 (by
        rw [show s₀ + σ * u - (s₀ + σ * u') = σ * (u - u') by ring, abs_mul, hσ, one_mul, abs_of_nonneg (by linarith)]; exact h4) s t).trans ?_
      have : Real.exp (μ * u') ≤ Real.exp (μ * u) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h2 hμ0.le)
      nlinarith) (abs_nonneg (s - s₀)) hs'
    simp only [mul_zero, add_zero, ← hσs] at h1
    have h2 := hc s hs' s t (by simp)
    have h3 := norm_add_le (w (s, t) - Γ.Z (c s) (s, t)) (Γ.Z (c s) (s, t) - Γ.Z (c s₀) (s, t))
    rw [sub_add_sub_cancel] at h3
    refine h3.trans ((add_le_add h2 h1).trans (le_of_eq ?_))
    rw [hD]; ring
  have hball : IsOpen (ball s₀ (L + 2)) := isOpen_ball
  obtain ⟨c', hc'⟩ := h (Γ.mv (c s₀) w) s₀ (D * β) (by positivity) (by rwa [le_div_iff₀ hD0, mul_comm] at hβρ) (hw.mv hball _)
    (fun x hx => by rw [(hasFDerivAt_mv hball hw _ hx.1).fderiv]; exact hB _ ⟨hx.1, mem_univ _⟩)
    fun s t hs' => by rw [mv_sub_Z, zero_add]; exact key s _ hs'
  refine ⟨c' + c s₀, fun s t hs' => ?_⟩
  have h1 := hc' s (t + (c s₀).2) hs'
  rw [mv_sub_Z] at h1
  simp only [add_sub_cancel_right] at h1
  refine h1.trans (le_of_eq ?_)
  field_simp

/-! ## 3. Decay on a finite cylinder -/

/-- The weight `e^{-μ(x - s₁)} + e^{-μ(s₂ - x)}`. -/
def dw (μ s₁ s₂ x : ℝ) : ℝ := Real.exp (-(μ * (x - s₁))) + Real.exp (-(μ * (s₂ - x)))

theorem dw_pos (μ s₁ s₂ x : ℝ) : 0 < dw μ s₁ s₂ x := add_pos (Real.exp_pos _) (Real.exp_pos _)

theorem dw_le {μ : ℝ} (hμ : 0 ≤ μ) (s₁ s₂ x y : ℝ) : dw μ s₁ s₂ y ≤ Real.exp (μ * |y - x|) * dw μ s₁ s₂ x := by
  rw [dw, dw, mul_add, ← Real.exp_add, ← Real.exp_add]
  refine add_le_add (Real.exp_le_exp.2 ?_) (Real.exp_le_exp.2 ?_)
  · nlinarith [neg_abs_le (y - x)]
  · nlinarith [le_abs_self (y - x)]

/-- **Decay on the windows**, with constants independent of the length of the cylinder. -/
theorem exists_windows (hS : IsSymm S) (hs : IsLoopSmooth S) {μ δ : ℝ} (hμ0 : 0 < μ) (hμ : μ < δ) (h0 : ∀ ν ∈ specSet (SFT.Fredholm.asymOp J₀ S), |ν| ≤ δ → ν = 0) (B : ℝ) :
    ∃ ρ, 0 < ρ ∧ ∃ C, 0 < C ∧ ∀ (w : ℝ × ℝ → F) (s₁ s₂ ε : ℝ), 0 < ε → ε ≤ ρ → Γ.IsSol (Ioo s₁ s₂) w →
      (∀ x ∈ Ioo s₁ s₂ ×ˢ (univ : Set ℝ), ‖fderiv ℝ w x‖ ≤ B) → (∀ x ∈ Icc (s₁ + 2) (s₂ - 2), ∃ c, Γ.Win w x c ε) →
      ∀ x ∈ Icc (s₁ + 2) (s₂ - 2), ∃ c, Γ.Win w x c (C * ε * dw μ s₁ s₂ x) := by
  obtain ⟨L, hL, ρ, hρ, h⟩ := Γ.exists_step hS hs hμ0 hμ h0 B
  set C := Real.exp (μ * (L + 3)) with hC
  have hC0 : 0 < C := Real.exp_pos _
  refine ⟨ρ, hρ, C, hC0, fun w s₁ s₂ ε hε hερ hw hB hwin => ?_⟩
  set K₀ := ε * Real.exp (μ * |s₂ - s₁|) with hK₀
  have hK₀0 : 0 < K₀ := by positivity
  let K : ℕ → ℝ := fun n => max (K₀ / 2 ^ n) (C * ε)
  have hK : ∀ n, 0 < K n := fun n => lt_max_of_lt_right (by positivity)
  have hKs : ∀ n, K n / 2 ≤ K (n + 1) := fun n => by
    rcases max_cases (K₀ / 2 ^ n) (C * ε) with ⟨e, -⟩ | ⟨e, -⟩
    · refine le_trans (le_of_eq ?_) (le_max_left _ _)
      change max _ _ / 2 = _
      rw [e, pow_succ]; field_simp
    · refine le_trans ?_ (le_max_right _ _)
      change max _ _ / 2 ≤ _
      rw [e]; have : 0 < C * ε := by positivity
      linarith
  have key : ∀ n, ∀ x ∈ Icc (s₁ + 2) (s₂ - 2), ∃ c, Γ.Win w x c (min (K n * dw μ s₁ s₂ x) ε) := fun n => by
    induction n with
    | zero =>
      intro x hx
      obtain ⟨c, hc⟩ := hwin x hx
      refine ⟨c, hc.mono (le_min ?_ le_rfl)⟩
      have h1 : Real.exp (-(μ * |s₂ - s₁|)) ≤ dw μ s₁ s₂ x := by
        refine le_trans (Real.exp_le_exp.2 ?_) (le_add_of_nonneg_right (Real.exp_pos _).le)
        have : x - s₁ ≤ |s₂ - s₁| := (by linarith [hx.2] : x - s₁ ≤ s₂ - s₁).trans (le_abs_self _)
        nlinarith
      have h2 : K₀ ≤ K 0 := by change _ ≤ max _ _; rw [pow_zero, div_one]; exact le_max_left _ _
      calc ε = K₀ * Real.exp (-(μ * |s₂ - s₁|)) := by rw [hK₀, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ _ := mul_le_mul h2 h1 (Real.exp_pos _).le (hK 0).le
    | succ n ih =>
      intro x hx
      have hdx := dw_pos μ s₁ s₂ x
      by_cases hin : s₁ + (L + 3) ≤ x ∧ x ≤ s₂ - (L + 3)
      · have hβ : 0 < min (K n * dw μ s₁ s₂ x) ε := lt_min (mul_pos (hK n) hdx) hε
        have hsub : ball x (L + 2) ⊆ Ioo s₁ s₂ := fun y hy => by
          have := abs_lt.1 (by simpa [Real.dist_eq] using hy : |y - x| < L + 2)
          exact ⟨by linarith [hin.1], by linarith [hin.2]⟩
        obtain ⟨c, hc⟩ := h w x _ hβ ((min_le_right _ _).trans hερ) (hw.mono hsub) (fun y hy => hB y ⟨hsub hy.1, hy.2⟩) fun y hy => by
          have h3 := abs_le.1 hy
          obtain ⟨c, hc⟩ := ih y ⟨by linarith [hin.1], by linarith [hin.2]⟩
          refine ⟨c, hc.mono ?_⟩
          have h4 : 1 ≤ Real.exp (μ * |y - x|) := Real.one_le_exp (by positivity)
          rw [min_mul_of_nonneg _ _ (Real.exp_pos _).le]
          refine min_le_min ?_ (le_mul_of_one_le_right hε.le h4)
          calc _ ≤ K n * (Real.exp (μ * |y - x|) * dw μ s₁ s₂ x) := mul_le_mul_of_nonneg_left (dw_le hμ0.le _ _ _ _) (hK n).le
            _ = _ := by ring
        refine ⟨c, hc.mono (le_min ?_ ?_)⟩
        · calc _ ≤ K n * dw μ s₁ s₂ x / 2 := div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le
            _ = K n / 2 * dw μ s₁ s₂ x := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (hKs n) hdx.le
        · linarith [min_le_right (K n * dw μ s₁ s₂ x) ε]
      · obtain ⟨c, hc⟩ := hwin x hx
        refine ⟨c, hc.mono (le_min ?_ le_rfl)⟩
        have h1 : Real.exp (-(μ * (L + 3))) ≤ dw μ s₁ s₂ x := by
          rcases not_and_or.1 hin with h2 | h2
          · exact (Real.exp_le_exp.2 (by nlinarith [not_le.1 h2])).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
          · exact (Real.exp_le_exp.2 (by nlinarith [not_le.1 h2])).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
        calc ε = C * ε * Real.exp (-(μ * (L + 3))) := by
              rw [hC, mul_comm (Real.exp _) ε, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
          _ ≤ _ := mul_le_mul (le_max_right _ _) h1 (Real.exp_pos _).le (hK _).le
  intro x hx
  obtain ⟨n, hn⟩ : ∃ n : ℕ, K₀ / 2 ^ n ≤ C * ε := by
    have h1 : Tendsto (fun n : ℕ => K₀ / 2 ^ n) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul K₀
      rw [mul_zero] at this
      refine this.congr fun n => ?_
      rw [one_div, inv_pow]; rfl
    exact (h1.eventually_le_const (by positivity : (0 : ℝ) < C * ε)).exists
  obtain ⟨c, hc⟩ := key n x hx
  refine ⟨c, hc.mono ((min_le_left _ _).trans (le_of_eq ?_))⟩
  change max _ _ * _ = _
  rw [max_eq_right hn]

/-- **Decay with one constant** for the whole cylinder. -/
theorem exists_const (hS : IsSymm S) (hs : IsLoopSmooth S) {μ δ : ℝ} (hμ0 : 0 < μ) (hμ : μ < δ) (h0 : ∀ ν ∈ specSet (SFT.Fredholm.asymOp J₀ S), |ν| ≤ δ → ν = 0) (B : ℝ) :
    ∃ ρ, 0 < ρ ∧ ∃ C, 0 < C ∧ ∀ (w : ℝ × ℝ → F) (s₁ s₂ ε : ℝ), 0 < ε → ε ≤ ρ → Γ.IsSol (Ioo s₁ s₂) w →
      (∀ x ∈ Ioo s₁ s₂ ×ˢ (univ : Set ℝ), ‖fderiv ℝ w x‖ ≤ B) → (∀ x ∈ Icc (s₁ + 2) (s₂ - 2), ∃ c, Γ.Win w x c ε) →
      ∃ c, ∀ x ∈ Icc (s₁ + 2) (s₂ - 2), ∀ t, ‖w (x, t) - Γ.Z c (x, t)‖ ≤ C * ε * dw μ s₁ s₂ x := by
  obtain ⟨ρ, hρ, C, hC, h⟩ := Γ.exists_windows hS hs hμ0 hμ h0 B
  have hlt : Real.exp (-μ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set D := (1 - Real.exp (-μ))⁻¹ with hD
  have hD0 : 0 < D := inv_pos.2 (by linarith)
  refine ⟨ρ, hρ, C * (1 + 4 * D), by positivity, fun w s₁ s₂ ε hε hερ hw hB hwin => ?_⟩
  have h1 := h w s₁ s₂ ε hε hερ hw hB hwin
  choose! c hc using h1
  set m := (s₁ + s₂) / 2 with hm
  refine ⟨c m, fun x hx t => ?_⟩
  obtain ⟨σ, hσ, hσs⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ x = m + σ * |x - m| := by
    rcases abs_cases (x - m) with ⟨e, -⟩ | ⟨e, -⟩
    · exact ⟨1, Or.inl rfl, by rw [e]; ring⟩
    · exact ⟨-1, Or.inr rfl, by rw [e]; ring⟩
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  set H := (s₂ - s₁) / 2 with hH
  have hdw : ∀ u, 0 ≤ u → dw μ s₁ s₂ (m + σ * u) = Real.exp (-(μ * H)) * (Real.exp (μ * u) + Real.exp (-(μ * u))) := fun u _ => by
    rw [dw, mul_add, ← Real.exp_add, ← Real.exp_add, hm, hH]
    rcases hσ with rfl | rfl
    · rw [add_comm]; congr 2 <;> ring
    · congr 2 <;> ring
  have hin : ∀ u, 0 ≤ u → u ≤ H - 2 → m + σ * u ∈ Icc (s₁ + 2) (s₂ - 2) := fun u h2 h3 => by
    rw [hH] at h3
    rcases hσ with rfl | rfl <;> constructor <;> rw [hm] <;> linarith
  have hxH : |x - m| ≤ H - 2 := by
    rw [abs_le, hm, hH]; constructor <;> linarith [hx.1, hx.2]
  set A := 4 * (C * ε) * Real.exp (-(μ * H)) with hA
  have h2 := chain_le (f := fun u => Γ.Z (c (m + σ * u)) (x, t)) (U := H - 2) (A := A) hμ0 (by positivity) (fun u u' h3 h4 h5 h6 => by
    have w1 := hc _ (hin u (h3.trans h4) h5)
    have w2 := hc _ (hin u' h3 (h4.trans h5))
    refine (w1.compare w2 (by
      rw [show m + σ * u - (m + σ * u') = σ * (u - u') by ring, abs_mul, hσ1, one_mul, abs_of_nonneg (by linarith)]; exact h6) x t).trans ?_
    rw [hdw u (h3.trans h4), hdw u' h3, hA]
    have e1 : Real.exp (μ * u') ≤ Real.exp (μ * u) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h4 hμ0.le)
    have e2 : Real.exp (-(μ * u)) ≤ Real.exp (μ * u) := Real.exp_le_exp.2 (by nlinarith [h3.trans h4])
    have e3 : Real.exp (-(μ * u')) ≤ Real.exp (μ * u) := Real.exp_le_exp.2 (by nlinarith [h3.trans h4])
    have e4 : 0 < C * ε * Real.exp (-(μ * H)) := by positivity
    calc _ = C * ε * Real.exp (-(μ * H)) * (Real.exp (μ * u) + Real.exp (-(μ * u)) + (Real.exp (μ * u') + Real.exp (-(μ * u')))) := by ring
      _ ≤ C * ε * Real.exp (-(μ * H)) * (4 * Real.exp (μ * u)) := mul_le_mul_of_nonneg_left (by linarith) e4.le
      _ = _ := by ring) (abs_nonneg (x - m)) hxH
  simp only [mul_zero, add_zero, ← hσs] at h2
  have h3 := hc x hx x t (by simp)
  have h4 := norm_add_le (w (x, t) - Γ.Z (c x) (x, t)) (Γ.Z (c x) (x, t) - Γ.Z (c m) (x, t))
  rw [sub_add_sub_cancel] at h4
  have h5 : Real.exp (-(μ * H)) * Real.exp (μ * |x - m|) ≤ dw μ s₁ s₂ x := by
    have := hdw _ (abs_nonneg (x - m))
    rw [← hσs] at this
    rw [this]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_pos _).le) (Real.exp_pos _).le
  calc _ ≤ C * ε * dw μ s₁ s₂ x + A * D * Real.exp (μ * |x - m|) := h4.trans (add_le_add h3 h2)
    _ = C * ε * dw μ s₁ s₂ x + 4 * (C * ε) * D * (Real.exp (-(μ * H)) * Real.exp (μ * |x - m|)) := by rw [hA]; ring
    _ ≤ C * ε * dw μ s₁ s₂ x + 4 * (C * ε) * D * dw μ s₁ s₂ x := by gcongr
    _ = _ := by ring

end SFT.OrbitLoop
