import GWMemoir.General.GluedLinearPatching

/-!
# Maps which are twice differentiable in some directions

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §§4.4–4.5: the estimates of Propositions 4.23 (2)
and 4.25 on one level.

Let `ι : K → P` be a continuous linear map of Banach spaces, `Ω ⊆ P` open, `f₀ : Ω → F`, and suppose that the derivatives
`f₁(p, ζ) = d/dt f₀(p + t ι ζ)` and `f₂(p, ζ) = d/dt f₁(p + t ι ζ, ζ)` at `t = 0` exist for all `p ∈ Ω`, `ζ ∈ K` and are
continuous on `Ω × K`.  Nothing is known about the other directions of `P`.

* `hasDerivAt_of_separating`: a curve in a Banach space is differentiable if it is so for a separating family of
  operators and the derivatives are given by a continuous curve.
* `DirJet`: the data `f₀, f₁, f₂`; `DirJet.smul₁`, `DirJet.smul₂`: homogeneity.
* `DirJet.exists_bound`: `|f₁(p, ζ)| ≤ C |ζ|`, `|f₂(p, ζ)| ≤ C |ζ|²` near every point of `Ω`.
* `DirJet.expansion`: `|f₀(p + ι ζ) - f₀(p) - f₁(p, ζ)| ≤ C |ζ|²`.
* `DirJet.add₁`: `f₁(p, ·)` is additive; **`DirJet.op`**: the operator `ζ ↦ f₁(p, ζ)`.
* **`DirJet.stronglyContAt_op`**, `DirJet.bddNear_op`: the operators are strongly continuous and locally bounded in `p`.
* **`DirJet.exists_lipschitz`**: `|f₁(p + ι η, ζ) - f₁(p, ζ)| ≤ C |η| |ζ|` near every point.
* **`DirJet.contDiffOn_line`**: `η ↦ f₀(a + ι η)` is of class `C¹` with derivative `f₁(a + ι η, ·)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric MeasureTheory

noncomputable section

namespace GWMemoir.General

/-! ## 1. Differentiability by separating operators -/

/-- **A curve is differentiable if it is so for a separating family of operators**, with derivatives given by a
continuous curve. -/
theorem hasDerivAt_of_separating {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {S : Set (F →L[ℝ] G)}
    (hS : ∀ x, (∀ ℓ ∈ S, ℓ x = 0) → x = 0) {g c : ℝ → F} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn c (Ioo (-r) r))
    (hd : ∀ ℓ ∈ S, ∀ t ∈ Ioo (-r) r, HasDerivAt (fun t => ℓ (g t)) (ℓ (c t)) t) :
    HasDerivAt g (c 0) 0 := by
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  have hG : ∀ t ∈ Ioo (-r) r, HasDerivAt (fun t => g 0 + ∫ s in (0 : ℝ)..t, c s) (c t) t := fun t ht => by
    refine (intervalIntegral.integral_hasDerivAt_right (ContinuousOn.intervalIntegrable (hc.mono ?_))
      (hc.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hc.continuousAt (isOpen_Ioo.mem_nhds ht))).const_add (g 0)
    exact (convex_Ioo (-r) r).ordConnected.uIcc_subset h0 ht
  have key : ∀ t ∈ Ioo (-r) r, g t = g 0 + ∫ s in (0 : ℝ)..t, c s := fun t ht => by
    rw [← sub_eq_zero]
    refine hS _ fun ℓ hℓ => ?_
    have h1 : ∀ s ∈ Ioo (-r) r, HasDerivAt
        (fun t => ℓ (g t) - ℓ (g 0 + ∫ s in (0 : ℝ)..t, c s)) 0 s := fun s hs => by
      have := (hd ℓ hℓ s hs).sub (ℓ.hasFDerivAt.comp_hasDerivAt s (hG s hs))
      rw [sub_self] at this
      exact this
    have h2 := (convex_Ioo (-r) r).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun s hs => (h1 s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [fderivWithin_of_isOpen isOpen_Ioo hs]
        ext
        simpa using (h1 s hs).deriv) ht h0
    rw [map_sub, h2]
    simp
  exact (hG 0 h0).congr_of_eventuallyEq (by
    filter_upwards [isOpen_Ioo.mem_nhds h0] with t ht using key t ht)

/-! ## 2. The data -/

variable {P K F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **`f₁` and `f₂` are the first and the second derivative of `f₀` in the directions `ι ζ`**, and they are continuous. -/
structure DirJet (Ω : Set P) (ι : K →L[ℝ] P) (f₀ : P → F) (f₁ f₂ : P → K → F) : Prop where
  isOpen : IsOpen Ω
  cont₁ : ContinuousOn (fun q : P × K => f₁ q.1 q.2) (Ω ×ˢ univ)
  cont₂ : ContinuousOn (fun q : P × K => f₂ q.1 q.2) (Ω ×ˢ univ)
  der₁ : ∀ p ∈ Ω, ∀ ζ, HasDerivAt (fun t : ℝ => f₀ (p + t • ι ζ)) (f₁ p ζ) 0
  der₂ : ∀ p ∈ Ω, ∀ ζ, HasDerivAt (fun t : ℝ => f₁ (p + t • ι ζ) ζ) (f₂ p ζ) 0

namespace DirJet

variable {Ω : Set P} {ι : K →L[ℝ] P} {f₀ : P → F} {f₁ f₂ : P → K → F}

private lemma deriv_smul {g : ℝ → F} {g' : F} (hg : HasDerivAt g g' 0) (c : ℝ) :
    HasDerivAt (fun t => g (t * c)) (c • g') 0 := by
  have h1 : HasDerivAt (fun t : ℝ => t * c) c 0 := by simpa using (hasDerivAt_id (0 : ℝ)).mul_const c
  exact HasDerivAt.scomp (h := fun t : ℝ => t * c) 0 (by simpa using hg) h1

lemma smul₁ (H : DirJet Ω ι f₀ f₁ f₂) {p : P} (hp : p ∈ Ω) (c : ℝ) (ζ : K) :
    f₁ p (c • ζ) = c • f₁ p ζ := by
  refine (H.der₁ p hp (c • ζ)).unique ?_
  simpa only [map_smul, smul_smul] using deriv_smul (H.der₁ p hp ζ) c

lemma eventually_mem (H : DirJet Ω ι f₀ f₁ f₂) {p : P} (hp : p ∈ Ω) (v : P) :
    ∀ᶠ t : ℝ in 𝓝 0, p + t • v ∈ Ω := by
  have hc : Continuous fun t : ℝ => p + t • v := by fun_prop
  exact hc.continuousAt.preimage_mem_nhds (H.isOpen.mem_nhds (by simpa using hp))

lemma smul₂ (H : DirJet Ω ι f₀ f₁ f₂) {p : P} (hp : p ∈ Ω) (c : ℝ) (ζ : K) :
    f₂ p (c • ζ) = c ^ 2 • f₂ p ζ := by
  refine (H.der₂ p hp (c • ζ)).unique ?_
  have h1 := (deriv_smul (H.der₂ p hp ζ) c).const_smul c
  rw [smul_smul, ← pow_two] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [H.eventually_mem hp (ι (c • ζ))] with t ht
  rw [H.smul₁ ht]
  simp only [Pi.smul_apply, map_smul, smul_smul]

/-- The derivative along a line at a later time. -/
lemma der₁_at (H : DirJet Ω ι f₀ f₁ f₂) {p : P} {ζ : K} {s : ℝ} (hp : p + s • ι ζ ∈ Ω) :
    HasDerivAt (fun t : ℝ => f₀ (p + t • ι ζ)) (f₁ (p + s • ι ζ) ζ) s := by
  have h1 : HasDerivAt (fun t : ℝ => t - s) 1 s := (hasDerivAt_id s).sub_const s
  have h2 := HasDerivAt.scomp (h := fun t : ℝ => t - s) s (by rw [sub_self]; exact H.der₁ _ hp ζ) h1
  rw [one_smul] at h2
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp only [comp_apply, add_assoc, ← add_smul]
  congr 3; ring

lemma der₂_at (H : DirJet Ω ι f₀ f₁ f₂) {p : P} {ζ : K} {s : ℝ} (hp : p + s • ι ζ ∈ Ω) :
    HasDerivAt (fun t : ℝ => f₁ (p + t • ι ζ) ζ) (f₂ (p + s • ι ζ) ζ) s := by
  have h1 : HasDerivAt (fun t : ℝ => t - s) 1 s := (hasDerivAt_id s).sub_const s
  have h2 := HasDerivAt.scomp (h := fun t : ℝ => t - s) s (by rw [sub_self]; exact H.der₂ _ hp ζ) h1
  rw [one_smul] at h2
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp only [comp_apply, add_assoc, ← add_smul]
  congr 3; ring

/-! ## 3. Bounds -/

private lemma bound_of_homogeneous {g : K → F} {k : ℕ} (hk : k ≠ 0) (hg : ∀ (c : ℝ) ζ, g (c • ζ) = c ^ k • g ζ)
    {s : ℝ} (hs : 0 < s) (hb : ∀ ζ, ‖ζ‖ < s → ‖g ζ‖ ≤ 1) (ζ : K) : ‖g ζ‖ ≤ (2 / s) ^ k * ‖ζ‖ ^ k := by
  rcases eq_or_ne ζ 0 with rfl | hζ
  · have := hg 0 (0 : K)
    rw [smul_zero, zero_pow hk, zero_smul] at this
    rw [this, norm_zero]; positivity
  have hn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
  have h1 := hb ((s / 2 / ‖ζ‖) • ζ) (by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hn.ne']; linarith)
  rw [hg, norm_smul, Real.norm_of_nonneg (by positivity)] at h1
  have h2 : (2 / s) ^ k * ‖ζ‖ ^ k * (s / 2 / ‖ζ‖) ^ k = 1 := by
    rw [← mul_pow, ← mul_pow]
    have : 2 / s * ‖ζ‖ * (s / 2 / ‖ζ‖) = 1 := by field_simp
    rw [this, one_pow]
  calc ‖g ζ‖ = (2 / s) ^ k * ‖ζ‖ ^ k * ((s / 2 / ‖ζ‖) ^ k * ‖g ζ‖) := by rw [← mul_assoc, h2, one_mul]
    _ ≤ (2 / s) ^ k * ‖ζ‖ ^ k * 1 := by gcongr
    _ = _ := mul_one _

/-- **Local bounds for the first and the second derivative.** -/
theorem exists_bound (H : DirJet Ω ι f₀ f₁ f₂) {p₀ : P} (hp : p₀ ∈ Ω) :
    ∃ C > 0, ∃ r > 0, ball p₀ r ⊆ Ω ∧ ∀ p ∈ ball p₀ r, ∀ ζ, ‖f₁ p ζ‖ ≤ C * ‖ζ‖ ∧ ‖f₂ p ζ‖ ≤ C * ‖ζ‖ ^ 2 := by
  have hz : (p₀, (0 : K)) ∈ Ω ×ˢ (univ : Set K) := ⟨hp, mem_univ _⟩
  have hn : Ω ×ˢ (univ : Set K) ∈ 𝓝 (p₀, (0 : K)) := (H.isOpen.prod isOpen_univ).mem_nhds hz
  have h1 : ∀ᶠ q : P × K in 𝓝 (p₀, 0), ‖f₁ q.1 q.2‖ < 1 :=
    (H.cont₁.continuousAt hn).norm.eventually_lt_const (by
      have := H.smul₁ hp 0 0; rw [smul_zero, zero_smul] at this
      simp only [this, norm_zero]; exact one_pos)
  have h2 : ∀ᶠ q : P × K in 𝓝 (p₀, 0), ‖f₂ q.1 q.2‖ < 1 :=
    (H.cont₂.continuousAt hn).norm.eventually_lt_const (by
      have := H.smul₂ hp 0 0; rw [smul_zero, zero_pow two_ne_zero, zero_smul] at this
      simp only [this, norm_zero]; exact one_pos)
  obtain ⟨s, hs, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((h1.and h2).and hn)
  have hin : ∀ p ∈ ball p₀ s, ∀ ζ : K, ‖ζ‖ < s → (p, ζ) ∈ ball (p₀, (0 : K)) s := fun p hp ζ hζ => by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨hp, by simpa using hζ⟩
  have hΩ : ball p₀ s ⊆ Ω := fun p hp => (hball _ (hin p hp 0 (by simpa using hs))).2.1
  refine ⟨2 / s + (2 / s) ^ 2, by positivity, s, hs, hΩ, fun p hp ζ => ⟨?_, ?_⟩⟩
  · have := bound_of_homogeneous (g := f₁ p) one_ne_zero (fun c ζ => by rw [pow_one]; exact H.smul₁ (hΩ hp) c ζ) hs
      (fun ζ hζ => (hball _ (hin p hp ζ hζ)).1.1.le) ζ
    rw [pow_one, pow_one] at this
    refine this.trans ?_
    gcongr
    have : 0 ≤ (2 / s) ^ 2 := by positivity
    linarith
  · refine (bound_of_homogeneous (g := f₂ p) two_ne_zero (fun c ζ => H.smul₂ (hΩ hp) c ζ) hs
      (fun ζ hζ => (hball _ (hin p hp ζ hζ)).1.2.le) ζ).trans ?_
    gcongr
    have : 0 ≤ 2 / s := by positivity
    linarith

/-- **The expansion of first order.** -/
theorem expansion (H : DirJet Ω ι f₀ f₁ f₂) {B : Set P} (hB : Convex ℝ B) (hBΩ : B ⊆ Ω) {C : ℝ}
    (hC : ∀ p ∈ B, ∀ ζ, ‖f₂ p ζ‖ ≤ C * ‖ζ‖ ^ 2) {p : P} {ζ : K} (hp : p ∈ B) (hq : p + ι ζ ∈ B) :
    ‖f₀ (p + ι ζ) - f₀ p - f₁ p ζ‖ ≤ C * ‖ζ‖ ^ 2 := by
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, p + s • ι ζ ∈ B := fun s hs => by
    have := hB hp hq (sub_nonneg.2 hs.2) hs.1 (by ring)
    convert this using 1
    module
  have hC0 : 0 ≤ C * ‖ζ‖ ^ 2 := (norm_nonneg _).trans (hC p hp ζ)
  have h1 : ∀ s ∈ Icc (0 : ℝ) 1, ‖f₁ (p + s • ι ζ) ζ - f₁ p ζ‖ ≤ C * ‖ζ‖ ^ 2 := fun s hs => by
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t : ℝ => f₁ (p + t • ι ζ) ζ)
      (fun t ht => (H.der₂_at (hBΩ (hmem t ht))).hasDerivWithinAt)
      (fun t ht => hC _ (hmem t (Ico_subset_Icc_self ht)) ζ) s hs
    simp only [zero_smul, add_zero, sub_zero] at this
    exact this.trans (mul_le_of_le_one_right hC0 hs.2)
  have h2 := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun t : ℝ => f₀ (p + t • ι ζ) - t • f₁ p ζ) (f' := fun t => f₁ (p + t • ι ζ) ζ - f₁ p ζ)
    (fun t ht => by
      have h3 : HasDerivAt (fun t : ℝ => t • f₁ p ζ) (f₁ p ζ) t := by
        simpa using (hasDerivAt_id t).smul_const (f₁ p ζ)
      exact ((H.der₁_at (hBΩ (hmem t ht))).sub h3).hasDerivWithinAt)
    (fun t ht => h1 t (Ico_subset_Icc_self ht))
  simp only [one_smul, zero_smul, add_zero, sub_zero] at h2
  rwa [sub_right_comm]

/-- **Three expansions**: the value at a second point and the additivity, up to quadratic terms. -/
private lemma three (H : DirJet Ω ι f₀ f₁ f₂) {B : Set P} (hB : Convex ℝ B) (hBΩ : B ⊆ Ω) {C : ℝ}
    (hC : ∀ p ∈ B, ∀ ζ, ‖f₂ p ζ‖ ≤ C * ‖ζ‖ ^ 2) {p : P} {η ζ : K} (hp : p ∈ B) (hq : p + ι η ∈ B)
    (hr : p + ι (η + ζ) ∈ B) :
    ‖f₁ p (η + ζ) - f₁ p η - f₁ (p + ι η) ζ‖ ≤ C * (‖η + ζ‖ ^ 2 + ‖η‖ ^ 2 + ‖ζ‖ ^ 2) := by
  have h1 := H.expansion hB hBΩ hC hp hr
  have h2 := H.expansion hB hBΩ hC hp hq
  have h3 := H.expansion hB hBΩ hC (p := p + ι η) (ζ := ζ) hq (by rwa [add_assoc, ← map_add])
  rw [add_assoc p, ← map_add] at h3
  have e : f₁ p (η + ζ) - f₁ p η - f₁ (p + ι η) ζ =
      (f₀ (p + ι η) - f₀ p - f₁ p η) + (f₀ (p + ι (η + ζ)) - f₀ (p + ι η) - f₁ (p + ι η) ζ) -
        (f₀ (p + ι (η + ζ)) - f₀ p - f₁ p (η + ζ)) := by abel
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have := norm_add_le (f₀ (p + ι η) - f₀ p - f₁ p η) (f₀ (p + ι (η + ζ)) - f₀ (p + ι η) - f₁ (p + ι η) ζ)
  linarith

/-- **The first derivative is additive in the direction.** -/
theorem add₁ (H : DirJet Ω ι f₀ f₁ f₂) {p : P} (hp : p ∈ Ω) (η ζ : K) :
    f₁ p (η + ζ) = f₁ p η + f₁ p ζ := by
  obtain ⟨C, hC0, r, hr, hΩ, hC⟩ := H.exists_bound hp
  set M := C * (‖η + ζ‖ ^ 2 + ‖η‖ ^ 2 + ‖ζ‖ ^ 2) with hM
  have hpB : p ∈ ball p r := mem_ball_self hr
  have hev : ∀ v : P, ∀ᶠ s : ℝ in 𝓝[>] 0, p + s • v ∈ ball p r := fun v => by
    have hc : Continuous fun t : ℝ => p + t • v := by fun_prop
    have h1 : ∀ᶠ s : ℝ in 𝓝 0, p + s • v ∈ ball p r :=
      hc.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by rwa [zero_smul, add_zero]))
    exact h1.filter_mono nhdsWithin_le_nhds
  have h1 : ∀ᶠ s : ℝ in 𝓝[>] 0, ‖f₁ p (η + ζ) - f₁ p η - f₁ (p + s • ι η) ζ‖ ≤ s * M := by
    filter_upwards [hev (ι η), hev (ι (η + ζ)), self_mem_nhdsWithin] with s h1 h2 hs
    have hs : 0 < s := hs
    have h3 := H.three (convex_ball p r) hΩ (fun q hq ζ => (hC q hq ζ).2) (η := s • η) (ζ := s • ζ) hpB
      (by rwa [map_smul]) (by rwa [← smul_add, map_smul])
    rw [← smul_add, map_smul, H.smul₁ hp, H.smul₁ hp, H.smul₁ (hΩ h1), ← smul_sub, ← smul_sub, norm_smul,
      norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hs.le] at h3
    have h4 : s * ‖f₁ p (η + ζ) - f₁ p η - f₁ (p + s • ι η) ζ‖ ≤ s * (s * M) := h3.trans (le_of_eq (by
      rw [hM]; ring))
    exact le_of_mul_le_mul_left h4 hs
  have h2 : Tendsto (fun s : ℝ => ‖f₁ p (η + ζ) - f₁ p η - f₁ (p + s • ι η) ζ‖) (𝓝[>] 0)
      (𝓝 ‖f₁ p (η + ζ) - f₁ p η - f₁ p ζ‖) := by
    have := (H.der₂ p hp ζ).continuousAt
    have hc : Tendsto (fun s : ℝ => ((p + s • ι η, ζ) : P × K)) (𝓝 0) (𝓝 (p, ζ)) := by
      have : Continuous fun s : ℝ => ((p + s • ι η, ζ) : P × K) := by fun_prop
      simpa using this.tendsto 0
    have h3 := (H.cont₁.continuousAt ((H.isOpen.prod isOpen_univ).mem_nhds
      (⟨hp, mem_univ _⟩ : (p, ζ) ∈ Ω ×ˢ (univ : Set K)))).tendsto.comp hc
    exact ((h3.const_sub _).norm).mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun s : ℝ => s * M) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun s : ℝ => s * M := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h4 := norm_le_zero_iff.1 (le_of_tendsto_of_tendsto h2 h3 h1)
  rw [sub_sub, sub_eq_zero] at h4
  exact h4

/-! ## 4. The operators -/

open scoped Classical in
/-- **The operator `ζ ↦ f₁(p, ζ)`** for `p ∈ Ω`, and `0` for the other points. -/
def op (H : DirJet Ω ι f₀ f₁ f₂) (p : P) : K →L[ℝ] F :=
  if hp : p ∈ Ω then
    LinearMap.mkContinuousOfExistsBound
      { toFun := f₁ p, map_add' := H.add₁ hp, map_smul' := H.smul₁ hp }
      (by
        obtain ⟨C, _, r, hr, _, hC⟩ := H.exists_bound hp
        exact ⟨C, fun ζ => (hC p (mem_ball_self hr) ζ).1⟩)
  else 0

lemma op_apply (H : DirJet Ω ι f₀ f₁ f₂) {p : P} (hp : p ∈ Ω) (ζ : K) : H.op p ζ = f₁ p ζ := by
  rw [op, dif_pos hp]; rfl

/-- **The operators are strongly continuous in the parameter.** -/
theorem stronglyContAt_op (H : DirJet Ω ι f₀ f₁ f₂) {p : P} (hp : p ∈ Ω) : StronglyContAt H.op p := by
  intro ζ
  have hn : Ω ×ˢ (univ : Set K) ∈ 𝓝 (p, ζ) :=
    (H.isOpen.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩
  rw [H.op_apply hp]
  refine (H.cont₁.continuousAt hn).tendsto.congr' ?_
  filter_upwards [hn] with q hq using (H.op_apply hq.1 q.2).symm

/-- **The operators are bounded near every point.** -/
theorem bddNear_op (H : DirJet Ω ι f₀ f₁ f₂) {p : P} (hp : p ∈ Ω) : BddNear H.op p := by
  obtain ⟨C, -, hC⟩ := (H.stronglyContAt_op hp).exists_bound
  exact ⟨C, hC⟩

/-- **The operators are Lipschitz in the directions `ι η`**, near every point. -/
theorem exists_lipschitz (H : DirJet Ω ι f₀ f₁ f₂) {p₀ : P} (hp : p₀ ∈ Ω) :
    ∃ C > 0, ∃ r > 0, ball p₀ r ⊆ Ω ∧ ∀ p ∈ ball p₀ r, ∀ η : K, ‖η‖ < r →
      p + ι η ∈ Ω ∧ ‖H.op (p + ι η) - H.op p‖ ≤ C * ‖η‖ := by
  obtain ⟨C, hC0, r, hr, hΩ, hC⟩ := H.exists_bound hp
  set N := 1 + 2 * ‖ι‖ with hN
  have hN1 : 1 ≤ N := by rw [hN]; linarith [norm_nonneg ι]
  have hN0 : 0 < N := by linarith
  have hs : 0 < r / (2 * N) := by positivity
  have hs2 : r / (2 * N) ≤ r / 2 := by
    exact div_le_div_of_nonneg_left hr.le two_pos (by linarith)
  refine ⟨6 * C, by positivity, r / (2 * N), hs, (ball_subset_ball (by linarith)).trans hΩ, fun p hp η hη => ?_⟩
  have hin : ∀ v : K, ‖v‖ ≤ 2 * ‖η‖ → p + ι v ∈ ball p₀ r := fun v hv => by
    have h1 : ‖ι v‖ ≤ ‖ι‖ * (2 * ‖η‖) := (ι.le_opNorm v).trans (by gcongr)
    have h2 : 2 * ‖ι‖ * ‖η‖ ≤ N * (r / (2 * N)) := by
      have : 2 * ‖ι‖ ≤ N := by rw [hN]; linarith
      gcongr
    have h3 : N * (r / (2 * N)) = r / 2 := by field_simp
    rw [mem_ball, dist_eq_norm] at hp ⊢
    calc ‖p + ι v - p₀‖ = ‖(p - p₀) + ι v‖ := by congr 1; abel
      _ ≤ ‖p - p₀‖ + ‖ι v‖ := norm_add_le _ _
      _ < r := by nlinarith
  have hpB : p ∈ ball p₀ r := by simpa using hin 0 (by rw [norm_zero]; positivity)
  have hqB : p + ι η ∈ ball p₀ r := hin η (by linarith [norm_nonneg η])
  refine ⟨hΩ hqB, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ζ => ?_⟩
  rw [ContinuousLinearMap.sub_apply, H.op_apply (hΩ hqB), H.op_apply (hΩ hpB)]
  rcases eq_or_ne ζ 0 with rfl | hζ
  · have h0 : ∀ q ∈ Ω, f₁ q 0 = 0 := fun q hq => by simpa using H.smul₁ hq 0 0
    rw [h0 _ (hΩ hqB), h0 _ (hΩ hpB), sub_zero, norm_zero, norm_zero, mul_zero]
  rcases eq_or_ne η 0 with rfl | hη0
  · rw [map_zero, add_zero, sub_self, norm_zero, norm_zero, mul_zero, zero_mul]
  have hzn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
  have hen : 0 < ‖η‖ := norm_pos_iff.2 hη0
  set c := ‖η‖ / ‖ζ‖ with hc
  have hc0 : 0 < c := by positivity
  have hcn : ‖c • ζ‖ = ‖η‖ := by
    rw [norm_smul, Real.norm_of_nonneg hc0.le, hc, div_mul_cancel₀ _ hzn.ne']
  have hsum : ‖η + c • ζ‖ ≤ 2 * ‖η‖ := (norm_add_le _ _).trans (by rw [hcn]; linarith)
  have h1 := H.three (convex_ball p₀ r) hΩ (fun q hq ζ => (hC q hq ζ).2) (η := η) (ζ := c • ζ) hpB hqB
    (hin _ hsum)
  rw [H.add₁ (hΩ hpB), add_sub_cancel_left, H.smul₁ (hΩ hpB), H.smul₁ (hΩ hqB), ← smul_sub, norm_smul,
    Real.norm_of_nonneg hc0.le, hcn, norm_sub_rev] at h1
  have h2 : c * ‖f₁ (p + ι η) ζ - f₁ p ζ‖ ≤ c * (6 * C * ‖η‖ * ‖ζ‖) := by
    refine h1.trans ?_
    have e : c * (6 * C * ‖η‖ * ‖ζ‖) = C * (6 * ‖η‖ ^ 2) := by rw [hc]; field_simp
    rw [e]
    have h3 : ‖η + c • ζ‖ ^ 2 ≤ (2 * ‖η‖) ^ 2 := by gcongr
    gcongr
    nlinarith
  exact le_of_mul_le_mul_left h2 hc0

/-- **`η ↦ f₀(a + ι η)` is differentiable with derivative `f₁(a + ι η, ·)`.** -/
theorem hasFDerivAt_line (H : DirJet Ω ι f₀ f₁ f₂) {a : P} {η : K} (hη : a + ι η ∈ Ω) :
    HasFDerivAt (fun η : K => f₀ (a + ι η)) (H.op (a + ι η)) η := by
  obtain ⟨C, hC0, r, hr, hΩ, hC⟩ := H.exists_bound hη
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have h1 : (fun ζ : K => f₀ (a + ι (η + ζ)) - f₀ (a + ι η) - H.op (a + ι η) ζ) =O[𝓝 0]
      fun ζ => ‖ζ‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound C ?_
    have hc : Continuous fun ζ : K => a + ι η + ι ζ := by fun_prop
    have hev : ∀ᶠ ζ : K in 𝓝 0, a + ι η + ι ζ ∈ ball (a + ι η) r :=
      hc.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by
        rw [map_zero, add_zero]; exact mem_ball_self hr))
    filter_upwards [hev] with ζ hζ
    rw [H.op_apply hη, map_add, ← add_assoc, Real.norm_of_nonneg (by positivity)]
    exact H.expansion (convex_ball _ r) hΩ (fun q hq ζ => (hC q hq ζ).2) (mem_ball_self hr) hζ
  exact h1.trans_isLittleO (Asymptotics.isLittleO_norm_pow_id one_lt_two)

/-- **`η ↦ f₀(a + ι η)` is of class `C¹`** on the open set on which it is defined. -/
theorem contDiffOn_line (H : DirJet Ω ι f₀ f₁ f₂) (a : P) :
    ContDiffOn ℝ 1 (fun η : K => f₀ (a + ι η)) {η | a + ι η ∈ Ω} := by
  have ho : IsOpen {η : K | a + ι η ∈ Ω} := H.isOpen.preimage (by fun_prop)
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add 1).symm, contDiffOn_succ_iff_fderiv_of_isOpen ho]
  refine ⟨fun η hη => (H.hasFDerivAt_line hη).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  refine ContinuousOn.congr (f := fun η : K => H.op (a + ι η)) (fun η hη => ?_)
    fun η hη => (H.hasFDerivAt_line hη).fderiv
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨C, hC0, r, hr, hΩ, hC⟩ := H.exists_lipschitz hη
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun ζ : K => C * ‖ζ - η‖) (𝓝 η) (𝓝 0) := by
    have : Continuous fun ζ : K => C * ‖ζ - η‖ := by fun_prop
    simpa using this.tendsto η
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [ball_mem_nhds η hr] with ζ hζ
  have h1 := (hC _ (mem_ball_self hr) (ζ - η) (by rwa [mem_ball, dist_eq_norm] at hζ)).2
  rwa [add_assoc, ← map_add, add_sub_cancel] at h1

end DirJet

end GWMemoir.General
