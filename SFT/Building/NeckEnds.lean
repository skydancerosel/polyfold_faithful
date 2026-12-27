import SFT.Building.NeckLimits
import SFT.Building.NeckAction
import SFT.Building.PubBuilding

/-!
# The two ends of a neck

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 5.6 and 10.2.

* `EndLimit.exists_ds_lim`: at an end with orbit `P` the derivative `∂_s a` converges uniformly to `± T`.
* `exists_ds_bound_far`: a bound for `∂_s a` on one circle and for the area bounds `∂_s a` far out.
* `CylLim.exists_decay_end`: half-cylinders which converge locally to a half-cylinder with orbit `P`, and which stay near `P`, converge to a trivial cylinder over `P` with one rate.
* `CylLim.exists_decay_neck`: the same for long cylinders, with the rate from both ends.
* `orbit_eq_of_decay`: the periodic orbit at a puncture is determined by the decay.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General SFT.Orbit SFT.Filler

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

theorem tendsto_exp_neg {μ : ℝ} (hμ : 0 < μ) (M : ℝ) : Tendsto (fun s : ℝ => M * Real.exp (-(μ * s))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ => Real.exp (-(μ * s))) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hμ))
  simpa using h1.const_mul M

theorem continuous_ds_circle {I : Set ℝ} (hI : IsOpen I) {a : ℝ × ℝ → ℝ} {u : ℝ × ℝ → Q} (hu : IsJCyl J I a u) {s : ℝ} (hs : s ∈ I) : Continuous fun t : ℝ => fderiv ℝ a (s, t) (1, 0) := by
  have h1 : ContinuousOn (fderiv ℝ a) (I ×ˢ univ) := hu.smooth_a.continuousOn_fderiv_of_isOpen (hI.prod isOpen_univ) (by simp)
  have h2 : Continuous fun t : ℝ => fderiv ℝ a (s, t) := h1.comp_continuous (by fun_prop) fun t => ⟨hs, mem_univ _⟩
  exact h2.clm_apply continuous_const

section Ends

variable {P : PeriodicOrbit E Q} {γ : EmbeddedLoop E Q} {a : ℝ × ℝ → ℝ} {u : ℝ × ℝ → Q} {b : Bool} {N : ℕ} {Φ : Q → RN N}

/-- **The derivative `∂_s a` at an end with a rate.** -/
theorem exists_ds_of_decay {S M μ c m : ℝ} (hμ : 0 < μ) (h : DecaysOn S M μ False 0 fun p => ((a p, Φ (u p)) : Tgt N) - stdEnd (loopR (Φ ∘ γ.1)) (sgn b * P.T) (sgnK b P.k) c m p) {ε : ℝ} (hε : 0 < ε) :
    ∃ S' : ℝ, ∀ s, S' ≤ s → ∀ t, |fderiv ℝ a (s, t) (1, 0) - sgn b * P.T| ≤ ε := by
  obtain ⟨S₁, h1⟩ := eventually_atTop.1 (((tendsto_exp_neg hμ M).eventually (gt_mem_nhds hε)).and (eventually_gt_atTop S))
  refine ⟨S₁, fun s hs t => ?_⟩
  obtain ⟨h2, h3⟩ := h1 s hs
  set f : ℝ × ℝ → Tgt N := fun p => ((a p, Φ (u p)) : Tgt N) - stdEnd (loopR (Φ ∘ γ.1)) (sgn b * P.T) (sgnK b P.k) c m p with hf
  have h4 : ContDiffAt ℝ ∞ f (s, t) := h.smooth.contDiffAt ((isOpen_decay S False 0).mem_nhds ⟨h3, False.elim⟩)
  have h5 := (h4.differentiableAt (by simp)).hasFDerivAt
  have h6 : HasFDerivAt a ((ContinuousLinearMap.fst ℝ ℝ (RN N)).comp (fderiv ℝ f (s, t)) + (sgn b * P.T) • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, t) := by
    have h7 := ((ContinuousLinearMap.fst ℝ ℝ (RN N)).hasFDerivAt.comp (s, t) h5).add ((((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (s, t))).const_smul (sgn b * P.T)).add_const c)
    refine h7.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
    show a p = (a p - (sgn b * P.T * p.1 + c)) + (sgn b * P.T * p.1 + c)
    ring
  rw [h6.fderiv]
  have h7 : ((ContinuousLinearMap.fst ℝ ℝ (RN N)).comp (fderiv ℝ f (s, t)) + (sgn b * P.T) • ContinuousLinearMap.fst ℝ ℝ ℝ) (1, 0) - sgn b * P.T = (fderiv ℝ f (s, t) (1, 0)).1 := by
    simp
  rw [h7]
  have h8 := h.bound 1 (by norm_num) (s, t) h3 False.elim
  rw [norm_iteratedFDeriv_one] at h8
  have h9 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  calc |(fderiv ℝ f (s, t) (1, 0)).1| ≤ ‖fderiv ℝ f (s, t) (1, 0)‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le (E := ℝ) (F := RN N) (fderiv ℝ f (s, t) (1, 0))
    _ ≤ ‖fderiv ℝ f (s, t)‖ * ‖((1 : ℝ), (0 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ε := by rw [h9, mul_one]; exact h8.trans h2.le

variable [T2Space Q] [CompactSpace Q]

/-- **The derivative `∂_s a` at an end** converges uniformly to `± T`. -/
theorem EndLimit.exists_ds_lim (hn : 2 ≤ n) (δ : WeightSequence J) {R : orbits H} (hγ : γ ∈ R.1.reps) {s₀ : ℝ} (hu : IsJCyl J (Ioi s₀) a u) (h : EndLimit b R.1 γ.1 a u) {A S₁ : ℝ}
    (hA : ∀ s₁ s₂ τ, S₁ ≤ s₁ → ∫ q in Icc s₁ s₂ ×ˢ Icc τ (τ + 1), cylOm H u q ≤ A) {ε : ℝ} (hε : 0 < ε) : ∃ S' : ℝ, ∀ s, S' ≤ s → ∀ t, |fderiv ℝ a (s, t) (1, 0) - sgn b * R.1.T| ≤ ε := by
  obtain ⟨N, Φ, hΦ⟩ := (inferInstance : HasProperEmbedding E Q).exists_emb
  obtain ⟨μ, hμ, c, m, S, M, h1⟩ := exists_rate hn R.2 hγ hu h hA hΦ ((δ.δ 0).admissible R) ((δ.δ 0).lt _)
  exact exists_ds_of_decay (((δ.δ 0).pos _).trans hμ) h1 hε

/-- **A bound for `∂_s a` far out**, from a bound on one circle and a bound of the area. -/
theorem exists_ds_bound_far (hn : 2 ≤ n) (δ : WeightSequence J) : ∃ C, 0 < C ∧ ∀ (b : Bool) (R : orbits H) (γ : EmbeddedLoop E Q) (a : ℝ × ℝ → ℝ) (u : ℝ × ℝ → Q) (A L s₀ : ℝ), γ ∈ R.1.reps → IsJCyl J (Ioi 0) a u → EndLimit b R.1 γ.1 a u →
    (∀ s₁ s₂ τ, 0 < s₁ → ∫ q in Icc s₁ s₂ ×ˢ Icc τ (τ + 1), cylOm H u q ≤ A) → 0 < s₀ → (∀ t : ℝ, |fderiv ℝ a (s₀, t) (1, 0)| ≤ L) → ∀ᶠ s in atTop, ∀ t : ℝ, |fderiv ℝ a (s, t) (1, 0)| ≤ L + C * A + 2 := by
  obtain ⟨C, hC, hb⟩ := exists_action_bound J
  refine ⟨C, hC, fun b R γ a u A L s₀ hγ hu hE hA hs₀ hL => ?_⟩
  obtain ⟨S, hS⟩ := hE.exists_ds_lim hn δ hγ hu (S₁ := 1) (fun s₁ s₂ τ h => hA s₁ s₂ τ (one_pos.trans_le h)) one_pos
  have hT := R.1.T_pos
  have hsT : |sgn b * R.1.T| = R.1.T := by cases b <;> simp [sgn_true, sgn_false, abs_of_pos hT]
  have h1 : R.1.T ≤ L + C * A + 1 := by
    set s := max S s₀ with hs
    have hs0 : s₀ ≤ s := le_max_right _ _
    have h2 := (hb (Ioi 0) a u isOpen_Ioi hu s₀ s hs0 (fun x hx => hs₀.trans_le hx.1) 0).trans (mul_le_mul_of_nonneg_left (hA s₀ s 0 hs₀) hC.le)
    have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 0 + 1) (f := fun t => fderiv ℝ a (s₀, t) (1, 0)) (C := L) fun t _ => hL t
    have hci := (continuous_ds_circle isOpen_Ioi hu (s := s) (hs₀.trans_le hs0)).intervalIntegrable (μ := volume) 0 (0 + 1)
    have h4 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 0 + 1) (f := fun t => fderiv ℝ a (s, t) (1, 0) - sgn b * R.1.T) (C := 1) fun t _ => hS s (le_max_left _ _) t
    rw [intervalIntegral.integral_sub hci intervalIntegrable_const, intervalIntegral.integral_const] at h4
    rw [Real.norm_eq_abs] at h3 h4
    simp only [zero_add, sub_zero, abs_one, mul_one, smul_eq_mul, one_mul] at h2 h3 h4
    have h5 := abs_sub_abs_le_abs_sub (sgn b * R.1.T) (∫ t in (0 : ℝ)..1, fderiv ℝ a (s, t) (1, 0))
    rw [abs_sub_comm] at h5
    have h6 := abs_sub_abs_le_abs_sub (∫ t in (0 : ℝ)..1, fderiv ℝ a (s, t) (1, 0)) (∫ t in (0 : ℝ)..1, fderiv ℝ a (s₀, t) (1, 0))
    rw [hsT] at h5
    linarith
  filter_upwards [eventually_ge_atTop S] with s hs t
  have h2 := hS s hs t
  have h3 := abs_sub_abs_le_abs_sub (fderiv ℝ a (s, t) (1, 0)) (sgn b * R.1.T)
  rw [hsT] at h3
  linarith

/-- **The periodic orbit at a puncture is determined by the decay.** -/
theorem orbit_eq_of_decay {X : NodedSurface} {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S} {a : X.S → ℝ} {u : X.S → Q} (hΦ : IsProperEmbedding E Φ) {P P' : PeriodicOrbit E Q} {γ γ' : EmbeddedLoop E Q} {b b' : Bool}
    (hγ : γ ∈ P.reps) (hγ' : γ' ∈ P'.reps) {d μ c m S M d' μ' c' m' S' M' : ℝ} (hd : 0 ≤ d) (hμ : d < μ) (hd' : 0 ≤ d') (hμ' : d' < μ')
    (h : DecaysOn S M μ False 0 fun p => ((a (X.polar φ p), Φ (u (X.polar φ p))) : Tgt N) - stdEnd (loopR (Φ ∘ γ.1)) (sgn b * P.T) (sgnK b P.k) c m p)
    (h' : DecaysOn S' M' μ' False 0 fun p => ((a (X.polar φ p), Φ (u (X.polar φ p))) : Tgt N) - stdEnd (loopR (Φ ∘ γ'.1)) (sgn b' * P'.T) (sgnK b' P'.k) c' m' p) : P = P' :=
  ((endRep_of_decay hΦ hd hμ h).unique le_rfl le_rfl (isEndSign_sgn b) (isEndSign_sgn b') (loopRot_mem hγ _) (loopRot_mem hγ' _) (endRep_of_decay hΦ hd' hμ' h')).2.1

end Ends

/-! ## 2. Sequences -/

namespace CylLim

variable {ι : Type} {𝒰 : Ultrafilter ι} {an : ι → ℝ × ℝ → ℝ} {un : ι → ℝ × ℝ → Q} {σ : ι → ℝ} {a : ℝ × ℝ → ℝ} {u : ℝ × ℝ → Q} (C : CylLim 𝒰 J an un σ a u) [T2Space Q] [CompactSpace Q]
  {R : orbits H} {γ : EmbeddedLoop E Q} {b : Bool} {N : ℕ} {Φ : Q → RN N}
include C

/-- **Half-cylinders near an orbit converge to a trivial cylinder**, with one rate and one constant. -/
theorem exists_decay_end (hn : 2 ≤ n) (δ : WeightSequence J) (hγ : γ ∈ R.1.reps) (hE : EndLimit b R.1 γ.1 a u) (hΦ : IsProperEmbedding E Φ) {A L₀ : ℝ} (hJ : ∀ᶠ i in 𝒰, IsJCyl J (Ioi 0) (an i) (un i))
    (hA : ∀ᶠ i in 𝒰, ∀ s₁ s₂ τ, 0 < s₁ → ∫ q in Icc s₁ s₂ ×ˢ Icc τ (τ + 1), cylOm H (un i) q ≤ A) (hr : ∀ᶠ i in 𝒰, ∃ᶠ s₁ in atTop, ∀ t : ℝ, |fderiv ℝ (an i) (s₁, t) (1, 0)| ≤ L₀)
    (hd : ∀ U : Set Q, IsOpen U → (∀ t, γ.1 t ∈ U) → ∃ S : ℝ, ∀ᶠ i in 𝒰, ∀ p : ℝ × ℝ, S ≤ p.1 → un i p ∈ U) :
    ∃ μ, (δ.δ 0).δ R < μ ∧ ∃ S M : ℝ, ∀ᶠ i in 𝒰, ∃ c m : ℝ, DecaysOn S M μ False 0 fun p => ((an i p, Φ (un i p)) : Tgt N) - stdEnd (loopR (Φ ∘ γ.1)) (sgn b * R.1.T) (sgnK b R.1.k) c m p := by
  obtain ⟨B, -, h1⟩ := C.exists_near_end hn R.2 hγ hE hΦ hJ hA hr hd
  obtain ⟨μ, hμ, ρ, hρ, h2⟩ := exists_decaysOn_of_cyl (J := J) hn R.2 hγ hΦ.contMDiff hΦ.isClosedEmbedding.isEmbedding hΦ.injective_mfderiv ((δ.δ 0).admissible R) ((δ.δ 0).lt _) b B
  obtain ⟨S, -, h3⟩ := h1 ρ hρ
  obtain ⟨M, -, h4⟩ := h2 S
  refine ⟨μ, hμ, S + 4, M, h3.mono fun i hi => ?_⟩
  obtain ⟨c, m, h5, -⟩ := h4 (an i) (un i) False 0 False.elim (by rwa [cylI_cylTop_not (fun h => h)])
  exact ⟨c, m, h5⟩

/-- **Long necks near an orbit are near a trivial cylinder**, with a rate from both ends. -/
theorem exists_decay_neck (hn : 2 ≤ n) (δ : WeightSequence J) (hγ : γ ∈ R.1.reps) (hE : EndLimit b R.1 γ.1 a u) (hΦ : IsProperEmbedding E Φ) {A L₀ S₀ : ℝ} {l : ι → ℝ} (hl : Tendsto l 𝒰 atTop)
    (hJ : ∀ᶠ i in 𝒰, IsJCyl J (Ioo 0 (l i)) (an i) (un i))
    (hA : ∀ᶠ i in 𝒰, ∀ s₁ s₂ τ, 0 < s₁ → s₂ < l i → ∫ q in Icc s₁ s₂ ×ˢ Icc τ (τ + 1), cylOm H (un i) q ≤ A) (hr : ∀ S, S₀ ≤ S → ∀ᶠ i in 𝒰, ∀ t : ℝ, |fderiv ℝ (an i) (l i - S, t) (1, 0)| ≤ L₀)
    (hd : ∀ U : Set Q, IsOpen U → (∀ t, γ.1 t ∈ U) → ∃ S : ℝ, ∀ᶠ i in 𝒰, ∀ p : ℝ × ℝ, S ≤ p.1 → p.1 ≤ l i - S → un i p ∈ U) :
    ∃ μ, 0 < μ ∧ ∃ S M : ℝ, 0 ≤ M ∧ ∀ᶠ i in 𝒰, ∃ c m : ℝ, ∀ p : ℝ × ℝ, S < p.1 → p.1 < l i - S →
      ‖((an i p, Φ (un i p)) : Tgt N) - stdEnd (loopR (Φ ∘ γ.1)) (sgn b * R.1.T) (sgnK b R.1.k) c m p‖ ≤ M * (Real.exp (-(μ * p.1)) + Real.exp (-(μ * (l i - p.1)))) := by
  obtain ⟨B, -, h1⟩ := C.exists_near_neck hn R.2 hγ hE hΦ hl hJ hA hr hd
  obtain ⟨μ, hμ, ρ, hρ, h2⟩ := exists_decaysOn_of_cyl (J := J) hn R.2 hγ hΦ.contMDiff hΦ.isClosedEmbedding.isEmbedding hΦ.injective_mfderiv ((δ.δ 0).admissible R) ((δ.δ 0).lt _) b B
  obtain ⟨S, -, h3⟩ := h1 ρ hρ
  obtain ⟨M, hM, h4⟩ := h2 S
  refine ⟨μ, ((δ.δ 0).pos _).trans hμ, S + 4, M, hM, ?_⟩
  filter_upwards [h3, hl.eventually_ge_atTop (2 * S + 12)] with i hi hli
  obtain ⟨c, m, h5, h6⟩ := h4 (an i) (un i) True (l i) (fun _ => hli) (by rwa [cylI_cylTop_of trivial])
  refine ⟨c, m, fun p hp hp' => ?_⟩
  by_cases h7 : p.1 < l i / 2 + 2
  · have h8 := h5.bound 0 (by norm_num) p hp fun _ => h7
    rw [norm_iteratedFDeriv_zero] at h8
    refine h8.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_pos _).le) hM)
  · have h8 := (h6 trivial 0).bound 0 (by norm_num) (l i - p.1, -p.2) (by show S + 4 < l i - p.1; linarith) fun _ => by show l i - p.1 < _; linarith
    rw [norm_iteratedFDeriv_zero] at h8
    simp only [sub_sub_cancel, zero_sub, neg_neg] at h8
    exact h8.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.exp_pos _).le) hM)

end CylLim

end SFT
