import SFT.Compactness.CylinderClass
import SFT.Compactness.LimitData
import SFT.Building.PubBuildingIff
import SFT.Building.PubLim
import SFT.Building.PubLimAngles

/-!
# The punctures of a limit

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), Proposition 5.6 and 10.2.3.  The analysis of the cylinders in 10.2.3 gives, near a puncture, a trivial cylinder with an exponentially small remainder.  Here the
conditions on the punctures of a building are derived from this form.

* **`pubEnd_of_decaysOn`**: the asymptotics of Proposition 5.6 at the puncture.
* `rayLim_of_near`, **`rayLim_of_decaysOn`**, `rayLim_of_endLimit`: the limits of `u` in the directions at the puncture, uniformly in the direction.
* **`exists_matching`**: the limits on the two sides of a pair match by `θ ↔ r θ⁻¹`, if the phases `m`, `m'` satisfy `m' = m ± k ϑ` for `r = e^{-2πi ϑ}`.
* `LimitData.reshift`: a change of the shifts by convergent sequences.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General SFT.Orbit SFT.Filler

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT.Compactness

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {N : ℕ} {Φ : Q → RN N}

/-! ## 1. The gradient of a trivial cylinder -/

omit [T2Space Q] [CompactSpace Q] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] in
/-- The gradient of a trivial cylinder is bounded. -/
theorem exists_fderiv_stdEnd_le (hΦ : IsProperEmbedding E Φ) (γ : EmbeddedLoop E Q) (τ : ℝ) (κ : ℤ) (c m : ℝ) : ∃ B, ∀ p, ‖fderiv ℝ (stdEnd (loopR (Φ ∘ γ.1)) τ κ c m) p‖ ≤ B := by
  set g := loopR (Φ ∘ γ.1) with hg
  have hloop : ContDiff ℝ ∞ g := (hΦ.contMDiff.comp γ.2.smooth).contDiff
  have hper : Function.Periodic (deriv g) 1 := fun t => by
    have h1 : (fun s => g (s + 1)) = g := funext fun s => loopR_per _ s
    rw [← deriv_comp_add_const, h1]
  obtain ⟨C, hC⟩ := (hper.compact_of_continuous one_ne_zero (hloop.continuous_deriv (by simp))).isBounded.exists_norm_le
  refine ⟨max |τ| (C * |(κ : ℝ)|), fun p => ?_⟩
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => τ * p.1 + c) (τ • ContinuousLinearMap.fst ℝ ℝ ℝ) p := (hasFDerivAt_fst.const_mul τ).add_const c
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => (κ : ℝ) * p.2 + m) ((κ : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := (hasFDerivAt_snd.const_mul (κ : ℝ)).add_const m
  have h3 := ((hloop.differentiable (by simp)) (κ * p.2 + m)).hasFDerivAt.comp p h2
  have h4 : HasFDerivAt (stdEnd g τ κ c m) _ p := h1.prodMk h3
  rw [h4.fderiv]
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ (mem_range_self 0))
  refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (abs_nonneg _)) fun v => ?_
  have e1 : fderiv ℝ g (κ * p.2 + m) (κ * v.2) = (κ * v.2) • deriv g (κ * p.2 + m) := by rw [← fderiv_apply_one_eq_deriv, ← map_smul, smul_eq_mul, mul_one]
  have e2 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
  have e3 : ‖v.2‖ ≤ ‖v‖ := norm_snd_le v
  change max ‖τ * v.1‖ ‖fderiv ℝ g (κ * p.2 + m) (κ * v.2)‖ ≤ _
  rw [e1, norm_smul, norm_mul, norm_mul]
  refine max_le ?_ ?_
  · exact mul_le_mul (le_max_left _ _) e2 (norm_nonneg _) (le_max_of_le_left (abs_nonneg _))
  · calc ‖(κ : ℝ)‖ * ‖v.2‖ * ‖deriv g (κ * p.2 + m)‖ ≤ ‖(κ : ℝ)‖ * ‖v‖ * C := by gcongr; exact hC _ (mem_range_self _)
      _ = C * |(κ : ℝ)| * ‖v‖ := by rw [Real.norm_eq_abs]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-! ## 2. The asymptotics at a puncture -/

section End

variable {X : NodedSurface} {z : X.S} {a : X.S → ℝ} {u : X.S → Q} {P : PeriodicOrbit E Q} {b : Bool} {φ : OpenPartialHomeomorph X.S ℂ} {γ : EmbeddedLoop E Q} {c m S M μ : ℝ}

/-- **The asymptotics of Proposition 5.6 from the form of the end in 10.2.3**: near `z` the map is holomorphic, and in the coordinate `φ` it differs from a trivial cylinder by a remainder which decays with three derivatives, with a rate above an admissible weight. -/
theorem pubEnd_of_decaysOn (hn : 2 ≤ n) (hP : IsReebOrbit H P) (hγ : γ ∈ P.reps) (hΦ : IsProperEmbedding E Φ) (hh : ∀ᶠ y in 𝓝[≠] z, CylHol J.Jtilde X.j a u y) (hφ : X.IsHolChart φ z) {d : ℝ} (hd : IsAdmissibleWeight J P d) (h2 : d < 2 * Real.pi)
    (hμ : d < μ) (h : DecaysOn S M μ False 0 fun p => ((a (X.polar φ p), Φ (u (X.polar φ p))) : Tgt N) - stdEnd (loopR (Φ ∘ γ.1)) (sgn b * P.T) (sgnK b P.k) c m p) : PubEnd X H b P a u z := by
  have hμ0 : 0 < μ := hd.1.trans hμ
  have h3 := (endRep_of_decay hΦ hd.1.le hμ h).hasEnd (isEndSign_sgn b) le_rfl hφ (loopRot_mem hγ _)
  obtain ⟨γ', hγ', h4⟩ := exists_endLimit hn hP hh hd h2 h3 hφ
  refine ⟨φ, hφ, γ', hγ', h4, ?_⟩
  -- the area
  obtain ⟨s₀, h5⟩ := hφ.exists_polar_mem hh
  have hu : ∀ p : ℝ × ℝ, s₀ < p.1 → CurveHol J (fun p => a (X.polar φ p)) (fun p => u (X.polar φ p)) p := fun p hp => (h5 p hp.le).2.strip (holStrip_polar hφ (h5 p hp.le).1)
  obtain ⟨K, hK0, hK⟩ := exists_cylOm_le H hΦ
  obtain ⟨B, hB⟩ := exists_fderiv_stdEnd_le hΦ γ (sgn b * P.T) (sgnK b P.k) c m
  obtain ⟨hG, hG'⟩ := stdEnd_conditions hΦ γ (sgn b * P.T) (sgnK b P.k) c m
  set G := stdEnd (loopR (Φ ∘ γ.1)) (sgn b * P.T) (sgnK b P.k) c m with hGd
  set F : ℝ × ℝ → Tgt N := fun p => (a (X.polar φ p), Φ (u (X.polar φ p))) with hF
  have hM : 0 ≤ M := by
    have h6 := (norm_nonneg _).trans (h.bound 0 (by norm_num) (S + 1, 0) (by simp) False.elim)
    exact nonneg_of_mul_nonneg_left h6 (Real.exp_pos _)
  set S₁ := max (max S s₀) 0 + 1 with hS₁
  have hS : ∀ p : ℝ × ℝ, S₁ ≤ p.1 → S < p.1 ∧ s₀ < p.1 ∧ 0 < p.1 := fun p hp => by
    have e1 := le_max_left (max S s₀) 0
    have e2 := le_max_right (max S s₀) 0
    have e3 := le_max_left S s₀
    have e4 := le_max_right S s₀
    exact ⟨by linarith, by linarith, by linarith⟩
  have key : ∀ p : ℝ × ℝ, S₁ ≤ p.1 → |cylOm H (fun p => u (X.polar φ p)) p| ≤ K * (M * (M + max B 0)) * Real.exp (-(μ * p.1)) := fun p hp => by
    obtain ⟨p1, p2, p3⟩ := hS p hp
    have h6 := hu p p2
    have h7 : DifferentiableAt ℝ (fun p => F p - G p) p := ((h.smooth.contDiffAt ((isOpen_decay S False 0).mem_nhds ⟨p1, False.elim⟩)).differentiableAt (by simp))
    have h8 : DifferentiableAt ℝ F p := by
      have := h7.add (hG p)
      exact this.congr_of_eventuallyEq (Eventually.of_forall fun q => (sub_add_cancel _ _).symm)
    have h9 : ‖fderiv ℝ F p‖ ≤ M + max B 0 := by
      have e1 : fderiv ℝ F p = fderiv ℝ (fun p => F p - G p) p + fderiv ℝ G p := by rw [fderiv_fun_sub h8 (hG p), sub_add_cancel]
      rw [e1]
      refine (norm_add_le _ _).trans (add_le_add ?_ ((hB p).trans (le_max_left _ _)))
      have e2 := h.bound 1 (by norm_num) p p1 False.elim
      rw [norm_iteratedFDeriv_one] at e2
      exact e2.trans (mul_le_of_le_one_right hM (Real.exp_le_one_iff.2 (by nlinarith)))
    exact (DecaysBoth.cylOm_le hK0 hK (fin := False) (R := 0) ⟨h, False.elim⟩ hG hG' (h6.2.1.mdifferentiableAt (by simp)) h8 h9).1 p1 False.elim
  set C := K * (M * (M + max B 0)) with hC
  have hC0 : 0 ≤ C := by have := le_max_right B 0; positivity
  refine ⟨C / μ, S₁, fun s₁ s₂ τ hs => ?_⟩
  have hint : IntegrableOn (fun p : ℝ × ℝ => C * Real.exp (-(μ * p.1))) (Icc s₁ s₂ ×ˢ Icc τ (τ + 1)) := (Continuous.continuousOn (by fun_prop)).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have h6 : ∫ q in Icc s₁ s₂ ×ˢ Icc τ (τ + 1), cylOm H (fun p => u (X.polar φ p)) q ≤ ∫ q in Icc s₁ s₂ ×ˢ Icc τ (τ + 1), C * Real.exp (-(μ * q.1)) := by
    by_cases hi : IntegrableOn (cylOm H fun p => u (X.polar φ p)) (Icc s₁ s₂ ×ˢ Icc τ (τ + 1))
    · exact setIntegral_mono_on hi hint (measurableSet_Icc.prod measurableSet_Icc) fun p hp => (le_abs_self _).trans (key p (hs.trans hp.1.1))
    · rw [integral_undef hi]
      exact integral_nonneg fun p => mul_nonneg hC0 (Real.exp_pos _).le
  refine h6.trans ?_
  rw [Measure.volume_eq_prod, setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
  simp only [setIntegral_const, Real.volume_real_Icc, add_sub_cancel_left, max_eq_left zero_le_one, one_smul]
  have h7 : IntegrableOn (fun x : ℝ => C * Real.exp (-μ * x)) (Ioi 0) := (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul C
  have e : ∀ x : ℝ, C * Real.exp (-(μ * x)) = C * Real.exp (-μ * x) := fun x => by rw [neg_mul]
  simp only [e]
  have hpos : ∀ x ∈ Icc s₁ s₂, x ∈ Ioi (0 : ℝ) := fun x hx => (hS (x, 0) (hs.trans hx.1)).2.2
  refine (setIntegral_mono_set h7 (Eventually.of_forall fun x => mul_nonneg hC0 (Real.exp_pos _).le) (LE.le.eventuallyLE hpos)).trans ?_
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith)]
  simp [div_eq_mul_inv]

/-! ## 3. The limits in the directions -/

/-- **The limits in the directions**, from the loops: if `u(s, ·)` is near `q` for large `s`, then `u(ρ θ) → q(θ)` uniformly. -/
theorem rayLim_of_near (hΦ : IsProperEmbedding E Φ) {q : Circle → Q} (hq : Continuous q) (h : ∀ ε, 0 < ε → ∃ S : ℝ, ∀ s, S ≤ s → ∀ t : ℝ, ‖Φ (u (X.polar φ (s, t))) - Φ (q (Circle.exp (-(2 * Real.pi) * t)))‖ ≤ ε) :
    RayLim (fun z => u (φ.symm z)) q := fun θ => by
  refine hΦ.isClosedEmbedding.isEmbedding.tendsto_nhds_iff.2 (tendsto_iff_norm_sub_tendsto_zero.2 (Metric.tendsto_nhds.2 fun ε hε => ?_))
  obtain ⟨S, hS⟩ := h (ε / 3) (by linarith)
  have h1 : Tendsto (fun p : ℝ × Circle => Φ (q p.2)) (𝓝[>] 0 ×ˢ 𝓝 θ) (𝓝 (Φ (q θ))) := ((hΦ.contMDiff.continuous.comp hq).tendsto θ).comp tendsto_snd
  have h2 := (Metric.tendsto_nhds.1 (tendsto_iff_norm_sub_tendsto_zero.1 h1)) (ε / 3) (by linarith)
  have h3 : ∀ᶠ p : ℝ × Circle in 𝓝[>] 0 ×ˢ 𝓝 θ, p.1 ∈ Ioo 0 (Real.exp (-2 * Real.pi * S)) := tendsto_fst.eventually (Ioo_mem_nhdsGT (Real.exp_pos _))
  filter_upwards [h2, h3] with p h2 h3
  obtain ⟨x, hx⟩ := Circle.exp_surjective p.2
  have hπ := Real.pi_pos
  set s := -Real.log p.1 / (2 * Real.pi) with hs
  set t := -x / (2 * Real.pi) with ht
  have e1 : Real.exp (-2 * Real.pi * s) = p.1 := by
    rw [show -2 * Real.pi * s = Real.log p.1 by rw [hs]; field_simp, Real.exp_log h3.1]
  have e2 : Circle.exp (-(2 * Real.pi) * t) = p.2 := by rw [← hx]; congr 1; rw [ht]; field_simp
  have e3 : (p.1 : ℂ) * p.2 = expPolar (s, t) := by rw [expPolar_eq, e1, e2]
  have h4 : S ≤ s := by
    have := h3.2
    rw [← e1, Real.exp_lt_exp] at this
    nlinarith
  have h5 := hS s h4 t
  rw [e2] at h5
  rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)] at h2 ⊢
  change ‖Φ (u (φ.symm ((p.1 : ℂ) * p.2))) - Φ (q θ)‖ < ε
  rw [e3]
  change ‖Φ (u (X.polar φ (s, t))) - Φ (q p.2)‖ ≤ ε / 3 at h5
  calc ‖Φ (u (X.polar φ (s, t))) - Φ (q θ)‖ ≤ ‖Φ (u (X.polar φ (s, t))) - Φ (q p.2)‖ + ‖Φ (q p.2) - Φ (q θ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε := by linarith

/-- The parametrization of the circle of directions `θ = e^{-2πi t}` by the loop `t ↦ γ(κ t + m)`. -/
def loopDir (γ : EmbeddedLoop E Q) (κ : ℤ) (m : ℝ) (θ : Circle) : Q := γ.1 (-(κ • (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).symm θ) + (m : S¹))

omit [T2Space Q] [CompactSpace Q] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] in
theorem loopDir_exp (γ : EmbeddedLoop E Q) (κ : ℤ) (m t : ℝ) : loopDir γ κ m (Circle.exp (-(2 * Real.pi) * t)) = γ.1 ((κ * t + m : ℝ) : S¹) := by
  have h1 : (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).symm (Circle.exp (-(2 * Real.pi) * t)) = ((-t : ℝ) : S¹) := by
    rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
    congr 1; ring
  rw [loopDir, h1, ← AddCircle.coe_zsmul, ← AddCircle.coe_neg, ← AddCircle.coe_add]
  refine congrArg (fun x : ℝ => γ.1 (x : S¹)) ?_
  rw [zsmul_eq_mul]; ring

omit [T2Space Q] [CompactSpace Q] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] in
theorem continuous_loopDir (γ : EmbeddedLoop E Q) (κ : ℤ) (m : ℝ) : Continuous (loopDir γ κ m) := by
  have h := continuous_loop' γ
  unfold loopDir
  have h2 := (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).symm.continuous
  exact h.comp (((h2.zsmul κ).neg).add continuous_const)

/-- **The limits in the directions at a puncture of the form in 10.2.3.** -/
theorem rayLim_of_decaysOn (hΦ : IsProperEmbedding E Φ) (hμ : 0 < μ) {τ : ℝ} {κ : ℤ} (h : DecaysOn S M μ False 0 fun p => ((a (X.polar φ p), Φ (u (X.polar φ p))) : Tgt N) - stdEnd (loopR (Φ ∘ γ.1)) τ κ c m p) :
    RayLim (fun z => u (φ.symm z)) (loopDir γ κ m) := by
  refine rayLim_of_near hΦ (continuous_loopDir γ κ m) fun ε hε => ?_
  obtain ⟨S₁, h1⟩ := eventually_atTop.1 (((tendsto_exp_neg hμ M).eventually (gt_mem_nhds hε)).and (eventually_gt_atTop S))
  refine ⟨S₁, fun s hs t => ?_⟩
  obtain ⟨h2, h3⟩ := h1 s hs
  have h4 := h.bound 0 (by norm_num) (s, t) h3 False.elim
  rw [norm_iteratedFDeriv_zero] at h4
  rw [loopDir_exp]
  exact (norm_snd_le _).trans (h4.trans h2.le)

/-- The limits in the directions at a puncture with the asymptotics of Proposition 5.6. -/
theorem rayLim_of_endLimit (h : EndLimit b P γ.1 (fun p => a (X.polar φ p)) fun p => u (X.polar φ p)) : RayLim (fun z => u (φ.symm z)) (loopDir γ (sgnK b P.k) 0) := by
  obtain ⟨N, Φ, hΦ⟩ := (inferInstance : HasProperEmbedding E Q).exists_emb
  refine rayLim_of_near hΦ (continuous_loopDir γ _ 0) fun ε hε => ?_
  obtain ⟨S, hS⟩ := h.exists_near hΦ.contMDiff hε
  refine ⟨S, fun s hs t => ?_⟩
  rw [loopDir_exp, cast_sgnK, add_zero]
  exact hS s hs t

end End

omit [T2Space Q] [CompactSpace Q] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] in
/-- **The matching of the directions**: for `r = e^{-2πi ϑ}` and `m' = m + κ ϑ` modulo `1`, the limit in the direction `θ` on the second side is the limit in the direction `r θ⁻¹` on the first side. -/
theorem loopDir_match (γ : EmbeddedLoop E Q) (κ : ℤ) {m m' ϑ : ℝ} (hm : (m' : S¹) = ((m + κ * ϑ : ℝ) : S¹)) (θ : Circle) : loopDir γ (-κ) m' θ = loopDir γ κ m (Circle.exp (-(2 * Real.pi) * ϑ) * θ⁻¹) := by
  obtain ⟨x, hx⟩ := Circle.exp_surjective θ
  have hπ := Real.pi_pos
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, θ = Circle.exp (-(2 * Real.pi) * t) := ⟨-x / (2 * Real.pi), by rw [← hx]; congr 1; field_simp⟩
  rw [← Circle.exp_neg, ← Circle.exp_add, show -(2 * Real.pi) * ϑ + -(-(2 * Real.pi) * t) = -(2 * Real.pi) * (ϑ - t) by ring, loopDir_exp, loopDir_exp]
  refine congrArg γ.1 ?_
  rw [AddCircle.coe_add, hm, ← AddCircle.coe_add]
  congr 1; push_cast; ring

theorem sgnK_not (b : Bool) (k : ℕ) : sgnK (!b) k = -sgnK b k := by cases b <;> simp [sgnK]

/-- **The matching at a pair**, [BEHWZ], 10.2.3: on both sides the map has the form of 10.2.3, with one orbit, opposite signs, and phases with `m' = m ± k ϑ`; the number of the angle is `r = e^{-2πi ϑ}`. -/
theorem exists_matching {X : NodedSurface} {a : X.S → ℝ} {u : X.S → Q} {P : PeriodicOrbit E Q} {b : Bool} {φ φ' : OpenPartialHomeomorph X.S ℂ} {γ : EmbeddedLoop E Q} {c c' m m' S S' M M' μ μ' ϑ τ τ' : ℝ} (hΦ : IsProperEmbedding E Φ) (hμ : 0 < μ) (hμ' : 0 < μ')
    (h : DecaysOn S M μ False 0 fun p => ((a (X.polar φ p), Φ (u (X.polar φ p))) : Tgt N) - stdEnd (loopR (Φ ∘ γ.1)) τ (sgnK b P.k) c m p)
    (h' : DecaysOn S' M' μ' False 0 fun p => ((a (X.polar φ' p), Φ (u (X.polar φ' p))) : Tgt N) - stdEnd (loopR (Φ ∘ γ.1)) τ' (sgnK (!b) P.k) c' m' p)
    (hm : (m' : S¹) = ((m + sgnK b P.k * ϑ : ℝ) : S¹)) :
    ∃ q : Circle → Q, RayLim (fun z => u (φ.symm z)) q ∧ RayLim (fun z => u (φ'.symm z)) fun θ => q (Circle.exp (-(2 * Real.pi) * ϑ) * θ⁻¹) := by
  refine ⟨_, rayLim_of_decaysOn hΦ hμ h, ?_⟩
  have h1 := rayLim_of_decaysOn hΦ hμ' h'
  rw [sgnK_not] at h1
  rwa [show (fun θ => loopDir γ (sgnK b P.k) m (Circle.exp (-(2 * Real.pi) * ϑ) * θ⁻¹)) = loopDir γ (-sgnK b P.k) m' from funext fun θ => (loopDir_match γ _ hm θ).symm]

/-! ## 4. A change of the shifts -/

/-- **A change of the shifts by convergent sequences**: if `σ_n - σ'_n → κ`, then the limit data hold with the shifts `σ'_n` and the limit `a₀ + κ`. -/
theorem LimitData.reshift {m : ℕ} {Y : ℕ → NodalSurface m} [∀ n, MeasurableSpace (Y n).S] {D : GluedSeq Y} {a : ∀ n, (Y n).S → ℝ} {u : ∀ n, (Y n).S → Q} {ν : ∀ n, Measure (Y n).S} {σ σ' : ℕ → D.X.S → ℝ} {a₀ κ : D.X.S → ℝ} {u₀ : D.X.S → Q}
    (h : LimitData (E := E) D a u ν σ a₀ u₀) (hσ' : ∀ n, IsLocallyConstant (σ' n)) (hκ : IsLocallyConstant κ) (hl : ∀ p, Tendsto (fun n => σ n p - σ' n p) atTop (𝓝 (κ p))) : LimitData (E := E) D a u ν σ' (fun p => a₀ p + κ p) u₀ where
  shift := hσ'
  conv_a p h1 h2 := by
    have h3 := h.conv_a p h1 h2
    have h4 : SmoothConvAt ℝ ℝ atTop (fun n x => x + (σ n p - σ' n p)) (fun x => x + κ p) (a₀ p) := smoothConvAt_iff_pointJetConv.2 (by
      have h5 : PointJetConv ⊤ atTop (fun (_ : ℕ) (x : ℝ) => x) (fun x => x) (a₀ p) := PointJetConv.const (Eventually.of_forall fun _ => contDiffAt_id)
      exact (h5.prodMk (PointJetConv.of_const (hl p))).smooth_comp (g₂ := fun x : ℝ × ℝ => x.1 + x.2) (Eventually.of_forall fun _ => contDiffAt_fst.add contDiffAt_snd))
    have hC : connectedComponent p ∈ 𝓝 p := by
      have : LocallyConnectedSpace D.X.S := ChartedSpace.locallyConnectedSpace E2 D.X.S
      exact isOpen_connectedComponent.mem_nhds mem_connectedComponent
    have hc : ∀ f : D.X.S → ℝ, IsLocallyConstant f → ∀ q ∈ connectedComponent p, f q = f p := fun f hf q hq => hf.apply_eq_of_isPreconnected isPreconnected_connectedComponent hq mem_connectedComponent
    refine (h4.comp h3).congr ?_ ?_
    · filter_upwards [tendsto_snd.eventually hC] with x hx
      rw [hc _ (h.shift x.1) _ hx, hc _ (hσ' x.1) _ hx]; ring
    · filter_upwards [hC] with x hx
      rw [hc _ hκ _ hx]
  conv_u := h.conv_u
  necks := h.necks

end SFT.Compactness
