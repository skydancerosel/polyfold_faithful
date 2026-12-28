import SFT.Compactness.PlaneCurve
import SFT.Building.CurveLimit
import SFT.Building.FiltrationOrbits

/-!
# Holomorphic planes and cylinders without area

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 5.1–5.3 and Lemma 5.4; the statements are used in the proofs of Lemma 5.11 and Proposition 5.7.

A holomorphic map `(a, u) : ℂ → ℝ × Q` with `u^*ω = 0` and bounded gradient of `a`:

* **`IsPlaneCurve.exists_fderiv_const_of_om`**: `da` is constant.
* **`IsPlaneCurve.eq_flow_of_om`**: `a(z) = a(0) + ℓ(z)`, and `u(z)` is the point which the flow of `R` reaches from `u(0)` at the time `-ℓ(i z)`.
* **`eq_zero_of_gradDens`**, `IsPlaneCurve.const_of_om_of_energy`: if the integral of `φ(a) (a_s² + a_t²)` is finite for one density `φ`, then `(a, u)` is constant.
* **`IsPlaneCurve.const_or_cylinder_of_om`**: if `(a, u)` has the period `i`, then it is constant or a trivial cylinder over a periodic orbit.
* `isPlaneCurve_flow`: the maps of the second point are holomorphic without area, for every `ℓ` and every starting point.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold ENNReal
open GWMemoir GWMemoir.General SFT.Orbit SFT.Filler
open SFT.Fredholm (Ambient tanMap)

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [T2Space Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {a : ℂ → ℝ} {u : ℂ → Q}

/-! ## 1. The differential of `a` is constant -/

/-- **Without area and with bounded gradient, `da` is constant.** -/
theorem IsPlaneCurve.exists_fderiv_const_of_om [CompactSpace Q] (h : IsPlaneCurve J univ a u) (h0 : ∀ z, omDens H u z = 0) {B : ℝ} (hB : ∀ z, ‖fderiv ℝ a z‖ ≤ B) :
    ∃ ℓ : ℂ →L[ℝ] ℝ, ∀ z, fderiv ℝ a z = ℓ := by
  obtain ⟨N, Φ', hΦ'⟩ := (inferInstance : HasProperEmbedding E Q).exists_emb
  obtain ⟨Φ, ⟨𝒜⟩⟩ : ∃ Φ : Q → Fin N → ℝ, Nonempty (Ambient J Φ) := ⟨_, SFT.Fredholm.exists_ambient J (hΦ'.linearEquiv_comp (EuclideanSpace.equiv (Fin N) ℝ))⟩
  have ha : ContDiff ℝ ∞ a := contDiffOn_univ.1 h.smooth_a
  have hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ u := contMDiffOn_univ.1 h.smooth_u
  have hV : ContDiff ℝ ∞ fun z => Φ (u z) := (𝒜.emb.contMDiff.comp hu).contDiff
  have hflow : ∀ z w, fderiv ℝ (fun z => Φ (u z)) z w = -(fderiv ℝ a z (Complex.I * w)) • Ambient.rho 𝒜 (Φ (u z)) := fun z w => by
    refine (fderiv_emb 𝒜.emb ((hu z).mdifferentiableAt (by simp)) w).trans ?_
    rw [h.du_of_om (mem_univ z) (h0 z), rho_emb]
    exact map_smul (tanMap E Φ (u z)) _ _
  have dd : Differentiable ℝ (fderiv ℝ a) := (ha.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  refine ⟨fderiv ℝ a 0, exists_fderiv_const ha (fun z => ?_) hB⟩
  have h1 := laplace_of_flow (z := z) ha.contDiffAt hV.contDiffAt (contDiff_rho 𝒜) (Eventually.of_forall hflow) (rho_ne_zero 𝒜 _)
  have h3 : ∀ w : ℂ, HasFDerivAt (fun p => fderiv ℝ a p w) ((fderiv ℝ (fderiv ℝ a) z).flip w) z := fun w => by
    simpa using (dd z).hasFDerivAt.clm_apply (hasFDerivAt_const w z)
  rw [(h3 _).fderiv, (h3 _).fderiv]
  exact h1

/-- A function with constant differential is affine. -/
theorem eq_add_of_fderiv_const {ℓ : ℂ →L[ℝ] ℝ} (ha : Differentiable ℝ a) (hℓ : ∀ z, fderiv ℝ a z = ℓ) (z : ℂ) : a z = a 0 + ℓ z := by
  have h1 : ∀ z, fderiv ℝ (fun z => a z - ℓ z) z = 0 := fun z => by
    refine (HasFDerivAt.fderiv (f := fun z => a z - ℓ z) ((ha z).hasFDerivAt.sub ℓ.hasFDerivAt)).trans ?_
    rw [hℓ, sub_self]
  have h2 : a z - ℓ z = a 0 - ℓ 0 := is_const_of_fderiv_eq_zero (f := fun z => a z - ℓ z) (ha.sub ℓ.differentiable) h1 z 0
  rw [map_zero, sub_zero] at h2
  linarith

/-! ## 2. The map in terms of the flow of `R` -/

/-- A constant multiple of a smooth field is smooth. -/
theorem IsSmoothField.const_smul {X : VField E Q} (hX : IsSmoothField X) (c : ℝ) : IsSmoothField fun q => c • X q := fun q =>
  ((hX q).const_smul c).congr fun _ _ => map_smul (tangentCoordChange 𝓘(ℝ, E) _ q _) c _

theorem fl_zero [CompactSpace Q] {X : VField E Q} (hX : IsSmoothField X) (p : Q) : fl X (0, p) = p := by
  obtain ⟨c, _, _, _, _, _, _, h1, h2⟩ := (flGood_all hX 0 p).self_of_nhds.1
  exact h2.symm.trans h1

/-- An integral curve of `c X` is an integral curve of `X` with the time multiplied by `c`. -/
theorem IsCurveOn.eq_fl [CompactSpace Q] {X : VField E Q} (hX : IsSmoothField X) {c : ℝ} {x : ℝ → Q} (hx : IsCurveOn (fun q => c • X q) x univ) (t : ℝ) : x t = fl X (c * t, x 0) := by
  have h1 : IsCurveOn (fun q => c • X q) (fun t => fl X (c * t, x 0)) univ := by
    have h2 := IsMIntegralCurveOn.comp_mul (I := 𝓘(ℝ, E)) (v := X) (s := univ) (isCurveOn_fl hX (x 0)) c
    have e : (fun t => fl X (t, x 0)) ∘ (fun t => t * c) = fun t => fl X (c * t, x 0) := funext fun t => by rw [comp_apply, mul_comm]
    rw [e] at h2
    exact h2
  have h3 := fl_curve (hX.const_smul c) hx 0 t
  have h4 := fl_curve (hX.const_smul c) h1 0 t
  simp only [zero_add, mul_zero, fl_zero hX] at h3 h4
  exact h3.symm.trans h4

/-- **A map without area and with constant `da = ℓ`**: `a(z) = a(0) + ℓ(z)`, and `u(z)` is reached from `u(0)` by the flow of `R` at the time `-ℓ(i z)`. -/
theorem IsPlaneCurve.eq_flow_of_om [CompactSpace Q] (h : IsPlaneCurve J univ a u) (h0 : ∀ z, omDens H u z = 0) {ℓ : ℂ →L[ℝ] ℝ} (hℓ : ∀ z, fderiv ℝ a z = ℓ) (z : ℂ) :
    a z = a 0 + ℓ z ∧ u z = fl H.reeb (-ℓ (Complex.I * z), u 0) := by
  refine ⟨eq_add_of_fderiv_const ((contDiffOn_univ.1 h.smooth_a).differentiable (by simp)) hℓ z, ?_⟩
  have hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ u := contMDiffOn_univ.1 h.smooth_u
  have h1 : IsCurveOn (fun q => (-ℓ (Complex.I * z)) • H.reeb q) (fun t : ℝ => u (t • z)) univ := fun t _ => by
    have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (t • z) (dQ E u (t • z)) := ((hu _).mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 : HasFDerivAt (fun t : ℝ => t • z) ((1 : ℝ →L[ℝ] ℝ).smulRight z) t := (hasFDerivAt_id t).smul_const z
    have h4 := h2.comp t h3.hasMFDerivAt
    have e : (dQ E u (t • z)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight z) = (1 : ℝ →L[ℝ] ℝ).smulRight ((-ℓ (Complex.I * z)) • H.reeb (u (t • z))) := by
      ext
      have h5 := h.du_of_om (mem_univ (t • z)) (h0 _) z
      rw [hℓ] at h5
      simpa using h5
    exact (h4.congr_mfderiv e).hasMFDerivWithinAt
  have h2 := IsCurveOn.eq_fl H.isSmoothField_reeb h1 1
  simpa using h2

/-- **These maps are holomorphic and without area**, for every `ℓ` and every starting point. -/
theorem isPlaneCurve_flow [CompactSpace Q] (J : H.CompatibleJ) (ℓ : ℂ →L[ℝ] ℝ) (a₀ : ℝ) (q : Q) :
    IsPlaneCurve J univ (fun z => a₀ + ℓ z) (fun z => fl H.reeb (-ℓ (Complex.I * z), q)) ∧ (∀ z, omDens H (fun z => fl H.reeb (-ℓ (Complex.I * z), q)) z = 0) ∧ ∀ z, fderiv ℝ (fun z => a₀ + ℓ z) z = ℓ := by
  have hX := H.isSmoothField_reeb
  set x : ℝ → Q := fun t => fl H.reeb (t, q) with hx
  have hxc : IsCurveOn H.reeb x univ := isCurveOn_fl hX q
  let m : ℂ →L[ℝ] ℝ := -(ℓ.comp (ContinuousLinearMap.mul ℝ ℂ Complex.I))
  have hm : ∀ z, m z = -ℓ (Complex.I * z) := fun z => rfl
  have hd : ∀ z v, dQ E (fun z => x (m z)) z v = (m v) • H.reeb (x (m z)) := fun z v => by
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) x (m z) ((1 : ℝ →L[ℝ] ℝ).smulRight (H.reeb (x (m z)))) := (hxc (m z) (mem_univ _)).hasMFDerivAt univ_mem
    have h3 := (h2.comp z m.hasFDerivAt.hasMFDerivAt).mfderiv
    exact congrArg (fun L : ℂ →L[ℝ] E => L v) h3
  have ha : ∀ z, fderiv ℝ (fun z => a₀ + ℓ z) z = ℓ := fun z => (ℓ.hasFDerivAt.const_add a₀).fderiv
  refine ⟨⟨(contDiff_const.add ℓ.contDiff).contDiffOn, ((hxc.contMDiff hX).comp m.contDiff.contMDiff).contMDiffOn, fun z _ => ?_⟩, fun z => ?_, ha⟩
  · change (fderiv ℝ (fun z => a₀ + ℓ z) z Complex.I, dQ E (fun z => x (m z)) z Complex.I) = J.Jtilde (x (m z)) (fderiv ℝ (fun z => a₀ + ℓ z) z 1, dQ E (fun z => x (m z)) z 1)
    rw [hd, hd, ha]
    have h6 := J.Jtilde_eq (x (m z)) (ℓ 1) (m 1) (H.xi (x (m z))).zero_mem
    rw [add_zero, map_zero, add_zero] at h6
    have h7 : m 1 = -ℓ Complex.I := by rw [hm, mul_one]
    have h8 : m Complex.I = ℓ 1 := by rw [hm, Complex.I_mul_I, map_neg, neg_neg]
    rw [h6, h7, h8, neg_neg]
  · change H.om (x (m z)) ![dQ E (fun z => x (m z)) z 1, dQ E (fun z => x (m z)) z Complex.I] = 0
    rw [hd, hd, ← twoL_apply, map_smul, twoL_apply, two_swap, H.om_reeb, neg_zero, smul_zero]

/-! ## 3. Finite energy -/

/-- **Finite `λ`-energy**: if `da = ℓ` is constant and the integral of `φ(a) (a_s² + a_t²)` is finite for one density `φ`, then `ℓ = 0`. -/
theorem eq_zero_of_gradDens {ℓ : ℂ →L[ℝ] ℝ} (ha : Differentiable ℝ a) (hℓ : ∀ z, fderiv ℝ a z = ℓ) {φ : ℝ → ℝ} (hφ : IsEnergyDensity φ) (h : ∫⁻ z, ENNReal.ofReal (gradDens φ a z) ≠ ⊤) : ℓ = 0 := by
  by_contra h0
  have hzz : ∀ z : ℂ, ℓ z = z.re * ℓ 1 + z.im * ℓ Complex.I := fun z => by
    have hv : z = z.re • (1 : ℂ) + z.im • Complex.I := by apply Complex.ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]; rfl
  have hpos : 0 < ℓ 1 ^ 2 + ℓ Complex.I ^ 2 := by
    by_contra h1
    have h2 : ℓ 1 = 0 := by nlinarith [sq_nonneg (ℓ 1), sq_nonneg (ℓ Complex.I)]
    have h3 : ℓ Complex.I = 0 := by nlinarith [sq_nonneg (ℓ 1), sq_nonneg (ℓ Complex.I)]
    exact h0 (ContinuousLinearMap.ext fun z => by rw [hzz, h2, h3]; simp)
  have hg : ∀ z, gradDens φ a z = φ (a 0 + ℓ z) * (ℓ 1 ^ 2 + ℓ Complex.I ^ 2) := fun z => by rw [gradDens, hℓ, eq_add_of_fderiv_const ha hℓ z]
  -- a point where `φ` is positive
  obtain ⟨s₁, hs₁⟩ : ∃ s, 0 < φ s := by
    by_contra h1
    push Not at h1
    have h2 : φ = fun _ => 0 := funext fun s => le_antisymm (h1 s) (hφ.nonneg s)
    have h3 := hφ.integral
    rw [h2, integral_zero] at h3
    exact zero_ne_one h3
  set k : ℂ := ⟨-ℓ Complex.I, ℓ 1⟩ with hk
  have hk0 : ℓ k = 0 := by rw [hzz]; simp only [hk]; ring
  have hkn : 0 < ‖k‖ := norm_pos_iff.2 fun h1 => by
    have h2 := congrArg Complex.re h1
    have h3 := congrArg Complex.im h1
    simp only [hk, Complex.zero_re, Complex.zero_im, neg_eq_zero] at h2 h3
    rw [h2, h3] at hpos; norm_num at hpos
  set z₁ : ℂ := ((s₁ - a 0) / (ℓ 1 ^ 2 + ℓ Complex.I ^ 2)) • (⟨ℓ 1, ℓ Complex.I⟩ : ℂ) with hz₁
  have hz₁' : a 0 + ℓ z₁ = s₁ := by
    have h1 : ℓ (⟨ℓ 1, ℓ Complex.I⟩ : ℂ) = ℓ 1 ^ 2 + ℓ Complex.I ^ 2 := by rw [hzz]; ring
    rw [hz₁, map_smul, h1, smul_eq_mul, div_mul_cancel₀ _ hpos.ne']
    ring
  set δ : ℝ := φ s₁ * (ℓ 1 ^ 2 + ℓ Complex.I ^ 2) / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hgc : Continuous (gradDens φ a) := by
    rw [show gradDens φ a = _ from funext hg]
    exact (hφ.smooth.continuous.comp (continuous_const.add ℓ.continuous)).mul continuous_const
  obtain ⟨r, hr, hrb⟩ := Metric.mem_nhds_iff.1 ((isOpen_lt continuous_const hgc).mem_nhds (show δ < gradDens φ a z₁ by rw [hg, hz₁', hδ]; linarith [mul_pos hs₁ hpos]))
  set r' := min r (‖k‖ / 2) with hr'
  have hr'0 : 0 < r' := lt_min hr (half_pos hkn)
  have hsub : (⋃ m : ℕ, ball (z₁ + (m : ℝ) • k) r') ⊆ {z | ENNReal.ofReal δ ≤ ENNReal.ofReal (gradDens φ a z)} := iUnion_subset fun m z hz => by
    have h1 : z - (m : ℝ) • k ∈ ball z₁ r := by
      rw [mem_ball, dist_eq_norm] at hz ⊢
      rw [show z - (m : ℝ) • k - z₁ = z - (z₁ + (m : ℝ) • k) by abel]
      exact hz.trans_le (min_le_left _ _)
    have h2 : δ < gradDens φ a (z - (m : ℝ) • k) := hrb h1
    rw [hg, map_sub, map_smul, hk0, smul_zero, sub_zero, ← hg] at h2
    exact ENNReal.ofReal_le_ofReal h2.le
  have hdis : Pairwise (Disjoint on fun m : ℕ => ball (z₁ + (m : ℝ) • k) r') := fun m m' hmm => by
    refine ball_disjoint_ball ?_
    have h1 : (1 : ℝ) ≤ |(m : ℝ) - m'| := by
      have : (1 : ℤ) ≤ |(m : ℤ) - m'| := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hmm))
      exact_mod_cast this
    rw [dist_eq_norm, show z₁ + (m : ℝ) • k - (z₁ + (m' : ℝ) • k) = ((m : ℝ) - m') • k by rw [sub_smul]; abel, norm_smul, Real.norm_eq_abs]
    nlinarith [min_le_right r (‖k‖ / 2)]
  have hvol : volume (⋃ m : ℕ, ball (z₁ + (m : ℝ) • k) r') = ⊤ := by
    rw [measure_iUnion hdis fun m => measurableSet_ball]
    have h1 : ∀ m : ℕ, volume (ball (z₁ + (m : ℝ) • k) r') = volume (ball (0 : ℂ) r') := fun m => Measure.addHaar_ball_center _ _ _
    simp only [h1]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (measure_ball_pos _ _ hr'0).ne'
  have h1 := mul_meas_ge_le_lintegral (μ := volume) (f := fun z => ENNReal.ofReal (gradDens φ a z)) hgc.measurable.ennreal_ofReal (ENNReal.ofReal δ)
  rw [measure_mono_top hsub hvol, ENNReal.mul_top (by simpa using hδ0)] at h1
  exact h (top_le_iff.1 h1)

/-- **A holomorphic plane without area, with bounded gradient and finite `λ`-energy, is constant.** -/
theorem IsPlaneCurve.const_of_om_of_energy [CompactSpace Q] (h : IsPlaneCurve J univ a u) (h0 : ∀ z, omDens H u z = 0) {B : ℝ} (hB : ∀ z, ‖fderiv ℝ a z‖ ≤ B)
    {φ : ℝ → ℝ} (hφ : IsEnergyDensity φ) (hE : ∫⁻ z, ENNReal.ofReal (gradDens φ a z) ≠ ⊤) (z : ℂ) : a z = a 0 ∧ u z = u 0 := by
  obtain ⟨ℓ, hℓ⟩ := h.exists_fderiv_const_of_om h0 hB
  have h1 := eq_zero_of_gradDens ((contDiffOn_univ.1 h.smooth_a).differentiable (by simp)) hℓ hφ hE
  obtain ⟨h2, h3⟩ := h.eq_flow_of_om h0 hℓ z
  rw [h1] at h2 h3
  refine ⟨by simpa using h2, ?_⟩
  rw [h3, _root_.zero_apply, neg_zero, fl_zero H.isSmoothField_reeb]

/-! ## 4. Cylinders -/

/-- **A holomorphic cylinder without area and with bounded gradient is constant or a trivial cylinder** `(± T s + c, γ(± k (t + m)))` over a periodic orbit, whose period is at most the bound of the gradient. -/
theorem IsPlaneCurve.const_or_cylinder_of_om [CompactSpace Q] (h : IsPlaneCurve J univ a u) (h0 : ∀ z, omDens H u z = 0) {B : ℝ} (hB : ∀ z, ‖fderiv ℝ a z‖ ≤ B)
    (hpa : ∀ z, a (z + Complex.I) = a z) (hpu : ∀ z, u (z + Complex.I) = u z) :
    (∀ z, a z = a 0 ∧ u z = u 0) ∨ ∃ P : PeriodicOrbit E Q, IsReebOrbit H P ∧ P.T ≤ B ∧ ∃ b : Bool, ∀ γ ∈ P.reps, ∃ c : ℝ × ℝ, ∀ s t : ℝ,
      a ⟨s, t⟩ = sgn b * P.T * s + c.1 ∧ u ⟨s, t⟩ = γ.1 ((sgn b * P.k * (t + c.2) : ℝ) : S¹) := by
  have hX := H.isSmoothField_reeb
  obtain ⟨ℓ, hℓ⟩ := h.exists_fderiv_const_of_om h0 hB
  have hf := h.eq_flow_of_om h0 hℓ
  have hI : ℓ Complex.I = 0 := by
    have h1 := hpa 0
    rw [zero_add, (hf Complex.I).1] at h1; linarith
  set κ := ℓ 1 with hκ
  have e1 : ∀ s t : ℝ, a ⟨s, t⟩ = κ * s + a 0 ∧ u ⟨s, t⟩ = fl H.reeb (κ * t, u 0) := fun s t => by
    have hv : (⟨s, t⟩ : ℂ) = s • (1 : ℂ) + t • Complex.I := by apply Complex.ext <;> simp
    have hw : Complex.I * (⟨s, t⟩ : ℂ) = s • Complex.I + (-t) • (1 : ℂ) := by apply Complex.ext <;> simp
    obtain ⟨h1, h2⟩ := hf ⟨s, t⟩
    rw [h1, h2, hw, hv]
    simp only [map_add, map_smul, hI, ← hκ, smul_eq_mul, mul_zero, add_zero, zero_add]
    refine ⟨by ring, ?_⟩
    congr 2; ring
  set x : ℝ → Q := fun t => fl H.reeb (t, u 0) with hx
  have hxc : IsCurveOn H.reeb x univ := isCurveOn_fl hX (u 0)
  have hx0 : x 0 = u 0 := fl_zero hX _
  have hxper : ∀ t, x (t + κ) = x t := fun t => by
    have h1 : x κ = x 0 := by
      have h2 := hpu 0
      have h3 := (e1 0 1).2
      rw [zero_add, show Complex.I = (⟨0, 1⟩ : ℂ) from rfl, h3, mul_one] at h2
      rw [hx0]; exact h2
    have h2 := fl_curve hX hxc κ t
    have h3 := fl_curve hX hxc 0 t
    rw [h1, h3, zero_add] at h2
    rw [add_comm]; exact h2.symm
  have hκB : |κ| ≤ B := by
    have h1 := ℓ.le_opNorm 1
    rw [norm_one, mul_one, ← hℓ 0] at h1
    rw [hκ, ← hℓ 0]
    exact h1.trans (hB 0)
  rcases eq_or_ne κ 0 with hκ0 | hκ0
  · refine Or.inl fun z => ?_
    obtain ⟨h1, h2⟩ := e1 z.re z.im
    rw [hκ0, zero_mul] at h1 h2
    exact ⟨by simpa using h1, h2.trans hx0⟩
  refine Or.inr ?_
  obtain ⟨b, hb⟩ : ∃ b : Bool, sgn b * |κ| = κ := by
    rcases le_or_gt 0 κ with h1 | h1
    · exact ⟨true, by rw [abs_of_nonneg h1]; simp [sgn]⟩
    · exact ⟨false, by rw [abs_of_neg h1]; simp [sgn]⟩
  have hT : x |κ| = x 0 := by
    rcases abs_choice κ with h1 | h1
    · rw [h1]; simpa using hxper 0
    · rw [h1]; simpa using (hxper (-κ)).symm
  obtain ⟨P, hP, hPT, ⟨γ₀, hγ₀, hγx⟩, -⟩ := remark_18_8 H hxc (abs_pos.2 hκ0) hT
  refine ⟨P, hP, hPT.trans_le hκB, b, fun γ hγ => ?_⟩
  obtain ⟨c, hc⟩ := (P.mem_reps_iff hγ).1 hγ₀
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective c
  have hk : sgn b * P.k ≠ 0 := mul_ne_zero (by cases b <;> simp [sgn]) P.k_pos.ne'
  refine ⟨(a 0, c / (sgn b * P.k)), fun s t => ⟨?_, ?_⟩⟩
  · rw [(e1 s t).1, hPT, hb]
  · rw [(e1 s t).2, mul_add, mul_div_cancel₀ _ hk, AddCircle.coe_add]
    have h1 := hc ((sgn b * P.k * t : ℝ) : S¹)
    refine Eq.trans ?_ h1
    rw [hγx]
    have hk' := P.k_pos.ne'
    change x _ = x _
    congr 1
    calc κ * t = sgn b * |κ| * t := by rw [hb]
      _ = sgn b * P.k * t * (|κ| / P.k) := by field_simp

end SFT
