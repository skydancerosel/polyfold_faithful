import GWMemoir.General.HolomorphicBubbling
import GWMemoir.General.BubbleTreeJets

/-!
# `J`-holomorphic annuli of small energy

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Remark 4.10 (p. 104).  `(Q, ω)` is a closed symplectic manifold and `J` is compatible with
`ω`.  The necks are the annuli `{a < |z| < b}`; for `a = 0` they are punctured discs.  All constants
are independent of `a` and `b`.

* `annulus a b`: the annulus `{a < |z| < b}`.
* `exists_annulus_cylinder`: the estimate on cylinders of `CylinderDecay` on the annulus.
* **`exists_annulus_decay`**: for energy below a threshold the map has values in one chart ball and
  `|z| |du(z)| ≤ C √E max (a / |z|, |z| / b)^ν`, for every rate `ν < 1`.
* **`exists_annulus_oscillation`**: its oscillation on `{a / θ ≤ |z| ≤ θ b}` is at most `C √E θ^ν`.
* **`exists_annulus_energy`**: its energy on `{a / θ < |z| < θ b}` is at most `C E θ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold Topology ContDiff ENNReal
open Set Filter MeasureTheory Metric

noncomputable section

namespace GWMemoir.General

/-- The annulus `{a < |z| < b}`. -/
def annulus (a b : ℝ) : Set ℂ := {z | a < ‖z‖ ∧ ‖z‖ < b}

lemma isOpen_annulus (a b : ℝ) : IsOpen (annulus a b) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

lemma annulus_mono {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') : annulus a b ⊆ annulus a' b' :=
  fun _ hz => ⟨ha.trans_lt hz.1, hz.2.trans_le hb⟩

lemma ne_zero_of_mem_annulus {a b : ℝ} (ha : 0 ≤ a) {z : ℂ} (hz : z ∈ annulus a b) : z ≠ 0 :=
  norm_pos_iff.1 (ha.trans_lt hz.1)

/-- The coordinate `s` with `e^{-2πs} = r`. -/
def radLog (r : ℝ) : ℝ := -(Real.log r) / (2 * Real.pi)

lemma exp_radLog {r : ℝ} (hr : 0 < r) : Real.exp (-(2 * Real.pi) * radLog r) = r := by
  have h : -(2 * Real.pi) * radLog r = Real.log r := by
    rw [radLog]; field_simp
  rw [h, Real.exp_log hr]

lemma radLog_exp (s : ℝ) : radLog (Real.exp (-(2 * Real.pi) * s)) = s := by
  rw [radLog, Real.log_exp]; field_simp

lemma radLog_lt {r r' : ℝ} (hr : 0 < r) (h : r < r') : radLog r' < radLog r := by
  have := Real.log_lt_log hr h
  rw [radLog, radLog]
  gcongr

lemma radLog_sub {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') :
    radLog r - radLog r' = Real.log (r' / r) / (2 * Real.pi) := by
  rw [Real.log_div hr'.ne' hr.ne', radLog, radLog]; ring

/-- `e^{-2πν(s - s')} = (r / r')^ν`. -/
lemma exp_radLog_sub {r r' ν : ℝ} (hr : 0 < r) (hr' : 0 < r') :
    Real.exp (-(2 * Real.pi * ν * (radLog r - radLog r'))) = (r / r') ^ ν := by
  rw [radLog_sub hr hr', Real.rpow_def_of_pos (by positivity)]
  congr 1
  rw [Real.log_div hr'.ne' hr.ne', Real.log_div hr.ne' hr'.ne']
  field_simp
  ring

/-- Every point of `ℂ \ {0}` is `cylMap ζ` with `|Im ζ| ≤ 1/2`. -/
lemma exists_cylMap_eq_im {z : ℂ} (hz : z ≠ 0) : ∃ ζ : ℂ, cylMap ζ = z ∧ |ζ.im| ≤ 1 / 2 := by
  have hp := Real.pi_pos
  have hπ : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi) ≠ 0)
  refine ⟨-(Complex.log z) / ((2 * Real.pi : ℝ) : ℂ), ?_, ?_⟩
  · rw [cylMap]
    have h : -((2 * Real.pi : ℝ) : ℂ) * (-(Complex.log z) / ((2 * Real.pi : ℝ) : ℂ)) =
        Complex.log z := by field_simp
    rw [h, Complex.exp_log hz]
  · rw [Complex.div_ofReal_im, Complex.neg_im, Complex.log_im, abs_div, abs_neg,
      abs_of_pos (by positivity : 0 < 2 * Real.pi), div_le_iff₀ (by positivity)]
    linarith [Complex.abs_arg_le_pi z]

lemma radLog_norm_cylMap (ζ : ℂ) : radLog ‖cylMap ζ‖ = ζ.re := by
  rw [norm_cylMap, radLog_exp]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q}

lemma differentiable_cylMap : Differentiable ℂ cylMap := fun ζ => (hasDerivAt_cylMap ζ).differentiableAt

/-- The energy of the cylinder is at most the energy of the annulus. -/
lemma energy_cylMap_le {u : ℂ → Q} {O : Set ℂ} (hO : IsOpen O) (hu : IsJHol J u O) {s₁ s₂ : ℝ}
    (hs : ∀ ζ : ℂ, ζ.re ∈ Icc s₁ s₂ → cylMap ζ ∈ O) :
    energy om J (fun ζ => u (cylMap ζ)) {z | z.re ∈ Icc s₁ s₂ ∧ z.im ∈ Icc 0 1} ≤
      energy om J u O := by
  set A : Set ℂ := {z | z.re ∈ Icc s₁ s₂ ∧ z.im ∈ Ico 0 1} with hA
  set V := cylMap ⁻¹' O with hV
  have hVo : IsOpen V := hO.preimage differentiable_cylMap.continuous
  have hAm : MeasurableSet A :=
    (measurableSet_Icc.preimage Complex.measurable_re).inter
      (measurableSet_Ico.preimage Complex.measurable_im)
  have hAV : A ⊆ V := fun z hz => hs z hz.1
  have hi : InjOn cylMap A := by
    intro z hz w hw h
    have h1 : z.re = w.re := by rw [← radLog_norm_cylMap z, h, radLog_norm_cylMap]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    have h2 : z.im = w.im - n := by
      have h3 := congrArg Complex.im hn
      simp at h3
      have hp := Real.pi_pos
      have h4 : 2 * Real.pi * (z.im - w.im + n) = 0 := by linarith
      rcases mul_eq_zero.1 h4 with h5 | h5
      · linarith
      · linarith
    have h5 : n = 0 := by
      have h6 := hz.2; have h7 := hw.2
      have h8 : (-1 : ℝ) < n := by linarith [h6.1, h6.2, h7.1, h7.2]
      have h9 : (n : ℝ) < 1 := by linarith [h6.1, h6.2, h7.1, h7.2]
      have h8' : (-1 : ℤ) < n := by exact_mod_cast h8
      have h9' : n < (1 : ℤ) := by exact_mod_cast h9
      omega
    apply Complex.ext h1
    rw [h2, h5]; simp
  have h1 := energy_comp_hol (om := om) hu hO hVo differentiable_cylMap.differentiableOn
    (fun z hz => hz) hAm hAV hi
  have h2 : energy om J (fun ζ => u (cylMap ζ)) {z | z.re ∈ Icc s₁ s₂ ∧ z.im ∈ Icc 0 1} =
      energy om J (fun ζ => u (cylMap ζ)) A := by
    refine setLIntegral_congr ?_
    have h3 : volume {z : ℂ | z.im = 1} = 0 := by
      have := Measure.addHaar_affineSubspace (volume : Measure ℂ)
        (AffineSubspace.mk' Complex.I (LinearMap.ker Complex.imLm)) (by
          intro h
          have h4 : (0 : ℂ) ∈ AffineSubspace.mk' Complex.I (LinearMap.ker Complex.imLm) := by
            rw [h]; trivial
          rw [AffineSubspace.mem_mk'] at h4
          simp at h4)
      refine measure_mono_null (fun z hz => ?_) this
      change z ∈ AffineSubspace.mk' Complex.I (LinearMap.ker Complex.imLm)
      rw [AffineSubspace.mem_mk']
      simp [show z.im = 1 from hz]
    refine (ae_eq_set).2 ⟨measure_mono_null (fun z hz => ?_) h3, ?_⟩
    · by_contra hne
      exact hz.2 ⟨hz.1.1, hz.1.2.1, lt_of_le_of_ne hz.1.2.2 hne⟩
    · refine measure_mono_null (fun z hz => ?_) (measure_empty (μ := volume))
      exact hz.2 ⟨hz.1.1, Ico_subset_Icc_self hz.1.2⟩
  rw [h2, h1]
  refine energy_mono u ?_
  rintro _ ⟨z, hz, rfl⟩
  exact hAV hz

/-- **The cylinder estimate on an annulus.**  The chart ball `q` does not depend on the inner radius
`a'`. -/
theorem exists_annulus_cylinder [CompactSpace Q] [T2Space Q] (Λ : ActionCover om J)
    (hJ : IsCompatible om J) {μ : ℝ} (hμ : 0 < μ) (hμ' : μ < 2 * Real.pi) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ (u : ℂ → Q) (a b : ℝ), 0 ≤ a → 0 < b →
      IsJHol J u (annulus a b) → energy om J u (annulus a b) < ENNReal.ofReal ε₀ →
      ∃ q ∈ Λ.I, ∀ a' : ℝ, a < a' → radLog (b / 2) + 1 ≤ radLog a' →
        ∀ ζ : ℂ, ζ.re ∈ Icc (radLog (b / 2) + 1 / 2) (radLog a' - 1 / 2) →
          u (cylMap ζ) ∈ Λ.inner q ∧
          Real.sqrt (energyDensity om J (fun ζ => u (cylMap ζ)) ζ) ≤
            C * Real.sqrt (energy om J u (annulus a b)).toReal *
              Real.exp (-(μ * min (ζ.re - radLog (b / 2)) (radLog a' - ζ.re))) := by
  obtain ⟨ε₀, C, hε₀, hC, h⟩ := Λ.exists_cylinder_decay_energy hJ hμ hμ'
  refine ⟨ε₀, C, hε₀, hC, fun u a b ha hb hu hE => ?_⟩
  obtain ⟨q, hq, hst⟩ := Λ.exists_start (u (cylMap (pt (radLog (b / 2) + 1 / 2) 0)))
  refine ⟨q, hq, fun a' ha' hs ζ hζ => ?_⟩
  have ha0 : 0 < a' := ha.trans_lt ha'
  have hmid : 0 < (a + a') / 2 := by linarith
  have hanti : ∀ {s s' : ℝ}, s < s' → Real.exp (-(2 * Real.pi) * s') < Real.exp (-(2 * Real.pi) * s) :=
    fun {s s'} hss => Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
  have hmaps : MapsTo cylMap {z | radLog b < z.re ∧ z.re < radLog ((a + a') / 2)} (annulus a b) := by
    intro z hz
    rw [annulus, mem_ofPred_eq, norm_cylMap]
    refine ⟨?_, ?_⟩
    · have := hanti hz.2
      rw [exp_radLog hmid] at this; linarith
    · have := hanti hz.1
      rwa [exp_radLog hb] at this
  have h1 : IsJHol J (fun ζ => u (cylMap ζ)) {z | radLog b < z.re ∧ z.re < radLog ((a + a') / 2)} :=
    hu.comp_hol (isOpen_annulus a b) (isOpen_strip _ _) differentiable_cylMap.differentiableOn hmaps
  have hs1 : radLog b < radLog (b / 2) := radLog_lt (by positivity) (by linarith)
  have hs2 : radLog a' < radLog ((a + a') / 2) := radLog_lt hmid (by linarith)
  have h2 := energy_cylMap_le (om := om) (isOpen_annulus a b) hu (s₁ := radLog (b / 2)) (s₂ := radLog a')
    fun ζ hζ => hmaps ⟨hs1.trans_le hζ.1, hζ.2.trans_lt hs2⟩
  obtain ⟨h3, h4⟩ := h (fun ζ => u (cylMap ζ)) _ _ _ _ 0 q h1
    (fun z => by change u _ = u _; rw [cylMap_add_I]) hs1 hs hs2 (h2.trans_lt hE) hq hst ζ hζ
  refine ⟨h3, h4.trans ?_⟩
  gcongr
  exact (hE.trans ENNReal.ofReal_lt_top).ne

lemma kappa_bound : Real.exp Real.pi ≤ 24 := by
  have h1 : Real.exp Real.pi ≤ Real.exp (3.15) := Real.exp_le_exp.2 (by linarith [Real.pi_lt_d2])
  have h2 : Real.exp 3.15 = Real.exp 1 ^ 3 * Real.exp (0.15) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have h3 := Real.exp_one_lt_d9
  have h4 : Real.exp 0.15 ≤ 1.18 := by
    have := Real.exp_bound_div_one_sub_of_interval' (x := 0.15) (by norm_num) (by norm_num)
    refine this.le.trans (by norm_num)
  rw [h2] at h1
  refine h1.trans ?_
  have h5 : Real.exp 1 ^ 3 ≤ 20.09 := by
    calc _ ≤ (2.7182818286 : ℝ) ^ 3 := by gcongr
      _ ≤ 20.09 := by norm_num
  nlinarith [Real.exp_pos 0.15, Real.exp_pos 1]

/-- `s - s' ≥ 1/2` if `24 r ≤ r'`. -/
lemma half_le_radLog_sub {r r' : ℝ} (hr : 0 < r) (h : 24 * r ≤ r') :
    1 / 2 ≤ radLog r - radLog r' := by
  have hr' : 0 < r' := by linarith
  have h1 : Real.pi ≤ Real.log (r' / r) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hr]
    exact (mul_le_mul_of_nonneg_right kappa_bound hr.le).trans h
  rw [radLog_sub hr hr', le_div_iff₀ (by positivity)]
  linarith

lemma exp_min_le {r b a' ν : ℝ} (hr : 0 < r) (hb : 0 < b) (ha' : 0 < a') (hν : 0 < ν) :
    Real.exp (-(2 * Real.pi * ν * min (radLog r - radLog (b / 2)) (radLog a' - radLog r))) ≤
      max (a' / r) (2 * (r / b)) ^ ν := by
  rcases min_choice (radLog r - radLog (b / 2)) (radLog a' - radLog r) with h | h
  · rw [h, exp_radLog_sub hr (by positivity)]
    refine Real.rpow_le_rpow (by positivity) (le_trans (le_of_eq ?_) (le_max_right _ _)) hν.le
    field_simp
  · rw [h, exp_radLog_sub ha' hr]
    exact Real.rpow_le_rpow (by positivity) (le_max_left _ _) hν.le

/-- **Decay on annuli of small energy**, with every rate `ν < 1`. -/
theorem exists_annulus_decay [CompactSpace Q] [T2Space Q] (Λ : ActionCover om J)
    (hJ : IsCompatible om J) {ν : ℝ} (hν : 0 < ν) (hν' : ν < 1) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ (u : ℂ → Q) (a b : ℝ), 0 ≤ a → 0 < b →
      IsJHol J u (annulus a b) → energy om J u (annulus a b) < ENNReal.ofReal ε₀ →
      ∃ q ∈ Λ.I,
        (∀ z : ℂ, z ≠ 0 → 48 * a ≤ ‖z‖ → 48 * ‖z‖ ≤ b → u z ∈ Λ.inner q ∧
          ‖z‖ * Real.sqrt (energyDensity om J u z) ≤
            C * Real.sqrt (energy om J u (annulus a b)).toReal * max (a / ‖z‖) (‖z‖ / b) ^ ν) ∧
        ∀ (θ : ℝ), 0 < θ → 48 * θ ≤ 1 → ∀ z w : ℂ, z ≠ 0 → w ≠ 0 → a ≤ θ * ‖z‖ → a ≤ θ * ‖w‖ →
          ‖z‖ ≤ θ * b → ‖w‖ ≤ θ * b → ‖chartAt E q (u z) - chartAt E q (u w)‖ ≤
            C * Real.sqrt (energy om J u (annulus a b)).toReal * θ ^ ν := by
  have hp := Real.pi_pos
  obtain ⟨ε₀, C, hε₀, hC, h⟩ := exists_annulus_cylinder Λ hJ (μ := 2 * Real.pi * ν) (by positivity)
    (by nlinarith)
  have h2ν : (1 : ℝ) ≤ 2 ^ ν ∧ (2 : ℝ) ^ ν ≤ 2 := ⟨Real.one_le_rpow (by norm_num) hν.le,
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hν'.le).trans (by simp)⟩
  set C' := 2 * C + Λ.M * (2 * (2 * C) / (2 * Real.pi * ν)) + 2 * (Λ.M * (2 * C)) with hC'
  have hM := Λ.M_pos
  have hCC : 2 * C ≤ C' := by
    have : 0 < Λ.M * (2 * (2 * C) / (2 * Real.pi * ν)) + 2 * (Λ.M * (2 * C)) := by positivity
    rw [hC']; linarith
  refine ⟨ε₀, C', hε₀, lt_of_lt_of_le (by positivity) hCC, fun u a b ha hb hu hE => ?_⟩
  obtain ⟨q, hq, hcyl⟩ := h u a b ha hb hu hE
  set S := Real.sqrt (energy om J u (annulus a b)).toReal with hS
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hb2 : 0 < b / 2 := by positivity
  refine ⟨q, hq, fun z hz hza hzb => ?_, fun θ hθ hθ1 z w hz hw hza hwa hzb hwb => ?_⟩
  · have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
    set a' := max (2 * a) (‖z‖ ^ 2 / b) with ha'
    have ha'0 : 0 < a' := lt_max_of_lt_right (by positivity)
    have haa : a < a' := by
      rcases ha.eq_or_lt with h0 | h0
      · rw [← h0]; exact ha'0
      · exact lt_max_of_lt_left (by linarith)
    have h1 : 24 * a' ≤ ‖z‖ := by
      rw [ha', mul_max_of_nonneg _ _ (by norm_num)]
      refine max_le (by linarith) ?_
      rw [← mul_div_assoc, div_le_iff₀ hb]
      nlinarith
    have h2 := half_le_radLog_sub ha'0 h1
    have h3 := half_le_radLog_sub hz0 (r' := b / 2) (by linarith)
    obtain ⟨ζ, rfl, -⟩ := exists_cylMap_eq hz
    have hre : ζ.re = radLog ‖cylMap ζ‖ := (radLog_norm_cylMap ζ).symm
    obtain ⟨h4, h5⟩ := hcyl a' haa (by linarith) ζ (by rw [hre]; constructor <;> linarith)
    refine ⟨h4, ?_⟩
    have hmem : cylMap ζ ∈ annulus a b := ⟨by linarith, by linarith⟩
    rw [sqrt_energyDensity_comp_hol hu (isOpen_annulus a b) (differentiable_cylMap ζ) hmem,
      (hasDerivAt_cylMap ζ).deriv, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), hre] at h5
    have h6 := exp_min_le (ν := ν) hz0 hb ha'0 hν
    have h7 : max (a' / ‖cylMap ζ‖) (2 * (‖cylMap ζ‖ / b)) ≤
        2 * max (a / ‖cylMap ζ‖) (‖cylMap ζ‖ / b) := by
      rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      refine max_le ?_ (le_max_right _ _)
      rw [ha', ← max_div_div_right hz0.le]
      refine max_le (le_trans (le_of_eq (by ring)) (le_max_left _ _))
        (le_trans ?_ (le_max_right _ _))
      have : ‖cylMap ζ‖ ^ 2 / b / ‖cylMap ζ‖ = ‖cylMap ζ‖ / b := by field_simp
      rw [this]
      have : 0 ≤ ‖cylMap ζ‖ / b := by positivity
      linarith
    have hm0 : 0 ≤ max (a / ‖cylMap ζ‖) (‖cylMap ζ‖ / b) := le_max_of_le_right (by positivity)
    have h8 : max (a' / ‖cylMap ζ‖) (2 * (‖cylMap ζ‖ / b)) ^ ν ≤
        2 * max (a / ‖cylMap ζ‖) (‖cylMap ζ‖ / b) ^ ν := by
      refine (Real.rpow_le_rpow (le_max_of_le_right (by positivity)) h7 hν.le).trans ?_
      rw [Real.mul_rpow (by norm_num) hm0]
      exact mul_le_mul_of_nonneg_right h2ν.2 (Real.rpow_nonneg hm0 _)
    have h9 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hsq := Real.sqrt_nonneg (energyDensity om J u (cylMap ζ))
    calc ‖cylMap ζ‖ * Real.sqrt (energyDensity om J u (cylMap ζ))
        ≤ 2 * Real.pi * ‖cylMap ζ‖ * Real.sqrt (energyDensity om J u (cylMap ζ)) := by
          rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) h9
      _ ≤ C * S * (2 * max (a / ‖cylMap ζ‖) (‖cylMap ζ‖ / b) ^ ν) :=
          h5.trans (mul_le_mul_of_nonneg_left (h6.trans h8) (by positivity))
      _ = 2 * C * S * max (a / ‖cylMap ζ‖) (‖cylMap ζ‖ / b) ^ ν := by ring
      _ ≤ C' * S * max (a / ‖cylMap ζ‖) (‖cylMap ζ‖ / b) ^ ν := by gcongr
  · wlog hzw : ‖w‖ ≤ ‖z‖ generalizing z w
    · rw [norm_sub_rev]; exact this w z hw hz hwa hza hwb hzb (le_of_not_ge hzw)
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
    have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
    set a' := max (2 * a) (θ * ‖w‖) with ha'
    have ha'0 : 0 < a' := lt_max_of_lt_right (by positivity)
    have haa : a < a' := by
      rcases ha.eq_or_lt with h0 | h0
      · rw [← h0]; exact ha'0
      · exact lt_max_of_lt_left (by linarith)
    have h1 : a' ≤ 2 * θ * ‖w‖ := max_le (by linarith) (by nlinarith)
    have h1' : 24 * a' ≤ ‖w‖ := by nlinarith
    have h2 := half_le_radLog_sub ha'0 h1'
    have h3 := half_le_radLog_sub hz0 (r' := b / 2) (by nlinarith)
    obtain ⟨ζ, rfl, hζi⟩ := exists_cylMap_eq_im hz
    obtain ⟨η, rfl, hηi⟩ := exists_cylMap_eq_im hw
    have hle : ζ.re ≤ η.re := by
      rcases hzw.eq_or_lt with h0 | h0
      · rw [← radLog_norm_cylMap ζ, ← radLog_norm_cylMap η, h0]
      · have := radLog_lt hw0 h0
        rw [radLog_norm_cylMap, radLog_norm_cylMap] at this; exact this.le
    rw [radLog_norm_cylMap] at h2 h3
    set U : ℂ → Q := fun ζ => u (cylMap ζ) with hU
    set μ := 2 * Real.pi * ν with hμ
    have hμ0 : 0 < μ := by positivity
    set L := min (ζ.re - radLog (b / 2)) (radLog a' - η.re) with hL
    have hθL : Real.exp (-(μ * L)) ≤ 2 * θ ^ ν := by
      have h4 : Real.exp (-(μ * L)) ≤ (2 * θ) ^ ν := by
        rcases min_choice (ζ.re - radLog (b / 2)) (radLog a' - η.re) with h5 | h5
        · rw [hL, h5, ← radLog_norm_cylMap ζ, hμ, exp_radLog_sub hz0 hb2]
          refine Real.rpow_le_rpow (by positivity) ?_ hν.le
          rw [div_le_iff₀ hb2]; linarith
        · rw [hL, h5, ← radLog_norm_cylMap η, hμ, exp_radLog_sub ha'0 hw0]
          refine Real.rpow_le_rpow (by positivity) ?_ hν.le
          rwa [div_le_iff₀ hw0]
      refine h4.trans ?_
      rw [Real.mul_rpow (by norm_num) hθ.le]
      exact mul_le_mul_of_nonneg_right h2ν.2 (Real.rpow_nonneg hθ.le _)
    have hθν : 0 ≤ θ ^ ν := Real.rpow_nonneg hθ.le _
    set A := C * S * (2 * θ ^ ν) with hA
    have hA0 : 0 ≤ A := by positivity
    have hstrip : ∀ x : ℂ, x.re ∈ Icc ζ.re η.re → u (cylMap x) ∈ Λ.inner q ∧
        Real.sqrt (energyDensity om J U x) ≤
          A * Real.exp (-(μ * min (x.re - ζ.re) (η.re - x.re))) := by
      intro x hx
      obtain ⟨h4, h5⟩ := hcyl a' haa (by linarith) x ⟨by linarith [hx.1], by linarith [hx.2]⟩
      refine ⟨h4, h5.trans ?_⟩
      have h6 : L + min (x.re - ζ.re) (η.re - x.re) ≤
          min (x.re - radLog (b / 2)) (radLog a' - x.re) := by
        refine le_min ?_ ?_
        · linarith [min_le_left (ζ.re - radLog (b / 2)) (radLog a' - η.re),
            min_le_left (x.re - ζ.re) (η.re - x.re)]
        · linarith [min_le_right (ζ.re - radLog (b / 2)) (radLog a' - η.re),
            min_le_right (x.re - ζ.re) (η.re - x.re)]
      calc _ ≤ C * S * (Real.exp (-(μ * L)) *
            Real.exp (-(μ * min (x.re - ζ.re) (η.re - x.re)))) := by
            rw [← Real.exp_add]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
            have := mul_le_mul_of_nonneg_left h6 hμ0.le
            linarith
        _ ≤ C * S * ((2 * θ ^ ν) * Real.exp (-(μ * min (x.re - ζ.re) (η.re - x.re)))) := by
            gcongr
        _ = _ := by rw [hA]; ring
    -- the cylinder in one chart ball
    obtain ⟨s₀, hs₀⟩ : ∃ s₀, s₀ = radLog b := ⟨_, rfl⟩
    have hmid : 0 < (a + a') / 2 := by linarith
    have hanti : ∀ {s s' : ℝ}, s < s' →
        Real.exp (-(2 * Real.pi) * s') < Real.exp (-(2 * Real.pi) * s) :=
      fun {s s'} hss => Real.exp_lt_exp.2 (by nlinarith)
    have hmaps : MapsTo cylMap {z | radLog b < z.re ∧ z.re < radLog ((a + a') / 2)}
        (annulus a b) := by
      intro z hz
      rw [annulus, mem_ofPred_eq, norm_cylMap]
      refine ⟨?_, ?_⟩
      · have := hanti hz.2
        rw [exp_radLog hmid] at this; linarith
      · have := hanti hz.1
        rwa [exp_radLog hb] at this
    have hs1 : radLog b < radLog (b / 2) := radLog_lt hb2 (by linarith)
    have hs2 : radLog a' < radLog ((a + a') / 2) := radLog_lt hmid (by linarith)
    have hin : InChart Λ U (radLog b) (radLog ((a + a') / 2)) ζ.re η.re q :=
      { hol := hu.comp_hol (isOpen_annulus a b) (isOpen_strip _ _)
          differentiable_cylMap.differentiableOn hmaps
        per := fun z => by change u _ = u _; rw [cylMap_add_I]
        ha := by linarith
        hb := by linarith
        mem := hq
        maps := fun x hx => by
          have h4 := (hstrip x hx).1
          exact ⟨h4.1, closedBall_subset_closedBall (by linarith [(Λ.dom q hq).pos]) h4.2⟩ }
    have hhor := hin.norm_horizontal_le hle hA0 hμ0 (fun x hx => (hstrip x hx).2) η.im
    have hver : ‖chartRead (E := E) q U (pt ζ.re ζ.im) - chartRead (E := E) q U (pt ζ.re η.im)‖ ≤
        Λ.M * A * ‖ζ.im - η.im‖ := by
      obtain ⟨O, hO, hmem, hOs, hsrc, hf⟩ := hin.exists_nhd
      refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ)
        (f := fun t : ℝ => chartRead (E := E) q U (pt ζ.re t))
        (f' := fun t => fderiv ℝ (chartRead (E := E) q U) (pt ζ.re t) Complex.I)
        (fun t _ => ?_) (fun t _ => ?_) convex_univ (mem_univ _) (mem_univ _)
      · have h4 : HasFDerivAt (chartRead (E := E) q U)
            (fderiv ℝ (chartRead (E := E) q U) (pt ζ.re t)) (pt ζ.re t) :=
          ((hf.contDiffAt (hO.mem_nhds (hmem (pt ζ.re t) ⟨le_rfl, hle⟩))).differentiableAt
            (by simp)).hasFDerivAt
        exact (h4.comp_hasDerivAt t (hasDerivAt_pt_im ζ.re t)).hasDerivWithinAt
      · have hx : (pt ζ.re t).re ∈ Icc ζ.re η.re := ⟨le_rfl, hle⟩
        have h4 := Λ.norm_fderiv_chartRead_le hq (isOpen_strip _ _) hin.hol
          (hin.strip (z := pt ζ.re t) hx) (hin.maps _ hx) Complex.I
        rw [Complex.norm_I, one_mul] at h4
        refine h4.trans (mul_le_mul_of_nonneg_left ((hstrip _ hx).2.trans ?_) hM.le)
        refine mul_le_of_le_one_right hA0 (Real.exp_le_one_iff.2 ?_)
        have : 0 ≤ min ((pt ζ.re t).re - ζ.re) (η.re - (pt ζ.re t).re) :=
          le_min (sub_nonneg.2 hx.1) (sub_nonneg.2 hx.2)
        have := mul_nonneg hμ0.le this
        linarith
    have him : ‖ζ.im - η.im‖ ≤ 2 := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(abs_le.1 hζi).1, (abs_le.1 hζi).2, (abs_le.1 hηi).1, (abs_le.1 hηi).2]
    have e1 : pt ζ.re ζ.im = ζ := by apply Complex.ext <;> simp [pt]
    have e2 : pt η.re η.im = η := by apply Complex.ext <;> simp [pt]
    rw [e1] at hver
    rw [e2] at hhor
    calc ‖chartAt E q (u (cylMap ζ)) - chartAt E q (u (cylMap η))‖
        = ‖(chartRead (E := E) q U ζ - chartRead (E := E) q U (pt ζ.re η.im)) -
            (chartRead (E := E) q U η - chartRead (E := E) q U (pt ζ.re η.im))‖ := by
          rw [sub_sub_sub_cancel_right]; rfl
      _ ≤ Λ.M * A * 2 + Λ.M * (2 * A / μ) := (norm_sub_le _ _).trans
          (add_le_add (hver.trans (mul_le_mul_of_nonneg_left him (by positivity))) hhor)
      _ = (Λ.M * (2 * (2 * C) / μ) + 2 * (Λ.M * (2 * C))) * S * θ ^ ν := by
          rw [hA]; field_simp; ring
      _ ≤ C' * S * θ ^ ν := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hS0) hθν
          rw [hC']; linarith

/-! ## 3. The energy of the smaller annuli -/

lemma lintegral_inv_sq_le {a θ : ℝ} (ha : 0 ≤ a) (hθ : 0 < θ) :
    ∫⁻ r in Ioi (a / θ), ENNReal.ofReal (a / r ^ 2) ≤ ENNReal.ofReal θ := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  have hρ : 0 < a / θ := by positivity
  have h1 := integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hρ
  have h2 := integral_Ioi_rpow_of_lt (a := -2) (by norm_num) hρ
  have e : ∀ r ∈ Ioi (a / θ), a / r ^ 2 = a * r ^ (-2 : ℝ) := fun r hr => by
    have hr0 : 0 < r := hρ.trans hr
    rw [Real.rpow_neg hr0.le, div_eq_mul_inv]; norm_num
  rw [setLIntegral_congr_fun measurableSet_Ioi fun r hr => by rw [e r hr],
    ← ofReal_integral_eq_lintegral_ofReal (h1.const_mul a)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr =>
        mul_nonneg ha.le (Real.rpow_nonneg (hρ.trans hr).le _)))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_const_mul, h2]
  norm_num
  rw [Real.rpow_neg hρ.le, Real.rpow_one]
  field_simp
  norm_num

/-- The integral of `(a / |z| + |z| / b) / |z|²` over `{a / θ < |z| < θ b}`. -/
lemma lintegral_annulus_le {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hθ : 0 < θ) :
    ∫⁻ z in annulus (a / θ) (θ * b), ENNReal.ofReal ((a / ‖z‖ + ‖z‖ / b) / ‖z‖ ^ 2) ≤
      ENNReal.ofReal (4 * Real.pi * θ) := by
  have hp := Real.pi_pos
  have hρ : 0 ≤ a / θ := by positivity
  set G : ℂ → ℝ≥0∞ := (annulus (a / θ) (θ * b)).indicator
    fun z => ENNReal.ofReal ((a / ‖z‖ + ‖z‖ / b) / ‖z‖ ^ 2) with hG
  set f : ℝ → ℝ≥0∞ := (Ioi (a / θ)).indicator (fun r => ENNReal.ofReal (a / r ^ 2)) +
    (Ioo 0 (θ * b)).indicator fun _ => ENNReal.ofReal (1 / b) with hf
  have hfm : Measurable f := by
    refine Measurable.add (Measurable.indicator ?_ measurableSet_Ioi)
      (measurable_const.indicator measurableSet_Ioo)
    exact (measurable_const.div (measurable_id.pow_const 2)).ennreal_ofReal
  have h1 : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 • G (Complex.polarCoord.symm p) ≤ f p.1 := by
    rintro ⟨r, t⟩ hrt
    have hr : 0 < r := by
      have := hrt; rw [polarCoord_target] at this; exact this.1
    have hn : ‖Complex.polarCoord.symm (r, t)‖ = r := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
    by_cases hm : Complex.polarCoord.symm (r, t) ∈ annulus (a / θ) (θ * b)
    · have hm' := hm
      rw [annulus, mem_ofPred_eq, hn] at hm'
      simp only [hG, hf, Pi.add_apply, indicator_of_mem hm, hn, smul_eq_mul]
      rw [indicator_of_mem (show r ∈ Ioi (a / θ) from hm'.1),
        indicator_of_mem (show r ∈ Ioo 0 (θ * b) from ⟨hr, hm'.2⟩),
        ← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      field_simp
    · rw [hG, indicator_of_notMem hm, smul_zero]; exact zero_le
  have h2 : ∫⁻ r, f r ≤ ENNReal.ofReal (2 * θ) := by
    simp only [hf, Pi.add_apply]
    rw [lintegral_add_right _ (measurable_const.indicator measurableSet_Ioo)]
    rw [lintegral_indicator measurableSet_Ioi, lintegral_indicator measurableSet_Ioo,
      setLIntegral_const, Real.volume_Ioo, two_mul, ENNReal.ofReal_add hθ.le hθ.le,
      ← ENNReal.ofReal_mul (by positivity)]
    refine add_le_add (lintegral_inv_sq_le ha hθ) (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    field_simp
    ring
  rw [← lintegral_indicator (isOpen_annulus _ _).measurableSet, ← hG,
    ← Complex.lintegral_comp_polarCoord_symm]
  calc _ ≤ ∫⁻ p in polarCoord.target, f p.1 :=
        setLIntegral_mono' polarCoord.open_target.measurableSet h1
    _ ≤ ∫⁻ p in (univ : Set ℝ) ×ˢ Ioo (-Real.pi) Real.pi, f p.1 * 1 := by
        simp only [mul_one]
        refine lintegral_mono_set ?_
        rw [polarCoord_target]
        exact prod_mono (subset_univ _) subset_rfl
    _ = (∫⁻ r, f r) * ENNReal.ofReal (2 * Real.pi) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
          lintegral_prod_mul hfm.aemeasurable aemeasurable_const]
        simp only [Measure.restrict_univ, lintegral_const, one_mul, MeasurableSet.univ,
          Measure.restrict_apply, univ_inter, Real.volume_Ioo]
        congr 2; ring
    _ ≤ ENNReal.ofReal (2 * θ) * ENNReal.ofReal (2 * Real.pi) := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- **The energy of the smaller annuli.** -/
theorem exists_annulus_energy [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ (u : ℂ → Q) (a b : ℝ), 0 ≤ a → 0 < b →
      IsJHol J u (annulus a b) → energy om J u (annulus a b) < ENNReal.ofReal ε₀ →
      ∀ θ : ℝ, 0 < θ → 48 * θ ≤ 1 → energy om J u (annulus (a / θ) (θ * b)) ≤
        ENNReal.ofReal (C * θ) * energy om J u (annulus a b) := by
  obtain ⟨Λ⟩ := exists_actionCover hJ.isTame
  obtain ⟨ε₀, C, hε₀, hC, h⟩ := exists_annulus_decay Λ hJ (ν := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨ε₀, C ^ 2 * (4 * Real.pi), hε₀, by positivity, fun u a b ha hb hu hE θ hθ hθ1 => ?_⟩
  obtain ⟨q, -, h1, -⟩ := h u a b ha hb hu hE
  set e := (energy om J u (annulus a b)).toReal with he
  have he0 : 0 ≤ e := ENNReal.toReal_nonneg
  have hee : energy om J u (annulus a b) = ENNReal.ofReal e :=
    (ENNReal.ofReal_toReal (hE.trans ENNReal.ofReal_lt_top).ne).symm
  have h2 : ∀ z ∈ annulus (a / θ) (θ * b), ENNReal.ofReal (energyDensity om J u z) ≤
      ENNReal.ofReal (C ^ 2 * e) * ENNReal.ofReal ((a / ‖z‖ + ‖z‖ / b) / ‖z‖ ^ 2) := by
    intro z hz
    have hz0 : 0 < ‖z‖ := (div_nonneg ha hθ.le).trans_lt hz.1
    have hz1 : a < ‖z‖ * θ := (div_lt_iff₀ hθ).1 hz.1
    have h3 := (h1 z (norm_pos_iff.1 hz0) (by nlinarith) (by nlinarith [hz.2])).2
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hd : 0 ≤ energyDensity om J u z := hJ.isTame.energyDensity_nonneg u z
    have hm0 : 0 ≤ max (a / ‖z‖) (‖z‖ / b) := le_max_of_le_right (by positivity)
    have h4 := pow_le_pow_left₀ (by positivity) h3 2
    have h5 : (max (a / ‖z‖) (‖z‖ / b) ^ (1 / 2 : ℝ)) ^ 2 = max (a / ‖z‖) (‖z‖ / b) := by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hm0]
    rw [mul_pow, Real.sq_sqrt hd, mul_pow, mul_pow, Real.sq_sqrt he0, h5] at h4
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
    refine h4.trans (mul_le_mul_of_nonneg_left (max_le ?_ ?_) (by positivity))
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_left (by positivity)
  calc energy om J u (annulus (a / θ) (θ * b))
      ≤ ∫⁻ z in annulus (a / θ) (θ * b),
          ENNReal.ofReal (C ^ 2 * e) * ENNReal.ofReal ((a / ‖z‖ + ‖z‖ / b) / ‖z‖ ^ 2) :=
        setLIntegral_mono' (isOpen_annulus _ _).measurableSet h2
    _ ≤ ENNReal.ofReal (C ^ 2 * e) * ENNReal.ofReal (4 * Real.pi * θ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        exact lintegral_annulus_le ha hb hθ
    _ = _ := by
        rw [hee, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

end GWMemoir.General
