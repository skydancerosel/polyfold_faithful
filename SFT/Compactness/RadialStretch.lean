import SFT.Building.PubLim

/-!
# Diffeomorphisms from a punctured disc onto a half of a neck

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 4.4 and 4.5: the maps `φ_n` from the limit to the surfaces of the sequence are diffeomorphisms from a punctured disc onto the half
`√|c| < |w| < 1` of the neck `z w = c`, and near the boundary of the disc they are the identity.  The formulas are ours.

* `cutR`: a smooth function on `ℝ` which is `1` at `0` and `0` on `[1, ∞)`; `cutK` is larger than its derivative.
* `radR a r = r + a cutR (r / (K a))`: an increasing function with the value `a` at `0`, and the identity for `r ≥ K a`.
* **`stretch a τ ζ z`**: the map which sends `|z|` to `radR a |z|` and turns `z` by the angle `τ cutR (|z| / ζ)`.
* `stretch_injOn`, `exists_stretch_eq`: a bijection from `z ≠ 0` onto `|w| > a`; `contDiffAt_stretch`, `injective_fderiv_stretch`: it is smooth and immersive.
* `rayLim_stretch`, `rayLim_dirOf_stretch`: the limits along the rays; `tendsto_stretch`, `tendsto_dirOf_stretch`: the limits for `a → 0`, `τ → 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped ContDiff

noncomputable section

namespace SFT.Compactness

/-! ## 1. The radius -/

/-- A smooth function with the value `1` at `0` and `0` on `[1, ∞)`. -/
def cutR (t : ℝ) : ℝ := Real.smoothTransition (1 - t)

theorem cutR_zero : cutR 0 = 1 := by rw [cutR, sub_zero]; exact Real.smoothTransition.one

theorem cutR_of_ge {t : ℝ} (h : 1 ≤ t) : cutR t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)

theorem cutR_of_le {t : ℝ} (h : t ≤ 0) : cutR t = 1 := Real.smoothTransition.one_of_one_le (by linarith)

theorem cutR_nonneg (t : ℝ) : 0 ≤ cutR t := Real.smoothTransition.nonneg _

theorem cutR_le_one (t : ℝ) : cutR t ≤ 1 := Real.smoothTransition.le_one _

theorem contDiff_cutR : ContDiff ℝ ∞ cutR := Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem exists_cutK : ∃ K : ℝ, 0 < K ∧ ∀ t, |deriv cutR t| < K := by
  have hc : Continuous (deriv cutR) := contDiff_cutR.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hc.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨C + 1, by linarith, fun t => ?_⟩
  by_cases h : t ∈ Icc (0 : ℝ) 1
  · have := hC t h; rw [Real.norm_eq_abs] at this; linarith
  · have h1 : deriv cutR t = 0 := by
      rcases not_and_or.1 h with h | h
      · have e : cutR =ᶠ[𝓝 t] fun _ => 1 := (gt_mem_nhds (not_le.1 h)).mono fun s hs => cutR_of_le (le_of_lt hs)
        rw [e.deriv_eq, deriv_const]
      · have e : cutR =ᶠ[𝓝 t] fun _ => 0 := (lt_mem_nhds (not_le.1 h)).mono fun s hs => cutR_of_ge (le_of_lt hs)
        rw [e.deriv_eq, deriv_const]
    rw [h1, abs_zero]; linarith

/-- A constant which is larger than the derivative of `cutR`. -/
def cutK : ℝ := exists_cutK.choose

theorem cutK_pos : 0 < cutK := exists_cutK.choose_spec.1

theorem abs_deriv_cutR_lt (t : ℝ) : |deriv cutR t| < cutK := exists_cutK.choose_spec.2 t

/-- **The radius**: `a` at `0`, and the identity for `r ≥ K a`. -/
def radR (a r : ℝ) : ℝ := r + a * cutR (r / (cutK * a))

theorem radR_zero_left (r : ℝ) : radR 0 r = r := by simp [radR]

theorem radR_zero (a : ℝ) : radR a 0 = a := by simp [radR, cutR_zero]

theorem contDiff_radR (a : ℝ) : ContDiff ℝ ∞ (radR a) := contDiff_id.add (contDiff_const.mul (contDiff_cutR.comp (contDiff_id.div_const _)))

variable {a : ℝ}

theorem radR_of_ge (ha : 0 ≤ a) {r : ℝ} (h : cutK * a ≤ r) : radR a r = r := by
  rcases ha.eq_or_lt with rfl | ha
  · exact radR_zero_left r
  · rw [radR, cutR_of_ge ((one_le_div (mul_pos cutK_pos ha)).2 h), mul_zero, add_zero]

theorem le_radR (ha : 0 ≤ a) (r : ℝ) : r ≤ radR a r := le_add_of_nonneg_right (mul_nonneg ha (cutR_nonneg _))

theorem radR_le (ha : 0 ≤ a) (r : ℝ) : radR a r ≤ r + a := by
  have := mul_le_of_le_one_right ha (cutR_le_one (r / (cutK * a)))
  rw [radR]; linarith

theorem deriv_radR_pos (ha : 0 ≤ a) (r : ℝ) : 0 < deriv (radR a) r := by
  rcases ha.eq_or_lt with rfl | ha
  · have : radR 0 = id := funext radR_zero_left
    rw [this, deriv_id]; exact one_pos
  · have h1 : HasDerivAt cutR (deriv cutR (r / (cutK * a))) (r / (cutK * a)) := (contDiff_cutR.differentiable (by simp) _).hasDerivAt
    have h2 : HasDerivAt (radR a) (1 + a * (deriv cutR (r / (cutK * a)) * (1 / (cutK * a)))) r := by
      have h0 : HasDerivAt (fun r => cutR (r / (cutK * a))) (deriv cutR (r / (cutK * a)) * (1 / (cutK * a))) r := HasDerivAt.comp (h := fun r => r / (cutK * a)) r h1 ((hasDerivAt_id' r).div_const _)
      exact (hasDerivAt_id' r).add (h0.const_mul a)
    have hK := cutK_pos
    have h3 := (abs_lt.1 (abs_deriv_cutR_lt (r / (cutK * a)))).1
    have h4 : a * (deriv cutR (r / (cutK * a)) * (1 / (cutK * a))) = deriv cutR (r / (cutK * a)) / cutK := by field_simp
    rw [h2.deriv, h4]
    have h5 : -1 < deriv cutR (r / (cutK * a)) / cutK := by rw [lt_div_iff₀ hK]; linarith
    linarith

theorem strictMono_radR (ha : 0 ≤ a) : StrictMono (radR a) := strictMono_of_deriv_pos (deriv_radR_pos ha)

theorem lt_radR (ha : 0 ≤ a) {r : ℝ} (hr : 0 < r) : a < radR a r := by
  have := strictMono_radR ha hr; rwa [radR_zero] at this

theorem radR_pos (ha : 0 ≤ a) {r : ℝ} (hr : 0 < r) : 0 < radR a r := ha.trans_lt (lt_radR ha hr)

theorem exists_radR_eq (ha : 0 ≤ a) {ρ : ℝ} (hρ : a < ρ) : ∃ r, 0 < r ∧ radR a r = ρ := by
  have h1 := intermediate_value_Icc (ha.trans hρ.le) ((contDiff_radR a).continuous.continuousOn (s := Icc 0 ρ))
  obtain ⟨r, hr, h2⟩ := h1 ⟨by rw [radR_zero]; exact hρ.le, le_radR ha ρ⟩
  refine ⟨r, hr.1.lt_of_ne ?_, h2⟩
  rintro rfl
  rw [radR_zero] at h2; exact hρ.ne h2

/-! ## 2. The map -/

/-- The factor: a number of norm `1` times the ratio of the radii. -/
def stretchG (a τ ζ r : ℝ) : ℂ := Complex.exp ((τ * cutR (r / ζ) : ℝ) * Complex.I) * ((radR a r / r : ℝ) : ℂ)

/-- **The map** `z ↦ z g(|z|)`: it maps `|z|` to `radR a |z|`, and turns `z` by the angle `τ cutR (|z| / ζ)`. -/
def stretch (a τ ζ : ℝ) (z : ℂ) : ℂ := stretchG a τ ζ ‖z‖ * z

variable {τ ζ : ℝ} {z w : ℂ}

theorem norm_stretchG (ha : 0 ≤ a) {r : ℝ} (hr : 0 < r) : ‖stretchG a τ ζ r‖ = radR a r / r := by
  rw [stretchG, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (div_pos (radR_pos ha hr) hr).le]

theorem stretchG_ne (ha : 0 ≤ a) {r : ℝ} (hr : 0 < r) : stretchG a τ ζ r ≠ 0 := norm_pos_iff.1 (by rw [norm_stretchG ha hr]; exact div_pos (radR_pos ha hr) hr)

theorem norm_stretch (ha : 0 ≤ a) (hz : z ≠ 0) : ‖stretch a τ ζ z‖ = radR a ‖z‖ := by
  have h := norm_pos_iff.2 hz
  rw [stretch, norm_mul, norm_stretchG ha h, div_mul_cancel₀ _ h.ne']

theorem lt_norm_stretch (ha : 0 ≤ a) (hz : z ≠ 0) : a < ‖stretch a τ ζ z‖ := by rw [norm_stretch ha hz]; exact lt_radR ha (norm_pos_iff.2 hz)

theorem stretch_ne (ha : 0 ≤ a) (hz : z ≠ 0) : stretch a τ ζ z ≠ 0 := norm_pos_iff.1 (ha.trans_lt (lt_norm_stretch ha hz))

@[simp] theorem stretch_zero : stretch a τ ζ 0 = 0 := mul_zero _

/-- The map is the identity for `|z| ≥ K a`, `|z| ≥ ζ`. -/
theorem stretch_of_ge (ha : 0 ≤ a) (hζ : 0 < ζ) (h1 : cutK * a ≤ ‖z‖) (h2 : ζ ≤ ‖z‖) : stretch a τ ζ z = z := by
  have h := hζ.trans_le h2
  rw [stretch, stretchG, cutR_of_ge ((one_le_div hζ).2 h2), radR_of_ge ha h1, div_self h.ne']; simp

/-- The closed unit disc is mapped to itself. -/
theorem norm_stretch_le_one (ha : 0 ≤ a) (h1 : cutK * a ≤ 1) (hz : ‖z‖ ≤ 1) : ‖stretch a τ ζ z‖ ≤ 1 := by
  by_cases h : z = 0
  · rw [h, stretch_zero, norm_zero]; exact zero_le_one
  · rw [norm_stretch ha h]; exact ((strictMono_radR ha).monotone hz).trans (radR_of_ge ha h1).le

theorem stretch_injOn (ha : 0 ≤ a) (hz : z ≠ 0) (hw : w ≠ 0) (h : stretch a τ ζ z = stretch a τ ζ w) : z = w := by
  have h1 : ‖z‖ = ‖w‖ := (strictMono_radR ha).injective (by rw [← norm_stretch (τ := τ) (ζ := ζ) ha hz, ← norm_stretch (τ := τ) (ζ := ζ) ha hw, h])
  rw [stretch, stretch, h1] at h
  exact mul_left_cancel₀ (stretchG_ne ha (norm_pos_iff.2 hw)) h

theorem exists_stretch_eq (ha : 0 ≤ a) (hw : a < ‖w‖) : ∃ z, z ≠ 0 ∧ stretch a τ ζ z = w := by
  obtain ⟨r, hr, h1⟩ := exists_radR_eq ha hw
  have hw0 : ‖w‖ ≠ 0 := (ha.trans_lt hw).ne'
  have h2 : ‖w / stretchG a τ ζ r‖ = r := by
    rw [norm_div, norm_stretchG ha hr, h1]; field_simp
  refine ⟨w / stretchG a τ ζ r, norm_pos_iff.1 (by rw [h2]; exact hr), ?_⟩
  rw [stretch, h2, mul_div_cancel₀ _ (stretchG_ne ha hr)]

theorem contDiffAt_stretchG {r : ℝ} (hr : r ≠ 0) : ContDiffAt ℝ ∞ (stretchG a τ ζ) r := by
  have h1 : ContDiffAt ℝ ∞ (fun r : ℝ => τ * cutR (r / ζ)) r := (contDiff_const.mul (contDiff_cutR.comp (contDiff_id.div_const _))).contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun r : ℝ => radR a r / r) r := (contDiff_radR a).contDiffAt.div contDiffAt_id hr
  exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp r h1).mul contDiffAt_const).cexp.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp r h2)

theorem contDiffAt_stretch (hz : z ≠ 0) : ContDiffAt ℝ ∞ (stretch a τ ζ) z :=
  ((contDiffAt_stretchG (norm_ne_zero_iff.2 hz)).comp z (contDiffAt_norm ℝ hz)).mul contDiffAt_id

/-- **The map is immersive.** -/
theorem injective_fderiv_stretch (ha : 0 ≤ a) (hz : z ≠ 0) : Injective (fderiv ℝ (stretch a τ ζ) z) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hS := ((contDiffAt_stretch (a := a) (τ := τ) (ζ := ζ) hz).differentiableAt (by simp)).hasFDerivAt
  have hN := ((contDiffAt_norm ℝ (n := ∞) hz).differentiableAt (by simp)).hasFDerivAt
  have hG := ((contDiffAt_stretchG (a := a) (τ := τ) (ζ := ζ) (norm_ne_zero_iff.2 hz)).differentiableAt (by simp)).hasDerivAt
  -- the derivative of the norm
  have h1 : fderiv ℝ (fun z : ℂ => ‖z‖) z v = 0 := by
    have hN' := ((contDiffAt_norm ℝ (n := ∞) (stretch_ne (τ := τ) (ζ := ζ) ha hz)).differentiableAt (by simp)).hasFDerivAt
    have hr := ((contDiff_radR a).differentiable (by simp) ‖z‖).hasDerivAt
    have e1 := hN'.comp z hS
    have e2 := hr.comp_hasFDerivAt z hN
    have e3 : ((fun z : ℂ => ‖z‖) ∘ stretch a τ ζ) =ᶠ[𝓝 z] (radR a ∘ fun z : ℂ => ‖z‖) := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw using norm_stretch ha hw
    have e4 := congrArg (fun L => L v) (e1.unique (e2.congr_of_eventuallyEq e3))
    simp only [ContinuousLinearMap.comp_apply, hv, map_zero, smul_apply, smul_eq_mul] at e4
    exact (mul_eq_zero.1 e4.symm).resolve_left (deriv_radR_pos ha _).ne'
  have hG' : HasFDerivAt (stretchG a τ ζ ∘ fun z : ℂ => ‖z‖) _ z := hG.hasFDerivAt.comp z hN
  have hI : HasFDerivAt (id : ℂ → ℂ) (ContinuousLinearMap.id ℝ ℂ) z := hasFDerivAt_id z
  have h0 := hG'.mul hI
  have e0 : ((stretchG a τ ζ ∘ fun z : ℂ => ‖z‖) * id : ℂ → ℂ) = stretch a τ ζ := rfl
  rw [e0] at h0
  have h2 := h0.unique hS
  have h3 := congrArg (fun L => L v) h2
  simp only [add_apply, smul_apply, comp_apply, ContinuousLinearMap.comp_apply, h1, hv, map_zero, smul_zero, add_zero] at h3
  have h4 : stretchG a τ ζ ‖z‖ * v = 0 := by simpa [h1] using h3
  exact (mul_eq_zero.1 h4).resolve_left (stretchG_ne ha (norm_pos_iff.2 hz))

/-! ## 3. Limits along the rays -/

theorem dirOf_stretch (ha : 0 ≤ a) (hz : z ≠ 0) : dirOf (stretch a τ ζ z) = Complex.exp ((τ * cutR (‖z‖ / ζ) : ℝ) * Complex.I) * dirOf z := by
  have h := norm_pos_iff.2 hz
  have h1 : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  have h2 : ((radR a ‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (radR_pos ha h).ne'
  rw [dirOf, dirOf, norm_stretch ha hz, stretch, stretchG]
  push_cast
  field_simp

theorem stretch_mul {ρ : ℝ} (hρ : 0 < ρ) (θ : Circle) : stretch a τ ζ ((ρ : ℂ) * θ) = Complex.exp ((τ * cutR (ρ / ζ) : ℝ) * Complex.I) * (radR a ρ : ℂ) * θ := by
  have h1 : ((ρ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have h2 : ‖(ρ : ℂ) * θ‖ = ρ := by rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  rw [stretch, h2, stretchG]
  push_cast
  field_simp

/-- **The boundary values**: `z g(|z|) → a e^{iτ} θ` for `z → 0` along `θ`. -/
theorem rayLim_stretch : RayLim (stretch a τ ζ) fun θ => (a : ℂ) * (Circle.exp τ * θ : Circle) := fun θ => by
  have h1 : ContinuousAt (fun p : ℝ × Circle => Complex.exp ((τ * cutR (p.1 / ζ) : ℝ) * Complex.I) * (radR a p.1 : ℂ) * p.2) (0, θ) := by
    have e1 : Continuous fun p : ℝ × Circle => cutR (p.1 / ζ) := contDiff_cutR.continuous.comp (continuous_fst.div_const _)
    have e2 : Continuous fun p : ℝ × Circle => radR a p.1 := (contDiff_radR a).continuous.comp continuous_fst
    have e3 : Continuous fun p : ℝ × Circle => (p.2 : ℂ) := continuous_subtype_val.comp continuous_snd
    exact Continuous.continuousAt (by fun_prop)
  have h2 := h1.tendsto
  rw [nhds_prod_eq] at h2
  simp only [zero_div, cutR_zero, radR_zero, mul_one] at h2
  have h3 : Complex.exp ((τ : ℂ) * Complex.I) * (a : ℂ) * θ = (a : ℂ) * ((Circle.exp τ * θ : Circle) : ℂ) := by rw [Circle.coe_mul, Circle.coe_exp]; ring
  rw [h3] at h2
  refine (h2.mono_left (prod_mono nhdsWithin_le_nhds le_rfl)).congr' ?_
  filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin] with p hp using (stretch_mul hp p.2).symm

/-- **The boundary values of the directions.** -/
theorem rayLim_dirOf_stretch (ha : 0 ≤ a) : RayLim (fun z => dirOf (stretch a τ ζ z)) fun θ => ((Circle.exp τ * θ : Circle) : ℂ) := fun θ => by
  have h1 : ContinuousAt (fun p : ℝ × Circle => Complex.exp ((τ * cutR (p.1 / ζ) : ℝ) * Complex.I) * p.2) (0, θ) := by
    have e1 : Continuous fun p : ℝ × Circle => cutR (p.1 / ζ) := contDiff_cutR.continuous.comp (continuous_fst.div_const _)
    have e3 : Continuous fun p : ℝ × Circle => (p.2 : ℂ) := continuous_subtype_val.comp continuous_snd
    exact Continuous.continuousAt (by fun_prop)
  have h2 := h1.tendsto
  rw [nhds_prod_eq] at h2
  simp only [zero_div, cutR_zero, mul_one] at h2
  have h3 : Complex.exp ((τ : ℂ) * Complex.I) * θ = ((Circle.exp τ * θ : Circle) : ℂ) := by rw [Circle.coe_mul, Circle.coe_exp]
  rw [h3] at h2
  refine (h2.mono_left (prod_mono nhdsWithin_le_nhds le_rfl)).congr' ?_
  filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin] with p hp
  have hp0 : ((p.1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hp)
  have hn : ‖(p.1 : ℂ) * p.2‖ = p.1 := by rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hp)]
  rw [dirOf_stretch ha (mul_ne_zero hp0 (Circle.coe_ne_zero _)), hn, dirOf_mul hp]

section Seq

variable {ι : Type*} {l : Filter ι} {α σ δ : ι → ℝ}

/-- `z g_n(|z|) → 0` for `a_n → 0`, `z → 0`. -/
theorem tendsto_stretch (hα : ∀ i, 0 ≤ α i) (hα0 : Tendsto α l (𝓝 0)) : Tendsto (fun p : ι × ℂ => stretch (α p.1) (σ p.1) (δ p.1) p.2) (l ×ˢ 𝓝 0) (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (g := fun p : ι × ℂ => ‖p.2‖ + α p.1) (fun p => ?_) ?_)
  · by_cases h : p.2 = 0
    · rw [h, stretch_zero, norm_zero]; exact add_nonneg le_rfl (hα _)
    · rw [norm_stretch (hα _) h]; exact radR_le (hα _) _
  · have h1 : Tendsto (fun p : ι × ℂ => ‖p.2‖) (l ×ˢ 𝓝 0) (𝓝 ‖(0 : ℂ)‖) := (continuous_norm.tendsto 0).comp tendsto_snd
    simpa using h1.add (hα0.comp tendsto_fst)

/-- The direction does not change in the limit, if `τ_n → 0`. -/
theorem tendsto_dirOf_stretch (hα : ∀ i, 0 ≤ α i) (hσ : Tendsto σ l (𝓝 0)) {F : Filter (ι × ℂ)} (hF : Tendsto Prod.fst F l) (hF0 : ∀ᶠ p in F, p.2 ≠ 0) {θ : ℂ} (h : Tendsto (fun p : ι × ℂ => dirOf p.2) F (𝓝 θ)) :
    Tendsto (fun p : ι × ℂ => dirOf (stretch (α p.1) (σ p.1) (δ p.1) p.2)) F (𝓝 θ) := by
  have h1 : Tendsto (fun p : ι × ℂ => σ p.1 * cutR (‖p.2‖ / δ p.1)) F (𝓝 0) := by
    refine squeeze_zero_norm (a := fun p => |σ p.1|) (fun p => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cutR_nonneg _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (cutR_le_one _)
    · simpa using (hσ.comp hF).abs
  have h2 : Tendsto (fun p : ι × ℂ => Complex.exp ((σ p.1 * cutR (‖p.2‖ / δ p.1) : ℝ) * Complex.I)) F (𝓝 1) := by
    have h3 : Continuous fun x : ℝ => Complex.exp (x * Complex.I) := by fun_prop
    have h4 := (h3.tendsto 0).comp h1
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h4
    exact h4
  have h5 := h2.mul h
  rw [one_mul] at h5
  exact h5.congr' (hF0.mono fun p hp => (dirOf_stretch (hα _) hp).symm)

end Seq

end SFT.Compactness
