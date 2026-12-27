import SFT.Building.NeckSphere
import SFT.Building.InjectiveLimits
import SFT.Building.TrivialCylinder

/-!
# Coordinates on a neck

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory* (arXiv math/0308183), Sections 4.4 and 4.5.

* `exists_side_coord`: let `P : ℂ → Y` be a holomorphic parametrization of a sphere without one point `q`, and let `φ` be an injective holomorphic map from `{η < |ζ|} ∪ {∞}` to the sphere with `φ(∞) = q` and `P(0)` not in the image.
  Then `φ(ζ) = P(H(ζ) / l)` with `|H(ζ) - ζ| ≤ C η` for `|ζ| > C η`, with a universal constant `C`.
* **`RawSides.curve_coords`**: both sides converge to the same closed curve.  Then there are holomorphic charts `V_0`, `V_1` with `V_0⁻¹(z) = V_1⁻¹(c / z)`, in which the maps `f_0`, `f_1` are near the identity.
* **`RawSides.node_coords`**: one side converges to a point `y`.  Then there is a holomorphic chart `V` with `V(y) = 0` in which `f_0` is near the identity.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.General.NeckSystem

noncomputable section

namespace SFT

/-! ## 1. Functions of one variable -/

/-- The inverse of a function with a simple zero. -/
theorem exists_inv_bound {k : ℂ → ℂ} (hk : AnalyticAt ℂ k 0) (h0 : k 0 = 0) (hd : deriv k 0 ≠ 0) :
    ∃ M δ : ℝ, 0 < δ ∧ ∀ w : ℂ, w ≠ 0 → ‖w‖ < δ → k w ≠ 0 ∧ ‖(k w)⁻¹ - (deriv k 0 * w)⁻¹‖ ≤ M := by
  obtain ⟨p, hp⟩ := hk
  have h1 : AnalyticAt ℂ (dslope k 0) 0 := ⟨_, hp.has_fpower_series_dslope_fslope⟩
  obtain ⟨p1, hp1⟩ := h1
  have h2 : AnalyticAt ℂ (dslope (dslope k 0) 0) 0 := ⟨_, hp1.has_fpower_series_dslope_fslope⟩
  have e0 : dslope k 0 0 = deriv k 0 := dslope_same _ _
  have h3 : ContinuousAt (fun w => -(dslope (dslope k 0) 0 w) / (deriv k 0 * dslope k 0 w)) 0 :=
    h2.continuousAt.neg.div (continuousAt_const.mul hp1.analyticAt.continuousAt) (by rw [e0]; exact mul_ne_zero hd hd)
  obtain ⟨M, h4⟩ : ∃ M : ℝ, ∀ᶠ w in 𝓝 (0 : ℂ), ‖-(dslope (dslope k 0) 0 w) / (deriv k 0 * dslope k 0 w)‖ < M := ⟨_, h3.norm.eventually_lt_const (lt_add_one _)⟩
  have h5 : ∀ᶠ w in 𝓝 (0 : ℂ), dslope k 0 w ≠ 0 := hp1.analyticAt.continuousAt.eventually_ne (by rw [e0]; exact hd)
  obtain ⟨δ, hδ, h6⟩ := Metric.eventually_nhds_iff.1 (h4.and h5)
  refine ⟨M, δ, hδ, fun w hw hwδ => ?_⟩
  obtain ⟨h7, h8⟩ := h6 (by rwa [dist_zero_right])
  have e1 : k w = w * dslope k 0 w := by
    have := sub_smul_dslope k 0 w
    rw [h0, sub_zero, sub_zero, smul_eq_mul] at this; exact this.symm
  have e2 : dslope k 0 w - deriv k 0 = w * dslope (dslope k 0) 0 w := by
    have := sub_smul_dslope (dslope k 0) 0 w
    rw [e0, sub_zero, smul_eq_mul] at this; exact this.symm
  refine ⟨by rw [e1]; exact mul_ne_zero hw h8, le_of_eq_of_le (congrArg norm ?_) h7.le⟩
  rw [e1]
  field_simp
  linear_combination -e2

theorem isPreconnected_exterior {R : ℝ} (hR : 0 ≤ R) : IsPreconnected {z : ℂ | R < ‖z‖} := by
  have h1 : IsPreconnected (Ioi R ×ˢ sphere (0 : ℂ) 1) := (convex_Ioi R).isPreconnected.prod (isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 1)
  have h2 := h1.image (fun p : ℝ × ℂ => (p.1 : ℂ) * p.2) (by fun_prop)
  convert h2 using 1
  ext z
  constructor
  · intro hz
    have hz : R < ‖z‖ := hz
    have h0 : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (hR.trans_lt hz).ne'
    refine ⟨(‖z‖, z / ‖z‖), ⟨hz, ?_⟩, mul_div_cancel₀ _ h0⟩
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm, div_self (hR.trans_lt hz).ne']
  · rintro ⟨⟨ρ, w⟩, ⟨hρ, hw⟩, rfl⟩
    have hρ : R < ρ := hρ
    change R < _
    rw [norm_mul, mem_sphere_zero_iff_norm.1 hw, mul_one, Complex.norm_real, Real.norm_of_nonneg (hR.trans hρ.le)]
    exact hρ

/-- **An injective holomorphic function near the identity on an exterior domain is onto a smaller one.** -/
theorem exists_eq_of_near {H : ℂ → ℂ} {κ δ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 ≤ δ) (hH : ∀ ζ : ℂ, κ < ‖ζ‖ → AnalyticAt ℂ H ζ) (hi : InjOn H {ζ | κ < ‖ζ‖}) (hn : ∀ ζ : ℂ, κ < ‖ζ‖ → ‖H ζ - ζ‖ ≤ δ)
    {ξ : ℂ} (hξ : κ + δ < ‖ξ‖) : ∃ ζ, κ < ‖ζ‖ ∧ H ζ = ξ := by
  have hO : IsOpen {ζ : ℂ | κ < ‖ζ‖} := isOpen_lt continuous_const continuous_norm
  have hop : IsOpen (H '' {ζ | κ < ‖ζ‖}) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨ζ, hζ, rfl⟩
    have h1 := (hH ζ hζ).hasStrictDerivAt.map_nhds_eq (areaQ_deriv_ne_zero (hH ζ hζ) (hO.mem_nhds hζ) hi)
    rw [← h1]; exact image_mem_map (hO.mem_nhds hζ)
  have hS := isPreconnected_exterior (R := κ + δ) (by linarith)
  have hsub : {z : ℂ | κ + δ < ‖z‖} ⊆ H '' {ζ | κ < ‖ζ‖} := by
    refine hS.subset_of_closure_inter_subset hop ?_ ?_
    · refine ⟨H ((κ + 2 * δ + 1 : ℝ) : ℂ), ?_, mem_image_of_mem _ ?_⟩
      · have h1 : ‖((κ + 2 * δ + 1 : ℝ) : ℂ)‖ = κ + 2 * δ + 1 := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        have h2 := hn ((κ + 2 * δ + 1 : ℝ) : ℂ) (by rw [h1]; linarith)
        have h3 := norm_sub_norm_le ((κ + 2 * δ + 1 : ℝ) : ℂ) (H ((κ + 2 * δ + 1 : ℝ) : ℂ))
        rw [norm_sub_rev, h1] at h3
        change κ + δ < _
        linarith
      · change κ < _
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    · rintro z ⟨hz, hzS⟩
      have hzS : κ + δ < ‖z‖ := hzS
      obtain ⟨u, hu, hul⟩ := mem_closure_iff_seq_limit.1 hz
      choose ζ hζ hζu using hu
      have hb : ∀ᶠ n in atTop, ζ n ∈ closedBall (0 : ℂ) (‖z‖ + 1 + δ) := by
        filter_upwards [hul.norm.eventually_lt_const (lt_add_one _)] with n hn'
        have h2 := hn _ (hζ n)
        have h3 := norm_sub_norm_le (ζ n) (H (ζ n))
        rw [norm_sub_rev, hζu] at h3
        rw [hζu] at h2
        rw [mem_closedBall_zero_iff]; linarith
      obtain ⟨ζ₀, -, σ, hσ, hσl⟩ := (isCompact_closedBall (0 : ℂ) (‖z‖ + 1 + δ)).tendsto_subseq' hb.frequently
      have h4 : ‖z - ζ₀‖ ≤ δ := by
        refine le_of_tendsto ((hul.comp hσ.tendsto_atTop).sub hσl).norm (Eventually.of_forall fun n => ?_)
        have h2 := hn _ (hζ (σ n))
        rw [hζu] at h2; exact h2
      have h5 : κ < ‖ζ₀‖ := by have := norm_sub_norm_le z ζ₀; linarith
      refine ⟨ζ₀, h5, tendsto_nhds_unique ((hH ζ₀ h5).continuousAt.tendsto.comp hσl) ?_⟩
      exact (hul.comp hσ.tendsto_atTop).congr fun n => (hζu _).symm
  exact hsub hξ

/-- The constant of the bound for injective functions on exterior domains. -/
def extC : ℝ := exists_injective_exterior_bound.choose

theorem one_le_extC : 1 ≤ extC := exists_injective_exterior_bound.choose_spec.1

/-! ## 2. A side in the coordinate of a sphere -/

variable {m : ℕ}

/-- **A side in the coordinate of a sphere.** -/
theorem exists_side_coord {Y : NodalSurface m} {φ I P Q : ℂ → Y.S} {η : ℝ} (hη : 0 < η) (hP : ∀ ξ, HolInto Y P ξ) (hPi : Injective P) (hQ : HolInto Y Q 0) (hQP : ∀ w, w ≠ 0 → Q w = P w⁻¹) (hQ0 : ∀ ξ, P ξ ≠ Q 0)
    (hI : HolInto Y I 0) (hI0 : I 0 = Q 0) (hφI : ∀ ζ : ℂ, 3 < ‖ζ‖ → φ ζ = I (3 / ζ)) (hφ : ∀ ζ, η < ‖ζ‖ → HolInto Y φ ζ) (hφi : ∀ ζ ζ', η < ‖ζ‖ → η < ‖ζ'‖ → φ ζ = φ ζ' → ζ = ζ')
    (hφP : ∀ ζ, η < ‖ζ‖ → ∃ ξ, ξ ≠ 0 ∧ P ξ = φ ζ) :
    ∃ (l : ℂ) (H : ℂ → ℂ), l ≠ 0 ∧ (∀ ζ, η < ‖ζ‖ → P (H ζ / l) = φ ζ) ∧ (∀ ζ, extC * η < ‖ζ‖ → ‖H ζ - ζ‖ ≤ extC * η) ∧ ∀ ξ, 2 * (extC * η) < ‖ξ‖ → ∃ ζ, extC * η < ‖ζ‖ ∧ H ζ = ξ := by
  have hC := one_le_extC
  obtain ⟨p, hp, -, hps, -, hpi⟩ := exists_holChart_of_injOn (X := Y) isOpen_univ (fun ξ _ => hP ξ) hPi.injOn
  -- the function `H` without the factor
  let H₀ : ℂ → ℂ := fun ζ => p (φ ζ)
  have hH₀ : ∀ ζ, η < ‖ζ‖ → H₀ ζ ≠ 0 ∧ P (H₀ ζ) = φ ζ := fun ζ hζ => by
    obtain ⟨ξ, h1, h2⟩ := hφP ζ hζ
    have h3 : H₀ ζ = ξ := by change p (φ ζ) = ξ; rw [← h2]; exact hpi ξ (mem_univ _)
    rw [h3]; exact ⟨h1, h2⟩
  have hH₀a : ∀ ζ, η < ‖ζ‖ → AnalyticAt ℂ H₀ ζ := fun ζ hζ => (hφ ζ hζ).read hp (by rw [hps, ← (hH₀ ζ hζ).2]; exact mem_image_of_mem _ (mem_univ _))
  have hH₀i : ∀ ζ ζ', η < ‖ζ‖ → η < ‖ζ'‖ → H₀ ζ = H₀ ζ' → ζ = ζ' := fun ζ ζ' h h' he => hφi ζ ζ' h h' (by rw [← (hH₀ ζ h).2, ← (hH₀ ζ' h').2, he])
  -- the coordinate near `∞`
  have hQi : Injective Q := fun w w' h => by
    by_cases a : w = 0 <;> by_cases a' : w' = 0
    · rw [a, a']
    · rw [a, hQP w' a'] at h; exact absurd h.symm (hQ0 _)
    · rw [a', hQP w a] at h; exact absurd h (hQ0 _)
    · rw [hQP w a, hQP w' a'] at h; exact inv_injective (hPi h)
  obtain ⟨ρ, hρ, hQρ⟩ := Metric.eventually_nhds_iff.1 hQ.eventually
  obtain ⟨q, hq, hqt, hqs, hqy, hqi⟩ := exists_holChart_of_injOn (X := Y) (O := ball 0 ρ) isOpen_ball (fun w hw => hQρ hw) hQi.injOn
  have hIs : I 0 ∈ q.source := by rw [hqs, hI0]; exact mem_image_of_mem _ (mem_ball_self hρ)
  let k : ℂ → ℂ := fun w => q (I w)
  have hk : AnalyticAt ℂ k 0 := hI.read hq hIs
  have hk0 : k 0 = 0 := by change q (I 0) = 0; rw [hI0]; exact hqi 0 (mem_ball_self hρ)
  obtain ⟨ρ', hρ', hIρ⟩ := Metric.eventually_nhds_iff.1 (hI.1.eventually (q.open_source.mem_nhds hIs))
  have hkI : ∀ w, ‖w‖ < ρ' → Q (k w) = I w := fun w hw => by
    rw [← hqy]; exact q.left_inv (hIρ (by rwa [dist_zero_right]))
  let τ := min ρ' (min 1 (3 / η))
  have hτ : 0 < τ := by positivity
  have hw3 : ∀ w : ℂ, w ≠ 0 → ‖w‖ < τ → 3 < ‖3 / w‖ ∧ η < ‖3 / w‖ ∧ 3 / (3 / w) = w := fun w h0 h => by
    have h1 := norm_pos_iff.2 h0
    have h2 := (lt_min_iff.1 (lt_min_iff.1 h).2)
    rw [norm_div, Complex.norm_ofNat]
    refine ⟨by rw [lt_div_iff₀ h1]; linarith [h2.1], ?_, div_div_cancel₀ (by norm_num)⟩
    have := h2.2
    rw [lt_div_iff₀ hη] at this
    rw [lt_div_iff₀ h1]; linarith
  have hkH : ∀ w : ℂ, w ≠ 0 → ‖w‖ < τ → k w ≠ 0 ∧ H₀ (3 / w) = (k w)⁻¹ := fun w h0 h => by
    obtain ⟨a1, a2, a3⟩ := hw3 w h0 h
    have b1 := hkI w (lt_min_iff.1 h).1
    have b2 : φ (3 / w) = I w := by rw [hφI _ a1, a3]
    have b3 : k w ≠ 0 := fun h1 => by
      rw [h1, ← b2, ← (hH₀ _ a2).2] at b1
      exact hQ0 _ b1.symm
    refine ⟨b3, hPi ?_⟩
    rw [(hH₀ _ a2).2, b2, ← b1, hQP _ b3]
  have hki : InjOn k (ball 0 τ) := fun w hw w' hw' h => by
    have hw := mem_ball_zero_iff.1 hw
    have hw' := mem_ball_zero_iff.1 hw'
    by_cases a : w = 0 <;> by_cases a' : w' = 0
    · rw [a, a']
    · rw [a, hk0] at h; exact absurd h.symm (hkH w' a' hw').1
    · rw [a', hk0] at h; exact absurd h (hkH w a hw).1
    · have h1 := hH₀i _ _ (hw3 w a hw).2.1 (hw3 w' a' hw').2.1 (by rw [(hkH w a hw).2, (hkH w' a' hw').2, h])
      rw [← (hw3 w a hw).2.2, ← (hw3 w' a' hw').2.2, h1]
  have hd : deriv k 0 ≠ 0 := areaQ_deriv_ne_zero hk (ball_mem_nhds 0 hτ) hki
  obtain ⟨M, δ, hδ, hM⟩ := exists_inv_bound hk hk0 hd
  -- the factor
  let l : ℂ := 3 * deriv k 0
  have hl : l ≠ 0 := mul_ne_zero (by norm_num) hd
  have hfar : ∃ M r : ℝ, ∀ z, r < ‖z‖ → ‖l * H₀ z - z‖ ≤ M := by
    refine ⟨‖l‖ * M, max 0 (3 / min δ τ), fun z hz => ?_⟩
    have hz0 : 0 < ‖z‖ := (le_max_left _ _).trans_lt hz
    have hz' : z ≠ 0 := norm_pos_iff.1 hz0
    have hmin : 0 < min δ τ := lt_min hδ hτ
    have hz1 : 3 / min δ τ < ‖z‖ := (le_max_right _ _).trans_lt hz
    have h1 : ‖3 / z‖ < min δ τ := by
      rw [norm_div, Complex.norm_ofNat, div_lt_iff₀ hz0]
      rw [div_lt_iff₀ hmin] at hz1; linarith
    have h2 : 3 / z ≠ 0 := div_ne_zero (by norm_num) hz'
    have h3 := (hM _ h2 (lt_min_iff.1 h1).1).2
    have h4 := (hkH _ h2 (lt_min_iff.1 h1).2).2
    rw [div_div_cancel₀ (by norm_num : (3 : ℂ) ≠ 0)] at h4
    have h5 : l * H₀ z - z = l * ((k (3 / z))⁻¹ - (deriv k 0 * (3 / z))⁻¹) := by
      rw [h4, mul_sub]
      congr 1
      change z = 3 * deriv k 0 * _
      field_simp
    rw [h5, norm_mul]
    exact mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
  have hnear := exists_injective_exterior_bound.choose_spec.2 η (fun ζ => l * H₀ ζ) hη (fun ζ hζ => ((analyticAt_const.mul (hH₀a ζ hζ)).differentiableAt).differentiableWithinAt)
    (fun ζ hζ ζ' hζ' h => hH₀i ζ ζ' hζ hζ' (mul_left_cancel₀ hl h)) (fun ζ hζ => mul_ne_zero hl (hH₀ ζ hζ).1) hfar
  have hle : ∀ ζ : ℂ, extC * η < ‖ζ‖ → η < ‖ζ‖ := fun ζ h => by nlinarith
  refine ⟨l, fun ζ => l * H₀ ζ, hl, fun ζ hζ => ?_, hnear, fun ξ hξ => ?_⟩
  · beta_reduce
    rw [mul_div_cancel_left₀ _ hl]; exact (hH₀ ζ hζ).2
  · exact exists_eq_of_near (H := fun ζ => l * H₀ ζ) (κ := extC * η) (δ := extC * η) (by positivity) (by positivity) (fun ζ hζ => analyticAt_const.mul (hH₀a ζ (hle ζ hζ)))
      (fun ζ hζ ζ' hζ' h => hH₀i ζ ζ' (hle ζ hζ) (hle ζ' hζ') (mul_left_cancel₀ hl h)) hnear (by linarith)

/-- Two parametrizations of a sphere without one point. -/
theorem exists_sphere_params {Y : NodalSurface m} {a b : Y.S} (hs : SimplyConnectedSpace (connectedComponent a)) (hb : b ∈ connectedComponent a) (hne : a ≠ b) :
    ∃ P Q : ℂ → Y.S, (∀ ξ, HolInto Y P ξ) ∧ (∀ ξ, HolInto Y Q ξ) ∧ Injective P ∧ Injective Q ∧ P 0 = b ∧ Q 0 = a ∧ (∀ w, w ≠ 0 → Q w = P w⁻¹) ∧ (∀ ξ, P ξ ≠ a) ∧ (∀ ξ, Q ξ ≠ b) ∧
      ∀ x ∈ connectedComponent a, x ≠ a → ∃ ξ, P ξ = x := by
  obtain ⟨g₀, hg₀⟩ := exists_spherePar (X := Y) (p := a) hs
  obtain ⟨g, hg, hg1, hg2⟩ := exists_spherePar_two hg₀ hne mem_connectedComponent hb
  obtain ⟨φ, a1, a2, a3, a4, a5⟩ := exists_sphereChart hg holChart_zetaS
  obtain ⟨ψ, b1, b2, b3, b4, b5⟩ := exists_sphereChart hg holChart_etaS
  have hz : zetaS.symm 0 = zeroS := rfl
  have hζi : Injective zetaS.symm := fun z w h => by rw [← zetaS_symm_apply z, h, zetaS_symm_apply]
  have hηi : Injective etaS.symm := fun z w h => by rw [← etaS_symm_apply z, h, etaS_symm_apply]
  have hζn : ∀ z, zetaS.symm z ≠ inftyS := fun z => mem_zetaS_source.1 (zetaS.map_target (mem_univ _))
  have hηn : ∀ z, etaS.symm z ≠ zeroS := fun z => mem_etaS_source.1 (etaS.map_target (mem_univ _))
  refine ⟨fun z => g (zetaS.symm z), fun z => g (etaS.symm z), fun ξ => ?_, fun ξ => ?_, hg.inj.comp hζi, hg.inj.comp hηi, ?_, ?_, fun w hw => ?_, fun ξ h => ?_, fun ξ h => ?_, fun x hx hxa => ?_⟩
  · refine (HolInto.of_chart (X := Y) (w := fun w => w) (z := ξ) a1 analyticAt_id (by rw [a2]; trivial)).congr (Eventually.of_forall fun v => a4 v)
  · refine (HolInto.of_chart (X := Y) (w := fun w => w) (z := ξ) b1 analyticAt_id (by rw [b2]; trivial)).congr (Eventually.of_forall fun v => b4 v)
  · beta_reduce; rw [hz, hg2]
  · beta_reduce; rw [etaS_symm_zero, hg1]
  · beta_reduce; rw [etaS_symm_of_ne hw]
  · exact hζn ξ (hg.inj (h.trans hg1.symm))
  · exact hηn ξ (hg.inj (h.trans hg2.symm))
  · rw [← hg.range_eq] at hx
    obtain ⟨p, rfl⟩ := hx
    exact ⟨zetaS p, congrArg g (zetaS.left_inv (mem_zetaS_source.2 fun h => hxa (by rw [h, hg1])))⟩

/-! ## 3. The two cases -/

namespace RawSides

variable {N : ℕ} {Z : NodalSurface m} {η : ℝ}

/-- A value of `F_e` is a value of `f_e`. -/
theorem ext_eq_sph {f : Fin N → ℂ → Z.S} {g : Fin N → ℂ ≃ₜ ℂ} (D : RawSides Z f g η) {e : Fin N} {ζ : ℂ} (h : η < ‖ζ‖) : (g e).symm ζ ≠ 0 ∧ D.sph e ((g e).symm ζ) = D.sides.ext e ζ := by
  have hη := D.sides.le
  have hη0 := D.sides.pos
  have b1 := D.lt_g (e := e) (z := (g e).symm ζ)
  have b2 := D.g_lt (e := e) (z := (g e).symm ζ)
  rw [(g e).apply_symm_apply] at b1 b2
  refine ⟨norm_pos_iff.1 (by linarith), ?_⟩
  by_cases h1 : ‖(g e).symm ζ‖ < 4
  · rw [D.sph_outer (by linarith), D.sides.ext_outer (by linarith)]
  · rw [(D.sph_ext (by linarith)).2, (g e).apply_symm_apply]

/-- The coordinate of one side. -/
theorem exists_side {f : Fin N → ℂ → Z.S} {g : Fin N → ℂ ≃ₜ ℂ} (D : RawSides Z f g η) (e : Fin N) {P Q : ℂ → D.sides.sys.cut.S} (hP : ∀ ξ, HolInto D.sides.sys.cut P ξ) (hPi : Injective P)
    (hQ : HolInto D.sides.sys.cut Q 0) (hQ0 : Q 0 = D.sides.ctr e) (hQP : ∀ w, w ≠ 0 → Q w = P w⁻¹) (hPq : ∀ ξ, P ξ ≠ D.sides.ctr e) (hr : ∀ z, z ≠ 0 → ∃ ξ, ξ ≠ 0 ∧ P ξ = D.sph e z) :
    ∃ (l : ℂ) (H : ℂ → ℂ), l ≠ 0 ∧ (∀ ζ, η < ‖ζ‖ → P (H ζ / l) = D.sides.ext e ζ) ∧ (∀ ζ, extC * η < ‖ζ‖ → ‖H ζ - ζ‖ ≤ extC * η) ∧ ∀ ξ, 2 * (extC * η) < ‖ξ‖ → ∃ ζ, extC * η < ‖ζ‖ ∧ H ζ = ξ := by
  refine exists_side_coord (I := D.sides.sys.inner (e, false)) D.sides.pos hP hPi hQ hQP (fun ξ => hQ0 ▸ hPq ξ) (CutSides.holInto_inner _ _ (by simp)) hQ0.symm (fun ζ hζ => D.sides.ext_inner hζ) (fun ζ hζ => D.sides.holInto_ext hζ)
    (fun ζ ζ' h h' he => (D.sides.ext_inj h h' he).2) fun ζ hζ => ?_
  obtain ⟨h1, h2⟩ := D.ext_eq_sph (e := e) hζ
  rw [← h2]; exact hr _ h1

/-- **The coordinates on a neck.**  If both sides converge to the same closed curve, then they are near the identity in holomorphic coordinates `V_0`, `V_1` with `V_0⁻¹(z) = V_1⁻¹(c / z)`. -/
theorem curve_coords {f : Fin 2 → ℂ → Z.S} {g : Fin 2 → ℂ ≃ₜ ℂ} (D : RawSides Z f g η) {Γ : Circle → Z.S} {r : Circle} (hη8 : 8 * (extC * η) ≤ 1) (hΓc : Continuous Γ) (hΓi : Injective Γ) (h0 : RayLim (f 0) Γ)
    (h1 : RayLim (f 1) fun θ => Γ (r * θ⁻¹)) (hne : ∀ e z θ, 0 < ‖z‖ → ‖z‖ < 16 → f e z ≠ Γ θ) (hop : IsOpen (range Γ ∪ ⋃ e, f e '' {z | 0 < ‖z‖ ∧ ‖z‖ < 1})) :
    ∃ (c : ℂ) (V : Fin 2 → OpenPartialHomeomorph Z.S ℂ), c ≠ 0 ∧ ‖c‖ ≤ extC * η ∧ (∀ e, P1soHolChart Z (V e)) ∧ (∀ e, (V e).target = {z | ‖c‖ / 2 < ‖z‖ ∧ ‖z‖ < 2}) ∧
      (∀ e, (V e).source ⊆ range Γ ∪ ⋃ e, f e '' {z | 0 < ‖z‖ ∧ ‖z‖ < 6}) ∧ (∀ z, ‖c‖ / 2 < ‖z‖ → ‖z‖ < 2 → (V 0).symm z = (V 1).symm (c / z)) ∧
      (∀ e z, 4 * (extC * η) ≤ ‖z‖ → ‖z‖ + 2 * (extC * η) < 2 → f e z ∈ (V e).source ∧ ‖V e (f e z) - z‖ ≤ 2 * (extC * η)) ∧
      ∀ e z, 4 * (extC * η) ≤ ‖z‖ → ‖z‖ < 2 → ∃ z', ‖z' - z‖ ≤ 2 * (extC * η) ∧ (V e).symm z = f e z' := by
  have hη0 := D.sides.pos
  have hη := D.sides.le
  have hC := one_le_extC
  have hK0 : η ≤ extC * η := by nlinarith
  obtain ⟨hcomp, hsc⟩ := D.curve_sphere hΓc hΓi h0 h1 hne hop
  have hΓm : ∀ θ, Γ θ ∈ D.sides.sys.core := fun θ => D.sides.mem_core_of_notMem fun e ζ a1 a2 h => by
    have b1 := D.lt_g (e := e) (z := (g e).symm ζ)
    have b2 := D.g_lt (e := e) (z := (g e).symm ζ)
    rw [(g e).apply_symm_apply] at b1 b2
    exact hne e _ θ (by linarith) (by linarith) h
  have hne01 : D.sides.ctr 0 ≠ D.sides.ctr 1 := fun h => absurd (D.sides.ctr_inj h) (by decide)
  obtain ⟨P, Q, hP, hQ, hPi, hQi, hP0, hQ0, hQP, hPa, hQb, hPs⟩ := exists_sphere_params hsc (b := D.sides.ctr 1) (by rw [hcomp]; exact Or.inl (Or.inl (Or.inr rfl))) hne01
  have hPQ : ∀ w, w ≠ 0 → P w = Q w⁻¹ := fun w hw => by rw [hQP _ (inv_ne_zero hw), inv_inv]
  have hr : ∀ e z, z ≠ 0 → ∃ ξ, ξ ≠ 0 ∧ P ξ = D.sph e z := fun e z hz => by
    obtain ⟨ξ, hξ⟩ := hPs (D.sph e z) (by rw [hcomp]; exact Or.inr (mem_iUnion.2 ⟨e, z, hz, rfl⟩)) (D.sph_ne_ctr hz)
    exact ⟨ξ, fun h => D.sph_ne_ctr hz (by rw [← hξ, h, hP0]), hξ⟩
  obtain ⟨l₀, H₀, hl₀, a1, a2, a3⟩ := D.exists_side 0 hP hPi (hQ 0) hQ0 hQP hPa (hr 0)
  obtain ⟨l₁, H₁, hl₁, b1, b2, b3⟩ := D.exists_side 1 hQ hQi (hP 0) hP0 hPQ hQb fun z hz => by
    obtain ⟨ξ, h2, h3⟩ := hr 1 z hz
    exact ⟨ξ⁻¹, inv_ne_zero h2, by rw [← hPQ ξ h2, h3]⟩
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = l₀ * l₁ := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := hc ▸ mul_ne_zero hl₀ hl₁
  have hQc : ∀ z, z ≠ 0 → Q (z / l₁) = P (c / z / l₀) := fun z hz => by
    rw [hQP _ (div_ne_zero hz hl₁), hc]; congr 1; field_simp
  -- the size of `c`
  have hcle : ‖c‖ ≤ extC * η := by
    have hK : 0 < extC * η := by positivity
    let ζ : ℂ := ((2 * (extC * η) : ℝ) : ℂ)
    have c1 : ‖ζ‖ = 2 * (extC * η) := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have c2 := b2 ζ (by rw [c1]; linarith)
    have c3 := norm_sub_norm_le (H₁ ζ) ζ
    have c4 := norm_sub_norm_le ζ (H₁ ζ)
    rw [norm_sub_rev] at c4
    have c5 : 0 < ‖H₁ ζ‖ := by linarith
    have c6 : ‖c / H₁ ζ‖ ≤ 2 * (extC * η) := by
      by_contra h
      obtain ⟨ζ', d1, d2⟩ := a3 (c / H₁ ζ) (not_le.1 h)
      have d3 := a1 ζ' (by linarith)
      rw [d2, ← hQc _ (norm_pos_iff.1 c5), b1 ζ (by rw [c1]; linarith)] at d3
      exact absurd (D.sides.ext_inj (by rw [c1]; linarith) (by linarith) d3).1 (by decide)
    rw [norm_div, div_le_iff₀ c5] at c6
    nlinarith
  -- the points of `Z`
  let A : Set Z.S := range Γ ∪ ⋃ e, f e '' {z | 0 < ‖z‖ ∧ ‖z‖ < 6}
  have hA : A ⊆ D.sides.sys.core := by
    rintro p (⟨θ, rfl⟩ | hp)
    · exact hΓm θ
    · obtain ⟨e, z, hz, rfl⟩ := mem_iUnion.1 hp
      exact D.mem_core hz.1 hz.2
  let T : Set ℂ := {z | ‖c‖ / 2 < ‖z‖ ∧ ‖z‖ < 2}
  have hcp : 0 < ‖c‖ := norm_pos_iff.2 hc0
  have hT0 : ∀ z ∈ T, z ≠ 0 := fun z hz => norm_pos_iff.1 (by linarith [hz.1])
  have hTo : IsOpen T := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hTc : ∀ z ∈ T, c / z ∈ T := fun z hz => by
    have h2 := norm_pos_iff.2 (hT0 z hz)
    change ‖c‖ / 2 < ‖c / z‖ ∧ ‖c / z‖ < 2
    rw [norm_div]
    exact ⟨by rw [lt_div_iff₀ h2]; nlinarith [hz.2], by rw [div_lt_iff₀ h2]; linarith [hz.1]⟩
  have hex : ∀ z ∈ T, ∃ p ∈ A, D.sides.sys.outer p = P (z / l₀) := fun z hz => by
    have hz0 := hT0 z hz
    have h2 : P (z / l₀) ∈ connectedComponent (D.sides.ctr 0) := by
      have hpc : IsPreconnected (range Q) := isPreconnected_range (continuous_iff_continuousAt.2 fun ξ => (hQ ξ).1)
      refine hpc.subset_connectedComponent ⟨0, hQ0⟩ ⟨(z / l₀)⁻¹, ?_⟩
      rw [hQP _ (inv_ne_zero (div_ne_zero hz0 hl₀)), inv_inv]
    rw [hcomp] at h2
    rcases h2 with (h2 | ⟨_, ⟨θ, rfl⟩, h2⟩) | h2
    · rcases h2 with h2 | h2
      · exact absurd h2 (hPa _)
      · exact absurd (hPi (h2.trans hP0.symm)) (div_ne_zero hz0 hl₀)
    · exact ⟨_, Or.inl (mem_range_self θ), h2⟩
    · obtain ⟨e, z', hz', h3⟩ := mem_iUnion.1 h2
      by_cases h4 : ‖z'‖ < 6
      · exact ⟨f e z', Or.inr (mem_iUnion.2 ⟨e, z', ⟨norm_pos_iff.2 hz', h4⟩, rfl⟩), by rw [← h3, D.sph_outer h4]⟩
      exfalso
      obtain ⟨h5, h6⟩ := D.sph_ext (e := e) (z := z') (by linarith)
      have h7 := D.lt_g (e := e) (z := z')
      rw [h6] at h3
      fin_cases e
      · change D.sides.ext 0 (g 0 z') = _ at h3
        change ‖z'‖ - η / 4 ≤ ‖g 0 z'‖ at h7
        replace h3 := (a1 (g 0 z') h5).trans h3
        have h8 : H₀ (g 0 z') = z := (div_left_inj' hl₀).1 (hPi h3)
        have h9 := a2 (g 0 z') (by linarith)
        have h10 := norm_sub_norm_le (g 0 z') (H₀ (g 0 z'))
        rw [norm_sub_rev, h8] at h10
        rw [h8] at h9
        linarith [hz.2]
      · change D.sides.ext 1 (g 1 z') = _ at h3
        change ‖z'‖ - η / 4 ≤ ‖g 1 z'‖ at h7
        have h9 := b2 (g 1 z') (by linarith)
        have h10 := norm_sub_norm_le (g 1 z') (H₁ (g 1 z'))
        rw [norm_sub_rev] at h10
        have h11 : 4 < ‖H₁ (g 1 z')‖ := by linarith
        replace h3 := (hQc _ (norm_pos_iff.1 (by linarith))).symm.trans ((b1 (g 1 z') h5).trans h3)
        have h8 : c / H₁ (g 1 z') = z := (div_left_inj' hl₀).1 (hPi h3)
        have h12 := hz.1
        rw [← h8, norm_div, lt_div_iff₀ (by linarith)] at h12
        nlinarith
  classical
  let w : ℂ → Z.S := fun z => if h : z ∈ T then (hex z h).choose else Γ 1
  have hw : ∀ z ∈ T, w z ∈ A ∧ D.sides.sys.outer (w z) = P (z / l₀) := fun z hz => by
    have h2 : w z = (hex z hz).choose := dif_pos hz
    rw [h2]; exact (hex z hz).choose_spec
  have hwh : ∀ z ∈ T, HolInto Z w z := fun z hz => by
    refine CutSides.holInto_of_outer (𝔑 := D.sides.sys) ?_ ?_
    · refine ((hP (z / l₀)).comp_analytic (τ := fun z => z / l₀) (by fun_prop (disch := exact hl₀))).congr ?_
      filter_upwards [hTo.mem_nhds hz] with z' hz' using (hw z' hz').2.symm
    · filter_upwards [hTo.mem_nhds hz] with z' hz' using hA (hw z' hz').1
  have hwi : InjOn w T := fun z hz z' hz' h => (div_left_inj' hl₀).1 (hPi (by rw [← (hw z hz).2, ← (hw z' hz').2, h]))
  have hcc : ∀ z ∈ T, c / (c / z) = z := fun z hz => div_div_cancel₀ hc0
  obtain ⟨V₀, c1, c2, c3, c4, c5⟩ := exists_holChart_of_injOn (X := Z) hTo hwh hwi
  obtain ⟨V₁, d1, d2, d3, d4, d5⟩ := exists_holChart_of_injOn (X := Z) (g := fun z => w (c / z)) hTo (fun z hz => (hwh _ (hTc z hz)).comp_analytic (τ := fun z => c / z) (analyticAt_const.div analyticAt_id (hT0 z hz)))
    fun z hz z' hz' h => by rw [← hcc z hz, ← hcc z' hz', hwi (hTc z hz) (hTc z' hz') h]
  -- the two sides in one form
  have key : ∀ e : Fin 2, ∃ (V : OpenPartialHomeomorph Z.S ℂ) (R : ℂ → D.sides.sys.cut.S) (H : ℂ → ℂ), V = ![V₀, V₁] e ∧ (∀ z ∈ T, V.symm z ∈ A ∧ D.sides.sys.outer (V.symm z) = R z) ∧ (∀ ζ, η < ‖ζ‖ → R (H ζ) = D.sides.ext e ζ) ∧
      (∀ ζ, extC * η < ‖ζ‖ → ‖H ζ - ζ‖ ≤ extC * η) ∧ (∀ ξ, 2 * (extC * η) < ‖ξ‖ → ∃ ζ, extC * η < ‖ζ‖ ∧ H ζ = ξ) ∧ V.target = T ∧ P1soHolChart Z V := fun e => by
    fin_cases e
    · exact ⟨V₀, fun z => P (z / l₀), H₀, rfl, fun z hz => by rw [c4]; exact hw z hz, a1, a2, a3, c2, c1⟩
    · exact ⟨V₁, fun z => Q (z / l₁), H₁, rfl, fun z hz => by rw [d4]; exact ⟨(hw _ (hTc z hz)).1, (hw _ (hTc z hz)).2.trans (hQc z (hT0 z hz)).symm⟩, b1, b2, b3, d2, d1⟩
  refine ⟨c, ![V₀, V₁], hc0, hcle, fun e => ?_, fun e => ?_, fun e => ?_, fun z hz hz' => ?_, fun e z hz hz' => ?_, fun e z hz hz' => ?_⟩
  · obtain ⟨V, R, H, hV, k1, k2, k3, k4, k5, k6⟩ := key e
    rw [← hV]; exact k6
  · obtain ⟨V, R, H, hV, k1, k2, k3, k4, k5, k6⟩ := key e
    rw [← hV]; exact k5
  · obtain ⟨V, R, H, hV, k1, k2, k3, k4, k5, k6⟩ := key e
    rw [← hV]; intro p hp
    have h2 := V.map_source hp
    rw [k5] at h2
    rw [← V.left_inv hp]; exact (k1 _ h2).1
  · change V₀.symm z = V₁.symm (c / z)
    rw [c4, d4, hcc z ⟨hz, hz'⟩]
  · obtain ⟨V, R, H, hV, k1, k2, k3, k4, k5, k6⟩ := key e
    rw [← hV]
    have h2 := D.lt_g (e := e) (z := z)
    have h3 := D.near e z
    have h4 := k3 (g e z) (by linarith)
    have h5 : ‖H (g e z) - z‖ ≤ extC * η + η / 4 := (norm_sub_le_norm_sub_add_norm_sub _ (g e z) _).trans (add_le_add h4 h3)
    have h6 := norm_sub_norm_le (H (g e z)) z
    have h7 := norm_sub_norm_le z (H (g e z))
    rw [norm_sub_rev] at h7
    have hT : H (g e z) ∈ T := ⟨by linarith, by linarith⟩
    obtain ⟨h8, h9⟩ := k1 _ hT
    have h10 : V.symm (H (g e z)) = f e z := by
      refine outer_inj (hA h8) (D.mem_core (by linarith) (by linarith)) ?_
      rw [h9, k2 _ (by linarith), D.ext_g e (by linarith [D.g_lt (e := e) (z := z)])]
    rw [← h10]
    refine ⟨V.map_target (by rw [k5]; exact hT), ?_⟩
    rw [V.right_inv (by rw [k5]; exact hT)]; linarith
  · obtain ⟨V, R, H, hV, k1, k2, k3, k4, k5, k6⟩ := key e
    rw [← hV]
    have hT : z ∈ T := ⟨by linarith, hz'⟩
    obtain ⟨ζ, h2, h3⟩ := k4 z (by linarith)
    have h4 := k3 ζ h2
    rw [h3] at h4
    have h5 := D.near e ((g e).symm ζ)
    rw [(g e).apply_symm_apply] at h5
    have h6 : ‖(g e).symm ζ - z‖ ≤ η / 4 + extC * η := (norm_sub_le_norm_sub_add_norm_sub _ ζ _).trans (add_le_add (by rwa [norm_sub_rev]) (by rwa [norm_sub_rev]))
    refine ⟨(g e).symm ζ, by linarith, ?_⟩
    obtain ⟨h8, h9⟩ := k1 _ hT
    have h10 := norm_sub_norm_le ((g e).symm ζ) z
    have h11 := norm_sub_norm_le z ((g e).symm ζ)
    rw [norm_sub_rev] at h11
    refine outer_inj (hA h8) (D.mem_core (by linarith) (by linarith)) ?_
    rw [h9, ← h3, k2 ζ (by linarith), D.sides.ext_outer]
    have h12 := norm_sub_norm_le ζ z
    rw [norm_sub_rev] at h12
    linarith

/-- **The coordinate at a point.**  If the side converges to a point `y`, then it is near the identity in a holomorphic coordinate `V` with `V(y) = 0`. -/
theorem node_coords {f : Fin 1 → ℂ → Z.S} {g : Fin 1 → ℂ ≃ₜ ℂ} (D : RawSides Z f g η) {y : Z.S} (hη8 : 8 * (extC * η) ≤ 1) (h0 : Tendsto (f 0) (𝓝[≠] 0) (𝓝 y)) (hne : ∀ z, 0 < ‖z‖ → ‖z‖ < 16 → f 0 z ≠ y)
    (hop : IsOpen (insert y (f 0 '' {z | 0 < ‖z‖ ∧ ‖z‖ < 1}))) :
    ∃ V : OpenPartialHomeomorph Z.S ℂ, P1soHolChart Z V ∧ V.target = {z | ‖z‖ < 2} ∧ y ∈ V.source ∧ V y = 0 ∧ V.source ⊆ insert y (f 0 '' {z | 0 < ‖z‖ ∧ ‖z‖ < 6}) ∧
      (∀ z, 4 * (extC * η) ≤ ‖z‖ → ‖z‖ + 2 * (extC * η) < 2 → f 0 z ∈ V.source ∧ ‖V (f 0 z) - z‖ ≤ 2 * (extC * η)) ∧
      ∀ z, 4 * (extC * η) ≤ ‖z‖ → ‖z‖ < 2 → ∃ z', ‖z' - z‖ ≤ 2 * (extC * η) ∧ V.symm z = f 0 z' := by
  have hη0 := D.sides.pos
  have hη := D.sides.le
  have hC := one_le_extC
  have hK0 : η ≤ extC * η := by nlinarith
  obtain ⟨hcomp, hsc⟩ := D.node_sphere h0 hne hop
  have hy : y ∈ D.sides.sys.core := D.sides.mem_core_of_notMem fun e ζ a1 a2 h => by
    obtain rfl := Subsingleton.elim e 0
    have b1 := D.lt_g (e := 0) (z := (g 0).symm ζ)
    have b2 := D.g_lt (e := 0) (z := (g 0).symm ζ)
    rw [(g 0).apply_symm_apply] at b1 b2
    exact hne _ (by linarith) (by linarith) h
  have hys : ∀ z, z ≠ 0 → D.sph 0 z ≠ D.sides.sys.outer y := fun z hz h => by
    obtain ⟨b1, b2⟩ := D.of_outer_eq_sph hy hz h.symm
    exact hne z (norm_pos_iff.2 hz) (by linarith) b2.symm
  obtain ⟨P, Q, hP, hQ, hPi, hQi, hP0, hQ0, hQP, hPa, hQb, hPs⟩ := exists_sphere_params hsc (b := D.sides.sys.outer y) (by rw [hcomp]; exact Or.inr (Or.inl rfl)) (fun h => outer_ne_center hy h.symm)
  obtain ⟨l₀, H₀, hl₀, a1, a2, a3⟩ := D.exists_side 0 hP hPi (hQ 0) hQ0 hQP hPa fun z hz => by
    obtain ⟨ξ, hξ⟩ := hPs (D.sph 0 z) (by rw [hcomp]; exact Or.inr (Or.inr ⟨z, hz, rfl⟩)) (D.sph_ne_ctr hz)
    exact ⟨ξ, fun h => hys z hz (by rw [← hξ, h, hP0]), hξ⟩
  let A : Set Z.S := insert y (f 0 '' {z | 0 < ‖z‖ ∧ ‖z‖ < 6})
  have hA : A ⊆ D.sides.sys.core := by
    rintro p (rfl | ⟨z, hz, rfl⟩)
    exacts [hy, D.mem_core hz.1 hz.2]
  let T : Set ℂ := {z | ‖z‖ < 2}
  have hTo : IsOpen T := isOpen_lt continuous_norm continuous_const
  have hex : ∀ z ∈ T, ∃ p ∈ A, D.sides.sys.outer p = P (z / l₀) := fun z hz => by
    have hz : ‖z‖ < 2 := hz
    have h2 : P (z / l₀) ∈ connectedComponent (D.sides.ctr 0) := by
      have hpc : IsPreconnected (range P) := isPreconnected_range (continuous_iff_continuousAt.2 fun ξ => (hP ξ).1)
      have h3 : D.sides.sys.outer y ∈ connectedComponent (D.sides.ctr 0) := by rw [hcomp]; exact Or.inr (Or.inl rfl)
      exact (connectedComponent_eq h3).ge (hpc.subset_connectedComponent ⟨0, hP0⟩ (mem_range_self _))
    rw [hcomp] at h2
    rcases h2 with h2 | h2 | ⟨z', hz', h3⟩
    · exact absurd h2 (hPa _)
    · exact ⟨y, Or.inl rfl, h2.symm⟩
    · by_cases h4 : ‖z'‖ < 6
      · exact ⟨f 0 z', Or.inr ⟨z', ⟨norm_pos_iff.2 hz', h4⟩, rfl⟩, by rw [← h3, D.sph_outer h4]⟩
      exfalso
      obtain ⟨h5, h6⟩ := D.sph_ext (e := 0) (z := z') (by linarith)
      have h7 := D.lt_g (e := 0) (z := z')
      rw [h6, ← a1 _ h5] at h3
      have h8 : H₀ (g 0 z') = z := (div_left_inj' hl₀).1 (hPi h3)
      have h9 := a2 (g 0 z') (by linarith)
      have h10 := norm_sub_norm_le (g 0 z') (H₀ (g 0 z'))
      rw [norm_sub_rev, h8] at h10
      rw [h8] at h9
      linarith
  classical
  let w : ℂ → Z.S := fun z => if h : z ∈ T then (hex z h).choose else y
  have hw : ∀ z ∈ T, w z ∈ A ∧ D.sides.sys.outer (w z) = P (z / l₀) := fun z hz => by
    have h2 : w z = (hex z hz).choose := dif_pos hz
    rw [h2]; exact (hex z hz).choose_spec
  have hwh : ∀ z ∈ T, HolInto Z w z := fun z hz => by
    refine CutSides.holInto_of_outer (𝔑 := D.sides.sys) ?_ ?_
    · refine ((hP (z / l₀)).comp_analytic (τ := fun z => z / l₀) (by fun_prop (disch := exact hl₀))).congr ?_
      filter_upwards [hTo.mem_nhds hz] with z' hz' using (hw z' hz').2.symm
    · filter_upwards [hTo.mem_nhds hz] with z' hz' using hA (hw z' hz').1
  have hwi : InjOn w T := fun z hz z' hz' h => (div_left_inj' hl₀).1 (hPi (by rw [← (hw z hz).2, ← (hw z' hz').2, h]))
  obtain ⟨V, c1, c2, c3, c4, c5⟩ := exists_holChart_of_injOn (X := Z) hTo hwh hwi
  have h0T : (0 : ℂ) ∈ T := by change ‖(0 : ℂ)‖ < 2; rw [norm_zero]; norm_num
  have hw0 : w 0 = y := outer_inj (hA (hw 0 h0T).1) hy (by rw [(hw 0 h0T).2, zero_div, hP0])
  refine ⟨V, c1, c2, ?_, ?_, ?_, fun z hz hz' => ?_, fun z hz hz' => ?_⟩
  · rw [c3, ← hw0]; exact mem_image_of_mem _ h0T
  · rw [← hw0]; exact c5 0 h0T
  · rw [c3]
    rintro _ ⟨z, hz, rfl⟩
    exact (hw z hz).1
  · have h2 := D.lt_g (e := 0) (z := z)
    have h3 := D.near 0 z
    have h4 := a2 (g 0 z) (by linarith)
    have h5 : ‖H₀ (g 0 z) - z‖ ≤ extC * η + η / 4 := (norm_sub_le_norm_sub_add_norm_sub _ (g 0 z) _).trans (add_le_add h4 h3)
    have h6 := norm_sub_norm_le (H₀ (g 0 z)) z
    have hT : H₀ (g 0 z) ∈ T := by change ‖H₀ (g 0 z)‖ < 2; linarith
    obtain ⟨h8, h9⟩ := hw _ hT
    have h10 : w (H₀ (g 0 z)) = f 0 z := by
      refine outer_inj (hA h8) (D.mem_core (by linarith) (by linarith)) ?_
      rw [h9, a1 _ (by linarith), D.ext_g 0 (by linarith [D.g_lt (e := 0) (z := z)])]
    rw [← h10]
    refine ⟨by rw [c3]; exact mem_image_of_mem _ hT, ?_⟩
    rw [c5 _ hT]; linarith
  · obtain ⟨ζ, h2, h3⟩ := a3 z (by linarith)
    have h4 := a2 ζ h2
    rw [h3] at h4
    have h5 := D.near 0 ((g 0).symm ζ)
    rw [(g 0).apply_symm_apply] at h5
    have h6 : ‖(g 0).symm ζ - z‖ ≤ η / 4 + extC * η := (norm_sub_le_norm_sub_add_norm_sub _ ζ _).trans (add_le_add (by rwa [norm_sub_rev]) (by rwa [norm_sub_rev]))
    refine ⟨(g 0).symm ζ, by linarith, ?_⟩
    obtain ⟨h8, h9⟩ := hw z hz'
    have h10 := norm_sub_norm_le ((g 0).symm ζ) z
    have h11 := norm_sub_norm_le z ((g 0).symm ζ)
    rw [norm_sub_rev] at h11
    rw [c4]
    refine outer_inj (hA h8) (D.mem_core (by linarith) (by linarith)) ?_
    rw [h9, ← h3, a1 ζ (by linarith), D.sides.ext_outer]
    have h12 := norm_sub_norm_le ζ z
    rw [norm_sub_rev] at h12
    linarith

end RawSides

end SFT
