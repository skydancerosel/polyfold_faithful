import GWMemoir.P1Hol

/-!
# Holomorphic maps `S² → S²` in the hemisphere of the identity fixing `e₀, e₁, e₂`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9) for
genus `0`, three marked points and the class `[ℙ¹]` of `Q = S²` with `J = jStd`.  The maps of the
smooth chart are `M_p ∘ ex_id(ξ)` with `ex(q, v) = (q + v)/‖q + v‖` (`ncM_localAddition`); the
point `ex(q, v)` lies in the open hemisphere `⟪q, ·⟫ > 0` (`ncM_ex_mem_hemi`), so `ex_id(ξ)` is
never antipodal to the identity, for every `ξ` (not only small ones).  The holomorphic maps with
this property are classified by the following rigid statement, which replaces the `C⁰`-bound
`‖h(y) − y‖ < 1/50` of Lemma A (`p1_hol_eq_id`) by the hemisphere condition.

**Lemma B.** Let `h : S² → S²` be differentiable at every point, `j`-holomorphic
(`∂̄_{jStd} h = 0`), with `⟪y, h(y)⟫ > 0` for every `y`, and fixing `e₀, e₁, e₂`.  Then `h = id`.

The proof needs no degree theory:

* for `y` in the closed upper hemisphere `y₂ ≥ 0`, `h(y) ≠ −e₂` (`p1mob_mem_tau_source`), so
  `F(w) = τ(h(τ⁻¹ w))` (`τ = σ₋₁`, `p1hG`) is holomorphic on a neighbourhood of the closed unit
  disc, with `F(0) = 0`;
* on the unit circle `τ⁻¹(w) = (re w, im w, 0)` and `re(F(w) w̄) = ⟪y, h(y)⟫/(1 + h(y)₂) > 0`
  (`p1mob_re_pos_circle`); so `φ = F(w)/w` (`dslope F 0`) has positive real part on the circle,
  and the maximum principle for `exp(−φ)` gives `re φ ≥ m > 0` on the closed disc
  (`p1mob_re_ge`), hence `|F(w)| ≥ m |w|` (`p1mob_norm_G_ge`);
* so `h(y) ≠ e₂` for `y ≠ e₂` (`p1mob_ne_pt2`: on the lower hemisphere `⟪y, e₂⟫ ≤ 0`), the map
  `σ ∘ h ∘ σ⁻¹` is entire with `|σ(h(σ⁻¹ z))| ≤ |z|/m` for `|z| > 1` (`p1mob_chartMap_bound`),
  hence affine (`p1h_affine_of_bound`); it fixes `σ(e₀) ≠ σ(e₁)`, so it is the identity.

## Main results

* **`p1mob_hol_eq_id`**: Lemma B; `p1mob_hol_eq_id_hyps`: the identity satisfies its hypotheses;
* `p1mob_inner`: the inner product of `ℝ³` in coordinates.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Metric Filter

noncomputable section

namespace GWMemoir

/-! ## 1. Coordinates -/

/-- The inner product of `ℝ³` in coordinates. -/
lemma p1mob_inner (a b : E3) : inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- `τ⁻¹` maps the closed unit disc to the closed upper hemisphere. -/
lemma p1mob_tau_symm_two_nonneg {w : ℂ} (hw : ‖w‖ ≤ 1) : 0 ≤ ((p1hTau.symm w : S2) : E3) 2 := by
  rw [p1hTau_symm_two]
  have hn : 0 < Complex.normSq w + 1 :=
    add_pos_of_nonneg_of_pos (Complex.normSq_nonneg w) one_pos
  refine div_nonneg ?_ hn.le
  rw [Complex.normSq_eq_norm_sq, sub_nonneg]
  nlinarith [norm_nonneg w]

/-- The coordinates of `τ⁻¹(w)` on the unit circle: `(re w, im w, 0)`. -/
lemma p1mob_tau_symm_circle {w : ℂ} (hw : ‖w‖ = 1) :
    ((p1hTau.symm w : S2) : E3) 0 = w.re ∧ ((p1hTau.symm w : S2) : E3) 1 = w.im ∧
      ((p1hTau.symm w : S2) : E3) 2 = 0 := by
  have hn : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hw]; norm_num
  obtain ⟨a0, a1, a2⟩ := stereoCInv_apply (-1) w
  change stereoCInv (-1) w 0 = _ ∧ stereoCInv (-1) w 1 = _ ∧ stereoCInv (-1) w 2 = _
  rw [a0, a1, a2, hn]
  refine ⟨by ring, by ring, by ring⟩

/-- A point of `S²` with third coordinate `-1` is `-e₂ = (0, 0, -1)`. -/
lemma p1mob_coord_of_two_eq {y : S2} (h : (y : E3) 2 = -1) :
    (y : E3) 0 = 0 ∧ (y : E3) 1 = 0 := by
  have hS := S2_sq y
  rw [h] at hS
  constructor <;> nlinarith [sq_nonneg ((y : E3) 0), sq_nonneg ((y : E3) 1)]

/-! ## 2. Lemma B -/

section LemmaB

variable {h : S2 → S2} (hd : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) h y)
  (hcr : sphere3.dbar jStd h = 0) (hhem : ∀ y : S2, 0 < inner ℝ (y : E3) (h y : E3))
  (h2 : h (pt 2) = pt 2)

include hhem in
/-- **`h` maps the closed upper hemisphere into the source of `τ`**: `h(y) ≠ -e₂` when
`y₂ ≥ 0`. -/
lemma p1mob_mem_tau_source_of {y : S2} (hy : 0 ≤ (y : E3) 2) : h y ∈ p1hTau.source := by
  rw [mem_p1hTau_source]
  intro h'
  obtain ⟨e0, e1⟩ := p1mob_coord_of_two_eq h'
  have := hhem y
  rw [p1mob_inner, e0, e1, h'] at this
  linarith

include hhem in
lemma p1mob_mem_tau_source {w : ℂ} (hw : ‖w‖ ≤ 1) : h (p1hTau.symm w) ∈ p1hTau.source :=
  p1mob_mem_tau_source_of hhem (p1mob_tau_symm_two_nonneg hw)

include hd hcr hhem in
lemma p1mob_differentiableAt_g {w : ℂ} (hw : ‖w‖ ≤ 1) : DifferentiableAt ℂ (p1hG h) w :=
  p1h_differentiableAt_chart (s := -1) (s' := -1) (by norm_num) (by norm_num) (hd _)
    (p1mob_mem_tau_source hhem hw) (p1h_holo_of_dbar hcr _)

include h2 in
lemma p1mob_g_zero : p1hG h 0 = 0 := by
  simp only [p1hG, p1hTau_symm_zero, h2, p1hTau_pt2]

include hhem in
/-- **On the unit circle `re(F(w) w̄) > 0`**: `τ⁻¹(w) = (re w, im w, 0)` and
`re(τ(y') w̄) = ⟪τ⁻¹ w, y'⟫ / (1 + y'₂)`. -/
lemma p1mob_re_pos_circle {w : ℂ} (hw : ‖w‖ = 1) :
    0 < (p1hG h w * (starRingEnd ℂ) w).re := by
  set y := p1hTau.symm w
  set y' := h y
  obtain ⟨c0, c1, c2⟩ := p1mob_tau_symm_circle hw
  have hs : y' ∈ p1hTau.source := p1mob_mem_tau_source hhem hw.le
  rw [mem_p1hTau_source] at hs
  have hge : -1 ≤ (y' : E3) 2 := by
    have := S2_sq y'
    nlinarith [sq_nonneg ((y' : E3) 0), sq_nonneg ((y' : E3) 1), sq_nonneg ((y' : E3) 2 + 1)]
  have hpos : 0 < 1 + (y' : E3) 2 := by
    rcases hge.lt_or_eq with h' | h'
    · linarith
    · exact absurd h'.symm hs
  have hin := hhem y
  rw [p1mob_inner, c0, c1, c2] at hin
  have hre : (p1hG h w).re = (y' : E3) 0 / (1 + (y' : E3) 2) := by
    change (stereoC (-1) (y' : E3)).re = _
    rw [stereoC_re]; ring_nf
  have him : (p1hG h w).im = (y' : E3) 1 / (1 + (y' : E3) 2) := by
    change (stereoC (-1) (y' : E3)).im = _
    rw [stereoC_im]; ring_nf
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, hre, him]
  have : (y' : E3) 0 / (1 + (y' : E3) 2) * w.re - (y' : E3) 1 / (1 + (y' : E3) 2) * -w.im =
      (w.re * (y' : E3) 0 + w.im * (y' : E3) 1 + 0 * (y' : E3) 2) / (1 + (y' : E3) 2) := by
    field_simp; ring
  rw [this]
  exact div_pos hin hpos

include hd hcr hhem h2 in
/-- **The minimum principle in the chart at `e₂`**: `φ = F(w)/w` has `re φ ≥ m > 0` on the closed
unit disc. -/
lemma p1mob_re_ge : ∃ m > 0, ∀ w : ℂ, ‖w‖ ≤ 1 → m ≤ (dslope (p1hG h) 0 w).re := by
  set F := p1hG h
  set φ := dslope F 0
  have hF : DifferentiableOn ℂ F (closedBall 0 1) := fun w hw =>
    (p1mob_differentiableAt_g hd hcr hhem (mem_closedBall_zero_iff.1 hw)).differentiableWithinAt
  have hφ : DifferentiableOn ℂ φ (closedBall 0 1) :=
    (Complex.differentiableOn_dslope (closedBall_mem_nhds 0 one_pos)).2 hF
  have hcirc : ∀ w ∈ sphere (0 : ℂ) 1, 0 < (φ w).re := by
    intro w hw
    have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
    have hw0 : w ≠ 0 := by rintro rfl; norm_num at hw1
    have e : φ w = F w * (starRingEnd ℂ) w := by
      have hF0 : F 0 = 0 := p1mob_g_zero h2
      rw [show φ w = dslope F 0 w from rfl, dslope_of_ne _ hw0, slope_def_field, sub_zero,
        hF0, sub_zero]
      have hc : w * (starRingEnd ℂ) w = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw1]; norm_num
      field_simp
      linear_combination (-F w) * hc
    rw [e]
    exact p1mob_re_pos_circle hhem hw1
  have hsc : IsCompact (sphere (0 : ℂ) 1) := isCompact_sphere 0 1
  have hne : (sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
  have hcont : ContinuousOn (fun w => (φ w).re) (sphere (0 : ℂ) 1) :=
    Complex.continuous_re.comp_continuousOn
      (hφ.continuousOn.mono sphere_subset_closedBall)
  obtain ⟨w₀, hw₀, hmin⟩ := hsc.exists_isMinOn hne hcont
  set m := (φ w₀).re
  refine ⟨m, hcirc w₀ hw₀, fun w hw => ?_⟩
  set g : ℂ → ℂ := fun w => Complex.exp (-φ w)
  have hg : DiffContOnCl ℂ g (ball 0 1) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact (hφ.neg).cexp
  have hfr : ∀ z ∈ frontier (ball (0 : ℂ) 1), ‖g z‖ ≤ Real.exp (-m) := by
    intro z hz
    rw [frontier_ball (0 : ℂ) one_ne_zero] at hz
    simp only [g, Complex.norm_exp, Complex.neg_re]
    exact Real.exp_le_exp.2 (neg_le_neg (hmin hz))
  have hmem : w ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]; exact mem_closedBall_zero_iff.2 hw
  have := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hg hfr hmem
  simp only [g, Complex.norm_exp, Complex.neg_re] at this
  linarith [Real.exp_le_exp.1 this]

include hd hcr hhem h2 in
/-- **`|F(w)| ≥ m |w|` on the closed unit disc.** -/
lemma p1mob_norm_G_ge : ∃ m > 0, ∀ w : ℂ, ‖w‖ ≤ 1 → m * ‖w‖ ≤ ‖p1hG h w‖ := by
  obtain ⟨m, hm, H⟩ := p1mob_re_ge hd hcr hhem h2
  refine ⟨m, hm, fun w hw => ?_⟩
  by_cases hw0 : w = 0
  · subst hw0; simp
  · have e : p1hG h w = w * dslope (p1hG h) 0 w := by
      rw [dslope_of_ne _ hw0, slope_def_field, sub_zero, p1mob_g_zero h2, sub_zero]
      field_simp
    rw [e, norm_mul, mul_comm m]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg w)
    exact (H w hw).trans ((Complex.re_le_norm _))

include hd hcr hhem h2 in
/-- **`h` takes no point but `e₂` to `e₂`.** -/
lemma p1mob_ne_pt2 {y : S2} (hy : y ≠ pt 2) : h y ≠ pt 2 := by
  intro hhy
  by_cases hy2 : 0 < (y : E3) 2
  · have hys : y ∈ p1hTau.source := by rw [mem_p1hTau_source]; intro h'; linarith
    set w := p1hTau y
    have hyw : p1hTau.symm w = y := p1hTau.left_inv hys
    have hw : ‖w‖ < 1 := by rw [← p1hTau_symm_two_pos_iff, hyw]; exact hy2
    have hw0 : w ≠ 0 := by
      intro h0; apply hy; rw [← hyw, h0, p1hTau_symm_zero]
    obtain ⟨m, hm, H⟩ := p1mob_norm_G_ge hd hcr hhem h2
    have hg := H w hw.le
    have hg0 : p1hG h w = 0 := by
      simp only [p1hG, hyw, hhy, p1hTau_pt2]
    rw [hg0, norm_zero] at hg
    have := mul_pos hm (norm_pos_iff.2 hw0)
    linarith
  · push Not at hy2
    have := hhem y
    rw [hhy, p1mob_inner] at this
    have hp : ((pt 2 : S2) : E3) 0 = 0 ∧ ((pt 2 : S2) : E3) 1 = 0 ∧ ((pt 2 : S2) : E3) 2 = 1 := by
      simp [pt]
    rw [hp.1, hp.2.1, hp.2.2] at this
    linarith

include hd hcr hhem h2 in
lemma p1mob_differentiable_chartMap : Differentiable ℂ (chartMap h) := fun z =>
  p1h_differentiableAt_chart (s := 1) (s' := 1) (by norm_num) (by norm_num) (hd _)
    ((mem_sig_source_iff _).2
      (p1mob_ne_pt2 hd hcr hhem h2 ((mem_sig_source_iff _).1 (sig_symm_mem z))))
    (p1h_holo_of_dbar hcr _)

include hd hcr hhem h2 in
/-- **Linear growth in the chart `σ`**: `|σ(h(σ⁻¹ z))| ≤ |z|/m` for `|z| > 1`. -/
lemma p1mob_chartMap_bound : ∃ K : ℝ, ∀ z : ℂ, 1 < ‖z‖ → ‖chartMap h z‖ ≤ K * ‖z‖ := by
  obtain ⟨m, hm, H⟩ := p1mob_norm_G_ge hd hcr hhem h2
  refine ⟨m⁻¹, fun z hz => ?_⟩
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
  set w := z⁻¹
  have hw : ‖w‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz
  have hw0 : w ≠ 0 := inv_ne_zero hz0
  have hsw : sig.symm z = p1hTau.symm w := (holChart_neg_symm_inv z hz0).symm
  have hp2 : h (sig.symm z) ≠ pt 2 :=
    p1mob_ne_pt2 hd hcr hhem h2 ((mem_sig_source_iff _).1 (sig_symm_mem z))
  have hpm : h (sig.symm z) ∈ p1hTau.source := by
    rw [hsw]; exact p1mob_mem_tau_source hhem hw.le
  have e : chartMap h z = (p1hG h w)⁻¹ := by
    rw [chartMap, p1h_sig_eq_inv hp2 hpm, p1hG, hsw]
  have hg := H w hw.le
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hgpos : 0 < ‖p1hG h w‖ := lt_of_lt_of_le (mul_pos hm hwpos) hg
  rw [e, norm_inv]
  have hzw : ‖z‖ * ‖w‖ = 1 := by
    rw [norm_inv, mul_inv_cancel₀ (norm_ne_zero_iff.2 hz0)]
  rw [inv_le_iff_one_le_mul₀ hgpos]
  have h1 : 1 = m⁻¹ * ‖z‖ * (m * ‖w‖) := by
    field_simp; linarith
  rw [h1]
  exact mul_le_mul_of_nonneg_left hg (by positivity)

end LemmaB

/-- **Lemma B**: a map `h : S² → S²`, differentiable at every point, with `∂̄_{jStd} h = 0`,
`⟪y, h(y)⟫ > 0` for every `y` (`h(y)` lies in the open hemisphere of `y`), and `h(eᵢ) = eᵢ` for
`i = 0, 1, 2`, is the identity. -/
theorem p1mob_hol_eq_id {h : S2 → S2} (hd : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) h y)
    (hcr : sphere3.dbar jStd h = 0) (hhem : ∀ y : S2, 0 < inner ℝ (y : E3) (h y : E3))
    (hfix : ∀ i, h (pt i) = pt i) : h = id := by
  obtain ⟨K, hK⟩ := p1mob_chartMap_bound hd hcr hhem (hfix 2)
  obtain ⟨a, b, hab⟩ := p1h_affine_of_bound (p1mob_differentiable_chartMap hd hcr hhem (hfix 2)) hK
  have src : ∀ i : Fin 3, i ≠ 2 → pt i ∈ sig.source := fun i hi =>
    (mem_sig_source_iff _).2 fun h' => hi (pt_injective h')
  have hpt : ∀ i : Fin 3, i ≠ 2 → chartMap h (sig (pt i)) = sig (pt i) := by
    intro i hi
    unfold chartMap
    rw [sig.left_inv (src i hi), hfix i]
  have hne : sig (pt 0) ≠ sig (pt 1) := fun h' =>
    absurd (pt_injective (sig.injOn (src 0 (by decide)) (src 1 (by decide)) h')) (by decide)
  have e0 := (hab _).symm.trans (hpt 0 (by decide))
  have e1 := (hab _).symm.trans (hpt 1 (by decide))
  have ha : a = 1 := by
    have : (sig (pt 0) - sig (pt 1)) * a = (sig (pt 0) - sig (pt 1)) * 1 := by
      linear_combination e0 - e1
    exact mul_left_cancel₀ (sub_ne_zero.2 hne) this
  have hb : b = 0 := by subst ha; linear_combination e0
  funext x
  by_cases hx : x = pt 2
  · rw [hx, hfix]; rfl
  · have hxs := (mem_sig_source_iff x).2 hx
    have h' := hab (sig x)
    rw [ha, hb, zero_add, mul_one] at h'
    unfold chartMap at h'
    rw [sig.left_inv hxs] at h'
    exact sig.injOn ((mem_sig_source_iff _).2 (p1mob_ne_pt2 hd hcr hhem (hfix 2) hx)) hxs h'

/-- **The hypotheses of Lemma B are satisfiable**: the identity is differentiable, holomorphic,
lies in its own hemisphere and fixes `e₀, e₁, e₂`. -/
theorem p1mob_hol_eq_id_hyps :
    (∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (id : S2 → S2) y) ∧
      sphere3.dbar jStd (id : S2 → S2) = 0 ∧
      (∀ y : S2, 0 < inner ℝ (y : E3) ((id y : S2) : E3)) ∧
        ∀ i, (id : S2 → S2) (pt i) = pt i := by
  refine ⟨fun _ => mdifferentiableAt_id, dbar_ncMU, fun y => ?_, fun _ => rfl⟩
  rw [id, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere y]
  norm_num

end GWMemoir
