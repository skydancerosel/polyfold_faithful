import SFT.Building.IndexGlueMap

/-!
# Small loops in two coordinates

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8 and 10; preparation for the first Chern number of a glued building.

In a family of complex structures `j(v)` on the domain the identity is not holomorphic. Let `pr : X → X'` be continuous near `z`, let `φ`, `χ` be holomorphic coordinates at `z` and at `pr z`, and let
`f = χ ∘ pr ∘ φ⁻¹` have the derivative `A` at `0`, where `A` preserves the orientation of `ℂ`: `Im (conj (A 1) · A i) > 0`.

* **`exists_homotopy_charts`**: there is a holomorphic coordinate `φ'` at `pr z` and a homotopy `h_λ`, `λ ∈ [0, 1]`, of the small loops `t ↦ φ'⁻¹(e^{-2π(s+it)})` to `t ↦ pr (φ⁻¹(e^{-2π(s+it)}))`, in the
  complement of a finite set and near `pr z`. We take `φ' = α⁻¹ χ` with `A w = α w + β \bar w`, `|β| < |α|`, and the straight line in the coordinate `χ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff ComplexConjugate
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Glue

/-- A real linear map which preserves the orientation is near a complex linear one. -/
theorem exists_linear_part (A : ℂ →L[ℝ] ℂ) (h : 0 < (conj (A 1) * A Complex.I).im) : ∃ (α : ℂ) (ε : ℝ), 0 < ε ∧ α ≠ 0 ∧ ∀ w, ‖A w - α * w‖ ≤ (‖α‖ - 2 * ε) * ‖w‖ := by
  let α : ℂ := (A 1 - Complex.I * A Complex.I) / 2
  let β : ℂ := (A 1 + Complex.I * A Complex.I) / 2
  have h1 : ∀ w, A w - α * w = β * conj w := fun w => by
    have h2 : A w = w.re * A 1 + w.im * A Complex.I := by
      conv_lhs => rw [← Complex.re_add_im w]
      rw [map_add, show ((w.re : ℂ)) = w.re • (1 : ℂ) by simp, show ((w.im : ℂ) * Complex.I) = w.im • Complex.I by simp, map_smul, map_smul]
      simp
    rw [h2]
    apply Complex.ext <;> simp [α, β] <;> ring
  have h3 : ‖β‖ ^ 2 < ‖α‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h
    simp only [α, β, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    nlinarith
  have h4 : ‖β‖ < ‖α‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h3
  refine ⟨α, (‖α‖ - ‖β‖) / 2, by linarith, norm_pos_iff.1 ((norm_nonneg _).trans_lt h4), fun w => ?_⟩
  rw [h1, norm_mul, Complex.norm_conj]
  exact le_of_eq (by ring)

variable {X X' : NodedSurface}

/-- **Small loops in the coordinates `φ` and `φ'`** are homotopic near `pr z` in the complement of a finite set. -/
theorem exists_homotopy_charts {P' : Set X'.S} (hP' : P'.Finite) {pr : X.S → X'.S} {z : X.S} {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ z) {χ : OpenPartialHomeomorph X'.S ℂ}
    (hχ : X'.IsHolChart χ (pr z)) (hc : ∀ᶠ y in 𝓝 z, ContinuousAt pr y) {A : ℂ →L[ℝ] ℂ} (hA : HasFDerivAt (fun w => χ (pr (φ.symm w))) A 0) (h : 0 < (conj (A 1) * A Complex.I).im) :
    ∃ φ', X'.IsHolChart φ' (pr z) ∧ ∃ s₀ : ℝ, ∃ hh : ℝ × (ℝ × ℝ) → X'.S,
      (ContinuousOn hh (Icc 0 1 ×ˢ {p | s₀ ≤ p.1})) ∧ (∀ l ∈ Icc (0 : ℝ) 1, ∀ s t : ℝ, s₀ ≤ s → hh (l, (s, t + 1)) = hh (l, (s, t))) ∧
      (∀ p : ℝ × ℝ, s₀ ≤ p.1 → hh (0, p) = X'.polar φ' p) ∧ (∀ p : ℝ × ℝ, s₀ ≤ p.1 → hh (1, p) = pr (X.polar φ p)) ∧
      (∀ l ∈ Icc (0 : ℝ) 1, ∀ p : ℝ × ℝ, s₀ ≤ p.1 → hh (l, p) ∉ P') ∧
      ∀ U ∈ 𝓝 (pr z), ∃ s₁ : ℝ, ∀ l ∈ Icc (0 : ℝ) 1, ∀ p : ℝ × ℝ, s₁ ≤ p.1 → hh (l, p) ∈ U := by
  obtain ⟨α, ε, hε, hα, hAα⟩ := exists_linear_part A h
  let f : ℂ → ℂ := fun w => χ (pr (φ.symm w))
  have hz : φ.symm 0 = z := by rw [← hφ.2.1]; exact φ.left_inv hφ.1
  have h0t : (0 : ℂ) ∈ φ.target := by rw [← hφ.2.1]; exact φ.map_source hφ.1
  have h0t' : (0 : ℂ) ∈ χ.target := by rw [← hχ.2.1]; exact χ.map_source hχ.1
  have hz' : χ.symm 0 = pr z := by rw [← hχ.2.1]; exact χ.left_inv hχ.1
  have f0 : f 0 = 0 := by simp only [f]; rw [hz, hχ.2.1]
  have cφ : ContinuousAt φ.symm 0 := φ.continuousAt_symm h0t
  have cχ : ContinuousAt χ.symm 0 := χ.continuousAt_symm h0t'
  have b1 : ∀ᶠ w in 𝓝 (0 : ℂ), ‖f w - A w‖ ≤ ε * ‖w‖ := by
    have := hA.isLittleO.def hε
    simp only [sub_zero] at this
    filter_upwards [this] with w hw
    have h2 : χ (pr (φ.symm 0)) = 0 := f0
    rwa [h2, sub_zero] at hw
  have hpr : ContinuousAt pr z := hc.self_of_nhds
  have b2 : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ φ.target ∧ ContinuousAt pr (φ.symm w) ∧ pr (φ.symm w) ∈ χ.source := by
    refine (φ.open_target.eventually_mem h0t).and ?_
    have h3 : ∀ᶠ y in 𝓝 (φ.symm 0), ContinuousAt pr y ∧ pr y ∈ χ.source := hz ▸ hc.and (hpr.eventually (χ.open_source.mem_nhds hχ.1))
    exact cφ.eventually h3
  have b3 : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ χ.target ∧ (w ≠ 0 → χ.symm w ∉ P') := by
    refine (χ.open_target.eventually_mem h0t').and ?_
    have h4 : ∀ᶠ y in 𝓝 (χ.symm 0), y ∉ P' \ {pr z} := hz' ▸ (hP'.sdiff (t := {pr z})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [cχ.eventually h4, χ.open_target.eventually_mem h0t'] with w hw hw' h5 h6
    refine hw ⟨h6, fun h7 => h5 ?_⟩
    rw [← χ.right_inv hw', h7, hχ.2.1]
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (b1.and b2)
  obtain ⟨ρ, hρ, hb'⟩ := Metric.eventually_nhds_iff_ball.1 b3
  let Hh : ℝ × ℂ → ℂ := fun q => (q.1 : ℂ) * f q.2 + (1 - q.1) * (α * q.2)
  have hα' : 0 < ‖α‖ := norm_pos_iff.2 hα
  have e0 : ∀ l ∈ Icc (0 : ℝ) 1, ∀ w ∈ ball (0 : ℂ) r, ‖Hh (l, w) - α * w‖ ≤ (‖α‖ - ε) * ‖w‖ := fun l hl w hw => by
    have h5 : Hh (l, w) - α * w = l * ((f w - A w) + (A w - α * w)) := by simp only [Hh]; ring
    rw [h5, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.1]
    have h6 := (norm_add_le (f w - A w) (A w - α * w)).trans (add_le_add (hb w hw).1 (hAα w))
    refine (mul_le_of_le_one_left (norm_nonneg _) hl.2).trans (h6.trans (le_of_eq (by ring)))
  have e1 : ∀ l ∈ Icc (0 : ℝ) 1, ∀ w ∈ ball (0 : ℂ) r, w ≠ 0 → Hh (l, w) ≠ 0 := fun l hl w hw hw0 h7 => by
    have h8 := e0 l hl w hw
    rw [h7, zero_sub, norm_neg, norm_mul] at h8
    nlinarith [norm_pos_iff.2 hw0]
  have e2 : ∀ l ∈ Icc (0 : ℝ) 1, ∀ w ∈ ball (0 : ℂ) r, ‖Hh (l, w)‖ ≤ 2 * ‖α‖ * ‖w‖ := fun l hl w hw => by
    have h8 := e0 l hl w hw
    have h9 := norm_le_norm_add_norm_sub' (Hh (l, w)) (α * w)
    rw [norm_mul] at h9
    nlinarith [norm_nonneg w]
  have cH : ContinuousOn Hh (Icc 0 1 ×ˢ ball 0 r) := fun q hq => by
    obtain ⟨-, a1, a2, a3⟩ := hb q.2 hq.2
    have cg : ContinuousAt (fun w => pr (φ.symm w)) q.2 := ContinuousAt.comp (g := pr) a2 (φ.continuousAt_symm a1)
    have cf : ContinuousAt f q.2 := ContinuousAt.comp (g := χ) (χ.continuousAt a3) cg
    have cf' : ContinuousAt (fun q : ℝ × ℂ => f q.2) q := ContinuousAt.comp (g := f) cf continuousAt_snd
    exact (((Complex.continuous_ofReal.comp continuous_fst).continuousAt.mul cf').add (by fun_prop)).continuousWithinAt
  -- the size of the loops
  have small : ∀ η : ℝ, 0 < η → ∃ s₀ : ℝ, ∀ p : ℝ × ℝ, s₀ ≤ p.1 → ‖expPolar p‖ < η := fun η hη => by
    refine ⟨-(Real.log η) / (2 * Real.pi) + 1, fun p hp => ?_⟩
    rw [General.norm_expPolar', ← Real.lt_log_iff_exp_lt hη]
    have hpi := Real.two_pi_pos
    have h8 : -(Real.log η) / (2 * Real.pi) < p.1 := by linarith
    rw [div_lt_iff₀ hpi] at h8
    linarith
  obtain ⟨s₀, hs₀⟩ := small (min r (ρ / (2 * ‖α‖))) (lt_min hr (by positivity))
  have t1 : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → expPolar p ∈ ball (0 : ℂ) r := fun p hp => mem_ball_zero_iff.2 ((hs₀ p hp).trans_le (min_le_left _ _))
  have t2 : ∀ l ∈ Icc (0 : ℝ) 1, ∀ p : ℝ × ℝ, s₀ ≤ p.1 → Hh (l, expPolar p) ∈ ball (0 : ℂ) ρ := fun l hl p hp => by
    refine mem_ball_zero_iff.2 ((e2 l hl _ (t1 p hp)).trans_lt ?_)
    have h8 := (hs₀ p hp).trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h8
    linarith
  let μ : ℂˣ := Units.mk0 α⁻¹ (inv_ne_zero hα)
  refine ⟨NodedSurface.mulChart μ χ, (hχ.mulChart μ).1, s₀, fun q => χ.symm (Hh (q.1, expPolar q.2)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine χ.continuousOn_symm.comp (cH.comp ?_ fun q hq => ⟨hq.1, t1 q.2 hq.2⟩) fun q hq => (hb' _ (t2 q.1 hq.1 q.2 hq.2)).1
    exact (continuous_fst.prodMk (continuous_expPolar.comp continuous_snd)).continuousOn
  · intro l _ s t _
    simp only [expPolar_add_one]
  · intro p _
    change _ = χ.symm (((μ⁻¹ : ℂˣ) : ℂ) * expPolar p)
    have h8 : ((μ⁻¹ : ℂˣ) : ℂ) = α := by rw [Units.val_inv_eq_inv_val]; exact inv_inv α
    rw [h8]
    simp [Hh]
  · intro p hp
    have h8 : Hh (1, expPolar p) = f (expPolar p) := by simp [Hh]
    simp only [h8]
    exact χ.left_inv (hb _ (t1 p hp)).2.2.2
  · exact fun l hl p hp => (hb' _ (t2 l hl p hp)).2 (e1 l hl _ (t1 p hp) (expPolar_ne_zero p))
  · intro U hU
    have h8 : ∀ᶠ w in 𝓝 (0 : ℂ), χ.symm w ∈ U := cχ.eventually (hz'.symm ▸ hU)
    obtain ⟨ρ', hρ', hb''⟩ := Metric.eventually_nhds_iff_ball.1 h8
    obtain ⟨s₁, hs₁⟩ := small (min r (ρ' / (2 * ‖α‖))) (lt_min hr (by positivity))
    refine ⟨s₁, fun l hl p hp => hb'' _ (mem_ball_zero_iff.2 ?_)⟩
    refine (e2 l hl _ (mem_ball_zero_iff.2 ((hs₁ p hp).trans_le (min_le_left _ _)))).trans_lt ?_
    have h9 := (hs₁ p hp).trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h9
    linarith

end SFT.Glue
