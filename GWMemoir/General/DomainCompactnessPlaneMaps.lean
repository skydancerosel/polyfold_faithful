import GWMemoir.General.BubbleTreeJets
import GWMemoir.General.DomainCompactnessClusters
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Two families of homeomorphisms of the plane

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Theorem 2.2: a tool for the
compactness of the space of stable noded surfaces.

* **`exists_radialHomeo`**: a radial homeomorphism of `ℂ` which is `u ↦ λ u` for `|u| ≤ a` and the
  identity for `|u| ≥ b`.
* **`exists_pointMoves`**: if `x_n(i) → w(i)`, `w` injective, there are homeomorphisms `Θ_n → id` of `ℂ`
  which are translations near the points `w(i)`, map `w(i)` to `x_n(i)`, and are the identity far out.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Function
open scoped ContDiff NNReal

noncomputable section

namespace GWMemoir.General

/-! ## 1. Radial homeomorphisms -/

section Radial

variable {c a b : ℝ}

/-- The factor: `c` up to `a`, `1` from `b` on. -/
private def fac (c a b r : ℝ) : ℝ := max c (min 1 (c + (1 - c) * ((r - a) / (b - a))))

private lemma fac_pos (hc : 0 < c) (r : ℝ) : 0 < fac c a b r := hc.trans_le (le_max_left _ _)

private lemma fac_mono (hc1 : c ≤ 1) (hab : a < b) : Monotone (fac c a b) := fun r r' h =>
  max_le_max_left _ (min_le_min_left _ (by
    have h1 : (r - a) / (b - a) ≤ (r' - a) / (b - a) :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    nlinarith))

private lemma fac_low (hc1 : c ≤ 1) (hab : a < b) {r : ℝ} (hr : r ≤ a) : fac c a b r = c := by
  have h1 : (r - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  exact max_eq_left ((min_le_right _ _).trans (by nlinarith))

private lemma fac_high (hc1 : c ≤ 1) (hab : a < b) {r : ℝ} (hr : b ≤ r) : fac c a b r = 1 := by
  have h1 : 1 ≤ (r - a) / (b - a) := by rw [le_div_iff₀ (by linarith)]; linarith
  rw [fac, min_eq_left (by nlinarith)]; exact max_eq_right hc1

private lemma continuous_fac : Continuous (fac c a b) := by unfold fac; fun_prop

/-- **A radial homeomorphism**: `u ↦ c u` for `|u| ≤ a`, the identity for `|u| ≥ b`, increasing in
`|u|`. -/
theorem exists_radialHomeo (hc : 0 < c) (hc1 : c ≤ 1) (ha : 0 < a) (hab : a < b) :
    ∃ R : ℂ ≃ₜ ℂ, (∀ u, ‖u‖ ≤ a → R u = c * u) ∧ (∀ u, b ≤ ‖u‖ → R u = u) ∧
      ∀ u u', ‖u‖ < ‖u'‖ → ‖R u‖ < ‖R u'‖ := by
  set m := fac c a b with hm
  have hmp : ∀ r, 0 < m r := fac_pos hc
  let f : ℂ → ℂ := fun u => (m ‖u‖ : ℂ) * u
  have hn : ∀ u, ‖f u‖ = m ‖u‖ * ‖u‖ := fun u => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hmp _).le]
  have hlt : ∀ r r' : ℝ, 0 ≤ r → r < r' → m r * r < m r' * r' := fun r r' h0 h =>
    (mul_le_mul_of_nonneg_right (fac_mono hc1 hab h.le) h0).trans_lt
      (mul_lt_mul_of_pos_left h (hmp r'))
  have hlt' : ∀ u u' : ℂ, ‖u‖ < ‖u'‖ → ‖f u‖ < ‖f u'‖ := fun u u' h => by
    rw [hn, hn]; exact hlt _ _ (norm_nonneg _) h
  have hfc : Continuous f :=
    (Complex.continuous_ofReal.comp (continuous_fac.comp continuous_norm)).mul continuous_id
  have hinj : Injective f := fun u u' h => by
    have h1 : ‖u‖ = ‖u'‖ := by
      rcases lt_trichotomy ‖u‖ ‖u'‖ with h2 | h2 | h2
      · exact absurd (congrArg norm h) (hlt' _ _ h2).ne
      · exact h2
      · exact absurd (congrArg norm h) (hlt' _ _ h2).ne'
    have h3 : (m ‖u‖ : ℂ) * u = m ‖u'‖ * u' := h
    rw [h1] at h3
    exact mul_left_cancel₀ (by exact_mod_cast (hmp _).ne') h3
  have hsurj : Surjective f := fun w => by
    -- the radius
    have hcont : ContinuousOn (fun r => m r * r) (Icc 0 (‖w‖ + b)) :=
      (continuous_fac.mul continuous_id).continuousOn
    have h1 : ‖w‖ ∈ Icc (m 0 * 0) (m (‖w‖ + b) * (‖w‖ + b)) := by
      rw [hm, fac_high (r := ‖w‖ + b) hc1 hab (by linarith [norm_nonneg w])]
      exact ⟨by simp, by linarith⟩
    obtain ⟨r, hr, hrw⟩ := intermediate_value_Icc (by linarith [norm_nonneg w]) hcont h1
    refine ⟨((m r)⁻¹ : ℝ) * w, ?_⟩
    have h2 : ‖(((m r)⁻¹ : ℝ) : ℂ) * w‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 (hmp r)).le, ← hrw]
      simp only
      rw [← mul_assoc, inv_mul_cancel₀ (hmp r).ne', one_mul]
    change (m ‖(((m r)⁻¹ : ℝ) : ℂ) * w‖ : ℂ) * _ = w
    rw [h2, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (hmp r).ne']; simp
  have hprop : IsProperMap f := by
    refine isProperMap_iff_tendsto_cocompact.2 ⟨hfc, ?_⟩
    refine tendsto_cocompact_of_tendsto_dist_comp_atTop 0 ?_
    refine tendsto_atTop_mono' _ ?_ (tendsto_norm_cocompact_atTop (E := ℂ))
    filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually_ge_atTop b] with u hu
    rw [dist_zero_right, hn, hm, fac_high hc1 hab hu, one_mul]
  have hH : IsHomeomorph f :=
    isHomeomorph_iff_continuous_isClosedMap_bijective.2 ⟨hfc, hprop.isClosedMap, hinj, hsurj⟩
  refine ⟨hH.homeomorph f, fun u hu => ?_, fun u hu => ?_, hlt'⟩
  · change (m ‖u‖ : ℂ) * u = _
    rw [hm, fac_low hc1 hab hu]
  · change (m ‖u‖ : ℂ) * u = _
    rw [hm, fac_high hc1 hab hu]; simp

end Radial

/-! ## 2. Moving finitely many points -/

section Moves

variable {K : Type} [Fintype K]

/-- **Moving finitely many points.** -/
theorem exists_pointMoves {x : ℕ → K → ℂ} {w : K → ℂ} (hw : Injective w)
    (hx : ∀ i, Tendsto (fun n => x n i) atTop (𝓝 (w i))) :
    ∃ (η R : ℝ) (Θ : ℕ → ℂ ≃ₜ ℂ), 0 < η ∧ 1 ≤ R ∧ (∀ i, ‖w i‖ + η < R) ∧
      (∀ i j, i ≠ j → 2 * η < ‖w i - w j‖) ∧
      (∀ᶠ n in atTop, ∀ i u, ‖u‖ ≤ η → Θ n (w i + u) = x n i + u) ∧
      (∀ n z, R ≤ ‖z‖ → Θ n z = z) ∧
      ∀ z, PointJetConv ⊤ atTop (fun n => Θ n) (fun z => z) z := by
  classical
  -- the radius of the balls
  obtain ⟨η, hη, hsep⟩ : ∃ η : ℝ, 0 < η ∧ ∀ i j, i ≠ j → 4 * η < ‖w i - w j‖ := by
    have h1 : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ p : K × K, p.1 ≠ p.2 → 4 * η < ‖w p.1 - w p.2‖ := by
      refine eventually_all.2 fun p => ?_
      by_cases hp : p.1 = p.2
      · exact Eventually.of_forall fun _ h => absurd hp h
      · have h2 : Tendsto (fun η : ℝ => 4 * η) (𝓝[>] 0) (𝓝 (4 * 0)) :=
          (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        rw [mul_zero] at h2
        filter_upwards [h2.eventually_lt_const (norm_pos_iff.2 (sub_ne_zero.2 (hw.ne hp)))] with η h _
        exact h
    obtain ⟨η, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨η, h3, fun i j h => h2 (i, j) h⟩
  set R : ℝ := 1 + ∑ i, ‖w i‖ + 2 * η with hR
  have hwR : ∀ i, ‖w i‖ ≤ ∑ i, ‖w i‖ := fun i =>
    Finset.single_le_sum (f := fun i => ‖w i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  -- the cut-off functions
  let χ : ∀ i, ContDiffBump (w i) := fun i => ⟨η, 2 * η, hη, by linarith⟩
  have hχ1 : ∀ i u, ‖u‖ ≤ η → χ i (w i + u) = 1 := fun i u hu =>
    (χ i).one_of_mem_closedBall (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hu)
  have hχ0 : ∀ i z, 2 * η ≤ ‖z - w i‖ → χ i z = 0 := fun i z hz =>
    (χ i).zero_of_le_dist (by rw [dist_eq_norm]; exact hz)
  have hχs : ∀ i, ContDiff ℝ ∞ (χ i) := fun i => (χ i).contDiff
  -- the map as a function of the displacements
  let G : (K → ℂ) × ℂ → ℂ := fun p => p.2 + ∑ i, (χ i p.2 : ℝ) • p.1 i
  have hG : ContDiff ℝ ∞ G := by
    refine contDiff_snd.add (ContDiff.sum fun i _ => ?_)
    exact ((hχs i).comp contDiff_snd).smul ((contDiff_apply ℝ ℂ i).comp contDiff_fst)
  let d : ℕ → K → ℂ := fun n i => x n i - w i
  have hd : Tendsto d atTop (𝓝 0) := tendsto_pi_nhds.2 fun i => by
    simpa using (hx i).sub_const (w i)
  -- the Lipschitz constant
  obtain ⟨L, hL⟩ : ∃ L : ℝ≥0, ∀ i, LipschitzWith L (χ i) := by
    have h1 : ∀ i, ∃ L : ℝ≥0, LipschitzWith L (χ i) := fun i =>
      ((hχs i).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).lipschitzWith_of_hasCompactSupport
        (χ i).hasCompactSupport one_ne_zero
    choose L hL using h1
    exact ⟨∑ i, L i, fun i => (hL i).weaken (Finset.single_le_sum (fun _ _ => zero_le)
      (Finset.mem_univ i))⟩
  have hlip : ∀ v : K → ℂ, ∀ z z', ‖G (v, z) - G (v, z') - (z - z')‖ ≤
      (L * ∑ i, ‖v i‖) * ‖z - z'‖ := by
    intro v z z'
    have e : G (v, z) - G (v, z') - (z - z') = ∑ i, (χ i z - χ i z' : ℝ) • v i := by
      simp only [G, sub_smul, Finset.sum_sub_distrib]; ring
    rw [e, Finset.mul_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul]
    have h1 := (hL i).dist_le_mul z z'
    rw [dist_eq_norm, dist_eq_norm] at h1
    calc _ ≤ (L * ‖z - z'‖) * ‖v i‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = _ := by ring
  have hsmall : ∀ᶠ n in atTop, L * ∑ i, ‖d n i‖ ≤ 1 / 2 := by
    have h1 : Tendsto (fun n => L * ∑ i, ‖d n i‖) atTop (𝓝 (L * ∑ _i : K, (0 : ℝ))) :=
      (tendsto_finsetSum _ fun i _ => by
        simpa using ((tendsto_pi_nhds.1 hd) i).norm).const_mul _
    rw [Finset.sum_const_zero, mul_zero] at h1
    exact (h1.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)).mono fun _ h => h.le
  have hhom : ∀ n, L * ∑ i, ‖d n i‖ ≤ 1 / 2 → ∃ H : ℂ ≃ₜ ℂ, ∀ z, H z = G (d n, z) := by
    intro n hn
    have hA : ApproximatesLinearOn (fun z => G (d n, z))
        ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) univ (1 / 2 : ℝ≥0) := by
      refine ?_
      intro z _ z' _
      have := (hlip (d n) z z').trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
      change ‖G (d n, z) - G (d n, z') - (z - z')‖ ≤ ((1 / 2 : ℝ≥0) : ℝ) * ‖z - z'‖
      push_cast; exact this
    refine ⟨hA.toHomeomorph _ (Or.inr ?_), fun z => rfl⟩
    have h1 : ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊ = 1 := by
      have : ‖ContinuousLinearMap.id ℝ ℂ‖ = 1 := ContinuousLinearMap.norm_id
      exact NNReal.eq this
    rw [h1, inv_one]
    exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1)
  let Θ : ℕ → ℂ ≃ₜ ℂ := fun n => if h : L * ∑ i, ‖d n i‖ ≤ 1 / 2 then (hhom n h).choose
    else Homeomorph.refl ℂ
  have hΘ : ∀ n, L * ∑ i, ‖d n i‖ ≤ 1 / 2 → ∀ z, Θ n z = G (d n, z) := fun n h z => by
    simp only [Θ, dif_pos h]; exact (hhom n h).choose_spec z
  refine ⟨η, R, Θ, hη, ?_, fun i => ?_, fun i j h => by linarith [hsep i j h], ?_, ?_, ?_⟩
  · have : 0 ≤ ∑ i, ‖w i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  · linarith [hwR i]
  · filter_upwards [hsmall] with n hn i u hu
    rw [hΘ n hn]
    have h1 : ∑ j, (χ j (w i + u) : ℝ) • d n j = d n i := by
      rw [Finset.sum_eq_single i, hχ1 i u hu, one_smul]
      · intro j _ hj
        rw [hχ0 j, zero_smul]
        have h2 := hsep i j (Ne.symm hj)
        have h3 := norm_sub_norm_le (w i - w j) (-u)
        rw [norm_neg] at h3
        rw [show w i + u - w j = w i - w j - -u by ring]
        linarith
      · exact fun h => absurd (Finset.mem_univ i) h
    change w i + u + ∑ j, (χ j (w i + u) : ℝ) • d n j = _
    rw [h1]; simp only [d]; ring
  · intro n z hz
    by_cases hn : L * ∑ i, ‖d n i‖ ≤ 1 / 2
    · rw [hΘ n hn]
      change z + ∑ j, (χ j z : ℝ) • d n j = z
      rw [Finset.sum_eq_zero, add_zero]
      intro j _
      rw [hχ0 j, zero_smul]
      linarith [norm_sub_norm_le z (w j), hwR j]
    · simp only [Θ, dif_neg hn]; rfl
  · intro z
    have h1 : PointJetConv ⊤ atTop (fun n z => G (d n, z)) (fun z => G (0, z)) z := by
      refine PointJetConv.smooth_comp (f := fun n z => (d n, z)) (g := fun z => ((0 : K → ℂ), z))
        (g₂ := G) (Eventually.of_forall fun p => hG.contDiffAt) ?_
      exact (PointJetConv.of_const hd).prodMk (PointJetConv.const (Eventually.of_forall fun _ =>
        contDiffAt_id))
    refine h1.congr ?_ (Eventually.of_forall fun z => ?_)
    · filter_upwards [hsmall.prod_inl (𝓝 z)] with p hp using hΘ p.1 hp p.2
    · simp [G]

end Moves

end GWMemoir.General
