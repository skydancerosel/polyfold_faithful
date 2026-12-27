import SFT.Building.StraightenEnd

/-!
# The straightening of one end at a large depth

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8 and 11.2, and Definition 16.4; Notes II, Section 3.

A map `w(s, t)` is asymptotic to the orbit cylinder `(ε T s + c, γ(ε k t + m))`.

* **`eventually_strDom`**: for large `L` the loop `w(L, ·)` is in the domain of the averages, the averages at the depth `L` are near `c` and `m`, and the values which are joined in `L + 1 ≤ s ≤ L + 3` lie in the
  tube around `Q` and are near those of `w`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric MeasureTheory
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT

local notation "S¹" => AddCircle (1 : ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] {C : StdChoice E Q} {P : PeriodicOrbit E Q}

/-- `e ∘ γ` as a continuous loop. -/
def StdLoop.loop (G : StdLoop C P) : C(S¹, RN C.N) := ⟨fun t => C.emb (G.γ.1 t), C.isEmb.contMDiff.continuous.comp (isCircleEmbedding_iff_isLoopEmbedding.2 ⟨G.γ.2.smooth, G.γ.2.inj, G.γ.2.immersion⟩).contMDiff.continuous⟩

/-- **The straightening at a large depth.** -/
theorem eventually_strDom (G : StdLoop C P) (ε : ℤ) {w : ℝ × ℝ → ℝ × Q} {S₀ c : ℝ} {m : S¹} (hw : ContinuousOn w {p | S₀ ≤ p.1}) (per : ∀ s, S₀ ≤ s → ∀ t, w (s, t + 1) = w (s, t))
    (hlim : ∀ η > 0, ∃ S, ∀ p : ℝ × ℝ, S ≤ p.1 → |(w p).1 - (ε * P.T * p.1 + c)| < η ∧ ‖C.emb (w p).2 - C.emb (G.γ.1 ((ε * P.k : ℤ) • (p.2 : S¹) + m))‖ < η) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L in atTop, StrDom G ε L w ∧ |sliceMean L w - ε * P.T * L - c| < η ∧ ‖slicePhase G ε L w - m‖ < η ∧
      ∀ p : ℝ × ℝ, L + 1 ≤ p.1 → p.1 ≤ L + 3 → joinVal G ε L w p ∈ C.tube ∧ ‖joinVal G ε L w p - C.emb (w p).2‖ < η := by
  set κ : ℤ := ε * P.k with hκ
  let A := G.avg
  let ℓ : S¹ → C(S¹, RN C.N) := coveredLoop G.loop κ
  have hℓ : ℓ m ∈ degreeLoops A.toFun A.domain κ := AveragingCoordinate.coveredLoop_mem (γ := G.loop) A κ m
  have hav : loopAverage A.toFun κ (ℓ m) = m := AveragingCoordinate.loopAverage_coveredLoop (γ := G.loop) A κ m
  -- the tube around the loop
  obtain ⟨ν, hν, hT⟩ := (isCompact_range (ℓ m).continuous).exists_thickening_subset_open C.isOpen_tube (by rintro _ ⟨t, rfl⟩; exact C.mem_tube _)
  set η' : ℝ := min η ν / 4 with hη'
  have hη0 : 0 < η' := by positivity
  have a1 : 4 * η' ≤ η := by rw [hη']; linarith [min_le_left η ν]
  have a2 : 4 * η' ≤ ν := by rw [hη']; linarith [min_le_right η ν]
  -- the loops near `ℓ m`
  obtain ⟨ρ₁, hρ₁, h1⟩ := Metric.continuousAt_iff.1 ((continuous_coveredLoop G.loop κ).continuousAt (x := m)) η' hη0
  have cav : ContinuousAt (loopAverage A.toFun κ) (ℓ m) :=
    (contMDiffOn_loopAverage A.isOpen_domain A.contMDiffOn κ).continuousOn.continuousAt ((isOpen_degreeLoops A.isOpen_domain A.contMDiffOn.continuousOn κ).mem_nhds hℓ)
  obtain ⟨ρ₂, hρ₂, h2⟩ := Metric.eventually_nhds_iff.1 ((cav.eventually (Metric.ball_mem_nhds _ (lt_min hρ₁ hη))).and ((isOpen_degreeLoops A.isOpen_domain A.contMDiffOn.continuousOn κ).mem_nhds hℓ))
  obtain ⟨S, hS⟩ := hlim (min η' (ρ₂ / 2)) (lt_min hη0 (by positivity))
  filter_upwards [eventually_ge_atTop S, eventually_ge_atTop S₀] with L hL hL₀
  have hsl : Continuous fun t : ℝ => w (L, t) := continuousOn_univ.1 (hw.comp (Continuous.prodMk_right L).continuousOn fun t _ => hL₀)
  -- the loop at the depth `L`
  have pe : Function.Periodic (fun t : ℝ => C.emb (w (L, t)).2) 1 := fun t => by simp only [per L hL₀ t]
  let g : C(S¹, RN C.N) := ⟨pe.lift, continuous_quot_lift _ (C.isEmb.contMDiff.continuous.comp (continuous_snd.comp hsl))⟩
  have hg : ∀ t : ℝ, g (t : S¹) = C.emb (w (L, t)).2 := fun t => pe.lift_coe t
  have gd : dist g (ℓ m) < ρ₂ := by
    refine ((ContinuousMap.dist_le (by positivity)).2 fun x => ?_).trans_lt (half_lt_self hρ₂)
    obtain ⟨t, rfl⟩ := surjective_coeCircle x
    rw [hg, dist_eq_norm]
    exact ((hS (L, t) hL).2.trans_le (min_le_right _ _)).le
  obtain ⟨h3, h4⟩ := h2 gd
  have hph : slicePhase G ε L w = loopAverage A.toFun κ g := slicePhase_eq hg
  have hD : StrDom G ε L w := ⟨continuous_fst.comp hsl, fun t => congrArg Prod.fst (per L hL₀ t), g, h4, hg⟩
  have h5 : dist (slicePhase G ε L w) m < min ρ₁ η := by rw [hph]; rw [hav] at h3; exact h3
  refine ⟨hD, ?_, by rw [← dist_eq_norm]; exact h5.trans_le (min_le_right _ _), fun p hp hp' => ?_⟩
  · have i1 : sliceMean L w - ε * P.T * L - c = ∫ t in (0 : ℝ)..1, ((w (L, t)).1 - (ε * P.T * L + c)) := by
      have hi : IntervalIntegrable (fun t : ℝ => (w (L, t)).1) volume 0 1 := (continuous_fst.comp hsl).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub hi intervalIntegrable_const, intervalIntegral.integral_const, sliceMean]
      simp only [sub_zero, one_smul]; ring
    rw [i1, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := η') fun t _ => ?_).trans_lt (by rw [sub_zero, abs_one]; linarith)
    exact ((hS (L, t) hL).1.trans_le (min_le_left _ _)).le
  · have e1 : ∀ (m' : S¹) (t : ℝ), ℓ m' (t : S¹) = C.emb (G.γ.1 (κ • (t : S¹) + m')) := fun m' t => rfl
    have b1 : ‖C.emb (endCyl G ε L w p).2 - ℓ m (p.2 : S¹)‖ < η' := by
      have := (ContinuousMap.dist_apply_le_dist (f := ℓ (slicePhase G ε L w)) (g := ℓ m) (p.2 : S¹)).trans_lt (h1 (h5.trans_le (min_le_left _ _)))
      rwa [dist_eq_norm] at this
    have b2 : ‖C.emb (w p).2 - ℓ m (p.2 : S¹)‖ < η' := (hS p (by linarith)).2.trans_le (min_le_left _ _)
    have b3 : ‖C.emb (w p).2 - C.emb (endCyl G ε L w p).2‖ < 2 * η' := by
      have := norm_sub_le (C.emb (w p).2 - ℓ m (p.2 : S¹)) (C.emb (endCyl G ε L w p).2 - ℓ m (p.2 : S¹))
      rw [sub_sub_sub_cancel_right] at this; linarith
    obtain ⟨c1, c2⟩ := C.isCutoff.mem (p.1 - L - 2)
    have b4 : ∀ v : RN C.N, ‖C.β (p.1 - L - 2) • v‖ ≤ ‖v‖ := fun v => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg c1]; exact mul_le_of_le_one_left (norm_nonneg _) c2
    have b5 : ‖joinVal G ε L w p - ℓ m (p.2 : S¹)‖ < 3 * η' := by
      have h6 : joinVal G ε L w p - ℓ m (p.2 : S¹) = (C.emb (endCyl G ε L w p).2 - ℓ m (p.2 : S¹)) + C.β (p.1 - L - 2) • (C.emb (w p).2 - C.emb (endCyl G ε L w p).2) := by rw [joinVal]; abel
      rw [h6]
      linarith [norm_add_le (C.emb (endCyl G ε L w p).2 - ℓ m (p.2 : S¹)) (C.β (p.1 - L - 2) • (C.emb (w p).2 - C.emb (endCyl G ε L w p).2)), b4 (C.emb (w p).2 - C.emb (endCyl G ε L w p).2)]
    refine ⟨hT (mem_thickening_iff.2 ⟨_, ⟨(p.2 : S¹), rfl⟩, by rw [dist_eq_norm]; linarith⟩), ?_⟩
    have h7 := norm_sub_le (joinVal G ε L w p - ℓ m (p.2 : S¹)) (C.emb (w p).2 - ℓ m (p.2 : S¹))
    rw [sub_sub_sub_cancel_right] at h7
    linarith

end SFT
