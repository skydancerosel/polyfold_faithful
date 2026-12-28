import SFT.Compactness.AvoidingDiscs
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Finitely many points which meet all discs of large area

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 10.2.1: the number of marked points which one has to add before the gradient is bounded is at most a constant which depends only on
the energy.  There the points are added in pairs for a sequence of curves, and each step gives a bubble with a least energy.  Here the points are chosen for a single curve, before any limit.  The statements and the proofs are ours; only the area of the curve is used,
as a measure on the surface.

* **`exists_good_disc`**: a measure on the unit disc with mass at least `ħ` on `D(1/2)` has a disc `D(z, r)` of mass at least `ħ / N` such that all discs of radius `r/2` with centre in `D(z, 2r)` have smaller mass; `N` is absolute.
* **`exists_points_meeting_large_discs`**: let `ν` be a measure without atoms on a surface, of total mass at most `Λ`.  There are at most `K(ħ, Λ)` points such that each embedded disc `φ(𝔻)`, with `ν(φ(D(1/2))) ≥ ħ`, contains one of them.
-/

set_option autoImplicit false
set_option linter.style.longLine false

open Set Function Filter Topology Metric MeasureTheory
open scoped Real ENNReal

noncomputable section

universe u

namespace SFT.Compactness

/-! ## 1. The choice of a disc -/

/-- A measure without atoms which is finite on `D(7/8)` is uniformly small on small discs with centre in `D(3/4)`. -/
theorem exists_radius_small (μ : Measure ℂ) [NullSingletonClass μ] (hμ : μ (closedBall 0 (7 / 8)) ≠ ∞) {ε : ℝ≥0∞} (hε : ε ≠ 0) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ closedBall (0 : ℂ) (3 / 4), μ (ball z ρ) < ε := by
  have h1 : ∀ z ∈ closedBall (0 : ℂ) (3 / 4), ∃ ρ : ℝ, 0 < ρ ∧ μ (ball z ρ) < ε := fun z hz => by
    have h2 : Tendsto (fun ρ => μ (closedBall z ρ)) (𝓝[>] 0) (𝓝 (μ (⋂ ρ > (0 : ℝ), closedBall z ρ))) := by
      refine tendsto_measure_biInter_gt (fun ρ _ => isClosed_closedBall.measurableSet.nullMeasurableSet) (fun _ _ _ h => closedBall_subset_closedBall h) ⟨1 / 8, by norm_num, ne_top_of_le_ne_top hμ (measure_mono ?_)⟩
      refine closedBall_subset_closedBall' ?_
      rw [mem_closedBall] at hz; linarith
    have h3 : ⋂ ρ > (0 : ℝ), closedBall z ρ = {z} := by
      ext w
      simp only [mem_iInter, mem_closedBall, mem_singleton_iff]
      exact ⟨fun h => dist_le_zero.1 (le_of_forall_gt_imp_ge_of_dense h), fun h ρ hρ => by rw [h, dist_self]; exact hρ.le⟩
    rw [h3, measure_singleton] at h2
    obtain ⟨ρ, hρ, hρ0⟩ := ((h2.eventually (gt_mem_nhds (pos_iff_ne_zero.2 hε))).and self_mem_nhdsWithin).exists
    exact ⟨ρ, hρ0, (measure_mono ball_subset_closedBall).trans_lt hρ⟩
  choose! R hR0 hR using h1
  obtain ⟨ρ, hρ, h⟩ := lebesgue_number_lemma_of_metric (isCompact_closedBall (0 : ℂ) (3 / 4)) (c := fun z : closedBall (0 : ℂ) (3 / 4) => ball (z : ℂ) (R z)) (fun _ => isOpen_ball) fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, mem_ball_self (hR0 z hz)⟩
  refine ⟨ρ, hρ, fun z hz => ?_⟩
  obtain ⟨w, hw⟩ := h z hz
  exact (measure_mono hw).trans_lt (hR w w.2)

/-- **The choice of a disc.**  There is an absolute `N` such that: if `μ` has no atoms, is finite on `D(7/8)`, and has mass at least `ħ` on `D(1/2)`, there is a disc `D(z, r)` with `D(z, 3r) ⊆ D(0, 3/4)` and mass at least `ħ / N`, such that all discs of radius
`r/2` with centre in `D(z, 2r)` have mass less than `ħ / N`.  Proof: a disc of radius `1/24` has this mass, and one passes to discs of half the radius as long as possible. -/
theorem exists_good_disc : ∃ N : ℕ, 0 < N ∧ ∀ (μ : Measure ℂ) [NullSingletonClass μ], μ (closedBall 0 (7 / 8)) ≠ ∞ → ∀ ħ : ℝ≥0∞, ħ ≠ 0 → ħ ≤ μ (ball 0 (1 / 2)) →
    ∃ (z : ℂ) (r : ℝ), 0 < r ∧ ball z (3 * r) ⊆ ball 0 (3 / 4) ∧ ħ / N ≤ μ (ball z r) ∧ ∀ w ∈ ball z (2 * r), μ (ball w (r / 2)) < ħ / N := by
  obtain ⟨t, htB, htf, hcov⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).finite_cover_balls (e := 1 / 24) (by norm_num)
  lift t to Finset ℂ using htf
  have hN : 0 < t.card := by
    rw [Finset.card_pos]
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simpa [h] using hcov (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 2))
  refine ⟨t.card, hN, fun μ _ hμ ħ hħ hm => ?_⟩
  set η := ħ / (t.card : ℝ≥0∞) with hη
  have hη0 : η ≠ 0 := ENNReal.div_ne_zero.2 ⟨hħ, ENNReal.natCast_ne_top _⟩
  -- a first disc
  obtain ⟨z₀, hz₀, h0⟩ : ∃ z ∈ t, η ≤ μ (ball z (1 / 24)) := by
    by_contra hcon
    push Not at hcon
    have hne : t.Nonempty := Finset.card_pos.1 hN
    have h1 : μ (ball 0 (1 / 2)) ≤ ∑ z ∈ t, μ (ball z (1 / 24)) := (measure_mono (ball_subset_closedBall.trans hcov)).trans (measure_biUnion_finset_le t _)
    have h2 : ∑ z ∈ t, μ (ball z (1 / 24)) < ∑ _z ∈ t, η := ENNReal.sum_lt_sum_of_nonempty hne hcon
    rw [Finset.sum_const, nsmul_eq_mul, hη, ENNReal.mul_div_cancel (by exact_mod_cast hN.ne') (ENNReal.natCast_ne_top _)] at h2
    exact absurd (hm.trans h1) (not_le.2 h2)
  -- the radii `2^{-k} / 24`
  let R : ℕ → ℝ := fun k => 1 / 24 * (1 / 2) ^ k
  have hRp : ∀ k, 0 < R k := fun k => by positivity
  have hRs : ∀ k, R (k + 1) = R k / 2 := fun k => by simp only [R, pow_succ]; ring
  have hR1 : ∀ k, R k ≤ 1 / 24 := fun k => by
    have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    simp only [R]; linarith
  let Q : ℕ → Prop := fun k => ∃ z : ℂ, ‖z‖ ≤ 1 / 2 + 4 * (1 / 24 - R k) ∧ η ≤ μ (ball z (R k))
  have hQ0 : Q 0 := ⟨z₀, by have := mem_closedBall_zero_iff.1 (htB hz₀); simpa [R] using this, by simpa [R] using h0⟩
  obtain ⟨ρ, hρ, hsm⟩ := exists_radius_small μ hμ hη0
  obtain ⟨k₀, hk₀⟩ : ∃ k, R k < ρ := by
    have : Tendsto R atTop (𝓝 (1 / 24 * 0)) := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
    rw [mul_zero] at this
    exact (this.eventually (gt_mem_nhds hρ)).exists
  have hQb : ∀ k, k₀ ≤ k → ¬ Q k := by
    rintro k hk ⟨z, hz, h1⟩
    have h2 : R k ≤ R k₀ := by exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk) (by norm_num)
    refine absurd (h1.trans (measure_mono (ball_subset_ball (h2.trans hk₀.le)))) (not_le.2 (hsm z ?_))
    rw [mem_closedBall_zero_iff]; linarith [hRp k]
  -- the last disc
  obtain ⟨k, ⟨z, hz, h1⟩, hk⟩ : ∃ k, Q k ∧ ¬ Q (k + 1) := by
    by_contra hcon
    push Not at hcon
    exact hQb k₀ le_rfl (Nat.rec hQ0 (fun k h => hcon k h) k₀)
  refine ⟨z, R k, hRp k, fun w hw => ?_, h1, fun w hw => ?_⟩
  · rw [mem_ball_iff_norm] at hw
    rw [mem_ball_zero_iff]
    calc ‖w‖ = ‖(w - z) + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ < _ := by linarith [hR1 k, hRp k]
  · by_contra h2
    rw [not_lt, ← hRs] at h2
    refine hk ⟨w, ?_, h2⟩
    rw [mem_ball_iff_norm] at hw
    calc ‖w‖ = ‖(w - z) + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ _ := by rw [hRs]; linarith

/-! ## 2. The points -/

/-- A finite net in a disc, with an absolute number of points. -/
theorem exists_net {δ : ℝ} (hδ : 0 < δ) : ∃ m : ℕ, ∀ (z : ℂ) (r : ℝ), 0 < r → ∃ N : Finset ℂ, N.card ≤ m ∧ (N : Set ℂ) ⊆ ball z (3 * r) ∧ ∀ p ∈ ball z (3 * r), ∃ q ∈ N, ‖q - p‖ < δ * r := by
  classical
  obtain ⟨t, htB, htf, hcov⟩ := finite_approx_of_totallyBounded ((isCompact_closedBall (0 : ℂ) 3).totallyBounded.subset ball_subset_closedBall) δ hδ
  lift t to Finset ℂ using htf
  refine ⟨t.card, fun z r hr => ⟨t.image fun q => z + r * q, Finset.card_image_le, ?_, fun p hp => ?_⟩⟩
  · intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    have := mem_ball_zero_iff.1 (htB hq)
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    nlinarith
  · have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [mem_ball_iff_norm] at hp
    have h1 : (p - z) / r ∈ ball (0 : ℂ) 3 := by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_iff₀ hr]; exact hp
    obtain ⟨q, hq, hq'⟩ := mem_iUnion₂.1 (hcov h1)
    rw [mem_ball_iff_norm, norm_sub_rev] at hq'
    refine ⟨z + r * q, Finset.mem_image_of_mem _ hq, ?_⟩
    calc ‖z + r * q - p‖ = ‖(r : ℂ) * (q - (p - z) / r)‖ := by congr 1; field_simp; ring
      _ = r * ‖q - (p - z) / r‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      _ < _ := by nlinarith

section Points

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The measure `ν` on the unit disc, in the chart `f`. -/
def discMeasure (ν : Measure Y) (f : OpenPartialHomeomorph Y ℂ) : Measure ℂ := (ν.restrict (over f (ball 0 1))).map f

omit [T2Space Y] in
theorem aemeasurable_over (ν : Measure Y) (f : OpenPartialHomeomorph Y ℂ) : AEMeasurable f (ν.restrict (over f (ball 0 1))) :=
  ContinuousOn.aemeasurable (f.continuousOn.mono fun _ h => h.1) (isOpen_over isOpen_ball).measurableSet

omit [T2Space Y] in
theorem discMeasure_apply (ν : Measure Y) (f : OpenPartialHomeomorph Y ℂ) (hf : ball 0 1 ⊆ f.target) {A : Set ℂ} (hA : MeasurableSet A) (hA1 : A ⊆ ball 0 1) : discMeasure ν f A = ν (f.symm '' A) := by
  have ho : MeasurableSet (over f (ball 0 1)) := (isOpen_over isOpen_ball).measurableSet
  rw [discMeasure, Measure.map_apply_of_aemeasurable (aemeasurable_over ν f) hA, Measure.restrict_apply' ho, ← over_eq_image (hA1.trans hf)]
  congr 1
  ext x
  exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, hA1 h.2⟩⟩

instance nullSingleton_discMeasure (ν : Measure Y) [NullSingletonClass ν] (f : OpenPartialHomeomorph Y ℂ) : NullSingletonClass (discMeasure ν f) := ⟨fun z => by
  have ho : MeasurableSet (over f (ball 0 1)) := (isOpen_over isOpen_ball).measurableSet
  rw [discMeasure, Measure.map_apply_of_aemeasurable (aemeasurable_over ν f) (measurableSet_singleton z), Measure.restrict_apply' ho]
  refine measure_mono_null (t := {f.symm z}) ?_ (measure_singleton _)
  rintro x ⟨h1, h2⟩
  rw [mem_singleton_iff, ← show f x = z from h1, f.left_inv h2.1]⟩

end Points

/-- **Finitely many points which meet all discs of large area.**  For `ħ > 0` and `Λ` there is `K` such that: let `ν` be a measure without atoms on a surface `Y`, of total mass at most `Λ`, and let `S` be a set of holomorphic embeddings of the unit disc, given as the
charts `φ⁻¹`.  Then there are at most `K` points, all in images of discs of `S`, such that each disc `φ(𝔻)` of `S` with `ν(φ(D(1/2))) ≥ ħ` contains one of them.  If all discs of `S` avoid some special points, so do the new points.
Proof: if a large disc `φ` avoids the points chosen so far, one takes the disc `D(z, r)` of `exists_good_disc` for `ν` in `φ`, and adds the image of a fine net in `D(z, 3r)`.  By `exists_net_radius` no later large disc meets `φ(D(z, r))`.  So the sets
`φ(D(z, r))` are disjoint, and each has mass at least `ħ / N`. -/
theorem exists_points_meeting_large_discs {ħ : ℝ} (hħ : 0 < ħ) (Λ : ℝ) : ∃ K : ℕ, ∀ (Y : Type u) [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y) [NullSingletonClass ν], ν univ ≤ ENNReal.ofReal Λ →
    ∀ S : Set (OpenPartialHomeomorph Y ℂ), (∀ f ∈ S, ball 0 1 ⊆ f.target) → (∀ e ∈ S, ∀ f ∈ S, HolChange e f) →
      ∃ T : Finset Y, T.card ≤ K ∧ (∀ x ∈ T, ∃ f ∈ S, x ∈ f.symm '' ball 0 1) ∧ ∀ f ∈ S, ENNReal.ofReal ħ ≤ ν (f.symm '' ball 0 (1 / 2)) → ∃ x ∈ T, x ∈ f.symm '' ball 0 1 := by
  classical
  obtain ⟨n, hn, hgood⟩ := exists_good_disc
  obtain ⟨δ, hδ, hrad⟩ := exists_net_radius.{u} (κ := 1 / 2) (by norm_num)
  obtain ⟨m, hnet⟩ := exists_net hδ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨k₀, hk₀, hk0⟩ : ∃ k : ℕ, Λ < k * (ħ / n) ∧ 0 < k := by
    obtain ⟨k, hk⟩ := exists_nat_gt (Λ / (ħ / n))
    rw [div_lt_iff₀ (by positivity)] at hk
    exact ⟨k + 1, hk.trans_le (by gcongr; simp), k.succ_pos⟩
  refine ⟨m * k₀, fun Y _ _ _ _ ν _ hν S hS hSS => ?_⟩
  have hη : ENNReal.ofReal ħ / n = ENNReal.ofReal (ħ / n) := by rw [ENNReal.ofReal_div_of_pos hn', ENNReal.ofReal_natCast]
  have hηħ : ENNReal.ofReal (ħ / n) ≤ ENNReal.ofReal ħ := ENNReal.ofReal_le_ofReal (div_le_self hħ.le (by exact_mod_cast hn))
  by_contra hcon
  -- the points and the discs after `k` steps
  have key : ∀ k : ℕ, k ≤ k₀ → ∃ (T : Finset Y) (V : Set Y), T.card ≤ m * k ∧ (∀ x ∈ T, ∃ f ∈ S, x ∈ f.symm '' ball 0 1) ∧ MeasurableSet V ∧ ENNReal.ofReal (k * (ħ / n)) ≤ ν V ∧
      ∀ f ∈ S, ENNReal.ofReal ħ ≤ ν (f.symm '' ball 0 (1 / 2)) → (∀ x ∈ T, x ∉ f.symm '' ball 0 1) → Disjoint (f.symm '' closedBall 0 (7 / 8)) V := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨∅, ∅, by simp, by simp, MeasurableSet.empty, by simp, fun _ _ _ _ => disjoint_empty _⟩
    | succ k ih =>
      intro hk
      obtain ⟨T, V, hT, hTS, hV, hVν, hdis⟩ := ih (by omega)
      obtain ⟨f, hfS, hfl, hfT⟩ : ∃ f ∈ S, ENNReal.ofReal ħ ≤ ν (f.symm '' ball 0 (1 / 2)) ∧ ∀ x ∈ T, x ∉ f.symm '' ball 0 1 := by
        by_contra h
        push Not at h
        exact hcon ⟨T, hT.trans (Nat.mul_le_mul_left _ (by omega)), hTS, h⟩
      have hf := hS f hfS
      have hsub : ∀ {a : ℝ}, a < 1 → closedBall (0 : ℂ) a ⊆ ball 0 1 := fun h => closedBall_subset_ball h
      have hm := discMeasure_apply ν f hf (measurableSet_ball (x := (0 : ℂ)) (ε := 1 / 2)) (ball_subset_ball (by norm_num))
      obtain ⟨z, r, hr, hzr, hz1, hz2⟩ := hgood (discMeasure ν f) (by
        rw [discMeasure_apply ν f hf isClosed_closedBall.measurableSet (hsub (by norm_num))]
        exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((measure_mono (subset_univ _)).trans hν)) (ENNReal.ofReal ħ) (ENNReal.ofReal_pos.2 hħ).ne' (by rw [hm]; exact hfl)
      rw [hη] at hz1
      have hz3 : ball z r ⊆ ball 0 (3 / 4) := (ball_subset_ball (by linarith)).trans hzr
      have h34 : ball (0 : ℂ) (3 / 4) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
      rw [discMeasure_apply ν f hf measurableSet_ball (hz3.trans h34)] at hz1
      obtain ⟨N, hNc, hNs, hNd⟩ := hnet z r hr
      have hAo : IsOpen (f.symm '' ball z r) := f.symm.isOpen_image_of_subset_source isOpen_ball ((hz3.trans h34).trans hf)
      refine ⟨T ∪ N.image f.symm, V ∪ f.symm '' ball z r, ?_, ?_, hV.union hAo.measurableSet, ?_, fun g hgS hgl hgT => ?_⟩
      · calc (T ∪ N.image f.symm).card ≤ T.card + (N.image f.symm).card := Finset.card_union_le _ _
          _ ≤ m * k + m := add_le_add hT (Finset.card_image_le.trans hNc)
          _ = _ := by ring
      · intro x hx
        rcases Finset.mem_union.1 hx with h | h
        · exact hTS x h
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h
          exact ⟨f, hfS, mem_image_of_mem _ (h34 (hzr (hNs hq)))⟩
      · have hd : Disjoint V (f.symm '' ball z r) := ((hdis f hfS hfl hfT).mono_left (image_mono (hz3.trans ((ball_subset_ball (by norm_num)).trans ball_subset_closedBall)))).symm
        rw [measure_union hd hAo.measurableSet, show ((k + 1 : ℕ) : ℝ) * (ħ / n) = k * (ħ / n) + ħ / n by push_cast; ring, ENNReal.ofReal_add (by positivity) (by positivity)]
        exact add_le_add hVν hz1
      · refine disjoint_union_right.2 ⟨hdis g hgS hgl fun x hx => hgT x (Finset.mem_union_left _ hx), ?_⟩
        rw [disjoint_left]
        rintro _ ⟨t₀, ht₀, rfl⟩ ⟨w, hw, hw'⟩
        have h1 := hrad Y f g (hSS f hfS g hgS) (hS g hgS) z r N hr ((hzr.trans h34).trans hf) hNs hNd
          (fun t ht q hq e0 => hgT (f.symm q) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq)) ⟨t, ht, e0⟩) t₀ ht₀ w hw hw'.symm
        have hwr : ball w (1 / 2 * r) ⊆ ball 0 1 := by
          refine (ball_subset_ball' ?_).trans (hzr.trans h34)
          rw [mem_ball] at hw; linarith
        have h2 : g.symm '' ball 0 (1 / 2) ⊆ f.symm '' ball w (1 / 2 * r) := by
          rw [← over_eq_image (hwr.trans hf)]
          rintro _ ⟨t, ht, rfl⟩
          exact h1 t (ball_subset_closedBall (ball_subset_ball (by norm_num) ht))
        have h3 := hz2 w (ball_subset_ball (by linarith) hw)
        rw [show r / 2 = 1 / 2 * r by ring, discMeasure_apply ν f hf measurableSet_ball hwr, hη] at h3
        exact absurd (hgl.trans (measure_mono h2)) (not_le.2 (h3.trans_le hηħ))
  obtain ⟨T, V, -, -, -, hVν, -⟩ := key k₀ le_rfl
  have h1 := (hVν.trans (measure_mono (subset_univ _))).trans hν
  have h2 : 0 < (k₀ : ℝ) * (ħ / n) := mul_pos (by exact_mod_cast hk0) (by positivity)
  exact absurd ((ENNReal.ofReal_lt_ofReal_iff h2).2 hk₀) (not_lt.2 h1)

end SFT.Compactness
