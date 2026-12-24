import GWMemoir.General.HolomorphicBubbling

/-!
# Compactness of `J`-holomorphic maps of bounded energy away from finitely many points

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Remark 4.10 (p. 104).  `(Q, ω)` is a closed symplectic manifold and `J` is compatible with
`ω`; the domain is a fixed open subset `O` of `ℂ`.

* `removable_singularity_at`: removal of a singularity at any point.
* `exists_extension_finset`: removal of finitely many singularities.
* `Concentrates om J ε u O p`: near `p` the energy of `u k` is eventually at least `ε`.
* `Concentrates.card_mul_le`: the number of such points is bounded by the energy.
* **`exists_convergent_subsequence_off_finite`**: a sequence of `J`-holomorphic maps on `O` with
  bounded energy has a subsequence which converges in `C^∞_loc` away from a finite set of points of
  concentration, and the limit extends to a `J`-holomorphic map on `O`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold Topology ContDiff ENNReal
open Set Filter MeasureTheory Metric

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q}

/-! ## 1. Removal of finitely many points -/

/-- Removal of a singularity at the point `c`. -/
theorem removable_singularity_at [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J)
    {u : ℂ → Q} {c : ℂ} {r : ℝ} (hr : 0 < r) (hu : IsJHol J u (ball c r \ {c}))
    (hE : energy om J u (ball c r \ {c}) ≠ ⊤) :
    ∃ x : Q, IsJHol J (Function.update u c x) (ball c r) := by
  have hO : IsOpen (ball c r \ {c}) := isOpen_ball.sdiff isClosed_singleton
  have hd : ∀ a : ℂ, Differentiable ℂ fun z : ℂ => a + z := fun a => by fun_prop
  have hm : MapsTo (fun z => c + z) (ball 0 r \ {0}) (ball c r \ {c}) := fun z hz => by
    refine ⟨by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; simpa using hz.1, ?_⟩
    simpa using hz.2
  have h1 := hu.comp_hol hO (isOpen_puncturedBall r) (hd c).differentiableOn hm
  have h2 := energy_comp_hol (om := om) hu hO (isOpen_puncturedBall r) (hd c).differentiableOn hm
    (isOpen_puncturedBall r).measurableSet le_rfl fun z _ w _ hzw => add_left_cancel hzw
  obtain ⟨x, -, hx⟩ := removable_singularity hJ hr h1
    (ne_top_of_le_ne_top hE (h2.le.trans (energy_mono u hm.image_subset)))
  refine ⟨x, ?_⟩
  have h3 := hx.comp_hol isOpen_ball (V := ball c r) isOpen_ball (hd (-c)).differentiableOn
    fun z hz => by
      rw [mem_ball_zero_iff, neg_add_eq_sub]; simpa [dist_eq_norm] using hz
  refine h3.congr isOpen_ball fun z _ => ?_
  by_cases hz : z = c
  · subst hz; simp
  · have h4 : -c + z ≠ 0 := by rw [neg_add_eq_sub]; exact sub_ne_zero.2 hz
    simp [Function.update_of_ne hz, Function.update_of_ne h4]

/-- Removal of finitely many singularities of a map of finite energy. -/
theorem exists_extension_finset [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J)
    {u : ℂ → Q} {O : Set ℂ} (hO : IsOpen O) (F : Finset ℂ) (hF : (F : Set ℂ) ⊆ O)
    (hu : IsJHol J u (O \ F)) (hE : energy om J u (O \ F) ≠ ⊤) :
    ∃ v : ℂ → Q, IsJHol J v O ∧ EqOn v u (O \ F) := by
  classical
  have key : ∀ p ∈ F, ∃ (x : Q) (r : ℝ), 0 < r ∧ ball p r ⊆ O ∧ ball p r \ {p} ⊆ O \ F ∧
      IsJHol J (Function.update u p x) (ball p r) := by
    intro p hp
    have h1 : IsOpen (O ∩ ((F.erase p : Finset ℂ) : Set ℂ)ᶜ) :=
      hO.inter (F.erase p).finite_toSet.isClosed.isOpen_compl
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 h1 p ⟨hF hp, by simp⟩
    have h2 : ball p r \ {p} ⊆ O \ F := fun z hz => by
      refine ⟨(hsub hz.1).1, fun hzF => (hsub hz.1).2 ?_⟩
      exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hz.2, hzF⟩)
    obtain ⟨x, hx⟩ := removable_singularity_at hJ hr (hu.mono h2)
      (ne_top_of_le_ne_top hE (energy_mono u h2))
    exact ⟨x, r, hr, fun z hz => (hsub hz).1, h2, hx⟩
  have : Nonempty Q := ⟨u 0⟩
  choose! x r hr hrO hrF hx using key
  refine ⟨fun z => if z ∈ F then x z else u z, isJHol_of_local fun z hz => ?_, fun z hz => ?_⟩
  · by_cases hzF : z ∈ F
    · refine ⟨ball z (r z), isOpen_ball, mem_ball_self (hr z hzF), (hx z hzF).congr isOpen_ball
        fun w hw => ?_⟩
      by_cases hwz : w = z
      · subst hwz; simp [hzF]
      · have hwF : w ∉ F := (hrF z hzF ⟨hw, hwz⟩).2
        simp [hwF, Function.update_of_ne hwz]
    · have hO' : IsOpen (O \ F) := hO.sdiff F.finite_toSet.isClosed
      refine ⟨O \ F, hO', ⟨hz, hzF⟩, hu.congr hO' fun w hw => ?_⟩
      have hwF : w ∉ F := hw.2
      simp [hwF]
  · have hwF : z ∉ F := hz.2
    simp [hwF]

/-! ## 2. Points of concentration -/

/-- Near `p` the energy of `u k` is at least `ε` for large `k`. -/
def Concentrates (om : SymplecticForm E Q) (J : AlmostComplexStructure E Q) (ε : ℝ≥0∞)
    (u : ℕ → ℂ → Q) (O : Set ℂ) (p : ℂ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∀ᶠ k in atTop, ε ≤ energy om J (u k) (ball p ρ ∩ O)

lemma Concentrates.subseq {ε : ℝ≥0∞} {u : ℕ → ℂ → Q} {O : Set ℂ} {p : ℂ}
    (h : Concentrates om J ε u O p) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Concentrates om J ε (fun k => u (φ k)) O p := fun ρ hρ =>
  hφ.tendsto_atTop.eventually (h ρ hρ)

/-- The number of points of concentration is bounded by the energy. -/
lemma Concentrates.card_mul_le {ε C : ℝ≥0∞} {u : ℕ → ℂ → Q} {O : Set ℂ} (hO : IsOpen O)
    (hC : ∀ k, energy om J (u k) O ≤ C) (F : Finset ℂ)
    (h : ∀ p ∈ F, Concentrates om J ε u O p) : (F.card : ℝ≥0∞) * ε ≤ C := by
  classical
  obtain ⟨U, hU, hd⟩ := F.finite_toSet.t2_separation
  have h1 : ∀ p : ℂ, ∃ ρ : ℝ, 0 < ρ ∧ ball p ρ ⊆ U p := fun p =>
    Metric.isOpen_iff.1 (hU p).2 p (hU p).1
  choose ρ hρ hρU using h1
  have h2 : ∀ᶠ k in atTop, ∀ p ∈ F, ε ≤ energy om J (u k) (ball p (ρ p) ∩ O) :=
    (eventually_all_finset F).2 fun p hp => h p hp _ (hρ p)
  obtain ⟨k, hk⟩ := h2.exists
  have h3 : energy om J (u k) (⋃ p ∈ F, ball p (ρ p) ∩ O) =
      ∑ p ∈ F, energy om J (u k) (ball p (ρ p) ∩ O) :=
    lintegral_biUnion_finset (fun p hp q hq hpq => (hd hp hq hpq).mono
      (inter_subset_left.trans (hρU p)) (inter_subset_left.trans (hρU q)))
      (fun p _ => (isOpen_ball.inter hO).measurableSet) _
  calc (F.card : ℝ≥0∞) * ε = ∑ _p ∈ F, ε := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ F, energy om J (u k) (ball p (ρ p) ∩ O) := Finset.sum_le_sum hk
    _ = energy om J (u k) (⋃ p ∈ F, ball p (ρ p) ∩ O) := h3.symm
    _ ≤ energy om J (u k) O := energy_mono _ (iUnion₂_subset fun _ _ => inter_subset_right)
    _ ≤ C := hC k

/-- Where `|du_k|` is unbounded, the energy concentrates. -/
lemma concentrates_of_unbounded {ε₀ C₀ : ℝ} (hC₀ : 0 < C₀)
    (hmv : ∀ (u : ℂ → Q) (c : ℂ) (r : ℝ), 0 < r → IsJHol J u (ball c r) →
      energy om J u (ball c r) < ENNReal.ofReal ε₀ →
      energyDensity om J u c ≤ C₀ * (energy om J u (ball c r)).toReal / r ^ 2)
    {u : ℕ → ℂ → Q} {O : Set ℂ} (hO : IsOpen O) (hu : ∀ k, IsJHol J (u k) O) {p : ℂ} (hp : p ∈ O)
    {z : ℕ → ℂ} (hz : Tendsto z atTop (𝓝 p))
    (hblow : Tendsto (fun k => Real.sqrt (energyDensity om J (u k) (z k))) atTop atTop) :
    Concentrates om J (ENNReal.ofReal ε₀) u O p := by
  intro ρ hρ
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO p hp
  set σ := min ρ r / 2 with hσ
  have hσ0 : 0 < σ := by positivity
  have hσρ : σ + σ ≤ ρ := by linarith [min_le_left ρ r]
  have hσr : σ + σ ≤ r := by linarith [min_le_right ρ r]
  filter_upwards [Metric.tendsto_nhds.1 hz σ hσ0,
    hblow.eventually_gt_atTop (Real.sqrt (C₀ * ε₀ / σ ^ 2))] with k h1 h2
  by_contra hcon
  have hsubρ : ball (z k) σ ⊆ ball p ρ := ball_subset_ball' (by linarith)
  have hsubO : ball (z k) σ ⊆ O := (ball_subset_ball' (by linarith)).trans hrO
  have h3 : energy om J (u k) (ball (z k) σ) < ENNReal.ofReal ε₀ :=
    (energy_mono _ (subset_inter hsubρ hsubO)).trans_lt (not_le.1 hcon)
  have h4 := hmv (u k) (z k) σ hσ0 ((hu k).mono hsubO) h3
  have h5 : (energy om J (u k) (ball (z k) σ)).toReal ≤ ε₀ :=
    ((ENNReal.lt_ofReal_iff_toReal_lt (h3.trans ENNReal.ofReal_lt_top).ne).1 h3).le
  have h6 : energyDensity om J (u k) (z k) ≤ C₀ * ε₀ / σ ^ 2 := h4.trans (by gcongr)
  exact absurd (Real.sqrt_le_sqrt h6) (not_le.2 h2)

/-! ## 3. The convergence -/

/-- **Compactness away from finitely many points.**  There is `ε₀ > 0`, depending on `(Q, ω, J)`
only, such that every sequence of `J`-holomorphic maps on an open set `O ⊆ ℂ` with energies bounded
by `C < ∞` has a subsequence which converges in `C^∞_loc(O ∖ F)`, for a finite set `F ⊆ O` with
`|F| ε₀ ≤ C`, to a `J`-holomorphic map defined on all of `O`; at the points of `F` energy at least
`ε₀` concentrates. -/
theorem exists_convergent_subsequence_off_finite [CompactSpace Q] [T2Space Q]
    (hJ : IsCompatible om J) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (O : Set ℂ) (u : ℕ → ℂ → Q) (C : ℝ≥0∞),
      IsOpen O → (∀ k, IsJHol J (u k) O) → C ≠ ⊤ → (∀ k, energy om J (u k) O ≤ C) →
      ∃ (φ : ℕ → ℕ) (F : Finset ℂ) (v : ℂ → Q), StrictMono φ ∧ (F : Set ℂ) ⊆ O ∧
        IsJHol J v O ∧ SmoothLocConv E (fun k => u (φ k)) v (O \ F) ∧
        (∀ p ∈ F, Concentrates om J (ENNReal.ofReal ε₀) (fun k => u (φ k)) O p) ∧
        (F.card : ℝ≥0∞) * ENNReal.ofReal ε₀ ≤ C ∧ energy om J v O ≤ C := by
  classical
  have ht := hJ.isTame
  obtain ⟨ε₀, C₀, hε₀, hC₀, hmv⟩ := exists_mean_value_inequality ht
  refine ⟨ε₀, hε₀, fun O u C hO hu hC hE => ?_⟩
  -- a maximal set of points of concentration
  set P : ℕ → Prop := fun n => ∃ (φ : ℕ → ℕ) (F : Finset ℂ), StrictMono φ ∧ (F : Set ℂ) ⊆ O ∧
    (∀ p ∈ F, Concentrates om J (ENNReal.ofReal ε₀) (fun k => u (φ k)) O p) ∧ F.card = n with hP
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt (ENNReal.ofReal_pos.2 hε₀).ne' hC
  have hPN : ∀ n, P n → n ≤ N := by
    rintro n ⟨φ, F, -, -, hF, rfl⟩
    by_contra hcon
    have h1 := Concentrates.card_mul_le hO (fun k => hE (φ k)) F hF
    have h2 : (N : ℝ≥0∞) * ENNReal.ofReal ε₀ ≤ F.card * ENNReal.ofReal ε₀ := by
      gcongr; exact (not_le.1 hcon).le
    exact absurd (hN.trans_le (h2.trans h1)) (lt_irrefl _)
  have hP0 : P 0 := ⟨id, ∅, strictMono_id, by simp, by simp, rfl⟩
  obtain ⟨φ, F, hφ, hFO, hF, hFc⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le N) hP0
  have hmax : ∀ n, P n → n ≤ F.card := fun n hn => by
    rw [hFc]; exact Nat.le_findGreatest (hPN n hn) hn
  have hO' : IsOpen (O \ F) := hO.sdiff F.finite_toSet.isClosed
  -- the derivatives are bounded away from these points
  have hbd : ∀ K ⊆ O \ F, IsCompact K → ∃ B : ℝ, ∀ᶠ k in atTop, ∀ z ∈ K,
      Real.sqrt (energyDensity om J (u (φ k)) z) ≤ B := by
    intro K hK hKc
    by_contra hcon
    push Not at hcon
    obtain ⟨ψ, hψ, h1⟩ := extraction_forall_of_frequently fun n : ℕ => hcon n
    choose z hzK hz using h1
    obtain ⟨p, hpK, χ, hχ, hzp⟩ := hKc.tendsto_subseq hzK
    have h2 : Concentrates om J (ENNReal.ofReal ε₀) (fun k => u (φ (ψ (χ k)))) O p := by
      refine concentrates_of_unbounded hC₀ hmv hO (fun k => hu _) (hK hpK).1 hzp ?_
      refine tendsto_atTop_mono (fun k => (hz (χ k)).le) ?_
      exact tendsto_natCast_atTop_atTop.comp hχ.tendsto_atTop
    have hpF : p ∉ F := (hK hpK).2
    have h3 : P (insert p F).card := by
      refine ⟨fun k => φ (ψ (χ k)), insert p F, hφ.comp (hψ.comp hχ), ?_, fun q hq => ?_, rfl⟩
      · rw [Finset.coe_insert]; exact insert_subset (hK hpK).1 hFO
      · rcases Finset.mem_insert.1 hq with rfl | hq
        · exact h2
        · exact (hF q hq).subseq (hψ.comp hχ)
    have h4 := hmax _ h3
    rw [Finset.card_insert_of_notMem hpF] at h4
    omega
  obtain ⟨ψ, v₀, hψ, hv₀, hconv⟩ := exists_convergent_subsequence ht hO' (fun _ => hO)
    (fun k => hu (φ k)) (fun K hK _ => Eventually.of_forall fun _ => hK.trans sdiff_subset) hbd
  have hEv : energy om J v₀ (O \ F) ≤ C :=
    hconv.energy_le hO' hv₀ (fun _ => hO) (fun k => hu (φ (ψ k))) hO'.measurableSet le_rfl
      (Eventually.of_forall fun _ => sdiff_subset)
      (Eventually.of_forall fun k => (energy_mono _ sdiff_subset).trans (hE _))
  obtain ⟨v, hv, hvv⟩ := exists_extension_finset hJ hO F hFO hv₀ (ne_top_of_le_ne_top hC hEv)
  have hF' : ∀ p ∈ F, Concentrates om J (ENNReal.ofReal ε₀) (fun k => u (φ (ψ k))) O p :=
    fun p hp => (hF p hp).subseq hψ
  refine ⟨fun k => φ (ψ k), F, v, hφ.comp hψ, hFO, hv, fun z hz => ?_, hF',
    Concentrates.card_mul_le hO (fun k => hE _) F hF', ?_⟩
  · obtain ⟨q, r, hr, h1, h2, h3, h4⟩ := hconv z hz
    refine ⟨q, r, hr, h1, fun w hw => by rw [hvv (h1 hw)]; exact h2 hw, h3, fun n =>
      (h4 n).congr_right fun w hw => ?_⟩
    have h5 : chartRead (E := E) q v₀ =ᶠ[𝓝 w] chartRead (E := E) q v := by
      filter_upwards [isOpen_ball.mem_nhds hw] with x hx
      simp only [chartRead, hvv (h1 hx)]
    exact (h5.iteratedFDeriv ℝ n).self_of_nhds
  · have h1 : energy om J v O = energy om J v (O \ F) :=
      (setLIntegral_congr (sdiff_null_ae_eq_self (F.finite_toSet.measure_zero _))).symm
    rw [h1, energy_congr hO' hvv]
    exact hEv

end GWMemoir.General
