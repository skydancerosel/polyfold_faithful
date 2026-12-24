import GWMemoir.General.BubbleTreeRescaling

/-!
# The choice of centres and scales

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Remark 4.10 (p. 104).  `(Q, ω)` is a closed symplectic manifold and `J` is compatible with
`ω`.  At a point of concentration the maps are rescaled.  If the point is special (a node or a marked
point) the centre is kept, and otherwise it is a point near which almost all of the energy is
concentrated.  In both cases the sphere which appears in the limit is stable.

* `Rescaled.energy_off_lt`: if the limit plane is constant, the energy is near the masses.
* `Rescaled.exists_conv_zero`: convergence across `0` if the mass at `0` vanishes.
* **`BubbleNeckData.exists_rescaling_special`**: scales at a special point; the limit plane is not
  constant, or there is a point of concentration different from `0`.
* **`exists_rescaling_ordinary`**: centres and scales at the other points; the limit plane is not
  constant, or there are at least two points of concentration.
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

variable {u : ℕ → ℂ → Q} {a : ℕ → ℝ} {b : ℝ} {v : ℂ → Q} {M : ℝ≥0∞} {r : ℕ → ℝ} {w : ℂ → Q}
  {F : Finset ℂ} {m : ℂ → ℝ≥0∞} {M' : ℝ≥0∞} {ε : ℝ}

/-! ## 1. The rescaled maps with constant limit -/

/-- If the limit plane `w` is constant, the energy away from the points of `F ∪ {0}` is at most the
energy of `v`, up to a small error. -/
theorem Rescaled.energy_off_lt (R : Rescaled om J ε u a b v M r w F m M')
    (h : BubbleNeckData om J u a b v M) (hw : ∀ z z', w z = w z') {G : Set ℂ} (hG : IsOpen G)
    (h0G : (0 : ℂ) ∈ G) (hFG : ∀ p ∈ F, p ∈ G) {ρ₀ : ℝ} (hρ₀ : ρ₀ < b) {c : ℝ≥0∞}
    (hc : energy om J v (closedBall 0 ρ₀) < c) :
    ∀ᶠ k in atTop, energy om J (u k) {z | z ∈ annulus (a k) ρ₀ ∧ z / (r k : ℂ) ∉ G} < c := by
  obtain ⟨c₁, hc₁, h1⟩ := exists_between hc
  obtain ⟨c₂, hc₂, h2⟩ := exists_between h1
  have e1 : 0 < c₂ - c₁ := tsub_pos_of_lt hc₂
  have e2 : 0 < c - c₂ := tsub_pos_of_lt h2
  obtain ⟨θ, hθ, h3⟩ := R.neck.upper _ e1
  have h4 := (h.tendsto_energy_annulus hθ hρ₀).eventually_lt_const (lt_of_le_of_lt
    (energy_mono v fun z hz => by simpa using hz.2) hc₁)
  set K : Set ℂ := closedBall 0 θ⁻¹ ∩ Gᶜ with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).inter_right hG.isClosed_compl
  have hKs : K ⊆ {0}ᶜ \ F := fun z hz => ⟨fun h0 => hz.2 (by rw [mem_singleton_iff.1 h0]; exact h0G),
    fun hzF => hz.2 (hFG z hzF)⟩
  have hD := rescale_exhausts h.hb R.pos R.r0 R.ar0
  have h5 := R.conv.tendsto_energy (om := om) (isOpen_compl_singleton.sdiff F.finite_toSet.isClosed)
    (R.hol.mono (subset_univ _)) (hD.mono sdiff_subset) (h.rescale_hol R.pos) hKc hKs
  have hw0 : energy om J w K = 0 := by
    have : w = fun _ => w 0 := funext fun z => hw z 0
    rw [this]; exact energy_const _ _
  rw [hw0] at h5
  filter_upwards [h3, h4, h5.eventually_lt_const e2, hD.sub K (hKs.trans sdiff_subset) hKc]
    with k k1 k2 k3 k4
  have hrk := R.pos k
  have hr0 : (r k : ℂ) ≠ 0 := by exact_mod_cast hrk.ne'
  have k5 : energy om J (u k) ((fun z => 0 + (r k : ℂ) * z) '' K) < c - c₂ := by
    rw [← energy_comp_affine (h.hol k) (isOpen_annulus _ _) 0 hr0 hKc.measurableSet]
    · exact k3
    · intro z hz
      have h6 := k4 hz
      rw [← preimage_mul_annulus hrk, mul_div_cancel₀ _ hrk.ne', mul_div_cancel₀ _ hrk.ne'] at h6
      exact h6
  have hsub : {z | z ∈ annulus (a k) ρ₀ ∧ z / (r k : ℂ) ∉ G} ⊆
      ({z | θ ≤ ‖z‖ ∧ ‖z‖ ≤ ρ₀} ∪ annulus (r k / θ) θ) ∪ (fun z => 0 + (r k : ℂ) * z) '' K := by
    intro z hz
    rcases le_or_gt θ ‖z‖ with h6 | h6
    · exact Or.inl (Or.inl ⟨h6, hz.1.2.le⟩)
    rcases lt_or_ge (r k / θ) ‖z‖ with h7 | h7
    · exact Or.inl (Or.inr ⟨h7, h6⟩)
    refine Or.inr ⟨z / r k, ⟨?_, hz.2⟩, by simp only [zero_add]; field_simp⟩
    rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hrk.le,
      div_le_iff₀ hrk]
    rwa [div_eq_inv_mul] at h7
  calc _ ≤ energy om J (u k) _ := energy_mono _ hsub
    _ ≤ (energy om J (u k) {z | θ ≤ ‖z‖ ∧ ‖z‖ ≤ ρ₀} + energy om J (u k) (annulus (r k / θ) θ)) +
        energy om J (u k) ((fun z => 0 + (r k : ℂ) * z) '' K) :=
      (lintegral_union_le _ _ _).trans (add_le_add (lintegral_union_le _ _ _) le_rfl)
    _ < (c₁ + (c₂ - c₁)) + (c - c₂) := ENNReal.add_lt_add (ENNReal.add_lt_add k2 k1) k5
    _ = c := by rw [add_tsub_cancel_of_le hc₂.le, add_tsub_cancel_of_le h2.le]

/-- A punctured disc has the energy of the disc. -/
lemma energy_punctured (u : ℂ → Q) (ρ : ℝ) : energy om J u (annulus 0 ρ) = energy om J u (ball 0 ρ) := by
  have h1 : annulus 0 ρ = ball 0 ρ \ {0} := by
    ext z; simp [annulus, and_comm]
  rw [h1]
  exact setLIntegral_congr (sdiff_null_ae_eq_self (measure_singleton _))

/-- **Convergence across `0`** if the maps are defined there and the mass vanishes. -/
theorem Rescaled.exists_conv_zero [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J)
    (hε : IsSmallEnergy om J ε) (R : Rescaled om J ε u (fun _ => 0) b v M r w F m 0)
    (h : BubbleNeckData om J u (fun _ => 0) b v M) (hu : ∀ k, IsJHol J (u k) (ball 0 b)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      SmoothLocConv E (fun k z => u (φ k) (0 + (r (φ k) : ℂ) * z)) w (univ \ F) := by
  obtain ⟨C, hC, hE⟩ := h.bdd
  have hO : IsOpen (univ \ F : Set ℂ) := isOpen_univ.sdiff F.finite_toSet.isClosed
  have hpre : ∀ k, (fun z : ℂ => 0 + (r k : ℂ) * z) ⁻¹' ball 0 b = ball 0 (b / r k) := fun k => by
    ext z
    simp only [mem_preimage, zero_add, mem_ball_zero_iff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (R.pos k).le]
    rw [lt_div_iff₀ (R.pos k), mul_comm]
  have hhol : ∀ k, IsJHol J (fun z => u k (0 + (r k : ℂ) * z)) (ball 0 (b / r k)) := fun k => by
    rw [← hpre k]; exact (hu k).comp_affine isOpen_ball 0 (r k)
  have hD : Exhausts (fun k => ball (0 : ℂ) (b / r k)) (univ \ F) := by
    refine ⟨fun _ => isOpen_ball, fun K hK hKc => ?_⟩
    obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn (f := fun z : ℂ => z) continuousOn_id
    have h1 : Tendsto (fun k => r k * B) atTop (𝓝 0) := by simpa using R.r0.mul_const B
    filter_upwards [h1.eventually_lt_const h.hb] with k hk z hz
    rw [mem_ball_zero_iff, lt_div_iff₀ (R.pos k), mul_comm]
    exact (mul_le_mul_of_nonneg_left (hB z hz) (R.pos k).le).trans_lt hk
  refine SmoothLocConv.exists_extend hJ hε hO hD hhol hC (fun k => ?_) (R.hol.mono (subset_univ _))
    (p := 0) (m := 0) ?_ ?_ (ENNReal.ofReal_pos.2 hε.pos)
  · rw [← energy_punctured, h.rescale_energy R.pos k (by simp)
      (mul_div_cancel₀ _ (R.pos k).ne').le, mul_zero, mul_div_cancel₀ _ (R.pos k).ne']
    exact hE k
  · refine R.conv.mono (hO.sdiff isClosed_singleton) ?_
    intro z hz
    have h1 : z ∈ ({0}ᶜ : Set ℂ) := hz.2
    exact mem_sdiff_of_mem h1 hz.1.2
  · refine LimMass.zero_of fun c hc => ?_
    obtain ⟨ρ, hρ, h1⟩ := R.mass_zero.upper c hc
    refine ⟨ρ, hρ, h1.mono fun k hk => ?_⟩
    simp only [zero_div, energy_punctured] at hk
    exact (energy_mono _ inter_subset_left).trans_lt hk

/-! ## 2. Special points -/

/-- The energy on an annulus is the limit of the energies on smaller annuli. -/
lemma energy_annulus_le_of_gt {f : ℂ → Q} {s t : ℝ} {c : ℝ≥0∞}
    (h : ∀ s' > s, energy om J f (annulus s' t) ≤ c) : energy om J f (annulus s t) ≤ c := by
  refine energy_le_of_isCompact (isOpen_annulus _ _) fun K hK hKc => ?_
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp [energy]
  obtain ⟨z₀, hz₀, hmin⟩ := hKc.exists_isMinOn hne continuous_norm.continuousOn
  obtain ⟨s', h1, h2⟩ := exists_between (hK hz₀).1
  have hsub : K ⊆ annulus s' t := fun z hz => ⟨h2.trans_le (hmin hz), (hK hz).2⟩
  exact (energy_mono _ hsub).trans (h s' h1)

/-- **Scales at a special point.** -/
theorem BubbleNeckData.exists_rescaling_special [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J)
    (hε : IsSmallEnergy om J ε) (h : BubbleNeckData om J u a b v M) (hM : ENNReal.ofReal ε ≤ M) :
    ∃ (φ : ℕ → ℕ) (r : ℕ → ℝ) (w : ℂ → Q) (F : Finset ℂ) (m : ℂ → ℝ≥0∞) (M' : ℝ≥0∞),
      StrictMono φ ∧ Rescaled om J ε (fun k => u (φ k)) (fun k => a (φ k)) b v M r w F m M' ∧
      ((∃ z z', w z ≠ w z') ∨ F.Nonempty) := by
  have hε0 := hε.pos
  obtain ⟨ρ₀, hρ₀, hρb, -, hvρ⟩ := exists_small_ball (om := om) isOpen_ball h.lim
    (mem_ball_self h.hb) (ENNReal.ofReal_pos.2 (show 0 < ε / 4 by positivity)) h.hb
  set c := ENNReal.ofReal (ε / 2) with hc
  have hcε : c < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε0).2 (by linarith)
  have hcc : ENNReal.ofReal (ε / 4) ≤ c := ENNReal.ofReal_le_ofReal (by linarith)
  -- the energy of the neck is larger than `ε / 2`
  have hbig : ∀ ρ : ℝ, 0 < ρ → ∀ᶠ k in atTop, c < energy om J (u k) (annulus (a k / ρ) ρ) :=
    fun ρ hρ => h.mass.lower ρ hρ c (hcε.trans_le hM)
  -- the smallest admissible scale
  have hex : ∀ᶠ k in atTop, ∃ s : ℝ, 0 < s ∧ a k ≤ s ∧ energy om J (u k) (annulus s ρ₀) ≤ c ∧
      ∀ t, a k ≤ t → t < s → c < energy om J (u k) (annulus t ρ₀) := by
    filter_upwards [hbig (min ρ₀ 1) (lt_min hρ₀ one_pos), h.ha0.eventually_lt_const hρ₀] with k k1 k2
    set T : Set ℝ := {t | a k ≤ t ∧ energy om J (u k) (annulus t ρ₀) ≤ c} with hT
    have hne : ρ₀ ∈ T := by
      refine ⟨k2.le, ?_⟩
      have : annulus ρ₀ ρ₀ = ∅ := eq_empty_of_forall_notMem fun z hz => lt_asymm hz.1 hz.2
      rw [this]; simp [energy]
    have hbdd : BddBelow T := ⟨a k, fun t ht => ht.1⟩
    have h1 : a k ≤ sInf T := le_csInf ⟨_, hne⟩ fun t ht => ht.1
    have h2 : energy om J (u k) (annulus (sInf T) ρ₀) ≤ c := energy_annulus_le_of_gt fun s' hs' => by
      obtain ⟨t, ht, hts⟩ := exists_lt_of_csInf_lt ⟨_, hne⟩ hs'
      exact (energy_mono _ (annulus_mono hts.le le_rfl)).trans ht.2
    refine ⟨sInf T, ?_, h1, h2, fun t ht hts => not_le.1 fun hcon => ?_⟩
    · refine lt_of_le_of_ne ((h.ha k).trans h1) fun h0 => ?_
      have h3 : a k = 0 := le_antisymm (h1.trans h0.symm.le) (h.ha k)
      rw [← h0] at h2
      refine absurd (k1.trans_le (energy_mono _ (annulus_mono ?_ (min_le_left _ _)))) (not_lt.2 h2)
      rw [h3, zero_div]
    · exact absurd (csInf_le hbdd ⟨ht, hcon⟩) (not_le.2 hts)
  have hex' : ∀ k, ∃ s : ℝ, 0 < s ∧ a k ≤ s ∧
      ((∃ s : ℝ, 0 < s ∧ a k ≤ s ∧ energy om J (u k) (annulus s ρ₀) ≤ c ∧
        ∀ t, a k ≤ t → t < s → c < energy om J (u k) (annulus t ρ₀)) →
        energy om J (u k) (annulus s ρ₀) ≤ c ∧
          ∀ t, a k ≤ t → t < s → c < energy om J (u k) (annulus t ρ₀)) := fun k => by
    by_cases hk : ∃ s : ℝ, 0 < s ∧ a k ≤ s ∧ energy om J (u k) (annulus s ρ₀) ≤ c ∧
        ∀ t, a k ≤ t → t < s → c < energy om J (u k) (annulus t ρ₀)
    · obtain ⟨s, h1, h2, h3⟩ := hk
      exact ⟨s, h1, h2, fun _ => h3⟩
    · exact ⟨max (a k) 1, lt_max_of_lt_right one_pos, le_max_left _ _, fun h1 => absurd h1 hk⟩
  choose r hr hle hrc using hex'
  have hrc' : ∀ᶠ k in atTop, energy om J (u k) (annulus (r k) ρ₀) ≤ c ∧
      ∀ t, a k ≤ t → t < r k → c < energy om J (u k) (annulus t ρ₀) := hex.mono fun k hk => hrc k hk
  have hr0 : Tendsto r atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have h1 : 0 < δ / 2 := by positivity
    have h2 := (h.tendsto_energy_annulus h1 hρb).eventually_lt_const (lt_of_le_of_lt
      (energy_mono v fun z hz => by simpa using hz.2) (hvρ.trans_le hcc))
    filter_upwards [h2, hrc', h.ha0.eventually_lt_const h1] with k k1 k2 k3
    rw [Real.dist_eq, sub_zero, abs_of_pos (hr k)]
    by_contra hcon
    push Not at hcon
    refine absurd (k2.2 (δ / 2) k3.le (by linarith)) (not_lt.2 (le_trans (energy_mono _ ?_) k1.le))
    exact fun z hz => ⟨hz.1.le, hz.2.le⟩
  have har0 : Tendsto (fun k => a k / r k) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have h1 : 0 < min δ ρ₀ := lt_min hδ hρ₀
    filter_upwards [hbig _ h1, hrc'] with k k1 k2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (h.ha k) (hr k).le)]
    by_contra hcon
    push Not at hcon
    refine absurd (k1.trans_le (energy_mono _ (annulus_mono ?_ (min_le_right _ _)))) (not_lt.2 k2.1)
    rw [le_div_iff₀ h1]
    rw [le_div_iff₀ (hr k)] at hcon
    calc r k * min δ ρ₀ ≤ r k * δ := mul_le_mul_of_nonneg_left (min_le_left _ _) (hr k).le
      _ ≤ a k := by rw [mul_comm]; exact hcon
  obtain ⟨φ, w, F, m, M', hφ, R⟩ := h.exists_rescaling hJ hε hr hle hr0 har0 hρ₀ hρb.le hcε
    (hrc'.mono fun k hk => hk.1)
  refine ⟨φ, fun k => r (φ k), w, F, m, M', hφ, R, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨hw, hF⟩ := hcon
  have h1 := R.energy_off_lt (h.comp hφ.tendsto_atTop) hw (G := ball 0 (1 / 2)) isOpen_ball
    (mem_ball_self (by norm_num)) (by simp [hF]) hρb hvρ
  obtain ⟨k, k1, k2, k3⟩ := (h1.and ((hφ.tendsto_atTop.eventually hrc').and
    (R.ar0.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)))).exists
  have hrk := hr (φ k)
  rw [div_lt_iff₀ hrk] at k3
  have hsub : annulus (r (φ k) / 2) ρ₀ ⊆
      {z | z ∈ annulus (a (φ k)) ρ₀ ∧ z / (r (φ k) : ℂ) ∉ ball (0 : ℂ) (1 / 2)} := fun z hz => by
    refine ⟨⟨by linarith [hz.1], hz.2⟩, fun h2 => ?_⟩
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hrk.le,
      div_lt_iff₀ hrk] at h2
    linarith [hz.1]
  exact absurd (k2.2 (r (φ k) / 2) (by linarith) (by linarith))
    (not_lt.2 ((energy_mono _ hsub).trans (k1.le.trans hcc)))

/-! ## 3. The other points -/

/-- The energy of small discs is uniformly small, for one map. -/
lemma exists_radius_lower {f : ℂ → Q} {O : Set ℂ} (hO : IsOpen O) (hf : IsJHol J f O) {ρ : ℝ}
    (hρ : closedBall 0 (2 * ρ) ⊆ O) {c : ℝ≥0∞} (hc : 0 < c) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (x : ℂ) (s : ℝ), 0 < s → s ≤ ρ → ‖x‖ ≤ ρ → c ≤ energy om J f (ball x s) →
      τ ≤ s := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (2 * ρ)).exists_bound_of_continuousOn
    ((hf.continuousOn_energyDensity (om := om) hO).mono hρ)
  have h1 : Tendsto (fun s : ℝ => ENNReal.ofReal (|B| * (s ^ 2 * Real.pi))) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun ρ : ℝ => ENNReal.ofReal (|B| * (ρ ^ 2 * Real.pi))) (𝓝 0)
        (𝓝 (ENNReal.ofReal (|B| * (0 ^ 2 * Real.pi)))) :=
      (ENNReal.continuous_ofReal.comp (by fun_prop)).tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero,
      ENNReal.ofReal_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  obtain ⟨τ, h3, h4⟩ := ((h1.eventually_lt_const hc).and self_mem_nhdsWithin).exists
  have hτ : 0 < τ := h4
  refine ⟨τ, hτ, fun x s hs hsρ hx hcE => ?_⟩
  by_contra hcon
  push Not at hcon
  refine absurd (hcE.trans ?_) (not_le.2 h3)
  have h5 : ball x s ⊆ closedBall 0 (2 * ρ) := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz
    rw [mem_closedBall_zero_iff]
    have := norm_sub_norm_le z x
    linarith
  calc energy om J f (ball x s) ≤ ∫⁻ _ in ball x s, ENNReal.ofReal |B| :=
        setLIntegral_mono' measurableSet_ball fun z hz => ENNReal.ofReal_le_ofReal
          ((le_abs_self _).trans ((hB z (h5 hz)).trans (le_abs_self B)))
    _ = ENNReal.ofReal |B| * volume (ball x s) := setLIntegral_const _ _
    _ = ENNReal.ofReal (|B| * (s ^ 2 * Real.pi)) := by
        rw [Complex.volume_ball, ENNReal.ofReal_mul (abs_nonneg B), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow hs.le]
        congr 2
        exact (ENNReal.ofReal_coe_nnreal (p := NNReal.pi)).symm
    _ ≤ _ := by gcongr

/-- The energy of a translated map. -/
lemma energy_translate {f : ℂ → Q} {O A : Set ℂ} (hf : IsJHol J f O) (hO : IsOpen O) (x : ℂ)
    (hA : MeasurableSet A) (hAO : ∀ z ∈ A, x + z ∈ O) :
    energy om J (fun z => f (x + z)) A = energy om J f ((fun z => x + z) '' A) := by
  have := energy_comp_affine (om := om) hf hO x (r := 1) one_ne_zero hA (by simpa using hAO)
  simpa only [one_mul] using this

/-- **Centres and scales at a point which is not special.** -/
theorem exists_rescaling_ordinary [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J)
    (hε : IsSmallEnergy om J ε) (hb : 0 < b) (hu : ∀ k, IsJHol J (u k) (ball 0 b)) {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (hE : ∀ k, energy om J (u k) (ball 0 b) ≤ C) (hv : IsJHol J v (ball 0 b))
    (hconv : SmoothLocConv E u v (ball 0 b \ {0}))
    (hmass : LimMass (fun ρ k => energy om J (u k) (ball 0 ρ ∩ ball 0 b)) M)
    (hM : ENNReal.ofReal ε ≤ M) :
    ∃ (φ : ℕ → ℕ) (x : ℕ → ℂ) (r : ℕ → ℝ) (w : ℂ → Q) (F : Finset ℂ) (m : ℂ → ℝ≥0∞) (M' : ℝ≥0∞),
      StrictMono φ ∧ Tendsto x atTop (𝓝 0) ∧ (∀ k, ‖x k‖ < b / 2) ∧
      BubbleNeckData om J (fun k z => u (φ k) (x k + z)) (fun _ => 0) (b / 2) v M ∧
      Rescaled om J ε (fun k z => u (φ k) (x k + z)) (fun _ => 0) (b / 2) v M r w F m M' ∧
      ((∃ z z', w z ≠ w z') ∨ 2 ≤ F.card ∨ (F.Nonempty ∧ M' ≠ 0)) := by
  classical
  have hε0 := hε.pos
  have hMC : M ≤ C := hmass.le_of_eventually hb (Eventually.frequently (Eventually.of_forall
    fun k => (energy_mono _ inter_subset_right).trans (hE k)))
  have hMt : M ≠ ⊤ := ne_top_of_le_ne_top hC hMC
  set e8 := ENNReal.ofReal (ε / 8) with he8
  have he8t : e8 ≠ ⊤ := ENNReal.ofReal_ne_top
  have he8p : 0 < e8 := ENNReal.ofReal_pos.2 (by positivity)
  have h48 : ENNReal.ofReal (ε / 2) = e8 + e8 + e8 + e8 := by
    rw [he8, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have h88 : ENNReal.ofReal ε = ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  -- the level `κ = M - ε / 2`
  obtain ⟨κ, hκM⟩ : ∃ κ, κ + ENNReal.ofReal (ε / 2) = M :=
    ⟨M - ENNReal.ofReal (ε / 2), tsub_add_cancel_of_le (le_trans (by rw [h88]; exact le_self_add) hM)⟩
  have hκt : κ ≠ ⊤ := fun h0 => hMt (by rw [← hκM, h0, top_add])
  have hκε : ENNReal.ofReal (ε / 2) ≤ κ := by
    rw [← hκM, h88] at hM
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 hM
  have hκ0 : 0 < κ := (ENNReal.ofReal_pos.2 (by positivity)).trans_le hκε
  have hκM' : κ < M := by
    rw [← hκM]; exact ENNReal.lt_add_right hκt (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have h8κ : e8 ≤ κ := (ENNReal.ofReal_le_ofReal (by linarith)).trans hκε
  -- the radius
  obtain ⟨ρ₁, hρ₁, hρb, -, hvρ⟩ := exists_small_ball (om := om) isOpen_ball hv
    (mem_ball_self hb) he8p (show 0 < b / 2 by positivity)
  set ρ₀ := ρ₁ / 2 with hρ₀
  have hρ0 : 0 < ρ₀ := by positivity
  have hcl : closedBall (0 : ℂ) (2 * ρ₀) ⊆ ball 0 b := closedBall_subset_ball (by linarith)
  set T : ℕ → ℂ → ℝ → Prop := fun k x s => ‖x‖ ≤ ρ₀ ∧ 0 < s ∧ s ≤ ρ₀ ∧
    κ ≤ energy om J (u k) (ball x s) with hT
  have hT0 : ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ → ∀ᶠ k in atTop, T k 0 ρ := fun ρ hρ hρ' => by
    filter_upwards [hmass.lower ρ hρ κ hκM'] with k hk
    exact ⟨by simpa using hρ0.le, hρ, hρ', hk.le.trans (energy_mono _ inter_subset_left)⟩
  have hsel : ∀ k, (∃ x s, T k x s) → ∃ x s, T k x s ∧ ∀ x' s', T k x' s' → s < 2 * s' := by
    rintro k ⟨x₀, s₀, h0⟩
    obtain ⟨τ, hτ, h1⟩ := exists_radius_lower (om := om) isOpen_ball (hu k) hcl hκ0
    set A : Set ℝ := {s | ∃ x, T k x s} with hA
    have hbd : τ ≤ sInf A := le_csInf ⟨s₀, x₀, h0⟩ fun s ⟨x, hx⟩ =>
      h1 x s hx.2.1 hx.2.2.1 hx.1 hx.2.2.2
    obtain ⟨s, ⟨x, hx⟩, hs⟩ := exists_lt_of_csInf_lt (s := A) ⟨s₀, x₀, h0⟩
      (show sInf A < 2 * sInf A by linarith)
    refine ⟨x, s, hx, fun x' s' hx' => hs.trans_le ?_⟩
    have := csInf_le (s := A) ⟨0, fun s ⟨x, hx⟩ => hx.2.1.le⟩ ⟨x', hx'⟩
    linarith
  have hsel' : ∀ k, ∃ x s, ‖x‖ ≤ ρ₀ ∧ 0 < s ∧ ((∃ x s, T k x s) →
      T k x s ∧ ∀ x' s', T k x' s' → s < 2 * s') := fun k => by
    by_cases hk : ∃ x s, T k x s
    · obtain ⟨x, s, h1, h2⟩ := hsel k hk
      exact ⟨x, s, h1.1, h1.2.1, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, 1, by simpa using hρ0.le, one_pos, fun h => absurd h hk⟩
  choose x r hx hr hxr using hsel'
  have hxr' : ∀ᶠ k in atTop, T k (x k) (r k) ∧ ∀ x' s', T k x' s' → r k < 2 * s' :=
    (hT0 ρ₀ hρ0 le_rfl).mono fun k hk => hxr k ⟨_, _, hk⟩
  have hr0 : Tendsto r atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have h1 : 0 < min (δ / 2) ρ₀ := by positivity
    filter_upwards [hT0 _ h1 (min_le_right _ _), hxr'] with k k1 k2
    rw [Real.dist_eq, sub_zero, abs_of_pos (hr k)]
    linarith [k2.2 _ _ k1, min_le_left (δ / 2) ρ₀]
  have hO : IsOpen (ball (0 : ℂ) b \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hx0 : Tendsto x atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hKc : IsCompact {z : ℂ | δ / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ ρ₁} :=
      (isCompact_closedBall (0 : ℂ) ρ₁).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)) fun z hz => by simpa using hz.2
    have h2 := (hconv.tendsto_energy (om := om) hO (hv.mono sdiff_subset) (Exhausts.const hO)
      (fun k => (hu k).mono sdiff_subset) hKc fun z hz => ⟨by
        rw [mem_ball_zero_iff]; linarith [hz.2], fun h0 => by
        have := hz.1
        rw [mem_singleton_iff.1 h0, norm_zero] at this
        linarith⟩).eventually_lt_const (lt_of_le_of_lt
      (energy_mono v fun z hz => by simpa using hz.2) hvρ)
    filter_upwards [h2, hxr', hr0.eventually_lt_const (show 0 < δ / 2 by positivity)] with k k1 k2 k3
    rw [dist_zero_right]
    by_contra hcon
    push Not at hcon
    refine absurd (k2.1.2.2.2.trans (energy_mono _ fun z hz => ?_)) (not_le.2 (k1.trans_le h8κ))
    rw [mem_ball, dist_eq_norm] at hz
    have h3 := norm_sub_norm_le z (x k)
    have h4 := norm_sub_norm_le (x k) z
    rw [norm_sub_rev] at h4
    exact ⟨by linarith, by linarith [hx k, k2.1.2.2.1]⟩
  -- the shifted maps
  have hb2 : 0 < b / 2 := by positivity
  have hin : ∀ k (z : ℂ), ‖z‖ < b / 2 → x k + z ∈ ball (0 : ℂ) b := fun k z hz => by
    rw [mem_ball_zero_iff]
    linarith [norm_add_le (x k) z, hx k]
  have hen : ∀ k {A : Set ℂ}, MeasurableSet A → (∀ z ∈ A, ‖z‖ < b / 2) →
      energy om J (fun z => u k (x k + z)) A = energy om J (u k) ((fun z => x k + z) '' A) :=
    fun k A hA hAb => energy_translate (hu k) isOpen_ball (x k) hA fun z hz => hin k z (hAb z hz)
  have hann : ∀ ρ : ℝ, annulus ((0 : ℝ) / ρ) ρ = annulus 0 ρ := fun ρ => by rw [zero_div]
  have hN : BubbleNeckData om J (fun k z => u k (x k + z)) (fun _ => 0) (b / 2) v M :=
    { hb := hb2
      ha := fun _ => le_rfl
      ha0 := tendsto_const_nhds
      hol := fun k => by
        have h1 := (hu k).comp_affine isOpen_ball (x k) 1
        simp only [one_mul] at h1
        exact h1.mono fun z hz => hin k z hz.2
      bdd := ⟨C, hC, fun k => by
        rw [hen k (isOpen_annulus _ _).measurableSet fun z hz => hz.2]
        refine (energy_mono _ ?_).trans (hE k)
        rintro _ ⟨z, hz, rfl⟩
        exact hin k z hz.2⟩
      lim := hv.mono (ball_subset_ball (by linarith))
      conv := hconv.shift hO (isOpen_ball.sdiff isClosed_singleton)
        (sdiff_subset_sdiff_left (ball_subset_ball (by linarith))) (hv.mono sdiff_subset)
        (Exhausts.const hO) (fun k => (hu k).mono sdiff_subset) hx0
      mass := by
        refine hmass.congr (fun ρ' hρ' => ?_) fun ρ hρ => ?_
        · set σ := min ρ' (b / 4) with hσ
          have hσ0 : 0 < σ := lt_min hρ' (by positivity)
          refine ⟨σ / 2, by positivity, ?_⟩
          filter_upwards [hx0.norm.eventually_lt_const (show ‖(0 : ℂ)‖ < σ / 2 by simpa using hσ0)]
            with k hk
          rw [hann, energy_punctured]
          refine le_trans ?_ (energy_mono _ (ball_subset_ball (min_le_left ρ' (b / 4))))
          rw [hen k measurableSet_ball fun z hz => by
            rw [mem_ball_zero_iff] at hz; linarith [min_le_right ρ' (b / 4)]]
          refine energy_mono _ fun z hz => ⟨z - x k, ?_, by ring⟩
          have h1 := hz.1
          rw [mem_ball_zero_iff] at h1 ⊢
          linarith [norm_sub_le z (x k)]
        · set σ := min ρ (b / 2) with hσ
          have hσ0 : 0 < σ := lt_min hρ hb2
          refine ⟨σ / 2, by positivity, ?_⟩
          filter_upwards [hx0.norm.eventually_lt_const (show ‖(0 : ℂ)‖ < σ / 2 by simpa using hσ0)]
            with k hk
          rw [hen k (isOpen_annulus _ _).measurableSet fun z hz => by
            linarith [hz.2, min_le_right ρ (b / 2)]]
          refine energy_mono _ ?_
          rintro _ ⟨z, hz, rfl⟩
          have h1 : ‖x k + z‖ < σ := by linarith [norm_add_le (x k) z, hz.2]
          exact ⟨mem_ball_zero_iff.2 (h1.trans_le (min_le_left _ _)),
            mem_ball_zero_iff.2 (by linarith [min_le_right ρ (b / 2)])⟩ }
  -- the outer annulus
  obtain ⟨ρ₂, hρ₂, h2⟩ := hmass.upper (M + e8) (ENNReal.lt_add_right hMt he8p.ne')
  set ρ₃ := min (ρ₂ / 2) ρ₁ with hρ₃
  have hρ3 : 0 < ρ₃ := by positivity
  have hρ3b : ρ₃ < b / 2 := (min_le_right _ _).trans_lt hρb
  have hout : ∀ᶠ k in atTop, energy om J (fun z => u k (x k + z)) (annulus (r k) ρ₃) ≤
      ENNReal.ofReal (5 * ε / 8) := by
    filter_upwards [h2, hxr', hr0.eventually_lt_const hρ3,
      hx0.norm.eventually_lt_const (show ‖(0 : ℂ)‖ < ρ₂ / 2 by simpa using hρ₂)] with k k1 k2 k3 k4
    have hsub : ∀ z : ℂ, ‖z‖ < ρ₃ → x k + z ∈ ball (0 : ℂ) ρ₂ ∩ ball 0 b := fun z hz =>
      ⟨by rw [mem_ball_zero_iff]; linarith [norm_add_le (x k) z, min_le_left (ρ₂ / 2) ρ₁],
        hin k z (hz.trans hρ3b)⟩
    rw [hen k (isOpen_annulus _ _).measurableSet fun z hz => hz.2.trans hρ3b]
    have h3 := energy_add_le (om := om) (J := J) (u k)
      (A := (fun z => x k + z) '' annulus (r k) ρ₃) (B := ball (x k) (r k))
      (C := ball 0 ρ₂ ∩ ball 0 b) measurableSet_ball ?_ ?_ ?_
    · have h4 : energy om J (u k) ((fun z => x k + z) '' annulus (r k) ρ₃) + κ ≤
          ENNReal.ofReal (5 * ε / 8) + κ := by
        refine (add_le_add le_rfl k2.1.2.2.2).trans (h3.trans (k1.le.trans (le_of_eq ?_)))
        rw [← hκM, he8, add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity), add_comm κ]
        congr 2; ring
      exact (ENNReal.add_le_add_iff_right hκt).1 h4
    · refine disjoint_left.2 ?_
      rintro _ ⟨z, hz, rfl⟩ hz'
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left] at hz'
      exact lt_asymm hz.1 hz'
    · rintro _ ⟨z, hz, rfl⟩
      exact hsub z hz.2
    · intro z hz
      rw [mem_ball, dist_eq_norm] at hz
      have := hsub (z - x k) (hz.trans k3)
      rwa [add_sub_cancel] at this
  obtain ⟨φ, w, F, m, M', hφ, R⟩ := hN.exists_rescaling hJ hε hr (fun k => (hr k).le) hr0
    (by simp) hρ3 hρ3b.le ((ENNReal.ofReal_lt_ofReal_iff hε0).2 (by linarith)) hout
  refine ⟨φ, fun k => x (φ k), fun k => r (φ k), w, F, m, M', hφ, hx0.comp hφ.tendsto_atTop,
    fun k => ?_, hN.comp hφ.tendsto_atTop, R, ?_⟩
  · linarith [hx (φ k)]
  by_contra hcon
  push Not at hcon
  obtain ⟨hw, hF2, hFM⟩ := hcon
  -- a single point of concentration
  obtain ⟨q, hq1, hqF, σ, hσ, hσE⟩ : ∃ q : ℂ, ‖q‖ ≤ 1 ∧ (∀ p ∈ F, p ∈ ball q (1 / 2)) ∧
      ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ k in atTop, energy om J (fun z => u (φ k) (x (φ k) +
        (0 + (r (φ k) : ℂ) * z))) (ball 0 σ \ ball q (1 / 2)) < e8 := by
    by_cases hM0 : M' = 0
    · have h3 := R.mass_zero.upper e8 (by rw [hM0]; exact he8p)
      obtain ⟨σ, hσ, h4⟩ := h3
      have h5 : ∃ q : ℂ, ‖q‖ ≤ 1 ∧ ∀ p ∈ F, p ∈ ball q (1 / 2) := by
        rcases F.eq_empty_or_nonempty with h0 | ⟨q, hq⟩
        · exact ⟨0, by simp, by simp [h0]⟩
        · refine ⟨q, (R.norm_le q hq).2, fun p hp => ?_⟩
          have := Finset.card_le_one.1 (show F.card ≤ 1 by omega) p hp q hq
          rw [this]; exact mem_ball_self (by norm_num)
      obtain ⟨q, hq, h5⟩ := h5
      refine ⟨q, hq, h5, σ, hσ, h4.mono fun k hk => ?_⟩
      simp only [zero_div, energy_punctured] at hk
      exact (energy_mono _ sdiff_subset).trans_lt hk
    · have hF0 : F = ∅ := by
        by_contra hne
        exact hM0 (hFM (Finset.nonempty_iff_ne_empty.2 hne))
      refine ⟨0, by simp, by simp [hF0], 1 / 2, by norm_num, Eventually.of_forall fun k => ?_⟩
      rw [sdiff_self]
      simpa [energy] using he8p
  have h3 := R.energy_off_lt (hN.comp hφ.tendsto_atTop) hw (G := ball q (1 / 2) ∪ ball 0 σ)
    (isOpen_ball.union isOpen_ball) (Or.inr (mem_ball_self hσ)) (fun p hp => Or.inl (hqF p hp)) hρ3b
    (lt_of_le_of_lt (energy_mono v (closedBall_subset_closedBall (min_le_right _ _))) hvρ)
  have h4 := (hN.comp hφ.tendsto_atTop).mass.lower ρ₃ hρ3 (κ + e8 + e8 + e8) (by
    rw [← hκM, h48]
    have : κ + (e8 + e8 + e8 + e8) = κ + e8 + e8 + e8 + e8 := by ring
    rw [this]
    exact ENNReal.lt_add_right (by simp [hκt, he8t]) he8p.ne')
  have hr0' := hr0.comp hφ.tendsto_atTop
  have hx0' := hx0.comp hφ.tendsto_atTop
  have h5 : Tendsto (fun k => ‖x (φ k)‖ + r (φ k)) atTop (𝓝 0) := by
    simpa using hx0'.norm.add hr0'
  obtain ⟨k, k1, k2, k3, k4, k5, k6⟩ := (h3.and (h4.and (hσE.and
    ((h5.eventually_lt_const hρ0).and ((hφ.tendsto_atTop.eventually hxr').and
      (hr0'.eventually_lt_const (show 0 < b / 2 / (σ + 1) by positivity))))))).exists
  have hrk := hr (φ k)
  have hrk0 : (r (φ k) : ℂ) ≠ 0 := by exact_mod_cast hrk.ne'
  have hrk1 : r (φ k) ≤ ρ₀ := by linarith [norm_nonneg (x (φ k))]
  -- the disc of half the radius contains too much energy
  have hTk : T (φ k) (x (φ k) + r (φ k) * q) (r (φ k) / 2) := by
    refine ⟨?_, by linarith, by linarith, ?_⟩
    · refine (norm_add_le _ _).trans (le_trans ?_ k4.le)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrk.le]
      have := mul_le_mul_of_nonneg_left hq1 hrk.le
      linarith
    · set U : ℂ → Q := fun z => u (φ k) (x (φ k) + z) with hU
      have k6' : r (φ k) * σ < b / 2 := by
        have h6 : r (φ k) * (σ + 1) < b / 2 := (lt_div_iff₀ (by positivity)).1 k6
        linarith
      set S2 : Set ℂ := (fun z => 0 + (r (φ k) : ℂ) * z) '' (ball 0 σ \ ball q (1 / 2)) with hS2
      have hUhol : IsJHol J U (ball 0 (b / 2)) := by
        have h1 := (hu (φ k)).comp_affine isOpen_ball (x (φ k)) 1
        simp only [one_mul] at h1
        exact h1.mono fun z hz => hin (φ k) z (by simpa using hz)
      have e2 : energy om J U S2 < e8 := by
        rw [hS2, ← energy_comp_affine hUhol isOpen_ball 0 hrk0
          (measurableSet_ball.diff measurableSet_ball)]
        · exact k3
        · intro z hz
          have h7 : ‖z‖ < σ := by simpa using hz.1
          rw [zero_add, mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrk.le]
          exact (mul_lt_mul_of_pos_left h7 hrk).trans k6'
      set S1 : Set ℂ := ball (r (φ k) * q) (r (φ k) / 2) ∩ ball 0 (b / 2) with hS1
      have e1 : energy om J U S1 ≤
          energy om J (u (φ k)) (ball (x (φ k) + r (φ k) * q) (r (φ k) / 2)) := by
        rw [hU, hen (φ k) (measurableSet_ball.inter measurableSet_ball) fun z hz => by
          simpa using hz.2]
        refine energy_mono _ ?_
        rintro _ ⟨z, hz, rfl⟩
        have := hz.1
        rw [mem_ball, dist_eq_norm] at this ⊢
        rwa [add_sub_add_left_eq_sub]
      refine le_trans ?_ e1
      have e3 : annulus (0 / ρ₃) ρ₃ ⊆
          (S1 ∪ S2) ∪ {z | z ∈ annulus 0 ρ₃ ∧ z / (r (φ k) : ℂ) ∉ ball q (1 / 2) ∪ ball 0 σ} := by
        intro z hz
        rw [zero_div] at hz
        by_cases h6 : z / (r (φ k) : ℂ) ∈ ball q (1 / 2)
        · refine Or.inl (Or.inl ⟨?_, by simpa using hz.2.trans hρ3b⟩)
          rw [mem_ball, dist_eq_norm] at h6 ⊢
          have e : z - r (φ k) * q = r (φ k) * (z / (r (φ k) : ℂ) - q) := by field_simp
          rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrk.le]
          have := mul_lt_mul_of_pos_left h6 hrk
          linarith
        · by_cases h7 : z / (r (φ k) : ℂ) ∈ ball 0 σ
          · exact Or.inl (Or.inr ⟨_, ⟨h7, h6⟩, by simp only [zero_add]; field_simp⟩)
          · exact Or.inr ⟨hz, fun h8 => h8.elim h6 h7⟩
      have e4 : κ + e8 + e8 + e8 < (energy om J U S1 + e8) + e8 := by
        refine k2.trans_le ((energy_mono _ e3).trans ?_)
        exact (lintegral_union_le _ _ _).trans (add_le_add ((lintegral_union_le _ _ _).trans
          (add_le_add le_rfl e2.le)) k1.le)
      have e5 := (ENNReal.add_lt_add_iff_right he8t).1 ((ENNReal.add_lt_add_iff_right he8t).1 e4)
      exact le_self_add.trans e5.le
  have := k5.2 _ _ hTk
  linarith

end GWMemoir.General
