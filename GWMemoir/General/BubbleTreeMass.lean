import GWMemoir.General.NeckEnergy
import GWMemoir.General.ConcentrationCompactness

/-!
# Limits with masses

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Remark 4.10 (p. 104).  `(Q, ω)` is a closed symplectic manifold and `J` is compatible with
`ω`.  The maps `u_k` are defined on open sets `D_k ⊆ ℂ` which exhaust `O`.

* `LimMass e m`: the number `m = lim_{ρ → 0} lim_k e(ρ, k)`; `exists_limMass`: it exists after passing
  to a subsequence.
* `IsSmallEnergy om J ε`: the number `ε` is admissible in all estimates for maps of small energy;
  `exists_isSmallEnergy`.
* `SmoothLocConv.tendsto_energy`: the energies on compact sets converge.
* **`exists_limit_masses`**: maps of bounded energy have a subsequence which converges in `C^∞_loc`
  off a finite set, with limit masses at its points.
* **`neckMass_eq_zero`**: a neck of small mass has mass `0`.
* **`neck_match`**: the limits at the two ends of a neck of mass `0` agree.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold Topology ContDiff ENNReal
open Set Filter MeasureTheory Metric

noncomputable section

namespace GWMemoir.General

/-! ## 1. Limit masses -/

/-- `m = lim_{ρ → 0} lim_k e(ρ, k)`, for `e` increasing in `ρ`. -/
structure LimMass (e : ℝ → ℕ → ℝ≥0∞) (m : ℝ≥0∞) : Prop where
  lower : ∀ ρ : ℝ, 0 < ρ → ∀ c < m, ∀ᶠ k in atTop, c < e ρ k
  upper : ∀ c > m, ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ k in atTop, e ρ k < c

namespace LimMass

variable {e e' : ℝ → ℕ → ℝ≥0∞} {m m' : ℝ≥0∞}

lemma comp (h : LimMass e m) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    LimMass (fun ρ k => e ρ (φ k)) m :=
  ⟨fun ρ hρ c hc => hφ.eventually (h.lower ρ hρ c hc), fun c hc => by
    obtain ⟨ρ, hρ, h1⟩ := h.upper c hc
    exact ⟨ρ, hρ, hφ.eventually h1⟩⟩

lemma le_of_eventually (h : LimMass e m) {ρ : ℝ} (hρ : 0 < ρ) {C : ℝ≥0∞}
    (hC : ∃ᶠ k in atTop, e ρ k ≤ C) : m ≤ C := by
  by_contra hcon
  obtain ⟨k, h1, h2⟩ := (hC.and_eventually (h.lower ρ hρ C (not_le.1 hcon))).exists
  exact absurd h2 (not_lt.2 h1)

/-- Comparison: `e ≤ e'` after shrinking `ρ`. -/
lemma le_of_le (h : LimMass e m) (h' : LimMass e' m')
    (hle : ∀ ρ' : ℝ, 0 < ρ' → ∃ ρ : ℝ, 0 < ρ ∧ ∃ᶠ k in atTop, e ρ k ≤ e' ρ' k) : m ≤ m' := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  obtain ⟨ρ', hρ', h1⟩ := h'.upper c hc
  obtain ⟨ρ, hρ, h2⟩ := hle ρ' hρ'
  exact h.le_of_eventually hρ ((h2.and_eventually h1).mono fun k hk => hk.1.trans hk.2.le)

lemma congr (h : LimMass e m)
    (h1 : ∀ ρ' : ℝ, 0 < ρ' → ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ k in atTop, e ρ k ≤ e' ρ' k)
    (h2 : ∀ ρ : ℝ, 0 < ρ → ∃ ρ' : ℝ, 0 < ρ' ∧ ∀ᶠ k in atTop, e' ρ' k ≤ e ρ k) : LimMass e' m := by
  refine ⟨fun ρ' hρ' c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨ρ, hρ, h3⟩ := h1 ρ' hρ'
    filter_upwards [h3, h.lower ρ hρ c hc] with k a b using b.trans_le a
  · obtain ⟨ρ, hρ, h3⟩ := h.upper c hc
    obtain ⟨ρ', hρ', h4⟩ := h2 ρ hρ
    exact ⟨ρ', hρ', by filter_upwards [h3, h4] with k a b using b.trans_lt a⟩

lemma unique (h : LimMass e m) (h' : LimMass e m') : m = m' :=
  le_antisymm (h.le_of_le h' fun ρ hρ => ⟨ρ, hρ, Eventually.frequently (.of_forall fun _ => le_rfl)⟩)
    (h'.le_of_le h fun ρ hρ => ⟨ρ, hρ, Eventually.frequently (.of_forall fun _ => le_rfl)⟩)

/-- The limit mass is `0` if the numbers become small. -/
lemma zero_of (h : ∀ c > (0 : ℝ≥0∞), ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ k in atTop, e ρ k < c) : LimMass e 0 :=
  ⟨fun _ _ _ hc => absurd hc not_lt_zero, h⟩

end LimMass

/-- **Limit masses exist** for a subsequence, for finitely many families at once. -/
theorem exists_limMass {ι : Type*} [Finite ι] (e : ι → ℝ → ℕ → ℝ≥0∞)
    (hmono : ∀ i k, Monotone fun ρ => e i ρ k) :
    ∃ (φ : ℕ → ℕ) (m : ι → ℝ≥0∞), StrictMono φ ∧ ∀ i, LimMass (fun ρ k => e i ρ (φ k)) (m i) := by
  obtain ⟨L, φ, hφ, hL⟩ := CompactSpace.tendsto_subseq
    fun k => fun p : ι × ℕ => e p.1 (1 / ((p.2 : ℝ) + 1)) k
  rw [tendsto_pi_nhds] at hL
  refine ⟨φ, fun i => ⨅ j : ℕ, L (i, j), hφ, fun i => ⟨fun ρ hρ c hc => ?_, fun c hc => ?_⟩⟩
  · obtain ⟨j, hj⟩ := exists_nat_one_div_lt hρ
    filter_upwards [(hL (i, j)).eventually_const_lt (hc.trans_le (iInf_le _ j))] with k hk
    exact hk.trans_le (hmono i _ hj.le)
  · obtain ⟨j, hj⟩ := iInf_lt_iff.1 hc
    exact ⟨1 / ((j : ℝ) + 1), by positivity, (hL (i, j)).eventually_lt_const hj⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q}

/-! ## 2. Small energy -/

/-- The number `ε` is below the thresholds of the mean value inequality, of the energy of
nonconstant `J`-holomorphic planes and of the estimates on annuli. -/
structure IsSmallEnergy (om : SymplecticForm E Q) (J : AlmostComplexStructure E Q) (ε : ℝ) :
    Prop where
  pos : 0 < ε
  mean : ∃ C : ℝ, 0 < C ∧ ∀ (u : ℂ → Q) (c : ℂ) (r : ℝ), 0 < r → IsJHol J u (ball c r) →
    energy om J u (ball c r) < ENNReal.ofReal ε →
    energyDensity om J u c ≤ C * (energy om J u (ball c r)).toReal / r ^ 2
  quantum : ∀ u : ℂ → Q, IsJHol J u univ → (∃ z w, u z ≠ u w) →
    ENNReal.ofReal ε ≤ energy om J u univ
  osc : ∃ (Λ : ActionCover om J) (C : ℝ), 0 < C ∧ ∀ (u : ℂ → Q) (a b : ℝ), 0 ≤ a → 0 < b →
    IsJHol J u (annulus a b) → energy om J u (annulus a b) < ENNReal.ofReal ε →
    ∃ q ∈ Λ.I, (∀ z : ℂ, z ≠ 0 → 48 * a ≤ ‖z‖ → 48 * ‖z‖ ≤ b → u z ∈ Λ.inner q) ∧
      ∀ (θ : ℝ), 0 < θ → 48 * θ ≤ 1 → ∀ z w : ℂ, z ≠ 0 → w ≠ 0 → a ≤ θ * ‖z‖ → a ≤ θ * ‖w‖ →
        ‖z‖ ≤ θ * b → ‖w‖ ≤ θ * b → ‖chartAt E q (u z) - chartAt E q (u w)‖ ≤ C * Real.sqrt θ
  neck : ∃ C : ℝ, 0 < C ∧ ∀ (u : ℂ → Q) (a b : ℝ), 0 ≤ a → 0 < b →
    IsJHol J u (annulus a b) → energy om J u (annulus a b) < ENNReal.ofReal ε →
    ∀ θ : ℝ, 0 < θ → 48 * θ ≤ 1 → energy om J u (annulus (a / θ) (θ * b)) ≤ ENNReal.ofReal (C * θ)

theorem exists_isSmallEnergy [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → IsSmallEnergy om J ε := by
  obtain ⟨Λ⟩ := exists_actionCover hJ.isTame
  obtain ⟨ε₁, C₁, hε₁, hC₁, h1⟩ := exists_mean_value_inequality hJ.isTame
  obtain ⟨ε₂, hε₂, h2⟩ := exists_energy_quantum hJ.isTame
  obtain ⟨ε₃, C₃, hε₃, hC₃, h3⟩ := exists_annulus_decay Λ hJ (ν := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨ε₄, C₄, hε₄, hC₄, h4⟩ := exists_annulus_energy (om := om) hJ
  refine ⟨min (min ε₁ ε₂) (min ε₃ ε₄), by positivity, fun ε hε hle => ?_⟩
  obtain ⟨⟨l1, l2⟩, l3, l4⟩ : (ε ≤ ε₁ ∧ ε ≤ ε₂) ∧ ε ≤ ε₃ ∧ ε ≤ ε₄ := by
    simpa only [le_min_iff] using hle
  refine ⟨hε, ⟨C₁, hC₁, fun u c r hr hu hE => h1 u c r hr hu
      (hE.trans_le (ENNReal.ofReal_le_ofReal l1))⟩, fun u hu hn =>
      (ENNReal.ofReal_le_ofReal l2).trans (h2 u hu hn), ⟨Λ, C₃ * Real.sqrt ε, by positivity,
      fun u a b ha hb hu hE => ?_⟩, ⟨C₄ * ε, by positivity, fun u a b ha hb hu hE θ hθ hθ1 => ?_⟩⟩
  · obtain ⟨q, hq, h5, h6⟩ := h3 u a b ha hb hu (hE.trans_le (ENNReal.ofReal_le_ofReal l3))
    refine ⟨q, hq, fun z h7 h8 h9 => (h5 z h7 h8 h9).1, fun θ hθ hθ1 z w a1 a2 a3 a4 a5 a6 => ?_⟩
    refine (h6 θ hθ hθ1 z w a1 a2 a3 a4 a5 a6).trans ?_
    rw [← Real.sqrt_eq_rpow]
    have : (energy om J u (annulus a b)).toReal ≤ ε :=
      ENNReal.toReal_le_of_le_ofReal hε.le hE.le
    gcongr
  · refine (h4 u a b ha hb hu (hE.trans_le (ENNReal.ofReal_le_ofReal l4)) θ hθ hθ1).trans ?_
    calc _ ≤ ENNReal.ofReal (C₄ * θ) * ENNReal.ofReal ε := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-! ## 3. Convergence of the energy -/

/-- The open sets `D_k` exhaust `O`. -/
structure Exhausts (D : ℕ → Set ℂ) (O : Set ℂ) : Prop where
  isOpen : ∀ k, IsOpen (D k)
  sub : ∀ K ⊆ O, IsCompact K → ∀ᶠ k in atTop, K ⊆ D k

namespace Exhausts

variable {D : ℕ → Set ℂ} {O : Set ℂ}

lemma const (hO : IsOpen O) : Exhausts (fun _ => O) O :=
  ⟨fun _ => hO, fun _ hK _ => Eventually.of_forall fun _ => hK⟩

lemma mono (h : Exhausts D O) {O' : Set ℂ} (hO : O' ⊆ O) : Exhausts D O' :=
  ⟨h.isOpen, fun K hK hKc => h.sub K (hK.trans hO) hKc⟩

lemma comp (h : Exhausts D O) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Exhausts (fun k => D (φ k)) O :=
  ⟨fun _ => h.isOpen _, fun K hK hKc => hφ.eventually (h.sub K hK hKc)⟩

lemma eventually_nhds (h : Exhausts D O) (hO : IsOpen O) {z : ℂ} (hz : z ∈ O) :
    ∀ᶠ p in atTop ×ˢ 𝓝 z, p.2 ∈ D p.1 := by
  obtain ⟨K, hK, hzK, hKO⟩ := exists_compact_subset hO hz
  filter_upwards [tendsto_fst.eventually (h.sub K hKO hK),
    tendsto_snd.eventually (isOpen_interior.mem_nhds hzK)] with p a b using a (interior_subset b)

end Exhausts

namespace SmoothLocConv

variable {u : ℕ → ℂ → Q} {v : ℂ → Q} {O : Set ℂ} {D : ℕ → Set ℂ}

lemma comp_index (h : SmoothLocConv E u v O) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    SmoothLocConv E (fun k => u (φ k)) v O := fun z hz => by
  obtain ⟨q, r, hr, h1, h2, h3, h4⟩ := h z hz
  exact ⟨q, r, hr, h1, h2, hφ.eventually h3, fun n s hs => hφ.eventually (h4 n s hs)⟩

/-- The energy densities converge, jointly in the index and in the point. -/
theorem tendsto_density_prod (h : SmoothLocConv E u v O) (hO : IsOpen O) (hv : IsJHol J v O)
    (hD : Exhausts D O) (hu : ∀ k, IsJHol J (u k) (D k)) {z : ℂ} (hz : z ∈ O) :
    Tendsto (fun p : ℕ × ℂ => energyDensity om J (u p.1) p.2) (atTop ×ˢ 𝓝 z)
      (𝓝 (energyDensity om J v z)) := by
  obtain ⟨q, r, hr, h1, h2, h3, h4⟩ := h z hz
  have hb : ball z r ∈ 𝓝 z := ball_mem_nhds z hr
  have hsrc : ∀ᶠ p in atTop ×ˢ 𝓝 z, u p.1 p.2 ∈ (chartAt E q).source := by
    filter_upwards [tendsto_fst.eventually h3, tendsto_snd.eventually hb] with p a b using a b
  have hD' := hD.eventually_nhds hO hz
  have hsm : ∀ {w : ℂ → Q} {V : Set ℂ} {y : ℂ}, IsOpen V → IsJHol J w V → y ∈ V →
      w y ∈ (chartAt E q).source → ContDiffAt ℝ ∞ (chartRead (E := E) q w) y := by
    intro w V y hV hw hy hm
    have hV' : IsOpen (V ∩ w ⁻¹' (chartAt E q).source) :=
      hw.smooth.continuousOn.isOpen_inter_preimage hV (chartAt E q).open_source
    exact (contDiffOn_chartRead (hw.smooth.mono inter_subset_left) fun _ h => h.2).contDiffAt
      (hV'.mem_nhds ⟨hy, hm⟩)
  have hjet : PointJetConv ⊤ atTop (fun k => chartRead (E := E) q (u k)) (chartRead (E := E) q v) z := by
    refine pointJetConv_of_tendstoUniformlyOn hb ?_ ?_ h4
    · filter_upwards [hsrc, hD'] with p a b using hsm (hD.isOpen _) (hu _) b a
    · filter_upwards [hb] with y hy using hsm hO hv (h1 hy) (h2 hy)
  have h5 := hjet.tendsto_zero
  have h6 := ((hjet.mono (N' := ((0 + 1 : ℕ) : ℕ∞)) le_top).fderiv).tendsto_zero
  have h7 : Tendsto (fun p : ℕ × ℂ => _root_.fderiv ℝ (chartRead (E := E) q (u p.1)) p.2 1)
      (atTop ×ˢ 𝓝 z) (𝓝 (_root_.fderiv ℝ (chartRead (E := E) q v) z 1)) :=
    ((ContinuousLinearMap.apply ℝ E (1 : ℂ)).continuous.tendsto _).comp h6
  have hvz := h2 (mem_ball_self hr)
  have h8 : ContinuousAt (fun p : E × E => chartSq om J q p.1 p.2)
      (chartRead (E := E) q v z, _root_.fderiv ℝ (chartRead (E := E) q v) z 1) :=
    ((contDiffOn_chartSq om J q).continuousOn).continuousAt
      (((chartAt E q).open_target.prod isOpen_univ).mem_nhds
        ⟨(chartAt E q).map_source hvz, mem_univ _⟩)
  rw [hv.energyDensity_eq_chartSq hO hz hvz]
  refine (h8.tendsto.comp (h5.prodMk_nhds h7)).congr' ?_
  filter_upwards [hsrc, hD'] with p a b
  exact ((hu p.1).energyDensity_eq_chartSq (hD.isOpen _) b a).symm

/-- **The energies on compact sets converge.** -/
theorem tendsto_energy (h : SmoothLocConv E u v O) (hO : IsOpen O) (hv : IsJHol J v O)
    (hD : Exhausts D O) (hu : ∀ k, IsJHol J (u k) (D k)) {K : Set ℂ} (hK : IsCompact K)
    (hKO : K ⊆ O) : Tendsto (fun k => energy om J (u k) K) atTop (𝓝 (energy om J v K)) := by
  have hc : ContinuousOn (energyDensity om J v) K := (hv.continuousOn_energyDensity hO).mono hKO
  have h1 := tendstoUniformlyOn_of_prod (l := atTop) (f := fun k => energyDensity om J (u k)) hK hc
    fun y hy => h.tendsto_density_prod hO hv hD hu (hKO hy)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc
  have h2 := Metric.tendstoUniformlyOn_iff.1 h1 1 one_pos
  refine tendsto_lintegral_filter_of_dominated_convergence' (fun _ => ENNReal.ofReal (B + 1)) ?_ ?_
    ?_ ?_
  · filter_upwards [hD.sub K hKO hK] with k hk
    exact (((hu k).continuousOn_energyDensity (hD.isOpen k)).mono hk).aemeasurable
      hK.measurableSet |>.ennreal_ofReal
  · filter_upwards [h2] with k hk
    refine (ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun z hz => ?_)
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 := hk z hz
    have h4 := hB z hz
    rw [Real.dist_eq, abs_lt] at h3
    rw [Real.norm_eq_abs, abs_le] at h4
    linarith
  · rw [setLIntegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK.measure_lt_top.ne
  · refine (ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun z hz => ?_)
    exact (ENNReal.continuous_ofReal.tendsto _).comp (h1.tendsto_at hz)

end SmoothLocConv

/-! ## 4. Convergence off a finite set, with masses -/

/-- Energy at least `ε` concentrates at `p`. -/
def ConcentratesIn (om : SymplecticForm E Q) (J : AlmostComplexStructure E Q) (ε : ℝ≥0∞)
    (u : ℕ → ℂ → Q) (D : ℕ → Set ℂ) (p : ℂ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∀ᶠ k in atTop, ε ≤ energy om J (u k) (ball p ρ ∩ D k)

lemma ConcentratesIn.comp {ε : ℝ≥0∞} {u : ℕ → ℂ → Q} {D : ℕ → Set ℂ} {p : ℂ}
    (h : ConcentratesIn om J ε u D p) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    ConcentratesIn om J ε (fun k => u (φ k)) (fun k => D (φ k)) p := fun ρ hρ =>
  hφ.eventually (h ρ hρ)

/-- Disjoint discs around finitely many points. -/
lemma exists_disjoint_balls (F : Finset ℂ) :
    ∃ ρ : ℝ, 0 < ρ ∧ (F : Set ℂ).PairwiseDisjoint fun p => ball p ρ := by
  classical
  obtain ⟨U, hU, hd⟩ := F.finite_toSet.t2_separation
  have h1 : ∀ p : ℂ, ∃ ρ : ℝ, 0 < ρ ∧ ball p ρ ⊆ U p := fun p =>
    Metric.isOpen_iff.1 (hU p).2 p (hU p).1
  choose ρ hρ hρU using h1
  obtain ⟨σ, hσ, hle⟩ : ∃ σ : ℝ, 0 < σ ∧ ∀ p ∈ F, σ ≤ ρ p := by
    induction F using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | insert a s ha ih =>
      obtain ⟨σ, hσ, h⟩ := ih (hd.subset (by simp))
      refine ⟨min σ (ρ a), lt_min hσ (hρ a), fun p hp => ?_⟩
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h p hp)
  exact ⟨σ, hσ, fun p hp q hq hpq => (hd hp hq hpq).mono
    ((ball_subset_ball (hle p hp)).trans (hρU p)) ((ball_subset_ball (hle q hq)).trans (hρU q))⟩

/-- The energy on an open set is the supremum of the energies on compact subsets. -/
lemma energy_le_of_isCompact {v : ℂ → Q} {O : Set ℂ} (hO : IsOpen O) {C : ℝ≥0∞}
    (h : ∀ K ⊆ O, IsCompact K → energy om J v K ≤ C) : energy om J v O ≤ C := by
  obtain ⟨A, hA, hAO, hU, hm⟩ := hO.exists_iUnion_isClosed
  set ν := volume.withDensity fun z => ENNReal.ofReal (energyDensity om J v z) with hν
  have h1 : ∀ B, MeasurableSet B → ν B = energy om J v B := fun B hB => withDensity_apply _ hB
  set K : ℕ → Set ℂ := fun n => A n ∩ closedBall 0 n with hK
  have hKc : ∀ n, IsCompact (K n) := fun n => (isCompact_closedBall _ _).inter_left (hA n)
  have hKm : Monotone K := fun a b hab => inter_subset_inter (hm hab)
    (closedBall_subset_closedBall (Nat.cast_le.2 hab))
  have hKU : ⋃ n, K n = O := by
    refine subset_antisymm (iUnion_subset fun n => inter_subset_left.trans (hAO n)) fun z hz => ?_
    rw [← hU] at hz
    obtain ⟨n, hn⟩ := mem_iUnion.1 hz
    obtain ⟨k, hk⟩ := exists_nat_ge ‖z‖
    refine mem_iUnion.2 ⟨max n k, hm (le_max_left _ _) hn, ?_⟩
    rw [mem_closedBall_zero_iff]
    exact hk.trans (Nat.cast_le.2 (le_max_right _ _))
  have h2 := tendsto_measure_iUnion_atTop (μ := ν) hKm
  rw [hKU, h1 _ hO.measurableSet] at h2
  refine le_of_tendsto' h2 fun n => ?_
  change ν (K n) ≤ C
  rw [h1 _ (hKc n).measurableSet]
  exact h _ (inter_subset_left.trans (hAO n)) (hKc n)

/-- The energies of disjoint sets add up. -/
lemma sum_energy_le (u : ℂ → Q) (F : Finset ℂ) {A : ℂ → Set ℂ} {B : Set ℂ}
    (hA : ∀ p ∈ F, MeasurableSet (A p)) (hd : (F : Set ℂ).PairwiseDisjoint A)
    (hB : ∀ p ∈ F, A p ⊆ B) : ∑ p ∈ F, energy om J u (A p) ≤ energy om J u B := by
  have h3 : energy om J u (⋃ p ∈ F, A p) = ∑ p ∈ F, energy om J u (A p) :=
    lintegral_biUnion_finset hd hA _
  rw [← h3]
  exact energy_mono _ (iUnion₂_subset hB)

lemma ConcentratesIn.card_mul_le {ε C : ℝ≥0∞} {u : ℕ → ℂ → Q} {D : ℕ → Set ℂ}
    (hD : ∀ k, IsOpen (D k)) (hC : ∀ k, energy om J (u k) (D k) ≤ C) (F : Finset ℂ)
    (h : ∀ p ∈ F, ConcentratesIn om J ε u D p) : (F.card : ℝ≥0∞) * ε ≤ C := by
  classical
  obtain ⟨ρ, hρ, hd⟩ := exists_disjoint_balls F
  have h2 : ∀ᶠ k in atTop, ∀ p ∈ F, ε ≤ energy om J (u k) (ball p ρ ∩ D k) :=
    (eventually_all_finset F).2 fun p hp => h p hp _ hρ
  obtain ⟨k, hk⟩ := h2.exists
  calc (F.card : ℝ≥0∞) * ε = ∑ _p ∈ F, ε := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ F, energy om J (u k) (ball p ρ ∩ D k) := Finset.sum_le_sum hk
    _ ≤ energy om J (u k) (D k) := sum_energy_le _ F
        (fun p _ => (isOpen_ball.inter (hD k)).measurableSet)
        (hd.mono fun p => inter_subset_left) fun p _ => inter_subset_right
    _ ≤ C := hC k

/-- Where `|du_k|` is unbounded, the energy concentrates. -/
lemma concentratesIn_of_unbounded {ε : ℝ} (hε : IsSmallEnergy om J ε)
    {u : ℕ → ℂ → Q} {O : Set ℂ} {D : ℕ → Set ℂ} (hO : IsOpen O) (hD : Exhausts D O)
    (hu : ∀ k, IsJHol J (u k) (D k)) {p : ℂ} (hp : p ∈ O)
    {z : ℕ → ℂ} (hz : Tendsto z atTop (𝓝 p))
    (hblow : Tendsto (fun k => Real.sqrt (energyDensity om J (u k) (z k))) atTop atTop) :
    ConcentratesIn om J (ENNReal.ofReal ε) u D p := by
  obtain ⟨C₀, hC₀, hmv⟩ := hε.mean
  have hε₀ := hε.pos
  intro ρ hρ
  obtain ⟨r, hr, hrO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hp)
  set σ := min ρ r / 2 with hσ
  have hσ0 : 0 < σ := by positivity
  have hσρ : σ + σ ≤ ρ := by linarith [min_le_left ρ r]
  have hσr : σ + σ ≤ r := by linarith [min_le_right ρ r]
  filter_upwards [Metric.tendsto_nhds.1 hz σ hσ0, hD.sub _ hrO (isCompact_closedBall p r),
    hblow.eventually_gt_atTop (Real.sqrt (C₀ * ε / σ ^ 2))] with k h1 h0 h2
  by_contra hcon
  have hsubρ : ball (z k) σ ⊆ ball p ρ := ball_subset_ball' (by linarith)
  have hsubO : ball (z k) σ ⊆ D k :=
    ((ball_subset_ball' (by linarith)).trans ball_subset_closedBall).trans h0
  have h3 : energy om J (u k) (ball (z k) σ) < ENNReal.ofReal ε :=
    (energy_mono _ (subset_inter hsubρ hsubO)).trans_lt (not_le.1 hcon)
  have h4 := hmv (u k) (z k) σ hσ0 ((hu k).mono hsubO) h3
  have h5 : (energy om J (u k) (ball (z k) σ)).toReal ≤ ε :=
    ((ENNReal.lt_ofReal_iff_toReal_lt (h3.trans ENNReal.ofReal_lt_top).ne).1 h3).le
  have h6 : energyDensity om J (u k) (z k) ≤ C₀ * ε / σ ^ 2 := h4.trans (by gcongr)
  exact absurd (Real.sqrt_le_sqrt h6) (not_le.2 h2)

/-- **Convergence off a finite set, with masses.** -/
theorem exists_limit_masses [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J) {ε : ℝ}
    (hε : IsSmallEnergy om J ε) {O : Set ℂ} {D : ℕ → Set ℂ} {u : ℕ → ℂ → Q} {C : ℝ≥0∞}
    (hO : IsOpen O) (hD : Exhausts D O) (hu : ∀ k, IsJHol J (u k) (D k)) (hC : C ≠ ⊤)
    (hE : ∀ k, energy om J (u k) (D k) ≤ C) :
    ∃ (φ : ℕ → ℕ) (F : Finset ℂ) (v : ℂ → Q) (m : ℂ → ℝ≥0∞), StrictMono φ ∧ (F : Set ℂ) ⊆ O ∧
      IsJHol J v O ∧ SmoothLocConv E (fun k => u (φ k)) v (O \ F) ∧
      (∀ p ∈ F, ENNReal.ofReal ε ≤ m p ∧
        LimMass (fun ρ k => energy om J (u (φ k)) (ball p ρ ∩ D (φ k))) (m p)) ∧
      energy om J v O ≤ C := by
  classical
  have ht := hJ.isTame
  have hε₀ := hε.pos
  set P : ℕ → Prop := fun n => ∃ (φ : ℕ → ℕ) (F : Finset ℂ), StrictMono φ ∧ (F : Set ℂ) ⊆ O ∧
    (∀ p ∈ F, ConcentratesIn om J (ENNReal.ofReal ε) (fun k => u (φ k)) (fun k => D (φ k)) p) ∧
    F.card = n with hP
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt (ENNReal.ofReal_pos.2 hε₀).ne' hC
  have hPN : ∀ n, P n → n ≤ N := by
    rintro n ⟨φ, F, -, -, hF, rfl⟩
    by_contra hcon
    have h1 := ConcentratesIn.card_mul_le (fun k => hD.isOpen (φ k)) (fun k => hE (φ k)) F hF
    have h2 : (N : ℝ≥0∞) * ENNReal.ofReal ε ≤ F.card * ENNReal.ofReal ε := by
      gcongr; exact (not_le.1 hcon).le
    exact absurd (hN.trans_le (h2.trans h1)) (lt_irrefl _)
  have hP0 : P 0 := ⟨id, ∅, strictMono_id, by simp, by simp, rfl⟩
  obtain ⟨φ, F, hφ, hFO, hF, hFc⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le N) hP0
  have hmax : ∀ n, P n → n ≤ F.card := fun n hn => by
    rw [hFc]; exact Nat.le_findGreatest (hPN n hn) hn
  have hO' : IsOpen (O \ F) := hO.sdiff F.finite_toSet.isClosed
  have hbd : ∀ K ⊆ O \ F, IsCompact K → ∃ B : ℝ, ∀ᶠ k in atTop, ∀ z ∈ K,
      Real.sqrt (energyDensity om J (u (φ k)) z) ≤ B := by
    intro K hK hKc
    by_contra hcon
    push Not at hcon
    obtain ⟨ψ, hψ, h1⟩ := extraction_forall_of_frequently fun n : ℕ => hcon n
    choose z hzK hz using h1
    obtain ⟨p, hpK, χ, hχ, hzp⟩ := hKc.tendsto_subseq hzK
    have hall : StrictMono fun k => φ (ψ (χ k)) := hφ.comp (hψ.comp hχ)
    have h2 : ConcentratesIn om J (ENNReal.ofReal ε) (fun k => u (φ (ψ (χ k))))
        (fun k => D (φ (ψ (χ k)))) p := by
      refine concentratesIn_of_unbounded hε hO (hD.comp hall.tendsto_atTop) (fun k => hu _)
        (hK hpK).1 hzp ?_
      refine tendsto_atTop_mono (fun k => (hz (χ k)).le) ?_
      exact tendsto_natCast_atTop_atTop.comp hχ.tendsto_atTop
    have hpF : p ∉ F := (hK hpK).2
    have h3 : P (insert p F).card := by
      refine ⟨fun k => φ (ψ (χ k)), insert p F, hall, ?_, fun q hq => ?_, rfl⟩
      · rw [Finset.coe_insert]; exact insert_subset (hK hpK).1 hFO
      · rcases Finset.mem_insert.1 hq with rfl | hq
        · exact h2
        · exact (hF q hq).comp (hψ.comp hχ).tendsto_atTop
    have h4 := hmax _ h3
    rw [Finset.card_insert_of_notMem hpF] at h4
    omega
  have hDφ := hD.comp hφ.tendsto_atTop
  obtain ⟨ψ, v₀, hψ, hv₀, hconv⟩ := exists_convergent_subsequence ht hO' hDφ.isOpen
    (fun k => hu (φ k)) (fun K hK hKc => hDφ.sub K (hK.trans sdiff_subset) hKc) hbd
  have hφψ : StrictMono fun k => φ (ψ k) := hφ.comp hψ
  have hDψ := hD.comp hφψ.tendsto_atTop
  -- the energy of the limit
  have hcpt : ∀ K ⊆ O \ F, IsCompact K → energy om J v₀ K ≤ C := fun K hK hKc => by
    refine le_of_tendsto (hconv.tendsto_energy hO' hv₀ (hDψ.mono sdiff_subset) (fun k => hu _)
      hKc hK) ?_
    filter_upwards [hDψ.sub K (hK.trans sdiff_subset) hKc] with k hk
    exact (energy_mono _ hk).trans (hE _)
  have hEv : energy om J v₀ (O \ F) ≤ C := energy_le_of_isCompact hO' hcpt
  obtain ⟨v, hv, hvv⟩ := exists_extension_finset hJ hO F hFO hv₀ (ne_top_of_le_ne_top hC hEv)
  obtain ⟨χ, m, hχ, hm⟩ := exists_limMass (ι := F)
    (fun p ρ k => energy om J (u (φ (ψ k))) (ball p.1 ρ ∩ D (φ (ψ k))))
    (fun p k ρ ρ' hρ => energy_mono _ (inter_subset_inter_left _ (ball_subset_ball hρ)))
  refine ⟨fun k => φ (ψ (χ k)), F, v, fun p => if hp : p ∈ F then m ⟨p, hp⟩ else 0,
    hφψ.comp hχ, hFO, hv, ?_, fun p hp => ?_, ?_⟩
  · have h1 := hconv.comp_index hχ.tendsto_atTop
    intro z hz
    obtain ⟨q, r, hr, h1, h2, h3, h4⟩ := h1 z hz
    refine ⟨q, r, hr, h1, fun w hw => by rw [hvv (h1 hw)]; exact h2 hw, h3, fun n =>
      (h4 n).congr_right fun w hw => ?_⟩
    have h5 : chartRead (E := E) q v₀ =ᶠ[𝓝 w] chartRead (E := E) q v := by
      filter_upwards [isOpen_ball.mem_nhds hw] with x hx
      simp only [chartRead, hvv (h1 hx)]
    exact (h5.iteratedFDeriv ℝ n).self_of_nhds
  · simp only [hp, dif_pos]
    refine ⟨?_, hm ⟨p, hp⟩⟩
    refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    obtain ⟨ρ, hρ, h1⟩ := (hm ⟨p, hp⟩).upper c hc
    obtain ⟨k, h2, h3⟩ := (h1.and (((hF p hp).comp (hψ.comp hχ).tendsto_atTop) ρ hρ)).exists
    exact h3.trans h2.le
  · have h1 : energy om J v O = energy om J v (O \ F) :=
      (setLIntegral_congr (sdiff_null_ae_eq_self (F.finite_toSet.measure_zero _))).symm
    rw [h1, energy_congr hO' hvv]
    exact hEv

/-! ## 5. Necks of small mass -/

/-- Finitely many cases. -/
lemma exists_frequently_of_finset {ι : Type*} (I : Finset ι) {P : ι → ℕ → Prop}
    (h : ∀ᶠ k in atTop, ∃ q ∈ I, P q k) : ∃ q ∈ I, ∃ᶠ k in atTop, P q k := by
  by_contra hcon
  have h3 : ∀ᶠ k in atTop, ∀ q ∈ I, ¬ P q k := (eventually_all_finset I).2 fun q hq =>
    not_frequently.1 fun hf => hcon ⟨q, hq, hf⟩
  obtain ⟨k, h4, q, hq, h5⟩ := (h3.and h).exists
  exact h4 q hq h5

/-- **A neck of small mass has mass `0`.** -/
theorem neckMass_eq_zero {ε : ℝ} (hε : IsSmallEnergy om J ε) {u : ℕ → ℂ → Q} {a : ℕ → ℝ} {b : ℝ}
    (hb : 0 < b) (ha : ∀ k, 0 ≤ a k) (hu : ∀ k, IsJHol J (u k) (annulus (a k) b)) {m : ℝ≥0∞}
    (hm : LimMass (fun ρ k => energy om J (u k) (annulus (a k / ρ) ρ)) m)
    (hlt : m < ENNReal.ofReal ε) : m = 0 := by
  obtain ⟨C, hC, h⟩ := hε.neck
  obtain ⟨ρ₁, hρ₁, h1⟩ := hm.upper _ hlt
  set ρ := min ρ₁ (min b 1) with hρ
  have hρ0 : 0 < ρ := by positivity
  have l1 : ρ ≤ ρ₁ := min_le_left _ _
  have l2 : ρ ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have l3 : ρ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have h2 : ∀ θ : ℝ, 0 < θ → 48 * θ ≤ 1 → m ≤ ENNReal.ofReal (C * θ) := fun θ hθ hθ1 => by
    refine hm.le_of_eventually (ρ := θ * ρ) (by positivity) (Eventually.frequently ?_)
    filter_upwards [h1] with k hk
    have h3 : annulus (a k / ρ) ρ ⊆ annulus (a k) b :=
      annulus_mono (by rw [le_div_iff₀ hρ0]; exact mul_le_of_le_one_right (ha k) l3) l2
    have h4 : annulus (a k / ρ) ρ ⊆ annulus (a k / ρ₁) ρ₁ :=
      annulus_mono (div_le_div_of_nonneg_left (ha k) hρ0 l1) l1
    have h5 := h (u k) (a k / ρ) ρ (div_nonneg (ha k) hρ0.le) hρ0 ((hu k).mono h3)
      ((energy_mono _ h4).trans_lt hk) θ hθ hθ1
    rwa [div_div, mul_comm ρ θ] at h5
  have h3 : Tendsto (fun θ : ℝ => ENNReal.ofReal (C * θ)) (𝓝[>] 0) (𝓝 0) := by
    have h4 : Tendsto (fun θ : ℝ => ENNReal.ofReal (C * θ)) (𝓝 0) (𝓝 (ENNReal.ofReal (C * 0))) :=
      (ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)).tendsto 0
    rw [mul_zero, ENNReal.ofReal_zero] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  refine le_antisymm (ge_of_tendsto h3 ?_) zero_le
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 48 by norm_num)] with θ hθ
  exact h2 θ hθ.1 (by linarith [hθ.2])

/-- **The limits at the two ends of a neck of mass `0` agree.** -/
theorem neck_match [T2Space Q] {ε : ℝ} (hε : IsSmallEnergy om J ε)
    {u : ℕ → ℂ → Q} {a : ℕ → ℝ} {b : ℝ}
    (hb : 0 < b) (ha : ∀ k, 0 ≤ a k) (hu : ∀ k, IsJHol J (u k) (annulus (a k) b))
    (hm : LimMass (fun ρ k => energy om J (u k) (annulus (a k / ρ) ρ)) 0)
    {y y' : ℝ → Q} {x x' : Q} {z z' : ℝ → ℕ → ℂ}
    (hz : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ k in atTop, z t k ≠ 0 ∧ a k ≤ t * ‖z t k‖ ∧ ‖z t k‖ ≤ t)
    (hz' : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ k in atTop, z' t k ≠ 0 ∧ a k ≤ t * ‖z' t k‖ ∧ ‖z' t k‖ ≤ t)
    (hy : ∀ᶠ t in 𝓝[>] (0 : ℝ), Tendsto (fun k => u k (z t k)) atTop (𝓝 (y t)))
    (hy' : ∀ᶠ t in 𝓝[>] (0 : ℝ), Tendsto (fun k => u k (z' t k)) atTop (𝓝 (y' t)))
    (hx : Tendsto y (𝓝[>] 0) (𝓝 x)) (hx' : Tendsto y' (𝓝[>] 0) (𝓝 x')) : x = x' := by
  obtain ⟨Λ, C, hC, h⟩ := hε.osc
  obtain ⟨ρ₁, hρ₁, h1⟩ := hm.upper _ (ENNReal.ofReal_pos.2 hε.pos)
  set ρ := min ρ₁ (min b 1) with hρ
  have hρ0 : 0 < ρ := by positivity
  have l1 : ρ ≤ ρ₁ := min_le_left _ _
  have l2 : ρ ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have l3 : ρ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  -- the chart ball
  have h2 : ∀ᶠ k in atTop, ∃ q ∈ Λ.I,
      ∀ (t : ℝ), 0 < t → 48 * t ≤ ρ → ∀ z w : ℂ, z ≠ 0 → w ≠ 0 → a k ≤ t * ‖z‖ → a k ≤ t * ‖w‖ →
        ‖z‖ ≤ t → ‖w‖ ≤ t → u k z ∈ Λ.inner q ∧ u k w ∈ Λ.inner q ∧
          ‖chartAt E q (u k z) - chartAt E q (u k w)‖ ≤ C * Real.sqrt (t / ρ) := by
    filter_upwards [h1] with k hk
    have h3 : annulus (a k / ρ) ρ ⊆ annulus (a k) b :=
      annulus_mono (by rw [le_div_iff₀ hρ0]; exact mul_le_of_le_one_right (ha k) l3) l2
    have h4 : annulus (a k / ρ) ρ ⊆ annulus (a k / ρ₁) ρ₁ :=
      annulus_mono (div_le_div_of_nonneg_left (ha k) hρ0 l1) l1
    obtain ⟨q, hq, h5, h6⟩ := h (u k) (a k / ρ) ρ (div_nonneg (ha k) hρ0.le) hρ0 ((hu k).mono h3)
      ((energy_mono _ h4).trans_lt hk)
    refine ⟨q, hq, fun t ht htρ z w hz hw e1 e2 e3 e4 => ?_⟩
    have ht' : 48 * (t / ρ) ≤ 1 := by rw [← mul_div_assoc, div_le_one hρ0]; exact htρ
    have hin : ∀ z : ℂ, z ≠ 0 → a k ≤ t * ‖z‖ → ‖z‖ ≤ t → u k z ∈ Λ.inner q := by
      intro z hz e1 e3
      refine h5 z hz ?_ (by linarith)
      rw [← mul_div_assoc, div_le_iff₀ hρ0]
      nlinarith [norm_nonneg z]
    refine ⟨hin z hz e1 e3, hin w hw e2 e4, h6 (t / ρ) (by positivity) ht' z w hz hw ?_ ?_ ?_ ?_⟩
    · rw [div_mul_eq_mul_div]; gcongr
    · rw [div_mul_eq_mul_div]; gcongr
    · rwa [div_mul_cancel₀ _ hρ0.ne']
    · rwa [div_mul_cancel₀ _ hρ0.ne']
  obtain ⟨q, hq, hfr⟩ := exists_frequently_of_finset Λ.I h2
  have hcl := Λ.isClosed_inner hq
  have hch : ∀ {w : ℕ → Q} {w₀ : Q}, Tendsto w atTop (𝓝 w₀) → w₀ ∈ Λ.inner q →
      Tendsto (fun k => chartAt E q (w k)) atTop (𝓝 (chartAt E q w₀)) := fun hw hw0 =>
    ((chartAt E q).continuousAt hw0.1).tendsto.comp hw
  have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), y t ∈ Λ.inner q ∧ y' t ∈ Λ.inner q ∧
      ‖chartAt E q (y t) - chartAt E q (y' t)‖ ≤ C * Real.sqrt (t / ρ) := by
    filter_upwards [hz, hz', hy, hy', Ioo_mem_nhdsGT (show (0 : ℝ) < ρ / 48 by positivity)]
      with t e1 e2 e3 e4 e5
    have h4 := (hfr.and_eventually (e1.and e2)).mono fun k hk =>
      hk.1 t e5.1 (by linarith [e5.2]) _ _ hk.2.1.1 hk.2.2.1 hk.2.1.2.1 hk.2.2.2.1 hk.2.1.2.2
        hk.2.2.2.2
    have h5 := hcl.mem_of_frequently_of_tendsto (h4.mono fun k hk => hk.1) e3
    have h6 := hcl.mem_of_frequently_of_tendsto (h4.mono fun k hk => hk.2.1) e4
    exact ⟨h5, h6, le_of_tendsto_of_frequently ((hch e3 h5).sub (hch e4 h6)).norm
      (h4.mono fun k hk => hk.2.2)⟩
  have h4 := hcl.mem_of_tendsto hx (h3.mono fun t ht => ht.1)
  have h5 := hcl.mem_of_tendsto hx' (h3.mono fun t ht => ht.2.1)
  have h6 : Tendsto (fun t => ‖chartAt E q (y t) - chartAt E q (y' t)‖) (𝓝[>] (0 : ℝ))
      (𝓝 ‖chartAt E q x - chartAt E q x'‖) :=
    ((((chartAt E q).continuousAt h4.1).tendsto.comp hx).sub
      (((chartAt E q).continuousAt h5.1).tendsto.comp hx')).norm
  have h7 : Tendsto (fun t : ℝ => C * Real.sqrt (t / ρ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h8 : ContinuousAt (fun t : ℝ => C * Real.sqrt (t / ρ)) 0 := by fun_prop
    have h9 := h8.tendsto
    simp only [zero_div, Real.sqrt_zero, mul_zero] at h9
    exact h9.mono_left nhdsWithin_le_nhds
  have h8 := le_of_tendsto_of_tendsto h6 h7 (h3.mono fun t ht => ht.2.2)
  exact (chartAt E q).injOn h4.1 h5.1 (sub_eq_zero.1 (norm_le_zero_iff.1 h8))

end GWMemoir.General
