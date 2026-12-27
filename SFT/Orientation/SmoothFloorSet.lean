import SFT.Orientation.CentreDeco
import SFT.Orientation.SectionLimit

/-!
# The objects whose building has one floor and no nodes

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Sections 13.5, 15.1–15.5; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §6.6.

In a chart with the parameters `(r, a, ũ, v)` the glued building has one floor and no nodes if and only if `r_m ≠ 0` at each interface and `a_e ≠ 0` at each nodal pair inside a floor. The retraction of the
chart does not change `(r, a)`. So two points of this set near a point `p` of the chart are joined in it, near `p`, by a path in the parameters followed by the retraction. The path is a segment in
`(r, ũ, v)`, since `r_m > 0` is a convex condition. For an `a_e ∈ ℂ` which is zero at `p` it is `exp` of a segment.

* `exists_path_ne`: the paths in `ℂ \ {0}`.
* `ChartData.isSmoothFloor_glued_iff`: the condition in the chart.
* `ChartData.traceJoined_smoothFloor`: the statement in a chart, at each point of it.
* **`isOpen_floorSet`**: the objects whose building has one floor and no nodes form an open set.
* **`traceJoined_floorSet`**: near each object the smooth points of this set are joined in it by sc-smooth paths, and there are such points in each neighbourhood.
* `floorSet_iff_of_mor`: the set is invariant under the morphisms.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT StrongBundle MPolyfold
open GWMemoir.Neck (fstSc sndSc)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

/-! ## 1. Paths in `ℂ \ {0}` -/

/-- **Two points of `ℂ \ {0}` near `z₀` are joined near `z₀` by a smooth path in `ℂ \ {0}`**, also for `z₀ = 0`. -/
theorem exists_path_ne (z₀ : ℂ) {ε : ℝ} (hε : 0 < ε) : ∃ d > 0, d ≤ ε ∧ ∀ z ∈ ball z₀ d, ∀ w ∈ ball z₀ d, z ≠ 0 → w ≠ 0 →
    ∃ c : ℝ → ℂ, ContDiff ℝ ∞ c ∧ c 0 = z ∧ c 1 = w ∧ ∀ t, c t ∈ ball z₀ ε ∧ c t ≠ 0 := by
  have hκ : ContDiff ℝ ∞ fun t : ℝ => (Real.smoothTransition t : ℂ) := Complex.ofRealCLM.contDiff.comp Real.smoothTransition.contDiff
  rcases eq_or_ne z₀ 0 with rfl | h0
  · refine ⟨ε, hε, le_rfl, fun z hz w hw hz0 hw0 => ⟨fun t => Complex.exp (Complex.log z + Real.smoothTransition t * (Complex.log w - Complex.log z)), ?_, ?_, ?_, fun t => ⟨?_, Complex.exp_ne_zero _⟩⟩⟩
    · exact (contDiff_const.add (hκ.mul contDiff_const)).cexp
    · simp only [Real.smoothTransition.zero, Complex.ofReal_zero, zero_mul, add_zero, Complex.exp_log hz0]
    · simp only [Real.smoothTransition.one, Complex.ofReal_one, one_mul, add_sub_cancel, Complex.exp_log hw0]
    · rw [mem_ball_zero_iff] at hz hw ⊢
      have h1 := Real.log_lt_log (norm_pos_iff.2 hz0) hz
      have h2 := Real.log_lt_log (norm_pos_iff.2 hw0) hw
      have h3 := Real.smoothTransition.nonneg t
      have h4 := Real.smoothTransition.le_one t
      rw [Complex.norm_exp, ← Real.lt_log_iff_exp_lt hε]
      simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re, Complex.log_re]
      rcases h3.eq_or_lt with h5 | h5
      · rw [← h5]; linarith
      · nlinarith
  · refine ⟨min ε ‖z₀‖, lt_min hε (norm_pos_iff.2 h0), min_le_left _ _, fun z hz w hw _ _ => ⟨fun t => z + (Real.smoothTransition t : ℂ) * (w - z), contDiff_const.add (hκ.mul contDiff_const), ?_, ?_, fun t => ?_⟩⟩
    · simp only [Real.smoothTransition.zero, Complex.ofReal_zero, zero_mul, add_zero]
    · simp only [Real.smoothTransition.one, Complex.ofReal_one, one_mul, add_sub_cancel]
    · have h1 : z + Real.smoothTransition t • (w - z) ∈ ball z₀ (min ε ‖z₀‖) := (convex_ball z₀ _).add_smul_sub_mem hz hw ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
      rw [Complex.real_smul] at h1
      refine ⟨ball_subset_ball (min_le_left _ _) h1, fun h2 => ?_⟩
      replace h2 : z + (Real.smoothTransition t : ℂ) * (w - z) = 0 := h2
      rw [h2, mem_ball, dist_zero_left] at h1
      exact absurd h1 (not_lt.2 (min_le_right _ _))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 2. The set in a chart -/

namespace ChartData

variable {X : ChartData δ}

/-- **The building `Ψ(p)` has one floor and no nodes if and only if `r_m ≠ 0` for all `m` and `a_e ≠ 0` for all `e`.** -/
theorem isSmoothFloor_glued_iff {p : X.Sp 0} (hp : p ∈ X.O) : (glued p hp).IsSmoothFloor ↔ (∀ m, p.1.1 m ≠ 0) ∧ ∀ e, p.1.2.1 e ≠ 0 := by
  have h0 := mem_glueDom hp
  have h1 : (glued p hp).data.top = 0 ↔ ∀ m, p.1.1 m ≠ 0 := by
    rw [glued_top hp, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact ⟨fun h m => h (Finset.mem_univ m), fun h m _ => h m⟩
  refine and_congr_right_iff.2 (fun h => ?_) |>.trans (and_congr_left' h1)
  have hr := h1.1 h
  constructor
  · intro h2 e h3
    obtain ⟨⟨z, z'⟩, hz⟩ := Quot.exists_rep e.1
    have hz' : s(z, z') = e.1 := hz
    have h4 : s(z, z') ∈ (NodedSurface.sigma X.Y).nodes := hz' ▸ e.2.1
    have h5 : (gluePar p.1).at' z = 0 := by rw [gluePar_at_nodes h0 h4, hz', glPar_node, h3, gluingConst_eq_zero_iff]
    have h6 : s(pr p z, pr p z') ∈ (glued p hp).dom.nodes := (MultiDisks.mem_nodes_glued (X.𝓕.agrees_parO p)).2 ⟨z, z', h4, h5, rfl, rfl⟩
    rw [h2] at h6; exact h6
  · refine fun h2 => eq_empty_iff_forall_notMem.2 fun q => Sym2.ind (fun ζ ζ' h3 => ?_) q
    obtain ⟨z, z', h4, h5, -, -⟩ := (MultiDisks.mem_nodes_glued (X.𝓕.agrees_parO p)).1 h3
    rw [gluePar_at_nodes h0 h4, gluingConst_eq_zero_iff] at h5
    rcases nodes_cases X.hB ⟨_, h4⟩ with ⟨w, hw⟩ | ⟨e, he⟩
    · rw [show s(z, z') = s(w.1.1, w.1.2) from congrArg Subtype.val hw, glPar_iface_eq_zero_iff h0] at h5
      exact hr _ h5
    · rw [show s(z, z') = e.1 from congrArg Subtype.val he, glPar_node] at h5
      exact h2 e h5

variable (X) in
/-- The points of the chart with `r_m ≠ 0` and `a_e ≠ 0`. -/
def unbroken : Set X.Space := {p | (∀ m, p.down.1.1.1 m ≠ 0) ∧ ∀ e, p.down.1.1.2.1 e ≠ 0}

theorem continuous_coord : Continuous fun p : X.Space => p.down.1 := continuous_subtype_val.comp continuous_uliftDown

theorem isOpen_unbroken : IsOpen X.unbroken := by
  have h1 : Continuous fun p : X.Space => p.down.1.1.1 := continuous_fst.comp (continuous_fst.comp continuous_coord)
  have h2 : Continuous fun p : X.Space => p.down.1.1.2.1 := continuous_fst.comp (continuous_snd.comp (continuous_fst.comp continuous_coord))
  rw [show X.unbroken = (⋂ m, {p | p.down.1.1.1 m ≠ 0}) ∩ ⋂ e, {p | p.down.1.1.2.1 e ≠ 0} by ext p; simp only [unbroken, mem_ofPred_eq, mem_inter_iff, mem_iInter]]
  exact (isOpen_iInter_of_finite fun m => isOpen_ne_fun ((continuous_apply m).comp h1) continuous_const).inter
    (isOpen_iInter_of_finite fun e => isOpen_ne_fun ((continuous_apply e).comp h2) continuous_const)

/-- The point `R(u)` of the chart. -/
def retPt (u : X.Sp 0) (hu : u ∈ X.retr.U) : X.Space := ULift.up ⟨X.retr u, X.retr.apply_mem_retract hu⟩

/-- **The retraction does not change `(r, a)`.** -/
theorem retPt_mem_unbroken {u : X.Sp 0} {hu : u ∈ X.retr.U} : retPt u hu ∈ X.unbroken ↔ (∀ m, u.1.1 m ≠ 0) ∧ ∀ e, u.1.2.1 e ≠ 0 := Iff.rfl

/-- The distance in the parameters `(r, a, ũ, v)`. -/
theorem mem_ball_iff {u u₀ : X.Sp 0} {ρ : ℝ} (hρ : 0 < ρ) : u ∈ ball u₀ ρ ↔ ((∀ m, dist (u.1.1 m) (u₀.1.1 m) < ρ) ∧ (∀ e, dist (u.1.2.1 e) (u₀.1.2.1 e) < ρ) ∧ dist u.1.2.2 u₀.1.2.2 < ρ) ∧ dist u.2 u₀.2 < ρ := by
  have h1 : u ∈ ball u₀ ρ ↔ max (max (dist u.1.1 u₀.1.1) (max (dist u.1.2.1 u₀.1.2.1) (dist u.1.2.2 u₀.1.2.2))) (dist u.2 u₀.2) < ρ := Iff.rfl
  have h2 : dist u.1.1 u₀.1.1 < ρ ↔ ∀ m, dist (u.1.1 m) (u₀.1.1 m) < ρ := dist_pi_lt_iff hρ
  have h3 : dist u.1.2.1 u₀.1.2.1 < ρ ↔ ∀ e, dist (u.1.2.1 e) (u₀.1.2.1 e) < ρ := dist_pi_lt_iff hρ
  rw [h1, max_lt_iff, max_lt_iff, max_lt_iff, h2, h3]

/-- Near a point of the chart the parameters with `r_m ≥ 0` are in the domain of the retraction, and `R` maps them into a given neighbourhood. -/
theorem exists_ball_retPt (p : X.Space) {N : Set X.Space} (hN : IsOpen N) (hp : p ∈ N) : ∃ ρ > 0, ∀ u ∈ ball p.down.1 ρ, (∀ m, 0 ≤ u.1.1 m) → ∃ hu : u ∈ X.retr.U, retPt u hu ∈ N := by
  obtain ⟨t, ht, rfl⟩ := isOpen_induced_iff.1 hN
  obtain ⟨A, hA, rfl⟩ := isOpen_induced_iff.1 ht
  have h0 : p.down.1 ∈ X.retr.U := X.retr.retract_subset p.down.2
  have h1 : X.retr p.down.1 = p.down.1 := X.retr.apply_eq_self_of_mem_retract p.down.2
  have hc : ContinuousWithinAt X.retr X.retr.U p.down.1 := X.retr.isSc1.isSc0.continuousOn_base _ h0
  obtain ⟨ρ₁, h2, h3⟩ := Metric.mem_nhdsWithin_iff.1 (hc (hA.mem_nhds (by rw [h1]; exact hp)))
  obtain ⟨ρ₂, h4, h5⟩ := X.retr.relOpen.exists_ball_inter_subset h0
  refine ⟨min ρ₁ ρ₂, lt_min h2 h4, fun u hu hr => ?_⟩
  have h6 := h5 ⟨ball_subset_ball (min_le_right _ _) hu, hr⟩
  exact ⟨h6, h3 ⟨ball_subset_ball (min_le_left _ _) hu, h6⟩⟩

/-- Each neighbourhood of a point of the chart has points with `r_m ≠ 0`, `a_e ≠ 0`. -/
theorem exists_mem_unbroken (p : X.Space) {N : Set X.Space} (hN : IsOpen N) (hp : p ∈ N) : ∃ q ∈ N, q ∈ X.unbroken := by
  classical
  obtain ⟨ρ, hρ, h⟩ := exists_ball_retPt p hN hp
  have hr : ∀ m, 0 ≤ p.down.1.1.1 m := (mem_glueDom p.down.2).2
  let u : X.Sp 0 := ((fun m => p.down.1.1.1 m + ρ / 2, fun e => if p.down.1.1.2.1 e = 0 then ((ρ / 2 : ℝ) : ℂ) else p.down.1.1.2.1 e, p.down.1.1.2.2), p.down.1.2)
  have hb : u ∈ ball p.down.1 ρ := by
    refine (mem_ball_iff hρ).2 ⟨⟨fun m => ?_, fun e => ?_, (dist_self _).trans_lt hρ⟩, (dist_self _).trans_lt hρ⟩
    · change dist (p.down.1.1.1 m + ρ / 2) (p.down.1.1.1 m) < ρ
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hρ)]; exact half_lt_self hρ
    · change dist (if p.down.1.1.2.1 e = 0 then ((ρ / 2 : ℝ) : ℂ) else p.down.1.1.2.1 e) (p.down.1.1.2.1 e) < ρ
      split_ifs with h1
      · rw [h1, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hρ)]; exact half_lt_self hρ
      · rw [dist_self]; exact hρ
  obtain ⟨hu, hu'⟩ := h u hb fun m => (add_pos_of_nonneg_of_pos (hr m) (half_pos hρ)).le
  refine ⟨_, hu', retPt_mem_unbroken.2 ⟨fun m => (add_pos_of_nonneg_of_pos (hr m) (half_pos hρ)).ne', fun e => ?_⟩⟩
  change (if p.down.1.1.2.1 e = 0 then ((ρ / 2 : ℝ) : ℂ) else p.down.1.1.2.1 e) ≠ 0
  split_ifs with h1
  exacts [Complex.ofReal_ne_zero.2 (half_pos hρ).ne', h1]

/-- The chart of `O` by the parameters. -/
def coordChart (X : ChartData δ) : MChart X.Space := saURetractChart X.isScRetract ⟨_, X.center_mem⟩

theorem isChart_coordChart : X.polyfold.IsChart X.coordChart := X.polyfold.isChart_of_mem (mem_singleton _)

theorem coordChart_symm {u : X.Sp 0} (hu : u ∈ X.O) : X.coordChart.symm u = ULift.up ⟨u, hu⟩ := dif_pos hu

theorem smooth_coord {p : X.Space} (hp : p ∈ X.polyfold.smoothSet) : p.down.1 ∈ X.Sp.smooth :=
  X.Sp.mem_smooth_iff.2 fun m => (X.polyfold.mem_levelSet_iff isChart_coordChart (mem_univ p)).1 (mem_iInter.1 hp m)

/-- **Near each point `p` of the chart the smooth points with `r_m ≠ 0`, `a_e ≠ 0` are joined by sc-smooth paths in this set**, and there are such points in each neighbourhood of `p`. -/
theorem traceJoined_unbroken (p : X.Space) : TraceJoined X.polyfold X.unbroken p := fun N hN hp => by
  classical
  obtain ⟨ρ, hρ, h⟩ := exists_ball_retPt p hN hp
  choose d hd hdρ hc using fun e => exists_path_ne (p.down.1.1.2.1 e) hρ
  obtain ⟨d', hd', hdd⟩ : ∃ d' > 0, ∀ e, d' ≤ d e := by
    have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ e, s ≤ d e := eventually_all.2 fun e => Filter.mem_of_superset (Ioc_mem_nhdsGT (hd e)) fun s hs => hs.2
    exact (h1.and self_mem_nhdsWithin).exists.imp fun s hs => ⟨hs.2, hs.1⟩
  set σ := min ρ d' with hσd
  have hσ : 0 < σ := lt_min hρ hd'
  have hVo : IsOpen (N ∩ (fun q : X.Space => q.down.1) ⁻¹' ball p.down.1 σ) := hN.inter (isOpen_ball.preimage continuous_coord)
  have hpV : p ∈ N ∩ (fun q : X.Space => q.down.1) ⁻¹' ball p.down.1 σ := ⟨hp, mem_ball_self hσ⟩
  refine ⟨_, hVo, hpV, inter_subset_left, ?_, ?_⟩
  · obtain ⟨q, h1, h2⟩ := exists_mem_unbroken p hVo hpV
    obtain ⟨q', h3, h4⟩ := X.polyfold.dense_smoothSet.exists_mem_open (hVo.inter isOpen_unbroken) ⟨q, h1, h2⟩
    exact ⟨q', h4, h3⟩
  rintro q ⟨⟨-, hqσ⟩, hq⟩ q' ⟨⟨-, hqσ'⟩, hq'⟩ hs hs'
  set u := q.down.1 with hu
  set u' := q'.down.1 with hu'
  have hb := (mem_ball_iff hσ).1 hqσ
  have hb' := (mem_ball_iff hσ).1 hqσ'
  choose c hcs hc0 hc1 hct using fun e => hc e (u.1.2.1 e) ((hb.1.2.1 e).trans_le ((min_le_right _ _).trans (hdd e))) (u'.1.2.1 e) ((hb'.1.2.1 e).trans_le ((min_le_right _ _).trans (hdd e))) (hq.2 e) (hq'.2 e)
  have hr : ∀ m, 0 < u.1.1 m := fun m => lt_of_le_of_ne ((mem_glueDom q.down.2).2 m) (hq.1 m).symm
  have hr' : ∀ m, 0 < u'.1.1 m := fun m => lt_of_le_of_ne ((mem_glueDom q'.down.2).2 m) (hq'.1 m).symm
  let S : (Fin 1 → ℝ) → X.Sp 0 := fun t => u + Real.smoothTransition (t 0) • (u' - u)
  let G : (Fin 1 → ℝ) → X.Sp 0 := fun t => (((S t).1.1, fun e => c e (t 0), (S t).1.2.2), (S t).2)
  have hκ : ∀ t : Fin 1 → ℝ, Real.smoothTransition (t 0) ∈ Icc (0 : ℝ) 1 := fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hSb : ∀ t, S t ∈ ball p.down.1 ρ := fun t => ball_subset_ball (min_le_left _ _) ((convex_ball p.down.1 σ).add_smul_sub_mem hqσ hqσ' (hκ t))
  have hGb : ∀ t, G t ∈ ball p.down.1 ρ := fun t => (mem_ball_iff hρ).2 ⟨⟨((mem_ball_iff hρ).1 (hSb t)).1.1, fun e => (hct e (t 0)).1, ((mem_ball_iff hρ).1 (hSb t)).1.2.2⟩, ((mem_ball_iff hρ).1 (hSb t)).2⟩
  have hGr : ∀ t m, 0 < (G t).1.1 m := fun t m => by
    have h1 : (G t).1.1 m = u.1.1 m + Real.smoothTransition (t 0) • (u'.1.1 m - u.1.1 m) := rfl
    rw [h1]
    exact (convex_Ioi (0 : ℝ)).add_smul_sub_mem (hr m) (hr' m) (hκ t)
  choose hGU hGN using fun t => h (G t) (hGb t) fun m => (hGr t m).le
  have hU1 := isScDomain_univ (rnSc 1)
  have hSs : IsScSmooth (E := rnSc 1) (F := X.Sp) univ S := by
    have hc₀ : IsScSmooth (E := rnSc 1) (F := X.Sp) univ fun _ => u := isScSmooth_const_of_mem_smooth hU1 (smooth_coord hs)
    have hc₁ : IsScSmooth (E := rnSc 1) (F := X.Sp) univ fun _ => u' - u := isScSmooth_const_of_mem_smooth hU1 (sub_mem (smooth_coord hs') (smooth_coord hs))
    have hρ : IsScSmooth (E := rnSc 1) (F := ScBanach.const ℝ) univ fun t : Fin 1 → ℝ => Real.smoothTransition (t 0) :=
      IsScSmooth.of_contDiffOn_finiteDimensional (V := ℝ) hU1 ((Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ (0 : Fin 1))).contDiffOn)
    exact hc₀.add hU1 (hρ.smul hU1 hc₁)
  have hcs' : IsScSmooth (E := rnSc 1) (F := ScBanach.const (FloorNode X.B → ℂ)) univ fun t : Fin 1 → ℝ => fun e => c e (t 0) :=
    IsScSmooth.of_contDiffOn_finiteDimensional (V := FloorNode X.B → ℂ) hU1 (contDiff_pi.2 fun e => (hcs e).comp (contDiff_apply ℝ ℝ (0 : Fin 1))).contDiffOn
  have hu0 := isScDomain_univ X.Sp
  have hGs : IsScSmooth (E := rnSc 1) (F := X.Sp) univ G := by
    have h1 : IsScSmooth (E := X.Sp) (F := ScBanach.const (Fin X.B.top → ℝ)) univ fun p => p.1.1 := ((fstSc _ _).comp (fstSc (GSp δ X.hB X.N) _)).isScSmooth hu0
    have h2 : IsScSmooth (E := X.Sp) (F := ZSp δ X.hB X.N) univ fun p => p.1.2.2 := ((sndSc _ _).comp ((sndSc _ _).comp (fstSc (GSp δ X.hB X.N) _))).isScSmooth hu0
    have h3 : IsScSmooth (E := X.Sp) (F := ScBanach.const X.𝓕.DefPar) univ fun p => p.2 := (sndSc _ _).isScSmooth hu0
    have k1 := IsScSmooth.comp hU1 hu0 h1 hSs (mapsTo_univ _ _)
    have k2 := IsScSmooth.comp hU1 hu0 h2 hSs (mapsTo_univ _ _)
    have k3 := IsScSmooth.comp hU1 hu0 h3 hSs (mapsTo_univ _ _)
    exact IsScSmooth.scPair hU1 (IsScSmooth.scPair hU1 k1 (IsScSmooth.scPair hU1 hcs' k2)) k3
  have hγ : ∀ t, X.coordChart.symm (X.retr (G t)) = retPt (G t) (hGU t) := fun t => coordChart_symm _
  refine ⟨fun t => X.coordChart.symm (X.retr (G t)), isScSmoothMap_rn_chart_symm isChart_coordChart (IsScSmooth.comp hU1 X.retr.isScDomain X.retr.isScSmooth hGs fun t _ => hGU t) fun t => X.retr.apply_mem_retract (hGU t),
    ?_, ?_, fun t => ?_⟩
  · have h1 : G (pt1 0) = u := by
      have h2 : S (pt1 0) = u := by change u + Real.smoothTransition ((pt1 0 : Fin 1 → ℝ) 0) • (u' - u) = u; rw [pt1_apply, Real.smoothTransition.zero, zero_smul, add_zero]
      change (((S (pt1 0)).1.1, fun e => c e ((pt1 0 : Fin 1 → ℝ) 0), (S (pt1 0)).1.2.2), (S (pt1 0)).2) = u
      rw [h2, pt1_apply, funext hc0]
    change X.coordChart.symm (X.retr (G (pt1 0))) = q
    rw [h1, hu, X.retr.apply_eq_self_of_mem_retract q.down.2]; exact coordChart_symm q.down.2
  · have h1 : G (pt1 1) = u' := by
      have h2 : S (pt1 1) = u' := by change u + Real.smoothTransition ((pt1 1 : Fin 1 → ℝ) 0) • (u' - u) = u'; rw [pt1_apply, Real.smoothTransition.one, one_smul, add_sub_cancel]
      change (((S (pt1 1)).1.1, fun e => c e ((pt1 1 : Fin 1 → ℝ) 0), (S (pt1 1)).1.2.2), (S (pt1 1)).2) = u'
      rw [h2, pt1_apply, funext hc1]
    change X.coordChart.symm (X.retr (G (pt1 1))) = q'
    rw [h1, hu', X.retr.apply_eq_self_of_mem_retract q'.down.2]; exact coordChart_symm q'.down.2
  · change X.coordChart.symm (X.retr (G t)) ∈ _
    rw [hγ t]
    exact ⟨hGN t, retPt_mem_unbroken.2 ⟨fun m => (hGr t m).ne', fun e => (hct e (t 0)).2⟩⟩

end ChartData

/-! ## 3. The statement is local -/

section Transfer

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X} {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {PY : MPolyfold Y}

/-- `TraceJoined` is invariant under a local sc-diffeomorphism `f` with `x ∈ G ↔ f(x) ∈ G'`. -/
theorem _root_.Polyfold.TraceJoined.of_scDiffeoOn {f : X → Y} {g : Y → X} {U : Set X} {V : Set Y} (hf : PX.IsScDiffeoOn PY f g U V) {G : Set X} {G' : Set Y} (hG : ∀ x ∈ U, x ∈ G ↔ f x ∈ G') {x : X} (hx : x ∈ U)
    (h : TraceJoined PY G' (f x)) : TraceJoined PX G x := fun N hN hxN => by
  have hsm : ∀ {y}, y ∈ V → y ∈ PY.smoothSet → g y ∈ PX.smoothSet := fun hy hs => mem_iInter.2 fun m => (hf.symm.mem_levelSet_iff hy m).2 (mem_iInter.1 hs m)
  have hsm' : ∀ {y}, y ∈ U → y ∈ PX.smoothSet → f y ∈ PY.smoothSet := fun hy hs => mem_iInter.2 fun m => (hf.mem_levelSet_iff hy m).2 (mem_iInter.1 hs m)
  have hN' : IsOpen (V ∩ g ⁻¹' (N ∩ U)) := hf.isScSmoothOn_inv.continuousOn.isOpen_inter_preimage hf.isScSmoothOn_inv.isOpen (hN.inter hf.isScSmoothOn.isOpen)
  obtain ⟨W, hW, hxW, hWN, ⟨p, hp, hps⟩, hj⟩ := h _ hN' ⟨hf.mapsTo hx, by rw [mem_preimage, hf.left_inv x hx]; exact ⟨hxN, hx⟩⟩
  refine ⟨U ∩ f ⁻¹' W, hf.isScSmoothOn.continuousOn.isOpen_inter_preimage hf.isScSmoothOn.isOpen hW, ⟨hx, hxW⟩, fun y hy => ?_, ⟨g p, ?_, hsm (hWN hp.1).1 hps⟩, fun q hq q' hq' hs hs' => ?_⟩
  · have h1 := (hWN hy.2).2.1
    rwa [hf.left_inv y hy.1] at h1
  · have h1 := (hWN hp.1).2.2
    have h2 := hf.right_inv p (hWN hp.1).1
    refine ⟨⟨h1, ?_⟩, (hG _ h1).2 ?_⟩
    · rw [mem_preimage, h2]; exact hp.1
    · rw [h2]; exact hp.2
  · obtain ⟨γ, hγ, h0, h1, hγN⟩ := hj (f q) ⟨hq.1.2, (hG q hq.1.1).1 hq.2⟩ (f q') ⟨hq'.1.2, (hG q' hq'.1.1).1 hq'.2⟩ (hsm' hq.1.1 hs) (hsm' hq'.1.1 hs')
    refine ⟨fun t => g (γ t), ?_, (congrArg g h0).trans (hf.left_inv q hq.1.1), (congrArg g h1).trans (hf.left_inv q' hq'.1.1), fun t => ⟨(hγN t).1.2.1, (hG _ (hγN t).1.2.2).2 ?_⟩⟩
    · exact hf.isScSmoothOn_inv.comp hγ fun t _ => (hγN t).1.1
    · rw [hf.right_inv _ (hγN t).1.1]; exact (hγN t).2

end Transfer

/-! ## 4. The set of objects -/

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)}

variable (a) in
/-- **The objects whose building has one floor and no nodes.** -/
def floorSet : Set a.S.A.Obj := {y | ((modelTriv a y).bld y).IsSmoothFloor}

/-- The condition can be read in each trivialization. -/
theorem mem_floorSet_iff {x y : a.S.A.Obj} (T : ChartTriv a x) (hy : y ∈ T.V) : y ∈ floorSet a ↔ (T.bld y).IsSmoothFloor := by
  have f := ChartTriv.morIso (T := modelTriv a y) (T' := T) (a.S.A.X.unit y) (a.S.A.X.src_unit y) (a.S.A.X.tgt_unit y) (modelTriv a y).mem hy
  exact ⟨f.isSmoothFloor, f.symm.isSmoothFloor⟩

/-- In a trivialization: `r_m ≠ 0` and `a_e ≠ 0`. -/
theorem mem_floorSet_iff_unbroken {x y : a.S.A.Obj} (T : ChartTriv a x) (hy : y ∈ T.V) : y ∈ floorSet a ↔ T.ψ y ∈ T.i.X.unbroken := (mem_floorSet_iff T hy).trans (isSmoothFloor_glued_iff (T.pt y).2)

/-- The set is invariant under the morphisms. -/
theorem floorSet_iff_of_mor {x y : a.S.A.Obj} (φ : a.S.A.Mor) (h1 : a.S.A.X.src φ = x) (h2 : a.S.A.X.tgt φ = y) : x ∈ floorSet a ↔ y ∈ floorSet a := by
  have f := ChartTriv.morIso (T := modelTriv a x) (T' := modelTriv a y) φ h1 h2 (modelTriv a x).mem (modelTriv a y).mem
  exact ⟨f.isSmoothFloor, f.symm.isSmoothFloor⟩

/-- **The objects whose building has one floor and no nodes form an open set.** -/
theorem isOpen_floorSet : IsOpen (floorSet a) := isOpen_iff_mem_nhds.2 fun y hy => by
  have hd := (modelTriv a y).iso.base
  have h1 := hd.isScSmoothOn.continuousOn.isOpen_inter_preimage hd.isScSmoothOn.isOpen isOpen_unbroken
  exact Filter.mem_of_superset (h1.mem_nhds ⟨(modelTriv a y).mem, (mem_floorSet_iff_unbroken _ (modelTriv a y).mem).1 hy⟩) fun z hz => (mem_floorSet_iff_unbroken _ hz.1).2 hz.2

/-- **Near each object `y` the smooth objects whose building has one floor and no nodes are joined by sc-smooth paths of such objects**, and there are such objects in each neighbourhood of `y`. The building of `y`
may have several floors and nodes. -/
theorem traceJoined_floorSet (y : a.S.A.Obj) : TraceJoined a.S.A.X.PObj (floorSet a) y :=
  TraceJoined.of_scDiffeoOn (modelTriv a y).iso.base (fun _ hz => mem_floorSet_iff_unbroken _ hz) (modelTriv a y).mem (traceJoined_unbroken _)

end SFT
