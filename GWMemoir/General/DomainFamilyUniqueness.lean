import GWMemoir.General.DomainFamilyUniquenessVelocity

/-!
# Uniqueness in the families of glued surfaces

This file is part of the proof of Theorem 2.13 of H. Hofer, K. Wysocki, E. Zehnder, *Applications of Polyfold
Theory I: The Polyfolds of Gromov–Witten Theory*.  Let `v ↦ J(v)` be a smooth family of complex structures on the noded
surface `S` which represents `H¹(S, j, Z)`.  Isomorphisms `(S_c, J(v)) → (S_{c'}, J(v'))` with small `v`, `v'`, `c`, `c'` which
fix the points of `Z` and are close to the identity away from the nodal points are the identity, with `v = v'` and `c = c'`.

Let `φ_n` be such a sequence and `ε_n` the sum of `|v'_n - v_n|` and of the distance of `φ_n` to the identity outside of
the discs.  By the estimate in the necks the distance is at most `C ε_n |w|` in the discs.  If `ε_n > 0`, the difference
quotients converge to a vector field which vanishes, against the choice of `ε_n`; and `ε_n = 0` is the assertion.

## Main results

* `coreSet`: the complement of the discs; `IsoSeq.NearId.exists_neck_bound`: the bounds in the necks.
* `IsoSeq.FamilyData.eventually_eq`: the statement along an ultrafilter.
* **`uniqueness_near_identity`**: the statement along a filter.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open NodalSurface SmallDiskStructure

variable {m : ℕ} {X : NodalSurface m} {𝒟 : SmallDiskStructure X} {ι : Type} {A : IsoSeq 𝒟 ι}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. Bounds on compact sets -/

/-- Local bounds give a bound on a compact set. -/
lemma exists_bound_of_compact {l : Filter ι} {K : Set X.S} (hK : IsCompact K) {F : ι × X.S → ℝ} {ε : ι → ℝ}
    (hε : ∀ᶠ n in l, 0 ≤ ε n) (h : ∀ p ∈ K, ∃ C, ∀ᶠ z : ι × X.S in l ×ˢ 𝓝 p, F z ≤ C * ε z.1) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ n in l, ∀ y ∈ K, F (n, y) ≤ C * ε n := by
  refine hK.induction_on (p := fun s => ∃ C, 0 ≤ C ∧ ∀ᶠ n in l, ∀ y ∈ s, F (n, y) ≤ C * ε n)
    ⟨0, le_rfl, Eventually.of_forall fun n y hy => absurd hy (notMem_empty y)⟩
    (fun s t hst ⟨C, h0, h1⟩ => ⟨C, h0, h1.mono fun n hn y hy => hn y (hst hy)⟩) ?_ fun p hp => ?_
  · rintro s t ⟨C, h0, h1⟩ ⟨C', h0', h1'⟩
    refine ⟨C + C', add_nonneg h0 h0', ?_⟩
    filter_upwards [h1, h1', hε] with n a1 a2 a3 y hy
    rcases hy with hy | hy
    · exact (a1 y hy).trans (mul_le_mul_of_nonneg_right (by linarith) a3)
    · exact (a2 y hy).trans (mul_le_mul_of_nonneg_right (by linarith) a3)
  · obtain ⟨C, hC⟩ := h p hp
    obtain ⟨p₁, h1, p₂, h2, h3⟩ := eventually_prod_iff.1 hC
    refine ⟨{y | p₂ y}, mem_nhdsWithin_of_mem_nhds h2, max C 0, le_max_right _ _, ?_⟩
    filter_upwards [h1, hε] with n a1 a2 y hy
    exact (h3 a1 hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) a2)

/-- The complement of the open discs of radius `ρ`. -/
def coreSet (𝒟 : SmallDiskStructure X) (ρ : ℝ) : Set X.S := (⋃ x, 𝒟.disk x ρ)ᶜ

lemma mem_coreSet {ρ : ℝ} {p : X.S} : p ∈ coreSet 𝒟 ρ ↔ ∀ x, p ∉ 𝒟.disk x ρ := by
  rw [coreSet, mem_compl_iff, mem_iUnion, not_exists]

lemma isCompact_coreSet (ρ : ℝ) : IsCompact (coreSet 𝒟 ρ) :=
  (isOpen_iUnion fun x => isOpen_disk x ρ).isClosed_compl.isCompact

lemma not_nodal_of_mem_coreSet {ρ : ℝ} (hρ : 0 < ρ) {p : X.S} (hp : p ∈ coreSet 𝒟 ρ) : p ∉ nodalPts X := fun hn =>
  mem_coreSet.1 hp ⟨p, hn⟩ (self_mem_disk (𝒟 := 𝒟) ⟨p, hn⟩ hρ)

lemma pt_mem_coreSet {ρ : ℝ} (hρ1 : ρ < 1) {x : nodalPts X} {w : ℂ} (h1 : ρ ≤ ‖w‖) (h2 : ‖w‖ < 1) :
    𝒟.pt x w ∈ coreSet 𝒟 ρ := mem_coreSet.2 fun y hy => by
  obtain rfl : y = x := eq_of_mem (disk_subset_cdisk _ _ (disk_mono hρ1.le hy)) (pt_mem_cdisk h2.le h2.le)
  have := hy.2
  rw [chart_pt h2.le] at this
  linarith

namespace IsoSeq

variable {J : E → AlmostComplexStructure E2 X.S} {v v' : ι → E} {𝒰 : Ultrafilter ι} {ε : ι → ℝ} {p : X.S} {e : E}

/-- **The bounds in the necks** follow from the bounds outside of the discs. -/
theorem NearId.exists_neck_bound (h : A.NearId 𝒰) (hbase : J 0 = X.j) : ∃ ρ₀ > 0, ρ₀ < 1 ∧ ∀ ρ > 0, ρ < ρ₀ →
    ∀ ε : ι → ℝ, (∀ n, 0 ≤ ε n) → Tendsto ε 𝒰 (𝓝 0) → (∀ p ∈ coreSet 𝒟 ρ, A.BoundAt J 𝒰 ε p) →
      ∃ C, 0 ≤ C ∧ ∀ᶠ n in 𝒰, ∀ (x : nodalPts X) (w : ℂ), ‖w‖ ≤ ρ → ((A.c n).at' x ≠ 0 → ‖(A.c n).at' x‖ / ρ ≤ ‖w‖) →
        𝒟.pt x w ∈ 𝒟.dom (A.c n) ∧ (A.φ n).φ (𝒟.proj (A.c n) (𝒟.pt x w)) ∈ (𝒟.annulusChart (A.c' n) x).source ∧
          ‖A.neckF n x w - w‖ ≤ C * ε n * ‖w‖ := by
  choose r hr hr1 hest using h.neck_estimate
  obtain ⟨ρ₀, hρ₀, hρ₀1, hle⟩ : ∃ ρ₀ > 0, ρ₀ < 1 ∧ ∀ x, ρ₀ < r x := by
    have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ ∧ ρ < 1 ∧ ∀ x, ρ < r x :=
      (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
        ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds one_pos)).and
          (eventually_all.2 fun x => eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (hr x))))
    obtain ⟨ρ, a, b, c⟩ := h1.exists
    exact ⟨ρ, a, b, c⟩
  refine ⟨ρ₀, hρ₀, hρ₀1, fun ρ hρ hρρ ε hε0 hε hb => ?_⟩
  have hρ1 := hρρ.trans hρ₀1
  have hholx : ∀ x : nodalPts X, HolChart (J 0) (𝒟.chart x) := fun x => by
    rw [hbase]; exact ⟨(𝒟.hol x).smooth, (𝒟.hol x).smooth_symm, (𝒟.hol x).holo⟩
  -- the circles
  have h1 : ∀ x : nodalPts X, ∃ C, 0 ≤ C ∧ ∀ᶠ n in 𝒰, ∀ w : ℂ, ‖w‖ = ρ →
      ‖𝒟.chart x (A.lift n (𝒟.pt x w)) - w‖ ≤ C * ε n := fun x => by
    have a1 : IsCompact (𝒟.pt x '' sphere 0 ρ) := (isCompact_sphere _ _).image_of_continuousOn fun w hw =>
      (contMDiffAt_pt (by rw [mem_sphere_zero_iff_norm.1 hw]; exact hρ1.le)).continuousAt.continuousWithinAt
    obtain ⟨C, hC, h2⟩ := exists_bound_of_compact (l := 𝒰) a1
      (F := fun z => ‖𝒟.chart x (A.lift z.1 z.2) - 𝒟.chart x z.2‖) (Eventually.of_forall hε0) (by
        rintro _ ⟨w, hw, rfl⟩
        have hw' := mem_sphere_zero_iff_norm.1 hw
        have a2 : 𝒟.pt x w ∈ coreSet 𝒟 ρ := pt_mem_coreSet hρ1 hw'.ge (by rw [hw']; exact hρ1)
        exact (hb _ a2).change h (not_nodal_of_mem_coreSet hρ a2) (hholx x).smoothChart
          (pt_mem_source (by rw [hw']; exact hρ1.le)))
    refine ⟨C, hC, h2.mono fun n hn w hw => ?_⟩
    have := hn _ ⟨w, mem_sphere_zero_iff_norm.2 hw, rfl⟩
    simp only [chart_pt (show ‖w‖ ≤ 1 by rw [hw]; exact hρ1.le)] at this
    exact this
  choose C₁ hC₁ hC₁' using h1
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, C₁ x ≤ C := by
    obtain ⟨C, hC⟩ := (finite_range C₁).bddAbove
    exact ⟨C, fun x => hC ⟨x, rfl⟩⟩
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  set δ : ι → ℝ := fun n => max C 0 / ρ * ε n with hδ
  have hδ0 : ∀ n, 0 ≤ δ n := fun n => mul_nonneg (div_nonneg hC0 hρ.le) (hε0 n)
  have hδt : Tendsto δ 𝒰 (𝓝 0) := by have := hε.const_mul (max C 0 / ρ); rwa [mul_zero] at this
  have hcirc : ∀ x : nodalPts X, ∀ᶠ n in 𝒰, ∀ w : ℂ, ‖w‖ = ρ →
      ‖𝒟.chart x (A.lift n (𝒟.pt x w)) - w‖ ≤ δ n * ‖w‖ := fun x => (hC₁' x).mono fun n hn w hw => by
    refine (hn w hw).trans ?_
    rw [hw, hδ]
    have : max C 0 / ρ * ε n * ρ = max C 0 * ε n := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right ((hC x).trans (le_max_left _ _)) (hε0 n)
  refine ⟨6 * (max C 0 / ρ), by positivity, ?_⟩
  have h2 := fun x => hest x ρ hρ (hρρ.trans (hle x)) δ
    ((hδt.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono fun n hn => ⟨hδ0 n, hn⟩) (hcirc x)
      (hcirc (partner x))
  filter_upwards [eventually_all.2 h2] with n hn x w hw hw'
  obtain ⟨a1, a2, a3⟩ := hn x w hw hw'
  exact ⟨a1, a2, a3.trans (le_of_eq (by simp only [hδ]; ring))⟩

/-- The product of the coordinates in the two halves of a neck. -/
lemma neckF_mul {n : ι} {x : nodalPts X} {w : ℂ} (h0 : (A.c n).at' x ≠ 0) (h0' : (A.c' n).at' x ≠ 0) (hw : ‖w‖ < 1)
    (hw' : ‖(A.c n).at' x‖ < ‖w‖)
    (hs : (A.φ n).φ (𝒟.proj (A.c n) (𝒟.pt x ((A.c n).at' x / w))) ∈ (𝒟.annulusChart (A.c' n) x).source) :
    A.neckF n x ((A.c n).at' x / w) * A.neckF n (partner x) w = (A.c' n).at' x := by
  have hw0 : 0 < ‖w‖ := (norm_nonneg _).trans_lt hw'
  have h1 : ‖(A.c n).at' x / w‖ < 1 := by rw [norm_div, div_lt_one hw0]; exact hw'
  have hrel : 𝒟.RelAt (A.c n) x (𝒟.pt x ((A.c n).at' x / w)) (𝒟.pt (partner x) w) :=
    ⟨h0, pt_mem_disk h1.le h1, pt_mem_disk hw.le hw, by
      rw [chart_pt h1.le, chart_pt hw.le, div_mul_cancel₀ _ (norm_pos_iff.1 hw0)]⟩
  rw [neckF, neckF, ← hrel.proj_eq]
  exact annulusChart_mul h0' hs

/-! ## 2. The uniqueness statement -/

/-- **Uniqueness along an ultrafilter.** -/
theorem FamilyData.eventually_eq (h : FamilyData A J v v' 𝒰) {Z : Set X.S}
    (hrep : Represents Z (ksHalf J h.smooth.self_of_nhds))
    (hfix : ∀ z ∈ Z, z ∉ nodalPts X → ∀ᶠ n in 𝒰, (A.φ n).φ (𝒟.proj (A.c n) z) = 𝒟.proj (A.c' n) z) :
    ∀ᶠ n in 𝒰, v n = v' n ∧ A.c n = A.c' n ∧ ∀ p ∈ 𝒟.dom (A.c n), (A.φ n).φ (𝒟.proj (A.c n) p) = 𝒟.proj (A.c' n) p := by
  classical
  obtain ⟨ρ₀, hρ₀, hρ₀1, hneck⟩ := h.near.exists_neck_bound h.base
  set ρ := ρ₀ / 2 with hρd
  have hρ : 0 < ρ := by positivity
  have hρρ : ρ < ρ₀ := by linarith
  have hρ1 : ρ < 1 := hρρ.trans hρ₀1
  have hholx : ∀ x : nodalPts X, HolChart (J 0) (𝒟.chart x) := fun x => by
    rw [h.base]; exact ⟨(𝒟.hol x).smooth, (𝒟.hol x).smooth_symm, (𝒟.hol x).holo⟩
  -- the lifts fix the points of `Z`
  have hfix' : ∀ z ∈ Z, z ∉ nodalPts X → ∀ᶠ n in 𝒰, A.lift n z = z := fun z hz hn => by
    obtain ⟨U, hU, h1⟩ := h.near.eventually_unique hn
    have h2 : Tendsto (fun n : ι => (n, z)) 𝒰 ((𝒰 : Filter ι) ×ˢ 𝓝 z) := tendsto_id.prodMk tendsto_const_nhds
    filter_upwards [h2.eventually h1, h2.eventually (NearId.eventually_dom (𝒟 := 𝒟) h.near.par' hn), hfix z hz hn]
      with n a1 a2 a3
    exact (a1.2 z (mem_of_mem_nhds hU) a2 a3.symm).symm
  -- a finite cover of the core
  have hcov : ∀ p : X.S, ∃ (χ : OpenPartialHomeomorph X.S ℂ) (N : Set X.S), HolChart (J 0) χ ∧ N ⊆ χ.source ∧
      IsCompact N ∧ (p ∉ nodalPts X → N ∈ 𝓝 p ∧ N ⊆ (nodalPts X)ᶜ) := fun p => by
    obtain ⟨χ, hχ, hpχ⟩ := exists_holChart X (J 0) p
    by_cases hp : p ∈ nodalPts X
    · exact ⟨χ, ∅, hχ, empty_subset _, isCompact_empty, fun h => absurd hp h⟩
    · have : LocallyCompactSpace X.S := ChartedSpace.locallyCompactSpace E2 X.S
      obtain ⟨N, hN, h1, h2⟩ := local_compact_nhds (inter_mem (χ.open_source.mem_nhds hpχ)
        ((finite_nodalPts X).isClosed.isOpen_compl.mem_nhds hp))
      exact ⟨χ, N, hχ, fun y hy => (h1 hy).1, h2, fun _ => ⟨hN, fun y hy => (h1 hy).2⟩⟩
  choose χ N hχ hNs hNc hNp using hcov
  obtain ⟨t, ht, hcovt⟩ := (isCompact_coreSet (𝒟 := 𝒟) ρ).elim_nhds_subcover (fun p => interior (N p)) fun p hp =>
    interior_mem_nhds.2 (hNp p (not_nodal_of_mem_coreSet hρ hp)).1
  have hNn : ∀ p ∈ t, N p ⊆ (nodalPts X)ᶜ := fun p hp => (hNp p (not_nodal_of_mem_coreSet hρ (ht p hp))).2
  -- the distance to the identity
  set S : ι → Set ℝ := fun n => {s | ∃ p ∈ t, ∃ y ∈ N p, s = ‖χ p (A.lift n y) - χ p y‖} with hS
  have hS0 : ∀ n, ∀ s ∈ S n, 0 ≤ s := by rintro n _ ⟨p, -, y, -, rfl⟩; exact norm_nonneg _
  have hSsmall : ∀ δ > 0, ∀ᶠ n in 𝒰, ∀ s ∈ S n, s ≤ δ := fun δ hδ => by
    have h1 : ∀ᶠ n in 𝒰, ∀ p ∈ t, ∀ y ∈ N p, ‖χ p (A.lift n y) - χ p y‖ ≤ δ := by
      refine (Finset.eventually_all t).2 fun p hp => eventually_forall_of_compact (hNc p)
        (P := fun z => ‖χ p (A.lift z.1 z.2) - χ p z.2‖ ≤ δ) fun y hy => ?_
      have hc := (χ p).continuousAt (hNs p hy)
      have a1 := ((hc.tendsto.comp (h.near.tendsto_lift (hNn p hp hy))).sub
        (hc.tendsto.comp (tendsto_snd (f := (𝒰 : Filter ι))))).norm
      rw [sub_self, norm_zero] at a1
      exact a1.eventually (ge_mem_nhds hδ)
    filter_upwards [h1] with n hn
    rintro _ ⟨p, hp, y, hy, rfl⟩
    exact hn p hp y hy
  set ε : ι → ℝ := fun n => ‖v' n - v n‖ + sSup (S n) with hεd
  have hsS : ∀ n, 0 ≤ sSup (S n) := fun n => Real.sSup_nonneg (hS0 n)
  have hε0 : ∀ n, 0 ≤ ε n := fun n => add_nonneg (norm_nonneg _) (hsS n)
  have hbdd : ∀ᶠ n in 𝒰, BddAbove (S n) := (hSsmall 1 one_pos).mono fun n hn => ⟨1, hn⟩
  have hε : Tendsto ε 𝒰 (𝓝 0) := by
    have a1 : Tendsto (fun n => ‖v' n - v n‖) 𝒰 (𝓝 0) := by
      have := (h.hv'.sub h.hv).norm
      rwa [sub_self, norm_zero] at this
    have a2 : Tendsto (fun n => sSup (S n)) 𝒰 (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      filter_upwards [hSsmall (δ / 2) (half_pos hδ)] with n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hsS n)]
      exact (Real.sSup_le hn (half_pos hδ).le).trans_lt (half_lt_self hδ)
    have := a1.add a2
    rwa [add_zero] at this
  have hcore : ∀ p ∈ coreSet 𝒟 ρ, A.BoundAt J 𝒰 ε p := fun p hp => by
    obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 (hcovt hp)
    refine ⟨χ q, hχ q, hNs q (interior_subset hpq), 1, ?_⟩
    filter_upwards [tendsto_fst.eventually hbdd, tendsto_snd.eventually (isOpen_interior.mem_nhds hpq)] with z a1 a2
    rw [one_mul]
    exact (le_csSup a1 ⟨q, hq, z.2, interior_subset a2, rfl⟩).trans (le_add_of_nonneg_left (norm_nonneg _))
  obtain ⟨C, hC, hnb⟩ := hneck ρ hρ hρρ ε hε0 hε hcore
  -- the case of positive distances
  have hzero : ∀ᶠ n in 𝒰, ε n = 0 := by
    by_contra hne
    have hpos : ∀ᶠ n in 𝒰, 0 < ε n := (Ultrafilter.eventually_not.2 hne).mono fun n hn =>
      lt_of_le_of_ne (hε0 n) (Ne.symm hn)
    have : ProperSpace E := FiniteDimensional.proper_real E
    obtain ⟨e, -, he⟩ := exists_tendsto_of_mem_compact (𝒰 := 𝒰) (isCompact_closedBall (0 : E) 1)
      (t := fun n => (ε n)⁻¹ • (v' n - v n)) (by
        filter_upwards [hpos] with n hn
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hn.le, inv_mul_le_iff₀ hn, mul_one]
        exact le_add_of_nonneg_right (hsS n))
    -- the bounds in the discs
    have hdisc : ∀ x : nodalPts X, ∀ y ∈ 𝒟.disk x ρ, y ≠ x.1 → ∀ᶠ z : ι × X.S in (𝒰 : Filter ι) ×ˢ 𝓝 y,
        ‖𝒟.chart x (A.lift z.1 z.2) - 𝒟.chart x z.2‖ ≤ C * ε z.1 * ‖𝒟.chart x z.2‖ := by
      intro x y hy hyx
      have hyn : y ∉ nodalPts X := fun hn => hyx (congrArg Subtype.val
        (eq_of_nodal_mem (𝒟 := 𝒟) (y := ⟨y, hn⟩) (x := x) (disk_subset_cdisk _ _ (disk_mono hρ1.le hy))))
      have hy0 : 0 < ‖𝒟.chart x y‖ := norm_pos_iff.2 fun h0 => hyx
        (𝒟.chart_injOn x hy.1 (𝒟.mem x) (h0.trans (𝒟.zero x).symm))
      have a1 : Tendsto (fun z : ι × X.S => ‖(A.c z.1).at' x‖ / ρ) ((𝒰 : Filter ι) ×ˢ 𝓝 y) (𝓝 0) := by
        have := ((PlumbingPar.continuous_at' x).tendsto (0 : PlumbingPar X)).comp (h.near.par.comp
          (tendsto_fst (g := 𝓝 y)))
        simpa using this.norm.div_const ρ
      have a2 : Tendsto (fun z : ι × X.S => ‖𝒟.chart x z.2‖) ((𝒰 : Filter ι) ×ˢ 𝓝 y) (𝓝 ‖𝒟.chart x y‖) :=
        (((𝒟.chart x).continuousAt hy.1).tendsto.comp tendsto_snd).norm
      filter_upwards [tendsto_fst.eventually hnb, a1.eventually_lt a2 hy0, tendsto_snd.eventually
        ((isOpen_disk x ρ).mem_nhds hy), (h.near.tendsto_lift hyn).eventually
          ((isOpen_disk x 1).mem_nhds (disk_mono hρ1.le hy))] with z b1 b2 b3 b4
      have b5 := (b1 x (𝒟.chart x z.2) b3.2.le fun _ => b2.le).2.2
      rwa [neckF, pt_chart b3.1, ← proj_lift, annulusChart_proj lift_mem b4] at b5
    have hb : ∀ p, p ∉ nodalPts X → A.BoundAt J 𝒰 ε p := fun p hp => by
      by_cases hpc : p ∈ coreSet 𝒟 ρ
      · exact hcore p hpc
      · rw [mem_coreSet] at hpc
        push Not at hpc
        obtain ⟨x, hx⟩ := hpc
        refine ⟨𝒟.chart x, hholx x, hx.1, C, ?_⟩
        filter_upwards [hdisc x p hx fun hpx => hp (hpx ▸ x.2),
          tendsto_snd.eventually ((isOpen_disk x ρ).mem_nhds hx)] with z a1 a2
        exact a1.trans (mul_le_of_le_one_right (mul_nonneg hC (hε0 _)) (a2.2.le.trans hρ1.le))
    obtain ⟨he0, hV⟩ := h.velocity_eq_zero hε hpos he hrep hb (fun x => ⟨ρ, hρ, hρ1, C, hdisc x⟩) hfix'
    -- the contradiction
    have c1 : ∀ᶠ n in 𝒰, ∀ p ∈ t, ∀ y ∈ N p, ‖(ε n)⁻¹ • (χ p (A.lift n y) - χ p y)‖ ≤ 1 / 4 := by
      refine (Finset.eventually_all t).2 fun p hp => eventually_forall_of_compact (hNc p)
        (P := fun z => ‖(ε z.1)⁻¹ • (χ p (A.lift z.1 z.2) - χ p z.2)‖ ≤ 1 / 4) fun y hy => ?_
      have := (hV y (hNn p hp hy) (χ p) (hχ p).smoothChart (hNs p hy)).norm
      rw [norm_zero] at this
      exact this.eventually (ge_mem_nhds (by norm_num))
    have c2 : ∀ᶠ n in 𝒰, ‖(ε n)⁻¹ • (v' n - v n)‖ ≤ 1 / 4 := by
      have := he.norm
      rw [he0, norm_zero] at this
      exact this.eventually (ge_mem_nhds (by norm_num))
    obtain ⟨n, d1, d2, d3⟩ := (c1.and (c2.and hpos)).exists
    have d4 : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {a : W}, ‖(ε n)⁻¹ • a‖ ≤ 1 / 4 →
        ‖a‖ ≤ 1 / 4 * ε n := fun {W} _ _ {a} ha => by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg d3.le, inv_mul_le_iff₀ d3] at ha; linarith
    have d5 : sSup (S n) ≤ 1 / 4 * ε n := Real.sSup_le (by
      rintro _ ⟨p, hp, y, hy, rfl⟩; exact d4 (d1 p hp y hy)) (by positivity)
    have d6 := d4 d2
    have d7 : ε n = ‖v' n - v n‖ + sSup (S n) := rfl
    linarith
  -- the case of distance zero
  have hsrc : ∀ᶠ n in 𝒰, ∀ p ∈ t, ∀ y ∈ N p, A.lift n y ∈ (χ p).source :=
    (Finset.eventually_all t).2 fun p hp => eventually_forall_of_compact (hNc p)
      (P := fun z => A.lift z.1 z.2 ∈ (χ p).source) fun y hy =>
        (h.near.tendsto_lift (hNn p hp hy)).eventually ((χ p).open_source.mem_nhds (hNs p hy))
  have hsmall : ∀ᶠ n in 𝒰, ∀ x, ‖(A.c n).at' x‖ < ρ * ρ := eventually_all.2 fun x => by
    have a1 : Tendsto (fun n => ‖(A.c n).at' x‖) 𝒰 (𝓝 0) := by
      have := ((PlumbingPar.continuous_at' x).tendsto (0 : PlumbingPar X)).comp h.near.par
      simpa using this.norm
    exact a1.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hzero, hbdd, hsrc, hnb, hsmall, eventually_all.2 h.near.eventually_zero_iff]
    with n h0 h1 h2 h3 h4 h5
  have e1 : ‖v' n - v n‖ = 0 := le_antisymm ((le_add_of_nonneg_right (hsS n)).trans h0.le) (norm_nonneg _)
  have e2 : ∀ y ∈ coreSet 𝒟 ρ, A.lift n y = y := fun y hy => by
    obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 (hcovt hy)
    have hyN := interior_subset hyq
    have a1 : ‖χ q (A.lift n y) - χ q y‖ ≤ 0 := (le_csSup h1 ⟨q, hq, y, hyN, rfl⟩).trans
      ((le_add_of_nonneg_left (norm_nonneg _)).trans h0.le)
    exact (χ q).injOn (h2 q hq y hyN) (hNs q hyN) (sub_eq_zero.1 (norm_le_zero_iff.1 a1))
  have e3 : ∀ (x : nodalPts X) (w : ℂ), ‖w‖ ≤ ρ → ((A.c n).at' x ≠ 0 → ‖(A.c n).at' x‖ / ρ ≤ ‖w‖) →
      (A.φ n).φ (𝒟.proj (A.c n) (𝒟.pt x w)) ∈ (𝒟.annulusChart (A.c' n) x).source ∧ A.neckF n x w = w :=
    fun x w hw hw' => by
      obtain ⟨-, a1, a2⟩ := h3 x w hw hw'
      rw [h0, mul_zero, zero_mul] at a2
      exact ⟨a1, sub_eq_zero.1 (norm_le_zero_iff.1 a2)⟩
  have e4 : A.c n = A.c' n := PlumbingPar.ext' fun x => by
    by_cases hx : (A.c n).at' x = 0
    · rw [hx, (h5 x).1 hx]
    · have hw : ‖((ρ : ℝ) : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_of_nonneg hρ.le]
      have hcw : ‖(A.c n).at' x / ((ρ : ℝ) : ℂ)‖ = ‖(A.c n).at' x‖ / ρ := by rw [norm_div, hw]
      have hcρ : ‖(A.c n).at' x‖ / ρ ≤ ρ := (div_le_iff₀ hρ).2 (h4 x).le
      obtain ⟨a1, a2⟩ := e3 x ((A.c n).at' x / ((ρ : ℝ) : ℂ)) (hcw.le.trans hcρ) fun _ => hcw.ge
      have a3 := (e3 (partner x) ((ρ : ℝ) : ℂ) hw.le fun _ => by
        rw [(A.c n).at_partner, hw]; exact hcρ).2
      have a4 := neckF_mul hx (fun h => hx ((h5 x).2 h)) (by rw [hw]; exact hρ1)
        (by rw [hw]; exact (h4 x).trans (mul_lt_of_lt_one_right hρ hρ1)) a1
      rw [a2, a3, div_mul_cancel₀ _ (norm_pos_iff.1 (by rw [hw]; exact hρ))] at a4
      exact a4
  refine ⟨(sub_eq_zero.1 (norm_eq_zero.1 e1)).symm, e4, fun p hp => ?_⟩
  have e5 : ∀ y ∈ coreSet 𝒟 ρ, (A.φ n).φ (𝒟.proj (A.c n) y) = 𝒟.proj (A.c' n) y := fun y hy => by
    rw [← proj_lift, e2 y hy]
  by_cases hpc : p ∈ coreSet 𝒟 ρ
  · exact e5 p hpc
  rw [mem_coreSet] at hpc
  push Not at hpc
  obtain ⟨x, hx⟩ := hpc
  have hx1 : p ∈ 𝒟.disk x 1 := disk_mono hρ1.le hx
  by_cases hin : (A.c n).at' x ≠ 0 → ‖(A.c n).at' x‖ / ρ ≤ ‖𝒟.chart x p‖
  · obtain ⟨a1, a2⟩ := e3 x _ hx.2.le hin
    rw [neckF] at a2
    rw [pt_chart hx.1] at a1 a2
    have hp' : p ∈ 𝒟.dom (A.c' n) := e4 ▸ hp
    refine (𝒟.annulusChart (A.c' n) x).injOn a1 (mem_annulusChart_iff.2 ⟨p, hp', hx1, rfl⟩) ?_
    rw [a2, annulusChart_proj hp' hx1]
  · push Not at hin
    obtain ⟨hx0, hlt⟩ := hin
    have hrel := relAt_trans hx0 hx1 ((mem_dom_iff (disk_subset_cdisk _ _ hx1)).1 hp hx0)
    set q := 𝒟.trans (A.c n) x p
    have hq : q ∈ coreSet 𝒟 ρ := mem_coreSet.2 fun y hy => by
      obtain rfl : y = partner x := eq_of_mem (disk_subset_cdisk _ _ (disk_mono hρ1.le hy))
        (disk_subset_cdisk _ _ hrel.2.2.1)
      have b1 : ‖𝒟.chart x p‖ * ‖𝒟.chart (partner x) q‖ = ‖(A.c n).at' x‖ := by rw [← norm_mul, hrel.2.2.2]
      rw [lt_div_iff₀ hρ, ← b1] at hlt
      have b2 := hy.2
      have b3 : 0 < ‖𝒟.chart x p‖ := norm_pos_iff.2 hrel.chart_ne_zero
      exact absurd (lt_of_mul_lt_mul_left hlt b3.le) (not_lt.2 b2.le)
    have hrel' : 𝒟.RelAt (A.c' n) x p q := e4 ▸ hrel
    rw [hrel.proj_eq, e5 q hq, hrel'.proj_eq]

end IsoSeq

/-- **Uniqueness** (part of Theorem 2.13).  Let `J(v)` be a smooth family of complex structures on `S`, `J(0) = j`, which agree
with `j` on the discs and represent `H¹(S, j, Z)`, and `φ_n : (S_{c_n}, J(v_n)) → (S_{c'_n}, J(v'_n))` isomorphisms with
`v_n, v'_n, c_n, c'_n → 0`, which fix the points of `Z` and converge to the identity locally uniformly away from the nodal points.
Then `v_n = v'_n`, `c_n = c'_n` and `φ_n = id` for large `n`. -/
theorem uniqueness_near_identity {Z : Set X.S} (J : E → AlmostComplexStructure E2 X.S) (hbase : J 0 = X.j)
    (hJ : ∀ᶠ v in 𝓝 (0 : E), SmoothJ J v) (hrep : Represents Z (ksHalf J hJ.self_of_nhds)) (l : Filter ι)
    (v v' : ι → E) (c c' : ι → PlumbingPar X) (h : ∀ n, 𝒟.AgreesOn (J (v n))) (h' : ∀ n, 𝒟.AgreesOn (J (v' n)))
    (φ : ∀ n, (𝒟.glueC (c n) (J (v n)) (h n)).Iso (𝒟.glueC (c' n) (J (v' n)) (h' n)))
    (hv : Tendsto v l (𝓝 0)) (hv' : Tendsto v' l (𝓝 0)) (hc : Tendsto c l (𝓝 0)) (hc' : Tendsto c' l (𝓝 0))
    (hfix : ∀ z ∈ Z, z ∉ nodalPts X → ∀ᶠ n in l, (φ n).φ (𝒟.proj (c n) z) = 𝒟.proj (c' n) z)
    (hnear : ∀ p, p ∉ nodalPts X → ∀ U ∈ 𝓝 p, ∀ᶠ z : ι × X.S in l ×ˢ 𝓝 p,
      ∃ q ∈ U, q ∈ 𝒟.dom (c' z.1) ∧ (φ z.1).φ (𝒟.proj (c z.1) z.2) = 𝒟.proj (c' z.1) q) :
    ∀ᶠ n in l, v n = v' n ∧ c n = c' n ∧ ∀ p ∈ 𝒟.dom (c n), (φ n).φ (𝒟.proj (c n) p) = 𝒟.proj (c' n) p := by
  refine Filter.mem_iff_ultrafilter.2 fun 𝒰 hU => ?_
  let A : IsoSeq 𝒟 ι := ⟨c, c', fun n => J (v n), fun n => J (v' n), h, h', φ⟩
  have hA : A.FamilyData J v v' 𝒰 := ⟨⟨hc.mono_left hU, hc'.mono_left hU, fun p hp U hUp =>
    (hnear p hp U hUp).filter_mono (Filter.prod_mono hU le_rfl)⟩, fun _ => rfl, fun _ => rfl, hv.mono_left hU,
      hv'.mono_left hU, hbase, hJ⟩
  exact hA.eventually_eq hrep fun z hz hn => (hfix z hz hn).filter_mono hU

end GWMemoir.General
