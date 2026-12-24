import GWMemoir.General.GoodDiscsExist
import GWMemoir.General.DeformationStable

/-!
# Good data, III: discs with room

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1, Lemma 3.7 and Theorem 3.8.

In the proof of Theorem 3.8 the discs, the charts and the slices are chosen for a stable map
`α = (S, j, M, D, u)` and are then used for a smooth map `u'` near `u`.  For this the domains of the
coordinates should be mapped by `u` into smaller balls than Definition 3.6 asks.

* `GoodDiscs.HasRoom`: `u` maps the domains of `z_x` and `κ_z` into the balls of radius `1/4`.
* **`exists_goodDiscs_with_room`**: Lemma 3.7 with this addition, for every stabilization.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {om : SymplecticForm E Q} {δ₀ : ℝ}

lemma chartBall_subset (ψ : OpenPartialHomeomorph Q E) {r r' : ℝ} (h : r ≤ r') :
    chartBall ψ r ⊆ chartBall ψ r' := fun _ hq => ⟨hq.1, ball_subset_ball h hq.2⟩

/-- The domains of the coordinates `z_x`, `x ∈ |D|`, and `κ_z`, `z ∈ Σ`, are mapped by `u` into the
balls of radius `1/4` in the charts at `u(x)` and `u(z)`. -/
structure GoodDiscs.HasRoom {α : StableMap om m 3 δ₀} (G : GoodDiscs α) : Prop where
  nodal : ∀ x : nodalPts α.dom, MapsTo α.u (G.family.𝒟.chart x).source
    (chartBall (G.T.chart (α.u x.1)) (1 / 4))
  stab : ∀ z ∈ G.stabSet, MapsTo α.u (G.κ z).source (chartBall (G.T.chart (α.u z)) (1 / 4))

/-- **Lemma 3.7 for the clauses (1)–(4), (6), (7) of Definition 3.6**, with a given stabilization and
with room: the domains of the coordinates `z_x` and `κ_z` are mapped into `R_{1/4}(u(x))`,
`R_{1/4}(u(z))`. -/
theorem exists_goodDiscs_with_room [CompactSpace Q] [T2Space Q]
    (h213 : Theorem_2_13 Unit .exponential) (α : StableMap om m 3 δ₀) {A : Set α.dom.S}
    (hA : IsStabilization α A) : ∃ G : GoodDiscs α, G.stabSet = A ∧ G.HasRoom := by
  classical
  have hP := hA.toIsPartialStabilization
  have hadm := admissible_stabSurface hP
  have hst := isStable_stabSurface hA
  have hfinG : Finite (stabSurface α A).Aut := hst
  obtain ⟨𝔡₀, -⟩ := prop_2_7 Unit _ hadm hst
  obtain ⟨𝔡, hor⟩ := 𝔡₀.exists_restrict_oriented hst
  -- the charts of `Q`, the slices and the exponential map
  set W : Finset Q := (finite_sliceValues hP).toFinset
  have hW : ∀ w, w ∈ W ↔ w ∈ sliceValues α A := fun w => Finite.mem_toFinset _
  obtain ⟨ψ, hψ, hψc, hψt, -, hψd⟩ := exists_disjoint_charts (E := E) W (fun _ => univ)
    fun _ _ => univ_mem
  obtain ⟨T, hT⟩ := exists_targetCharts_of_charts le_rfl hP ψ
    (fun w hw => ⟨isSmoothChart_of_mem_maximalAtlas (hψ w ((hW w).2 hw)),
      (hψc w ((hW w).2 hw)).1, (hψc w ((hW w).2 hw)).2, hψt w ((hW w).2 hw)⟩)
    fun w hw w' hw' hne => hψd w ((hW w).2 hw) w' ((hW w').2 hw') hne
  obtain ⟨D, g, ε, hD, hflat, -, -, hex⟩ := exists_goodExpData_of_charts W ψ hψ hψc hψt hψd
  have hball : ∀ w ∈ sliceValues α A, chartBall (ψ w) (1 / 4) ∈ 𝓝 w := fun w hw =>
    (isOpen_chartBall' _ _).mem_nhds ⟨(hψc w ((hW w).2 hw)).1, by
      rw [mem_preimage, (hψc w ((hW w).2 hw)).2]; exact mem_ball_self (by norm_num)⟩
  -- disjoint neighbourhoods of the special points
  have hZ : ((range α.dom.marked ∪ A) ∪ nodalPts α.dom).Finite :=
    hP.finite_marks.union (finite_nodalPts _)
  obtain ⟨O, hO, hOd⟩ := hZ.t2_separation
  -- the small disk structure
  obtain ⟨F, hF, hun, hor', hsrc⟩ : ∃ F : LocalFamily (stabSurface α A), True ∧
      IsUniformizing .exponential F ∧
      (∀ v ∈ F.𝔡.V, PreservesOrientation α.dom (F.𝔡.j v)) ∧
      ∀ x : nodalPts α.dom, (F.𝒟.chart x).source ⊆
        O x.1 ∩ α.u ⁻¹' chartBall (ψ (α.u x.1)) (1 / 4) := by
    obtain ⟨U, hU, hZU, hj⟩ := 𝔡.constant
    have hO' : IsOpen (U ∩ (stabSurface α A).marksᶜ) := hU.inter hadm.finite.isClosed.isOpen_compl
    have hm : ∀ x : nodalPts (stabSurface α A).X, (U ∩ (stabSurface α A).marksᶜ) ∩
        (O x.1 ∩ α.u ⁻¹' chartBall (ψ (α.u x.1)) (1 / 4)) ∈ 𝓝 x.1 := fun x =>
      inter_mem (hO'.mem_nhds ⟨hZU (Or.inr x.2), fun h => disjoint_left.1 hadm.off_nodes h x.2⟩)
        (inter_mem ((hO x.1).2.mem_nhds (hO x.1).1) (α.continuous.continuousAt.preimage_mem_nhds
          (hball _ (mem_image_of_mem _ (Or.inl x.2)))))
    obtain ⟨𝒟, h1, h2⟩ := exists_smallDiskStructure_invariant (stabSurface α A).X
      (stabSurface α A).Aut (@toFinite _ _ hst) (stabSurface α A).Aut.one_mem
      (fun g hg h hh => (stabSurface α A).Aut.mul_mem hh hg)
      (fun g hg => (stabSurface α A).Aut.inv_mem hg) hm
    have h3 : 𝒟.union ⊆ U ∩ (stabSurface α A).marksᶜ :=
      SmallDiskStructure.union_subset fun x => (h1 x).trans inter_subset_left
    obtain ⟨F, hF, hun⟩ := h213 _ hadm hst ⟨𝔡, 𝒟, fun g => h2 g.1 g.2,
      disjoint_left.2 fun p hp => (h3 hp).2,
      fun v hv x p hp => hj v hv p (h3 (SmallDiskStructure.mem_union.2 ⟨x, hp⟩)).1⟩
    refine ⟨F, trivial, hun, ?_, ?_⟩
    · rw [hF]; exact hor
    · rw [hF]; exact fun x => (h1 x).trans inter_subset_right
  -- the coordinates about the marked points
  let P : Set (α.dom.unmarked).S := range α.dom.marked ∪ A
  have hfinP : Finite (PermIso P) := Finite.of_injective
    (fun g => (⟨g.1, fun _ => g.2⟩ : (stabSurface α A).Aut)) fun g h hgh =>
      Subtype.ext (congrArg (fun a : (stabSurface α A).Aut => a.1) hgh)
  have hsp : IsClosed α.dom.special :=
    ((finite_range α.dom.marked).union (finite_nodalPts α.dom)).isClosed
  obtain ⟨κ₀, hκ, hκG⟩ := exists_invariant_charts_two (X := α.dom.unmarked) (P := P)
    hP.finite_marks univ finite_univ (mem_univ _) (fun _ _ _ _ => mem_univ _)
    (fun _ _ => mem_univ _)
    (N := fun z => {y | y ∈ O z.1 ∧ (z.1 ∈ A → y ∈ α.dom.specialᶜ ∩ α.u ⁻¹' chartBall (ψ (α.u z.1)) (1 / 4))})
    fun z => by
      by_cases hz : z.1 ∈ A
      · have h1 : α.dom.specialᶜ ∩ α.u ⁻¹' chartBall (ψ (α.u z.1)) (1 / 4) ∈ 𝓝 z.1 :=
          inter_mem (hsp.isOpen_compl.mem_nhds fun h => disjoint_left.1 hP.disjoint_special hz h)
            (α.continuous.continuousAt.preimage_mem_nhds (hball _
              (mem_image_of_mem _ (Or.inr hz))))
        filter_upwards [(hO z.1).2.mem_nhds (hO z.1).1, h1] with y h2 h3 using ⟨h2, fun _ => h3⟩
      · filter_upwards [(hO z.1).2.mem_nhds (hO z.1).1] with y h2 using ⟨h2, fun h => absurd h hz⟩
  let κ : α.dom.S → OpenPartialHomeomorph α.dom.S ℂ := fun z =>
    if h : z ∈ range α.dom.marked ∪ A then κ₀ ⟨z, h⟩ else (p1so_exists_holChart α.dom z).choose
  have hκe : ∀ z (h : z ∈ range α.dom.marked ∪ A), κ z = κ₀ ⟨z, h⟩ := fun z h => dif_pos h
  have hκ' : ∀ z ∈ A, P1soHolChart α.dom (κ z) ∧ z ∈ (κ z).source ∧ κ z z = 0 ∧
      closedBall 0 2 ⊆ (κ z).target ∧ (κ z).source ⊆ O z ∩ (α.dom.specialᶜ ∩
        α.u ⁻¹' chartBall (ψ (α.u z)) (1 / 4)) := fun z hz => by
    have h := hκ ⟨z, Or.inr hz⟩
    rw [hκe z (Or.inr hz)]
    exact ⟨P1soHolChart_of_unmarked h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun y hy =>
      ⟨(h.2.2.2.2 hy).1, (h.2.2.2.2 hy).2 hz⟩⟩
  obtain ⟨r₀, hr₀, h1, h2, h3, h4⟩ := exists_transversal_discs le_rfl hP T κ
    (fun z hz => ⟨isSmoothChart_of_isHol (hκ' z hz).1, (hκ' z hz).2.1, (hκ' z hz).2.2.1⟩)
    (fun _ => univ) fun _ _ => univ_mem
  set r := min r₀ 1
  have hr : 0 < r := lt_min hr₀ one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  have hrt : ∀ z ∈ A, closedBall 0 r ⊆ (κ z).target := fun z hz =>
    (closedBall_subset_closedBall (hr1.trans one_le_two)).trans (hκ' z hz).2.2.2.1
  subst hT
  refine ⟨{
    stabSet := A
    stab := hA
    family := F
    uniformizing := hun
    orient := hor'
    T := T
    g := g
    flat := fun w hw p hp hp4 => hflat w ((hW w).2 hw) p hp (hp4.trans (by norm_num))
    L := D.L
    ex_eq := fun w hw x hx hx4 => (hex w ((hW w).2 hw) x hx (hx4.trans (by norm_num))).1
    affine := fun w hw => by have := D.affine w ((hW w).2 hw); rwa [hD] at this
    κ := κ
    κ_hol := fun z hz => (hκ' z hz).1
    κ_mem := fun z hz => (hκ' z hz).2.1
    κ_zero := fun z hz => (hκ' z hz).2.2.1
    κ_target := fun z hz => (hκ' z hz).2.2.2.1
    κ_special := fun z hz => disjoint_left.2 fun y hy => ((hκ' z hz).2.2.2.2 hy).2.1
    κ_image := fun z hz y hy => ((hκ' z hz).2.2.2.2 hy).2.2.1
    r := r
    r' := r / 2
    r'_pos := half_pos hr
    r'_lt := half_lt_self hr
    r_le := hr1
    disc_disjoint := fun z hz z' hz' hne => (h2 hz hz' hne).mono
      (chartDisc_mono _ (min_le_left _ _)) (chartDisc_mono _ (min_le_left _ _))
    disc_off := fun z hz => ?_
    disc_invariant := fun h z hz hgz p hp => ?_
    nodal_image := fun x y hy => chartBall_subset _ (by norm_num) (hsrc x hy).2
    disc_image := fun z hz y hy => (h1 z hz).2.2.2 (chartDisc_mono _ (min_le_left _ _) hy)
    nodal_sep := fun x y hy => ?_
    slice := fun z hz => h3 z hz r hr (min_le_left _ _)
    slice_near := h4 (fun _ => r) (fun _ => r / 2) fun _ _ =>
      ⟨half_pos hr, half_lt_self hr, min_le_left _ _⟩ }, rfl, fun x y hy => (hsrc x hy).2,
    fun z hz y hy => ((hκ' z hz).2.2.2.2 hy).2.2⟩
  · refine disjoint_left.2 fun y hy hyD => ?_
    obtain ⟨x, hx⟩ := SmallDiskStructure.mem_union.1 hyD
    have hzx : z ≠ x.1 := fun e =>
      disjoint_left.1 hP.disjoint_nodalPts (Or.inr hz) (e ▸ x.2)
    exact disjoint_left.1 (hOd (Or.inl (Or.inr hz)) (Or.inr x.2) hzx)
      ((hκ' z hz).2.2.2.2 (chartDisc_subset_source (hrt z hz) hy)).1 (hsrc x hx.1).1
  · have h4 := hκG ⟨h.1, h.2 ()⟩ (mem_univ _) ⟨z, Or.inr hz⟩ p (by
      rw [← hκe z (Or.inr hz)]
      exact chartDisc_mono _ (hr1.trans one_le_two) hp)
    rw [hκe z (Or.inr hz), hκe _ (Or.inr hgz)]
    exact h4
  · by_contra hne
    exact disjoint_left.1 (hOd (Or.inr y.2) (Or.inr x.2) fun h => hne (Subtype.ext h))
      (hO y.1).1 (hsrc x hy).1

end GWMemoir.General
