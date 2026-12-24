import GWMemoir.General.BubbleTreeState
import GWMemoir.General.CompactnessNeckMaps
import GWMemoir.General.GoodDiscs

/-!
# The added points of a convergent sequence

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1: the points of `Σ` are the intersections of the
map with the submanifolds `M_{u(z)}`.

* `SmoothConvAt.eventually_mdifferentiableAt`: the maps of a convergent sequence are differentiable near the point.
* **`GoodDiscs.exists_slicePoints`**: maps `w_n` which converge to `u` in `C^∞` off the nodal points meet `M_{u(z)}` in points
  `σ_n(z) → z`.
* **`exists_move_finset`**: diffeomorphisms `f_n → id`, supported near a finite set, which move its points `z` to given points
  `σ_n(z) → z`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

/-- What holds near `(l, x)` holds near the neighbouring points. -/
lemma eventually_eventually_nhds_of_prod {ι X : Type*} [TopologicalSpace X] {l : Filter ι} {x : X} {P : ι → X → Prop}
    (h : ∀ᶠ p in l ×ˢ 𝓝 x, P p.1 p.2) : ∀ᶠ p in l ×ˢ 𝓝 x, ∀ᶠ y in 𝓝 p.2, P p.1 y := by
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 h
  obtain ⟨B', hB', hB'o, hxB'⟩ := mem_nhds_iff.1 hB
  refine mem_of_superset (prod_mem_prod hA (hB'o.mem_nhds hxB')) fun p hp => ?_
  filter_upwards [hB'o.mem_nhds hp.2] with y hy using hAB (mk_mem_prod hp.1 (hB' hy))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- **The maps of a sequence which converges in `C^∞` at `x` are smooth near `x`.** -/
lemma SmoothConvAt.eventually_contMDiffAt {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M]
    {ι : Type*} {l : Filter ι} {f : ι → M → Q} {g : M → Q} {x : M} (h : SmoothConvAt E2 E l f g x) :
    ∀ᶠ p in l ×ˢ 𝓝 x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (f p.1) p.2 := by
  set κ := chartAt E2 x
  set ψ := chartAt E (g x)
  have h1 : Tendsto (fun p : ι × M => (p.1, κ p.2)) (l ×ˢ 𝓝 x) (l ×ˢ 𝓝 (κ x)) :=
    tendsto_id.prodMap (κ.continuousAt (mem_chart_source E2 x))
  have h2 := eventually_eventually_nhds_of_prod (P := fun n y => f n y ∈ ψ.source)
    (h.tendsto.eventually (chart_source_mem_nhds E (g x)))
  have h3 : ∀ᶠ p in l ×ˢ 𝓝 x, p.2 ∈ κ.source :=
    tendsto_snd.eventually (chart_source_mem_nhds E2 x)
  filter_upwards [h1.eventually h.jet.smooth, h2, h3] with p a1 a2 a3
  have a4 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (fun y => ψ.symm (ψ (f p.1 (κ.symm (κ y))))) p.2 := by
    have b1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ.symm (ψ (f p.1 (κ.symm (κ p.2)))) := by
      rw [κ.left_inv a3]
      exact contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (ψ.map_source a2.self_of_nhds)
    have b2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ κ p.2 :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) a3
    exact b1.comp p.2 ((contMDiffAt_iff_contDiffAt.2 a1).comp p.2 b2)
  refine a4.congr_of_eventuallyEq ?_
  filter_upwards [a2, κ.open_source.mem_nhds a3] with y b1 b2
  rw [κ.left_inv b2, ψ.left_inv b1]

variable {m : ℕ} {om : SymplecticForm E Q} {δ₀ : ℝ} {α : StableMap om m 3 δ₀}

/-- **The intersections with the submanifolds `M_{u(z)}`.**  Maps which converge to `u` in `C^∞` off the nodal points meet
`M_{u(z)}`, `z ∈ Σ`, in points which converge to `z`. -/
theorem GoodDiscs.exists_slicePoints [T2Space Q] (G : GoodDiscs α) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ α.u) {w : ℕ → α.dom.S → Q}
    (hw : ∀ p, p ∉ nodalPts α.dom → SmoothConvAt E2 E atTop w α.u p) {z : α.dom.S} (hz : z ∈ G.stabSet) :
    ∃ σ : ℕ → α.dom.S, Tendsto σ atTop (𝓝 z) ∧ ∀ᶠ n in atTop, w n (σ n) ∈ G.T.slice (α.u z) := by
  classical
  set κ := G.κ z with hκ
  set ψ := G.T.chart (α.u z) with hψ
  have hψs := G.T.smooth _ (TargetCharts.value_mem hz)
  have hψm : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q := ψ.mem_maximalAtlas_of_contMDiffOn hψs.smooth hψs.smooth_symm
  have hK : closedBall (0 : ℂ) G.r ⊆ κ.target :=
    (closedBall_subset_closedBall (G.r_le.trans (by norm_num))).trans (G.κ_target z hz)
  have hn : ∀ p ∈ κ.source, p ∉ nodalPts α.dom := fun p hp h =>
    disjoint_left.1 (G.κ_special z hz) hp (Or.inr h)
  have hconv : ∀ p ∈ κ.source, SmoothConvAt E2 E atTop w α.u p := fun p hp => hw p (hn p hp)
  -- the maps read in the charts converge with all derivatives
  have hjet : ∀ y ∈ closedBall (0 : ℂ) G.r, PointJetConv ⊤ atTop (fun n y => ψ (w n (κ.symm y)))
      (fun y => ψ (α.u (κ.symm y))) y := fun y hy => by
    have h1 := smoothConvAt_symm_chart (G.κ_hol z hz) (hK hy) (hconv _ (κ.map_target (hK hy)))
    have h2 : SmoothConvAt E E (atTop : Filter ℕ) (fun _ => ψ) ψ (α.u (κ.symm y)) := smoothConvAt_const (by
      filter_upwards [ψ.open_source.mem_nhds (G.κ_image z hz (κ.map_target (hK hy)))] with q hq using
        contMDiffAt_of_mem_maximalAtlas hψm hq)
    exact smoothConvAt_iff_pointJetConv.1
      (SmoothConvAt.comp (f₂ := fun _ => ψ) (g₂ := ψ) (g := fun y => α.u (κ.symm y)) h2 h1)
  have hclose : ∀ ε > 0, ∀ᶠ n in atTop, IsCloseOn G.T κ z (w n) G.r ε := fun ε hε => by
    refine eventually_forall_compact (isCompact_closedBall (0 : ℂ) G.r) fun y hy => ?_
    have hp := κ.map_target (hK hy)
    have h0 : Tendsto (fun p : ℕ × ℂ => (p.1, κ.symm p.2)) (atTop ×ˢ 𝓝 y) (atTop ×ˢ 𝓝 (κ.symm y)) :=
      tendsto_id.prodMap (κ.continuousAt_symm (hK hy))
    have h1 := h0.eventually (hconv _ hp).eventually_contMDiffAt
    have h2 := h0.eventually ((hconv _ hp).tendsto.eventually (ψ.open_source.mem_nhds (G.κ_image z hz hp)))
    have hd := (hjet y hy)
    have hlim : ContDiffAt ℝ ∞ (fun y => ψ (α.u (κ.symm y))) y := hd.smooth_lim.self_of_nhds
    have h3 : Tendsto (fun p : ℕ × ℂ => ‖ψ (w p.1 (κ.symm p.2)) - ψ (α.u (κ.symm p.2))‖) (atTop ×ˢ 𝓝 y) (𝓝 0) := by
      have := (hd.tendsto_zero.sub (hlim.continuousAt.tendsto.comp tendsto_snd)).norm
      rwa [sub_self, norm_zero] at this
    have h4 : Tendsto (fun p : ℕ × ℂ => ‖fderiv ℝ (fun y => ψ (w p.1 (κ.symm y))) p.2 -
        fderiv ℝ (fun y => ψ (α.u (κ.symm y))) p.2‖) (atTop ×ˢ 𝓝 y) (𝓝 0) := by
      have h5 : ContinuousAt (fderiv ℝ (fun y => ψ (α.u (κ.symm y)))) y :=
        (hlim.fderiv_right (m := 0) (by simp)).continuousAt
      have h6 : PointJetConv 0 atTop (fun n => fderiv ℝ (fun y => ψ (w n (κ.symm y))))
          (fderiv ℝ (fun y => ψ (α.u (κ.symm y)))) y := PointJetConv.fderiv (n := 0) (hd.mono le_top)
      have := (h6.tendsto_zero.sub (h5.tendsto.comp tendsto_snd)).norm
      rwa [sub_self, norm_zero] at this
    filter_upwards [h1, h2, h3.eventually (gt_mem_nhds hε), h4.eventually (gt_mem_nhds hε)] with p a1 a2 a3 a4
    exact ⟨a1.mdifferentiableAt (by simp), a2, a3.le, a4.le⟩
  obtain ⟨ε, hε, hnear⟩ := G.slice_near
  have hex : ∀ᶠ n in atTop, ∃ y ∈ closedBall (0 : ℂ) G.r, w n (κ.symm y) ∈ G.T.slice (α.u z) := by
    filter_upwards [hclose ε hε] with n h1
    obtain ⟨-, -, y, ⟨t, ht, rfl⟩, hy, -⟩ := hnear z hz _ h1
    exact ⟨t, ball_subset_closedBall ((ball_subset_ball G.r'_lt.le) ht), hy⟩
  set y : ℕ → ℂ := fun n => if h : ∃ y ∈ closedBall (0 : ℂ) G.r, w n (κ.symm y) ∈ G.T.slice (α.u z) then h.choose else 0
    with hy
  have hyB : ∀ n, y n ∈ closedBall (0 : ℂ) G.r := fun n => by
    simp only [hy]
    split_ifs with h
    · exact h.choose_spec.1
    · exact mem_closedBall_self (G.r'_pos.trans G.r'_lt).le
  have hys : ∀ᶠ n in atTop, w n (κ.symm (y n)) ∈ G.T.slice (α.u z) := by
    filter_upwards [hex] with n h
    simp only [hy, dif_pos h]; exact h.choose_spec.2
  have hz0 : κ.symm 0 = z := by rw [← G.κ_zero z hz]; exact κ.left_inv (G.κ_mem z hz)
  -- every limit point of `y_n` is zero
  have hlim : Tendsto y atTop (𝓝 0) := by
    refine (isCompact_closedBall (0 : ℂ) G.r).tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hyB) fun t ht hc => ?_
    obtain ⟨φ, hφ, hφt⟩ := TopologicalSpace.FirstCountableTopology.tendsto_subseq hc
    have hp := κ.map_target (hK ht)
    have h1 : Tendsto (fun n => w (φ n) (κ.symm (y (φ n)))) atTop (𝓝 (α.u (κ.symm t))) :=
      (hconv _ hp).tendsto.comp (hφ.tendsto_atTop.prodMk ((κ.continuousAt_symm (hK ht)).tendsto.comp hφt))
    have hsrc : α.u (κ.symm t) ∈ ψ.source := G.κ_image z hz hp
    have h2 : ψ (α.u (κ.symm t)) ∈ (G.T.subspace (α.u z) : Set E) :=
      (G.T.subspace (α.u z)).closed_of_finiteDimensional.mem_of_tendsto ((ψ.continuousAt hsrc).tendsto.comp h1)
        ((hφ.tendsto_atTop.eventually hys).mono fun n h => h.2)
    have h3 := (G.slice z hz).2 (κ.symm t) ⟨t, ht, rfl⟩ ⟨hsrc, h2⟩
    rw [← hz0] at h3
    exact κ.symm.injOn (hK ht) (hK (mem_closedBall_self (G.r'_pos.trans G.r'_lt).le)) h3
  refine ⟨fun n => κ.symm (y n), ?_, hys⟩
  have := (κ.continuousAt_symm (hK (mem_closedBall_self (G.r'_pos.trans G.r'_lt).le))).tendsto.comp hlim
  rwa [hz0] at this

/-! ## 2. Moving finitely many points -/

section Move

variable {X : NodalSurface m} {ι : Type*} {l : Filter ι} {k : AlmostComplexStructure E2 X.S}
  {kk : ι → AlmostComplexStructure E2 X.S}

/-- **Moving finitely many points** `z` to `σ_n(z) → z` by diffeomorphisms which converge to the identity and are the identity
near a given closed set, for structures `k_n → k` which are equal to `k` near the points. -/
theorem exists_move_finset (hk : Tendsto kk l (𝓝 k)) (A : Finset X.S) {C : Set X.S} (hC : IsClosed C)
    (hAC : ∀ p ∈ A, p ∉ C) (hfr : ∀ p ∈ A, ∃ U ∈ 𝓝 p, ∀ᶠ n in l, ∀ q ∈ U, (kk n).J q = k.J q) {σ : ι → X.S → X.S}
    (hσ : ∀ p ∈ A, Tendsto (fun n => σ n p) l (𝓝 p)) :
    ∃ (f : ι → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞) (k' : ι → AlmostComplexStructure E2 X.S),
      (∀ n, ∀ q ∈ C, f n =ᶠ[𝓝 q] fun q => q) ∧ (∀ p ∈ A, ∀ᶠ n in l, f n p = σ n p) ∧
      (∀ q, SmoothConvAt E2 E2 l (fun n => f n) (fun q => q) q) ∧
      (∀ n, IsHolDiffeo (f n) (k' n) (kk n)) ∧ Tendsto k' l (𝓝 k) := by
  classical
  induction A using Finset.induction_on generalizing C with
  | empty =>
    exact ⟨fun _ => Diffeomorph.refl _ _ _, kk, fun _ _ _ => Eventually.of_forall fun _ => rfl, by simp,
      fun q => smoothConvAt_const (Eventually.of_forall fun _ => contMDiffAt_id), fun n => isHolDiffeo_refl _, hk⟩
  | insert p A hpA ih =>
    obtain ⟨U, hU, hfrU⟩ := hfr p (Finset.mem_insert_self _ _)
    have hW : (C ∪ A)ᶜ ∩ U ∈ 𝓝 p := inter_mem ((hC.union A.finite_toSet.isClosed).isOpen_compl.mem_nhds fun h =>
      h.elim (hAC p (Finset.mem_insert_self _ _)) fun h => hpA h) hU
    obtain ⟨φ, hφ, hp, h0, hφ1, hφW⟩ := exists_unit_chart (k := k) p hW
    set K := φ.symm '' closedBall 0 1 with hKdef
    have hK : IsClosed K :=
      ((isCompact_closedBall _ _).image_of_continuousOn (φ.continuousOn_symm.mono hφ1)).isClosed
    have hKW : ∀ q ∈ K, q ∉ C ∧ q ∉ A ∧ q ∈ U := fun q ⟨z, hz, hzq⟩ => by
      have := hφW (hzq ▸ φ.map_target (hφ1 hz))
      exact ⟨fun h => this.1 (Or.inl h), fun h => this.1 (Or.inr h), this.2⟩
    obtain ⟨f, k', h1, h2, h3, h4, h5⟩ := ih (hC.union hK)
      (fun q hq h => h.elim (hAC q (Finset.mem_insert_of_mem hq)) fun h => (hKW q h).2.1 hq)
      (fun q hq => hfr q (Finset.mem_insert_of_mem hq)) fun q hq => hσ q (Finset.mem_insert_of_mem hq)
    have hx : Tendsto (fun n => φ (σ n p)) l (𝓝 0) := by
      have := (φ.continuousAt hp).tendsto.comp (hσ p (Finset.mem_insert_self _ _))
      rwa [h0] at this
    obtain ⟨g, k'', g1, g2, g3, g4, g5, -⟩ := exists_move_point h5 hφ one_pos hφ1 (by
      filter_upwards [hfrU] with n a1 z hz
      have hzK : φ.symm z ∈ K := ⟨z, ball_subset_closedBall hz, rfl⟩
      rw [← a1 _ (hKW _ hzK).2.2]
      exact (h4 n).eq_of_id (h1 n _ (Or.inr hzK))) hx
    refine ⟨fun n => (g n).trans (f n), k'', fun n q hq => ?_, fun q hq => ?_, fun q => ?_, fun n =>
      (g4 n).trans (h4 n), g5⟩
    · have a1 := g1 n q fun h => (hKW q h).1 hq
      have a2 : Tendsto (g n) (𝓝 q) (𝓝 q) := by
        have := (g n).continuous.tendsto q
        rwa [a1.eq_of_nhds] at this
      filter_upwards [a1, a2.eventually (h1 n q (Or.inl hq))] with q' b1 b2
      change f n (g n q') = q'
      rw [b2, b1]
    · rcases Finset.mem_insert.1 hq with rfl | hq'
      · filter_upwards [g2, (hσ q (Finset.mem_insert_self _ _)).eventually (φ.open_source.mem_nhds hp),
          hx.eventually (closedBall_mem_nhds 0 one_pos)] with n a1 a2 a3
        have b1 := a1 0 (mem_closedBall_self (by norm_num))
        have b2 : φ.symm 0 = q := by rw [← h0]; exact φ.left_inv hp
        rw [b2, add_zero, φ.left_inv a2] at b1
        change f n (g n q) = _
        rw [b1]
        have : σ n q ∈ K := ⟨φ (σ n q), a3, φ.left_inv a2⟩
        exact (h1 n _ (Or.inr this)).eq_of_nhds
      · filter_upwards [h2 q hq'] with n a1
        change f n (g n q) = _
        rw [(g1 n q fun h => (hKW q h).2.1 hq').eq_of_nhds]; exact a1
    · exact SmoothConvAt.comp (f := fun n => g n) (g := fun q => q) (f₂ := fun n => f n) (h3 q) (g3 q)

end Move

end GWMemoir.General
