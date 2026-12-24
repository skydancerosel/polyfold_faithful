import GWMemoir.General.GoodFamilyIsomorphisms

/-!
# The isomorphisms between the members of a good uniformizing family (Memoir Proposition 3.12)

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1, Definition 3.6 (9), (10),
Propositions 3.10 and 3.12.

Let `D` be good data centred at the stable map `α`, `G` the automorphism group of `α`, `O` the
parameter set of `q ↦ α_q`.

* `GoodData.expMap_mem_slice`: `exp_u(η)(z) ∈ M_{u(z)}` for `z ∈ Σ` and `η` in `E_u`;
  `GoodData.eq_of_mem_slice`: in the disc `D_z` this holds only at `z`.
* `GoodData.IsoCanonical`; `GoodData.eventually_isoCanonical`: for `q`, `q'` near `0` every isomorphism `α_q → α_{q'}` is
  `famIso g` for an element `g ∈ G` with `q' = g ∗ q`.
* **`GoodData.exists_open_full`** (Proposition 3.12): there is an open `G`-invariant neighbourhood of `0`
  in `O` such that this holds for all `q`, `q'` in it.
* `GoodData.famIso_injective`: `g` is determined by `famIso g`.

The memoir puts the clauses (9) and (10) on the set `O` in the choice of the good data.  They follow
for a smaller set from the limits of isomorphisms (Proposition 3.3, Lemma 3.4).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)}

/-- Two automorphisms of a noded surface which agree off the nodal points are equal. -/
theorem iso_eq_of_eq_off_nodal {X Y : NodalSurface m} {f g : X.Iso Y}
    (h : ∀ p ∉ nodalPts X, f.φ p = g.φ p) : f = g := by
  refine NodalSurface.Iso.ext fun p => ?_
  by_contra hne
  have hW : IsOpen {y | f.φ y ≠ g.φ y} := isOpen_ne_fun f.φ.continuous g.φ.continuous
  have hsub : {y | f.φ y ≠ g.φ y} ⊆ nodalPts X := fun y hy => by
    by_contra hn; exact hy (h y hn)
  -- an open set of a surface is infinite
  set e := chartAt E2 p
  have h1 : IsOpen (e '' (e.source ∩ {y | f.φ y ≠ g.φ y})) :=
    e.isOpen_image_of_subset_source (e.open_source.inter hW) inter_subset_left
  have h2 : (e '' (e.source ∩ {y | f.φ y ≠ g.φ y})).Finite :=
    (((finite_nodalPts X).subset hsub).subset inter_subset_right).image _
  have h3 : (e '' (e.source ∩ {y | f.φ y ≠ g.φ y})).Nonempty :=
    ⟨_, mem_image_of_mem _ ⟨mem_chart_source E2 p, hne⟩⟩
  obtain ⟨x, hx⟩ := h3
  have := infinite_of_mem_nhds x (h1.mem_nhds hx)
  exact this h2

lemma notMem_nodalPts_iso {X Y : NodalSurface m} (f : X.Iso Y) {p : X.S} (hp : p ∉ nodalPts X) :
    f.φ p ∉ nodalPts Y := fun h => hp (by
  have h1 := (nodalMap f.symm ⟨_, h⟩).2
  rwa [nodalMap_coe, show f.symm.φ (f.φ p) = p from f.φ.symm_apply_apply p] at h1)

/-- A property which does not hold near a point does not hold along an ultrafilter converging to it. -/
theorem exists_ultrafilter_of_not_eventually {T : Type} [TopologicalSpace T] {x : T} {P : T → Prop}
    (h : ¬ ∀ᶠ p in 𝓝 x, P p) : ∃ (ι : Type) (𝒰 : Ultrafilter ι) (f : ι → T),
      Tendsto f 𝒰 (𝓝 x) ∧ ∀ i, ¬ P (f i) := by
  have hne : (comap (Subtype.val : {p // ¬ P p} → T) (𝓝 x)).NeBot := by
    refine comap_neBot fun t ht => ?_
    obtain ⟨p, hp, hpt⟩ := ((not_eventually.1 h).and_eventually ht).exists
    exact ⟨⟨p, hp⟩, hpt⟩
  exact ⟨{p // ¬ P p}, Ultrafilter.of (comap Subtype.val (𝓝 x)), Subtype.val,
    tendsto_comap.mono_left (Ultrafilter.of_le _), fun i => i.2⟩

/-- Every component of `S` has a point off the closed discs `D_x`. -/
theorem exists_mem_component_notMem_union {X : NodalSurface m} (𝒟 : SmallDiskStructure X) (p : X.S) :
    ∃ y ∈ connectedComponent p, y ∉ 𝒟.union := by
  by_contra hcon
  push Not at hcon
  have hfin := (finite_nodalPts X).to_subtype
  obtain ⟨x, hx⟩ := SmallDiskStructure.mem_union.1 (hcon p mem_connectedComponent)
  have hv : IsClosed (⋃ y : {y : nodalPts X // y ≠ x}, 𝒟.cdisk y.1 1) :=
    isClosed_iUnion_of_finite fun y => SmallDiskStructure.isClosed_cdisk y.1 le_rfl
  have hC : connectedComponent p ⊆ 𝒟.cdisk x 1 := by
    have hsub : connectedComponent p ⊆ 𝒟.cdisk x 1 ∪ ⋃ y : {y : nodalPts X // y ≠ x}, 𝒟.cdisk y.1 1 :=
      fun z hz => by
        obtain ⟨y, hy⟩ := SmallDiskStructure.mem_union.1 (hcon z hz)
        by_cases h : y = x
        · exact Or.inl (h ▸ hy)
        · exact Or.inr (mem_iUnion.2 ⟨⟨y, h⟩, hy⟩)
    have hd : Disjoint (𝒟.cdisk x 1) (⋃ y : {y : nodalPts X // y ≠ x}, 𝒟.cdisk y.1 1) := by
      rw [Set.disjoint_left]
      intro z h1 h2
      obtain ⟨y, hy⟩ := mem_iUnion.1 h2
      exact y.2 (SmallDiskStructure.eq_of_mem hy h1)
    intro z hz
    by_contra hzn
    have h1 := isPreconnected_closed_iff.1 (isPreconnected_connectedComponent (x := p)) _ _
      (SmallDiskStructure.isClosed_cdisk x le_rfl) hv hsub ⟨p, mem_connectedComponent, hx⟩
      ⟨z, hz, (hsub hz).resolve_left hzn⟩
    obtain ⟨w, -, h2, h3⟩ := h1
    exact Set.disjoint_left.1 hd h2 h3
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  have hs : connectedComponent p ⊆ (𝒟.chart x).source := fun z hz => (hC hz).1
  have ho : IsOpen (𝒟.chart x '' connectedComponent p) :=
    (𝒟.chart x).isOpen_image_of_subset_source isOpen_connectedComponent hs
  have hk : IsCompact (𝒟.chart x '' connectedComponent p) :=
    isClosed_connectedComponent.isCompact.image_of_continuousOn ((𝒟.chart x).continuousOn.mono hs)
  have hu : 𝒟.chart x '' connectedComponent p = univ :=
    IsClopen.eq_univ ⟨hk.isClosed, ho⟩ ⟨_, mem_image_of_mem _ mem_connectedComponent⟩
  rw [hu] at hk
  exact noncompact_univ ℂ hk

namespace GoodData

variable {D : GoodData α} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}

/-! ## 1. The points of `Σ` -/

/-- **`exp_u(η)(z) ∈ M_{u(z)}`** for `z ∈ Σ`, since `η(z) ∈ H_{u(z)}`. -/
theorem expMap_mem_slice (p : D.ParSp 0) {z : α.dom.S} (hz : z ∈ D.stabSet) :
    expMap D.L α.u (D.secOf p) z ∈ D.T.slice (α.u z) := by
  have hw := TargetCharts.value_mem (α := α) hz
  have h0 := D.T.center _ hw
  have h1 : expMap D.L α.u (D.secOf p) z = chartAdd (D.T.chart (α.u z)) (vecAt α.u (D.secOf p) z) :=
    D.ex_eq _ hw _ (D.T.mem_source _ hw) (by
      change ‖D.T.chart (α.u z) (α.u z)‖ < 4
      rw [h0, norm_zero]; norm_num)
  have ht : ∀ e : E, e ∈ (D.T.chart (α.u z)).target := fun e => by
    rw [D.T.target_univ _ hw]; trivial
  rw [h1]
  refine ⟨(D.T.chart (α.u z)).map_target (ht _), ?_⟩
  change D.T.chart (α.u z) ((D.T.chart (α.u z)).symm _) ∈ D.T.subspace (α.u z)
  rw [(D.T.chart (α.u z)).right_inv (ht _)]
  change D.T.chart (α.u z) (α.u z) + _ ∈ _
  rw [h0, zero_add]
  exact D.sec_mem_tangent p.2.2 hz

lemma mem_chartDisc_self {z : α.dom.S} (hz : z ∈ D.stabSet) : z ∈ chartDisc (D.κ z) D.r :=
  ⟨0, by simpa using (D.r'_pos.trans D.r'_lt).le, by
    rw [← D.κ_zero z hz]; exact (D.κ z).left_inv (D.κ_mem z hz)⟩

/-- **The uniqueness in Definition 3.6 (8)**: `z` is the only point of `D_z` which `exp_u(η)` maps into
`M_{u(z)}`. -/
theorem eq_of_mem_slice (q : D.params o hβ) {z y : α.dom.S} (hz : z ∈ D.stabSet)
    (hy : y ∈ chartDisc (D.κ z) D.r) (h : expMap D.L α.u (D.secOf q.1) y ∈ D.T.slice (α.u z)) :
    y = z := by
  obtain ⟨-, -, y₀, -, -, h1⟩ := D.slice_U _ (sec_mem_U q) z hz
  exact (h1 y hy h).trans (h1 z (mem_chartDisc_self hz) (expMap_mem_slice q.1 hz)).symm

/-- On the discs `D_z` the map of `α_q` is `exp_u(η)`. -/
lemma fam_u_pr_disc (hT : SmallDiskStructure.TorusConstituents α.dom) (q : D.params o hβ)
    {z y : α.dom.S} (hz : z ∈ D.stabSet) (hy : y ∈ chartDisc (D.κ z) D.r) :
    (fam hT q).u (pr hT q y) = expMap D.L α.u (D.secOf q.1) y :=
  SmallDiskStructure.gluedMap_expMap_core hβ (small_secOf q) fun x _ hx =>
    disjoint_left.1 (D.disc_off z hz) hy
      (SmallDiskStructure.mem_union.2 ⟨x, SmallDiskStructure.disk_subset_cdisk _ _ hx⟩)

/-! ## 2. The isomorphisms near the centre -/

section Near

variable [T2Space Q] (hT : SmallDiskStructure.TorusConstituents α.dom)

/-- Every isomorphism `α_q → α_{q'}` is the canonical one of an element `g ∈ G` with `q' = g ∗ q`. -/
def IsoCanonical (q q' : D.params o hβ) : Prop :=
  ∀ F : StableMap.Iso (fam hT q) (fam hT q'), ∃ (g : StableMap.Iso α α) (h : q' = g • q),
    ∀ ζ, F.φ.φ ζ = (famIso hT g h).φ.φ ζ

/-- **Isomorphisms near the centre** (Definition 3.6 (9), (10) and Proposition 3.12): if `q`, `q'` are
near `0`, every isomorphism `α_q → α_{q'}` is the canonical one of an element `g ∈ G`, `q' = g ∗ q`. -/
theorem eventually_isoCanonical :
    ∀ᶠ p : D.params o hβ × D.params o hβ in 𝓝 (zeroPar D o hβ, zeroPar D o hβ),
      IsoCanonical hT p.1 p.2 := by
  by_contra hcon
  obtain ⟨ι, 𝒰, f, h𝒰, hn⟩ := exists_ultrafilter_of_not_eventually hcon
  let qq : ι → D.params o hβ := fun n => (f n).1
  let qq' : ι → D.params o hβ := fun n => (f n).2
  have hq : Tendsto qq 𝒰 (𝓝 (zeroPar D o hβ)) := (continuous_fst.tendsto _).comp h𝒰
  have hq' : Tendsto qq' 𝒰 (𝓝 (zeroPar D o hβ)) := (continuous_snd.tendsto _).comp h𝒰
  have hF : ∀ n : ι, ∃ F : StableMap.Iso (fam hT (qq n)) (fam hT (qq' n)),
      ¬ ∃ (g : StableMap.Iso α α) (h : qq' n = g • qq n), ∀ ζ, F.φ.φ ζ = (famIso hT g h).φ.φ ζ :=
    fun n => not_forall.1 (hn n)
  choose F hF using hF
  obtain ⟨g, hg⟩ := exists_limit_aut hT hq hq' F
  -- the points of `Σ`
  have h1 : ∀ᶠ n in 𝒰, ∀ z ∈ D.stabSet, (F n).φ.φ (pr hT (qq n) z) = pr hT (qq' n) (g.φ.φ z) := by
    refine (D.stab.finite.eventually_all).2 fun z hz => ?_
    have hzn : z ∉ nodalPts α.dom := fun hn =>
      disjoint_left.1 (D.κ_special z hz) (D.κ_mem z hz) (Or.inr hn)
    have hgz : g.φ.φ z ∈ D.stabSet := D.stab.apply_mem g hz
    obtain ⟨pp', h2, h3⟩ := hg z hzn _ tendsto_const_nhds
    have ht : closedBall 0 D.r ⊆ (D.κ (g.φ.φ z)).target :=
      (closedBall_subset_closedBall (D.r_le.trans one_le_two)).trans (D.κ_target _ hgz)
    have h4 : ∀ᶠ n in 𝒰, pp' n ∈ chartDisc (D.κ (g.φ.φ z)) D.r := by
      have h5 : ContinuousAt (D.κ (g.φ.φ z)) (g.φ.φ z) := (D.κ _).continuousAt (D.κ_mem _ hgz)
      have h6 : ∀ᶠ y in 𝓝 (g.φ.φ z), D.κ (g.φ.φ z) y ∈ ball (0 : ℂ) D.r :=
        h5.eventually (isOpen_ball.mem_nhds (by
          rw [D.κ_zero _ hgz]; exact mem_ball_self (D.r'_pos.trans D.r'_lt)))
      filter_upwards [h2.eventually h6, h2.eventually ((D.κ _).open_source.mem_nhds (D.κ_mem _ hgz))]
        with n a b using (mem_chartDisc_iff ht).2 ⟨b, ball_subset_closedBall a⟩
    filter_upwards [h3, h4] with n a b
    rw [a, eq_of_mem_slice (qq' n) hgz b ?_]
    rw [← fam_u_pr_disc hT _ hgz b, ← a, (F n).comm, fam_u_pr_disc hT _ hz (mem_chartDisc_self hz),
      g.comm]
    exact expMap_mem_slice _ hz
  -- the isomorphism respects `Σ`
  have h2 : ∀ᶠ n in 𝒰, (F n).φ.φ '' (pr hT (qq n) '' D.stabSet) = pr hT (qq' n) '' D.stabSet := by
    filter_upwards [h1] with n a
    rw [image_image, image_congr a, ← image_image (pr hT (qq' n)) g.φ.φ, D.stab.invariant g]
  -- the element of `G^*`
  have h3 : ∀ᶠ n in 𝒰, ∃ h : (stabSurface α D.stabSet).Aut,
      (∀ p ∈ D.𝒟.dom (gl (qq n)).toPlumbing, (F n).φ.φ (pr hT (qq n) p) = pr hT (qq' n) (h.1.φ p)) ∧
      ∀ g : StableMap.Iso α α, D.incl g = h → qq' n = g • qq n := by
    filter_upwards [h2] with n a
    obtain ⟨h, -, b, c⟩ := exists_canonical_of_iso hT (F n) a
    exact ⟨h, b, c⟩
  have hfin : Finite (stabSurface α D.stabSet).Aut := isStable_stabSurface D.stab
  obtain ⟨h, h4⟩ := Ultrafilter.eventually_exists_iff.1 h3
  -- it is `g`
  have h5 : D.incl g = h := by
    refine Subtype.ext (iso_eq_of_eq_off_nodal fun p hp => ?_)
    have h0 : ∀ x, (gl (zeroPar D o hβ)).toPlumbing.at' x = 0 := fun x =>
      ((gl (zeroPar D o hβ)).toPlumbing_at_eq_zero).2 rfl
    have hd : ∀ p, p ∈ D.𝒟.dom (gl (zeroPar D o hβ)).toPlumbing := fun p x hx => absurd (h0 x) hx
    have hp' : p ∉ nodalPts α.dom := hp
    obtain ⟨pp', a1, a2⟩ := hg p hp' _ tendsto_const_nhds
    have b1 : ∀ᶠ n in 𝒰, p ∈ D.𝒟.dom (gl (qq n)).toPlumbing :=
      mem_dom_of_tendsto (tendsto_gl hq) tendsto_const_nhds (hd p) hp'
    have hgp : g.φ.φ p ∉ nodalPts α.dom := notMem_nodalPts_iso g.φ hp'
    have hhp : h.1.φ p ∉ nodalPts α.dom := notMem_nodalPts_iso h.1 hp'
    have c1 : GluedLim D.𝒟 𝒰 (gl (zeroPar D o hβ)).toPlumbing (fun n => (gl (qq' n)).toPlumbing)
        (fun n => D.𝒟.proj (gl (qq' n)).toPlumbing (h.1.φ p))
        (D.𝒟.proj (gl (zeroPar D o hβ)).toPlumbing (g.φ.φ p)) := by
      refine ⟨_, hd _, hgp, rfl, pp', a1, ?_⟩
      filter_upwards [a2, b1, h4] with n x y w
      exact (w.1 p y).symm.trans x
    have c2 : GluedLim D.𝒟 𝒰 (gl (zeroPar D o hβ)).toPlumbing (fun n => (gl (qq' n)).toPlumbing)
        (fun n => D.𝒟.proj (gl (qq' n)).toPlumbing (h.1.φ p))
        (D.𝒟.proj (gl (zeroPar D o hβ)).toPlumbing (h.1.φ p)) :=
      ⟨_, hd _, hhp, rfl, fun _ => h.1.φ p, tendsto_const_nhds, Eventually.of_forall fun _ => rfl⟩
    exact (isoZero hT).φ.φ.injective (gluedLim_unique (tendsto_gl hq') c1 c2)
  obtain ⟨n, hn⟩ := h4.exists
  refine hF n ⟨g, hn.2 g h5, fun ζ => ?_⟩
  refine iso_eq_famIso hT g _ (F n) (fun p hp => ?_) ζ
  rw [hn.1 p hp, ← h5]; rfl

lemma smul_zeroPar (g : StableMap.Iso α α) : g • zeroPar D o hβ = zeroPar D o hβ := by
  refine Subtype.ext (D.ext_par ?_ ?_)
  · rw [smul_val, surfPar_act]
    exact D.family.act_zero (D.incl g)
  · rw [smul_val, secOf_act]
    change pushSec g.φ (D.secOf 0) = D.secOf 0
    rw [secOf_zero]; rfl

/-- **Proposition 3.12**: there is an open neighbourhood of `0` in the parameter set, invariant under
`G`, such that for `q`, `q'` in it every isomorphism `α_q → α_{q'}` is the canonical isomorphism
`famIso g` of an element `g ∈ G` with `q' = g ∗ q`. -/
theorem exists_open_full : ∃ O' : Set (D.params o hβ), IsOpen O' ∧ zeroPar D o hβ ∈ O' ∧
    (∀ g : StableMap.Iso α α, ∀ q ∈ O', g • q ∈ O') ∧
    ∀ q ∈ O', ∀ q' ∈ O', IsoCanonical hT q q' := by
  have hfin := finite_stableMap_automorphisms le_rfl α
  obtain ⟨V, W, hV, hW, hVW⟩ : ∃ V W : Set (D.params o hβ), V ∈ 𝓝 (zeroPar D o hβ) ∧
      W ∈ 𝓝 (zeroPar D o hβ) ∧ ∀ q ∈ V, ∀ q' ∈ W, IsoCanonical hT q q' := by
    have h := eventually_isoCanonical (D := D) (o := o) (hβ := hβ) hT
    rw [nhds_prod_eq] at h
    obtain ⟨P, hP, P', hP', h⟩ := eventually_prod_iff.1 h
    exact ⟨{q | P q}, {q | P' q}, hP, hP', fun q hq q' hq' => h hq hq'⟩
  obtain ⟨V', hV', hVo, h0⟩ := _root_.mem_nhds_iff.1 (inter_mem hV hW)
  have hc : ∀ g : StableMap.Iso α α, Continuous fun q : D.params o hβ => g • q := fun g =>
    ((D.continuous_act g).comp continuous_subtype_val).subtype_mk _
  refine ⟨⋂ g : StableMap.Iso α α, (fun q => g • q) ⁻¹' V',
    isOpen_iInter_of_finite fun g => hVo.preimage (hc g), mem_iInter.2 fun g => ?_,
    fun g q hq => mem_iInter.2 fun f => ?_, fun q hq q' hq' => ?_⟩
  · rw [mem_preimage, smul_zeroPar]; exact h0
  · rw [mem_preimage, smul_smul]; exact mem_iInter.1 hq (f * g)
  · have a := mem_iInter.1 hq 1
    have b := mem_iInter.1 hq' 1
    rw [mem_preimage, one_smul] at a b
    exact hVW q (hV' a).1 q' (hV' b).2

end Near

/-- **`G` acts effectively on the morphisms**: `g` is determined by `q` and `famIso g`. -/
theorem famIso_injective (hT : SmallDiskStructure.TorusConstituents α.dom) {q q' : D.params o hβ}
    {g g' : StableMap.Iso α α} (h : q' = g • q) (h' : q' = g' • q)
    (e : ∀ ζ, (famIso hT g h).φ.φ ζ = (famIso hT g' h').φ.φ ζ) : g = g' := by
  have key : ∀ p, p ∉ D.𝒟.union → g.φ.φ p = g'.φ.φ p := fun p hp => by
    have hd : p ∈ D.𝒟.dom (gl q).toPlumbing := fun x _ hx => hp (SmallDiskStructure.mem_union.2
      ⟨x, SmallDiskStructure.cdisk_mono ((gl q).toPlumbing.norm_lt x).le hx⟩)
    have e1 : D.𝒟.proj (gl q').toPlumbing (g.φ.φ p) = D.𝒟.proj (gl q').toPlumbing (g'.φ.φ p) :=
      (famIso_proj hT g h hd).symm.trans ((e _).trans (famIso_proj hT g' h' hd))
    have d1 := ((transports_gl g h).mem_dom_iff (D.mapsDisks g) p).2 hd
    have d2 := ((transports_gl g' h').mem_dom_iff (D.mapsDisks g') p).2 hd
    refine ((SmallDiskStructure.proj_eq_iff d1 d2).1 e1).resolve_right ?_
    rintro ⟨x, hr⟩
    obtain ⟨y, rfl⟩ := nodalMap_surjective g.φ x
    exact hp (SmallDiskStructure.mem_union.2 ⟨y,
      ((D.mapsDisks g).apply_mem_iff y).1 (SmallDiskStructure.disk_subset_cdisk _ _ hr.2.1)⟩)
  have h2 : g.φ = g'.φ := NodalSurface.Iso.ext fun p => by
    obtain ⟨y, hy, hyu⟩ := exists_mem_component_notMem_union D.𝒟 p
    have hfin := (finite_nodalPts α.dom).to_subtype
    have ho : IsOpen (D.𝒟.union)ᶜ :=
      (isClosed_iUnion_of_finite fun x => SmallDiskStructure.isClosed_cdisk x le_rfl).isOpen_compl
    exact holSelfMap_eqOn (isHolSelfMap_iso g.φ) (isHolSelfMap_iso g'.φ) hy
      (by filter_upwards [ho.mem_nhds hyu] with z hz using key z hz) p mem_connectedComponent
  cases g; cases g'; cases h2; rfl

end GoodData

end GWMemoir.General
