import GWMemoir.General.GoodUniformizer

/-!
# The parameters between which all isomorphisms are canonical

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1, Definition 3.6 (9), (10) and
Propositions 3.10, 3.12.

Let `D` be good data for `α` and `q ↦ α_q` the family of stable maps which they define.  The set of
pairs `(q, q')` such that every isomorphism `α_q → α_{q'}` is the canonical one of an element
`g ∈ G` with `q' = g ∗ q` is open.  Hence a parameter set of the uniformizing family can be chosen
which contains, besides `0`, given parameters with this property.

* `GoodData.iso_eq_of_eq_off_discs`: an automorphism of `S` is determined by its values off the discs.
* **`GoodData.isOpen_isoCanonical`**: the set of these pairs is open.
* **`GoodData.exists_uniformizingDomain_of_compact`**: the parameter set for a compact invariant set
  of parameters.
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

/-- The tube lemma for a finite group: an open relation on `S ⊆ P`, which holds on `K × K` for a compact
invariant set `K`, holds on `W ∩ S` for an open set `W ⊇ K` with `W ∩ S` invariant. -/
theorem exists_invariant_open_prod {P G : Type*} [TopologicalSpace P] {S : Set P} [Group G] [Finite G]
    [MulAction G S] (hc : ∀ g : G, Continuous fun q : S => g • q) {R : S → S → Prop}
    (hR : IsOpen {p : S × S | R p.1 p.2}) {K : Set S} (hK : IsCompact K)
    (hinv : ∀ g : G, ∀ q ∈ K, g • q ∈ K) (hcan : ∀ q ∈ K, ∀ q' ∈ K, R q q') :
    ∃ W : Set P, IsOpen W ∧ (∀ q ∈ K, q.1 ∈ W) ∧ (∀ g : G, ∀ q : S, q.1 ∈ W → (g • q).1 ∈ W) ∧
      ∀ q q' : S, q.1 ∈ W → q'.1 ∈ W → R q q' := by
  obtain ⟨V₁, V₂, h1, h2, h3, h4, h5⟩ := generalized_tube_lemma hK hK hR
    fun p hp => hcan _ hp.1 _ hp.2
  have hO : IsOpen (⋂ g : G, (fun q : S => g • q) ⁻¹' (V₁ ∩ V₂)) :=
    isOpen_iInter_of_finite fun g => (h1.inter h2).preimage (hc g)
  obtain ⟨W, hW, hWe⟩ := isOpen_induced_iff.1 hO
  have hm : ∀ q : S, q.1 ∈ W ↔ ∀ g : G, g • q ∈ V₁ ∩ V₂ := fun q =>
    (Set.ext_iff.1 hWe q).trans mem_iInter
  refine ⟨W, hW, fun q hq => (hm q).2 fun g => ⟨h3 (hinv g q hq), h4 (hinv g q hq)⟩,
    fun g q hq => (hm _).2 fun f => ?_, fun q q' hq hq' => ?_⟩
  · rw [smul_smul]; exact (hm q).1 hq (f * g)
  · have a := (hm q).1 hq 1
    have b := (hm q').1 hq' 1
    rw [one_smul] at a b
    exact h5 (mk_mem_prod a.1 b.2)

namespace GoodData

/-- Two automorphisms of a noded surface which agree off the discs of a small disc structure are
equal. -/
theorem iso_eq_of_eq_off_discs {n : ℕ} {X : NodalSurface n} (𝒟 : SmallDiskStructure X)
    {f g : X.Iso X} (h : ∀ p ∉ 𝒟.union, f.φ p = g.φ p) : f = g :=
  NodalSurface.Iso.ext fun p => by
    obtain ⟨y, hy, hyu⟩ := exists_mem_component_notMem_union 𝒟 p
    have hfin := (finite_nodalPts X).to_subtype
    have ho : IsOpen (𝒟.union)ᶜ :=
      (isClosed_iUnion_of_finite fun x => SmallDiskStructure.isClosed_cdisk x le_rfl).isOpen_compl
    exact holSelfMap_eqOn (isHolSelfMap_iso f) (isHolSelfMap_iso g) hy
      (by filter_upwards [ho.mem_nhds hyu] with z hz using h z hz) p mem_connectedComponent

variable {D : GoodData α} {o : NodeOrder α.dom} {β : ℝ → ℝ} {hβ : IsCutoff β}
  [T2Space Q] (hT : SmallDiskStructure.TorusConstituents α.dom)

lemma mem_dom_of_notMem_union (q : D.params o hβ) {p : α.dom.S} (hp : p ∉ D.𝒟.union) :
    p ∈ D.𝒟.dom (gl q).toPlumbing := fun x _ hx => hp (SmallDiskStructure.mem_union.2
      ⟨x, SmallDiskStructure.cdisk_mono ((gl q).toPlumbing.norm_lt x).le hx⟩)

/-- **The set of pairs `(q, q')` such that all isomorphisms `α_q → α_{q'}` are canonical is open.** -/
theorem isOpen_isoCanonical :
    IsOpen {p : D.params o hβ × D.params o hβ | IsoCanonical hT p.1 p.2} := by
  refine isOpen_iff_eventually.2 ?_
  rintro ⟨q₀, q₀'⟩ (h₀ : IsoCanonical hT q₀ q₀')
  by_contra hcon
  obtain ⟨ι, 𝒰, f, h𝒰, hn⟩ := exists_ultrafilter_of_not_eventually hcon
  let qq : ι → D.params o hβ := fun n => (f n).1
  let qq' : ι → D.params o hβ := fun n => (f n).2
  have hq : Tendsto qq 𝒰 (𝓝 q₀) := (continuous_fst.tendsto _).comp h𝒰
  have hq' : Tendsto qq' 𝒰 (𝓝 q₀') := (continuous_snd.tendsto _).comp h𝒰
  have hF : ∀ n : ι, ∃ F : StableMap.Iso (fam hT (qq n)) (fam hT (qq' n)),
      ¬ ∃ (g : StableMap.Iso α α) (h : qq' n = g • qq n), ∀ ζ, F.φ.φ ζ = (famIso hT g h).φ.φ ζ :=
    fun n => not_forall.1 (hn n)
  choose F hF using hF
  obtain ⟨F₀, k1, k2⟩ := exists_limit_iso_fam hT hT hq hq' (fun n => (F n).φ) fun n => (F n).comm
  obtain ⟨g, hgq, hg₀⟩ := h₀ ⟨F₀, k1⟩
  -- the limit on the points off the discs
  have hg : ∀ p ∉ D.𝒟.union, p ∉ nodalPts α.dom → g.φ.φ p ∈ D.𝒟.dom (gl q₀').toPlumbing ∧
      GluedLim D.𝒟 𝒰 (gl q₀').toPlumbing (fun n => (gl (qq' n)).toPlumbing)
        (fun n => (F n).φ.φ (pr hT (qq n) p)) (D.𝒟.proj (gl q₀').toPlumbing (g.φ.φ p)) := by
    intro p hp hpn
    have hd := mem_dom_of_notMem_union q₀ hp
    refine ⟨((transports_gl g hgq).mem_dom_iff (D.mapsDisks g) p).2 hd, ?_⟩
    have h3 := k2 (fun n => pr hT (qq n) p) (pr hT q₀ p)
      ⟨p, hd, hpn, rfl, fun _ => p, tendsto_const_nhds, Eventually.of_forall fun _ => rfl⟩
    have h4 : F₀.φ (pr hT q₀ p) = D.𝒟.proj (gl q₀').toPlumbing (g.φ.φ p) :=
      (hg₀ _).trans (famIso_proj hT g hgq hd)
    rwa [h4] at h3
  -- the points of `Σ`
  have hoff : ∀ z ∈ D.stabSet, z ∉ D.𝒟.union := fun z hz =>
    disjoint_left.1 (D.disc_off z hz) (mem_chartDisc_self hz)
  have h1 : ∀ᶠ n in 𝒰, ∀ z ∈ D.stabSet, (F n).φ.φ (pr hT (qq n) z) = pr hT (qq' n) (g.φ.φ z) := by
    refine (D.stab.finite.eventually_all).2 fun z hz => ?_
    have hzn : z ∉ nodalPts α.dom := fun hn =>
      disjoint_left.1 (D.κ_special z hz) (D.κ_mem z hz) (Or.inr hn)
    have hgz : g.φ.φ z ∈ D.stabSet := D.stab.apply_mem g hz
    obtain ⟨hd', h3'⟩ := hg z (hoff z hz) hzn
    obtain ⟨pp', h2, h3⟩ := GluedLim.exists_lift (tendsto_gl hq') hd' h3'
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
    have a' : (F n).φ.φ (pr hT (qq n) z) = pr hT (qq' n) (pp' n) := a
    rw [a', eq_of_mem_slice (qq' n) hgz b ?_]
    rw [← fam_u_pr_disc hT _ hgz b, ← a', (F n).comm, fam_u_pr_disc hT _ hz (mem_chartDisc_self hz),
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
    refine Subtype.ext (iso_eq_of_eq_off_discs D.family.𝒟 fun p hp => ?_)
    have hpn : p ∉ nodalPts α.dom := fun hn => hp (SmallDiskStructure.mem_union.2
      ⟨⟨p, hn⟩, D.𝒟.mem ⟨p, hn⟩, by
        change ‖D.𝒟.chart ⟨p, hn⟩ p‖ ≤ 1
        rw [D.𝒟.zero ⟨p, hn⟩, norm_zero]; exact zero_le_one⟩)
    have hhp : h.1.φ p ∉ nodalPts α.dom := notMem_nodalPts_iso h.1 hpn
    have hhu : h.1.φ p ∉ D.𝒟.union := fun hu => hp (by
      obtain ⟨x, hx⟩ := SmallDiskStructure.mem_union.1 hu
      obtain ⟨y, rfl⟩ := nodalMap_surjective h.1 x
      exact SmallDiskStructure.mem_union.2 ⟨y, ((D.family.mapsDisks h).apply_mem_iff y).1 hx⟩)
    obtain ⟨hd1, c1⟩ := hg p hp hpn
    have hd2 := mem_dom_of_notMem_union (o := o) q₀' hhu
    have c2 : GluedLim D.𝒟 𝒰 (gl q₀').toPlumbing (fun n => (gl (qq' n)).toPlumbing)
        (fun n => (F n).φ.φ (pr hT (qq n) p)) (D.𝒟.proj (gl q₀').toPlumbing (h.1.φ p)) := by
      refine ⟨_, hd2, hhp, rfl, fun _ => h.1.φ p, tendsto_const_nhds, ?_⟩
      filter_upwards [h4] with n w using w.1 p (mem_dom_of_notMem_union _ hp)
    have e := gluedLim_unique (tendsto_gl hq') c1 c2
    refine ((SmallDiskStructure.proj_eq_iff hd1 hd2).1 e).resolve_right ?_
    rintro ⟨x, hr⟩
    obtain ⟨y, rfl⟩ := nodalMap_surjective g.φ x
    exact hp (SmallDiskStructure.mem_union.2 ⟨y,
      ((D.mapsDisks g).apply_mem_iff y).1 (SmallDiskStructure.disk_subset_cdisk _ _ hr.2.1)⟩)
  obtain ⟨n, hn⟩ := h4.exists
  refine hF n ⟨g, hn.2 g h5, fun ζ => ?_⟩
  refine iso_eq_famIso hT g _ (F n) (fun p hp => ?_) ζ
  rw [hn.1 p hp, ← h5]; rfl

lemma isoCanonical_zeroPar : IsoCanonical hT (zeroPar D o hβ) (zeroPar D o hβ) := by
  obtain ⟨O', -, h0, -, h⟩ := exists_open_full (D := D) (o := o) (hβ := hβ) hT
  exact h _ h0 _ h0

/-- **A parameter set of the uniformizing family which contains given parameters.**  Let `K ∋ 0` be a
compact `G`-invariant set of parameters such that all isomorphisms between members `α_q`, `q ∈ K`,
are canonical.  Then there is a parameter set of the uniformizing family which contains `K`. -/
theorem exists_uniformizingDomain_of_compact {K : Set (D.params o hβ)} (hK : IsCompact K)
    (h0 : zeroPar D o hβ ∈ K) (hinv : ∀ g : StableMap.Iso α α, ∀ q ∈ K, g • q ∈ K)
    (hcan : ∀ q ∈ K, ∀ q' ∈ K, IsoCanonical hT q q') :
    ∃ V : D.UniformizingDomain o hβ hT, ∀ q ∈ K, q.1 ∈ V.W := by
  have hfin := finite_stableMap_automorphisms le_rfl α
  obtain ⟨W, hW, h1, h2, h3⟩ := exists_invariant_open_prod
    (fun g : StableMap.Iso α α =>
      ((D.continuous_act g).comp continuous_subtype_val).subtype_mk _)
    (isOpen_isoCanonical (D := D) (o := o) (hβ := hβ) hT) hK hinv hcan
  exact ⟨⟨W, hW, h1 _ h0, fun g p hp hpW => h2 g ⟨p, hp⟩ hpW, h3⟩, h1⟩

end GoodData

end GWMemoir.General
