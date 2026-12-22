import GWMemoir.P1Sol6

/-!
# A holomorphic map with one simple preimage of a value is injective

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.3 (p. 8).  Let
`u : S → S²` be holomorphic and not constant on the component `C` of `x`.

* `p1utTwo`: the set of the values taken at two different points of `C`; it is open
  (`p1ut_two_open`);
* `p1ut_two_away`: it stays away from a value with one preimage at which `du` is injective;
* **`p1ut_injOn`**: if there is such a value, then `u` is injective on `C`.  The complement of the
  finitely many critical values and of a point is connected and dense, and in it `p1utTwo` is open
  and closed.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

variable {m : ℕ} {X : NodalSurface m} {u : X.S → S2} {x : X.S}

/-- The values taken at two different points of the component of `x`. -/
def p1utTwo (X : NodalSurface m) (u : X.S → S2) (x : X.S) : Set S2 :=
  {q | ∃ y ∈ connectedComponent x, ∃ y' ∈ connectedComponent x, y ≠ y' ∧ u y = q ∧ u y' = q}

lemma p1ut_comp_open (X : NodalSurface m) (x : X.S) : IsOpen (connectedComponent x) := by
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  exact isOpen_connectedComponent

/-- The set of values taken twice is open. -/
theorem p1ut_two_open (h : ∀ y ∈ connectedComponent x, P1soNC X u y) :
    IsOpen (p1utTwo X u x) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro q ⟨y, hy, y', hy', hne, h1, h2⟩
  obtain ⟨A, B, hA, hB, hyA, hyB, hAB⟩ := t2_separation hne
  have hC := p1ut_comp_open X x
  have h3 : u '' (A ∩ connectedComponent x) ∈ 𝓝 q := by
    rw [← h1]
    exact (h y hy).opn (image_mem_map ((hA.inter hC).mem_nhds ⟨hyA, hy⟩))
  have h4 : u '' (B ∩ connectedComponent x) ∈ 𝓝 q := by
    rw [← h2]
    exact (h y' hy').opn (image_mem_map ((hB.inter hC).mem_nhds ⟨hyB, hy'⟩))
  filter_upwards [h3, h4] with r hr hr'
  obtain ⟨z, hz, hzr⟩ := hr
  obtain ⟨z', hz', hzr'⟩ := hr'
  exact ⟨z, hz.2, z', hz'.2, hAB.ne_of_mem hz.1 hz'.1, hzr, hzr'⟩

/-- Near a value with one preimage, at which the differential is injective, no value is taken
twice. -/
theorem p1ut_two_away (hu : P1soHol X u) {y : X.S}
    (hone : ∀ z ∈ connectedComponent x, u z = u y → z = y) (hi : Injective (p1soDu X u y)) :
    ∀ᶠ q in 𝓝 (u y), q ∉ p1utTwo X u x := by
  obtain ⟨U, hU, hyU, hUi⟩ := p1so_local_inj hu hi
  have hK : IsCompact (connectedComponent x \ U) :=
    isClosed_connectedComponent.isCompact.diff hU
  have hcl : IsClosed (u '' (connectedComponent x \ U)) := (hK.image hu.continuous).isClosed
  have hn : u y ∉ u '' (connectedComponent x \ U) := by
    rintro ⟨z, hz, hzy⟩
    exact hz.2 (by rw [hone z hz.1 hzy]; exact hyU)
  filter_upwards [hcl.isOpen_compl.mem_nhds hn] with q hq
  rintro ⟨z, hz, z', hz', hne, h1, h2⟩
  have h3 : ∀ w ∈ connectedComponent x, u w = q → w ∈ U := fun w hw hwq => by
    by_contra hwU
    exact hq ⟨w, ⟨hw, hwU⟩, hwq⟩
  exact hne (hUi (h3 z hz h1) (h3 z' hz' h2) (h1.trans h2.symm))

/-- The complement of a finite set in `S²` is dense. -/
lemma p1ut_dense {E : Set S2} (hE : E.Finite) : Dense Eᶜ := by
  have : ∀ q : S2, (𝓝[≠] q).NeBot := fun q => p1so_neBot sphere3 q
  have h := (dense_univ (X := S2)).sdiff_finite hE
  rwa [← compl_eq_univ_sdiff] at h

/-- The complement in `S²` of the point `e₂` and of finitely many points is connected. -/
lemma p1ut_preconnected {E : Set S2} (hE : E.Finite) : IsPreconnected (insert (pt 2) E)ᶜ := by
  set τ := (holChart 1 (by norm_num)).symm with hτ
  have hinj : Injective τ := fun a b hab => by
    have := congrArg (holChart 1 (by norm_num)) hab
    rwa [hτ, holChart_holChart_symm, holChart_holChart_symm] at this
  have h1 : (τ ⁻¹' E).Finite := hE.preimage hinj.injOn
  have h2 : IsPreconnected (τ ⁻¹' E)ᶜ :=
    (h1.countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected
  have hc : Continuous τ := (contMDiff_holChart_symm 1 (by norm_num)).continuous
  have h3 : (insert (pt 2) E)ᶜ = τ '' (τ ⁻¹' E)ᶜ := by
    ext q
    constructor
    · intro hq
      rw [mem_compl_iff, mem_insert_iff, not_or] at hq
      have h4 : τ (holChart 1 (by norm_num) q) = q :=
        (holChart 1 (by norm_num)).left_inv (p1cls_mem_source_one hq.1)
      exact ⟨holChart 1 (by norm_num) q, by rw [mem_compl_iff, mem_preimage, h4]; exact hq.2, h4⟩
    · rintro ⟨z, hz, rfl⟩
      rw [mem_compl_iff, mem_insert_iff, not_or]
      refine ⟨fun h => ?_, hz⟩
      have h4 : τ z ∈ (holChart 1 (by norm_num)).source := holChart_symm_mem 1 _ z
      rw [h, p1cls_mem_source] at h4
      exact h4 (by simp [pt])
  rw [h3]
  exact h2.image _ hc.continuousOn

/-- **A holomorphic map, not constant on `C`, with a value that has one preimage in `C`, at which
the differential is injective, is injective on `C`.** -/
theorem p1ut_injOn (hu : P1soHol X u) (h : ∀ y ∈ connectedComponent x, P1soNC X u y) {p : X.S}
    (hone : ∀ z ∈ connectedComponent x, u z = u p → z = p)
    (hi : Injective (p1soDu X u p)) : InjOn u (connectedComponent x) := by
  have hK : IsCompact (connectedComponent x) := isClosed_connectedComponent.isCompact
  set E : Set S2 := u '' (connectedComponent x ∩ {y | ¬Injective (p1soDu X u y)}) with hE
  have hEf : E.Finite := (p1so_crit_finite hK h).image u
  set B : Set S2 := (insert (pt 2) E)ᶜ with hB
  have hBd : Dense B := p1ut_dense (hEf.insert _)
  have hTo := p1ut_two_open h
  -- the values taken twice are not in `B`
  have hTB : ¬(B ∩ p1utTwo X u x).Nonempty := by
    intro hne
    have h1 : B ⊆ p1utTwo X u x := by
      refine (p1ut_preconnected hEf).subset_of_closure_inter_subset hTo hne ?_
      rintro q ⟨hq, hqB⟩
      by_contra hqT
      obtain ⟨y, hy, rfl⟩ : q ∈ u '' connectedComponent x := by rw [p1so_surj hu x h]; trivial
      have h2 : Injective (p1soDu X u y) := by
        by_contra hcr
        exact hqB (mem_insert_of_mem _ ⟨y, ⟨hy, hcr⟩, rfl⟩)
      have h3 := p1ut_two_away hu (x := x) (y := y) (fun z hz hzy => by
        by_contra hzne
        exact hqT ⟨z, hz, y, hy, hzne, hzy, rfl⟩) h2
      obtain ⟨r, hr, hr'⟩ := mem_closure_iff_nhds.1 hq _ h3
      exact hr hr'
    obtain ⟨O, hO, hOo, hpO⟩ := _root_.eventually_nhds_iff.1 (p1ut_two_away hu hone hi)
    obtain ⟨r, hr, hr'⟩ := hBd.inter_open_nonempty O hOo ⟨_, hpO⟩
    exact hO r hr (h1 hr')
  intro y hy y' hy' hyy
  by_contra hne
  obtain ⟨r, hr, hr'⟩ := hBd.inter_open_nonempty _ hTo ⟨u y', y, hy, y', hy', hne, hyy, rfl⟩
  exact hTB ⟨r, hr', hr⟩

end GWMemoir
