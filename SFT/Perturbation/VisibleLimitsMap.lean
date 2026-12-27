import SFT.Perturbation.VisibleLimitsPlane
import SFT.Building.LimitFloors

/-!
# Visible limits, 2: the limit map off the ends

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 10, 12.3 and §18.1.

For a sequence `f_n` of isomorphisms of domains along which the maps agree off the ends (`VisSeq`), the maps `f_n` converge near every point of `B` which is neither a node nor a puncture, to a point of `B'` of the same kind, and the limit is not constant. For the components which are not trivial cylinders this is
shown first. So every floor `e` of `B` has a partner, a floor `ν(e)` of `B'` at a bounded distance. Then the levels at points of trivial cylinders are bounded as well, and the points of `B'` with this property are no punctures.

* `VisSeq.not_near`: `f_n` does not collapse a neighbourhood of `q`.
* `VisSeq.exists_convTo`: convergence, with a limit which is not constant.
* **`VisSeq.exists_floors`**: the floors of `B` as floors of `B'`.
* **`VisSeq.exists_limit`**: the limit at all points which are neither nodes nor punctures.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {N : ℕ} {H : StableHamiltonian E Q N}

open BuildingData BuildingLim

variable {ι : Type} {𝒰 : Ultrafilter ι} {I I' : Type} [Finite I] [Finite I'] {X : I → NodalSurface 0} {X' : I' → NodalSurface 0}
  {𝒟 : ∀ c, SmallDiskStructure (X c)} {𝒟' : ∀ c, SmallDiskStructure (X' c)} {Z : ι → I → NodalSurface 0} {Z' : ι → I' → NodalSurface 0}
  {Φ : ∀ c, Degeneration 𝒰 (𝒟 c) fun n => Z n c} {Φ' : ∀ c, Degeneration 𝒰 (𝒟' c) fun n => Z' n c}
  {B : BuildingData H (NodedSurface.sigma X)} {B' : BuildingData H (NodedSurface.sigma X')}
  {Bn : ∀ n, BuildingData H (NodedSurface.sigma (Z n))} {Bn' : ∀ n, BuildingData H (NodedSurface.sigma (Z' n))}
  {κ : ℕ} {δ : OrbitsStar H → ℝ} {L : BuildingLim Φ B Bn} {L' : BuildingLim Φ' B' Bn'} {J : Type}

/-- Every family of points is near some point. -/
theorem exists_near {c : I} (Ψ : Degeneration 𝒰 (𝒟 c) fun n => Z n c) (t : ∀ n, (Z n c).S) : ∃ x, Near Ψ t x := by
  rcases Ψ.lim_or_esc' t with ⟨x, h⟩ | ⟨x, h⟩
  · exact ⟨x, Or.inl h⟩
  · exact ⟨x.1, Or.inr ⟨x.2, h⟩⟩

namespace VisSeq

variable (S : VisSeq κ δ L L' J) {j : J}

include S in
/-- Near every point there are points which are neither nodes nor special, on the same component. -/
theorem eventually_regular (q : (X (S.p j)).S) :
    ∀ᶠ y in 𝓝[≠] q, y ≠ q ∧ y ∉ General.nodalPts (X (S.p j)) ∧ inc X (S.p j) y ∉ B.punct ∧ inc X (S.p j) y ∉ B.free ∧ B.floor (inc X (S.p j) y) = B.floor (inc X (S.p j) q) ∧
      inc X (S.p j) y ∈ connectedComponent (inc X (S.p j) q) := by
  have hc : Tendsto (inc X (S.p j)) (𝓝[≠] q) (𝓝[≠] (inc X (S.p j) q)) :=
    ((continuous_sigmaMk (σ := fun c => (X c).S) (i := S.p j)).continuousAt (x := q)).continuousWithinAt.tendsto_nhdsWithin fun y hy h => hy (inc_injective X _ h)
  have : LocallyConnectedSpace (NodedSurface.sigma X).S := ChartedSpace.locallyConnectedSpace E2 _
  have h1 : ∀ᶠ y in 𝓝[≠] (inc X (S.p j) q), y ∉ B.free := by
    have h2 : ∀ᶠ y in 𝓝 (inc X (S.p j) q), y ∉ B.free \ {inc X (S.p j) q} := (S.finite_free.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with y a b h using a ⟨h, b⟩
  have h3 : ∀ᶠ y in 𝓝[≠] (inc X (S.p j) q), y ∈ connectedComponent (inc X (S.p j) q) := nhdsWithin_le_nhds (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
  filter_upwards [hc.eventually (S.isBuilding.eventually_punct _), hc.eventually h1, hc.eventually h3, self_mem_nhdsWithin] with y a b c d
  exact ⟨d, fun h => a.2.1 (nodal_piece.2 h), a.1, b, a.2.2, c⟩

variable [T2Space Q] [CompactSpace Q]
include S

/-- **`φ_n` does not collapse a neighbourhood of `q` to `x'`**, if the component of `q` is not a trivial cylinder, or if `x'` is not a puncture. -/
theorem not_near {q : (X (S.p j)).S} (hq : q ∉ General.nodalPts (X (S.p j))) (hqp : inc X (S.p j) q ∉ B.punct) {x' : (X' (S.p' j)).S}
    (h : ∀ᶠ p in 𝓝 q, ∀ t, (Φ (S.p j)).Lim t p → Near (Φ' (S.p' j)) (fun n => (S.φ n j).φ (t n)) x') (ho : ¬ B.IsTrivialCyl (inc X (S.p j) q) ∨ inc X' (S.p' j) x' ∉ B'.punct) : False := by
  by_cases hx' : IsEndPt B' (S.p' j) x'
  · obtain ⟨θ, hθ, hW⟩ := L'.endCoord S.isBuilding'.isShape S.finite_free' hx'
    have hev : ∀ᶠ p in 𝓝 q, p ∉ General.nodalPts (X (S.p j)) ∧ inc X (S.p j) p ∉ B.punct :=
      Filter.Eventually.and ((finite_nodalPts _).isClosed.isOpen_compl.mem_nhds hq)
        ((continuous_sigmaMk (σ := fun c => (X c).S) (i := S.p j)).continuousAt.eventually (S.isBuilding.finite_punct.isClosed.isOpen_compl.mem_nhds hqp))
    obtain ⟨h1, h2⟩ := S.isTrivialCyl_of_near hq hqp hW (by
      filter_upwards [h, hev] with p k1 k2 t ht
      refine ⟨k1 t ht, L'.near_ne_zero hx' (k1 t ht) ?_ ?_⟩
      · filter_upwards [lim_notMem_nodal ht] with n k k' using k ((mem_nodalPts_iso (S.φ n j)).1 k')
      · filter_upwards [L.near_notMem_punct k2.2 (Or.inl ht)] with n k k'
        refine k ((S.punct_φ n _).1 (k'.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inl (Or.inl h))))
    exact ho.elim (fun ho => ho h1) fun ho => h2 (hθ ho)
  · have hxn : x' ∉ General.nodalPts (X' (S.p' j)) := fun h => hx' (Or.inl h)
    have hxp : inc X' (S.p' j) x' ∉ B'.punct := fun h => hx' (IsEndPt.of_punct h)
    have hq0 := (Φ (S.p j)).lim_coord_self hq
    -- the zero of the coordinates at `x'`
    obtain ⟨b, hb, hbf, hb'⟩ : ∃ b : ∀ n, (Z' n (S.p' j)).S, (Φ' (S.p' j)).Lim b x' ∧ (inc X' (S.p' j) x' ∈ B'.free → ∀ᶠ n in 𝒰, b n = L'.tr n (S.p' j) x') ∧
        ∀ p, p ≠ q → inc X (S.p j) p ∉ B.free → ∀ t, (Φ (S.p j)).Lim t p → ¬ ∀ᶠ n in 𝒰, (S.φ n j).φ (t n) = b n := by
      by_cases hf : inc X' (S.p' j) x' ∈ B'.free
      · refine ⟨fun n => L'.tr n (S.p' j) x', L'.tr_lim _ _ hf, fun _ => Eventually.of_forall fun _ => rfl, fun p _ hpf t ht h1 => ?_⟩
        have h2 : ∀ n, inc (Z' n) (S.p' j) (L'.tr n (S.p' j) x') ∈ (Bn' n).free := fun n =>
          hf.imp (Or.imp (fun h => (L'.neg_iff n _ _).2 ⟨_, h, rfl⟩) fun h => (L'.mark_iff n _ _).2 ⟨_, h, rfl⟩) fun h => (L'.pos_iff n _ _).2 ⟨_, h, rfl⟩
        obtain ⟨z, hz, h3, -⟩ := L.free_const S.finite_free (t := t) (h1.mono fun n k => (S.free_φ n _).1 (k ▸ h2 n))
        exact hpf ((Φ (S.p j)).lim_unique h3 ht ▸ hz)
      · refine ⟨fun n => (S.φ n j).φ (((Φ (S.p j)).coords q n).symm 0), (h.self_of_nhds _ hq0).lim hxn, fun h => absurd h hf, fun p hpq _ t ht h1 => ?_⟩
        exact hpq ((Φ (S.p j)).lim_unique ht ((Φ (S.p j)).lim_congr hq0 (h1.mono fun n k => ((S.φ n j).φ.injective k).symm)))
    have hW := L'.midCoord S.finite_free' hxn hxp hb hbf
    -- another point near `q`
    have : (𝓝[≠] q).NeBot := neBot_punctured q
    obtain ⟨q₂, k1, k2, k3, k4, k5, -, k6⟩ := (Filter.Eventually.and (nhdsWithin_le_nhds (eventually_eventually_nhds.2 h)) (S.eventually_regular q)).exists
    have hev : ∀ᶠ p in 𝓝 q₂, p ≠ q ∧ inc X (S.p j) p ∉ B.free :=
      Filter.Eventually.and (isOpen_ne.mem_nhds k2)
        ((continuous_sigmaMk (σ := fun c => (X c).S) (i := S.p j)).continuousAt.eventually (S.finite_free.isClosed.isOpen_compl.mem_nhds k5))
    obtain ⟨-, h2⟩ := S.isTrivialCyl_of_near k3 k4 hW (by
      filter_upwards [k1, hev] with p a1 a2 t ht
      refine ⟨a1 t ht, ?_⟩
      by_contra hcon
      have h3 := (Ultrafilter.eventually_not.2 hcon).mono fun n h => not_not.1 h
      refine hb' p a2.1 a2.2 t ht ?_
      obtain ⟨m1, m2, m3, m4⟩ := (Φ' (S.p' j)).coord_hol x' hxn
      have hs0 : ((Φ' (S.p' j)).coord x').symm 0 = x' := by rw [← m3, ((Φ' (S.p' j)).coord x').left_inv m2]
      filter_upwards [h3, ((Φ' (S.p' j)).coords_lim x' hxn 0 (mem_ball_self one_pos) _ (hs0.symm ▸ (a1 t ht).lim hxn)).1,
        ((Φ' (S.p' j)).coords_lim x' hxn 0 (mem_ball_self one_pos) _ (hs0.symm ▸ hb)).1] with n c1 c2 c3
      exact ((Φ' (S.p' j)).coords x' n).injOn c2 c3 (sub_eq_zero.1 c1))
    exact h2 rfl

/-- **The maps `φ_n` converge near `q`** to a map which is not constant, and `lim φ_n(q)` is not a puncture. For a trivial cylinder it is assumed that the images of `q` are not near a puncture. -/
theorem exists_convTo {q : (X (S.p j)).S} (hq : q ∉ General.nodalPts (X (S.p j))) (hqp : inc X (S.p j) q ∉ B.punct)
    (ht : B.IsTrivialCyl (inc X (S.p j) q) → ∀ t x', (Φ (S.p j)).Lim t q → Near (Φ' (S.p' j)) (fun n => (S.φ n j).φ (t n)) x' → inc X' (S.p' j) x' ∉ B'.punct) :
    ∃ r > 0, r ≤ 1 ∧ ∃ h : ℂ → (X' (S.p' j)).S, (S.Ψ' j).ConvTo (isoRead (S.Ψ j) (fun n => S.ψ n j) q) h (ball 0 r) ∧ inc X' (S.p' j) (h 0) ∉ B'.punct ∧ ¬ Degeneration.LocalConst h 0 := by
  obtain ⟨m1, m2, m3, m4⟩ := (Φ (S.p j)).coord_hol q hq
  have hs0 : ((Φ (S.p j)).coord q).symm 0 = q := by rw [← m3, ((Φ (S.p j)).coord q).left_inv m2]
  have hq0 := (Φ (S.p j)).lim_coord_self hq
  -- from discs in the coordinate to neighbourhoods
  have hnb : ∀ {r : ℝ}, 0 < r → r ≤ 1 → ∀ (A : ∀ p, (∀ n, (Z' n (S.p' j)).S) → Prop) (_ : ∀ p t t', A p t → (∀ᶠ n in 𝒰, t n = t' n) → A p t'),
      (∀ z ∈ ball (0 : ℂ) r, ∀ ζ : ι → ℂ, Tendsto ζ 𝒰 (𝓝 z) → A z fun n => (S.φ n j).φ (((Φ (S.p j)).coords q n).symm (ζ n))) →
      ∀ᶠ p in 𝓝 q, ∀ t, (Φ (S.p j)).Lim t p → A ((Φ (S.p j)).coord q p) fun n => (S.φ n j).φ (t n) := fun {r} hr hr1 A hA h => by
    have h1 : ∀ᶠ p in 𝓝 q, p ∈ ((Φ (S.p j)).coord q).source ∧ (Φ (S.p j)).coord q p ∈ ball (0 : ℂ) r :=
      Filter.Eventually.and (((Φ (S.p j)).coord q).open_source.mem_nhds m2)
        ((((Φ (S.p j)).coord q).continuousAt m2).eventually (isOpen_ball.mem_nhds (by rw [m3]; exact mem_ball_self hr)))
    filter_upwards [h1] with p hp t htp
    obtain ⟨h2, h3⟩ := (Φ (S.p j)).coords_lim q hq _ (ball_subset_ball hr1 hp.2) t (by rwa [((Φ (S.p j)).coord q).left_inv hp.1])
    refine hA _ _ _ (h _ hp.2 _ h3) (h2.mono fun n k => ?_)
    rw [((Φ (S.p j)).coords q n).left_inv k]
  obtain ⟨r, hr, ⟨h, hh⟩ | ⟨x', hx'⟩⟩ := S.alternative hq hqp
  swap
  · have h1 := hnb (lt_min hr one_pos) (min_le_right _ _) (fun _ t => Near (Φ' (S.p' j)) t x'.1) (fun _ _ _ h h' => h.congr h') fun z hz ζ hζ => Or.inr ⟨x'.2, hx' z (ball_subset_ball (min_le_left _ _) hz) ζ hζ⟩
    refine (S.not_near hq hqp h1 ?_).elim
    by_cases htr : B.IsTrivialCyl (inc X (S.p j) q)
    · exact Or.inr (ht htr _ x'.1 hq0 (h1.self_of_nhds _ hq0))
    · exact Or.inl htr
  have hh' := hh.mono (ball_subset_ball (min_le_left r 1))
  have hr0 : 0 < min r 1 := lt_min hr one_pos
  have h0 := mem_ball_self (x := (0 : ℂ)) hr0
  have hL0 : (Φ' (S.p' j)).Lim (fun n => (S.φ n j).φ (((Φ (S.p j)).coords q n).symm 0)) (h 0) := (hh' 0 h0).2 _ tendsto_const_nhds
  have hor : ¬ B.IsTrivialCyl (inc X (S.p j) q) ∨ inc X' (S.p' j) (h 0) ∉ B'.punct := by
    by_cases htr : B.IsTrivialCyl (inc X (S.p j) q)
    · exact Or.inr (ht htr _ _ hq0 (Or.inl hL0))
    · exact Or.inl htr
  -- the limit is not constant
  have hnc : ¬ Degeneration.LocalConst h 0 := fun hc => by
    obtain ⟨r', hr', h1⟩ := Metric.eventually_nhds_iff_ball.1 hc
    refine S.not_near hq hqp (hnb (lt_min hr0 hr') ((min_le_left _ _).trans (min_le_right _ _)) (fun _ t => Near (Φ' (S.p' j)) t (h 0)) (fun _ _ _ h h' => h.congr h') fun z hz ζ hζ => Or.inl ?_) hor
    rw [← h1 z (ball_subset_ball (min_le_right _ _) hz)]
    exact (hh' z (ball_subset_ball (min_le_left _ _) hz)).2 ζ hζ
  refine ⟨min r 1, hr0, min_le_right _ _, h, hh', fun hp => ?_, hnc⟩
  have hn : h 0 ∉ General.nodalPts (X' (S.p' j)) := (Φ' (S.p' j)).lim_notMem hL0
  have hf : inc X' (S.p' j) (h 0) ∈ B'.neg ∪ B'.pos := (IsEndPt.of_punct hp).resolve_left hn
  have hfree : inc X' (S.p' j) (h 0) ∈ B'.free := hf.elim (fun h => Or.inl (Or.inl h)) Or.inr
  -- the puncture of `B'_n` is the image of a point near `q`
  obtain ⟨ζ, hζ, h1⟩ := (S.Ψ' j).exists_seq_eq hr0 (by
    filter_upwards [(S.Ψ j).coords_hol q hq] with n k z hz
    exact HolInto.comp_iso (HolInto.of_chart k.1 analyticAt_id (k.2 (ball_subset_ball (min_le_right _ _) hz))) (S.ψ n j)) hh' hnc
    (t := fun n => L'.tr n (S.p' j) (h 0)) (L'.tr_lim _ _ hfree)
  have h2 : ∀ n, inc (Z' n) (S.p' j) (L'.tr n (S.p' j) (h 0)) ∈ (Bn' n).punct := fun n =>
    hf.elim (fun h => Or.inr (Or.inl ((L'.neg_iff n _ _).2 ⟨_, h, rfl⟩))) fun h => Or.inl (Or.inl ((L'.pos_iff n _ _).2 ⟨_, h, rfl⟩))
  have h3 : ∀ᶠ n in 𝒰, inc (Z n) (S.p j) (((Φ (S.p j)).coords q n).symm (ζ n)) ∈ (Bn n).punct := by
    filter_upwards [h1] with n k
    exact (S.punct_φ n _).1 (by rw [show (S.φ n j).φ (((Φ (S.p j)).coords q n).symm (ζ n)) = _ from k]; exact h2 n)
  have h4 := (Φ (S.p j)).lim_coords q hq 0 (mem_ball_self one_pos) ζ hζ
  rw [hs0] at h4
  obtain ⟨n, k1, k2⟩ := ((L.near_notMem_punct hqp (Or.inl h4)).and h3).exists
  exact k1 k2

omit [T2Space Q] [CompactSpace Q] in
/-- **Points of `B'` near which the levels are bounded are no punctures.** -/
theorem notMem_punct_of_level {t : ∀ n, (Z' n (S.p' j)).S} {x' : (X' (S.p' j)).S} (ht : Near (Φ' (S.p' j)) t x') {e : ℕ} (he : e ≤ B'.top) (hp : ∀ᶠ n in 𝒰, inc (Z' n) (S.p' j) (t n) ∉ (Bn' n).punct)
    (hf : ∀ᶠ n in 𝒰, (Bn' n).floor (inc (Z' n) (S.p' j) (t n)) = L'.g e) {α : ℝ} (ha : Tendsto (fun n => (Bn' n).a (inc (Z' n) (S.p' j) (t n)) - L'.s e n) 𝒰 (𝓝 α)) : inc X' (S.p' j) x' ∉ B'.punct := fun hx => by
  have hB' := S.isBuilding'.isShape
  have h1 := L'.tendsto_lev (l := L'.s e) (d := 0) hB' S.isShape' he (by simp only [sub_self]; exact tendsto_const_nhds) ht
  have h2 : Tendsto (fun n => (Bn' n).lev (L'.g e) (L'.s e n) (inc (Z' n) (S.p' j) (t n))) 𝒰 (𝓝 (Real.sigmoid α)) := by
    refine (analyticAt_sigmoid.continuousAt.tendsto.comp ha).congr' ?_
    filter_upwards [hp, hf] with n k1 k2 using (lev_of_eq k2 k1).symm
  have h3 := tendsto_nhds_unique h1 h2
  have h4 : Real.sigmoid α ∈ Ioo (0 : ℝ) 1 := ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩
  rw [← h3] at h4
  exact ((lev_mem_Ioo hB').1 h4).2 hx

/-- From the local limits to limits of points. -/
theorem lim_of_convTo {q : (X (S.p j)).S} (hq : q ∉ General.nodalPts (X (S.p j))) {r : ℝ} {h : ℂ → (X' (S.p' j)).S}
    (hh : (S.Ψ' j).ConvTo (isoRead (S.Ψ j) (fun n => S.ψ n j) q) h (ball 0 r)) {p : (X (S.p j)).S} (hp : p ∈ ((Φ (S.p j)).coord q).source) (hpr : (Φ (S.p j)).coord q p ∈ ball (0 : ℂ) r) (hr1 : r ≤ 1)
    {t : ∀ n, (Z n (S.p j)).S} (ht : (Φ (S.p j)).Lim t p) : (Φ' (S.p' j)).Lim (fun n => (S.φ n j).φ (t n)) (h ((Φ (S.p j)).coord q p)) := by
  obtain ⟨h1, h2⟩ := (Φ (S.p j)).coords_lim q hq _ (ball_subset_ball hr1 hpr) t (by rwa [((Φ (S.p j)).coord q).left_inv hp])
  refine (Φ' (S.p' j)).lim_congr ((hh _ hpr).2 _ h2) ?_
  filter_upwards [h1] with n k1
  rw [isoRead_eq, ((Φ (S.p j)).coords q n).left_inv k1]

/-- The floors and the levels at a point `q` and at its limit. -/
theorem levels_of_lim {q : (X (S.p j)).S} (hqp : inc X (S.p j) q ∉ B.punct) {q' : (X' (S.p' j)).S} (hq' : inc X' (S.p' j) q' ∉ B'.punct) {t : ∀ n, (Z n (S.p j)).S} (ht : Near (Φ (S.p j)) t q)
    (ht' : Near (Φ' (S.p' j)) (fun n => (S.φ n j).φ (t n)) q') : L'.g (B'.floor (inc X' (S.p' j) q')) = L.g (B.floor (inc X (S.p j) q)) ∧
      Tendsto (fun n => L.s (B.floor (inc X (S.p j) q)) n + S.shift n (L.g (B.floor (inc X (S.p j) q))) - L'.s (B'.floor (inc X' (S.p' j) q')) n) 𝒰 (𝓝 (B'.a (inc X' (S.p' j) q') - B.a (inc X (S.p j) q))) := by
  have h3 := L.floor_near _ _ q ht
  have h4 := L'.floor_near _ _ q' ht'
  constructor
  · obtain ⟨n, k1, k2⟩ := (h3.and h4).exists
    rw [← k1, ← k2]; exact S.floor_φ n _
  · exact ((L'.a_near _ _ q' hq' ht').sub (S.tendsto_a hqp ht)).congr fun n => by ring

/-- Every floor contains a point which is not special, on a component which is not a trivial cylinder. -/
theorem exists_point {e : ℕ} (he : e ≤ B.top) : ∃ j, ∃ q : (X (S.p j)).S, q ∉ General.nodalPts (X (S.p j)) ∧ inc X (S.p j) q ∉ B.punct ∧
    ¬ B.IsTrivialCyl (inc X (S.p j) q) ∧ B.floor (inc X (S.p j) q) = e := by
  obtain ⟨⟨c, x⟩, hx, ht⟩ := S.isBuilding.nontrivial e he
  obtain ⟨j, rfl⟩ := S.p.surjective c
  have : (𝓝[≠] x).NeBot := neBot_punctured x
  obtain ⟨y, -, k1, k2, -, k3, k4⟩ := (S.eventually_regular (j := j) x).exists
  exact ⟨j, y, k1, k2, fun h => ht (h.of_mem ((connectedComponent_eq k4) ▸ mem_connectedComponent)), k3.trans hx⟩

/-- **The floor `e` of `B` is at a bounded distance to a floor `ν(e)` of `B'`**, and `ν` is strictly increasing. -/
theorem exists_floors : ∃ (ν : ℕ → ℕ) (d : ℕ → ℝ), (∀ e ≤ B.top, ν e ≤ B'.top) ∧ (∀ e f, e < f → f ≤ B.top → ν e < ν f) ∧
    ∀ e ≤ B.top, L'.g (ν e) = L.g e ∧ Tendsto (fun n => L.s e n + S.shift n (L.g e) - L'.s (ν e) n) 𝒰 (𝓝 (d e)) := by
  have key : ∀ e ≤ B.top, ∃ e' ≤ B'.top, L'.g e' = L.g e ∧ ∃ d, Tendsto (fun n => L.s e n + S.shift n (L.g e) - L'.s e' n) 𝒰 (𝓝 d) := fun e he => by
    obtain ⟨j, q, hq, hqp, ht, rfl⟩ := S.exists_point he
    obtain ⟨r, hr, hr1, h, hh, h1, -⟩ := S.exists_convTo hq hqp fun h => absurd h ht
    obtain ⟨m1, m2, m3, m4⟩ := (Φ (S.p j)).coord_hol q hq
    have h2 := S.lim_of_convTo hq hh m2 (by rw [m3]; exact mem_ball_self hr) hr1 ((Φ (S.p j)).lim_coord_self hq)
    rw [m3] at h2
    obtain ⟨h3, h4⟩ := S.levels_of_lim hqp h1 (Or.inl ((Φ (S.p j)).lim_coord_self hq)) (Or.inl h2)
    exact ⟨_, S.isBuilding'.floor_le _, h3, _, h4⟩
  choose! ν h1 h2 d h3 using key
  refine ⟨ν, d, h1, fun e f hef hf => ?_, fun e he => ⟨h2 e he, h3 e he⟩⟩
  have he : e ≤ B.top := hef.le.trans hf
  by_contra hcon
  push Not at hcon
  have h4 := L'.g_mono hcon (h1 e he)
  rw [h2 e he, h2 f hf] at h4
  have h5 : L.g e = L.g f := le_antisymm (L.g_mono hef.le hf) h4
  have hd := h3 e he
  have hd' := h3 f hf
  -- the levels `s'` move apart in the order of `s`
  have h6 : Tendsto (fun n => L'.s (ν f) n - L'.s (ν e) n) 𝒰 atTop := by
    refine ((L.s_tendsto hef hf h5).atTop_add (hd.sub hd')).congr fun n => ?_
    rw [h5]; ring
  rcases hcon.eq_or_lt with h7 | h7
  · rw [h7] at h6
    simp only [sub_self] at h6
    exact not_tendsto_atTop_of_tendsto_nhds tendsto_const_nhds h6
  · have h8 := L'.s_tendsto h7 (h1 e he) (by rw [h2 f hf, h2 e he, h5])
    have h9 := h6.atTop_add_atTop h8
    exact not_tendsto_atTop_of_tendsto_nhds (tendsto_const_nhds (x := (0 : ℝ))) (h9.congr fun n => by ring)

/-- Images of points at a bounded level are not near a puncture. -/
theorem notMem_punct {q : (X (S.p j)).S} (hqp : inc X (S.p j) q ∉ B.punct) {t : ∀ n, (Z n (S.p j)).S} (ht : Near (Φ (S.p j)) t q) {x' : (X' (S.p' j)).S}
    (ht' : Near (Φ' (S.p' j)) (fun n => (S.φ n j).φ (t n)) x') : inc X' (S.p' j) x' ∉ B'.punct := by
  obtain ⟨ν, d, h1, -, h2⟩ := S.exists_floors
  have he := S.isBuilding.floor_le (inc X (S.p j) q)
  obtain ⟨h3, h4⟩ := h2 _ he
  refine S.notMem_punct_of_level ht' (h1 _ he) ?_ ?_ (((S.tendsto_a hqp ht).add h4).congr fun n => by ring)
  · filter_upwards [L.near_notMem_punct hqp ht] with n k k' using k ((S.punct_φ n _).1 k')
  · filter_upwards [L.floor_near _ _ q ht] with n k
    rw [S.floor_φ, k, h3]

/-- **The maps `φ_n` converge near every point `q` which is neither a node nor a puncture**, to a map which is not constant. -/
theorem exists_limit {q : (X (S.p j)).S} (hq : q ∉ General.nodalPts (X (S.p j))) (hqp : inc X (S.p j) q ∉ B.punct) :
    ∃ r > 0, r ≤ 1 ∧ ∃ h : ℂ → (X' (S.p' j)).S, (S.Ψ' j).ConvTo (isoRead (S.Ψ j) (fun n => S.ψ n j) q) h (ball 0 r) ∧ inc X' (S.p' j) (h 0) ∉ B'.punct ∧ ¬ Degeneration.LocalConst h 0 :=
  S.exists_convTo hq hqp fun _ _ _ ht ht' => S.notMem_punct hqp (Or.inl ht) ht'

end VisSeq

end SFT
