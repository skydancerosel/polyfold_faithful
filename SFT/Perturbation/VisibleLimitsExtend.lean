import SFT.Perturbation.VisibleLimitsGlobal

/-!
# Visible limits, 4: extension over the nodes and the punctures

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 10, 12.3 and §18.1.

A homeomorphism between the complement of a finite set in a compact surface `A` and an open and closed part of the complement of a finite set in a compact surface `A'` extends to an embedding of `A` onto an open and closed subset of `A'`.

* `PuncturedNhds`: small neighbourhoods stay connected if the point is removed; `puncturedNhds_surface`.
* `exists_tendsto_of_leaves`: a map from a punctured neighbourhood which leaves all compact sets off a finite set has a limit.
* **`exists_embedding_extension`**: the extension.
* **`VisSeq.exists_ext`**: the limit of the maps of a `VisSeq` extends to a holomorphic embedding of the piece, with open and closed image, which maps the nodes and punctures to nodes and punctures and the other points to other points.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

/-! ## 1. Topology -/

section Top

variable {A A' : Type*} [TopologicalSpace A] [TopologicalSpace A']

/-- **Small neighbourhoods stay connected if the point is removed**, and no point is isolated. -/
def PuncturedNhds (A : Type*) [TopologicalSpace A] : Prop :=
  ∀ q : A, (𝓝[≠] q).NeBot ∧ ∀ U ∈ 𝓝 q, ∃ U' ⊆ U, U' ∈ 𝓝 q ∧ IsPreconnected (U' \ {q})

/-- **The limit at a puncture**: `F` is defined near `q`, off `q`, and leaves every compact set which does not meet the finite set `S'`. Then `F` converges to a point of `S'`. -/
theorem exists_tendsto_of_leaves [T2Space A'] [CompactSpace A'] (hA : PuncturedNhds A) {q : A} {V : Set A} (hV : V ∈ 𝓝[≠] q) {F : A → A'} (hF : ContinuousOn F V) {S' : Set A'} (hS' : S'.Finite)
    (hC : ∀ C : Set A', IsCompact C → Disjoint C S' → ∀ᶠ y in 𝓝[≠] q, F y ∉ C) : ∃ s ∈ S', Tendsto F (𝓝[≠] q) (𝓝 s) := by
  obtain ⟨O, hO, hdis⟩ := hS'.t2_separation
  obtain ⟨hne, hbas⟩ := hA q
  have key : ∀ O' : A' → Set A', (∀ s ∈ S', s ∈ O' s ∧ IsOpen (O' s)) → ∀ᶠ y in 𝓝[≠] q, F y ∈ ⋃ s ∈ S', O' s := fun O' h => by
    have ho : IsOpen (⋃ s ∈ S', O' s) := isOpen_biUnion fun s hs => (h s hs).2
    refine (hC _ ho.isClosed_compl.isCompact (disjoint_left.2 fun s h1 hs => h1 (mem_biUnion hs (h s hs).1))).mono fun y h => not_not.1 h
  -- the image of a punctured neighbourhood lies in one of the sets `O_s`
  have h1 := Filter.Eventually.and (key O fun s _ => hO s) hV
  rw [eventually_nhdsWithin_iff] at h1
  obtain ⟨U', hU', hU'q, hpc⟩ := hbas _ h1
  have hU'n : U' \ {q} ∈ 𝓝[≠] q := inter_mem (nhdsWithin_le_nhds hU'q) self_mem_nhdsWithin
  obtain ⟨y₀, hy₀⟩ := hne.nonempty_of_mem hU'n
  obtain ⟨s₀, hs₀, hy₀'⟩ := mem_iUnion₂.1 (hU' hy₀.1 hy₀.2).1
  have hsub : F '' (U' \ {q}) ⊆ O s₀ := by
    refine (hpc.image F (hF.mono fun y hy => (hU' hy.1 hy.2).2)).subset_left_of_subset_union (hO s₀).2 (isOpen_biUnion fun s _ => (hO s).2 : IsOpen (⋃ s ∈ S' \ {s₀}, O s)) ?_ ?_ ⟨_, mem_image_of_mem F hy₀, hy₀'⟩
    · refine disjoint_iUnion₂_right.2 fun s hs => hdis hs₀ hs.1 fun h => hs.2 h.symm
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨s, hs, h2⟩ := mem_iUnion₂.1 (hU' hy.1 hy.2).1
      by_cases h : s = s₀
      · exact Or.inl (h ▸ h2)
      · exact Or.inr (mem_biUnion (show s ∈ S' \ {s₀} from ⟨hs, h⟩) h2)
  refine ⟨s₀, hs₀, fun W hW => ?_⟩
  obtain ⟨W', hW', hW'o, hsW'⟩ := mem_nhds_iff.1 hW
  classical
  have h3 := key (fun s => if s = s₀ then W' else O s) fun s _ => by
    by_cases h : s = s₀
    · simp only [h, if_true]; exact ⟨hsW', hW'o⟩
    · simp only [h, if_false]; exact hO s
  change ∀ᶠ y in 𝓝[≠] q, F y ∈ W
  filter_upwards [h3, hU'n] with y h4 h5
  obtain ⟨s, hs, h6⟩ := mem_iUnion₂.1 h4
  by_cases h : s = s₀
  · simp only [h, if_true] at h6; exact hW' h6
  · simp only [h, if_false] at h6
    exact absurd h6 (disjoint_left.1 (hdis hs₀ hs fun h' => h h'.symm) (hsub (mem_image_of_mem F h5)))

/-- **The extension**: `F` is a homeomorphism of `V`, the complement of a finite set, onto a subset of `V'` which is open and relatively closed. Then `F` extends to an embedding with open and closed image. -/
theorem exists_embedding_extension [T2Space A] [CompactSpace A] [T2Space A'] [CompactSpace A'] (hA : PuncturedNhds A) (hA' : PuncturedNhds A') {V : Set A} {V' : Set A'} (hV : Vᶜ.Finite) (hV' : V'ᶜ.Finite)
    {F : A → A'} (hm : MapsTo F V V') (hc : ∀ q ∈ V, ContinuousAt F q) (hi : InjOn F V) (ho : ∀ q ∈ V, 𝓝 (F q) ≤ map F (𝓝 q)) (hcl : ∀ p ∈ V', p ∈ closure (F '' V) → p ∈ F '' V) :
    ∃ e : A → A', EqOn e F V ∧ Continuous e ∧ Injective e ∧ IsClopen (range e) ∧ ∀ q, e q ∈ V' ↔ q ∈ V := by
  classical
  have hVo : IsOpen V := by have := hV.isClosed.isOpen_compl; rwa [compl_compl] at this
  have hV'o : IsOpen V' := by have := hV'.isClosed.isOpen_compl; rwa [compl_compl] at this
  have hpV : ∀ q, V ∈ 𝓝[≠] q := fun q => by
    have h1 : (Vᶜ \ {q})ᶜ ∈ 𝓝 q := (hV.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with y a b
    by_contra h; exact a ⟨h, b⟩
  have hpV' : ∀ q, V' ∈ 𝓝[≠] q := fun q => by
    have h1 : (V'ᶜ \ {q})ᶜ ∈ 𝓝 q := (hV'.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with y a b
    by_contra h; exact a ⟨h, b⟩
  -- the limits of `F`
  have hlim : ∀ q ∉ V, ∃ s ∈ V'ᶜ, Tendsto F (𝓝[≠] q) (𝓝 s) := fun q hq => by
    refine exists_tendsto_of_leaves hA (hpV q) (fun y hy => (hc y hy).continuousWithinAt) hV' fun C hC hd => ?_
    by_contra hcon
    have hfr : (𝓝[≠] q ⊓ 𝓟 (F ⁻¹' C)).NeBot := by
      rw [← frequently_mem_iff_neBot]; exact fun h => hcon (h.mono fun y h1 h2 => h1 h2)
    have hle : map F (𝓝[≠] q ⊓ 𝓟 (F ⁻¹' C)) ≤ 𝓟 C := by
      rw [le_principal_iff, mem_map]; exact mem_inf_of_right Subset.rfl
    obtain ⟨p, hp, hcp⟩ := hC hle
    have hpV2 : p ∈ V' := by by_contra h; exact disjoint_left.1 hd hp h
    obtain ⟨q₀, hq₀, rfl⟩ := hcl p hpV2 (mem_closure_iff_clusterPt.2 (hcp.mono (by
      rw [le_principal_iff, mem_map]
      exact mem_inf_of_left (mem_of_superset (hpV q) fun y hy => mem_image_of_mem F hy))))
    have hne : q₀ ≠ q := fun h => hq (h ▸ hq₀)
    obtain ⟨U₀, U, hU₀, hU, h0, h1, hdis⟩ := t2_separation hne
    have h2 : F '' (U₀ ∩ V) ∈ 𝓝 (F q₀) := ho q₀ hq₀ (mem_map.2 (mem_of_superset (inter_mem (hU₀.mem_nhds h0) (hVo.mem_nhds hq₀)) (subset_preimage_image _ _)))
    have h3 : F ⁻¹' (F '' (U₀ ∩ V))ᶜ ∈ 𝓝[≠] q ⊓ 𝓟 (F ⁻¹' C) := by
      refine mem_inf_of_left ?_
      filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds h1), hpV q] with y hy hyV
      rintro ⟨y', hy', h4⟩
      exact disjoint_left.1 hdis hy'.1 (hi hy'.2 hyV h4 ▸ hy)
    obtain ⟨p, h4, h5⟩ := clusterPt_iff_nonempty.1 hcp h2 (mem_map.2 h3 : (F '' (U₀ ∩ V))ᶜ ∈ map F _)
    exact h5 h4
  have hlim' : ∀ q, ∃ s, q ∉ V → s ∈ V'ᶜ ∧ Tendsto F (𝓝[≠] q) (𝓝 s) := fun q => by
    by_cases hq : q ∈ V
    · exact ⟨F q, fun h => absurd hq h⟩
    · obtain ⟨s, h1, h2⟩ := hlim q hq
      exact ⟨s, fun _ => ⟨h1, h2⟩⟩
  choose s hs₀ using hlim'
  have hs := fun q hq => (hs₀ q hq).1
  have hs' := fun q hq => (hs₀ q hq).2
  set e : A → A' := fun q => if q ∈ V then F q else s q with he
  have heV : ∀ q ∈ V, e q = F q := fun q hq => if_pos hq
  have heV' : ∀ q ∉ V, e q = s q := fun q hq => if_neg hq
  have htend : ∀ q ∉ V, Tendsto F (𝓝[≠] q) (𝓝 (e q)) := fun q hq => by rw [heV' q hq]; exact hs' q hq
  have hiff : ∀ q, e q ∈ V' ↔ q ∈ V := fun q => by
    by_cases hq : q ∈ V
    · rw [heV q hq]; exact iff_of_true (hm hq) hq
    · rw [heV' q hq]; exact iff_of_false (hs q hq) hq
  have hecont : Continuous e := continuous_iff_continuousAt.2 fun q => by
    by_cases hq : q ∈ V
    · exact (hc q hq).congr (by filter_upwards [hVo.mem_nhds hq] with y hy using (heV y hy).symm)
    · have h1 : Tendsto e (𝓝[≠] q) (𝓝 (e q)) := (htend q hq).congr' (by filter_upwards [hpV q] with y hy using (heV y hy).symm)
      exact continuousAt_iff_punctured_nhds.2 h1
  -- the image contains punctured neighbourhoods of the points `e(q)`
  have hnb : ∀ q ∉ V, ∃ N ∈ 𝓝 (e q), IsPreconnected (N \ {e q}) ∧ N \ {e q} ⊆ F '' V := fun q hq => by
    have h1 : insert (e q) V' ∈ 𝓝 (e q) := by rw [insert_mem_nhds_iff]; exact hpV' _
    obtain ⟨N, hN, hN', hpc⟩ := (hA' (e q)).2 _ h1
    refine ⟨N, hN', hpc, ?_⟩
    have hop : IsOpen (F '' V) := isOpen_iff_mem_nhds.2 (by
      rintro _ ⟨y, hy, rfl⟩
      exact ho y hy (mem_map.2 (mem_of_superset (hVo.mem_nhds hy) (subset_preimage_image _ _))))
    have hNV : N \ {e q} ⊆ V' := fun y hy => (hN hy.1).resolve_left hy.2
    have := (hA q).1
    have hne : ∀ᶠ y in 𝓝[≠] q, y ∈ V ∧ F y ∈ N := Filter.Eventually.and (hpV q) ((htend q hq).eventually hN')
    obtain ⟨y, hy, hyN⟩ := hne.exists
    refine hpc.subset_left_of_subset_union hop (isClosed_closure (s := F '' V)).isOpen_compl ?_ ?_ ⟨F y, ⟨hyN, fun h => (hiff q).not.2 hq (h ▸ hm hy)⟩, mem_image_of_mem F hy⟩
    · exact disjoint_compl_right.mono_left subset_closure
    · intro p hp
      by_cases h : p ∈ closure (F '' V)
      · exact Or.inl (hcl p (hNV hp) h)
      · exact Or.inr h
  -- the inverse map
  have hinv : ∀ q ∉ V, ∃ q₀, ∀ q' ∉ V, e q' = e q → q' = q₀ := fun q hq => by
    obtain ⟨N, hN, hpc, hsub⟩ := hnb q hq
    have hne : Nonempty A := ⟨q⟩
    set G := invFunOn F V with hG
    have hGF : ∀ y ∈ V, G (F y) = y := fun y hy => hi.leftInvOn_invFunOn hy
    have hGc : ∀ y ∈ V, ContinuousAt G (F y) := fun y hy => by
      rw [ContinuousAt, hGF y hy]
      refine Tendsto.mono_left ?_ (ho y hy)
      rw [tendsto_map'_iff]
      refine tendsto_id.congr' ?_
      filter_upwards [hVo.mem_nhds hy] with y' hy' using (hGF y' hy').symm
    have hNn : N \ {e q} ∈ 𝓝[≠] (e q) := inter_mem (nhdsWithin_le_nhds hN) self_mem_nhdsWithin
    obtain ⟨q₀, -, h1⟩ := exists_tendsto_of_leaves hA' (q := e q) (V := N \ {e q}) hNn (F := G) (fun p hp => by
      obtain ⟨y, hy, rfl⟩ := hsub hp
      exact (hGc y hy).continuousWithinAt) hV fun C hC hd => by
        have hCV : C ⊆ V := fun y hy => by by_contra h; exact disjoint_left.1 hd hy h
        have h2 : IsCompact (F '' C) := hC.image_of_continuousOn fun y hy => (hc y (hCV hy)).continuousWithinAt
        have h3 : (F '' C)ᶜ ∈ 𝓝 (e q) := h2.isClosed.isOpen_compl.mem_nhds (by
          rintro ⟨y, hy, h4⟩
          exact (hiff q).not.2 hq (h4 ▸ hm (hCV hy)))
        filter_upwards [nhdsWithin_le_nhds h3, hNn] with p h4 h5 h6
        obtain ⟨y, hy, rfl⟩ := hsub h5
        rw [hGF y hy] at h6
        exact h4 (mem_image_of_mem F h6)
    refine ⟨q₀, fun q' hq' h2 => ?_⟩
    have h3 : Tendsto F (𝓝[≠] q') (𝓝[≠] (e q)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨h2 ▸ htend q' hq', ?_⟩
      filter_upwards [hpV q'] with y hy h4
      exact (hiff q).not.2 hq (h4 ▸ hm hy)
    have := (hA q').1
    refine tendsto_nhds_unique (l := 𝓝[≠] q') (tendsto_id.mono_left nhdsWithin_le_nhds) ((h1.comp h3).congr' ?_)
    filter_upwards [hpV q'] with y hy using hGF y hy
  refine ⟨e, heV, hecont, fun q q' h => ?_, ⟨(isCompact_range hecont).isClosed, isOpen_iff_mem_nhds.2 ?_⟩, hiff⟩
  · by_cases hq : q ∈ V
    · have hq' : q' ∈ V := (hiff q').1 (h ▸ (hiff q).2 hq)
      rw [heV q hq, heV q' hq'] at h
      exact hi hq hq' h
    · have hq' : q' ∉ V := fun h' => hq ((hiff q).1 (h ▸ (hiff q').2 h'))
      obtain ⟨q₀, h1⟩ := hinv q hq
      exact (h1 q hq rfl).trans (h1 q' hq' h.symm).symm
  · rintro _ ⟨q, rfl⟩
    by_cases hq : q ∈ V
    · rw [heV q hq]
      refine ho q hq (mem_map.2 ?_)
      filter_upwards [hVo.mem_nhds hq] with y hy using ⟨y, heV y hy⟩
    · obtain ⟨N, hN, -, hsub⟩ := hnb q hq
      refine mem_of_superset hN fun p hp => ?_
      by_cases h : p = e q
      · exact ⟨q, h.symm⟩
      · obtain ⟨y, hy, rfl⟩ := hsub ⟨hp, h⟩
        exact ⟨y, heV y hy⟩

end Top

theorem puncturedNhds_surface (X : NodalSurface 0) : PuncturedNhds X.S := fun q => ⟨neBot_punctured q, fun U hU => by
  obtain ⟨φ, hφ, hq, h0⟩ := p1so_exists_holChart X q
  have hs0 : φ.symm 0 = q := by rw [← h0, φ.left_inv hq]
  have h0t : (0 : ℂ) ∈ φ.target := h0 ▸ φ.map_source hq
  have hc : Tendsto φ.symm (𝓝 0) (𝓝 q) := by
    have := φ.continuousAt_symm h0t
    rwa [ContinuousAt, hs0] at this
  obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff_ball.1 (Filter.Eventually.and (hc.eventually hU) (φ.open_target.mem_nhds h0t))
  refine ⟨φ.symm '' ball 0 r, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩; exact (h1 z hz).1
  · refine (φ.symm.isOpen_image_of_subset_source isOpen_ball fun z hz => (h1 z hz).2).mem_nhds ⟨0, mem_ball_self hr, hs0⟩
  · have h2 : φ.symm '' ball 0 r \ {q} = φ.symm '' (ball 0 r \ {0}) := by
      ext p
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, h⟩; exact ⟨z, ⟨hz, fun h' => h (by rw [show z = 0 from h', hs0]; rfl)⟩, rfl⟩
      · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
        refine ⟨⟨z, hz, rfl⟩, fun h => hz0 ?_⟩
        have h3 : φ.symm z = φ.symm 0 := h.trans hs0.symm
        exact φ.symm.injOn (h1 z hz).2 h0t h3
    rw [h2]
    exact (isPreconnected_punctured_ball 0 r).image _ (φ.continuousOn_symm.mono fun z hz => (h1 z hz.1).2)⟩

/-! ## 2. The extension of the limit -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {N : ℕ} {H : StableHamiltonian E Q N}
  {ι : Type} {𝒰 : Ultrafilter ι} {I I' : Type} [Finite I] [Finite I'] {X : I → NodalSurface 0} {X' : I' → NodalSurface 0}
  {𝒟 : ∀ c, SmallDiskStructure (X c)} {𝒟' : ∀ c, SmallDiskStructure (X' c)} {Z : ι → I → NodalSurface 0} {Z' : ι → I' → NodalSurface 0}
  {Φ : ∀ c, Degeneration 𝒰 (𝒟 c) fun n => Z n c} {Φ' : ∀ c, Degeneration 𝒰 (𝒟' c) fun n => Z' n c}
  {B : BuildingData H (NodedSurface.sigma X)} {B' : BuildingData H (NodedSurface.sigma X')}
  {Bn : ∀ n, BuildingData H (NodedSurface.sigma (Z n))} {Bn' : ∀ n, BuildingData H (NodedSurface.sigma (Z' n))}
  {κ : ℕ} {δ : OrbitsStar H → ℝ} {L : BuildingLim Φ B Bn} {L' : BuildingLim Φ' B' Bn'} {J : Type}

namespace VisSeq

variable (S : VisSeq κ δ L L' J) [T2Space Q] [CompactSpace Q]

/-- **The extension of the limit of `φ_n` over the nodes and the punctures.** -/
theorem exists_ext (j : J) : ∃ e : (X (S.p j)).S → (X' (S.p' j)).S, EqOn e (S.lim j) (S.reg j) ∧ (∀ q, HolMapAt (X (S.p j)) (X' (S.p' j)) e q) ∧ Injective e ∧ IsClopen (range e) ∧
    ∀ q, e q ∈ S.reg' j ↔ q ∈ S.reg j := by
  obtain ⟨e, h1, h2, h3, h4, h5⟩ := exists_embedding_extension (puncturedNhds_surface (X (S.p j))) (puncturedNhds_surface (X' (S.p' j))) (S.finite_reg j) (S.finite_reg' j) (F := S.lim j)
    (fun q hq => S.lim_mem hq) (fun q hq => S.continuousAt_lim hq) (S.injOn_lim j) (fun q hq => S.nhds_le_lim hq) fun p hp hcl => S.mem_image_of_mem_closure hp hcl
  have key : ∀ q ∈ S.reg j, HolMapAt (X (S.p j)) (X' (S.p' j)) e q := fun q hq => by
    obtain ⟨φ, hφ, hs, hh⟩ := S.holMapAt_lim hq
    refine ⟨φ, hφ, hs, hh.congr ?_⟩
    have h1' : ContinuousAt φ.symm (φ q) := φ.continuousAt_symm (φ.map_source hs)
    have h2' : S.reg j ∈ 𝓝 (φ.symm (φ q)) := by rw [φ.left_inv hs]; exact (S.isOpen_reg j).mem_nhds hq
    filter_upwards [h1'.eventually h2'] with z hz using (h1 hz).symm
  refine ⟨e, h1, fun q => holMapAt_of_punctured h2.continuousAt ?_, h3, h4, h5⟩
  have h6 : (((S.reg j)ᶜ \ {q})ᶜ : Set _) ∈ 𝓝 q := ((S.finite_reg j).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  filter_upwards [nhdsWithin_le_nhds h6, self_mem_nhdsWithin] with p hp hpq
  exact key p (by by_contra h; exact hp ⟨h, hpq⟩)

end VisSeq

end SFT
