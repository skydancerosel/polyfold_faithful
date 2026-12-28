import SFT.Invariance.VisibleAlong
import SFT.Invariance.CarriedPart
import SFT.Perturbation.InductionMiddle

/-!
# Hidden points of a part

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and §18.3.

Let `X` be a chart at `p`, `P` a part of `p` and `Y` a chart at `P.y`, and let `e` be an isomorphism of the domain of a member of `Y` with the part of `Ψ(x)` over `P`, which is near the inclusion for a test.

* `eventually_class`: a connected set in a member of `Y` near the centre, which does not meet the circles of a small radius around the punctures and contains a point which is deep at a puncture, consists of such points.
* **`exists_reversed_test`**: for a suitable test the inverse of `e` is near the inverse of the inclusion on a given compact part of the core.
* **`exists_hidden_subset`**: for a suitable test `e` maps the points of large depth at the punctures to points of depth `> ℓ` at the punctures or on the trivial cylinders. The nodes are included: a disc or a neck at a node is a connected set which is not deep at a puncture.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open BuildingData NodedSurface BuildingDisks SFT.Perturbation SmallDiskStructure ChartData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  [CompactSpace Q] [HasProperEmbedding E Q]

/-! ## 1. Points near the punctures of a chart -/

section Rim

variable (Y : ChartData δ)

/-- The circles of depth `ℓ` around the punctures. -/
def rim (ℓ : ℝ) : Set (NodedSurface.sigma Y.Y).S := {q | ∃ z ∈ Y.B.punct, q ∈ (Y.𝓕.𝔅.chart z).source ∧ ‖Y.𝓕.𝔅.chart z q‖ = Real.exp (-2 * Real.pi * ℓ)}

variable {Y}

theorem finite_ends : Finite (Ends Y.B) := (Y.hB.finite_punct.union (NodedSurface.sigma Y.Y).finite_nodalPts).to_subtype

theorem end_mem_disc (z : Ends Y.B) : z.1 ∈ Y.𝓕.𝔅.ends.D z ∧ Y.𝓕.𝔅.ends.h z z.1 = 0 := by
  have h := ends_h_symm (𝔅 := Y.𝓕.𝔅) z (w := 0) (by rw [norm_zero]; exact zero_le_one)
  rw [chart_symm_zero_of z.2] at h
  exact ⟨mem_ends_symm.2 ⟨0, by rw [norm_zero]; exact one_pos, chart_symm_zero_of z.2⟩, h⟩

theorem disc_unique {e e' : Ends Y.B} {q : (NodedSurface.sigma Y.Y).S} (h : q ∈ Y.𝓕.𝔅.ends.D e) (h' : q ∈ Y.𝓕.𝔅.ends.D e') : e = e' :=
  (isDiscs_ends (𝔅 := Y.𝓕.𝔅) isClopen_univ univ fun _ _ => mem_univ _).disj e trivial e' trivial q h h'

theorem exp_depth_lt {ℓ ℓ' : ℝ} (h : ℓ < ℓ') : Real.exp (-2 * Real.pi * ℓ') < Real.exp (-2 * Real.pi * ℓ) := Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])

theorem exp_depth_lt_one {ℓ : ℝ} (h : 0 < ℓ) : Real.exp (-2 * Real.pi * ℓ) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])

theorem rim_subset {ℓ ℓ' : ℝ} (h : ℓ < ℓ') : rim Y ℓ' ⊆ discPart (X := Y.Srf) Y.𝓕.𝔅.chart Y.B.punct ℓ := fun _ ⟨z, hz, h1, h2⟩ => ⟨z, hz, h1, h2.trans_lt (exp_depth_lt h)⟩

theorem rim_mem_disc {ℓ : ℝ} (hℓ : 0 < ℓ) {q : (NodedSurface.sigma Y.Y).S} (h : q ∈ rim Y ℓ) : ∃ e : Ends Y.B, q ∈ Y.𝓕.𝔅.ends.D e ∧ ‖Y.𝓕.𝔅.ends.h e q‖ = Real.exp (-2 * Real.pi * ℓ) := by
  obtain ⟨z, hz, h1, h2⟩ := h
  exact ⟨⟨z, Or.inl hz⟩, ⟨h1, h2.trans_lt (exp_depth_lt_one hℓ)⟩, h2⟩

theorem core_rim {ℓ : ℝ} (hℓ : 0 < ℓ) : Core Y (rim Y ℓ) := by
  have h1 : rim Y ℓ = ⋃ z ∈ Y.B.punct, (Y.𝓕.𝔅.chart z).symm '' sphere 0 (Real.exp (-2 * Real.pi * ℓ)) := by
    ext q
    simp only [rim, mem_ofPred_eq, mem_iUnion₂, exists_prop]
    refine exists_congr fun z => and_congr_right fun hz => ⟨fun h => ⟨_, mem_sphere_zero_iff_norm.2 h.2, (Y.𝓕.𝔅.chart z).left_inv h.1⟩, ?_⟩
    rintro ⟨w, hw, rfl⟩
    have ht := (Y.𝓕.𝔅.isHolChart (Or.inl hz)).2 (mem_closedBall_zero_iff.2 ((mem_sphere_zero_iff_norm.1 hw).le.trans (exp_depth_lt_one hℓ).le))
    exact ⟨(Y.𝓕.𝔅.chart z).map_target ht, by rw [(Y.𝓕.𝔅.chart z).right_inv ht]; exact mem_sphere_zero_iff_norm.1 hw⟩
  refine ⟨?_, fun q hq h => ?_⟩
  · rw [h1]
    exact Y.hB.finite_punct.isCompact_biUnion fun z hz => (isCompact_sphere _ _).image_of_continuousOn ((Y.𝓕.𝔅.chart z).continuousOn_symm.mono
      ((sphere_subset_closedBall.trans (closedBall_subset_closedBall (exp_depth_lt_one hℓ).le)).trans (Y.𝓕.𝔅.isHolChart (Or.inl hz)).2))
  · obtain ⟨e, h2, h3⟩ := rim_mem_disc hℓ hq
    obtain ⟨h4, h5⟩ := end_mem_disc ⟨q, h⟩
    obtain rfl := disc_unique h2 h4
    rw [h5, norm_zero] at h3
    exact absurd h3 (Real.exp_pos _).ne

/-- The partner of a glued puncture is a puncture. -/
theorem partner_punct {r : Y.Sp 0} {e : Ends Y.B} (he : e ∈ (endPairs Y.B (gluePar r.1) univ).A) (h1 : e.1 ∈ Y.B.punct) : ((endPairs Y.B (gluePar r.1) univ).σ e).1 ∈ Y.B.punct := by
  have hn := endPairs_mem_nodes he
  have h3 : ∀ z', Y.B.IsIface e.1 z' ∨ Y.B.IsIface z' e.1 → z' = ((endPairs Y.B (gluePar r.1) univ).σ e).1 := fun z' h => by
    have h4 : s(e.1, z') ∈ (NodedSurface.sigma Y.Y).nodes := h.elim (fun h => h.1) fun h => Sym2.eq_swap ▸ h.1
    exact Sym2.congr_right.1 ((NodedSurface.sigma Y.Y).disjoint _ h4 _ hn e.1 (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _))
  have hf := fun h => disjoint_left.1 Y.hB.free_nodal h he.1
  have h5 : ∃ z', Y.B.IsIface e.1 z' ∨ Y.B.IsIface z' e.1 := by
    rcases h1 with (h1 | ⟨z', h1⟩) | (h1 | ⟨z', h1⟩)
    · exact absurd (Or.inr h1) hf
    · exact ⟨z', Or.inl h1⟩
    · exact absurd (Or.inl (Or.inl h1)) hf
    · exact ⟨z', Or.inr h1⟩
  obtain ⟨z', h5⟩ := h5
  rw [← h3 z' h5]
  exact h5.elim (fun h => Or.inr (Or.inr ⟨_, h⟩)) fun h => Or.inl (Or.inr ⟨_, h⟩)

theorem isEndGluing_pr (r : Y.Sp 0) : IsEndGluing 1 univ Y.𝓕.𝔅.ends (endPairs Y.B (gluePar r.1) univ) (Y.pr r) univ := by
  have hG := isEndGluing_proj (𝔅 := Y.𝓕.𝔅) Y.hB (Y.𝓕.agrees_parO r) (gluePart_univ (gluePar r.1))
  rwa [image_proj_univ (Y.𝓕.agrees_parO r)] at hG

theorem dom_pr (r : Y.Sp 0) : (endPairs Y.B (gluePar r.1) univ).dom Y.𝓕.𝔅.ends 1 univ = MultiDisks.dom Y.𝓕.𝔅.𝒟 (gluePar r.1) := by
  rw [dom_ends (𝔅 := Y.𝓕.𝔅) Y.hB (gluePart_univ (gluePar r.1)), univ_inter]

/-- **A connected set which does not meet the circles of depth `ℓ`** and contains a point of depth `> ℓ` at a puncture contains only such points. -/
theorem eventually_class {ℓ : ℝ} (hℓ : 0 < ℓ) : ∀ᶠ r : Y.Sp 0 in 𝓝 Y.center, ∀ M : Set (MultiDisks.glued Y.𝓕.𝔅.𝒟 (gluePar r.1) (Y.𝓕.agrees_parO r)).S, IsPreconnected M → (∀ q ∈ rim Y ℓ, q ∈ MultiDisks.dom Y.𝓕.𝔅.𝒟 (gluePar r.1) → Y.pr r q ∉ M) →
    (∃ ζ ∈ M, ζ ∈ ChartData.hidden r ℓ) → ∀ z ∈ shallowDom Y.𝓕.𝔅.ends (endPairs Y.B (gluePar r.1) univ) (Real.exp (-2 * Real.pi * ℓ)), Y.pr r z ∈ M → z ∈ discPart (X := Y.Srf) Y.𝓕.𝔅.chart Y.B.punct ℓ := by
  have hfin : Finite (Ends Y.B) := finite_ends
  set t := Real.exp (-2 * Real.pi * ℓ) with ht
  have ht0 : 0 < t := Real.exp_pos _
  have ht1 : t < 1 := exp_depth_lt_one hℓ
  have h1 : ∀ e : Ends Y.B, ∀ᶠ r : Y.Sp 0 in 𝓝 Y.center, e.1 ∈ (NodedSurface.sigma Y.Y).nodalPts → ‖(gluePar r.1).at' e.1‖ < t ^ 2 := fun e => by
    by_cases he : e.1 ∈ (NodedSurface.sigma Y.Y).nodalPts
    · exact (eventually_at_lt he (by positivity)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => absurd h he
  filter_upwards [eventually_all.2 h1] with r hr M hM hF ⟨ζ, hζ, hh⟩
  have hc : ∀ e ∈ (endPairs Y.B (gluePar r.1) univ).A, ‖(endPairs Y.B (gluePar r.1) univ).c e‖ < t ^ 2 := fun e he => hr e he.1
  have hG := isEndGluing_pr r
  have hd := dom_pr r
  have hcl : ∀ (e : Ends Y.B) (ρ : ℝ), ρ < 1 → IsClosed {p | p ∈ Y.𝓕.𝔅.ends.D e ∧ ‖Y.𝓕.𝔅.ends.h e p‖ ≤ ρ} := fun e ρ hρ => (isTop_ends (𝔅 := Y.𝓕.𝔅) univ).isClosed e trivial ρ hρ
  have hC : IsClassSet Y.𝓕.𝔅.ends (endPairs Y.B (gluePar r.1) univ) t (discPart (X := Y.Srf) Y.𝓕.𝔅.chart Y.B.punct ℓ) (rim Y ℓ) (fun e => e.1 ∈ Y.B.punct) := by
    refine ⟨?_, ?_, fun e he h0 q hq hC => ?_, fun e he h0 h => partner_punct he h, fun e he h0 h q hq h3 => ⟨e.1, h, hq.1, h3⟩⟩
    · have : discPart (X := Y.Srf) Y.𝓕.𝔅.chart Y.B.punct ℓ = ⋃ z ∈ Y.B.punct, (Y.𝓕.𝔅.chart z).source ∩ (fun q => ‖Y.𝓕.𝔅.chart z q‖) ⁻¹' Iio t := by
        ext q; simp only [discPart, mem_ofPred_eq, mem_iUnion₂, exists_prop, mem_inter_iff, mem_preimage, mem_Iio, ht]
      rw [this]
      exact isOpen_biUnion fun z _ => (Y.𝓕.𝔅.chart z).continuousOn.norm.isOpen_inter_preimage (Y.𝓕.𝔅.chart z).open_source isOpen_Iio
    · have : discPart (X := Y.Srf) Y.𝓕.𝔅.chart Y.B.punct ℓ ∪ rim Y ℓ = ⋃ e ∈ {e : Ends Y.B | e.1 ∈ Y.B.punct}, {p | p ∈ Y.𝓕.𝔅.ends.D e ∧ ‖Y.𝓕.𝔅.ends.h e p‖ ≤ t} := by
        ext q
        rw [mem_iUnion₂]
        constructor
        · rintro (⟨z, hz, h2, h3⟩ | ⟨z, hz, h2, h3⟩)
          · exact ⟨⟨z, Or.inl hz⟩, hz, ⟨h2, h3.trans ht1⟩, h3.le⟩
          · exact ⟨⟨z, Or.inl hz⟩, hz, ⟨h2, h3.trans_lt ht1⟩, h3.le⟩
        · rintro ⟨e, he, h2, h3⟩
          rcases h3.lt_or_eq with h4 | h4
          · exact Or.inl ⟨e.1, he, h2.1, h4⟩
          · exact Or.inr ⟨e.1, he, h2.1, h4⟩
      rw [this]
      exact (toFinite _).isClosed_biUnion fun e _ => hcl e t ht1
    · obtain ⟨z, hz, h2, h3⟩ := hC
      obtain rfl := disc_unique (e' := ⟨z, Or.inl hz⟩) hq ⟨h2, h3.trans ht1⟩
      exact hz
  refine IsEndGluing.subset_class hG ht0 (fun e he => ?_) (by rw [hd]; exact MultiDisks.isOpen_dom) (fun U hU ho => MultiDisks.isOpen_image _ ho (by rwa [hd] at hU)) hc hC hM (by rw [hd]; exact fun q hq hq' => hF q hq' hq) ?_
  · refine (Set.ext fun q => and_congr_right fun _ => ?_ : _ = {p | p ∈ Y.𝓕.𝔅.ends.D e ∧ ‖Y.𝓕.𝔅.ends.h e p‖ ≤ ‖(gluePar r.1).at' e.1‖ / t}) ▸ hcl e (‖(gluePar r.1).at' e.1‖ / t) (by rw [div_lt_one ht0]; exact (hr e he.1).trans_le (by nlinarith))
    exact (le_div_iff₀ ht0).symm
  · obtain ⟨q, h2, rfl⟩ := exists_shallow hG ht0 hc ζ
    exact ⟨q, h2, hh q (shallow_dom h2) rfl, hζ⟩

end Rim

/-! ## 2. The inclusion of the part -/

section Incl

variable {p : Building H 3 (δ.δ 0).δ} {X Y : ChartData δ} {Φ : Building.Iso p (X.glued X.center X.center_mem)} {P : PartData p} {Ψ : Building.Iso P.y (Y.glued Y.center Y.center_mem)}

theorem continuous_partIncl : Continuous (partIncl Φ P Ψ) := (isDrop_partIncl Φ P Ψ).emb.emb.continuous

theorem partIncl_injective : Injective (partIncl Φ P Ψ) := (isDrop_partIncl Φ P Ψ).emb.emb.injective

/-- Special points are mapped to special points. -/
theorem partIncl_special {z : (NodedSurface.sigma Y.Y).S} (h : z ∈ Y.B.punct ∪ (NodedSurface.sigma Y.Y).nodalPts) : partIncl Φ P Ψ z ∈ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts := by
  have D := isDrop_partIncl Φ P Ψ
  rw [← mem_punct_partBase Ψ] at h
  rw [← mem_punct_partBase Φ]
  have key : z ∈ (partBase Ψ).punct → partIncl Φ P Ψ z ∈ (partBase Φ).punct := fun h => h.imp (D.posAll z).2 (D.negAll z).2
  rcases h with h | ⟨s, hs, hz⟩
  · exact Or.inl (key h)
  · obtain ⟨z', rfl⟩ := hz
    rcases (partBase_isBuilding Ψ).floor_node z z' hs with h1 | h1 | h1
    · exact Or.inr ⟨_, ((D.node z z').1 ⟨hs, h1⟩).1, Sym2.mem_mk_left _ _⟩
    · exact Or.inl (key (Or.inl (Or.inr ⟨_, h1⟩)))
    · exact Or.inl (key (Or.inr (Or.inr ⟨_, h1⟩)))

/-- Points off the special points come from points off the special points, and conversely. -/
theorem partIncl_special_iff {z : (NodedSurface.sigma Y.Y).S} : partIncl Φ P Ψ z ∈ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts ↔ z ∈ Y.B.punct ∪ (NodedSurface.sigma Y.Y).nodalPts := by
  refine ⟨fun h => ?_, partIncl_special⟩
  rw [← mem_punct_partBase Φ] at h
  rw [← mem_punct_partBase Ψ]
  exact partIncl_ends Φ P Ψ h

/-- **Every point of the part off the trivial cylinders** lies on a floor which is kept. -/
theorem exists_partIncl {s : (NodedSurface.sigma X.Y).S} (hs : s ∈ partSet Φ P) (ht : ¬ X.B.IsTrivialCyl s) : ∃ z, partIncl Φ P Ψ z = s := by
  have h1 : ¬ (partBase Φ).IsTrivialCyl s := fun h => ht (by
    obtain ⟨Θ, hΘ⟩ := exists_baseIso Φ
    have h2 := Building.isTrivialCyl_iso Θ s
    rw [hΘ s] at h2
    exact h2.1 h)
  exact (isDrop_partIncl Φ P Ψ).range.superset ⟨hs, (isRange_partSet Φ P).floor_le s hs, s, hs, rfl, h1⟩

theorem core_partIncl {K : Set (NodedSurface.sigma Y.Y).S} (hK : Core Y K) : Core X (partIncl Φ P Ψ '' K) := by
  refine ⟨hK.1.image continuous_partIncl, ?_⟩
  rintro _ ⟨z, hz, rfl⟩ h
  exact hK.2 z hz (partIncl_special_iff.1 h)

end Incl

/-! ## 3. Connected neighbourhoods -/

section Nbhd

variable {X : ChartData δ}

/-- A connected neighbourhood in the core. -/
theorem exists_connected_nhds {y : (NodedSurface.sigma X.Y).S} (hy : y ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts) {G : Set (NodedSurface.sigma X.Y).S} (hG : G ∈ 𝓝 y) : ∃ N K, IsOpen N ∧ y ∈ N ∧ IsPreconnected N ∧ N ⊆ K ∧ K ⊆ G ∧ Core X K := by
  have hS : IsClosed (X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts) := (X.hB.finite_punct.union (NodedSurface.sigma X.Y).finite_nodalPts).isClosed
  have : LocallyCompactSpace (NodedSurface.sigma X.Y).S := ChartedSpace.locallyCompactSpace E2 _
  have : LocallyConnectedSpace (NodedSurface.sigma X.Y).S := ChartedSpace.locallyConnectedSpace E2 _
  obtain ⟨K, hK, hKs, hKc⟩ := local_compact_nhds (inter_mem hG (hS.isOpen_compl.mem_nhds hy))
  exact ⟨connectedComponentIn (interior K) y, K, isOpen_interior.connectedComponentIn, mem_connectedComponentIn (mem_interior_iff_mem_nhds.2 hK), isPreconnected_connectedComponentIn,
    (connectedComponentIn_subset _ _).trans interior_subset, fun x hx => (hKs hx).1, hKc, fun x hx => (hKs hx).2⟩

/-- **The images of a connected set in the core.** -/
theorem eventually_core_nhds {N K T : Set (NodedSurface.sigma X.Y).S} (hN : IsPreconnected N) (hNK : N ⊆ K) (hK : Core X K) (hT : Core X T) (hd : Disjoint T K) : ∀ᶠ x : X.Sp 0 in 𝓝 X.center,
    N ⊆ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1) ∧ IsPreconnected (X.pr x '' (N ∩ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1))) ∧ ∀ s ∈ T, X.pr x s ∉ X.pr x '' (N ∩ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1)) := by
  filter_upwards [Perturbation.eventually_injOn_pr (X := X) (K := T ∪ K) ⟨hT.1.union hK.1, fun x hx => hx.elim (hT.2 x) (hK.2 x)⟩] with x ⟨h1, h2⟩
  have h3 : N ⊆ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1) := fun y hy => h1 (Or.inr (hNK hy))
  refine ⟨h3, ?_, ?_⟩
  · rw [inter_eq_left.2 h3]
    exact hN.image _ fun y hy => (MultiDisks.continuousAt_proj (X.𝓕.agrees_parO x) (h3 hy)).continuousWithinAt
  · rintro s hs ⟨y, hy, h4⟩
    exact disjoint_left.1 hd hs (h2 (Or.inr (hNK hy.1)) (Or.inl hs) h4 ▸ hNK hy.1)

/-- The closed discs at the nodes which are no punctures. -/
def nodeDiscs (X : ChartData δ) : Set (NodedSurface.sigma X.Y).S := ⋃ e ∈ {e : Ends X.B | e.1 ∉ X.B.punct}, (X.𝓕.𝔅.chart e.1).symm '' closedBall 0 1

theorem disc_subset_nodeDiscs {e : Ends X.B} (he : e.1 ∉ X.B.punct) : X.𝓕.𝔅.ends.D e ⊆ nodeDiscs X := fun q hq => by
  obtain ⟨w, hw, rfl⟩ := mem_ends_symm.1 hq
  exact mem_iUnion₂.2 ⟨e, he, w, mem_closedBall_zero_iff.2 hw.le, rfl⟩

theorem isClosed_nodeDiscs : IsClosed (nodeDiscs X) := by
  have : Finite (Ends X.B) := finite_ends
  exact (toFinite {e : Ends X.B | e.1 ∉ X.B.punct}).isClosed_biUnion fun e _ => ((isCompact_closedBall _ _).image_of_continuousOn ((X.𝓕.𝔅.chart e.1).continuousOn_symm.mono (X.𝓕.𝔅.isHolChart e.2).2)).isClosed

theorem punct_notMem_nodeDiscs {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ X.B.punct) : z ∉ nodeDiscs X := fun h => by
  obtain ⟨e, he, h1⟩ := mem_iUnion₂.1 h
  exact disjoint_left.1 (X.𝓕.𝔅.disjoint_disc e.2 (Or.inl hz) fun h => he (h ▸ hz)) h1 (X.𝓕.𝔅.mem_disc (Or.inl hz))

/-- **The image of the disc at a node** is a disc or a neck; it is connected. -/
theorem isPreconnected_node (x : X.Sp 0) (e : Ends X.B) (he : e.1 ∈ (NodedSurface.sigma X.Y).nodalPts) : IsPreconnected (X.pr x '' (X.𝓕.𝔅.ends.D e ∩ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1))) := by
  let c : ℂ := (gluePar x.1).at' e.1
  let A : Set ℂ := {w | ‖w‖ < 1 ∧ (c ≠ 0 → ‖c‖ < ‖w‖)}
  have hA : IsPreconnected A := by
    by_cases h0 : c = 0
    · have : A = ball 0 1 := Set.ext fun w => ⟨fun h => mem_ball_zero_iff.2 h.1, fun h => ⟨mem_ball_zero_iff.1 h, fun h1 => absurd h0 h1⟩⟩
      rw [this]; exact (convex_ball _ _).isPreconnected
    · have : A = {w | ‖c‖ < ‖w‖ ∧ ‖w‖ < 1} := Set.ext fun w => ⟨fun h => ⟨h.2 h0, h.1⟩, fun h => ⟨h.2, fun _ => h.1⟩⟩
      rw [this]; exact isPreconnected_annulus (norm_nonneg _)
  have hdA : X.𝓕.𝔅.ends.D e ∩ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1) = (X.𝓕.𝔅.chart e.1).symm '' A := by
    rw [← dom_pr]
    ext q
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨w, hw, rfl⟩ := mem_ends_symm.1 h1
      refine ⟨w, ⟨hw, fun h0 => ?_⟩, rfl⟩
      have h3 := h2.2 e ⟨he, h0, mem_univ _⟩ h0 h1
      rwa [one_mul, ends_h_symm _ hw.le] at h3
    · rintro ⟨w, hw, rfl⟩
      have h1 : (X.𝓕.𝔅.chart e.1).symm w ∈ X.𝓕.𝔅.ends.D e := mem_ends_symm.2 ⟨w, hw.1, rfl⟩
      refine ⟨h1, mem_univ _, fun e' he' h0 h2 => ?_⟩
      have h3 : e' = e := disc_unique h2 h1
      rw [h3] at h0 ⊢
      rw [one_mul, ends_h_symm _ hw.1.le]; exact hw.2 h0
  have h1 : IsPreconnected (X.𝓕.𝔅.ends.D e ∩ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1)) := by
    rw [hdA]
    exact hA.image _ ((X.𝓕.𝔅.chart e.1).continuousOn_symm.mono fun w hw => (X.𝓕.𝔅.isHolChart e.2).2 (mem_closedBall_zero_iff.2 hw.1.le))
  exact h1.image _ fun y hy => (MultiDisks.continuousAt_proj (X.𝓕.agrees_parO x) hy.2).continuousWithinAt

/-- The image of the disc at a node does not meet the images of points off the discs at the nodes. -/
theorem notMem_node (x : X.Sp 0) {e : Ends X.B} (he : e.1 ∉ X.B.punct) {s : (NodedSurface.sigma X.Y).S} (hs : s ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1)) (hs' : s ∉ nodeDiscs X) : X.pr x s ∉ X.pr x '' (X.𝓕.𝔅.ends.D e ∩ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1)) := by
  rintro ⟨y, hy, h⟩
  have hG := isEndGluing_pr x
  rcases (hG.eq_iff s (by rw [dom_pr]; exact hs) y (by rw [dom_pr]; exact hy.2)).1 h.symm with rfl | ⟨e', he', -, h2, h3, -⟩
  · exact hs' (disc_subset_nodeDiscs he hy.1)
  · obtain rfl := disc_unique h3.1 hy.1
    exact hs' (disc_subset_nodeDiscs (fun h => he (partner_punct he' h)) h2.1)

/-- **Neighbourhoods with connected images.** Every point `y` which is no puncture, a node included, has an open neighbourhood `N` whose image in `Ψ(x)` is connected for `x` near the centre, and does not meet the images of a given compact part `T` of the core off `K ⊇ N`. It contains an open set `V` around a point `y₁` of the core, on the component of `y`. -/
theorem exists_nbhd {y : (NodedSurface.sigma X.Y).S} (hy : y ∉ X.B.punct) : ∃ (N K V : Set (NodedSurface.sigma X.Y).S) (y₁ : (NodedSurface.sigma X.Y).S), IsOpen N ∧ y ∈ N ∧ IsClosed K ∧ N ⊆ K ∧ (∀ z ∈ X.B.punct, z ∉ K) ∧ IsOpen V ∧ V ⊆ N ∧ y₁ ∈ V ∧ y₁ ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts ∧ y₁ ∈ connectedComponent y ∧
    ∀ T, Core X T → Disjoint T K → ∀ᶠ x : X.Sp 0 in 𝓝 X.center, V ⊆ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1) ∧ IsPreconnected (X.pr x '' (N ∩ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1))) ∧ ∀ s ∈ T, X.pr x s ∉ X.pr x '' (N ∩ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1)) := by
  by_cases h : ∃ e : Ends X.B, e.1 ∉ X.B.punct ∧ y ∈ X.𝓕.𝔅.ends.D e
  · obtain ⟨e, he, hye⟩ := h
    have hen : e.1 ∈ (NodedSurface.sigma X.Y).nodalPts := e.2.resolve_left he
    have hhalf : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
    let y₁ := (X.𝓕.𝔅.chart e.1).symm (1 / 2)
    have h1 : y₁ ∈ X.𝓕.𝔅.ends.D e := mem_ends_symm.2 ⟨_, hhalf, rfl⟩
    have h2 : y₁ ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts := fun h => by
      obtain ⟨h4, h5⟩ := end_mem_disc ⟨y₁, h⟩
      have h6 : X.𝓕.𝔅.ends.h e y₁ = 1 / 2 := ends_h_symm (𝔅 := X.𝓕.𝔅) e hhalf.le
      rw [disc_unique h1 h4, h5] at h6
      norm_num at h6
    have ho : IsOpen (X.𝓕.𝔅.ends.D e) := (isTop_ends (𝔅 := X.𝓕.𝔅) univ).isOpen e trivial
    obtain ⟨T₀, t1, t2, t3⟩ := exists_core_between X (K := {y₁}) ⟨isCompact_singleton, fun z hz => by rw [mem_singleton_iff.1 hz]; exact h2⟩ ho (singleton_subset_iff.2 h1)
    have : LocallyConnectedSpace (NodedSurface.sigma X.Y).S := ChartedSpace.locallyConnectedSpace E2 _
    refine ⟨X.𝓕.𝔅.ends.D e, nodeDiscs X, interior T₀, y₁, ho, hye, isClosed_nodeDiscs, disc_subset_nodeDiscs he, fun z hz => punct_notMem_nodeDiscs hz, isOpen_interior, interior_subset.trans t3, t2 rfl, h2, ?_, fun T hT hd => ?_⟩
    · have hcl : IsClopen (connectedComponent y) := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
      exact (mem_disc_iff hcl h1).2 ((mem_disc_iff hcl hye).1 mem_connectedComponent)
    · filter_upwards [CenterFam.visible_center (A := X.toFam) (K := T) hT, CenterFam.visible_center (A := X.toFam) (K := T₀) t1] with x k1 k2
      exact ⟨fun s hs => (k2 s (interior_subset hs)).1, isPreconnected_node x e hen, fun s hs => notMem_node x he (k1 s hs).1 (disjoint_left.1 hd hs)⟩
  · have hy' : y ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts := fun h1 => h ⟨⟨y, h1⟩, hy, (end_mem_disc ⟨y, h1⟩).1⟩
    obtain ⟨N, K, h1, h2, h3, h4, -, h5⟩ := exists_connected_nhds hy' univ_mem
    exact ⟨N, K, N, y, h1, h2, h5.1.isClosed, h4, fun z hz hzK => h5.2 z hzK (Or.inl hz), h1, Subset.rfl, h2, hy', mem_connectedComponent, fun T hT hd => eventually_core_nhds h3 h4 h5 hT hd⟩

end Nbhd

/-! ## 4. The inverse of the identification -/

section Main

variable {p : Building H 3 (δ.δ 0).δ} {X Y : ChartData δ} (Φ : Building.Iso p (X.glued X.center X.center_mem)) (P : PartData p) (Ψ : Building.Iso P.y (Y.glued Y.center Y.center_mem))

/-- The preimage of a connected set under the embedding of an open and closed part. -/
theorem isPreconnected_lift {Z W : NodedSurface} {G : W.S → Z.S} (hG : NodedSurface.IsEmb (X := Z) (Y := W) G) (hcl : IsClopen (range G)) {M : Set Z.S} (hM : IsPreconnected M) {ζ : W.S} (h : G ζ ∈ M) : IsPreconnected (G ⁻¹' M) :=
  hM.preimage_of_isOpenMap hG.emb.injective hG.emb.isOpenMap (hM.subset_isClopen hcl ⟨_, h, mem_range_self ζ⟩)

/-- The identification, as an embedding into `Ψ(x)`. -/
theorem isEmb_along {x : X.Sp 0} {hx : x ∈ X.O} {S : Set (X.glued x hx).dom.S} {m : ℕ} (hS : (X.glued x hx).data.IsPart S m m) {r : Y.Sp 0} {hr : r ∈ Y.O} (e : (Y.glued r hr).dom.Iso ((X.glued x hx).restrict le_rfl (δ.δ 0).pos hS).dom) :
    NodedSurface.IsEmb (X := (X.glued x hx).dom) (Y := (Y.glued r hr).dom) (fun ζ => (X.glued x hx).dom.incl hS.clopen (e.φ ζ)) ∧ range (fun ζ => (X.glued x hx).dom.incl hS.clopen (e.φ ζ)) = S :=
  ⟨((X.glued x hx).dom.isEmb_incl hS.clopen).comp (NodedSurface.isEmb_iso e), (e.φ.surjective.range_comp ((X.glued x hx).dom.incl hS.clopen)).trans ((X.glued x hx).dom.range_incl hS.clopen)⟩

/-- **The reversed test near one point.** -/
theorem exists_reversed_local {s₀ : (NodedSurface.sigma X.Y).S} (h₀ : s₀ ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts) (ht : ¬ X.B.IsTrivialCyl s₀) {V : Set (NodedSurface.sigma Y.Y).S} (hV : IsOpen V) (hV₀ : ∀ z, partIncl Φ P Ψ z = s₀ → z ∈ V) :
    ∃ W ∈ 𝓝 s₀, ∃ U₁ ∈ 𝓝 Y.center, ∃ (C : Bool → Set (NodedSurface.sigma Y.Y).S) (V' : Bool → Set (NodedSurface.sigma X.Y).S), (∀ i, Core Y (C i)) ∧ (∀ i, IsOpen (V' i)) ∧ (∀ i, ∀ z ∈ C i, partIncl Φ P Ψ z ∈ V' i) ∧
      ∀ᶠ x in 𝓝 X.center, ∀ (hx : x ∈ X.O) (S : Set (X.glued x hx).dom.S) (m : ℕ) (hS : (X.glued x hx).data.IsPart S m m) (r : Y.Sp 0) (hr : r ∈ Y.O) (e : (Y.glued r hr).dom.Iso ((X.glued x hx).restrict le_rfl (δ.δ 0).pos hS).dom), r ∈ U₁ →
        (∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1), X.pr x y ∈ S → y ∈ partSet Φ P) → (∀ i, ∀ z ∈ C i, ∃ s ∈ V' i, (X.glued x hx).dom.incl hS.clopen (e.φ (Y.pr r z)) = X.pr x s) →
          ∀ s ∈ W, ∀ ζ, (X.glued x hx).dom.incl hS.clopen ζ = X.pr x s → ∃ z ∈ V, z ∈ MultiDisks.dom Y.𝓕.𝔅.𝒟 (gluePar r.1) ∧ ζ = e.φ (Y.pr r z) := by
  by_cases hs₀ : s₀ ∈ partSet Φ P
  · obtain ⟨z₀, rfl⟩ := exists_partIncl (Ψ := Ψ) hs₀ ht
    have hz₀ : z₀ ∉ Y.B.punct ∪ (NodedSurface.sigma Y.Y).nodalPts := fun h => h₀ (partIncl_special h)
    obtain ⟨G, B, g1, g2, -, g4, g5, g6⟩ := exists_connected_nhds hz₀ (hV.mem_nhds (hV₀ z₀ rfl))
    have hF : Core Y (B \ G) := ⟨g6.1.diff g1, fun z hz => g6.2 z hz.1⟩
    have hF' := core_partIncl (Φ := Φ) (P := P) (Ψ := Ψ) hF
    obtain ⟨N, K, n1, n2, n3, n4, n5, n6⟩ := exists_connected_nhds h₀ (G := (partIncl Φ P Ψ '' (B \ G))ᶜ) (hF'.1.isClosed.isOpen_compl.mem_nhds (by
      rintro ⟨z, hz, h⟩
      exact hz.2 (partIncl_injective h ▸ g2)))
    obtain ⟨T, t1, t2, t3⟩ := exists_core_between X hF' n6.1.isClosed.isOpen_compl (fun s hs hK => n5 hK hs)
    refine ⟨N, n1.mem_nhds n2, {r | B ⊆ MultiDisks.dom Y.𝓕.𝔅.𝒟 (gluePar r.1)}, (CenterFam.visible_center (A := Y.toFam) (K := B) g6).mono fun r h z hz => (h z hz).1, fun i => cond i {z₀} (B \ G), fun i => cond i N (interior T), ?_, ?_, ?_, ?_⟩
    · rintro (_ | _)
      · exact hF
      · exact ⟨isCompact_singleton, fun z hz => by rw [mem_singleton_iff.1 hz]; exact hz₀⟩
    · rintro (_ | _)
      · exact isOpen_interior
      · exact n1
    · rintro (_ | _) z hz
      · exact t2 ⟨z, hz, rfl⟩
      · rw [mem_singleton_iff.1 hz]; exact n2
    filter_upwards [eventually_core_nhds n3 n4 n6 t1 (disjoint_left.2 fun s hs hK => t3 hs hK)] with x ⟨k1, k2, k3⟩ hx S m hS r hr e hrU hmem hnear s hs ζ hζ
    obtain ⟨a1, a2⟩ := isEmb_along hS e
    let G' : (Y.glued r hr).dom.S → (X.glued x hx).dom.S := fun ζ => (X.glued x hx).dom.incl hS.clopen (e.φ ζ)
    have hrU : B ⊆ MultiDisks.dom Y.𝓕.𝔅.𝒟 (gluePar r.1) := hrU
    let M : Set (X.glued x hx).dom.S := X.pr x '' (N ∩ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1))
    have hζ' : G' (e.symm.φ ζ) = X.pr x s := (congrArg _ (e.φ_symm_apply ζ)).trans hζ
    have hζM : G' (e.symm.φ ζ) ∈ M := ⟨s, ⟨hs, k1 hs⟩, hζ'.symm⟩
    have hM : IsPreconnected (G' ⁻¹' M) := isPreconnected_lift a1 (by rw [a2]; exact hS.clopen) k2 hζM
    have o1 : IsOpen (X := (Y.glued r hr).dom.S) (Y.pr r '' G) := MultiDisks.isOpen_image (Y.𝓕.agrees_parO r) g1 (g4.trans hrU)
    have o2 : IsClosed (X := (Y.glued r hr).dom.S) (Y.pr r '' B) := (g6.1.image_of_continuousOn fun z hz => (MultiDisks.continuousAt_proj (Y.𝓕.agrees_parO r) (hrU hz)).continuousWithinAt).isClosed
    have h1 : G' ⁻¹' M ⊆ Y.pr r '' G := by
      refine hM.subset_left_of_subset_union o1 o2.isOpen_compl (disjoint_left.2 fun w hw hw' => hw' (image_mono g4 hw)) (fun w hw => ?_) ?_
      · by_cases hB : w ∈ Y.pr r '' B
        · obtain ⟨z, hz, rfl⟩ := hB
          by_cases hG : z ∈ G
          · exact Or.inl ⟨z, hG, rfl⟩
          · obtain ⟨s', s1, s2⟩ := hnear false z ⟨hz, hG⟩
            have hw : G' (Y.pr r z) ∈ M := hw
            rw [show G' (Y.pr r z) = X.pr x s' from s2] at hw
            exact absurd hw (k3 s' (interior_subset s1))
        · exact Or.inr hB
      · obtain ⟨s', s1, s2⟩ := hnear true z₀ rfl
        exact ⟨Y.pr r z₀, show G' (Y.pr r z₀) ∈ M from ⟨s', ⟨s1, k1 s1⟩, s2.symm⟩, z₀, g2, rfl⟩
    obtain ⟨z, hz, h2⟩ := h1 hζM
    exact ⟨z, g5 (g4 hz), hrU (g4 hz), ((congrArg e.φ h2).trans (e.φ_symm_apply ζ)).symm⟩
  · obtain ⟨N, K, n1, n2, n3, n4, n5, n6⟩ := exists_connected_nhds h₀ (G := (partSet Φ P)ᶜ) ((isRange_partSet Φ P).clopen.1.isOpen_compl.mem_nhds hs₀)
    refine ⟨N, n1.mem_nhds n2, univ, univ_mem, fun _ => ∅, fun _ => univ, fun _ => ⟨isCompact_empty, fun _ h => h.elim⟩, fun _ => isOpen_univ, fun _ _ h => h.elim, ?_⟩
    filter_upwards [CenterFam.visible_center (A := X.toFam) (K := K) n6] with x k hx S m hS r hr e _ hmem _ s hs ζ hζ
    refine absurd (hmem s (k s (n4 hs)).1 ?_) (n5 (n4 hs))
    exact (congrArg (· ∈ S) hζ).mp ((X.glued x hx).dom.incl_mem hS.clopen ζ)

variable {Φ P Ψ}

/-- A test of the part with given sets. -/
theorem exists_partTest {ι : Type} [Finite ι] {C : ι → Set (NodedSurface.sigma Y.Y).S} {V : ι → Set (NodedSurface.sigma X.Y).S} (hC : ∀ i, Core Y (C i)) (hV : ∀ i, IsOpen (V i)) (h : ∀ i, ∀ z ∈ C i, partIncl Φ P Ψ z ∈ V i) :
    ∃ 𝒩₁ : PartTest Φ P Ψ, ∀ R : (NodedSurface.sigma Y.Y).S → (NodedSurface.sigma X.Y).S → Prop, (∀ j, ∀ z ∈ 𝒩₁.C () j, ∃ s ∈ 𝒩₁.V () j, R z s) → ∀ i, ∀ z ∈ C i, ∃ s ∈ V i, R z s := by
  obtain ⟨m, ⟨ε⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨⟨fun _ => m, fun _ j => C (ε.symm j), fun _ j => V (ε.symm j), fun _ j => (hC _).1, fun _ j => (hC _).2, fun _ j => hV _, fun _ j z hz s hs => by rw [(partRel_iff Φ P Ψ z s).1 hs]; exact h _ z hz⟩, fun R hR i z hz => ?_⟩
  have h1 := hR (ε i) z (by change z ∈ C (ε.symm (ε i)); rwa [ε.symm_apply_apply])
  change ∃ s ∈ V (ε.symm (ε i)), R z s at h1
  rwa [ε.symm_apply_apply] at h1

variable (Φ P Ψ)

/-- **The reversed test**: for a suitable test every point of the part over a point `s ∈ C` belongs to a point of `Y` near the point over `s`. -/
theorem exists_reversed_test {C : Set (NodedSurface.sigma X.Y).S} (hC : IsCompact C) (hC' : ∀ s ∈ C, s ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts ∧ ¬ X.B.IsTrivialCyl s) {V : Set (NodedSurface.sigma Y.Y).S} (hV : IsOpen V) (hCV : ∀ s ∈ C, ∀ z, partIncl Φ P Ψ z = s → z ∈ V) :
    ∃ U₁ ∈ 𝓝 Y.center, ∃ 𝒩₁ : PartTest Φ P Ψ, ∀ᶠ x in 𝓝 X.center, ∀ (hx : x ∈ X.O) (S : Set (X.glued x hx).dom.S) (m : ℕ) (hS : (X.glued x hx).data.IsPart S m m) (r : Y.Sp 0) (hr : r ∈ Y.O) (e : (Y.glued r hr).dom.Iso ((X.glued x hx).restrict le_rfl (δ.δ 0).pos hS).dom) (ℓ' : ℝ),
      r ∈ U₁ → IsVisibleAlong Φ P Ψ 𝒩₁ ℓ' hx hS hr e → ∀ s ∈ C, ∀ ζ, (X.glued x hx).dom.incl hS.clopen ζ = X.pr x s → ∃ z ∈ V, z ∈ MultiDisks.dom Y.𝓕.𝔅.𝒟 (gluePar r.1) ∧ ζ = e.φ (Y.pr r z) := by
  choose W hW U₁ hU₁ C₁ V₁ h1 h2 h3 h4 using fun s : C => exists_reversed_local Φ P Ψ (hC' s.1 s.2).1 (hC' s.1 s.2).2 hV (hCV s.1 s.2)
  obtain ⟨t, ht⟩ := hC.elim_nhds_subcover' (fun s hs => W ⟨s, hs⟩) fun s hs => hW ⟨s, hs⟩
  obtain ⟨𝒩₁, h𝒩⟩ := exists_partTest (Φ := Φ) (P := P) (Ψ := Ψ) (ι := t × Bool) (C := fun i => C₁ i.1.1 i.2) (V := fun i => V₁ i.1.1 i.2) (fun i => h1 _ _) (fun i => h2 _ _) fun i => h3 _ _
  refine ⟨⋂ i : t, U₁ i.1, iInter_mem.2 fun i => hU₁ i.1, 𝒩₁, ?_⟩
  filter_upwards [eventually_all.2 fun i : t => h4 i.1] with x hx4 hx S m hS r hr e ℓ' hrU hvis s hs ζ hζ
  obtain ⟨s₀, hs₀, hsW⟩ := mem_iUnion₂.1 (ht hs)
  exact hx4 ⟨s₀, hs₀⟩ hx S m hS r hr e (mem_iInter.1 hrU ⟨s₀, hs₀⟩) (fun y hy h => (hvis.mem_iff y hy).1 h) (fun i z hz => h𝒩 (fun z s => (X.glued x hx).dom.incl hS.clopen (e.φ (Y.pr r z)) = X.pr x s) hvis.near (⟨s₀, hs₀⟩, i) z hz) s hsW ζ hζ

/-! ## 5. The hidden points -/

/-- **Hidden points of `Y` are hidden in `X`**: for a suitable test the identification maps the points of large depth at the punctures of `Y` to points which come only from points of depth `> ℓ` at the punctures of `X` and from points of trivial cylinders. -/
theorem exists_hidden_subset (ℓ : ℝ) : ∃ U₁ ∈ 𝓝 Y.center, ∃ (𝒩₁ : PartTest Φ P Ψ) (ℓ₁ : ℝ), ∀ ℓ' ≥ ℓ₁, ∀ᶠ x in 𝓝 X.center, ∀ (hx : x ∈ X.O) (S : Set (X.glued x hx).dom.S) (m : ℕ) (hS : (X.glued x hx).data.IsPart S m m) (r : Y.Sp 0) (hr : r ∈ Y.O) (e : (Y.glued r hr).dom.Iso ((X.glued x hx).restrict le_rfl (δ.δ 0).pos hS).dom),
      r ∈ U₁ → IsVisibleAlong Φ P Ψ 𝒩₁ ℓ' hx hS hr e → ∀ ζ ∈ ChartData.hidden r ℓ', (X.glued x hx).dom.incl hS.clopen (e.φ ζ) ∈ hiddenT x ℓ := by
  have hlc : LocallyConnectedSpace (NodedSurface.sigma X.Y).S := ChartedSpace.locallyConnectedSpace E2 _
  -- the compact set of the visible points
  let D : Set (NodedSurface.sigma X.Y).S := discPart (X := X.Srf) X.𝓕.𝔅.chart X.B.punct ℓ
  have hD : IsOpen D := by
    have : D = ⋃ z ∈ X.B.punct, (X.𝓕.𝔅.chart z).source ∩ (fun q => ‖X.𝓕.𝔅.chart z q‖) ⁻¹' Iio (Real.exp (-2 * Real.pi * ℓ)) := by
      ext q; simp only [D, discPart, mem_ofPred_eq, mem_iUnion₂, exists_prop, mem_inter_iff, mem_preimage, mem_Iio]
    rw [this]
    exact isOpen_biUnion fun z _ => (X.𝓕.𝔅.chart z).continuousOn.norm.isOpen_inter_preimage (X.𝓕.𝔅.chart z).open_source isOpen_Iio
  have hTr : IsOpen {y | X.B.IsTrivialCyl y} := isOpen_iff_mem_nhds.2 fun y hy => by
    filter_upwards [isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := y))] with y' hy'
    exact (X.B.isTrivialCyl_congr (connectedComponent_eq hy')).1 hy
  let K : Set (NodedSurface.sigma X.Y).S := partSet Φ P \ (D ∪ {y | X.B.IsTrivialCyl y})
  have hK : IsCompact K := ((isRange_partSet Φ P).clopen.1.sdiff (hD.union hTr)).isCompact
  have hKp : ∀ y ∈ K, y ∉ X.B.punct := fun y hy h => hy.2 (Or.inl ⟨y, h, ((X.𝓕.𝔅.isHolChart (Or.inl h)).1).1, by rw [((X.𝓕.𝔅.isHolChart (Or.inl h)).1).2.1, norm_zero]; exact Real.exp_pos _⟩)
  choose N A V y₁ n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 using fun y : K => exists_nbhd (hKp y.1 y.2)
  have hz : ∀ y : K, ∃ z, partIncl Φ P Ψ z = y₁ y := fun y => exists_partIncl ((isRange_partSet Φ P).clopen.connectedComponent_subset y.2.1 (n10 y)) fun h => y.2.2 (Or.inr ((X.B.isTrivialCyl_congr (connectedComponent_eq (n10 y))).2 h))
  choose z hz using hz
  have hz' : ∀ y : K, z y ∉ Y.B.punct ∪ (NodedSurface.sigma Y.Y).nodalPts := fun y h => n9 y (hz y ▸ partIncl_special h)
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun y hy => N ⟨y, hy⟩) fun y hy => (n1 ⟨y, hy⟩).mem_nhds (n2 ⟨y, hy⟩)
  -- the depth `ℓ₁`
  let A' : Set (NodedSurface.sigma X.Y).S := ⋃ i : t, A i.1
  have hA' : IsClosed A' := isClosed_iUnion_of_finite fun i => n3 _
  obtain ⟨ℓ₂, hℓ₂⟩ := exists_discPart_disjoint (X := Y.Srf) (K := partIncl Φ P Ψ ⁻¹' A' ∪ ⋃ i : t, {z i.1}) Y.hB.finite_punct (fun z _ => isHolChart_discs Y z) ((hA'.preimage continuous_partIncl).union (isClosed_iUnion_of_finite fun i => isClosed_singleton)) (by
    rintro w hw (h | h)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      refine n5 i.1 _ ?_ hi
      rw [← mem_punct_partBase Φ]
      rw [← mem_punct_partBase Ψ] at hw
      exact hw.imp ((isDrop_partIncl Φ P Ψ).posAll w).2 ((isDrop_partIncl Φ P Ψ).negAll w).2
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact hz' i.1 (Or.inl (mem_singleton_iff.1 hi ▸ hw)))
  let ℓ₁ : ℝ := max ℓ₂ 0 + 1
  have hℓ₁ : 0 < ℓ₁ := by have := le_max_right ℓ₂ 0; simp only [ℓ₁]; linarith
  have hℓ₁₂ : ℓ₂ < ℓ₁ := by have := le_max_left ℓ₂ 0; simp only [ℓ₁]; linarith
  have hrim : Core Y (rim Y ℓ₁) := core_rim hℓ₁
  obtain ⟨T, t1, t2, t3⟩ := exists_core_between X (core_partIncl (Φ := Φ) (P := P) (Ψ := Ψ) hrim) hA'.isOpen_compl (by
    rintro _ ⟨w, hw, rfl⟩ h
    exact hℓ₂ w (Or.inl h) (rim_subset hℓ₁₂ hw))
  -- the test
  obtain ⟨𝒩₁, h𝒩⟩ := exists_partTest (Φ := Φ) (P := P) (Ψ := Ψ) (ι := Option t) (C := fun i => i.elim (rim Y ℓ₁) fun i => {z i.1}) (V := fun i => i.elim (interior T) fun i => V i.1)
    (by rintro (_ | i); exacts [hrim, ⟨isCompact_singleton, fun w hw => by rw [mem_singleton_iff.1 hw]; exact hz' _⟩]) (by rintro (_ | i); exacts [isOpen_interior, n6 _])
    (by
      rintro (_ | i) w hw
      · exact t2 ⟨w, hw, rfl⟩
      · rw [mem_singleton_iff.1 hw, hz]; exact n8 _)
  refine ⟨_, (eventually_class (Y := Y) hℓ₁).and (eventually_all.2 fun i : t => eventually_shallow (X := Y) (K := {z i.1}) ⟨isCompact_singleton, fun w hw => by rw [mem_singleton_iff.1 hw]; exact hz' _⟩ (Real.exp_pos (-2 * Real.pi * ℓ₁))), 𝒩₁, ℓ₁, fun ℓ' hℓ' => ?_⟩
  filter_upwards [eventually_all.2 fun i : t => n11 i.1 T t1 (disjoint_left.2 fun s hs h => t3 hs (mem_iUnion.2 ⟨i, h⟩))] with x hx' hx S m hS r hr e hrU hvis ζ hζ y hy hyζ
  obtain ⟨hr1, hr2⟩ := hrU
  by_contra hcon
  obtain ⟨a1, a2⟩ := isEmb_along hS e
  let G' : (Y.glued r hr).dom.S → (X.glued x hx).dom.S := fun ζ => (X.glued x hx).dom.incl hS.clopen (e.φ ζ)
  have hyζ : X.pr x y = G' ζ := hyζ
  have hyS : X.pr x y ∈ S := (congrArg (· ∈ S) hyζ).mpr ((X.glued x hx).dom.incl_mem hS.clopen _)
  have hyK : y ∈ K := ⟨(hvis.mem_iff y hy).1 hyS, hcon⟩
  obtain ⟨y₀, hy₀, hyN⟩ := mem_iUnion₂.1 (ht hyK)
  let i : t := ⟨y₀, hy₀⟩
  obtain ⟨k1, k2, k3⟩ := hx' i
  let M : Set (X.glued x hx).dom.S := X.pr x '' (N i.1 ∩ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1))
  have hζM : G' ζ ∈ M := ⟨y, ⟨hyN, hy⟩, hyζ⟩
  have hM : IsPreconnected (G' ⁻¹' M) := isPreconnected_lift a1 (by rw [a2]; exact hS.clopen) k2 hζM
  have hnear := h𝒩 (fun z s => (X.glued x hx).dom.incl hS.clopen (e.φ (Y.pr r z)) = X.pr x s) hvis.near
  refine hℓ₂ (z i.1) (Or.inr (mem_iUnion.2 ⟨i, rfl⟩)) (discPart_anti _ _ hℓ₁₂.le (hr1 (G' ⁻¹' M) hM (fun q hq _ h => ?_) ⟨ζ, hζM, hidden_anti r hℓ' hζ⟩ (z i.1) (hr2 i rfl) ?_))
  · obtain ⟨s, s1, s2⟩ := hnear none q hq
    have h : G' (Y.pr r q) ∈ M := h
    rw [show G' (Y.pr r q) = X.pr x s from s2] at h
    exact k3 s (interior_subset s1) h
  · obtain ⟨s, s1, s2⟩ := hnear (some i) (z i.1) rfl
    exact show G' (Y.pr r (z i.1)) ∈ M from ⟨s, ⟨n7 _ s1, k1 s1⟩, s2.symm⟩

end Main

end SFT
