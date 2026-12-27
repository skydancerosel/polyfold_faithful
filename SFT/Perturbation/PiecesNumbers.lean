/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SFT.Perturbation.PieceLimitsVisible
import SFT.Perturbation.PiecesNearFamily

/-!
# The numbers of the pieces near a building

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 10, 12.3 and §18.1.

* `mem_image_proj_iff`: if the image of a part `W` in the glued surface is open and closed, then it contains only points of `W`;
* `isDrop_partInv_eq`: area, Euler characteristic and number of marked points do not change if trivial floors are removed;
* `IsPieceAt.partInv_bld`: these numbers for the pieces of the members near the centre;
* **`piecesVisiblyNear_numbers`**: the pieces of `Ψ(x)` are visibly near parts of `p` and have the same numbers.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open BuildingData NodedSurface BuildingDisks SmallDiskStructure SFT.Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n}

/-! ## 1. Images of parts -/

section Image

variable {I : Type} [Finite I] {Y : I → NodalSurface 0} {𝒟 : MultiDisks Y} {a : MultiPar Y} {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝒟 c).AgreesOn (k c))

/-- Every component of `S` contains a point which is identified with no other point. -/
theorem exists_mem_dom_alone (y : (NodedSurface.sigma Y).S) : ∃ q ∈ 𝒟.dom a, (∀ V : Set (NodedSurface.sigma Y).S, IsClopen V → (q ∈ V ↔ y ∈ V)) ∧ ∀ q' ∈ 𝒟.dom a, 𝒟.proj a hk q = 𝒟.proj a hk q' → q = q' := by
  by_cases hy : y ∈ 𝒟.core a
  · exact ⟨y, MultiDisks.core_subset_dom hy, fun _ _ => Iff.rfl, fun q' h h' => MultiDisks.eq_of_proj_eq hk hy h h'⟩
  obtain ⟨c, y⟩ := y
  have h1 : ¬ ∀ x : General.nodalPts (Y c), (a c).at' x ≠ 0 → y ∉ (𝒟 c).cdisk x 1 := hy
  push Not at h1
  obtain ⟨x, h0, hx⟩ := h1
  have h2 : (𝒟 c).pt x 1 ∈ (𝒟 c).cdisk x 1 := SmallDiskStructure.pt_mem_cdisk (by simp) (by simp)
  have hq : (⟨c, (𝒟 c).pt x 1⟩ : (NodedSurface.sigma Y).S) ∈ 𝒟.dom a := by
    refine (SmallDiskStructure.mem_dom_iff h2).2 fun _ => ?_
    rw [SmallDiskStructure.chart_pt (by simp), norm_one]; exact (a c).norm_lt x
  refine ⟨_, hq, fun V hV => ?_, fun q' hq' h => ?_⟩
  · have h3 := MultiDisks.isPreconnected_disc (𝒟 := 𝒟) c x
    exact ⟨fun h => h3.subset_isClopen hV ⟨_, ⟨_, h2, rfl⟩, h⟩ ⟨_, hx, rfl⟩, fun h => h3.subset_isClopen hV ⟨_, ⟨_, hx, rfl⟩, h⟩ ⟨_, h2, rfl⟩⟩
  · refine ((MultiDisks.proj_eq_iff hk hq hq').1 h).resolve_right ?_
    rintro ⟨c', w, q₁, q₂, e1, -, hr⟩
    obtain rfl : c' = c := (congrArg Sigma.fst e1).symm
    obtain rfl : (𝒟 c').pt x 1 = q₁ := sigma_mk_injective (β := fun c => (Y c).S) e1
    have h4 := hr.2.1
    obtain rfl : w = x := SmallDiskStructure.eq_of_mem (disk_subset_cdisk _ _ h4) h2
    have h5 := h4.2
    rw [SmallDiskStructure.chart_pt (by simp), norm_one] at h5
    exact lt_irrefl _ h5

/-- **If the image of the part `W` is open and closed, then it contains only points of `W`.** -/
theorem mem_image_proj_iff {W : Set (NodedSurface.sigma Y).S} (hW : IsClopen W) (hW' : IsClopen (𝒟.proj a hk '' (W ∩ 𝒟.dom a))) {y : (NodedSurface.sigma Y).S} (hy : y ∈ 𝒟.dom a) :
    𝒟.proj a hk y ∈ 𝒟.proj a hk '' (W ∩ 𝒟.dom a) ↔ y ∈ W := by
  refine ⟨fun h => ?_, fun h => ⟨y, ⟨h, hy⟩, rfl⟩⟩
  have := Fintype.ofFinite I
  obtain ⟨V, hV, h1⟩ := exists_clopen_lift hk hW'
  obtain ⟨q, hq, h2, h3⟩ := exists_mem_dom_alone (a := a) hk y
  obtain ⟨q', ⟨h4, h5⟩, h6⟩ := (h1 q hq).2 ((h2 V hV).2 ((h1 y hy).1 h))
  obtain rfl := h3 q' h5 h6.symm
  exact (h2 W hW).1 h4

end Image

/-! ## 2. The numbers without the trivial floors -/

/-- **Area, Euler characteristic and number of marked points of a range of floors do not change if the trivial floors are removed.** -/
theorem isDrop_partInv_eq [CompactSpace Q] {X Y : NodedSurface} {B : BuildingData H X} {C : BuildingData H Y} {W : Set X.S} {l m : ℕ} {ε : Y.S → X.S} (D : IsDrop B W m C ε) (hW : B.IsRange W l m) {κ : ℕ} {δ₁ : OrbitsStar H → ℝ}
    (hB : B.IsBuilding κ δ₁) (hC : C.IsBuilding κ δ₁) (hκ : 3 ≤ κ) (hδ : ∀ o, 0 < δ₁ o) : C.partInv univ = B.partInv W := by
  have hr : IsClopen (range ε) := D.emb.isClopen_range
  have hpre : ε ⁻¹' range ε = univ := preimage_range ε
  have h0 : range ε ⊆ W := fun x hx => (D.range.subset hx).1
  have h1 : C.partInv univ = B.partInv (range ε) := by
    have hn : ∀ (A : Set X.S) (A' : Set Y.S), (∀ y, ε y ∈ A ↔ y ∈ A') → (A' ∩ univ).ncard = (A ∩ range ε).ncard := fun A A' hA => by
      rw [inter_univ, ← ncard_image_of_injective _ D.emb.injective]
      congr 1
      ext x
      constructor
      · rintro ⟨y, h1, rfl⟩
        exact ⟨(hA y).2 h1, y, rfl⟩
      · rintro ⟨h1, y, rfl⟩
        exact ⟨y, (hA y).1 h1, rfl⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · have hu : C.u = fun y => B.u (ε y) := funext D.u
      have h2 := D.emb.surfaceIntegral_eq (hB.integrable hκ hδ) (hu ▸ hC.integrable hκ hδ) hr le_rfl
      rw [hpre, ← hu] at h2
      exact h2
    · change C.partEuler _ = B.partEuler _
      rw [hC.partEuler_eq, hB.partEuler_eq, hn (B.special \ B.mark) (C.special \ C.mark) fun y => and_congr (D.special_iff hW hB hC y) (not_congr (D.mark y))]
      have hne : Nonempty Y.S := by obtain ⟨y, -⟩ := hC.nontrivial 0 (Nat.zero_le _); exact ⟨y⟩
      let e := D.emb.emb.toOpenPartialHomeomorph
      have h3 := SFT.halfEuler_eq e (by exact isClosed_univ) (by rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact hr.1)
      rw [IsOpenEmbedding.toOpenPartialHomeomorph_source, IsOpenEmbedding.toOpenPartialHomeomorph_target] at h3
      rw [h3]
    · exact hn _ _ D.mark
  have h2 : B.partInv (W \ range ε) = 0 := hB.partInv_trivial hκ hδ (hW.clopen.diff hr) fun x hx => by
    by_contra ht
    exact hx.2 (D.range.superset ⟨hx.1, hW.floor_le x hx.1, x, hx.1, rfl, ht⟩)
  have h3 := hB.partInv_union hκ hδ hr (hW.clopen.diff hr) disjoint_sdiff_right
  rw [union_diff_cancel h0, h2, add_zero] at h3
  exact h1.trans h3.symm

/-! ## 3. The numbers of the pieces near the centre -/

variable {J : H.CompatibleJ} {δ : WeightSequence J}

/-- The numbers of a part of a building. -/
theorem partInv_restrict {κ : ℕ} {δ₁ : OrbitsStar H → ℝ} (α : Building H κ δ₁) (hκ : 3 ≤ κ) (hδ : ∀ o, 0 < δ₁ o) {W : Set α.dom.S} {l h : ℕ} (hW : α.data.IsPart W l h) : (α.restrict hκ hδ hW).data.partInv univ = α.data.partInv W := by
  have h1 := hW.agree.partInv_eq α.isBuilding (α.restrict hκ hδ hW).isBuilding hκ hδ hW.clopen (α.dom.range_incl hW.clopen).superset
  have h2 : α.dom.incl hW.clopen ⁻¹' W = univ := eq_univ_of_forall fun y => (α.dom.range_incl hW.clopen).subset ⟨y, rfl⟩
  rw [h2] at h1
  exact h1

/-- The numbers of a part, in the surfaces of the charts. -/
theorem partInv_partSet [CompactSpace Q] {p : Building H 3 (δ.δ 0).δ} {X : ChartData δ} (Φ : Building.Iso p (X.glued X.center X.center_mem)) (P : PartData p) : (partBase Φ).partInv (partSet Φ P) = P.y.data.partInv univ := by
  obtain ⟨Θ, hΘ⟩ := exists_baseIso Φ
  have h1 := Building.partInv_iso Θ le_rfl (δ.δ 0).pos (isRange_partSet Φ P).clopen
  have h2 := Building.partInv_iso (readIso Φ) le_rfl (δ.δ 0).pos P.range.clopen
  have h3 : Θ.φ.φ ⁻¹' partSet Φ P = (readIso Φ).φ.φ ⁻¹' P.W := by
    ext s
    change Θ.φ.φ s ∈ partSet Φ P ↔ _
    rw [hΘ]; rfl
  exact (h1.symm.trans ((congrArg _ h3).trans h2)).trans (isDrop_partInv_eq P.drop P.range p.isBuilding P.y.isBuilding le_rfl (δ.δ 0).pos).symm

/-- **The numbers of the points over a part** are those of the part. -/
theorem partInv_isPieceAt [CompactSpace Q] {p : Building H 3 (δ.δ 0).δ} {X : ChartData δ} {Φ : Building.Iso p (X.glued X.center X.center_mem)} (P₁ : PartData p) {P F : Set (NodedSurface.sigma X.Y).S} {𝓕 : BuildingFamily (partBase Φ) P F} {N : ℕ} {L : BaseLoops (partBase Φ) N}
    {β : ℝ → ℝ} {p' : (𝓕.PSp N (partBase_isBuilding Φ)) 0} (hp : IsMember 𝓕 L β p') (ha : SameAreas (𝓕.agrees_parO p') H (partBase Φ).u (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p') p'.1).u)
    (hq : IsPieceAt 𝓕 L β (partSet Φ P₁) P₁.l P₁.h p') : (hp.bld.restrict le_rfl (δ.δ 0).pos hq.isPart).data.partInv univ = P₁.y.data.partInv univ := by
  have h2 := partInv_glueBuilding (𝓕.agrees_parO p') ha (isRange_partSet Φ P₁).clopen hq.isPart.clopen fun y hy => mem_image_proj_iff _ (isRange_partSet Φ P₁).clopen hq.isPart.clopen hy
  exact (partInv_restrict hp.bld le_rfl (δ.δ 0).pos hq.isPart).trans (h2.trans (partInv_partSet Φ P₁))

/-- **The pieces of `Ψ(x)` are visibly near parts of `p`** (`piecesVisiblyNear`), **and have the area, the Euler characteristic and the number of marked points of these parts.** -/
theorem piecesVisiblyNear_numbers [CompactSpace Q] [HasProperEmbedding E Q] {K' : Type} [PartKeys δ K'] {a : K'} {p : Building H 3 (δ.δ 0).δ} (hpa : DataKeys.Mem a p) (hcyl : p.CylHolomorphic) {X : ChartData δ} (hX : X.IsFull) {Φ : Building.Iso p (X.glued X.center X.center_mem)} (𝒞 : PartCover Φ a) (ℓ : ℝ) :
    ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O, letI := DataKeys.part a (X.glued x hx); 𝒞.AllNear hx fun i c => 𝒞.VisiblyNear i hx c ℓ ∧ ((X.glued x hx).piece c).data.partInv univ = (𝒞.P i).y.data.partInv univ := by
  have := 𝒞.fin
  choose K hKc hKi hKV using fun i => exists_test_nhds Φ (𝒞.P i) (𝒞.Φc i) (𝒞.𝒩 i)
  have h1 : ∀ i, ∃ V : (NodedSurface.sigma X.Y).S → Set (NodedSurface.sigma X.Y).S, (∀ z, V z ∈ 𝓝 z) ∧ ((𝒞.P i).h ≤ p.data.top → ∀ A : PieceFam (partBase_isBuilding Φ), (∀ z ∈ (partBase Φ).punct ∪ (NodedSurface.sigma X.Y).nodalPts, (A.𝓕.𝔅.chart z).symm '' closedBall 0 1 ⊆ V z) →
      ∀ᶠ p' in 𝓝 A.center, ∀ hq : IsPieceAt A.𝓕 A.L A.β (partSet Φ (𝒞.P i)) (𝒞.P i).l (𝒞.P i).h p', 𝒞.HasVisibleMember i A hq ℓ (K i)) := fun i => by
    by_cases hh : (𝒞.P i).h ≤ p.data.top
    · obtain ⟨V, hV, h⟩ := 𝒞.exists_visible_member hcyl i hh ℓ (fun j z hz => hKi i j ⟨z, hz, rfl⟩) (hKc i) fun j s hs => (hKV i j hs).2
      exact ⟨V, hV, fun _ => h⟩
    · exact ⟨fun _ => univ, fun _ => univ_mem, fun h => absurd h hh⟩
  choose V hV hvis using h1
  obtain ⟨Va, hVa, harea⟩ := exists_areas_near (δ := δ) (partBase_isBuilding Φ)
  obtain ⟨A, hA⟩ := exists_pieceFam (partBase_isBuilding Φ) X.hβ (U := fun z => (⋂ i, V i z) ∩ Va z) fun z => inter_mem (iInter_mem.2 fun i => hV i z) (hVa z)
  have h2 := harea A.𝓕 (fun z hz => (hA z hz).trans inter_subset_right) A.L A.hβ A.h₀
  have h3 : ∀ᶠ p' in 𝓝 A.center, ∀ i, (𝒞.P i).h ≤ p.data.top → ∀ hq : IsPieceAt A.𝓕 A.L A.β (partSet Φ (𝒞.P i)) (𝒞.P i).l (𝒞.P i).h p', 𝒞.HasVisibleMember i A hq ℓ (K i) := eventually_all.2 fun i => by
    by_cases hh : (𝒞.P i).h ≤ p.data.top
    · exact (hvis i hh A fun z hz => (hA z hz).trans (inter_subset_left.trans (iInter_subset _ i))).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => absurd h hh
  obtain ⟨Θ, hΘ⟩ := exists_baseIso Φ
  have hT : IsTests Θ (T := Σ i, Fin ((𝒞.𝒩 i).m ())) (fun t => K t.1 t.2) fun t => (𝒞.𝒩 t.1).V () t.2 :=
    { isCompact := fun t => hKc t.1 t.2
      off := fun t => disjoint_left.2 fun s hs h => (hKV t.1 t.2 hs).2 (.inr h)
      isOpen := fun t => (𝒞.𝒩 t.1).isOpen () t.2
      mem := fun t s hs => (hKV t.1 t.2 (hΘ s ▸ hs)).1 }
  filter_upwards [A.tgt.exists_near_member X.hβ X.h₀ Θ (h2.and h3) hT, hX.eventually_mem Φ hpa] with x hx hxa hxO
  obtain ⟨p', ⟨k1, k2⟩, hp', e, hpass⟩ := hx (ChartData.isMember hxO)
  obtain ⟨i, h4, h5⟩ := 𝒞.exists_pieceParts hpa hp' (k1 hp') (α := X.glued x hxO) (hxa hxO) e
  refine ⟨i, fun c => ?_, h5⟩
  obtain ⟨hs, hq, hh, -, Ψ, hΨ⟩ := h4 c
  refine ⟨⟨?_, ((Building.partInv_iso Ψ le_rfl (δ.δ 0).pos isClopen_univ)).trans (partInv_isPieceAt _ hp' (k1 hp') hq)⟩, hs⟩
  obtain ⟨r, hr, e₂, hrU, hag, hC⟩ := k2 (i c) hh hq
  refine ⟨r, hr, e₂.trans Ψ.symm.φ, hrU, (hag.trans (Ψ.symm.agreesAlong le_rfl (δ.δ 0).pos (δ.δ 0).lt ∅)).mono (union_subset subset_rfl fun _ h => h.elim), fun j z hz => ?_⟩
  obtain ⟨y, hy, hyz⟩ := hC j z hz
  obtain ⟨s, hs, -, hsy⟩ := hpass ⟨i c, j⟩ y hy
  refine ⟨s, hs, e.φ.injective ?_⟩
  refine Eq.trans ?_ hsy.symm
  refine (hΨ _).symm.trans (Eq.trans ?_ hyz)
  exact congrArg _ (Ψ.φ.φ.apply_symm_apply _)

end SFT
