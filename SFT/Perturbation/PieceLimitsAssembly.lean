import SFT.Perturbation.InductionPieceLimits
import SFT.Perturbation.ProductPositionSystem
import SFT.Perturbation.PieceLimitsRange
import SFT.Perturbation.PieceLimitsPull

/-!
# The pieces of the members of a chart and the parts of the building at its centre

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 2.4, 12.3 and 13.

Let `X` be a chart at `p`, with `Φ : p ≅ Ψ_X(0)`, and `P = p|_c` a part of `p` with a chart `X_c`.

* `readIso Φ`: the isomorphism of the building at the centre of `X` with `p`; **`partBase Φ`**: the data of `p` on the surface `S_X`; `partSet Φ P`: the part on `S_X`; `partIncl Φ P Φc : S_{X_c} → S_X`: the inclusion.
* **`isRange_partSet`**, **`isDrop_partIncl`**, **`partRel_iff`**: `partIncl` is the inclusion of the building without the trivial floors, and the relation of the tests is its graph.
* **`Building.exists_piecesEquiv`**: an isomorphism of buildings gives a bijection of the pieces, with isomorphisms of the pieces over it.
* **`PartCover.exists_pieceParts`**: let `Ψ(x)` be isomorphic to a member of a family at `partBase Φ`. Every piece of `Ψ(x)` belongs to a part `P_i` of the cover, and it is the piece of the member over this part; every piece of `p` lies in the part of exactly one piece of `Ψ(x)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace SFT

open BuildingData NodedSurface BuildingDisks SmallDiskStructure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-! ## 1. The building at the centre on the surface of the chart -/

section Base

variable {p : Building H 3 (δ.δ 0).δ} {X : ChartData δ} (Φ : Building.Iso p (X.glued X.center X.center_mem))

/-- The isomorphism of the building at the centre of `X` with `p`. -/
def readIso : Building.Iso (bld X.hB) p := X.exists_isoCenter.choose.trans Φ.symm

theorem apply_readIso (s : (NodedSurface.sigma X.Y).S) : Φ.φ.φ ((readIso Φ).φ.φ s) = X.pr X.center s :=
  (Φ.φ.φ.apply_symm_apply _).trans (X.exists_isoCenter.choose_spec s)

/-- The data of `p` on the surface of `X`. -/
def partBase : BuildingData H (NodedSurface.sigma X.Y) := p.data.pull (readIso Φ).φ

theorem partBase_isBuilding : (partBase Φ).IsBuilding 3 (δ.δ 0).δ := p.isBuilding.pull _ le_rfl (δ.δ 0).pos

/-- The building at the centre of `X` is isomorphic to `partBase Φ`, by the identity. -/
theorem exists_baseIso : ∃ Θ : Building.Iso (bld X.hB) (bld (partBase_isBuilding Φ)), ∀ s, Θ.φ.φ s = s :=
  ⟨Building.Iso.ofRel (β := bld (partBase_isBuilding Φ)) (NodedSurface.Iso.refl _) (by
    change BuildingData.Rel _ ((partBase Φ).pull _)
    rw [BuildingData.pull_refl]
    exact (readIso Φ).rel), fun _ => rfl⟩

variable (P : PartData p) {Xc : ChartData δ} (Φc : Building.Iso P.y (Xc.glued Xc.center Xc.center_mem))

/-- The part on the surface of `X`. -/
def partSet : Set (NodedSurface.sigma X.Y).S := (readIso Φ).φ.φ ⁻¹' P.W

/-- The inclusion of the part, on the surfaces of the charts. -/
def partIncl (z : (NodedSurface.sigma Xc.Y).S) : (NodedSurface.sigma X.Y).S := (readIso Φ).φ.φ.symm (P.ε ((readIso Φc).φ.φ z))

theorem isRange_partSet : (partBase Φ).IsRange (partSet Φ P) P.l P.h := isRange_pull _ P.range

/-- **The data of the part on `S_{X_c}` are the data of `p` on `S_X` without the trivial floors.** -/
theorem isDrop_partIncl : IsDrop (partBase Φ) (partSet Φ P) P.h (partBase Φc) (partIncl Φ P Φc) := (P.drop.pullBase (readIso Φ).φ).pull (readIso Φc).φ

/-- **The relation of the tests is the graph of the inclusion.** -/
theorem partRel_iff (z : (NodedSurface.sigma Xc.Y).S) (s : (NodedSurface.sigma X.Y).S) : partRel Φ P Φc z s ↔ s = partIncl Φ P Φc z := by
  have h1 : Φc.φ.symm.φ (Xc.pr Xc.center z) = (readIso Φc).φ.φ z := by
    rw [← apply_readIso Φc]
    exact Φc.φ.φ.symm_apply_apply _
  unfold partRel partIncl
  rw [h1, ← apply_readIso Φ]
  exact ⟨fun h => ((readIso Φ).φ.φ.symm_apply_apply s).symm.trans (congrArg _ (Φ.φ.injective h)), fun h => congrArg _ ((congrArg _ h).trans ((readIso Φ).φ.φ.apply_symm_apply _))⟩

/-- The trivial cylinders are orbit cylinders. -/
theorem isOrbitCyl_partBase [CompactSpace Q] (hp : p.CylHolomorphic) (z z' : (NodedSurface.sigma X.Y).S) (h : (partBase Φ).IsCylPair z z') : (partBase Φ).IsOrbitCyl z' z :=
  isOrbitCyl_pull _ (hp.isOrbitCyl _ _ ((isCylPair_pull _ _ _).1 h))

/-- The special points of the part are mapped to special points only. -/
theorem partIncl_mem {z : (NodedSurface.sigma Xc.Y).S} (h : partIncl Φ P Φc z ∈ (partBase Φ).punct) : z ∈ (partBase Φc).punct := by
  have D := isDrop_partIncl Φ P Φc
  rcases h with h | h
  · exact .inl ((D.posAll z).1 h)
  · exact .inr ((D.negAll z).1 h)

end Base

/-! ## 2. The pieces of isomorphic buildings -/

/-- **An isomorphism of buildings gives a bijection of the pieces**, with isomorphisms of the pieces over it. -/
theorem Building.exists_piecesEquiv {α β : Building H 3 (δ.δ 0).δ} (f : Iso α β) : ∃ κ : α.floorPieces → β.floorPieces, Bijective κ ∧ ∀ c, ∃ g : Iso (α.piece c) (β.piece (κ c)), ∀ y, β.pieceIncl (κ c) (g.φ.φ y) = f.φ.φ (α.pieceIncl c y) := by
  choose κ g hg using fun c => exists_iso_piece_apply f c
  have hm : ∀ (α : Building H 3 (δ.δ 0).δ) (c : α.floorPieces) (z : (α.piece c).dom.S), α.pieceIncl c z ∈ pieceSet c := fun α c z => (α.dom.range_incl _).subset ⟨z, rfl⟩
  have hs : ∀ (α : Building H 3 (δ.δ 0).δ) (c : α.floorPieces), ∀ x ∈ pieceSet c, ∃ z, α.pieceIncl c z = x := fun α c x hx => (α.dom.range_incl _).superset hx
  refine ⟨κ, ⟨fun c c' h => ?_, fun d => ?_⟩, fun c => ⟨g c, hg c⟩⟩
  · by_contra hne
    obtain ⟨z, -⟩ := hs α c (pieceBase c) rfl
    have h1 : f.φ.φ (α.pieceIncl c z) ∈ pieceSet (κ c') := by rw [← h, ← hg]; exact hm _ _ _
    obtain ⟨w, hw⟩ := hs β (κ c') _ h1
    obtain ⟨z', rfl⟩ := (g c').φ.surjective w
    rw [hg] at hw
    exact disjoint_left.1 (pieceSet_disjoint hne) (hm α c z) (f.φ.injective hw ▸ hm α c' z')
  · obtain ⟨x, hx⟩ := f.φ.surjective (pieceBase d)
    have hx0 : ¬ α.data.IsTrivialCyl x := fun h => pieceBase_not d (hx ▸ (isTrivialCyl_iso f x).2 h)
    obtain ⟨c, hc⟩ := exists_pieceSet hx0
    obtain ⟨z, rfl⟩ := hs α c x hc
    refine ⟨c, ?_⟩
    by_contra hne
    exact disjoint_left.1 (pieceSet_disjoint hne) (hm β (κ c) ((g c).φ.φ z)) (by rw [hg, hx]; rfl)

/-- Parts with the same points and floors are isomorphic, over the inclusions. -/
theorem Building.exists_iso_restrict (α : Building H 3 (δ.δ 0).δ) {W W' : Set α.dom.S} {l h l' h' : ℕ} (hp : α.data.IsPart W l h) (hp' : α.data.IsPart W' l' h') (e : W = W') (e1 : l = l') (e2 : h = h') :
    ∃ g : Iso (α.restrict le_rfl (δ.δ 0).pos hp) (α.restrict le_rfl (δ.δ 0).pos hp'), ∀ y, α.dom.incl hp'.clopen (g.φ.φ y) = α.dom.incl hp.clopen y := by
  subst e e1 e2
  exact ⟨Iso.refl _, fun _ => rfl⟩

/-! ## 3. The pieces of the members near `p` -/

/-- **Every part of `Ψ(x)` belongs to a part of the cover.** Let `e` be an isomorphism of `Ψ(x)` with a member of a family at `partBase Φ` whose components have the areas of the components at the centre. Then every part `c` of `Ψ(x)` has an index `i_c` such that the points of the member over the part `P_{i_c}` form a part with one floor, whose inner interfaces are glued, and `e` restricts to an isomorphism of the part `c` with this part;
`c` and `P_{i_c}` have the same position. Every part of `p` lies in the part of exactly one `c`. -/
theorem PartCover.exists_pieceParts [CompactSpace Q] [HasProperEmbedding E Q] {K : Type} [PartKeys δ K] {a : K} {p : Building H 3 (δ.δ 0).δ} (hpa : DataKeys.Mem a p) {X : ChartData δ} {Φ : Building.Iso p (X.glued X.center X.center_mem)} (𝒞 : PartCover Φ a) {P F : Set (NodedSurface.sigma X.Y).S} {𝓕 : BuildingFamily (partBase Φ) P F} {N : ℕ} {L : BaseLoops (partBase Φ) N}
    {β : ℝ → ℝ} {p' : (𝓕.PSp N (partBase_isBuilding Φ)) 0} (hp : IsMember 𝓕 L β p') (ha : SameAreas (𝓕.agrees_parO p') H (partBase Φ).u (glueBuilding β 𝓕.𝔅 L (𝓕.agrees_parO p') p'.1).u) {α : Building H 3 (δ.δ 0).δ} (hα : DataKeys.Mem a α) (e : Building.Iso α hp.bld) :
    letI := DataKeys.part a α; letI := DataKeys.part a p
    ∃ i : α.floorPieces → 𝒞.ι, (∀ c, PartKeys.Side a α c p (𝒞.P (i c)) ∧ ∃ hq : IsPieceAt 𝓕 L β (partSet Φ (𝒞.P (i c))) (𝒞.P (i c)).l (𝒞.P (i c)).h p', (𝒞.P (i c)).h ≤ p.data.top ∧ (∀ m : Fin (partBase Φ).top, (𝒞.P (i c)).l ≤ m → (m : ℕ) < (𝒞.P (i c)).h → p'.1.1 m ≠ 0) ∧
        ∃ Ψ : Building.Iso (α.piece c) (hp.bld.restrict le_rfl (δ.δ 0).pos hq.isPart), ∀ y, hp.bld.dom.incl hq.isPart.clopen (Ψ.φ.φ y) = e.φ.φ (α.pieceIncl c y)) ∧
      ∀ b : p.floorPieces, ∃! c, Building.pieceSet b ⊆ (𝒞.P (i c)).W := by
  letI := DataKeys.part a α; letI := DataKeys.part a p; letI := DataKeys.part a hp.bld
  obtain ⟨W, h1, h2⟩ := exists_pieceRange hp ha
  obtain ⟨κ, hκ, hg⟩ := Building.exists_partsEquiv e (DataKeys.carries a α hp.bld hα e)
  choose hnt hW hW' l h hh hr hnext hl' hh' using h1
  let ξ := (readIso Φ).φ
  let Θ : Building.Iso (⟨_, partBase Φ, partBase_isBuilding Φ⟩ : Building H 3 (δ.δ 0).δ) p := Building.Iso.ofRel ξ (BuildingData.Rel.refl _)
  have hec : ∀ c, e.φ.φ '' Building.pieceSet c = Building.pieceSet (κ c) := fun c => by
    obtain ⟨g, hg⟩ := hg c
    have k1 : Set.range (α.pieceIncl c) = Building.pieceSet c := α.dom.range_incl _
    have k2 : Set.range (hp.bld.pieceIncl (κ c)) = Building.pieceSet (κ c) := hp.bld.dom.range_incl _
    rw [← k1, ← k2, ← range_comp]
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨g.φ.φ y, hg y⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨w, rfl⟩ := g.φ.surjective y
      exact ⟨w, (hg w).symm⟩
  have hξ : ∀ d s, ξ.φ s ∈ ξ.symm.φ ⁻¹' W d ↔ s ∈ W d := fun d s => Iff.of_eq (congrArg (· ∈ W d) (ξ.φ.symm_apply_apply s))
  -- the parts of `p` with these points fit
  have hnear : ∀ (c : α.floorPieces) (P : PartData p), P.W = ξ.symm.φ ⁻¹' W (κ c) → P.l = l (κ c) → P.h = h (κ c) → PartKeys.Fits a p P ∧ PartKeys.Side a α c p P := fun c P e1 e2 e3 => by
    have e4 : Θ.φ.φ ⁻¹' P.W = W (κ c) := by
      rw [e1]
      exact Set.ext fun s => hξ _ s
    refine PartKeys.near a p hpa Θ 𝓕 hp ha α e hα c P (e3.trans_le (hh _)) (fun y hy => ?_) ?_ ?_
    · rw [hec, hW' _ y hy, ← e4]; rfl
    · rw [e4, e2, e3]; exact hnext _
    · have k1 : Building.pieceFloor (κ c) = Building.pieceFloor c := by
        obtain ⟨g, hg⟩ := hg c
        have k2 : e.φ.φ (Building.pieceBase c) ∈ Building.pieceSet (κ c) := (hec c).subset ⟨_, Building.pieceBase_mem_pieceSet c, rfl⟩
        rw [← Building.floor_of_mem_pieceSet k2, e.floor]
        exact Building.floor_of_mem_pieceSet (Building.pieceBase_mem_pieceSet c)
      rw [e2, e3, ← k1]
      exact ⟨hl' _, hh' _⟩
  -- the range on `p`
  have key : ∀ c : α.floorPieces, ∃ i, partSet Φ (𝒞.P i) = W (κ c) ∧ (𝒞.P i).l = l (κ c) ∧ (𝒞.P i).h = h (κ c) ∧ PartKeys.Side a α c p (𝒞.P i) := fun c => by
    have k1 : p.data.IsRange (ξ.symm.φ ⁻¹' W (κ c)) (l (κ c)) (h (κ c)) := by
      have := isRange_pull ξ.symm (hr (κ c))
      rwa [partBase, BuildingData.pull_symm] at this
    obtain ⟨y, hy, hy0⟩ := hnt (κ c)
    obtain ⟨i, i1, i2, i3⟩ := 𝒞.all _ _ _ (hh (κ c)) k1 ⟨ξ.φ y, (hξ _ y).2 hy, fun h3 => hy0 ((isTrivialCyl_pull _ ξ y).2 h3)⟩ fun P e1 e2 e3 => (hnear c P e1 e2 e3).1
    refine ⟨i, ?_, i2, i3, (hnear c _ i1 i2 i3).2⟩
    ext s
    change ξ.φ s ∈ (𝒞.P i).W ↔ _
    rw [i1]
    exact hξ _ s
  choose i i1 i2 i3 i4 using key
  refine ⟨i, fun c => ⟨i4 c, ?_⟩, fun b => ?_⟩
  · have hpart : hp.bld.data.IsPart (MultiDisks.proj 𝓕.𝔅.𝒟 (gluePar p'.1) (𝓕.agrees_parO p') '' (partSet Φ (𝒞.P (i c)) ∩ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar p'.1))) (floorIndex p'.1.1 (𝒞.P (i c)).l) (floorIndex p'.1.1 (𝒞.P (i c)).h) := by
      rw [i1, i2, i3, hl', hh']
      exact (hW (κ c)) ▸ Building.isPart_pieceSet (κ c)
    have hq : IsPieceAt 𝓕 L β (partSet Φ (𝒞.P (i c))) (𝒞.P (i c)).l (𝒞.P (i c)).h p' :=
      ⟨hp.dom.2, by rw [i1, i2, i3]; exact hnext (κ c), hp.isBuilding, hp.value, hpart⟩
    refine ⟨hq, (i3 c).trans_le (hh (κ c)), fun m hm hm' h0 => ?_, ?_⟩
    · have h3 := floorIndex_succ_of_eq h0
      have h4 : Building.pieceFloor (κ c) ≤ floorIndex p'.1.1 m := by rw [← hl' (κ c), ← i2 c]; exact floorIndex_mono p'.1.1 hm
      have h5 : floorIndex p'.1.1 (m + 1) ≤ Building.pieceFloor (κ c) := by rw [← hh' (κ c), ← i3 c]; exact floorIndex_mono p'.1.1 hm'
      omega
    · obtain ⟨g, hg⟩ := hg c
      obtain ⟨g', hg'⟩ := Building.exists_iso_restrict hp.bld (Building.isPart_pieceSet (κ c)) hq.isPart (by rw [i1]; exact hW (κ c)) (by rw [i2, hl']) (by rw [i3, hh'])
      exact ⟨g.trans g', fun y => (hg' _).trans (hg y)⟩
  · have hb : ∀ c, Building.pieceSet b ⊆ (𝒞.P (i c)).W ↔ ξ.symm.φ (Building.pieceBase b) ∈ W (κ c) := fun c => by
      rw [← i1]
      change _ ↔ ξ.φ (ξ.φ.symm _) ∈ (𝒞.P (i c)).W
      rw [ξ.φ.apply_symm_apply]
      exact ⟨fun h3 => h3 (Building.pieceBase_mem_pieceSet b), fun h3 => PartKeys.subset_of_fits a p (𝒞.P (i c)) hpa (𝒞.fits _) b h3⟩
    obtain ⟨d, hd, hd'⟩ := h2 (ξ.symm.φ (Building.pieceBase b)) fun h3 => Building.pieceBase_not b (by
      have h4 := (isTrivialCyl_pull _ ξ _).1 h3
      rwa [show ξ.φ (ξ.symm.φ (Building.pieceBase b)) = _ from ξ.φ.apply_symm_apply _] at h4)
    obtain ⟨c, rfl⟩ := hκ.2 d
    exact ⟨c, (hb _).2 hd, fun c' hc' => hκ.1 (hd' _ ((hb _).1 hc'))⟩

end SFT
