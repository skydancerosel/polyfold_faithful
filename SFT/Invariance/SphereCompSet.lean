import SFT.Invariance.SphereComp
import SFT.Invariance.SphereReplace

/-!
# The marked sphere replaced by a constant one, in the parts of a building

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13 and 18.

* `NodedSurface.centres_emb`: the centres of three points of a component are carried along by holomorphic embeddings onto open and closed sets.
* **`Building.comp_setSphere`**: the part `b_i ⊔ c` of the building with the constant map `(h(α), q)` on the marked sphere is the part `b_i ⊔ c` of `α`, with the constant map `(h, q)` on its marked sphere. The heights are the same: `Building.sphereLevel_comp`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

/-! ## 1. Embeddings onto open and closed sets -/

namespace NodedSurface

variable {X Y : NodedSurface} {ι : Y.S → X.S}

/-- The components of the image. -/
theorem IsEmb.image_connectedComponent (h : IsEmb (X := X) (Y := Y) ι) (hc : IsClosed (range ι)) (z : Y.S) : ι '' connectedComponent z = connectedComponent (ι z) := by
  refine Subset.antisymm (h.emb.continuous.image_connectedComponent_subset z) ?_
  have h1 : connectedComponent (ι z) ⊆ range ι := IsClopen.connectedComponent_subset ⟨hc, h.emb.isOpen_range⟩ (mem_range_self z)
  rw [← image_preimage_eq_of_subset h1]
  refine image_mono (IsPreconnected.subset_connectedComponent ?_ mem_connectedComponent)
  rw [← h.emb.isInducing.isPreconnected_image, image_preimage_eq_of_subset h1]
  exact isPreconnected_connectedComponent

/-- A parametrization of a component composed with an embedding onto an open and closed set. -/
theorem par_emb [Nonempty X.S] [Nonempty Y.S] (h : IsEmb (X := X) (Y := Y) ι) (hc : IsClosed (range ι)) {z : Y.S} {g : S2 → Y.S} (hg : P1soPar Y.conn z g) : P1soPar X.conn (ι z) fun s => ι (g s) := by
  have hch : ∀ s v, p1soDg X.conn (fun s => ι (g s)) s v = tm Y X ι (g s) (p1soDg Y.conn g s v) := fun s v =>
    congrArg (fun T : E2 →L[ℝ] E2 => T v) (mfderiv_comp s (h.mdiff (g s)) ((hg.smooth s).mdifferentiableAt (by simp)))
  have hr : (range g : Set Y.S) = connectedComponent z := hg.range_eq
  refine ⟨h.smooth.comp hg.smooth, h.injective.comp hg.inj, ?_, fun s v w h1 => ?_, fun s v => ?_⟩
  · change range (ι ∘ g) = connectedComponent (ι z)
    rw [range_comp, hr, h.image_connectedComponent hc]
  · rw [hch, hch] at h1
    exact hg.dinj s (h.tm_injective _ h1)
  · rw [hch, hch, hg.holo]
    exact h.holo _ _

/-- **The centres are carried along by embeddings onto open and closed sets.** -/
theorem centres_emb (h : IsEmb (X := X) (Y := Y) ι) (hc : IsClosed (range ι)) (M : Set Y.S) : ι '' Y.centres M ⊆ X.centres (ι '' M) := by
  rintro _ ⟨x, ⟨hY, z, g, hg, hM, hx⟩, rfl⟩
  have hX : Nonempty X.S := ⟨ι z⟩
  refine ⟨hX, ι z, _, par_emb h hc hg, ?_, ?_⟩
  · rw [← hM, ← image_comp]; rfl
  · rcases hx with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]

end NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n}

/-- **Parts of data with a constant map on a set.** -/
theorem BuildingData.Agree.constOn {X Y : NodedSurface} {ι : Y.S → X.S} {C : BuildingData H Y} {B : BuildingData H X} {s : ℕ} (h : BuildingData.Agree ι C B s) {W : Set X.S} {W' : Set Y.S} (hW : ∀ y, ι y ∈ W ↔ y ∈ W') (a₀ : ℝ) (q : Q) :
    BuildingData.Agree ι (C.constOn W' a₀ q) (B.constOn W a₀ q) s where
  emb := h.emb
  floor := h.floor
  nodes := h.nodes
  node_mem := h.node_mem
  mark := h.mark
  pos := h.pos
  neg := h.neg
  orbit := h.orbit
  a y := by
    by_cases hy : y ∈ W'
    · rw [constOn_a_mem hy, constOn_a_mem ((hW y).2 hy)]
    · rw [constOn_a_notMem hy, constOn_a_notMem fun h1 => hy ((hW y).1 h1), h.a]
  u y := by
    by_cases hy : y ∈ W'
    · rw [constOn_u_mem hy, constOn_u_mem ((hW y).2 hy)]
    · rw [constOn_u_notMem hy, constOn_u_notMem fun h1 => hy ((hW y).1 h1), h.u]
  angle := h.angle

namespace Building

variable {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] {δ : WeightSequence J} {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) (ht : α.data.top = 0) (i : α.dom.PieceIdx)

theorem mem_sphereSet_iff (h : α.IsMarked) {y : α.dom.S} : y ∈ α.sphereSet ↔ α.dom.pieceOf y = sphereIdx h := by
  obtain ⟨x, hx⟩ := h.nonempty_mark
  rw [h.sphereSet_eq hx, ← connSet_sphereIdx h hx]; rfl

theorem mem_sphereSet_comp (y : (comp h ht i).dom.S) : compIncl h ht i y ∈ α.sphereSet ↔ y ∈ (comp h ht i).sphereSet := by
  rw [mem_sphereSet_iff h, mem_sphereSet_iff (comp_isMarked h ht i), pieceOf_comp_eq_sphereIdx]

/-- **The height of the marked sphere is the same in the parts.** -/
theorem sphereLevel_comp : (comp h ht i).sphereLevel (comp_isMarked h ht i) = α.sphereLevel h := by
  classical
  have hA := agree_part (isPart_withSphere h ht i)
  have hcl : IsClosed (range (compIncl h ht i)) := by rw [range_compIncl]; exact (isPart_withSphere h ht i).clopen.1
  have hm : compIncl h ht i '' (comp h ht i).data.sphereMark = α.data.sphereMark := by
    refine Subset.antisymm (by rintro _ ⟨y, hy, rfl⟩; exact (hA.sphereMark y).2 hy) fun x hx => ?_
    obtain ⟨y, rfl⟩ := (range_compIncl h ht i).superset (Or.inr (mark_subset_sphereIdx h hx))
    exact ⟨y, (hA.sphereMark y).1 hx, rfl⟩
  have h1 : ((comp h ht i).sphereCentres (comp_isMarked h ht i)).image (compIncl h ht i) = α.sphereCentres h := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · rw [← Finset.coe_subset, Finset.coe_image, coe_sphereCentres, coe_sphereCentres, ← hm]
      exact NodedSurface.centres_emb hA.emb hcl _
    · rw [Finset.card_image_of_injective _ hA.emb.injective, card_sphereCentres, card_sphereCentres]
  rw [sphereLevel, sphereLevel, card_sphereCentres, card_sphereCentres, ← h1, Finset.sum_image fun _ _ _ _ h => hA.emb.injective h]
  exact congrArg _ (Finset.sum_congr rfl fun x _ => hA.a x)

/-- The marked sphere is the same connected part. -/
theorem sphereIdx_setSphere (q : Q) (h' : (α.setSphere h q).IsMarked) : sphereIdx h' = sphereIdx h := by
  obtain ⟨x, hx⟩ := h.nonempty_mark
  exact (pieceOf_eq_sphereIdx h' (x := x) ((sphereMark_setSphere h).superset hx)).symm.trans (pieceOf_eq_sphereIdx h hx)

/-- **The parts `b_i ⊔ c` of the building with a constant marked sphere** are the parts of `α` with a constant marked sphere, over the inclusions. -/
theorem comp_setSphere (q : Q) (h' : (α.setSphere h q).IsMarked) :
    ∃ f : Iso (comp h' ht i) ((comp h ht i).setSphere (comp_isMarked h ht i) q), ∀ y, compIncl h ht i (f.φ.φ y) = compIncl h' ht i y := by
  have hA : BuildingData.Agree (compIncl h ht i) ((comp h ht i).setSphere (comp_isMarked h ht i) q).data (α.setSphere h q).data 0 := by
    have h1 := (agree_part (isPart_withSphere h ht i)).constOn (mem_sphereSet_comp h ht i) (α.sphereLevel h) q
    rw [← sphereLevel_comp h ht i] at h1
    have h2 : (α.setSphere h q).data = α.data.constOn α.sphereSet ((comp h ht i).sphereLevel (comp_isMarked h ht i)) q := by rw [sphereLevel_comp]; rfl
    rw [h2]
    exact h1
  have hr : (fun y => (Iso.refl (α.setSphere h q)).φ.φ (compIncl h' ht i y)) '' univ = range (compIncl h ht i) := by
    rw [image_univ]
    refine (range_compIncl h' ht i).trans (Eq.trans ?_ (range_compIncl h ht i).symm)
    exact congrArg (fun c => α.connSet i ∪ α.connSet c) (sphereIdx_setSphere h q h')
  have h1 := isoOfAgree_apply (α₂ := (comp h ht i).setSphere (comp_isMarked h ht i) q) (agree_part (isPart_withSphere h' ht i)) hA (Iso.refl _) hr
  exact ⟨_, h1⟩

end Building

end SFT
