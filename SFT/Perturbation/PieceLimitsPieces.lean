import SFT.Perturbation.PartData
import SFT.Perturbation.InductionForms

/-!
# The pieces of a part are the pieces of the building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3 and 18; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, 7 and 8.

Let `W` be a range of floors of the building `p`, and `y` the building of the kept floors of `W`, with the inclusion `ε`.

* `PartData.image_pieceSet`: `ε` maps the pieces of `y` onto pieces of `p`.
* **`PartData.piecesOfPart`**: the pieces of `y` are the pieces of `p` in `W`, by isomorphisms which commute with the inclusions.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open NodedSurface BuildingData Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}
  {p : Building H 3 (δ.δ 0).δ}

/-- The two points of a pair of the cut surface have the same floor. -/
theorem Building.floor_inner {α : Building H 3 (δ.δ 0).δ} {a b : α.dom.S} (h : s(a, b) ∈ α.data.inner.nodes) : α.data.IsNode a b := mem_inner_nodes.1 h

namespace PartData

variable (P : PartData p)

/-- The points of `p` in the image of the piece `b` of `y` are a piece of `p`. -/
theorem image_pieceSet (b : P.y.floorPieces) {c : p.floorPieces} (hc : P.ε (pieceBase b) ∈ pieceSet c) : P.ε '' pieceSet b = pieceSet c := by
  have hD := P.drop
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨z, hz, rfl⟩
    have h1 : IsClopen (P.ε ⁻¹' pieceSet c) := (p.data.inner.isClopen_piece _).preimage hD.emb.emb.continuous
    exact NodedSurface.mem_of_pieceOf_eq (X := P.y.data.inner) h1 (fun a b hab ha => (p.data.inner.pieceOf_eq (mem_inner_nodes.2 ((hD.node _ _).1 (floor_inner hab)))).symm.trans ha) (Eq.symm hz) hc
  · have h1 : IsClopen (P.ε '' pieceSet b) :=
      ⟨((P.y.data.inner.isClopen_piece _).1.isCompact.image hD.emb.emb.continuous).isClosed, hD.emb.emb.isOpenMap _ (P.y.data.inner.isClopen_piece _).2⟩
    refine NodedSurface.mem_of_pieceOf_eq (X := p.data.inner) h1 (fun a b' hab ha => ?_) ((show p.data.inner.pieceOf _ = _ from hc).trans (Eq.symm hx)) ⟨_, rfl, rfl⟩
    obtain ⟨z, hz, rfl⟩ := ha
    obtain ⟨z', rfl⟩ := hD.node_mem P.range z b' (floor_inner hab)
    exact ⟨z', (P.y.data.inner.pieceOf_eq (mem_inner_nodes.2 ((hD.node _ _).2 (floor_inner hab)))).symm.trans hz, rfl⟩

/-- The piece `b` of `y`, read in `p`. -/
theorem agree_piece (b : P.y.floorPieces) {c : p.floorPieces} (hc : P.ε (pieceBase b) ∈ pieceSet c) : BuildingData.Agree (fun z => P.ε (P.y.pieceIncl b z)) (P.y.piece b).data p.data (pieceFloor c) := by
  have hD := P.drop
  have hA := P.y.agree_piece b
  have hm : ∀ z, P.y.pieceIncl b z ∈ pieceSet b := fun z => (P.y.dom.range_incl _).subset ⟨z, rfl⟩
  have hm' : ∀ z, P.ε (P.y.pieceIncl b z) ∈ pieceSet c := fun z => (P.image_pieceSet b hc).subset ⟨_, hm z, rfl⟩
  have h0 : ∀ z, (P.y.piece b).data.floor z = 0 := fun z => Nat.le_zero.1 (((P.y.piece b).isBuilding.floor_le z).trans (Nat.sub_self _).le)
  have hf : ∀ z, p.data.floor (P.ε (P.y.pieceIncl b z)) = pieceFloor c := fun z => floor_of_mem_pieceSet (hm' z)
  have hf' : ∀ z, P.y.data.floor (P.y.pieceIncl b z) = pieceFloor b := fun z => floor_of_mem_pieceSet (hm z)
  refine ⟨hD.emb.comp hA.emb, fun z => by rw [hf, h0, zero_add], fun z z' => ?_, fun z x hx => ?_, fun z => (hD.mark _).trans (hA.mark z), fun z => (hD.posAll _).trans (hA.pos z), fun z => (hD.negAll _).trans (hA.neg z),
    fun z => (hA.orbit z).trans (hD.orbit _), fun z => (hA.a z).trans (hD.a _), fun z => (hA.u z).trans (hD.u _), fun z z' => ?_⟩
  · rw [← hA.nodes]
    have h1 := hD.node (P.y.pieceIncl b z) (P.y.pieceIncl b z')
    simp only [BuildingData.IsNode, hf, hf', and_true] at h1
    exact h1.symm
  · obtain ⟨w, hw⟩ := hD.node_mem P.range _ x hx
    rw [← hw] at hx ⊢
    obtain ⟨z', hz'⟩ := hA.node_mem z w ((hD.node _ _).2 hx)
    exact ⟨z', congrArg P.ε hz'⟩
  · rw [(P.y.piece b).isBuilding.angle_empty z z' fun h => by have := h.2; rw [h0, h0] at this; omega, p.isBuilding.angle_empty _ _ fun h => by have := h.2; rw [hf, hf] at this; omega, preimage_empty]

/-- **The pieces of `p|_c` are the pieces of `p` in `W`**, by isomorphisms which commute with the inclusions. -/
theorem piecesOfPart : ∃ f : P.y.floorPieces → p.floorPieces, Injective f ∧ Set.range f = {b | Building.pieceSet b ⊆ P.W} ∧
    ∀ b', ∃ Ψ : Building.Iso (P.y.piece b') (p.piece (f b')), ∀ z, p.pieceIncl (f b') (Ψ.φ.φ z) = P.ε (P.y.pieceIncl b' z) := by
  have hD := P.drop
  have h1 : ∀ b : P.y.floorPieces, ∃ c : p.floorPieces, P.ε (pieceBase b) ∈ pieceSet c := fun b => exists_pieceSet fun h => pieceBase_not b ((hD.trivial _).2 h)
  choose f hf using h1
  have hbase : ∀ {α : Building H 3 (δ.δ 0).δ} (b : α.floorPieces), pieceBase b ∈ pieceSet b := fun _ => rfl
  refine ⟨f, fun b b' h => ?_, Set.ext fun c => ⟨?_, fun hc => ?_⟩, fun b => ?_⟩
  · by_contra hne
    have h2 : P.ε (pieceBase b) ∈ P.ε '' pieceSet b' := by rw [P.image_pieceSet b' (hf b'), ← h]; exact hf b
    obtain ⟨z, hz, hz'⟩ := h2
    rw [hD.emb.injective hz'] at hz
    exact disjoint_left.1 (pieceSet_disjoint hne) (hbase b) hz
  · rintro ⟨b, rfl⟩
    change pieceSet (f b) ⊆ P.W
    rw [← P.image_pieceSet b (hf b)]
    rintro _ ⟨z, -, rfl⟩
    exact (hD.range.subset ⟨z, rfl⟩).1
  · have hx : pieceBase c ∈ P.W := hc (hbase c)
    obtain ⟨z, hz⟩ := hD.range.superset (show pieceBase c ∈ _ from ⟨hx, P.range.floor_le _ hx, _, hx, rfl, pieceBase_not c⟩)
    obtain ⟨b, hb⟩ := exists_pieceSet (α := P.y) (x := z) fun h => pieceBase_not c (hz ▸ (hD.trivial _).1 h)
    refine ⟨b, ?_⟩
    by_contra hne
    have h2 : pieceBase c ∈ pieceSet (f b) := by rw [← P.image_pieceSet b (hf b)]; exact ⟨z, hb, hz⟩
    exact disjoint_left.1 (pieceSet_disjoint hne) h2 (hbase c)
  · have hr : (fun z => (Building.Iso.refl p).φ.φ (P.ε (P.y.pieceIncl b z))) '' univ = Set.range (p.pieceIncl (f b)) := by
      have h2 : Set.range (P.y.pieceIncl b) = pieceSet b := P.y.dom.range_incl _
      have h3 : Set.range (p.pieceIncl (f b)) = pieceSet (f b) := p.dom.range_incl _
      rw [image_univ, h3, ← P.image_pieceSet b (hf b), ← h2, ← range_comp]; rfl
    exact ⟨isoOfAgree (P.agree_piece b (hf b)) (p.agree_piece (f b)) (Building.Iso.refl p) hr, fun z => isoOfAgree_apply (P.agree_piece b (hf b)) (p.agree_piece (f b)) (Building.Iso.refl p) hr z⟩

end PartData

end SFT
