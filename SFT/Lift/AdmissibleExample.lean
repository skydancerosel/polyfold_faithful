import SFT.Lift.AdmissiblePart
import SFT.Hamiltonian.HamiltonianExample

/-!
# An admissible building

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8 and 2.2. A connected curve with one positive end over a good orbit is admissible, for every parity (`Building.IsPlaneLike.isAdmissible`).
**`exists_isAdmissible_ellipsoid`**: the plane in the symplectization of the ellipsoid; so the part of the admissible classes is not empty.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
  [T2Space Q] [CompactSpace Q] {J : H.CompatibleJ} {δ : WeightSequence J}

omit [T2Space Q] [CompactSpace Q] in
theorem goodEnds_zero (par : orbits H → ZMod 2) : GoodEnds par (0 : Multiset (OrbitsStar H)) := ⟨fun _ h => by simp at h, fun _ _ => by simp⟩

omit [T2Space Q] [CompactSpace Q] in
theorem goodEnds_singleton (par : orbits H → ZMod 2) (g : Good H) : GoodEnds par ({some g.1} : Multiset (OrbitsStar H)) := by
  classical
  exact ⟨fun o h => ⟨g, Multiset.mem_singleton.1 h⟩, fun P _ => (Multiset.count_le_card _ _).trans_eq (Multiset.card_singleton _)⟩

omit [T2Space Q] [CompactSpace Q] in
/-- **A connected curve with one positive end over a good orbit is admissible.** -/
theorem Building.IsPlaneLike.isAdmissible {α : Building H 3 (δ.δ 0).δ} {g : Good H} (h : IsPlaneLike α g) (par : orbits H → ZMod 2) : α.IsAdmissible par := by
  obtain ⟨x, hx, ho⟩ := h.pos
  have h1 : α.type.2.2.1 = 0 := by
    change labels α.data.neg _ = 0
    rw [← Multiset.card_eq_zero, card_labels α.isBuilding.finite_neg, h.neg, ncard_empty]
  have h2 : α.type.2.2.2 = {some g.1} := by
    change labels α.data.pos _ = _
    have h3 := labels_image (A := ({()} : Set Unit)) (g := fun _ => x) (f := fun _ => (some g.1 : OrbitsStar H)) (f' := α.data.orbit) (injOn_singleton _ _) fun _ _ => ho
    rw [image_singleton] at h3
    rw [hx, h3, labels, dif_pos (finite_singleton _)]
    simp
  refine ⟨h.conn, ?_, ?_⟩
  · rw [h1]; exact goodEnds_zero par
  · rw [h2]; exact goodEnds_singleton par g

open Building Ellipsoid BuildingDisks NodedSurface in
/-- **Example**: for the contact form of an irrational ellipsoid the part of the admissible classes contains the class of the plane, for every choice of the parities. -/
theorem exists_isAdmissible_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) : ∃ (δ : WeightSequence (ellCJ hb)) (α : Building (ellSH hb) 3 (δ.δ 0).δ), α.data.pos.ncard = 1 ∧ ∀ par, buildingClass δ α ∈ admissiblePart δ par := by
  obtain ⟨δ⟩ := exists_weightSequence (ellCJ hb) (isNondegenerate_ell hb hirr)
  let α : Building (ellSH hb) 3 (δ.δ 0).δ := ⟨spheres Unit, planeData hb, isBuilding_plane hb le_rfl (fun o => ((δ.δ 0).pos o).le) (δ.δ 0).lt⟩
  have hgood : ¬ IsBad (ellSH hb) (planeOrbit hb).1 := fun h => by
    have h1 : Even 1 := h.1
    exact absurd h1 (by decide)
  have hα : IsPlaneLike α ⟨planeOrbit hb, hgood⟩ := by
    refine ⟨rfl, rfl, ?_, not_isTrivialCyl_plane hb, rfl, sp () zeroS, rfl, if_pos rfl⟩
    refine isConn_iff.2 fun x y => ?_
    have h1 : IsPreconnected (univ : Set α.dom.S) := by rw [← component_plane x]; exact isPreconnected_connectedComponent
    exact (h1.image α.dom.pieceOf (NodedSurface.continuous_pieceOf _).continuousOn).subsingleton ⟨x, mem_univ _, rfl⟩ ⟨y, mem_univ _, rfl⟩
  obtain ⟨x, hx, -⟩ := hα.pos
  exact ⟨δ, α, by rw [hx, ncard_singleton], fun par => hα.isAdmissible par⟩

end SFT
