import SFT.MarkedInvariance.FormFloors
import SFT.Invariance.BlockExp
import SFT.Invariance.BlockPosition
import SFT.Invariance.SpherePieces
import SFT.Invariance.UnionLabels

/-!
# The values at the marked points of a union with a common sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.7 and 2.4.

Let the building `γ` be the union of two parts which have the marked sphere `c` in common, and nothing else.

* `sphereMultiset_of_overlap`, `markHeight_of_overlap`: the values on the sphere and the numbers `s(z)` are the same for a part and for `γ`.
* **`blockMultiset_of_overlap`**, `Building.IsSplit.blockMultiset_eq`: the pairs `(s(z), u(z))` at the marked points off the sphere are those of the two parts together.
* **`Building.IsMarked.blockMultiset_setSphere`**: they do not change if the value of the sphere is replaced by another one.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} [T2Space Q] [CompactSpace Q]

namespace Building

section Overlap

variable {k : ℕ} {δ : OrbitsStar H → ℝ} {α β γ : Building H k δ} {ρ : ℝ → ℝ} (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hγ : γ.HasSphere) (hα : α.HasSphere) {i : α.dom.S → γ.dom.S} {s : ℕ} (hi : BuildingData.Agree i α.data γ.data s) (hr : γ.sphereMark ⊆ range i)

include hk hδ hi hr in
theorem image_sphereMark_of_overlap : i '' α.sphereMark = γ.sphereMark := by
  refine Subset.antisymm (image_subset_iff.2 fun x hx => (sphereMark_of_agree hk hδ hi x).2 hx) fun z hz => ?_
  obtain ⟨x, rfl⟩ := hr hz
  exact ⟨x, (sphereMark_of_agree hk hδ hi x).1 hz, rfl⟩

include hk hδ hi hr in
theorem sphereMultiset_of_overlap : γ.sphereMultiset = α.sphereMultiset :=
  (γ.finite_sphereMark.map_val_eq _ α.finite_sphereMark.toFinset i hi.emb.injective.injOn (by rw [Finite.coe_toFinset, image_sphereMark_of_overlap hk hδ hi hr])).trans (Multiset.map_congr rfl fun x _ => (hi.u x).symm)

include hk hδ hγ hα hi hr in
theorem markHeight_of_overlap (x : α.dom.S) : γ.markHeight ρ (i x) = α.markHeight ρ x := by
  have h1 : γ.sphereMarkMean = α.sphereMarkMean + 0 := hγ.sphereMarkMean_eq hk hδ i hi.emb.injective.injOn (image_sphereMark_of_overlap hk hδ hi hr) α.data.a 0 fun x _ => by rw [add_zero, ← hi.a]
  have h2 : γ.sphereMarkFloor = α.sphereMarkFloor + s := by
    obtain ⟨x, hx, -⟩ := hα.exists_sphere hk hδ
    rw [← hγ.floor_sphereMark hk hδ ((sphereMark_of_agree hk hδ hi x).2 hx), hi.floor, hα.floor_sphereMark hk hδ hx]
  unfold markHeight
  rw [h2, hi.floor, h1, add_zero, ← hi.a]
  simp only [Nat.add_lt_add_iff_right]

include hk hδ hγ hα hi hr in
/-- **The values at the marked points of two parts with a common sphere.** -/
theorem blockMultiset_of_overlap (hβ : β.HasSphere) {j : β.dom.S → γ.dom.S} {t : ℕ} (hj : BuildingData.Agree j β.data γ.data t) (hr' : γ.sphereMark ⊆ range j)
    (hij : ∀ x y, i x = j y → i x ∈ γ.data.mark → i x ∈ γ.sphereMark) (hc : ∀ z ∈ γ.data.mark, z ∈ range i ∨ z ∈ range j) : γ.blockMultiset ρ = α.blockMultiset ρ + β.blockMultiset ρ := by
  have ha : ∀ x, i x ∈ γ.restMark ↔ x ∈ α.restMark := fun x => and_congr (hi.mark x) (not_congr (sphereMark_of_agree hk hδ hi x))
  have hb : ∀ y, j y ∈ γ.restMark ↔ y ∈ β.restMark := fun y => and_congr (hj.mark y) (not_congr (sphereMark_of_agree hk hδ hj y))
  refine (γ.finite_restMark.map_val_eq _ (α.finite_restMark.toFinset.disjSum β.finite_restMark.toFinset) (Sum.elim i j) ?_ ?_).trans ?_
  · have hx : ∀ x, Sum.inl x ∈ α.finite_restMark.toFinset.disjSum β.finite_restMark.toFinset → i x ∈ γ.restMark := fun x h => (ha x).2 (α.finite_restMark.mem_toFinset.1 (Finset.inl_mem_disjSum.1 h))
    rintro (x | y) h1 (x' | y') h2 h3
    · exact congrArg _ (hi.emb.injective h3)
    · exact ((hx x h1).2 (hij x y' h3 (hx x h1).1)).elim
    · exact ((hx x' h2).2 (hij x' y h3.symm (hx x' h2).1)).elim
    · exact congrArg _ (hj.emb.injective h3)
  · ext z
    constructor
    · rintro ⟨x | y, hx, rfl⟩
      · exact (ha x).2 (α.finite_restMark.mem_toFinset.1 (Finset.inl_mem_disjSum.1 hx))
      · exact (hb y).2 (β.finite_restMark.mem_toFinset.1 (Finset.inr_mem_disjSum.1 hx))
    · intro hz
      rcases hc z hz.1 with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact ⟨Sum.inl x, Finset.inl_mem_disjSum.2 (α.finite_restMark.mem_toFinset.2 ((ha x).1 hz)), rfl⟩
      · exact ⟨Sum.inr y, Finset.inr_mem_disjSum.2 (β.finite_restMark.mem_toFinset.2 ((hb y).1 hz)), rfl⟩
  · rw [Finset.val_disjSum, Multiset.disjSum, Multiset.map_add, Multiset.map_map, Multiset.map_map]
    refine congrArg₂ (· + ·) (Multiset.map_congr rfl fun x _ => ?_) (Multiset.map_congr rfl fun y _ => ?_)
    · exact Prod.ext (markHeight_of_overlap hk hδ hγ hα hi hr x) (hi.u x).symm
    · exact Prod.ext (markHeight_of_overlap hk hδ hγ hβ hj hr' y) (hj.u y).symm

end Overlap

variable {J : H.CompatibleJ} {δ : WeightSequence J} {α : Building H 3 (δ.δ 0).δ} {ρ : ℝ → ℝ}

/-- **The values for a union with a common sphere**: those of the part `W₂` and of the part `W₁`; the values on the sphere are those of each part. -/
theorem IsSplit.blockMultiset_eq {h : α.IsMarked} {W₁ W₂ : Set α.dom.S} (hW : α.IsSplit h W₁ W₂) (h₁ : (part hW.left).HasSphere) (h₂ : (part hW.right).HasSphere) :
    α.blockMultiset ρ = (part hW.right).blockMultiset ρ + (part hW.left).blockMultiset ρ ∧ α.sphereMultiset = (part hW.left).sphereMultiset ∧ α.sphereMultiset = (part hW.right).sphereMultiset := by
  have hs : α.sphereMark ⊆ W₁ ∩ W₂ := fun x hx => by
    rw [sphereMark_eq_data le_rfl (δ.δ 0).pos] at hx
    rw [hW.inter]
    exact (mem_connSet_sphereIdx (h := h) x).2 ⟨x, hx, mem_connectedComponent⟩
  have r₁ : α.sphereMark ⊆ range (partIncl hW.left) := by rw [range_partIncl]; exact fun x hx => (hs hx).1
  have r₂ : α.sphereMark ⊆ range (partIncl hW.right) := by rw [range_partIncl]; exact fun x hx => (hs hx).2
  refine ⟨blockMultiset_of_overlap le_rfl (δ.δ 0).pos (h.hasSphere le_rfl (δ.δ 0).pos) h₂ (agree_part hW.right) r₂ h₁ (agree_part hW.left) r₁ (fun x y hxy hm => ?_) fun z _ => ?_,
    sphereMultiset_of_overlap le_rfl (δ.δ 0).pos (agree_part hW.left) r₁, sphereMultiset_of_overlap le_rfl (δ.δ 0).pos (agree_part hW.right) r₂⟩
  · have h1 : partIncl hW.right x ∈ W₁ ∩ W₂ := ⟨by rw [hxy]; exact mem_of_partIncl hW.left y, mem_of_partIncl hW.right x⟩
    rw [hW.inter] at h1
    obtain ⟨x', hx', h2⟩ := (mem_connSet_sphereIdx (h := h) _).1 h1
    rw [sphereMark_eq_data le_rfl (δ.δ 0).pos]
    exact ⟨hm, by rw [← connectedComponent_eq h2]; exact hx'.2⟩
  · rw [range_partIncl, range_partIncl]
    exact (hW.union.superset (mem_univ z)).symm

/-- **The values off the sphere do not depend on the value of the sphere**, if the height is constant on the sphere. -/
theorem IsMarked.blockMultiset_setSphere (h : α.IsMarked) (q : Q) (ha : ∀ x ∈ α.data.sphereMark, α.data.a x = α.sphereLevel h) : (α.setSphere h q).blockMultiset ρ = α.blockMultiset ρ := by
  have hm : (α.setSphere h q).sphereMark = α.sphereMark := by rw [sphereMark_eq_data le_rfl (δ.δ 0).pos, sphereMark_eq_data le_rfl (δ.δ 0).pos]; exact sphereMark_setSphere (h := h) (q := q)
  have hin : ∀ x ∈ α.data.sphereMark, x ∈ α.sphereSet := fun x hx => ⟨x, hx, mem_connectedComponent⟩
  have hout : ∀ x ∈ α.restMark, x ∉ α.sphereSet := fun x hx ⟨x', hx', h2⟩ => hx.2 (by
    rw [sphereMark_eq_data le_rfl (δ.δ 0).pos]
    exact ⟨hx.1, by rw [← connectedComponent_eq h2]; exact hx'.2⟩)
  have h1 : (α.setSphere h q).sphereMarkMean = α.sphereMarkMean := by
    unfold sphereMarkMean
    rw [hm]
    refine congrArg _ (finsum_mem_congr rfl fun x hx => ?_)
    rw [sphereMark_eq_data le_rfl (δ.δ 0).pos] at hx
    exact (BuildingData.constOn_a_mem (hin x hx)).trans (ha x hx).symm
  have h2 : (α.setSphere h q).sphereMarkFloor = α.sphereMarkFloor := by unfold sphereMarkFloor; rw [hm]; rfl
  have h3 : (α.setSphere h q).restMark = α.restMark := by unfold restMark; rw [hm]; rfl
  refine ((α.setSphere h q).finite_restMark.map_val_eq _ α.finite_restMark.toFinset (fun x : α.dom.S => (x : (α.setSphere h q).dom.S)) (fun _ _ _ _ h => h) (by rw [h3, Finite.coe_toFinset]; exact image_id _)).trans (Multiset.map_congr rfl fun x hx => ?_)
  have hx := hout x (α.finite_restMark.mem_toFinset.1 hx)
  refine Prod.ext ?_ (setSphere_u_notMem h hx)
  change (α.setSphere h q).markHeight ρ x = α.markHeight ρ x
  unfold markHeight
  rw [h1, h2, show (α.setSphere h q).data.a x = α.data.a x from BuildingData.constOn_a_notMem hx]
  rfl

end Building

end SFT
