import SFT.Invariance.MarkedRank
import SFT.Invariance.MarkedPerturbation

/-!
# The value of the marked sphere of a solution

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4.

A perturbation for the buildings with a marked sphere is zero on the component of the marked points (`MarkedPerturbation.vanish`). So this component is a holomorphic sphere of area zero, and it is constant.

* **`MarkedPerturbation.exists_hasMarkValue`**: the marked sphere of a solution has a value `q ∈ Q`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation

noncomputable section

namespace SFT

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

namespace Building

/-- **The marked sphere as a building**: the component of the marked points of the sphere is a part with the invariant `sphereInv`. -/
theorem IsMarked.exists_part {α : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) :
    ∃ x ∈ α.data.sphereMark, α.data.sphereMark ⊆ connectedComponent x ∧ ∃ hp : α.data.IsPart (connectedComponent x) α.sphereFloor α.sphereFloor, (part hp).inv = sphereInv := by
  obtain ⟨x, hx, -, hsp, hc, hi⟩ := h.exists_sphere le_rfl (δ.δ 0).pos
  have hl : LocallyConnectedSpace α.dom.S := ChartedSpace.locallyConnectedSpace E2 α.dom.S
  have hC : IsClopen (connectedComponent x) := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have hm : ∀ y ∈ connectedComponent x, y ∈ α.data.special → y ∈ α.data.sphereMark := fun y hy h1 => by
    have h2 : y ∈ α.data.special ∩ connectedComponent x := ⟨h1, hy⟩
    rwa [hsp] at h2
  have hnod : ∀ y ∈ connectedComponent x, y ∉ α.dom.nodalPts := fun y hy h1 => disjoint_left.1 α.isBuilding.free_nodal (Or.inl (Or.inr (hm y hy (Or.inr h1)).1)) h1
  have hpu : ∀ y ∈ connectedComponent x, y ∉ α.data.punct := fun y hy h1 => by
    refine notMem_punct_of_mark (hm y hy ?_).1 h1
    rcases h1 with (h1 | ⟨w, h1⟩) | (h1 | ⟨w, h1⟩)
    exacts [Or.inl (Or.inr h1), Or.inr h1.mem_nodalPts.1, Or.inl (Or.inl (Or.inl h1)), Or.inr h1.mem_nodalPts.2]
  have hfl : connectedComponent x ⊆ α.floorPart α.sphereFloor := component_subset (α.isPart_floorPart α.sphereFloor_le).clopen (h.mark_subset hx)
  have hp : α.data.IsPart (connectedComponent x) α.sphereFloor α.sphereFloor := {
    clopen := hC
    node := fun a b hab ha => (hnod a ha ⟨_, hab.1, Sym2.mem_mk_left _ _⟩).elim
    le := le_rfl
    floor_ge := fun y hy => (hfl hy).1.ge
    floor_le := fun y hy => (hfl hy).1.le
    neg := fun y hy h1 h2 => (hfl hy).1
    pos := fun y hy h1 h2 => (hfl hy).1
    nontrivial := fun j h1 h2 => ⟨x, mem_connectedComponent, (hfl mem_connectedComponent).1.trans (le_antisymm h1 h2), (hfl mem_connectedComponent).2⟩ }
  refine ⟨x, hx, fun y hy => ((hsp.symm ▸ hy : y ∈ α.data.special ∩ connectedComponent x)).2, hp, ?_⟩
  rw [(agree_part hp).inv_eq α.isBuilding le_rfl (δ.δ 0).pos, show range (partIncl hp) = connectedComponent x from α.dom.range_incl _]
  have h3 : ∀ A : Set α.dom.S, A ⊆ α.data.punct → labels (A ∩ connectedComponent x) α.data.orbit = 0 := fun A hA => by
    rw [show A ∩ connectedComponent x = ∅ from eq_empty_of_forall_notMem fun y hy => hpu y hy.2 (hA hy.1)]
    exact Multiset.eq_zero_of_forall_notMem fun o ho => by
      obtain ⟨y, hy, -⟩ := (mem_labels finite_empty).1 ho; exact hy
  refine Prod.ext ?_ (Prod.ext (h3 _ fun y hy => Or.inr hy.1) (h3 _ fun y hy => Or.inl hy.1))
  exact (congrArg (fun A => α.data.partInv A) hc.symm).trans (congrArg (fun t => t.1) hi)

end Building

variable [CompactSpace Q] [HasProperEmbedding E Q] {R : CRRep δ} {𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)} {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0}

/-- **The marked sphere of a solution has a value.** -/
theorem MarkedPerturbation.exists_hasMarkValue (h : MarkedPerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) : ∃ q, α.HasMarkValue q := by
  obtain ⟨x, hx, hsub, hp, hi⟩ := (h.isMarked hα).exists_part
  have hr : range (Building.partIncl hp) = connectedComponent x := α.dom.range_incl _
  have h1 : (part hp).IsHolomorphic := Building.cr_eq_zero_iff.1 (by
    rw [← resPart_cr]
    refine Building.Forms.ext_eval fun y v => ?_
    rw [resPart_eval]
    exact h.vanish α hα.1 _ hα.2 x hx _ (hr.subset (mem_range_self y)) v)
  have key : ∀ y ∈ connectedComponent x, ∃ z, Building.partIncl hp z = y := fun y hy => hr.superset hy
  obtain ⟨z, hz⟩ := key x mem_connectedComponent
  have : Infinite S2 := Infinite.of_injective zetaS.symm fun z w h => by
    have h1 := congrArg zetaS h
    rwa [zetaS.right_inv (by rw [zetaS_target]; trivial), zetaS.right_inv (by rw [zetaS_target]; trivial)] at h1
  obtain ⟨P, -, -, hP⟩ := (infinite_univ : (univ : Set S2).Infinite).exists_subset_ncard_eq 3
  obtain ⟨f⟩ := h1.exists_iso_constSphere hi hP z
  refine ⟨(part hp).data.u z, fun y hy => ?_⟩
  obtain ⟨w, rfl⟩ := key y (hsub hy)
  refine ((agree_part hp).u w).symm.trans ?_
  have hw : w ∈ (part hp).data.sphereMark := ((agree_part hp).sphereMark w).1 hy
  exact (f.comm_u w (notMem_punct_of_mark hw.1)).symm

end SFT
