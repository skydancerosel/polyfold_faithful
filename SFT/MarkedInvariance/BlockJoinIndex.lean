import SFT.MarkedInvariance.BlockIntegral
import SFT.Invariance.BlockIndex
import SFT.Marked.PerturbationOver

/-!
# The solutions joined from a curve and a block with further marked points

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.7, 2.2 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 18.

`Λ` is a perturbation for the buildings with a marked sphere and further marked points, given by `Λ₀` below the block and by `Λ₁` above it.

* `Building.sphereMark_eq_empty_of_isConn`: a connected building which is not a constant sphere with three marked points contains no marked sphere.
* **`SpherePerturbation.isSolutionFor_join_upp`**, **`SpherePerturbation.isSolutionFor_join_low`**: a connected solution for `Λ₀` below a block, and a connected solution for `Λ₁` above it, are joined to a solution, for every partial matching, also for the empty one; the numbers `ind D` are added. The curve may have marked points, but it is not a marked sphere itself.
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
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J} {R : CRRep δ} {𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)} {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0}

/-- **A connected building with a constant sphere with three marked points is this sphere.** -/
theorem Building.sphereMark_eq_empty_of_isConn {v : Building H 3 (δ.δ 0).δ} (cv : v.cls.IsConn) (hs : v.inv ≠ sphereInv) : v.data.sphereMark = ∅ :=
  eq_empty_of_forall_notMem fun x hx => hs <| by
    have h1 := ((mem_sphereMark_iff le_rfl (δ.δ 0).pos).1 hx).2
    have h2 : v.connSet (v.dom.pieceOf x) = univ := by
      exact eq_univ_of_forall fun y => isConn_iff.1 cv y x
    rw [connInv, h2, inter_univ, inter_univ] at h1
    exact h1

namespace SpherePerturbation

variable (h : SpherePerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)

include h in
theorem not_isTrivialCyl_of_top {β : Building H 3 (δ.δ 0).δ} (hβ : IsSolutionFor 𝒰 Λ β) (ht : β.data.top = 0) (x : β.dom.S) : ¬ β.data.IsTrivialCyl x := (isMarked h hβ).not_isTrivialCyl le_rfl (δ.δ 0).pos ht x

include h hn hR in
/-- **A curve of `Λ₀` below the block**: the joined building is a solution, the indices are added. -/
theorem isSolutionFor_join_upp {v β : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : β.data.top = 0) (sv : IsSolutionFor 𝒰₀ Λ₀ v) (cv : v.cls.IsConn) (mv : v.data.sphereMark = ∅) (sβ : IsSolutionFor 𝒰 Λ β) (M : PMatching v β) :
    (IsSolutionFor 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) ∧ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).sphereFloor = 1) ∧ ∀ i j, HasInd R v i → HasInd R β j → HasInd R (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (j + i) := by
  have hF := (isTameFredholm_rep hn hR).1
  have nv := not_isTrivialCyl_of_conn hv cv
  have nu := not_isTrivialCyl_of_top h sβ hu
  obtain ⟨hm, hs⟩ := isMarked_join_upp hv hu nv nu M (isMarked h sβ) mv
  set α := join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M with hα
  have hcyl : α.CylHolomorphic := (stdCyl_join hv hu nv nu M).cylHolomorphic
  obtain ⟨p, p1, p2, p3⟩ := exists_piece_join_low hv hu M cv
  have hb : Nonempty (Building.Iso α.block β) := Building.nonempty_iso_block hs le_rfl (floorBlock_join_upp hv hu M nu)
  have hsol : IsSolutionFor 𝒰 Λ α := (h.solution_iff α hm).2 ⟨hcyl, sβ.iso ⟨hb.some.symm⟩, fun q hq => by
    rw [hs] at hq
    obtain rfl := p2 q (Nat.lt_one_iff.1 hq)
    exact sv.iso ⟨p3.some.symm⟩, fun q hq => by
    rw [hs] at hq
    have : pieceFloor q = 0 ∨ pieceFloor q = 1 := pieceFloor_join hv hu M q
    omega⟩
  refine ⟨⟨hsol, hs⟩, fun i j hi hj => ?_⟩
  obtain ⟨l, hl, -⟩ := h.over.existsUnique_ind hR hF hsol
  have ho : α.otherPieces = {p} := Finset.ext fun q => by
    rw [mem_otherPieces, hs, Finset.mem_singleton]
    refine ⟨fun hq => p2 q ((pieceFloor_join hv hu M q).resolve_right hq), fun hq => ?_⟩
    rw [hq, p1]; exact zero_ne_one
  have h1 := hasInd_block hn hR hcyl hl (hj.congr ⟨hb.some.symm⟩) (ip := fun _ => i) fun q hq => by
    rw [← mem_otherPieces, ho, Finset.mem_singleton] at hq
    subst hq
    exact hi.congr ⟨p3.some.symm⟩
  rw [ho, Finset.sum_singleton] at h1
  exact h1 ▸ hl

include h hn hR in
/-- **A curve of `Λ₁` above the block**: the joined building is a solution, the indices are added. -/
theorem isSolutionFor_join_low {β u : Building H 3 (δ.δ 0).δ} (hv : β.data.top = 0) (hu : u.data.top = 0) (su : IsSolutionFor 𝒰₁ Λ₁ u) (cu : u.cls.IsConn) (mu : u.data.sphereMark = ∅) (sβ : IsSolutionFor 𝒰 Λ β) (M : PMatching β u) :
    (IsSolutionFor 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) ∧ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).sphereFloor = 0) ∧ ∀ i j, HasInd R u i → HasInd R β j → HasInd R (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (j + i) := by
  have hF := (isTameFredholm_rep hn hR).1
  have nu := not_isTrivialCyl_of_conn hu cu
  have nv := not_isTrivialCyl_of_top h sβ hv
  obtain ⟨hm, hs⟩ := isMarked_join_low hv hu nv nu M (isMarked h sβ) mu
  set α := join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M with hα
  have hcyl : α.CylHolomorphic := (stdCyl_join hv hu nv nu M).cylHolomorphic
  obtain ⟨p, p1, p2, p3⟩ := exists_piece_join_upp hv hu M cu
  have hb : Nonempty (Building.Iso α.block β) := Building.nonempty_iso_block hs (Nat.zero_le _) (floorBlock_join_low hv hu M nv)
  have hsol : IsSolutionFor 𝒰 Λ α := (h.solution_iff α hm).2 ⟨hcyl, sβ.iso ⟨hb.some.symm⟩, fun q hq => by
    rw [hs] at hq
    exact absurd hq (Nat.not_lt_zero _), fun q hq => by
    rw [hs] at hq
    obtain rfl := p2 q ((pieceFloor_join hv hu M q).resolve_left hq.ne')
    exact su.iso ⟨p3.some.symm⟩⟩
  refine ⟨⟨hsol, hs⟩, fun i j hi hj => ?_⟩
  obtain ⟨l, hl, -⟩ := h.over.existsUnique_ind hR hF hsol
  have ho : α.otherPieces = {p} := Finset.ext fun q => by
    rw [mem_otherPieces, hs, Finset.mem_singleton]
    refine ⟨fun hq => p2 q ((pieceFloor_join hv hu M q).resolve_left hq), fun hq => ?_⟩
    rw [hq, p1]; exact one_ne_zero
  have h1 := hasInd_block hn hR hcyl hl (hj.congr ⟨hb.some.symm⟩) (ip := fun _ => i) fun q hq => by
    rw [← mem_otherPieces, ho, Finset.mem_singleton] at hq
    subst hq
    exact hi.congr ⟨p3.some.symm⟩
  rw [ho, Finset.sum_singleton] at h1
  exact h1 ▸ hl

end SpherePerturbation

end SFT
