import SFT.Invariance.PartOfSolution
import SFT.Invariance.BlockFunctor
import SFT.Invariance.SphereCompNear
import SFT.Invariance.BlockCompact
import SFT.Perturbation.InductionAssembly

/-!
# The parts of the solutions near a product of solutions

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13, 16 and 18.

Let `p` be a product of solutions for the key `(block, b)`, and `Λ` a functor given by the collar formula near `p`. Let `α` be a building near `p` with one floor and a marked sphere `c`, with `Λ(α, e) > 0` and `∂̄α = s e`.

* **`key_of_partData`**: a part `P` of `p` which contains the marked sphere has a key which is not empty; if this key is earlier than `(block, b)`, then `P.y` is a solution for it.
* **`exists_nhds_partsMem`**: the parts `b_i ⊔ c` of `α` belong to the sets `U` of their keys, and these keys are earlier.
* **`exists_nhds_isBlockSol`**: if the product formula holds for `Λ` near `p`, then the parts `b_i ⊔ c` of `α` are solutions with the parameter `s`, and `∂̄α` vanishes on `c`.

The class `b` does not have exactly two components. For two components, `c` and one more, the only part `b₁ ⊔ c` is `α`, and its key is not earlier.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [CompactSpace Q] [HasProperEmbedding E Q]

attribute [local instance] markedDataKeys

/-- The connected parts are finitely many. -/
local instance pieceIdxFintypeNear (X : NodedSurface) : Fintype X.PieceIdx := Fintype.ofFinite _

variable {𝒟 : Position × BClass H → ClassData δ} {R : CRRep δ} {t : ℝ}

/-- The key of the block of a building. -/
theorem key_none (y : Building H 3 (δ.δ 0).δ) (b : BClass H) : (markedDataKeys δ).key ((.block, b) : Position × BClass H) y (none : y.blockPartition.idx) = (.block, y.block.cls) := by
  obtain ⟨g⟩ := _root_.SFT.nonempty_iso_block y
  exact Prod.ext (show Position.of y.sphereFloor (y.data.floor (y.blockPartition.base none)) = .block from Position.of_eq_block.2 floor_base_none) (show (letI := y.blockPartition; (y.piece (none : y.blockPartition.idx)).cls) = y.block.cls from cls_eq_of_iso g)

/-- **The key of a part `P` of a product of solutions which contains the marked sphere is not empty**, and if it is earlier than the key of `p`, then `P.y` is a solution for its key. -/
theorem key_of_partData (hc : ModuliCompact δ) {p : Building H 3 (δ.δ 0).δ} {b : BClass H} (h : EarlierGood R stdRho 𝒟 ((.block, b) : Position × BClass H))
    (hS : ∀ b', ¬ Position.Empty δ .block b' → DataKeys.Lt δ ((.block, b') : Position × BClass H) (.block, b) → HasBlockSols 𝒟 b') (hs : (buildingClass δ p, t) ∈ prodSols 𝒟 ((.block, b) : Position × BClass H)) (P : PartData p) (hP : p.data.sphereMark ⊆ P.W) (hy : P.y.IsMarked) :
    ¬ Position.Empty δ .block P.y.cls ∧ (DataKeys.Lt δ ((.block, P.y.cls) : Position × BClass H) (.block, b) → (buildingClass δ P.y, t) ∈ (𝒟 (.block, P.y.cls)).sols) := by
  obtain ⟨k1, -, k3, k4⟩ := mem_prodSols.1 hs
  have hm : p.IsMarked := k1.1 rfl
  have hA := agree_part (p.isPart_floorPart p.sphereFloor_le)
  obtain ⟨f⟩ := P.nonempty_iso_block hm hP hy
  have hp := PartData.isPart_block hm hP
  have hn : ∀ x y, s(x, y) ∈ p.block.dom.nodes → x ∈ Building.partIncl (p.isPart_floorPart p.sphereFloor_le) ⁻¹' P.W → y ∈ Building.partIncl (p.isPart_floorPart p.sphereFloor_le) ⁻¹' P.W := fun x y hxy hx => by
    refine hp.node x y ⟨hxy, ?_⟩ hx
    rw [show p.block.data.floor x = 0 from Nat.le_zero.1 ((p.block.isBuilding.floor_le x).trans (top_floorBlock _).le), show p.block.data.floor y = 0 from Nat.le_zero.1 ((p.block.isBuilding.floor_le y).trans (top_floorBlock _).le)]
  have hW : p.block.data.sphereMark ⊆ Building.partIncl (p.isPart_floorPart p.sphereFloor_le) ⁻¹' P.W := fun x hx => hP ((hA.sphereMark x).2 hx)
  have hC : (Building.part hp).IsMarked := hy.isMarked_block.iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt
  have htC : (Building.part hp).data.top = 0 := Nat.sub_self _
  -- the block of `p`
  obtain ⟨a1, a2, -⟩ := h.isGood_piece hc hs (none : p.blockPartition.idx)
  rw [key_none] at a1 a2
  have hSp : HasBlockSols 𝒟 p.block.cls := hS _ a1 a2
  have h1 : (buildingClass δ p.block, t) ∈ (𝒟 (.block, p.block.cls)).sols := by
    have h2 := k4 (none : p.blockPartition.idx)
    rw [key_none] at h2
    obtain ⟨g⟩ := _root_.SFT.nonempty_iso_block p
    rwa [← buildingClass_eq.2 ⟨g⟩] at h2
  have h4 := hSp.comp_mem hm.isMarked_block (top_floorBlock _) h1
  -- the keys of the parts of `P.y`
  have hblock : ¬ Position.Empty δ .block P.y.block.cls := by
    rw [← cls_eq_of_iso f]
    refine not_isEmpty_of_comp hC htC fun i hi => ?_
    obtain ⟨z, rfl⟩ := (Building.part hp).exists_pieceOf i
    obtain ⟨⟨g⟩, h5⟩ := nonempty_iso_comp_part hm.isMarked_block (top_floorBlock _) hp hn hW hC htC z
    rw [← cls_eq_of_iso g]
    exact h.notMem_empty (b := ((.block, _) : Position × BClass H)) ⟨_, (h4 _ fun h => hi (h5.2 h)).1⟩
  have hne : ∀ c, ¬ (markedDataKeys δ).IsEmpty ((markedDataKeys δ).key ((.block, P.y.cls) : Position × BClass H) P.y c) := fun c => by
    cases c with
    | none => rw [key_none]; exact hblock
    | some b' =>
      obtain ⟨g, -, -, h7⟩ := P.piecesOfPart
      obtain ⟨Ψ, hΨ⟩ := h7 b'.1
      have h8 : Position.of P.y.sphereFloor (pieceFloor b'.1) = Position.of p.sphereFloor (pieceFloor (g b'.1)) := by
        obtain ⟨z, -, -⟩ := (P.y.piece b'.1).isBuilding.nontrivial 0 (Nat.zero_le _)
        have a1 : P.y.data.floor (P.y.pieceIncl b'.1 z) = pieceFloor b'.1 := floor_of_mem_pieceSet ((P.y.dom.range_incl _).subset ⟨z, rfl⟩)
        have a2 : p.data.floor (p.pieceIncl (g b'.1) (Ψ.φ.φ z)) = pieceFloor (g b'.1) := floor_of_mem_pieceSet ((p.dom.range_incl _).subset ⟨_, rfl⟩)
        rw [← a1, ← a2, hΨ, PartData.position_floor hm hP hy]
      have h9 : pieceFloor (g b'.1) ≠ p.sphereFloor := fun h => b'.2 (Position.of_eq_block.1 (h8.trans (Position.of_eq_block.2 h)))
      have h10 := (h.isGood_piece hc hs (some ⟨g b'.1, h9⟩ : p.blockPartition.idx)).1
      have h11 : (markedDataKeys δ).key ((.block, P.y.cls) : Position × BClass H) P.y (some b' : P.y.blockPartition.idx) = (markedDataKeys δ).key ((.block, b) : Position × BClass H) p (some ⟨g b'.1, h9⟩ : p.blockPartition.idx) := Prod.ext h8 (cls_eq_of_iso Ψ).symm
      exact h11 ▸ h10
  have hM : (markedDataKeys δ).Mem ((.block, P.y.cls) : Position × BClass H) P.y := ⟨fun _ => hy, rfl⟩
  have hE := (markedDataKeys δ).not_isEmpty_of_parts _ P.y hM hne
  refine ⟨hE, fun hlt => mem_sols_of_partData hs P hP hy (h.2 _ hE hlt) hSp (hS _ hblock ?_)⟩
  rcases (markedDataKeys δ).key_lt _ P.y hM ((markedDataKeys δ).ht_lt_top hc _) hne (none : P.y.blockPartition.idx) with h5 | ⟨-, -, h5⟩
  · rw [key_none] at h5
    exact DataKeys.Lt.trans h5 hlt
  · rw [key_none] at h5
    rw [h5]; exact hlt

section Main

variable (hn : 2 ≤ n) (hc : ModuliCompact δ) {b : BClass H} (h𝒟 : EarlierGood R stdRho 𝒟 ((.block, b) : Position × BClass H)) (hinv : EarlierInv R 𝒟 b) (hb : Multiset.card b.1.1 ≠ 2)
  {p : Building H 3 (δ.δ 0).δ} (hp : (buildingClass δ p, t) ∈ prodSols 𝒟 ((.block, b) : Position × BClass H))
include hn hc h𝒟 hinv hb hp

/-- **The parts `b_i ⊔ c` of the solutions of the collar formula near `p` belong to the sets `U` of their keys**, and these keys are earlier. The parameter `s` is arbitrary. -/
theorem exists_nhds_partsMem {Λ : FormSpace δ → ℚ≥0} (hΛ : IsCollar stdRho 𝒟 ((.block, b) : Position × BClass H) p Λ) :
    ∃ N : Set (BldSpace δ), IsOpen N ∧ buildingClass δ p ∈ N ∧ ∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (ht : α.data.top = 0), buildingClass δ α ∈ N → (∃ (s : ℝ) (e : α.Forms), 0 < Λ (formClass α e) ∧ α.cr = s • e) →
      PartsMem 𝒟 h ht ∧ ∀ i, i ≠ sphereIdx h → DataKeys.Lt δ ((.block, (comp h ht i).cls) : Position × BClass H) (.block, b) := by
  classical
  have hE : CollarExists (Position × BClass H) R := collarExists_of R (fun p _ V db hd hV => (nearDecompositionCont p hd hV).toId) (fun p => uniqueNearId p) (fun p => hasPieceForms p) hasStraightMembers
  have key := fun P hP hy => key_of_partData hc h𝒟 (fun b' h1 h2 => (hinv b' h1 h2).sols) hp P hP hy
  let N₁ : PartData p → Set (BldSpace δ) := fun P =>
    if P.y.IsMarked then (if ¬ Position.Empty δ .block P.y.cls ∧ DataKeys.Lt δ ((.block, P.y.cls) : Position × BClass H) (.block, b) then (𝒟 (.block, P.y.cls)).U else univ)
    else ((markedDataKeys δ).memSet ((.block, P.y.cls) : Position × BClass H))ᶜ
  obtain ⟨V, hV, hpV, h1⟩ := comp_mem_of_collar hn hE (collarUnique R) hc h𝒟 hp hΛ N₁ (fun P => by
    change IsOpen (ite _ _ _)
    split_ifs with h1 h2
    · exact (h𝒟.2 _ h2.1 h2.2).isOpen_U
    · exact isOpen_univ
    · exact ((markedDataKeys δ).isClopen_memSet _).compl.isOpen) fun P hP => by
    change _ ∈ ite _ _ _
    split_ifs with h1 h2
    · exact ((key P hP h1).2 h2.2).1
    · exact mem_univ _
    · exact fun h3 => h1 ((((markedDataKeys δ).mem_memSet _ _).1 h3).1 rfl)
  refine ⟨V ∩ (markedDataKeys δ).memSet ((.block, b) : Position × BClass H), hV.inter ((markedDataKeys δ).isClopen_memSet _).isOpen, ⟨hpV, ((markedDataKeys δ).mem_memSet _ _).2 (mem_prodSols.1 hp).1⟩, fun α h ht hα he => ?_⟩
  have hαb : α.cls = b := (((markedDataKeys δ).mem_memSet _ _).1 hα.2).2
  choose P hP hcl hN using h1 α h ht hα.1 he
  have hy : ∀ i, (P i).y.IsMarked := fun i => by
    by_contra h2
    have h3 := hN i
    rw [show N₁ (P i) = _ from if_neg h2] at h3
    exact h3 (((markedDataKeys δ).mem_memSet _ _).2 ⟨fun _ => comp_isMarked h ht i, hcl i⟩)
  have hE' : ∀ i, ¬ Position.Empty δ .block (comp h ht i).cls := fun i => by rw [hcl i]; exact (key _ (hP i) (hy i)).1
  have hlt : ∀ i, i ≠ sphereIdx h → DataKeys.Lt δ ((.block, (comp h ht i).cls) : Position × BClass H) (.block, b) := fun i hi => by
    obtain ⟨j, hj, hij⟩ : ∃ j, j ≠ sphereIdx h ∧ i ≠ j := by
      by_contra h2
      push Not at h2
      refine hb ?_
      have h3 : Multiset.card α.cls.1.1 = Nat.card α.dom.PieceIdx := by rw [← card_type_eq]; rfl
      rw [← hαb, h3, Nat.card_eq_two_iff]
      exact ⟨i, sphereIdx h, hi, eq_univ_of_forall fun j => (Classical.em (j = sphereIdx h)).symm.imp (fun h4 => (h2 j h4).symm) id⟩
    rw [← hαb]
    exact comp_key_lt hc h ht (fun i _ => hE' i) hi hj hij
  refine ⟨fun i hi => ?_, hlt⟩
  have h3 := hN i
  rw [show N₁ (P i) = _ from if_pos (hy i), if_pos ⟨hcl i ▸ hE' i, hcl i ▸ hlt i hi⟩] at h3
  rw [hcl i]
  exact h3

/-- **The solutions of the collar formula near `p` are the buildings whose parts are solutions**, in one direction, for all parameters `s ∈ [0, 1]` at once. Near `p` the product formula is assumed for the buildings whose parts `b_i ⊔ c` belong to the sets `U` of their keys. -/
theorem exists_nhds_isBlockSol {Λ : FormSpace δ → ℚ≥0} (hΛ : IsCollar stdRho 𝒟 ((.block, b) : Position × BClass H) p Λ)
    (hprod : ∃ N : Set (BldSpace δ), IsOpen N ∧ buildingClass δ p ∈ N ∧ ∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (ht : α.data.top = 0), buildingClass δ α ∈ N → PartsMem 𝒟 h ht → IsBlockProductFor 𝒟 Λ h ht) :
    ∃ N : Set (BldSpace δ), IsOpen N ∧ buildingClass δ p ∈ N ∧ ∀ (α : Building H 3 (δ.δ 0).δ) (h : α.IsMarked) (ht : α.data.top = 0), buildingClass δ α ∈ N → ∀ s ∈ Icc (0 : ℝ) 1, (∃ e : α.Forms, 0 < Λ (formClass α e) ∧ α.cr = s • e) → IsBlockSol 𝒟 h ht s := by
  classical
  obtain ⟨N₁, h1, h2, h3⟩ := exists_nhds_partsMem hn hc h𝒟 hinv hb hp hΛ
  obtain ⟨N₂, h4, h5, h6⟩ := hprod
  refine ⟨N₁ ∩ N₂, h1.inter h4, ⟨h2, h5⟩, fun α h ht hα s hs ⟨e, he, hcr⟩ => ?_⟩
  have hU := (h3 α h ht hα.1 ⟨s, e, he, hcr⟩).1
  rw [h6 α h ht hα.2 hU e] at he
  by_cases hz : SphereZero e
  · rw [if_pos hz, CanonicallyOrderedAdd.prod_pos] at he
    refine ⟨hs, hcr ▸ hz.smul s, fun i hi => ClassData.mem_sols.2 ⟨hU i hi, hs, _, he ⟨i, hi⟩ (Finset.mem_univ _), ?_⟩⟩
    rw [← resPart_cr (isPart_withSphere h ht i), hcr]
    exact Forms.ext_eval fun y v => (resPart_eval _ _ y v).trans (congrArg (s • ·) (resPart_eval _ e y v)).symm
  · rw [if_neg hz] at he
    exact absurd he (lt_irrefl _)

end Main

end SFT
