import SFT.Invariance.PartSolutions
import SFT.Invariance.PartsRange

/-!
# The parts of a product of solutions are solutions

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13, 16 and 18.

Let `p` be a building with a marked sphere, on any number of floors, and `P` a part of `p` which contains the marked points of the sphere; `P.y` is this part without the floors on which it consists of trivial cylinders.

* **`mem_sols_of_partData`**: if `p` is a product of solutions and `P.y` has a marked sphere, then `P.y` is a solution for its key. This is the converse of `isBlockSol_of_partData`, for one part.
* **`compsOverSolutions`**: the parts `b_i ⊔ c` of the buildings near `p` are the points over such parts `P`, and are visibly near them.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

attribute [local instance] markedDataKeys

variable {𝒟 : Position × BClass H → ClassData δ} {R : CRRep δ} {t : ℝ}

/-- **A part `P` of a product of solutions which contains the marked sphere is a solution** for its key. The invariant on the solutions is used at the block of `p`, from the building to its parts `b_i ⊔ c`, and at the block of `P.y`, from the parts to the building. -/
theorem mem_sols_of_partData {p : Building H 3 (δ.δ 0).δ} {b : BClass H} (hs : (buildingClass δ p, t) ∈ prodSols 𝒟 ((.block, b) : Position × BClass H)) (P : PartData p) (hP : p.data.sphereMark ⊆ P.W) (hy : P.y.IsMarked)
    (hg : IsGood R stdRho 𝒟 ((.block, P.y.cls) : Position × BClass H)) (hS : HasBlockSols 𝒟 p.block.cls) (hS' : HasBlockSols 𝒟 P.y.block.cls) : (buildingClass δ P.y, t) ∈ (𝒟 (.block, P.y.cls)).sols := by
  obtain ⟨k1, -, k3, k4⟩ := mem_prodSols.1 hs
  have hm : p.IsMarked := k1.1 rfl
  have hA := agree_part (p.isPart_floorPart p.sphereFloor_le)
  obtain ⟨f⟩ := P.nonempty_iso_block hm hP hy
  have hp := PartData.isPart_block hm hP
  have hW : p.block.data.sphereMark ⊆ Building.partIncl (p.isPart_floorPart p.sphereFloor_le) ⁻¹' P.W := fun x hx => hP ((hA.sphereMark x).2 hx)
  have hn : ∀ x y, s(x, y) ∈ p.block.dom.nodes → x ∈ Building.partIncl (p.isPart_floorPart p.sphereFloor_le) ⁻¹' P.W → y ∈ Building.partIncl (p.isPart_floorPart p.sphereFloor_le) ⁻¹' P.W := fun x y hxy hx => by
    refine hp.node x y ⟨hxy, ?_⟩ hx
    rw [show p.block.data.floor x = 0 from Nat.le_zero.1 ((p.block.isBuilding.floor_le x).trans (top_floorBlock _).le), show p.block.data.floor y = 0 from Nat.le_zero.1 ((p.block.isBuilding.floor_le y).trans (top_floorBlock _).le)]
  have hC : (Building.part hp).IsMarked := hy.isMarked_block.iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt
  have htC : (Building.part hp).data.top = 0 := Nat.sub_self _
  -- the block of `p`
  have h1 : (buildingClass δ p.block, t) ∈ (𝒟 (.block, p.block.cls)).sols := by
    have h2 := k4 none
    obtain ⟨g⟩ := _root_.SFT.nonempty_iso_block p
    change (_, t) ∈ (𝒟 (Position.of _ (p.data.floor (p.blockPartition.base none)), _)).sols at h2
    rw [floor_base_none, Position.of_self, cls_eq_of_iso g, ← buildingClass_eq.2 ⟨g⟩] at h2
    exact h2
  obtain ⟨h2, h3, h4⟩ := (hS _ hm.isMarked_block (top_floorBlock _) t rfl).1 h1
  -- the block of `P.y`
  have h5 : (buildingClass δ P.y.block, t) ∈ (𝒟 (.block, P.y.block.cls)).sols := by
    rw [buildingClass_eq.2 ⟨f⟩]
    refine (hS' _ hC htC t (cls_eq_of_iso f)).2 ⟨h2, ?_, fun i hi => ?_⟩
    · rw [← resPart_cr hp, sphereZero_resPart hp hW]; exact h3
    · obtain ⟨z, rfl⟩ := (Building.part hp).exists_pieceOf i
      obtain ⟨⟨g⟩, h5⟩ := nonempty_iso_comp_part hm.isMarked_block (top_floorBlock _) hp hn hW hC htC z
      have h6 := h4 _ fun h => hi (h5.2 h)
      rwa [← buildingClass_eq.2 ⟨g⟩, cls_eq_of_iso g] at h6
  rcases Nat.eq_zero_or_pos P.y.data.top with h0 | h0
  · obtain ⟨g⟩ := (hy.formClass_block h0 P.y.cr).1
    rwa [← cls_eq_of_iso g, buildingClass_eq.2 ⟨g⟩] at h5
  · refine ((hg.sols_conn (Or.inl rfl)).superset (mem_prodSols.2 ⟨⟨fun _ => hy, rfl⟩, fun _ => h0, P.cylHolomorphic k3, fun c => ?_⟩)).1
    cases c with
    | none =>
      obtain ⟨g⟩ := _root_.SFT.nonempty_iso_block P.y
      change (_, t) ∈ (𝒟 (Position.of _ (P.y.data.floor (P.y.blockPartition.base none)), _)).sols
      rw [floor_base_none, Position.of_self, cls_eq_of_iso g, ← buildingClass_eq.2 ⟨g⟩]
      exact h5
    | some b' =>
      obtain ⟨g, -, -, h7⟩ := P.piecesOfPart
      obtain ⟨Ψ, hΨ⟩ := h7 b'.1
      have h8 : Position.of P.y.sphereFloor (pieceFloor b'.1) = Position.of p.sphereFloor (pieceFloor (g b'.1)) := by
        obtain ⟨z, -, -⟩ := (P.y.piece b'.1).isBuilding.nontrivial 0 (Nat.zero_le _)
        have a1 : P.y.data.floor (P.y.pieceIncl b'.1 z) = pieceFloor b'.1 := floor_of_mem_pieceSet ((P.y.dom.range_incl _).subset ⟨z, rfl⟩)
        have a2 : p.data.floor (p.pieceIncl (g b'.1) (Ψ.φ.φ z)) = pieceFloor (g b'.1) := floor_of_mem_pieceSet ((p.dom.range_incl _).subset ⟨_, rfl⟩)
        rw [← a1, ← a2, hΨ, PartData.position_floor hm hP hy]
      have h9 : pieceFloor (g b'.1) ≠ p.sphereFloor := fun h => b'.2 (Position.of_eq_block.1 (h8.trans (Position.of_eq_block.2 h)))
      have h10 : (buildingClass δ (p.piece (g b'.1)), t) ∈ (𝒟 (Position.of p.sphereFloor (pieceFloor (g b'.1)), (p.piece (g b'.1)).cls)).sols := k4 (some ⟨g b'.1, h9⟩)
      rw [← h8, ← buildingClass_eq.2 ⟨Ψ⟩, cls_eq_of_iso Ψ] at h10
      exact h10

/-- **The parts `b_i ⊔ c` of the buildings near a product of solutions `p` lie over parts of `p` which are solutions.** Let `X` be a chart at `p` with the areas of the centre near the centre. For `x` near the centre, if `Ψ(x)` has one floor and a marked sphere, then for every `i` there is a part `P` in the cover, such that `b_i ⊔ c` is the set of the points `[y]` with `y` over `P`, `P` contains the marked points of the sphere, `P.y` has a marked sphere, `b_i ⊔ c` is visibly near `P`, and `P.y` is a solution for its key if this key is good and the invariant on the solutions holds at the blocks of `p` and `P.y`. -/
theorem compsOverSolutions {p : Building H 3 (δ.δ 0).δ} {b : BClass H} (hs : (buildingClass δ p, t) ∈ prodSols 𝒟 ((.block, b) : Position × BClass H)) {X : ChartData δ} (hX : X.AreaNear) {Φ : Building.Iso p (X.glued X.center X.center_mem)} {a : BClass H} (𝒞 : PartCover Φ a) (ℓ : ℝ) :
    ∀ᶠ x in 𝓝 X.center, ∀ (hx : x ∈ X.O) (h : (X.glued x hx).IsMarked) (ht : (X.glued x hx).data.top = 0) (i : (X.glued x hx).dom.PieceIdx),
      ∃ j, p.data.sphereMark ⊆ (𝒞.P j).W ∧ (𝒞.P j).y.IsMarked ∧ (∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1), X.pr x y ∈ withSphere h i ↔ y ∈ partSet Φ (𝒞.P j)) ∧ (𝒞.partChart j).VisiblyNear hx (isPart_withSphere h ht i) ℓ ∧
        (IsGood R stdRho 𝒟 ((.block, (𝒞.P j).y.cls) : Position × BClass H) → HasBlockSols 𝒟 p.block.cls → HasBlockSols 𝒟 (𝒞.P j).y.block.cls → (buildingClass δ (𝒞.P j).y, t) ∈ (𝒟 (.block, (𝒞.P j).y.cls)).sols) := by
  obtain ⟨k1, -, k3, -⟩ := mem_prodSols.1 hs
  have hm : p.IsMarked := k1.1 rfl
  filter_upwards [partsVisiblyNear_range k3 𝒞 ℓ, hX] with x h1 h2 hx h ht i
  obtain ⟨j, a1, a2, -, a3, -⟩ := h1 hx _ 0 (isPart_withSphere h ht i)
  have a4 := a1 ((mark_subset_sphereIdx h).trans subset_union_right)
  have a5 := isMarked_y_of_range hm hx (h2 hx) h ht (𝒞.P j) a4 a2
  exact ⟨j, a4, a5, a2, a3, fun hg hS hS' => mem_sols_of_partData hs (𝒞.P j) a4 a5 hg hS hS'⟩

end SFT
