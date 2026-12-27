import SFT.Invariance.MarkedRank
import SFT.Perturbation.ModuliCompactOf
import SFT.Perturbation.InductionPieceLimits
import SFT.Perturbation.ProductsCompactOf
import SFT.Invariance.BlockLimit

/-!
# The laws for the buildings with a marked sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 13; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory* (arXiv math/0308183), Chapters 8 and 9.

Let `α = b ⊔ c` be a building with a marked sphere `c`. The invariant `bInv α` of `b` is called realized if it is the invariant of trivial cylinders (also of none), or of a holomorphic building.

* **`Building.IsMarked.hasCurves_of_isHolomorphic`**: for a holomorphic `α` the invariant of `b` is realized. `Building.hasCurves_of_inv`: this includes the case in which `α` is the sphere alone.
* **`Building.IsMarked.hasCurves_of_parts`**: it is realized if the invariants of the block without `c` and of the pieces on the other floors are.
* **`PartData.isMarked_y`**: the part of a building `p` with a marked sphere, over a range of floors which contains the marked points, has a marked sphere, if every open and closed part of the range, closed under the nodal pairs in the range, has a point off the trivial cylinders.
* `Building.IsMarked.exists_split_block`: the invariant of `b` as a composition of the floors below, the block without `c`, and the floors above. `Building.finite_blockClasses`: finitely many classes of blocks for a given invariant.
* **`finite_markedPatterns`**: for a given class only finitely many patterns occur, consisting of the class of the block and the classes of the pieces below and above, with multiplicities, if the invariants of all parts are realized.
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] {δ : WeightSequence J}

namespace Building

variable {α : Building H 3 (δ.δ 0).δ}

/-! ## 1. The invariant without the marked sphere -/

/-- An invariant is realized by some number of floors if and only if it is that of trivial cylinders or its largest height is not `0`. -/
theorem exists_isRealized_iff {t : Invariants H} : (∃ j, IsRealized δ t j) ↔ (∃ s, none ∉ s ∧ t = Invariants.cyl s) ∨ maxHeight δ t ≠ 0 := by
  constructor
  · rintro ⟨j, ⟨-, h⟩ | ⟨γ, h1, h2, -⟩⟩
    exacts [Or.inl h, Or.inr (maxHeight_ne_zero_iff.2 ⟨γ, h1, h2⟩)]
  · rintro (⟨s, h1, rfl⟩ | h)
    · exact ⟨0, isRealized_cyl h1⟩
    · obtain ⟨γ, h1, rfl⟩ := maxHeight_ne_zero_iff.1 h
      exact ⟨_, isRealized_inv_of γ h1⟩

/-- **The sphere alone**: if `α` has the invariant of the marked sphere, then nothing is left without it, and the invariant of no trivial cylinder counts as realized. -/
theorem hasCurves_of_inv (h : α.inv = sphereInv) : (∃ s, none ∉ s ∧ α.bInv = Invariants.cyl s) ∨ maxHeight δ α.bInv ≠ 0 :=
  Or.inl ⟨0, Multiset.notMem_zero _, (eq_bInv (t := Invariants.cyl 0) (h.trans (zero_add sphereInv).symm)).symm⟩

/-- **The marked sphere is one of the pieces**: the piece which contains the marked points has the invariant of the sphere. -/
theorem IsMarked.exists_piece_sphere (h : α.IsMarked) : ∃ p : α.floorPieces, pieceFloor p = α.sphereFloor ∧ (α.piece p).inv = sphereInv := by
  obtain ⟨x, hx, -, hsp, hc, hi⟩ := h.exists_sphere le_rfl (δ.δ 0).pos
  obtain ⟨p, hp⟩ := exists_pieceSet (h.mark_subset hx).2
  have hl : LocallyConnectedSpace α.dom.S := ChartedSpace.locallyConnectedSpace E2 α.dom.S
  have hC : IsClopen (connectedComponent x) := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have hq : ∀ y ∈ connectedComponent x, y ∉ α.data.punct ∧ y ∉ α.dom.nodalPts := fun y hy => by
    refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · have h2 : y ∈ α.data.special ∩ connectedComponent x := ⟨BuildingData.punct_subset_special h1, hy⟩
      rw [hsp] at h2
      exact notMem_punct_of_mark h2 h1
    · have h2 : y ∈ α.data.special ∩ connectedComponent x := ⟨Or.inr h1, hy⟩
      rw [hsp] at h2
      exact disjoint_left.1 α.isBuilding.free_nodal (Or.inl (Or.inr h2)) h1
  have e : pieceSet p = connectedComponent x := by
    refine Subset.antisymm (fun y hy => ?_) (component_subset (isPart_pieceSet p).clopen hp)
    refine NodedSurface.mem_of_pieceOf_eq (X := α.data.inner) hC (fun a b hab ha => ((hq a ha).2 ⟨_, (BuildingData.mem_inner_nodes.1 hab).1, Sym2.mem_mk_left _ _⟩).elim) (x := x) ?_ mem_connectedComponent
    exact ((mem_pieceSet_iff α p x).1 hp).trans ((mem_pieceSet_iff α p y).1 hy).symm
  refine ⟨p, (floor_of_mem_pieceSet hp).symm.trans (h.floor_eq hx), (inv_pieceBuilding _ _ p).trans ?_⟩
  rw [e]
  have h3 : ∀ A : Set α.dom.S, A ⊆ α.data.punct → labels (A ∩ connectedComponent x) α.data.orbit = 0 := fun A hA => by
    rw [show A ∩ connectedComponent x = ∅ from eq_empty_of_forall_notMem fun y hy => (hq y hy.2).1 (hA hy.1)]
    exact labels_empty _
  refine Prod.ext ?_ (Prod.ext (h3 _ fun y hy => Or.inr hy.1) (h3 _ fun y hy => Or.inl hy.1))
  rw [← hc]; exact congrArg (fun t => t.1) hi

/-- A holomorphic building with a marked sphere and one floor. -/
theorem IsMarked.exists_isRealized_of_top (h : α.IsMarked) (hα : α.IsHolomorphic) (ht : α.data.top = 0) : ∃ j, IsRealized δ α.bInv j := by
  classical
  obtain ⟨p₀, -, hi⟩ := h.exists_piece_sphere
  obtain ⟨s, hs, h1⟩ := slab_floor (α := α) le_rfl (δ.δ 0).pos 0
  have hf : ∀ x, α.data.floor x = 0 := fun x => Nat.le_zero.1 ((α.isBuilding.floor_le x).trans ht.le)
  have h2 : α.data.slab {x | α.data.floor x = 0} 0 0 = α.inv := by
    have h3 : α.data.slab univ 0 α.data.top = α.inv := BuildingData.slab_univ α
    rw [ht] at h3
    rwa [show {x | α.data.floor x = 0} = univ from eq_univ_of_forall hf]
  rw [h2, Finset.filter_true_of_mem fun (c : α.floorPieces) _ => show pieceFloor c = 0 from hf _, ← Finset.sum_erase_add _ _ (Finset.mem_univ p₀), add_right_comm] at h1
  rw [← eq_bInv (h1.trans (congrArg (_ + ·) hi))]
  exact ⟨_, (isRealized_sum _ _ (fun p => (α.piece p).data.top + 1) fun p _ => isRealized_inv_of _ (isHolomorphic_piece hα p)).add (isRealized_cyl hs)⟩

/-- **The invariant without the marked sphere of a holomorphic building is realized**, by trivial cylinders or by a holomorphic building. -/
theorem IsMarked.hasCurves_of_isHolomorphic (h : α.IsMarked) (hα : α.IsHolomorphic) : (∃ s, none ∉ s ∧ α.bInv = Invariants.cyl s) ∨ maxHeight δ α.bInv ≠ 0 := by
  obtain ⟨j, hj⟩ := h.isMarked_block.exists_isRealized_of_top ((agree_part (α.isPart_floorPart α.sphereFloor_le)).isHolomorphic hα) (top_floorBlock _)
  exact exists_isRealized_iff.1 ⟨_, h.isRealized_bInv hj (c := fun p => (α.piece p).data.top + 1) fun p _ => isRealized_inv_of _ (isHolomorphic_piece hα p)⟩

/-- **The invariant without the marked sphere is realized if those of the parts are**: of the block without the sphere, and of the pieces on the other floors. The building itself need not be holomorphic. -/
theorem IsMarked.hasCurves_of_parts (h : α.IsMarked) (hv : (∃ s, none ∉ s ∧ α.block.bInv = Invariants.cyl s) ∨ maxHeight δ α.block.bInv ≠ 0) (hp : ∀ p ∈ α.otherPieces, maxHeight δ (α.piece p).inv ≠ 0) :
    (∃ s, none ∉ s ∧ α.bInv = Invariants.cyl s) ∨ maxHeight δ α.bInv ≠ 0 := by
  obtain ⟨j, hj⟩ := exists_isRealized_iff.2 hv
  have h1 : ∀ p : α.floorPieces, ∃ i, p ∈ α.otherPieces → IsRealized δ (α.piece p).inv i := fun p => by
    by_cases h2 : p ∈ α.otherPieces
    · obtain ⟨i, hi⟩ := exists_isRealized_iff.2 (Or.inr (hp p h2)); exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun h3 => absurd h3 h2⟩
  choose c hc using h1
  exact exists_isRealized_iff.1 ⟨_, h.isRealized_bInv hj (c := c) fun p h2 => hc p (mem_otherPieces.2 h2)⟩

end Building

/-! ## 2. The part of a limit which contains the marked sphere -/

namespace BuildingData

variable {X Y : NodedSurface} {B : BuildingData H X} {W : Set X.S} {k : ℕ} {δ' : OrbitsStar H → ℝ}

/-- **Going up through dropped floors**: `q'` is reached from the positive puncture `p` through interface pairs and trivial cylinders on floors which are dropped. -/
inductive UpTo (B : BuildingData H X) (W : Set X.S) : X.S → X.S → Prop
  | base {p q' : X.S} (h : B.IsIface p q') (hq : q' ∈ W) : UpTo B W p q'
  | step {p q p₁ q' : X.S} (h : B.IsIface p q) (hq : q ∈ W) (hk : ¬ B.Kept W (B.floor q)) (hp : B.IsCylPair q p₁) (hu : UpTo B W p₁ q') : UpTo B W p q'

theorem UpTo.mem {p q' : X.S} (h : UpTo B W p q') : p ∈ B.posAll ∧ q' ∈ W := by
  induction h with
  | base h hq => exact ⟨Or.inr ⟨_, h⟩, hq⟩
  | step h _ _ _ _ ih => exact ⟨Or.inr ⟨_, h⟩, ih.2⟩

/-- A chain can be continued. -/
theorem UpTo.chain {p q' : X.S} (h : UpTo B W p q') : ∀ {z q : X.S} {R : Set (E2 × E2)}, Chain B W z q R → ¬ B.Kept W (B.floor q) → B.IsCylPair q p → ∃ R', Chain B W z q' R' := by
  induction h with
  | base h hq => exact fun hc hk hp => ⟨_, .step hc hk hp h hq⟩
  | step h hq hk hp _ ih => exact fun hc hk' hp' => ih (.step hc hk' hp' h hq) hk hp

/-- The negative puncture of a trivial cylinder is unique. -/
theorem IsBuilding.eq_neg (hB : B.IsBuilding k δ') {x q q' : X.S} (hx : B.IsTrivialCyl x) (h : q ∈ B.negAll) (h' : q' ∈ B.negAll) (hq : q ∈ connectedComponent x) (hq' : q' ∈ connectedComponent x) : q = q' := by
  obtain ⟨_, -, _, -, -, -, -, -, -, h2⟩ := IsTrivialCyl.exists_punct hB hx
  rw [h2 q h hq, h2 q' h' hq']

/-- The positive puncture of a trivial cylinder is unique. -/
theorem IsBuilding.eq_pos (hB : B.IsBuilding k δ') {x p p' : X.S} (hx : B.IsTrivialCyl x) (h : p ∈ B.posAll) (h' : p' ∈ B.posAll) (hp : p ∈ connectedComponent x) (hp' : p' ∈ connectedComponent x) : p = p' := by
  obtain ⟨_, -, _, -, -, -, -, -, h2, -⟩ := IsTrivialCyl.exists_punct hB hx
  rw [h2 p h hp, h2 p' h' hp']

/-- **The points which belong to `D`**, for a set `D` of points on the kept floors: on a kept floor the points of `D`; on a dropped floor the points of the trivial cylinders from which, down and up through dropped floors, only points of `D` on kept floors are reached. -/
def Near (B : BuildingData H X) (W D : Set X.S) (x : X.S) : Prop :=
  (B.Kept W (B.floor x) → x ∈ D) ∧ (¬ B.Kept W (B.floor x) → (∀ q ∈ connectedComponent x, ∀ z R, Chain B W z q R → z ∈ D) ∧ ∀ p ∈ connectedComponent x, ∀ q', B.Kept W (B.floor q') → UpTo B W p q' → q' ∈ D)

variable {D : Set X.S}

theorem Near.component (hB : B.IsBuilding k δ') (hD : IsClopen D) {x y : X.S} (h : Near B W D x) (hy : y ∈ connectedComponent x) : Near B W D y := by
  have e := hB.floor_component hy
  have e' := connectedComponent_eq hy
  unfold Near
  rw [e, ← e']
  exact ⟨fun hk => component_subset hD (h.1 hk) hy, h.2⟩

/-- **The set of these points is closed under the nodal pairs in `W`**, if `D` is closed under the nodes inside the floors and under chains. -/
theorem Near.node (hB : B.IsBuilding k δ') (hn : ∀ x y, B.IsNode x y → x ∈ D → y ∈ W → y ∈ D) (hc : ∀ z q R, Chain B W z q R → B.Kept W (B.floor q) → (z ∈ D ↔ q ∈ D)) {x y : X.S} (hxy : s(x, y) ∈ X.nodes)
    (hx : x ∈ W) (hy : y ∈ W) (h : Near B W D x) : Near B W D y := by
  rcases hB.floor_node x y hxy with hf | hi | hi
  · have hk : B.Kept W (B.floor x) := ⟨x, hx, rfl, hB.not_isTrivialCyl_of_isNode ⟨hxy, hf⟩⟩
    exact ⟨fun _ => hn x y ⟨hxy, hf⟩ (h.1 hk) hy, fun h1 => absurd (hf ▸ hk) h1⟩
  · -- `y` lies above `x`
    have hyn : y ∈ B.negAll := Or.inr ⟨_, hi⟩
    have hxp : x ∈ B.posAll := Or.inr ⟨_, hi⟩
    refine ⟨fun hky => ?_, fun hky => ?_⟩
    · by_cases hkx : B.Kept W (B.floor x)
      · exact (hc x y _ (.base hx hkx hi hy) hky).1 (h.1 hkx)
      · exact (h.2 hkx).2 x mem_connectedComponent y hky (.base hi hy)
    · have hty := not_kept hy hky
      refine ⟨fun q hq z R hz => ?_, fun p hp q' hkq hu => ?_⟩
      · obtain rfl := hB.eq_neg hty hz.mem_right.2 hyn hq mem_connectedComponent
        by_cases hkx : B.Kept W (B.floor x)
        · rw [(hz.unique_left hB (.base hx hkx hi hy)).1]; exact h.1 hkx
        · cases hz with
          | base _ hk h1 _ => obtain rfl := h1.eq_left hi; exact absurd hk hkx
          | step hz _ hp h1 _ =>
            obtain rfl := h1.eq_left hi
            exact (h.2 hkx).1 _ (by rw [← connectedComponent_eq hp.2.2.1]; exact mem_connectedComponent) z _ hz
      · have hpy : B.IsCylPair y p := ⟨hyn, hu.mem.1, hp, hty⟩
        by_cases hkx : B.Kept W (B.floor x)
        · obtain ⟨R', h1⟩ := hu.chain (.base hx hkx hi hy) hky hpy
          exact (hc _ _ _ h1 hkq).1 (h.1 hkx)
        · exact (h.2 hkx).2 x mem_connectedComponent q' hkq (.step hi hy hky hpy hu)
  · -- `y` lies below `x`
    have hyp : y ∈ B.posAll := Or.inr ⟨_, hi⟩
    have hxn : x ∈ B.negAll := Or.inr ⟨_, hi⟩
    refine ⟨fun hky => ?_, fun hky => ?_⟩
    · by_cases hkx : B.Kept W (B.floor x)
      · exact (hc y x _ (.base hy hky hi hx) hkx).2 (h.1 hkx)
      · exact (h.2 hkx).1 x mem_connectedComponent y _ (.base hy hky hi hx)
    · have hty := not_kept hy hky
      refine ⟨fun q hq z R hz => ?_, fun p hp q' hkq hu => ?_⟩
      · have e := connectedComponent_eq hq
        have hpy : B.IsCylPair q y := ⟨hz.mem_right.2, hyp, e ▸ mem_connectedComponent, (isTrivialCyl_congr e).1 hty⟩
        have hkq : ¬ B.Kept W (B.floor q) := by rw [hB.floor_component hq]; exact hky
        have h1 := Chain.step hz hkq hpy hi hx
        by_cases hkx : B.Kept W (B.floor x)
        · exact (hc _ _ _ h1 hkx).2 (h.1 hkx)
        · exact (h.2 hkx).1 x mem_connectedComponent z _ h1
      · obtain rfl := hB.eq_pos hty hu.mem.1 hyp hp mem_connectedComponent
        cases hu with
        | base h1 _ => obtain rfl := h1.eq_right hi; exact h.1 hkq
        | step h1 _ hk hp₁ hu =>
          obtain rfl := h1.eq_right hi
          exact (h.2 hk).2 _ hp₁.2.2.1 q' hkq hu

end BuildingData

/-- An embedding keeps `halfEuler` of an open and closed set of its image. -/
theorem NodedSurface.IsEmb.halfEuler_eq {X Y : NodedSurface} {ι : Y.S → X.S} (h : NodedSurface.IsEmb (X := X) (Y := Y) ι) {W : Set X.S} (hW : IsClopen W) (hr : W ⊆ range ι) (hY : Nonempty Y.S) : halfEuler (ι ⁻¹' W) = halfEuler W := by
  let e := h.emb.toOpenPartialHomeomorph.trans (OpenPartialHomeomorph.ofSet W hW.2)
  have h1 : e.source = ι ⁻¹' W := by
    ext y
    simp only [e, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.ofSet_source, mem_inter_iff, mem_preimage, IsOpenEmbedding.toOpenPartialHomeomorph_source, mem_univ, true_and]
    rfl
  have h2 : e.target = W := by
    ext x
    simp only [e, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.ofSet_target, IsOpenEmbedding.toOpenPartialHomeomorph_target, mem_inter_iff]
    exact ⟨fun h => h.1, fun hx => ⟨hx, hr hx⟩⟩
  have h3 := SFT.halfEuler_eq e (h1 ▸ (hW.preimage h.continuous).1) (h2 ▸ hW.1)
  rwa [h1, h2] at h3

variable {p : Building H 3 (δ.δ 0).δ}

/-- **The part of a limit which contains the marked points has a marked sphere**, if every open and closed part of its range, closed under the nodal pairs in the range, has a point which does not lie on a trivial cylinder. This condition holds if a connected piece without trivial cylinders of a building near `p` comes from the range. -/
theorem PartData.isMarked_y (hp : p.IsMarked) (P : PartData p) (hm : p.data.mark ⊆ P.W)
    (hne : ∀ A ⊆ P.W, IsClopen A → A.Nonempty → (∀ x y, s(x, y) ∈ p.dom.nodes → x ∈ A → y ∈ P.W → y ∈ A) → ∃ x ∈ A, ¬ p.data.IsTrivialCyl x) : P.y.IsMarked := by
  have hB := p.isBuilding
  have hC := P.y.isBuilding
  have hD := P.drop
  have hlX : LocallyConnectedSpace p.dom.S := ChartedSpace.locallyConnectedSpace E2 p.dom.S
  have hlY : LocallyConnectedSpace P.y.dom.S := ChartedSpace.locallyConnectedSpace E2 P.y.dom.S
  have hsur : ∀ x ∈ P.W, p.data.Kept P.W (p.data.floor x) → ∃ y, P.ε y = x := fun x hx hk => hD.range.superset ⟨hx, P.range.floor_le x hx, hk⟩
  have hmem : ∀ y, P.ε y ∈ P.W ∧ p.data.Kept P.W (p.data.floor (P.ε y)) := fun y => ⟨(hD.range.subset ⟨y, rfl⟩).1, (hD.range.subset ⟨y, rfl⟩).2.2⟩
  have hmk : ∀ x ∈ p.data.mark, ∃ y, P.ε y = x := fun x hx => hsur x (hm hx) ⟨x, hm hx, rfl, fun ht => Building.notMem_mark_of_isTrivialCyl ht hx⟩
  have him : P.ε '' P.y.data.mark = p.data.mark := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩; exact (hD.mark z).2 hz
    · intro hx
      obtain ⟨z, rfl⟩ := hmk x hx
      exact ⟨z, (hD.mark z).1 hx, rfl⟩
  have h3 : P.y.data.mark.ncard = 3 := by rw [← ncard_image_of_injective _ hD.emb.injective, him]; exact hp.marks
  refine ⟨h3, ?_, fun c o hc => ?_⟩
  · -- the marked sphere
    obtain ⟨x, hx, -, hsp, hcx, hi⟩ := hp.exists_sphere le_rfl (δ.δ 0).pos
    obtain ⟨z, rfl⟩ := hmk x hx
    have hCo : IsClopen (connectedComponent (P.ε z)) := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
    have hCz : IsClopen (connectedComponent z) := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
    have hr : connectedComponent (P.ε z) ⊆ Set.range P.ε := hD.emb.isClopen_range.connectedComponent_subset ⟨z, rfl⟩
    have hsub : ∀ w ∈ connectedComponent z, w ∈ P.y.data.special → w ∈ P.y.data.mark := fun w hw h => by
      have h1 : P.ε w ∈ p.data.special ∩ connectedComponent (P.ε z) := ⟨(hD.special_iff P.range hB hC w).2 h, hD.emb.image_component z ▸ ⟨w, hw, rfl⟩⟩
      rw [hsp] at h1
      exact (hD.mark w).1 h1
    have hq : ∀ w ∈ connectedComponent z, w ∉ P.y.data.punct := fun w hw h => Building.notMem_punct_of_mark (hsub w hw (BuildingData.punct_subset_special h)) h
    have hcz : P.y.connSet (P.y.dom.pieceOf z) = connectedComponent z := by
      refine Subset.antisymm (fun w hw => ?_) (component_subset (P.y.isClopen_connSet _) rfl)
      refine NodedSurface.mem_of_pieceOf_eq hCz (fun a b hab ha => ?_) (show P.y.dom.pieceOf z = P.y.dom.pieceOf w from (hw : _ = _).symm) mem_connectedComponent
      have h1 : a ∈ P.y.dom.nodalPts := ⟨_, hab, Sym2.mem_mk_left _ _⟩
      exact (disjoint_left.1 hC.free_nodal (Or.inl (Or.inr (hsub a ha (Or.inr h1)))) h1).elim
    have hzero : ∀ A : Set P.y.dom.S, A ⊆ P.y.data.punct → labels (A ∩ connectedComponent z) P.y.data.orbit = 0 := fun A hA => by
      rw [show A ∩ connectedComponent z = ∅ from eq_empty_of_forall_notMem fun w hw => hq w hw.2 (hA hw.1)]
      exact labels_empty _
    have e1 : p.data.partInv (connectedComponent (P.ε z)) = (0, 2, 3) := by rw [← hcx]; exact congrArg (fun t => t.1) hi
    refine ⟨P.y.dom.pieceOf z, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · change P.y.data.partInv (P.y.connSet (P.y.dom.pieceOf z)) = (0, 2, 3)
      rw [hcz]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · refine Eq.trans ?_ (congrArg (fun t => t.1) e1)
        have hu : P.y.data.u = fun y => p.data.u (P.ε y) := funext hD.u
        have h1 := hD.emb.surfaceIntegral_eq (hB.integrable le_rfl (δ.δ 0).pos) (hu ▸ hC.integrable le_rfl (δ.δ 0).pos) hCo hr
        rw [hD.emb.preimage_component, ← hu] at h1
        exact h1
      · refine Eq.trans ?_ (congrArg (fun t => t.2.1) e1)
        change P.y.data.partEuler _ = p.data.partEuler _
        have h1 := hD.emb.halfEuler_eq hCo hr ⟨z⟩
        rw [hD.emb.preimage_component] at h1
        rw [hC.partEuler_eq, hB.partEuler_eq, h1, show (P.y.data.special \ P.y.data.mark) ∩ connectedComponent z = ∅ from eq_empty_of_forall_notMem fun w hw => hw.1.2 (hsub w hw.2 hw.1.1),
          show (p.data.special \ p.data.mark) ∩ connectedComponent (P.ε z) = ∅ from eq_empty_of_forall_notMem fun w hw => hw.1.2 (hsp.subset ⟨hw.1.1, hw.2⟩), ncard_empty, ncard_empty]
      · change (P.y.data.mark ∩ connectedComponent z).ncard = 3
        rw [inter_eq_left.2 fun w hw => ?_, h3]
        have h1 : P.ε w ∈ p.data.special ∩ connectedComponent (P.ε z) := hsp.superset ((hD.mark w).2 hw)
        exact hD.emb.preimage_component z ▸ h1.2
    · change labels (P.y.data.neg ∩ P.y.connSet _) _ = _
      rw [hcz]; exact hzero _ fun w hw => Or.inr (Or.inl hw)
    · change labels (P.y.data.pos ∩ P.y.connSet _) _ = _
      rw [hcz]; exact hzero _ fun w hw => Or.inl (Or.inl hw)
  · -- a connected part of trivial cylinders
    obtain ⟨z₀, hz₀⟩ := P.y.exists_pieceOf c
    have hcl := P.y.isClopen_connSet c
    have ht : ∀ w ∈ P.y.connSet c, P.y.data.IsTrivialCyl w := (hC.trivial_iff le_rfl (δ.δ 0).pos hcl).2 (congrArg (fun t => t.1) hc)
    set D : Set p.dom.S := P.ε '' P.y.connSet c with hDdef
    have hDc : IsClopen D := ⟨(hcl.1.isCompact.image hD.emb.continuous).isClosed, hD.emb.emb.isOpenMap _ hcl.2⟩
    have hsat : ∀ a b, s(a, b) ∈ P.y.dom.nodes → (P.ε a ∈ D ↔ P.ε b ∈ D) := fun a b hab => by
      rw [hDdef, hD.emb.injective.mem_set_image, hD.emb.injective.mem_set_image]
      exact ⟨fun h => (P.y.dom.pieceOf_eq hab).symm.trans h, fun h => (P.y.dom.pieceOf_eq hab).trans h⟩
    have hn : ∀ x y, p.data.IsNode x y → x ∈ D → y ∈ P.W → y ∈ D := fun x y hxy hx hy => by
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hD.node_mem P.range a y hxy
      exact (hsat a b ((hD.node a b).2 hxy).1).1 ⟨a, ha, rfl⟩
    have hch : ∀ z q R, BuildingData.Chain p.data P.W z q R → p.data.Kept P.W (p.data.floor q) → (z ∈ D ↔ q ∈ D) := fun z q R h hk => by
      obtain ⟨a, rfl⟩ := hsur z h.mem_left.1 h.mem_left.2.1
      obtain ⟨b, rfl⟩ := hsur q h.mem_right.1 hk
      exact hsat a b ((hD.iface a b).2 ⟨R, h⟩).1
    let A : Set p.dom.S := {x | x ∈ P.W ∧ BuildingData.Near p.data P.W D x}
    have hAc : ∀ x ∈ A, connectedComponent x ⊆ A := fun x hx y hy => ⟨P.range.mem_component hB hx.1 hy, hx.2.component hB hDc hy⟩
    have hA : IsClopen A := by
      refine ⟨⟨isOpen_iff_mem_nhds.2 fun x hx => ?_⟩, isOpen_iff_mem_nhds.2 fun x hx => Filter.mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent) (hAc x hx)⟩
      refine Filter.mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent) fun y hy hyA => hx (hAc y hyA ?_)
      rw [← connectedComponent_eq hy]; exact mem_connectedComponent
    obtain ⟨x, hx, hxt⟩ := hne A (fun x hx => hx.1) hA ⟨P.ε z₀, (hmem z₀).1, fun _ => ⟨z₀, hz₀, rfl⟩, fun h => absurd (hmem z₀).2 h⟩ fun x y hxy hx hy => ⟨hy, hx.2.node hB hn hch hxy hx.1 hy⟩
    obtain ⟨w, hw, rfl⟩ := hx.2.1 ⟨x, hx.1, rfl, hxt⟩
    exact hxt ((hD.trivial w).1 (ht w hw))

/-! ## 3. Finitely many patterns -/

/-- An invariant is realized by some number of floors. -/
abbrev Realized (δ : WeightSequence J) (t : Invariants H) : Prop := ∃ j, IsRealized δ t j

/-- **The floors `i` to `h` and the floors above them** of an open and closed set `V` which contains with one point of an interface pair the other one. -/
theorem BuildingData.IsBuilding.slab_split {X : NodedSurface} {B : BuildingData H X} {δ' : OrbitsStar H → ℝ} (hB : B.IsBuilding 3 δ') (hδ : ∀ o, 0 < δ' o) {V : Set X.S} (hV : IsClopen V) (hs : ∀ x y, B.IsIface x y → (x ∈ V ↔ y ∈ V)) {l m h : ℕ} (hl : l ≤ m) (hm : m < h) (hh : h ≤ B.top) :
    B.slab (V ∩ {x | l ≤ B.floor x ∧ B.floor x ≤ h}) l h = (B.slab (V ∩ {x | l ≤ B.floor x ∧ B.floor x ≤ m}) l m).comp (B.slab (V ∩ {x | m + 1 ≤ B.floor x ∧ B.floor x ≤ h}) (m + 1) h) ∧
      (B.slab (V ∩ {x | l ≤ B.floor x ∧ B.floor x ≤ m}) l m).2.2 = (B.slab (V ∩ {x | m + 1 ≤ B.floor x ∧ B.floor x ≤ h}) (m + 1) h).2.1 := by
  refine ⟨hB.slab_comp le_rfl hδ hV hl hm, Eq.trans (congrArg (fun A => labels A B.orbit) (Set.ext fun x => ?_)) ((hB.slab_match hs (hm.trans_le hh)).trans (congrArg (fun A => labels A B.orbit) (Set.ext fun x => ?_)))⟩ <;> simp only [mem_inter_iff, mem_ofPred_eq]
  · refine and_congr_right fun h1 => and_iff_left ?_
    have := h1.2; omega
  · refine and_congr_right fun h1 => (and_iff_left ?_).symm
    have := h1.2; omega

namespace Building

variable {α : Building H 3 (δ.δ 0).δ}

/-- **The floors of `b`**, if the parts are realized: `t(b) = x ∘ (f ∘ y)`, where `f` is the block without the sphere, with trivial cylinders, `x` the invariant of the floors below and `y` that of the floors above; all of them are realized. -/
theorem IsMarked.exists_split_block (h : α.IsMarked) (hv : (∃ s, none ∉ s ∧ α.block.bInv = Invariants.cyl s) ∨ maxHeight δ α.block.bInv ≠ 0) (hp : ∀ p ∈ α.otherPieces, maxHeight δ (α.piece p).inv ≠ 0) :
    ∃ (x y : Invariants H) (s : Multiset (OrbitsStar H)), Realized δ x ∧ Realized δ y ∧ Realized δ (α.block.bInv + Invariants.cyl s) ∧ x.2.2 = (α.block.bInv + Invariants.cyl s).2.1 ∧ (α.block.bInv + Invariants.cyl s).2.2 = y.2.1 ∧
      α.bInv = x.comp ((α.block.bInv + Invariants.cyl s).comp y) ∧ (∀ m, α.sphereFloor = m + 1 → x = α.data.slab {z | 0 ≤ α.data.floor z ∧ α.data.floor z ≤ m} 0 m) ∧
        (α.sphereFloor < α.data.top → y = α.data.slab {z | α.sphereFloor + 1 ≤ α.data.floor z ∧ α.data.floor z ≤ α.data.top} (α.sphereFloor + 1) α.data.top) := by
  classical
  obtain ⟨C, hC, hCi, hCs, -, hs⟩ := h.exists_clopen
  have hB := α.isBuilding
  have hδ := (δ.δ 0).pos
  have hit := α.sphereFloor_le
  set i₀ := α.sphereFloor with hi₀
  have hCs' : ∀ x y, α.data.IsIface x y → (x ∈ Cᶜ ↔ y ∈ Cᶜ) := fun x y hxy => not_congr (hCs x y hxy)
  have hoff : ∀ T : Set ℕ, i₀ ∉ T → Cᶜ ∩ {x | α.data.floor x ∈ T} = {x | α.data.floor x ∈ T} := fun T hT => inter_eq_right.2 fun x hx hx' => hT ((hCi hx').1 ▸ hx)
  -- the block
  obtain ⟨s, hs1, hs2⟩ := α.slab_sphereFloor
  have hf : α.data.slab (Cᶜ ∩ {x | i₀ ≤ α.data.floor x ∧ α.data.floor x ≤ i₀}) i₀ i₀ = α.block.bInv + Invariants.cyl s := by
    rw [show {x | i₀ ≤ α.data.floor x ∧ α.data.floor x ≤ i₀} = {x | α.data.floor x = i₀} from Set.ext fun x => by simp only [mem_ofPred_eq]; omega]
    refine bInv_unique ?_
    have h3 : Cᶜ ∩ {x | α.data.floor x = i₀} ∪ C = {x | α.data.floor x = i₀} := by
      ext x
      by_cases hx : x ∈ C
      · simp only [mem_union, hx, or_true, true_iff]; exact (hCi hx).1
      · simp [hx]
    rw [← hs i₀ i₀, ← hB.slab_union le_rfl hδ (hC.compl.inter (hB.isClopen_floor (· = i₀))) hC (disjoint_left.2 fun x hx hx' => hx.1 hx'), h3, hs i₀ i₀, hs2, h.isMarked_block.inv_eq]
    exact add_right_comm _ _ _
  have hfR : Realized δ (α.block.bInv + Invariants.cyl s) := by
    obtain ⟨j, hj⟩ := exists_isRealized_iff.2 hv
    exact ⟨_, hj.add (isRealized_cyl hs1)⟩
  -- the other floors
  have hfl : ∀ i, i ≠ i₀ → Realized δ (α.data.slab (Cᶜ ∩ {x | α.data.floor x = i}) i i) := fun i hi => by
    obtain ⟨s', a1, a2⟩ := slab_floor (α := α) le_rfl hδ i
    rw [show Cᶜ ∩ {x | α.data.floor x = i} = {x | α.data.floor x = i} from hoff {i} fun h => hi h.symm, a2]
    choose! c hc using fun p (hp' : p ∈ α.otherPieces) => exists_isRealized_iff.2 (Or.inr (hp p hp'))
    exact ⟨_, (isRealized_sum _ _ c fun p hp' => hc p (mem_otherPieces.2 ((Finset.mem_filter.1 hp').2.trans_ne hi))).add (isRealized_cyl a1)⟩
  have hsl : ∀ l m, l ≤ m → m ≤ α.data.top → (∀ i, l ≤ i → i ≤ m → i ≠ i₀) → Realized δ (α.data.slab (Cᶜ ∩ {x | l ≤ α.data.floor x ∧ α.data.floor x ≤ m}) l m) := fun l m hl hm hi => by
    choose! c hc using fun i (h1 : l ≤ i ∧ i ≤ m) => hfl i (hi i h1.1 h1.2)
    exact ⟨_, hB.floorInduction le_rfl hδ hC.compl hCs' (IsRealized δ) (fun t t' i j a b b' => b.comp b' a) c hl hm fun i h1 h2 => hc i ⟨h1, h2⟩⟩
  have h0 : α.bInv = α.data.slab (Cᶜ ∩ {x | 0 ≤ α.data.floor x ∧ α.data.floor x ≤ α.data.top}) 0 α.data.top := by
    rw [show Cᶜ ∩ {x | 0 ≤ α.data.floor x ∧ α.data.floor x ≤ α.data.top} = Cᶜ from inter_eq_left.2 fun x _ => ⟨Nat.zero_le _, hB.floor_le x⟩]
    refine (eq_bInv ?_).symm
    rw [← hs 0 α.data.top, ← hB.slab_union le_rfl hδ hC.compl hC disjoint_compl_left, compl_union_self, BuildingData.slab_univ]
  -- above
  obtain ⟨y, y1, y2, y3, y4⟩ : ∃ y, Realized δ y ∧ (α.block.bInv + Invariants.cyl s).2.2 = y.2.1 ∧ α.data.slab (Cᶜ ∩ {x | i₀ ≤ α.data.floor x ∧ α.data.floor x ≤ α.data.top}) i₀ α.data.top = (α.block.bInv + Invariants.cyl s).comp y ∧
      (i₀ < α.data.top → y = α.data.slab {z | i₀ + 1 ≤ α.data.floor z ∧ α.data.floor z ≤ α.data.top} (i₀ + 1) α.data.top) := by
    rcases hit.eq_or_lt with a | a
    · exact ⟨_, ⟨0, isRealized_cyl hfR.choose_spec.none_notMem_pos⟩, rfl, by rw [Invariants.comp_cyl, ← hf, ← a], fun b => absurd a b.ne⟩
    · obtain ⟨b1, b2⟩ := hB.slab_split hδ hC.compl hCs' le_rfl a le_rfl
      rw [hf] at b1 b2
      exact ⟨_, hsl _ _ a le_rfl fun i h1 _ => by omega, b2, b1, fun _ => congrArg (fun A => α.data.slab A (i₀ + 1) α.data.top) (hoff {i | i₀ + 1 ≤ i ∧ i ≤ α.data.top} fun h => by have := h.1; omega)⟩
  rcases Nat.eq_zero_or_pos i₀ with a | a
  · refine ⟨Invariants.cyl (α.block.bInv + Invariants.cyl s).2.1, y, s, ⟨0, isRealized_cyl hfR.choose_spec.none_notMem_neg⟩, y1, hfR, rfl, y2, ?_, fun m hm => by omega, y4⟩
    rw [a] at y3
    rw [h0, y3]
    exact (Invariants.cyl_comp ((α.block.bInv + Invariants.cyl s).comp y)).symm
  · obtain ⟨m, hm⟩ : ∃ m, i₀ = m + 1 := ⟨i₀ - 1, by omega⟩
    obtain ⟨b1, b2⟩ := hB.slab_split hδ hC.compl hCs' (Nat.zero_le m) (show m < α.data.top by omega) le_rfl
    rw [← hm, y3] at b1 b2
    exact ⟨_, y, s, hsl 0 m (Nat.zero_le _) (by omega) fun i _ h2 => by omega, y1, hfR, b2, y2, h0.trans b1, fun m' hm' => by
      obtain rfl : m' = m := by omega
      exact congrArg (fun A => α.data.slab A 0 m') (hoff {i | 0 ≤ i ∧ i ≤ m'} fun h => by have := h.2; omega), y4⟩

end Building

namespace Building

variable {α : Building H 3 (δ.δ 0).δ}

/-- **The number of the connected parts of a floor**, without trivial cylinders: a part without punctures is a connected part of the building. -/
theorem card_genera_floorBlock_le {i : ℕ} (hi : i ≤ α.data.top) :
    Multiset.card (α.floorBlock hi).cls.1.1 ≤ Multiset.card α.cls.1.1 + (Multiset.card (α.floorBlock hi).inv.2.1 + Multiset.card (α.floorBlock hi).inv.2.2) := by
  classical
  have hA := agree_part (α.isPart_floorPart hi)
  have ht : (α.floorBlock hi).data.top = 0 := top_floorBlock hi
  set β := α.floorBlock hi with hβ
  set ι : β.dom.S → α.dom.S := partIncl (α.isPart_floorPart hi)
  have hC := β.isBuilding
  have hcard : ∀ γ : Building H 3 (δ.δ 0).δ, Multiset.card γ.cls.1.1 = Nat.card γ.dom.PieceIdx := fun γ => by
    change Multiset.card (NodedSurface.genera γ.dom) = _
    rw [NodedSurface.genera, Multiset.card_map]; exact (@Nat.card_eq_fintype_card _ (Fintype.ofFinite _)).symm
  have hq : ∀ y, y ∈ β.data.punct → y ∈ β.data.neg ∪ β.data.pos := fun y hy => by
    have hf : ∀ z, β.data.floor z = 0 := fun z => Nat.le_zero.1 ((hC.floor_le z).trans ht.le)
    rcases hy with (h | ⟨z, h⟩) | (h | ⟨z, h⟩)
    exacts [Or.inr h, by have := h.2; rw [hf, hf] at this; omega, Or.inl h, by have := h.2; rw [hf, hf] at this; omega]
  choose g hg using β.exists_pieceOf
  let T : Set β.dom.PieceIdx := β.dom.pieceOf '' (β.data.neg ∪ β.data.pos)
  have h1 : T.ncard ≤ Multiset.card β.inv.2.1 + Multiset.card β.inv.2.2 := by
    rw [show Multiset.card β.inv.2.1 = _ from card_labels hC.finite_neg _, show Multiset.card β.inv.2.2 = _ from card_labels hC.finite_pos _]
    exact (ncard_image_le (hC.finite_neg.union hC.finite_pos)).trans (ncard_union_le _ _)
  have h2 : Tᶜ.ncard ≤ Nat.card α.dom.PieceIdx := by
    rw [← ncard_univ]
    refine ncard_le_ncard_of_injOn (fun c => α.dom.pieceOf (ι (g c))) (fun _ _ => mem_univ _) (fun c hc c' _ h => ?_)
    have hU : IsClopen (ι '' β.connSet c) := ⟨((β.isClopen_connSet c).1.isCompact.image hA.emb.continuous).isClosed, hA.emb.emb.isOpenMap _ (β.isClopen_connSet c).2⟩
    have h3 : ι (g c') ∈ ι '' β.connSet c := by
      refine NodedSurface.mem_of_pieceOf_eq hU ?_ h ⟨g c, hg c, rfl⟩
      rintro _ b hab ⟨y, hy, rfl⟩
      have hno : ι y ∉ α.data.punct := fun h4 => hc ⟨y, hq y ((hA.punct y).1 h4), hy⟩
      rcases α.isBuilding.floor_node _ _ hab with h4 | h4 | h4
      · obtain ⟨y', rfl⟩ := hA.node_mem y b ⟨hab, h4⟩
        exact ⟨y', (β.dom.pieceOf_eq ((hA.nodes y y').1 hab)).symm.trans hy, rfl⟩
      · exact (hno (Or.inl (Or.inr ⟨_, h4⟩))).elim
      · exact (hno (Or.inr (Or.inr ⟨_, h4⟩))).elim
    obtain ⟨y, hy, h4⟩ := h3
    rw [hA.emb.injective h4] at hy
    exact (hy.symm.trans (hg c') : c = c')
  have h3 := ncard_add_ncard_compl T
  rw [hcard, hcard]; omega

/-- For given `b` and a given invariant without the sphere there are finitely many classes of blocks. -/
theorem finite_blockClasses (b : BClass H) (v : Invariants H) : {c : BClass H | ∃ β : Building H 3 (δ.δ 0).δ, β.IsMarked ∧ β.cls = b ∧ β.block.bInv = v ∧ β.block.cls = c}.Finite := by
  refine ((finite_genera (Multiset.card b.1.1 + (Multiset.card v.2.1 + Multiset.card v.2.2)) (v.1.2.1 + 2 + Multiset.card v.2.1 + Multiset.card v.2.2)).image fun s => (((s, v.1.2.2 + 3, v.2.1, v.2.2), v.1.1 + 0) : BClass H)).subset ?_
  rintro _ ⟨β, h1, rfl, rfl, rfl⟩
  have h2 := h1.isMarked_block.inv_eq
  have h3 := β.block.euler_eq
  have h4 := card_genera_floorBlock_le β.sphereFloor_le
  have hN : β.block.inv.2.1 = β.block.bInv.2.1 := rfl
  have hP : β.block.inv.2.2 = β.block.bInv.2.2 := rfl
  have hE : β.block.inv.1.2.1 = β.block.bInv.1.2.1 + 2 := congrArg (fun t => t.1.2.1) h2
  refine ⟨β.block.cls.1.1, ⟨fun g hg => ?_, (Multiset.card_le_card (Multiset.filter_le _ _)).trans h4, ?_⟩, Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) (congrArg (fun t => t.1.1) h2).symm⟩
  · obtain ⟨c, rfl⟩ := mem_genera.1 hg
    exact arithGenus_nonneg _
  · rw [hE] at h3
    change _ = (β.block.cls.1.1.map _).sum - (Multiset.card β.block.inv.2.1 : ℤ) - Multiset.card β.block.inv.2.2 at h3
    rw [hN, hP] at h3
    linarith
  · exact (congrArg (fun t => t.1.2.2) h2).symm.trans (congrArg ncard (inter_univ _))

/-- The classes of the pieces of a part, among the pieces of the building. -/
theorem map_cls_filter {L : Building H 3 (δ.δ 0).δ} {ψ : L.floorPieces → α.floorPieces} (hψ : Injective ψ) (P : α.floorPieces → Prop) [DecidablePred P] (h1 : ∀ p, P p ↔ p ∈ range ψ) (h2 : ∀ c, bldClass (α.piece (ψ c)) = bldClass (L.piece c)) :
    (Finset.univ.filter P).val.map (fun p => (α.piece p).cls) = pieceClasses L := by
  have h3 : Finset.univ.filter P = Finset.univ.map ⟨ψ, hψ⟩ := Finset.ext fun p => by simp [h1]
  rw [h3, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun c _ => (cls_eq_of_iso (buildingClass_eq.1 (h2 c)).some).symm

/-- **The classes of the pieces up to the floor `m` and above it** are those of the pieces of two buildings, the lower and the upper part. -/
theorem exists_pieceClasses_cut {m : ℕ} (hm : m < α.data.top) :
    (∃ L : Building H 3 (δ.δ 0).δ, L.inv = α.data.slab {z | 0 ≤ α.data.floor z ∧ α.data.floor z ≤ m} 0 m ∧ (Finset.univ.filter fun p : α.floorPieces => pieceFloor p < m + 1).val.map (fun p => (α.piece p).cls) = pieceClasses L) ∧
      ∃ U : Building H 3 (δ.δ 0).δ, U.inv = α.data.slab {z | m + 1 ≤ α.data.floor z ∧ α.data.floor z ≤ α.data.top} (m + 1) α.data.top ∧ (Finset.univ.filter fun p : α.floorPieces => m < pieceFloor p).val.map (fun p => (α.piece p).cls) = pieceClasses U := by
  let α' : WithIface H 3 (δ.δ 0).δ m := ⟨α, hm⟩
  have h1 := agree_inL le_rfl (δ.δ 0).pos α'
  have h2 := agree_inU le_rfl (δ.δ 0).pos α'
  obtain ⟨φ, f1, f2, f3⟩ := exists_piecesEquiv_of_agree (α := α) h1 h2 (fun y y' h => by
    have a1 := floor_inL le_rfl (δ.δ 0).pos α' y; have a2 := floor_inU le_rfl (δ.δ 0).pos α' y'
    rw [h] at a1; omega) fun x => (Nat.lt_or_ge m (α.data.floor x)).symm.imp (fun h => exists_inL le_rfl (δ.δ 0).pos α' h) fun h => exists_inU le_rfl (δ.δ 0).pos α' h
  have hl : ∀ c, pieceFloor (φ (.inl c)) ≤ m := fun c => (f2 c).2.trans_le ((lower le_rfl (δ.δ 0).pos α').isBuilding.floor_le _)
  have hu : ∀ c, m < pieceFloor (φ (.inr c)) := fun c => by rw [(f3 c).2]; omega
  refine ⟨⟨_, (inv_lower le_rfl (δ.δ 0).pos α').trans ?_, map_cls_filter (ψ := φ ∘ Sum.inl) (f1.1.comp Sum.inl_injective) _ (fun p => ?_) fun c => (f2 c).1⟩,
    ⟨_, (BuildingData.inv_restrict ((upperPart m).obj α').isPart le_rfl (δ.δ 0).pos).trans ?_, map_cls_filter (ψ := φ ∘ Sum.inr) (f1.1.comp Sum.inr_injective) _ (fun p => ?_) fun c => (f3 c).1⟩⟩
  · exact congrArg (fun A => α.data.slab A 0 m) (Set.ext fun x => (and_iff_right (Nat.zero_le _)).symm)
  · obtain ⟨c | c, rfl⟩ := f1.2 p
    exacts [iff_of_true (Nat.lt_succ_of_le (hl c)) ⟨c, rfl⟩, iff_of_false (Nat.not_lt.2 (hu c)) fun ⟨_, h⟩ => Sum.inl_ne_inr (f1.1 h)]
  · exact congrArg (fun A => α.data.slab A (m + 1) α.data.top) (Set.ext fun x => (and_iff_left (α.isBuilding.floor_le x)).symm)
  · obtain ⟨c | c, rfl⟩ := f1.2 p
    exacts [iff_of_false (Nat.not_lt.2 (hl c)) fun ⟨_, h⟩ => Sum.inr_ne_inl (f1.1 h), iff_of_true (hu c) ⟨c, rfl⟩]

end Building

open Building in
/-- **Finitely many patterns**: for a class `b` only finitely many triples occur which consist of the class of the block and of the classes of the pieces below and above the floor of the marked sphere, with multiplicities, for the marked buildings of the class `b`, holomorphic or not, all of whose parts have realized invariants. -/
theorem finite_markedPatterns (hc : ModuliCompact δ) (b : BClass H) :
    {t : BClass H × Multiset (BClass H) × Multiset (BClass H) | ∃ β : Building H 3 (δ.δ 0).δ, β.IsMarked ∧ β.cls = b ∧ ((∃ s, none ∉ s ∧ β.block.bInv = Invariants.cyl s) ∨ maxHeight δ β.block.bInv ≠ 0) ∧ (∀ p ∈ β.otherPieces, maxHeight δ (β.piece p).inv ≠ 0) ∧
      (β.block.cls, (Finset.univ.filter fun p : β.floorPieces => pieceFloor p < β.sphereFloor).val.map (fun p => (β.piece p).cls), (Finset.univ.filter fun p : β.floorPieces => β.sphereFloor < pieceFloor p).val.map (fun p => (β.piece p).cls)) = t}.Finite := by
  classical
  let t : Invariants H := ((b.inv.1.1, b.inv.1.2.1 - 2, b.inv.1.2.2 - 3), b.inv.2)
  have hS := hc.finite_split t
  have hsub : ∀ a c : ℝ × ℤ × ℕ, a + c - a = c := fun a c => Prod.ext (add_sub_cancel_left a.1 c.1) (Prod.ext (add_sub_cancel_left a.2.1 c.2.1) (Nat.add_sub_cancel_left (n := a.2.2) (m := c.2.2)))
  refine (hS.biUnion fun x _ => hS.biUnion fun z _ => (((finite_singleton (z.1 - x.1)).prod ((finite_Iic x.2.2).prod (finite_Iic z.2.2))).biUnion fun v _ => finite_blockClasses (δ := δ) b v).prod
    (((hc.finite_piece_classes x).insert 0).prod ((hc.finite_piece_classes (t.1 - z.1, z.2.2, t.2.2)).insert 0))).subset ?_
  rintro _ ⟨β, h1, h2, h3, h4, rfl⟩
  obtain ⟨x, y, s, ⟨i, hx⟩, ⟨j, hy⟩, ⟨k, hf⟩, m1, m2, e, lo, up⟩ := h1.exists_split_block h3 h4
  have ht : β.bInv = t := by rw [bInv, ← inv_cls, h2]
  rw [ht] at e
  have e' : t = (x.comp (β.block.bInv + Invariants.cyl s)).comp y := by rw [Invariants.comp_assoc]; exact e
  have hY : (t.1 - (x.comp (β.block.bInv + Invariants.cyl s)).1, (x.comp (β.block.bInv + Invariants.cyl s)).2.2, t.2.2) = y := by
    refine Prod.ext ?_ (Prod.ext m2 (congrArg (fun t => t.2.2) e'))
    rw [congrArg Prod.fst e']; exact hsub _ _
  -- the pieces of the parts are realized
  have hr : ∀ (L : Building H 3 (δ.δ 0).δ) (P : β.floorPieces → Prop) [DecidablePred P], (∀ p, P p → p ∈ β.otherPieces) → (Finset.univ.filter P).val.map (fun p => (β.piece p).cls) = pieceClasses L → ∀ c, maxHeight δ (L.piece c).inv ≠ 0 := fun L P _ hP hL c => by
    have h5 : (L.piece c).cls ∈ pieceClasses L := Multiset.mem_map_of_mem (fun c => (L.piece c).cls) (Finset.mem_univ c)
    obtain ⟨p, hp, hpc⟩ := Multiset.mem_map.1 (hL ▸ h5)
    rw [← height_cls, ← hpc, height_cls]; exact h4 p (hP p (Finset.mem_filter.1 hp).2)
  refine mem_biUnion (show x ∈ _ from ⟨_, i, _, hx, hf.comp hy m2, m1, e⟩) (mem_biUnion (show x.comp (β.block.bInv + Invariants.cyl s) ∈ _ from ⟨y, _, j, hx.comp hf m1, hy, m2, e'⟩) ⟨?_, ?_, ?_⟩)
  · refine mem_biUnion (x := β.block.bInv) ⟨?_, ?_, ?_⟩ ⟨β, h1, h2, rfl, rfl⟩
    · exact ((hsub x.1 _).trans (add_zero _)).symm
    · exact (Multiset.le_add_right _ _).trans m1.ge
    · exact Multiset.le_add_right _ _
  · rcases h0 : β.sphereFloor with _ | m
    · exact Or.inl (by simp)
    · obtain ⟨L, l1, l2⟩ := (exists_pieceClasses_cut (α := β) (m := m) (by have := β.sphereFloor_le; omega)).1
      exact Or.inr ⟨L, l1.trans (lo m h0).symm, hr L _ (fun p hp => mem_otherPieces.2 (by omega)) l2, l2⟩
  · rcases β.sphereFloor_le.eq_or_lt with h0 | h0
    · have h5 : (Finset.univ.filter fun p : β.floorPieces => β.sphereFloor < pieceFloor p) = ∅ := Finset.filter_false_of_mem fun p _ => (h0.symm ▸ β.isBuilding.floor_le _ : pieceFloor p ≤ β.sphereFloor).not_gt
      exact Or.inl (show Multiset.map _ (Finset.filter _ _).val = 0 by rw [h5]; rfl)
    · obtain ⟨U, l1, l2⟩ := (exists_pieceClasses_cut (α := β) h0).2
      exact Or.inr ⟨U, (l1.trans (up h0).symm).trans hY.symm, hr U _ (fun p hp => mem_otherPieces.2 (by omega)) l2, l2⟩

end SFT
