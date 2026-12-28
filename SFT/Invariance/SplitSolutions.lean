import SFT.Invariance.BlockExp
import SFT.Invariance.BlockIndex
import SFT.Invariance.ConstSphereIndex
import SFT.Invariance.MarkedOfData
import SFT.Invariance.PartSolutions

/-!
# Solutions on a building which is split into two parts

Source: Eliashberg, Givental and Hofer, *Introduction to symplectic field theory*, §2 (the potential is the exponential of the connected potential); here at the level of the solutions of the perturbed problem.

Let `β` be a marked building with one floor, and let `β = V₁ ∪ V₂` be a covering by two parts whose intersection is the marked sphere `c` (`Building.IsSplit`).

* `Building.IsSplit.hasInd_add`: the indices satisfy `ind V₁ + ind V₂ = ind β + ind c`;
* `Building.IsSplit.isSolutionFor_iff`: `β` is a solution if and only if both parts are;
* `Building.IsSplit.isRigidBlock_iff`: `β` is a rigid block over `q₀` if and only if both parts are, if there are no solutions of lower index.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.SBLocalization Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation StrongPolyfoldBundle Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {α β : Building H 3 (δ.δ 0).δ}

/-! ## 1. Parts which contain the marked sphere -/

namespace Building

/-- In a building with one floor a part contains with a point all points joined to it by a node. -/
theorem node_of_isPart (ht : β.data.top = 0) {W : Set β.dom.S} (hp : β.data.IsPart W 0 0) (x y : β.dom.S) (hxy : s(x, y) ∈ β.dom.nodes) (hx : x ∈ W) : y ∈ W := by
  have h0 : ∀ z, β.data.floor z = 0 := fun z => Nat.le_zero.1 ((β.isBuilding.floor_le z).trans ht.le)
  exact hp.node x y ⟨hxy, by rw [h0, h0]⟩ hx

theorem isMarked_part (h : β.IsMarked) (ht : β.data.top = 0) {W : Set β.dom.S} (hp : β.data.IsPart W 0 0) (hW : β.data.sphereMark ⊆ W) : (Building.part hp).IsMarked :=
  h.part hp hW fun x _ => h.not_isTrivialCyl le_rfl (δ.δ 0).pos ht x

theorem IsSplit.mark_left {h : β.IsMarked} {W₁ W₂ : Set β.dom.S} (hW : β.IsSplit h W₁ W₂) : β.data.sphereMark ⊆ W₁ := (mark_subset_sphereIdx h).trans (hW.inter.superset.trans inter_subset_left)

theorem IsSplit.mark_right {h : β.IsMarked} {W₁ W₂ : Set β.dom.S} (hW : β.IsSplit h W₁ W₂) : β.data.sphereMark ⊆ W₂ := (mark_subset_sphereIdx h).trans (hW.inter.superset.trans inter_subset_right)

/-- The marked sphere is a part. -/
theorem IsSplit.isPart_inter {h : β.IsMarked} (ht : β.data.top = 0) {W₁ W₂ : Set β.dom.S} (hW : β.IsSplit h W₁ W₂) : β.data.IsPart (W₁ ∩ W₂) 0 0 := by
  rw [hW.inter]; exact isPart_connSet h ht _

end Building

/-! ## 2. The index -/

/-- **The index of a part** is the sum of the indices of the pieces in it. -/
theorem hasInd_part (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (h : β.IsMarked) (ht : β.data.top = 0) {W : Set β.dom.S} (hp : β.data.IsPart W 0 0) (hW : β.data.sphereMark ⊆ W) {ip : β.floorPieces → ℤ} (hip : ∀ p, HasInd R (β.piece p) (ip p)) {j : ℤ}
    (hj : HasInd R (Building.part hp) j) : open Classical in j = ∑ p : β.floorPieces with (Building.pieceBase p : β.dom.S) ∈ W, ip p := by
  classical
  have hF := (isTameFredholm_rep hn hR).1
  set w := Building.part hp
  have hm : w.IsMarked := isMarked_part h ht hp hW
  have hA := agree_part hp
  have ht' : w.data.top = 0 := Nat.sub_self _
  have hc := hm.not_isTrivialCyl le_rfl (δ.δ 0).pos ht'
  have hrW : range (Building.partIncl hp) = W := β.dom.range_incl hp.clopen
  have h1 : ∀ q : w.floorPieces, ∃ p : β.floorPieces, pieceSet p = range (fun y => Building.partIncl hp (w.pieceIncl q y)) ∧ Nonempty (Iso (β.piece p) (w.piece q)) := fun q => by
    have h2 : pieceFloor q = 0 := Nat.le_zero.1 ((w.isBuilding.floor_le (Building.pieceBase q)).trans ht'.le)
    have h3 := hA.comp (w.agree_piece q)
    obtain ⟨p, -, h4, h5⟩ := exists_piece_of_agree h3 (top_pieceBuilding _ _ q) (isConn_iff.1 (cls_pieceBuilding_isConn q)) le_rfl (δ.δ 0).pos
    exact ⟨p, h4, h5⟩
  choose φ h3 h4 using h1
  have hr : ∀ q : w.floorPieces, range (w.pieceIncl q) = pieceSet q := fun q => w.dom.range_incl _
  have hinj : Injective φ := fun q q' hqq => by
    have h5 := pieceBase_mem_pieceSet q
    obtain ⟨y, hy⟩ := (hr q).symm.subset h5
    have h6 : Building.partIncl hp (Building.pieceBase q) ∈ pieceSet (φ q') := by
      rw [← hqq, h3]; exact ⟨y, congrArg _ hy⟩
    rw [h3] at h6
    obtain ⟨y', hy'⟩ := h6
    refine eq_of_mem_pieceSet h5 ?_
    rw [← hA.emb.injective hy', ← hr]; exact ⟨y', rfl⟩
  have h2 : j = ∑ q, ip (φ q) := hasInd_pieces hn hR hF (fun x hx => (hc x hx).elim) hj fun q => (hip (φ q)).congr (h4 q)
  rw [h2, ← Finset.sum_image (s := Finset.univ) (g := φ) (f := ip) fun a _ b _ h => hinj h]
  refine Finset.sum_congr (Finset.ext fun p => ?_) fun _ _ => rfl
  rw [Finset.mem_image, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  constructor
  · rintro ⟨q, -, rfl⟩
    obtain ⟨y, hy⟩ := (h3 q).subset (pieceBase_mem_pieceSet (φ q))
    exact hy ▸ hrW.subset ⟨_, rfl⟩
  · intro hx
    obtain ⟨y, hy⟩ := hrW.superset hx
    obtain ⟨q, hq⟩ := exists_pieceSet (hc y)
    refine ⟨q, Finset.mem_univ _, eq_of_mem_pieceSet (x := Building.pieceBase p) ?_ (pieceBase_mem_pieceSet p)⟩
    obtain ⟨z, hz⟩ := (hr q).superset hq
    rw [h3]; exact ⟨z, (congrArg _ hz).trans hy⟩

/-- **The index of a building in two parts with a common sphere**: `ind D(b₁ ⊔ c) + ind D(b₂ ⊔ c) = ind D(b₁ ⊔ b₂ ⊔ c) + ind D(c)`. -/
theorem Building.IsSplit.hasInd_add (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) {h : β.IsMarked} (ht : β.data.top = 0) {W₁ W₂ : Set β.dom.S} (hW : β.IsSplit h W₁ W₂) {i i₁ i₂ k : ℤ}
    (hi : HasInd R β i) (h₁ : HasInd R (Building.part hW.left) i₁) (h₂ : HasInd R (Building.part hW.right) i₂) (hk : HasInd R (Building.part (hW.isPart_inter ht)) k) : i₁ + i₂ = i + k := by
  classical
  have hF := (isTameFredholm_rep hn hR).1
  have hl := hi.isLevel hF
  choose ip hip _ using fun c => exists_hasInd hn hR (α := β.piece c) fun m => Building.isLevel_piece (hl m) c
  have h0 : i = ∑ p, ip p := hasInd_pieces hn hR hF (fun x hx => (h.not_isTrivialCyl le_rfl (δ.δ 0).pos ht x hx).elim) hi hip
  rw [h0, hasInd_part hn hR h ht hW.left hW.mark_left hip h₁, hasInd_part hn hR h ht hW.right hW.mark_right hip h₂,
    hasInd_part hn hR h ht (hW.isPart_inter ht) (subset_inter hW.mark_left hW.mark_right) hip hk, ← Finset.sum_union_inter, ← Finset.filter_or, ← Finset.filter_and]
  congr 1
  · refine Finset.sum_congr (Finset.filter_true_of_mem fun p _ => ?_) fun _ _ => rfl
    exact hW.union.superset (mem_univ (Building.pieceBase p))
  · exact Finset.sum_congr (Finset.ext fun p => by simp only [Finset.mem_filter, mem_inter_iff]) fun _ _ => rfl

/-! ## 3. The solutions -/

variable {𝒟₀ 𝒟₁ : BClass H → ClassData δ} {𝒟 : Position × BClass H → ClassData δ} {t : ℝ}

/-- Being a solution for its key is invariant under isomorphisms. -/
theorem mem_sols_iso (f : Building.Iso α β) : (buildingClass δ α, t) ∈ (𝒟 (.block, α.cls)).sols ↔ (buildingClass δ β, t) ∈ (𝒟 (.block, β.cls)).sols := by
  rw [cls_eq_of_iso f, buildingClass_eq.2 ⟨f⟩]

/-- **The equations for the parts of a part** which contains the marked sphere. -/
theorem isBlockSol_part_iff (h : β.IsMarked) (ht : β.data.top = 0) {W : Set β.dom.S} (hp : β.data.IsPart W 0 0) (hW : β.data.sphereMark ⊆ W) (h' : (Building.part hp).IsMarked) (ht' : (Building.part hp).data.top = 0) :
    IsBlockSol 𝒟 h' ht' t ↔ t ∈ Icc (0 : ℝ) 1 ∧ SphereZero β.cr ∧ ∀ x ∈ W, β.dom.pieceOf x ≠ sphereIdx h → (buildingClass δ (comp h ht (β.dom.pieceOf x)), t) ∈ (𝒟 (.block, (comp h ht (β.dom.pieceOf x)).cls)).sols := by
  have hrW : range (Building.partIncl hp) = W := β.dom.range_incl hp.clopen
  refine and_congr_right fun _ => and_congr (by rw [← resPart_cr, sphereZero_resPart hp hW]) ⟨fun h1 x hx hs => ?_, fun h1 i hi => ?_⟩
  · obtain ⟨z, rfl⟩ := hrW.superset hx
    obtain ⟨⟨f⟩, h2⟩ := nonempty_iso_comp_part h ht hp (node_of_isPart ht hp) hW h' ht' z
    exact (mem_sols_iso f).1 (h1 _ fun h3 => hs (h2.1 h3))
  · obtain ⟨z, rfl⟩ := (Building.part hp).exists_pieceOf i
    obtain ⟨⟨f⟩, h2⟩ := nonempty_iso_comp_part h ht hp (node_of_isPart ht hp) hW h' ht' z
    exact (mem_sols_iso f).2 (h1 _ (hrW.subset ⟨z, rfl⟩) fun h3 => hi (h2.2 h3))

/-- **`b₁ ⊔ b₂ ⊔ c` satisfies the equations of its parts if and only if `b₁ ⊔ c` and `b₂ ⊔ c` do.** -/
theorem Building.IsSplit.isBlockSol_iff {h : β.IsMarked} (ht : β.data.top = 0) {W₁ W₂ : Set β.dom.S} (hW : β.IsSplit h W₁ W₂) (h₁ : (Building.part hW.left).IsMarked) (h₂ : (Building.part hW.right).IsMarked) :
    IsBlockSol 𝒟 h ht t ↔ IsBlockSol 𝒟 h₁ (Nat.sub_self _) t ∧ IsBlockSol 𝒟 h₂ (Nat.sub_self _) t := by
  rw [isBlockSol_part_iff h ht hW.left hW.mark_left h₁ (Nat.sub_self _), isBlockSol_part_iff h ht hW.right hW.mark_right h₂ (Nat.sub_self _)]
  unfold IsBlockSol
  constructor
  · rintro ⟨a, b, c⟩
    exact ⟨⟨a, b, fun x _ hx => c _ hx⟩, a, b, fun x _ hx => c _ hx⟩
  · rintro ⟨⟨a, b, c⟩, -, -, c'⟩
    refine ⟨a, b, fun i hi => ?_⟩
    obtain ⟨x, rfl⟩ := β.exists_pieceOf i
    rcases hW.union.superset (mem_univ x) with hx | hx
    exacts [c x hx hi, c' x hx hi]

/-- A solution has a key which is not empty. -/
theorem MarkedData.not_empty (h : MarkedData R 𝒟₀ 𝒟₁ 𝒟) {b : BClass H} {z : BldSpace δ} (hz : (z, t) ∈ (𝒟 (.block, b)).sols) : ¬ Position.Empty δ .block b :=
  letI := markedDataKeys δ; (h.data.isGood (a := (.block, b)) hz.1).1

/-- **A building with one floor solves the equations if and only if its parts do**, whether its key is empty or not. -/
theorem MarkedData.mem_sols_iff_isBlockSol (h : MarkedData R 𝒟₀ 𝒟₁ 𝒟) (hS : ∀ b, ¬ Position.Empty δ .block b → HasBlockSols 𝒟 b) (hm : β.IsMarked) (ht : β.data.top = 0) :
    (buildingClass δ β, t) ∈ (𝒟 (.block, β.cls)).sols ↔ IsBlockSol 𝒟 hm ht t :=
  ⟨fun h1 => (hS _ (h.not_empty h1) β hm ht t rfl).1 h1, fun h1 => (hS _ (not_isEmpty_of_comp hm ht fun i hi => h.not_empty (h1.2.2 i hi)) β hm ht t rfl).2 h1⟩

/-- A part with the marked sphere has three marked points if and only if all marked points in the part lie on the sphere. -/
theorem ncard_mark_part_iff {W : Set β.dom.S} (hp : β.data.IsPart W 0 0) (h' : (Building.part hp).IsMarked) : (Building.part hp).data.mark.ncard = 3 ↔ ∀ x ∈ W, x ∈ β.data.mark → x ∈ β.data.sphereMark := by
  have hA := agree_part hp
  rw [h'.ncard_eq_iff]
  refine ⟨fun h1 x hx hm => ?_, fun h1 y hy => (hA.sphereMark y).1 (h1 _ ((β.dom.range_incl hp.clopen).subset ⟨y, rfl⟩) ((hA.mark y).2 hy))⟩
  obtain ⟨y, rfl⟩ := (β.dom.range_incl hp.clopen).superset hx
  exact (hA.sphereMark y).2 (h1 ((hA.mark y).1 hm))

/-- **`b₁ ⊔ b₂ ⊔ c` is a solution if and only if `b₁ ⊔ c` and `b₂ ⊔ c` are.** -/
theorem Building.IsSplit.isSolutionFor_iff (hD : MarkedData R 𝒟₀ 𝒟₁ 𝒟) (hS : ∀ b, ¬ Position.Empty δ .block b → HasBlockSols 𝒟 b) {h : β.IsMarked} (ht : β.data.top = 0) {W₁ W₂ : Set β.dom.S} (hW : β.IsSplit h W₁ W₂) :
    IsSolutionFor (unionU (blockData 𝒟)) (unionΛ (blockData 𝒟)) β ↔ IsSolutionFor (unionU (blockData 𝒟)) (unionΛ (blockData 𝒟)) (Building.part hW.left) ∧ IsSolutionFor (unionU (blockData 𝒟)) (unionΛ (blockData 𝒟)) (Building.part hW.right) := by
  have h₁ := isMarked_part h ht hW.left hW.mark_left
  have h₂ := isMarked_part h ht hW.right hW.mark_right
  rw [hD.isSolutionFor_iff, hD.isSolutionFor_iff, hD.isSolutionFor_iff, h.ncard_eq_iff, ncard_mark_part_iff hW.left h₁, ncard_mark_part_iff hW.right h₂]
  rw [hD.mem_sols_iff_isBlockSol hS h ht, hD.mem_sols_iff_isBlockSol hS h₁ (Nat.sub_self _), hD.mem_sols_iff_isBlockSol hS h₂ (Nat.sub_self _)]
  rw [hW.isBlockSol_iff ht h₁ h₂]
  refine ⟨fun ⟨a, b, c⟩ => ⟨⟨fun x _ hx => a hx, b⟩, fun x _ hx => a hx, c⟩, fun ⟨⟨a, b⟩, a', c⟩ => ⟨fun x hx => ?_, b, c⟩⟩
  exact (hW.union.superset (mem_univ x)).elim (fun h1 => a x h1 hx) fun h1 => a' x h1 hx

/-- The marked sphere of a solution is a solution. -/
theorem Building.IsSplit.isSolutionFor_inter (hD : MarkedData R 𝒟₀ 𝒟₁ 𝒟) (hS : ∀ b, ¬ Position.Empty δ .block b → HasBlockSols 𝒟 b) {h : β.IsMarked} (ht : β.data.top = 0) {W₁ W₂ : Set β.dom.S} (hW : β.IsSplit h W₁ W₂)
    (hβ : IsSolutionFor (unionU (blockData 𝒟)) (unionΛ (blockData 𝒟)) β) : IsSolutionFor (unionU (blockData 𝒟)) (unionΛ (blockData 𝒟)) (Building.part (hW.isPart_inter ht)) := by
  have h₀ := subset_inter hW.mark_left hW.mark_right
  have h₁ := isMarked_part h ht (hW.isPart_inter ht) h₀
  rw [hD.isSolutionFor_iff] at hβ ⊢
  have h2 := (hD.mem_sols_iff_isBlockSol hS h ht).1 hβ.2
  refine ⟨h.ncard_mark_agree hβ.1 (agree_part (hW.isPart_inter ht)) h₁, ?_⟩
  refine (hD.mem_sols_iff_isBlockSol hS h₁ (Nat.sub_self _)).2 ((isBlockSol_part_iff h ht (hW.isPart_inter ht) h₀ h₁ _).2 ⟨h2.1, h2.2.1, fun x hx hs => ?_⟩)
  exact absurd (hW.inter.subset hx) hs

/-! ## 4. The rigid blocks -/

/-- There are three points on the sphere. -/
theorem exists_ncard_three : ∃ P : Set S2, P.ncard = 3 := by
  have : Infinite S2 := Infinite.of_injective zetaS.symm fun z w h => by
    simpa only [zetaS_symm_apply] using congrArg zetaS h
  obtain ⟨P, hP⟩ := Infinite.exists_subset_card_eq S2 3
  exact ⟨P, by rw [ncard_coe_finset, hP]⟩

theorem hasMarkValue_part {W : Set β.dom.S} (hp : β.data.IsPart W 0 0) {q : Q} (hq : β.HasMarkValue q) : (Building.part hp).HasMarkValue q := fun x hx => by
  have hA := agree_part hp
  exact (hA.u x).trans (hq _ ((hA.sphereMark x).2 hx))

theorem hasMarkValue_of_part {W : Set β.dom.S} (hp : β.data.IsPart W 0 0) (hW : β.data.sphereMark ⊆ W) {q : Q} (hq : (Building.part hp).HasMarkValue q) : β.HasMarkValue q := fun x hx => by
  have hA := agree_part hp
  obtain ⟨y, rfl⟩ := (β.dom.range_incl hp.clopen).superset (hW hx)
  exact (hA.u y).symm.trans (hq y ((hA.sphereMark y).1 hx))

section Rigid

variable (hD : MarkedData R 𝒟₀ 𝒟₁ 𝒟) (h₀ : PerturbationData R 𝒟₀) (h₁ : PerturbationData R 𝒟₁) (hc : ModuliCompact δ) (hS : ∀ b, ¬ Position.Empty δ .block b → HasBlockSols 𝒟 b) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
  {q₀ : Q} {h : β.IsMarked} (ht : β.data.top = 0) {W₁ W₂ : Set β.dom.S} (hW : β.IsSplit h W₁ W₂)

include hD h₀ h₁ hc hS hn hR ht in
/-- The marked sphere of a solution over `q₀` is a rigid block. -/
theorem Building.IsSplit.isRigidBlock_inter (hβ : IsSolutionFor (unionU (blockData 𝒟)) (unionΛ (blockData 𝒟)) β) (hq : β.HasMarkValue q₀) : IsRigidBlock R (unionU (blockData 𝒟)) (unionΛ (blockData 𝒟)) q₀ (Building.part (hW.isPart_inter ht)) := by
  have hM := hD.markedPerturbation h₀ h₁ hc (isTameFredholm_dbarJ hn δ R hR).1
  have h1 := hW.isSolutionFor_inter hD hS ht hβ
  have h2 := hasMarkValue_part (hW.isPart_inter ht) hq
  have h3 : (Building.part (hW.isPart_inter ht)).inv = sphereInv := by
    refine (BuildingData.inv_restrict (hW.isPart_inter ht) le_rfl (δ.δ 0).pos).trans ?_
    rw [hW.inter]; exact slab_sphereIdx h ht
  obtain ⟨P, hP⟩ := exists_ncard_three
  obtain ⟨f⟩ := hM.exists_iso_of_inv h1 h3 h2 hP
  exact (hM.isRigidBlock_constSphere hn hR q₀ hP).iso f

include hD h₀ h₁ hc hS hn hR ht in
/-- **`b₁ ⊔ b₂ ⊔ c` is a rigid block over `q₀` if and only if `b₁ ⊔ c` and `b₂ ⊔ c` are**, if there are no solutions over `q₀` of low index: `ind D(b₁ ⊔ c) + ind D(b₂ ⊔ c) = ind D(b₁ ⊔ b₂ ⊔ c) + 2 n`, and both numbers on the left are at least `2 n`. -/
theorem Building.IsSplit.isRigidBlock_iff (hq : NoLowIndex R (unionU (blockData 𝒟)) (unionΛ (blockData 𝒟)) q₀) : IsRigidBlock R (unionU (blockData 𝒟)) (unionΛ (blockData 𝒟)) q₀ β ↔
    IsRigidBlock R (unionU (blockData 𝒟)) (unionΛ (blockData 𝒟)) q₀ (Building.part hW.left) ∧ IsRigidBlock R (unionU (blockData 𝒟)) (unionΛ (blockData 𝒟)) q₀ (Building.part hW.right) := by
  have hF := (isTameFredholm_rep hn hR).1
  have hM := hD.markedPerturbation h₀ h₁ hc (isTameFredholm_dbarJ hn δ R hR).1
  have key : IsSolutionFor (unionU (blockData 𝒟)) (unionΛ (blockData 𝒟)) β → β.HasMarkValue q₀ → ∃ i i₁ i₂ : ℤ, HasInd R β i ∧ HasInd R (Building.part hW.left) i₁ ∧ HasInd R (Building.part hW.right) i₂ ∧ i₁ + i₂ = i + 2 * n := fun hβ hv => by
    obtain ⟨g₁, g₂⟩ := (hW.isSolutionFor_iff hD hS ht).1 hβ
    obtain ⟨i, hi, -⟩ := hM.existsUnique_ind hR hF hβ
    obtain ⟨i₁, hi₁, -⟩ := hM.existsUnique_ind hR hF g₁
    obtain ⟨i₂, hi₂, -⟩ := hM.existsUnique_ind hR hF g₂
    exact ⟨i, i₁, i₂, hi, hi₁, hi₂, hW.hasInd_add hn hR ht hi hi₁ hi₂ (hW.isRigidBlock_inter hD h₀ h₁ hc hS hn hR ht hβ hv).2.1⟩
  constructor
  · rintro ⟨hβ, hi, hv⟩
    obtain ⟨i, i₁, i₂, a, a₁, a₂, e⟩ := key hβ hv
    obtain ⟨g₁, g₂⟩ := (hW.isSolutionFor_iff hD hS ht).1 hβ
    have v₁ := hasMarkValue_part hW.left hv
    have v₂ := hasMarkValue_part hW.right hv
    have e0 : i = 2 * n := (hM.existsUnique_ind hR hF hβ).unique a hi
    have e1 := hq _ _ g₁ a₁ v₁
    have e2 := hq _ _ g₂ a₂ v₂
    obtain rfl : i₁ = 2 * n := by omega
    obtain rfl : i₂ = 2 * n := by omega
    exact ⟨⟨g₁, a₁, v₁⟩, g₂, a₂, v₂⟩
  · rintro ⟨⟨g₁, a₁, v₁⟩, g₂, a₂, v₂⟩
    have hβ := (hW.isSolutionFor_iff hD hS ht).2 ⟨g₁, g₂⟩
    have hv := hasMarkValue_of_part hW.left hW.mark_left v₁
    obtain ⟨i, i₁, i₂, b, b₁, b₂, e⟩ := key hβ hv
    have e1 : i₁ = 2 * n := (hM.existsUnique_ind hR hF g₁).unique b₁ a₁
    have e2 : i₂ = 2 * n := (hM.existsUnique_ind hR hF g₂).unique b₂ a₂
    obtain rfl : i = 2 * n := by omega
    exact ⟨hβ, b, hv⟩

end Rigid

end SFT
