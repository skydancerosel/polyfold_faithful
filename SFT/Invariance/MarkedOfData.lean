import SFT.Invariance.MarkedData
import SFT.Perturbation.InductionZero

/-!
# A perturbation for the buildings with a marked sphere from its data

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

Let `𝒟` be data for the keys `Position × BClass H` between two families of data `𝒟₀`, `𝒟₁` (`MarkedData`). Let `𝒰` be the union of the open sets of the block keys, and let `Λ` be on each class the functor of its block key.

* `PerturbationData.mem_sols_iff_parts`: for every type of keys the solutions are the products of the solutions for the parts.
* **`MarkedData.markedPerturbation`**: `𝒰`, `Λ` satisfy all conditions of `MarkedPerturbation`.
* **`MarkedData.exists_markedPerturbation`**: so there is a perturbation for the buildings with a marked sphere between the perturbations of `𝒟₀` and `𝒟₁`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.SBLocalization

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation StrongPolyfoldBundle Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-! ## 1. Solutions and parts, for every type of keys -/

section Keys

variable {K : Type} [DataKeys δ K] {R : CRRep δ} {𝒟 : K → ClassData δ}

/-- A key with a building in its open set satisfies the conditions of the induction. -/
theorem PerturbationData.isGood (h : PerturbationData R 𝒟) {a : K} {z : BldSpace δ} (hz : z ∈ (𝒟 a).U) : ¬ DataKeys.IsEmpty (δ := δ) a ∧ IsGood R stdRho 𝒟 a := by
  have h1 : ¬ DataKeys.IsEmpty (δ := δ) a := fun h1 => by rw [h.empty a h1] at hz; exact hz
  exact ⟨h1, h.good a h1⟩

/-- **The solutions with the key `a` are the products of the solutions for the parts**, for every `t`. -/
theorem PerturbationData.mem_sols_iff_parts (h : PerturbationData R 𝒟) {a : K} {α : Building H 3 (δ.δ 0).δ} (hα : DataKeys.Mem a α) {t : ℝ} :
    (buildingClass δ α, t) ∈ (𝒟 a).sols ↔ α.CylHolomorphic ∧ letI := DataKeys.part a α; ∀ p : α.floorPieces, (buildingClass δ (α.piece p), t) ∈ (𝒟 (DataKeys.key a α p)).sols := by
  let _ := DataKeys.part a α
  by_cases hct : DataKeys.free (δ := δ) a ∧ α.data.top = 0
  · obtain ⟨hc, ht⟩ := hct
    have h1 : ∀ p : α.floorPieces, (buildingClass δ (α.piece p), t) ∈ (𝒟 (DataKeys.key a α p)).sols ↔ (buildingClass δ α, t) ∈ (𝒟 a).sols := fun p => by
      obtain ⟨h2, f, -⟩ := DataKeys.piece_iso a α hα hc ht p
      rw [buildingClass_eq.2 ⟨f⟩, h2]
    exact ⟨fun h2 => ⟨fun x hx => absurd hx (DataKeys.not_isTrivialCyl a α hα hc ht x), fun p => (h1 p).2 h2⟩, fun h2 => (h1 (Classical.arbitrary _)).1 (h2.2 _)⟩
  · have ht : DataKeys.free (δ := δ) a → 1 ≤ α.data.top := fun hc => Nat.one_le_iff_ne_zero.2 fun ht => hct ⟨hc, ht⟩
    have key : ¬ DataKeys.IsEmpty (δ := δ) a → ((buildingClass δ α, t) ∈ (𝒟 a).sols ↔ (buildingClass δ α, t) ∈ prodSols 𝒟 a) := fun ha => by
      by_cases hc : DataKeys.free (δ := δ) a
      · rw [← (h.good _ ha).sols_conn hc]
        exact ⟨fun h => ⟨h, ht hc⟩, fun h => h.1⟩
      · rw [(h.good _ ha).sols_not hc]
    constructor
    · intro h2
      exact (mem_prodSols.1 ((key (h.isGood h2.1).1).1 h2)).2.2
    · intro h2
      exact (key (DataKeys.not_isEmpty_of_parts a α hα fun p => (h.isGood (h2.2 p).1).1)).2 (mem_prodSols.2 ⟨hα, ht, h2⟩)

end Keys

/-! ## 2. The block keys -/

section Block

variable {R : CRRep δ} {𝒟₀ 𝒟₁ : BClass H → ClassData δ} {𝒟 : Position × BClass H → ClassData δ}

/-- The data of the block keys whose class has three marked points: these are the points of the marked sphere. -/
def blockData (𝒟 : Position × BClass H → ClassData δ) (b : BClass H) : ClassData δ := if b.1.2.1 = 3 then 𝒟 (.block, b) else ClassData.empty

theorem blockData_eq {b : BClass H} (hb : b.1.2.1 = 3) : blockData 𝒟 b = 𝒟 (.block, b) := if_pos hb

theorem blockData_empty {b : BClass H} (hb : b.1.2.1 ≠ 3) : blockData 𝒟 b = ClassData.empty := if_neg hb

/-- The number of marked points of the buildings of a class. -/
theorem cls_marks (α : Building H 3 (δ.δ 0).δ) : α.cls.1.2.1 = α.data.mark.ncard := (congrArg (fun t => t.1.2.2) α.inv_cls).trans (congrArg ncard (inter_univ _))

theorem eq_three_of_mem {b : BClass H} {z : BldSpace δ} (hz : z ∈ (blockData 𝒟 b).U) : b.1.2.1 = 3 := by
  by_contra hb
  rw [blockData_empty hb] at hz; exact hz

theorem mem_of_mem_blockData {b : BClass H} {z : BldSpace δ} (hz : z ∈ (blockData 𝒟 b).U) : z ∈ (𝒟 (.block, b)).U := blockData_eq (𝒟 := 𝒟) (eq_three_of_mem hz) ▸ hz

/-- The marked points of a part which contains the marked sphere, if the building has only the marked points of the sphere. -/
theorem _root_.SFT.Building.IsMarked.ncard_mark_agree {α β : Building H 3 (δ.δ 0).δ} (h : α.IsMarked) (h3 : α.data.mark.ncard = 3) {ι : β.dom.S → α.dom.S} {l : ℕ} (hA : BuildingData.Agree ι β.data α.data l) (h' : β.IsMarked) : β.data.mark.ncard = 3 :=
  h'.ncard_eq_iff.2 fun y hy => (hA.sphereMark y).1 (h.ncard_eq_iff.1 h3 ((hA.mark y).2 hy))

variable (h : MarkedData R 𝒟₀ 𝒟₁ 𝒟)

namespace MarkedData

include h

theorem isGood {b : BClass H} {z : BldSpace δ} (hz : z ∈ (𝒟 (.block, b)).U) : letI := markedDataKeys δ; IsGood R stdRho 𝒟 (.block, b) :=
  letI := markedDataKeys δ; (h.data.isGood (a := (.block, b)) hz).2

/-- The buildings of a block key have a marked sphere and belong to its class. -/
theorem isMarked_of_mem {b : BClass H} {α : Building H 3 (δ.δ 0).δ} (hz : buildingClass δ α ∈ (𝒟 (.block, b)).U) : α.IsMarked ∧ α.cls = b := by
  let _ := markedDataKeys δ
  have h1 := h.isGood hz
  have h2 : Position.Mem .block b α := (DataKeys.mem_memSet (δ := δ) ((.block, b) : Position × BClass H) α).1 (h1.sub_class (h1.sub hz))
  exact ⟨h2.1 rfl, h2.2⟩

theorem mem_unionU {α : Building H 3 (δ.δ 0).δ} : buildingClass δ α ∈ unionU (blockData 𝒟) ↔ buildingClass δ α ∈ (blockData 𝒟 α.cls).U := by
  refine ⟨fun h1 => ?_, fun h1 => mem_iUnion.2 ⟨_, h1⟩⟩
  obtain ⟨b, hb⟩ := mem_iUnion.1 h1
  rwa [(h.isMarked_of_mem (mem_of_mem_blockData hb)).2]

theorem mem_unionU_iff {α : Building H 3 (δ.δ 0).δ} : buildingClass δ α ∈ unionU (blockData 𝒟) ↔ α.data.mark.ncard = 3 ∧ buildingClass δ α ∈ (𝒟 (.block, α.cls)).U := by
  rw [h.mem_unionU, ← cls_marks]
  exact ⟨fun h1 => ⟨eq_three_of_mem h1, mem_of_mem_blockData h1⟩, fun h1 => by rw [blockData_eq h1.1]; exact h1.2⟩

/-- The solutions of `Λ` are the solutions of the data of the block keys with three marked points, with `t = 1`. -/
theorem isSolutionFor_iff {α : Building H 3 (δ.δ 0).δ} : IsSolutionFor (unionU (blockData 𝒟)) (unionΛ (blockData 𝒟)) α ↔ α.data.mark.ncard = 3 ∧ (buildingClass δ α, (1 : ℝ)) ∈ (𝒟 (.block, α.cls)).sols := by
  rw [IsSolutionFor, h.mem_unionU_iff, unionΛ_formClass, ClassData.mem_sols_one, and_assoc]
  exact and_congr_right fun h1 => by rw [blockData_eq ((cls_marks α).trans h1)]

/-- Over the open set of a class the functor `Λ` is that of the class. -/
theorem pullΛ_union {b : BClass H} {w : R.S.A.W} (hw : R.g (R.S.A.P w) ∈ (blockData 𝒟 b).U) : pullΛ R (unionΛ (blockData 𝒟)) w = pullΛ R (blockData 𝒟 b).Λ w := by
  obtain ⟨α, e, h1⟩ := exists_formClass (R.S.Γ (R.S.A.E.toEpGroupoid.π w))
  have h2 : buildingClass δ α = R.g (R.S.A.P w) := by rw [← formBase_Γ, ← h1, formBase_formClass]
  rw [← h2] at hw
  rw [pullΛ, pullΛ, ← h1, unionΛ_formClass, (h.isMarked_of_mem (mem_of_mem_blockData hw)).2]

theorem eqNear_union {b : BClass H} {x : R.S.A.Obj} (hx : R.g x ∈ (blockData 𝒟 b).U) : EqNear (pullΛ R (unionΛ (blockData 𝒟))) (pullΛ R (blockData 𝒟 b).Λ) x :=
  letI := markedDataKeys δ; ⟨R.over (blockData 𝒟 b).U, R.isOpen_over (by rw [blockData_eq (eq_three_of_mem hx)]; exact (h.isGood (mem_of_mem_blockData hx)).isOpen_U), hx, fun _ hw => h.pullΛ_union hw⟩

theorem hasRepNear {b : BClass H} {x : R.S.A.Obj} (hx : R.g x ∈ (blockData 𝒟 b).U) : HasRepNear (pullΛ R (blockData 𝒟 b).Λ) x := by
  let _ := markedDataKeys δ
  have h1 := h.isGood (mem_of_mem_blockData hx)
  have h3 := eq_three_of_mem hx
  rw [blockData_eq h3] at hx ⊢
  exact (ebClass R).hasRepNear (h1.multi.2 x (h1.sub hx))

/-- There is no perturbation on the marked sphere. -/
theorem sphereZero {α : Building H 3 (δ.δ 0).δ} (hα : buildingClass δ α ∈ unionU (blockData 𝒟)) {e : α.Forms} (he : 0 < unionΛ (blockData 𝒟) (formClass α e)) : SphereZero e := by
  let _ := markedDataKeys δ
  obtain ⟨h0, h1⟩ := h.mem_unionU_iff.1 hα
  rw [unionΛ_formClass, blockData_eq ((cls_marks α).trans h0)] at he
  exact h.vanish _ α ((h.isGood h1).sub h1) e he

/-- **The marked sphere without block has the weight `1`**: only the form `0` has positive weight, and the weights have the sum `1`. -/
theorem weight_sphere {α : Building H 3 (δ.δ 0).δ} (hi : α.inv = sphereInv) (hα : buildingClass δ α ∈ unionU (blockData 𝒟)) : unionΛ (blockData 𝒟) (formClass α 0) = 1 := by
  classical
  have h0 : ∀ (β : Building H 3 (δ.δ 0).δ) (e : β.Forms), buildingClass δ β = buildingClass δ α → 0 < unionΛ (blockData 𝒟) (formClass β e) → e = 0 := fun β e hβ he => by
    obtain ⟨f⟩ := buildingClass_eq.1 hβ
    have h1 : β.inv = sphereInv := by rw [← Building.inv_cls, ← cls_eq_of_iso f, Building.inv_cls, hi]
    obtain ⟨x, hx, -, hu, -⟩ := exists_sphere_of_inv h1 le_rfl (δ.δ 0).pos
    exact Building.Forms.ext_eval fun y v => h.sphereZero (hβ ▸ hα) he x ⟨hx, by rw [hu]; exact congrArg (fun t => t.1) h1⟩ y (hu ▸ mem_univ y) v
  obtain ⟨x, hx⟩ := surjective_g R (buildingClass δ α)
  have h1 : R.g x ∈ (blockData 𝒟 α.cls).U := by rw [hx]; exact h.mem_unionU.1 hα
  obtain ⟨O, k, s, σ, hO, hxO, hσ, hs, hsum, hrep⟩ := (h.hasRepNear h1).congr (h.eqNear_union h1)
  obtain ⟨T⟩ := ChartTriv.nonempty R x
  have hT : buildingClass δ (T.bld x) = buildingClass δ α := (buildingClass_bld T T.mem).trans hx
  have h2 : ∀ w : R.S.A.P ⁻¹' {x}, 0 < pullΛ R (unionΛ (blockData 𝒟)) w → w = 0 := fun w hw => by
    rw [pullΛ_eq_form R _ T w] at hw
    exact (form_eq_zero_iff T w).1 (h0 _ _ hT hw)
  let w₀ : R.S.A.P ⁻¹' {x} := 0
  have h3 : ∀ i, w₀.1 = s i x := fun i => by
    have h4 : R.S.A.P (s i x) = x := (hs i).1 x hxO
    have h5 : 0 < pullΛ R (unionΛ (blockData 𝒟)) (s i x) := by
      rw [hrep _ (h4.symm ▸ hxO), h4]
      exact (hσ i).trans_le (le_trans (by rw [if_pos rfl]) (Finset.single_le_sum (f := fun j => if s i x = s j x then σ j else 0) (fun _ _ => zero_le) (Finset.mem_univ i)))
    exact (congrArg Subtype.val (h2 ⟨s i x, h4⟩ h5)).symm
  have h6 : pullΛ R (unionΛ (blockData 𝒟)) w₀ = 1 := by
    have h4 : R.S.A.P w₀.1 = x := w₀.2
    rw [hrep _ (h4.symm ▸ hxO), h4, ← hsum]
    exact Finset.sum_congr rfl fun i _ => if_pos (h3 i)
  obtain ⟨f⟩ := buildingClass_eq.1 hT
  rw [pullΛ_eq_form R _ T w₀, (form_eq_zero_iff T w₀).2 rfl, ← formClass_iso f, map_zero] at h6
  exact h6

/-- The data of a part of a building with a marked sphere: `𝒟₀` below, `𝒟₁` above, and the data of the block keys on the floor `s` of the sphere. -/
theorem data_of (s i : ℕ) (β : Building H 3 (δ.δ 0).δ) :
    (i < s → 𝒟 (.of s i, β.cls) = 𝒟₀ β.cls) ∧ (i = s → 𝒟 (.of s i, β.cls) = 𝒟 (.block, β.cls)) ∧ (s < i → 𝒟 (.of s i, β.cls) = 𝒟₁ β.cls) := by
  refine ⟨fun h1 => ?_, ?_, fun h1 => ?_⟩
  · rw [Position.of_lt h1]; exact h.below _
  · rintro rfl; rw [Position.of_self]
  · rw [Position.of_gt h1]; exact h.above _

theorem Λ_of (s i : ℕ) (β : Building H 3 (δ.δ 0).δ) (h3 : i = s → β.data.mark.ncard = 3) (e : β.Forms) : (𝒟 (.of s i, β.cls)).Λ (formClass β e) = blockWeight (unionΛ 𝒟₀) (unionΛ 𝒟₁) (unionΛ (blockData 𝒟)) s i (formClass β e) := by
  obtain ⟨h1, h2, h5⟩ := h.data_of s i β
  rcases lt_trichotomy i s with h4 | rfl | h4
  · rw [h1 h4, blockWeight_lt h4, unionΛ_formClass]
  · rw [h2 rfl, blockWeight_self, unionΛ_formClass, blockData_eq ((cls_marks β).trans (h3 rfl))]
  · rw [h5 h4, blockWeight_gt h4, unionΛ_formClass]

variable (h₀ : PerturbationData R 𝒟₀) (h₁ : PerturbationData R 𝒟₁)

include h₀ h₁

/-- **The product formula with a block.** -/
theorem product {α : Building H 3 (δ.δ 0).δ} (hα : buildingClass δ α ∈ unionU (blockData 𝒟)) (hb : buildingClass δ α.block ∈ unionU (blockData 𝒟)) (hl : ∀ p : α.floorPieces, pieceFloor p < α.sphereFloor → buildingClass δ (α.piece p) ∈ unionU 𝒟₀)
    (hu : ∀ p : α.floorPieces, α.sphereFloor < pieceFloor p → buildingClass δ (α.piece p) ∈ unionU 𝒟₁) (e : α.Forms) : IsBlockProductAt (unionΛ (blockData 𝒟) (formClass α e)) (unionΛ 𝒟₀) (unionΛ 𝒟₁) (unionΛ (blockData 𝒟)) e := by
  obtain ⟨h0, h1⟩ := h.mem_unionU_iff.1 hα
  obtain ⟨hb0, hb⟩ := h.mem_unionU_iff.1 hb
  have hm := (h.isMarked_of_mem h1).1
  classical
  rcases Nat.eq_zero_or_pos α.data.top with ht | ht
  · exact isBlockProductAt_of_top hm ht _ _ _ e
  have hq : ∀ p : α.floorPieces, pieceFloor p ≠ α.sphereFloor → buildingClass δ (α.piece p) ∈ (𝒟 (.of α.sphereFloor (pieceFloor p), (α.piece p).cls)).U := fun p hp => by
    rcases lt_or_gt_of_ne hp with h4 | h4
    · rw [(h.data_of _ _ _).1 h4]
      exact (SFT.mem_unionU h₀.empty h₀.good).1 (hl p h4)
    · rw [(h.data_of _ _ _).2.2 h4]
      exact (SFT.mem_unionU h₁.empty h₁.good).1 (hu p h4)
  let _ := markedDataKeys δ
  have h2 := (h.isGood h1).product α h1 (fun _ => ht)
  let _ := α.blockPartition
  have h3 := h2 (fun c => ?_) e
  · refine isProductAt_block.1 ?_
    change IsProductAt _ (fun c : α.blockPartition.idx => (𝒟 (.of α.sphereFloor (α.data.floor (α.blockPartition.base c)), (α.piece c).cls)).Λ) e at h3
    unfold IsProductAt at h3 ⊢
    rw [unionΛ_formClass, blockData_eq ((cls_marks α).trans h0), h3]
    refine if_congr Iff.rfl (Finset.prod_congr rfl fun c _ => h.Λ_of _ _ _ (fun hc => ?_) _) rfl
    cases c with
    | none =>
      obtain ⟨f⟩ := nonempty_iso_block α
      exact (cls_marks _).symm.trans ((congrArg (fun a : BClass H => a.1.2.1) (cls_eq_of_iso f).symm).trans ((cls_marks _).trans hb0))
    | some p => exact absurd hc p.2
  · cases c with
    | none =>
      obtain ⟨f⟩ := nonempty_iso_block α
      change buildingClass δ (α.piece (none : α.blockPartition.idx)) ∈ (𝒟 (.of α.sphereFloor (α.data.floor (α.blockPartition.base none)), _)).U
      rw [(h.data_of _ _ _).2.1 floor_base_none, ← buildingClass_eq.2 ⟨f⟩, show (α.piece (none : α.blockPartition.idx)).cls = α.block.cls from (cls_eq_of_iso f).symm]
      exact hb
    | some p => exact hq p.1 p.2

/-- **The solutions are the products** of a solution for the block and of solutions for the pieces below and above it. -/
theorem solution_iff {α : Building H 3 (δ.δ 0).δ} (hm : α.IsMarked) (h3 : α.data.mark.ncard = 3) : IsSolutionFor (unionU (blockData 𝒟)) (unionΛ (blockData 𝒟)) α ↔
    α.CylHolomorphic ∧ IsSolutionFor (unionU (blockData 𝒟)) (unionΛ (blockData 𝒟)) α.block ∧ (∀ p : α.floorPieces, pieceFloor p < α.sphereFloor → IsSolutionFor (unionU 𝒟₀) (unionΛ 𝒟₀) (α.piece p)) ∧
      ∀ p : α.floorPieces, α.sphereFloor < pieceFloor p → IsSolutionFor (unionU 𝒟₁) (unionΛ 𝒟₁) (α.piece p) := by
  have h0 : ∀ β : Building H 3 (δ.δ 0).δ, IsSolutionFor (unionU 𝒟₀) (unionΛ 𝒟₀) β ↔ (buildingClass δ β, (1 : ℝ)) ∈ (𝒟₀ β.cls).sols := fun β => solution_iff_mem_sols h₀.empty h₀.good
  have h1 : ∀ β : Building H 3 (δ.δ 0).δ, IsSolutionFor (unionU 𝒟₁) (unionΛ 𝒟₁) β ↔ (buildingClass δ β, (1 : ℝ)) ∈ (𝒟₁ β.cls).sols := fun β => solution_iff_mem_sols h₁.empty h₁.good
  have h3' : α.block.data.mark.ncard = 3 := hm.ncard_mark_agree h3 (agree_part (α.isPart_floorPart α.sphereFloor_le)) hm.isMarked_block
  rw [h.isSolutionFor_iff, h.isSolutionFor_iff, and_iff_right h3, and_iff_right h3']
  simp only [h0, h1]
  have key := letI := markedDataKeys δ; h.data.mem_sols_iff_parts (a := (.block, α.cls)) (α := α) ⟨fun _ => hm, rfl⟩ (t := 1)
  refine key.trans (and_congr_right fun _ => ?_)
  obtain ⟨f⟩ := nonempty_iso_block α
  have h2 : (buildingClass δ α.block, (1 : ℝ)) ∈ (𝒟 (.block, α.block.cls)).sols ↔ (letI := α.blockPartition; (buildingClass δ (α.piece (none : α.blockPartition.idx)), (1 : ℝ)) ∈ (𝒟 (.of α.sphereFloor (α.data.floor (α.blockPartition.base none)), (α.piece (none : α.blockPartition.idx)).cls)).sols) := by
    rw [(h.data_of _ _ _).2.1 floor_base_none, ← buildingClass_eq.2 ⟨f⟩, cls_eq_of_iso f]
  rw [h2]
  constructor
  · intro h3
    refine ⟨h3 none, fun p hp => ?_, fun p hp => ?_⟩
    · have h4 := h3 (some ⟨p, hp.ne⟩)
      change (buildingClass δ (α.piece p), (1 : ℝ)) ∈ (𝒟 (.of α.sphereFloor (pieceFloor p), (α.piece p).cls)).sols at h4
      rwa [(h.data_of _ _ _).1 hp] at h4
    · have h4 := h3 (some ⟨p, hp.ne'⟩)
      change (buildingClass δ (α.piece p), (1 : ℝ)) ∈ (𝒟 (.of α.sphereFloor (pieceFloor p), (α.piece p).cls)).sols at h4
      rwa [(h.data_of _ _ _).2.2 hp] at h4
  · rintro ⟨h3, h4, h5⟩ (_ | p)
    · exact h3
    · change (buildingClass δ (letI := α.connPartition; α.piece p.1), (1 : ℝ)) ∈ (𝒟 (.of α.sphereFloor (pieceFloor p.1), (letI := α.connPartition; α.piece p.1).cls)).sols
      rcases lt_or_gt_of_ne p.2 with h6 | h6
      · rw [(h.data_of _ _ _).1 h6]; exact h4 _ h6
      · rw [(h.data_of _ _ _).2.2 h6]; exact h5 _ h6

/-! ## 3. The perturbation -/

/-- **The data of all block keys together are a perturbation for the buildings with a marked sphere.** -/
theorem markedPerturbation (hc : ModuliCompact δ) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) : MarkedPerturbation R (unionU 𝒟₀) (unionΛ 𝒟₀) (unionU 𝒟₁) (unionΛ 𝒟₁) (unionU (blockData 𝒟)) (unionΛ (blockData 𝒟)) := by
  let _ := markedDataKeys δ
  have hcond : ∀ α : Building H 3 (δ.δ 0).δ, IsSolutionFor (unionU (blockData 𝒟)) (unionΛ (blockData 𝒟)) α → α.IsMarked ∧ BlockCond δ α.bInv α.cls.numParts := fun α hα => by
    have h1 := (h.mem_unionU_iff.1 hα.1).2
    have h2 : ¬ ¬ BlockCond δ α.cls.bInv α.cls.numParts := (h.data.isGood (a := (.block, α.cls)) h1).1
    rw [not_not, bInv_cls] at h2
    exact ⟨(h.isMarked_of_mem h1).1, h2⟩
  constructor
  case isOpen =>
    refine isOpen_iUnion fun b => ?_
    by_cases h3 : b.1.2.1 = 3
    swap
    · rw [blockData_empty h3]; exact isOpen_empty
    rw [blockData_eq h3]
    by_cases hb : DataKeys.IsEmpty (δ := δ) ((.block, b) : Position × BClass H)
    · rw [h.data.empty _ hb]; exact isOpen_empty
    · exact (h.data.good _ hb).isOpen_U
  case sub =>
    intro z hz
    obtain ⟨α, rfl⟩ := exists_buildingClass z
    exact mem_markedSet.2 (h.isMarked_of_mem (h.mem_unionU_iff.1 hz).2).1
  case three => exact fun α hα => (h.mem_unionU_iff.1 hα).1
  case hol =>
    intro α hα hm h3
    have h1 : DataKeys.Mem ((.block, α.cls) : Position × BClass H) α := ⟨fun _ => hm, rfl⟩
    exact h.mem_unionU_iff.2 ⟨h3, (h.data.good _ (DataKeys.not_isEmpty _ α h1 hα)).hol α hα h1⟩
  case multi =>
    refine ⟨isWFunctorOn_pullΛ R _ _, fun x hx => ?_⟩
    obtain ⟨b, hb⟩ := mem_iUnion.1 hx
    exact (h.hasRepNear hb).congr (h.eqNear_union hb)
  case vanish => exact fun α hα e he => h.sphereZero hα he
  case start => exact fun α hi hα => h.weight_sphere hi hα
  case product => exact fun α hα hb hl hu e => h.product h₀ h₁ hα hb hl hu e
  case solution_iff => exact fun α hm h3 => h.solution_iff h₀ h₁ hm h3
  case compact =>
    intro b
    by_cases h3 : b.1.2.1 = 3
    swap
    · convert isCompact_empty (X := BldSpace δ)
      refine eq_empty_of_forall_notMem ?_
      rintro _ ⟨α, -, rfl, h1⟩
      exact h3 ((cls_marks α).trans (h.isSolutionFor_iff.1 h1).1)
    have h1 : {z : BldSpace δ | ∃ α : Building H 3 (δ.δ 0).δ, buildingClass δ α = z ∧ α.cls = b ∧ IsSolutionFor (unionU (blockData 𝒟)) (unionΛ (blockData 𝒟)) α} = Prod.fst '' ((𝒟 (.block, b)).sols ∩ {q | q.2 = 1}) := by
      ext z
      constructor
      · rintro ⟨α, rfl, rfl, h1⟩
        exact ⟨(_, 1), ⟨(h.isSolutionFor_iff.1 h1).2, rfl⟩, rfl⟩
      · rintro ⟨⟨z, t⟩, ⟨h1, rfl : t = 1⟩, rfl⟩
        obtain ⟨α, rfl⟩ := exists_buildingClass z
        have h2 := (h.isMarked_of_mem h1.1).2
        exact ⟨α, rfl, h2, h.isSolutionFor_iff.2 ⟨(cls_marks α).symm.trans (h2.symm ▸ h3), h2.symm ▸ h1⟩⟩
    rw [h1]
    have h2 : IsCompact (𝒟 (.block, b)).sols := by
      by_cases hb : DataKeys.IsEmpty (δ := δ) ((.block, b) : Position × BClass H)
      · rw [h.data.empty _ hb, ClassData.sols_empty]; exact isCompact_empty
      · exact (h.data.good _ hb).compact
    exact (h2.inter_right (isClosed_eq continuous_snd continuous_const)).image continuous_fst
  case generalPos =>
    intro x hx hpos
    obtain ⟨b, hb⟩ := mem_iUnion.1 hx
    have h1 : R.S.A.P (R.F x) = x := hF.1.1.1 x
    rw [h.pullΛ_union (b := b) (by rw [h1]; exact hb)] at hpos
    obtain ⟨hx1, h2⟩ := (h.isGood (mem_of_mem_blockData hb)).generalPos x (mem_of_mem_blockData hb) (blockData_eq (𝒟 := 𝒟) (eq_three_of_mem hb) ▸ hpos)
    exact ⟨hx1, IsReducedOntoAtPt.congr hF (h.hasRepNear hb) (h.eqNear_union hb) ((blockData_eq (𝒟 := 𝒟) (eq_three_of_mem hb)).symm ▸ h2)⟩
  case inv =>
    intro α hα
    obtain ⟨hm, h1, -⟩ := hcond α hα
    rcases h1 with h1 | h1
    · left; rw [hm.inv_eq, h1, zero_add]
    · exact .inr ⟨_, h1, hm.inv_eq⟩
  case finite_cls =>
    intro i
    refine (finite_cls_of_blockCond hc i).subset ?_
    rintro _ ⟨α, hα, rfl, rfl⟩
    exact ⟨α, rfl, (hcond α hα).2, rfl⟩

/-- **From the data to a perturbation for the buildings with a marked sphere** between the perturbations of `𝒟₀` and `𝒟₁`. `Q` has the dimension `2 n - 1`, `n ≥ 2`. -/
theorem exists_markedPerturbation (hn : 2 ≤ n) (hc : ModuliCompact δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) :
    ∃ (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0), MarkedPerturbation R (unionU 𝒟₀) (unionΛ 𝒟₀) (unionU 𝒟₁) (unionΛ 𝒟₁) 𝒰 Λ :=
  ⟨_, _, h.markedPerturbation h₀ h₁ hc (isTameFredholm_dbarJ hn δ R hR).1⟩

end MarkedData

end Block

end SFT
