import SFT.Invariance.MarkedOfData

/-!
# The perturbation for the buildings with a marked sphere and further marked points

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 15, 16 and 18.

The buildings `b ⊔ c` consist of a constant sphere `c` with three marked points and a block `b`, which may have marked points and need not be connected. `Λ₀` and `Λ₁` are perturbations for the floors below and above `c`.

* **`SpherePerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ`**: the conditions of `MarkedPerturbation`, where the block may have marked points.
* `sphereData 𝒟 b`: the data of the key `(block, b)`; `MarkedData.isSolutionFor_sphere_iff`: the solutions of the union are those of the data of the class.
* **`MarkedData.spherePerturbation`**: the data of the recursion define such a perturbation.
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

/-! ## 1. The conditions -/

/-- **A perturbation of `∂̄_J̃` for the buildings with a marked sphere, and further marked points off it,** over the open set `𝒰`, which is given by `Λ₀` (over `𝒰₀`) on the pieces below the floor of the marked sphere and by `Λ₁` (over `𝒰₁`) on the pieces above it. `R` is a representative of the section. -/
structure SpherePerturbation (R : CRRep δ) (𝒰₀ : Set (BldSpace δ)) (Λ₀ : FormSpace δ → ℚ≥0) (𝒰₁ : Set (BldSpace δ)) (Λ₁ : FormSpace δ → ℚ≥0) (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) : Prop where
  isOpen : IsOpen 𝒰
  /-- the buildings in `𝒰` have a marked sphere -/
  sub : 𝒰 ⊆ markedSet δ
  /-- `𝒰` contains the holomorphic buildings with a marked sphere -/
  hol : ∀ α : Building H 3 (δ.δ 0).δ, α.IsHolomorphic → α.IsMarked → buildingClass δ α ∈ 𝒰
  /-- `Λ` is an sc⁺-multisection over `𝒰` -/
  multi : (scPlusGermClass R.S.A).IsOver (R.over 𝒰) (pullΛ R Λ)
  /-- there is no perturbation on the marked sphere: a form with positive weight is `0` on the marked sphere -/
  vanish : ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ 𝒰 → ∀ e : α.Forms, 0 < Λ (formClass α e) → ∀ x ∈ α.data.sphereMark, ∀ y ∈ connectedComponent x, ∀ v, e.eval y v = 0
  /-- the marked sphere without block has the weight `1` -/
  start : ∀ α : Building H 3 (δ.δ 0).δ, α.inv = sphereInv → buildingClass δ α ∈ 𝒰 → Λ (formClass α 0) = 1
  /-- the product formula with one block, where the block and the pieces lie in the three open sets -/
  product : ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ 𝒰 → buildingClass δ α.block ∈ 𝒰 → (∀ p : α.floorPieces, pieceFloor p < α.sphereFloor → buildingClass δ (α.piece p) ∈ 𝒰₀) →
    (∀ p : α.floorPieces, α.sphereFloor < pieceFloor p → buildingClass δ (α.piece p) ∈ 𝒰₁) → ∀ e : α.Forms, IsBlockProductAt (Λ (formClass α e)) Λ₀ Λ₁ Λ e
  /-- `α` is a solution if and only if its trivial cylinders are holomorphic, its block is a solution, and its pieces are solutions for `Λ₀` below and for `Λ₁` above the block -/
  solution_iff : ∀ α : Building H 3 (δ.δ 0).δ, α.IsMarked → (IsSolutionFor 𝒰 Λ α ↔
    α.CylHolomorphic ∧ IsSolutionFor 𝒰 Λ α.block ∧ (∀ p : α.floorPieces, pieceFloor p < α.sphereFloor → IsSolutionFor 𝒰₀ Λ₀ (α.piece p)) ∧ ∀ p : α.floorPieces, α.sphereFloor < pieceFloor p → IsSolutionFor 𝒰₁ Λ₁ (α.piece p))
  /-- in every class the set of solutions is compact -/
  compact : ∀ a : BClass H, IsCompact {z : BldSpace δ | ∃ α : Building H 3 (δ.δ 0).δ, buildingClass δ α = z ∧ α.cls = a ∧ IsSolutionFor 𝒰 Λ α}
  /-- general position at the solutions -/
  generalPos : ∀ x, R.g x ∈ 𝒰 → 0 < pullΛ R Λ (R.F x) → IsInGeneralPositionAt R.F (pullΛ R Λ) x
  /-- for a solution `b ⊔ c` with `b ≠ ∅` there is a holomorphic building with the invariant of `b` -/
  inv : ∀ α : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ α → α.inv = sphereInv ∨ ∃ t, maxHeight δ t ≠ 0 ∧ α.inv = t + sphereInv
  /-- the number of the components of a solution `b ⊔ c` is at most one larger than the largest height for the invariant of `b` -/
  cond : ∀ α : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ α → BlockCond δ α.bInv α.cls.numParts
  /-- the solutions with a given invariant lie in finitely many classes. The class contains the genera of the components; `b` need not be connected, so the invariant does not determine the class. -/
  finite_cls : ∀ i : Invariants H, {a : BClass H | ∃ α : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ α ∧ α.inv = i ∧ α.cls = a}.Finite

/-! ## 2. The data of the keys of blocks -/

variable {R : CRRep δ} {𝒟₀ 𝒟₁ : BClass H → ClassData δ} {𝒟 : Position × BClass H → ClassData δ}

/-- The data of the keys of blocks, for each class. -/
abbrev sphereData (𝒟 : Position × BClass H → ClassData δ) (b : BClass H) : ClassData δ := 𝒟 (.block, b)

variable (h : MarkedData R 𝒟₀ 𝒟₁ 𝒟)

namespace MarkedData

include h

/-- A building lies in the open set if and only if it lies in that of its class. -/
theorem mem_sphereU {α : Building H 3 (δ.δ 0).δ} : buildingClass δ α ∈ unionU (sphereData 𝒟) ↔ buildingClass δ α ∈ (sphereData 𝒟 α.cls).U := by
  refine ⟨fun h1 => ?_, fun h1 => mem_iUnion.2 ⟨_, h1⟩⟩
  obtain ⟨b, hb⟩ := mem_iUnion.1 h1
  rwa [(h.isMarked_of_mem hb).2]

/-- The solutions of `Λ` are the solutions of the data of the block keys with `t = 1`. -/
theorem isSolutionFor_sphere_iff {α : Building H 3 (δ.δ 0).δ} : IsSolutionFor (unionU (sphereData 𝒟)) (unionΛ (sphereData 𝒟)) α ↔ (buildingClass δ α, (1 : ℝ)) ∈ (𝒟 (.block, α.cls)).sols := by
  rw [IsSolutionFor, h.mem_sphereU, unionΛ_formClass, ClassData.mem_sols_one]

/-- Over the open set of a class the functor `Λ` is that of the class. -/
theorem sphere_pullΛ_union {b : BClass H} {w : R.S.A.W} (hw : R.g (R.S.A.P w) ∈ (sphereData 𝒟 b).U) : pullΛ R (unionΛ (sphereData 𝒟)) w = pullΛ R (sphereData 𝒟 b).Λ w := by
  obtain ⟨α, e, h1⟩ := exists_formClass (R.S.Γ (R.S.A.E.toEpGroupoid.π w))
  have h2 : buildingClass δ α = R.g (R.S.A.P w) := by rw [← formBase_Γ, ← h1, formBase_formClass]
  rw [← h2] at hw
  rw [pullΛ, pullΛ, ← h1, unionΛ_formClass, (h.isMarked_of_mem hw).2]

theorem sphere_eqNear_union {b : BClass H} {x : R.S.A.Obj} (hx : R.g x ∈ (sphereData 𝒟 b).U) : EqNear (pullΛ R (unionΛ (sphereData 𝒟))) (pullΛ R (sphereData 𝒟 b).Λ) x :=
  letI := markedDataKeys δ; ⟨R.over (sphereData 𝒟 b).U, R.isOpen_over (h.isGood hx).isOpen_U, hx, fun _ hw => h.sphere_pullΛ_union hw⟩

theorem hasRepNear_sphere {b : BClass H} {x : R.S.A.Obj} (hx : R.g x ∈ (sphereData 𝒟 b).U) : HasRepNear (pullΛ R (sphereData 𝒟 b).Λ) x := by
  let _ := markedDataKeys δ
  have h1 := h.isGood hx
  exact (ebClass R).hasRepNear (h1.multi.2 x (h1.sub hx))

/-- There is no perturbation on the marked sphere. -/
theorem sphere_sphereZero {α : Building H 3 (δ.δ 0).δ} (hα : buildingClass δ α ∈ unionU (sphereData 𝒟)) {e : α.Forms} (he : 0 < unionΛ (sphereData 𝒟) (formClass α e)) : SphereZero e := by
  let _ := markedDataKeys δ
  have h1 := h.mem_sphereU.1 hα
  rw [unionΛ_formClass] at he
  exact h.vanish _ α ((h.isGood h1).sub h1) e he

/-- **The marked sphere without block has the weight `1`**: only the form `0` has positive weight, and the weights have the sum `1`. -/
theorem sphere_weight_sphere {α : Building H 3 (δ.δ 0).δ} (hi : α.inv = sphereInv) (hα : buildingClass δ α ∈ unionU (sphereData 𝒟)) : unionΛ (sphereData 𝒟) (formClass α 0) = 1 := by
  classical
  have h0 : ∀ (β : Building H 3 (δ.δ 0).δ) (e : β.Forms), buildingClass δ β = buildingClass δ α → 0 < unionΛ (sphereData 𝒟) (formClass β e) → e = 0 := fun β e hβ he => by
    obtain ⟨f⟩ := buildingClass_eq.1 hβ
    have h1 : β.inv = sphereInv := by rw [← Building.inv_cls, ← cls_eq_of_iso f, Building.inv_cls, hi]
    obtain ⟨x, hx, -, hu, -⟩ := exists_sphere_of_inv h1 le_rfl (δ.δ 0).pos
    exact Building.Forms.ext_eval fun y v => h.sphere_sphereZero (hβ ▸ hα) he x ⟨hx, by rw [hu]; exact congrArg (fun t => t.1) h1⟩ y (hu ▸ mem_univ y) v
  obtain ⟨x, hx⟩ := surjective_g R (buildingClass δ α)
  have h1 : R.g x ∈ (sphereData 𝒟 α.cls).U := by rw [hx]; exact h.mem_sphereU.1 hα
  obtain ⟨O, k, s, σ, hO, hxO, hσ, hs, hsum, hrep⟩ := (h.hasRepNear_sphere h1).congr (h.sphere_eqNear_union h1)
  obtain ⟨T⟩ := ChartTriv.nonempty R x
  have hT : buildingClass δ (T.bld x) = buildingClass δ α := (buildingClass_bld T T.mem).trans hx
  have h2 : ∀ w : R.S.A.P ⁻¹' {x}, 0 < pullΛ R (unionΛ (sphereData 𝒟)) w → w = 0 := fun w hw => by
    rw [pullΛ_eq_form R _ T w] at hw
    exact (form_eq_zero_iff T w).1 (h0 _ _ hT hw)
  let w₀ : R.S.A.P ⁻¹' {x} := 0
  have h3 : ∀ i, w₀.1 = s i x := fun i => by
    have h4 : R.S.A.P (s i x) = x := (hs i).1 x hxO
    have h5 : 0 < pullΛ R (unionΛ (sphereData 𝒟)) (s i x) := by
      rw [hrep _ (h4.symm ▸ hxO), h4]
      exact (hσ i).trans_le (le_trans (by rw [if_pos rfl]) (Finset.single_le_sum (f := fun j => if s i x = s j x then σ j else 0) (fun _ _ => zero_le) (Finset.mem_univ i)))
    exact (congrArg Subtype.val (h2 ⟨s i x, h4⟩ h5)).symm
  have h6 : pullΛ R (unionΛ (sphereData 𝒟)) w₀ = 1 := by
    have h4 : R.S.A.P w₀.1 = x := w₀.2
    rw [hrep _ (h4.symm ▸ hxO), h4, ← hsum]
    exact Finset.sum_congr rfl fun i _ => if_pos (h3 i)
  obtain ⟨f⟩ := buildingClass_eq.1 hT
  rw [pullΛ_eq_form R _ T w₀, (form_eq_zero_iff T w₀).2 rfl, ← formClass_iso f, map_zero] at h6
  exact h6

/-- The weight of a part on the floor `i`, if the sphere lies on the floor `s`. -/
theorem Λ_sphere_of (s i : ℕ) (β : Building H 3 (δ.δ 0).δ) (e : β.Forms) : (𝒟 (.of s i, β.cls)).Λ (formClass β e) = blockWeight (unionΛ 𝒟₀) (unionΛ 𝒟₁) (unionΛ (sphereData 𝒟)) s i (formClass β e) := by
  obtain ⟨h1, h2, h5⟩ := h.data_of s i β
  rcases lt_trichotomy i s with h4 | rfl | h4
  · rw [h1 h4, blockWeight_lt h4, unionΛ_formClass]
  · rw [h2 rfl, blockWeight_self, unionΛ_formClass]
  · rw [h5 h4, blockWeight_gt h4, unionΛ_formClass]

variable (h₀ : PerturbationData R 𝒟₀) (h₁ : PerturbationData R 𝒟₁)

include h₀ h₁

/-- **The product formula with a block.** -/
theorem sphere_product {α : Building H 3 (δ.δ 0).δ} (hα : buildingClass δ α ∈ unionU (sphereData 𝒟)) (hb : buildingClass δ α.block ∈ unionU (sphereData 𝒟)) (hl : ∀ p : α.floorPieces, pieceFloor p < α.sphereFloor → buildingClass δ (α.piece p) ∈ unionU 𝒟₀)
    (hu : ∀ p : α.floorPieces, α.sphereFloor < pieceFloor p → buildingClass δ (α.piece p) ∈ unionU 𝒟₁) (e : α.Forms) : IsBlockProductAt (unionΛ (sphereData 𝒟) (formClass α e)) (unionΛ 𝒟₀) (unionΛ 𝒟₁) (unionΛ (sphereData 𝒟)) e := by
  have h1 := h.mem_sphereU.1 hα
  replace hb := h.mem_sphereU.1 hb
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
    rw [unionΛ_formClass, h3]
    refine if_congr Iff.rfl (Finset.prod_congr rfl fun c _ => h.Λ_sphere_of _ _ _ _) rfl
  · cases c with
    | none =>
      obtain ⟨f⟩ := nonempty_iso_block α
      change buildingClass δ (α.piece (none : α.blockPartition.idx)) ∈ (𝒟 (.of α.sphereFloor (α.data.floor (α.blockPartition.base none)), _)).U
      rw [(h.data_of _ _ _).2.1 floor_base_none, ← buildingClass_eq.2 ⟨f⟩, show (α.piece (none : α.blockPartition.idx)).cls = α.block.cls from (cls_eq_of_iso f).symm]
      exact hb
    | some p => exact hq p.1 p.2

/-- **The solutions are the products** of a solution for the block and of solutions for the pieces below and above it. -/
theorem sphere_solution_iff {α : Building H 3 (δ.δ 0).δ} (hm : α.IsMarked) : IsSolutionFor (unionU (sphereData 𝒟)) (unionΛ (sphereData 𝒟)) α ↔
    α.CylHolomorphic ∧ IsSolutionFor (unionU (sphereData 𝒟)) (unionΛ (sphereData 𝒟)) α.block ∧ (∀ p : α.floorPieces, pieceFloor p < α.sphereFloor → IsSolutionFor (unionU 𝒟₀) (unionΛ 𝒟₀) (α.piece p)) ∧
      ∀ p : α.floorPieces, α.sphereFloor < pieceFloor p → IsSolutionFor (unionU 𝒟₁) (unionΛ 𝒟₁) (α.piece p) := by
  have h0 : ∀ β : Building H 3 (δ.δ 0).δ, IsSolutionFor (unionU 𝒟₀) (unionΛ 𝒟₀) β ↔ (buildingClass δ β, (1 : ℝ)) ∈ (𝒟₀ β.cls).sols := fun β => solution_iff_mem_sols h₀.empty h₀.good
  have h1 : ∀ β : Building H 3 (δ.δ 0).δ, IsSolutionFor (unionU 𝒟₁) (unionΛ 𝒟₁) β ↔ (buildingClass δ β, (1 : ℝ)) ∈ (𝒟₁ β.cls).sols := fun β => solution_iff_mem_sols h₁.empty h₁.good
  rw [h.isSolutionFor_sphere_iff, h.isSolutionFor_sphere_iff]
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
theorem spherePerturbation (hc : ModuliCompact δ) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) : SpherePerturbation R (unionU 𝒟₀) (unionΛ 𝒟₀) (unionU 𝒟₁) (unionΛ 𝒟₁) (unionU (sphereData 𝒟)) (unionΛ (sphereData 𝒟)) := by
  let _ := markedDataKeys δ
  have hcond : ∀ α : Building H 3 (δ.δ 0).δ, IsSolutionFor (unionU (sphereData 𝒟)) (unionΛ (sphereData 𝒟)) α → α.IsMarked ∧ BlockCond δ α.bInv α.cls.numParts := fun α hα => by
    have h1 := h.mem_sphereU.1 hα.1
    have h2 : ¬ ¬ BlockCond δ α.cls.bInv α.cls.numParts := (h.data.isGood (a := (.block, α.cls)) h1).1
    rw [not_not, bInv_cls] at h2
    exact ⟨(h.isMarked_of_mem h1).1, h2⟩
  constructor
  case isOpen =>
    refine isOpen_iUnion fun b => ?_
    change IsOpen (𝒟 (.block, b)).U
    by_cases hb : DataKeys.IsEmpty (δ := δ) ((.block, b) : Position × BClass H)
    · rw [h.data.empty _ hb]; exact isOpen_empty
    · exact (h.data.good _ hb).isOpen_U
  case sub =>
    intro z hz
    obtain ⟨α, rfl⟩ := exists_buildingClass z
    exact mem_markedSet.2 (h.isMarked_of_mem (h.mem_sphereU.1 hz)).1
  case hol =>
    intro α hα hm
    have h1 : DataKeys.Mem ((.block, α.cls) : Position × BClass H) α := ⟨fun _ => hm, rfl⟩
    exact h.mem_sphereU.2 ((h.data.good _ (DataKeys.not_isEmpty _ α h1 hα)).hol α hα h1)
  case multi =>
    refine ⟨isWFunctorOn_pullΛ R _ _, fun x hx => ?_⟩
    obtain ⟨b, hb⟩ := mem_iUnion.1 hx
    exact (h.hasRepNear_sphere hb).congr (h.sphere_eqNear_union hb)
  case vanish => exact fun α hα e he => h.sphere_sphereZero hα he
  case start => exact fun α hi hα => h.sphere_weight_sphere hi hα
  case product => exact fun α hα hb hl hu e => h.sphere_product h₀ h₁ hα hb hl hu e
  case solution_iff => exact fun α hm => h.sphere_solution_iff h₀ h₁ hm
  case compact =>
    intro b
    have h1 : {z : BldSpace δ | ∃ α : Building H 3 (δ.δ 0).δ, buildingClass δ α = z ∧ α.cls = b ∧ IsSolutionFor (unionU (sphereData 𝒟)) (unionΛ (sphereData 𝒟)) α} = Prod.fst '' ((𝒟 (.block, b)).sols ∩ {q | q.2 = 1}) := by
      ext z
      constructor
      · rintro ⟨α, rfl, rfl, h1⟩
        exact ⟨(_, 1), ⟨h.isSolutionFor_sphere_iff.1 h1, rfl⟩, rfl⟩
      · rintro ⟨⟨z, t⟩, ⟨h1, rfl : t = 1⟩, rfl⟩
        obtain ⟨α, rfl⟩ := exists_buildingClass z
        have h2 := (h.isMarked_of_mem h1.1).2
        exact ⟨α, rfl, h2, h.isSolutionFor_sphere_iff.2 (h2.symm ▸ h1)⟩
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
    rw [h.sphere_pullΛ_union (b := b) (by rw [h1]; exact hb)] at hpos
    obtain ⟨hx1, h2⟩ := (h.isGood hb).generalPos x hb hpos
    exact ⟨hx1, IsReducedOntoAtPt.congr hF (h.hasRepNear_sphere hb) (h.sphere_eqNear_union hb) h2⟩
  case inv =>
    intro α hα
    obtain ⟨hm, h1, -⟩ := hcond α hα
    rcases h1 with h1 | h1
    · left; rw [hm.inv_eq, h1, zero_add]
    · exact .inr ⟨_, h1, hm.inv_eq⟩
  case cond => exact fun α hα => (hcond α hα).2
  case finite_cls =>
    intro i
    refine (finite_cls_of_blockCond hc i).subset ?_
    rintro _ ⟨α, hα, rfl, rfl⟩
    exact ⟨α, rfl, (hcond α hα).2, rfl⟩

end MarkedData

end SFT
