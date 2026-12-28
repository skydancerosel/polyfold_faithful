import SFT.Building.CRSection
import SFT.Building.FiltrationInvariants

/-!
# The area of the unstable components of holomorphic buildings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 3, Definitions 3.1, 3.2, 3.9; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.5.

A component is unstable if it is a sphere with at most two special points or a torus without special points. In a stable building the unstable components which are not trivial cylinders have positive area.

* **`UnstableAreaGE δ C`**: in each holomorphic building, the unstable components which are not trivial cylinders have area `≥ C`. For `C ≤ 0` this holds for each stable Hamiltonian structure, `unstableAreaGE_of_nonpos`.
* `UnstableAreaGE.stabNumber_nonneg`: a component of area `< C` has `2g - 2 + #(special points) ≥ 0`, and `≥ 1` if it is not a trivial cylinder.
* `Building.neg_euler_add_marks`: `-χ + #(marked points)` is the sum of these numbers over the components.
* **`UnstableAreaGE.top_le`**: a holomorphic building of area `< C` has `-χ + #(marked points) ≥` the number of its floors.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-- **The unstable components of the holomorphic buildings which are not trivial cylinders have area `≥ C`.** -/
def UnstableAreaGE (δ : WeightSequence J) (C : ℝ) : Prop :=
  ∀ α : Building H 3 (δ.δ 0).δ, α.IsHolomorphic → ∀ x : α.dom.S, ¬ α.data.IsTrivialCyl x → α.data.IsUnstable x → C ≤ α.data.area x

variable {δ : WeightSequence J} {C : ℝ}

theorem unstableAreaGE_of_nonpos (hC : C ≤ 0) : UnstableAreaGE δ C := fun α _ x _ _ => hC.trans (α.isBuilding.area_nonneg x)

section Sums

variable [T2Space Q] (α : Building H 3 (δ.δ 0).δ)

/-- The area of a component is at most the area of the building. -/
theorem Building.area_le_inv (x : α.dom.S) : α.data.area x ≤ α.inv.1.1 := by
  have hc : IsClopen (connectedComponent x) := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have h1 := α.isBuilding.partArea_union le_rfl (δ.δ 0).pos hc hc.compl disjoint_compl_right
  rw [union_compl_self] at h1
  have h2 := (α.isBuilding.partArea_nonneg le_rfl (δ.δ 0).pos hc.compl).1
  change α.data.partArea (connectedComponent x) ≤ α.data.partArea univ
  linarith

/-- `-χ + #(marked points)` is the sum of the numbers `2g - 2 + #(special points)` of the components. -/
theorem Building.neg_euler_add_marks [Fintype (ConnectedComponents α.dom.S)] : -α.inv.1.2.1 + (α.inv.1.2.2 : ℕ) = ∑ c : ConnectedComponents α.dom.S, α.data.stabNumber (c.out : α.dom.S) := by
  refine (α.isBuilding.sum_stabNumber isClopen_univ).trans ?_
  rw [show {c : ConnectedComponents α.dom.S | (c.out : α.dom.S) ∈ univ} = ((Finset.univ : Finset (ConnectedComponents α.dom.S)) : Set _) from by ext c; simp, finsum_mem_coe_finset]

end Sums

namespace UnstableAreaGE

variable (h : UnstableAreaGE δ C) {α : Building H 3 (δ.δ 0).δ} (hα : α.IsHolomorphic)

include h hα

/-- The number `2g - 2 + #(special points)` of a component of area `< C`. -/
theorem stabNumber_nonneg {x : α.dom.S} (h0 : α.data.area x < C) : 0 ≤ α.data.stabNumber x ∧ (¬ α.data.IsTrivialCyl x → 1 ≤ α.data.stabNumber x) := by
  have h1 : ¬ α.data.IsTrivialCyl x → 1 ≤ α.data.stabNumber x := fun ht =>
    one_le_of_not_isUnstableFor (P := α.data.special) α.isBuilding.finite_special fun hu => absurd h0 (h α hα x ht hu).not_gt
  refine ⟨?_, h1⟩
  by_cases ht : α.data.IsTrivialCyl x
  · obtain ⟨hs, z, -, z', -, hne, hsp, -⟩ := ht
    rw [BuildingData.stabNumber, compWeight_of_simplyConnected hs, hsp, ncard_pair hne]
    norm_num
  · exact zero_le_one.trans (h1 ht)

variable [T2Space Q]

/-- **A holomorphic building of area `< C` has `-χ + #(marked points) ≥` the number of its floors.** -/
theorem top_le (hA : α.inv.1.1 < C) : (α.data.top + 1 : ℤ) ≤ -α.inv.1.2.1 + (α.inv.1.2.2 : ℕ) := by
  classical
  have : Finite (ConnectedComponents α.dom.S) := finite_components
  let _ := Fintype.ofFinite (ConnectedComponents α.dom.S)
  have hB := α.isBuilding
  have ha : ∀ x : α.dom.S, α.data.area x < C := fun x => (α.area_le_inv x).trans_lt hA
  rw [α.neg_euler_add_marks]
  choose x hx hx' using fun i : Fin (α.data.top + 1) => hB.nontrivial i (Nat.lt_succ_iff.1 i.2)
  have hinj : Injective fun i => ConnectedComponents.mk (x i) := fun i j hij => by
    have h2 : x i ∈ connectedComponent (x j) := (connectedComponent_eq_iff_mem).1 (ConnectedComponents.coe_eq_coe.1 hij)
    have h3 := hB.floor_const.apply_eq_of_isPreconnected isPreconnected_connectedComponent h2 mem_connectedComponent
    rw [hx, hx] at h3
    exact Fin.ext h3
  calc (α.data.top + 1 : ℤ) = ∑ _i : Fin (α.data.top + 1), (1 : ℤ) := by simp
    _ ≤ ∑ i : Fin (α.data.top + 1), α.data.stabNumber ((ConnectedComponents.mk (x i)).out : α.dom.S) := Finset.sum_le_sum fun i _ =>
        (h.stabNumber_nonneg hα (ha _)).2 fun h' => hx' i (h'.of_mem ((connectedComponent_eq (out_mem_component (x i))) ▸ mem_connectedComponent))
    _ = ∑ c ∈ Finset.univ.image fun i => ConnectedComponents.mk (x i), α.data.stabNumber (c.out : α.dom.S) := (Finset.sum_image (f := fun c : ConnectedComponents α.dom.S => α.data.stabNumber (c.out : α.dom.S)) fun _ _ _ _ e => hinj e).symm
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun c => (h.stabNumber_nonneg hα (ha _)).1

end UnstableAreaGE

end SFT
