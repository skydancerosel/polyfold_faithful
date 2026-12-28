import SFT.MarkedInvariance.UnionBranchesAt
import SFT.MarkedInvariance.SpherePerturbation
import SFT.Invariance.SplitProduct
import SFT.Invariance.SpherePieces

/-!
# The perturbation of blocks is a product over the parts and does not depend on the map on the sphere

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 16 and 18.

* **`UnionPerturbation 𝒰 Λ`**: a building `a ⊔ β' ⊔ c` with one floor is a solution if and only if `a ⊔ c` and `β' ⊔ c` are; near a solution the value of `Λ` is the product of the values at the parts; and the solutions with their weights do not depend on the value of the constant sphere `c`.
* **`MarkedData.unionPerturbation`**: the data of the recursion have these properties.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15 Polyfold.MPolyfold
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open NodedSurface Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {β : Building H 3 (δ.δ 0).δ}

/-- **The properties of the perturbation of the blocks `b ⊔ c` which the union formula uses.** -/
structure UnionPerturbation (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) : Prop where
  /-- a union is a solution if and only if its two parts are -/
  parts : ∀ {β : Building H 3 (δ.δ 0).δ} {h : β.IsMarked} (_ : β.data.top = 0) {W₁ W₂ : Set β.dom.S} (hW : β.IsSplit h W₁ W₂), IsSolutionFor 𝒰 Λ β ↔ IsSolutionFor 𝒰 Λ (Building.part hW.left) ∧ IsSolutionFor 𝒰 Λ (Building.part hW.right)
  /-- the common sphere is a solution -/
  inter : ∀ {β : Building H 3 (δ.δ 0).δ} {h : β.IsMarked} (ht : β.data.top = 0) {W₁ W₂ : Set β.dom.S} (hW : β.IsSplit h W₁ W₂), IsSolutionFor 𝒰 Λ β → IsSolutionFor 𝒰 Λ (Building.part (hW.isPart_inter ht))
  /-- near a solution the value is the product of the values at the parts -/
  near : ∀ {β : Building H 3 (δ.δ 0).δ} {h : β.IsMarked} (ht : β.data.top = 0) {W₁ W₂ : Set β.dom.S} (hW : β.IsSplit h W₁ W₂), IsSolutionFor 𝒰 Λ β → SplitsNear Λ hW.left hW.right (hW.isPart_inter ht)
  /-- the solutions do not depend on the value of the sphere -/
  free : ∀ {β : Building H 3 (δ.δ 0).δ} (h : β.IsMarked), IsSolutionFor 𝒰 Λ β → ∀ q, IsSolutionFor 𝒰 Λ (β.setSphere h q) ∧ Λ (formClass (β.setSphere h q) (β.setSphere h q).cr) = Λ (formClass β β.cr)

variable {𝒟₀ 𝒟₁ : BClass H → ClassData δ} {𝒟 : Position × BClass H → ClassData δ} (hD : MarkedData R 𝒟₀ 𝒟₁ 𝒟) (hI : ∀ b, ¬ Position.Empty δ .block b → BlockInv R 𝒟 b)

namespace MarkedData

include hD hI in
/-- **Near a solution with one floor the value is the product over the components.** -/
theorem exists_nhds_sphere_product (hβ : IsSolutionFor (unionU (sphereData 𝒟)) (unionΛ (sphereData 𝒟)) β) (ht : β.data.top = 0) :
    ∃ N : Set (BldSpace δ), IsOpen N ∧ buildingClass δ β ∈ N ∧ N ⊆ (𝒟 (.block, β.cls)).U ∧ ∀ (γ : Building H 3 (δ.δ 0).δ) (h : γ.IsMarked) (ht : γ.data.top = 0), buildingClass δ γ ∈ N → IsBlockProductFor 𝒟 (unionΛ (sphereData 𝒟)) h ht := by
  have hs := hD.isSolutionFor_sphere_iff.1 hβ
  have hb := hD.not_empty hs
  have hm := (hD.isMarked_of_mem hs.1).1
  have hp := (((hI _ hb).sols β hm ht 1 rfl).1 hs).2.2
  obtain ⟨W, w1, w2, w3⟩ := (hI _ hb).product
  obtain ⟨U, u1, u2, u3⟩ := exists_comp_near hm ht (N := fun i => (𝒟 (.block, (comp hm ht i).cls)).U) fun i hi => ⟨hD.isOpen_block _, (hp i hi).1⟩
  refine ⟨(W ∩ U) ∩ (𝒟 (.block, β.cls)).U, (w1.inter u1).inter (hD.isOpen_block _), ⟨⟨w2 β ⟨ht, _, hs, rfl⟩, u2⟩, hs.1⟩, inter_subset_right, fun γ h ht' hγ e => ?_⟩
  have hc := (hD.isMarked_of_mem hγ.2).2
  rw [unionΛ_formClass, hc]
  refine w3 γ h ht' hγ.1.1 (fun j hj => ?_) e
  obtain ⟨κ, k1, k2⟩ := u3 γ h ht' hγ.1.2
  obtain ⟨i, rfl⟩ := κ.surjective j
  have h1 := k2 i fun h2 => hj (h2 ▸ k1)
  have h2 := (hD.isMarked_of_mem h1).2
  rw [h2]; exact h1

include hD hI in
theorem sphere_parts_iff {h : β.IsMarked} (ht : β.data.top = 0) {W₁ W₂ : Set β.dom.S} (hW : β.IsSplit h W₁ W₂) :
    IsSolutionFor (unionU (sphereData 𝒟)) (unionΛ (sphereData 𝒟)) β ↔ IsSolutionFor (unionU (sphereData 𝒟)) (unionΛ (sphereData 𝒟)) (Building.part hW.left) ∧ IsSolutionFor (unionU (sphereData 𝒟)) (unionΛ (sphereData 𝒟)) (Building.part hW.right) := by
  have hS := fun b hb => (hI b hb).sols
  have h₁ := isMarked_part h ht hW.left hW.mark_left
  have h₂ := isMarked_part h ht hW.right hW.mark_right
  rw [hD.isSolutionFor_sphere_iff, hD.isSolutionFor_sphere_iff, hD.isSolutionFor_sphere_iff, hD.mem_sols_iff_isBlockSol hS h ht, hD.mem_sols_iff_isBlockSol hS h₁ (Nat.sub_self _), hD.mem_sols_iff_isBlockSol hS h₂ (Nat.sub_self _)]
  exact hW.isBlockSol_iff ht h₁ h₂

include hD hI in
theorem sphere_inter {h : β.IsMarked} (ht : β.data.top = 0) {W₁ W₂ : Set β.dom.S} (hW : β.IsSplit h W₁ W₂) (hβ : IsSolutionFor (unionU (sphereData 𝒟)) (unionΛ (sphereData 𝒟)) β) :
    IsSolutionFor (unionU (sphereData 𝒟)) (unionΛ (sphereData 𝒟)) (Building.part (hW.isPart_inter ht)) := by
  have hS := fun b hb => (hI b hb).sols
  have h₀ := subset_inter hW.mark_left hW.mark_right
  have h₁ := isMarked_part h ht (hW.isPart_inter ht) h₀
  rw [hD.isSolutionFor_sphere_iff] at hβ ⊢
  have h2 := (hD.mem_sols_iff_isBlockSol hS h ht).1 hβ
  refine (hD.mem_sols_iff_isBlockSol hS h₁ (Nat.sub_self _)).2 ((isBlockSol_part_iff h ht (hW.isPart_inter ht) h₀ h₁ _).2 ⟨h2.1, h2.2.1, fun x hx hs => ?_⟩)
  exact absurd (hW.inter.subset hx) hs

include hD in
/-- **The value at `b₁ ⊔ b₂ ⊔ c` is the product of the values at `b₁ ⊔ c`, `b₂ ⊔ c` and `c`**, if the product formula over the components holds at `b₁ ⊔ b₂ ⊔ c` and at the two parts. -/
theorem sphere_value_eq {h : β.IsMarked} (ht : β.data.top = 0) {W₁ W₂ : Set β.dom.S} (hW : β.IsSplit h W₁ W₂) (h₁ : (Building.part hW.left).IsMarked) (h₂ : (Building.part hW.right).IsMarked)
    (hc : buildingClass δ (Building.part (hW.isPart_inter ht)) ∈ unionU (sphereData 𝒟)) (p : IsBlockProductFor 𝒟 (unionΛ (sphereData 𝒟)) h ht) (p₁ : IsBlockProductFor 𝒟 (unionΛ (sphereData 𝒟)) h₁ (Nat.sub_self _)) (p₂ : IsBlockProductFor 𝒟 (unionΛ (sphereData 𝒟)) h₂ (Nat.sub_self _)) (e : β.Forms) :
    unionΛ (sphereData 𝒟) (formClass β e) = unionΛ (sphereData 𝒟) (formClass (Building.part hW.left) (resPart hW.left e)) * unionΛ (sphereData 𝒟) (formClass (Building.part hW.right) (resPart hW.right e)) *
      unionΛ (sphereData 𝒟) (formClass (Building.part (hW.isPart_inter ht)) (resPart (hW.isPart_inter ht) e)) := by
  classical
  let _ : ∀ X : NodedSurface, Fintype X.PieceIdx := fun X => Fintype.ofFinite _
  have hm := subset_inter hW.mark_left hW.mark_right
  rw [p e, p₁, p₂]
  simp only [sphereZero_resPart hW.left hW.mark_left, sphereZero_resPart hW.right hW.mark_right]
  by_cases he : SphereZero e
  · rw [if_pos he, if_pos he, if_pos he]
    have hi : (Building.part (hW.isPart_inter ht)).inv = sphereInv := by
      refine (BuildingData.inv_restrict (hW.isPart_inter ht) le_rfl (δ.δ 0).pos).trans ?_
      rw [hW.inter]; exact slab_sphereIdx h ht
    have h0 : resPart (hW.isPart_inter ht) e = 0 := by
      obtain ⟨x, hx, -, hu, -⟩ := exists_sphere_of_inv hi le_rfl (δ.δ 0).pos
      exact Building.Forms.ext_eval fun y v => (sphereZero_resPart (hW.isPart_inter ht) hm e).2 he x ((Building.sphereMark_of_inv hi).superset hx) y (hu ▸ mem_univ y) v
    rw [h0, hD.sphere_weight_sphere hi hc, mul_one]
    change ∏ i : {i : β.dom.PieceIdx // i ≠ sphereIdx h}, compVal 𝒟 h ht e i.1 = (∏ j : {j : (Building.part hW.left).dom.PieceIdx // j ≠ sphereIdx h₁}, compVal 𝒟 h₁ (Nat.sub_self _) (resPart hW.left e) j.1) * ∏ j : {j : (Building.part hW.right).dom.PieceIdx // j ≠ sphereIdx h₂}, compVal 𝒟 h₂ (Nat.sub_self _) (resPart hW.right e) j.1
    refine Eq.trans ?_ (congrArg₂ (· * ·) (prod_compVal_part h ht hW.left hW.mark_left h₁ (Nat.sub_self _) e) (prod_compVal_part h ht hW.right hW.mark_right h₂ (Nat.sub_self _) e)).symm
    rw [← Finset.prod_union]
    · rw [← Finset.prod_subtype (p := fun i => i ≠ sphereIdx h) (Finset.univ.filter fun i => i ≠ sphereIdx h) (fun i => by simp) (compVal 𝒟 h ht e)]
      refine Finset.prod_congr (Finset.ext fun i => ?_) fun _ _ => rfl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, ← and_or_left]
      refine ⟨fun h1 => ⟨h1, ?_⟩, fun h1 => h1.1⟩
      obtain ⟨x, rfl⟩ := β.exists_pieceOf i
      rcases hW.union.superset (mem_univ x) with hx | hx
      · exact .inl fun y hy => NodedSurface.mem_of_pieceOf_eq hW.left.clopen (node_of_isPart ht hW.left) (Eq.symm hy) hx
      · exact .inr fun y hy => NodedSurface.mem_of_pieceOf_eq hW.right.clopen (node_of_isPart ht hW.right) (Eq.symm hy) hx
    · refine Finset.disjoint_left.2 fun i a b => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at a b
      obtain ⟨x, rfl⟩ := β.exists_pieceOf i
      exact a.1 (hW.inter.subset ⟨a.2 rfl, b.2 rfl⟩)
  · rw [if_neg he, if_neg he, zero_mul, zero_mul]

include hD hI in
/-- **The value at the buildings near `b₁ ⊔ b₂ ⊔ c` is the product of the values at the three parts**, for all coverings by parts which are near `b₁ ⊔ c`, `b₂ ⊔ c` and `c`. -/
theorem sphere_splitsNear {h : β.IsMarked} (ht : β.data.top = 0) {W₁ W₂ : Set β.dom.S} (hW : β.IsSplit h W₁ W₂) (hβ : IsSolutionFor (unionU (sphereData 𝒟)) (unionΛ (sphereData 𝒟)) β) :
    SplitsNear (unionΛ (sphereData 𝒟)) hW.left hW.right (hW.isPart_inter ht) := by
  have hS := fun b hb => (hI b hb).sols
  obtain ⟨g₁, g₂⟩ := (hD.sphere_parts_iff hI ht hW).1 hβ
  have g₃ := hD.sphere_inter hI ht hW hβ
  obtain ⟨N, a1, a2, a3, a4⟩ := hD.exists_nhds_sphere_product hI hβ ht
  obtain ⟨N₁, b1, b2, b3, b4⟩ := hD.exists_nhds_sphere_product hI g₁ (Nat.sub_self _)
  obtain ⟨N₂, c1, c2, c3, c4⟩ := hD.exists_nhds_sphere_product hI g₂ (Nat.sub_self _)
  have hi : (Building.part (hW.isPart_inter ht)).inv = sphereInv := by
    refine (BuildingData.inv_restrict (hW.isPart_inter ht) le_rfl (δ.δ 0).pos).trans ?_
    rw [hW.inter]; exact slab_sphereIdx h ht
  refine ⟨N ∩ {z | SFT.floors δ z ≤ 0}, N₁, N₂, (𝒟 (.block, (Building.part (hW.isPart_inter ht)).cls)).U, ⟨a1.inter (isOpen_floors_le 0), a2, (floors_buildingClass β).trans_le ht.le⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨hD.isOpen_block _, (hD.isSolutionFor_sphere_iff.1 g₃).1⟩, fun γ V₁ V₂ h₁ h₂ hc hu m m₁ m₂ m₃ e => ?_⟩
  have hγ := (hD.isMarked_of_mem (a3 m.1)).1
  have ht' : γ.data.top = 0 := Nat.le_zero.1 ((floors_buildingClass γ).symm.trans_le m.2)
  have hi' : (Building.part hc).inv = sphereInv := by rw [← Building.inv_cls, (hD.isMarked_of_mem m₃).2, Building.inv_cls, hi]
  have hV := Building.isSplit_of_inv hγ ht' h₁ h₂ hu hc hi'
  have k₁ := isMarked_part hγ ht' h₁ hV.mark_left
  have k₂ := isMarked_part hγ ht' h₂ hV.mark_right
  exact hD.sphere_value_eq ht' hV k₁ k₂ (mem_iUnion.2 ⟨_, m₃⟩) (a4 γ hγ ht' m.1) (b4 _ k₁ (Nat.sub_self _) m₁) (c4 _ k₂ (Nat.sub_self _) m₂) e

include hD hI in
/-- **The solutions and their weights do not depend on the value of the constant sphere.** -/
theorem sphere_free (h : β.IsMarked) (hβ : IsSolutionFor (unionU (sphereData 𝒟)) (unionΛ (sphereData 𝒟)) β) (q : Q) :
    IsSolutionFor (unionU (sphereData 𝒟)) (unionΛ (sphereData 𝒟)) (β.setSphere h q) ∧ unionΛ (sphereData 𝒟) (formClass (β.setSphere h q) (β.setSphere h q).cr) = unionΛ (sphereData 𝒟) (formClass β β.cr) := by
  let _ := markedDataKeys δ
  have hs := hD.isSolutionFor_sphere_iff.1 hβ
  have hb := hD.not_empty hs
  have hU : (𝒟 (.block, β.cls)).U ⊆ (𝒟 (.block, β.cls)).Up := (hD.data.good _ hb).sub
  have h1 := ((hI _ hb).free.mem_sols_setSphere (hD.vanish _) hU h q).1 hs
  refine ⟨hD.isSolutionFor_sphere_iff.2 (by rw [cls_setSphere]; exact h1.2), ?_⟩
  rw [unionΛ_formClass, unionΛ_formClass, cls_setSphere, ← setSphereForm_cr h]
  have h7 := (hI _ hb).free.value (formClass β β.cr) (hU hs.1) q
  rwa [viaSphere_formClass h, if_pos h1.1] at h7

include hD hI in
/-- **The data of the recursion give a perturbation which is a product over the parts** and does not depend on the value of the sphere. -/
theorem unionPerturbation : UnionPerturbation (unionU (sphereData 𝒟)) (unionΛ (sphereData 𝒟)) where
  parts := hD.sphere_parts_iff hI
  inter := hD.sphere_inter hI
  near := hD.sphere_splitsNear hI
  free := hD.sphere_free hI

end MarkedData

end SFT
