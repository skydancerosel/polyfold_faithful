import SFT.Building.PubFromOrdered
import SFT.Building.BreakingBuilding

/-!
# An ordered sequence of buildings which breaks

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory* (arXiv math/0308183), Section 7.3 and Theorem 10.1.

The hypotheses and the conclusion of `OrderedCompactness` for an example: the ellipsoid with weights `1` and `√2`, and the sequence of planes `brkBn` of `SFT.Building.BreakingSequence`, with the list of the one positive puncture. All members are stable connected
buildings of genus `0` without marked points, with one floor and with a common bound for the energy. The limit is a stable connected building of genus `0` with two floors, and the convergence respects the lists.

* `NodedSurface.genera_of_simplyConnected`: the genus of a connected noded surface whose components are spheres.
* **`exists_orderedBreaking`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SFT.Orbit SFT.Filler

noncomputable section

namespace SFT

/-- **The genus of a connected noded surface with simply connected components** is `1 + #(nodal pairs) - #(components)`. -/
theorem NodedSurface.genera_of_simplyConnected {X : NodedSurface} (x₀ : X.S) (h : ∀ x, X.pieceOf x = X.pieceOf x₀) (hs : ∀ x : X.S, SimplyConnectedSpace (connectedComponent x)) :
    X.genera = {1 + (X.nodes.ncard : ℤ) - Nat.card (ConnectedComponents X.S)} := by
  have h1 : X.genera.card = 1 := by
    rw [Building.genera_card, Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => ?_⟩, ⟨X.pieceOf x₀⟩⟩
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe b
    obtain ⟨a, rfl⟩ := Quot.exists_rep a
    obtain ⟨b, rfl⟩ := Quot.exists_rep b
    exact (h a).trans (h b).symm
  obtain ⟨Z, rfl⟩ := exists_ofNodal_eq h1
  have : Finite (ConnectedComponents Z.S) := finite_components (S := (NodedSurface.ofNodal Z).S)
  let _ := Fintype.ofFinite (ConnectedComponents Z.S)
  rw [genera_ofNodal, NodalSurface.arithGenus]
  have h2 : ∀ C : ConnectedComponents Z.S, ((NodalSurface.genusOf (connectedComponent C.out) ⟨C.out, mem_connectedComponent⟩ : ℤ) - 1) = -1 := fun C => by
    have h3 := NodedSurface.compWeight_of_simplyConnected (X := NodedSurface.ofNodal Z) (hs C.out)
    unfold compWeight at h3
    exact (neg_sub _ _).symm.trans (congrArg Neg.neg h3)
  rw [finsum_congr h2, finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_neg, nsmul_one, ← sub_eq_add_neg]
  rfl

namespace Ellipsoid

variable {b : ℝ}

theorem genera_brkZ : brkZ.genera = {0} := by
  have h : ∀ x y : brkZ.S, y ∈ connectedComponent x := fun x y => by
    obtain ⟨p, rfl⟩ := zp_surj x
    obtain ⟨q, rfl⟩ := zp_surj y
    have h1 : connectedComponent (zp p) = range (sp ()) := component_sp () p
    rw [h1]; exact ⟨q, rfl⟩
  have h2 : Nat.card (ConnectedComponents brkZ.S) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => ?_⟩, ⟨ConnectedComponents.mk (zp zeroS)⟩⟩
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe b
    exact ConnectedComponents.coe_eq_coe'.2 (h _ _)
  have hz : brkZ.nodes = ∅ := eq_empty_of_forall_notMem fun p hp => by
    obtain ⟨x, y⟩ := p
    exact (nodalPts_brkZ.subset ⟨_, hp, Sym2.mem_mk_left _ _⟩ : x ∈ (∅ : Set brkZ.S))
  rw [NodedSurface.genera_of_simplyConnected (X := brkZ) (zp zeroS) (fun x => ?_) fun x => simplyConnected_component x.1 x.2, h2, hz, ncard_empty]
  · norm_num
  · exact ConnectedComponents.coe_eq_coe'.2 ((isPreconnected_connectedComponent.image _ continuous_quot_mk.continuousOn).subset_connectedComponent (mem_image_of_mem _ (h x (zp zeroS))) (mem_image_of_mem _ (h x x)))

theorem genera_brkX : brkX.genera = {0} := by
  have hc : ∀ {x y : brkX.S}, y ∈ connectedComponent x → brkX.pieceOf y = brkX.pieceOf x := fun {x y} h =>
    ConnectedComponents.coe_eq_coe'.2 ((isPreconnected_connectedComponent.image _ continuous_quot_mk.continuousOn).subset_connectedComponent (mem_image_of_mem _ mem_connectedComponent) (mem_image_of_mem _ h))
  have hn : brkX.pieceOf (bp false inftyS) = brkX.pieceOf (bp true zeroS) := congrArg ConnectedComponents.mk (Quot.sound (mem_nodes.2 rfl))
  have h2 : Nat.card (ConnectedComponents brkX.S) = 2 := by
    rw [← Nat.card_eq_two_iff.2 ⟨false, true, Bool.false_ne_true, by ext i; cases i <;> simp⟩]
    refine (Nat.card_eq_of_bijective (fun i : Bool => ConnectedComponents.mk (bp i zeroS)) ⟨fun i j h => ?_, fun C => ?_⟩).symm
    · exact ((component_bp _ _ _ _).1 (ConnectedComponents.coe_eq_coe'.1 h)).symm
    · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
      obtain ⟨i, p, rfl⟩ := bp_surj x
      exact ⟨i, ConnectedComponents.coe_eq_coe'.2 ((component_bp _ _ _ _).2 rfl)⟩
  rw [NodedSurface.genera_of_simplyConnected (X := brkX) (bp true zeroS) (fun x => ?_) fun x => simplyConnected_component x.1 x.2, h2, show brkX.nodes = {s(bp false inftyS, bp true zeroS)} from rfl, ncard_singleton]
  · norm_num
  · obtain ⟨i, p, rfl⟩ := bp_surj x
    cases i
    · exact (hc ((component_bp _ _ inftyS p).2 rfl)).trans hn
    · exact hc ((component_bp _ _ zeroS p).2 rfl)

/-- The members of the sequence have a common bound for the energy. -/
theorem exists_energyLE_brkBn (hb : 1 ≤ b) (hb2 : b < 2) (hirr : Irrational b) : ∃ Λ : ℝ, ∀ ε : ℝ, 0 < ε → (brkBn hb ε).EnergyLE Λ := by
  obtain ⟨δ⟩ := exists_weightSequence (ellCJ hb) (isNondegenerate_ell hb hirr)
  obtain ⟨C, -, hC⟩ := exists_energyLE_bound (J := ellCJ hb) le_rfl δ
  set T := totalPeriod ({some (orb2 hb)} : Multiset (OrbitsStar (ellSH hb))) with hT
  refine ⟨T + T + C * T, fun ε hε => ?_⟩
  have h := isPubBuilding_brkBn hb hb2 hirr hε
  have h1 : labels (brkBn hb ε).pos (brkBn hb ε).orbit = {some (orb2 hb)} := (labels_singleton _ _).trans (congrArg _ (if_pos rfl))
  have h2 : labels (brkBn hb ε).neg (brkBn hb ε).orbit = 0 := labels_empty _
  have h3 := Building.totalPeriod_sub_eq_area rfl le_rfl (δ.δ 0).pos ⟨_, brkBn hb ε, h.isBuilding le_rfl δ⟩
  rw [← Building.totalArea_eq] at h3
  change totalPeriod (labels (brkBn hb ε).pos (brkBn hb ε).orbit) - totalPeriod (labels (brkBn hb ε).neg (brkBn hb ε).orbit) = brkZ.surfaceIntegral (pullOm (ellSH hb).om (brkBn hb ε).u) at h3
  rw [h1, h2] at h3
  have h4 := hC _ _ h T (by rw [← h3]; exact sub_le_self _ (totalPeriod_nonneg _))
  rwa [h1] at h4

/-- **The limit with its list.** -/
def ordB (hb : 1 ≤ b) (hb2 : b < 2) (hirr : Irrational b) : OrderedBuilding (ellSH hb) (ellCJ hb) where
  X := brkX
  B := brkB hb
  curve := (isPubBuilding_brkB hb hb2 hirr).isCurveBuilding
  marks := []
  negs := []
  poss := [bp true inftyS]
  nodup_marks := List.nodup_nil
  nodup_negs := List.nodup_nil
  nodup_poss := List.nodup_singleton _
  mem_marks _ := by simp [brkB]
  mem_negs _ := by simp [brkB]
  mem_poss _ := by simp [brkB]

/-- **The members of the sequence with their lists.** -/
def ordBn (hb : 1 ≤ b) (hb2 : b < 2) (hirr : Irrational b) (i : ℕ) : OrderedBuilding (ellSH hb) (ellCJ hb) where
  X := brkZ
  B := brkBn hb (eps i)
  curve := (isPubBuilding_brkBn hb hb2 hirr (eps_pos i)).isCurveBuilding
  marks := []
  negs := []
  poss := [zp inftyS]
  nodup_marks := List.nodup_nil
  nodup_negs := List.nodup_nil
  nodup_poss := List.nodup_singleton _
  mem_marks _ := by simp [brkBn]
  mem_negs _ := by simp [brkBn]
  mem_poss _ := by simp [brkBn]

/-- **A sequence of ordered buildings which breaks**, for the non-degenerate ellipsoid with weights `1` and `√2`: the members satisfy the hypotheses of `OrderedCompactness` and have height one, and the limit has height two. -/
theorem exists_orderedBreaking : ∃ (b : ℝ) (hb : 1 ≤ b) (Λ : ℝ) (F : ℕ → OrderedBuilding (ellSH hb) (ellCJ hb)) (F₀ : OrderedBuilding (ellSH hb) (ellCJ hb)), (ellSH hb).IsNondegenerate ∧
    (∀ i, (F i).HasSignature 0 0 ∧ (F i).B.EnergyLE Λ ∧ (F i).B.top = 0) ∧ F₀.HasSignature 0 0 ∧ F₀.B.top = 1 ∧ F₀.poss.length = 1 ∧ F₀.LimitOf F := by
  have h1 : 1 ≤ √2 := Real.one_le_sqrt.2 one_le_two
  have h2 : √2 < 2 := (Real.sqrt_lt' two_pos).2 (by norm_num)
  have h3 := irrational_sqrt_two
  obtain ⟨δ⟩ := exists_weightSequence (ellCJ h1) (isNondegenerate_ell h1 h3)
  obtain ⟨Λ, hΛ⟩ := exists_energyLE_brkBn h1 h2 h3
  have st : ∀ F : OrderedBuilding (ellSH h1) (ellCJ h1), F.B.IsPubBuilding (ellCJ h1) → F.IsStable := fun F hF => by
    have hs := (BuildingData.isPubBuilding_iff_stab le_rfl δ).1 hF
    exact ⟨hs.2.2, fun x a1 a2 => hs.2.1 x a2 a1⟩
  refine ⟨√2, h1, Λ, ordBn h1 h2 h3, ordB h1 h2 h3, isNondegenerate_ell h1 h3, fun i => ⟨⟨st _ (isPubBuilding_brkBn h1 h2 h3 (eps_pos i)), genera_brkZ, rfl⟩, hΛ _ (eps_pos i), rfl⟩,
    ⟨st _ (isPubBuilding_brkB h1 h2 h3), genera_brkX, rfl⟩, rfl, rfl, brkLim h1 h2, Eventually.of_forall fun i => ⟨rfl, rfl, ?_⟩⟩
  change [zp inftyS] = [brkPhi (eps i) (bp true inftyS)]
  have h4 : ({zp inftyS} : Set brkZ.S) = brkPhi (eps i) '' {bp true inftyS} := (pubMap_brk h1 (eps_pos i)).pos_eq
  rw [image_singleton, singleton_eq_singleton_iff] at h4
  rw [h4]

end Ellipsoid

end SFT
