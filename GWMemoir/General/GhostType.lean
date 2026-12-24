import GWMemoir.General.GhostSphere
import GWMemoir.General.GoodFamilyClass

/-!
# The type of the domains of holomorphic stable maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.4, 1.5 and Remark 4.10.  Let
`(S, j, M, D, u)` be a `J`-holomorphic stable map of arithmetic genus `g` with `m` marked points in the class `A`.
On a component which is a sphere with at most two special points the area is at least `ħ`, so there are at most
`ω(A) / ħ` of them.  As `∑_C (2 g(C) - 2 + #Σ_C) = 2 g - 2 + m`, the number of components and the number of nodal
pairs are bounded by a number which depends on `g`, `m` and `A` only.

## Main results

* `areaOn_univ_eq_sum`: the area is the sum of the areas of the components.
* `card_components_le`, `ncard_nodes_le`: the bounds in terms of the number of spheres with at most two special
  points.
* **`exists_type_bound`**: the bound for the numbers of components and of nodal pairs.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold Topology ContDiff ENNReal
open Set Filter MeasureTheory Metric Function Module

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q}

/-- **The area is the sum of the areas of the components.** -/
theorem areaOn_univ_eq_sum [Fintype (ConnectedComponents X.S)] {P : Finset X.S} {u : X.S → Q}
    (hu : PunctAdm E X P u) :
    areaOn X om u univ = ∑ C : ConnectedComponents X.S, X.area om u C.out := by
  classical
  have h0 := surfaceIntegral_finsetSum (X := X) Finset.univ
    (F := fun C : ConnectedComponents X.S =>
      (connectedComponent (C.out : X.S)).indicator (p1naPull X om u))
    fun C _ => hu.surfIntegrable_pull.indicator ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  refine Eq.trans ?_ h0
  rw [areaOn]
  congr 1
  funext y
  have hcomp : ∀ C : ConnectedComponents X.S,
      y ∈ connectedComponent (C.out : X.S) ↔ ConnectedComponents.mk y = C := fun C => by
    have hout : ConnectedComponents.mk (C.out : X.S) = C := Quotient.out_eq C
    rw [← ConnectedComponents.coe_eq_coe']
    constructor
    · intro h; rw [h]; exact hout
    · intro h; rw [h]; exact hout.symm
  rw [indicator_of_mem (mem_univ y), Finset.sum_eq_single (ConnectedComponents.mk y),
    indicator_of_mem ((hcomp _).2 rfl)]
  · intro C _ hC
    exact indicator_of_notMem (fun h => hC ((hcomp C).1 h).symm) _
  · exact fun h => absurd (Finset.mem_univ _) h

/-! ## The combinatorial bounds -/

section Count

variable [Fintype (ConnectedComponents X.S)]

open Classical in
/-- The components of genus zero with at most two special points. -/
def smallSpheres (X : NodalSurface m) [Fintype (ConnectedComponents X.S)] : Finset (ConnectedComponents X.S) :=
  Finset.univ.filter fun C => componentGenus X C = 0 ∧ (X.special ∩ connectedComponent (C.out : X.S)).ncard ≤ 2

lemma mem_smallSpheres {C : ConnectedComponents X.S} : C ∈ smallSpheres X ↔
    componentGenus X C = 0 ∧ (X.special ∩ connectedComponent (C.out : X.S)).ncard ≤ 2 := by
  simp [smallSpheres]

/-- The number of the components. -/
theorem card_components_le : (Fintype.card (ConnectedComponents X.S) : ℤ) ≤
    |2 * X.arithGenus - 2 + m| + 3 * (smallSpheres X).card + 1 := by
  classical
  by_cases ht : ∃ C : ConnectedComponents X.S, X.special ∩ connectedComponent (C.out : X.S) = ∅
  · obtain ⟨C, hC⟩ := ht
    have h1 : Fintype.card (ConnectedComponents X.S) ≤ 1 := Fintype.card_le_one_iff.2 fun a b => by
      obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe a
      obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe b
      rw [ConnectedComponents.coe_eq_coe, ← connectedComponent_eq (mem_component_of_no_special hC a),
        ← connectedComponent_eq (mem_component_of_no_special hC b)]
    have h2 := abs_nonneg (2 * X.arithGenus - 2 + m)
    have h3 : (Fintype.card (ConnectedComponents X.S) : ℤ) ≤ 1 := by exact_mod_cast h1
    have h4 : (0 : ℤ) ≤ (smallSpheres X).card := Int.natCast_nonneg _
    linarith
  · push Not at ht
    have h1 := sum_stability_numbers (X := X)
    have h2 : ∀ C : ConnectedComponents X.S, (1 - if C ∈ smallSpheres X then 3 else 0 : ℤ) ≤
        2 * (componentGenus X C : ℤ) - 2 + (X.special ∩ connectedComponent (C.out : X.S)).ncard := fun C => by
      have h3 : (X.special ∩ connectedComponent (C.out : X.S)).ncard ≠ 0 := fun h => by
        rw [ncard_eq_zero ((p1so_special_finite X).subset inter_subset_left)] at h
        exact (ht C).ne_empty h
      split_ifs with h4
      · omega
      · rw [mem_smallSpheres, not_and] at h4
        by_cases h5 : componentGenus X C = 0
        · have := h4 h5; omega
        · omega
    have h3 := Finset.sum_le_sum fun C (_ : C ∈ Finset.univ) => h2 C
    rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter] at h3
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h3
    have h4 := le_abs_self (2 * X.arithGenus - 2 + (m : ℤ))
    linarith

/-- The number of the nodal pairs. -/
theorem ncard_nodes_le : (X.nodes.ncard : ℤ) ≤ X.arithGenus - 1 + Fintype.card (ConnectedComponents X.S) := by
  have h2 : X.arithGenus = 1 + X.nodes.ncard + ∑ C : ConnectedComponents X.S, ((componentGenus X C : ℤ) - 1) := by
    rw [NodalSurface.arithGenus, finsum_eq_sum_of_fintype]; rfl
  have h3 : -(Fintype.card (ConnectedComponents X.S) : ℤ) ≤
      ∑ C : ConnectedComponents X.S, ((componentGenus X C : ℤ) - 1) := by
    have := Finset.sum_le_sum fun C (_ : C ∈ (Finset.univ : Finset (ConnectedComponents X.S))) =>
      (by omega : (-1 : ℤ) ≤ (componentGenus X C : ℤ) - 1)
    simpa using this
  linarith

end Count

/-! ## The bound for holomorphic stable maps -/

/-- **The type of the domains is bounded**: the numbers of the components and of the nodal pairs of the domains of
`J`-holomorphic stable maps of given arithmetic genus, number of marked points and class. -/
theorem exists_type_bound [CompactSpace Q] [T2Space Q] (hJ : IsTame om J) {δ : ℝ} (h0 : 0 < δ)
    (h1 : δ < 2 * Real.pi) (g : ℤ) (A : Module.Dual ℝ (DeRhamH2 E Q)) :
    ∃ N : ℕ, ∀ α : StableMap om m 3 δ, IsJHolMap J α.dom α.u → HasInvariants h0 h1 g A α →
      Nat.card (ConnectedComponents α.dom.S) ≤ N ∧ α.dom.nodes.ncard ≤ N ∧ α.dom.arithGenus ≤ N := by
  classical
  obtain ⟨ħ, hħ, hq⟩ := exists_area_quantum (m := m) (om := om) hJ
  set a : ℝ := A (deRhamClass om.toClosed) with ha
  set K : ℕ := ⌈a / ħ⌉₊ with hK
  refine ⟨(|2 * g - 2 + m| + 3 * K + 1 + |g|).toNat, fun α hα hI => ?_⟩
  have : Fintype (ConnectedComponents α.dom.S) := Fintype.ofFinite _
  -- the number of the small spheres
  have k1 : (smallSpheres α.dom).card ≤ K := by
    have e1 := areaOn_univ_eq_sum (om := om) (StableMap.punctAdm le_rfl h0 h1.le α)
    have e2 : areaOn α.dom om α.u univ = a := by
      rw [areaOn_univ_eq (StableMap.punctAdm le_rfl h0 h1.le α), ha, ← hI.2]; rfl
    have e3 : ∑ C ∈ smallSpheres α.dom, ħ ≤ ∑ C : ConnectedComponents α.dom.S, α.dom.area om α.u C.out := by
      refine (Finset.sum_le_sum fun C hC => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ (smallSpheres α.dom)) fun C _ _ => α.area_nonneg C.out)
      obtain ⟨c1, c2⟩ := mem_smallSpheres.1 hC
      have c3 := simplyConnected_of_genusOf_eq_zero (X := α.dom) c1
      exact hq _ _ hα _ c3 (α.stable _ (Or.inl ⟨c3, c2⟩))
    rw [← e1, e2, Finset.sum_const, nsmul_eq_mul] at e3
    have e4 : ((smallSpheres α.dom).card : ℝ) ≤ a / ħ := (le_div_iff₀ hħ).2 e3
    exact_mod_cast e4.trans (Nat.le_ceil _)
  have k2 := card_components_le (X := α.dom)
  have k3 := ncard_nodes_le (X := α.dom)
  rw [hI.1] at k2 k3 ⊢
  have k4 : ((smallSpheres α.dom).card : ℤ) ≤ K := by exact_mod_cast k1
  have k5 := le_abs_self g
  have k6 := abs_nonneg g
  have k7 := abs_nonneg (2 * g - 2 + m)
  rw [Nat.card_eq_fintype_card]
  refine ⟨?_, ?_, ?_⟩ <;> omega

end GWMemoir.General
