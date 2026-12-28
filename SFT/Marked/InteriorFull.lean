import SFT.Marked.PartValue

/-!
# The boundary of the solutions is a null set

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 9.3.6, 9.4.7, Theorem 9.5.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2.

* `MPolyfold.isHNull_submanifoldBoundary`: the boundary of an `n`-dimensional sheet with tame induced structure has `n`-dimensional measure zero.
* `EpGroupoid.IsStrataTransversal`: the branches are transversal to all strata; then the points of a sheet with positive degeneracy index are boundary points of the sheet.
* **`TameOrientedOver.measure_eq_zero_of_degIndex`**: the solutions with positive degeneracy index have measure zero in the solutions of dimension `n > 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Topology Filter MeasureTheory

noncomputable section

universe u

namespace Polyfold.MPolyfold

section Corner

variable {Z : Type u} [TopologicalSpace Z] [T2Space Z] [ParacompactSpace Z] {Q : MPolyfold Z}

/-- **The boundary is a null set**: for `Q` with a corner structure of dimension `n`, the points with `d_Q ≥ 1` have `n`-dimensional measure zero. -/
theorem HasCornerStructureOfDim.isHNull_one_le_degIndex {n : ℕ} (hcs : Q.HasCornerStructureOfDim n) : Q.IsHNull n {z | 1 ≤ Q.degIndex z} := by
  refine isHNull_of_forall_exists_chart hcs.hasCornerStructure.isSmoothSubmanifold_univ (subset_univ _) fun z _ => ?_
  obtain ⟨κ, hzκ⟩ := hcs.exists_cornerCoords z
  refine ⟨κ.χ, κ.isChart, κ.s_subset hzκ, κ.s, κ.isOpen_s, hzκ, ?_⟩
  rw [← hNull_image_affine_iff κ.Ψ κ.c (Nat.cast_nonneg _)]
  have hU : HNull (n : ℝ) (⋃ i : Fin n, {v : Fin n → ℝ | v i = 0}) := hNull_iUnion fun i => by
    cases n with
    | zero => exact i.elim0
    | succ m => exact hNull_setOf_coord_eq_zero i
  refine hU.mono ?_
  rintro _ ⟨_, ⟨w, ⟨⟨hw1, hws⟩, -⟩, rfl⟩, rfl⟩
  have h2 : 0 < (Finset.univ.filter fun l => κ.coord w l = 0).card := by
    rw [← κ.degIndex_eq_card hws]; exact hw1
  obtain ⟨a, ha⟩ := Finset.card_pos.1 h2
  exact mem_iUnion.2 ⟨a, (Finset.mem_filter.1 ha).2⟩

end Corner

section Sheet

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X}

/-- **The boundary of a tame sheet is a null set of the sheet.** -/
theorem isHNull_submanifoldBoundary {M : Set X} {n : ℕ} (hM : P.IsSubmanifoldOfDim M n) (ht : P.HasTameInducedStructure M) : P.IsHNull n (P.submanifoldBoundary M) := by
  have := P.paracompactSpace_subtype M
  have hcs := hM.hasCornerStructureOfDim_of_hasTameInducedStructure ht
  refine (isHNull_iff_subPolyfold hM.1 (submanifoldBoundary_subset M) n).2 (hcs.isHNull_one_le_degIndex.mono ?_)
  rintro a ⟨_, _, ha⟩
  exact ha

end Sheet

end Polyfold.MPolyfold

namespace Polyfold.EpGroupoid

open MPolyfold

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {n : ℕ} {Θ : Obj → ℚ} {T : Obj → X.PObj.OrTangent →₀ ℚ} {V : Set Obj}

/-- **The branches are transversal to all strata**: the reduced codimension of a term of `T` at `y ∈ V ∩ supp Θ` is the degeneracy index of `y`. -/
def IsStrataTransversal (X : EpGroupoid Obj Mor) (V : Set Obj) (Θ : Obj → ℚ) (T : Obj → X.PObj.OrTangent →₀ ℚ) : Prop :=
  ∀ y ∈ V ∩ supp Θ, y ∈ X.PObj.smoothSet → ∀ g ∈ (T y).support, X.PObj.HasReducedCodim y (X.PObj.degIndex y) g

/-- A point of a sheet with positive degeneracy index is a boundary point of the sheet. -/
theorem IsStrataTransversal.mem_submanifoldBoundary (ht : X.IsStrataTransversal V Θ T) {x : Obj} {C : X.OrientedTameStructure n (V.indicator Θ) x} (hC : C.Represents (extT V Θ T)) {i : C.ι} {y : Obj} (hyM : y ∈ C.M i) (hd : 1 ≤ X.PObj.degIndex y) :
    y ∈ X.PObj.submanifoldBoundary (C.M i) := by
  classical
  have hyU := C.subset_U i hyM
  have hys := (C.isSmoothSubmanifold i).subset_smoothSet hyM
  have hyS : y ∈ V ∩ supp Θ := by
    rw [← supp_indicator]
    exact (LocalBranchingStructure.mem_supp_iff C.toLocalBranchingStructure hyU).2 ⟨i, hyM⟩
  have hT : T y = ∑ j with y ∈ C.M j, Finsupp.single ((C.orient j).tangent y) (C.σ j) := by
    refine Eq.trans ?_ (hC y hyU hys)
    rw [extT, indicator_of_mem hyS]
  have hg : (C.orient i).tangent y ∈ (T y).support := by
    rw [Finsupp.mem_support_iff, hT, Finsupp.finsetSum_apply]
    refine (Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hyM⟩, ?_⟩).ne'
    · rw [Finsupp.single_apply]
      split_ifs
      exacts [(C.σ_pos j).le, le_rfl]
    · rw [Finsupp.single_eq_same]
      exact C.σ_pos i
  obtain ⟨c⟩ := X.PObj.nonempty_presentedChart y
  rw [mem_submanifoldBoundary_iff_subDegIndex (C.isSmoothSubmanifold i) hyM, subDegIndex_eq_quotDim_span (C.isSmoothSubmanifold i) (C.hasTameInducedStructure i) hyM c]
  exact hd.trans (ht y hyS hys _ hg c).ge

/-- **The solutions with positive degeneracy index have measure zero** in the solutions of dimension `n > 0`. -/
theorem TameOrientedOver.measure_eq_zero_of_degIndex {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω] (F : X.FormEval n Ω) (hn : 0 < n) (h : X.TameOrientedOver n V Θ T) (hc : IsCompact (X.π '' (V ∩ supp Θ))) (ht : X.IsStrataTransversal V Θ T) (ω : Ω)
    {D : Set (X.orbitSupp (V.indicator Θ))} (hD : MeasurableSet[X.lebesgueSigma F.sheetNull (V.indicator Θ)] D) (hd : ∀ q ∈ D, ∀ y, X.π y = q.1 → 1 ≤ X.PObj.degIndex y) :
    branchedMeasure (F.sheetIntegration hn) (h.isBranched hc) (h.isCompactBranched hc) h.isOrientation (FormEval.hcov_of_tameOpen (FormEval.tameOpen X) h.exists_represents) ω D = 0 := by
  refine measure_eq_zero_of_integ_eq_zero (F.sheetIntegration hn) _ (fun x => (Nat.card (X.Isotropy x) : ℝ)⁻¹) (fun x C => (∀ i, C.M i ∈ F.sheets) ∧ C.Represents (extT V Θ T)) (h.isCompactBranched hc)
    (FormEval.hcov_of_tameOpen (FormEval.tameOpen X) h.exists_represents) (fun ω x C hC K hK hKU => branchedMeasure_apply _ _ _ _ _ ω C hC.1 hC.2 hK hKU) ω hD fun x C hC i A hA => ?_
  refine (F.sheetIntegration hn).integ_null ω _ (hC.1 i) _ A (fun y hy => (hA hy).1) ?_
  refine F.sheetNull_isNull_iff.2 ((isHNull_submanifoldBoundary (C.isSubmanifoldOfDim i) (C.hasTameInducedStructure i)).mono ?_)
  rintro y ⟨hy, hyM⟩
  obtain ⟨q, hq, hqy⟩ := (hA hy).2
  exact ht.mem_submanifoldBoundary hC.2 hyM (hd q hq y hqy.symm)

end Polyfold.EpGroupoid
