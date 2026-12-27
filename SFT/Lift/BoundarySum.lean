import SFT.Lift.OpenSupport

/-!
# The boundary integral in dimension one is a finite sum with signs

Let `Θ` be a tame compact branched ep⁺-subgroupoid of dimension one with an orientation `T` (HWZ, Definition 9.3.10, Theorems 9.5.15 and 9.5.17). The boundary measure of the
constant function `1` is the finite sum over the boundary points `z = |x|` of `Θ` of the numbers `♯G_x⁻¹ · ∑ q · (±1)`, where the inner sum is over the oriented points of `T_∂Θ(x)`, with
weight `q` and sign `±1`.

* `finite_orbitSupp_boundaryTheta`: there are finitely many boundary points;
* `boundaryCount T x`: the number `∑ q · (±1)` at `x`;
* `boundaryBranchedMeasureDim1_one_eq_sum`: the boundary measure of `1` is the sum of `♯G_x⁻¹ · boundaryCount T x`.
-/

universe u

open MeasureTheory Set Function Topology TopologicalSpace Module Submodule

noncomputable section

namespace Polyfold

open MPolyfold

namespace EpGroupoid

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {Θ : Obj → ℚ} {T : Obj → X.PObj.OrTangent →₀ ℚ}

/-- **The number of oriented boundary points at `x`**, counted with the weights and the signs of `T_∂Θ(x)`. -/
def boundaryCount (T : Obj → X.PObj.OrTangent →₀ ℚ) (x : Obj) : ℝ := (X.boundaryOrientation T x).sum fun g q => (q : ℝ) * frameSign g

namespace OrientedTameStructure

variable {x : Obj}

/-- In dimension one a point of `∂Mᵢ` lies in the boundary stratum. -/
theorem mem_boundarySheet_of_mem_submanifoldBoundary (C : X.OrientedTameStructure (0 + 1) Θ x) (i : C.ι) {y : Obj} (hy : y ∈ X.PObj.submanifoldBoundary (C.M i)) :
    y ∈ C.boundarySheet i := by
  obtain ⟨hA, hyM, h⟩ := hy
  refine (mem_boundaryStratum_iff_subDegIndex hA (C.hasTameInducedStructure i) hyM).2 (le_antisymm ?_ h)
  obtain ⟨c⟩ := X.PObj.nonempty_presentedChart y
  rw [subDegIndex_eq_quotDim_span hA (C.hasTameInducedStructure i) hyM c]
  obtain ⟨N, -, hN, hfin, hrank, -⟩ := ((C.orient i).isOrientedAt y hyM).chartData c
  rw [hN]
  exact (quotDim_le_finrank_of_eq_sup (N := N) (B := ⊥) le_rfl (by simp) bot_le).trans hrank.le

/-- Near `x` a point of `supp ∂Θ` lies in a boundary sheet. -/
theorem exists_mem_boundarySheet (C : X.OrientedTameStructure (0 + 1) Θ x) {y : Obj} (hyU : y ∈ C.U) (hy : y ∈ supp (X.boundaryTheta Θ)) : ∃ i, y ∈ C.boundarySheet i := by
  classical
  have h : 0 < X.boundaryTheta Θ y := hy
  rw [X.boundaryTheta_eq (hasIndependentTangentSums Θ) C.toLocalBranchingStructure hyU] at h
  by_contra hno
  push Not at hno
  refine h.ne' (Finset.sum_eq_zero fun i hi => ?_)
  exact absurd (C.mem_boundarySheet_of_mem_submanifoldBoundary i (Finset.mem_filter.1 hi).2) (hno i)

/-- There is a structure at `x` in which `x` is the only point of the boundary sheets. -/
theorem exists_boundarySheet_subset_singleton (C₀ : X.OrientedTameStructure (0 + 1) Θ x) (hC₀ : C₀.Represents T) :
    ∃ C : X.OrientedTameStructure (0 + 1) Θ x, C.Represents T ∧ ∀ i, C.boundarySheet i ⊆ {x} := by
  classical
  obtain ⟨C, hCT, hs, -, -, -⟩ := C₀.exists_boundarySheet_subsingleton hC₀
  have hfin : (⋃ i, C.boundarySheet i).Finite := finite_iUnion fun i => (hs i).finite
  have hfin' : ((⋃ i, C.boundarySheet i) \ {x}).Finite := hfin.subset sdiff_subset
  obtain ⟨C', hCT', hCW, -, -, V, hV, hM⟩ := C.exists_restrict_open hCT hfin'.isClosed.isOpen_compl (fun h => h.2 rfl)
  refine ⟨C', hCT', fun i y hy => ?_⟩
  obtain ⟨j, hj⟩ := hM i
  have h1 : y ∈ C.boundarySheet j := by
    have hy' : y ∈ X.PObj.boundaryStratum (C.M j ∩ V) := by rw [← hj]; exact hy
    exact (boundaryStratum_inter_subset hV hy').1
  by_contra hne
  exact hCW (C'.subset_U i (C'.boundarySheet_subset i hy)) ⟨mem_iUnion.2 ⟨j, h1⟩, hne⟩

end OrientedTameStructure

/-- **There are finitely many boundary points** (dimension one, compact support). -/
theorem finite_orbitSupp_boundaryTheta (hΘ : X.IsBranchedEpSubgroupoid Θ) (hcpt : X.IsCompactBranched Θ)
    (hloc : ∀ x ∈ supp Θ, ∃ C : X.OrientedTameStructure (0 + 1) Θ x, C.Represents T) : (X.orbitSupp (X.boundaryTheta Θ)).Finite := by
  have hc := isCompact_orbitSupp_boundaryTheta hΘ (hasIndependentTangentSums Θ) hcpt
  have hloc' : ∀ z ∈ X.orbitSupp (X.boundaryTheta Θ), ∃ U ∈ 𝓝 z, (U ∩ X.orbitSupp (X.boundaryTheta Θ)).Finite := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨C₀, hC₀⟩ := hloc x (supp_boundaryTheta_subset Θ hx).2
    obtain ⟨C, hCT, hC⟩ := C₀.exists_boundarySheet_subset_singleton hC₀
    refine ⟨X.π '' C.U, (X.proposition_7_1_8_isOpenQuotientMap.isOpenMap _ (C.U_eq ▸ C.rep.isOpen_U)).mem_nhds ⟨x, C.mem_U, rfl⟩, (finite_singleton (X.π x)).subset ?_⟩
    rintro _ ⟨⟨y, hyU, rfl⟩, ⟨y', hy', hyy⟩⟩
    obtain ⟨i, hi⟩ := C.exists_mem_boundarySheet hyU (mem_supp_boundaryTheta_of_π_eq hΘ hyy hy')
    rw [mem_singleton_iff, hC i hi]
  choose! U hU hUf using hloc'
  obtain ⟨t, htK, ht⟩ := hc.elim_nhds_subcover U hU
  refine (t.finite_toSet.biUnion fun z hz => hUf z (htK z hz)).subset fun z hz => ?_
  obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 (ht hz)
  exact mem_iUnion₂.2 ⟨w, hw, hzw, hz⟩

end EpGroupoid

namespace EP

open EpGroupoid

variable (A : EP.{u}) {Θ : A.Obj → ℚ} {T : A.Obj → A.X.PObj.OrTangent →₀ ℚ}

/-- **The boundary measure of `1` at one boundary point** `|x|`: it is `♯G_x⁻¹` times the number `boundaryCount T x`. -/
theorem boundaryBranchedMeasureDim1_one_singleton (hΘ : A.X.IsBranchedEpSubgroupoid Θ) (hcpt : A.X.IsCompactBranched Θ) (hT : A.X.IsOrientation Θ T)
    (hloc : ∀ x ∈ supp Θ, ∃ C : A.X.OrientedTameStructure (0 + 1) Θ x, C.Represents T) {x : A.Obj} (hx : x ∈ supp (A.X.boundaryTheta Θ)) :
    A.boundaryBranchedMeasureDim1 hΘ hcpt hT hloc (A.constFormInfty 1) {⟨A.X.π x, x, hx, rfl⟩} = (Nat.card (A.X.Isotropy x) : ℝ)⁻¹ * A.X.boundaryCount T x := by
  classical
  obtain ⟨C₀, hC₀⟩ := hloc x (supp_boundaryTheta_subset Θ hx).2
  obtain ⟨C, hCT, hC⟩ := C₀.exists_boundarySheet_subset_singleton hC₀
  have hxs : x ∈ A.X.PObj.smoothSet := hΘ.support_subset (supp_boundaryTheta_subset Θ hx).2
  have hm : MeasurableSet[borel (A.X.orbitSupp (A.X.boundaryTheta Θ))] {(⟨A.X.π x, x, hx, rfl⟩ : A.X.orbitSupp (A.X.boundaryTheta Θ))} :=
    MeasurableSpace.measurableSet_generateFrom isClosed_singleton.isOpen_compl |>.of_compl
  rw [A.boundaryBranchedMeasureDim1_apply_all hΘ hcpt hT hloc _ x C hCT hx _ (borel_le_lebesgueSigmaBoundaryH _ _ _ hm) (by rintro _ ⟨_, rfl, rfl⟩; exact ⟨x, C.mem_U, rfl⟩)]
  congr 1
  have hsub : ∀ i, (C.boundarySheet i).Subsingleton := fun i => subsingleton_singleton.anti (hC i)
  rw [A.sheetSum_finZeroFormIntegration_eq (C.boundaryFamily hΘ hCT).nonemptyPart fun i => hsub i.1, boundaryCount, C.boundaryOrientation_eq_sum hCT C.mem_U hxs,
    ← Finsupp.sum_finsetSum_index (fun _ => by simp) (fun _ _ _ => by push_cast; ring), OrientedSheetFamily.sheetSum]
  have key : ∀ i : {i : C.ι // (C.boundarySheet i).Nonempty}, x ∈ C.boundarySheet i.1 := fun i => by
    obtain ⟨y, hy⟩ := i.2
    exact (hC _ hy : y = x) ▸ hy
  have hx1 : x ∈ A.X.π ⁻¹' (Subtype.val '' {(⟨A.X.π x, x, hx, rfl⟩ : A.X.orbitSupp (A.X.boundaryTheta Θ))}) := ⟨_, rfl, rfl⟩
  refine (Finset.sum_congr rfl fun i _ => ?_ : _ = ∑ i : {i : C.ι // (C.boundarySheet i).Nonempty}, (C.σ i.1 : ℝ) * frameSign ((C.boundaryOrient i.1).tangent x)).trans ?_
  · change (C.σ i.1 : ℝ) * A.zeroFormIntegration.integ _ (C.boundarySheet i.1) (C.boundaryOrient i.1).tangent _ = _
    congr 1
    refine (pointInteg_of_mem (f := A.zeroFormEval (A.constFormInfty 1)) (hsub i.1) (p := x) (by exact ⟨⟨hx1, key i⟩, key i⟩)).trans ?_
    rw [A.zeroFormEval_constFormInfty 1 hxs, mul_one]
  · refine (Finset.sum_subtype _ (fun i => ?_) fun i => (C.σ i : ℝ) * frameSign ((C.boundaryOrient i).tangent x)).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    · rw [Finset.mem_filter]
      exact ⟨fun h => ⟨x, h.2⟩, fun h => ⟨Finset.mem_univ _, key ⟨i, h⟩⟩⟩
    · rw [Finsupp.sum_single_index (by simp)]

/-- **The boundary measure of `1` is a finite sum with signs**: it is the sum over the boundary points `z = |x_z|` of `♯G_{x_z}⁻¹ · boundaryCount T x_z`, for every choice of the
representatives `x_z`. The set of these points is finite (`finite_orbitSupp_boundaryTheta`). -/
theorem boundaryBranchedMeasureDim1_one_eq_sum (hΘ : A.X.IsBranchedEpSubgroupoid Θ) (hcpt : A.X.IsCompactBranched Θ) (hT : A.X.IsOrientation Θ T)
    (hloc : ∀ x ∈ supp Θ, ∃ C : A.X.OrientedTameStructure (0 + 1) Θ x, C.Represents T) (x : A.X.orbitSupp (A.X.boundaryTheta Θ) → A.Obj) (hx : ∀ z, A.X.π (x z) = z.1) :
    A.boundaryBranchedMeasureDim1 hΘ hcpt hT hloc (A.constFormInfty 1) univ = ∑ᶠ z, (Nat.card (A.X.Isotropy (x z)) : ℝ)⁻¹ * A.X.boundaryCount T (x z) := by
  classical
  have hfin := finite_orbitSupp_boundaryTheta hΘ hcpt hloc
  have : Finite (A.X.orbitSupp (A.X.boundaryTheta Θ)) := hfin
  have := Fintype.ofFinite (A.X.orbitSupp (A.X.boundaryTheta Θ))
  let := A.X.lebesgueSigmaBoundaryH (0 + 1) Θ
  have hm : ∀ z : A.X.orbitSupp (A.X.boundaryTheta Θ), MeasurableSet {z} := fun z =>
    borel_le_lebesgueSigmaBoundaryH _ _ _ (MeasurableSpace.measurableSet_generateFrom isClosed_singleton.isOpen_compl |>.of_compl)
  rw [finsum_eq_sum_of_fintype, ← biUnion_of_singleton (univ : Set (A.X.orbitSupp (A.X.boundaryTheta Θ))), biUnion_univ,
    VectorMeasure.of_disjoint_iUnion hm (fun _ _ h => by simpa [Function.onFun] using h), tsum_fintype]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hz : x z ∈ supp (A.X.boundaryTheta Θ) := by
    obtain ⟨y, hy, hyz⟩ := z.2
    exact mem_supp_boundaryTheta_of_π_eq hΘ (hyz.trans (hx z).symm) hy
  rw [← A.boundaryBranchedMeasureDim1_one_singleton hΘ hcpt hT hloc hz]
  congr 2
  exact Subtype.ext (hx z).symm

end EP

end Polyfold
