import SFT.Lift.OpenSupport
import Polyfold.Chapter9.StokesLocalPartitions

/-!
# Stokes' theorem over an open part in every dimension, with the boundary as a sum over faces

HWZ, *Polyfold and Fredholm Theory* (2021), Definitions 9.3.2, 9.3.6, 9.3.8, Theorems 9.5.14–9.5.17 and Remark 9.5.19; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 15, 16.

Let `Θ`, `T` be data over the open saturated set `V` of objects of an ep-groupoid (`TameOrientedOver`), of dimension `m + 1` with `m ≥ 1` and with `|V ∩ supp Θ|` compact. Dimension one is `TameOrientedOver.stokes_dim1`.

* **`TameOrientedOver.boundaryMeasure`**: for a form `ω` of degree `m` on `X`, the signed measure `μ_ω` of Theorem 9.5.15 on the boundary `∂S` of the support `S = |V ∩ supp Θ|`, and
  **`TameOrientedOver.stokes`**: `∫_S dω = μ_ω(∂S)`;
* **`TameOrientedOver.boundaryMeasure_eq_sum`**: the local formula, `μ_ω(K) = (1/#G_x) ∑ᵢ σᵢ ∫ ω` over the parts above `K` of the sheets `∂₁Mᵢ`, for a measurable `K ⊆ ∂S` over the domain `U` of an oriented tame structure `(Mᵢ, σᵢ, oᵢ)` at `x`. Here `∂₁Mᵢ` is the set of the
  points of `Mᵢ` with degeneracy index one, with the boundary orientation of Definition 9.3.8;
* `TameOrientedOver.IsTransversal`: the branches have degeneracy index one only at points where the ambient space has. This holds for solutions in general position;
* **`TameOrientedOver.boundaryMeasure_corners`**: the corners, that is the points of `∂S` with `d ≠ 1`, have measure zero;
* `TameOrientedOver.face ℓ l`: the points of `∂S` with `d = 1` and label `l`, for an invariant function `ℓ` which is locally constant on the boundary points with `d = 1` (`IsFaceLabel`). The faces are measurable (`measurableSet_face`) and disjoint, and
* **`TameOrientedOver.stokes_faces`**: `∫_S dω = ∑_l μ_ω(face l)`, if finitely many labels occur.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace MeasureTheory

noncomputable section

universe u v

namespace Polyfold.EP

open EpGroupoid MPolyfold

variable (A : EP.{u}) {m : ℕ} {V : Set A.Obj} {Θ : A.Obj → ℚ} {T : A.Obj → A.X.PObj.OrTangent →₀ ℚ}

/-- **The boundary of the support of `1_V Θ`** in the orbit space. -/
abbrev bdOver (V : Set A.Obj) (Θ : A.Obj → ℚ) : Set A.X.OrbitSpace := A.X.orbitSupp (A.X.boundaryTheta (V.indicator Θ))

/-- The measurable sets of the boundary (Theorem 9.5.15). They contain the Borel sets. -/
abbrev bdSigma (m : ℕ) (V : Set A.Obj) (Θ : A.Obj → ℚ) : MeasurableSpace (A.bdOver V Θ) := A.X.lebesgueSigmaBoundaryH (m + 1) (V.indicator Θ)

/-- **The boundary measure `μ_ω` over the part `V`.** -/
def _root_.Polyfold.EpGroupoid.TameOrientedOver.boundaryMeasure (h : A.X.TameOrientedOver (m + 1) V Θ T) (hm : 0 < m) (hc : IsCompact (A.X.π '' (V ∩ supp Θ))) (ω : A.epFormsInfty m) : @SignedMeasure (A.bdOver V Θ) (A.bdSigma m V Θ) :=
  A.boundaryMeasure hm (h.isBranched hc) (h.isCompactBranched hc) h.isOrientation h.exists_represents ω

variable (h : A.X.TameOrientedOver (m + 1) V Θ T) (hm : 0 < m) (hc : IsCompact (A.X.π '' (V ∩ supp Θ)))

/-- **Stokes' theorem over the open part `V`, in dimension `m + 1 ≥ 2`**: `∫_S dω = μ_ω(∂S)`. -/
theorem _root_.Polyfold.EpGroupoid.TameOrientedOver.stokes (ω : A.epFormsInfty m) :
    (A.epFormsInftyEval (m + 1)).tameBranchedIntegral (Nat.succ_pos m) (h.isBranched hc) (h.isCompactBranched hc) h.isOrientation h.exists_represents (A.epFormsInftyD m ω) = h.boundaryMeasure A hm hc ω univ :=
  A.theorem_9_5_17_all hm _ _ _ _ ω

/-- **The local formula of the boundary measure**, as a sum over all sheets of the structure. -/
theorem _root_.Polyfold.EpGroupoid.TameOrientedOver.boundaryMeasure_eq_sum (ω : A.epFormsInfty m) {x : A.Obj} (hx : x ∈ supp (A.X.boundaryTheta (V.indicator Θ))) (C : A.X.OrientedTameStructure (m + 1) (V.indicator Θ) x)
    (hC : C.Represents (extT V Θ T)) {K : Set (A.bdOver V Θ)} (hK : MeasurableSet[A.bdSigma m V Θ] K) (hKU : Subtype.val '' K ⊆ A.X.π '' C.U) :
    h.boundaryMeasure A hm hc ω K = (Nat.card (A.X.Isotropy x) : ℝ)⁻¹ * ∑ i, (C.σ i : ℝ) * (A.epFormsInftyEval m).msInteg ω (C.boundarySheet i) (C.boundaryOrient i).tangent (A.X.π ⁻¹' (Subtype.val '' K) ∩ C.boundarySheet i) := by
  refine (A.boundaryMeasure_apply_all hm (h.isBranched hc) (h.isCompactBranched hc) h.isOrientation h.exists_represents ω x C hC hx K hK hKU).trans ?_
  congr 1
  refine sum_nonempty_eq C.boundarySheet (fun i => (C.σ i : ℝ) * (A.epFormsInftyEval m).msInteg ω (C.boundarySheet i) (C.boundaryOrient i).tangent (A.X.π ⁻¹' (Subtype.val '' K) ∩ C.boundarySheet i)) fun i hi => ?_
  rw [FormEval.msInteg_of_inter_eq_empty ω _ (by simp only [not_nonempty_iff_eq_empty.1 hi, inter_empty]), mul_zero]

/-- **A measurable set over which no boundary sheet has points has measure zero.** -/
theorem _root_.Polyfold.EpGroupoid.TameOrientedOver.boundaryMeasure_eq_zero (ω : A.epFormsInfty m) {D : Set (A.bdOver V Θ)} (hD : MeasurableSet[A.bdSigma m V Θ] D)
    (h0 : ∀ (x : A.Obj) (C : A.X.OrientedTameStructure (m + 1) (V.indicator Θ) x), C.Represents (extT V Θ T) → ∀ i, ∀ y ∈ C.boundarySheet i, A.X.π y ∉ Subtype.val '' D) :
    h.boundaryMeasure A hm hc ω D = 0 := by
  let _ : MeasurableSpace (A.bdOver V Θ) := A.bdSigma m V Θ
  have : CompactSpace (A.bdOver V Θ) := isCompact_iff_compactSpace.1 (isCompact_orbitSupp_boundaryTheta (h.isBranched hc) (hasIndependentTangentSums _) (h.isCompactBranched hc))
  let J := {j : Σ x, A.X.OrientedTameStructure (m + 1) (V.indicator Θ) x // j.1 ∈ supp (A.X.boundaryTheta (V.indicator Θ)) ∧ j.2.Represents (extT V Θ T)}
  let O : J → Set (A.bdOver V Θ) := fun j => Subtype.val ⁻¹' (A.X.π '' j.1.2.U)
  have hO : ∀ j, IsOpen (O j) := fun j => (A.X.proposition_7_1_8 _ j.1.2.isOpen_U).preimage continuous_subtype_val
  have hcov : ⋃ j, O j = univ := eq_univ_of_forall fun q => by
    obtain ⟨y, hy, hyq⟩ := q.2
    obtain ⟨C, hC⟩ := h.exists_represents y (supp_boundaryTheta_subset _ hy).2
    exact mem_iUnion.2 ⟨⟨⟨y, C⟩, hy, hC⟩, y, C.mem_U, hyq⟩
  have h1 : (h.boundaryMeasure A hm hc ω).restrict D = 0 := signedMeasure_eq_zero_of_openCover (borel_le_lebesgueSigmaBoundaryH (m + 1) _) O hO hcov _ fun j K hK hKO => by
    rw [VectorMeasure.restrict_apply _ hD hK, h.boundaryMeasure_eq_sum A hm hc ω j.2.1 j.1.2 j.2.2 (hK.inter hD) (by rintro _ ⟨q, hq, rfl⟩; exact hKO hq.1), Finset.sum_eq_zero fun i _ => ?_, mul_zero]
    rw [FormEval.msInteg_of_inter_eq_empty ω _ ?_, mul_zero]
    refine eq_empty_of_forall_notMem fun y hy => ?_
    exact h0 j.1.1 j.1.2 j.2.2 i y hy.1.2 (image_mono inter_subset_right hy.1.1)
  simpa using congrArg (fun ν : SignedMeasure (A.bdOver V Θ) => ν univ) h1

/-! ## Corners -/

/-- **The branches are transversal to the boundary stratum**: at a point of `V ∩ supp Θ` where a term of `T` has reduced codimension one the degeneracy index of the ambient space is one. -/
def IsTransversal (V : Set A.Obj) (Θ : A.Obj → ℚ) (T : A.Obj → A.X.PObj.OrTangent →₀ ℚ) : Prop :=
  ∀ y ∈ V ∩ supp Θ, y ∈ A.X.PObj.smoothSet → ∀ g ∈ (T y).support, A.X.PObj.HasReducedCodim y 1 g → A.X.PObj.degIndex y = 1

/-- The points of the boundary sheets have degeneracy index one. -/
theorem IsTransversal.degIndex_eq_one (ht : A.IsTransversal V Θ T) {n : ℕ} {x : A.Obj} {C : A.X.OrientedTameStructure (n + 1) (V.indicator Θ) x} (hC : C.Represents (extT V Θ T)) {i : C.ι} {y : A.Obj} (hy : y ∈ C.boundarySheet i) : A.X.PObj.degIndex y = 1 := by
  classical
  have hyM := C.boundarySheet_subset i hy
  have hyU := C.subset_U i hyM
  have hys := (C.isSmoothSubmanifold i).subset_smoothSet hyM
  have hyS : y ∈ V ∩ supp Θ := by
    rw [← supp_indicator]
    exact (LocalBranchingStructure.mem_supp_iff C.toLocalBranchingStructure hyU).2 ⟨i, hyM⟩
  have hT : T y = ∑ j with y ∈ C.M j, Finsupp.single ((C.orient j).tangent y) (C.σ j) := by
    refine Eq.trans ?_ (hC y hyU hys)
    rw [extT, indicator_of_mem hyS]
  refine ht y hyS hys ((C.orient i).tangent y) ?_ (((C.orient i).hasReducedCodim_iff_mem_boundaryStratum hyM).2 hy)
  rw [Finsupp.mem_support_iff, hT, Finsupp.finsetSum_apply]
  refine (Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hyM⟩, ?_⟩).ne'
  · rw [Finsupp.single_apply]
    split_ifs
    exacts [(C.σ_pos j).le, le_rfl]
  · rw [Finsupp.single_eq_same]
    exact C.σ_pos i

variable {A} in
/-- The degeneracy index is constant on the orbits. -/
theorem degIndex_eq_of_π {y z : A.Obj} (hyz : A.X.π y = A.X.π z) : A.X.PObj.degIndex y = A.X.PObj.degIndex z := by
  obtain ⟨φ, rfl, rfl⟩ := A.X.π_eq_π_iff.1 hyz
  rw [← A.X.degIndex_src, A.X.degIndex_tgt]

/-- The orbits with `d ≥ k` are a closed set. -/
theorem isClosed_deg (k : ℕ) : IsClosed (A.X.π '' {y | k ≤ A.X.PObj.degIndex y}) :=
  isClosed_π_image (A.X.PObj.isClosed_setOf_le_degIndex k) (A.X.isSaturated_iff.2 fun φ hφ => by
    change k ≤ _
    rw [← A.X.degIndex_tgt, A.X.degIndex_src]; exact hφ)

/-- **The regular part of the boundary**: the points of `∂S` with `d = 1`. -/
def regBd (V : Set A.Obj) (Θ : A.Obj → ℚ) : Set (A.bdOver V Θ) := {q | ∃ y, A.X.π y = q ∧ A.X.PObj.degIndex y = 1}

theorem isBorel_regBd : MeasurableSet[borel _] (A.regBd V Θ) := by
  let _ : MeasurableSpace (A.bdOver V Θ) := borel _
  have : BorelSpace (A.bdOver V Θ) := ⟨rfl⟩
  have h1 : A.regBd V Θ = (Subtype.val ⁻¹' (A.X.π '' {y | 1 ≤ A.X.PObj.degIndex y})) \ (Subtype.val ⁻¹' (A.X.π '' {y | 2 ≤ A.X.PObj.degIndex y})) := by
    ext q
    constructor
    · rintro ⟨y, hy, hd⟩
      refine ⟨⟨y, hd.ge, hy⟩, fun ⟨z, hz, hzq⟩ => ?_⟩
      have h2 : 2 ≤ A.X.PObj.degIndex z := hz
      rw [degIndex_eq_of_π (hzq.trans hy.symm), hd] at h2
      omega
    · rintro ⟨⟨y, hy, hyq⟩, h2⟩
      have h3 : ¬ 2 ≤ A.X.PObj.degIndex y := fun h3 => h2 ⟨y, h3, hyq⟩
      have h4 : 1 ≤ A.X.PObj.degIndex y := hy
      exact ⟨y, hyq, by omega⟩
  rw [h1]
  exact ((A.isClosed_deg 1).preimage continuous_subtype_val).measurableSet.diff ((A.isClosed_deg 2).preimage continuous_subtype_val).measurableSet

/-- **The corners have measure zero.** -/
theorem _root_.Polyfold.EpGroupoid.TameOrientedOver.boundaryMeasure_corners (ht : A.IsTransversal V Θ T) (ω : A.epFormsInfty m) {D : Set (A.bdOver V Θ)} (hD : MeasurableSet[A.bdSigma m V Θ] D) (hd : Disjoint D (A.regBd V Θ)) :
    h.boundaryMeasure A hm hc ω D = 0 :=
  h.boundaryMeasure_eq_zero A hm hc ω hD fun _ _ hC _ y hy ⟨_, hq, hqy⟩ => disjoint_left.1 hd hq ⟨y, hqy.symm, ht.degIndex_eq_one A hC hy⟩

/-! ## Faces -/

variable {L : Type v}

/-- **A label of the faces**: a function which is constant on the orbits, and locally constant on the points of the boundary with degeneracy index one. -/
structure IsFaceLabel (V : Set A.Obj) (Θ : A.Obj → ℚ) (ℓ : A.Obj → L) : Prop where
  invariant : ∀ φ : A.Mor, ℓ (A.X.src φ) = ℓ (A.X.tgt φ)
  locConst : ∀ y ∈ supp (A.X.boundaryTheta (V.indicator Θ)), A.X.PObj.degIndex y = 1 → ∀ᶠ z in 𝓝 y, z ∈ supp (A.X.boundaryTheta (V.indicator Θ)) → A.X.PObj.degIndex z = 1 → ℓ z = ℓ y

/-- **The face with the label `l`**: the points of `∂S` with `d = 1` and label `l`. -/
def face (V : Set A.Obj) (Θ : A.Obj → ℚ) (ℓ : A.Obj → L) (l : L) : Set (A.bdOver V Θ) := {q | ∃ y, A.X.π y = q ∧ A.X.PObj.degIndex y = 1 ∧ ℓ y = l}

variable {A} {ℓ : A.Obj → L}

theorem IsFaceLabel.eq_of_π (hℓ : A.IsFaceLabel V Θ ℓ) {y z : A.Obj} (hyz : A.X.π y = A.X.π z) : ℓ y = ℓ z := by
  obtain ⟨φ, rfl, rfl⟩ := A.X.π_eq_π_iff.1 hyz
  exact hℓ.invariant φ

theorem face_subset (l : L) : A.face V Θ ℓ l ⊆ A.regBd V Θ := fun _ ⟨y, h1, h2, _⟩ => ⟨y, h1, h2⟩

theorem IsFaceLabel.disjoint (hℓ : A.IsFaceLabel V Θ ℓ) {l l' : L} (hl : l ≠ l') : Disjoint (A.face V Θ ℓ l) (A.face V Θ ℓ l') :=
  disjoint_left.2 fun _ ⟨_, h1, _, h3⟩ ⟨_, h1', _, h3'⟩ => hl (h3.symm.trans ((hℓ.eq_of_π (h1.trans h1'.symm)).trans h3'))

include h hc in
/-- A face is the intersection of the regular part with an open set. -/
theorem IsFaceLabel.exists_open (hℓ : A.IsFaceLabel V Θ ℓ) (l : L) : ∃ O : Set (A.bdOver V Θ), IsOpen O ∧ A.face V Θ ℓ l = O ∩ A.regBd V Θ := by
  have hsupp : ∀ {y : A.Obj} (q : A.bdOver V Θ), A.X.π y = q → y ∈ supp (A.X.boundaryTheta (V.indicator Θ)) := fun q hy => by
    obtain ⟨z, hz, hzq⟩ := q.2
    exact mem_supp_boundaryTheta_of_π_eq (h.isBranched hc) (hzq.trans hy.symm) hz
  have key : ∀ q ∈ A.face V Θ ℓ l, ∃ O : Set (A.bdOver V Θ), IsOpen O ∧ q ∈ O ∧ O ∩ A.regBd V Θ ⊆ A.face V Θ ℓ l := by
    rintro q ⟨y, hy, hd, rfl⟩
    obtain ⟨U, hU, hUo, hyU⟩ := eventually_nhds_iff.1 (hℓ.locConst y (hsupp q hy) hd)
    refine ⟨Subtype.val ⁻¹' (A.X.π '' U), (A.X.proposition_7_1_8 _ hUo).preimage continuous_subtype_val, ⟨y, hyU, hy⟩, ?_⟩
    rintro p ⟨⟨z, hz, hzp⟩, w, hw, hwd⟩
    have hzd : A.X.PObj.degIndex z = 1 := (degIndex_eq_of_π (hzp.trans hw.symm)).trans hwd
    exact ⟨z, hzp, hzd, hU z hz (hsupp p hzp) hzd⟩
  choose! O h1 h2 h3 using key
  refine ⟨⋃ q ∈ A.face V Θ ℓ l, O q, isOpen_biUnion h1, subset_antisymm (fun q hq => ⟨mem_biUnion hq (h2 q hq), face_subset l hq⟩) ?_⟩
  rintro p ⟨hp, hr⟩
  obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 hp
  exact h3 q hq ⟨hpq, hr⟩

include h hc in
/-- **The faces are Borel sets of the boundary.** -/
theorem IsFaceLabel.measurableSet_face (hℓ : A.IsFaceLabel V Θ ℓ) (l : L) : MeasurableSet[A.bdSigma m V Θ] (A.face V Θ ℓ l) := by
  obtain ⟨O, hO, h1⟩ := hℓ.exists_open h hc l
  rw [h1]
  refine borel_le_lebesgueSigmaBoundaryH (m + 1) _ _ ?_
  let _ : MeasurableSpace (A.bdOver V Θ) := borel _
  have : BorelSpace (A.bdOver V Θ) := ⟨rfl⟩
  exact hO.measurableSet.inter A.isBorel_regBd

variable (A) in
/-- **The boundary measure is the sum over the faces**, if the labels of the boundary points with `d = 1` lie in the finite set `s`. -/
theorem _root_.Polyfold.EpGroupoid.TameOrientedOver.boundaryMeasure_univ_eq_sum (ht : A.IsTransversal V Θ T) (hℓ : A.IsFaceLabel V Θ ℓ) (s : Finset L) (hs : ∀ y ∈ supp (A.X.boundaryTheta (V.indicator Θ)), A.X.PObj.degIndex y = 1 → ℓ y ∈ s)
    (ω : A.epFormsInfty m) : h.boundaryMeasure A hm hc ω univ = ∑ l ∈ s, h.boundaryMeasure A hm hc ω (A.face V Θ ℓ l) := by
  classical
  let _ : MeasurableSpace (A.bdOver V Θ) := A.bdSigma m V Θ
  have hf : ∀ l, MeasurableSet (A.face V Θ ℓ l) := hℓ.measurableSet_face h hc
  have h1 : ∀ t : Finset L, h.boundaryMeasure A hm hc ω (⋃ l ∈ t, A.face V Θ ℓ l) = ∑ l ∈ t, h.boundaryMeasure A hm hc ω (A.face V Θ ℓ l) := fun t => by
    induction t using Finset.induction_on with
    | empty => simp
    | insert l t hl ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert hl, ← ih]
      refine VectorMeasure.of_union ?_ (hf l) (Finset.measurableSet_biUnion _ fun l _ => hf l)
      exact disjoint_iUnion₂_right.2 fun l' hl' => hℓ.disjoint fun e => hl (e ▸ hl')
  have hU : MeasurableSet (⋃ l ∈ s, A.face V Θ ℓ l) := Finset.measurableSet_biUnion _ fun l _ => hf l
  rw [← h1 s, ← union_compl_self (⋃ l ∈ s, A.face V Θ ℓ l), VectorMeasure.of_union disjoint_compl_right hU hU.compl, h.boundaryMeasure_corners A hm hc ht ω hU.compl, add_zero]
  refine disjoint_left.2 fun q hq ⟨y, hy, hd⟩ => hq ?_
  obtain ⟨z, hz, hzq⟩ := q.2
  exact mem_iUnion₂.2 ⟨ℓ y, hs y (mem_supp_boundaryTheta_of_π_eq (h.isBranched hc) (hzq.trans hy.symm) hz) hd, y, hy, hd, rfl⟩

variable (A) in
/-- **Stokes' theorem over the open part `V`, with the boundary as a sum over the faces.** -/
theorem _root_.Polyfold.EpGroupoid.TameOrientedOver.stokes_faces (ht : A.IsTransversal V Θ T) (hℓ : A.IsFaceLabel V Θ ℓ) (s : Finset L) (hs : ∀ y ∈ supp (A.X.boundaryTheta (V.indicator Θ)), A.X.PObj.degIndex y = 1 → ℓ y ∈ s) (ω : A.epFormsInfty m) :
    (A.epFormsInftyEval (m + 1)).tameBranchedIntegral (Nat.succ_pos m) (h.isBranched hc) (h.isCompactBranched hc) h.isOrientation h.exists_represents (A.epFormsInftyD m ω) = ∑ l ∈ s, h.boundaryMeasure A hm hc ω (A.face V Θ ℓ l) :=
  (h.stokes A hm hc ω).trans (h.boundaryMeasure_univ_eq_sum A hm hc ht hℓ s hs ω)

end Polyfold.EP
