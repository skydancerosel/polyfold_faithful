import SFT.Marked.LocalProduct

/-!
# The measure of a class near one solution

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Theorems 9.5.4 and 15.4.1; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8 and 2.2.

Near a solution `x` the measure of a form `η` on the solutions is `1/#G_x` times a sum of integrals over oriented sheets. The sheets and their orientations need an orientation of `∂̄_J̃` near `x` only. It has to be continuous, but it need not be invariant under the morphisms. So the sum of the integrals is defined also if the curve has ends at bad orbits, where no invariant orientation exists.

* `IsContOver V o`: the orientation `o` is continuous over the open set `V`.
* **`ConsistentPerturbation.exists_localStructure`**: such an orientation gives oriented sheets of the solutions near each solution in `V`.
* `sheetValue C η K`: the sum of the integrals of `η` over the parts of the sheets over `K`; `localValue`: this for the structures of `exists_localStructure`; in the dimension `0` it is `ptValue`.
* **`ConsistentPerturbation.exists_localValue_eq`**: if there is an orientation over the part of the class which is equal to `o` near `x`, then `1/#Aut · localValue = partMeasure`, for small sets `K`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

/-! ## 1. The local formula of the measure -/

namespace Polyfold.EpGroupoid

universe u v

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {n : ℕ} {Θ : Obj → ℚ} {T : Obj → X.PObj.OrTangent →₀ ℚ} {V : Set Obj} {Ω : Type v} [AddCommGroup Ω] [Module ℝ Ω] (F : X.FormEval n Ω)

/-- **The local formula of the measure of a form** over the open part `V`: `1/#G_x` times the sum of the integrals over the parts of the sheets over `K`. -/
theorem TameOrientedOver.measure_eq_sum (hn : 0 < n) (h : X.TameOrientedOver n V Θ T) (hc : IsCompact (X.π '' (V ∩ supp Θ))) (η : Ω) {x : Obj} (C : X.OrientedTameStructure n (V.indicator Θ) x) (hS : ∀ i, C.M i ∈ F.sheets)
    (hCT : C.Represents (extT V Θ T)) {B : Set X.OrbitSpace} (hB : MeasurableSet[borel X.OrbitSpace] B) (hBU : B ⊆ X.π '' C.U) :
    branchedMeasure (F.sheetIntegration hn) (h.isBranched hc) (h.isCompactBranched hc) h.isOrientation (FormEval.hcov_of_tameOpen (FormEval.tameOpen X) h.exists_represents) η {q | q.1 ∈ B} =
      (Nat.card (X.Isotropy x) : ℝ)⁻¹ * ∑ i, (C.σ i : ℝ) * F.msInteg η (C.M i) (C.orient i).tangent (X.π ⁻¹' B ∩ C.M i) := by
  have hKm : MeasurableSet[X.lebesgueSigma F.sheetNull (V.indicator Θ)] {q : X.orbitSupp (V.indicator Θ) | q.1 ∈ B} := borel_le_borelNullSigma _ _ (continuous_subtype_val.borel_measurable hB)
  refine (branchedMeasure_apply _ _ _ _ _ η C hS hCT hKm (by rintro _ ⟨q, hq, rfl⟩; exact hBU hq)).trans (congrArg _ (Finset.sum_congr rfl fun i _ => congrArg _ ?_))
  have h1 : X.π ⁻¹' (Subtype.val '' {q : X.orbitSupp (V.indicator Θ) | q.1 ∈ B}) ∩ C.M i = X.π ⁻¹' B ∩ C.M i := by
    ext y
    refine and_congr_left fun hy => ⟨?_, fun h2 => ?_⟩
    · rintro ⟨q, hq, h2⟩
      change X.π y ∈ B
      rw [← h2]; exact hq
    · exact ⟨⟨X.π y, ⟨y, (LocalBranchingStructure.mem_supp_iff C.toLocalBranchingStructure (C.subset_U i hy)).2 ⟨i, hy⟩, rfl⟩⟩, h2, rfl⟩
  refine (congrArg _ h1).trans (FormEval.msInteg_eq_integ hn (hS i) (C.orient i) _ ?_).symm
  exact SheetNullSets.isMeasIn_inter_iff.2 (SheetNullSets.isMeasIn_of_borel (X.continuous_π.borel_measurable hB))

end Polyfold.EpGroupoid

namespace SFT

/-! ## 2. Oriented sheets near a solution -/

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {hn : 2 ≤ n} {hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions}

/-- The orientation `o` is continuous over the open set `V`. -/
def IsContOver (V : Set R.S.A.Obj) (o : PtOrientation R hn hR) : Prop :=
  (orLocalTransportLoc (isTame_rep R) (isTameFredholm_rep hn hR).2).IsContOn V fun y hy => orxLocEquiv (isTameFredholm_rep hn hR).2 (hasScPlusSectionsThrough_rep R) y hy (o y hy)

/-- The canonical orientation of the solutions for `o`. -/
abbrev canOr (Λ : FormSpace δ → ℚ≥0) (o : PtOrientation R hn hR) : R.S.A.Obj → R.S.A.X.PObj.OrTangent →₀ ℚ := canonicalOrientation (pullΛ R Λ) (isTameFredholm_rep hn hR).1.2 (hasScPlusSectionsThrough_rep R) o

/-- The integral of `η` over the parts over `K` of the sheets of a structure. -/
def sheetValue {m : ℕ} {Θ : R.S.A.Obj → ℚ} {x : R.S.A.Obj} (C : R.S.A.X.OrientedTameStructure m Θ x) (η : EpForm R m) (K : Set (BldSpace δ)) : ℝ :=
  ∑ i, (C.σ i : ℝ) * (R.S.A.baseEP.epFormsInftyEval m).msInteg (R.S.A.baseEP.epFormsInftyOf m 0 η) (C.M i) (C.orient i).tangent (R.g ⁻¹' K ∩ C.M i)

/-- The structures which are used: the domain lies in `V`, the sheets lie in one chart each, and the orientations are those given by `o`. -/
structure IsLocalStructure (Λ : FormSpace δ → ℚ≥0) (o : PtOrientation R hn hR) (V W : Set R.S.A.Obj) {m : ℕ} {x : R.S.A.Obj} (C : R.S.A.X.OrientedTameStructure m (W.indicator (modelTheta R Λ)) x) : Prop where
  subset : C.U ⊆ V
  sheets : ∀ i, C.M i ∈ (R.S.A.baseEP.epFormsInftyEval m).sheets
  represents : C.Represents (extT W (modelTheta R Λ) (canOr Λ o))

namespace ConsistentPerturbation

variable (h : ConsistentPerturbation R 𝒰 Λ) {a : BClass H} {m : ℕ} {o o' : PtOrientation R hn hR} {V W : Set R.S.A.Obj}

include h in
/-- **Oriented sheets near a solution**, for an orientation which is continuous near the solution. -/
theorem exists_localStructure (ho : IsContOver V o) (hVW : V ⊆ W) (hW : W ⊆ indexClassPart R 𝒰 a m) {x : R.S.A.Obj} (hx : x ∈ V) (hpos : 0 < modelTheta R Λ x) :
    ∃ C : R.S.A.X.OrientedTameStructure m (W.indicator (modelTheta R Λ)) x, IsLocalStructure Λ o V W C := by
  have hF := (isTameFredholm_rep hn hR).1
  have hft := (isTameFredholm_rep hn hR).2
  have hsec := hasScPlusSectionsThrough_rep R
  have hxW := hW (hVW hx)
  have h0 : 0 < pullΛ R Λ (R.F x) := by
    have h1 : (0 : ℚ) < (pullΛ R Λ (R.F x) : ℚ) := hpos
    exact_mod_cast h1
  obtain ⟨K, hKV, hK⟩ := exists_kernelBranching_over hF hft hsec ho.1 hx (h.hasRepNear_classPart hxW.1) h0 (h.generalPos_classPart hxW.1 h0) (h.isIndexAt_of_mem hF hft hxW h0)
  let C₀ := K.toOrientedTame (K.framesContinuous_of_isContOn (isTame_rep R) hft hsec o ho hKV) hK
  have hU₀ : C₀.U ⊆ V := hKV
  have hC₀ : C₀.Represents (canOr Λ o) := K.represents_toOrientedTame _ _ fun y hy hys => canonicalOrientation_eq (canonIndependent (pullΛ R Λ) hF.2 hsec o) K hy hys
  have hsupp : ∀ y ∈ C₀.U, ∀ i, y ∈ C₀.M i → y ∈ EpGroupoid.supp (modelTheta R Λ) := fun y hy i h1 => (LocalBranchingStructure.mem_supp_iff C₀.toLocalBranchingStructure hy).2 ⟨i, h1⟩
  clear_value C₀
  let C₁ : R.S.A.X.OrientedTameStructure m (W.indicator (modelTheta R Λ)) x := C₀.congrTheta fun y hy => indicator_of_mem (hVW (hU₀ hy)) _
  have hC₁ : C₁.Represents (extT W (modelTheta R Λ) (canOr Λ o)) := fun y hy hys => by
    change _ = C₀.toOriented.orientedSum y
    by_cases hyΘ : y ∈ EpGroupoid.supp (modelTheta R Λ)
    · rw [extT, indicator_of_mem (s := W ∩ EpGroupoid.supp (modelTheta R Λ)) ⟨hVW (hU₀ hy), hyΘ⟩]
      exact hC₀ y hy hys
    · rw [extT, indicator_of_notMem fun h1 => hyΘ h1.2, C₀.orientedSum_eq_sum_ite]
      exact (Finset.sum_eq_zero fun i _ => if_neg fun h1 => hyΘ (hsupp y hy i h1)).symm
  obtain ⟨C, h1, h2, h3, -⟩ := FormEval.exists_restrict_mem_sheets (F := R.S.A.baseEP.epFormsInftyEval m) (FormEval.tameOpen _) C₁ hC₁
  refine ⟨C, fun y hy => hU₀ ?_, h1, h2⟩
  rw [C.U_eq] at hy
  have h4 := h3 hy
  rw [← C₁.U_eq] at h4
  exact h4

/-- The structures depend on `o` only through its values over their domain. -/
theorem _root_.SFT.IsLocalStructure.congr {x : R.S.A.Obj} {C : R.S.A.X.OrientedTameStructure m (W.indicator (modelTheta R Λ)) x} (hC : IsLocalStructure Λ o V W C) (he : ∀ y ∈ V, ∀ hy, o' y hy = o y hy) : IsLocalStructure Λ o' V W C := by
  refine ⟨hC.subset, hC.sheets, fun y hy hys => ?_⟩
  rw [← hC.represents y hy hys]
  unfold extT
  by_cases h1 : y ∈ W ∩ EpGroupoid.supp (modelTheta R Λ)
  · rw [indicator_of_mem h1, indicator_of_mem h1]
    exact canonicalOrientation_congr _ _ _ fun hys => he y (hC.subset hy) hys
  · rw [indicator_of_notMem h1, indicator_of_notMem h1]

set_option maxHeartbeats 4000000 in
include h in
/-- **The measure of a form near a solution**, in positive dimension. -/
theorem partMeasure_eq_sheetValue (hm : 0 < m) (ho : IsOrOver (indexClassPart R 𝒰 a m) o) (η : EpForm R m) {x : R.S.A.Obj} {α : Building H 3 (δ.δ 0).δ} (hx : R.g x = buildingClass δ α)
    {C : R.S.A.X.OrientedTameStructure m ((indexClassPart R 𝒰 a m).indicator (modelTheta R Λ)) x} (hC : IsLocalStructure Λ o V (indexClassPart R 𝒰 a m) C) {K : Set (BldSpace δ)} (hK : MeasurableSet[borel (BldSpace δ)] K) (hKU : K ⊆ R.g '' C.U) :
    h.partMeasure ho η K = (wt α : ℝ) * sheetValue C η K := by
  have hcard : (Building.wt α : ℝ) = (Nat.card (R.S.A.X.Isotropy x) : ℝ)⁻¹ := by rw [card_isotropy hx, Building.wt]; push_cast; rfl
  have hBU : R.S.γ ⁻¹' K ⊆ R.S.A.X.π '' C.U := fun q hq => by
    obtain ⟨y, hy, h1⟩ := hKU hq
    exact ⟨y, hy, R.S.γ.injective h1⟩
  have hB : MeasurableSet[borel R.S.A.X.OrbitSpace] (R.S.γ ⁻¹' K) := R.S.γ.continuous.borel_measurable hK
  rw [partMeasure, dif_pos hm, hcard]
  exact TameOrientedOver.measure_eq_sum _ hm (h.tameOrientedOver_of_orientation subset_rfl ho) (h.isCompact_support_index hR (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 m) _ C hC.sheets hC.represents hB hBU

end ConsistentPerturbation

/-! ## 3. The value near a solution, for all dimensions -/

open Classical in
/-- **The value of `η` near `x` over the set `K`**, for an orientation `o` which is given near `x`: the integral over the oriented sheets near `x` in positive dimension; in the dimension `0` the value at `x`, if `[x] ∈ K`. It is `0` if the index at `x` is not the degree of `η`. -/
def localValue (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) (a : BClass H) (o : PtOrientation R hn hR) (V : Set R.S.A.Obj) (x : R.S.A.X.PObj.Level 1) {m : ℕ} (η : EpForm R m) (K : Set (BldSpace δ)) : ℝ :=
  if R.S.A.X.PObj.levelVal 1 x ∈ indexClassPart R 𝒰 a m then
    if 0 < m then
      if hC : ∃ C : R.S.A.X.OrientedTameStructure m ((indexClassPart R 𝒰 a m).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 x), IsLocalStructure Λ o V (indexClassPart R 𝒰 a m) C then sheetValue hC.choose η K else 0
    else if R.g (R.S.A.X.PObj.levelVal 1 x) ∈ K then ptValue Λ o η x else 0
  else 0

/-- The images of the open sets of objects are open. -/
theorem image_g_mem_nhds {U : Set R.S.A.Obj} (hU : IsOpen U) {x : R.S.A.Obj} (hx : x ∈ U) {α : Building H 3 (δ.δ 0).δ} (hα : R.g x = buildingClass δ α) : R.g '' U ∈ @nhds (BldSpace δ) _ (buildingClass δ α) := by
  have h1 : IsOpen (R.S.γ '' (R.S.A.X.π '' U)) := R.S.γ.isOpenMap _ (R.S.A.X.proposition_7_1_8 _ hU)
  have h2 : R.g '' U = R.S.γ '' (R.S.A.X.π '' U) := by rw [← image_comp]; rfl
  rw [h2, ← hα]
  exact h1.mem_nhds ⟨_, ⟨x, hx, rfl⟩, rfl⟩

namespace ConsistentPerturbation

variable (h : ConsistentPerturbation R 𝒰 Λ) {m : ℕ} {o o' : PtOrientation R hn hR} {V : Set R.S.A.Obj}

include h in
/-- If the index at `x` is not the degree of the form, then the measure is `0` near `x`. -/
theorem exists_partMeasure_eq_zero {a : BClass H} {α : Building H 3 (δ.δ 0).δ} {x : R.S.A.Obj} (hx : R.g x = buildingClass δ α) (hxc : x ∈ classPart R 𝒰 a) (hxi : x ∉ indexClassPart R 𝒰 a m) (ho : IsOrOver (indexClassPart R 𝒰 a m) o') (η : EpForm R m) :
    ∃ E ∈ @nhds (BldSpace δ) _ (buildingClass δ α), ∀ K ⊆ E, h.partMeasure ho η K = 0 := by
  have hF := (isTameFredholm_rep hn hR).1
  have hft := (isTameFredholm_rep hn hR).2
  have hO := h.isOpen_classPart_diff (a := a) hft m
  have hnot : ∀ y, y ∈ indexClassPart R 𝒰 a m → R.g y ∉ R.g '' (classPart R 𝒰 a \ indexClassPart R 𝒰 a m) := by
    rintro y hy ⟨z, hz, hzy⟩
    obtain ⟨φ, rfl, rfl⟩ := (GroupoidStr.π_eq_π_iff _).1 ((g_eq_iff R).1 hzy.symm)
    exact hz.2 (R.S.A.X.isSaturated_iff.1 (isSaturated_indexClassPart hF _) φ hy)
  refine ⟨_, image_g_mem_nhds hO ⟨hxc, hxi⟩ hx, fun K hK => ?_⟩
  rw [partMeasure]
  split_ifs with hm
  · have h1 : {q : R.S.A.X.orbitSupp ((indexClassPart R 𝒰 a m).indicator (modelTheta R Λ)) | (R.S.γ q.1 : BldSpace δ) ∈ K} = ∅ := by
      refine eq_empty_of_forall_notMem fun q hq => ?_
      obtain ⟨y, hy, h2⟩ := q.2
      rw [supp_indicator] at hy
      refine hnot y hy.1 (hK ?_)
      change R.S.γ (R.S.A.X.π y) ∈ K
      rw [h2]; exact hq
    have h2 : h.partSigned hm ho η ∅ = 0 := VectorMeasure.empty _
    exact (congrArg _ h1).trans h2
  · obtain rfl : m = 0 := by omega
    have h6 : {z ∈ oneSolutions R 𝒰 Λ a | (buildingClass δ z.out : BldSpace δ) ∈ K} = ∅ := by
      refine eq_empty_of_forall_notMem fun z ⟨⟨h1, h2, h3⟩, hzK⟩ => ?_
      obtain ⟨y, hy⟩ := h.exists_level_obj hn hR h2
      exact hnot _ (h1 ▸ h.mem_zeroPart hn hR h2 h3 hy) (hK (hy ▸ hzK))
    rw [h6, _root_.finsum_mem_empty]

include h in
/-- **The measure of a form near a solution is `1/#Aut` times the local value**, if the orientation of the class agrees with `o` near the solution. -/
theorem exists_localValue_eq {α : Building H 3 (δ.δ 0).δ} (hα : IsSolutionFor 𝒰 Λ α) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α) (hxV : R.S.A.X.PObj.levelVal 1 x ∈ V) (hoV : IsContOver V o)
    (ho : IsOrOver (indexClassPart R 𝒰 α.cls m) o') (he : R.S.A.X.PObj.levelVal 1 x ∈ indexClassPart R 𝒰 α.cls m → ∀ y ∈ V, ∀ hy, o' y hy = o y hy) (η : EpForm R m) :
    ∃ E ∈ @nhds (BldSpace δ) _ (buildingClass δ α), ∀ K ⊆ E, MeasurableSet[borel (BldSpace δ)] K → (wt α : ℝ) * localValue 𝒰 Λ α.cls o V x η K = h.partMeasure ho η K := by
  classical
  have hF := (isTameFredholm_rep hn hR).1
  have hft := (isTameFredholm_rep hn hR).2
  have hxc : R.S.A.X.PObj.levelVal 1 x ∈ classPart R 𝒰 α.cls := mem_classPart_of_solution hα hx
  have hpos' : 0 < pullΛ R Λ (R.F (R.S.A.X.PObj.levelVal 1 x)) := by rw [pullΛ_section hR hF.1.1.1 Λ hx]; exact hα.2
  have hpos : 0 < modelTheta R Λ (R.S.A.X.PObj.levelVal 1 x) := by
    change (0 : ℚ) < (pullΛ R Λ (R.F _) : ℚ)
    exact_mod_cast hpos'
  by_cases hxi : R.S.A.X.PObj.levelVal 1 x ∈ indexClassPart R 𝒰 α.cls m
  · replace he := he hxi
    by_cases hm : 0 < m
    · have hC : ∃ C : R.S.A.X.OrientedTameStructure m ((indexClassPart R 𝒰 α.cls m).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 x), IsLocalStructure Λ o V (indexClassPart R 𝒰 α.cls m) C := by
        obtain ⟨C, h1, h2, h3⟩ := h.exists_localStructure (V := V ∩ indexClassPart R 𝒰 α.cls m) (W := indexClassPart R 𝒰 α.cls m) (hoV.mono (hoV.1.inter (h.isOpen_indexClassPart m)) inter_subset_left) inter_subset_right subset_rfl ⟨hxV, hxi⟩ hpos
        exact ⟨C, h1.trans inter_subset_left, h2, h3⟩
      refine ⟨_, image_g_mem_nhds hC.choose.isOpen_U hC.choose.mem_U hx, fun K hK hKb => ?_⟩
      rw [localValue, if_pos hxi, if_pos hm, dif_pos hC]
      exact (h.partMeasure_eq_sheetValue hm ho η hx (hC.choose_spec.congr he) hKb hK).symm
    · obtain rfl : m = 0 := by omega
      have hi : HasInd R α 1 := ⟨_, hx, by simpa using h.isIndexAt_of_mem hF hft hxi hpos'⟩
      have hfin := h.finite_oneSolutions hn hR α.cls
      refine ⟨((fun z : Cl H 3 (δ.δ 0).δ => (buildingClass δ z.out : BldSpace δ)) '' (oneSolutions R 𝒰 Λ α.cls \ {α.toCl}))ᶜ, ?_, fun K hK hKb => ?_⟩
      · refine ((hfin.subset sdiff_subset).image _).isClosed.isOpen_compl.mem_nhds ?_
        rintro ⟨z, ⟨-, hz⟩, h1⟩
        obtain ⟨f⟩ := buildingClass_eq.1 h1
        exact hz ((toCl_out z).symm.trans (toCl_eq_iff.2 ⟨f⟩))
      · obtain ⟨f⟩ := toCl_eq_iff.1 (toCl_out α.toCl)
        have h2 : (buildingClass δ α.toCl.out : BldSpace δ) = buildingClass δ α := buildingClass_eq.2 ⟨f⟩
        have h3 : α.toCl ∈ oneSolutions R 𝒰 Λ α.cls := ⟨(cls_iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt).symm, hα.iso ⟨f.symm⟩, hi.congr ⟨f.symm⟩⟩
        have h4 : ptValue Λ o' η x = ptValue Λ o η x := by
          have h5 : ptSign o' x = ptSign o x := by
            funext L
            unfold ptSign
            split_ifs with hys
            · rw [he _ hxV hys]
            · rfl
          rw [ptValue, ptValue, h5]
        rw [localValue, if_pos hxi, if_neg hm, partMeasure, dif_neg hm]
        by_cases hK1 : (buildingClass δ α : BldSpace δ) ∈ K
        · have h6 : {z ∈ oneSolutions R 𝒰 Λ α.cls | (buildingClass δ z.out : BldSpace δ) ∈ K} = {α.toCl} := by
            ext z
            constructor
            · rintro ⟨hz, hzK⟩
              by_contra hne
              exact hK hzK ⟨z, ⟨hz, hne⟩, rfl⟩
            · rintro rfl
              exact ⟨h3, h2 ▸ hK1⟩
          rw [h6, finsum_mem_singleton, if_pos (hx ▸ hK1), wt_congr f, ← h4]
          have ho1 : IsOrOver (indexClassPart R 𝒰 α.toCl.out.cls ((0 : ℕ) : ℤ)) o' := by rw [h3.1]; exact ho
          rw [h.bldValue_eq ho1 η h3.2.1 h3.2.2 (hx.trans h2.symm)]
        · have h6 : {z ∈ oneSolutions R 𝒰 Λ α.cls | (buildingClass δ z.out : BldSpace δ) ∈ K} = ∅ := by
            refine eq_empty_of_forall_notMem fun z ⟨hz, hzK⟩ => ?_
            by_cases hne : z = α.toCl
            · subst hne; exact hK1 (h2 ▸ hzK)
            · exact hK hzK ⟨z, ⟨hz, hne⟩, rfl⟩
          rw [h6, _root_.finsum_mem_empty, if_neg (hx ▸ hK1), mul_zero]
  · obtain ⟨E, hE, h1⟩ := h.exists_partMeasure_eq_zero hx hxc hxi ho η
    exact ⟨E, hE, fun K hK hKb => by rw [localValue, if_neg hxi, mul_zero, h1 K hK]⟩

end ConsistentPerturbation

end SFT
