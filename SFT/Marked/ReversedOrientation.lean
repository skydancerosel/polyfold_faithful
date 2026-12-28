import SFT.Lift.SignCount
import SFT.Lift.OpenSupport
import SFT.Lift.CanonicalPart
import GWMemoir.TorusIntegralGlue

/-!
# The integral over a branched suborbifold with the reversed orientation

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 9.3.2, 9.3.6, 9.5.6, Theorems 9.5.4, 15.4.1.

* `OrientedTameStructure.reorient`: the same sheets with other orientations.
* `IsReversedAt Θ T T' x`: near `x`, `T` and `T'` are described by the same sheets with orientations which are different at every point.
* **`tameBranchedIntegral_of_reversed`**: then the integrals over `(Θ, T')` are the negatives of the integrals over `(Θ, T)`.
* **`TameOrientedOver.integral_reversed`**: the same over an open saturated part `V`.
* **`TameOrientedOver.integral_eq_zero`**: the integral of a form which vanishes on the tangent vectors at the points of the support in `V`.
* **`isReversedAt_canonicalOrientation`**: if `o` and `o'` are orientations of a Fredholm section over `V` which are different at every smooth point of `V`, the canonical orientations of the solutions are reversed to each other.
-/

universe u

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Topology Filter Module MeasureTheory

noncomputable section

namespace Polyfold.EpGroupoid

open MPolyfold

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {n : ℕ} {Θ : Obj → ℚ} {T T' : Obj → X.PObj.OrTangent →₀ ℚ} {x : Obj}

/-! ## 1. The same sheets with other orientations -/

/-- The sheets of `C` with the orientations `o'`. -/
def OrientedTameStructure.reorient (C : X.OrientedTameStructure n Θ x) (o' : ∀ i, X.PObj.SubmanifoldOrientation (C.M i) n) : X.OrientedTameStructure n Θ x where
  toTameBranchingStructure := C.toTameBranchingStructure
  isSubmanifoldOfDim := C.isSubmanifoldOfDim
  orient := o'

variable (Θ T T' x) in
/-- **`T` and `T'` are reversed to each other near `x`**: they are given by the same sheets, with orientations which are different at every point. -/
def IsReversedAt (n : ℕ) : Prop :=
  ∃ (C : X.OrientedTameStructure n Θ x) (o' : ∀ i, X.PObj.SubmanifoldOrientation (C.M i) n), C.Represents T ∧ (C.reorient o').Represents T' ∧ ∀ i, ∀ y ∈ C.M i, (C.orient i).tangent y ≠ (o' i).tangent y

/-- An oriented tame structure restricted to a smaller neighbourhood. -/
theorem OrientedTameStructure.exists_restrict_reorient (C₀ : X.OrientedTameStructure n Θ x) (o₀ : ∀ i, X.PObj.SubmanifoldOrientation (C₀.M i) n) (h : C₀.Represents T) (h' : (C₀.reorient o₀).Represents T')
    (hne : ∀ i, ∀ y ∈ C₀.M i, (C₀.orient i).tangent y ≠ (o₀ i).tangent y) {W : Set Obj} (hW : IsOpen W) (hx : x ∈ W) :
    ∃ (C : X.OrientedTameStructure n Θ x) (o' : ∀ i, X.PObj.SubmanifoldOrientation (C.M i) n), C.Represents T ∧ (C.reorient o').Represents T' ∧ (∀ i, ∀ y ∈ C.M i, (C.orient i).tangent y ≠ (o' i).tangent y) ∧
      C.U ⊆ W ∧ ∀ i, ∃ j, C.M i = C₀.M j ∩ C.U := by
  obtain ⟨R', hsub, -, -⟩ := exists_naturalRep_shrink X C₀.rep hW hx
  have hU : R'.U ⊆ C₀.U := fun y hy => C₀.U_eq ▸ (hsub hy).2
  let C : X.OrientedTameStructure n Θ x :=
    { toLocalBranchingStructure := C₀.toLocalBranchingStructure.restrict R'.isOpen_U R'.mem_U hU
      rep := R'
      U_eq := rfl
      hasPropernessProperty := C₀.hasPropernessProperty.mono R'.isOpen_U hU
      hasTameInducedStructure := fun i => FormEval.tameOpen X _ _ (C₀.isSmoothSubmanifold i) (C₀.hasTameInducedStructure i) R'.isOpen_U
      isSubmanifoldOfDim := fun i => (C₀.isSubmanifoldOfDim i).inter_isOpen R'.isOpen_U
      orient := fun i => (C₀.orient i).restrict R'.isOpen_U }
  have key : ∀ (C₁ : X.OrientedTameStructure n Θ x) (o₁ : ∀ i, X.PObj.SubmanifoldOrientation (C₀.M i) n) (S : Obj → X.PObj.OrTangent →₀ ℚ), (C₀.reorient o₁).Represents S → C₁ = C.reorient (fun i => (o₁ i).restrict R'.isOpen_U) → C₁.Represents S := by
    rintro _ o₁ S hS rfl y hy hys
    have hyU : y ∈ R'.U := hy
    rw [hS y (hU hy) hys, OrientedTameStructure.orientedSum_eq_sum_ite, OrientedTameStructure.orientedSum_eq_sum_ite]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hiff : y ∈ C.M i ↔ y ∈ C₀.M i := ⟨fun h => h.1, fun h => ⟨h, hyU⟩⟩
    have ht : ((o₁ i).restrict R'.isOpen_U).tangent y = (o₁ i).tangent y := (o₁ i).restrict_tangent R'.isOpen_U hyU
    by_cases hi : y ∈ C₀.M i
    · refine (if_pos hi).trans (Eq.trans ?_ (if_pos (hiff.2 hi)).symm)
      exact congrArg (fun g => Finsupp.single g (C₀.σ i)) ht.symm
    · exact (if_neg hi).trans (if_neg fun h => hi (hiff.1 h)).symm
  refine ⟨C, fun i => (o₀ i).restrict R'.isOpen_U, key C C₀.orient T h rfl, key _ o₀ T' h' rfl, fun i y hy e => hne i y hy.1 ?_, fun y hy => (hsub hy).1, fun i => ⟨i, rfl⟩⟩
  exact (((C₀.orient i).restrict_tangent R'.isOpen_U hy.2).symm.trans e).trans ((o₀ i).restrict_tangent R'.isOpen_U hy.2)

/-! ## 2. The integral -/

/-- **The integral with the reversed orientation is the negative of the integral.** -/
theorem tameBranchedIntegral_of_reversed {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω] (F : X.FormEval n Ω) (hn : 0 < n) (hΘ : X.IsBranchedEpSubgroupoid Θ) (hcpt : X.IsCompactBranched Θ) (hT : X.IsOrientation Θ T) (hT' : X.IsOrientation Θ T')
    (hloc : ∀ x ∈ supp Θ, ∃ C : X.OrientedTameStructure n Θ x, C.Represents T) (hloc' : ∀ x ∈ supp Θ, ∃ C : X.OrientedTameStructure n Θ x, C.Represents T')
    (h : ∀ x ∈ supp Θ, IsReversedAt Θ T T' x n) (ω : Ω) : F.tameBranchedIntegral hn hΘ hcpt hT' hloc' ω = -F.tameBranchedIntegral hn hΘ hcpt hT hloc ω := by
  let μ := branchedMeasure (F.sheetIntegration hn) hΘ hcpt hT (FormEval.hcov_of_tameOpen (FormEval.tameOpen X) hloc) ω
  have hle : borel (X.orbitSupp Θ) ≤ X.lebesgueSigma F.sheetNull Θ := fun K hK => borel_le_borelNullSigma _ K hK
  refine GWMemoir.EpLocal.tameBranchedIntegral_eq_of_local F hn hΘ hcpt hT' hloc' ω (fun K => -μ K) (by simp) (fun K₁ K₂ h₁ h₂ hd => ?_) fun s => ?_
  · rw [μ.of_union hd (hle _ h₁) (hle _ h₂), neg_add]
  obtain ⟨y, hy, hys⟩ := s.2
  obtain ⟨C₀, o₀, h1, h2, h3⟩ := h y hy
  choose V hV hxV hVS using fun i => F.exists_mem_sheets (C₀.isSubmanifoldOfDim i) (C₀.mem_M i)
  obtain ⟨C, o', c1, c2, c3, c4, c5⟩ := C₀.exists_restrict_reorient o₀ h1 h2 h3 (isOpen_iInter_of_finite hV) (mem_iInter.2 hxV)
  have hS : ∀ i, C.M i ∈ F.sheets := fun i => by
    obtain ⟨j, hj⟩ := c5 i
    have e : C.M i = (C₀.M j ∩ V j) ∩ C.U := by
      rw [hj, inter_assoc, inter_eq_right.2 fun z hz => mem_iInter.1 (c4 hz) j]
    rw [e]
    exact FormEval.inter_mem_sheets (hVS j) C.isOpen_U
  refine ⟨Subtype.val ⁻¹' (X.π '' C.U), (X.proposition_7_1_8 _ C.isOpen_U).preimage continuous_subtype_val, ⟨y, C.mem_U, hys⟩, y, C.reorient o', hS, c2, image_preimage_subset _ _, fun K hK hKO => ?_⟩
  have e1 : μ K = C.localMeasure (F.sheetIntegration hn) ω (Subtype.val '' K) := branchedMeasure_apply _ _ _ _ _ ω C hS c1 (hle _ hK) ((image_mono hKO).trans (image_preimage_subset _ _))
  -- the trace of `K` on a sheet is a Borel set
  have hB : ∃ B, MeasurableSet[borel X.OrbitSpace] B ∧ Subtype.val '' K = B ∩ X.orbitSupp Θ := by
    have h4 : MeasurableSet[(borel X.OrbitSpace).comap Subtype.val] K := by
      rw [← borel_comap]
      exact hK
    obtain ⟨B, hB, rfl⟩ := h4
    exact ⟨B, hB, by rw [Subtype.image_preimage_coe, inter_comm]⟩
  obtain ⟨B, hB, hKB⟩ := hB
  change _ = -μ K
  rw [e1, OrientedTameStructure.localMeasure, OrientedTameStructure.localMeasure, ← mul_neg, OrientedTameStructure.sheetSum, OrientedTameStructure.sheetSum, ← Finset.sum_neg_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [← mul_neg]
  refine congrArg _ ?_
  have hm : F.sheetNull.IsMeasIn (C.M i) (X.π ⁻¹' (Subtype.val '' K) ∩ C.M i) := by
    have e : X.π ⁻¹' (Subtype.val '' K) ∩ C.M i = X.π ⁻¹' B ∩ C.M i := by
      ext z
      rw [hKB]
      refine ⟨fun hz => ⟨hz.1.1, hz.2⟩, fun hz => ⟨⟨hz.1, z, ?_, rfl⟩, hz.2⟩⟩
      exact (LocalBranchingStructure.mem_supp_iff C.toLocalBranchingStructure (C.subset_U i hz.2)).2 ⟨i, hz.2⟩
    rw [e, SheetNullSets.isMeasIn_inter_iff]
    exact SheetNullSets.isMeasIn_of_borel ((show Continuous X.π from X.continuous_π).borel_measurable hB)
  exact (F.sheetIntegration hn).integ_neg ω _ (hS i) _ (hS i) (o' i) (C.orient i) _ (fun z hz => ⟨hz.2, hz.2⟩) hm fun z hz => ⟨rfl, (c3 i z hz.2).symm⟩

/-- **The integral over the part `V`, with the reversed orientation.** -/
theorem TameOrientedOver.integral_reversed {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω] (F : X.FormEval n Ω) (hn : 0 < n) {V : Set Obj} (h : X.TameOrientedOver n V Θ T) (h' : X.TameOrientedOver n V Θ T') (hc : IsCompact (X.π '' (V ∩ supp Θ)))
    (hr : ∀ x ∈ V, 0 < Θ x → IsReversedAt Θ T T' x n) (ω : Ω) :
    F.tameBranchedIntegral hn (h'.isBranched hc) (h'.isCompactBranched hc) h'.isOrientation h'.exists_represents ω = -F.tameBranchedIntegral hn (h.isBranched hc) (h.isCompactBranched hc) h.isOrientation h.exists_represents ω := by
  refine tameBranchedIntegral_of_reversed F hn _ _ _ _ _ _ (fun x hx => ?_) ω
  rw [supp_indicator] at hx
  obtain ⟨C₀, o₀, h1, h2, h3⟩ := hr x hx.1 hx.2
  obtain ⟨C, o', c1, c2, c3, c4, -⟩ := C₀.exists_restrict_reorient o₀ h1 h2 h3 h.isOpen hx.1
  have key : ∀ (C₁ : X.OrientedTameStructure n Θ x) (hU : ∀ y ∈ C₁.U, V.indicator Θ y = Θ y) (S : Obj → X.PObj.OrTangent →₀ ℚ), C₁.U ⊆ V → C₁.Represents S → (C₁.congrTheta hU).Represents (extT V Θ S) := fun C₁ hU S hV hS y hy hys => by
    rw [C₁.orientedSum_congrTheta]
    by_cases hyΘ : y ∈ supp Θ
    · rw [extT, indicator_of_mem (s := V ∩ supp Θ) ⟨hV hy, hyΘ⟩]
      exact hS y hy hys
    · rw [extT, indicator_of_notMem fun h1 => hyΘ h1.2, C₁.orientedSum_eq_sum_ite]
      exact (Finset.sum_eq_zero fun i _ => if_neg fun h1 => hyΘ ((LocalBranchingStructure.mem_supp_iff C₁.toLocalBranchingStructure hy).2 ⟨i, h1⟩)).symm
  have hU : ∀ y ∈ C.U, V.indicator Θ y = Θ y := fun y hy => indicator_of_mem (c4 hy) Θ
  exact ⟨C.congrTheta hU, o', key C hU T c4 c1, key (C.reorient o') hU T' c4 c2, c3⟩

end Polyfold.EpGroupoid

/-! ## 3. The canonical orientations -/

namespace Polyfold.SBLocalization

open EpGroupoid StrongBundle StrongRetr MPolyfold Linearization15

variable {A : SEP.{u}} {f : A.Obj → A.W} {Λ : A.W → ℚ≥0} {x : A.Obj}

theorem _root_.Polyfold.MPolyfold.IsOppositeAt.ne {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} {y : X} {g g' : OrTangent P} (h : IsOppositeAt y g g') : g ≠ g' := by
  obtain ⟨n, L, φ, hφ, N, ω, hL, hy, hN, hfin, hrank, rfl, rfl⟩ := h
  intro e
  have b : Basis (Fin n) ℝ N := finBasisOfFinrankEq ℝ N hrank
  have h1 : ∀ i, ∃ v ∈ L, chartVec hφ v = b i := fun i => by
    have : (b i : φ.model.E 0) ∈ (N : Set (φ.model.E 0)) := (b i).2
    rwa [hN] at this
  choose v hv hvb using h1
  have h2 := mem_chartFrames_neg_iff hφ ω hv b fun i => (hvb i).symm
  have h3 : chartFrames hφ L N ω = chartFrames hφ L N (-ω) := by simpa using e
  rw [← h3] at h2
  exact iff_not_self h2

/-- The oriented tangent spaces of a sheet for two orientations which are different at `y`. -/
theorem KernelBranching.orTangent_ne (K : KernelBranching A f Λ x) (hf : A.B.IsScFredholmSection f) (hsec : A.B.HasScPlusSectionsThrough) {o o' : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hf y hy} {i : K.ι} {y : A.Obj} (hy : y ∈ K.M i)
    (hne : o' y (K.smooth i y hy) ≠ o y (K.smooth i y hy)) : K.orTangent hf hsec o i y ≠ K.orTangent hf hsec o' i y := by
  have h0 : ∀ o₁, K.orTangent hf hsec o₁ i y = ⟨K.dim i, A.X.PObj.submanifoldTangent (K.M i) y, kerFrames hf K.isOpen_O (K.isScPlus i) (K.pt (K.mem_O hy) (K.smooth i y hy)) (K.chart_subset y) (K.eq_of_mem hy) (K.smooth i y hy) hsec (K.surj hf hy)
      (toChartOr hf (K.smooth i y hy) (K.chart y) (K.isChart_chart y) (K.mem_chart (K.mem_O hy)) (o₁ y (K.smooth i y hy))) (A.X.PObj.submanifoldTangent (K.M i) y) (K.finrank_ker hf hy)⟩ := fun o₁ => by
    unfold KernelBranching.orTangent
    rw [K.frames_eq hf hsec o₁ hy]
  rw [h0, h0]
  let p := K.pt (K.mem_O hy) (K.smooth i y hy)
  have hL := subOp_mem_linSet hf K.isOpen_O (K.isScPlus i) p (K.chart_subset y) (K.eq_of_mem hy) (K.smooth i y hy) hsec
  have hfin := p.finiteDimensional_of_mem_linSet hf hL rfl
  have hne' := fun e => hne ((toChartOr hf (K.smooth i y hy) (K.chart y) (K.isChart_chart y) (K.mem_chart (K.mem_O hy))).injective e)
  have h1 := orKerOrientation_eq_neg hf p hne' hL (K.surj hf hy) rfl (K.finrank_ker hf hy)
  refine IsOppositeAt.ne (y := y) ⟨_, _, p.c.φ, p.c.isChart, _, p.orKerOrientation _ hL (K.surj hf hy) rfl (K.finrank_ker hf hy), fun α hα => hα.1, p.mem_source,
    (kerSet_eq_coe_map_ker hf.isScSmooth (K.isScPlus i) p (K.chart_subset y) (K.eq_of_mem hy)).symm.trans (K.ker_eq hy).symm, hfin, K.finrank_ker hf hy, rfl, ?_⟩
  exact congrArg (fun ω => (⟨K.dim i, A.X.PObj.submanifoldTangent (K.M i) y, chartFrames p.c.isChart (A.X.PObj.submanifoldTangent (K.M i) y) _ ω⟩ : A.X.PObj.OrTangent)) h1

/-- **The canonical orientations for two orientations `o`, `o'` which are different at every smooth point of `V` are reversed to each other.** -/
theorem isReversedAt_canonicalOrientation {hX : A.X.PObj.IsTame} {hF : A.E.IsScFredholmSectionFunctor f} {hft : A.B.IsScFredholmSectionTame f} {hsec : A.B.HasScPlusSectionsThrough} {V : Set A.Obj} {o o' : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hF.2 y hy}
    (ho : IsOrientationOver hX hF hft hsec V o) (ho' : IsOrientationOver hX hF hft hsec V o') (hne : ∀ y ∈ V, ∀ hy, o' y hy ≠ o y hy) {n : ℕ} (hx : x ∈ V) (hrep : HasRepNear Λ x) (hpos : 0 < Λ (f x)) (hgp : IsInGeneralPositionAt f Λ x) (hidx : A.B.IsIndexAt f x n) :
    IsReversedAt (X := A.X) (fun z => (Λ (f z) : ℚ)) (canonicalOrientation Λ hF.2 hsec o) (canonicalOrientation Λ hF.2 hsec o') x n := by
  obtain ⟨K, hKV, hK⟩ := exists_kernelBranching_over hF hft hsec ho.isOpen hx hrep hpos hgp hidx
  have hc := K.framesContinuous_of_isContOn hX hft hsec o ho.isContOn hKV
  have hc' := K.framesContinuous_of_isContOn hX hft hsec o' ho'.isContOn hKV
  refine ⟨K.toOrientedTame hc hK, (K.toOrientedTame hc' hK).orient, K.represents_toOrientedTame _ _ fun y hy hys => canonicalOrientation_eq (canonIndependent Λ hF.2 hsec o) K hy hys,
    K.represents_toOrientedTame hc' hK fun y hy hys => canonicalOrientation_eq (canonIndependent Λ hF.2 hsec o') K hy hys, fun i y hy => ?_⟩
  change (hK i ▸ K.orient hc i).tangent y ≠ (hK i ▸ K.orient hc' i).tangent y
  rw [KernelBranching.tangent_cast_aux, KernelBranching.tangent_cast_aux]
  exact K.orTangent_ne hF.2 hsec hy (hne y (hKV (K.subset_U i hy)) _)

end Polyfold.SBLocalization

/-! ## 4. The integral of a form which vanishes on the sheets -/

namespace Polyfold.EpGroupoid

open MPolyfold

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {n : ℕ} {Θ : Obj → ℚ} {T : Obj → X.PObj.OrTangent →₀ ℚ}

/-- **If the form vanishes on the tangent vectors at the points of `V ∩ supp Θ`, its integral over the part `V` is `0`.** -/
theorem TameOrientedOver.integral_eq_zero {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω] (F : X.FormEval n Ω) (hn : 0 < n) {V : Set Obj} (h : X.TameOrientedOver n V Θ T) (hc : IsCompact (X.π '' (V ∩ supp Θ))) (ω : Ω)
    (h0 : ∀ y ∈ V, 0 < Θ y → ∀ N, X.PObj.IsSmoothSubmanifold N → y ∈ N → ∀ α : Fin n → X.PObj.TangentSpace, (∀ i, α i ∈ X.PObj.submanifoldTangent N y) → F.ev ω α = 0) :
    F.tameBranchedIntegral hn (h.isBranched hc) (h.isCompactBranched hc) h.isOrientation h.exists_represents ω = 0 := by
  refine GWMemoir.EpLocal.tameBranchedIntegral_eq_of_local F hn _ _ _ _ ω (fun _ => 0) rfl (fun _ _ _ _ _ => (add_zero 0).symm) fun s => ?_
  obtain ⟨y, hy, hys⟩ := s.2
  obtain ⟨C, hS, hC⟩ := FormEval.hcov_of_tameOpen (F := F) (FormEval.tameOpen X) h.exists_represents y hy
  refine ⟨Subtype.val ⁻¹' (X.π '' C.U), (X.proposition_7_1_8 _ C.isOpen_U).preimage continuous_subtype_val, ⟨y, C.mem_U, hys⟩, y, C, hS, hC, image_preimage_subset _ _, fun K _ _ => ?_⟩
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ?_)
  refine F.integ_eq_zero_of_ev_eq_zero ω _ _ fun z hz α hα => ?_
  have hz1 : z ∈ V ∩ supp Θ := by
    rw [← supp_indicator]
    exact (LocalBranchingStructure.mem_supp_iff C.toLocalBranchingStructure (C.subset_U i hz.2)).2 ⟨i, hz.2⟩
  exact h0 z hz1.1 hz1.2 _ (C.isSmoothSubmanifold i) hz.2 α hα

end Polyfold.EpGroupoid
