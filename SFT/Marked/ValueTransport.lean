import SFT.Marked.LocalValue
import SFT.Marked.FaceFloors
import SFT.Marked.ReversedOrientation
import SFT.Marked.CentreSigns

/-!
# The integral over the sheets at a solution, and the choice of the object and of the orientation

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Lemmas 9.5.7–9.5.11 and Theorem 12.5.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8 and 2.2.

Let `φ : x → x'` be a morphism between objects over solutions, and let orientations `o` near `x` and `o'` near `x'` be given which are continuous, but need not be invariant under the morphisms.

* `sheetSum_image_of_sum_eq`: the change of variables for the sums of the integrals over oriented sheets, if the morphisms near `φ` take the weighted oriented tangent spaces at `x` to those at `x'`.
* `exists_localStructure_pair`: two orientations which are different at every point are given by the same sheets with the opposite orientations; the integrals differ by the sign.
* `sum_sheets_hat`: the morphisms near `φ` take the weighted oriented tangent spaces of the sheets at `x` to those at `x'`.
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

/-! ## 1. The change of variables -/

namespace Polyfold.EpGroupoid

universe u

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {S : Set (Set Obj)} {G : SheetNullSets S} {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω] (𝓘 : X.SheetIntegration G Ω) {n : ℕ} {Θ : Obj → ℚ} {x x' : Obj}

open Classical in
/-- **The change of variables for two families of oriented sheets.** Let `f : U → U'` be an sc-diffeomorphism whose tangent maps are those of morphisms. If at the points `a ∈ A` the derivative of `f` takes the weighted oriented tangent spaces of the sheets of `C` to those of `C'`, then the sum of the integrals over `f(A)` for `C'` is that over `A` for `C`. -/
theorem OrientedTameStructure.sheetSum_image_of_sum_eq (C : X.OrientedTameStructure n Θ x) (C' : X.OrientedTameStructure n Θ x') {f f' : Obj → Obj} {U U' : Set Obj} (hS : ∀ i, C.M i ∈ S) (hS' : ∀ i, C'.M i ∈ S)
    (hf : X.PObj.IsScDiffeoOn X.PObj f f' U U') (hmor : X.IsMorTangentOn hf U) (η : Ω) {A : Set Obj} (hAU : A ⊆ C.MU ∩ U) (hA : C.IsMeas G A)
    (hpt : ∀ a ∈ A, ∀ F : X.PObj.OrTangent → ℚ, (∑ j, if f a ∈ C'.M j then C'.σ j * F ((C'.orient j).tangent (f a)) else 0) = ∑ i, if a ∈ C.M i then C.σ i * F (((C.orient i).tangent a).map (MPolyfold.tangentMapOn hf.isScSmoothOn)) else 0) :
    C'.sheetSum 𝓘 η (f '' A) = C.sheetSum 𝓘 η A := by
  have hUo : IsOpen U := hf.isScSmoothOn.isOpen
  have hNS : ∀ i, C.M i ∩ U ∈ S := fun i => 𝓘.inter_mem _ (hS i) U hUo
  have hmor' : ∀ i, X.IsMorTangentOn hf (C.M i ∩ U) := fun i w hw => hmor w hw.2
  have hN'S : ∀ i, f '' (C.M i ∩ U) ∈ S := fun i => 𝓘.image_mem _ (hNS i) hf inter_subset_right (hmor' i)
  have hMN : ∀ i, X.PObj.IsSmoothSubmanifold (C.M i ∩ U) := fun i => (C.isSmoothSubmanifold i).inter_isOpen hUo
  let o' : ∀ i, X.PObj.SubmanifoldOrientation (f '' (C.M i ∩ U)) n := fun i => ((C.orient i).restrict hUo).mapDiffeo (hMN i) hf inter_subset_right
  have himgset : ∀ i, f '' (A ∩ C.M i) = f '' A ∩ f '' (C.M i ∩ U) := by
    intro i
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha.1, rfl⟩, ⟨a, ⟨ha.2, (hAU ha.1).2⟩, rfl⟩⟩
    · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
      have : b = a := by rw [← hf.left_inv b hb.2, hab, hf.left_inv a (hAU ha).2]
      exact ⟨a, ⟨ha, this ▸ hb.1⟩, rfl⟩
  have hAi : ∀ i, G.IsMeasIn (C.M i ∩ U) (A ∩ C.M i) := fun i =>
    SheetNullSets.IsMeasIn.transfer (hS i) (hNS i) (by rw [inter_comm (C.M i) (C.M i ∩ U)]; exact 𝓘.isMeasIn_inter _ (hNS i) _ (hS i))
      (fun y hy => ⟨hy.2, hy.2, (hAU hy.1).2⟩) ((hA i).inter (SheetNullSets.isMeasIn_self _))
  have step1 : ∀ i, 𝓘.integ η (C.M i) (C.orient i).tangent (A ∩ C.M i) = 𝓘.integ η (f '' (C.M i ∩ U)) (o' i).tangent (f '' A ∩ f '' (C.M i ∩ U)) := by
    intro i
    rw [← himgset i]
    have h1 := 𝓘.integ_congr η _ (hS i) _ (hNS i) (C.orient i) ((C.orient i).restrict hUo) (A ∩ C.M i) (fun y hy => ⟨hy.2, hy.2, (hAU hy.1).2⟩)
      ((hA i).inter (SheetNullSets.isMeasIn_self _)) (fun y hy => ((C.orient i).restrict_tangent hUo (hAU hy.1).2).symm)
    have h2 := 𝓘.integ_image η _ (hNS i) ((C.orient i).restrict hUo) (hMN i) hf inter_subset_right (hmor' i) (A ∩ C.M i) (fun y hy => ⟨hy.2, (hAU hy.1).2⟩) (hAi i)
    rw [h1, ← h2]
  have hA' : C'.IsMeas G (f '' A) := hA.image 𝓘 C C' hS hS' hf hmor hAU
  have hAimg : ∀ i, G.IsMeasIn (f '' (C.M i ∩ U)) (f '' A ∩ f '' (C.M i ∩ U)) := fun i => by
    rw [← himgset i]
    exact 𝓘.isMeasIn_image _ (hNS i) hf inter_subset_right (hmor' i) (A ∩ C.M i) (fun y hy => ⟨hy.2, (hAU hy.1).2⟩) (hAi i)
  have hC : C.sheetSum 𝓘 η A = ∑ i, (C.σ i : ℝ) * 𝓘.integ η (f '' (C.M i ∩ U)) (o' i).tangent (f '' A ∩ f '' (C.M i ∩ U)) :=
    Finset.sum_congr rfl fun i _ => by rw [step1 i]
  rw [hC]
  symm
  refine 𝓘.sum_integ_eq_sum_integ η o' C'.orient hN'S hS' C.σ C'.σ hAimg (fun j => (hA' j).inter (SheetNullSets.isMeasIn_self _)) ?_
  rintro _ ⟨a, ha, rfl⟩
  have haU : a ∈ U := (hAU ha).2
  ext g
  have h1 := hpt a ha fun g' => if g' = g then 1 else 0
  rw [Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
  have hL : ∀ l, (if f a ∈ C'.M l then Finsupp.single ((C'.orient l).tangent (f a)) (C'.σ l) else 0 : X.PObj.OrTangent →₀ ℚ) g = if f a ∈ C'.M l then C'.σ l * (if (C'.orient l).tangent (f a) = g then 1 else 0) else 0 := fun l => by
    split_ifs with h2 h3
    · rw [h3, Finsupp.single_eq_same, mul_one]
    · rw [Finsupp.single_eq_of_ne (Ne.symm h3), mul_zero]
    · rfl
  have hR : ∀ i, (if f a ∈ f '' (C.M i ∩ U) then Finsupp.single ((o' i).tangent (f a)) (C.σ i) else 0 : X.PObj.OrTangent →₀ ℚ) g =
      if a ∈ C.M i then C.σ i * (if ((C.orient i).tangent a).map (MPolyfold.tangentMapOn hf.isScSmoothOn) = g then 1 else 0) else 0 := fun i => by
    by_cases hai : a ∈ C.M i
    · have hmem : f a ∈ f '' (C.M i ∩ U) := ⟨a, ⟨hai, haU⟩, rfl⟩
      have h := MPolyfold.SubmanifoldOrientation.mapDiffeo_tangent ((C.orient i).restrict hUo) (hMN i) hf inter_subset_right (y := a) ⟨hai, haU⟩
      rw [(C.orient i).restrict_tangent hUo haU] at h
      rw [if_pos hmem, if_pos hai, show (o' i).tangent (f a) = _ from h]
      split_ifs with h3
      · rw [h3, Finsupp.single_eq_same, mul_one]
      · rw [Finsupp.single_eq_of_ne (Ne.symm h3), mul_zero]
    · have hnm : f a ∉ f '' (C.M i ∩ U) := by
        rintro ⟨b, hb, hab⟩
        have : b = a := by rw [← hf.left_inv b hb.2, hab, hf.left_inv a haU]
        exact hai (this ▸ hb.1)
      rw [if_neg hnm, if_neg hai]; rfl
  simp only [hL, hR]
  exact h1.symm

/-- The sum of the integrals with the opposite orientations. -/
theorem OrientedTameStructure.sheetSum_reorient (C : X.OrientedTameStructure n Θ x) (o' : ∀ i, X.PObj.SubmanifoldOrientation (C.M i) n) (hS : ∀ i, C.M i ∈ S) (hne : ∀ i, ∀ y ∈ C.M i, (C.orient i).tangent y ≠ (o' i).tangent y) (η : Ω) {A : Set Obj} (hA : C.IsMeas G A) :
    (C.reorient o').sheetSum 𝓘 η A = -C.sheetSum 𝓘 η A := by
  unfold OrientedTameStructure.sheetSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := 𝓘.integ_neg η _ (hS i) _ (hS i) (o' i) (C.orient i) (A ∩ C.M i) (fun y hy => ⟨hy.2, hy.2⟩) ((hA i).inter (SheetNullSets.isMeasIn_self _)) fun y hy => ⟨rfl, (hne i y hy.2).symm⟩
  exact (congrArg (fun t : ℝ => (C.σ i : ℝ) * t) h1).trans (mul_neg _ _)

end Polyfold.EpGroupoid

namespace SFT

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {hn : 2 ≤ n} {hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions}

/-! ## 2. Opposite orientations -/

theorem isMeas_preimage_g {m : ℕ} {Θ : R.S.A.Obj → ℚ} {x : R.S.A.Obj} (C : R.S.A.X.OrientedTameStructure m Θ x) {K : Set (BldSpace δ)} (hK : MeasurableSet[borel (BldSpace δ)] K) : C.IsMeas (R.S.A.baseEP.epFormsInftyEval m).sheetNull (R.g ⁻¹' K) := fun _ =>
  SheetNullSets.isMeasIn_of_borel ((R.S.γ.continuous.comp R.S.A.X.continuous_π).borel_measurable hK)

/-- The sum of the integrals in the terms of `sheetSum`. -/
theorem sheetValue_eq_sheetSum {m : ℕ} (hm : 0 < m) {Θ : R.S.A.Obj → ℚ} {x : R.S.A.Obj} {C : R.S.A.X.OrientedTameStructure m Θ x} (hS : ∀ i, C.M i ∈ (R.S.A.baseEP.epFormsInftyEval m).sheets) (η : EpForm R m) {K : Set (BldSpace δ)} (hK : MeasurableSet[borel (BldSpace δ)] K) :
    sheetValue C η K = OrientedTameStructure.sheetSum ((R.S.A.baseEP.epFormsInftyEval m).sheetIntegration hm) C (R.S.A.baseEP.epFormsInftyOf m 0 η) (R.g ⁻¹' K) :=
  Finset.sum_congr rfl fun i _ => congrArg (fun t : ℝ => (C.σ i : ℝ) * t) (FormEval.msInteg_eq_integ hm (hS i) (C.orient i) _ ((isMeas_preimage_g C hK i).inter (SheetNullSets.isMeasIn_self _)))

namespace ConsistentPerturbation

variable (h : ConsistentPerturbation R 𝒰 Λ) {a : BClass H} {m : ℕ} {o o' : PtOrientation R hn hR} {V V' W : Set R.S.A.Obj}

set_option maxHeartbeats 4000000 in
include h in
/-- **The sheets for two opposite orientations** near a solution: the same sheets with the opposite orientations. -/
theorem exists_localStructure_pair (hm : 0 < m) (ho : IsContOver V o) (ho' : IsContOver V o') (hne : ∀ y ∈ V, ∀ hy, o' y hy ≠ o y hy) (hVW : V ⊆ W) (hW : W ⊆ indexClassPart R 𝒰 a m) {x : R.S.A.Obj} (hx : x ∈ V) (hpos : 0 < modelTheta R Λ x) :
    ∃ C C' : R.S.A.X.OrientedTameStructure m (W.indicator (modelTheta R Λ)) x, IsLocalStructure Λ o V W C ∧ IsLocalStructure Λ o' V W C' ∧
      ∀ (η : EpForm R m) (K : Set (BldSpace δ)), MeasurableSet[borel (BldSpace δ)] K → sheetValue C' η K = -sheetValue C η K := by
  have hF := (isTameFredholm_rep hn hR).1
  have hft := (isTameFredholm_rep hn hR).2
  have hsec := hasScPlusSectionsThrough_rep R
  have hxW := hW (hVW hx)
  have h0 : 0 < pullΛ R Λ (R.F x) := by
    have h1 : (0 : ℚ) < (pullΛ R Λ (R.F x) : ℚ) := hpos
    exact_mod_cast h1
  obtain ⟨K, hKV, hK⟩ := exists_kernelBranching_over hF hft hsec ho.1 hx (h.hasRepNear_classPart hxW.1) h0 (h.generalPos_classPart hxW.1 h0) (h.isIndexAt_of_mem hF hft hxW h0)
  have hc := K.framesContinuous_of_isContOn (isTame_rep R) hft hsec o ho hKV
  have hc' := K.framesContinuous_of_isContOn (isTame_rep R) hft hsec o' ho' hKV
  obtain ⟨C₀, o₀, hU₀, hC₀, hC₀', hne₀⟩ : ∃ (C₀ : R.S.A.X.OrientedTameStructure m (modelTheta R Λ) x) (o₀ : ∀ i, R.S.A.X.PObj.SubmanifoldOrientation (C₀.M i) m), C₀.U ⊆ V ∧ C₀.Represents (canOr Λ o) ∧ (C₀.reorient o₀).Represents (canOr Λ o') ∧
      ∀ i, ∀ y ∈ C₀.M i, (C₀.orient i).tangent y ≠ (o₀ i).tangent y :=
    ⟨K.toOrientedTame hc hK, (K.toOrientedTame hc' hK).orient, hKV, K.represents_toOrientedTame _ _ fun y hy hys => canonicalOrientation_eq (canonIndependent (pullΛ R Λ) hF.2 hsec o) K hy hys,
      K.represents_toOrientedTame hc' hK fun y hy hys => canonicalOrientation_eq (canonIndependent (pullΛ R Λ) hF.2 hsec o') K hy hys, fun i y hy => by
        change (hK i ▸ K.orient hc i).tangent y ≠ (hK i ▸ K.orient hc' i).tangent y
        rw [KernelBranching.tangent_cast_aux, KernelBranching.tangent_cast_aux]
        exact K.orTangent_ne hF.2 hsec hy (hne y (hKV (K.subset_U i hy)) _)⟩
  choose Z hZ hxZ hZs using fun i => (R.S.A.baseEP.epFormsInftyEval m).exists_mem_sheets (C₀.isSubmanifoldOfDim i) (C₀.mem_M i)
  obtain ⟨C, o₁, h1, h2, h3, h4, h5⟩ := C₀.exists_restrict_reorient _ hC₀ hC₀' hne₀ ((isOpen_iInter_of_finite hZ).inter ho.1) ⟨mem_iInter.2 hxZ, hx⟩
  have hUV : C.U ⊆ V := fun y hy => (h4 hy).2
  have hrep : ∀ (o₂ : PtOrientation R hn hR) (C₂ : R.S.A.X.OrientedTameStructure m (modelTheta R Λ) x) (hU : ∀ y ∈ C₂.U, W.indicator (modelTheta R Λ) y = modelTheta R Λ y), C₂.U ⊆ V → C₂.Represents (canOr Λ o₂) → (C₂.congrTheta hU).Represents (extT W (modelTheta R Λ) (canOr Λ o₂)) := fun o₂ C₂ hU hC₂V hC₂ y hy hys => by
    change _ = C₂.toOriented.orientedSum y
    have hy' : y ∈ C₂.U := hy
    by_cases hyΘ : y ∈ EpGroupoid.supp (modelTheta R Λ)
    · rw [extT, indicator_of_mem (s := W ∩ EpGroupoid.supp (modelTheta R Λ)) ⟨hVW (hC₂V hy'), hyΘ⟩]
      exact hC₂ y hy' hys
    · rw [extT, indicator_of_notMem fun h1 => hyΘ h1.2, C₂.orientedSum_eq_sum_ite]
      exact (Finset.sum_eq_zero fun i _ => if_neg fun h1 => hyΘ ((LocalBranchingStructure.mem_supp_iff C₂.toLocalBranchingStructure hy').2 ⟨i, h1⟩)).symm
  have hU : ∀ y ∈ C.U, W.indicator (modelTheta R Λ) y = modelTheta R Λ y := fun y hy => indicator_of_mem (hVW (hUV hy)) _
  have hS : ∀ i, C.M i ∈ (R.S.A.baseEP.epFormsInftyEval m).sheets := fun i => by
    obtain ⟨j, hj⟩ := h5 i
    have h6 : C.M i = (C₀.M j ∩ Z j) ∩ C.U := by
      rw [hj]
      ext y
      exact ⟨fun hy => ⟨⟨hy.1, mem_iInter.1 (h4 hy.2).1 j⟩, hy.2⟩, fun hy => ⟨hy.1.1, hy.2⟩⟩
    rw [h6]
    exact FormEval.inter_mem_sheets (hZs j) C.isOpen_U
  refine ⟨C.congrTheta hU, (C.reorient o₁).congrTheta hU, ⟨hUV, hS, hrep o C hU hUV h1⟩, ⟨hUV, hS, hrep o' (C.reorient o₁) hU hUV h2⟩, fun η K₁ hK₁ => ?_⟩
  have h7 := OrientedTameStructure.sheetSum_reorient ((R.S.A.baseEP.epFormsInftyEval m).sheetIntegration hm) C o₁ hS h3 (R.S.A.baseEP.epFormsInftyOf m 0 η) (isMeas_preimage_g C hK₁)
  rw [sheetValue_eq_sheetSum hm (C := (C.reorient o₁).congrTheta hU) hS η hK₁, sheetValue_eq_sheetSum hm (C := C.congrTheta hU) hS η hK₁]
  exact h7

/-! ## 3. The change of the object -/

/-- The tangent map of the inverse branch: at `w` in the source set of the sheet of `φ`, the derivative of `φ̂` is that of the morphism `(s|U(φ))⁻¹(w)`. -/
theorem _root_.Polyfold.EpGroupoid.tangentMor_srcInv {Obj Mor : Type 1} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] (X : EpGroupoid Obj Mor) (φ : Mor) {w : Obj} (hw : w ∈ (X.sheetAt φ).srcSet)
    {α : X.PObj.TangentSpace} (hα : X.PObj.levelVal 1 (X.PObj.tangentProj α) = w) : X.tangentMor ((X.sheetAt φ).srcInv w) α = MPolyfold.tangentMapOn (X.isScDiffeoOn_hat φ).isScSmoothOn α := by
  have hd := (X.sheetAt φ).isScDiffeoOn_src
  have hψS : (X.sheetAt φ).srcInv w ∈ (X.sheetAt φ).carrier := hd.symm.mapsTo hw
  have hsrcψ : X.src ((X.sheetAt φ).srcInv w) = w := hd.right_inv w hw
  have hψ1 : (X.sheetAt φ).srcInv w ∈ X.PMor.levelSet 1 := (X.mem_levelSet_src_iff _ 1).1 (by rw [hsrcψ, ← hα]; exact MPolyfold.levelVal_mem _)
  obtain ⟨v, hv, rfl⟩ := X.exists_tSrc_eq' hψ1 (hα.trans hsrcψ.symm)
  have hvS : X.tBase v ∈ (X.sheetAt φ).carrier := by rw [hv]; exact hψS
  have hαS : X.tSrc v ∈ X.PObj.tangentPreimage (X.sheetAt φ).srcSet := by
    change X.PObj.levelVal 1 (X.PObj.tangentProj (X.tSrc v)) ∈ (X.sheetAt φ).srcSet
    rw [hα]; exact hw
  have key : X.tangentMor (X.tBase v) (X.tSrc v) = X.tTgt v := X.tangentMor_tSrc v
  rw [hv] at key
  rw [key]
  have h1 := MPolyfold.tangentMap_tangentMapOn X.isScSmoothMap_tgt hd.isScSmoothOn_inv hαS
  rw [tangentMapOn_srcInv_tSrc hd hvS] at h1
  change MPolyfold.tangentMap X.isScSmoothMap_tgt v = _
  rw [h1]
  exact MPolyfold.tangentMapOn_congr _ _ hd.isScSmoothOn_inv.isOpen subset_rfl subset_rfl (fun _ _ => rfl) hαS

include h in
/-- **The weighted oriented tangent spaces of the sheets at the two ends of a morphism `ψ`**, for orientations with `ψ_* o(a) = o'(a')`. -/
theorem sum_sheets_mor {x x' : R.S.A.Obj} (hWa : W ⊆ classPart R 𝒰 a) {C : R.S.A.X.OrientedTameStructure m (W.indicator (modelTheta R Λ)) x} {C' : R.S.A.X.OrientedTameStructure m (W.indicator (modelTheta R Λ)) x'}
    (hC : C.Represents (extT W (modelTheta R Λ) (canOr Λ o))) (hC' : C'.Represents (extT W (modelTheta R Λ) (canOr Λ o'))) (ψ : R.S.A.Mor) {y y' : R.S.A.X.PObj.Level 1} (hy : R.S.A.X.PObj.levelVal 1 y = R.S.A.X.src ψ) (hy' : R.S.A.X.PObj.levelVal 1 y' = R.S.A.X.tgt ψ)
    (hs : R.S.A.X.PObj.levelVal 1 y ∈ R.S.A.X.PObj.smoothSet) (hs' : R.S.A.X.PObj.levelVal 1 y' ∈ R.S.A.X.PObj.smoothSet) {i₀ : C.ι} (hi₀ : R.S.A.X.PObj.levelVal 1 y ∈ C.M i₀) {j₀ : C'.ι} (hj₀ : R.S.A.X.PObj.levelVal 1 y' ∈ C'.M j₀)
    (he : R.S.A.E.orMor (isTameFredholm_rep hn hR).1 (hasScPlusSectionsThrough_rep R) ψ hy.symm hy'.symm hs hs' (o _ hs) = o' _ hs') {τ : R.S.A.X.PObj.TangentSpace → R.S.A.X.PObj.TangentSpace}
    (hτ : ∀ α, R.S.A.X.PObj.levelVal 1 (R.S.A.X.PObj.tangentProj α) = R.S.A.X.PObj.levelVal 1 y → R.S.A.X.tangentMor ψ α = τ α) (F : R.S.A.X.PObj.OrTangent → ℚ) :
    open Classical in (∑ j, if R.S.A.X.PObj.levelVal 1 y' ∈ C'.M j then C'.σ j * F ((C'.orient j).tangent (R.S.A.X.PObj.levelVal 1 y')) else 0) =
      ∑ i, if R.S.A.X.PObj.levelVal 1 y ∈ C.M i then C.σ i * F (((C.orient i).tangent (R.S.A.X.PObj.levelVal 1 y)).map τ) else 0 := by
  classical
  have hF := (isTameFredholm_rep hn hR).1
  have hft := (isTameFredholm_rep hn hR).2
  have hsec := hasScPlusSectionsThrough_rep R
  have hyW : R.S.A.X.PObj.levelVal 1 y ∈ W := by
    have h1 := (LocalBranchingStructure.mem_supp_iff C.toLocalBranchingStructure (C.subset_U i₀ hi₀)).2 ⟨i₀, hi₀⟩
    rw [supp_indicator] at h1
    exact h1.1
  obtain ⟨h1, ⟨k⟩, -⟩ := h.branch_data (hF := hF) hft hWa hC hi₀
  obtain ⟨h1', ⟨k'⟩, -⟩ := h.branch_data (hF := hF) hft hWa hC' hj₀
  have h2 := OrientedTameStructure.sum_sheets_eq hF hsec o k k.mem_U hs C h1 fun g => F (g.map τ)
  have h2' := OrientedTameStructure.sum_sheets_eq hF hsec o' k' k'.mem_U hs' C' h1' F
  have h3 := linearization_functor_of_rep hF (isWFunctor_pullΛ (R := R) (Λ := Λ)) ψ (h.nonempty_localLinData (hWa hyW).1) hy hy'
  refine (Eq.trans ?_ h2').trans (Eq.trans ?_ (h2.symm.trans ?_))
  · exact Finset.sum_congr rfl fun _ _ => by congr
  · rw [h3, grfPush, Finsupp.sum_mapDomain_index (fun _ => by simp) fun _ a b => by push_cast; ring]
    refine Finset.sum_congr rfl fun L _ => congrArg _ (congrArg F ?_)
    rw [← he, linOr_conjOp hF hsec ψ _ hy hy' hs hs' (o _ hs) L]
    rcases isOrientedAt_linOr hF.2 hs hsec (o _ hs) L with h4 | h4
    · exact MPolyfold.OrTangent.push_congr (fun α hα => hτ α (h4.1 α hα)) fun v hv i => h4.mem_carrier hv i
    · refine MPolyfold.OrTangent.push_congr (fun α hα => ?_) ((show ∀ g : R.S.A.X.PObj.OrTangent, g = ⟨0, ∅, ∅⟩ → ∀ v ∈ g.frames, ∀ i, v i ∈ g.carrier from by rintro _ rfl v hv; exact absurd hv (notMem_empty v)) _ h4)
      rw [h4] at hα; exact absurd hα (notMem_empty α)
  · exact Finset.sum_congr rfl fun _ _ => by congr

set_option maxHeartbeats 800000 in
include h in
/-- The same statement for the points `w` and `φ̂(w)`, with the derivative of `φ̂`. -/
theorem sum_sheets_hat {x x' : R.S.A.Obj} (hWa : W ⊆ classPart R 𝒰 a) {C : R.S.A.X.OrientedTameStructure m (W.indicator (modelTheta R Λ)) x} {C' : R.S.A.X.OrientedTameStructure m (W.indicator (modelTheta R Λ)) x'}
    (hC : C.Represents (extT W (modelTheta R Λ) (canOr Λ o))) (hC' : C'.Represents (extT W (modelTheta R Λ) (canOr Λ o'))) (φ : R.S.A.Mor) {w w' : R.S.A.Obj} (hw : w ∈ (R.S.A.X.sheetAt φ).srcSet) (h3 : R.S.A.X.src ((R.S.A.X.sheetAt φ).srcInv w) = w) (h4 : R.S.A.X.tgt ((R.S.A.X.sheetAt φ).srcInv w) = w')
    (hs : w ∈ R.S.A.X.PObj.smoothSet) (hs' : w' ∈ R.S.A.X.PObj.smoothSet) {i₀ : C.ι} (hi₀ : w ∈ C.M i₀) {j₀ : C'.ι} (hj₀ : w' ∈ C'.M j₀)
    (he : R.S.A.E.orMor (isTameFredholm_rep hn hR).1 (hasScPlusSectionsThrough_rep R) ((R.S.A.X.sheetAt φ).srcInv w) h3 h4 hs hs' (o _ hs) = o' _ hs') (F : R.S.A.X.PObj.OrTangent → ℚ) :
    open Classical in (∑ j, if w' ∈ C'.M j then C'.σ j * F ((C'.orient j).tangent w') else 0) =
      ∑ i, if w ∈ C.M i then C.σ i * F (((C.orient i).tangent w).map (MPolyfold.tangentMapOn (R.S.A.X.isScDiffeoOn_hat φ).isScSmoothOn)) else 0 := by
  obtain ⟨y, rfl⟩ : ∃ y, R.S.A.X.PObj.levelVal 1 y = w := ⟨R.S.A.X.PObj.levelMk 1 w (mem_iInter.1 hs 1), R.S.A.X.PObj.levelVal_levelMk 1 _ _⟩
  obtain ⟨y', rfl⟩ : ∃ y', R.S.A.X.PObj.levelVal 1 y' = w' := ⟨R.S.A.X.PObj.levelMk 1 _ (mem_iInter.1 hs' 1), R.S.A.X.PObj.levelVal_levelMk 1 _ _⟩
  exact h.sum_sheets_mor hWa hC hC' _ h3.symm h4.symm hs hs' hi₀ hj₀ he (fun α hα => R.S.A.X.tangentMor_srcInv φ hw hα) F

end ConsistentPerturbation

end SFT
