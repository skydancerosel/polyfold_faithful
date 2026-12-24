import GWMemoir.General.JFamilyCylinderEnds

/-!
# Homotopies of sc-Fredholm sections and the extension of perturbations over `[0, 1] × X`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, the paragraph after Remark 1.13; HWZ, *Polyfold and
Fredholm Theory*, Corollary 15.3.10.

A deformation of the data of the problem gives an arc of component-proper sc-Fredholm sections, that is, one sc-Fredholm
section `F` over `[0, 1] × X` with compact solution set.  Here `F` is constant in `t` near the two ends.  Two transversal
perturbations of the sections at the ends extend to a transversal perturbation of `F`.

## Main results

* `SectionHomotopy`: the arc of sections;
* `SectionHomotopy.exists_controlsCompactness_collar`: the pair `(Ñ, Ũ)` controlling the compactness of `F`, with the given
  pairs near the ends;
* **`SectionHomotopy.exists_transversal_extension`**: the extension of the perturbations.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter Module
open scoped ContDiff

noncomputable section

namespace GWMemoir.General

open Polyfold Polyfold.SBLocalization Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold
  Polyfold.Linearization15 Polyfold.EpGroupoid Polyfold.SEP Polyfold.UnitCube

universe u

variable {A : SEP.{u}}

/-- **An arc of sc-Fredholm sections from `f₀` to `f₁`**: one sc-Fredholm section functor `F` over `[0, 1] × X` with compact
solution set, equal to `(t, x) ↦ (t, f₀(x))` for `t < 1/3` and to `(t, x) ↦ (t, f₁(x))` for `t > 2/3`. -/
structure SectionHomotopy {f₀ f₁ : A.Obj → A.W} (h₀ : IsSection A.P f₀) (h₁ : IsSection A.P f₁) where
  /-- The section over `[0, 1] × X`. -/
  F : (A.cubeSEP 1).Obj → (A.cubeSEP 1).W
  isFredholm : (A.cubeSEP 1).E.IsScFredholmSectionFunctor F
  isTame : (A.cubeSEP 1).B.IsScFredholmSectionTame F
  eq_zero : ∀ z, cubeT z < 1 / 3 → F z = cubeLiftEp (n := 1) f₀ h₀ z
  eq_one : ∀ z, 2 / 3 < cubeT z → F z = cubeLiftEp (n := 1) f₁ h₁ z
  isCompact : (A.cubeSEP 1).E.HasCompactSolutionSetEp F

/-! ## 1. The controlling pair -/

section Control

lemma isOpen_cubeT_lt (a : ℝ) : IsOpen {z : (A.cubeSEP 1).Obj | cubeT z < a} := isOpen_lt continuous_cubeT continuous_const

lemma isOpen_lt_cubeT (a : ℝ) : IsOpen {z : (A.cubeSEP 1).Obj | a < cubeT z} := isOpen_lt continuous_const continuous_cubeT

/-- The product of a set of times and a saturated set is saturated. -/
lemma isSaturated_cubeT_prod (T : Set ℝ) {U : Set A.Obj} (hU : A.X.IsSaturated U) :
    (A.cubeSEP 1).X.IsSaturated {z : (A.cubeSEP 1).Obj | cubeT z ∈ T ∧ z.2 ∈ U} :=
  A.X.isSaturated_prod_cubeProd 1 {q : Fin 1 → unitInterval | (q 0 : ℝ) ∈ T} hU

lemma isSaturated_union {B : SEP.{u}} {U V : Set B.Obj} (hU : B.X.IsSaturated U) (hV : B.X.IsSaturated V) :
    B.X.IsSaturated (U ∪ V) := by
  unfold GroupoidStr.IsSaturated at hU hV ⊢
  rw [image_union, preimage_union, hU, hV]

variable {f₀ f₁ : A.Obj → A.W} {h₀ : IsSection A.P f₀} {h₁ : IsSection A.P f₁} (H : SectionHomotopy h₀ h₁)

/-- **A controlling pair `(Ñ, Ũ)` for `F`** which contains the given ones near the ends: `Ñ` is the collar norm and
`Ũ ⊇ [0, 1/4) × U⁰ ∪ (3/4, 1] × U¹`. -/
theorem SectionHomotopy.exists_controlsCompactness_collar {N₀ N₁ : A.B.One → ℝ} {U₀ U₁ : Set A.Obj}
    (hc₀ : ControlsCompactness A f₀ N₀ U₀) (hc₁ : ControlsCompactness A f₁ N₁ U₁) :
    ∃ U : Set (A.cubeSEP 1).Obj, ControlsCompactness (A.cubeSEP 1) H.F (collarAuxNorm A N₀ N₁) U ∧
      (∀ z, cubeT z < 1 / 4 → z.2 ∈ U₀ → z ∈ U) ∧ ∀ z, 3 / 4 < cubeT z → z.2 ∈ U₁ → z ∈ U := by
  have := MPolyfold.paracompactSpace_prod (cubePolyfold 1) A.X.PObj
  have := MPolyfold.paracompactSpace_prod (cubePolyfold 1) A.X.PMor
  obtain ⟨V, hN, hVo, hVs, hSV, hCV⟩ :=
    exists_controlsCompactness H.isFredholm H.isCompact (isAuxNorm_collarAuxNorm hc₀.1 hc₁.1)
  obtain ⟨hN₀, hU₀o, hU₀s, -, hC₀⟩ := hc₀
  obtain ⟨hN₁, hU₁o, hU₁s, -, hC₁⟩ := hc₁
  let W₀ : Set (A.cubeSEP 1).Obj := {z | cubeT z ∈ Iio (1 / 4 : ℝ) ∧ z.2 ∈ U₀}
  let W₁ : Set (A.cubeSEP 1).Obj := {z | cubeT z ∈ Ioi (3 / 4 : ℝ) ∧ z.2 ∈ U₁}
  have hW₀ : IsOpen W₀ := (isOpen_cubeT_lt _).inter (hU₀o.preimage continuous_snd)
  have hW₁ : IsOpen W₁ := (isOpen_lt_cubeT _).inter (hU₁o.preimage continuous_snd)
  refine ⟨V ∪ (W₀ ∪ W₁), ⟨hN, hVo.union (hW₀.union hW₁), isSaturated_union hVs
    (isSaturated_union (isSaturated_cubeT_prod _ hU₀s) (isSaturated_cubeT_prod _ hU₁s)),
    hSV.trans subset_union_left, ?_⟩, fun z hz h => Or.inr (Or.inl ⟨hz, h⟩), fun z hz h => Or.inr (Or.inr ⟨hz, h⟩)⟩
  set S₀ := {x ∈ U₀ | A.B.AuxLe N₀ (f₀ x) 1}
  set S₁ := {x ∈ U₁ | A.B.AuxLe N₁ (f₁ x) 1}
  set SV := {z ∈ V | (A.cubeSEP 1).B.AuxLe (collarAuxNorm A N₀ N₁) (H.F z) 1}
  have hsub : {z ∈ V ∪ (W₀ ∪ W₁) | (A.cubeSEP 1).B.AuxLe (collarAuxNorm A N₀ N₁) (H.F z) 1} ⊆
      SV ∪ (univ ×ˢ S₀ ∪ univ ×ˢ S₁) := by
    rintro ⟨q, x⟩ ⟨hz, hle⟩
    rcases hz with hz | ⟨hq, hx⟩ | ⟨hq, hx⟩
    · exact Or.inl ⟨hz, hle⟩
    · have hq' : (q 0 : ℝ) < 1 / 4 := hq
      rw [H.eq_zero (q, x) (show (q 0 : ℝ) < 1 / 3 by linarith)] at hle
      obtain ⟨hy, hle⟩ := hle
      have hmem : f₀ x ∈ A.B.oneSet := by
        have := A.B.paracompactSpace_pullback ((cubePolyfold 1).prod A.X.PObj) (A.X.cubeProj 1).obj
        exact (StrongBundle.pullback_mem_oneSet_iff (A.X.cubeProj 1).isScSmoothMap_obj _).1 hy
      have ht : cubeTime ((A.cubeSEP 1).B.oneMk (cubeLiftEp (n := 1) f₀ h₀ (q, x)) hy) = (q 0 : ℝ) := rfl
      refine Or.inr (Or.inl ⟨mem_univ _, hx, hmem, ?_⟩)
      refine le_trans ?_ ((le_max_left _ _).trans hle)
      rw [ht, collarWeight₀_eq_one (by linarith), one_mul]
      exact (cubeAuxNorm_eq _ _ rfl).ge
    · have hq' : 3 / 4 < (q 0 : ℝ) := hq
      rw [H.eq_one (q, x) (show 2 / 3 < (q 0 : ℝ) by linarith)] at hle
      obtain ⟨hy, hle⟩ := hle
      have hmem : f₁ x ∈ A.B.oneSet := by
        have := A.B.paracompactSpace_pullback ((cubePolyfold 1).prod A.X.PObj) (A.X.cubeProj 1).obj
        exact (StrongBundle.pullback_mem_oneSet_iff (A.X.cubeProj 1).isScSmoothMap_obj _).1 hy
      have ht : cubeTime ((A.cubeSEP 1).B.oneMk (cubeLiftEp (n := 1) f₁ h₁ (q, x)) hy) = (q 0 : ℝ) := rfl
      refine Or.inr (Or.inr ⟨mem_univ _, hx, hmem, ?_⟩)
      refine le_trans ?_ ((le_max_right _ _).trans hle)
      rw [ht, collarWeight₁_eq_one (by linarith), one_mul]
      exact (cubeAuxNorm_eq _ _ rfl).ge
  have hK := hCV.union ((isCompact_closure_image_π_cube (n := 1) hC₀).union (isCompact_closure_image_π_cube (n := 1) hC₁))
  rw [← closure_union, ← closure_union] at hK
  refine hK.of_isClosed_subset isClosed_closure (closure_mono ?_)
  rintro o ⟨z, hz, rfl⟩
  rcases hsub hz with h | h | h
  · exact Or.inl ⟨z, h, rfl⟩
  · exact Or.inr (Or.inl ⟨z, h, rfl⟩)
  · exact Or.inr (Or.inr ⟨z, h, rfl⟩)

end Control

/-! ## 2. The extension of the perturbations -/

/-- The domain support of the extension of the data at the ends lies over `t ≤ 1/6` and `t ≥ 5/6`. -/
theorem domSupp_cylExtension_subset_collar {Λ₀ Λ₁ : A.W → ℚ≥0} {U₀ U₁ : Set A.Obj} (h₀ : domSupp Λ₀ ⊆ U₀)
    (h₁ : domSupp Λ₁ ⊆ U₁) : domSupp (cylExtension Λ₀ Λ₁) ⊆
      {z : (A.cubeSEP 1).Obj | (cubeT z ≤ 1 / 6 ∧ z.2 ∈ U₀) ∨ (5 / 6 ≤ cubeT z ∧ z.2 ∈ U₁)} := by
  refine (domSupp_multisectionAdd_subset _ _).trans ?_
  rintro z (hz | hz)
  · obtain ⟨hzt, hzd⟩ := domSupp_smulFun_subset (S := {p : (A.cubeSEP 1).Obj | cubeT p ≤ 1 / 6})
      _ (isClosed_le continuous_cubeT continuous_const) (fun x hx => by
        by_contra h
        exact hx (collarCut₀_eq_zero (le_of_lt (not_le.1 h)))) hz
    exact Or.inl ⟨hzt, h₀ (domSupp_cubePullMult_subset Λ₀ hzd)⟩
  · obtain ⟨hzt, hzd⟩ := domSupp_smulFun_subset (S := {p : (A.cubeSEP 1).Obj | 5 / 6 ≤ cubeT p})
      _ (isClosed_le continuous_const continuous_cubeT) (fun x hx => by
        by_contra h
        exact hx (collarCut₁_eq_zero (le_of_lt (not_le.1 h)))) hz
    exact Or.inr ⟨hzt, h₁ (domSupp_cubePullMult_subset Λ₁ hzd)⟩

/-- For `t ≤ 5/6` the extension does not depend on the data at `t = 1`. -/
lemma cylExtension_eq_of_le {Λ₀ Λ₁ Λ₁' : A.W → ℚ≥0} (h₀ : IsScPlusMultisection A Λ₀) {w : (A.cubeSEP 1).W}
    (hw : cubeT ((A.cubeSEP 1).P w) ≤ 5 / 6) : cylExtension Λ₀ Λ₁ w = cylExtension Λ₀ Λ₁' w := by
  have hz : ∀ Λ : A.W → ℚ≥0, ∀ w' : (A.cubeSEP 1).W, (A.cubeSEP 1).P w' = (A.cubeSEP 1).P w →
      multisectionSmulFun (fun p => collarCut₁ (cubeT p)) (cubePullMult Λ) w' = zeroMultisection (A.cubeSEP 1) w' :=
    fun Λ w' hw' => multisectionSmulFun_of_eq_zero (collarCut₁_eq_zero (by rw [hw']; exact hw))
  unfold cylExtension
  rw [multisectionAdd_eq_left_of_fib (isScPlusMultisection_smulFun_cubePull h₀ contDiff_collarCut₀) (hz Λ₁),
    multisectionAdd_eq_left_of_fib (isScPlusMultisection_smulFun_cubePull h₀ contDiff_collarCut₀) (hz Λ₁')]

/-- For `t ≥ 1/6` the extension does not depend on the data at `t = 0`. -/
lemma cylExtension_eq_of_ge {Λ₀ Λ₀' Λ₁ : A.W → ℚ≥0} (h₁ : IsScPlusMultisection A Λ₁) {w : (A.cubeSEP 1).W}
    (hw : 1 / 6 ≤ cubeT ((A.cubeSEP 1).P w)) : cylExtension Λ₀ Λ₁ w = cylExtension Λ₀' Λ₁ w := by
  have hz : ∀ Λ : A.W → ℚ≥0, ∀ w' : (A.cubeSEP 1).W, (A.cubeSEP 1).P w' = (A.cubeSEP 1).P w →
      multisectionSmulFun (fun p => collarCut₀ (cubeT p)) (cubePullMult Λ) w' = zeroMultisection (A.cubeSEP 1) w' :=
    fun Λ w' hw' => multisectionSmulFun_of_eq_zero (collarCut₀_eq_zero (by rw [hw']; exact hw))
  unfold cylExtension
  rw [multisectionAdd_comm, multisectionAdd_eq_left_of_fib (isScPlusMultisection_smulFun_cubePull h₁ contDiff_collarCut₁)
      (hz Λ₀), multisectionAdd_comm,
    multisectionAdd_eq_left_of_fib (isScPlusMultisection_smulFun_cubePull h₁ contDiff_collarCut₁) (hz Λ₀')]

set_option maxHeartbeats 1600000 in
/-- General position of the extension at the boundary points, for a constant family. -/
theorem isReducedOntoAtPt_cylExtension_self (hd : ∀ x, A.X.PObj.degIndex x = 0) {f : A.Obj → A.W}
    (hf : A.E.IsScFredholmSectionFunctor f) (hft : A.B.IsScFredholmSectionTame f) {Λ : A.W → ℚ≥0}
    (hΛ : IsScPlusMultisection A Λ) (htr : IsTransversal f Λ) (x : (A.cubeSEP 1).X.PObj.Level 1)
    (hx : (A.cubeSEP 1).X.PObj.levelVal 1 x ∈ (A.cubeSEP 1).X.PObj.boundary)
    (hpos : 0 < cylExtension Λ Λ (cubeLiftEp (n := 1) f hf.1.1.1 ((A.cubeSEP 1).X.PObj.levelVal 1 x))) :
    IsReducedOntoAtPt (cubeLiftEp (n := 1) f hf.1.1.1) (cylExtension Λ Λ) x := by
  have hX : A.X.IsTame := A.X.isTame_of_degIndex_eq_zero hd
  have hglue : ∀ w : (A.cubeSEP 1).W, (A.cubeSEP 1).P w ∈ (A.cubeSEP 1).X.PObj.boundary →
      cylExtension Λ Λ w = cubeGlue Λ Λ w := by
    intro w hw
    rcases (mem_boundary_cubeSEP_iff hX hd _).1 hw with h | h
    · rw [cylExtension_of_zero' hΛ h, cubeGlue_of_zero h]
    · rw [cylExtension_of_one' hΛ h, cubeGlue_of_one h]
  have hE := isScPlusMultisection_cylExtension hΛ hΛ
  have hPx : (A.cubeSEP 1).P (cubeLiftEp (n := 1) f hf.1.1.1 ((A.cubeSEP 1).X.PObj.levelVal 1 x)) ∈
      (A.cubeSEP 1).X.PObj.boundary := by
    rw [(isScFredholmSectionFunctor_cubeLiftEp (n := 1) hf hft).1.1.1]; exact hx
  exact isBoundaryFaceOnto_cubeGlue hd hf hft htr htr _ hE hglue x hx
    (mem_smoothSet_of_pos (isScFredholmSectionTame_cubeLiftEp (n := 1) hft) hE hpos) (by rw [← hglue _ hPx]; exact hpos)

section Extension

variable {f₀ f₁ : A.Obj → A.W} (hf₀ : A.E.IsScFredholmSectionFunctor f₀) (hft₀ : A.B.IsScFredholmSectionTame f₀)
  (hf₁ : A.E.IsScFredholmSectionFunctor f₁) (hft₁ : A.B.IsScFredholmSectionTame f₁)
  (H : SectionHomotopy hf₀.1.1.1 hf₁.1.1.1)

include hft₀ hft₁ in
set_option maxHeartbeats 1600000 in
/-- **The extension of transversal perturbations over an arc of sections** (Corollary 15.3.10 (3) for `F`): two transversal
perturbations `(Nⁱ, Uⁱ, Λⁱ)` of `fᵢ` are the restrictions of a perturbation `Λ̃` of `F` in general position, and `Λ̃ ∘ F` is a
compact branched ep⁺-subgroupoid. -/
theorem SectionHomotopy.exists_transversal_extension (hd : ∀ x, A.X.PObj.degIndex x = 0)
    (hpara : A.X.HasParacompactOrbitSpace) (hbump : A.X.AdmitsBumpFunctionsPointwise) {N₀ N₁ : A.B.One → ℝ}
    {U₀ U₁ : Set A.Obj} {Λ₀ Λ₁ : A.W → ℚ≥0} (hr₀ : IsTransversalPerturbation A f₀ N₀ U₀ Λ₀)
    (hr₁ : IsTransversalPerturbation A f₁ N₁ U₁ Λ₁) :
    ∃ Λ' : (A.cubeSEP 1).W → ℚ≥0, IsScPlusMultisection (A.cubeSEP 1) Λ' ∧
      (∀ w, ((cubeVal w).1.1 0 : ℝ) = 0 → Λ' w = Λ₀ (cubeVal w).2) ∧
      (∀ w, ((cubeVal w).1.1 0 : ℝ) = 1 → Λ' w = Λ₁ (cubeVal w).2) ∧
      IsTransversal H.F Λ' ∧ IsInGeneralPosition (A.cubeSEP 1) H.F Λ' ∧
      (A.cubeSEP 1).X.IsBranchedEpSubgroupoid (fun z => (Λ' (H.F z) : ℚ)) ∧
      (A.cubeSEP 1).X.IsCompactBranched (fun z => (Λ' (H.F z) : ℚ)) := by
  have := MPolyfold.paracompactSpace_prod (cubePolyfold 1) A.X.PObj
  have := MPolyfold.paracompactSpace_prod (cubePolyfold 1) A.X.PMor
  have hX : A.X.IsTame := A.X.isTame_of_degIndex_eq_zero hd
  have hXC : (A.cubeSEP 1).X.IsTame := A.X.isTame_cubeProd 1 hX
  have hbumpC : (A.cubeSEP 1).X.PObj.AdmitsBumpFunctions :=
    admitsBumpFunctions_prod_cube (n := 1) (A.X.theorem_12_3_2_1.1 hbump)
  obtain ⟨U, hcc, hU₀, hU₁⟩ := H.exists_controlsCompactness_collar hr₀.1 hr₁.1
  have h𝒰 : Nonempty (A.cubeSEP 1).X.GoodSystem := by
    obtain ⟨-, D, -⟩ := isStructurable_zeroMultisection (A := A.cubeSEP 1)
      (A.X.hasParacompactOrbitSpace_cubeProd (n := 1) hpara)
    exact ⟨D.𝒰⟩
  have hE := isScPlusMultisection_cylExtension hr₀.2.1 hr₁.2.1
  have hEdom : domSupp (cylExtension Λ₀ Λ₁) ⊆ U := fun z hz => by
    rcases domSupp_cylExtension_subset_collar hr₀.2.2.1 hr₁.2.2.1 hz with ⟨ht, h⟩ | ⟨ht, h⟩
    · exact hU₀ z (by linarith) h
    · exact hU₁ z (by linarith) h
  have hEN := pointwiseNorm_cylExtension_le hr₀.1.1 hr₁.1.1 hr₀.2.1 hr₁.2.1 hr₀.2.2.2.1 hr₁.2.2.2.1
  have hfC₀ := isScFredholmSectionFunctor_cubeLiftEp (n := 1) hf₀ hft₀
  have hfC₁ := isScFredholmSectionFunctor_cubeLiftEp (n := 1) hf₁ hft₁
  have hbd : ∀ x : (A.cubeSEP 1).X.PObj.Level 1,
      (A.cubeSEP 1).X.PObj.levelVal 1 x ∈ (A.cubeSEP 1).X.PObj.boundary →
      0 < cylExtension Λ₀ Λ₁ (H.F ((A.cubeSEP 1).X.PObj.levelVal 1 x)) →
      IsReducedOntoAtPt H.F (cylExtension Λ₀ Λ₁) x := by
    intro x hx hpos
    rcases (mem_boundary_cubeSEP_iff hX hd _).1 hx with h | h
    · have ht : cubeT ((A.cubeSEP 1).X.PObj.levelVal 1 x) < 1 / 3 := by
        change (((A.cubeSEP 1).X.PObj.levelVal 1 x).1 0 : ℝ) < 1 / 3
        rw [h]; norm_num
      have hΛe : ∀ w : (A.cubeSEP 1).W, (A.cubeSEP 1).P w ∈ {z : (A.cubeSEP 1).Obj | cubeT z < 1 / 3} →
          cylExtension Λ₀ Λ₀ w = cylExtension Λ₀ Λ₁ w := fun w hw =>
        cylExtension_eq_of_le hr₀.2.1 (by have : cubeT ((A.cubeSEP 1).P w) < 1 / 3 := hw; linarith)
      refine (isReducedOntoAtPt_iff_of_eqOn hfC₀ H.isFredholm (isScPlusMultisection_cylExtension hr₀.2.1 hr₀.2.1)
        (isOpen_cubeT_lt (1 / 3)) (fun z hz => (H.eq_zero z hz).symm) hΛe ht).1
        (isReducedOntoAtPt_cylExtension_self hd hf₀ hft₀ hr₀.2.1 hr₀.2.2.2.2 x hx ?_)
      rw [hΛe _ (by rw [hfC₀.1.1.1]; exact ht), ← H.eq_zero _ ht]
      exact hpos
    · have ht : 2 / 3 < cubeT ((A.cubeSEP 1).X.PObj.levelVal 1 x) := by
        change 2 / 3 < (((A.cubeSEP 1).X.PObj.levelVal 1 x).1 0 : ℝ)
        rw [h]; norm_num
      have hΛe : ∀ w : (A.cubeSEP 1).W, (A.cubeSEP 1).P w ∈ {z : (A.cubeSEP 1).Obj | 2 / 3 < cubeT z} →
          cylExtension Λ₁ Λ₁ w = cylExtension Λ₀ Λ₁ w := fun w hw =>
        cylExtension_eq_of_ge hr₁.2.1 (by have : 2 / 3 < cubeT ((A.cubeSEP 1).P w) := hw; linarith)
      refine (isReducedOntoAtPt_iff_of_eqOn hfC₁ H.isFredholm (isScPlusMultisection_cylExtension hr₁.2.1 hr₁.2.1)
        (isOpen_lt_cubeT (2 / 3)) (fun z hz => (H.eq_one z hz).symm) hΛe ht).1
        (isReducedOntoAtPt_cylExtension_self hd hf₁ hft₁ hr₁.2.1 hr₁.2.2.2.2 x hx ?_)
      rw [hΛe _ (by rw [hfC₁.1.1.1]; exact ht), ← H.eq_one _ ht]
      exact hpos
  set h : (A.cubeSEP 1).Obj → ℝ := fun z => (1 + (collarCut₀ (cubeT z) + collarCut₁ (cubeT z))) / 2 with hdef
  have hhc : Continuous h :=
    (continuous_const.add ((contDiff_collarCut₀.continuous.comp continuous_cubeT).add
      (contDiff_collarCut₁.continuous.comp continuous_cubeT))).div_const 2
  have hh1 : ∀ z, h z ≤ 1 := fun z => by
    have := collarCut_add_le_one (cubeT z)
    rw [hdef]; dsimp only; linarith
  have hNle : ∀ z, pointwiseNorm (collarAuxNorm A N₀ N₁) (cylExtension Λ₀ Λ₁) z ≤ h z := fun z => by
    have := collarCut_add_le_one (cubeT z)
    have := hEN z
    rw [hdef]; dsimp only; linarith
  have hNlt : ∀ z ∉ (A.cubeSEP 1).X.PObj.boundary,
      pointwiseNorm (collarAuxNorm A N₀ N₁) (cylExtension Λ₀ Λ₁) z < h z := fun z hz => by
    have hz' := (not_congr (mem_boundary_cubeSEP_iff hX hd z)).1 hz
    rw [not_or] at hz'
    have t0 : (0 : ℝ) ≤ cubeT z := (z.1 0).2.1
    have t1 : cubeT z ≤ 1 := (z.1 0).2.2
    have := collarCut_add_lt_one (lt_of_le_of_ne t0 (Ne.symm hz'.1)) (lt_of_le_of_ne t1 hz'.2)
    have := hEN z
    rw [hdef]; dsimp only; linarith
  obtain ⟨Λ', hΛ', hbd', hdom', hN', htr', hgp'⟩ :=
    theorem_15_3_7_relative_of_le hXC hbumpC h𝒰 H.isFredholm H.isTame hcc hhc (fun _ => rfl) hh1 hE hEdom hNle hNlt hbd
  obtain ⟨hbr, hcpt⟩ := theorem_15_3_7_in_particular_hyp H.isFredholm H.isTame hcc hΛ'
    (fun z => (hN' z).trans (hh1 z)) hdom' hgp'
  have hbdry : ∀ w : (A.cubeSEP 1).W, ((cubeVal w).1.1 0 : ℝ) = 0 ∨ ((cubeVal w).1.1 0 : ℝ) = 1 →
      (A.cubeSEP 1).P w ∈ (A.cubeSEP 1).X.PObj.boundary := fun w hw => (mem_boundary_cubeSEP_iff hX hd _).2 hw
  exact ⟨Λ', hΛ', fun w hw => (hbd' w (hbdry w (Or.inl hw))).trans (cylExtension_of_zero' hr₀.2.1 hw),
    fun w hw => (hbd' w (hbdry w (Or.inr hw))).trans (cylExtension_of_one' hr₁.2.1 hw), htr', hgp', hbr, hcpt⟩

end Extension

end GWMemoir.General
