import GWMemoir.General.JFamilyHomotopyIntegral
import Polyfold.Chapter16.IndexZeroAllAdmissible

/-!
# The count is invariant along an arc of sc-Fredholm sections of index zero

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 and the paragraph after Remark 1.13; HWZ,
*Polyfold and Fredholm Theory*, Corollary 15.4.4 for the index `0`.

For sections of index `0` the solution sets of the perturbations are finite sets of weighted signed points, and the integral is
the weighted signed count.  Along an arc `F` of oriented sections the solution set of the extended perturbation is a weighted
compact one-dimensional cobordism.

## Main results

* `exists_arePointMatchedAt_of_eqOn`: the signs at the ends of the cobordism;
* **`count_eq_of_homotopy`**: the equality of the counts.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter Module

noncomputable section

namespace GWMemoir.General

open Polyfold Polyfold.SBLocalization Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold
  Polyfold.Linearization15 Polyfold.EpGroupoid Polyfold.SEP Polyfold.UnitCube

universe u

variable {A : SEP.{u}}

set_option maxHeartbeats 1600000 in
/-- **The point structures match near an end**, for canonical orientations given by `o` of `f` and by an orientation `o'` of `F`
which near the end is the product orientation. -/
theorem exists_arePointMatchedAt_of_eqOn (hd : ∀ x, A.X.PObj.degIndex x = 0) (hbump : A.X.PObj.AdmitsBumpFunctions)
    {f : A.Obj → A.W} (hf : A.E.IsScFredholmSectionFunctor f) (hft : A.B.IsScFredholmSectionTame f) (P : PointSolution A f)
    {F : (A.cubeSEP 1).Obj → (A.cubeSEP 1).W} (hF : (A.cubeSEP 1).E.IsScFredholmSectionFunctor F)
    {Λ' Λ'' : (A.cubeSEP 1).W → ℚ≥0} {Λ₀ Λ₁ : A.W → ℚ≥0} (hΛ'' : IsScPlusMultisection (A.cubeSEP 1) Λ'')
    (h0 : ∀ w, ((cubeVal w).1.1 0 : ℝ) = 0 → Λ'' w = Λ₀ (cubeVal w).2)
    (h1 : ∀ w, ((cubeVal w).1.1 0 : ℝ) = 1 → Λ'' w = Λ₁ (cubeVal w).2)
    (honto : IsBoundaryFaceOnto (cubeLiftEp (n := 1) f hf.1.1.1) (cubeGlue Λ₀ Λ₁))
    {i : unitInterval} {ε : ℝ} (hi : ((i : ℝ) = 0 ∧ ε = -1) ∨ ((i : ℝ) = 1 ∧ ε = 1))
    (hΛi : ∀ w, ((cubeVal w).1.1 0 : ℝ) = i → Λ'' w = P.Λ (cubeVal w).2)
    {V : Set (A.cubeSEP 1).Obj} (hV : IsOpen V) (hVi : ∀ x : A.Obj, (((fun _ => i), x) : (A.cubeSEP 1).Obj) ∈ V)
    (hFf : EqOn (cubeLiftEp (n := 1) f hf.1.1.1) F V) (hΛV : ∀ w, (A.cubeSEP 1).P w ∈ V → Λ'' w = Λ' w)
    {T' : (A.cubeSEP 1).Obj → (A.cubeSEP 1).X.PObj.OrTangent →₀ ℚ}
    (hΘ' : (A.cubeSEP 1).X.IsBranchedEpSubgroupoid (fun z => (Λ' (F z) : ℚ)))
    {hsec : A.B.HasScPlusSectionsThrough} {o : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hf.2 y hy}
    {hsec' : (A.cubeSEP 1).B.HasScPlusSectionsThrough}
    {o' : ∀ z (hz : z ∈ (A.cubeSEP 1).X.PObj.smoothSet), Orx F hF.2 z hz}
    (hP : IsKernelCanonical P.Λ hf.2 hsec o P.T) (hT' : IsKernelCanonical Λ' hF.2 hsec' o' T')
    (ho : OrientationsAgreeOn V (isScFredholmSectionFunctor_cubeLiftEp (n := 1) hf hft).2 hF.2
      (cubeOrientation hf hft hsec o) o') :
    ∀ x ∈ EpGroupoid.supp (fun z => (P.Λ (f z) : ℚ)),
      ∃ (C : A.X.OrientedTameStructure 0 (fun z => (P.Λ (f z) : ℚ)) x)
        (C' : (A.cubeSEP 1).X.OrientedTameStructure (0 + 1) (fun z => (Λ' (F z) : ℚ)) ((fun _ => i), x))
        (hCT' : C'.Represents T'),
        (∀ j, C.M j ∈ EpGroupoid.pointSheets A.X) ∧ C.Represents P.T ∧ ArePointMatchedAt (fun _ => i) C C' hΘ' hCT' ε := by
  classical
  intro x hx
  have hpos : 0 < P.Λ (f x) := by
    have h : (0 : ℚ) < (P.Λ (f x) : ℚ) := hx
    exact_mod_cast h
  have hi' : (i : ℝ) = 0 ∨ (i : ℝ) = 1 := hi.imp (fun h => h.1) (fun h => h.1)
  let S : ℕ → Set (Set A.Obj) := fun d => {N | d = 0 → N ∈ EpGroupoid.pointSheets A.X}
  have hS₁ : ∀ d N, A.X.PObj.IsSubmanifoldOfDim N d → x ∈ N →
      ∃ V : Set A.Obj, IsOpen V ∧ x ∈ V ∧ N ∩ V ∈ S d := fun d N hN hxN => by
    by_cases hd0 : d = 0
    · subst hd0
      obtain ⟨V, hV, hxV, hNV⟩ := MPolyfold.exists_isOpen_inter_subset_singleton_of_dim_zero hN
        (MPolyfold.hasTameInducedStructure_of_degIndex_eq_zero hN.1 fun a _ => hd a) hxN
      exact ⟨V, hV, hxV, fun _ => Or.inr ⟨x, hN.1.subset_smoothSet hxN,
        Subset.antisymm hNV (singleton_subset_iff.2 ⟨hxN, hxV⟩)⟩⟩
    · exact ⟨univ, isOpen_univ, mem_univ _, fun h => absurd h hd0⟩
  have hS₂ : ∀ d N V, N ∈ S d → IsOpen V → N ∩ V ∈ S d := fun d N V hN _ hd0 => by
    rcases hN hd0 with rfl | ⟨p, hp, rfl⟩
    · exact Or.inl (empty_inter V)
    · by_cases hpV : p ∈ V
      · exact Or.inr ⟨p, hp, inter_eq_left.2 (singleton_subset_iff.2 hpV)⟩
      · exact Or.inl (singleton_inter_eq_empty.2 hpV)
  obtain ⟨K₁, K, e, hKV, hσ, hU, hM, hstr, hKd, hKs, hcls⟩ :=
    exists_matched_structures_of_eqOn hd hf hft hΛ'' h0 h1 honto hi' hΛi hV hVi hpos S hS₁ hS₂
  have hfC := isScFredholmSectionFunctor_cubeLiftEp (n := 1) hf hft
  set K' := transferKernelBranching hfC.2.isScSmooth hV hFf hΛV hfC.1.1.1 K₁ hKV with hK'
  obtain ⟨C₀, -, hC₀⟩ := P.loc x hx
  have hn : ∀ j, K.dim j = 0 := fun j => by
    have hxs : x ∈ A.X.PObj.smoothSet := K.smooth j x (K.mem_M j)
    exact K.dim_eq_of_represents hf.2 hsec o (hP.2 x K x K.mem_U hxs) C₀ hC₀ hxs j
  have hn₁ : ∀ j, K₁.dim j = 0 + 1 := fun j => by rw [hKd j, hn]
  have hn' : ∀ j, K'.dim j = 0 + 1 := hn₁
  have hc := hP.1 x K
  have hc' := hT'.1 _ K'
  have hCT' : (K'.toOrientedTame hc' hn').Represents T' := K'.represents_toOrientedTame hc' hn' (hT'.2 _ K')
  have hCT : (K.toOrientedTame hc hn).Represents P.T := K.represents_toOrientedTame hc hn (hP.2 x K)
  have hSh : ∀ j, (K.toOrientedTame hc hn).M j ∈ EpGroupoid.pointSheets A.X := fun j => by
    obtain ⟨j', rfl⟩ := e.surjective j
    exact hcls j' (hn (e j'))
  have hbs : ∀ j, (K'.toOrientedTame hc' hn').boundarySheet j = (cubeFaceIncl A (fun _ => i)).obj '' K.M (e j) := hstr
  refine ⟨K.toOrientedTame hc hn, K'.toOrientedTame hc' hn', hCT', hSh, hCT, fun j => e j.1,
    fun a b h => Subtype.ext (e.injective h), fun i' hi' => ?_, fun j => hσ j.1, fun j => hbs j.1, fun y hy => hU y hy,
    fun j y hy => ?_⟩
  · refine absurd ⟨⟨e.symm i', ?_⟩, e.apply_symm_apply i'⟩ hi'
    exact Eq.mpr (congrArg Set.Nonempty (hbs (e.symm i'))) ⟨_, x, K.mem_M _, rfl⟩
  · have hyK : y ∈ K.M (e j.1) := hy
    have hy' : (((fun _ => i), y) : (A.cubeSEP 1).Obj) ∈ K₁.M j.1 := by
      have h := hyK
      rw [hM j.1] at h
      exact h
    obtain ⟨s, w, hsF, hwT, hτ, hfr₁⟩ := exists_signed_generator_cubeOrientation hbump hf hft
      hsec hsec' o (fun _ => i) K K₁ (e j.1) j.1 (hn _) (hn₁ _) (hKs j.1) hyK hy'
    have hfr := transferKernelBranching_frames hfC.2 hF.2 hV hFf hΛV hfC.1.1.1 hsec' ho K₁ hKV j.1 hy' _ hfr₁
    have hzB : (((fun _ => i), y) : (A.cubeSEP 1).Obj) ∈ (K'.toOrientedTame hc' hn').boundarySheet j.1 :=
      (Set.ext_iff.1 (hbs j.1) _).2 ⟨y, hyK, rfl⟩
    have hfr' : (fun _ : Fin (0 + 1) => w) ∈ ((K'.toOrientedTame hc' hn').orient j.1).frames ((fun _ => i), y) :=
      (mem_frames_cast_iff (A := A.cubeSEP 1) (hn' j.1) (K'.orient hc' j.1) ((fun _ => i), y) _).2 hfr
    have hfs : EpGroupoid.frameSign (X := A.X) (((K.toOrientedTame hc hn).orient (e j.1)).tangent y) = s := by
      change EpGroupoid.frameSign (X := A.X) ((hn (e j.1) ▸ K.orient hc (e j.1)).tangent y) = s
      rw [KernelBranching.tangent_cast_aux]
      unfold EpGroupoid.frameSign
      rcases hsF with ⟨rfl, hne⟩ | ⟨rfl, hne⟩
      · exact if_pos hne
      · exact if_neg hne
    rw [hfs]
    exact frameSign_boundaryOrient_of_generator (K'.toOrientedTame hc' hn') j.1 hzB hwT hfr' hi
      (hsF.imp And.left And.left) hτ

section Homotopy

variable {f₀ f₁ : A.Obj → A.W} (hf₀ : A.E.IsScFredholmSectionFunctor f₀) (hft₀ : A.B.IsScFredholmSectionTame f₀)
  (hf₁ : A.E.IsScFredholmSectionFunctor f₁) (hft₁ : A.B.IsScFredholmSectionTame f₁)
  (H : SectionHomotopy hf₀.1.1.1 hf₁.1.1.1)
  (hd : ∀ x, A.X.PObj.degIndex x = 0) (hpara : A.X.HasParacompactOrbitSpace)
  (hbump : A.X.AdmitsBumpFunctionsPointwise) (hsec : A.B.HasScPlusSectionsThrough)
  (hsec' : (A.cubeSEP 1).B.HasScPlusSectionsThrough)
  (o₀ : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f₀ hf₀.2 y hy)
  (o₁ : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f₁ hf₁.2 y hy)
  (ho₀ : haveI := paracompactSpace_rn_prod A.X.PObj
    haveI := paracompactSpace_rn_pullback A.B
    IsSectionOrientation f₀ hf₀.2 o₀)
  (ho₁ : haveI := paracompactSpace_rn_prod A.X.PObj
    haveI := paracompactSpace_rn_pullback A.B
    IsSectionOrientation f₁ hf₁.2 o₁)
  (o' : ∀ z (hz : z ∈ (A.cubeSEP 1).X.PObj.smoothSet), Orx H.F H.isFredholm.2 z hz)
  (ho' : haveI := paracompactSpace_rn_prod (A.cubeSEP 1).X.PObj
    haveI := paracompactSpace_rn_pullback (A.cubeSEP 1).B
    IsSectionOrientation H.F H.isFredholm.2 o')
  (hinv' : (A.cubeSEP 1).E.IsOrInvariant H.isFredholm hsec' o')
  (hag₀ : OrientationsAgreeOn {z : (A.cubeSEP 1).Obj | cubeT z < 1 / 3}
    (isScFredholmSectionFunctor_cubeLiftEp (n := 1) hf₀ hft₀).2 H.isFredholm.2 (cubeOrientation hf₀ hft₀ hsec o₀) o')
  (hag₁ : OrientationsAgreeOn {z : (A.cubeSEP 1).Obj | 2 / 3 < cubeT z}
    (isScFredholmSectionFunctor_cubeLiftEp (n := 1) hf₁ hft₁).2 H.isFredholm.2 (cubeOrientation hf₁ hft₁ hsec o₁) o')
  (hidx' : ∀ z ∈ (A.cubeSEP 1).X.PObj.smoothSet, (A.cubeSEP 1).B.IsIndexAt H.F z ((0 + 1 : ℕ) : ℤ))

include hd hpara hbump ho₀ ho₁ ho' hinv' hag₀ hag₁ hidx' in
set_option maxHeartbeats 3200000 in
/-- **The count is invariant along an arc of oriented sc-Fredholm sections of index `0`**: the statement of
`integral_eq_of_homotopy` for closed `0`-forms, that is, for the weighted signed count of the solutions. -/
theorem count_eq_of_homotopy {S₀ : PointSolution A f₀} {S₁ : PointSolution A f₁}
    {N₀ N₁ : A.B.One → ℝ} {U₀ U₁ : Set A.Obj} (hr₀ : IsTransversalPerturbation A f₀ N₀ U₀ S₀.Λ)
    (hr₁ : IsTransversalPerturbation A f₁ N₁ U₁ S₁.Λ) (hS₀ : IsCanonicalFor S₀.Λ hf₀.2 hsec o₀ 0 S₀.T)
    (hS₁ : IsCanonicalFor S₁.Λ hf₁.2 hsec o₁ 0 S₁.T) (τ : A.baseEP.epFormsInfty 0)
    (hτ : A.baseEP.epFormsInftyD 0 τ = 0) : S₀.count τ = S₁.count τ := by
  have := MPolyfold.paracompactSpace_prod (cubePolyfold 1) A.X.PObj
  have := MPolyfold.paracompactSpace_prod (cubePolyfold 1) A.X.PMor
  have hX : A.X.IsTame := A.X.isTame_of_degIndex_eq_zero hd
  have hXC : (A.cubeSEP 1).X.IsTame := A.X.isTame_cubeProd 1 hX
  have hbump' : A.X.PObj.AdmitsBumpFunctions := A.X.theorem_12_3_2_1.1 hbump
  have hbumpC : (A.cubeSEP 1).X.PObj.AdmitsBumpFunctions := admitsBumpFunctions_prod_cube hbump'
  obtain ⟨Λ', hΛ', e0, e1, htr, hgp, hΘ', hcpt'⟩ :=
    H.exists_transversal_extension hf₀ hft₀ hf₁ hft₁ hd hpara hbump hr₀ hr₁
  have hcan := H.isCanonicalFor hf₀ hf₁ hd hbump hsec' o' ho' hinv' hidx' hΛ' htr hgp
  have hk' := hcan.isKernelCanonical (canonContinuous Λ' hXC hbumpC H.isTame hsec' o' ho')
  have hP₀ := IsCanonicalFor.isKernelCanonical hS₀ (canonContinuous S₀.Λ hX hbump' hft₀ hsec o₀ ho₀)
  have hP₁ := IsCanonicalFor.isKernelCanonical hS₁ (canonContinuous S₁.Λ hX hbump' hft₁ hsec o₁ ho₁)
  have z0 : ((0 : unitInterval) : ℝ) = 0 := rfl
  have z1 : ((1 : unitInterval) : ℝ) = 1 := rfl
  obtain ⟨Λ₂, hΛ₂, hn₂, he₂⟩ := exists_multisection_near_zero hΛ' hr₀.2.1
  have e02 : ∀ w, ((cubeVal w).1.1 0 : ℝ) = 0 → Λ₂ w = S₀.Λ (cubeVal w).2 := fun w hw => by
    have hw' : cubeT ((A.cubeSEP 1).P w) = 0 := hw
    rw [hn₂ w (by rw [hw']; norm_num)]; exact e0 w hw
  obtain ⟨Λ₃, hΛ₃, hn₃, he₃⟩ := exists_multisection_near_one hΛ' hr₁.2.1
  have e13 : ∀ w, ((cubeVal w).1.1 0 : ℝ) = 1 → Λ₃ w = S₁.Λ (cubeVal w).2 := fun w hw => by
    have hw' : cubeT ((A.cubeSEP 1).P w) = 1 := hw
    rw [hn₃ w (by rw [hw']; norm_num)]; exact e1 w hw
  have hm₀ := exists_arePointMatchedAt_of_eqOn hd hbump' hf₀ hft₀ S₀ H.isFredholm hΛ₂ e02 he₂
    (isBoundaryFaceOnto_cubeGlue hd hf₀ hft₀ hr₀.2.2.2.2 hr₀.2.2.2.2) (i := 0) (Or.inl ⟨z0, rfl⟩) e02
    (isOpen_cubeT_lt (1 / 6)) (fun x => show ((0 : unitInterval) : ℝ) < 1 / 6 by rw [z0]; norm_num)
    (fun z hz => (H.eq_zero z (lt_trans hz (by norm_num))).symm) hn₂ hΘ' hP₀ hk'
    (hag₀.mono fun z (hz : cubeT z < 1 / 6) => lt_trans hz (by norm_num))
  have hm₁ := exists_arePointMatchedAt_of_eqOn hd hbump' hf₁ hft₁ S₁ H.isFredholm hΛ₃ he₃ e13
    (isBoundaryFaceOnto_cubeGlue hd hf₁ hft₁ hr₁.2.2.2.2 hr₁.2.2.2.2) (i := 1) (Or.inr ⟨z1, rfl⟩) e13
    (isOpen_lt_cubeT (5 / 6)) (fun x => show 5 / 6 < ((1 : unitInterval) : ℝ) by rw [z1]; norm_num)
    (fun z hz => (H.eq_one z (lt_trans (by norm_num) hz)).symm) hn₃ hΘ' hP₁ hk'
    (hag₁.mono fun z (hz : 5 / 6 < cubeT z) => lt_trans (by norm_num) hz)
  have hv₀ : ∀ z : (A.cubeSEP 1).Obj, (z.1 0 : ℝ) = 0 → Λ' (H.F z) = S₀.Λ (f₀ z.2) := fun z hz => by
    rw [H.eq_zero z (by change (z.1 0 : ℝ) < 1 / 3; rw [hz]; norm_num)]
    exact e0 _ hz
  have hv₁ : ∀ z : (A.cubeSEP 1).Obj, (z.1 0 : ℝ) = 1 → Λ' (H.F z) = S₁.Λ (f₁ z.2) := fun z hz => by
    rw [H.eq_one z (by change 2 / 3 < (z.1 0 : ℝ); rw [hz]; norm_num)]
    exact e1 _ hz
  have hdτ : (A.cubeSEP 1).baseEP.epFormsInftyD 0
      (EP.epFormsInftyPullback (A := (A.cubeSEP 1).baseEP) (B := A.baseEP) (A.X.cubeProj 1) 0 τ) = 0 := by
    have := LinearMap.congr_fun (EP.epFormsInftyD_comp_epFormsInftyPullback (A := (A.cubeSEP 1).baseEP) (B := A.baseEP)
      (A.X.cubeProj 1) 0) τ
    simp only [LinearMap.comp_apply] at this
    rw [this, hτ, map_zero]
  have E0 := boundaryBranchedMeasureDim1_cylEnd_of_pointMatched S₀.isBranched S₀.isCompact S₀.isOrientation S₀.loc hΘ' hcpt'
    hcan.1 hcan.loc (i := 0) (q := fun _ => 0) z0 (cylEndMap_mem_orbitSupp_of_eq (F := H.F) hv₀) hm₀ τ
  have E1 := boundaryBranchedMeasureDim1_cylEnd_of_pointMatched S₁.isBranched S₁.isCompact S₁.isOrientation S₁.loc hΘ' hcpt'
    hcan.1 hcan.loc (i := 1) (q := fun _ => 1) z1 (cylEndMap_mem_orbitSupp_of_eq (F := H.F) hv₁) hm₁ τ
  have hsum : (A.cubeSEP 1).baseEP.boundaryBranchedMeasureDim1 hΘ' hcpt' hcan.1 hcan.loc
      (EP.epFormsInftyPullback (A := (A.cubeSEP 1).baseEP) (B := A.baseEP) (A.X.cubeProj 1) 0 τ) univ =
        -1 * S₀.count τ + 1 * S₁.count τ :=
    (A.X.signedMeasure_univ_eq_cylEnds (boundary_cyl_time hd)
      ((A.X.cubeProd 1).borel_le_lebesgueSigmaBoundaryH (0 + 1) _)
      ((A.cubeSEP 1).baseEP.boundaryBranchedMeasureDim1 hΘ' hcpt' hcan.1 hcan.loc
        (EP.epFormsInftyPullback (A := (A.cubeSEP 1).baseEP) (B := A.baseEP) (A.X.cubeProj 1) 0 τ))).trans
      (congrArg₂ (· + ·) E0 E1)
  have hS := (A.cubeSEP 1).baseEP.theorem_9_5_17_dim1_all hΘ' hcpt' hcan.1 hcan.loc
    (EP.epFormsInftyPullback (A := (A.cubeSEP 1).baseEP) (B := A.baseEP) (A.X.cubeProj 1) 0 τ)
  rw [hdτ, tameBranchedIntegral_zero, hsum] at hS
  linarith

end Homotopy

end GWMemoir.General
