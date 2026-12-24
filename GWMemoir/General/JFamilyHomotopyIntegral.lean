import GWMemoir.General.JFamilyCylinderExtension

/-!
# The integral is invariant along an arc of sc-Fredholm sections

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 and the paragraph after Remark 1.13; HWZ,
*Polyfold and Fredholm Theory*, Corollary 15.4.4.

Let `F` be an arc of oriented sc-Fredholm sections over `[0, 1] × X` with compact solution set from `f₀` to `f₁`.  Then a closed
form has the same integral over the solution sets of transversal perturbations of `f₀` and of `f₁`.  The proof is the one of
Corollary 15.4.4: the perturbations extend over `[0, 1] × X`, the oriented solution set of the extension is a cobordism, and
Stokes' theorem applies.

## Main results

* `collarMultisection`: an sc⁺-multisection with prescribed values near one end and over the other end;
* `SectionHomotopy.isCanonicalFor`: the canonical orientation of the cobordism;
* **`integral_eq_of_homotopy`**: the equality of the integrals.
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

lemma OrientationsAgreeOn.mono {f g : A.Obj → A.W} {V V' : Set A.Obj} {hf : A.B.IsScFredholmSection f}
    {hg : A.B.IsScFredholmSection g} {o : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hf y hy}
    {o' : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx g hg y hy} (h : OrientationsAgreeOn V hf hg o o') (hV : V' ⊆ V) :
    OrientationsAgreeOn V' hf hg o o' :=
  fun y hys c hc hyc hcV => h y hys c hc hyc (hcV.trans hV)

/-! ## 1. Multisections with prescribed values near one end -/

/-- `(b ∘ t) ⊙ Λ' ⊕ (c ∘ t) ⊙ pr^*Λ`. -/
def collarMultisection (b c : ℝ → ℝ) (Λ' : (A.cubeSEP 1).W → ℚ≥0) (Λ : A.W → ℚ≥0) : (A.cubeSEP 1).W → ℚ≥0 :=
  multisectionAdd (multisectionSmulFun (fun p => b (cubeT p)) Λ') (multisectionSmulFun (fun p => c (cubeT p)) (cubePullMult Λ))

section Collar

variable {b c : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) {Λ' : (A.cubeSEP 1).W → ℚ≥0} {Λ : A.W → ℚ≥0}
  (hΛ' : IsScPlusMultisection (A.cubeSEP 1) Λ') (hΛ : IsScPlusMultisection A Λ)

include hb hΛ' in
lemma isScPlusMultisection_smulFun_cut :
    IsScPlusMultisection (A.cubeSEP 1) (multisectionSmulFun (fun p => b (cubeT p)) Λ') :=
  lemma_13_2_11 (fun _ => rfl) (isScSmoothMap_cylCut hb) hΛ'

include hb hc hΛ' hΛ in
theorem isScPlusMultisection_collarMultisection : IsScPlusMultisection (A.cubeSEP 1) (collarMultisection b c Λ' Λ) :=
  definition_13_2_9 (isScPlusMultisection_smulFun_cut hb hΛ') (isScPlusMultisection_smulFun_cubePull hΛ hc)

include hb hΛ' in
theorem collarMultisection_eq_left {w : (A.cubeSEP 1).W} (h1 : b (cubeT ((A.cubeSEP 1).P w)) = 1)
    (h0 : c (cubeT ((A.cubeSEP 1).P w)) = 0) : collarMultisection b c Λ' Λ w = Λ' w := by
  unfold collarMultisection
  rw [multisectionAdd_eq_left_of_fib (isScPlusMultisection_smulFun_cut hb hΛ') fun w' hw' =>
    multisectionSmulFun_of_eq_zero (by rw [hw']; exact h0), multisectionSmulFun_of_eq_one h1]

include hc hΛ in
theorem collarMultisection_eq_right {w : (A.cubeSEP 1).W} (h0 : b (cubeT ((A.cubeSEP 1).P w)) = 0)
    (h1 : c (cubeT ((A.cubeSEP 1).P w)) = 1) : collarMultisection b c Λ' Λ w = Λ (cubeVal w).2 := by
  unfold collarMultisection
  rw [multisectionAdd_comm, multisectionAdd_eq_left_of_fib (isScPlusMultisection_smulFun_cubePull hΛ hc) fun w' hw' =>
    multisectionSmulFun_of_eq_zero (by rw [hw']; exact h0), multisectionSmulFun_of_eq_one h1]
  rfl

end Collar

/-- A cut-off equal to `1` for `t ≤ 1/6` and to `0` for `t ≥ 1/3`. -/
def innerCut₀ (s : ℝ) : ℝ := Real.smoothTransition (2 - 6 * s)

/-- A cut-off equal to `0` for `t ≤ 2/3` and to `1` for `t ≥ 5/6`. -/
def innerCut₁ (s : ℝ) : ℝ := Real.smoothTransition (6 * s - 4)

lemma contDiff_innerCut₀ : ContDiff ℝ ∞ innerCut₀ :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

lemma contDiff_innerCut₁ : ContDiff ℝ ∞ innerCut₁ :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

lemma innerCut₀_eq_one {s : ℝ} (h : s ≤ 1 / 6) : innerCut₀ s = 1 := Real.smoothTransition.one_of_one_le (by linarith)

lemma innerCut₀_eq_zero {s : ℝ} (h : 1 / 3 ≤ s) : innerCut₀ s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)

lemma innerCut₁_eq_one {s : ℝ} (h : 5 / 6 ≤ s) : innerCut₁ s = 1 := Real.smoothTransition.one_of_one_le (by linarith)

lemma innerCut₁_eq_zero {s : ℝ} (h : s ≤ 2 / 3) : innerCut₁ s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)

/-- Near `t = 0` the values `Λ'`, over `t = 1` the values `Λ`. -/
theorem exists_multisection_near_zero {Λ' : (A.cubeSEP 1).W → ℚ≥0} {Λ : A.W → ℚ≥0}
    (hΛ' : IsScPlusMultisection (A.cubeSEP 1) Λ') (hΛ : IsScPlusMultisection A Λ) :
    ∃ Λ'' : (A.cubeSEP 1).W → ℚ≥0, IsScPlusMultisection (A.cubeSEP 1) Λ'' ∧
      (∀ w, cubeT ((A.cubeSEP 1).P w) < 1 / 6 → Λ'' w = Λ' w) ∧
      ∀ w, ((cubeVal w).1.1 0 : ℝ) = 1 → Λ'' w = Λ (cubeVal w).2 := by
  refine ⟨collarMultisection innerCut₀ collarCut₁ Λ' Λ,
    isScPlusMultisection_collarMultisection contDiff_innerCut₀ contDiff_collarCut₁ hΛ' hΛ, fun w hw => ?_, fun w hw => ?_⟩
  · exact collarMultisection_eq_left contDiff_innerCut₀ hΛ' (innerCut₀_eq_one hw.le) (collarCut₁_eq_zero (by linarith))
  · have hw' : cubeT ((A.cubeSEP 1).P w) = 1 := hw
    exact collarMultisection_eq_right contDiff_collarCut₁ hΛ (innerCut₀_eq_zero (by rw [hw']; norm_num))
      (collarCut₁_of_one_le hw'.ge)

/-- Near `t = 1` the values `Λ'`, over `t = 0` the values `Λ`. -/
theorem exists_multisection_near_one {Λ' : (A.cubeSEP 1).W → ℚ≥0} {Λ : A.W → ℚ≥0}
    (hΛ' : IsScPlusMultisection (A.cubeSEP 1) Λ') (hΛ : IsScPlusMultisection A Λ) :
    ∃ Λ'' : (A.cubeSEP 1).W → ℚ≥0, IsScPlusMultisection (A.cubeSEP 1) Λ'' ∧
      (∀ w, 5 / 6 < cubeT ((A.cubeSEP 1).P w) → Λ'' w = Λ' w) ∧
      ∀ w, ((cubeVal w).1.1 0 : ℝ) = 0 → Λ'' w = Λ (cubeVal w).2 := by
  refine ⟨collarMultisection innerCut₁ collarCut₀ Λ' Λ,
    isScPlusMultisection_collarMultisection contDiff_innerCut₁ contDiff_collarCut₀ hΛ' hΛ, fun w hw => ?_, fun w hw => ?_⟩
  · exact collarMultisection_eq_left contDiff_innerCut₁ hΛ' (innerCut₁_eq_one hw.le) (collarCut₀_eq_zero (by linarith))
  · have hw' : cubeT ((A.cubeSEP 1).P w) = 0 := hw
    exact collarMultisection_eq_right contDiff_collarCut₀ hΛ (innerCut₁_eq_zero (by rw [hw']; norm_num))
      (collarCut₀_of_nonpos hw'.le)

/-! ## 2. The solution set of the extension over the ends -/

/-- The end `i` of the boundary of `supp Θ̃` lies over `supp Θᵢ`, when `Λ̃(F(i, x)) = Λ(f(x))`. -/
theorem cylEndMap_mem_orbitSupp_of_eq {F : (A.cubeSEP 1).Obj → (A.cubeSEP 1).W} {Λ' : (A.cubeSEP 1).W → ℚ≥0}
    {f : A.Obj → A.W} {Λ : A.W → ℚ≥0} {i : ℝ} (h : ∀ z : (A.cubeSEP 1).Obj, (z.1 0 : ℝ) = i → Λ' (F z) = Λ (f z.2))
    (p : cylEnd (X := A.X) (fun z => (Λ' (F z) : ℚ)) i) : cylEndMap p ∈ A.X.orbitSupp (fun x => (Λ (f x) : ℚ)) := by
  obtain ⟨⟨o, z, hz, rfl⟩, hpi⟩ := p
  have hzt : (z.1 0 : ℝ) = i := by
    have : A.X.cylOrbitTime ((A.X.cubeProd 1).π z) = i := hpi
    rwa [cylOrbitTime_π] at this
  have hzb := ((A.cubeSEP 1).X.supp_boundaryTheta_subset _ hz)
  rw [A.X.cylEndMap_π _ z rfl]
  refine ⟨z.2, ?_, rfl⟩
  have hs : (0 : ℚ) < (Λ' (F z) : ℚ) := hzb.2
  rw [h z hzt] at hs
  exact hs

section Homotopy

variable {f₀ f₁ : A.Obj → A.W} (hf₀ : A.E.IsScFredholmSectionFunctor f₀) (hft₀ : A.B.IsScFredholmSectionTame f₀)
  (hf₁ : A.E.IsScFredholmSectionFunctor f₁) (hft₁ : A.B.IsScFredholmSectionTame f₁)
  (H : SectionHomotopy hf₀.1.1.1 hf₁.1.1.1)

/-- **The canonical orientation of the solution set of a perturbation of `F` in general position** (Theorem 15.4.1). -/
theorem SectionHomotopy.isCanonicalFor (hd : ∀ x, A.X.PObj.degIndex x = 0) (hbump : A.X.AdmitsBumpFunctionsPointwise)
    (hsec' : (A.cubeSEP 1).B.HasScPlusSectionsThrough)
    (o' : ∀ z (hz : z ∈ (A.cubeSEP 1).X.PObj.smoothSet), Orx H.F H.isFredholm.2 z hz)
    (ho' : haveI := paracompactSpace_rn_prod (A.cubeSEP 1).X.PObj
      haveI := paracompactSpace_rn_pullback (A.cubeSEP 1).B
      IsSectionOrientation H.F H.isFredholm.2 o')
    (hinv' : (A.cubeSEP 1).E.IsOrInvariant H.isFredholm hsec' o') {n : ℕ}
    (hidx' : ∀ z ∈ (A.cubeSEP 1).X.PObj.smoothSet, (A.cubeSEP 1).B.IsIndexAt H.F z (n : ℤ))
    {Λ' : (A.cubeSEP 1).W → ℚ≥0} (hΛ' : IsScPlusMultisection (A.cubeSEP 1) Λ') (htr : IsTransversal H.F Λ')
    (hgp : IsInGeneralPosition (A.cubeSEP 1) H.F Λ') :
    IsCanonicalFor Λ' H.isFredholm.2 hsec' o' n (canonicalOrientation Λ' H.isFredholm.2 hsec' o') := by
  have := MPolyfold.paracompactSpace_prod (cubePolyfold 1) A.X.PObj
  have := MPolyfold.paracompactSpace_prod (cubePolyfold 1) A.X.PMor
  have hX : A.X.IsTame := A.X.isTame_of_degIndex_eq_zero hd
  have hXC : (A.cubeSEP 1).X.IsTame := A.X.isTame_cubeProd 1 hX
  have hbumpC : (A.cubeSEP 1).X.PObj.AdmitsBumpFunctions :=
    admitsBumpFunctions_prod_cube (n := 1) (A.X.theorem_12_3_2_1.1 hbump)
  refine theorem_15_4_1 hXC hbumpC H.isFredholm H.isTame hΛ' hsec' o' hinv' ho'
    (isGoodPositionAt_of_transversal H.isFredholm H.isTame hΛ' htr fun z _ hpos =>
      isGoodPositionAt_of_isInGeneralPositionAt H.isFredholm H.isTame hΛ' hpos
        ((isInGeneralPosition_iff_forall_at H.isFredholm hΛ').1 hgp z hpos)) fun z hz => hidx' z ?_
  exact mem_smoothSet_of_pos H.isTame hΛ' (by exact_mod_cast hz)

variable (hd : ∀ x, A.X.PObj.degIndex x = 0) (hpara : A.X.HasParacompactOrbitSpace)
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
  {m : ℕ} (hidx₀ : ∀ x ∈ A.X.PObj.smoothSet, A.B.IsIndexAt f₀ x ((m + 1 : ℕ) : ℤ))
  (hidx₁ : ∀ x ∈ A.X.PObj.smoothSet, A.B.IsIndexAt f₁ x ((m + 1 : ℕ) : ℤ))
  (hidx' : ∀ z ∈ (A.cubeSEP 1).X.PObj.smoothSet, (A.cubeSEP 1).B.IsIndexAt H.F z ((m + 1 + 1 : ℕ) : ℤ))

include hd hpara hbump ho₀ ho₁ ho' hinv' hag₀ hag₁ hidx₀ hidx₁ hidx' in
set_option maxHeartbeats 3200000 in
/-- **The integral is invariant along an arc of oriented sc-Fredholm sections.**  Let `d_X ≡ 0`, `|X|` be paracompact, with
sc-smooth bump functions; let `F` be an arc of sections from `f₀` to `f₁` with compact solution set, with an orientation `o'` of
`F` which near the ends is the product orientation of `o₀`, `o₁`, and of index `m + 2`.  Then a closed form of degree `m + 1` has
the same integral over the canonically oriented solution sets of any transversal perturbations of `f₀` and of `f₁`. -/
theorem integral_eq_of_homotopy {S₀ : OrientedSolution A f₀ m} {S₁ : OrientedSolution A f₁ m}
    {N₀ N₁ : A.B.One → ℝ} {U₀ U₁ : Set A.Obj} (hr₀ : IsTransversalPerturbation A f₀ N₀ U₀ S₀.Λ)
    (hr₁ : IsTransversalPerturbation A f₁ N₁ U₁ S₁.Λ) (hS₀ : IsCanonicalFor S₀.Λ hf₀.2 hsec o₀ (m + 1) S₀.T)
    (hS₁ : IsCanonicalFor S₁.Λ hf₁.2 hsec o₁ (m + 1) S₁.T) (τ : A.baseEP.epFormsInfty (m + 1))
    (hτ : A.baseEP.epFormsInftyD (m + 1) τ = 0) : S₀.integral τ = S₁.integral τ := by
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
  have hconv₀ := cylinderKernelFrameConvention_of_isIndexAt hf₀ hft₀ hsec hsec' o₀ hidx₀ hbump' (fun _ => 0)
  have hconv₁ := cylinderKernelFrameConvention_of_isIndexAt hf₁ hft₁ hsec hsec' o₁ hidx₁ hbump' (fun _ => 1)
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
  have hm₀ := exists_areMatchedAt_of_eqOn hd hf₀ hft₀ S₀ H.isFredholm hΛ₂ e02 he₂
    (isBoundaryFaceOnto_cubeGlue hd hf₀ hft₀ hr₀.2.2.2.2 hr₀.2.2.2.2) (i := 0) (Or.inl ⟨z0, rfl⟩) e02
    (isOpen_cubeT_lt (1 / 6)) (fun x => show ((0 : unitInterval) : ℝ) < 1 / 6 by rw [z0]; norm_num)
    (fun z hz => (H.eq_zero z (lt_trans hz (by norm_num))).symm) hn₂ hΘ' hP₀ hk' hconv₀
    (hag₀.mono fun z (hz : cubeT z < 1 / 6) => lt_trans hz (by norm_num))
  have hm₁ := exists_areMatchedAt_of_eqOn hd hf₁ hft₁ S₁ H.isFredholm hΛ₃ he₃ e13
    (isBoundaryFaceOnto_cubeGlue hd hf₁ hft₁ hr₁.2.2.2.2 hr₁.2.2.2.2) (i := 1) (Or.inr ⟨z1, rfl⟩) e13
    (isOpen_lt_cubeT (5 / 6)) (fun x => show 5 / 6 < ((1 : unitInterval) : ℝ) by rw [z1]; norm_num)
    (fun z hz => (H.eq_one z (lt_trans (by norm_num) hz)).symm) hn₃ hΘ' hP₁ hk' hconv₁
    (hag₁.mono fun z (hz : 5 / 6 < cubeT z) => lt_trans (by norm_num) hz)
  have hv₀ : ∀ z : (A.cubeSEP 1).Obj, (z.1 0 : ℝ) = 0 → Λ' (H.F z) = S₀.Λ (f₀ z.2) := fun z hz => by
    rw [H.eq_zero z (by change (z.1 0 : ℝ) < 1 / 3; rw [hz]; norm_num)]
    exact e0 _ hz
  have hv₁ : ∀ z : (A.cubeSEP 1).Obj, (z.1 0 : ℝ) = 1 → Λ' (H.F z) = S₁.Λ (f₁ z.2) := fun z hz => by
    rw [H.eq_one z (by change 2 / 3 < (z.1 0 : ℝ); rw [hz]; norm_num)]
    exact e1 _ hz
  have hover₀ := cylEndMap_mem_orbitSupp_of_eq (F := H.F) (i := ((0 : unitInterval) : ℝ)) hv₀
  have hover₁ := cylEndMap_mem_orbitSupp_of_eq (F := H.F) (i := ((1 : unitInterval) : ℝ)) hv₁
  have hl₀ := Adm.isLocalEndIdentity_of_matched S₀ hΘ' hcpt' hcan.1 hcan.loc (i := 0) hover₀ hm₀
  have hl₁ := Adm.isLocalEndIdentity_of_matched S₁ hΘ' hcpt' hcan.1 hcan.loc (i := 1) hover₁ hm₁
  have hS := (A.cubeSEP 1).baseEP.theorem_9_5_17_all (Nat.succ_pos m) hΘ' hcpt' hcan.1 hcan.loc
    (EP.epFormsInftyPullback (A.X.cubeProj 1) (m + 1) τ)
  have hdτ : (A.cubeSEP 1).baseEP.epFormsInftyD (m + 1)
      (EP.epFormsInftyPullback (A.X.cubeProj 1) (m + 1) τ) = 0 := by
    have := LinearMap.congr_fun (EP.epFormsInftyD_comp_epFormsInftyPullback (A := (A.cubeSEP 1).baseEP) (B := A.baseEP)
      (A.X.cubeProj 1) (m + 1)) τ
    simp only [LinearMap.comp_apply] at this
    rw [this, hτ, map_zero]
  have r₀ := Adm.boundaryMeasure_cylEnd_of_local S₀ hΘ' hcpt' hcan.1 hcan.loc hover₀ hl₀ τ
  have r₁ := Adm.boundaryMeasure_cylEnd_of_local S₁ hΘ' hcpt' hcan.1 hcan.loc hover₁ hl₁ τ
  rw [z0] at r₀
  rw [z1] at r₁
  rw [hdτ, tameBranchedIntegral_zero, boundaryMeasure_cyl_univ hd (Nat.succ_pos m) hΘ' hcpt' hcan.1 hcan.loc, r₀, r₁] at hS
  linarith

end Homotopy

end GWMemoir.General
