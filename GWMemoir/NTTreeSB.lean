import GWMemoir.NTTreeLevels

/-!
# Smooth sections lie in the blocks on every level, on any tree of spheres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, p. 66 and §4: at a constant
map, a smooth section with matching values at the nodal pairs has its local representatives in
`H^{3+M,δ_M}` on every level `M` when `δ_M < 2π`.  On `twoSpheres` this is `smoothBlocks2L`
(`GWMemoir.LevelsNodesDense`, `GWMemoir.CokernelNodes`).

The argument is local at each nodal point: in a neck chart `φ` the neck representative of `ξ` is
`H ∘ ePol s₀` with `H(w) = β · (e_k*(ξ(φ⁻¹ w)) - e_k*(ξ(φ⁻¹ 0)))`, smooth, zero at `0` and for
`|w| > e^{-2πs₀}`, so it decays like `e^{-2πs}` with all derivatives (`memH_comp_ePol`).  The only
property of the surface used at the nodes is that `φ⁻¹ : ℂ → S` is smooth; the disc charts use
`ChartsOnto`.

* `NTNeckSymmSmooth`: the inverses of the neck charts are smooth on `ℂ`.
* `ntNeckFn`, `ntNeckCls_neckFn`, `ntNeckRep_eq`: the neck representative of a smooth section.
* `ntSmoothBlocksL`, `ntToBase_smoothBlocksL`, `ntIsRep_smoothBlocksL`,
  `ntSmoothBlocksL_mem_sectionSpace`, `ntSmoothBlocksL_mem_smoothLvl`.
* **`ntSmoothBlocksLv_of`**: `NTSmoothBlocksLv` on any nodal surface with `ChartsOnto` and
  `NTNeckSymmSmooth`, for `δ_m < 2π`.
* **`SphTree.ntSmoothBlocksLv`**: on every tree with the standard neck charts `nodeChart`;
  `ntSmoothBlocksLv_sphTree2`, `ntSmoothBlocksLv_chain3`.
* `SphTree.ntOntoHyp_of_formsDenseLv`: on a tree with the standard neck charts the hypotheses of
  the level analysis reduce to the density of the smooth forms (`NTFormsDenseLv`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The neck representative of a smooth section -/

section Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- The neck function of `f : ℂ → E`, coordinate `k`: `β · (e_k*(f w) - e_k*(f 0))`, the cut-off
`β` read in the coordinate `w = e^{-2π((s+s₀)+it)}`. -/
def ntNeckFn (f : ℂ → E) (k : Fin (Module.finrank ℝ E)) (s₀ : ℝ) (w : ℂ) : ℝ :=
  cutW s₀ w * (crd k (f w) - crd k (f 0))

theorem ntNeckCls_neckFn {f : ℂ → E} (hf : ContDiff ℝ ∞ f) (k : Fin (Module.finrank ℝ E))
    (s₀ : ℝ) : NeckCls (Real.exp (-2 * Real.pi * s₀)) (ntNeckFn f k s₀) := by
  have hgh : ContDiff ℝ ∞ fun w => crd k (f w) - crd k (f 0) :=
    ((crdL k).contDiff.comp hf).sub contDiff_const
  refine ⟨contDiff_iff_contDiffAt.2 fun w => ?_, ?_, fun w hw => ?_⟩
  · by_cases hw : w = 0
    · subst hw
      refine hgh.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (Real.exp_pos (-2 * Real.pi * (s₀ + 1)))]
        with w hw'
      by_cases hw0 : w = 0
      · subst hw0; simp [ntNeckFn]
      · rw [ntNeckFn, cutW_eq_one hw0 (mem_ball_zero_iff.1 hw'), one_mul]
    · exact (contDiffAt_cutW s₀ hw).mul hgh.contDiffAt
  · simp [ntNeckFn]
  · rw [ntNeckFn, cutW_eq_zero hw, zero_mul]

variable {m₀ : ℕ} {X : NodalSurface m₀} {q : Q}

variable (A : SectionAtlas (E := E) X (fun _ => q)) in
/-- **The inverses of the neck charts are smooth on `ℂ`**: `φ_j⁻¹ : ℂ → S` is smooth for every
neck chart `φ_j` of the atlas. -/
def NTNeckSymmSmooth : Prop := ∀ j, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (A.hol j).symm

variable {A : SectionAtlas (E := E) X (fun _ => q)}

/-- `φ_j⁻¹ 0` is the nodal point `x_j`. -/
lemma ntHol_symm_zero (j : Fin A.nn) : (A.hol j).symm 0 = A.node j := by
  obtain ⟨hs, h0, -⟩ := A.isHol j
  rw [← h0]
  exact (A.hol j).left_inv hs

/-- In any neck chart, the neck representative of `ξ` is `ntNeckFn (ξ ∘ φ_j⁻¹) ∘ ePol s₀`. -/
lemma ntNeckRep_eq (j : Fin A.nn) (k : Fin (Module.finrank ℝ E)) (ξ : Section E X) :
    neckRep A j k ξ = ntNeckFn (ξ ∘ (A.hol j).symm) k (A.s0 j) ∘ ePol (A.s0 j) := by
  funext p
  simp only [neckRep, neckConst, tcc_const_q, comp_apply, ntNeckFn, cutW_ePol, ntHol_symm_zero]
  rfl

variable {ξ : Section E X} (hξ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ ξ) (hA : NTNeckSymmSmooth A)

include hξ hA in
lemma ntNeckCls_neckRep (j : Fin A.nn) (k : Fin (Module.finrank ℝ E)) :
    NeckCls (Real.exp (-2 * Real.pi * A.s0 j)) (ntNeckFn (ξ ∘ (A.hol j).symm) k (A.s0 j)) :=
  ntNeckCls_neckFn (contMDiff_iff_contDiff.1 (hξ.comp (hA j))) k _

include hξ hA in
/-- **Decay at the nodes**: the neck representative of a smooth section and all its derivatives
are `O(e^{-2πs})`. -/
theorem ntNeckRep_decay (j : Fin A.nn) (k : Fin (Module.finrank ℝ E)) (a b : ℕ) :
    ∃ C, ∀ p : ℝ × ℝ, |pD a b (neckRep A j k ξ) p| ≤ C * Real.exp (-2 * Real.pi * p.1) := by
  obtain ⟨G, hG, e'⟩ := pD_comp_ePol (ntNeckCls_neckRep hξ hA j k) (A.s0 j) a b
  obtain ⟨M, hM⟩ := hG.bound
  refine ⟨M * Real.exp (-2 * Real.pi * A.s0 j), fun p => ?_⟩
  rw [ntNeckRep_eq, e', comp_apply]
  refine (hM _).trans (le_of_eq ?_)
  rw [norm_ePol, mul_assoc M, ← Real.exp_add]
  congr 2
  ring

include hξ hA in
theorem ntMemH_neckRep (j : Fin A.nn) (k : Fin (Module.finrank ℝ E)) (k' : ℕ) {δ₀ : ℝ}
    (hδ : δ₀ < 2 * Real.pi) : MemH k' δ₀ (neckRep A j k ξ) := by
  rw [ntNeckRep_eq]; exact memH_comp_ePol (ntNeckCls_neckRep hξ hA j k) k' hδ

include hξ hA in
theorem ntMemLp_neckRep (j : Fin A.nn) (k : Fin (Module.finrank ℝ E)) :
    MemLp (neckRep A j k ξ) 2 cyl := by
  rw [ntNeckRep_eq]; exact memLp_comp_ePol (ntNeckCls_neckRep hξ hA j k)

end Neck

/-! ## 2. The blocks of a smooth section on every level -/

section Blocks

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m₀ : ℕ} {X : NodalSurface m₀} {q : Q}

variable (A : SectionAtlas (E := E) X (fun _ => q)) in
/-- The disc representative `β · e_k*(ξ ∘ discPt)` of a section. -/
def ntSecDisc (ξ : Section E X) (i : Fin A.nd) (k : Fin (Module.finrank ℝ E)) (p : ℝ × ℝ) : ℝ :=
  discCut p * crd k (ξ (X.discPt (A.center i) (A.ε i) p))

variable {A : SectionAtlas (E := E) X (fun _ => q)} (hT : ChartsOnto X)
  {ξ : Section E X} (hξ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ ξ) (hA : NTNeckSymmSmooth A)

include hT hξ in
lemma ntContDiff_secDisc (i : Fin A.nd) (k : Fin (Module.finrank ℝ E)) :
    ContDiff ℝ ∞ (ntSecDisc A ξ i k) :=
  contDiff_discCut.mul ((crdL k).contDiff.comp (contMDiff_iff_contDiff.1
    (hξ.comp (contMDiff_discPt hT _ _))))

lemma ntTsupport_secDisc (i : Fin A.nd) (k : Fin (Module.finrank ℝ E)) :
    tsupport (ntSecDisc A ξ i k) ⊆ closedDisc :=
  (tsupport_mul_subset_left).trans tsupport_discCut

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The neck block `β (v⁺ - c) ∈ H^{3+M,δ_M}` of a smooth section, for `δ_M < 2π`. -/
def ntNeckHL (M : ℕ) (hδ : δ M < 2 * Real.pi) (j : Fin A.nn) (k : Fin (Module.finrank ℝ E)) :
    H (3 + M) (Neck.δ_nonneg δ h0 hmono M) :=
  (⟨(ntMemLp_neckRep hξ hA j k).toLp _,
    mem_Hsub_toLp _ (ntMemLp_neckRep hξ hA j k) (ntMemH_neckRep hξ hA j k (3 + M) hδ)⟩ :
    Hsub _ _)

/-- **The level-`M` blocks of a smooth section**, for `δ_M < 2π`. -/
def ntSmoothBlocksL (M : ℕ) (hδ : δ M < 2 * Real.pi) : (blocks A δ h0 hmono) M :=
  (fun ik => toHdisc (ntContDiff_secDisc hT hξ ik.1 ik.2) (ntTsupport_secDisc ik.1 ik.2) (3 + M)
      (Neck.δ_nonneg δ h0 hmono M),
    fun jk => (crd jk.2 (ξ (A.node jk.1)), ntNeckHL hξ hA δ h0 hmono M hδ jk.1 jk.2))

lemma ntToBase_smoothBlocksL (M : ℕ) (hδ : δ M < 2 * Real.pi) (hδ0 : δ 0 < 2 * Real.pi) :
    (blocks A δ h0 hmono).toBase M (ntSmoothBlocksL hT hξ hA δ h0 hmono M hδ) =
      ntSmoothBlocksL hT hξ hA δ h0 hmono 0 hδ0 := by
  refine Prod.ext (funext fun ik => ?_) (funext fun jk => ?_)
  · apply valCLM_injective (m := 3) (hδ := Neck.δ_nonneg δ h0 hmono 0)
    exact (val_blocks_toBase M _ ik).trans (val_toHdisc_eq (k := 3 + M)
      (hd := Neck.δ_nonneg δ h0 hmono M) (l := 3 + 0) (he := Neck.δ_nonneg δ h0 hmono 0)
        (ntContDiff_secDisc hT hξ ik.1 ik.2) (ntTsupport_secDisc ik.1 ik.2))
  · rw [neck_blocks_toBase]
    refine Prod.ext rfl (valCLM_injective ?_)
    exact Neck.val_toBase δ h0 hmono M _

theorem ntIsRep_smoothBlocksL (hδ0 : δ 0 < 2 * Real.pi) :
    IsRep ξ (ntSmoothBlocksL hT hξ hA δ h0 hmono 0 hδ0) := by
  refine ⟨fun i k => ?_, fun j k => ⟨rfl, ?_⟩⟩
  · refine (val_toHdisc (ntContDiff_secDisc hT hξ i k) (ntTsupport_secDisc i k) _ _).trans
      (Eventually.of_forall fun p => ?_)
    exact (discRep_const (X := X) (fun _ => rfl) A i k ξ p).symm
  · exact (ntMemLp_neckRep hξ hA j k).coeFn_toLp

/-- **A smooth section with matching values at the nodal pairs lies in `H^{3,δ₀}_c`**
(`sectionSpace`) for `δ₀ < 2π`. -/
theorem ntSmoothBlocksL_mem_sectionSpace (hm : IsMatchingSection X ξ)
    (hδ0 : δ 0 < 2 * Real.pi) :
    ntSmoothBlocksL hT hξ hA δ h0 hmono 0 hδ0 ∈ sectionSpace A δ h0 hmono :=
  Submodule.le_topologicalClosure _ ⟨ξ, isContSection_of_const (fun _ => rfl) hξ.continuous,
    hm, ntIsRep_smoothBlocksL hT hξ hA δ h0 hmono hδ0⟩

/-- **A smooth section is a smooth point of the section blocks** when `δ_m < 2π` for all `m`. -/
lemma ntSmoothBlocksL_mem_smoothLvl (hδ : ∀ m, δ m < 2 * Real.pi) (M : ℕ) :
    ntSmoothBlocksL hT hξ hA δ h0 hmono M (hδ M) ∈ (blocks A δ h0 hmono).smoothLvl M :=
  (blocks A δ h0 hmono).mem_smoothLvl_iff.2 fun k =>
    ⟨ntSmoothBlocksL hT hξ hA δ h0 hmono k (hδ k), by
      rw [ntToBase_smoothBlocksL hT hξ hA δ h0 hmono k (hδ k) (hδ 0),
        ntToBase_smoothBlocksL hT hξ hA δ h0 hmono M (hδ M) (hδ 0)]⟩

end Blocks

/-! ## 3. `NTSmoothBlocksLv` -/

section Main

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {q : Q}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **Smooth sections lie in the blocks on every level** on any nodal surface whose charts are onto
`ℝ²`, for an atlas at a constant map whose neck charts have smooth inverses on `ℂ`, and weights
`δ_m < 2π`. -/
theorem ntSmoothBlocksLv_of {m₀ : ℕ} {X : NodalSurface m₀} (hT : ChartsOnto X)
    {A : SectionAtlas (E := E) X (fun _ => q)} (hA : NTNeckSymmSmooth A)
    (hδ : ∀ n, δ n < 2 * Real.pi) : NTSmoothBlocksLv A δ h0 hmono := by
  intro ξ hξ hm M
  refine ⟨ntSmoothBlocksL hT hξ hA δ h0 hmono M (hδ M),
    ntSmoothBlocksL_mem_smoothLvl hT hξ hA δ h0 hmono hδ M, ?_, ?_⟩
  · rw [ntToBase_smoothBlocksL hT hξ hA δ h0 hmono M (hδ M) (hδ 0)]
    exact ntSmoothBlocksL_mem_sectionSpace hT hξ hA δ h0 hmono hm (hδ 0)
  · rw [ntToBase_smoothBlocksL hT hξ hA δ h0 hmono M (hδ M) (hδ 0)]
    exact ntIsRep_smoothBlocksL hT hξ hA δ h0 hmono (hδ 0)

/-- On a tree, the standard neck charts `nodeChart` have smooth inverses on `ℂ`. -/
theorem SphTree.ntNeckSymmSmooth {m : ℕ} (T : SphTree m)
    {A : SectionAtlas (E := E) T.X (fun _ => q)} (hA : T.IsStdNeck A) : NTNeckSymmSmooth A :=
  fun j => by rw [hA j]; exact T.contMDiff_nodeChart_symm _

/-- **Smooth sections lie in the blocks on every level, on every tree of spheres** with the
standard neck charts `nodeChart`, for weights `δ_m < 2π`. -/
theorem SphTree.ntSmoothBlocksLv {m : ℕ} (T : SphTree m)
    {A : SectionAtlas (E := E) T.X (fun _ => q)} (hA : T.IsStdNeck A)
    (hδ : ∀ n, δ n < 2 * Real.pi) : NTSmoothBlocksLv A δ h0 hmono :=
  ntSmoothBlocksLv_of δ h0 hmono T.chartsOnto (T.ntNeckSymmSmooth hA) hδ

/-- `NTSmoothBlocksLv` on `sphTree2`. -/
theorem ntSmoothBlocksLv_sphTree2 {A : SectionAtlas (E := E) sphTree2.X (fun _ => q)}
    (hA : sphTree2.IsStdNeck A) (hδ : ∀ n, δ n < 2 * Real.pi) : NTSmoothBlocksLv A δ h0 hmono :=
  sphTree2.ntSmoothBlocksLv δ h0 hmono hA hδ

/-- `NTSmoothBlocksLv` on the chain of three spheres. -/
theorem ntSmoothBlocksLv_chain3 {A : SectionAtlas (E := E) chain3.X (fun _ => q)}
    (hA : chain3.IsStdNeck A) (hδ : ∀ n, δ n < 2 * Real.pi) : NTSmoothBlocksLv A δ h0 hmono :=
  chain3.ntSmoothBlocksLv δ h0 hmono hA hδ

/-- **Witness**: the atlas of the chain of three spheres with the standard neck charts, and the
weights `nodeWeights`, satisfy `NTSmoothBlocksLv`. -/
theorem ntChain3_smoothBlocksLv :
    ∃ A : SectionAtlas (E := E2) chain3.X (fun _ => (pt 2 : S2)), chain3.IsStdNeck A ∧
      NTSmoothBlocksLv A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 := by
  obtain ⟨A, hA⟩ := chain3.exists_stdNeck_atlas (E := E2) (pt 2 : S2)
  exact ⟨A, hA, ntSmoothBlocksLv_chain3 _ _ _ hA nodeWeights_spec.2.2⟩

variable (J : AlmostComplexStructure E Q)

/-- **The hypotheses of the level analysis on a tree** with the standard neck charts reduce to the
density of the smooth forms on every level: the kernel is `SphTree.ntKerConst`, the smooth
sections lie in the blocks by `SphTree.ntSmoothBlocksLv`. -/
theorem SphTree.ntOntoHyp_of_formsDenseLv {m : ℕ} (T : SphTree m)
    {A : SectionAtlas (E := E) T.X (fun _ => q)} (hA : T.IsStdNeck A) (G : GlueDataN A)
    (hf : NTFormsDenseLv A δ h0 hmono J (NTTreeSmoothForm (J.J q) T))
    (hδ0 : 0 < δ 0) (hδ : ∀ n, δ n < 2 * Real.pi) :
    NTOntoHyp J T.chartsOnto G δ h0 hmono :=
  T.ntOntoHyp' J G δ h0 hmono hA (T.ntSmoothBlocksLv δ h0 hmono hA hδ) hf hδ0 hδ

end Main

end GWMemoir
