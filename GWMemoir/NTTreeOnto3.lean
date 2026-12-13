import GWMemoir.NTTreeOnto2
import GWMemoir.NTNodeMod

/-!
# `D` along a constant map from a nodal surface: onto on every level, regular, sc-Fredholm

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7 (p. 102),
4.8 (p. 104), 4.23 (p. 118), 4.25 (p. 121), at a constant map `u ≡ q` from a nodal surface `X`
with `ChartsOnto X`, for weights `0 < δ₀ < δ₁ < ⋯` with `δ_m < 2π`.  The arguments of
`GWMemoir.LevelsNodesOnto`, `GWMemoir.LevelsNodesFredholm` and `GWMemoir.GlueFilledFibre`
(`twoSpheres`), for the level operators `ntCrLv` of `GWMemoir.NTNodeMod`.

## Which inputs use the whole surface

Of the analysis of `D` on `twoSpheres`, the following hold on `X` as stated:
* the elliptic estimate on every level (`ntEllipticEstimateNL`, under `NTJDiscConst X`) and the
  compactness of its lower-order term (`ntIsCompactOperator_kOpNL`), `GWMemoir.NTTreeOnto2`;
* the constants on every level (`ntCstLv`) and `D` of a constant is `0` (`ntCrLv_cstLv`).

Two inputs remain, collected with the weights in **`NTOntoHyp`**:
* `NTKerConst`: on level `0` the kernel of `D` is the constants (`linOpN_eq_zero_iff` on
  `twoSpheres`);
* `NTDenseLv`: on every level, the image under `D` of the smooth points of the section space is
  dense in the fibre (`denseNL` on `twoSpheres`).

## Contents

* `ntCstBlk`, `ntCstLv`: the constants on level `M`; `ntCrLv_cstLv`, `ntCrLv_ker_cstLv`.
* `ntEstimate_succ`: `‖ζ‖ ≤ C (‖Dζ‖ + ‖ζ‖_{X_n})` on level `n + 1`.
* **`ntIsClosed_range_crLv_zero`** (Peetre), **`ntCrLv_zero_surjective`**.
* **`ntRegularity_of_surjective`**, `ntSurjective_succ`, **`ntCrLv_surjective`** (onto on every
  level), **`ntLevelRegularity`**: a section of class `(3+n, δ_n)` with `Dξ` of class
  `(3+n, δ_{n+1})` is of class `(4+n, δ_{n+1})`.
* Given the densities `SectionsDense`, `FormsDense`: `ntCrSc` (`D` as an sc-operator),
  `ntCrLv_zero_isFredholm`, **`ntCrSc_isRegularizing`**, **`ntCrSc_isScFredholm`**,
  **`ntScIndex_crSc`** (index `dim E`), **`ntIsScFredholm_filled_of`** (`S ∘ (D + K)` for an
  sc⁺-operator `K` and an sc-isomorphism `S`).
* `ntOntoHyp_twoSpheres`: on `twoSpheres` the hypotheses hold (`linOpN_eq_zero_iff`, `denseNL`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The constants on every level -/

section Const

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m₀ : ℕ} {X : NodalSurface m₀} {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)}
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The level-`M` blocks of the constant section `e`. -/
def ntCstBlk (M : ℕ) (e : E) : (blocks A δ h0 hmono) M :=
  (fun ik => toH (3 + M) (Neck.δ_nonneg δ h0 hmono M) (isTest_bumpPer (crd ik.2 e)),
    fun jk => (crd jk.2 e, 0))

theorem ntToBase_cstBlk (M : ℕ) (e : E) :
    (blocks A δ h0 hmono).toBase M (ntCstBlk δ h0 hmono M e) = constBlocks A δ h0 hmono e := by
  refine Prod.ext (funext fun ik => ?_) (funext fun jk => ?_)
  · apply valCLM_injective (m := 3) (hδ := Neck.δ_nonneg δ h0 hmono 0)
    exact val_blocks_toBase M _ ik
  · rw [neck_blocks_toBase]
    exact Prod.ext rfl (map_zero _)

theorem ntCstBlk_mem_smoothLvl (M : ℕ) (e : E) :
    ntCstBlk (A := A) δ h0 hmono M e ∈ (blocks A δ h0 hmono).smoothLvl M :=
  (blocks A δ h0 hmono).mem_smoothLvl_iff.2 fun k => ⟨ntCstBlk δ h0 hmono k e, by
    rw [ntToBase_cstBlk, ntToBase_cstBlk]⟩

/-- **The constant sections on level `M`** of the section space. -/
def ntCstLv (M : ℕ) : E →ₗ[ℝ] (sectionScale A δ h0 hmono) M where
  toFun e := ⟨ntCstBlk δ h0 hmono M e, by
    rw [ScBanach.mem_levelSub, ntToBase_cstBlk]
    exact Submodule.le_topologicalClosure _ (constBlocks_mem A δ h0 hmono e)⟩
  map_add' e e' := Subtype.ext ((blocks A δ h0 hmono).toBase_injective M (by
    change (blocks A δ h0 hmono).toBase M (ntCstBlk δ h0 hmono M (e + e')) =
      (blocks A δ h0 hmono).toBase M (ntCstBlk δ h0 hmono M e + ntCstBlk δ h0 hmono M e')
    rw [map_add, ntToBase_cstBlk, ntToBase_cstBlk, ntToBase_cstBlk]
    exact IsRep.unique' (isRep_constBlocks A (e + e'))
      ((isRep_constBlocks (δ := δ) (h0 := h0) (hmono := hmono) A e).add
        (isRep_constBlocks (δ := δ) (h0 := h0) (hmono := hmono) A e'))))
  map_smul' c e := Subtype.ext ((blocks A δ h0 hmono).toBase_injective M (by
    change (blocks A δ h0 hmono).toBase M (ntCstBlk δ h0 hmono M (c • e)) =
      (blocks A δ h0 hmono).toBase M (c • ntCstBlk δ h0 hmono M e)
    rw [map_smul, ntToBase_cstBlk, ntToBase_cstBlk]
    exact IsRep.unique' (isRep_constBlocks A (c • e))
      ((isRep_constBlocks (δ := δ) (h0 := h0) (hmono := hmono) A e).smul c)))

theorem ntToBase_cstLv (M : ℕ) (e : E) :
    (blocks A δ h0 hmono).toBase M (ntCstLv (A := A) δ h0 hmono M e).1 =
      constBlocks A δ h0 hmono e :=
  ntToBase_cstBlk δ h0 hmono M e

theorem ntIncl_cstLv (n : ℕ) (e : E) :
    (sectionScale A δ h0 hmono).incl n (ntCstLv δ h0 hmono (n + 1) e) =
      ntCstLv δ h0 hmono n e := by
  apply Subtype.ext
  apply (blocks A δ h0 hmono).toBase_injective n
  change (blocks A δ h0 hmono).toBase (n + 1) (ntCstLv (A := A) δ h0 hmono (n + 1) e).1 = _
  rw [ntToBase_cstLv, ntToBase_cstLv]

end Const

/-! ## 2. The hypotheses -/

section Hyp

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {m₀ : ℕ} {X : NodalSurface m₀} (hX : ChartsOnto X)
  {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)} (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The kernel of `D` on level `0` is the constants.** -/
def NTKerConst : Prop :=
  ∀ v ∈ sectionSpace A δ h0 hmono, linOpN hX G δ h0 hmono (J.J q) v = 0 →
    ∃ e : E, v = constBlocks A δ h0 hmono e

/-- **The range of `D` on the smooth points is dense on every level** (the statement of
`denseNL`). -/
def NTDenseLv : Prop :=
  ∀ (M : ℕ) (y : (fibreBlocks A δ h0 hmono) M),
    (fibreBlocks A δ h0 hmono).toBase M y ∈ fibreSpace J A δ h0 hmono →
    y ∈ closure {z | ∃ w : (blocks A δ h0 hmono) M, w ∈ (blocks A δ h0 hmono).smoothLvl M ∧
      (blocks A δ h0 hmono).toBase M w ∈ sectionSpace A δ h0 hmono ∧
        linOpNL hX G δ h0 hmono M (J.J q) w = z}

/-- **The hypotheses of the level analysis of `D`** on `X`: `j` constant in the disc charts,
the kernel on level `0`, the dense range on every level, and `0 < δ₀`, `δ_m < 2π`. -/
structure NTOntoHyp : Prop where
  jdisc : NTJDiscConst X
  ker : NTKerConst J hX G δ h0 hmono
  dense : NTDenseLv J hX G δ h0 hmono
  pos : 0 < δ 0
  lt : ∀ n, δ n < 2 * Real.pi

end Hyp

/-! ## 3. The level operators -/

section Levels

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {m₀ : ℕ} {X : NodalSurface m₀} (hX : ChartsOnto X)
  {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

include hsm in
/-- `D` of a constant is `0`. -/
theorem ntLinOpN_constBlocks_zero (e : E) :
    linOpN hX G δ h0 hmono (J.J q) (constBlocks A δ h0 hmono e) = 0 := by
  have hc : IsContSection (fun _ => q) (fun _ : X.S => e) :=
    isContSection_of_const (fun _ => rfl) continuous_const
  have h := isFormRep_linOpN hX hsm G hc (isRep_constBlocks (δ := δ) (h0 := h0)
    (hmono := hmono) A e) (J.J q)
  rw [dForm_const, projF_zero] at h
  exact h.unique isFormRep_zero

/-- `D` vanishes on the constants on every level. -/
theorem ntCrLv_cstLv (M : ℕ) (e : E) :
    ntCrLv J hX hsm G δ h0 hmono M (ntCstLv δ h0 hmono M e) = 0 := by
  apply Subtype.ext
  apply (fibreBlocks A δ h0 hmono).toBase_injective M
  rw [ntCrLv_val, toBase_linOpNL, ntToBase_cstLv, ntLinOpN_constBlocks_zero J hX hsm G]
  exact (map_zero _).symm

variable {J hX G δ h0 hmono} in
/-- **The kernel of `D_M` is the constants**, given the kernel on level `0`. -/
theorem ntCrLv_ker_cstLv (hk : NTKerConst J hX G δ h0 hmono) (M : ℕ)
    (c : (sectionScale A δ h0 hmono) M) (hc : ntCrLv J hX hsm G δ h0 hmono M c = 0) :
    ∃ e : E, c = ntCstLv δ h0 hmono M e := by
  have h1 : linOpN hX G δ h0 hmono (J.J q) ((blocks A δ h0 hmono).toBase M c.1) = 0 := by
    rw [← toBase_linOpNL, ← ntCrLv_val J hX hsm G, hc]
    exact map_zero _
  obtain ⟨e, he⟩ := hk _ c.2 h1
  exact ⟨e, Subtype.ext ((blocks A δ h0 hmono).toBase_injective M
    (by rw [ntToBase_cstLv]; exact he))⟩

variable {J hX G δ h0 hmono} in
theorem ntCrLv_ker_lift (hk : NTKerConst J hX G δ h0 hmono) (n : ℕ)
    (c : (sectionScale A δ h0 hmono) n) (hc : ntCrLv J hX hsm G δ h0 hmono n c = 0) :
    ∃ e : E, c = (sectionScale A δ h0 hmono).incl n (ntCstLv δ h0 hmono (n + 1) e) := by
  obtain ⟨e, he⟩ := ntCrLv_ker_cstLv hsm hk n c hc
  exact ⟨e, he.trans (ntIncl_cstLv δ h0 hmono n e).symm⟩

variable {J hX G δ h0 hmono} in
/-- **The range of `D_M` is dense** in `Y_M`. -/
theorem ntDenseRange_crLv (hd : NTDenseLv J hX G δ h0 hmono) (M : ℕ) :
    DenseRange (ntCrLv J hX hsm G δ h0 hmono M) := by
  intro y
  have key : ∀ (s : Set ((fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) M))
      (y' : (fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) M),
      (y' : (fibreBlocks A δ h0 hmono) M) ∈ closure (Subtype.val '' s) → y' ∈ closure s :=
    fun s y' h => closure_subtype.2 h
  refine key (range (ntCrLv J hX hsm G δ h0 hmono M)) y
    (closure_mono ?_ (hd M y.1 y.2))
  rintro _ ⟨w, -, hw, rfl⟩
  exact ⟨ntCrLv J hX hsm G δ h0 hmono M ⟨w, hw⟩, ⟨⟨w, hw⟩, rfl⟩, rfl⟩

variable {J hX G δ h0 hmono} in
/-- **The estimate on level `n + 1`**: `‖ζ‖ ≤ C (‖Dζ‖ + ‖ζ‖_{X_n})` on `X_{n+1}`. -/
theorem ntEstimate_succ (hj : NTJDiscConst X) (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
    (n : ℕ) : ∃ C : ℝ, ∀ ζ : (sectionScale A δ h0 hmono) (n + 1),
    ‖ζ‖ ≤ C * (‖ntCrLv J hX hsm G δ h0 hmono (n + 1) ζ‖ +
      ‖(sectionScale A δ h0 hmono).incl n ζ‖) := by
  obtain ⟨C, hC⟩ := ntEllipticEstimateNL J hX G δ h0 hmono (n + 1) hj
    (hδ0.trans_le (hmono.monotone (Nat.zero_le _))) (hδ (n + 1))
  set K := ‖ntKLowN (A := A) δ h0 hmono n‖
  refine ⟨max C 0 * (1 + K), fun ζ => ?_⟩
  have h1 := hC ζ.1 ζ.2
  rw [ntKOpNL_succ] at h1
  have e1 : ‖ζ‖ = ‖ζ.1‖ := rfl
  have e2 : ‖ntCrLv J hX hsm G δ h0 hmono (n + 1) ζ‖ =
      ‖linOpNL hX G δ h0 hmono (n + 1) (J.J q) ζ.1‖ := rfl
  have e3 : ‖(sectionScale A δ h0 hmono).incl n ζ‖ = ‖(blocks A δ h0 hmono).incl n ζ.1‖ := rfl
  have h2 : ‖ntKLowN δ h0 hmono n ((blocks A δ h0 hmono).incl n ζ.1)‖ ≤
      K * ‖(blocks A δ h0 hmono).incl n ζ.1‖ := ContinuousLinearMap.le_opNorm _ _
  rw [e1, e2, e3]
  have hK : 0 ≤ K := norm_nonneg _
  have ha := norm_nonneg (linOpNL hX G δ h0 hmono (n + 1) (J.J q) ζ.1)
  have hb := norm_nonneg ((blocks A δ h0 hmono).incl n ζ.1)
  have hc := norm_nonneg (ntKLowN δ h0 hmono n ((blocks A δ h0 hmono).incl n ζ.1))
  generalize ‖ntKLowN δ h0 hmono n ((blocks A δ h0 hmono).incl n ζ.1)‖ = c at h1 h2 hc
  generalize ‖linOpNL hX G δ h0 hmono (n + 1) (J.J q) ζ.1‖ = a at h1 ha ⊢
  generalize ‖(blocks A δ h0 hmono).incl n ζ.1‖ = b at h2 hb ⊢
  generalize ‖ζ.1‖ = z at h1 ⊢
  generalize K = K' at h2 hK ⊢
  have hM : C ≤ max C 0 := le_max_left _ _
  have hM0 : 0 ≤ max C 0 := le_max_right _ _
  generalize max C 0 = M at hM hM0 ⊢
  have s1 : C * (a + c) ≤ M * (a + c) := mul_le_mul_of_nonneg_right hM (add_nonneg ha hc)
  have s2 : M * (a + c) ≤ M * (a + K' * b) :=
    mul_le_mul_of_nonneg_left (by linarith) hM0
  have s3 : M * (a + K' * b) ≤ M * (1 + K') * (a + b) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hM0
    nlinarith
  linarith

variable {J hX G δ h0 hmono} in
/-- The kernel of `D_0` is finite-dimensional. -/
theorem ntFiniteDimensional_ker_crLv (hk : NTKerConst J hX G δ h0 hmono) :
    FiniteDimensional ℝ (LinearMap.ker (ntCrLv J hX hsm G δ h0 hmono 0 :
      (sectionScale A δ h0 hmono) 0 →ₗ[ℝ] (fibreScale J A δ h0 hmono) 0)) := by
  have hle : LinearMap.ker (ntCrLv J hX hsm G δ h0 hmono 0 :
      (sectionScale A δ h0 hmono) 0 →ₗ[ℝ] (fibreScale J A δ h0 hmono) 0) ≤
        LinearMap.range (ntCstLv (A := A) δ h0 hmono 0) := fun c hc => by
    obtain ⟨e, he⟩ := ntCrLv_ker_cstLv hsm hk 0 c hc
    exact ⟨e, he.symm⟩
  exact Submodule.finiteDimensional_of_le hle

variable {J hX G δ h0 hmono} in
/-- **`D_0` has closed range** (Peetre: the estimate on level `0` with a compact lower-order
term, and the finite-dimensional kernel). -/
theorem ntIsClosed_range_crLv_zero (H : NTOntoHyp J hX G δ h0 hmono) :
    IsClosed (range (ntCrLv J hX hsm G δ h0 hmono 0)) := by
  obtain ⟨C, hC⟩ := ntEllipticEstimateNL J hX G δ h0 hmono 0 H.jdisc H.pos (H.lt 0)
  have hK : IsCompactOperator ((ntKOpNL (A := A) δ h0 hmono 0).comp
      ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) 0).subtypeL) := by
    rw [ContinuousLinearMap.coe_comp]
    exact (ntIsCompactOperator_kOpNL δ h0 hmono 0 H.pos).comp_clm _
  have := ntFiniteDimensional_ker_crLv hsm H.ker
  have h := isClosed_range_of_estimate (T := ntCrLv J hX hsm G δ h0 hmono 0) hK this
    (C := C) fun x => hC x.1 x.2
  rwa [LinearMap.coe_range] at h

variable {J hX G δ h0 hmono} in
/-- **`D` is onto on level `0`**: closed and dense range. -/
theorem ntCrLv_zero_surjective (H : NTOntoHyp J hX G δ h0 hmono) :
    Surjective (ntCrLv J hX hsm G δ h0 hmono 0) := by
  intro y
  have : y ∈ closure (range (ntCrLv J hX hsm G δ h0 hmono 0)) :=
    (ntDenseRange_crLv hsm H.dense 0).closure_eq ▸ mem_univ y
  rwa [(ntIsClosed_range_crLv_zero hsm H).closure_eq] at this

variable {J hX G δ h0 hmono} in
/-- **Regularity at level `n` from surjectivity at level `n`.** -/
theorem ntRegularity_of_surjective (H : NTOntoHyp J hX G δ h0 hmono) (n : ℕ)
    (hs : Surjective (ntCrLv J hX hsm G δ h0 hmono n)) (v : (blocks A δ h0 hmono) n)
    (hv : (blocks A δ h0 hmono).toBase n v ∈ sectionSpace A δ h0 hmono)
    (hD : linOpN hX G δ h0 hmono (J.J q) ((blocks A δ h0 hmono).toBase n v) ∈
      range ((fibreBlocks A δ h0 hmono).toBase (n + 1))) :
    (blocks A δ h0 hmono).toBase n v ∈ range ((blocks A δ h0 hmono).toBase (n + 1)) := by
  obtain ⟨y, hy⟩ := hD
  have hyF : (fibreBlocks A δ h0 hmono).toBase (n + 1) y ∈ fibreSpace J A δ h0 hmono := by
    rw [hy]; exact linOpN_mem hX hsm G J hv
  let xv : (sectionScale A δ h0 hmono) n := ⟨v, hv⟩
  let yY : (fibreScale J A δ h0 hmono) (n + 1) := ⟨y, hyF⟩
  have hTv : ntCrLv J hX hsm G δ h0 hmono n xv = (fibreScale J A δ h0 hmono).incl n yY := by
    apply Subtype.ext
    apply (fibreBlocks A δ h0 hmono).toBase_injective n
    change (fibreBlocks A δ h0 hmono).toBase n
      (linOpNL hX G δ h0 hmono n (J.J q) v) = (fibreBlocks A δ h0 hmono).toBase (n + 1) y
    rw [toBase_linOpNL]
    exact hy.symm
  obtain ⟨z, hzr, hz⟩ :=
    mem_closure_iff_seq_limit.1 (ntDenseRange_crLv hsm H.dense (n + 1) yY)
  choose ζ0 hζ0 using hzr
  obtain ⟨C, -, hpre⟩ := (ntCrLv J hX hsm G δ h0 hmono n).exists_preimage_norm_le hs
  choose x hx hxn using fun k => hpre ((fibreScale J A δ h0 hmono).incl n (z k - yY))
  have hr : Tendsto (fun k => (fibreScale J A δ h0 hmono).incl n (z k - yY)) atTop (𝓝 0) := by
    have h1 := hz.sub_const yY
    rw [sub_self] at h1
    have := (((fibreScale J A δ h0 hmono).incl n).continuous.tendsto 0).comp h1
    rw [map_zero] at this
    exact this
  have hx0 : Tendsto x atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := (hr.norm.const_mul C)
    rw [norm_zero, mul_zero] at h
    exact squeeze_zero (fun k => norm_nonneg _) hxn h
  have hc : ∀ k, ntCrLv J hX hsm G δ h0 hmono n
      ((sectionScale A δ h0 hmono).incl n (ζ0 k) - x k - xv) = 0 := fun k => by
    rw [map_sub, map_sub, ← ntCrLv_incl, hζ0 k, hx k, hTv, ← map_sub, ← map_sub, sub_sub,
      sub_add_cancel, sub_self, map_zero]
  choose e he using fun k => ntCrLv_ker_lift hsm H.ker n _ (hc k)
  set ζ : ℕ → (sectionScale A δ h0 hmono) (n + 1) :=
    fun k => ζ0 k - ntCstLv δ h0 hmono (n + 1) (e k) with hζ
  have hζT : ∀ k, ntCrLv J hX hsm G δ h0 hmono (n + 1) (ζ k) = z k := fun k => by
    rw [hζ, map_sub, hζ0 k, ntCrLv_cstLv, sub_zero]
  have hζi : ∀ k, (sectionScale A δ h0 hmono).incl n (ζ k) = x k + xv := fun k => by
    rw [hζ, map_sub, ← he k]
    abel
  obtain ⟨C1, hC1⟩ := ntEstimate_succ hsm H.jdisc H.pos H.lt n
  set Ψ : (sectionScale A δ h0 hmono) (n + 1) →L[ℝ]
      (fibreScale J A δ h0 hmono) (n + 1) × (sectionScale A δ h0 hmono) n :=
    (ntCrLv J hX hsm G δ h0 hmono (n + 1)).prod ((sectionScale A δ h0 hmono).incl n) with hΨdef
  set C' : ℝ≥0 := ⟨2 * max C1 0, by positivity⟩
  have hΨ : AntilipschitzWith C' Ψ := by
    refine AddMonoidHomClass.antilipschitz_of_bound Ψ fun w => ?_
    have h1 := hC1 w
    have h2 : ‖ntCrLv J hX hsm G δ h0 hmono (n + 1) w‖ ≤ ‖Ψ w‖ := le_max_left _ _
    have h3 : ‖(sectionScale A δ h0 hmono).incl n w‖ ≤ ‖Ψ w‖ := le_max_right _ _
    change ‖w‖ ≤ 2 * max C1 0 * ‖Ψ w‖
    have h4 : C1 * (‖ntCrLv J hX hsm G δ h0 hmono (n + 1) w‖ +
        ‖(sectionScale A δ h0 hmono).incl n w‖) ≤ max C1 0 *
        (‖ntCrLv J hX hsm G δ h0 hmono (n + 1) w‖ + ‖(sectionScale A δ h0 hmono).incl n w‖) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    nlinarith [le_max_right C1 0]
  have hcl : IsClosed (range Ψ) := hΨ.isClosed_range Ψ.uniformContinuous
  have hlim : Tendsto (fun k => Ψ (ζ k)) atTop (𝓝 (yY, xv)) := by
    have e1 : (fun k => Ψ (ζ k)) = fun k => (z k, x k + xv) :=
      funext fun k => Prod.ext (hζT k) (hζi k)
    rw [e1]
    have h2 : Tendsto (fun k => x k + xv) atTop (𝓝 (0 + xv)) := hx0.add_const xv
    rw [zero_add] at h2
    exact hz.prodMk_nhds h2
  obtain ⟨w, hw⟩ := hcl.closure_eq ▸
    mem_closure_of_tendsto hlim (Eventually.of_forall fun k => mem_range_self (ζ k))
  have hwv : (sectionScale A δ h0 hmono).incl n w = xv := congrArg Prod.snd hw
  exact ⟨w.1, congrArg ((blocks A δ h0 hmono).toBase n) (congrArg Subtype.val hwv)⟩

variable {J hX G δ h0 hmono} in
/-- Surjectivity at level `n + 1` from surjectivity at level `n`. -/
theorem ntSurjective_succ (H : NTOntoHyp J hX G δ h0 hmono) (n : ℕ)
    (hs : Surjective (ntCrLv J hX hsm G δ h0 hmono n)) :
    Surjective (ntCrLv J hX hsm G δ h0 hmono (n + 1)) := by
  intro y
  obtain ⟨x, hx⟩ := hs ((fibreScale J A δ h0 hmono).incl n y)
  have hD : linOpN hX G δ h0 hmono (J.J q) ((blocks A δ h0 hmono).toBase n x.1) ∈
      range ((fibreBlocks A δ h0 hmono).toBase (n + 1)) := by
    refine ⟨y.1, ?_⟩
    rw [← toBase_linOpNL, ← ntCrLv_val J hX hsm G, hx]
    rfl
  obtain ⟨w, hw⟩ := ntRegularity_of_surjective hsm H n hs x.1 x.2 hD
  have hwm : w ∈ (blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) (n + 1) := by
    rw [ScBanach.mem_levelSub, hw]; exact x.2
  let x' : (sectionScale A δ h0 hmono) (n + 1) := ⟨w, hwm⟩
  have hix : (sectionScale A δ h0 hmono).incl n x' = x :=
    Subtype.ext ((blocks A δ h0 hmono).toBase_injective n hw)
  refine ⟨x', (fibreScale J A δ h0 hmono).incl_injective n ?_⟩
  rw [ntCrLv_incl, hix, hx]

variable {J hX G δ h0 hmono} in
/-- **`D` is onto on every level**: `H^{3+m,δ_m} → H^{2+m,δ_m}`. -/
theorem ntCrLv_surjective (H : NTOntoHyp J hX G δ h0 hmono) (m : ℕ) :
    Surjective (ntCrLv J hX hsm G δ h0 hmono m) := by
  induction m with
  | zero => exact ntCrLv_zero_surjective hsm H
  | succ m ih => exact ntSurjective_succ hsm H m ih

include hsm in
variable {J hX G δ h0 hmono} in
/-- **Elliptic regularity of `D` from level `n` to level `n + 1`**: a section of class
`(3+n, δ_n)` whose image `Dξ` is of class `(3+n, δ_{n+1})` is of class `(4+n, δ_{n+1})`. -/
theorem ntLevelRegularity (H : NTOntoHyp J hX G δ h0 hmono) (n : ℕ)
    (v : (blocks A δ h0 hmono) n)
    (hv : (blocks A δ h0 hmono).toBase n v ∈ sectionSpace A δ h0 hmono)
    (hD : linOpN hX G δ h0 hmono (J.J q) ((blocks A δ h0 hmono).toBase n v) ∈
      range ((fibreBlocks A δ h0 hmono).toBase (n + 1))) :
    (blocks A δ h0 hmono).toBase n v ∈ range ((blocks A δ h0 hmono).toBase (n + 1)) :=
  ntRegularity_of_surjective hsm H n (ntCrLv_surjective hsm H n) v hv hD

end Levels

/-! ## 4. `D` as an sc-operator: sc-Fredholm of index `dim E` -/

section Sc

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {m₀ : ℕ} {X : NodalSurface m₀} (hX : ChartsOnto X)
  {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hdS : SectionsDense A δ h0 hmono) (hdF : FormsDense J A δ h0 hmono)

/-- **`D` as an sc-operator** `H^{3,δ₀}_c → H^{2,δ₀}` on the sections of `X`, levels
`H^{3+m,δ_m} → H^{2+m,δ_m}` (`ntCrLv`). -/
def ntCrSc : ScOperator (sectionSc A δ h0 hmono hdS) (fibreSc J A δ h0 hmono hdF) where
  lvl m := ntCrLv J hX hsm G δ h0 hmono m
  incl_comm m x := ntCrLv_incl J hX hsm G δ h0 hmono m x

theorem ntCrSc_lvl (m : ℕ) :
    ntCrSc J hX hsm G δ h0 hmono hdS hdF m = ntCrLv J hX hsm G δ h0 hmono m := rfl

variable {J hX G δ h0 hmono} in
/-- `D` is Fredholm on level `0`: onto, with finite-dimensional kernel. -/
theorem ntCrLv_zero_isFredholm (H : NTOntoHyp J hX G δ h0 hmono) :
    (ntCrLv J hX hsm G δ h0 hmono 0).IsFredholm := by
  have htop : (ntCrLv J hX hsm G δ h0 hmono 0).range = ⊤ :=
    LinearMap.range_eq_top.2 (ntCrLv_zero_surjective hsm H)
  exact isFredholm_of_banach _ (ntFiniteDimensional_ker_crLv hsm H.ker)
    (by rw [htop]; exact isClosed_univ) (by rw [htop]; exact Submodule.CoFG.top)

include hsm in
variable {J hX G δ h0 hmono} in
/-- On the blocks: a section of class `(3, δ₀)` whose image is of class `(2+m, δ_m)` is of class
`(3+m, δ_m)`. -/
theorem ntRegularizing_blocks (H : NTOntoHyp J hX G δ h0 hmono) (m : ℕ)
    (v : (blocks A δ h0 hmono) 0) (hv : v ∈ sectionSpace A δ h0 hmono)
    (h : linOpN hX G δ h0 hmono (J.J q) v ∈ range ((fibreBlocks A δ h0 hmono).toBase m)) :
    v ∈ range ((blocks A δ h0 hmono).toBase m) := by
  obtain ⟨y, hy⟩ := h
  have hyF : y ∈ (fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) m := by
    rw [ScBanach.mem_levelSub, hy]; exact linOpN_mem hX hsm G J hv
  obtain ⟨x, hx⟩ := ntCrLv_surjective hsm H m ⟨y, hyF⟩
  have hxm : (blocks A δ h0 hmono).toBase m x.1 ∈ sectionSpace A δ h0 hmono := x.2
  have hk : linOpN hX G δ h0 hmono (J.J q) (v - (blocks A δ h0 hmono).toBase m x.1) = 0 := by
    rw [map_sub, ← toBase_linOpNL, ← ntCrLv_val J hX hsm G, hx]
    exact sub_eq_zero.2 hy.symm
  obtain ⟨e, he⟩ := H.ker _ (sub_mem hv hxm) hk
  refine ⟨x.1 + (ntCstLv δ h0 hmono m e).1, ?_⟩
  rw [map_add, ntToBase_cstLv, ← he]
  abel

variable {J hX G δ h0 hmono} in
/-- **`D` is regularizing** (Proposition 1.1.10 of the book, as a property). -/
theorem ntCrSc_isRegularizing (H : NTOntoHyp J hX G δ h0 hmono) :
    (ntCrSc J hX hsm G δ h0 hmono hdS hdF).IsRegularizing := by
  intro m e he
  have hD := (mem_range_toBase_ofSubspace (fibreBlocks A δ h0 hmono) hdF m _).1 he
  refine (mem_range_toBase_ofSubspace (blocks A δ h0 hmono) hdS m e).2 ?_
  refine ntRegularizing_blocks hsm H m e.1 e.2 ?_
  have e0 : linOpNL hX G δ h0 hmono 0 (J.J q) e.1 = linOpN hX G δ h0 hmono (J.J q) e.1 :=
    toBase_linOpNL hX G δ h0 hmono 0 (J.J q) e.1
  rw [← e0]
  exact hD

variable {J hX G δ h0 hmono} in
/-- **`D` is sc-Fredholm** at a constant map from `X` (Definition 1.1.9 of the book): Fredholm
on level `0` and regularizing. -/
theorem ntCrSc_isScFredholm (H : NTOntoHyp J hX G δ h0 hmono) :
    IsScFredholm (ntCrSc J hX hsm G δ h0 hmono hdS hdF) :=
  isScFredholm_of_isRegularizing (ntCrLv_zero_isFredholm hsm H)
    (ntCrSc_isRegularizing hsm hdS hdF H)

/-- The constant section `η ≡ e` as a point of level `0` of `sectionSc`. -/
def ntCstSc : E →ₗ[ℝ] (sectionSc A δ h0 hmono hdS) 0 := ntCstLv (A := A) δ h0 hmono 0

variable {J hX G δ h0 hmono} in
/-- **The index of `D` is `dim E`**: the kernel is the constants and `D` is onto (for a
surface with a node, where the neck constants recover `e`). -/
theorem ntScIndex_crSc (H : NTOntoHyp J hX G δ h0 hmono) (hn : X.nodes.Nonempty) :
    scIndex (ntCrSc J hX hsm G δ h0 hmono hdS hdF) = Module.finrank ℝ E := by
  have hs : LinearMap.range ((ntCrSc J hX hsm G δ h0 hmono hdS hdF 0 :
      (sectionSc A δ h0 hmono hdS) 0 →ₗ[ℝ] (fibreSc J A δ h0 hmono hdF) 0)) = ⊤ :=
    LinearMap.range_eq_top.2 (ntCrLv_zero_surjective hsm H)
  have hinj : Injective (ntCstSc (A := A) δ h0 hmono hdS) := fun e e' h => by
    obtain ⟨p, hp⟩ := hn
    obtain ⟨j, -⟩ := A.nodal_node p hp _ (Sym2.out_fst_mem p)
    refine (Module.finBasis ℝ E).ext_elem fun k => ?_
    have h1 := congrArg (fun x : (sectionScale A δ h0 hmono) 0 =>
      ((blocks A δ h0 hmono).toBase 0 x.1).2 (j, k)) h
    simp only [ntCstSc] at h1
    exact congrArg Prod.fst h1
  have hker : LinearMap.ker ((ntCrSc J hX hsm G δ h0 hmono hdS hdF 0 :
      (sectionSc A δ h0 hmono hdS) 0 →ₗ[ℝ] (fibreSc J A δ h0 hmono hdF) 0)) =
        LinearMap.range (ntCstSc δ h0 hmono hdS) := by
    ext c
    constructor
    · intro hc
      obtain ⟨e, he⟩ := ntCrLv_ker_cstLv hsm H.ker 0 c hc
      exact ⟨e, he.symm⟩
    · rintro ⟨e, rfl⟩
      exact ntCrLv_cstLv J hX hsm G δ h0 hmono 0 e
  unfold scIndex
  rw [hker, hs, LinearMap.finrank_range_of_inj hinj]
  have : Subsingleton ((fibreSc J A δ h0 hmono hdF) 0 ⧸
      (⊤ : Submodule ℝ ((fibreSc J A δ h0 hmono hdF) 0))) :=
    Submodule.Quotient.subsingleton_iff.2 rfl
  rw [Module.finrank_zero_of_subsingleton (R := ℝ) (M := (fibreSc J A δ h0 hmono hdF) 0 ⧸
    (⊤ : Submodule ℝ ((fibreSc J A δ h0 hmono hdF) 0)))]
  simp

variable {J hX G δ h0 hmono} in
/-- **`S ∘ (D + K)` is sc-Fredholm of index `dim E`** for every sc⁺-operator `K` and every
sc-isomorphism `S` of the fibre (Proposition 1.1.11 of the book and `isScFredholm_scIso_comp`);
every level map is Fredholm of that index. -/
theorem ntIsScFredholm_filled_of (H : NTOntoHyp J hX G δ h0 hmono) (hn : X.nodes.Nonempty)
    (K : ScPlus (sectionSc A δ h0 hmono hdS) (fibreSc J A δ h0 hmono hdF))
    (S : ScIso (fibreSc J A δ h0 hmono hdF) (fibreSc J A δ h0 hmono hdF)) :
    IsScFredholm (S.toScOperator.comp (ntCrSc J hX hsm G δ h0 hmono hdS hdF + K.toScOperator)) ∧
      scIndex (S.toScOperator.comp
        (ntCrSc J hX hsm G δ h0 hmono hdS hdF + K.toScOperator)) = Module.finrank ℝ E ∧
      ∀ m, ((S.toScOperator.comp
        (ntCrSc J hX hsm G δ h0 hmono hdS hdF + K.toScOperator)) m).IsFredholm ∧
        fredholmIndex ((S.toScOperator.comp
          (ntCrSc J hX hsm G δ h0 hmono hdS hdF + K.toScOperator)) m) = Module.finrank ℝ E := by
  have h1 := proposition_1_1_11_preprint (ntCrSc_isScFredholm hsm hdS hdF H) K
  have h2 := proposition_1_1_11_index (ntCrSc_isScFredholm hsm hdS hdF H) K
  obtain ⟨h3, h4⟩ := isScFredholm_scIso_comp h1 S
  have hind : scIndex (S.toScOperator.comp (ntCrSc J hX hsm G δ h0 hmono hdS hdF +
      K.toScOperator)) = Module.finrank ℝ E := by
    rw [h4, h2, ntScIndex_crSc hsm hdS hdF H hn]
  exact ⟨h3, hind, fun m => ⟨(h3.fredholmIndex_lvl m).1, by rw [(h3.fredholmIndex_lvl m).2, hind]⟩⟩

end Sc

end GWMemoir
