import GWMemoir.NTTreeKer
import GWMemoir.NTNodeMod

/-!
# Density of the smooth points at a constant map from a tree of spheres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7, 4.23
(pp. 102, 118), at the constant map `u ≡ q` from a nodal surface, in particular from a tree of
spheres `T.X`.  On `twoSpheres` the statements are `sectionsDense_twoSpheres`,
`formsDense_twoSpheres` (`GWMemoir.LevelsNodesFredholm`).

## How the `twoSpheres` proofs use the surface

`sectionsDense_twoSpheres` uses four facts about the level operators `D_k = crLvN k`: `D_k` is
onto (`crLvN_surjective`), its kernel consists of smooth points (`crLvN_ker`, `cstLvN`), the
image of the smooth points is dense (`denseNL`), plus the open mapping theorem.
`formsDense_twoSpheres` uses in addition that `D_k` maps smooth points to smooth points.  The
argument itself is abstract (`ntSectionsDense_of`, `ntFormsDense_of`, for any family of level
operators on any nodal surface).  For the operator `D` of a constant map on a nodal surface with
`ChartsOnto`, `NeckSmooth` and `NTHoloConst`:

* the level operators `ntCrLv k` (`GWMemoir.NTNodeMod`), the constants on every level
  (`ntConstBlocksL`, smooth points), the kernel (`ntCrLv_ker`, `ntCrLv_zero_ker`) and the
  smoothness of the image
  (`ntCrLv_smooth`) hold without further hypotheses;
* ontoness on every level (`NTLvOnto`) and the dense range on smooth points (`NTLvDense`, the
  statement of `denseNL`) are the remaining inputs; they use the analysis of `D` on the whole
  surface (estimate, regularity, `GlueCharts`).

## Contents

* `ntSectionsDense_of`, `ntFormsDense_of`: the abstract density arguments.
* **`ntSectionsDense_formsDense`**: on any nodal surface with `ChartsOnto`, `NeckSmooth`,
  `NTHoloConst`, from `NTLvOnto` and `NTLvDense`.
* **`SphTree.ntSectionsDense_formsDense`**: on a tree of spheres with an atlas whose neck charts
  are `nodeChart`, from `NTLvOnto` and `NTLvDense`.
* **`ntTwoSpheres_lvOnto_lvDense`**, `ntTwoSpheres_dense_witness`: on `twoSpheres` both inputs
  hold (`crLvN_surjective`, `denseNL`) for an atlas and gluing data which exist, so the general
  statement recovers `sectionsDense_twoSpheres`, `formsDense_twoSpheres`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The abstract density arguments -/

section Abstract

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {m : ℕ} {X : NodalSurface m} {u : X.S → Q}
  {A : SectionAtlas (E := E) X u} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (D : ∀ k, (sectionScale A δ h0 hmono) k →L[ℝ] (fibreScale J A δ h0 hmono) k)

/-- **The smooth sections are dense in every level** for level operators `D_k` which are onto,
whose kernels consist of smooth points, and for which the images of the smooth points are dense:
`ξ ∈ X_k` is the limit of `ξ + x_j = w_j - c_j`, `w_j` smooth with `D w_j → D ξ`,
`D x_j = D w_j - D ξ`, `x_j → 0` (open mapping theorem), `c_j ∈ ker D_k`. -/
theorem ntSectionsDense_of (hon : ∀ k, Surjective (D k))
    (hker : ∀ k c, D k c = 0 → c.1 ∈ (blocks A δ h0 hmono).smoothLvl k)
    (hden : ∀ k (y : (fibreScale J A δ h0 hmono) k), y.1 ∈ closure
      {z | ∃ w : (sectionScale A δ h0 hmono) k, w.1 ∈ (blocks A δ h0 hmono).smoothLvl k ∧
        (D k w).1 = z}) :
    SectionsDense A δ h0 hmono := by
  refine (sectionsDense_iff A δ h0 hmono).2 fun k x hx => ?_
  let xv : (sectionScale A δ h0 hmono) k := ⟨x, hx⟩
  obtain ⟨z, hzS, hz⟩ := mem_closure_iff_seq_limit.1 (hden k (D k xv))
  choose wv hws hwz using hzS
  have hDw : Tendsto (fun j => ‖D k (wv j) - D k xv‖) atTop (𝓝 0) := by
    have e1 : (fun j => ‖D k (wv j) - D k xv‖) = fun j => ‖z j - (D k xv).1‖ :=
      funext fun j => by rw [← hwz j]; rfl
    rw [e1]
    exact tendsto_iff_norm_sub_tendsto_zero.1 hz
  obtain ⟨C, -, hpre⟩ := (D k).exists_preimage_norm_le (hon k)
  choose xs hxs hxsn using fun j => hpre (D k (wv j) - D k xv)
  have hxs0 : Tendsto (fun j => ‖xs j‖) atTop (𝓝 0) := by
    have h := hDw.const_mul C
    rw [mul_zero] at h
    exact squeeze_zero (fun j => norm_nonneg _) hxsn h
  have hker' : ∀ j, D k (wv j - xs j - xv) = 0 := fun j => by
    rw [map_sub, map_sub, hxs j]
    abel
  have ha : ∀ j, xv + xs j = wv j - (wv j - xs j - xv) := fun j => by abel
  have hlim : Tendsto (fun j => (xv + xs j).1) atTop (𝓝 x) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have e1 : (fun j => ‖(xv + xs j).1 - x‖) = fun j => ‖xs j‖ :=
      funext fun j => by
        change ‖(x + (xs j).1) - x‖ = ‖(xs j).1‖
        rw [add_sub_cancel_left]
    rw [e1]
    exact hxs0
  refine mem_closure_of_tendsto hlim (Eventually.of_forall fun j => ⟨(xv + xs j).2, ?_⟩)
  rw [show (xv + xs j).1 = (wv j).1 - (wv j - xs j - xv).1 from congrArg Subtype.val (ha j)]
  exact (blocks A δ h0 hmono).smoothLvl_submodule_closed_sub (hws j) (hker k _ (hker' j))

/-- **The smooth forms are dense in every level** for level operators which are onto and map
smooth points to smooth points, once the smooth sections are dense. -/
theorem ntFormsDense_of (hon : ∀ k, Surjective (D k)) (hsd : SectionsDense A δ h0 hmono)
    (hsm : ∀ k (w : (sectionScale A δ h0 hmono) k), w.1 ∈ (blocks A δ h0 hmono).smoothLvl k →
      (D k w).1 ∈ (fibreBlocks A δ h0 hmono).smoothLvl k) :
    FormsDense J A δ h0 hmono := by
  refine (formsDense_iff A δ h0 hmono J).2 fun k y hy => ?_
  obtain ⟨xv, hxv⟩ := hon k ⟨y, hy⟩
  have hyx : (D k xv).1 = y := congrArg Subtype.val hxv
  obtain ⟨a, ha, hlim⟩ :=
    mem_closure_iff_seq_limit.1 ((sectionsDense_iff A δ h0 hmono).1 hsd k xv.2)
  let av : ℕ → (sectionScale A δ h0 hmono) k := fun n => ⟨a n, (ha n).1⟩
  have h1 : Tendsto av atTop (𝓝 xv) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have e : (fun n => ‖av n - xv‖) = fun n => ‖a n - xv.1‖ := funext fun n => rfl
    rw [e]
    exact tendsto_iff_norm_sub_tendsto_zero.1 hlim
  have h2 := ((D k).continuous.tendsto xv).comp h1
  have h3 : Tendsto (fun n => (D k (av n)).1) atTop (𝓝 (D k xv).1) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have e : (fun n => ‖(D k (av n)).1 - (D k xv).1‖) = fun n => ‖D k (av n) - D k xv‖ :=
      funext fun n => rfl
    rw [e]
    exact tendsto_iff_norm_sub_tendsto_zero.1 h2
  rw [← hyx]
  exact mem_closure_of_tendsto h3
    (Eventually.of_forall fun n => ⟨(D k (av n)).2, hsm k (av n) (ha n).2⟩)

end Abstract

/-! ## 2. The constants on every level -/

section Const

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {q : Q} (A : SectionAtlas (E := E) X (fun _ => q))
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The level-`M` blocks of the constant section `e`: `bump·e_k(e)` on the discs, `(e_k(e), 0)`
on the necks. -/
def ntConstBlocksL (M : ℕ) (e : E) : (blocks A δ h0 hmono) M :=
  (fun ik => toH (3 + M) (Neck.δ_nonneg δ h0 hmono M) (isTest_bumpPer (crd ik.2 e)),
    fun jk => (crd jk.2 e, 0))

theorem ntToBase_constBlocksL (M : ℕ) (e : E) :
    (blocks A δ h0 hmono).toBase M (ntConstBlocksL A δ h0 hmono M e) =
      constBlocks A δ h0 hmono e := by
  refine Prod.ext (funext fun ik => ?_) (funext fun jk => ?_)
  · apply valCLM_injective (m := 3) (hδ := Neck.δ_nonneg δ h0 hmono 0)
    exact val_blocks_toBase M _ ik
  · rw [neck_blocks_toBase]
    exact Prod.ext rfl (map_zero _)

/-- The constants are smooth points of the section blocks. -/
theorem ntConstBlocksL_mem_smoothLvl (M : ℕ) (e : E) :
    ntConstBlocksL A δ h0 hmono M e ∈ (blocks A δ h0 hmono).smoothLvl M :=
  (blocks A δ h0 hmono).mem_smoothLvl_iff.2 fun k => ⟨ntConstBlocksL A δ h0 hmono k e, by
    rw [ntToBase_constBlocksL, ntToBase_constBlocksL]⟩

end Const

/-! ## 3. The level operators of `D` on a nodal surface -/

section Levels

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X)
  {q : Q} {A : SectionAtlas (E := E) X (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The kernel of `D_k` is the constants, smooth points**, on any nodal surface with
`NTHoloConst`. -/
theorem ntCrLv_ker (hL : NTHoloConst E X) (k : ℕ) (c : (sectionScale A δ h0 hmono) k)
    (hc : ntCrLv J hT hsm G δ h0 hmono k c = 0) :
    (∃ e : E, (blocks A δ h0 hmono).toBase k c.1 = constBlocks A δ h0 hmono e) ∧
      c.1 ∈ (blocks A δ h0 hmono).smoothLvl k := by
  have h1 : linOpN hT G δ h0 hmono (J.J q) ((blocks A δ h0 hmono).toBase k c.1) = 0 := by
    rw [← toBase_linOpNL, ← ntCrLv_val J hT hsm G, hc]
    exact map_zero _
  obtain ⟨e, he⟩ := (ntLinOpN_eq_zero_iff J hT hsm hL G c.2).1 h1
  refine ⟨⟨e, he⟩, (blocks A δ h0 hmono).mem_smoothLvl_iff.2 fun j =>
    ⟨ntConstBlocksL A δ h0 hmono j e, ?_⟩⟩
  rw [ntToBase_constBlocksL]
  exact he.symm

/-- **The kernel of `D` on level `0` is the constants** on any nodal surface with `NTHoloConst`
(the field `ker` of `NTNodeModel`). -/
theorem ntCrLv_zero_ker (hL : NTHoloConst E X) (x : (sectionScale A δ h0 hmono) 0) :
    ntCrLv J hT hsm G δ h0 hmono 0 x = 0 ↔ ∃ e : E, x.1 = constBlocks A δ h0 hmono e := by
  have e : (ntCrLv J hT hsm G δ h0 hmono 0 x).1 = linOpN hT G δ h0 hmono (J.J q) x.1 :=
    toBase_linOpNL hT G δ h0 hmono 0 (J.J q) x.1
  rw [← ntLinOpN_eq_zero_iff J hT hsm hL G x.2, ← e]
  exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩

/-- `D_k` maps smooth points to smooth points. -/
theorem ntCrLv_smooth (k : ℕ) (w : (sectionScale A δ h0 hmono) k)
    (hw : w.1 ∈ (blocks A δ h0 hmono).smoothLvl k) :
    (ntCrLv J hT hsm G δ h0 hmono k w).1 ∈ (fibreBlocks A δ h0 hmono).smoothLvl k := by
  refine (fibreBlocks A δ h0 hmono).mem_smoothLvl_iff.2 fun j => ?_
  obtain ⟨w', hw'⟩ := (blocks A δ h0 hmono).mem_smoothLvl_iff.1 hw j
  exact ⟨linOpNL hT G δ h0 hmono j (J.J q) w', by
    rw [ntCrLv_val, toBase_linOpNL, toBase_linOpNL, hw']⟩

/-- **Ontoness of `D` on every level** (on `twoSpheres`: `crLvN_surjective`). -/
def NTLvOnto : Prop := ∀ k, Surjective (ntCrLv J hT hsm G δ h0 hmono k)

/-- **The range of `D` on smooth sections is dense on every level** (on `twoSpheres`:
`denseNL`). -/
def NTLvDense : Prop :=
  ∀ (M : ℕ) (y : (fibreBlocks A δ h0 hmono) M),
    (fibreBlocks A δ h0 hmono).toBase M y ∈ fibreSpace J A δ h0 hmono →
    y ∈ closure {z | ∃ w : (blocks A δ h0 hmono) M, w ∈ (blocks A δ h0 hmono).smoothLvl M ∧
      (blocks A δ h0 hmono).toBase M w ∈ sectionSpace A δ h0 hmono ∧
        linOpNL hT G δ h0 hmono M (J.J q) w = z}

/-- **The smooth points are dense in the section space and in the fibre** at a constant map from
any nodal surface with `ChartsOnto`, `NeckSmooth` and `NTHoloConst`, given ontoness of `D` on
every level and the dense range on smooth sections. -/
theorem ntSectionsDense_formsDense (hL : NTHoloConst E X)
    (hon : NTLvOnto J hT hsm G δ h0 hmono) (hden : NTLvDense J hT G δ h0 hmono) :
    SectionsDense A δ h0 hmono ∧ FormsDense J A δ h0 hmono := by
  have hsd : SectionsDense A δ h0 hmono := by
    refine ntSectionsDense_of J (ntCrLv J hT hsm G δ h0 hmono) hon
      (fun k c hc => (ntCrLv_ker J hT hsm G δ h0 hmono hL k c hc).2) fun k y => ?_
    refine closure_mono ?_ (hden k y.1 y.2)
    rintro _ ⟨w, hw1, hw2, rfl⟩
    exact ⟨⟨w, hw2⟩, hw1, rfl⟩
  exact ⟨hsd, ntFormsDense_of J (ntCrLv J hT hsm G δ h0 hmono) hon hsd
    (ntCrLv_smooth J hT hsm G δ h0 hmono)⟩

end Levels

/-! ## 4. Trees of spheres -/

section Tree

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {m : ℕ} (T : SphTree m) {q : Q}
  {A : SectionAtlas (E := E) T.X (fun _ => q)} (hA : T.IsStdNeck A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **Density of the smooth points at a constant map from a tree of spheres**, for an atlas with
the neck charts `nodeChart`: the kernel is the constants (`SphTree.ntHoloConst`), and the
remaining inputs are ontoness of `D` on every level and the dense range on smooth sections. -/
theorem SphTree.ntSectionsDense_formsDense
    (hon : NTLvOnto J T.chartsOnto (T.neckSmooth_of_isStdNeck hA) G δ h0 hmono)
    (hden : NTLvDense J T.chartsOnto G δ h0 hmono) :
    SectionsDense A δ h0 hmono ∧ FormsDense J A δ h0 hmono :=
  GWMemoir.ntSectionsDense_formsDense J T.chartsOnto (T.neckSmooth_of_isStdNeck hA) G δ h0 hmono
    T.ntHoloConst hon hden

/-- On a tree of spheres the kernel of `D_k` is the constants, smooth points, for every level. -/
theorem SphTree.ntCrLv_ker (k : ℕ) (c : (sectionScale A δ h0 hmono) k)
    (hc : ntCrLv J T.chartsOnto (T.neckSmooth_of_isStdNeck hA) G δ h0 hmono k c = 0) :
    (∃ e : E, (blocks A δ h0 hmono).toBase k c.1 = constBlocks A δ h0 hmono e) ∧
      c.1 ∈ (blocks A δ h0 hmono).smoothLvl k :=
  GWMemoir.ntCrLv_ker J T.chartsOnto (T.neckSmooth_of_isStdNeck hA) G δ h0 hmono T.ntHoloConst
    k c hc

/-- On a tree of spheres the kernel of `D` on level `0` is the constants. -/
theorem SphTree.ntCrLv_zero_ker (x : (sectionScale A δ h0 hmono) 0) :
    ntCrLv J T.chartsOnto (T.neckSmooth_of_isStdNeck hA) G δ h0 hmono 0 x = 0 ↔
      ∃ e : E, x.1 = constBlocks A δ h0 hmono e :=
  GWMemoir.ntCrLv_zero_ker J T.chartsOnto (T.neckSmooth_of_isStdNeck hA) G δ h0 hmono
    T.ntHoloConst x

end Tree

/-! ## 5. `twoSpheres`: the inputs hold -/

section Witness

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- On `twoSpheres`, `ntCrLv` is `crLvN`. -/
theorem ntCrLv_twoSpheres (k : ℕ) :
    ntCrLv J twoSpheres_chartsOnto hsm G δ h0 hmono k = crLvN J hsm G δ h0 hmono k :=
  rfl

/-- **On `twoSpheres` both inputs hold**, for an atlas with the standard necks and `GlueCharts`
(`crLvN_surjective`, `denseNL`). -/
theorem ntTwoSpheres_lvOnto_lvDense (hA : IsStdNeck A) (hG : GlueCharts A)
    (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) :
    NTLvOnto J twoSpheres_chartsOnto hsm G δ h0 hmono ∧
      NTLvDense J twoSpheres_chartsOnto G δ h0 hmono :=
  ⟨crLvN_surjective J hsm G δ h0 hmono hA hδ hδ0 hG, denseNL J δ h0 hmono hsm G hA hG hδ⟩

/-- **Witness**: for all weights `0 < δ₀ < δ₁ < ⋯` with `δ_m < 2π`, `twoSpheres` has an atlas and
gluing data satisfying all hypotheses of `ntSectionsDense_formsDense`, whose conclusion follows. -/
theorem ntTwoSpheres_dense_witness (q : Q) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) :
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => q)) (hsm : NeckSmooth A)
      (G : GlueDataN A), NTLvOnto J twoSpheres_chartsOnto hsm G δ h0 hmono ∧
        NTLvDense J twoSpheres_chartsOnto G δ h0 hmono ∧
        SectionsDense A δ h0 hmono ∧ FormsDense J A δ h0 hmono := by
  obtain ⟨A, hA, hG, hsm, ⟨G⟩, -⟩ := exists_glueAtlas_twoSpheres (E := E) q
  obtain ⟨hon, hden⟩ := ntTwoSpheres_lvOnto_lvDense J hsm G δ h0 hmono hA hG hδ hδ0
  exact ⟨A, hsm, G, hon, hden, ntSectionsDense_formsDense J twoSpheres_chartsOnto hsm G δ h0 hmono
    ntHoloConst_twoSpheres hon hden⟩

end Witness

end GWMemoir
