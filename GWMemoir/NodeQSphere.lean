import GWMemoir.EllipticEstimate
import GWMemoir.NcMSphere
import GWMemoir.NodeQUnif
import GWMemoir.NodeSecWitness
import GWMemoir.GlueNodalProps
import GWMemoir.LinearCRNodesDense

/-!
# The nodal constant map into the round sphere `S²`, a target not covered by one chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 and §4.2–§4.3, at the
constant map `u ≡ q` from two spheres joined at a node, for a target `Q` which no single chart
covers: Mathlib's unit sphere `S² ⊂ ℝ³` with its stereographic atlas (`GWMemoir.S2`).

* **`omS2`**: the area form `ω_x(v, w) = ⟨x × v, w⟩` of `S²` (on `T_x S² = x^⊥`, read through
  `T ι`) is a symplectic form in the sense of the library: antisymmetric, non-degenerate
  (`w = x × v`), smooth in every chart (the chart expression is
  `⟨F(y) × DF(y) a, DF(y) b⟩`, `F` the inverse stereographic projection, `incD_tcc`) and closed
  (`nodeQ_cyclic_two`: a trilinear form on `ℝ²` antisymmetric in its last two arguments has
  vanishing cyclic sum).
* `nodeQ_S2_not_chart`: no chart of `S²` has all of `S²` as its source.
* **`memoir_propositions_4_nodeQ`**: at the constant map `u ≡ q` into any finite-dimensional
  manifold `Q`, with any almost complex structure, there are a section atlas and gluing data on
  which Propositions 4.7, 4.25, 4.23 and 4.8 hold near the nodal constant map;
  `memoir_propositions_4_nodeQ_S2`: the case `Q = S²`, `J = j`.
* **`memoir_polyfold_structure_nodeQ_S2`**: for the data `nodeQS2Data` (centre `e₀ ∈ S²`, the
  bump `g` of `GWMemoir.NodeSecWitness`, `v = e₀`) and a parameter with `θ ≠ 0`, the glued map into
  `S²` over `a = 0` is not constant, and the polyfold structure of
  `memoir_polyfold_structure_nodeQ` holds on the category of the glued maps of the slice, for every
  `k` and `δ₀ < 2π`.
* `memoir_polyfold_structure_node_S2`: the family of constant maps of `GWMemoir.NodeGoodInstance`
  on `S²`, with parameters `B_{1/2} × S²`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology InnerProductSpace
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Neck

/-! ## 1. Trilinear forms on `ℝ²` -/

/-- A trilinear form on `ℝ²`, antisymmetric in its last two arguments, has vanishing cyclic sum:
the cyclic sum is alternating, and `ℝ²` carries no non-zero alternating trilinear form. -/
theorem nodeQ_cyclic_two (T : E2 →L[ℝ] E2 →L[ℝ] E2 →L[ℝ] ℝ)
    (hT : ∀ a b c, T a b c = -T a c b) (a b c : E2) : T a b c + T b c a + T c a b = 0 := by
  set e : Fin 2 → E2 := fun i => EuclideanSpace.single i 1
  have hd : ∀ v : E2, v = v 0 • e 0 + v 1 • e 1 := fun v => by
    ext i; fin_cases i <;> simp [e]
  have h0 : ∀ a b, T a b b = 0 := fun a b => by have := hT a b b; linarith
  rw [hd a, hd b, hd c]
  simp only [map_add, map_smul, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, h0]
  rw [hT (e 0) (e 1) (e 0), hT (e 1) (e 1) (e 0)]
  ring

/-- The derivative of a family of antisymmetric bilinear forms is antisymmetric. -/
theorem nodeQ_fderiv_antisymm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : E2 → F →L[ℝ] F →L[ℝ] ℝ} (hG : Differentiable ℝ G)
    (hanti : ∀ y v w, G y v w = -G y w v) (y a : E2) (v w : F) :
    fderiv ℝ G y a v w = -fderiv ℝ G y a w v := by
  let ev : F → F → ((F →L[ℝ] F →L[ℝ] ℝ) →L[ℝ] ℝ) := fun v w =>
    (ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousLinearMap.apply ℝ (F →L[ℝ] ℝ) v)
  have h1 : ∀ v w, HasFDerivAt (fun y => G y v w) ((ev v w).comp (fderiv ℝ G y)) y :=
    fun v w => (ev v w).hasFDerivAt.comp y (hG y).hasFDerivAt
  have hfun : (fun y => G y v w) = fun y => -(G y w v) := funext fun y => hanti y v w
  have h2 : HasFDerivAt (fun y => G y v w) (-((ev w v).comp (fderiv ℝ G y))) y := by
    rw [hfun]; exact (h1 w v).neg
  have := congrArg (fun L : E2 →L[ℝ] ℝ => L a) ((h1 v w).unique h2)
  exact this

/-! ## 2. The area form of `S²` -/

/-- `ω_x(v, w) = ⟨x × ι v, ι w⟩`. -/
def omS2Map (x : S2) : E2 →L[ℝ] E2 →L[ℝ] ℝ :=
  (innerSL ℝ (E := E3)).bilinearComp ((crossL (x : E3)).comp (incD x)) (incD x)

lemma omS2Map_apply (x : S2) (v w : E2) :
    omS2Map x v w = ⟪crossL (x : E3) (incD x v), incD x w⟫_ℝ := rfl

lemma omS2Map_antisymm (x : S2) (v w : E2) : omS2Map x v w = -omS2Map x w v := by
  rw [omS2Map_apply, omS2Map_apply, crossL_skew, real_inner_comm]

lemma omS2Map_nondeg (x : S2) (v : E2) (h : ∀ w, omS2Map x v w = 0) : v = 0 := by
  set a := incD x v
  have hw := h (retrD x (crossL (x : E3) a))
  rw [omS2Map_apply, incD_retrD_of_perp x (inner_crossL_self _ _)] at hw
  have h0 : crossL (x : E3) a = 0 := inner_self_eq_zero.1 hw
  have h1 := crossL_crossL (x : E3) a
  rw [h0, map_zero, inner_incD, zero_smul, zero_sub, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere x, one_pow, one_smul] at h1
  have ha : a = 0 := neg_eq_zero.1 h1.symm
  rw [← retrD_incD x v]
  change retrD x a = 0
  rw [ha, map_zero]

lemma contDiff_chartInv (z : S2) : ContDiff ℝ ∞ (chartInv z) := by
  have e : chartInv z = stereoInvFunAux ((-z : S2) : E3) ∘ chartV z := funext (chartInv_eq z)
  rw [e]
  exact contDiff_stereoInvFunAux.comp (chartV z).contDiff

/-- The chart expression of `ω` at `z`: `⟨F(y) × DF(y) a, DF(y) b⟩`, `F` the inverse chart. -/
lemma inChart_omS2Map (z : S2) (y a b : E2) :
    inChart omS2Map z y a b =
      ⟪crossL (chartInv z y) (fderiv ℝ (chartInv z) y a), fderiv ℝ (chartInv z) y b⟫_ℝ := by
  have ha := incD_tcc z y a
  have hb := incD_tcc z y b
  simp only [inChart, ContinuousLinearMap.bilinearComp_apply, omS2Map_apply]
  erw [ha, hb]
  rfl

lemma contDiff_inChart_omS2Map (z : S2) : ContDiff ℝ ∞ (inChart omS2Map z) := by
  have hF := contDiff_chartInv z
  have hDF : ContDiff ℝ ∞ (fderiv ℝ (chartInv z)) := hF.fderiv_right top_add_one_le
  refine contDiff_clm_apply_iff.2 fun a => contDiff_clm_apply_iff.2 fun b => ?_
  simp only [inChart_omS2Map]
  have hc : ContDiff ℝ ∞ fun y => crossL (chartInv z y) (fderiv ℝ (chartInv z) y a) :=
    (crossL.contDiff.comp hF).clm_apply (hDF.clm_apply contDiff_const)
  exact hc.inner ℝ (hDF.clm_apply contDiff_const)

/-- **The area form of `S²`** as a symplectic form of the library. -/
def omS2 : SymplecticForm E2 S2 where
  form := omS2Map
  antisymm := omS2Map_antisymm
  nondeg := omS2Map_nondeg
  smooth z := (contDiff_inChart_omS2Map z).contDiffOn
  closed z y _ a b c := by
    have hG := contDiff_inChart_omS2Map z
    refine nodeQ_cyclic_two (fderiv ℝ (inChart omS2Map z) y) (fun a b c => ?_) a b c
    refine nodeQ_fderiv_antisymm (hG.differentiable (by simp)) (fun y v w => ?_) y a b c
    simp only [inChart, ContinuousLinearMap.bilinearComp_apply]
    exact omS2Map_antisymm _ _ _

/-- **No chart of `S²` has all of `S²` as its source.** -/
theorem nodeQ_S2_not_chart (y : S2) : (chartAt E2 y).source ≠ univ := fun h =>
  ncM_neg_not_mem_chart y (h ▸ mem_univ _)

/-! ## 3. Propositions 4.7, 4.8, 4.23, 4.25 at a constant map into `Q` -/

section Props

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- **Propositions 4.7, 4.25, 4.23 and 4.8 near the nodal constant map into a general `Q`**: for
every `q ∈ Q`, every almost complex structure `J` and weights `0 < δ₀ < δ₁ < ⋯ < 2π`, there are a
section atlas of the constant map `u ≡ q` with the standard neck charts and gluing data on which
the four propositions hold for the filled section `fGlue`.  The section spaces at `u ≡ q` read
the sections in `T_qQ = E` (`nodeQ_discRep_const`, `nodeQ_neckRep_const`). -/
theorem memoir_propositions_4_nodeQ (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ)
    (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) :
    ∃ (A : SectionAtlas (E := E) twoSpheres (fun _ => q)) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A),
      Prop_4_7 (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) (fGlue J hsm G δ h0 hmono hA hδ hδ0 hG) ∧
      Prop_4_25 (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) (fGlue J hsm G δ h0 hmono hA hδ hδ0 hG)
        (linFamA (secScN J hsm G δ h0 hmono hA hδ hδ0 hG))
        (linFamH (secScN J hsm G δ h0 hmono hA hδ hδ0 hG)) ∧
      Prop_4_23 (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) (fGlue J hsm G δ h0 hmono hA hδ hδ0 hG)
        (linFamA (secScN J hsm G δ h0 hmono hA hδ hδ0 hG))
        (linFamH (secScN J hsm G δ h0 hmono hA hδ hδ0 hG))
        (isScSmooth_fGlue_std J hsm G δ h0 hmono hA hδ hδ0 hG) ∧
      Prop_4_8 (glueU J hsm G δ h0 hmono hA hδ hδ0 hG) (fGlue J hsm G δ h0 hmono hA hδ hδ0 hG) := by
  obtain ⟨A, hA, hG, hsm, ⟨G⟩, -⟩ := exists_glueAtlas_twoSpheres (E := E) q
  exact ⟨A, hsm, G, hA, hG, memoir_proposition_4_7_glue_std J hsm G δ h0 hmono hA hδ hδ0 hG,
    memoir_proposition_4_25_glue_std J hsm G δ h0 hmono hA hδ hδ0 hG,
    memoir_proposition_4_23_glue_std J hsm G δ h0 hmono hA hδ hδ0 hG,
    memoir_proposition_4_8_glue_std J hsm G δ h0 hmono hA hδ hδ0 hG⟩

end Props

/-- The weights `δ_m = 2 - 1/(m + 1)`: `δ₀ = 1`, strictly increasing, below `2 < 2π`. -/
def nodeQ_wt (m : ℕ) : ℝ := 2 - 1 / ((m : ℝ) + 1)

lemma nodeQ_wt_zero : nodeQ_wt 0 = 1 := by norm_num [nodeQ_wt]

lemma nodeQ_wt_strictMono : StrictMono nodeQ_wt := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  simp only [nodeQ_wt, Nat.cast_succ]
  have h : 1 / ((m : ℝ) + 1 + 1) < 1 / ((m : ℝ) + 1) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  linarith

lemma nodeQ_wt_lt (m : ℕ) : nodeQ_wt m < 2 * Real.pi := by
  have h : 0 < 1 / ((m : ℝ) + 1) := by positivity
  have := Real.pi_gt_three
  simp only [nodeQ_wt]
  linarith

/-- **The case `Q = S²`**, `J = j`, at any `q ∈ S²`, with the weights `δ_m = 2 - 1/(m+1)`. -/
theorem memoir_propositions_4_nodeQ_S2 (q : S2) :
    ∃ (A : SectionAtlas (E := E2) twoSpheres (fun _ => q)) (hsm : NeckSmooth A)
      (G : GlueDataN A) (hA : IsStdNeck A) (hG : GlueCharts A),
      Prop_4_7 (glueU jStd hsm G nodeQ_wt (by rw [nodeQ_wt_zero]; norm_num) nodeQ_wt_strictMono
          hA nodeQ_wt_lt (by rw [nodeQ_wt_zero]; norm_num) hG)
        (fGlue jStd hsm G nodeQ_wt (by rw [nodeQ_wt_zero]; norm_num) nodeQ_wt_strictMono hA
          nodeQ_wt_lt (by rw [nodeQ_wt_zero]; norm_num) hG) ∧
      Prop_4_8 (glueU jStd hsm G nodeQ_wt (by rw [nodeQ_wt_zero]; norm_num) nodeQ_wt_strictMono
          hA nodeQ_wt_lt (by rw [nodeQ_wt_zero]; norm_num) hG)
        (fGlue jStd hsm G nodeQ_wt (by rw [nodeQ_wt_zero]; norm_num) nodeQ_wt_strictMono hA
          nodeQ_wt_lt (by rw [nodeQ_wt_zero]; norm_num) hG) := by
  obtain ⟨A, hsm, G, hA, hG, h47, -, -, h48⟩ := memoir_propositions_4_nodeQ jStd q nodeQ_wt
    (by rw [nodeQ_wt_zero]; norm_num) nodeQ_wt_strictMono nodeQ_wt_lt
    (by rw [nodeQ_wt_zero]; norm_num)
  exact ⟨A, hsm, G, hA, hG, h47, h48⟩

/-! ## 4. The slice into `S²` -/

lemma nodeQ_abs_bump_le (z : twoSpheres.S) : |nodeSecBump z| ≤ 1 := by
  rcases z with y | y
  · change |nodeSecBump1 y| ≤ 1
    unfold nodeSecBump1
    split_ifs
    · simp
    · unfold nodeSecPsi
      rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _),
        abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)
  · change |(0 : ℝ)| ≤ 1
    simp

/-- **The data of the slice into `S²`**: the standard cut-off, the centre `e₀ ∈ S²`, `N = 1`,
`g₁` the bump of `GWMemoir.NodeSecWitness`, `v = e₀ ∈ ℝ²`. -/
def nodeQS2Data : NodeQData E2 S2 where
  β := stdCutoff
  hβ := isCutoff_stdCutoff
  q := pt 0
  N := 1
  g _ := nodeSecBump
  smooth _ := nodeSecBump_smooth
  core _ := nodeSecBump_core
  indep := linearIndependent_unique_iff.2 nodeSecBump_ne_zero
  bdd _ := nodeQ_abs_bump_le
  v := nodeSecE0
  hv := nodeSecE0_ne

/-- The parameter `(0, (r/2) e₀)`, `r = r_{e₀}`. -/
def nodeQS2Par : nodeQS2Data.Par :=
  ⟨(0, (nodeQ_r E2 (pt 0) / 2) • nodeSecTheta), by
    have hr := nodeQ_r_pos (E := E2) (pt 0)
    change ‖(0 : E2)‖ + (∑ i : Fin 1, |((nodeQ_r E2 (pt 0) / 2) •
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1))) i|) *
      ‖nodeSecE0‖ < nodeQ_r E2 (pt 0)
    simp [nodeSecE0, abs_of_pos (half_pos hr)]
    linarith⟩

lemma nodeQS2Par_ne : nodeQS2Par.1.2 ≠ 0 :=
  smul_ne_zero (div_ne_zero (nodeQ_r_pos (E := E2) (pt 0)).ne' two_ne_zero) nodeSecTheta_ne

/-- **Witness on `Q = S²`** with the area form `omS2`, for every `k` and `δ₀ < 2π`: no chart of
`S²` covers `S²`; the glued map into `S²` over `a = 0` of the parameter `nodeQS2Par` (`θ ≠ 0`) is
not constant; and `memoir_polyfold_structure_nodeQ` holds on the category of the glued maps of the
slice. -/
theorem memoir_polyfold_structure_nodeQ_S2 (k : ℕ) {δ : ℝ} (hδ : δ < 2 * Real.pi) :
    (∀ y : S2, (chartAt E2 y).source ≠ univ) ∧
    (nodeQObj omS2 k hδ nodeQS2Data nodeGoodBall0 nodeQS2Par).dom = twoSpheres ∧
    (∃ z z', (nodeQObj0 omS2 k hδ nodeQS2Data nodeQS2Par).u z ≠
      (nodeQObj0 omS2 k hδ nodeQS2Data nodeQS2Par).u z') ∧
    ∃ (hm : @TopologicalSpace.MetrizableSpace (nodeQCat omS2 k hδ nodeQS2Data).OrbitSpace
        ((basicOf (nodeQU omS2 k hδ nodeQS2Data) (nodeQT omS2 k hδ nodeQS2Data)).natTop
          (nodeQU_hasClassUniformizers omS2 k hδ nodeQS2Data))),
      (basicOf (nodeQU omS2 k hδ nodeQS2Data) (nodeQT omS2 k hδ nodeQS2Data)).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
        Nonempty (PolyfoldClass ((basicOf (nodeQU omS2 k hδ nodeQS2Data)
          (nodeQT omS2 k hδ nodeQS2Data)).toGCTOfMetrizable
            (nodeQU_hasClassUniformizers omS2 k hδ nodeQS2Data)
              hm).toGroupoidStr.OrbitSpace) :=
  ⟨nodeQ_S2_not_chart, nodeQObj_dom _ _ |>.trans (nodeGoodDom_zero rfl),
    nodeQObj0_nonconst _ nodeQS2Par_ne, memoir_polyfold_structure_nodeQ omS2 k hδ nodeQS2Data⟩

/-- **The constant maps into `S²`** (`GWMemoir.NodeGoodInstance`, parameters `B_{1/2} × S²`, the
constant value ranging over all of `S²`, which no chart covers): with the area form `omS2`, the
category contains the nodal constant map, and `memoir_polyfold_structure_node` holds. -/
theorem memoir_polyfold_structure_node_S2 (k : ℕ) (δ : ℝ) :
    (nodeGoodObjC (om := omS2) (k := k) (δ := δ) nodeGoodBall0 (pt 0)).1.dom = twoSpheres ∧
    ∃ (hm : @TopologicalSpace.MetrizableSpace (nodeGoodCat omS2 k δ).OrbitSpace
        ((basicOf (nodeGoodU omS2 k δ) (nodeGoodT omS2 k δ)).natTop
          (nodeGoodU_hasClassUniformizers omS2 k δ))),
      (basicOf (nodeGoodU omS2 k δ) (nodeGoodT omS2 k δ)).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
        Nonempty (PolyfoldClass ((basicOf (nodeGoodU omS2 k δ)
          (nodeGoodT omS2 k δ)).toGCTOfMetrizable (nodeGoodU_hasClassUniformizers omS2 k δ)
            hm).toGroupoidStr.OrbitSpace) :=
  ⟨nodeGoodDom_zero rfl, memoir_polyfold_structure_node omS2 k δ⟩

end GWMemoir
