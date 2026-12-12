import GWMemoir.P1NCRProps
import GWMemoir.LevelsNodesDense

/-!
# The holomorphic fields along the centre of a ghost-bubble chart of `Z_{0,3}(ℙ¹)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102),
Proposition 4.23 (p. 118) and Theorem 4.6 (p. 101), for genus `0`, three marked points,
`Q = ℙ¹ = S²`, `J = jStd`, at the centre `u₀ = p1NFold` of the chart of a stratum `D_{ij}`.

`p1ncK ⊆ E_{u₀}` (`GWMemoir.P1NCROnto`) is the space of the elements whose section is a
holomorphic vector field on the main sphere and constant on the ghost.  This file shows that
it has dimension `4` and gives an operator with the joint hypotheses of `p1nc_transversal`.

## The fields

* `P1NCSm ξ`: the vector field `ξ` of `S²`, read in the chart at `x`, is smooth on the domain of
  that chart, for every `x`; **`p1nc_sm_of_F`**: this holds when the readings `p1kF (±1) ξ` in
  the two holomorphic charts are smooth.
* `p1ncExt ξ`: the field along `u₀`, `ξ` on the main sphere and the constant `ξ(e₂)` on the
  ghost.  Its disc representatives in `p1NAtlas` are smooth with support in the closed disc;
  on the necks, `χ Γ⁻¹ (p1ncExt ξ)` is a smooth function with values in `T_{e₂}S²`, `χ` a
  cut-off at the node (`p1nd_exists_cut`), whose neck blocks lie in `H^{3+m,δ_m}` for
  `δ_m < 2π` (`smoothBlocks2L`), and they are the neck representatives of `p1ncExt ξ`
  (`p1ndDown_neckRep`).  **`p1ncBlk`**, **`p1ncBlk_isRep`**, `p1ncBlk_toBase`.
* `p1ncPoly a b c`: the field `(a + b z + c z²) ∂_z`, `z = σ`; in the chart `w = 1/z` it is
  `-(a w² + b w + c) ∂_w` (`p1ncPoly_F1`, `p1ncPoly_Fm`).  **`p1ncPoly_exists`**: the values at
  `e₀` and `e₂` are arbitrary, with the value `0` at `e₁`.

## Main results

* **`p1nc_exists_field`**: a smooth field vanishing at `e₁` gives an element of `E_{u₀}`
  (`δ₀ < 2π`), a smooth point when `δ_m < 2π` for all `m`;
* **`p1ncKEv_surjective`**, **`p1ncK_finrank`**: `dim p1ncK = 4`;
* **`p1ncK_le_smooth`**: `p1ncK ⊆ (E_{u₀})_∞`;
* `p1ncT`, **`p1ncT_isScFredholm`**: for an sc-splitting `E = G ⊕ K` with `K` of finite
  dimension, `(a, v) ↦ P_G v : V ⊕ E → G` is sc-Fredholm of index `dim V + dim K`;
* **`p1nc_transversal_op`**: for `δ_m < 2π`, an sc-Fredholm operator of index `6` on
  `ℂ ⊕ E_{u₀}` with `P1NCKerHol`;
* **`p1nc_transversal_witness`**: the joint hypotheses of `p1nc_transversal` are met;
  `p1nc_transversal_witness_onto`: its conclusions for that operator.

The operator of `p1nc_transversal_op` is the projection along the holomorphic fields; it is
not the linearization of the Cauchy–Riemann section of the chart, whose Fredholm property
(Proposition 4.23) is the hypothesis `P1NCProps` of `GWMemoir.P1NCRProps`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Smooth vector fields of `S²` -/

/-- **A smooth vector field of `S²`**: read in the chart at `x`, the field is smooth on the
domain of that chart. -/
def P1NCSm (ξ : S2 → E2) : Prop :=
  ∀ x : S2, ContMDiffOn 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞
    (fun y : S2 => tangentCoordChange 𝓘(ℝ, E2) y x y (ξ y)) (extChartAt 𝓘(ℝ, E2) x).source

/-- The field read in the chart at `x`, along the holomorphic chart `σ_s`:
`Γ_{y → x} ξ(y) = D(φ_x ∘ σ_s⁻¹)(w) F_s(w)`, `y = σ_s⁻¹ w`. -/
lemma p1nc_read (s : ℝ) (hs : s ^ 2 = 1) (ξ : S2 → E2) (x : S2) {w : ℂ}
    (hw : (holChart s hs).symm w ∈ (extChartAt 𝓘(ℝ, E2) x).source) :
    tangentCoordChange 𝓘(ℝ, E2) ((holChart s hs).symm w) x ((holChart s hs).symm w)
        (ξ ((holChart s hs).symm w)) =
      fderiv ℝ (fun z => extChartAt 𝓘(ℝ, E2) x ((holChart s hs).symm z)) w (p1kF s hs ξ w) := by
  have h1 : ξ ((holChart s hs).symm w) = DtauS s hs w (p1kF s hs ξ w) :=
    (DtauS_DsigS s hs w _).symm
  have hd1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) x)
      ((holChart s hs).symm w) :=
    (contMDiffAt_extChartAt' (n := ∞) (by rwa [extChartAt_source] at hw)).mdifferentiableAt
      (by simp)
  have h2 := mfderiv_comp w hd1 (mdifferentiable_holChart_symm s hs w)
  rw [mfderiv_extChartAt_eq_tcc x hw] at h2
  have h3 := congrArg (fun L : ℂ →L[ℝ] E2 => L (p1kF s hs ξ w)) h2
  rw [h1]
  exact h3.symm.trans (congrArg (fun L : ℂ →L[ℝ] E2 => L (p1kF s hs ξ w)) mfderiv_eq_fderiv)

/-- **A field whose readings in the two holomorphic charts are smooth is smooth.** -/
theorem p1nc_sm_of_F {ξ : S2 → E2} (h1 : ContDiff ℝ ∞ (p1kF 1 (by norm_num) ξ))
    (h2 : ContDiff ℝ ∞ (p1kF (-1) (by norm_num) ξ)) : P1NCSm ξ := by
  have key : ∀ (s : ℝ) (hs : s ^ 2 = 1), ContDiff ℝ ∞ (p1kF s hs ξ) → ∀ x y₀ : S2,
      y₀ ∈ (extChartAt 𝓘(ℝ, E2) x).source → y₀ ∈ (holChart s hs).source →
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞
        (fun y : S2 => tangentCoordChange 𝓘(ℝ, E2) y x y (ξ y)) y₀ := by
    intro s hs hF x y₀ hx hy
    set g : ℂ → E2 := fun z => extChartAt 𝓘(ℝ, E2) x ((holChart s hs).symm z) with hg
    set V : Set ℂ := (holChart s hs).symm ⁻¹' (extChartAt 𝓘(ℝ, E2) x).source with hVdef
    have hτ := contMDiff_holChart_symm s hs
    have hV : IsOpen V := (isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) x).preimage hτ.continuous
    have hgV : ContDiffOn ℝ ∞ g V := by
      refine contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (I := 𝓘(ℝ, E2)) (n := ∞)
        (x := x)).comp hτ.contMDiffOn fun z hz => ?_)
      rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hz
    have hG : ContDiffOn ℝ ∞ (fun w => fderiv ℝ g w (p1kF s hs ξ w)) V :=
      (hgV.fderiv_of_isOpen hV (by simp)).clm_apply hF.contDiffOn
    have hw0 : holChart s hs y₀ ∈ V := by
      change (holChart s hs).symm (holChart s hs y₀) ∈ (extChartAt 𝓘(ℝ, E2) x).source
      rw [(holChart s hs).left_inv hy]; exact hx
    have hG0 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (fun w => fderiv ℝ g w (p1kF s hs ξ w))
        (holChart s hs y₀) := (hG.contDiffAt (hV.mem_nhds hw0)).contMDiffAt
    refine (hG0.comp y₀ (contMDiffAt_holChart s hs hy)).congr_of_eventuallyEq ?_
    filter_upwards [(holChart s hs).open_source.mem_nhds hy,
      (isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) x).mem_nhds hx] with y hy1 hy2
    have e : (holChart s hs).symm (holChart s hs y) = y := (holChart s hs).left_inv hy1
    have h := p1nc_read s hs ξ x (w := holChart s hs y) (by rw [e]; exact hy2)
    rw [e] at h
    exact h
  intro x y hy
  by_cases h : y ∈ (holChart 1 (by norm_num)).source
  · exact (key 1 _ h1 x y hy h).contMDiffWithinAt
  · have h3 : (1 : ℝ) * (y : E3) 2 = 1 := not_not.1 h
    have h' : y ∈ (holChart (-1) (by norm_num)).source := by
      change (-1 : ℝ) * (y : E3) 2 ≠ 1
      intro h4; linarith
    exact (key (-1) _ h2 x y hy h').contMDiffWithinAt

/-! ## 2. The field along `u₀` and its blocks -/

/-- **The field along `u₀`** of a vector field `ξ` of `S²`: `ξ` on the main sphere and the
constant `ξ(e₂)` on the ghost. -/
def p1ncExt (ξ : S2 → E2) : Section E2 twoSpheres := Sum.elim ξ fun _ => ξ (pt 2)

lemma p1ncExt_matching (ξ : S2 → E2) : IsMatchingSection twoSpheres (p1ncExt ξ) :=
  isMatchingSection_twoSpheres rfl

/-- The field along `u₀` of a smooth field is continuous. -/
lemma p1ncExt_cont {ξ : S2 → E2} (hξ : P1NCSm ξ) : IsContSection p1NFold (p1ncExt ξ) := by
  intro x
  rcases x with x | x
  · refine (Topology.IsOpenEmbedding.inl.continuousAt_iff).1 ?_
    exact ((hξ x).contMDiffAt ((isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) x).mem_nhds
      (mem_extChartAt_source _))).continuousAt
  · refine (Topology.IsOpenEmbedding.inr.continuousAt_iff).1 ?_
    exact continuousAt_const

/-- The readings of the field along the discs are smooth. -/
lemma p1nc_contDiff_disc {ξ : S2 → E2} (hξ : P1NCSm ξ) (c : twoSpheres.S) (ε : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => tangentCoordChange 𝓘(ℝ, E2)
      (p1NFold (twoSpheres.discPt c ε p)) (p1NFold c) (p1NFold (twoSpheres.discPt c ε p))
      (p1ncExt ξ (twoSpheres.discPt c ε p)) := by
  rcases c with c | c
  · have h : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) ∞ fun p : ℝ × ℝ =>
        (fun y : S2 => tangentCoordChange 𝓘(ℝ, E2) y c y (ξ y)) (sphere3.discPt c ε p) :=
      (hξ c).comp_contMDiff (contMDiff_discPt sphere3_chartsOnto c ε) fun p =>
        discPt_mem_source sphere3_chartsOnto c ε p
    have e : (fun p : ℝ × ℝ => tangentCoordChange 𝓘(ℝ, E2)
        (p1NFold (twoSpheres.discPt (Sum.inl c) ε p)) (p1NFold (Sum.inl c))
        (p1NFold (twoSpheres.discPt (Sum.inl c) ε p))
        (p1ncExt ξ (twoSpheres.discPt (Sum.inl c) ε p))) = fun p : ℝ × ℝ =>
        (fun y : S2 => tangentCoordChange 𝓘(ℝ, E2) y c y (ξ y)) (sphere3.discPt c ε p) :=
      funext fun p => by rw [discPt_inl_two]; rfl
    rw [e]
    exact contMDiff_iff_contDiff.1 h
  · have e : (fun p : ℝ × ℝ => tangentCoordChange 𝓘(ℝ, E2)
        (p1NFold (twoSpheres.discPt (Sum.inr c) ε p)) (p1NFold (Sum.inr c))
        (p1NFold (twoSpheres.discPt (Sum.inr c) ε p))
        (p1ncExt ξ (twoSpheres.discPt (Sum.inr c) ε p))) = fun _ : ℝ × ℝ =>
        tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2) (pt 2) (ξ (pt 2)) :=
      funext fun p => by rw [discPt_inr_two]; rfl
    rw [e]
    exact contDiff_const

section Blocks

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {χ : twoSpheres.S → ℝ} (hχs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ χ) (hχ : IsP1NDCut A χ)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {ξ : S2 → E2} (hξ : P1NCSm ξ)

include hξ in
/-- The disc representatives of the field along `u₀` are smooth. -/
lemma p1nc_contDiff_discRep (i : Fin A.nd) (k : Fin (Module.finrank ℝ E2)) :
    ContDiff ℝ ∞ (discRep (p1NAtlas A hA) i k (p1ncExt ξ)) :=
  contDiff_discCut.mul ((contDiff_crd k).comp (p1nc_contDiff_disc hξ (A.center i) (A.ε i)))

lemma p1nc_tsupport_discRep (i : Fin A.nd) (k : Fin (Module.finrank ℝ E2)) :
    tsupport (discRep (p1NAtlas A hA) i k (p1ncExt ξ)) ⊆ closedDisc :=
  (tsupport_mul_subset_left).trans tsupport_discCut

include hχs hχ hξ in
/-- `χ Γ⁻¹` of the field along `u₀` is a smooth function with values in `T_{e₂}S²`. -/
lemma p1nc_contMDiff_down : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (p1ndDown χ (p1ncExt ξ)) := by
  have e : p1ndDown χ (p1ncExt ξ) = Sum.elim
      (fun y : S2 => χ (Sum.inl y) • tangentCoordChange 𝓘(ℝ, E2) y (pt 2) y (ξ y))
      (fun y : S2 => χ (Sum.inr y) •
        tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2) (pt 2) (ξ (pt 2))) := by
    funext y; rcases y with y | y <;> rfl
  rw [e]
  refine ContMDiff.sumElim ?_ ?_
  · refine contMDiff_of_tsupport fun y hy => ?_
    have hy1 : y ∈ tsupport fun y : S2 => χ (Sum.inl y) := tsupport_smul_subset_left _ _ hy
    have hy2 : (Sum.inl y : S22) ∈ tsupport χ :=
      closure_minimal (s := Function.support fun y : S2 => χ (Sum.inl y))
        (t := (Sum.inl : S2 → S22) ⁻¹' tsupport χ) (fun z hz => subset_closure hz)
        ((isClosed_tsupport χ).preimage continuous_inl) hy1
    have hy3 : y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source := hχ.supp _ hy2
    exact ((hχs.comp (ContMDiff.inl (I := 𝓘(ℝ, E2)) (M := S2) (M' := S2))).contMDiffAt).smul
      ((hξ (pt 2)).contMDiffAt ((isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) _).mem_nhds hy3))
  · exact (hχs.comp (ContMDiff.inr (I := 𝓘(ℝ, E2)) (M := S2) (M' := S2))).smul contMDiff_const

/-- **The level-`M` blocks of the field along `u₀`**, for `δ_M < 2π`: the disc representatives,
and on the necks the blocks of the smooth function `χ Γ⁻¹ η`. -/
def p1ncBlk (M : ℕ) (hδ : δ M < 2 * Real.pi) : (blocks A δ h0 hmono) M :=
  (fun ik => toHdisc (p1nc_contDiff_discRep hA hξ ik.1 ik.2)
      (p1nc_tsupport_discRep hA (ξ := ξ) ik.1 ik.2) (3 + M) (Neck.δ_nonneg δ h0 hmono M),
    (smoothBlocks2L δ h0 hmono (p1nc_contMDiff_down hχs hχ hξ) hA M hδ).2)

lemma p1ncBlk_toBase (M : ℕ) (hδ : δ M < 2 * Real.pi) (hδ0 : δ 0 < 2 * Real.pi) :
    (blocks A δ h0 hmono).toBase M (p1ncBlk hA hχs hχ δ h0 hmono hξ M hδ) =
      p1ncBlk hA hχs hχ δ h0 hmono hξ 0 hδ0 := by
  refine Prod.ext (funext fun ik => ?_) (funext fun jk => ?_)
  · apply valCLM_injective (m := 3) (hδ := Neck.δ_nonneg δ h0 hmono 0)
    exact (val_blocks_toBase M _ ik).trans (val_toHdisc_eq (k := 3 + M)
      (hd := Neck.δ_nonneg δ h0 hmono M) (l := 3 + 0) (he := Neck.δ_nonneg δ h0 hmono 0)
        (p1nc_contDiff_discRep hA hξ ik.1 ik.2) (p1nc_tsupport_discRep hA ik.1 ik.2))
  · rw [neck_blocks_toBase]
    refine Prod.ext rfl (valCLM_injective ?_)
    exact Neck.val_toBase δ h0 hmono M _

/-- **The blocks represent the field along `u₀`.** -/
theorem p1ncBlk_isRep (hδ0 : δ 0 < 2 * Real.pi) :
    IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) (p1ncExt ξ)
      (p1ncBlk hA hχs hχ δ h0 hmono hξ 0 hδ0) := by
  refine ⟨fun i k => ?_, fun j k => ⟨?_, ?_⟩⟩
  · exact val_toHdisc (p1nc_contDiff_discRep hA hξ i k) (p1nc_tsupport_discRep hA i k) _ _
  · exact congrArg (crd k) (p1ndDown_nodal hχ (p1ncExt ξ) (p1n_node_nodal j))
  · exact (memLp_neckRep (p1nc_contMDiff_down hχs hχ hξ) hA j k).coeFn_toLp.trans
      (EventuallyEq.of_eq (p1ndDown_neckRep hχ hA (p1ncExt ξ) j k))

end Blocks

/-! ## 3. The quadratic fields -/

/-- **The holomorphic vector field `(a + b z + c z²) ∂_z` of `S²`**, `z = σ` the holomorphic
chart off `e₂`; at `e₂` it is `-c ∂_w` in the chart `w = 1/z`. -/
def p1ncPoly (a b c : ℂ) : S2 → E2 := fun y =>
  if y = pt 2 then DtauS (-1) (by norm_num) 0 (-c)
  else DtauS 1 (by norm_num) (sig y) (a + b * sig y + c * sig y ^ 2)

lemma p1ncPoly_pt2 (a b c : ℂ) : p1ncPoly a b c (pt 2) = DtauS (-1) (by norm_num) 0 (-c) :=
  if_pos rfl

lemma p1ncPoly_of_ne (a b c : ℂ) {y : S2} (hy : y ≠ pt 2) :
    p1ncPoly a b c y = DtauS 1 (by norm_num) (sig y) (a + b * sig y + c * sig y ^ 2) :=
  if_neg hy

/-- In the chart `σ` the field is `a + b z + c z²`. -/
lemma p1ncPoly_F1 (a b c w : ℂ) :
    p1kF 1 (by norm_num) (p1ncPoly a b c) w = a + b * w + c * w ^ 2 := by
  have hne : sig.symm w ≠ pt 2 := (mem_sig_source_iff _).1 (sig.map_target (mem_univ w))
  change DsigS 1 _ (sig.symm w) (p1ncPoly a b c (sig.symm w)) = _
  rw [p1ncPoly_of_ne a b c hne, sig.right_inv (mem_univ w)]
  exact DsigS_DtauS 1 (by norm_num) w _

/-- In the chart `1/σ` the field is `-(a w² + b w + c)`. -/
lemma p1ncPoly_Fm (a b c w : ℂ) :
    p1kF (-1) (by norm_num) (p1ncPoly a b c) w = -(a * w ^ 2 + b * w + c) := by
  by_cases hw : w = 0
  · subst hw
    have h := DsigS_DtauS (-1) (by norm_num) 0 (-c)
    have e : p1ncPoly a b c ((holChart (-1) (by norm_num)).symm 0) =
        DtauS (-1) (by norm_num) 0 (-c) := by
      rw [holChart_neg_symm_zero]; exact if_pos rfl
    change DsigS (-1) _ ((holChart (-1) _).symm 0)
      (p1ncPoly a b c ((holChart (-1) _).symm 0)) = _
    rw [e, h]; simp
  · have h := p1k_F_inv (p1ncPoly a b c) hw
    rw [p1ncPoly_F1] at h
    have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw
    have h' : p1kF (-1) (by norm_num) (p1ncPoly a b c) w =
        -(w ^ 2) * (a + b * w⁻¹ + c * w⁻¹ ^ 2) := by
      rw [h]; field_simp
    rw [h']; field_simp

lemma p1ncPoly_sm (a b c : ℂ) : P1NCSm (p1ncPoly a b c) := by
  refine p1nc_sm_of_F ?_ ?_
  · rw [funext (p1ncPoly_F1 a b c)]; fun_prop
  · rw [funext (p1ncPoly_Fm a b c)]; fun_prop

/-- **The quadratic fields along `u₀` are holomorphic.** -/
lemma p1ncPoly_hol (a b c : ℂ) : P1NCHol (p1ncExt (p1ncPoly a b c)) := by
  refine ⟨?_, ?_, fun _ => rfl⟩
  · change Differentiable ℂ (p1kF 1 _ (p1ncPoly a b c))
    rw [funext (p1ncPoly_F1 a b c)]; fun_prop
  · change Differentiable ℂ (p1kF (-1) _ (p1ncPoly a b c))
    rw [funext (p1ncPoly_Fm a b c)]; fun_prop

/-- **A quadratic field with prescribed values at `e₀` and `e₂`, vanishing at `e₁`.** -/
theorem p1ncPoly_exists (v0 v2 : E2) : ∃ a b c : ℂ, p1ncPoly a b c (pt 0) = v0 ∧
    p1ncPoly a b c (pt 1) = 0 ∧ p1ncPoly a b c (pt 2) = v2 := by
  have src : ∀ i : Fin 3, i ≠ 2 → pt i ∈ sig.source := fun i hi =>
    (mem_sig_source_iff _).2 fun h' => hi (pt_injective h')
  have hne : sig (pt 0) ≠ sig (pt 1) := fun h' =>
    absurd (pt_injective (sig.injOn (src 0 (by decide)) (src 1 (by decide)) h')) (by decide)
  set z0 : ℂ := sig (pt 0) with hz0
  set z1 : ℂ := sig (pt 1) with hz1
  have hd : z0 - z1 ≠ 0 := sub_ne_zero.2 hne
  set c : ℂ := -DsigS (-1) (by norm_num) (pt 2) v2 with hc
  set t : ℂ := DsigS 1 (by norm_num) (pt 0) v0 with ht
  refine ⟨c * z0 * z1 - t * z1 / (z0 - z1), -c * (z0 + z1) + t / (z0 - z1), c, ?_, ?_, ?_⟩
  · rw [p1ncPoly_of_ne _ _ _ (fun h' => absurd (pt_injective h') (by decide))]
    have hP : c * z0 * z1 - t * z1 / (z0 - z1) + (-c * (z0 + z1) + t / (z0 - z1)) * z0 +
        c * z0 ^ 2 = t := by field_simp; ring
    have h := DtauS_DsigS 1 (by norm_num) z0 v0
    rw [hz0, sig.left_inv (src 0 (by decide))] at h
    rw [← hz0, hP]
    exact h
  · rw [p1ncPoly_of_ne _ _ _ (fun h' => absurd (pt_injective h') (by decide))]
    have hP : c * z0 * z1 - t * z1 / (z0 - z1) + (-c * (z0 + z1) + t / (z0 - z1)) * z1 +
        c * z1 ^ 2 = 0 := by field_simp; ring
    rw [← hz1, hP, map_zero]
  · rw [p1ncPoly_pt2, hc, neg_neg]
    have h := DtauS_DsigS (-1) (by norm_num) 0 v2
    rw [holChart_neg_symm_zero] at h
    exact h

/-! ## 4. The fields in `E_{u₀}` -/

section Elements

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

/-- **A smooth vector field of `S²` vanishing at `e₁` gives an element of `E_{u₀}`**, for
`δ₀ < 2π`: its section is the field along `u₀`; it is a smooth point when `δ_m < 2π` for all
`m`. -/
theorem p1nc_exists_field (hδ0 : δ 0 < 2 * Real.pi) {ξ : S2 → E2} (hξ : P1NCSm ξ)
    (hσ : ξ (pt 1) = 0) :
    ∃ x : EU 0, p1NEta hA δ h0 hmono hD x = p1ncExt ξ ∧
      ((∀ m, δ m < 2 * Real.pi) → x ∈ (EU).smooth) := by
  obtain ⟨χ, hχs, hχ⟩ := p1nd_exists_cut hA
  have hr := p1ncBlk_isRep hA hχs hχ δ h0 hmono hξ hδ0
  have hmem : p1ncBlk hA hχs hχ δ h0 hmono hξ 0 hδ0 ∈ p1NEu hA δ h0 hmono :=
    (mem_p1NEu_iff hA δ h0 hmono).2 ⟨p1ncExt ξ, p1ncExt_cont hξ, p1ncExt_matching ξ, hr, hσ⟩
  have hmem' : p1ncBlk hA hχs hχ δ h0 hmono hξ 0 hδ0 ∈
      (blocks A δ h0 hmono).levelSub (p1NEu hA δ h0 hmono) 0 := hmem
  refine ⟨⟨p1ncBlk hA hχs hχ δ h0 hmono hξ 0 hδ0, hmem'⟩,
    p1NEta_eq hA δ h0 hmono hD (p1ncExt_cont hξ) hr, fun hδ => ?_⟩
  refine (ScScale.mem_smooth_iff _).2 fun m => ?_
  have hm : p1ncBlk hA hχs hχ δ h0 hmono hξ m (hδ m) ∈
      (blocks A δ h0 hmono).levelSub (p1NEu hA δ h0 hmono) m := by
    rw [ScBanach.mem_levelSub, p1ncBlk_toBase hA hχs hχ δ h0 hmono hξ m (hδ m) hδ0]
    exact hmem
  refine ⟨⟨p1ncBlk hA hχs hχ δ h0 hmono hξ m (hδ m), hm⟩, Subtype.ext ?_⟩
  exact (ScBanach.ofSubspaceScale_coe_toBase (blocks A δ h0 hmono)
    (p1n_isScSubspace_Eu hA δ h0 hmono hD).isClosed m ⟨_, hm⟩).trans
    (p1ncBlk_toBase hA hχs hχ δ h0 hmono hξ m (hδ m) hδ0)

/-- **Every pair of values at `e₀` and at the nodal point is taken by a holomorphic field of
`E_{u₀}`**, a smooth point when `δ_m < 2π` for all `m`. -/
theorem p1ncKEv_exists (hδ0 : δ 0 < 2 * Real.pi) (v : E2 × E2) :
    ∃ x : p1ncK hA δ h0 hmono hD, p1ncKEv hA δ h0 hmono hD x = v ∧
      ((∀ m, δ m < 2 * Real.pi) → x.1 ∈ (EU).smooth) := by
  obtain ⟨a, b, c, h0', h1', h2'⟩ := p1ncPoly_exists v.1 v.2
  obtain ⟨x, hx, hsm⟩ := p1nc_exists_field hA δ h0 hmono hD hδ0 (p1ncPoly_sm a b c) h1'
  have hxK : x ∈ p1ncK hA δ h0 hmono hD := by
    rw [mem_p1ncK, hx]; exact p1ncPoly_hol a b c
  refine ⟨⟨x, hxK⟩, ?_, hsm⟩
  change (p1NEta hA δ h0 hmono hD x (Sum.inl (pt 0)),
    p1NEta hA δ h0 hmono hD x (Sum.inl (pt 2))) = v
  rw [hx]
  exact Prod.ext h0' h2'

theorem p1ncKEv_surjective (hδ0 : δ 0 < 2 * Real.pi) :
    Surjective (p1ncKEv hA δ h0 hmono hD) := fun v =>
  let ⟨x, hx, _⟩ := p1ncKEv_exists hA δ h0 hmono hD hδ0 v
  ⟨x, hx⟩

/-- **`dim p1ncK = 4`**, for `δ₀ < 2π`: the holomorphic fields along `u₀` in `E_{u₀}` are the
quadratic fields vanishing at `e₁`, constant on the ghost. -/
theorem p1ncK_finrank (hδ0 : δ 0 < 2 * Real.pi) : finrank ℝ (p1ncK hA δ h0 hmono hD) = 4 := by
  have e := LinearEquiv.ofBijective (p1ncKEv hA δ h0 hmono hD)
    ⟨p1ncKEv_injective hA δ h0 hmono hD, p1ncKEv_surjective hA δ h0 hmono hD hδ0⟩
  rw [e.finrank_eq, finrank_prod, finrank_euclideanSpace, Fintype.card_fin]

/-- **The holomorphic fields of `E_{u₀}` are smooth points**, for `δ_m < 2π`. -/
theorem p1ncK_le_smooth (hδ : ∀ m, δ m < 2 * Real.pi) :
    p1ncK hA δ h0 hmono hD ≤ (EU).smooth := by
  intro x hx
  obtain ⟨x', hx', hsm⟩ := p1ncKEv_exists hA δ h0 hmono hD (hδ 0)
    (p1ncKEv hA δ h0 hmono hD ⟨x, hx⟩)
  have e := p1ncKEv_injective hA δ h0 hmono hD hx'
  have e' : x'.1 = x := congrArg Subtype.val e
  rw [← e']
  exact hsm hδ

end Elements

/-! ## 5. The projection along a finite-dimensional sc-subspace -/

section Proj

variable {E : ScBanach} (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {G K : Submodule ℝ (E 0)} (h : E.IsScSplitting G K)

/-- **The sc-operator `V ⊕ E → G`, `(a, v) ↦ P_G v`**, for an sc-splitting `E = G ⊕ K`. -/
def p1ncT : ScOperator ((ScBanach.const V).prod E) h.left where
  lvl m := (h.proj m).comp (ContinuousLinearMap.snd ℝ V (E m))
  incl_comm m x := Subtype.ext (h.incl_proj m x.2)

lemma p1ncT_apply (e : ((ScBanach.const V).prod E) 0) : p1ncT V h 0 e = h.proj 0 e.2 := rfl

/-- The kernel of `(a, v) ↦ P_G v` is `V ⊕ K`. -/
lemma p1ncT_eq_zero_iff (e : ((ScBanach.const V).prod E) 0) : p1ncT V h 0 e = 0 ↔ e.2 ∈ K := by
  rw [p1ncT_apply]
  constructor
  · intro he
    have h1 := h.sub_proj_mem 0 e.2
    rw [he] at h1
    have h2 : e.2 - 0 ∈ K := h1
    rwa [sub_zero] at h2
  · intro he
    exact h.proj_apply_right 0 (b := e.2) he

lemma p1ncT_surjective : Surjective (p1ncT V h 0) := fun y =>
  ⟨((0 : V), (y.1 : E 0)), h.proj_apply_left 0 y.2⟩

/-- The kernel of `(a, v) ↦ P_G v`, as `V × K`. -/
def p1ncTKer : LinearMap.ker (p1ncT V h 0 : ((ScBanach.const V).prod E) 0 →ₗ[ℝ] h.left 0) ≃ₗ[ℝ]
    V × K where
  toFun p := (p.1.1, ⟨p.1.2, (p1ncT_eq_zero_iff V h p.1).1 p.2⟩)
  invFun q := ⟨(q.1, (q.2 : E 0)), (p1ncT_eq_zero_iff V h (q.1, (q.2 : E 0))).2 q.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

variable [FiniteDimensional ℝ K]

/-- **`(a, v) ↦ P_G v` is sc-Fredholm of index `dim V + dim K`** and onto, for a
finite-dimensional `K`. -/
theorem p1ncT_isScFredholm :
    IsScFredholm (p1ncT V h) ∧ scIndex (p1ncT V h) = (finrank ℝ V : ℤ) + finrank ℝ K := by
  have hr : LinearMap.range (p1ncT V h 0 : ((ScBanach.const V).prod E) 0 →ₗ[ℝ] h.left 0) = ⊤ :=
    LinearMap.range_eq_top.2 (p1ncT_surjective V h)
  have hsub : Subsingleton (h.left 0 ⧸ LinearMap.range
      (p1ncT V h 0 : ((ScBanach.const V).prod E) 0 →ₗ[ℝ] h.left 0)) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    exact (Submodule.Quotient.eq _).2 (hr ▸ Submodule.mem_top)
  have hker : FiniteDimensional ℝ (LinearMap.ker
      (p1ncT V h 0 : ((ScBanach.const V).prod E) 0 →ₗ[ℝ] h.left 0)) :=
    (p1ncTKer V h).symm.finiteDimensional
  have hF : (p1ncT V h 0).IsFredholm := by
    refine isFredholm_of_banach _ hker ?_ inferInstance
    have hc : IsClosed ((⊤ : Submodule ℝ (h.left 0)) : Set (h.left 0)) := isClosed_univ
    rw [← hr] at hc
    exact hc
  have hK : K ≤ E.smooth := (E.proposition_1_1_7_iff K).1 h.2.1
  refine ⟨isScFredholm_iff.2 ⟨hF, fun m e he => ?_⟩, ?_⟩
  · have h1 : ((h.proj 0 e.2 : E.levelSub G 0) : E 0) ∈ LinearMap.range
        (E.toBase m : E m →ₗ[ℝ] E 0) :=
      (ScBanach.ofSubspace_mem_range_toBase_iff h.1).1 he
    have h2 : e.2 - ((h.proj 0 e.2 : E.levelSub G 0) : E 0) ∈ LinearMap.range
        (E.toBase m : E m →ₗ[ℝ] E 0) := by
      obtain ⟨y, hy⟩ := (ScScale.mem_smooth_iff _).1 (hK (h.sub_proj_mem 0 e.2)) m
      exact ⟨y, hy⟩
    have h3 := Submodule.add_mem _ h2 h1
    rw [sub_add_cancel] at h3
    obtain ⟨y, hy⟩ := h3
    refine ⟨(show ((ScBanach.const V).prod E) m from (e.1, y)), ?_⟩
    rw [ScBanach.prod_toBase, ScBanach.const_toBase]
    exact Prod.ext rfl hy
  · unfold scIndex
    have hc : finrank ℝ (h.left 0 ⧸ LinearMap.range
        (p1ncT V h 0 : ((ScBanach.const V).prod E) 0 →ₗ[ℝ] h.left 0)) = 0 :=
      finrank_zero_of_subsingleton
    rw [(p1ncTKer V h).finrank_eq, finrank_prod, hc]
    push_cast; ring

end Proj

/-! ## 6. The joint witness -/

section Witness

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

/-- **An operator with the hypotheses of `p1nc_transversal`**, for `δ_m < 2π`: `G` an
sc-complement of the holomorphic fields `p1ncK` in `E_{u₀}` (Proposition 1.1.7 of the book) and
`T(a, v) = P_G v : ℂ ⊕ E_{u₀} → G`.  It is sc-Fredholm of index `2 + 4 = 6`, and `T(0, v) = 0`
exactly for the holomorphic fields `v`. -/
theorem p1nc_transversal_op (hδ : ∀ m, δ m < 2 * Real.pi) :
    ∃ (F : ScBanach) (T : ScOperator ((ScBanach.const ℂ).prod EU) F),
      IsScFredholm T ∧ scIndex T = 6 ∧ P1NCKerHol hA δ h0 hmono hD T := by
  obtain ⟨G, hG⟩ := (EU).proposition_1_1_7 (p1ncK hA δ h0 hmono hD)
    (p1ncK_le_smooth hA δ h0 hmono hD hδ)
  have h := hG.symm
  obtain ⟨hT, hidx⟩ := p1ncT_isScFredholm ℂ h
  refine ⟨h.left, p1ncT ℂ h, hT, ?_, fun v hv => ?_⟩
  · rw [hidx, Complex.finrank_real_complex, p1ncK_finrank hA δ h0 hmono hD (hδ 0)]
    norm_num
  · exact (mem_p1ncK hA δ h0 hmono hD).1 ((p1ncT_eq_zero_iff ℂ h ((0 : ℂ), v)).1 hv)

/-- **The hypotheses of `p1nc_transversal` can be met jointly**: an atlas with the standard
neck charts, the weights `δ_m = π - 1/(m+2)`, the density of the smooth sections, and an
sc-Fredholm operator `T` on `ℂ ⊕ E_{u₀}` of index `6` whose kernel elements `(0, v)` are
holomorphic fields along `u₀`. -/
theorem p1nc_transversal_witness :
    ∃ (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) (hA : IsStdNeck A)
      (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
      (F : ScBanach) (T : ScOperator ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) F),
      IsScFredholm T ∧ scIndex T = 6 ∧ P1NCKerHol hA δ h0 hmono hD T := by
  obtain ⟨A, hA, -, -, hD, -⟩ := p1n_exists_chart
  obtain ⟨F, T, hT⟩ := p1nc_transversal_op hA _ _ _ hD nodeWeights_spec.2.2
  exact ⟨A, hA, _, _, _, hD, F, T, hT⟩

/-- **The conclusions of `p1nc_transversal` hold for the witness**: `T₀` is onto, its kernel
has dimension `6`, and `dim p1ncK = 4`. -/
theorem p1nc_transversal_witness_onto :
    ∃ (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) (hA : IsStdNeck A)
      (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
      (F : ScBanach) (T : ScOperator ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) F),
      Surjective (T 0) ∧ finrank ℝ (LinearMap.ker
        (T 0 : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0 →ₗ[ℝ] F 0)) = 6 ∧
        finrank ℝ (p1ncK hA δ h0 hmono hD) = 4 := by
  obtain ⟨A, hA, δ, h0, hmono, hD, F, T, hT, hidx, hker⟩ := p1nc_transversal_witness
  obtain ⟨h1, h2, h3, -⟩ := p1nc_transversal hA δ h0 hmono hD T hT hidx hker
  exact ⟨A, hA, δ, h0, hmono, hD, F, T, h1, h2, h3⟩

end Witness

end GWMemoir
