import GWMemoir.NodeQHUnif
import GWMemoir.NodeQSphere
import GWMemoir.AreaPWitness

/-!
# Witnesses on `Q = S²` for the glued maps and the slice of class `H^{k,δ₀}`

The target is the round sphere `S²` with its area form `omS2` (`GWMemoir.NodeQSphere`), the
centre `q = e₀`; no chart of `S²` covers `S²`.

* `nodeQH_sobInvSec_smul`: the class `H^{k,δ}` (`SobInvSec`) is stable under multiplication by a
  constant.
* **`nodeQH_glued_witness_S2`**: for every cut-off `β` and `0 < δ₀ < 2π` there is a small
  section `η` of class `H^{3,δ₀}` (a multiple of the section of `GWMemoir.AreaPWitness`) with
  `(0, η)` in the splicing core, such that `η` and the glued map `exp_u(η)` into `S²` are not `C¹`
  at the nodal point `inl e₂`, and a stable map of class `(3, δ₀)` into `(S², omS2)` represents
  `α_{(0,η)}`, with vanishing area (`nodeQH_glued_stableMap`).
* **`memoir_polyfold_structure_nodeQH_S2`**: the slice `nodeQHS2Data` (the smooth slice
  `nodeQS2Data` read through `NodeQData.toQH`) for `k ≥ 3`, `0 < δ₀ < 2π`: the glued map over
  `a = 0` of the parameter `nodeQHS2Par` (`θ ≠ 0`) is not constant, and
  `memoir_polyfold_structure_nodeQH` holds.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Neck

/-! ## 1. Multiples of sections of class `H^{k,δ}` -/

section Smul

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {k : ℕ} {δ : ℝ}

/-- **The class `H^{k,δ}` is stable under multiplication by a constant.** -/
theorem nodeQH_sobInvSec_smul {η : twoSpheres.S → E} (hη : SobInvSec k δ η) (t : ℝ) :
    SobInvSec k δ fun z => t • η z := by
  refine ⟨continuous_const.smul hη.1, fun p hp x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨φ, hφ, s₀, hc, hH⟩ := hη.2.1 p hp x hx
    refine ⟨φ, hφ, s₀, fun p' hp' => ⟨(hc p' hp').1, by
      rw [extChartAt_model_space_eq_id]; trivial⟩, fun ℓ => ?_⟩
    convert hH (t • ℓ) using 1
    funext p'
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq,
      smul_eq_mul, ← smul_sub, map_smul]
    rfl
  · obtain ⟨ε, hε, hc, hH⟩ := hη.2.2 x hx
    refine ⟨ε, hε, fun p' hp' => ⟨(hc p' hp').1, by
      rw [extChartAt_model_space_eq_id]; trivial⟩, fun ℓ => ?_⟩
    convert hH (t • ℓ) using 1
    funext p'
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq,
      smul_eq_mul, map_smul]
    rfl

end Smul

/-! ## 2. A glued map into `S²` which is not `C¹` at the nodal point -/

section Glued

lemma nodeQH_abs_areaPA_le {d : ℝ} (hd : 0 ≤ d) (s : ℝ) : |areaPA d s| ≤ 1 := by
  by_cases hs : s ≤ 1
  · rw [areaPA_eq_zero hs, abs_zero]; exact zero_le_one
  · refine (abs_areaPA_le d s).trans ?_
    rw [Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg hd (by linarith)

lemma nodeQH_norm_areaPEta_le {d : ℝ} (hd : 0 ≤ d) (z : twoSpheres.S) : ‖areaPEta d z‖ ≤ 1 := by
  rcases z with y | y
  · change ‖areaPW d y‖ ≤ 1
    unfold areaPW
    split_ifs
    · rw [norm_zero]; exact zero_le_one
    · rw [areaPH, norm_smul, Real.norm_eq_abs]
      have hn : ‖areaE 0‖ = 1 := by simp
      rw [hn, mul_one]
      exact nodeQH_abs_areaPA_le hd _
  · change ‖(0 : E2)‖ ≤ 1
    rw [norm_zero]; exact zero_le_one

/-- **A glued map into `S²` of a section of class `H^{3,δ₀}` which is not `C¹` at the nodal
point**: for every cut-off `β` and `0 < δ₀ < 2π` there is a section `η` with values in the ball
`‖v‖ < r_{e₀}`, of class `H^{3,δ₀}`, with `(0, η)` in the splicing core, such that neither `η`
nor `exp_u(η) = φ_{e₀}⁻¹ ∘ (φ_{e₀}(e₀) + η)` is `C¹` at `inl e₂`, and a stable map of class
`(3, δ₀)` into `(S², omS2)` represents `α_{(0,η)}`, with vanishing area. -/
theorem nodeQH_glued_witness_S2 {β : ℝ → ℝ} (hβ : IsCutoff β) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < 2 * Real.pi) :
    ∃ η : twoSpheres.S → E2, SobInvSec 3 δ η ∧ NodeQSmall (pt 0) η ∧
      ¬ ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 η (Sum.inl (pt 2)) ∧
      ¬ ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (nodeQ_glued0 (pt 0) η) (Sum.inl (pt 2)) ∧
      ∃ hK : ((0 : ℂ), η) ∈ nodeU_K nodeU_stdDisks β, ∃ α : StableMap omS2 4 3 δ,
        nodeQ_IsFam (pt 0) β α 0 hK.1 η ∧ ∀ x, α.dom.area omS2 α.u x = 0 := by
  set d := (δ + 2 * Real.pi) / 2
  have hd : 0 < d := by positivity
  have hδd : δ < d := by simp only [d]; linarith
  have hd' : d < 2 * Real.pi := by simp only [d]; linarith
  set r := nodeQ_r E2 (pt 0) with hr
  have hr0 : 0 < r := nodeQ_r_pos (pt 0)
  set t := r / 2 with ht
  have ht0 : t ≠ 0 := (half_pos hr0).ne'
  set η : twoSpheres.S → E2 := fun z => t • areaPEta d z with hηdef
  have hη : SobInvSec 3 δ η := nodeQH_sobInvSec_smul (areaPEta_sobInvSec hd hδd 3) t
  have hs : NodeQSmall (pt 0) η := fun z => by
    change ‖t • areaPEta d z‖ < r
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr0)]
    calc r / 2 * ‖areaPEta d z‖ ≤ r / 2 * 1 :=
          mul_le_mul_of_nonneg_left (nodeQH_norm_areaPEta_le hd.le z) (half_pos hr0).le
      _ < r := by linarith
  have hm : η nodeU_x = η nodeU_y := by
    change t • areaPEta d nodeU_x = t • areaPEta d nodeU_y
    rw [areaPEta_match]
  have hn : ¬ ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 η (Sum.inl (pt 2)) := fun h => by
    refine areaPEta_not_contMDiffAt hd hd' ?_
    have hc : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) 1 (fun _ : twoSpheres.S => t⁻¹) (Sum.inl (pt 2)) :=
      contMDiffAt_const
    have h' := hc.smul h
    refine h'.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    change areaPEta d z = t⁻¹ • t • areaPEta d z
    rw [inv_smul_smul₀ ht0]
  have hng : ¬ ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (nodeQ_glued0 (pt 0) η) (Sum.inl (pt 2)) :=
    fun h => by
      apply hn
      have hsrc : nodeQ_glued0 (pt 0) η (Sum.inl (pt 2)) ∈ (chartAt E2 (pt 0)).source := by
        rw [← extChartAt_source 𝓘(ℝ, E2)]
        exact nodeQ_exp_mem_source (hs _)
      have h1 := ((contMDiffAt_extChartAt' (n := 1) hsrc).comp _ h)
      have h2 := h1.sub (contMDiffAt_const (c := nodeQ_c (pt 0)))
      refine h2.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      change η z = extChartAt 𝓘(ℝ, E2) (pt 0) (nodeQ_exp (pt 0) (η z)) - nodeQ_c (pt 0)
      rw [nodeQ_chart_exp (hs z), add_sub_cancel_left]
  have hK : ((0 : ℂ), η) ∈ nodeU_K nodeU_stdDisks β :=
    ⟨by simp, nodeU_mem_sec_of_continuous nodeU_stdDisks hη.1 hm, fun h => absurd rfl h⟩
  exact ⟨η, hη, hs, hn, hng, hK,
    nodeQH_glued_stableMap omS2 hβ le_rfl (pt 0) hK hη hδ hδ'.le hs⟩

end Glued

/-! ## 3. The slice into `S²` -/

section Slice

variable (k : ℕ) {δ : ℝ} (hδ : δ < 2 * Real.pi)

/-- **The slice of class `H^{k,δ}` into `S²`**: the smooth slice `nodeQS2Data` with the sections
`g₁ e₀`. -/
def nodeQHS2Data : NodeQHData E2 S2 k δ :=
  nodeQS2Data.toQH k hδ (by simp [nodeQS2Data])

/-- The parameter `(0, (r/2) e₀)`, `r = r_{e₀}`. -/
def nodeQHS2Par : (nodeQHS2Data k hδ).Par :=
  ⟨(0, (nodeQ_r E2 (pt 0) / 2) • nodeSecTheta), by
    have hr := nodeQ_r_pos (E := E2) (pt 0)
    change ‖(0 : E2)‖ + ∑ i : Fin 1, |((nodeQ_r E2 (pt 0) / 2) •
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1))) i| <
      nodeQ_r E2 (pt 0)
    simp [abs_of_pos (half_pos hr)]
    linarith⟩

lemma nodeQHS2Par_ne : (nodeQHS2Par k hδ).1.2 ≠ 0 :=
  smul_ne_zero (div_ne_zero (nodeQ_r_pos (E := E2) (pt 0)).ne' two_ne_zero) nodeSecTheta_ne

/-- **Witness on `Q = S²` for the slice of class `H^{k,δ₀}`**, `k ≥ 3`, `0 < δ₀ < 2π`: no chart
of `S²` covers `S²`; the glued map into `S²` over `a = 0` of the parameter `nodeQHS2Par`
(`θ ≠ 0`) is not constant; and `memoir_polyfold_structure_nodeQH` holds on the category of the
glued maps of the slice. -/
theorem memoir_polyfold_structure_nodeQH_S2 (hk : 3 ≤ k) (hδ0 : 0 < δ) :
    (∀ y : S2, (chartAt E2 y).source ≠ univ) ∧
    (nodeQHObj omS2 k ⟨hk, hδ0, hδ.le⟩ (nodeQHS2Data k hδ) nodeGoodBall0
      (nodeQHS2Par k hδ)).dom = twoSpheres ∧
    (∃ z z', (nodeQHObj0 omS2 k ⟨hk, hδ0, hδ.le⟩ (nodeQHS2Data k hδ) (nodeQHS2Par k hδ)).u z ≠
      (nodeQHObj0 omS2 k ⟨hk, hδ0, hδ.le⟩ (nodeQHS2Data k hδ) (nodeQHS2Par k hδ)).u z') ∧
    ∃ (hm : @TopologicalSpace.MetrizableSpace
        (nodeQHCat omS2 k ⟨hk, hδ0, hδ.le⟩ (nodeQHS2Data k hδ)).OrbitSpace
        ((basicOf (nodeQHU omS2 k ⟨hk, hδ0, hδ.le⟩ (nodeQHS2Data k hδ))
          (nodeQHT omS2 k ⟨hk, hδ0, hδ.le⟩ (nodeQHS2Data k hδ))).natTop
          (nodeQHU_hasClassUniformizers omS2 k ⟨hk, hδ0, hδ.le⟩ (nodeQHS2Data k hδ)))),
      (basicOf (nodeQHU omS2 k ⟨hk, hδ0, hδ.le⟩ (nodeQHS2Data k hδ))
        (nodeQHT omS2 k ⟨hk, hδ0, hδ.le⟩ (nodeQHS2Data k hδ))).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
        Nonempty (PolyfoldClass ((basicOf (nodeQHU omS2 k ⟨hk, hδ0, hδ.le⟩ (nodeQHS2Data k hδ))
          (nodeQHT omS2 k ⟨hk, hδ0, hδ.le⟩ (nodeQHS2Data k hδ))).toGCTOfMetrizable
            (nodeQHU_hasClassUniformizers omS2 k ⟨hk, hδ0, hδ.le⟩ (nodeQHS2Data k hδ))
              hm).toGroupoidStr.OrbitSpace) :=
  ⟨nodeQ_S2_not_chart, nodeQHObj_dom _ _ |>.trans (nodeGoodDom_zero rfl),
    nodeQHObj0_nonconst _ (nodeQHS2Par_ne k hδ),
    memoir_polyfold_structure_nodeQH omS2 k ⟨hk, hδ0, hδ.le⟩ (nodeQHS2Data k hδ)⟩

end Slice

end GWMemoir
