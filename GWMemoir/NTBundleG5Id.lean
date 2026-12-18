import GWMemoir.NTBundleG5
import GWMemoir.P1CptEtaObj

/-!
# A section along `u₀` whose glued map over `a ≠ 0` is the identity

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.18) and Propositions 4.7,
4.23 (the zeros of the filled section of a chart on a tree of spheres), for Theorem 1.12 on
`Z̄_{0,3}(ℙ¹, [ℙ¹])`: the holomorphic side of `nt_fillG_zero_iff_glued_sphTree2_smoothO` at an
explicit section.

On the glued surface a ghost point `χ⁻¹(v)` sits at the main coordinate `w = c/v`, `c = c(a)`
(`nodeSa_c`).  The section `g5EtaId a` along `u₀ = (id, e₂)` of `twoSpheres` is

* `0` on the main sphere;
* `φ(χ⁻¹(c/v))` at the ghost point `χ⁻¹(v)` when `2|c/v| < 1`, `0` otherwise and at `-e₂`

(`φ` the chart of `S²` at `e₂`).  Then:

* **`g5_gl_etaId`**: `⊕_a exp_{u₀}(g5EtaId a) = id` on `S²` for `0 < |a| < 1/2`, with the local
  addition `p1NLoc` and every cut-off `β` with (2.1);
* `g5_dbar_sphere3_id`: `∂̄_{jStd}(id) = 0` on `S²`;
* **`g5_dbar_mapSa_etaId`**: `∂̄_{jStd}(p1NMapSa p1NLoc c β a (g5EtaId a)) = 0` on `S_a`: the map
  of the chart over `a` at this section is holomorphic.

The section `g5EtaId a` is a section in the sense of `Section E2 twoSpheres`; its membership in
the space `E_c` of a chart on `sphTree2` and its splicing projection are not treated here.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-- **The section with the identity as glued map**: `0` on the main sphere, and
`φ(χ⁻¹(c(a)/χ(y)))` at the ghost point `y ≠ -e₂` when `2|c(a)/χ(y)| < 1`, `0` otherwise. -/
def g5EtaId (a : ℂ) : Section E2 twoSpheres
  | Sum.inl _ => 0
  | Sum.inr y =>
    if y ≠ -pt 2 ∧ 2 * ‖nodeSa_c a / nodeU_chart y‖ < 1 then
      extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (nodeU_chart.symm (nodeSa_c a / nodeU_chart y))
    else 0

lemma g5EtaId_inl (a : ℂ) (y : S2) : g5EtaId a (Sum.inl y) = 0 := rfl

lemma g5EtaId_inr_neg (a : ℂ) : g5EtaId a (Sum.inr (-pt 2)) = 0 := by
  simp [g5EtaId]

/-- At the ghost point `χ⁻¹(c/w)`, `2|w| < 1`, the section is `φ(χ⁻¹ w)`. -/
lemma g5EtaId_inr_chi {a w : ℂ} (hw0 : w ≠ 0) (hw : 2 * ‖w‖ < 1) :
    g5EtaId a (Sum.inr (nodeU_chart.symm (nodeSa_c a / w))) =
      extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (nodeU_chart.symm w) := by
  have hc := nodeSa_c_ne_zero a
  have e : nodeSa_c a / nodeU_chart (nodeU_chart.symm (nodeSa_c a / w)) = w := by
    rw [nodeSa_chi_chi_symm]; field_simp
  simp only [g5EtaId, e]
  rw [if_pos ⟨nodeSa_chi_symm_ne _, hw⟩]

/-- Off the main region (`b(χ(y)) ≠ 1`), `2|χ(y)| < 1`. -/
lemma g5_small_of_b_ne {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    {w : ℂ} (hb : nodeSec_b β (glLength a) w ≠ 1) : 2 * ‖w‖ < 1 := by
  by_cases hw0 : w = 0
  · rw [hw0, norm_zero]; norm_num
  have hR := Neck.four_lt_glLength ha0 ha
  have hπ := Real.pi_pos
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
  rw [nodeSec_b, if_neg hw0] at hb
  have hs : glLength a / 2 - 1 < -Real.log ‖w‖ / (2 * Real.pi) - 1 := by
    by_contra h
    exact hb (Neck.βa_one hβ (not_lt.1 h))
  have hlog : Real.log ‖w‖ < -(2 * Real.pi) := by
    have h1 : glLength a / 2 < -Real.log ‖w‖ / (2 * Real.pi) := by linarith
    rw [lt_div_iff₀ (by positivity)] at h1
    nlinarith
  have h2 : ‖w‖ < Real.exp (-(2 * Real.pi)) := by
    rw [← Real.exp_log hwpos]; exact Real.exp_lt_exp.2 hlog
  linarith [p1nf_small]

/-- **The glued map of `exp_{u₀}(g5EtaId a)` is the identity** for `0 < |a| < 1/2`. -/
theorem g5_gl_etaId {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    p1NGl β a (p1NPre p1NLoc (g5EtaId a)) = id := by
  funext y
  have hmain : p1NPre p1NLoc (g5EtaId a) (Sum.inl y) = y := by
    simp only [p1NPre, p1NFold_inl, g5EtaId_inl]
    exact p1NLoc.ex_zero y
  unfold p1NGl
  split_ifs with h
  · exact hmain
  push Not at h
  obtain ⟨hy, hb⟩ := h
  have hsrc : y ∈ (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).source :=
    p1n_mem_source_pt2 ((nodeSa_mem_chi_source_iff y).2 hy)
  have hG : nodeSec_G β a
      (fun x => extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (p1NPre p1NLoc (g5EtaId a) x)) y =
      extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y := by
    unfold nodeSec_G
    rw [if_neg hy]
    split_ifs with hw0
    · have hy2 : y = pt 2 := by
        rw [← nodeSa_chi_symm_chi hy, hw0, nodeSa_chi_symm_zero]
      simp only [p1NPre, p1NFold_inr, g5EtaId_inr_neg, hy2]
      exact congrArg _ (p1NLoc.ex_zero _)
    · have hw := g5_small_of_b_ne hβ ha0 ha hb
      have e : p1NPre p1NLoc (g5EtaId a)
          (Sum.inr (nodeU_chart.symm (nodeSa_c a / nodeU_chart y))) = y := by
        simp only [p1NPre, p1NFold_inr]
        rw [g5EtaId_inr_chi hw0 hw, p1ce_ex_phi hw, nodeSa_chi_symm_chi hy]
      simp only [hmain, e]
      module
  rw [hG]
  exact (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).left_inv hsrc

/-- **`∂̄_{jStd}(id) = 0` on `S²`.** -/
theorem g5_dbar_sphere3_id : sphere3.dbar jStd (id : S2 → S2) = 0 := by
  funext y
  have hd : ∀ w : E2, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (@id sphere3.S) y w = w := fun w => by
    rw [mfderiv_id]; rfl
  set M : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (@id sphere3.S) y with hM
  have hd' : M = ContinuousLinearMap.id ℝ E2 := ContinuousLinearMap.ext hd
  change (1 / 2 : ℝ) • @HAdd.hAdd (E2 →L[ℝ] E2) (E2 →L[ℝ] E2) (E2 →L[ℝ] E2) _ M
    ((jStdMap y).comp (M.comp (jStdMap y))) = (0 : E2 →L[ℝ] E2)
  have hj : (jStdMap (y : S2)).comp (jStdMap (y : S2)) = -ContinuousLinearMap.id ℝ E2 :=
    jStdMap_sq y
  rw [hd', ContinuousLinearMap.id_comp]
  erw [hj]
  rw [add_neg_cancel, smul_zero]

/-- **The map of the chart over `a ≠ 0` at `g5EtaId a` is holomorphic**:
`∂̄_{jStd}(p1NMapSa p1NLoc c β a (g5EtaId a)) = 0` on `S_a`. -/
theorem g5_dbar_mapSa_etaId (s : Fin 3) (c : p1Conf3) {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ}
    (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    (p1NDomSa s a ha0 ha).dbar jStd (p1NMapSa p1NLoc c β a (g5EtaId a)) = 0 := by
  have hid := g5_gl_etaId hβ ha0 ha
  refine (p1NMapSa_dbar_zero_iff_gl ha0 ha p1NLoc s c β (g5EtaId a) fun y => ?_).2 ?_
  · rw [hid]; exact mdifferentiableAt_id
  · rw [hid]; exact g5_dbar_sphere3_id

end GWMemoir
