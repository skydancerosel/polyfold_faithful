import GWMemoir.P1CptEtaObj

/-!
# The point `x(a)` of the one-node chart depends continuously on `a`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 and §3.2 (the chart
of a ghost-bubble stratum through the splicing core `O`), for Theorem 1.12, toward Gromov
compactness for `Z̄_{0,3}(ℙ¹, [ℙ¹])` (step 12.2 of the plan).

`GWMemoir.P1CptEtaObj` proves that `a ↦ x(a) = (a, π_a τ(c(a)))` is continuous at `a = 0`.  Here:
`a ↦ τ(c(a))` is continuous at every `a₀` with `|c(a₀)| < 1` (`p1ce_continuousAt_tau`), and the
splicing projection is continuous on `{|a| < a₁}`, so **`p1ce_continuousAt_X`**: `a ↦ x(a)` is
continuous at every `a₀` with `|a₀| < a₁` and `|c(a₀)| < 1`, and **`p1ce_continuousOn_X`**: it is
continuous on the disc `|a| < a₁` (there `|a| < 1/2`, so `|c(a)| < 1/4`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hσ : P1NSigDisc A) (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {m₁ : ℝ} (hM : EtaGRad A m₁)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

/-- **`a ↦ τ(c(a))` is continuous at every `a₀` with `|c(a₀)| < 1`**, for `δ₀ < 2π`. -/
theorem p1ce_continuousAt_tau (hδ : δ 0 < 2 * Real.pi) {a₀ : ℂ}
    (ha₀ : ‖nodeDef212_cc a₀‖ < 1) :
    ContinuousAt (p1ceTau hA δ h0 hmono hD hG hβ hM) a₀ := by
  have hcc := nodeDef212_continuous_cc
  have hev : ∀ᶠ a in 𝓝 a₀, ‖nodeDef212_cc a‖ ≤ 1 := by
    filter_upwards [hcc.norm.continuousAt.eventually (gt_mem_nhds ha₀)] with a ha
    exact ha.le
  have hc := (continuous_etaBlk (δ := δ) (h0 := h0) (hmono := hmono) hG hβ contDiff_p1cePhi m₁
    hδ).comp (hcc.prodMk (continuous_const (y := (0 : ℝ))))
  have key : ContinuousAt (fun a => (p1ceTau hA δ h0 hmono hD hG hβ hM a).1) a₀ := by
    refine hc.continuousAt.congr ?_
    filter_upwards [hev] with a ha
    exact (p1ceTau_val hA δ h0 hmono hD hG hβ hM ha).symm
  rw [Metric.continuousAt_iff] at key ⊢
  intro ε hε
  obtain ⟨d, hd, h⟩ := key ε hε
  exact ⟨d, hd, fun {x} hx => h hx⟩

include hδ0 in
/-- The splicing projection is continuous at `(a₀, τ(c(a₀)))` for `|a₀| < a₁`. -/
lemma p1ce_continuousAt_proj_at {a₀ : ℂ} (ha₀ : ‖a₀‖ < saA1 hG) :
    ContinuousAt (fun p : (linFamDom EU) 0 => p1NProj hA δ h0 hmono hD hG hσ hβ p.1 p.2)
      (a₀, p1ceTau hA δ h0 hmono hD hG hβ hM a₀) := by
  have hU : IsOpen (linFamU EU (saA1 hG)) :=
    isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  have hmem : (a₀, p1ceTau hA δ h0 hmono hD hG hβ hM a₀) ∈ linFamU EU (saA1 hG) := ha₀
  exact ((p1NProj_isScSmooth hA δ h0 hmono hD hG hσ hδ0 hβ 0).isSc0.continuousOn_base
    ).continuousAt (hU.mem_nhds hmem)

include hδ0 in
/-- **`a ↦ x(a)` is continuous at every `a₀` with `|a₀| < a₁` and `|c(a₀)| < 1`**, for
`δ₀ < 2π`. -/
theorem p1ce_continuousAt_X (hδ : δ 0 < 2 * Real.pi) {a₀ : ℂ} (ha₀ : ‖a₀‖ < saA1 hG)
    (hc₀ : ‖nodeDef212_cc a₀‖ < 1) :
    ContinuousAt (p1ceX hA δ h0 hmono hD hG hσ hβ hM) a₀ := by
  have hf : ContinuousAt (fun a : ℂ =>
      ((a, p1ceTau hA δ h0 hmono hD hG hβ hM a) : (linFamDom EU) 0)) a₀ :=
    continuousAt_id.prodMk (p1ce_continuousAt_tau hA δ h0 hmono hD hG hβ hM hδ hc₀)
  have hF : ContinuousAt (fun a : ℂ =>
      p1NProj hA δ h0 hmono hD hG hσ hβ a (p1ceTau hA δ h0 hmono hD hG hβ hM a)) a₀ :=
    ContinuousAt.comp (g := fun p : (linFamDom EU) 0 =>
      p1NProj hA δ h0 hmono hD hG hσ hβ p.1 p.2)
      (f := fun a : ℂ => ((a, p1ceTau hA δ h0 hmono hD hG hβ hM a) : (linFamDom EU) 0))
      (p1ce_continuousAt_proj_at hA δ h0 hmono hD hG hσ hδ0 hβ hM ha₀) hf
  exact continuousAt_id.prodMk hF

include hδ0 in
/-- **`a ↦ x(a)` is continuous on the disc `|a| < a₁`**, for `δ₀ < 2π`. -/
theorem p1ce_continuousOn_X (hδ : δ 0 < 2 * Real.pi) :
    ContinuousOn (p1ceX hA δ h0 hmono hD hG hσ hβ hM) (Metric.ball 0 (saA1 hG)) := by
  intro a ha
  rw [mem_ball_zero_iff] at ha
  have hc : ‖nodeDef212_cc a‖ < 1 := (p1cpt_norm_cc_lt (saA1_half hG ha)).trans (by norm_num)
  exact (p1ce_continuousAt_X hA δ h0 hmono hD hG hσ hδ0 hβ hM hδ ha hc).continuousWithinAt

end GWMemoir
