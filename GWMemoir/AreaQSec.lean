import GWMemoir.AreaQGlued
import GWMemoir.AreaPWitness
import GWMemoir.AreaHSecFamily

/-!
# The slice of sections of class `H^{k,δ}` without a condition at the nodal points

The sections `g_i` of the slice `AreaHSecData` vanish on the discs `D_x ∪ D_y` (off the core
`nodeGoodCore`), and these discs are neighbourhoods of the nodal points.  So the `g_i` vanish
near the nodal points and the field `nodeC1` (`C¹` at the nodal points) follows from the field
`core`.

* `areaQ_eventually_not_core_inl`, `areaQ_eventually_not_core_inr`: the points near a nodal point
  lie off the core.
* **`areaQ_nodeC1_of_core`**: a map vanishing off the core is `C¹` at the nodal points.
* **`AreaHSecData.ofCore`**: the data of the slice from `β`, `q`, `g`, the class `H^{k,δ}` of
  the combinations, `core` and linear independence alone; the statements on `AreaHSecData`
  (the slice, Proposition 3.12, the polyfold structure, Theorem 1.10) apply to it.
* `areaQ_glued_witness`: the glued map over `a = 0` of the section of `GWMemoir.AreaPWitness`,
  which is not `C¹` at `inl e₂`, by `areaQ_glued_stableMap_node_sob` (only `SobInvSec`).
-/

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Neck

/-- The disc `{nodeSa_disc}` of `S²` is a neighbourhood of `e₂`. -/
lemma areaQ_disc_nhds : ∀ᶠ y in 𝓝 (pt 2), nodeSa_disc y := by
  have hsrc : pt 2 ∈ nodeU_chart.source := pt2_mem_holChart_neg_source
  have hc : ContinuousAt nodeU_chart (pt 2) := nodeU_chart.continuousAt hsrc
  have hb : Metric.ball (0 : ℂ) (Real.exp (-2 * Real.pi)) ∈ 𝓝 (nodeU_chart (pt 2)) := by
    rw [holChart_neg_pt2]; exact Metric.ball_mem_nhds _ (Real.exp_pos _)
  filter_upwards [hc hb, nodeU_chart.open_source.mem_nhds hsrc] with y hy hs
  exact ⟨(nodeSa_mem_chi_source_iff y).1 hs, (mem_ball_zero_iff.1 hy).le⟩

lemma areaQ_eventually_not_core_inl :
    ∀ᶠ z in 𝓝 (Sum.inl (pt 2) : S22), z ∉ nodeGoodCore := by
  filter_upwards [isOpenMap_inl.image_mem_nhds areaQ_disc_nhds] with z hz hcore
  obtain ⟨y, hy, rfl⟩ := hz
  exact hcore.1 ((nodeSa_mem_Dx y).2 hy)

lemma areaQ_eventually_not_core_inr :
    ∀ᶠ z in 𝓝 (Sum.inr (pt 2) : S22), z ∉ nodeGoodCore := by
  filter_upwards [isOpenMap_inr.image_mem_nhds areaQ_disc_nhds] with z hz hcore
  obtain ⟨y, hy, rfl⟩ := hz
  exact hcore.2 ((nodeSa_mem_Dy y).2 hy)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A map vanishing off the core is `C¹` at the nodal points**: it vanishes near them. -/
theorem areaQ_nodeC1_of_core {g : twoSpheres.S → E} (hg : ∀ z, z ∉ nodeGoodCore → g z = 0) :
    ∀ p ∈ twoSpheres.nodes, ∀ z ∈ p, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 g z := by
  intro p hp z hz
  obtain rfl : p = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hp
  have hev : g =ᶠ[𝓝 z] fun _ => 0 := by
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    · filter_upwards [areaQ_eventually_not_core_inl] with z' hz' using hg z' hz'
    · filter_upwards [areaQ_eventually_not_core_inr] with z' hz' using hg z' hz'
  exact contMDiffAt_const.congr_of_eventuallyEq hev

/-- **The data of the slice without the condition at the nodal points**: the field `nodeC1` of
`AreaHSecData` is supplied by `areaQ_nodeC1_of_core`. -/
def AreaHSecData.ofCore {k : ℕ} {δ : ℝ} (β : ℝ → ℝ) (hβ : IsCutoff β) (q : E) (N : ℕ)
    (g : Fin N → twoSpheres.S → E)
    (sob : ∀ θ : EuclideanSpace ℝ (Fin N), SobInvSec k δ fun z => ∑ i, θ i • g i z)
    (core : ∀ i z, z ∉ nodeGoodCore → g i z = 0) (indep : LinearIndependent ℝ g) :
    AreaHSecData E k δ where
  β := β
  hβ := hβ
  q := q
  N := N
  g := g
  sob := sob
  nodeC1 i := areaQ_nodeC1_of_core (core i)
  core := core
  indep := indep

/-- Every slice is of this form. -/
theorem AreaHSecData.eq_ofCore {k : ℕ} {δ : ℝ} (d : AreaHSecData E k δ) :
    d = AreaHSecData.ofCore d.β d.hβ d.q d.N d.g d.sob d.core d.indep := rfl

/-- **The glued map over `a = 0` of a section that is not `C¹` at the nodal points**, from the
class `H^{3,δ₀}` alone: for every cut-off `β` and `0 < δ₀ < 2π` there is `η`, not `C¹` at
`inl e₂`, with `(0, η)` in the splicing core and a stable map of class `(3, δ₀)` into
`(ℝ², ω₀)` representing `α_{(0,η)}` whose area vanishes on every component. -/
theorem areaQ_glued_witness {β : ℝ → ℝ} (hβ : IsCutoff β) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < 2 * Real.pi) :
    ∃ η : twoSpheres.S → E2, ¬ ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 η (Sum.inl (pt 2)) ∧
      ∃ hK : ((0 : ℂ), η) ∈ nodeU_K nodeU_stdDisks β, ∃ α : StableMap omE2 4 3 δ,
        nodeSa_IsFam (Equiv.refl E2) 0 β α 0 hK.1 η ∧ ∀ x, α.dom.area omE2 α.u x = 0 := by
  obtain ⟨η, hη, -, hm, hn⟩ := areaP_witness hδ hδ'
  have hK : ((0 : ℂ), η) ∈ nodeU_K nodeU_stdDisks β :=
    ⟨by simp, nodeU_mem_sec_of_continuous nodeU_stdDisks hη.1 hm, fun h => absurd rfl h⟩
  exact ⟨η, hn, hK, areaQ_glued_stableMap_node_sob 3 omE2 hβ le_rfl 0 hK hη hδ hδ'.le⟩

end GWMemoir
