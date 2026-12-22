import GWMemoir.P1BunT22

/-!
# The section of the node chart as a pointwise form on the two spheres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.49 (pp. 79–80)
and (4.18) (p. 116).

For a gluing parameter `a ≠ 0` and a section `η` of `u₀^* T S²` over the two spheres, `G` is the
glued map of `exp_{u₀}(η)` and `B` the inverse of the transport `H` of `P1Bu1Tr` on the forms in
the image of the splitting.  The form

  `F_{a,η} = B (∂̄ G)`,   `p1bvF ha η hU`,

satisfies the equations `P1Bu1Sec` of the section of the node chart (`p1bvF_sec`), and `F_{a,η}`
is written out on the two spheres:

* `p1bvF_inl_of_b`: where `b_a = 1` on the first sphere it is `Γ_N⁻¹ ∂̄(ex η)`;
* `p1bvF_inl_of_chi`: at height `≥ 43/50` it is `F₃(b_a) ½ (d + J₀ d j)(φ ∘ G)` in the chart at
  `e₂`;
* `p1bvF_inr`: on the second sphere it is `I_a^* (F₄(b_a) ½ (d + J₀ d j)(φ ∘ G))`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff stdCutoff isCutoff_stdCutoff glLength)

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

variable {a : ℂ} (ha : a ∈ t4kΛ) (η : Section E2 twoSpheres)
  (hU : ∀ z : S2, IsUnit (p1bu1M η z))

/-- `½ (d + J₀ d j)(φ ∘ G)`: the reading of `∂̄ G` in the chart at `e₂`. -/
def p1bvD (a : ℂ) (η : Section E2 twoSpheres) : Form E2 sphere3 := fun z =>
  (1 / 2 : ℝ) • (dForm (X := sphere3) ((φp : S2 → E2) ∘ p1bu1G a η) z +
    (p1ncJ0.comp (dForm (X := sphere3) ((φp : S2 → E2) ∘ p1bu1G a η) z)).comp (jStdMap z))

lemma p1bvD_apply (z : S2) (v : E2) : p1bvD a η z v =
    (1 / 2 : ℝ) • (dForm (X := sphere3) ((φp : S2 → E2) ∘ p1bu1G a η) z v +
      p1ncJ0 (dForm (X := sphere3) ((φp : S2 → E2) ∘ p1bu1G a η) z (jStdMap z v))) := rfl

/-- **The section of the node chart**, `B (∂̄ G)`. -/
def p1bvF : Form E2 twoSpheres :=
  (p1bu1TrN ha η hU).B (sphere3.dbar jStd (p1bu1G a η))

/-- `K⁻¹ ∂̄ G = ½ (d + J₀ d j)(φ ∘ G)` at height `> 1/2`. -/
lemma p1bv_Ki_dbar (hG : ∀ z : S2, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bu1G a η) z)
    {z : S2} (hz : 1 / 2 < p1nsHt z) :
    ((p1bu1TrN ha η hU).Ki z).comp (sphere3.dbar jStd (p1bu1G a η) z) = p1bvD a η z := by
  have ho : ∀ᶠ y : S2 in 𝓝 z, 1 / 2 < p1nsHt y :=
    contMDiff_p1nsHt.continuous.continuousAt.eventually (isOpen_Ioi.mem_nhds hz)
  have hev : p1bu1G a η =ᶠ[𝓝 z] (φp).symm ∘ ((φp : S2 → E2) ∘ p1bu1G a η) :=
    ho.mono fun y hy => ((φp).left_inv (p1bu1G_source η hy.le)).symm
  have hs := p1bu1G_source (a := a) η hz.le
  have hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ((φp : S2 → E2) ∘ p1bu1G a η) z :=
    (s2_mdifferentiableAt_chart _ _ hs).comp z (hG z)
  exact ContinuousLinearMap.ext fun v => nt_dbar_chart (X := sphere3) hev hd v

/-- `F = Γ_N⁻¹ ∂̄(ex η)` where `χ ≠ 1`. -/
lemma p1bvF_inl_of_ne {z : S2} (h : p1bu1Chi z ≠ 1) : p1bvF ha η hU (Sum.inl z) =
    (Ring.inverse (p1bu1M η z)).comp (sphere3.dbar jStd (p1bu1W η) z) := by
  have ho : ∀ᶠ y : S2 in 𝓝 z, p1nsHt y < 43 / 50 :=
    contMDiff_p1nsHt.continuous.continuousAt.eventually
      (isOpen_Iio.mem_nhds (p1bu1Chi_ht' h))
  have hev : p1bu1G a η =ᶠ[𝓝 z] p1bu1W η :=
    ho.mono fun y hy => p1bu1_gl_far isCutoff_stdCutoff ha _ hy.le
  rw [p1bvF, (p1bu1TrN ha η hU).B_inl_of_ne h, g3_dbar_congr hev]
  rfl

/-- `F = Γ⁻¹ F₃(b_a) ½ (d + J₀ d j)(φ ∘ G)` where `χ = 1`. -/
lemma p1bvF_inl_of_chi (hG : ∀ z : S2, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bu1G a η) z)
    {z : S2} (h : p1bu1Chi z = 1) : p1bvF ha η hU (Sum.inl z) =
    (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) z z).comp
      (Neck.F3 (zyB a z) • p1bvD a η z) := by
  have hz : 1 / 2 < p1nsHt z := by
    linarith [p1bu1Chi_ht (y := z) (by rw [h]; exact one_ne_zero)]
  rw [p1bvF, (p1bu1TrN ha η hU).B_inl_of_eq h, p1bv_Ki_dbar ha η hU hG hz]
  rfl

/-- `F₄(b_a) K⁻¹ ∂̄ G = F₄(b_a) ½ (d + J₀ d j)(φ ∘ G)` everywhere. -/
lemma p1bv_F4_D (hG : ∀ z : S2, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bu1G a η) z) :
    zwM (fun z => Neck.F4 (zyB a z))
        (p1bu1Mz (p1bu1TrN ha η hU).Ki (sphere3.dbar jStd (p1bu1G a η))) =
      zwM (fun z => Neck.F4 (zyB a z)) (p1bvD a η) := by
  funext z
  change Neck.F4 (zyB a z) • ((p1bu1TrN ha η hU).Ki z).comp (sphere3.dbar jStd (p1bu1G a η) z) =
    Neck.F4 (zyB a z) • p1bvD a η z
  by_cases h : p1bu1Chi z = 1
  · have hz : 1 / 2 < p1nsHt z := by
      linarith [p1bu1Chi_ht (y := z) (by rw [h]; exact one_ne_zero)]
    rw [p1bv_Ki_dbar ha η hU hG hz]
  · rw [(p1bu1TrN ha η hU).b_eq h, P1Bu1Tr.F4_one, zero_smul, zero_smul]

/-- **On the second sphere** `F = I_a^* (F₄(b_a) ½ (d + J₀ d j)(φ ∘ G))`. -/
lemma p1bvF_inr (hG : ∀ z : S2, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bu1G a η) z) (w : S2) :
    p1bvF ha η hU (Sum.inr w) =
      zwPull (t4kI a) (zwM (fun z => Neck.F4 (zyB a z)) (p1bvD a η)) w := by
  rw [p1bvF, (p1bu1TrN ha η hU).B_inr, p1bu1Cut_inr, p1bv_F4_D ha η hU hG]

/-- **`B (∂̄ G)` satisfies the equations of the section at the node chart.** -/
theorem p1bvF_sec (hG : ∀ z : S2, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bu1G a η) z) :
    P1Bu1Sec ha hU (p1bvF ha η hU) where
  far _ h := p1bvF_inl_of_ne ha η hU h
  near z h v := by
    have hz : 1 / 2 < p1nsHt z := by
      linarith [p1bu1Chi_ht (y := z) (by rw [h]; exact one_ne_zero)]
    set T := p1bu1TrN ha η hU
    have hne : T.χ z ≠ 0 := by
      change p1bu1Chi z ≠ 0
      rw [h]; exact one_ne_zero
    have hH := T.HB ha (sphere3.dbar jStd (p1bu1G a η))
    have hz' := congrFun hH z
    rw [T.H_of_eq h] at hz'
    have e : p1bu1Glu a (T.Q (p1bvF ha η hU)) z =
        (T.Ki z).comp (sphere3.dbar jStd (p1bu1G a η) z) := by
      rw [← hz', ← ContinuousLinearMap.comp_assoc, T.hK' z hne, ContinuousLinearMap.id_comp]
      rfl
    rw [e, p1bv_Ki_dbar ha η hU hG hz]
    rfl

end GWMemoir
