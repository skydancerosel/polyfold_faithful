import GWMemoir.P1CornerRegAdm

/-!
# The input on the main component for the corner charts, for small sections

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (Definition 3.9,
p. 70), for the corner charts of `M̄₀,₃(ℙ¹, 1)` on the chain `chain3`
(`GWMemoir.P1CornerRegAdm`).  The input `P1crFar L η` on the main component `A` holds for the
sections `η_x` of the points `x ∈ E_c` of small norm, with the radii `r₀ = 1/2`, `r₁ = 1`,
`r₂ = 2` (as for the one-node charts, `GWMemoir.P1NFamAdm`):

* on `‖ψ‖ ≤ 2` the reading `V = ψ ∘ u_A ∘ ψ⁻¹` is `C¹`-close to the identity
  (`GWMemoir.ntoc_exists_far` with `w = 0`); in particular `u_A` misses `-e₂` on
  `1/2 ≤ ‖ψ‖ ≤ 2`;
* on `‖ψ‖ > 2`, that is `‖φ‖ < 2`, the map `u_A` lies in the chart `φ` at `e₂`
  (`GWMemoir.ntoc_exists_close_phi`), so it misses `-e₂`.

## Main results

* **`p1co_exists_far`**: `∃ r > 0, ∀ x, ‖x‖ < r → P1crFar C.L η_x`, for every chart on the chain;
* **`p1co_exists_adm`**: for `C.L = p1NLoc`, `∃ r > 0, ∀ x, ‖x‖ < r → P1CornerAdm C η_x`;
* `p1co_adm_witness`: a chart with `C.L = p1NLoc` and such a radius.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

local notation "ψm" => extChartAt 𝓘(ℝ, E2) (-(pt 2 : S2))

lemma p1co_zero_mem_main : (0 : Fin (chain3.k + 1)) ∈ ntCentre3.main := by
  rw [ntCentre3_main]; exact Finset.mem_singleton_self _

/-- Off the closed disc `‖ψ‖ ≤ 2` the point `ψ⁻¹(x)` lies in `‖φ‖ < 2`. -/
lemma p1co_phi_lt {x : E2} (hx : 2 < ‖x‖) : ‖φp ((ψm).symm x)‖ < 2 := by
  have hy2 : (ψm).symm x ≠ pt 2 := p1ngA_symm_ne x
  have hym : (ψm).symm x ≠ -pt 2 := fun h => by
    have e := p1ngA_psi_symm x
    rw [h, p1ngA_chart_self] at e
    rw [← e, norm_zero] at hx
    linarith
  have hm := p1ngA_norm_mul hy2 hym
  rw [p1ngA_psi_symm] at hm
  by_contra hc
  push Not at hc
  nlinarith [norm_nonneg x]

/-- **The input on the main component for small sections**: there is `r > 0` such that for every
`x ∈ E_c` with `‖x‖ < r` the section `η_x` satisfies `P1crFar C.L`, with the radii `1/2, 1, 2`. -/
theorem p1co_exists_far (C : NTChart chain3 ntCentre3) :
    ∃ r > 0, ∀ x : (ntEuSc C) 0, ‖x‖ < r → P1crFar C.L (ntocEta C x) := by
  obtain ⟨θ, Lθ, hLθ, hCut⟩ := p1ngA_exists_cut (r₁ := 1) (r₂ := 2) one_pos one_lt_two
  set ε : ℝ := min (1 / 4) (p1ngRho 2 / (1 + Lθ)) with hεdef
  have hLpos : 0 < 1 + Lθ := by linarith
  have hε : 0 < ε := lt_min (by norm_num) (div_pos (p1ngRho_pos 2) hLpos)
  have hε4 : ε ≤ 1 / 4 := min_le_left _ _
  have hερ : ε * (1 + Lθ) ≤ p1ngRho 2 :=
    (le_div_iff₀ hLpos).1 (min_le_right (1 / 4) (p1ngRho 2 / (1 + Lθ)))
  obtain ⟨r₁, hr₁, hfar⟩ := ntoc_exists_far C C.L ntocStd_ntCentre3 p1co_zero_mem_main hε
  obtain ⟨r₂, hr₂, hphi⟩ := ntoc_exists_close_phi C C.L ntocStd_ntCentre3
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun x hx => ?_⟩
  obtain ⟨hc, -, hrep, -⟩ := ntocEta_spec C x
  have hf := hfar _ x.1 hc hrep (hx.trans_le (min_le_left _ _))
  have hp := hphi _ x.1 hc hrep (hx.trans_le (min_le_right _ _))
  refine ⟨θ, 1 / 2, 1, 2, Lθ, ε, hCut, ⟨fun y hy => (hf y hy).1, fun y hy => (hf y hy).2.1.le,
    fun y hy => (hf y hy).2.2.2.le, fun y hy hW => ?_⟩, hε.le, hLθ, by linarith,
    by norm_num, by norm_num, by norm_num, hερ⟩
  by_cases hy2 : ‖y‖ ≤ 2
  · have h1 := (hf y hy2).2.1
    have e : p1ngV (fun z : S2 => ntExp ntCentre3 C.L (ntocEta C x) (NTSph.comp chain3.k 0 z))
        y = 0 := by
      change ψm (ntExp ntCentre3 C.L (ntocEta C x) (NTSph.comp chain3.k 0 ((ψm).symm y))) = 0
      change p1cgCmp (ntExp ntCentre3 C.L (ntocEta C x)) 0 ((ψm).symm y) = -pt 2 at hW
      rw [p1cgCmp] at hW
      rw [hW]; exact p1ngA_chart_self _
    rw [e, zero_sub, norm_neg] at h1
    linarith
  · have hmem : NTSph.comp chain3.k 0 ((ψm).symm y) ∈ ntocCl ntCentre3 :=
      (mem_ntocCl_main p1co_zero_mem_main).2
        ⟨fun h => by
          have e := p1ngA_psi_symm y
          rw [h, p1ngA_chart_self] at e
          rw [← e, norm_zero] at hy2
          exact hy2 (by norm_num),
        (p1co_phi_lt (not_le.1 hy2)).le⟩
    have := (hp _ hmem).1
    rw [p1ng_source] at this
    exact this hW

/-- **The points of `E_c` of small norm are admissible**, for a chart with `C.L = p1NLoc`. -/
theorem p1co_exists_adm (C : NTChart chain3 ntCentre3) (hL : C.L = p1NLoc) :
    ∃ r > 0, ∀ x : (ntEuSc C) 0, ‖x‖ < r → P1CornerAdm C (ntocEta C x) := by
  obtain ⟨r₁, hr₁, h1⟩ := p1cr_exists_small C hL
  obtain ⟨r₂, hr₂, h2⟩ := p1co_exists_far C
  exact ⟨min r₁ r₂, lt_min hr₁ hr₂, fun x hx =>
    ⟨h1 x (hx.trans_le (min_le_left _ _)), h2 x (hx.trans_le (min_le_right _ _))⟩⟩

/-- **Witness**: a chart on the chain with `C.L = p1NLoc`, the weights `nodeWeights`, and a
radius `r > 0` of admissible points. -/
theorem p1co_adm_witness :
    ∃ C : NTChart chain3 ntCentre3, C.L = p1NLoc ∧ C.δ = nodeWeights ∧
      ∃ r > 0, ∀ x : (ntEuSc C) 0, ‖x‖ < r → P1CornerAdm C (ntocEta C x) := by
  obtain ⟨C, -, hL, -, hδ, -⟩ := nt_exists_chart_chain3
  exact ⟨C, hL, hδ, p1co_exists_adm C hL⟩

end GWMemoir
