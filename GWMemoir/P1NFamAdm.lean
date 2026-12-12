import GWMemoir.P1NFamNeck
import GWMemoir.P1NDens

/-!
# The sections of small norm of a ghost-bubble chart of `Z_{0,3}(ℙ¹)` are admissible

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (Definition 3.9,
p. 70), for the ghost-bubble chart of `Z_{0,3}(ℙ¹)` over `a ≠ 0` (`GWMemoir.P1NGluObj`).  The
object over `a ≠ 0` is defined for the sections `η` along `u₀` which satisfy `P1NGluAdm`.  This
file shows that this holds for the sections `η_x` of the points `x ∈ E_{u₀}` of small norm, for
the local addition `p1NLoc`, `ρ = 1`, and an atlas whose necks start at `s₀ ≥ 1`.

## The three clauses

* the neck clause: `ζ = Θ · (φ ∘ exp_{u₀}(η) - φ ∘ u₀)` of `GWMemoir.P1NFamNeck`, with the
  `C⁰`-closeness of `exp_{u₀}(η)` to `u₀` in the chart `φ` at `e₂` on `{‖φ‖ ≤ 2}` and on the
  ghost sphere (`p1nf_exists_close`);
* the main clause: continuity and the class `H³_loc` of `exp_{u₀}(η)` away from the nodal
  points (`p1nz_continuous`, `p1nz_sobInvHloc_chart`);
* the far clause, with `r₀ = 1/2`, `r₁ = 1`, `r₂ = 2`: in the chart `ψ` at `-e₂` the closed disc
  `‖ψ‖ ≤ 2` is the closed hemisphere opposite to the node; it does not meet the necks
  `s ≥ s₀ + 1`, so it is covered by the disc cores, and `p1nz_exists_close` gives the
  `C¹`-closeness there (`p1nf_exists_far`).  On `‖ψ‖ ≥ 2`, that is `‖φ‖ ≤ 2`, the map
  `exp_{u₀}(η)` lies in the chart `φ`, so it does not take the value `-e₂`.

## Main statements

* `p1nf_exists_close_disc`: `C¹`-closeness on the part of the disc cores in a closed set;
* **`p1nf_exists_adm`**: there is `r > 0` such that every continuous section `η` along `u₀`
  represented by a block tuple `v` with `‖v‖ < r` satisfies `P1NGluAdm p1NLoc 1 δ₀ η`;
* **`p1nf_exists_fam`**: `∃ r > 0, P1NGluFam hA δ h0 hmono hD p1NLoc 1 (δ 0) r`;
* **`p1nf_exists_fam_atlas`**: an atlas with all the standing hypotheses of the chart, the
  weights `nodeWeights`, and a radius `r > 0` with `P1NGluFam`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-- The chart of `S²` at `e₂`. -/
local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-- The chart of `S²` at `-e₂`. -/
local notation "ψm" => extChartAt 𝓘(ℝ, E2) (-(pt 2 : S2))

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-! ## 1. Closeness on the disc cores -/

/-- **`C¹`-closeness of `exp_{u₀}(η)` to `u₀` on the part of the disc cores in a closed set
`C`**, read in a chart `φ_i` of the surface (depending on the disc) and a chart `φ_{q'}` of
`S²`: the statement of `p1nz_exists_close` for all discs. -/
theorem p1nf_exists_close_disc (i : Fin A.nd → twoSpheres.S) (q' : S2) {C : Set twoSpheres.S}
    (hC : IsClosed C)
    (hCi : ∀ k, ∀ p : ℝ × ℝ, twoSpheres.discPt (A.center k) (A.ε k) p ∈ C →
      twoSpheres.discPt (A.center k) (A.ε k) p ∈ (extChartAt 𝓘(ℝ, E2) (i k)).source)
    (hCq : ∀ z ∈ C, p1NFold z ∈ (extChartAt 𝓘(ℝ, E2) q').source) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ (η : Section E2 twoSpheres) (v : (blocks A δ h0 hmono) 0),
      IsContSection p1NFold η →
      IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v → ‖v‖ < r →
      ∀ k, ∀ p : ℝ × ℝ, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 →
        twoSpheres.discPt (A.center k) (A.ε k) p ∈ C →
        p1NPre p1NLoc η (twoSpheres.discPt (A.center k) (A.ε k) p) ∈
          (extChartAt 𝓘(ℝ, E2) q').source ∧
        ‖extChartAt 𝓘(ℝ, E2) q' (p1NPre p1NLoc η (twoSpheres.discPt (A.center k) (A.ε k) p)) -
          extChartAt 𝓘(ℝ, E2) q' (p1NFold (twoSpheres.discPt (A.center k) (A.ε k) p))‖ < ε ∧
        DifferentiableAt ℝ
          ((fun y => extChartAt 𝓘(ℝ, E2) q' (p1NPre p1NLoc η y)) ∘ twoSpheres.areaPt (i k))
          (extChartAt 𝓘(ℝ, E2) (i k) (twoSpheres.discPt (A.center k) (A.ε k) p)) ∧
        ‖fderiv ℝ
            ((fun y => extChartAt 𝓘(ℝ, E2) q' (p1NPre p1NLoc η y)) ∘ twoSpheres.areaPt (i k))
            (extChartAt 𝓘(ℝ, E2) (i k) (twoSpheres.discPt (A.center k) (A.ε k) p)) -
          fderiv ℝ ((fun y => extChartAt 𝓘(ℝ, E2) q' (p1NFold y)) ∘ twoSpheres.areaPt (i k))
            (extChartAt 𝓘(ℝ, E2) (i k) (twoSpheres.discPt (A.center k) (A.ε k) p))‖ < ε := by
  have hd : ∀ k : Fin A.nd, ∃ r > 0, ∀ (η : Section E2 twoSpheres)
      (v : (blocks A δ h0 hmono) 0), IsContSection p1NFold η →
      IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v → ‖v‖ < r →
      ∀ p : ℝ × ℝ, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16 →
        twoSpheres.discPt (A.center k) (A.ε k) p ∈ C →
        p1NPre p1NLoc η (twoSpheres.discPt (A.center k) (A.ε k) p) ∈
          (extChartAt 𝓘(ℝ, E2) q').source ∧
        ‖extChartAt 𝓘(ℝ, E2) q' (p1NPre p1NLoc η (twoSpheres.discPt (A.center k) (A.ε k) p)) -
          extChartAt 𝓘(ℝ, E2) q' (p1NFold (twoSpheres.discPt (A.center k) (A.ε k) p))‖ < ε ∧
        DifferentiableAt ℝ
          ((fun y => extChartAt 𝓘(ℝ, E2) q' (p1NPre p1NLoc η y)) ∘ twoSpheres.areaPt (i k))
          (extChartAt 𝓘(ℝ, E2) (i k) (twoSpheres.discPt (A.center k) (A.ε k) p)) ∧
        ‖fderiv ℝ
            ((fun y => extChartAt 𝓘(ℝ, E2) q' (p1NPre p1NLoc η y)) ∘ twoSpheres.areaPt (i k))
            (extChartAt 𝓘(ℝ, E2) (i k) (twoSpheres.discPt (A.center k) (A.ε k) p)) -
          fderiv ℝ ((fun y => extChartAt 𝓘(ℝ, E2) q' (p1NFold y)) ∘ twoSpheres.areaPt (i k))
            (extChartAt 𝓘(ℝ, E2) (i k) (twoSpheres.discPt (A.center k) (A.ε k) p))‖ < ε := by
    intro k
    set Kp : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 16} ∩
      (twoSpheres.discPt (A.center k) (A.ε k)) ⁻¹' C with hKp
    have hKc : IsCompact Kp := p1nz_isCompact_core.inter_right
      (hC.preimage (continuous_discPt twoSpheres_target _ _))
    obtain ⟨r, hr, h⟩ := p1nz_exists_close p1NLoc (A := p1NAtlas A hA) twoSpheres_target
      contMDiff_p1NFold (p1NAtlas_discsInCharts hA) δ h0 hmono (M := fun q : S2 => q)
      contMDiff_id k (i k) q' hKc (fun p hp => hp.1) (fun p hp => hCi k p hp.2)
      (fun p hp => hCq _ hp.2) hε
    exact ⟨r, hr, fun η v hc hrep hv p hp hpC => h η v hc hrep hv p ⟨hp, hpC⟩⟩
  choose rd hrd hd' using hd
  obtain ⟨h1, h1'⟩ := p1nz_inv_sum rd hrd
  exact ⟨_, h1, fun η v hc hrep hv k p hp hpC =>
    hd' k η v hc hrep (lt_of_lt_of_le hv (h1' k)) p hp hpC⟩

/-! ## 2. Closeness in the chart at `e₂` -/

include hA in
/-- **`C⁰`-closeness in the chart `φ` at `e₂`**: there is `r > 0` such that for every continuous
section `η` represented by `v` with `‖v‖ < r`, on `p1nfC` (`{‖φ‖ ≤ 2}` of the main sphere and
the ghost sphere) `exp_{u₀}(η)` lies in the chart `φ` and `‖φ ∘ exp_{u₀}(η) - φ ∘ u₀‖ < 1`. -/
theorem p1nf_exists_close : ∃ r > 0, ∀ (η : Section E2 twoSpheres)
    (v : (blocks A δ h0 hmono) 0), IsContSection p1NFold η →
    IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v → ‖v‖ < r →
    ∀ z ∈ p1nfC, p1NPre p1NLoc η z ∈ (φp).source ∧
      ‖φp (p1NPre p1NLoc η z) - φp (p1NFold z)‖ < 1 := by
  obtain ⟨r₁, hr₁, h1⟩ := p1nf_exists_close_disc hA δ h0 hmono (fun k => A.center k) (pt 2)
    isClosed_p1nfC (fun k p _ => discPt_mem_source twoSpheres_target _ _ p)
    (fun z hz => p1nfC_fold hz) one_pos
  have hn : ∀ j : Fin A.nn, ∃ r > 0, ∀ (η : Section E2 twoSpheres)
      (v : (blocks A δ h0 hmono) 0), IsContSection p1NFold η →
      IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v → ‖v‖ < r →
      ∀ y : twoSpheres.S,
        (y = A.node j ∨ ∃ p : ℝ × ℝ, A.s0 j + 1 ≤ p.1 ∧ y = twoSpheres.polar (A.hol j) p) →
        p1NPre p1NLoc η y ∈ (φp).source ∧ ‖φp (p1NPre p1NLoc η y) - φp (p1NFold y)‖ < 1 :=
    fun j => p1nz_exists_close_neck p1NLoc (A := p1NAtlas A hA) contMDiff_p1NFold δ h0 hmono
      (M := fun q : S2 => q) contMDiff_id j (pt 2)
      ((p1NFold_node (A := A) j).symm ▸ mem_extChartAt_source _)
      (fun p _ => p1NFold_polar hA j p)
  choose rn hrn hn' using hn
  obtain ⟨h2, h2'⟩ := p1nz_inv_sum rn hrn
  refine ⟨min r₁ (1 + ∑ j, (rn j)⁻¹)⁻¹, lt_min hr₁ h2, fun η v hc hrep hv z hz => ?_⟩
  rcases A.cover z with ⟨k, p, hp, rfl⟩ | ⟨j, hj⟩
  · obtain ⟨a, b, -⟩ := h1 η v hc hrep (hv.trans_le (min_le_left _ _)) k p hp hz
    exact ⟨a, b⟩
  · exact hn' j η v hc hrep (lt_of_lt_of_le hv ((min_le_right _ _).trans (h2' j))) z hj

/-! ## 3. Closeness in the chart at `-e₂` -/

lemma p1nf_inl_mem_source {y : S2} (hy : y ≠ pt 2) :
    (Sum.inl y : twoSpheres.S) ∈
      (extChartAt 𝓘(ℝ, E2) (Sum.inl (-(pt 2 : S2)) : twoSpheres.S)).source := by
  have h1 : (ψm).symm (ψm y) = y := p1ngA_symm_psi hy
  have h2 := (extChartAt 𝓘(ℝ, E2) (Sum.inl (-(pt 2 : S2)) : twoSpheres.S)).map_target
    (x := ψm y) ((twoSpheres_target (Sum.inl (-(pt 2 : S2)))).symm ▸ mem_univ _)
  rw [sobInv_extChart_inl_symm, h1] at h2
  exact h2

/-- On the necks `s > 0` of the main sphere, `‖ψ‖ > 2`. -/
lemma p1nf_neck_far {p : ℝ × ℝ} (hp : 0 < p.1) {x : E2}
    (h : (ψm).symm x = nodeU_chart.symm (expPolar p)) : 2 < ‖x‖ := by
  have hy : nodeU_chart.symm (expPolar p) ≠ -pt 2 := nodeSa_chi_symm_ne _
  have hy2 : nodeU_chart.symm (expPolar p) ≠ pt 2 := by rw [← h]; exact p1ngA_symm_ne x
  have hm := p1ngA_norm_mul hy2 hy
  rw [← h, p1ngA_psi_symm, h, p1ng_norm_phi hy, nodeSa_chi_chi_symm, norm_expPolar] at hm
  have hlt : Real.exp (-2 * Real.pi * p.1) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
  have hpos := Real.exp_pos (-2 * Real.pi * p.1)
  by_contra hc
  nlinarith [norm_nonneg x]

include hA in
/-- **`C¹`-closeness in the chart `ψ` at `-e₂`** on the closed disc `‖ψ‖ ≤ 2`, for an atlas
whose necks start at `s₀ ≥ 0`: for `ε > 0` there is `r > 0` such that for every continuous
section `η` represented by `v` with `‖v‖ < r` and every `‖x‖ ≤ 2`, with
`W = exp_{u₀}(η)` on the main sphere and `V = ψ ∘ W ∘ ψ⁻¹`: `W(ψ⁻¹(x)) ≠ e₂`,
`‖V(x) - x‖ < ε`, `V` is differentiable at `x`, and `‖DV(x) - 1‖ < ε`. -/
theorem p1nf_exists_far (hs0 : ∀ j, 0 ≤ A.s0 j) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ (η : Section E2 twoSpheres) (v : (blocks A δ h0 hmono) 0),
      IsContSection p1NFold η →
      IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v → ‖v‖ < r →
      ∀ x : E2, ‖x‖ ≤ 2 →
        p1NPre p1NLoc η (Sum.inl ((ψm).symm x)) ≠ pt 2 ∧
        ‖p1ngV (fun y : S2 => p1NPre p1NLoc η (Sum.inl y)) x - x‖ < ε ∧
        DifferentiableAt ℝ (p1ngV (fun y : S2 => p1NPre p1NLoc η (Sum.inl y))) x ∧
        ‖fderiv ℝ (p1ngV (fun y : S2 => p1NPre p1NLoc η (Sum.inl y))) x -
          ContinuousLinearMap.id ℝ E2‖ < ε := by
  set C : Set twoSpheres.S := Sum.inl '' {y : S2 | y ≠ pt 2 ∧ ‖ψm y‖ ≤ 2} with hCdef
  have hCc : IsClosed C :=
    (Topology.IsClosedEmbedding.inl).isClosedMap _ (p1ngA_isCompact_disc 2).isClosed
  obtain ⟨r, hr, h⟩ := p1nf_exists_close_disc hA δ h0 hmono
    (fun _ => (Sum.inl (-(pt 2 : S2)) : twoSpheres.S)) (-(pt 2 : S2)) hCc
    (fun k p hp => by
      obtain ⟨y, hy, e⟩ := hp
      rw [← e]; exact p1nf_inl_mem_source hy.1)
    (fun z hz => by
      obtain ⟨y, hy, rfl⟩ := hz
      rw [p1NFold_inl, p1ngA_psi_source]; exact hy.1) hε
  refine ⟨r, hr, fun η v hc hrep hv x hx => ?_⟩
  set y : S2 := (ψm).symm x with hy
  have hy2 : y ≠ pt 2 := p1ngA_symm_ne x
  have hxy : ψm y = x := p1ngA_psi_symm x
  have hzC : (Sum.inl y : twoSpheres.S) ∈ C := ⟨y, ⟨hy2, by rw [hxy]; exact hx⟩, rfl⟩
  have eV : ((fun z => ψm (p1NPre p1NLoc η z)) ∘
      twoSpheres.areaPt (Sum.inl (-(pt 2 : S2)) : twoSpheres.S)) =
      p1ngV (fun y : S2 => p1NPre p1NLoc η (Sum.inl y)) := funext fun x' => by
    change ψm (p1NPre p1NLoc η
      ((extChartAt 𝓘(ℝ, E2) (Sum.inl (-(pt 2 : S2)) : twoSpheres.S)).symm x')) = _
    rw [sobInv_extChart_inl_symm]
    rfl
  have eI : ((fun z => ψm (p1NFold z)) ∘
      twoSpheres.areaPt (Sum.inl (-(pt 2 : S2)) : twoSpheres.S)) = fun x' : E2 => x' :=
    funext fun x' => by
      change ψm (p1NFold
        ((extChartAt 𝓘(ℝ, E2) (Sum.inl (-(pt 2 : S2)) : twoSpheres.S)).symm x')) = _
      rw [sobInv_extChart_inl_symm, p1NFold_inl, p1ngA_psi_symm]
  have eX : extChartAt 𝓘(ℝ, E2) (Sum.inl (-(pt 2 : S2)) : twoSpheres.S) (Sum.inl y) = x := by
    rw [extChartAt_inl_apply]; exact hxy
  rcases A.cover (Sum.inl y) with ⟨k, p, hp, e⟩ | ⟨j, hj | ⟨p, hp, e⟩⟩
  · obtain ⟨a, b, c, d⟩ := h η v hc hrep hv k p hp (by rw [← e]; exact hzC)
    rw [← e] at a b c d
    rw [eV] at c d
    erw [eX] at c d
    rw [eI] at d
    rw [fderiv_fun_id] at d
    rw [p1NFold_inl, hxy] at b
    refine ⟨?_, b, c, d⟩
    rw [p1ngA_psi_source] at a
    exact a
  · exfalso
    rcases A.node_cases j with hn | hn
    · rw [hn] at hj; exact hy2 (Sum.inl_injective hj)
    · rw [hn] at hj; exact Sum.inl_ne_inr hj
  · exfalso
    rcases A.node_cases j with hn | hn
    · have hh : A.hol j = holChartInl := by rw [hA j, hn]; rfl
      have e3 : twoSpheres.polar (A.hol j) p =
          (Sum.inl (nodeU_chart.symm (expPolar p)) : S22) := by
        rw [hh]; exact nodeSec_holChartInl_symm (expPolar p)
      rw [e3] at e
      have := p1nf_neck_far (p := p) (by linarith [hs0 j]) (Sum.inl_injective e)
      linarith
    · have hh : A.hol j = holChartInr := by rw [hA j, hn]; rfl
      have e3 : twoSpheres.polar (A.hol j) p =
          (Sum.inr (nodeU_chart.symm (expPolar p)) : S22) := by
        rw [hh]; exact nodeSec_holChartInr_symm (expPolar p)
      rw [e3] at e
      exact Sum.inl_ne_inr e

/-! ## 4. The admissible sections -/

include hA in
/-- **Sections of small norm are admissible**: for an atlas whose necks start at `s₀ ≥ 1` and
`δ₀ < 2π`, there is `r > 0` such that every continuous section `η` along `u₀` represented by a
block tuple `v` with `‖v‖ < r` satisfies `P1NGluAdm p1NLoc 1 δ₀ η`, with the reading
`ζ = p1nfZeta η` at the node and the radii `r₀ = 1/2`, `r₁ = 1`, `r₂ = 2`. -/
theorem p1nf_exists_adm (hs0 : ∀ j, 1 ≤ A.s0 j) :
    ∃ r > 0, ∀ (η : Section E2 twoSpheres) (v : (blocks A δ h0 hmono) 0),
      IsContSection p1NFold η →
      IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v → ‖v‖ < r →
      P1NGluAdm p1NLoc 1 (δ 0) η := by
  obtain ⟨θ, Lθ, hLθ, hCut⟩ := p1ngA_exists_cut (r₁ := 1) (r₂ := 2) one_pos one_lt_two
  set ε : ℝ := min (1 / 4) (p1ngRho 2 / (1 + Lθ)) with hεdef
  have hLpos : 0 < 1 + Lθ := by linarith
  have hε : 0 < ε := lt_min (by norm_num) (div_pos (p1ngRho_pos 2) hLpos)
  have hε4 : ε ≤ 1 / 4 := min_le_left _ _
  have hερ : ε * (1 + Lθ) ≤ p1ngRho 2 := by
    have := min_le_right (1 / 4) (p1ngRho 2 / (1 + Lθ))
    exact (le_div_iff₀ hLpos).1 this
  obtain ⟨r₁, hr₁, hsm⟩ := p1nz_exists_small p1NLoc (A := p1NAtlas A hA) twoSpheres_target
    contMDiff_p1NFold (p1NAtlas_discsInCharts hA) δ h0 hmono
  obtain ⟨r₂, hr₂, hcl⟩ := p1nf_exists_close hA δ h0 hmono
  obtain ⟨r₃, hr₃, hfar⟩ := p1nf_exists_far hA δ h0 hmono
    (fun j => zero_le_one.trans (hs0 j)) hε
  refine ⟨min r₁ (min r₂ r₃), lt_min hr₁ (lt_min hr₂ hr₃), fun η v hc hrep hv => ?_⟩
  have hs := hsm η v hc hrep (hv.trans_le (min_le_left _ _))
  have hclo := hcl η v hc hrep (hv.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hf := hfar η v hc hrep (hv.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hcont : Continuous (p1NPre p1NLoc η) :=
    p1nz_continuous hA p1NLoc (M := fun q : S2 => q) contMDiff_id hc hs
  have hloc : ∀ (x : twoSpheres.S), x ∉ twoSpheres.nodalPts → ∀ q' : S2,
      p1NPre p1NLoc η x ∈ (extChartAt 𝓘(ℝ, E2) q').source →
      SobInvHloc 3 (fun y => extChartAt 𝓘(ℝ, E2) q' (p1NPre p1NLoc η y)) x :=
    fun x hx q' hq' =>
      p1nz_sobInvHloc_chart hA p1NLoc (M := fun q : S2 => q) contMDiff_id hc hrep hs hx q' hq'
  have hyp : P1NFNeckHyp η := ⟨hcont, hclo, fun x hx hq => hloc x hx (pt 2) hq⟩
  refine ⟨⟨p1nfZeta η, p1nf_gluNeck hA hs0 hrep hyp⟩, ⟨fun y _ => ?_, fun y hy => ?_⟩,
    θ, 1 / 2, 1, 2, Lθ, ε, hCut, ⟨fun x hx => (hf x hx).1, fun x hx => (hf x hx).2.1.le,
      fun x hx => (hf x hx).2.2.2.le, fun x hx hW => ?_⟩, hε.le, hLθ, by linarith,
      by norm_num, by norm_num, by norm_num, hερ⟩
  · exact (hcont.comp continuous_inl).continuousAt
  · have hnod : (Sum.inl y : twoSpheres.S) ∉ twoSpheres.nodalPts := fun ⟨q, hq, hyq⟩ =>
      sobInv_inl_not_nodal hy q hq hyq
    exact (sobInvHloc_inl_iff _ y).1
      (hloc (Sum.inl y) hnod (p1NPre p1NLoc η (Sum.inl y)) (mem_extChartAt_source _))
  · by_cases hx2 : ‖x‖ ≤ 2
    · have h1 := (hf x hx2).2.1
      have e : p1ngV (fun y : S2 => p1NPre p1NLoc η (Sum.inl y)) x = 0 := by
        change ψm (p1NPre p1NLoc η (Sum.inl ((ψm).symm x))) = 0
        rw [hW]; exact p1ngA_chart_self _
      rw [e, zero_sub, norm_neg] at h1
      linarith
    · have hy2 : (ψm).symm x ≠ pt 2 := p1ngA_symm_ne x
      have hym : (ψm).symm x ≠ -pt 2 := fun h => by
        have := p1ngA_psi_symm x
        rw [h, p1ngA_chart_self, eq_comm] at this
        rw [this, norm_zero] at hx
        linarith
      have hm := p1ngA_norm_mul hy2 hym
      rw [p1ngA_psi_symm] at hm
      have hφ : ‖φp ((ψm).symm x)‖ ≤ 2 := by
        by_contra hc'
        nlinarith [norm_nonneg x]
      have := (hclo _ (inl_mem_p1nfC.2 ⟨hym, hφ⟩)).1
      rw [p1ng_source] at this
      exact this hW

/-! ## 5. The hypothesis `P1NGluFam` -/

include hA in
/-- **`P1NGluFam` holds for a small radius**: for an atlas whose necks start at `s₀ ≥ 1` there is
`r > 0` such that for every `x ∈ E_{u₀}` with `‖x‖ < r` the section `η_x` is admissible, for the
local addition `p1NLoc`, `ρ = 1` and the weight `δ₀`. -/
theorem p1nf_exists_fam (hD : P1NDense hA δ h0 hmono) (hs0 : ∀ j, 1 ≤ A.s0 j) :
    ∃ r > 0, P1NGluFam hA δ h0 hmono hD p1NLoc 1 (δ 0) r := by
  obtain ⟨r, hr, h⟩ := p1nf_exists_adm hA δ h0 hmono hs0
  refine ⟨r, hr, fun x hx => ?_⟩
  obtain ⟨hc, -, hrep, -⟩ := p1NEta_spec hA δ h0 hmono hD x
  exact h _ x.1 hc hrep hx

/-- **Witness**: an atlas of the constant map `e₂` with the standard neck charts starting at
`s₀ = 1`, gluing charts and the stabilization point in a disc, for which, with the weights
`nodeWeights` and the density `p1n_dense`, `P1NGluFam` holds for some radius `r > 0`. -/
theorem p1nf_exists_fam_atlas :
    ∃ (A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))) (hA : IsStdNeck A)
      (hG : GlueCharts A), P1NSigDisc A ∧ (∀ j, A.s0 j = 1) ∧
      ∃ r > 0, P1NGluFam hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
        (p1n_dense hA _ _ _ hG nodeWeights_spec.2.2 nodeWeights_spec.1) p1NLoc 1
        (nodeWeights 0) r := by
  obtain ⟨A, hA, h1, hG, -, -, hσ⟩ := p1n_exists_atlas
  exact ⟨A, hA, hG, hσ, h1, p1nf_exists_fam hA _ _ _ _ fun j => (h1 j).ge⟩

end GWMemoir
