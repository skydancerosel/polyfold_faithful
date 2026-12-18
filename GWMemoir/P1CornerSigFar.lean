import GWMemoir.P1CornerAutF
import GWMemoir.P1NSigGen

/-!
# Detection of `σ₁, σ₂` on the chain of the corner charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.1 (p. 63: the
stabilization points) and Proposition 3.12 (p. 69), for the corner charts of `M̄₀,₃(ℙ¹, 1)` on
the chain `chain3` at the centre `ntCentre3` (`GWMemoir.P1CornerObjMap`).

For a section `η` along `c.fold` of small norm vanishing at `σ₁ = e₀ ∈ A`, `σ₂ = e₁ ∈ A`, the
map `u = exp_{c.fold}(η)` takes the values `e₀, e₁` on the main sphere `A` only at `e₀, e₁`
(the argument of `GWMemoir.P1NSigGen` on the tree: `C¹`-closeness to the identity in the chart
`ψ` at `-e₂` on `‖ψ‖ ≤ 4`, a contraction there, and `C⁰`-closeness in the chart `φ` at `e₂` on
`‖φ‖ ≤ 2`), and the ghosts `B`, `C` are mapped into `‖φ‖ < 1`, away from `e₀, e₁`.

## Main results

* **`p1csg_exists_far4`**: `C¹`-closeness in the chart `ψ` on the disc `‖ψ‖ ≤ 4` of a main
  component of a tree;
* **`p1csg_exists_main`**: one radius such that for every admissible `z₀` (`P1NSGPt`) where `η`
  vanishes, `u_A` takes the value `z₀` only at `z₀`;
* `P1csgIn u`: the input for the glued maps (detection of `e₀, e₁` on `A`, the ghosts in
  `‖φ‖ < 1`, `‖φ ∘ u_A - φ‖ < 1` on `‖φ‖ ≤ 2`);
* `P1csgStab C`: the stabilization points of the chart contain `e₀, e₁ ∈ A`;
  **`p1csg_exists_in`**: `P1csgIn (exp_{c.fold}(η_x))` for the points `x ∈ E_c` of small norm;
  `p1csg_stab_witness`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

local notation "ψm" => extChartAt 𝓘(ℝ, E2) (-(pt 2 : S2))

/-! ## 1. Closeness in the chart at `-e₂` on the disc `‖ψ‖ ≤ 4` of a main component -/

section Far

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c) (L : LocalAddition E2 S2)
  (hstd : NTOCStd c)

include hstd in
/-- **`C¹`-closeness in the chart `ψ` at `-e₂`** on the closed disc `‖ψ‖ ≤ 4` of a main
component `w`: as `ntoc_exists_far`, with the radius `4` (the necks `s ≥ s₀ + 1 ≥ 2` lie in
`‖ψ‖ > 4`). -/
theorem p1csg_exists_far4 {w : Fin (T.k + 1)} (hw : w ∈ c.main) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ (η : Section E2 T.X) (v : (blocks C.A C.δ C.h0 C.hmono) 0),
      IsContSection c.fold η →
      IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v → ‖v‖ < r →
      ∀ x : E2, ‖x‖ ≤ 4 →
        ntExp c L η (NTSph.comp T.k w ((ψm).symm x)) ≠ pt 2 ∧
        ‖p1ngV (fun y : S2 => ntExp c L η (NTSph.comp T.k w y)) x - x‖ < ε ∧
        DifferentiableAt ℝ (p1ngV (fun y : S2 => ntExp c L η (NTSph.comp T.k w y))) x ∧
        ‖fderiv ℝ (p1ngV (fun y : S2 => ntExp c L η (NTSph.comp T.k w y))) x -
          ContinuousLinearMap.id ℝ E2‖ < ε := by
  set ι : S2 → T.X.S := NTSph.comp T.k w with hι
  have hfi : ∀ y : S2, c.fold (ι y) = y := fun y => by
    rw [hι, c.fold_comp_apply, hstd w hw, id]
  set Cl : Set T.X.S := ι '' {y : S2 | y ≠ pt 2 ∧ ‖ψm y‖ ≤ 4} with hCldef
  have hClc : IsClosed Cl :=
    (NTSph.continuous_comp T.k w).isClosedMap _ (p1ngA_isCompact_disc 4).isClosed
  set i₀ : T.X.S := ι (-(pt 2 : S2)) with hi₀
  obtain ⟨r, hr, h⟩ := ntoc_exists_close_disc C L (M := fun q : S2 => q) contMDiff_id
    (fun _ => i₀) (-(pt 2 : S2)) hClc
    (fun k p hp => by
      obtain ⟨y, hy, e⟩ := hp
      rw [← e]
      exact ntoc_comp_mem_source w (by rw [p1ngA_psi_source]; exact hy.1))
    (fun z hz => by
      obtain ⟨y, hy, rfl⟩ := hz
      rw [hfi, p1ngA_psi_source]; exact hy.1) hε
  refine ⟨r, hr, fun η v hc hrep hv x hx => ?_⟩
  set y : S2 := (ψm).symm x with hy
  have hy2 : y ≠ pt 2 := p1ngA_symm_ne x
  have hxy : ψm y = x := p1ngA_psi_symm x
  have hzC : ι y ∈ Cl := ⟨y, ⟨hy2, by rw [hxy]; exact hx⟩, rfl⟩
  have eV : ((fun z => ψm (ntExp c L η z)) ∘ T.X.areaPt i₀) =
      p1ngV (fun y : S2 => ntExp c L η (ι y)) := by
    rw [hi₀, ntoc_areaPt_comp]; rfl
  have eI : ((fun z => ψm (c.fold z)) ∘ T.X.areaPt i₀) = fun x' : E2 => x' := by
    rw [hi₀, ntoc_areaPt_comp]
    funext x'
    change ψm (c.fold (ι ((ψm).symm x'))) = x'
    rw [hfi, p1ngA_psi_symm]
  have eX : extChartAt 𝓘(ℝ, E2) i₀ (ι y) = x := by
    rw [hi₀, ntExtChart_apply]; exact hxy
  rcases C.ntAtlas.cover (ι y) with ⟨k, p, hp, e⟩ | ⟨j, hj | ⟨p, hp, e⟩⟩
  · replace e : T.X.discPt (C.A.center k) (C.A.ε k) p = ι y := e.symm
    obtain ⟨a, b, c', d⟩ := h η v hc hrep hv k p hp (by rw [e]; exact hzC)
    rw [e] at a b c' d
    rw [eV] at c' d
    erw [eX] at c' d
    rw [eI] at d
    rw [fderiv_fun_id] at d
    rw [hfi, hxy] at b
    refine ⟨?_, b, c', d⟩
    rw [p1ngA_psi_source] at a
    exact a
  · exfalso
    obtain ⟨vb, hvb, -⟩ := ntoc_hol_symm C.hA j
    have hn := C.node_nodal j
    rw [hvb] at hn
    have hx' : T.endPt vb = ι y := hvb.symm.trans hj.symm
    obtain ⟨h1, h2⟩ := NTSph.comp_inj.1 hx'
    have hb := ntoc_main_sgn hstd (vb := vb) (h1 ▸ hw) hn
    rw [hb] at h2
    exact hy2 h2.symm
  · exfalso
    obtain ⟨vb, hvb, -⟩ := ntoc_hol_symm C.hA j
    have hn := C.node_nodal j
    rw [hvb] at hn
    have e' := (ntoc_polar_eq C.hA j hvb p).symm.trans e.symm
    obtain ⟨h1, h2⟩ := NTSph.comp_inj.1 e'
    have hb := ntoc_main_sgn hstd (vb := vb) (h1 ▸ hw) hn
    rw [hb] at h2
    have hp' : C.A.s0 j + 1 ≤ p.1 := hp
    have hp1 : 1 ≤ p.1 := by linarith [C.hs0 j]
    have := p1np_neck_far (p := p) hp1 (x := x) h2.symm
    linarith

end Far

/-! ## 2. Detection on the main sphere of the chain -/

/-- `exp_{c.fold}(η)` keeps the points of `A` where `η` vanishes. -/
lemma p1csg_cmp_of_zero (L : LocalAddition E2 S2) {η : Section E2 chain3.X} {z₀ : S2}
    (h : η (NTSph.comp chain3.k 0 z₀) = 0) : p1cgCmp (ntExp ntCentre3 L η) 0 z₀ = z₀ := by
  rw [p1cg_cmp_main, h]
  exact L.ex_zero _

/-- **A point of `A` where the section vanishes is determined by the map**: there is `r > 0`
such that for every continuous section `η` along `c.fold` represented by `v` with `‖v‖ < r` and
every admissible `z₀` with `η(z₀) = 0`, `u_A = exp_{c.fold}(η)|_A` takes the value `z₀` only at
`z₀`.  The radius does not depend on `z₀`. -/
theorem p1csg_exists_main (C : NTChart chain3 ntCentre3) :
    ∃ r > 0, ∀ (η : Section E2 chain3.X) (v : (blocks C.A C.δ C.h0 C.hmono) 0),
      IsContSection ntCentre3.fold η →
      IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v → ‖v‖ < r →
      ∀ z₀ : S2, P1NSGPt z₀ → η (NTSph.comp chain3.k 0 z₀) = 0 →
      ∀ z : S2, p1cgCmp (ntExp ntCentre3 C.L η) 0 z = z₀ → z = z₀ := by
  obtain ⟨r₁, hr₁, hfar⟩ := p1csg_exists_far4 C C.L ntocStd_ntCentre3 p1co_zero_mem_main
    (ε := 1 / 2) (by norm_num)
  obtain ⟨r₂, hr₂, hcl⟩ := ntoc_exists_close_phi C C.L ntocStd_ntCentre3
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun η v hc hrep hv z₀ hP hσ z hz => ?_⟩
  obtain ⟨hP2, hPψ, hPφ⟩ := hP
  have hf := hfar η v hc hrep (hv.trans_le (min_le_left _ _))
  have hclo := hcl η v hc hrep (hv.trans_le (min_le_right _ _))
  set W : S2 → S2 := fun y : S2 => ntExp ntCentre3 C.L η (NTSph.comp chain3.k 0 y) with hW
  have hW1 : W z₀ = z₀ := p1csg_cmp_of_zero C.L hσ
  have hz' : W z = z₀ := hz
  by_cases hin : z ≠ pt 2 ∧ ‖ψm z‖ ≤ 4
  · set x : E2 := ψm z with hx
    set x₁ : E2 := ψm z₀ with hx₁
    have hxs : x ∈ closedBall (0 : E2) 4 := mem_closedBall_zero_iff.2 hin.2
    have hx₁s : x₁ ∈ closedBall (0 : E2) 4 := mem_closedBall_zero_iff.2 hPψ
    have hVx : p1ngV W x = x₁ := by
      change ψm (W ((ψm).symm (ψm z))) = _
      rw [p1ngA_symm_psi hin.1, hz']
    have hVx₁ : p1ngV W x₁ = x₁ := by
      change ψm (W ((ψm).symm (ψm z₀))) = _
      rw [p1ngA_symm_psi hP2, hW1]
    have hder : ∀ y ∈ closedBall (0 : E2) 4,
        HasFDerivWithinAt (fun y => p1ngV W y - y)
          (fderiv ℝ (p1ngV W) y - ContinuousLinearMap.id ℝ E2) (closedBall (0 : E2) 4) y :=
      fun y hy => (((hf y (mem_closedBall_zero_iff.1 hy)).2.2.1.hasFDerivAt).sub
        (hasFDerivAt_id y)).hasFDerivWithinAt
    have hbd : ∀ y ∈ closedBall (0 : E2) 4,
        ‖fderiv ℝ (p1ngV W) y - ContinuousLinearMap.id ℝ E2‖ ≤ 1 / 2 :=
      fun y hy => (hf y (mem_closedBall_zero_iff.1 hy)).2.2.2.le
    have hL := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hder hbd
      (convex_closedBall (0 : E2) 4) hx₁s hxs
    simp only [hVx, hVx₁, sub_self] at hL
    have hL' : ‖x₁ - x‖ ≤ 1 / 2 * ‖x - x₁‖ := by
      have e : x₁ - x - 0 = x₁ - x := sub_zero _
      simpa [e] using hL
    rw [norm_sub_rev x₁ x] at hL'
    have hxx : x = x₁ := by
      have : ‖x - x₁‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
      exact sub_eq_zero.1 (norm_eq_zero.1 this)
    have := congrArg (ψm).symm hxx
    rwa [hx, hx₁, p1ngA_symm_psi hin.1, p1ngA_symm_psi hP2] at this
  · exfalso
    have hφ : z ≠ -pt 2 ∧ ‖φp z‖ < 1 := by
      by_cases hz2 : z = pt 2
      · rw [hz2, p1ng_phi_pt2, norm_zero]
        exact ⟨pt_ne_neg 2, one_pos⟩
      · have h4 : 4 < ‖ψm z‖ := by
          by_contra hc'
          exact hin ⟨hz2, not_lt.1 hc'⟩
        have hzm : z ≠ -pt 2 := fun h => by
          rw [h, p1ngA_chart_self, norm_zero] at h4
          linarith
        refine ⟨hzm, ?_⟩
        have hm := p1ngA_norm_mul hz2 hzm
        by_contra hc'
        rw [not_lt] at hc'
        nlinarith [norm_nonneg (ψm z)]
    have hmem : NTSph.comp chain3.k 0 z ∈ ntocCl ntCentre3 :=
      (mem_ntocCl_main p1co_zero_mem_main).2 ⟨hφ.1, by linarith [hφ.2]⟩
    have h1 := (hclo _ hmem).2
    have e1 : ntExp ntCentre3 C.L η (NTSph.comp chain3.k 0 z) = z₀ := hz'
    have e2 : ntCentre3.fold (NTSph.comp chain3.k 0 z) = z := by
      rw [ntCentre3.fold_comp_apply, p1cg_u_main]
    rw [e1, e2] at h1
    have h2 := norm_sub_norm_le (φp z₀) (φp z)
    linarith [hφ.2]

/-! ## 3. The input for the glued maps -/

/-- **The input for the detection on the glued maps**, for a map `u` of the chain: `u_A` takes
the values `e₀`, `e₁` only at `e₀`, `e₁`; the ghosts are mapped into `‖φ‖ < 1`; and
`‖φ ∘ u_A - φ‖ < 1` on `‖φ‖ ≤ 2`. -/
structure P1csgIn (u : chain3.X.S → S2) : Prop where
  main : ∀ z₀ : S2, (z₀ = pt 0 ∨ z₀ = pt 1) → ∀ z, p1cgCmp u 0 z = z₀ ↔ z = z₀
  ghost : ∀ v : Fin (chain3.k + 1), v ≠ 0 → ∀ z, ‖φp (p1cgCmp u v z)‖ < 1
  near : ∀ y : S2, y ≠ -pt 2 → ‖φp y‖ ≤ 2 → ‖φp (p1cgCmp u 0 y) - φp y‖ < 1

/-- **The stabilization points of the chart contain `σ₁ = e₀ ∈ A` and `σ₂ = e₁ ∈ A`**, so the
sections `η_x`, `x ∈ E_c`, vanish there. -/
def P1csgStab (C : NTChart chain3 ntCentre3) : Prop :=
  (∃ l, C.σ l = NTSph.comp chain3.k 0 (pt 0)) ∧ (∃ l, C.σ l = NTSph.comp chain3.k 0 (pt 1))

lemma P1csgStab.eta0 {C : NTChart chain3 ntCentre3} (h : P1csgStab C) (x : (ntEuSc C) 0) :
    ntocEta C x (NTSph.comp chain3.k 0 (pt 0)) = 0 := by
  obtain ⟨l, hl⟩ := h.1
  rw [← hl]; exact (ntocEta_spec C x).2.2.2 l

lemma P1csgStab.eta1 {C : NTChart chain3 ntCentre3} (h : P1csgStab C) (x : (ntEuSc C) 0) :
    ntocEta C x (NTSph.comp chain3.k 0 (pt 1)) = 0 := by
  obtain ⟨l, hl⟩ := h.2
  rw [← hl]; exact (ntocEta_spec C x).2.2.2 l

/-- **The input holds for the points of `E_c` of small norm**, for a chart whose stabilization
points contain `e₀, e₁ ∈ A`. -/
theorem p1csg_exists_in (C : NTChart chain3 ntCentre3) (hσ : P1csgStab C) :
    ∃ r > 0, ∀ x : (ntEuSc C) 0, ‖x‖ < r → P1csgIn (ntExp ntCentre3 C.L (ntocEta C x)) := by
  obtain ⟨r₁, hr₁, hm⟩ := p1csg_exists_main C
  obtain ⟨r₂, hr₂, hcl⟩ := ntoc_exists_close_phi C C.L ntocStd_ntCentre3
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun x hx => ?_⟩
  obtain ⟨hc, -, hrep, -⟩ := ntocEta_spec C x
  have hm' := hm _ x.1 hc hrep (hx.trans_le (min_le_left _ _))
  have hcl' := hcl _ x.1 hc hrep (hx.trans_le (min_le_right _ _))
  refine ⟨fun z₀ hz₀ z => ⟨fun h => ?_, fun h => ?_⟩, fun v hv z => ?_, fun y hy h2 => ?_⟩
  · rcases hz₀ with rfl | rfl
    · exact hm' (pt 0) p1nsg_pt_pt0 (hσ.eta0 x) z h
    · exact hm' (pt 1) p1nsg_pt_pt1 (hσ.eta1 x) z h
  · subst h
    rcases hz₀ with rfl | rfl
    · exact p1csg_cmp_of_zero C.L (hσ.eta0 x)
    · exact p1csg_cmp_of_zero C.L (hσ.eta1 x)
  · have h := (hcl' _ (mem_ntocCl_ghost (by rw [ntCentre3_main, Finset.mem_singleton]; exact hv)
      z)).2
    rw [ntCentre3.fold_comp_apply, p1cg_u_ghost hv, p1ng_phi_pt2, sub_zero] at h
    exact h
  · have h := (hcl' _ ((mem_ntocCl_main p1co_zero_mem_main).2 ⟨hy, h2⟩)).2
    rw [ntCentre3.fold_comp_apply, p1cg_u_main] at h
    exact h

/-- **Witness**: the chart of `nt_exists_chart_chain3` (stabilization points `e₀, e₁ ∈ A`)
satisfies `P1csgStab`. -/
theorem p1csg_stab_witness :
    ∃ C : NTChart chain3 ntCentre3, C.L = p1NLoc ∧ C.δ = nodeWeights ∧ P1csgStab C := by
  obtain ⟨C, -, hL, -, hδ, e, hσ⟩ := nt_exists_chart_chain3
  refine ⟨C, hL, hδ, ⟨Fin.cast e.symm 0, ?_⟩, ⟨Fin.cast e.symm 1, ?_⟩⟩
  · rw [hσ]; rfl
  · rw [hσ]; rfl

end GWMemoir
