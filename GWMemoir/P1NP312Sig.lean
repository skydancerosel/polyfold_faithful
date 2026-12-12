import GWMemoir.P1NFamObj

/-!
# The stabilization point of a ghost-bubble chart of `Z_{0,3}(ℙ¹)` is determined by the map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.1 (p. 63: the
stabilization points), Lemmas 3.15–3.16 and Proposition 3.12 (p. 69), for Theorem 1.12 with genus
`0`, three marked points and `Q = ℙ¹ = S²`, at the centres `u_c = M_c ∘ u₀` of the strata
`D_{ij}` (`GWMemoir.P1NFamObj`).

The domain of the chart carries the stabilization point `σ = e₁` of the main sphere, which the
objects forget.  The sections `η` of the chart vanish at `σ`, so `exp_{u₀}(η)(σ) = e₁` and the
object takes the value `M_c(e₁) = c₁` at `σ`.  This file shows that for `η` of small norm `σ` is
the only point of the domain with this value: an isomorphism of two objects of the chart then
maps `σ` to `σ`.

## The argument

Write `W = exp_{u₀}(η)` on the main sphere, `φ` for the chart of `S²` at `e₂` and `ψ` for the
chart at `-e₂`.

* On the closed disc `‖ψ‖ ≤ 4` (it contains the closed hemisphere opposite to the node and the
  point `e₁`, where `‖ψ‖ = 2`), `V = ψ ∘ W ∘ ψ⁻¹` is differentiable with `‖DV - 1‖ < 1/2`
  (`p1np_exists_far4`, the statement of `p1nf_exists_far` on the larger disc), so `V - id` is a
  contraction on the convex set `‖x‖ ≤ 4` and `V` is injective there.
* On the complement, `‖φ‖ < 1`, and `‖φ ∘ W - φ‖ < 1` (`p1nf_exists_close`), so
  `‖φ ∘ W‖ < 2 = ‖φ(e₁)‖`.

## Main statements

* `p1np_exists_far4`: `C¹`-closeness of `W` to the identity in the chart `ψ` on `‖x‖ ≤ 4`;
* **`p1np_exists_sig`**: there is `r > 0` such that for every continuous section `η` along `u₀`
  represented by `v` with `‖v‖ < r` and `η(σ) = 0`: `exp_{u₀}(η)(z) = e₁` on the main sphere
  only for `z = e₁`;
* **`p1np_gl_sig`**: then the glued map `⊕_a exp_{u₀}(η)` on the sphere model of `S_a` takes the
  value `e₁` only at `e₁`, for `0 < |a| < 1/2` and `η` with the reading `P1NGluNeck 1 d η ζ` at
  the node;
* **`p1np_mapSa_sig`**: the map `M_c ∘ ⊕_a exp_{u₀}(η) ∘ Ψ_a⁻¹` of the object over `a ≠ 0` takes
  the value `c₁` only at `-e₂ = Ψ_a(σ)`, the image of the stabilization point
  (`nodeSa_marked a 1`);
* **`p1np_map0_sig`**: the map `M_c ∘ exp_{u₀}(η)` of the object over `a = 0` takes the value
  `c₁` on the main sphere only at `σ`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-- The chart of `S²` at `e₂`. -/
local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-- The chart of `S²` at `-e₂`. -/
local notation "ψm" => extChartAt 𝓘(ℝ, E2) (-(pt 2 : S2))

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-! ## 1. Closeness in the chart at `-e₂` on the disc `‖ψ‖ ≤ 4` -/

lemma p1np_exp_lt_half : Real.exp (-(2 * Real.pi)) < 1 / 2 := by
  have := p1nf_small
  linarith

/-- On the necks `s ≥ 1` of the main sphere, `‖ψ‖ > 4`. -/
lemma p1np_neck_far {p : ℝ × ℝ} (hp : 1 ≤ p.1) {x : E2}
    (h : (ψm).symm x = nodeU_chart.symm (expPolar p)) : 4 < ‖x‖ := by
  have hy : nodeU_chart.symm (expPolar p) ≠ -pt 2 := nodeSa_chi_symm_ne _
  have hy2 : nodeU_chart.symm (expPolar p) ≠ pt 2 := by rw [← h]; exact p1ngA_symm_ne x
  have hm := p1ngA_norm_mul hy2 hy
  rw [← h, p1ngA_psi_symm, h, p1ng_norm_phi hy, nodeSa_chi_chi_symm, norm_expPolar] at hm
  have hlt : Real.exp (-2 * Real.pi * p.1) < 1 / 2 :=
    lt_of_le_of_lt (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])) p1np_exp_lt_half
  have hpos := Real.exp_pos (-2 * Real.pi * p.1)
  by_contra hc
  rw [not_lt] at hc
  have := mul_le_mul_of_nonneg_left hc hpos.le
  nlinarith [norm_nonneg x]

include hA in
/-- **`C¹`-closeness in the chart `ψ` at `-e₂`** on the closed disc `‖ψ‖ ≤ 4`, for an atlas
whose necks start at `s₀ ≥ 0`: for `ε > 0` there is `r > 0` such that for every continuous
section `η` represented by `v` with `‖v‖ < r` and every `‖x‖ ≤ 4`, with
`W = exp_{u₀}(η)` on the main sphere and `V = ψ ∘ W ∘ ψ⁻¹`: `W(ψ⁻¹(x)) ≠ e₂`,
`‖V(x) - x‖ < ε`, `V` is differentiable at `x`, and `‖DV(x) - 1‖ < ε`. -/
theorem p1np_exists_far4 (hs0 : ∀ j, 0 ≤ A.s0 j) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ (η : Section E2 twoSpheres) (v : (blocks A δ h0 hmono) 0),
      IsContSection p1NFold η →
      IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v → ‖v‖ < r →
      ∀ x : E2, ‖x‖ ≤ 4 →
        p1NPre p1NLoc η (Sum.inl ((ψm).symm x)) ≠ pt 2 ∧
        ‖p1ngV (fun y : S2 => p1NPre p1NLoc η (Sum.inl y)) x - x‖ < ε ∧
        DifferentiableAt ℝ (p1ngV (fun y : S2 => p1NPre p1NLoc η (Sum.inl y))) x ∧
        ‖fderiv ℝ (p1ngV (fun y : S2 => p1NPre p1NLoc η (Sum.inl y))) x -
          ContinuousLinearMap.id ℝ E2‖ < ε := by
  set C : Set twoSpheres.S := Sum.inl '' {y : S2 | y ≠ pt 2 ∧ ‖ψm y‖ ≤ 4} with hCdef
  have hCc : IsClosed C :=
    (Topology.IsClosedEmbedding.inl).isClosedMap _ (p1ngA_isCompact_disc 4).isClosed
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
      have := p1np_neck_far (p := p) (by linarith [hs0 j]) (Sum.inl_injective e)
      linarith
    · have hh : A.hol j = holChartInr := by rw [hA j, hn]; rfl
      have e3 : twoSpheres.polar (A.hol j) p =
          (Sum.inr (nodeU_chart.symm (expPolar p)) : S22) := by
        rw [hh]; exact nodeSec_holChartInr_symm (expPolar p)
      rw [e3] at e
      exact Sum.inl_ne_inr e

/-! ## 2. The stabilization point over `a = 0` -/

lemma p1np_norm_phi_pt1 : ‖φp (pt 1 : S2)‖ = 2 := by
  rw [p1ng_norm_phi (pt_ne_neg 1), nodeU_chart_pt1, Complex.norm_I, mul_one]

lemma p1np_pt1_ne_pt2 : (pt 1 : S2) ≠ pt 2 := fun h => absurd (pt_injective h) (by decide)

lemma p1np_norm_psi_pt1 : ‖ψm (pt 1 : S2)‖ = 2 := by
  have h := p1ngA_norm_mul p1np_pt1_ne_pt2 (pt_ne_neg 1)
  rw [p1np_norm_phi_pt1] at h
  linarith

include hA in
/-- **The stabilization point is determined by the map, over `a = 0`**: for an atlas whose necks
start at `s₀ ≥ 0` there is `r > 0` such that for every continuous section `η` along `u₀`
represented by `v` with `‖v‖ < r` which vanishes at `σ = e₁`, the map `exp_{u₀}(η)` takes the
value `e₁` on the main sphere only at `e₁`. -/
theorem p1np_exists_sig (hs0 : ∀ j, 0 ≤ A.s0 j) :
    ∃ r > 0, ∀ (η : Section E2 twoSpheres) (v : (blocks A δ h0 hmono) 0),
      IsContSection p1NFold η →
      IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η v → ‖v‖ < r →
      η (Sum.inl (pt 1)) = 0 →
      ∀ z : S2, p1NPre p1NLoc η (Sum.inl z) = pt 1 → z = pt 1 := by
  obtain ⟨r₁, hr₁, hfar⟩ := p1np_exists_far4 hA δ h0 hmono hs0 (ε := 1 / 2) (by norm_num)
  obtain ⟨r₂, hr₂, hcl⟩ := p1nf_exists_close hA δ h0 hmono
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun η v hc hrep hv hσ z hz => ?_⟩
  have hf := hfar η v hc hrep (hv.trans_le (min_le_left _ _))
  have hclo := hcl η v hc hrep (hv.trans_le (min_le_right _ _))
  set W : S2 → S2 := fun y : S2 => p1NPre p1NLoc η (Sum.inl y) with hW
  have hW1 : W (pt 1) = pt 1 := by
    change p1NLoc.ex ⟨p1NFold (Sum.inl (pt 1)), η (Sum.inl (pt 1))⟩ = pt 1
    rw [hσ]
    exact p1NLoc.ex_zero _
  by_cases hin : z ≠ pt 2 ∧ ‖ψm z‖ ≤ 4
  · set x : E2 := ψm z with hx
    set x₁ : E2 := ψm (pt 1 : S2) with hx₁
    have hxs : x ∈ closedBall (0 : E2) 4 := mem_closedBall_zero_iff.2 hin.2
    have hx₁s : x₁ ∈ closedBall (0 : E2) 4 := by
      rw [mem_closedBall_zero_iff, hx₁, p1np_norm_psi_pt1]; norm_num
    have hVx : p1ngV W x = x₁ := by
      change ψm (W ((ψm).symm (ψm z))) = _
      rw [p1ngA_symm_psi hin.1]
      change ψm (p1NPre p1NLoc η (Sum.inl z)) = _
      rw [hz]
    have hVx₁ : p1ngV W x₁ = x₁ := by
      change ψm (W ((ψm).symm (ψm (pt 1 : S2)))) = _
      rw [p1ngA_symm_psi p1np_pt1_ne_pt2, hW1]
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
    rwa [hx, hx₁, p1ngA_symm_psi hin.1, p1ngA_symm_psi p1np_pt1_ne_pt2] at this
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
    have h1 := (hclo (Sum.inl z) (inl_mem_p1nfC.2 ⟨hφ.1, by linarith [hφ.2]⟩)).2
    rw [hz, p1NFold_inl] at h1
    have h2 := norm_sub_norm_le (φp (pt 1 : S2)) (φp z)
    rw [p1np_norm_phi_pt1] at h2
    linarith [hφ.2]

/-! ## 3. The stabilization point over `a ≠ 0` -/

section Glued

variable {η : Section E2 twoSpheres} {ζ : twoSpheres.S → E2} {d : ℝ} {β : ℝ → ℝ} {a : ℂ}

lemma p1np_b_mem (hβ : IsCutoff β) (R : ℝ) (w : ℂ) : nodeSec_b β R w ∈ Icc (0 : ℝ) 1 := by
  unfold nodeSec_b
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact hβ.mem _

/-- The glued section `nodeSec_G` of a section with values in `‖v‖ < 1` has values in
`‖v‖ < 1`. -/
lemma p1np_norm_G_lt (hβ : IsCutoff β) (hsm : ∀ z, ‖ζ z‖ < 1) (a : ℂ) (y : S2) :
    ‖nodeSec_G β a ζ y‖ < 1 := by
  unfold nodeSec_G
  split_ifs
  · exact hsm _
  · exact hsm _
  · obtain ⟨hb0, hb1⟩ := p1np_b_mem hβ (glLength a) (nodeU_chart y)
    set b := nodeSec_b β (glLength a) (nodeU_chart y)
    set v₁ := ζ (Sum.inl y : S22)
    set v₂ := ζ (Sum.inr (nodeU_chart.symm (nodeSa_c a / nodeU_chart y)) : S22)
    have h1 : ‖v₁‖ < 1 := hsm _
    have h2 : ‖v₂‖ < 1 := hsm _
    calc ‖b • v₁ + (1 - b) • v₂‖ ≤ ‖b • v₁‖ + ‖(1 - b) • v₂‖ := norm_add_le _ _
      _ = b * ‖v₁‖ + (1 - b) * ‖v₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hb0,
          abs_of_nonneg (by linarith)]
      _ < 1 := by
        rcases hb0.lt_or_eq with hb | hb
        · nlinarith
        · rw [← hb]; linarith

/-- **The glued map takes the value `e₁` only at `e₁`**, for `0 < |a| < 1/2`, a section `η` with
the reading `ζ` at the node (`P1NGluNeck 1 d η ζ`), if `exp_{u₀}(η)` takes the value `e₁` on the
main sphere only at `e₁`. -/
theorem p1np_gl_sig (hβ : IsCutoff β) (hN : P1NGluNeck 1 d η ζ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    (hsig : ∀ z : S2, p1NPre p1NLoc η (Sum.inl z) = pt 1 → z = pt 1) {z : S2}
    (hz : p1NGl β a (p1NPre p1NLoc η) z = pt 1) : z = pt 1 := by
  by_cases hn : z ≠ -pt 2 ∧ ‖φp z‖ < 1
  · exfalso
    rw [p1NGl_eq_neck p1NLoc_affine hN β a hn.1 hn.2] at hz
    have h1 := congrArg (fun y => ‖φp y‖) hz
    simp only [p1ng_phi_symm, p1np_norm_phi_pt1] at h1
    obtain ⟨hb0, hb1⟩ := p1np_b_mem hβ (glLength a) (nodeU_chart z)
    have h2 := norm_add_le (nodeSec_b β (glLength a) (nodeU_chart z) • φp z)
      (nodeSec_G β a ζ z)
    have h3 : ‖nodeSec_b β (glLength a) (nodeU_chart z) • φp z‖ ≤ ‖φp z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb0]
      exact mul_le_of_le_one_left (norm_nonneg _) hb1
    have h4 := p1np_norm_G_lt hβ hN.small a z
    linarith [hn.2]
  · refine hsig z ?_
    rw [← hz]
    refine (p1NGl_of_far hβ a _ ?_).symm
    by_cases hzm : z = -pt 2
    · exact Or.inl hzm
    · refine Or.inr (lt_of_lt_of_le (p1ng_small_of p1nf_small ha0 ha) ?_)
      by_contra hc
      exact hn ⟨hzm, not_le.1 hc⟩

/-- **The stabilization point is determined by the map, over `a ≠ 0`**: the map
`M_c ∘ ⊕_a exp_{u₀}(η) ∘ Ψ_a⁻¹` takes the value `c₁ = M_c(e₁)` only at `-e₂ = Ψ_a(σ)`, the image
`nodeSa_marked a 1` of the stabilization point. -/
theorem p1np_mapSa_sig (hβ : IsCutoff β) (hN : P1NGluNeck 1 d η ζ) (ha0 : a ≠ 0)
    (ha : ‖a‖ < 1 / 2) (hsig : ∀ z : S2, p1NPre p1NLoc η (Sum.inl z) = pt 1 → z = pt 1)
    (c : p1Conf3) {y : S2} (hy : p1NMapSa p1NLoc c β a η y = p1Pt c 1) : y = -pt 2 := by
  have h1 : p1NGl β a (p1NPre p1NLoc η) (nodeSa_mobInv (nodeSa_c a) y) = pt 1 := by
    apply p1Mob_injective c
    rw [p1Mob_eval]
    exact hy
  have h2 := p1np_gl_sig hβ hN ha0 ha hsig h1
  have h3 : nodeSa_mob (nodeSa_c a) (pt 1) = -pt 2 := nodeSa_Psi_marked ha0 ha 1
  rw [← h3, ← h2]
  exact (nodeSa_mob_mobInv (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha) y).symm

/-- **The stabilization point is determined by the map, over `a = 0`**: the map
`M_c ∘ exp_{u₀}(η)` takes the value `c₁ = M_c(e₁)` on the main sphere only at `σ = e₁`. -/
theorem p1np_map0_sig (hsig : ∀ z : S2, p1NPre p1NLoc η (Sum.inl z) = pt 1 → z = pt 1)
    (c : p1Conf3) {z : S2} (hz : p1NMap0 p1NLoc c η (Sum.inl z) = p1Pt c 1) : z = pt 1 := by
  refine hsig z (p1Mob_injective c ?_)
  rw [p1Mob_eval]
  exact hz

end Glued

end GWMemoir
