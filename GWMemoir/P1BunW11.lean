import GWMemoir.P1BunW8
import GWMemoir.P1BunW9

/-!
# The glued maps of types `10` and `01` of the corner charts are holomorphic iff their pieces are

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 4 and
Theorem 1.12 (p. 9): the zeros of the Cauchy–Riemann section on the corner charts, for the glued
maps of types `10` and `01` of `GWMemoir.P1CornerGlueMap` on `S² ⊔ S²` (node `inl e₂ ∼ inr e₂`),

  `G₁₀ = (⊕_{a₁}(u_A, u_B) ∘ M_{c₁}, u_C)`,   `G₀₁ = (u_A, ⊕_{a₂}(u_B ∘ r, u_C) ∘ R)`,

with `u : chain3 → S²`, `c_i = c(a_i)`, `R_i = R(a_i)`, `φ` the chart of `S²` at `e₂`,
`r = R : χ ↦ 1/χ`, and the neck readings `F₁ = p1bw6F β a₁ (u_A, u_B)`,
`F₂ = p1bw6F β a₂ (u_B ∘ r, u_C)` of `GWMemoir.P1BunW6`.  This is the analysis of
`GWMemoir.P1BunW8` (type `11`) with one node glued; the nodal points `inl e₂`, `inr e₂` of the
domain are left out of the pointwise statements.

The pieces of type `10` (`P1bw11Pieces10`): `u_A` holomorphic at `z = -e₂` or
`‖φ z‖ > 2 e^{-πR₁}`, `u_B` at `z ≠ -e₂` with `‖φ z‖ > 2 e^{-πR₁}`, `u_C` at `z ≠ e₂`, and
`∂_s F₁ + J₀ ∂_t F₁ = 0` on `(1, R₁ - 1) × (0, 1)`.  The pieces of type `01`
(`P1bw11Pieces01`): `u_A` holomorphic at `z ≠ e₂`, `u_B` at `z ≠ e₂` with
`‖φ(r z)‖ > 2 e^{-πR₂}`, `u_C` at `z = -e₂` or `‖φ z‖ > 2 e^{-πR₂}`, and the Cauchy–Riemann
equation of `F₂`.

## Main results

* `p1bw11_G1_of_pieces`, `p1bw11_pieces10_of_G1`, `p1bw11_G1_of_near`: the first glued map
  `⊕_{a₁}(u_A, u_B)` off `e₂`; `p1bw11_G2_of_pieces`, `p1bw11_pieces01_of_G2`,
  `p1bw11_G2_of_near`: the second glued map `⊕_{a₂}(u_B ∘ r, u_C)` off `-e₂`;
* **`p1bw11_dbar10_of_pieces`**, **`p1bw11_pieces10_of_dbar`** (with `F₁` of class `C^∞` on the
  strip), **`p1bw11_dbar10_of_near`**: `G₁₀` is holomorphic off the nodal points iff its pieces
  are; the pieces on the far sets of constant size `2 e^{-6π}` suffice for `R₁ ≥ 6`;
* **`p1bw11_dbar01_of_pieces`**, **`p1bw11_pieces01_of_dbar`**, **`p1bw11_dbar01_of_near`**: the
  same for `G₀₁`;
* **`p1bw11_obj10_dbar`**, **`p1bw11_obj01_dbar`**: an object `p1CObj10` (`p1CObj01`) whose `∂̄`
  is continuous and whose glued map is holomorphic off the nodal points is holomorphic;
  `p1bw11_obj10_iff`, `p1bw11_obj01_iff`: off the nodal points the object and the glued map are
  holomorphic together;
* `p1bw11_far10`, `p1bw11_far01`: the pieces give `∂̄u = 0` on the far sets `GWMemoir.P1bw9Far`
  with the threshold `0` at the unglued node;
* `p1bw11_const_sat`: the constant map `e₂` has all the pieces.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength glTwist)

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. Points of the sphere -/

/-- `0 < ‖φ z‖` for `z ≠ ±e₂`. -/
lemma p1bw11_phi_pos {z : S2} (hz : z ≠ -pt 2) (hz2 : z ≠ pt 2) : 0 < ‖φp z‖ := by
  rw [p1ng_norm_phi hz]
  have : nodeU_chart z ≠ 0 := fun h => hz2 ((nodeSa_chi_eq_zero_iff hz).1 h)
  have := norm_pos_iff.2 this
  linarith

/-- `z ≠ e₂` where `‖φ z‖ > 0`. -/
lemma p1bw11_ne_pt2_of_pos {z : S2} {ρ : ℝ} (hρ : 0 ≤ ρ) (h : ρ < ‖φp z‖) : z ≠ pt 2 := by
  rintro rfl
  rw [p1ng_phi_pt2, norm_zero] at h
  linarith

/-- `χ⁻¹ v = e₂` iff `v = 0`. -/
lemma p1bw11_chi_symm_eq_pt2 {v : ℂ} : nodeU_chart.symm v = pt 2 ↔ v = 0 := by
  constructor
  · intro h
    have := congrArg nodeU_chart h
    rwa [nodeSa_chi_chi_symm, (nodeSa_chi_eq_zero_iff (pt_ne_neg 2)).2 rfl] at this
  · rintro rfl; exact nodeSa_chi_symm_zero

/-- `M_c y = e₂` iff `y = e₂`. -/
lemma p1bw11_sc_eq_pt2 (a : ℂ) {y : S2} : p1cgSc a y = pt 2 ↔ y = pt 2 := by
  by_cases hy : y = -pt 2
  · subst hy
    rw [p1cgSc_neg]
  obtain ⟨w, rfl⟩ : ∃ w, y = nodeU_chart.symm w := ⟨_, (nodeSa_chi_symm_chi hy).symm⟩
  rw [p1cgSc_chi, p1bw11_chi_symm_eq_pt2, p1bw11_chi_symm_eq_pt2]
  exact ⟨fun h => (mul_eq_zero.1 h).resolve_left (nodeSa_c_ne_zero a), fun h => by rw [h,
    mul_zero]⟩

/-- `R y = -e₂` iff `y = e₂`. -/
lemma p1bw11_R_eq_neg {y : S2} : gwIso_R y = -pt 2 ↔ y = pt 2 := by
  constructor
  · intro h; rw [← gwIso_R_R y, h, gwIso_R_neg_pt2]
  · rintro rfl; exact gwIso_R_pt2

/-- `R y = e₂` iff `y = -e₂`. -/
lemma p1bw11_R_eq_pt2 {y : S2} : gwIso_R y = pt 2 ↔ y = -pt 2 := by
  constructor
  · intro h; rw [← gwIso_R_R y, h, gwIso_R_pt2]
  · rintro rfl; exact gwIso_R_neg_pt2

/-- `r (R y) = y`. -/
lemma p1bw11_flip_R (y : S2) : rotS ntFlip (gwIso_R y) = y := by
  rw [← p1cg_R_eq_flip, gwIso_R_R]

/-! ## 2. The pieces -/

/-- **The pieces of the glued map of type `10`.** -/
structure P1bw11Pieces10 (β : ℝ → ℝ) (a₁ : ℂ) (u : chain3.X.S → S2) : Prop where
  hA : ∀ z : S2, (z = -pt 2 ∨ 2 * Real.exp (-Real.pi * glLength a₁) < ‖φp z‖) →
    sphere3.dbar jStd (p1cgCmp u 0) z = 0
  hB : ∀ z : S2, z ≠ -pt 2 → 2 * Real.exp (-Real.pi * glLength a₁) < ‖φp z‖ →
    sphere3.dbar jStd (p1cgCmp u 1) z = 0
  hC : ∀ z : S2, z ≠ pt 2 → sphere3.dbar jStd (p1cgCmp u 2) z = 0
  F₁ : ∀ x : ℝ × ℝ, x.1 ∈ Ioo 1 (glLength a₁ - 1) → x.2 ∈ Ioo (0 : ℝ) 1 →
    fderiv ℝ (p1bw6F β a₁ (p1cgW1 u)) x (1, 0) +
      p1ncJ0 (fderiv ℝ (p1bw6F β a₁ (p1cgW1 u)) x (0, 1)) = 0

/-- **The pieces of the glued map of type `01`.** -/
structure P1bw11Pieces01 (β : ℝ → ℝ) (a₂ : ℂ) (u : chain3.X.S → S2) : Prop where
  hA : ∀ z : S2, z ≠ pt 2 → sphere3.dbar jStd (p1cgCmp u 0) z = 0
  hB : ∀ z : S2, z ≠ pt 2 → 2 * Real.exp (-Real.pi * glLength a₂) < ‖φp (rotS ntFlip z)‖ →
    sphere3.dbar jStd (p1cgCmp u 1) z = 0
  hC : ∀ z : S2, (z = -pt 2 ∨ 2 * Real.exp (-Real.pi * glLength a₂) < ‖φp z‖) →
    sphere3.dbar jStd (p1cgCmp u 2) z = 0
  F₂ : ∀ x : ℝ × ℝ, x.1 ∈ Ioo 1 (glLength a₂ - 1) → x.2 ∈ Ioo (0 : ℝ) 1 →
    fderiv ℝ (p1bw6F β a₂ (p1cgW2 u)) x (1, 0) +
      p1ncJ0 (fderiv ℝ (p1bw6F β a₂ (p1cgW2 u)) x (0, 1)) = 0

/-! ## 3. The first glued map `⊕_{a₁}(u_A, u_B)` -/

section G1

variable (u : chain3.X.S → S2) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₁ : ℂ}
  (hR₁ : 4 < glLength a₁) (H : P1bw7Cmp 1 u) (hv : P1bw8Val u)

include hβ hR₁ H hv

/-- **The pieces of type `10` give `∂̄(⊕_{a₁}(u_A, u_B)) = 0` off `e₂`.** -/
theorem p1bw11_G1_of_pieces (hp : P1bw11Pieces10 β a₁ u) {z : S2} (hz : z ≠ pt 2) :
    sphere3.dbar jStd (p1NGl β a₁ (p1cgW1 u)) z = 0 := by
  rcases eq_or_ne z (-pt 2) with rfl | hzn
  · rw [p1bw8_far1 u hβ (Or.inl rfl)]; exact hp.hA _ (Or.inl rfl)
  obtain ⟨w', rfl⟩ : ∃ w, z = nodeU_chart.symm w := ⟨_, (nodeSa_chi_symm_chi hzn).symm⟩
  have hw'0 : w' ≠ 0 := fun h => hz (p1bw11_chi_symm_eq_pt2.2 h)
  have hc := nodeSa_c_ne_zero a₁
  have hcn : 0 < ‖nodeSa_c a₁‖ := norm_pos_iff.2 hc
  have hA₁ := Real.exp_pos (-2 * Real.pi * (glLength a₁ / 2 + 2))
  have hB₁ := Real.exp_pos (-Real.pi * glLength a₁)
  by_cases hf : Real.exp (-Real.pi * glLength a₁) < ‖w'‖
  · have hz' : nodeU_chart.symm w' = -pt 2 ∨
        2 * Real.exp (-Real.pi * glLength a₁) < ‖φp (nodeU_chart.symm w')‖ := by
      right; rw [g3_norm_phi_symm]; linarith
    rw [p1bw8_far1 u hβ hz']
    exact hp.hA _ hz'
  by_cases hg : ‖w'‖ < Real.exp (-2 * Real.pi * (glLength a₁ / 2 + 2))
  · rw [p1bw8_ghost1_iff u hβ H hv hw'0 hg]
    have hpos : 0 < ‖w'‖ := norm_pos_iff.2 hw'0
    refine hp.hB _ (nodeSa_chi_symm_ne _) ?_
    rw [g3_norm_phi_symm, norm_div, p1bw8_c_split]
    have k : Real.exp (-Real.pi * glLength a₁) * ‖w'‖ <
        Real.exp (-2 * Real.pi * (glLength a₁ / 2 + 2)) *
          Real.exp (-Real.pi * glLength a₁) := by nlinarith
    have := (lt_div_iff₀ hpos).2 k
    linarith
  · push Not at hf hg
    obtain ⟨x, hx, hxw⟩ := p1bw8_neck_w hR₁ hg hf
    rw [hxw]
    exact p1bw6_dbar_strip a₁ (s₀ := 1) (s₁ := glLength a₁ - 1)
      (fun x hx => p1bw8_ev1 u hv hx.1) (fun x hx => p1bw8_g1 u hβ H hv hx.1)
      (fun x hx ht => hp.F₁ x hx ht) x hx

/-- **`∂̄(⊕_{a₁}(u_A, u_B)) = 0` off `e₂` gives the pieces of `u_A`, `u_B`, `F₁`**, and `F₁` is
`C^∞` on the strip `(1, R₁ - 1) × ℝ`. -/
theorem p1bw11_pieces10_of_G1
    (hG : ∀ z : S2, z ≠ pt 2 → sphere3.dbar jStd (p1NGl β a₁ (p1cgW1 u)) z = 0)
    (hCd : ∀ z : S2, z ≠ pt 2 → sphere3.dbar jStd (p1cgCmp u 2) z = 0) :
    P1bw11Pieces10 β a₁ u ∧
      ContDiffOn ℝ ∞ (p1bw6F β a₁ (p1cgW1 u)) {x : ℝ × ℝ | x.1 ∈ Ioo 1 (glLength a₁ - 1)} := by
  have hc := nodeSa_c_ne_zero a₁
  have hcn : 0 < ‖nodeSa_c a₁‖ := norm_pos_iff.2 hc
  have hA₁ := Real.exp_pos (-2 * Real.pi * (glLength a₁ / 2 + 2))
  have hB₁ := Real.exp_pos (-Real.pi * glLength a₁)
  have hn : ∀ x : ℝ × ℝ, sphere3.dbar jStd (p1NGl β a₁ (p1cgW1 u))
      (nodeU_chart.symm (expPolar (x.1 + 1, x.2))) = 0 := fun x =>
    hG _ (p1bw9_polar_ne_pt2 _)
  refine ⟨⟨?_, ?_, hCd, ?_⟩, ?_⟩
  · intro z hz
    have hz2 : z ≠ pt 2 := by
      rcases hz with rfl | h
      · exact (pt_ne_neg 2).symm
      · exact p1bw11_ne_pt2_of_pos (by positivity) h
    rw [← p1bw8_far1 u hβ hz]
    exact hG z hz2
  · intro z hz hlo
    obtain ⟨v, rfl⟩ : ∃ v, z = nodeU_chart.symm v := ⟨_, (nodeSa_chi_symm_chi hz).symm⟩
    rw [g3_norm_phi_symm] at hlo
    have hvpos : 0 < ‖v‖ := by linarith
    have hv0 : v ≠ 0 := norm_pos_iff.1 hvpos
    obtain ⟨w', hw'⟩ : ∃ w', w' = nodeSa_c a₁ / v := ⟨_, rfl⟩
    have hw'0 : w' ≠ 0 := by rw [hw']; exact div_ne_zero hc hv0
    have e : nodeSa_c a₁ / w' = v := by rw [hw']; field_simp
    have hn' : ‖w'‖ = ‖nodeSa_c a₁‖ / ‖v‖ := by rw [hw', norm_div]
    have hg : ‖w'‖ < Real.exp (-2 * Real.pi * (glLength a₁ / 2 + 2)) := by
      rw [hn', div_lt_iff₀ hvpos, p1bw8_c_split]
      nlinarith
    have := (p1bw8_ghost1_iff u hβ H hv hw'0 hg).1
      (hG _ fun h => hw'0 (p1bw11_chi_symm_eq_pt2.1 h))
    rwa [e] at this
  · intro x hx _
    exact p1bw6_cr_of_dbar a₁ x (p1bw8_ev1 u hv hx.1)
      ((p1bw8_g1 u hβ H hv hx.1).differentiableAt (by norm_num)) (hn x)
  · exact p1bw6_contDiffOn_F a₁ (isOpen_Ioo.preimage continuous_fst)
      (fun x hx => p1bw8_ev1 u hv hx.1)
      (fun x hx => (p1bw8_g1 u hβ H hv hx.1).differentiableAt (by norm_num)) (fun x _ => hn x)

omit hR₁ in
/-- **The first glued map from far sets of constant size**: for `R₁ ≥ 6`, holomorphy of `u_A` at
`z = -e₂` or `‖φ z‖ > 2 e^{-6π}`, of `u_B` at `z ≠ -e₂` with `‖φ z‖ > 2 e^{-6π}`, and the
Cauchy–Riemann equation of `F₁` give `∂̄(⊕_{a₁}(u_A, u_B)) = 0` off `e₂`. -/
theorem p1bw11_G1_of_near (hR₁ : 6 ≤ glLength a₁)
    (hA6 : ∀ z : S2, (z = -pt 2 ∨ 2 * Real.exp (-6 * Real.pi) < ‖φp z‖) →
      sphere3.dbar jStd (p1cgCmp u 0) z = 0)
    (hB6 : ∀ z : S2, z ≠ -pt 2 → 2 * Real.exp (-6 * Real.pi) < ‖φp z‖ →
      sphere3.dbar jStd (p1cgCmp u 1) z = 0)
    (hF₁ : ∀ x : ℝ × ℝ, x.1 ∈ Ioo 1 (glLength a₁ - 1) → x.2 ∈ Ioo (0 : ℝ) 1 →
      fderiv ℝ (p1bw6F β a₁ (p1cgW1 u)) x (1, 0) +
        p1ncJ0 (fderiv ℝ (p1bw6F β a₁ (p1cgW1 u)) x (0, 1)) = 0)
    {z : S2} (hz : z ≠ pt 2) :
    sphere3.dbar jStd (p1NGl β a₁ (p1cgW1 u)) z = 0 := by
  rcases eq_or_ne z (-pt 2) with rfl | hzn
  · rw [p1bw8_far1 u hβ (Or.inl rfl)]; exact hA6 _ (Or.inl rfl)
  obtain ⟨w', rfl⟩ : ∃ w, z = nodeU_chart.symm w := ⟨_, (nodeSa_chi_symm_chi hzn).symm⟩
  have hw'0 : w' ≠ 0 := fun h => hz (p1bw11_chi_symm_eq_pt2.2 h)
  have hwpos : 0 < ‖w'‖ := norm_pos_iff.2 hw'0
  have hπ := Real.pi_pos
  have h6 := Real.exp_pos (-6 * Real.pi)
  have h4 := Real.exp_pos (-4 * Real.pi)
  have hE₁ : Real.exp (-Real.pi * glLength a₁) ≤ Real.exp (-6 * Real.pi) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hG₁ : Real.exp (-2 * Real.pi * glLength a₁) <
      Real.exp (-2 * Real.pi * (glLength a₁ / 2 + 2)) := Real.exp_lt_exp.2 (by nlinarith)
  have h64 : Real.exp (-6 * Real.pi) < Real.exp (-4 * Real.pi) :=
    Real.exp_lt_exp.2 (by nlinarith)
  have hc4 : ‖nodeSa_c a₁‖ =
      Real.exp (-2 * Real.pi * glLength a₁) * Real.exp (-4 * Real.pi) := by
    rw [nodeSa_norm_c, ← Real.exp_add]; ring_nf
  by_cases hf : Real.exp (-6 * Real.pi) < ‖w'‖
  · have hz' : nodeU_chart.symm w' = -pt 2 ∨
        2 * Real.exp (-Real.pi * glLength a₁) < ‖φp (nodeU_chart.symm w')‖ := by
      right; rw [g3_norm_phi_symm]; linarith
    rw [p1bw8_far1 u hβ hz']
    exact hA6 _ (Or.inr (by rw [g3_norm_phi_symm]; linarith))
  push Not at hf
  by_cases hg : Real.exp (-2 * Real.pi * glLength a₁) < ‖w'‖
  · obtain ⟨x, hx, hxw⟩ := p1bw8_neck_w' hg (lt_of_le_of_lt hf h64)
    rw [hxw]
    exact p1bw6_dbar_strip a₁ (s₀ := 1) (s₁ := glLength a₁ - 1)
      (fun x hx => p1bw8_ev1 u hv hx.1) (fun x hx => p1bw8_g1 u hβ H hv hx.1)
      (fun x hx ht => hF₁ x hx ht) x hx
  push Not at hg
  rw [p1bw8_ghost1_iff u hβ H hv hw'0 (lt_of_le_of_lt hg hG₁)]
  refine hB6 _ (nodeSa_chi_symm_ne _) ?_
  rw [g3_norm_phi_symm, norm_div, hc4]
  have hEp := Real.exp_pos (-2 * Real.pi * glLength a₁)
  have k : Real.exp (-6 * Real.pi) * ‖w'‖ <
      Real.exp (-2 * Real.pi * glLength a₁) * Real.exp (-4 * Real.pi) := by nlinarith
  have := (lt_div_iff₀ hwpos).2 k
  linarith

end G1

/-! ## 4. The second glued map `⊕_{a₂}(u_B ∘ r, u_C)` -/

section G2

variable (u : chain3.X.S → S2) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₂ : ℂ}

/-- `(u_B ∘ r, u_C) ∘ inl = u_B ∘ R`. -/
lemma p1bw11_W2_inl : p1cgW2 u ∘ Sum.inl = p1cgCmp u 1 ∘ gwIso_R := by
  funext z
  change p1cgCmp u 1 (rotS ntFlip z) = p1cgCmp u 1 (gwIso_R z)
  rw [p1cg_R_eq_flip]

include hβ in
/-- **The far region of the second glued map**: there `∂̄(⊕_{a₂}(u_B ∘ r, u_C))(z) = 0` iff
`∂̄u_B(R z) = 0`. -/
theorem p1bw11_far2_iff {z : S2}
    (hz : z = -pt 2 ∨ 2 * Real.exp (-Real.pi * glLength a₂) < ‖φp z‖) :
    sphere3.dbar jStd (p1NGl β a₂ (p1cgW2 u)) z = 0 ↔
      sphere3.dbar jStd (p1cgCmp u 1) (gwIso_R z) = 0 := by
  rw [(p1bw6_dbar_far hβ a₂ (W := p1cgW2 u) hz).trans (p1nc_dbar_inl _ z)]
  exact p1bw8_dbar_comp_iff gwIso_R gwIso_R_holo (p1bw11_W2_inl u) z

variable (hR₂ : 4 < glLength a₂) (H : P1bw7Cmp 1 u) (hv : P1bw8Val u)

include hβ hR₂ H hv

/-- **The pieces of type `01` give `∂̄(⊕_{a₂}(u_B ∘ r, u_C)) = 0` off `-e₂`.** -/
theorem p1bw11_G2_of_pieces (hp : P1bw11Pieces01 β a₂ u) {z : S2} (hz : z ≠ -pt 2) :
    sphere3.dbar jStd (p1NGl β a₂ (p1cgW2 u)) z = 0 := by
  obtain ⟨w, rfl⟩ : ∃ w, z = nodeU_chart.symm w := ⟨_, (nodeSa_chi_symm_chi hz).symm⟩
  have hB₂ := Real.exp_pos (-Real.pi * glLength a₂)
  have hA₂ := Real.exp_pos (-2 * Real.pi * (glLength a₂ / 2 + 2))
  have hφ : ‖φp (nodeU_chart.symm w)‖ = 2 * ‖w‖ := g3_norm_phi_symm w
  by_cases hf : Real.exp (-Real.pi * glLength a₂) < ‖w‖
  · have hz' : nodeU_chart.symm w = -pt 2 ∨
        2 * Real.exp (-Real.pi * glLength a₂) < ‖φp (nodeU_chart.symm w)‖ := by
      right; rw [hφ]; linarith
    rw [p1bw11_far2_iff u hβ hz']
    refine hp.hB _ (fun h => hz (p1bw11_R_eq_pt2.1 h)) ?_
    rw [p1bw11_flip_R, hφ]; linarith
  by_cases hg : ‖w‖ < Real.exp (-2 * Real.pi * (glLength a₂ / 2 + 2))
  · have hr : ‖φp (nodeU_chart.symm w)‖ <
        2 * Real.exp (-2 * Real.pi * (glLength a₂ / 2 + 2)) := by rw [hφ]; linarith
    rw [p1bw8_ghost2_iff u hβ H hv hz hr]
    exact hp.hC _ (p1bw8_inv_far a₂ hz hr)
  · push Not at hf hg
    obtain ⟨x, hx, hxw⟩ := p1bw8_neck_w hR₂ hg hf
    rw [hxw]
    exact p1bw6_dbar_strip a₂ (s₀ := 1) (s₁ := glLength a₂ - 1)
      (fun x _ => p1bw8_ev2 u hv x) (fun x _ => p1bw8_g2 u hβ H hv x)
      (fun x hx ht => hp.F₂ x hx ht) x hx

/-- **`∂̄(⊕_{a₂}(u_B ∘ r, u_C)) = 0` off `-e₂` gives the pieces of `u_B`, `u_C`, `F₂`**, and `F₂`
is `C^∞` on the strip `(1, R₂ - 1) × ℝ`. -/
theorem p1bw11_pieces01_of_G2
    (hG : ∀ z : S2, z ≠ -pt 2 → sphere3.dbar jStd (p1NGl β a₂ (p1cgW2 u)) z = 0)
    (hAd : ∀ z : S2, z ≠ pt 2 → sphere3.dbar jStd (p1cgCmp u 0) z = 0) :
    P1bw11Pieces01 β a₂ u ∧
      ContDiffOn ℝ ∞ (p1bw6F β a₂ (p1cgW2 u)) {x : ℝ × ℝ | x.1 ∈ Ioo 1 (glLength a₂ - 1)} := by
  have hn : ∀ x : ℝ × ℝ, sphere3.dbar jStd (p1NGl β a₂ (p1cgW2 u))
      (nodeU_chart.symm (expPolar (x.1 + 1, x.2))) = 0 := fun x =>
    hG _ (nodeSa_chi_symm_ne _)
  refine ⟨⟨hAd, ?_, ?_, ?_⟩, ?_⟩
  · intro z hz hlo
    have hR : gwIso_R z ≠ -pt 2 := fun h => hz (p1bw11_R_eq_neg.1 h)
    have hz' : gwIso_R z = -pt 2 ∨
        2 * Real.exp (-Real.pi * glLength a₂) < ‖φp (gwIso_R z)‖ := by
      right; rwa [p1cg_R_eq_flip]
    have := (p1bw11_far2_iff u hβ hz').1 (hG _ hR)
    rwa [gwIso_R_R] at this
  · intro z hz
    obtain ⟨hy, hr⟩ := p1bw6_ghost_pt a₂ hz
    have e : g3Inv (nodeSa_c_ne_zero a₂) ((g3Inv (nodeSa_c_ne_zero a₂)).symm z) = z :=
      Diffeomorph.apply_symm_apply _ _
    have := (p1bw8_ghost2_iff u hβ H hv hy hr).1 (hG _ hy)
    rwa [e] at this
  · intro x hx _
    exact p1bw6_cr_of_dbar a₂ x (p1bw8_ev2 u hv x)
      ((p1bw8_g2 u hβ H hv x).differentiableAt (by norm_num)) (hn x)
  · exact p1bw6_contDiffOn_F a₂ (isOpen_Ioo.preimage continuous_fst)
      (fun x _ => p1bw8_ev2 u hv x)
      (fun x _ => (p1bw8_g2 u hβ H hv x).differentiableAt (by norm_num)) (fun x _ => hn x)

omit hR₂ in
/-- **The second glued map from far sets of constant size**: for `R₂ ≥ 6`, holomorphy of `u_B` at
`z ≠ e₂` with `‖φ(r z)‖ > 2 e^{-6π}`, of `u_C` at `z = -e₂` or `‖φ z‖ > 2 e^{-6π}`, and the
Cauchy–Riemann equation of `F₂` give `∂̄(⊕_{a₂}(u_B ∘ r, u_C)) = 0` off `-e₂`. -/
theorem p1bw11_G2_of_near (hR₂ : 6 ≤ glLength a₂)
    (hB6 : ∀ z : S2, z ≠ pt 2 → 2 * Real.exp (-6 * Real.pi) < ‖φp (rotS ntFlip z)‖ →
      sphere3.dbar jStd (p1cgCmp u 1) z = 0)
    (hC6 : ∀ z : S2, (z = -pt 2 ∨ 2 * Real.exp (-6 * Real.pi) < ‖φp z‖) →
      sphere3.dbar jStd (p1cgCmp u 2) z = 0)
    (hF₂ : ∀ x : ℝ × ℝ, x.1 ∈ Ioo 1 (glLength a₂ - 1) → x.2 ∈ Ioo (0 : ℝ) 1 →
      fderiv ℝ (p1bw6F β a₂ (p1cgW2 u)) x (1, 0) +
        p1ncJ0 (fderiv ℝ (p1bw6F β a₂ (p1cgW2 u)) x (0, 1)) = 0)
    {z : S2} (hz : z ≠ -pt 2) :
    sphere3.dbar jStd (p1NGl β a₂ (p1cgW2 u)) z = 0 := by
  obtain ⟨w, rfl⟩ : ∃ w, z = nodeU_chart.symm w := ⟨_, (nodeSa_chi_symm_chi hz).symm⟩
  have hπ := Real.pi_pos
  have h6 := Real.exp_pos (-6 * Real.pi)
  have h4 := Real.exp_pos (-4 * Real.pi)
  have hE₂ : Real.exp (-Real.pi * glLength a₂) ≤ Real.exp (-6 * Real.pi) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hG₂ : Real.exp (-2 * Real.pi * glLength a₂) <
      Real.exp (-2 * Real.pi * (glLength a₂ / 2 + 2)) := Real.exp_lt_exp.2 (by nlinarith)
  have h64 : Real.exp (-6 * Real.pi) < Real.exp (-4 * Real.pi) :=
    Real.exp_lt_exp.2 (by nlinarith)
  have hc4 : ‖nodeSa_c a₂‖ =
      Real.exp (-2 * Real.pi * glLength a₂) * Real.exp (-4 * Real.pi) := by
    rw [nodeSa_norm_c, ← Real.exp_add]; ring_nf
  have hφ : ‖φp (nodeU_chart.symm w)‖ = 2 * ‖w‖ := g3_norm_phi_symm w
  by_cases hf : Real.exp (-6 * Real.pi) < ‖w‖
  · have hz' : nodeU_chart.symm w = -pt 2 ∨
        2 * Real.exp (-Real.pi * glLength a₂) < ‖φp (nodeU_chart.symm w)‖ := by
      right; rw [hφ]; linarith
    rw [p1bw11_far2_iff u hβ hz']
    refine hB6 _ (fun h => hz (p1bw11_R_eq_pt2.1 h)) ?_
    rw [p1bw11_flip_R, hφ]; linarith
  push Not at hf
  by_cases hg : Real.exp (-2 * Real.pi * glLength a₂) < ‖w‖
  · obtain ⟨x, hx, hxw⟩ := p1bw8_neck_w' hg (lt_of_le_of_lt hf h64)
    rw [hxw]
    exact p1bw6_dbar_strip a₂ (s₀ := 1) (s₁ := glLength a₂ - 1)
      (fun x _ => p1bw8_ev2 u hv x) (fun x _ => p1bw8_g2 u hβ H hv x)
      (fun x hx ht => hF₂ x hx ht) x hx
  push Not at hg
  have hr : ‖φp (nodeU_chart.symm w)‖ <
      2 * Real.exp (-2 * Real.pi * (glLength a₂ / 2 + 2)) := by rw [hφ]; linarith
  rw [p1bw8_ghost2_iff u hβ H hv hz hr]
  apply hC6
  by_cases h0 : w = 0
  · left
    subst h0
    rw [nodeSa_chi_symm_zero, g3Inv_pt2]
  · right
    have hwpos : 0 < ‖w‖ := norm_pos_iff.2 h0
    rw [g3Inv_of _ hz (by rwa [nodeSa_chi_chi_symm]), nodeSa_chi_chi_symm, g3_norm_phi_symm,
      norm_div]
    have hEp := Real.exp_pos (-2 * Real.pi * glLength a₂)
    have k : Real.exp (-6 * Real.pi) * ‖w‖ < ‖nodeSa_c a₂‖ := by
      rw [hc4]; nlinarith
    have := (lt_div_iff₀ hwpos).2 k
    linarith

end G2

/-! ## 5. The glued maps of types `10` and `01` -/

section Gl

variable (u : chain3.X.S → S2) (β : ℝ → ℝ) {a₁ a₂ : ℂ}

/-- `∂̄G₁₀(inl y) = 0` iff `∂̄(⊕_{a₁}(u_A, u_B))(M_{c₁} y) = 0`. -/
theorem p1bw11_dbar10_inl (y : S2) :
    twoSpheres.dbar jStd (p1cgGl10 u β a₁) (Sum.inl y : S22) = 0 ↔
      sphere3.dbar jStd (p1NGl β a₁ (p1cgW1 u)) (p1cgSc a₁ y) = 0 := by
  have e2 : p1cgGl10 u β a₁ ∘ Sum.inl =
      p1NGl β a₁ (p1cgW1 u) ∘ sdlJ_scale (nodeSa_c a₁) (nodeSa_c_ne_zero a₁) := by
    funext z
    change p1cgGl10 u β a₁ (Sum.inl z) = _
    rw [p1cgGl10_inl]
    rfl
  exact (iff_of_eq (congrArg (fun T => T = 0) (p1nc_dbar_inl (p1cgGl10 u β a₁) y))).trans
    (p1bw8_dbar_comp_iff (sdlJ_scale _ (nodeSa_c_ne_zero a₁)) (sdlJ_scale_holo _) e2 y)

/-- `∂̄G₁₀(inr z) = ∂̄u_C(z)`. -/
theorem p1bw11_dbar10_inr (z : S2) :
    twoSpheres.dbar jStd (p1cgGl10 u β a₁) (Sum.inr z : S22) = sphere3.dbar jStd (p1cgCmp u 2) z :=
  p1nc_dbar_inr _ z

/-- `∂̄G₀₁(inl z) = ∂̄u_A(z)`. -/
theorem p1bw11_dbar01_inl (z : S2) :
    twoSpheres.dbar jStd (p1cgGl01 u β a₂) (Sum.inl z : S22) = sphere3.dbar jStd (p1cgCmp u 0) z :=
  p1nc_dbar_inl _ z

/-- `∂̄G₀₁(inr y) = 0` iff `∂̄(⊕_{a₂}(u_B ∘ r, u_C))(R y) = 0`. -/
theorem p1bw11_dbar01_inr (y : S2) :
    twoSpheres.dbar jStd (p1cgGl01 u β a₂) (Sum.inr y : S22) = 0 ↔
      sphere3.dbar jStd (p1NGl β a₂ (p1cgW2 u)) (gwIso_R y) = 0 := by
  exact (iff_of_eq (congrArg (fun T => T = 0) (p1nc_dbar_inr (p1cgGl01 u β a₂) y))).trans
    (p1bw8_dbar_comp_iff gwIso_R gwIso_R_holo (w := p1NGl β a₂ (p1cgW2 u)) rfl y)

/-- `M_{c}⁻¹ z ≠ e₂` for `z ≠ e₂`. -/
lemma p1bw11_sc_symm_ne (a : ℂ) {z : S2} (hz : z ≠ pt 2) :
    (sdlJ_scale (nodeSa_c a) (nodeSa_c_ne_zero a)).symm z ≠ pt 2 := by
  intro h
  apply hz
  have e : p1cgSc a ((sdlJ_scale (nodeSa_c a) (nodeSa_c_ne_zero a)).symm z) = z :=
    Diffeomorph.apply_symm_apply _ _
  rw [← e]
  exact (p1bw11_sc_eq_pt2 a).2 h

variable {u β} {hβ : IsCutoff β} (H : P1bw7Cmp 1 u) (hv : P1bw8Val u)

include hβ H hv

/-- **The pieces of type `10` give `∂̄G₁₀ = 0` off the nodal points.** -/
theorem p1bw11_dbar10_of_pieces (hR₁ : 4 < glLength a₁) (hp : P1bw11Pieces10 β a₁ u) :
    ∀ y : S22, y ≠ Sum.inl (pt 2) → y ≠ Sum.inr (pt 2) →
      twoSpheres.dbar jStd (p1cgGl10 u β a₁) y = 0 := by
  rintro (y | z) h1 h2
  · refine (p1bw11_dbar10_inl u β y).2 (p1bw11_G1_of_pieces u hβ hR₁ H hv hp ?_)
    exact fun e => h1 (by rw [(p1bw11_sc_eq_pt2 a₁).1 e])
  · rw [p1bw11_dbar10_inr]
    exact hp.hC z fun e => h2 (by rw [e])

/-- **`∂̄G₁₀ = 0` off the nodal points gives the pieces of type `10`**, and `F₁` is `C^∞` on the
strip `(1, R₁ - 1) × ℝ`. -/
theorem p1bw11_pieces10_of_dbar (hR₁ : 4 < glLength a₁)
    (h : ∀ y : S22, y ≠ Sum.inl (pt 2) → y ≠ Sum.inr (pt 2) →
      twoSpheres.dbar jStd (p1cgGl10 u β a₁) y = 0) :
    P1bw11Pieces10 β a₁ u ∧
      ContDiffOn ℝ ∞ (p1bw6F β a₁ (p1cgW1 u)) {x : ℝ × ℝ | x.1 ∈ Ioo 1 (glLength a₁ - 1)} := by
  refine p1bw11_pieces10_of_G1 u hβ hR₁ H hv (fun z hz => ?_) (fun z hz => ?_)
  · set y := (sdlJ_scale (nodeSa_c a₁) (nodeSa_c_ne_zero a₁)).symm z
    have e : p1cgSc a₁ y = z := Diffeomorph.apply_symm_apply _ _
    have hy : y ≠ pt 2 := p1bw11_sc_symm_ne a₁ hz
    rw [← e]
    exact (p1bw11_dbar10_inl u β y).1
      (h _ (fun e' => hy (Sum.inl.inj e')) Sum.inl_ne_inr)
  · rw [← p1bw11_dbar10_inr u β (a₁ := a₁)]
    exact h _ Sum.inr_ne_inl fun e' => hz (Sum.inr.inj e')

/-- **The glued map of type `10` from far sets of constant size**: for `R₁ ≥ 6`, holomorphy of
`u_A` at `z = -e₂` or `‖φ z‖ > 2 e^{-6π}`, of `u_B` at `z ≠ -e₂` with `‖φ z‖ > 2 e^{-6π}`, of
`u_C` at `z ≠ e₂`, and the Cauchy–Riemann equation of `F₁` give `∂̄G₁₀ = 0` off the nodal
points. -/
theorem p1bw11_dbar10_of_near (hR₁ : 6 ≤ glLength a₁)
    (hA6 : ∀ z : S2, (z = -pt 2 ∨ 2 * Real.exp (-6 * Real.pi) < ‖φp z‖) →
      sphere3.dbar jStd (p1cgCmp u 0) z = 0)
    (hB6 : ∀ z : S2, z ≠ -pt 2 → 2 * Real.exp (-6 * Real.pi) < ‖φp z‖ →
      sphere3.dbar jStd (p1cgCmp u 1) z = 0)
    (hC : ∀ z : S2, z ≠ pt 2 → sphere3.dbar jStd (p1cgCmp u 2) z = 0)
    (hF₁ : ∀ x : ℝ × ℝ, x.1 ∈ Ioo 1 (glLength a₁ - 1) → x.2 ∈ Ioo (0 : ℝ) 1 →
      fderiv ℝ (p1bw6F β a₁ (p1cgW1 u)) x (1, 0) +
        p1ncJ0 (fderiv ℝ (p1bw6F β a₁ (p1cgW1 u)) x (0, 1)) = 0) :
    ∀ y : S22, y ≠ Sum.inl (pt 2) → y ≠ Sum.inr (pt 2) →
      twoSpheres.dbar jStd (p1cgGl10 u β a₁) y = 0 := by
  rintro (y | z) h1 h2
  · refine (p1bw11_dbar10_inl u β y).2
      (p1bw11_G1_of_near u hβ H hv hR₁ hA6 hB6 hF₁ ?_)
    exact fun e => h1 (by rw [(p1bw11_sc_eq_pt2 a₁).1 e])
  · rw [p1bw11_dbar10_inr]
    exact hC z fun e => h2 (by rw [e])

/-- **The pieces of type `01` give `∂̄G₀₁ = 0` off the nodal points.** -/
theorem p1bw11_dbar01_of_pieces (hR₂ : 4 < glLength a₂) (hp : P1bw11Pieces01 β a₂ u) :
    ∀ y : S22, y ≠ Sum.inl (pt 2) → y ≠ Sum.inr (pt 2) →
      twoSpheres.dbar jStd (p1cgGl01 u β a₂) y = 0 := by
  rintro (z | y) h1 h2
  · rw [p1bw11_dbar01_inl]
    exact hp.hA z fun e => h1 (by rw [e])
  · refine (p1bw11_dbar01_inr u β y).2 (p1bw11_G2_of_pieces u hβ hR₂ H hv hp ?_)
    exact fun e => h2 (by rw [p1bw11_R_eq_neg.1 e])

/-- **`∂̄G₀₁ = 0` off the nodal points gives the pieces of type `01`**, and `F₂` is `C^∞` on the
strip `(1, R₂ - 1) × ℝ`. -/
theorem p1bw11_pieces01_of_dbar (hR₂ : 4 < glLength a₂)
    (h : ∀ y : S22, y ≠ Sum.inl (pt 2) → y ≠ Sum.inr (pt 2) →
      twoSpheres.dbar jStd (p1cgGl01 u β a₂) y = 0) :
    P1bw11Pieces01 β a₂ u ∧
      ContDiffOn ℝ ∞ (p1bw6F β a₂ (p1cgW2 u)) {x : ℝ × ℝ | x.1 ∈ Ioo 1 (glLength a₂ - 1)} := by
  refine p1bw11_pieces01_of_G2 u hβ hR₂ H hv (fun z hz => ?_) (fun z hz => ?_)
  · have hy : gwIso_R z ≠ pt 2 := fun e => hz (p1bw11_R_eq_pt2.1 e)
    have := (p1bw11_dbar01_inr u β (a₂ := a₂) (gwIso_R z)).1
      (h _ Sum.inr_ne_inl fun e' => hy (Sum.inr.inj e'))
    rwa [gwIso_R_R] at this
  · rw [← p1bw11_dbar01_inl u β (a₂ := a₂)]
    exact h _ (fun e' => hz (Sum.inl.inj e')) Sum.inl_ne_inr

/-- **The glued map of type `01` from far sets of constant size**: for `R₂ ≥ 6`, holomorphy of
`u_A` at `z ≠ e₂`, of `u_B` at `z ≠ e₂` with `‖φ(r z)‖ > 2 e^{-6π}`, of `u_C` at `z = -e₂` or
`‖φ z‖ > 2 e^{-6π}`, and the Cauchy–Riemann equation of `F₂` give `∂̄G₀₁ = 0` off the nodal
points. -/
theorem p1bw11_dbar01_of_near (hR₂ : 6 ≤ glLength a₂)
    (hA : ∀ z : S2, z ≠ pt 2 → sphere3.dbar jStd (p1cgCmp u 0) z = 0)
    (hB6 : ∀ z : S2, z ≠ pt 2 → 2 * Real.exp (-6 * Real.pi) < ‖φp (rotS ntFlip z)‖ →
      sphere3.dbar jStd (p1cgCmp u 1) z = 0)
    (hC6 : ∀ z : S2, (z = -pt 2 ∨ 2 * Real.exp (-6 * Real.pi) < ‖φp z‖) →
      sphere3.dbar jStd (p1cgCmp u 2) z = 0)
    (hF₂ : ∀ x : ℝ × ℝ, x.1 ∈ Ioo 1 (glLength a₂ - 1) → x.2 ∈ Ioo (0 : ℝ) 1 →
      fderiv ℝ (p1bw6F β a₂ (p1cgW2 u)) x (1, 0) +
        p1ncJ0 (fderiv ℝ (p1bw6F β a₂ (p1cgW2 u)) x (0, 1)) = 0) :
    ∀ y : S22, y ≠ Sum.inl (pt 2) → y ≠ Sum.inr (pt 2) →
      twoSpheres.dbar jStd (p1cgGl01 u β a₂) y = 0 := by
  rintro (z | y) h1 h2
  · rw [p1bw11_dbar01_inl]
    exact hA z fun e => h1 (by rw [e])
  · refine (p1bw11_dbar01_inr u β y).2 (p1bw11_G2_of_near u hβ H hv hR₂ hB6 hC6 hF₂ ?_)
    exact fun e => h2 (by rw [p1bw11_R_eq_neg.1 e])

end Gl

/-! ## 6. The nodal points -/

/-- **A closed subset of `S² ⊔ S²` containing every point off `inl e₂`, `inr e₂` is
everything**: the points `inl/inr χ⁻¹(e^{-2π(t + i/2)})` tend to the nodal points. -/
theorem p1bw11_closed_all {Z : Set S22} (hZ : IsClosed Z)
    (h : ∀ y : S22, y ≠ Sum.inl (pt 2) → y ≠ Sum.inr (pt 2) → y ∈ Z) (y : S22) : y ∈ Z := by
  have ht : Tendsto (fun t : ℝ => nodeU_chart.symm (expPolar (t, 1 / 2))) atTop
      (𝓝 (pt 2)) := by
    have := (nodeU_continuous_chart_symm.tendsto 0).comp nodeFib_tendsto_expPolar
    rwa [nodeSa_chi_symm_zero] at this
  have hne : ∀ t : ℝ, nodeU_chart.symm (expPolar (t, 1 / 2)) ≠ pt 2 := fun t =>
    p1bw9_polar_ne_pt2 _
  by_cases h1 : y = Sum.inl (pt 2)
  · subst h1
    refine hZ.mem_of_tendsto ((continuous_inl.tendsto _).comp ht)
      (Eventually.of_forall fun t => h _ (fun e => hne t (Sum.inl.inj e)) Sum.inl_ne_inr)
  by_cases h2 : y = Sum.inr (pt 2)
  · subst h2
    refine hZ.mem_of_tendsto ((continuous_inr.tendsto _).comp ht)
      (Eventually.of_forall fun t => h _ Sum.inr_ne_inl fun e => hne t (Sum.inr.inj e))
  exact h y h1 h2

/-! ## 7. The objects of types `10` and `01` -/

section Obj

variable {C : NTChart chain3 ntCentre3} {η : Section E2 chain3.X} (h : P1CornerAdm C η)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (κ : p1Conf3) {a₁ a₂ : ℂ}

/-- **At each point the object of type `10` is holomorphic iff the glued map is** (`M_κ` is a
holomorphic automorphism). -/
theorem p1bw11_obj10_iff (ha0 : a₁ ≠ 0) (ha : ‖a₁‖ < 1 / 2) (y : S22) :
    (p1CObj10 h hβ κ ha0 ha).dbar jStd y = 0 ↔
      twoSpheres.dbar jStd (p1cgGl10 (ntExp ntCentre3 C.L η) β a₁) y = 0 :=
  p1nc_dbar_aut_eq_zero_iff twoSpheres (p1MobAut κ) _ y

/-- **At each point the object of type `01` is holomorphic iff the glued map is.** -/
theorem p1bw11_obj01_iff (ha0 : a₂ ≠ 0) (ha : ‖a₂‖ < 1 / 2) (y : S22) :
    (p1CObj01 h hβ κ ha0 ha).dbar jStd y = 0 ↔
      twoSpheres.dbar jStd (p1cgGl01 (ntExp ntCentre3 C.L η) β a₂) y = 0 :=
  p1nc_dbar_aut_eq_zero_iff twoSpheres (p1MobAut κ) _ y

/-- **An object of type `10` with continuous `∂̄`, holomorphic off the nodal points, is
holomorphic.** -/
theorem p1bw11_obj10_dbar (ha0 : a₁ ≠ 0) (ha : ‖a₁‖ < 1 / 2)
    (hnn : ∀ y : S22, y ≠ Sum.inl (pt 2) → y ≠ Sum.inr (pt 2) →
      twoSpheres.dbar jStd (p1cgGl10 (ntExp ntCentre3 C.L η) β a₁) y = 0)
    (hc : IsContForm (p1CObj10 h hβ κ ha0 ha).u ((p1CObj10 h hβ κ ha0 ha).dbar jStd)) :
    (p1CObj10 h hβ κ ha0 ha).dbar jStd = 0 := by
  have hZ := nodeFib_isClosed_zero (p1CObj10 h hβ κ ha0 ha).continuous hc
  funext y
  exact p1bw11_closed_all hZ (fun y h1 h2 => (p1bw11_obj10_iff h hβ κ ha0 ha y).2
    (hnn y h1 h2)) y

/-- **An object of type `01` with continuous `∂̄`, holomorphic off the nodal points, is
holomorphic.** -/
theorem p1bw11_obj01_dbar (ha0 : a₂ ≠ 0) (ha : ‖a₂‖ < 1 / 2)
    (hnn : ∀ y : S22, y ≠ Sum.inl (pt 2) → y ≠ Sum.inr (pt 2) →
      twoSpheres.dbar jStd (p1cgGl01 (ntExp ntCentre3 C.L η) β a₂) y = 0)
    (hc : IsContForm (p1CObj01 h hβ κ ha0 ha).u ((p1CObj01 h hβ κ ha0 ha).dbar jStd)) :
    (p1CObj01 h hβ κ ha0 ha).dbar jStd = 0 := by
  have hZ := nodeFib_isClosed_zero (p1CObj01 h hβ κ ha0 ha).continuous hc
  funext y
  exact p1bw11_closed_all hZ (fun y h1 h2 => (p1bw11_obj01_iff h hβ κ ha0 ha y).2
    (hnn y h1 h2)) y

end Obj

/-! ## 8. The pieces on the far sets of `chain3` -/

section Far

variable {u : chain3.X.S → S2} {β : ℝ → ℝ}

/-- `∂̄u` at `comp v z` is `∂̄u_v` at `z`. -/
lemma p1bw11_dbar_cmp (u : chain3.X.S → S2) (v : Fin (chain3.k + 1)) (z : S2) :
    chain3.X.dbar jStd u (NTSph.comp chain3.k v z) = sphere3.dbar jStd (p1cgCmp u v) z :=
  ntFi_dbar_comp u v z

/-- **The pieces of type `10` give `∂̄u = 0` on the far set** of thresholds `2 e^{-πR₁}` and `0`. -/
theorem p1bw11_far10 {a₁ : ℂ} (hp : P1bw11Pieces10 β a₁ u) {y : chain3.X.S}
    (hy : P1bw9Far (2 * Real.exp (-Real.pi * glLength a₁)) 0 y) :
    chain3.X.dbar jStd u y = 0 := by
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp y
  rw [p1bw11_dbar_cmp]
  rcases p1bw9_fin3 v with rfl | rfl | rfl
  · exact hp.hA z ((p1bw9_far0 z).1 hy)
  · obtain ⟨h1, h2⟩ := (p1bw9_far1 z).1 hy
    refine hp.hB z ?_ h1
    rintro rfl
    rw [ntFlip_rotS_neg_pt2, p1ng_phi_pt2, norm_zero] at h2
    exact lt_irrefl _ h2
  · refine hp.hC z ?_
    rcases (p1bw9_far2 z).1 hy with h | h
    · rw [h]; exact (pt_ne_neg 2).symm
    · exact p1bw11_ne_pt2_of_pos le_rfl h

/-- **The pieces of type `01` give `∂̄u = 0` on the far set** of thresholds `0` and `2 e^{-πR₂}`. -/
theorem p1bw11_far01 {a₂ : ℂ} (hp : P1bw11Pieces01 β a₂ u) {y : chain3.X.S}
    (hy : P1bw9Far 0 (2 * Real.exp (-Real.pi * glLength a₂)) y) :
    chain3.X.dbar jStd u y = 0 := by
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp y
  rw [p1bw11_dbar_cmp]
  rcases p1bw9_fin3 v with rfl | rfl | rfl
  · refine hp.hA z ?_
    rcases (p1bw9_far0 z).1 hy with h | h
    · rw [h]; exact (pt_ne_neg 2).symm
    · exact p1bw11_ne_pt2_of_pos le_rfl h
  · obtain ⟨h1, h2⟩ := (p1bw9_far1 z).1 hy
    exact hp.hB z (p1bw11_ne_pt2_of_pos le_rfl h1) h2
  · exact hp.hC z ((p1bw9_far2 z).1 hy)

/-- **`∂̄u = 0` on the far set of thresholds `2 e^{-6π}` and `0` gives the data of
`p1bw11_dbar10_of_near`** for `u_A`, `u_B`, `u_C`. -/
theorem p1bw11_near10
    (hP : ∀ y, P1bw9Far (2 * Real.exp (-6 * Real.pi)) 0 y → chain3.X.dbar jStd u y = 0) :
    (∀ z : S2, (z = -pt 2 ∨ 2 * Real.exp (-6 * Real.pi) < ‖φp z‖) →
      sphere3.dbar jStd (p1cgCmp u 0) z = 0) ∧
    (∀ z : S2, z ≠ -pt 2 → 2 * Real.exp (-6 * Real.pi) < ‖φp z‖ →
      sphere3.dbar jStd (p1cgCmp u 1) z = 0) ∧
    (∀ z : S2, z ≠ pt 2 → sphere3.dbar jStd (p1cgCmp u 2) z = 0) := by
  have h6 := Real.exp_pos (-6 * Real.pi)
  refine ⟨fun z hz => ?_, fun z hz h => ?_, fun z hz => ?_⟩
  · rw [← p1bw11_dbar_cmp]; exact hP _ ((p1bw9_far0 z).2 hz)
  · rw [← p1bw11_dbar_cmp]
    refine hP _ ((p1bw9_far1 z).2 ⟨h, ?_⟩)
    have hz2 := p1bw11_ne_pt2_of_pos (by positivity) h
    rw [p1bw8_phi_flip hz hz2]
    exact div_pos (by norm_num) (by linarith)
  · rw [← p1bw11_dbar_cmp]
    refine hP _ ((p1bw9_far2 z).2 ?_)
    by_cases hz' : z = -pt 2
    · exact Or.inl hz'
    · exact Or.inr (p1bw11_phi_pos hz' hz)

/-- **`∂̄u = 0` on the far set of thresholds `0` and `2 e^{-6π}` gives the data of
`p1bw11_dbar01_of_near`** for `u_A`, `u_B`, `u_C`. -/
theorem p1bw11_near01
    (hP : ∀ y, P1bw9Far 0 (2 * Real.exp (-6 * Real.pi)) y → chain3.X.dbar jStd u y = 0) :
    (∀ z : S2, z ≠ pt 2 → sphere3.dbar jStd (p1cgCmp u 0) z = 0) ∧
    (∀ z : S2, z ≠ pt 2 → 2 * Real.exp (-6 * Real.pi) < ‖φp (rotS ntFlip z)‖ →
      sphere3.dbar jStd (p1cgCmp u 1) z = 0) ∧
    (∀ z : S2, (z = -pt 2 ∨ 2 * Real.exp (-6 * Real.pi) < ‖φp z‖) →
      sphere3.dbar jStd (p1cgCmp u 2) z = 0) := by
  have h6 := Real.exp_pos (-6 * Real.pi)
  refine ⟨fun z hz => ?_, fun z hz h => ?_, fun z hz => ?_⟩
  · rw [← p1bw11_dbar_cmp]
    refine hP _ ((p1bw9_far0 z).2 ?_)
    by_cases hz' : z = -pt 2
    · exact Or.inl hz'
    · exact Or.inr (p1bw11_phi_pos hz' hz)
  · rw [← p1bw11_dbar_cmp]
    refine hP _ ((p1bw9_far1 z).2 ⟨?_, h⟩)
    have hzn : z ≠ -pt 2 := by
      rintro rfl
      rw [ntFlip_rotS_neg_pt2, p1ng_phi_pt2, norm_zero] at h
      linarith
    exact p1bw11_phi_pos hzn hz
  · rw [← p1bw11_dbar_cmp]; exact hP _ ((p1bw9_far2 z).2 hz)

end Far

/-! ## 9. Satisfiability -/

/-- **The constant map `e₂`** has the pieces of types `10` and `01`, for every `β`, `a₁`, `a₂`. -/
theorem p1bw11_const_sat (β : ℝ → ℝ) (a₁ a₂ : ℂ) :
    P1bw11Pieces10 β a₁ (fun _ : chain3.X.S => (pt 2 : S2)) ∧
      P1bw11Pieces01 β a₂ (fun _ : chain3.X.S => (pt 2 : S2)) := by
  obtain ⟨-, -, hp⟩ := p1bw8_const_sat β a₁ a₂
  have hd : ∀ z : S2, sphere3.dbar jStd (fun _ : S2 => (pt 2 : S2)) z = 0 := fun z =>
    congrFun (p1nc_dbar_const (pt 2)) z
  exact ⟨⟨fun z _ => hd z, fun z _ _ => hd z, fun z _ => hd z, hp.F₁⟩,
    ⟨fun z _ => hd z, fun z _ _ => hd z, fun z _ => hd z, hp.F₂⟩⟩

end GWMemoir
