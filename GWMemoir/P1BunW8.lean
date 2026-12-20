import GWMemoir.P1BunW6
import GWMemoir.P1BunW7
import GWMemoir.P1CornerObj

/-!
# The glued map of type `11` of the corner charts is holomorphic iff its pieces are

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 4 and
Theorem 1.12 (p. 9): the zeros of the Cauchy–Riemann section on the corner charts, for the glued
map of type `11` of `GWMemoir.P1CornerGlueMap`,

  `G = p1cgGl11 u β a₁ a₂ = ⊕_{a₂}(⊕_{a₁}(u_A, u_B) ∘ M_{c₁}, u_C)`   on `S²`,

with `u : chain3 → S²`, `c_i = c(a_i)`, `R_i = R(a_i)`, `φ` the chart of `S²` at `e₂`,
`χ = σ₋₁`, `m_c : y ↦ χ⁻¹(c / χ(y))` (`g3Inv`), and the neck readings
`F₁ = p1bw6F β a₁ (u_A, u_B)`, `F₂ = p1bw6F β a₂ (u_B ∘ r, u_C)` of `GWMemoir.P1BunW6`.

The pieces (`P1bw8Pieces`) are:

* `u_A` is holomorphic at the points `z = -e₂` or `‖φ z‖ > 2 e^{-πR₁}`;
* `u_B` is holomorphic at the points `z ≠ -e₂` with `2 e^{-πR₁} < ‖φ z‖ < 2 e^{πR₂}`;
* `u_C` is holomorphic at the points `z = -e₂` or `‖φ z‖ > 2 e^{-πR₂}`;
* `∂_s F_i + J₀ ∂_t F_i = 0` on `(1, R_i - 1) × (0, 1)`.

The regularity `P1bw7Cmp 1 u` of `GWMemoir.P1BunW7` and the value conditions `P1bw8Val u` (the
ghosts avoid `-e₂`, and `u_A` does near `e₂`) hold for `u = exp_{c.fold}(η)` with the local
addition `p1NLoc` (`p1bw8_val_loc`).

## Main results

* `p1bw8_dbar_comp_iff`: for a holomorphic diffeomorphism `M` of `S²`,
  `∂̄(w ∘ M)(y) = 0 ↔ ∂̄w(M y) = 0`, with no regularity of `w`;
* `p1bw8_ev01`: on `‖φ‖ < 2` the map `G` is `⊕_{a₂}(u_B ∘ r, u_C)`; `p1bw8_dbar_10`: on the far
  region of `a₂` the equation `∂̄G = 0` is that of `⊕_{a₁}(u_A, u_B)` at `M_{c₁} y`;
* **`p1bw8_dbar_of_pieces`**: the pieces give `∂̄G = 0`;
* **`p1bw8_pieces_of_dbar`**: `∂̄G = 0` gives the pieces, and `F₁`, `F₂` are `C^∞` on the strips
  `(1, R_i - 1) × ℝ` (elliptic regularity, `p1bw6_contDiffOn_F`);
* **`p1bw8_dbar_mob`**: the object `p1CObj11` of type `11` is holomorphic iff `G` is;
  `p1bw8_obj_iff`: the object is holomorphic iff the pieces hold;
* **`p1bw8_pieces_of_near`**: for `R(a_i) ≥ 6`, the pieces on the far sets of fixed size
  `‖φ‖ > 2 e^{-6π}` (and `‖φ‖ < 2 e^{6π}` for `u_B`) with the Cauchy–Riemann equations of `F₁`,
  `F₂` give `P1bw8Pieces`; `p1bw8_phi_flip` (`‖φ(r z)‖ = 4 / ‖φ z‖`), `p1bw8_B_of_far`,
  `p1bw8_four_div`;
* `p1bw8_val_loc`, `p1bw8_const_sat`, `p1bw8_par_sat`, `p1bw8_sat`: the hypotheses are satisfiable.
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

/-! ## 1. `∂̄` through a holomorphic diffeomorphism -/

/-- `∂̄` vanishes at a point where the map is not differentiable. -/
lemma p1bw8_dbar_of_not {w : S2 → S2} {y : S2}
    (h : ¬ MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) w y) : sphere3.dbar jStd w y = 0 := by
  have hT : sphere3.Tu (E := E2) w y = 0 := by
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w y = 0
    exact mfderiv_zero_of_not_mdifferentiableAt h
  unfold NodalSurface.dbar
  rw [hT]
  ext v
  simp

/-- **`∂̄(w ∘ M)(y) = 0 ↔ ∂̄w(M y) = 0`** for a holomorphic diffeomorphism `M` of `S²`, with no
regularity of `w` (where `w` is not differentiable at `M y`, neither is `w ∘ M` at `y`). -/
theorem p1bw8_dbar_comp_iff (M : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞)
    (hM : ∀ y, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) M y).comp (jStdMap y) =
      (jStdMap (M y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) M y))
    {w v : S2 → S2} (hv : v = w ∘ M) (y : S2) :
    sphere3.dbar jStd v y = 0 ↔ sphere3.dbar jStd w (M y) = 0 := by
  subst hv
  by_cases hw : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) w (M y)
  · rw [nb_dbar_comp_holo M hM rfl hw]
    constructor
    · intro h
      ext1 v
      obtain ⟨u, hu⟩ := g3_mfderiv_surj M (M y) v
      rw [M.symm_apply_apply] at hu
      have := congrArg (fun T : E2 →L[ℝ] E2 => T u) h
      rw [← hu]
      exact this
    · intro h
      ext1 v
      exact congrArg (fun T : E2 →L[ℝ] E2 => T (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) M y v)) h
  · have hw' : ¬ MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (w ∘ M) y := by
      intro hc
      apply hw
      have hs : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) M.symm (M y) :=
        M.symm.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
      have hc' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (w ∘ M) (M.symm (M y)) := by
        rwa [M.symm_apply_apply]
      have e : (w ∘ M) ∘ M.symm = w := funext fun z => by simp
      rw [← e]
      exact hc'.comp (M y) hs
    rw [p1bw8_dbar_of_not hw', p1bw8_dbar_of_not hw]

/-! ## 2. Real inequalities -/

/-- `‖c(a)‖ = e^{-2π(R/2 + 2)} e^{-πR}`. -/
lemma p1bw8_c_split (a : ℂ) : ‖nodeSa_c a‖ =
    Real.exp (-2 * Real.pi * (glLength a / 2 + 2)) * Real.exp (-Real.pi * glLength a) := by
  rw [nodeSa_norm_c, ← Real.exp_add]; ring_nf

lemma p1bw8_w_lt {x : ℝ × ℝ} (hx : 1 < x.1) : ‖expPolar (x.1 + 1, x.2)‖ < 1 / 2 := by
  rw [norm_expPolar]
  have h2 : Real.exp (-2 * Real.pi * (x.1 + 1)) < Real.exp (-1) :=
    Real.exp_lt_exp.2 (by nlinarith [Real.pi_gt_three])
  linarith [Real.exp_neg_one_lt_half]

lemma p1bw8_exp_lt_one {R : ℝ} (hR : 4 < R) : Real.exp (-Real.pi * R) < 1 :=
  Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])

lemma p1bw8_exp2_lt_one {R : ℝ} (hR : 4 < R) :
    Real.exp (-2 * Real.pi * (R / 2 + 2)) < 1 :=
  Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])

/-- **The points of the neck**: if `e^{-2π(R/2 + 2)} ≤ ‖w‖ ≤ e^{-πR}` and `4 < R`, then
`w = e^{-2π(x₁ + 1 + i x₂)}` with `1 < x₁ < R - 1`. -/
lemma p1bw8_neck_w {R : ℝ} (hR : 4 < R) {w : ℂ}
    (h1 : Real.exp (-2 * Real.pi * (R / 2 + 2)) ≤ ‖w‖) (h2 : ‖w‖ ≤ Real.exp (-Real.pi * R)) :
    ∃ x : ℝ × ℝ, x.1 ∈ Ioo 1 (R - 1) ∧ w = expPolar (x.1 + 1, x.2) := by
  have hw0 : w ≠ 0 := by
    intro h; rw [h, norm_zero] at h1; linarith [Real.exp_pos (-2 * Real.pi * (R / 2 + 2))]
  obtain ⟨p, hp, -⟩ := exists_expPolar_eq hw0
  have hn := norm_expPolar p
  rw [hp] at hn
  rw [hn] at h1 h2
  have k1 := Real.exp_le_exp.1 h1
  have k2 := Real.exp_le_exp.1 h2
  have hπ := Real.pi_pos
  refine ⟨(p.1 - 1, p.2), ⟨?_, ?_⟩, ?_⟩
  · change 1 < p.1 - 1
    nlinarith
  · change p.1 - 1 < R - 1
    nlinarith
  · change w = expPolar (p.1 - 1 + 1, p.2)
    rw [sub_add_cancel, ← hp]

/-! ## 3. The Möbius map `m_c` on the ghost region -/

/-- `m_c(y) ≠ e₂` for `y ≠ -e₂`. -/
lemma p1bw8_inv_ne_pt2 (a : ℂ) {y : S2} (hy : y ≠ -pt 2) :
    g3Inv (nodeSa_c_ne_zero a) y ≠ pt 2 := by
  by_cases h0 : nodeU_chart y = 0
  · rw [(nodeSa_chi_eq_zero_iff hy).1 h0, g3Inv_pt2]
    exact (pt_ne_neg 2).symm
  · rw [g3Inv_of _ hy h0]
    exact p1bw7_chi_ne_pt2 (div_ne_zero (nodeSa_c_ne_zero a) h0)

/-- **The ghost region goes to the far region of the second sphere**: for `y ≠ -e₂` with
`‖φ y‖ < 2 e^{-2π(R/2 + 2)}`, `m_c y = -e₂` or `‖φ(m_c y)‖ > 2 e^{-πR}`. -/
lemma p1bw8_inv_far (a : ℂ) {y : S2} (hy : y ≠ -pt 2)
    (hr : ‖φp y‖ < 2 * Real.exp (-2 * Real.pi * (glLength a / 2 + 2))) :
    g3Inv (nodeSa_c_ne_zero a) y = -pt 2 ∨
      2 * Real.exp (-Real.pi * glLength a) < ‖φp (g3Inv (nodeSa_c_ne_zero a) y)‖ := by
  by_cases h0 : nodeU_chart y = 0
  · left; rw [(nodeSa_chi_eq_zero_iff hy).1 h0, g3Inv_pt2]
  · right
    rw [g3Inv_of _ hy h0, g3_norm_phi_symm, norm_div, p1bw8_c_split]
    have hn : 0 < ‖nodeU_chart y‖ := norm_pos_iff.2 h0
    have hχ : ‖nodeU_chart y‖ < Real.exp (-2 * Real.pi * (glLength a / 2 + 2)) := by
      rw [g3_norm_chi hy]; linarith
    have hB := Real.exp_pos (-Real.pi * glLength a)
    have k : Real.exp (-Real.pi * glLength a) * ‖nodeU_chart y‖ <
        Real.exp (-2 * Real.pi * (glLength a / 2 + 2)) * Real.exp (-Real.pi * glLength a) := by
      nlinarith
    have := (lt_div_iff₀ hn).2 k
    linarith

/-! ## 4. The value conditions and the pieces -/

/-- **The value conditions** on `u : chain3 → S²`: the ghosts `u_B`, `u_C` avoid `-e₂`, and
`u_A` does on `‖φ‖ < 1`. -/
structure P1bw8Val (u : chain3.X.S → S2) : Prop where
  main : ∀ z : S2, z ≠ -pt 2 → ‖φp z‖ < 1 → p1cgCmp u 0 z ≠ -pt 2
  gB : ∀ z : S2, p1cgCmp u 1 z ≠ -pt 2
  gC : ∀ z : S2, p1cgCmp u 2 z ≠ -pt 2

/-- **The pieces of the glued map of type `11`**: `u_A`, `u_B`, `u_C` are holomorphic on their
far regions, and the neck readings `F₁`, `F₂` satisfy the Cauchy–Riemann equation on
`(1, R_i - 1) × (0, 1)`. -/
structure P1bw8Pieces (β : ℝ → ℝ) (a₁ a₂ : ℂ) (u : chain3.X.S → S2) : Prop where
  hA : ∀ z : S2, (z = -pt 2 ∨ 2 * Real.exp (-Real.pi * glLength a₁) < ‖φp z‖) →
    sphere3.dbar jStd (p1cgCmp u 0) z = 0
  hB : ∀ z : S2, z ≠ -pt 2 → 2 * Real.exp (-Real.pi * glLength a₁) < ‖φp z‖ →
    ‖φp z‖ < 2 * Real.exp (Real.pi * glLength a₂) → sphere3.dbar jStd (p1cgCmp u 1) z = 0
  hC : ∀ z : S2, (z = -pt 2 ∨ 2 * Real.exp (-Real.pi * glLength a₂) < ‖φp z‖) →
    sphere3.dbar jStd (p1cgCmp u 2) z = 0
  F₁ : ∀ x : ℝ × ℝ, x.1 ∈ Ioo 1 (glLength a₁ - 1) → x.2 ∈ Ioo (0 : ℝ) 1 →
    fderiv ℝ (p1bw6F β a₁ (p1cgW1 u)) x (1, 0) +
      p1ncJ0 (fderiv ℝ (p1bw6F β a₁ (p1cgW1 u)) x (0, 1)) = 0
  F₂ : ∀ x : ℝ × ℝ, x.1 ∈ Ioo 1 (glLength a₂ - 1) → x.2 ∈ Ioo (0 : ℝ) 1 →
    fderiv ℝ (p1bw6F β a₂ (p1cgW2 u)) x (1, 0) +
      p1ncJ0 (fderiv ℝ (p1bw6F β a₂ (p1cgW2 u)) x (0, 1)) = 0

/-! ## 5. The regions of the glued map of type `11` -/

section Regions

variable (u : chain3.X.S → S2) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₁ a₂ : ℂ}

include hβ

/-- **Near `‖φ‖ < 2` the map of type `11` is `⊕_{a₂}(u_B ∘ r, u_C)`.** -/
theorem p1bw8_ev01 (ha0₁ : a₁ ≠ 0) (ha₁ : ‖a₁‖ < 1 / 2) (hv : P1bw8Val u) {y : S2}
    (hy : y ≠ -pt 2) (h : ‖φp y‖ < 2) :
    p1cgGl11 u β a₁ a₂ =ᶠ[𝓝 y] p1NGl β a₂ (p1cgW2 u) := by
  filter_upwards [(p1ng_isOpen_disc 2).mem_nhds
    (show y ∈ {y : S2 | y ≠ -pt 2 ∧ ‖φp y‖ < 2} from ⟨hy, h⟩)] with y' hy'
  have h1 : ‖nodeU_chart y'‖ ≤ 1 := by rw [g3_norm_chi hy'.1]; linarith [hy'.2]
  exact p1cg_gl_congr a₂ (p1cg10_inner u hβ ha0₁ ha₁ hy'.1 h1 (hv.gB _)) fun _ => rfl

/-- **On the far region of `a₂`**, `∂̄G(y) = 0` iff `∂̄(⊕_{a₁}(u_A, u_B))(M_{c₁} y) = 0`. -/
theorem p1bw8_dbar_10 {y : S2}
    (h : y = -pt 2 ∨ 2 * Real.exp (-Real.pi * glLength a₂) < ‖φp y‖) :
    sphere3.dbar jStd (p1cgGl11 u β a₁ a₂) y = 0 ↔
      sphere3.dbar jStd (p1NGl β a₁ (p1cgW1 u)) (p1cgSc a₁ y) = 0 := by
  have e1 := (p1bw6_dbar_far hβ a₂ (W := p1cgGl10 u β a₁) h).trans (p1nc_dbar_inl _ y)
  rw [show sphere3.dbar jStd (p1cgGl11 u β a₁ a₂) y = _ from e1]
  have e2 : (fun z => p1cgGl10 u β a₁ (Sum.inl z)) =
      p1NGl β a₁ (p1cgW1 u) ∘ sdlJ_scale (nodeSa_c a₁) (nodeSa_c_ne_zero a₁) := by
    funext z
    rw [p1cgGl10_inl]
    rfl
  exact p1bw8_dbar_comp_iff (sdlJ_scale _ (nodeSa_c_ne_zero a₁)) (sdlJ_scale_holo _) e2 y

/-- At `-e₂`: `∂̄G(-e₂) = 0` iff `∂̄u_A(-e₂) = 0`. -/
theorem p1bw8_neg_iff :
    sphere3.dbar jStd (p1cgGl11 u β a₁ a₂) (-pt 2) = 0 ↔
      sphere3.dbar jStd (p1cgCmp u 0) (-pt 2) = 0 := by
  rw [p1bw8_dbar_10 u hβ (Or.inl rfl), p1cgSc_neg]
  have e := (p1bw6_dbar_far hβ a₁ (W := p1cgW1 u) (Or.inl rfl)).trans (p1nc_dbar_inl _ (-pt 2))
  exact iff_of_eq (congrArg (fun T => T = 0) e)

/-- **The first glued map at `χ⁻¹(w)`** read through `M_{c₁}`: for
`e^{-πR₂} ‖c₁‖ < ‖w‖`, `∂̄G(χ⁻¹(w / c₁)) = 0 ↔ ∂̄(⊕_{a₁}(u_A, u_B))(χ⁻¹ w) = 0`. -/
theorem p1bw8_iff1 {w : ℂ}
    (hw : Real.exp (-Real.pi * glLength a₂) * ‖nodeSa_c a₁‖ < ‖w‖) :
    sphere3.dbar jStd (p1cgGl11 u β a₁ a₂) (nodeU_chart.symm (w / nodeSa_c a₁)) = 0 ↔
      sphere3.dbar jStd (p1NGl β a₁ (p1cgW1 u)) (nodeU_chart.symm w) = 0 := by
  have hc := nodeSa_c_ne_zero a₁
  have hcn : 0 < ‖nodeSa_c a₁‖ := norm_pos_iff.2 hc
  have hfar : nodeU_chart.symm (w / nodeSa_c a₁) = -pt 2 ∨
      2 * Real.exp (-Real.pi * glLength a₂) < ‖φp (nodeU_chart.symm (w / nodeSa_c a₁))‖ := by
    right
    rw [g3_norm_phi_symm, norm_div]
    have := (lt_div_iff₀ hcn).2 hw
    linarith
  have e : nodeSa_c a₁ * (w / nodeSa_c a₁) = w := by field_simp
  rw [p1bw8_dbar_10 u hβ hfar, p1cgSc_chi, e]

/-- **The far region of the first sphere**: there `∂̄(⊕_{a₁}(u_A, u_B)) = ∂̄u_A`. -/
theorem p1bw8_far1 {z : S2}
    (hz : z = -pt 2 ∨ 2 * Real.exp (-Real.pi * glLength a₁) < ‖φp z‖) :
    sphere3.dbar jStd (p1NGl β a₁ (p1cgW1 u)) z = sphere3.dbar jStd (p1cgCmp u 0) z :=
  (p1bw6_dbar_far hβ a₁ (W := p1cgW1 u) hz).trans (p1nc_dbar_inl _ z)

/-- **The ghost region of the first node**: for `w ≠ 0`, `‖w‖ < e^{-2π(R₁/2 + 2)}`,
`∂̄(⊕_{a₁}(u_A, u_B))(χ⁻¹ w) = 0 ↔ ∂̄u_B(χ⁻¹(c₁ / w)) = 0`. -/
theorem p1bw8_ghost1_iff (H : P1bw7Cmp 1 u) (hv : P1bw8Val u) {w : ℂ} (hw0 : w ≠ 0)
    (hr : ‖w‖ < Real.exp (-2 * Real.pi * (glLength a₁ / 2 + 2))) :
    sphere3.dbar jStd (p1NGl β a₁ (p1cgW1 u)) (nodeU_chart.symm w) = 0 ↔
      sphere3.dbar jStd (p1cgCmp u 1) (nodeU_chart.symm (nodeSa_c a₁ / w)) = 0 := by
  have hy := nodeSa_chi_symm_ne w
  have hm : g3Inv (nodeSa_c_ne_zero a₁) (nodeU_chart.symm w) =
      nodeU_chart.symm (nodeSa_c a₁ / w) := by
    rw [g3Inv_of _ hy (by rwa [nodeSa_chi_chi_symm]), nodeSa_chi_chi_symm]
  have hq : nodeSa_c a₁ / w ≠ 0 := div_ne_zero (nodeSa_c_ne_zero a₁) hw0
  have hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1cgW1 u ∘ Sum.inr)
      (g3Inv (nodeSa_c_ne_zero a₁) (nodeU_chart.symm w)) := by
    rw [hm]
    exact (H.cmp1 _ (p1bw7_chi_ne_pt2 hq) (nodeSa_chi_symm_ne _)).mdifferentiableAt one_ne_zero
  have hr' : ‖φp (nodeU_chart.symm w)‖ <
      2 * Real.exp (-2 * Real.pi * (glLength a₁ / 2 + 2)) := by
    rw [g3_norm_phi_symm]; linarith
  rw [p1bw6_dbar_ghost_iff hβ a₁ hy hr' (Eventually.of_forall fun _ => hv.gB _) hd, hm]
  exact iff_of_eq (congrArg (fun T => T = 0)
    (p1nc_dbar_inr (p1cgW1 u) (nodeU_chart.symm (nodeSa_c a₁ / w))))

/-- **The ghost region of the second node**: for `y ≠ -e₂`, `‖φ y‖ < 2 e^{-2π(R₂/2 + 2)}`,
`∂̄(⊕_{a₂}(u_B ∘ r, u_C))(y) = 0 ↔ ∂̄u_C(m_{c₂} y) = 0`. -/
theorem p1bw8_ghost2_iff (H : P1bw7Cmp 1 u) (hv : P1bw8Val u) {y : S2} (hy : y ≠ -pt 2)
    (hr : ‖φp y‖ < 2 * Real.exp (-2 * Real.pi * (glLength a₂ / 2 + 2))) :
    sphere3.dbar jStd (p1NGl β a₂ (p1cgW2 u)) y = 0 ↔
      sphere3.dbar jStd (p1cgCmp u 2) (g3Inv (nodeSa_c_ne_zero a₂) y) = 0 := by
  have hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1cgW2 u ∘ Sum.inr)
      (g3Inv (nodeSa_c_ne_zero a₂) y) :=
    (H.cmp2 _ (p1bw8_inv_ne_pt2 a₂ hy)).mdifferentiableAt one_ne_zero
  rw [p1bw6_dbar_ghost_iff hβ a₂ (W := p1cgW2 u) hy hr
    (Eventually.of_forall fun _ => hv.gC _) hd]
  exact iff_of_eq (congrArg (fun T => T = 0)
    (p1nc_dbar_inr (p1cgW2 u) (g3Inv (nodeSa_c_ne_zero a₂) y)))

omit hβ in
/-- The first glued map is `φ⁻¹ ∘ H₁` near the points of the first neck. -/
theorem p1bw8_ev1 (hv : P1bw8Val u) {x : ℝ × ℝ} (hx : 1 < x.1) :
    p1NGl β a₁ (p1cgW1 u) =ᶠ[𝓝 (nodeU_chart.symm (expPolar (x.1 + 1, x.2)))]
      (φp).symm ∘ p1bw6H β a₁ (p1cgW1 u) := by
  have hy := nodeSa_chi_symm_ne (expPolar (x.1 + 1, x.2))
  have hr : ‖φp (nodeU_chart.symm (expPolar (x.1 + 1, x.2)))‖ < 1 := by
    rw [g3_norm_phi_symm]; linarith [p1bw8_w_lt hx]
  refine p1bw6_gl_mid_ev a₁ hy ?_
  filter_upwards [(p1ng_isOpen_disc 1).mem_nhds
    (show _ ∈ {y : S2 | y ≠ -pt 2 ∧ ‖φp y‖ < 1} from ⟨hy, hr⟩)] with y' hy'
  exact hv.main y' hy'.1 hy'.2

omit hβ in
/-- The second glued map is `φ⁻¹ ∘ H₂` near the points of the second neck. -/
theorem p1bw8_ev2 (hv : P1bw8Val u) (x : ℝ × ℝ) :
    p1NGl β a₂ (p1cgW2 u) =ᶠ[𝓝 (nodeU_chart.symm (expPolar (x.1 + 1, x.2)))]
      (φp).symm ∘ p1bw6H β a₂ (p1cgW2 u) :=
  p1bw6_gl_mid_ev a₂ (nodeSa_chi_symm_ne _) (Eventually.of_forall fun _ => hv.gB _)

/-- `g₁` is `C¹` at the points of the first neck. -/
theorem p1bw8_g1 (H : P1bw7Cmp 1 u) (hv : P1bw8Val u) {x : ℝ × ℝ} (hx : 1 < x.1) :
    ContDiffAt ℝ 1 (p1bw6g β a₁ (p1cgW1 u)) (expPolar (x.1 + 1, x.2)) := by
  have hw0 := expPolar_ne_zero (x.1 + 1, x.2)
  refine p1bw6_contDiffAt_g hβ a₁ (by simp) hw0 (H.W1_inl _ hw0 ?_)
    (H.W1_inr _ (div_ne_zero (nodeSa_c_ne_zero a₁) hw0) (hv.gB _))
  exact hv.main _ (nodeSa_chi_symm_ne _) (by rw [g3_norm_phi_symm]; linarith [p1bw8_w_lt hx])

/-- `g₂` is `C¹` at every point `e^{-2π(x₁ + 1 + i x₂)}`. -/
theorem p1bw8_g2 (H : P1bw7Cmp 1 u) (hv : P1bw8Val u) (x : ℝ × ℝ) :
    ContDiffAt ℝ 1 (p1bw6g β a₂ (p1cgW2 u)) (expPolar (x.1 + 1, x.2)) := by
  have hw0 := expPolar_ne_zero (x.1 + 1, x.2)
  exact p1bw6_contDiffAt_g hβ a₂ (by simp) hw0 (H.W2_inl _ hw0 (hv.gB _))
    (H.W2_inr _ (div_ne_zero (nodeSa_c_ne_zero a₂) hw0) (hv.gC _))

end Regions

/-! ## 6. The glued map is holomorphic iff its pieces are -/

section Main

variable (u : chain3.X.S → S2) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₁ a₂ : ℂ}
  (ha0₁ : a₁ ≠ 0) (ha₁ : ‖a₁‖ < 1 / 2) (hR₁ : 4 < glLength a₁) (hR₂ : 4 < glLength a₂)
  (H : P1bw7Cmp 1 u) (hv : P1bw8Val u)

include hβ ha0₁ ha₁ hR₁ hR₂ H hv

/-- **The pieces give a holomorphic glued map of type `11`.** -/
theorem p1bw8_dbar_of_pieces (hp : P1bw8Pieces β a₁ a₂ u) :
    sphere3.dbar jStd (p1cgGl11 u β a₁ a₂) = 0 := by
  funext y
  change sphere3.dbar jStd (p1cgGl11 u β a₁ a₂) y = 0
  rcases eq_or_ne y (-pt 2) with rfl | hy
  · exact (p1bw8_neg_iff u hβ).2 (hp.hA _ (Or.inl rfl))
  obtain ⟨w, rfl⟩ : ∃ w, y = nodeU_chart.symm w := ⟨_, (nodeSa_chi_symm_chi hy).symm⟩
  have hc := nodeSa_c_ne_zero a₁
  have hcn : 0 < ‖nodeSa_c a₁‖ := norm_pos_iff.2 hc
  have hA₁ := Real.exp_pos (-2 * Real.pi * (glLength a₁ / 2 + 2))
  have hB₁ := Real.exp_pos (-Real.pi * glLength a₁)
  have hB₂ := Real.exp_pos (-Real.pi * glLength a₂)
  by_cases h2 : Real.exp (-Real.pi * glLength a₂) < ‖w‖
  · -- the far region of `a₂`: the first glued map at `M_{c₁}(χ⁻¹ w)`
    have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at h2; linarith
    obtain ⟨w', hw'⟩ : ∃ w', w' = nodeSa_c a₁ * w := ⟨_, rfl⟩
    have hw'0 : w' ≠ 0 := by rw [hw']; exact mul_ne_zero hc hw0
    have hn' : ‖w'‖ = ‖nodeSa_c a₁‖ * ‖w‖ := by rw [hw', norm_mul]
    have ew : w = w' / nodeSa_c a₁ := by rw [hw']; field_simp
    rw [ew, p1bw8_iff1 u hβ (by rw [hn']; nlinarith)]
    by_cases hf : Real.exp (-Real.pi * glLength a₁) < ‖w'‖
    · have hz : nodeU_chart.symm w' = -pt 2 ∨
          2 * Real.exp (-Real.pi * glLength a₁) < ‖φp (nodeU_chart.symm w')‖ := by
        right; rw [g3_norm_phi_symm]; linarith
      rw [p1bw8_far1 u hβ hz]
      exact hp.hA _ hz
    by_cases hg : ‖w'‖ < Real.exp (-2 * Real.pi * (glLength a₁ / 2 + 2))
    · rw [p1bw8_ghost1_iff u hβ H hv hw'0 hg]
      have hpos : 0 < ‖w'‖ := norm_pos_iff.2 hw'0
      have e : nodeSa_c a₁ / w' = w⁻¹ := by rw [hw']; field_simp
      refine hp.hB _ (nodeSa_chi_symm_ne _) ?_ ?_
      · rw [g3_norm_phi_symm, norm_div, p1bw8_c_split]
        have k : Real.exp (-Real.pi * glLength a₁) * ‖w'‖ <
            Real.exp (-2 * Real.pi * (glLength a₁ / 2 + 2)) *
              Real.exp (-Real.pi * glLength a₁) := by nlinarith
        have := (lt_div_iff₀ hpos).2 k
        linarith
      · rw [g3_norm_phi_symm, e, norm_inv]
        have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
        have ee : Real.exp (Real.pi * glLength a₂) =
            (Real.exp (-Real.pi * glLength a₂))⁻¹ := by
          rw [← Real.exp_neg]; ring_nf
        rw [ee]
        have := (inv_lt_inv₀ hwpos hB₂).2 h2
        linarith
    · push Not at hf hg
      obtain ⟨x, hx, hxw⟩ := p1bw8_neck_w hR₁ hg hf
      rw [hxw]
      exact p1bw6_dbar_strip a₁ (s₀ := 1) (s₁ := glLength a₁ - 1)
        (fun x hx => p1bw8_ev1 u hv hx.1) (fun x hx => p1bw8_g1 u hβ H hv hx.1)
        (fun x hx ht => hp.F₁ x hx ht) x hx
  · -- `‖χ‖ ≤ e^{-πR₂}`: the second glued map
    push Not at h2
    have hφ : ‖φp (nodeU_chart.symm w)‖ = 2 * ‖w‖ := g3_norm_phi_symm w
    have hlt := p1bw8_exp_lt_one hR₂
    rw [g3_dbar_congr (p1bw8_ev01 u hβ ha0₁ ha₁ hv hy (by rw [hφ]; linarith))]
    by_cases hg : ‖w‖ < Real.exp (-2 * Real.pi * (glLength a₂ / 2 + 2))
    · have hr : ‖φp (nodeU_chart.symm w)‖ <
          2 * Real.exp (-2 * Real.pi * (glLength a₂ / 2 + 2)) := by rw [hφ]; linarith
      rw [p1bw8_ghost2_iff u hβ H hv hy hr]
      exact hp.hC _ (p1bw8_inv_far a₂ hy hr)
    · push Not at hg
      obtain ⟨x, hx, hxw⟩ := p1bw8_neck_w hR₂ hg h2
      rw [hxw]
      exact p1bw6_dbar_strip a₂ (s₀ := 1) (s₁ := glLength a₂ - 1)
        (fun x _ => p1bw8_ev2 u hv x) (fun x _ => p1bw8_g2 u hβ H hv x)
        (fun x hx ht => hp.F₂ x hx ht) x hx

/-- **A holomorphic glued map of type `11` has holomorphic pieces**, and its neck readings
`F₁`, `F₂` are `C^∞` on the strips `(1, R_i - 1) × ℝ`. -/
theorem p1bw8_pieces_of_dbar (h : sphere3.dbar jStd (p1cgGl11 u β a₁ a₂) = 0) :
    P1bw8Pieces β a₁ a₂ u ∧
      ContDiffOn ℝ ∞ (p1bw6F β a₁ (p1cgW1 u)) {x : ℝ × ℝ | x.1 ∈ Ioo 1 (glLength a₁ - 1)} ∧
      ContDiffOn ℝ ∞ (p1bw6F β a₂ (p1cgW2 u)) {x : ℝ × ℝ | x.1 ∈ Ioo 1 (glLength a₂ - 1)} := by
  have hG : ∀ y, sphere3.dbar jStd (p1cgGl11 u β a₁ a₂) y = 0 := fun y => congrFun h y
  have hc := nodeSa_c_ne_zero a₁
  have hcn : 0 < ‖nodeSa_c a₁‖ := norm_pos_iff.2 hc
  have hA₁ := Real.exp_pos (-2 * Real.pi * (glLength a₁ / 2 + 2))
  have hB₁ := Real.exp_pos (-Real.pi * glLength a₁)
  have hB₂ := Real.exp_pos (-Real.pi * glLength a₂)
  have hA₁1 := p1bw8_exp2_lt_one hR₁
  have hB₂1 := p1bw8_exp_lt_one hR₂
  have hπ := Real.pi_pos
  -- the first neck
  have h1 : ∀ x : ℝ × ℝ, x.1 ∈ Ioo 1 (glLength a₁ - 1) →
      sphere3.dbar jStd (p1NGl β a₁ (p1cgW1 u))
        (nodeU_chart.symm (expPolar (x.1 + 1, x.2))) = 0 := by
    intro x hx
    refine (p1bw8_iff1 u hβ ?_).1 (hG _)
    have hn : ‖expPolar (x.1 + 1, x.2)‖ = Real.exp (-2 * Real.pi * (x.1 + 1)) :=
      norm_expPolar _
    rw [hn, nodeSa_norm_c, ← Real.exp_add]
    refine Real.exp_lt_exp.2 ?_
    nlinarith [mul_pos hπ (sub_pos.2 hx.2), mul_pos hπ (show (0 : ℝ) < glLength a₂ by linarith)]
  -- the second neck
  have h2 : ∀ x : ℝ × ℝ, x.1 ∈ Ioo 1 (glLength a₂ - 1) →
      sphere3.dbar jStd (p1NGl β a₂ (p1cgW2 u))
        (nodeU_chart.symm (expPolar (x.1 + 1, x.2))) = 0 := by
    intro x hx
    have hy := nodeSa_chi_symm_ne (expPolar (x.1 + 1, x.2))
    rw [← g3_dbar_congr (p1bw8_ev01 u hβ ha0₁ ha₁ hv hy
      (by rw [g3_norm_phi_symm]; linarith [p1bw8_w_lt hx.1]))]
    exact hG _
  have hV : ∀ R : ℝ, IsOpen {x : ℝ × ℝ | x.1 ∈ Ioo 1 (R - 1)} := fun R =>
    isOpen_Ioo.preimage continuous_fst
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- `u_A`
    intro z hz
    rcases eq_or_ne z (-pt 2) with rfl | hz2
    · exact (p1bw8_neg_iff u hβ).1 (hG _)
    obtain ⟨v, rfl⟩ : ∃ v, z = nodeU_chart.symm v := ⟨_, (nodeSa_chi_symm_chi hz2).symm⟩
    have hv' : Real.exp (-Real.pi * glLength a₁) < ‖v‖ := by
      have := hz.resolve_left hz2; rw [g3_norm_phi_symm] at this; linarith
    rw [← p1bw8_far1 u hβ hz]
    refine (p1bw8_iff1 u hβ ?_).1 (hG _)
    rw [p1bw8_c_split]
    have k1 : Real.exp (-2 * Real.pi * (glLength a₁ / 2 + 2)) *
        Real.exp (-Real.pi * glLength a₁) < Real.exp (-Real.pi * glLength a₁) := by nlinarith
    nlinarith
  · -- `u_B`
    intro z hz hlo hhi
    obtain ⟨v, rfl⟩ : ∃ v, z = nodeU_chart.symm v := ⟨_, (nodeSa_chi_symm_chi hz).symm⟩
    rw [g3_norm_phi_symm] at hlo hhi
    have hvpos : 0 < ‖v‖ := by linarith
    have hv0 : v ≠ 0 := norm_pos_iff.1 hvpos
    obtain ⟨w', hw'⟩ : ∃ w', w' = nodeSa_c a₁ / v := ⟨_, rfl⟩
    have hw'0 : w' ≠ 0 := by rw [hw']; exact div_ne_zero hc hv0
    have e : nodeSa_c a₁ / w' = v := by rw [hw']; field_simp
    have hn' : ‖w'‖ = ‖nodeSa_c a₁‖ / ‖v‖ := by rw [hw', norm_div]
    have ee : Real.exp (-Real.pi * glLength a₂) * Real.exp (Real.pi * glLength a₂) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hg : ‖w'‖ < Real.exp (-2 * Real.pi * (glLength a₁ / 2 + 2)) := by
      rw [hn', div_lt_iff₀ hvpos, p1bw8_c_split]
      nlinarith
    have hf : Real.exp (-Real.pi * glLength a₂) * ‖nodeSa_c a₁‖ < ‖w'‖ := by
      rw [hn', lt_div_iff₀ hvpos]
      have k : Real.exp (-Real.pi * glLength a₂) * ‖v‖ < 1 := by
        have := mul_lt_mul_of_pos_left (show ‖v‖ < Real.exp (Real.pi * glLength a₂) by linarith)
          hB₂
        linarith
      nlinarith
    have := (p1bw8_ghost1_iff u hβ H hv hw'0 hg).1 ((p1bw8_iff1 u hβ hf).1 (hG _))
    rwa [e] at this
  · -- `u_C`
    intro z hz
    obtain ⟨hy, hr⟩ := p1bw6_ghost_pt a₂ hz
    have e : g3Inv (nodeSa_c_ne_zero a₂) ((g3Inv (nodeSa_c_ne_zero a₂)).symm z) = z :=
      Diffeomorph.apply_symm_apply _ _
    have hA₂1 := p1bw8_exp2_lt_one hR₂
    have := (p1bw8_ghost2_iff u hβ H hv hy hr).1 (by
      rw [← g3_dbar_congr (p1bw8_ev01 u hβ ha0₁ ha₁ hv hy (by linarith))]
      exact hG _)
    rwa [e] at this
  · intro x hx _
    exact p1bw6_cr_of_dbar a₁ x (p1bw8_ev1 u hv hx.1)
      ((p1bw8_g1 u hβ H hv hx.1).differentiableAt (by norm_num)) (h1 x hx)
  · intro x hx _
    exact p1bw6_cr_of_dbar a₂ x (p1bw8_ev2 u hv x)
      ((p1bw8_g2 u hβ H hv x).differentiableAt (by norm_num)) (h2 x hx)
  · exact p1bw6_contDiffOn_F a₁ (hV _) (fun x hx => p1bw8_ev1 u hv hx.1)
      (fun x hx => (p1bw8_g1 u hβ H hv hx.1).differentiableAt (by norm_num)) h1
  · exact p1bw6_contDiffOn_F a₂ (hV _) (fun x _ => p1bw8_ev2 u hv x)
      (fun x _ => (p1bw8_g2 u hβ H hv x).differentiableAt (by norm_num)) h2

/-- **The glued map of type `11` is holomorphic iff its pieces are.** -/
theorem p1bw8_dbar_iff :
    sphere3.dbar jStd (p1cgGl11 u β a₁ a₂) = 0 ↔ P1bw8Pieces β a₁ a₂ u :=
  ⟨fun h => (p1bw8_pieces_of_dbar u hβ ha0₁ ha₁ hR₁ hR₂ H hv h).1,
    p1bw8_dbar_of_pieces u hβ ha0₁ ha₁ hR₁ hR₂ H hv⟩

end Main

/-! ## 7. The object of type `11` -/

section Obj

variable {C : NTChart chain3 ntCentre3} {η : Section E2 chain3.X} (h : P1CornerAdm C η)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (κ : p1Conf3) {a₁ a₂ : ℂ} (ha0₁ : a₁ ≠ 0) (ha₁ : ‖a₁‖ < 1 / 2)
  (ha0₂ : a₂ ≠ 0) (ha₂ : ‖a₂‖ < 1 / 2)

/-- **The object of type `11` is holomorphic iff the glued map is**: `M_κ` is a holomorphic
automorphism (`p1nc_dbar_zero_iff`). -/
theorem p1bw8_dbar_mob :
    (p1CObj11 h hβ κ ha0₁ ha₁ ha0₂ ha₂).dbar jStd = 0 ↔
      sphere3.dbar jStd (p1cgGl11 (ntExp ntCentre3 C.L η) β a₁ a₂) = 0 :=
  p1nc_dbar_zero_iff sphere3 κ (p1cgGl11 (ntExp ntCentre3 C.L η) β a₁ a₂)

/-- **The object of type `11` is holomorphic iff the pieces of `u = exp_{c.fold}(η)` are**,
under `P1bw7Cmp 1 u`, `P1bw8Val u` and `R(a_i) > 4`. -/
theorem p1bw8_obj_iff (hR₁ : 4 < glLength a₁) (hR₂ : 4 < glLength a₂)
    (H : P1bw7Cmp 1 (ntExp ntCentre3 C.L η)) (hv : P1bw8Val (ntExp ntCentre3 C.L η)) :
    (p1CObj11 h hβ κ ha0₁ ha₁ ha0₂ ha₂).dbar jStd = 0 ↔
      P1bw8Pieces β a₁ a₂ (ntExp ntCentre3 C.L η) :=
  (p1bw8_dbar_mob h hβ κ ha0₁ ha₁ ha0₂ ha₂).trans
    (p1bw8_dbar_iff _ hβ ha0₁ ha₁ hR₁ hR₂ H hv)

/-- **The neck readings of a holomorphic object of type `11` are `C^∞`** on the strips. -/
theorem p1bw8_obj_smooth (hR₁ : 4 < glLength a₁) (hR₂ : 4 < glLength a₂)
    (H : P1bw7Cmp 1 (ntExp ntCentre3 C.L η)) (hv : P1bw8Val (ntExp ntCentre3 C.L η))
    (h0 : (p1CObj11 h hβ κ ha0₁ ha₁ ha0₂ ha₂).dbar jStd = 0) :
    ContDiffOn ℝ ∞ (p1bw6F β a₁ (p1cgW1 (ntExp ntCentre3 C.L η)))
        {x : ℝ × ℝ | x.1 ∈ Ioo 1 (glLength a₁ - 1)} ∧
      ContDiffOn ℝ ∞ (p1bw6F β a₂ (p1cgW2 (ntExp ntCentre3 C.L η)))
        {x : ℝ × ℝ | x.1 ∈ Ioo 1 (glLength a₂ - 1)} :=
  (p1bw8_pieces_of_dbar _ hβ ha0₁ ha₁ hR₁ hR₂ H hv
    ((p1bw8_dbar_mob h hβ κ ha0₁ ha₁ ha0₂ ha₂).1 h0)).2

end Obj

/-! ## 8. The hypotheses are satisfiable -/

/-- **The value conditions hold for the local addition `p1NLoc`**, for every `η`. -/
theorem p1bw8_val_loc (η : Section E2 chain3.X) : P1bw8Val (ntExp ntCentre3 p1NLoc η) where
  main z hz h1 := ((p1cgRead_loc η).main z hz h1).1
  gB z := ((p1cgRead_loc η).ghost 1 (by decide) z).1
  gC z := ((p1cgRead_loc η).ghost 2 (by decide) z).1

/-- The neck reading of a pair with all values `e₂` is `0`. -/
lemma p1bw8_F_const (β : ℝ → ℝ) (a : ℂ) {W : twoSpheres.S → S2} (hW : ∀ x, W x = pt 2) :
    p1bw6F β a W = fun _ => 0 := by
  funext x
  change p1bw6g β a W (expPolar (x.1 + 1, x.2)) = 0
  have e1 := hW (Sum.inl (nodeU_chart.symm (expPolar (x.1 + 1, x.2))))
  have e2 := hW (Sum.inr (nodeU_chart.symm (nodeSa_c a / expPolar (x.1 + 1, x.2))))
  rw [p1bw6_g_eq β a W (expPolar_ne_zero _), e1, e2, p1ng_phi_pt2]
  simp

/-- **The constant map `e₂`** has `P1bw7Cmp 1`, `P1bw8Val` and all the pieces, for every `β`,
`a₁`, `a₂`. -/
theorem p1bw8_const_sat (β : ℝ → ℝ) (a₁ a₂ : ℂ) :
    P1bw7Cmp 1 (fun _ : chain3.X.S => (pt 2 : S2)) ∧
      P1bw8Val (fun _ : chain3.X.S => (pt 2 : S2)) ∧
      P1bw8Pieces β a₁ a₂ (fun _ : chain3.X.S => (pt 2 : S2)) := by
  have hd : ∀ z : S2, sphere3.dbar jStd (fun _ : S2 => (pt 2 : S2)) z = 0 := fun z =>
    congrFun (p1nc_dbar_const (pt 2)) z
  have h1 : p1bw6F β a₁ (p1cgW1 (fun _ : chain3.X.S => (pt 2 : S2))) = fun _ => 0 :=
    p1bw8_F_const β a₁ fun x => by cases x <;> rfl
  have h2 : p1bw6F β a₂ (p1cgW2 (fun _ : chain3.X.S => (pt 2 : S2))) = fun _ => 0 :=
    p1bw8_F_const β a₂ fun x => by cases x <;> rfl
  refine ⟨p1bw7_cmp_of_reg _ (by simp) (fun _ _ => contMDiffAt_const),
    ⟨fun _ _ _ => pt_ne_neg 2, fun _ => pt_ne_neg 2, fun _ => pt_ne_neg 2⟩,
    ⟨fun z _ => hd z, fun z _ _ _ => hd z, fun z _ => hd z, fun x _ _ => ?_,
      fun x _ _ => ?_⟩⟩
  · rw [h1]; simp
  · rw [h2]; simp

/-- **The gluing parameters**: there is `a` with `a ≠ 0`, `‖a‖ < 1/2` and `R(a) > 4`. -/
theorem p1bw8_par_sat : ∃ a : ℂ, a ≠ 0 ∧ ‖a‖ < 1 / 2 ∧ 4 < glLength a := by
  refine ⟨((1 / 10 : ℝ) : ℂ), ?_, ?_, ?_⟩
  · exact_mod_cast (by norm_num : (1 / 10 : ℝ) ≠ 0)
  · rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    norm_num
  · exact ntg1_glLength_gt 4 (by norm_num)
      (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]; norm_num)

/-- **Satisfiability on the corner charts**: there is a chart `C` on `chain3` with
`C.L = p1NLoc` and `r > 0` such that `u = exp_{c.fold}(η_x)` has `P1bw7Cmp 1 u` and
`P1bw8Val u` for `‖x‖ < r`; and the constant map `e₂` has all the pieces, so its glued map of
type `11` is holomorphic. -/
theorem p1bw8_sat :
    (∃ C : NTChart chain3 ntCentre3, C.L = p1NLoc ∧ ∃ r > 0, ∀ x : (ntEuSc C) 0, ‖x‖ < r →
      P1bw7Cmp 1 (ntExp ntCentre3 C.L (ntKEta C x)) ∧
        P1bw8Val (ntExp ntCentre3 C.L (ntKEta C x))) ∧
    ∀ (β : ℝ → ℝ), IsCutoff β → ∀ a₁ a₂ : ℂ, a₁ ≠ 0 → ‖a₁‖ < 1 / 2 → 4 < glLength a₁ →
      4 < glLength a₂ →
      sphere3.dbar jStd (p1cgGl11 (fun _ : chain3.X.S => (pt 2 : S2)) β a₁ a₂) = 0 := by
  refine ⟨?_, fun β hβ a₁ a₂ ha0₁ ha₁ hR₁ hR₂ => ?_⟩
  · obtain ⟨C, hL, r, hr, h1, -, -⟩ := p1bw7_exists_chain3_sat
    refine ⟨C, hL, r, hr, fun x hx => ?_⟩
    rw [hL]
    exact ⟨h1 x hx, p1bw8_val_loc _⟩
  · obtain ⟨H, hv, hp⟩ := p1bw8_const_sat β a₁ a₂
    exact p1bw8_dbar_of_pieces _ hβ ha0₁ ha₁ hR₁ hR₂ H hv hp

/-! ## 9. The pieces from far sets of fixed size -/

/-- **`‖φ(r z)‖ = 4 / ‖φ z‖`** for `z ≠ ±e₂` (`r = R : χ ↦ 1/χ`, `‖φ‖ = 2 ‖χ‖`). -/
lemma p1bw8_phi_flip {z : S2} (hz : z ≠ -pt 2) (hz2 : z ≠ pt 2) :
    ‖φp (rotS ntFlip z)‖ = 4 / ‖φp z‖ := by
  obtain ⟨v, rfl⟩ : ∃ v, z = nodeU_chart.symm v := ⟨_, (nodeSa_chi_symm_chi hz).symm⟩
  have hv0 : v ≠ 0 := by rintro rfl; exact hz2 nodeSa_chi_symm_zero
  have hvp : 0 < ‖v‖ := norm_pos_iff.2 hv0
  rw [← p1cg_R_eq_flip, p1cg_R_chi hv0, g3_norm_phi_symm, g3_norm_phi_symm, norm_inv]
  field_simp
  ring

/-- **The region of `u_B` in the form `ρ₁ < ‖φ z‖`, `ρ₂ < ‖φ(r z)‖`** (as in
`GWMemoir.P1bw9Far`): it is `z ≠ -e₂`, `ρ₁ < ‖φ z‖ < 4 / ρ₂`. -/
lemma p1bw8_B_of_far {ρ₁ ρ₂ : ℝ} (h1 : 0 ≤ ρ₁) (h2 : 0 < ρ₂) {z : S2} (hz1 : ρ₁ < ‖φp z‖)
    (hz2 : ρ₂ < ‖φp (rotS ntFlip z)‖) :
    z ≠ -pt 2 ∧ ρ₁ < ‖φp z‖ ∧ ‖φp z‖ < 4 / ρ₂ := by
  have hne2 : z ≠ pt 2 := by
    rintro rfl; rw [p1ng_phi_pt2, norm_zero] at hz1; linarith
  have hne : z ≠ -pt 2 := by
    rintro rfl; rw [ntFlip_rotS_neg_pt2, p1ng_phi_pt2, norm_zero] at hz2; linarith
  refine ⟨hne, hz1, ?_⟩
  rw [p1bw8_phi_flip hne hne2] at hz2
  have hp : 0 < ‖φp z‖ := by linarith
  rw [lt_div_iff₀ h2]
  have := (lt_div_iff₀ hp).1 hz2
  linarith

/-- `4 / (2 e^{-6π}) = 2 e^{6π}`. -/
lemma p1bw8_four_div : 4 / (2 * Real.exp (-6 * Real.pi)) = 2 * Real.exp (6 * Real.pi) := by
  have e : Real.exp (6 * Real.pi) = (Real.exp (-6 * Real.pi))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [e]
  have := Real.exp_pos (-6 * Real.pi)
  field_simp
  ring

/-- **The points of the neck, second form**: if `e^{-2πR} < ‖w‖ < e^{-4π}`, then
`w = e^{-2π(x₁ + 1 + i x₂)}` with `1 < x₁ < R - 1`. -/
lemma p1bw8_neck_w' {R : ℝ} {w : ℂ} (h1 : Real.exp (-2 * Real.pi * R) < ‖w‖)
    (h2 : ‖w‖ < Real.exp (-4 * Real.pi)) :
    ∃ x : ℝ × ℝ, x.1 ∈ Ioo 1 (R - 1) ∧ w = expPolar (x.1 + 1, x.2) := by
  have hw0 : w ≠ 0 := by
    intro h; rw [h, norm_zero] at h1; linarith [Real.exp_pos (-2 * Real.pi * R)]
  obtain ⟨p, hp, -⟩ := exists_expPolar_eq hw0
  have hn := norm_expPolar p
  rw [hp] at hn
  rw [hn] at h1 h2
  have k1 := Real.exp_lt_exp.1 h1
  have k2 := Real.exp_lt_exp.1 h2
  have hπ := Real.pi_pos
  refine ⟨(p.1 - 1, p.2), ⟨?_, ?_⟩, ?_⟩
  · change 1 < p.1 - 1
    nlinarith
  · change p.1 - 1 < R - 1
    nlinarith
  · change w = expPolar (p.1 - 1 + 1, p.2)
    rw [sub_add_cancel, ← hp]

section Near

variable (u : chain3.X.S → S2) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₁ a₂ : ℂ}
  (ha0₁ : a₁ ≠ 0) (ha₁ : ‖a₁‖ < 1 / 2) (H : P1bw7Cmp 1 u) (hv : P1bw8Val u)

include hβ ha0₁ ha₁ H hv

/-- **The pieces from far sets of fixed size**: for `R(a_i) ≥ 6`, holomorphy of `u_A`, `u_C` at
`z = -e₂` or `‖φ z‖ > 2 e^{-6π}`, of `u_B` at `z ≠ -e₂` with `2 e^{-6π} < ‖φ z‖ < 2 e^{6π}`, and
the Cauchy–Riemann equations of `F₁`, `F₂` on the strips give `P1bw8Pieces` (through
`∂̄G = 0`: the remaining points lie in the neck strips or in the ghost regions). -/
theorem p1bw8_pieces_of_near (hR₁ : 6 ≤ glLength a₁) (hR₂ : 6 ≤ glLength a₂)
    (hA6 : ∀ z : S2, (z = -pt 2 ∨ 2 * Real.exp (-6 * Real.pi) < ‖φp z‖) →
      sphere3.dbar jStd (p1cgCmp u 0) z = 0)
    (hB6 : ∀ z : S2, z ≠ -pt 2 → 2 * Real.exp (-6 * Real.pi) < ‖φp z‖ →
      ‖φp z‖ < 2 * Real.exp (6 * Real.pi) → sphere3.dbar jStd (p1cgCmp u 1) z = 0)
    (hC6 : ∀ z : S2, (z = -pt 2 ∨ 2 * Real.exp (-6 * Real.pi) < ‖φp z‖) →
      sphere3.dbar jStd (p1cgCmp u 2) z = 0)
    (hF₁ : ∀ x : ℝ × ℝ, x.1 ∈ Ioo 1 (glLength a₁ - 1) → x.2 ∈ Ioo (0 : ℝ) 1 →
      fderiv ℝ (p1bw6F β a₁ (p1cgW1 u)) x (1, 0) +
        p1ncJ0 (fderiv ℝ (p1bw6F β a₁ (p1cgW1 u)) x (0, 1)) = 0)
    (hF₂ : ∀ x : ℝ × ℝ, x.1 ∈ Ioo 1 (glLength a₂ - 1) → x.2 ∈ Ioo (0 : ℝ) 1 →
      fderiv ℝ (p1bw6F β a₂ (p1cgW2 u)) x (1, 0) +
        p1ncJ0 (fderiv ℝ (p1bw6F β a₂ (p1cgW2 u)) x (0, 1)) = 0) :
    P1bw8Pieces β a₁ a₂ u := by
  have hR₁' : 4 < glLength a₁ := by linarith
  have hR₂' : 4 < glLength a₂ := by linarith
  refine (p1bw8_pieces_of_dbar u hβ ha0₁ ha₁ hR₁' hR₂' H hv ?_).1
  funext y
  change sphere3.dbar jStd (p1cgGl11 u β a₁ a₂) y = 0
  rcases eq_or_ne y (-pt 2) with rfl | hy
  · exact (p1bw8_neg_iff u hβ).2 (hA6 _ (Or.inl rfl))
  obtain ⟨w, rfl⟩ : ∃ w, y = nodeU_chart.symm w := ⟨_, (nodeSa_chi_symm_chi hy).symm⟩
  have hc := nodeSa_c_ne_zero a₁
  have hcn : 0 < ‖nodeSa_c a₁‖ := norm_pos_iff.2 hc
  have hπ := Real.pi_pos
  have h6 := Real.exp_pos (-6 * Real.pi)
  have h4 := Real.exp_pos (-4 * Real.pi)
  have hE₁ : Real.exp (-Real.pi * glLength a₁) ≤ Real.exp (-6 * Real.pi) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hE₂ : Real.exp (-Real.pi * glLength a₂) ≤ Real.exp (-6 * Real.pi) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hG₁ : Real.exp (-2 * Real.pi * glLength a₁) <
      Real.exp (-2 * Real.pi * (glLength a₁ / 2 + 2)) := Real.exp_lt_exp.2 (by nlinarith)
  have hG₂ : Real.exp (-2 * Real.pi * glLength a₂) <
      Real.exp (-2 * Real.pi * (glLength a₂ / 2 + 2)) := Real.exp_lt_exp.2 (by nlinarith)
  have h64 : Real.exp (-6 * Real.pi) < Real.exp (-4 * Real.pi) :=
    Real.exp_lt_exp.2 (by nlinarith)
  have h61 : Real.exp (-6 * Real.pi) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hc4 : ∀ a : ℂ, ‖nodeSa_c a‖ =
      Real.exp (-2 * Real.pi * glLength a) * Real.exp (-4 * Real.pi) := fun a => by
    rw [nodeSa_norm_c, ← Real.exp_add]; ring_nf
  by_cases h2 : Real.exp (-6 * Real.pi) < ‖w‖
  · -- `‖χ‖ > e^{-6π}`: the first glued map at `M_{c₁}(χ⁻¹ w)`
    have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at h2; linarith
    have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
    obtain ⟨w', hw'⟩ : ∃ w', w' = nodeSa_c a₁ * w := ⟨_, rfl⟩
    have hw'0 : w' ≠ 0 := by rw [hw']; exact mul_ne_zero hc hw0
    have hn' : ‖w'‖ = ‖nodeSa_c a₁‖ * ‖w‖ := by rw [hw', norm_mul]
    have ew : w = w' / nodeSa_c a₁ := by rw [hw']; field_simp
    rw [ew, p1bw8_iff1 u hβ (by rw [hn']; nlinarith)]
    by_cases hf : Real.exp (-6 * Real.pi) < ‖w'‖
    · have hz : nodeU_chart.symm w' = -pt 2 ∨
          2 * Real.exp (-Real.pi * glLength a₁) < ‖φp (nodeU_chart.symm w')‖ := by
        right; rw [g3_norm_phi_symm]; linarith
      rw [p1bw8_far1 u hβ hz]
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
    have e : nodeSa_c a₁ / w' = w⁻¹ := by rw [hw']; field_simp
    refine hB6 _ (nodeSa_chi_symm_ne _) ?_ ?_
    · rw [g3_norm_phi_symm, e, norm_inv, inv_eq_one_div]
      have hEp := Real.exp_pos (-2 * Real.pi * glLength a₁)
      rw [hn', hc4] at hg
      have k1 : Real.exp (-4 * Real.pi) * ‖w‖ ≤ 1 := by nlinarith
      have k : Real.exp (-6 * Real.pi) * ‖w‖ < 1 := by nlinarith
      have := (lt_div_iff₀ hwpos).2 k
      linarith
    · rw [g3_norm_phi_symm, e, norm_inv]
      have ee : Real.exp (6 * Real.pi) = (Real.exp (-6 * Real.pi))⁻¹ := by
        rw [← Real.exp_neg]; ring_nf
      rw [ee]
      have := (inv_lt_inv₀ hwpos h6).2 h2
      linarith
  · -- `‖χ‖ ≤ e^{-6π}`: the second glued map
    push Not at h2
    have hφ : ‖φp (nodeU_chart.symm w)‖ = 2 * ‖w‖ := g3_norm_phi_symm w
    rw [g3_dbar_congr (p1bw8_ev01 u hβ ha0₁ ha₁ hv hy (by rw [hφ]; linarith))]
    by_cases hg : Real.exp (-2 * Real.pi * glLength a₂) < ‖w‖
    · obtain ⟨x, hx, hxw⟩ := p1bw8_neck_w' hg (lt_of_le_of_lt h2 h64)
      rw [hxw]
      exact p1bw6_dbar_strip a₂ (s₀ := 1) (s₁ := glLength a₂ - 1)
        (fun x _ => p1bw8_ev2 u hv x) (fun x _ => p1bw8_g2 u hβ H hv x)
        (fun x hx ht => hF₂ x hx ht) x hx
    push Not at hg
    have hr : ‖φp (nodeU_chart.symm w)‖ <
        2 * Real.exp (-2 * Real.pi * (glLength a₂ / 2 + 2)) := by rw [hφ]; linarith
    rw [p1bw8_ghost2_iff u hβ H hv hy hr]
    apply hC6
    by_cases h0 : w = 0
    · left
      subst h0
      rw [nodeSa_chi_symm_zero, g3Inv_pt2]
    · right
      have hwpos : 0 < ‖w‖ := norm_pos_iff.2 h0
      rw [g3Inv_of _ hy (by rwa [nodeSa_chi_chi_symm]), nodeSa_chi_chi_symm, g3_norm_phi_symm,
        norm_div]
      have hEp := Real.exp_pos (-2 * Real.pi * glLength a₂)
      have k : Real.exp (-6 * Real.pi) * ‖w‖ < ‖nodeSa_c a₂‖ := by
        rw [hc4]; nlinarith
      have := (lt_div_iff₀ hwpos).2 k
      linarith

end Near

end GWMemoir
