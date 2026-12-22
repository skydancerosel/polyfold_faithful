import GWMemoir.P1Prop23
import GWMemoir.P1CornerGlue
import GWMemoir.P1CptFam

/-!
# Limits of the glued maps `⊕_a W`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (the glued surfaces
`S_a`, pp. 13–14) and Theorem 3.22.  Let `W_n : S² ⊔ S² → S²` converge continuously to `W`
(`P1pqU`), let `0 < |a_n| < 1/2` converge to `a` along an ultrafilter `l`, and let `Θ_a` be the
partner on the second sphere (`p1cgTheta`).

* If `a = 0`, the maps `⊕_{a_n} W_n` converge to `W` with bubbling at `e₂`: they are `W_n` on the
  first sphere at sequences with limit `≠ e₂` (`p1pq_gl_far`), `W_n ∘ Θ_{a_n}` on the second sphere
  at sequences with `lim Θ_{a_n}(y_n) ≠ e₂` (`p1pq_gl_inner`), and they converge to the common value
  at the node on the neck (`p1pq_gl_neck`).
* If `a ≠ 0`, they converge continuously to `⊕_a W` (`p1pq_gl_fixed`).

## Main results

* **`p1pq_gl_far`**, **`p1pq_gl_inner`**, **`p1pq_gl_neck`**, `p1pq_gl_far_neg`;
* `p1pq_c_tendsto`, `p1pq_Sc_tendsto`, `p1pq_Theta_tendsto`, `p1pq_b_tendsto`: continuity in `a`;
* **`p1pq_gl_fixed_pt`**, **`p1pq_gl_fixed`**.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

local notation "φe" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

variable {l : Ultrafilter ℕ}

/-- **Continuous convergence** along `l`: `W_n(x_n) → W(x)` whenever `x_n → x`. -/
def P1pqU {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (l : Ultrafilter ℕ)
    (W : ℕ → X → Y) (W₀ : X → Y) : Prop :=
  ∀ (x : ℕ → X) (z : X), Tendsto x l (𝓝 z) → Tendsto (fun n => W n (x n)) l (𝓝 (W₀ z))

/-! ## 1. The gluing length -/

/-- `R(a) → ∞` as `a → 0`. -/
lemma p1pq_glLength_atTop {a : ℕ → ℂ} (ha0 : ∀ n, a n ≠ 0) (ha : Tendsto a l (𝓝 0)) :
    Tendsto (fun n => glLength (a n)) l atTop := by
  have h1 : Tendsto (fun n => ‖a n‖) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => norm_pos_iff.2 (ha0 n)⟩
    have := ha.norm
    rwa [norm_zero] at this
  have h2 : Tendsto (fun n => Real.exp (‖a n‖)⁻¹) l atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_inv_nhdsGT_zero.comp h1)
  exact tendsto_atTop_add_const_right _ (-Real.exp 1) h2

/-- `e^{-k R(a) + c} → 0`: eventually below any `ε > 0`. -/
lemma p1pq_exp_small {a : ℕ → ℂ} (ha0 : ∀ n, a n ≠ 0) (ha : Tendsto a l (𝓝 0)) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n in (l : Filter ℕ), Real.exp (-Real.pi * glLength (a n)) < ε := by
  have h := p1pq_glLength_atTop ha0 ha
  filter_upwards [h.eventually_gt_atTop (-Real.log ε / Real.pi)] with n hn
  rw [div_lt_iff₀ Real.pi_pos] at hn
  rw [← Real.lt_log_iff_exp_lt hε]
  nlinarith

/-! ## 2. Neighbourhoods read in `χ` -/

/-- A point `≠ e₂` has a neighbourhood on which `y = -e₂` or `‖χ‖ ≥ r`. -/
lemma p1pq_nhds_far {z : S2} (hz : z ≠ pt 2) : ∃ r > 0, ∀ᶠ y in 𝓝 z,
    y = -pt 2 ∨ r ≤ ‖nodeU_chart y‖ := by
  obtain ⟨r, hr, hzr⟩ : ∃ r > 0, z ∉ {y : S2 | y ≠ -pt 2 ∧ ‖φe y‖ ≤ 2 * r} := by
    by_cases h : z = -pt 2
    · exact ⟨1, one_pos, fun h' => h'.1 h⟩
    · have h1 : 0 < ‖φe z‖ := by
        rw [p1ng_norm_phi h]
        have : nodeU_chart z ≠ 0 := fun e => hz ((nodeSa_chi_eq_zero_iff h).1 e)
        have := norm_pos_iff.2 this
        positivity
      refine ⟨‖φe z‖ / 4, by positivity, fun h' => ?_⟩
      have := h'.2
      linarith
  refine ⟨r, hr, ?_⟩
  filter_upwards [(p1ng_isClosed_disc (2 * r)).isOpen_compl.mem_nhds hzr] with y hy
  by_cases h : y = -pt 2
  · exact Or.inl h
  · right
    by_contra hlt
    push Not at hlt
    refine hy ⟨h, ?_⟩
    rw [p1ng_norm_phi h]; linarith

/-- Near `e₂`: `y ≠ -e₂` and `‖χ‖ < r`. -/
lemma p1pq_nhds_near {z : S2} (hz : z ≠ -pt 2) {r : ℝ} (hr : ‖nodeU_chart z‖ < r) :
    ∀ᶠ y in 𝓝 z, y ≠ -pt 2 ∧ ‖nodeU_chart y‖ < r := by
  have hm : z ∈ {y : S2 | y ≠ -pt 2 ∧ ‖φe y‖ < 2 * r} :=
    ⟨hz, by rw [p1ng_norm_phi hz]; linarith⟩
  filter_upwards [(p1ng_isOpen_disc (2 * r)).mem_nhds hm] with y hy
  refine ⟨hy.1, ?_⟩
  have := hy.2
  rw [p1ng_norm_phi hy.1] at this
  linarith

lemma p1pq_chi_pt2 : nodeU_chart (pt 2) = 0 := (nodeSa_chi_eq_zero_iff (pt_ne_neg 2)).2 rfl

/-! ## 3. The glued maps for `a_n → 0` -/

section Zero

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℕ → ℂ} (ha0 : ∀ n, a n ≠ 0)
  (ha : Tendsto a l (𝓝 0)) (W : ℕ → twoSpheres.S → S2)

include hβ ha0 ha

/-- **On the first sphere away from `e₂`** the glued map is `W_n`. -/
theorem p1pq_gl_far {y : ℕ → S2} {z : S2} (hy : Tendsto y l (𝓝 z)) (hz : z ≠ pt 2) :
    ∀ᶠ n in (l : Filter ℕ), p1NGl β (a n) (W n) (y n) = W n (Sum.inl (y n)) := by
  obtain ⟨r, hr, h⟩ := p1pq_nhds_far hz
  filter_upwards [hy.eventually h, p1pq_exp_small ha0 ha hr] with n hn hn'
  exact p1cg_gl_far hβ (a n) (W n) (hn.imp id fun h => hn'.le.trans h)

omit hβ in
/-- Where the partner stays away from `e₂` the cut-off vanishes. -/
lemma p1pq_inner_small {y : ℕ → S2} {z : S2}
    (hy : Tendsto (fun n => p1cgTheta (a n) (y n)) l (𝓝 z)) (hz : z ≠ pt 2) :
    ∀ᶠ n in (l : Filter ℕ), y n ≠ -pt 2 ∧
      ‖nodeU_chart (y n)‖ ≤ Real.exp (-2 * Real.pi * (glLength (a n) / 2 + 2)) := by
  obtain ⟨r, hr, h⟩ := p1pq_nhds_far hz
  have h2 : ∀ᶠ y in 𝓝 z, y ≠ pt 2 := isOpen_ne.mem_nhds hz
  filter_upwards [hy.eventually h, hy.eventually h2, p1pq_exp_small ha0 ha hr] with n hn hn2 hn'
  have hyn : y n ≠ -pt 2 := by
    intro e
    refine hn2 ?_
    rw [e, p1cgTheta, gwIso_R_neg_pt2]
    exact p1cgSc_pt2 (a n)
  refine ⟨hyn, ?_⟩
  by_cases h0 : nodeU_chart (y n) = 0
  · rw [h0, norm_zero]; exact (Real.exp_pos _).le
  have hne : p1cgTheta (a n) (y n) ≠ -pt 2 := by
    rw [p1cgTheta_of (a n) hyn h0]; exact nodeSa_chi_symm_ne _
  have h3 : r ≤ ‖nodeU_chart (p1cgTheta (a n) (y n))‖ := hn.resolve_left hne
  rw [p1cgTheta_of (a n) hyn h0, nodeSa_chi_chi_symm, norm_div, nodeSa_norm_c,
    le_div_iff₀ (norm_pos_iff.2 h0)] at h3
  have h4 : Real.exp (-Real.pi * glLength (a n)) * ‖nodeU_chart (y n)‖ ≤
      Real.exp (-2 * Real.pi * (glLength (a n) + 2)) :=
    (mul_le_mul_of_nonneg_right hn'.le (norm_nonneg _)).trans h3
  have e : Real.exp (-2 * Real.pi * (glLength (a n) + 2)) =
      Real.exp (-Real.pi * glLength (a n)) *
        Real.exp (-2 * Real.pi * (glLength (a n) / 2 + 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e] at h4
  exact le_of_mul_le_mul_left h4 (Real.exp_pos _)

/-- **On the second sphere away from `e₂`** the glued map is `W_n ∘ Θ_{a_n}`, where these values
avoid `-e₂`. -/
theorem p1pq_gl_inner {y : ℕ → S2} {z : S2}
    (hy : Tendsto (fun n => p1cgTheta (a n) (y n)) l (𝓝 z)) (hz : z ≠ pt 2)
    (hW : ∀ᶠ n in (l : Filter ℕ), W n (Sum.inr (p1cgTheta (a n) (y n))) ≠ -pt 2) :
    ∀ᶠ n in (l : Filter ℕ), p1NGl β (a n) (W n) (y n) =
      W n (Sum.inr (p1cgTheta (a n) (y n))) := by
  filter_upwards [p1pq_inner_small ha0 ha hy hz, hW] with n hn hn'
  exact p1cg_gl_inner hβ (a n) (W n) hn.1 hn.2 hn'

omit ha0 ha in
/-- **On the neck**: if the values at `y_n` and at its partner converge to the same
`ν ≠ -e₂`, then so do the glued maps. -/
theorem p1pq_gl_neck {y : ℕ → S2} {ν : S2} (hν : ν ≠ -pt 2)
    (hy : ∀ᶠ n in (l : Filter ℕ), y n ≠ -pt 2)
    (h1 : Tendsto (fun n => W n (Sum.inl (y n))) l (𝓝 ν))
    (h2 : Tendsto (fun n => W n (Sum.inr (p1cgTheta (a n) (y n)))) l (𝓝 ν)) :
    Tendsto (fun n => p1NGl β (a n) (W n) (y n)) l (𝓝 ν) := by
  have hc : ContinuousAt φe ν := continuousAt_extChartAt' (p1ng_mem_source hν)
  have g1 : Tendsto (fun n => φe (W n (Sum.inl (y n)))) l (𝓝 (φe ν)) := hc.tendsto.comp h1
  have g2 : Tendsto (fun n => φe (W n (Sum.inr (p1cgTheta (a n) (y n))))) l (𝓝 (φe ν)) :=
    hc.tendsto.comp h2
  obtain ⟨b, -, hb⟩ := p1pq_lim_of_mem (l := l) (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (f := fun n => nodeSec_b β (glLength (a n)) (nodeU_chart (y n)))
    (fun n => p1prop8_b_mem hβ _ _)
  have g3 := (p1ng_continuous_symm.tendsto _).comp
    ((hb.smul g1).add ((hb.const_sub 1).smul g2))
  have e : b • φe ν + (1 - b) • φe ν = φe ν := by module
  rw [e, p1ng_symm_phi hν] at g3
  refine g3.congr' ?_
  filter_upwards [hy, h1.eventually (isOpen_ne.mem_nhds hν)] with n hn hn'
  rw [p1cg_gl_eq_chart (a n) hn hn', p1cg_G_eq β (a n) _ hn]
  rfl

end Zero

/-- **At sequences with limit `-e₂`** the glued map is `W_n`, for any `0 < |a_n| < 1/2`. -/
theorem p1pq_gl_far_neg {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℕ → ℂ} (ha0 : ∀ n, a n ≠ 0)
    (ha : ∀ n, ‖a n‖ < 1 / 2) (W : ℕ → twoSpheres.S → S2) {y : ℕ → S2}
    (hy : Tendsto y l (𝓝 (-pt 2))) :
    ∀ᶠ n in (l : Filter ℕ), p1NGl β (a n) (W n) (y n) = W n (Sum.inl (y n)) := by
  have h : (-pt 2 : S2) ∉ {y : S2 | y ≠ -pt 2 ∧ ‖φe y‖ ≤ 2} := fun h => h.1 rfl
  filter_upwards [hy.eventually ((p1ng_isClosed_disc 2).isOpen_compl.mem_nhds h)] with n hn
  refine p1cg_gl_far hβ (a n) (W n) ?_
  by_cases h' : y n = -pt 2
  · exact Or.inl h'
  · right
    by_contra hlt
    push Not at hlt
    refine hn ⟨h', ?_⟩
    rw [p1ng_norm_phi h']
    have h1 := p1cg_exp_le (ha0 n) (ha n)
    have h2 : Real.exp (-2 * Real.pi) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
    linarith

/-! ## 4. The glued maps for `a_n → a ≠ 0` -/

section Fixed

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℕ → ℂ} {a₀ : ℂ} (ha₀ : a₀ ≠ 0)
  (ha : Tendsto a l (𝓝 a₀))

include ha₀ ha

lemma p1pq_glLength_tendsto : Tendsto (fun n => glLength (a n)) l (𝓝 (glLength a₀)) :=
  (Neck.continuousAt_glLength ha₀).tendsto.comp ha

/-- `c(a_n) → c(a)`. -/
lemma p1pq_c_tendsto (ha0 : ∀ n, a n ≠ 0) :
    Tendsto (fun n => nodeSa_c (a n)) l (𝓝 (nodeSa_c a₀)) := by
  have e : ∀ {x : ℂ}, x ≠ 0 → nodeSa_c x =
      (Real.exp (-2 * Real.pi * (glLength x + 2)) : ℂ) * (x / (‖x‖ : ℂ)) := fun {x} hx => by
    rw [nodeSa_c_def, nodeSa_toCircle_twist hx]
  rw [e ha₀]
  have h1 := p1pq_glLength_tendsto ha₀ ha
  have h2 : Tendsto (fun n => (Real.exp (-2 * Real.pi * (glLength (a n) + 2)) : ℂ)) l
      (𝓝 (Real.exp (-2 * Real.pi * (glLength a₀ + 2)) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp
      ((Real.continuous_exp.tendsto _).comp ((h1.add_const 2).const_mul _))
  have h3 : Tendsto (fun n => (‖a n‖ : ℂ)) l (𝓝 (‖a₀‖ : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp ha.norm
  refine (h2.mul (ha.div h3 ?_)).congr fun n => (e (ha0 n)).symm
  exact_mod_cast (norm_pos_iff.2 ha₀).ne'

/-- **`c(a_n) y_n → c(a) y`.** -/
lemma p1pq_Sc_tendsto (ha0 : ∀ n, a n ≠ 0) {y : ℕ → S2} {z : S2} (hy : Tendsto y l (𝓝 z)) :
    Tendsto (fun n => p1cgSc (a n) (y n)) l (𝓝 (p1cgSc a₀ z)) := by
  have hc := p1pq_c_tendsto ha₀ ha ha0
  have hχs : Continuous nodeU_chart.symm := by
    rw [← continuousOn_univ]
    have := nodeU_chart.continuousOn_symm
    rwa [show nodeU_chart.target = univ from ?_] at this
    exact eq_univ_of_forall fun w => by
      rw [← nodeSa_chi_chi_symm w]
      exact nodeU_chart.map_source ((nodeSa_mem_chi_source_iff _).2 (nodeSa_chi_symm_ne w))
  by_cases hz : z = -pt 2
  · -- near `-e₂`: through `R`
    subst hz
    rw [p1cgSc_neg]
    have hR : ∀ (b : ℂ) (x : S2), x ≠ pt 2 → p1cgSc b x =
        gwIso_R (nodeU_chart.symm ((nodeSa_c b)⁻¹ * nodeU_chart (gwIso_R x))) := by
      intro b x hx
      by_cases hx' : x = -pt 2
      · rw [hx', p1cgSc_neg, gwIso_R_neg_pt2, p1pq_chi_pt2, mul_zero, nodeSa_chi_symm_zero,
          gwIso_R_pt2]
      · have h0 : nodeU_chart x ≠ 0 := fun h => hx ((nodeSa_chi_eq_zero_iff hx').1 h)
        have hx3 : nodeU_chart (gwIso_R x) = (nodeU_chart x)⁻¹ := by
          conv_lhs => rw [← nodeSa_chi_symm_chi hx']
          rw [p1cg_R_chi h0, nodeSa_chi_chi_symm]
        rw [hx3, ← mul_inv, p1cg_R_chi (inv_ne_zero (mul_ne_zero (nodeSa_c_ne_zero b) h0)), inv_inv]
        conv_lhs => rw [← nodeSa_chi_symm_chi hx']
        exact p1cgSc_chi b _
    have h1 : Tendsto (fun n => nodeU_chart (gwIso_R (y n))) l (𝓝 (0 : ℂ)) := by
      have h2 : ContinuousAt nodeU_chart (gwIso_R (-pt 2)) := by
        rw [gwIso_R_neg_pt2]
        exact nodeU_chart.continuousAt ((nodeSa_mem_chi_source_iff _).2 (pt_ne_neg 2))
      have h3 := h2.tendsto.comp ((gwIso_R.continuous.tendsto _).comp hy)
      rwa [gwIso_R_neg_pt2, p1pq_chi_pt2] at h3
    have h4 := (gwIso_R.continuous.tendsto _).comp ((hχs.tendsto _).comp
      ((hc.inv₀ (nodeSa_c_ne_zero a₀)).mul h1))
    rw [mul_zero, nodeSa_chi_symm_zero, gwIso_R_pt2] at h4
    refine h4.congr' ?_
    filter_upwards [hy.eventually (isOpen_ne.mem_nhds (pt_ne_neg 2).symm)] with n hn
    exact (hR (a n) (y n) hn).symm
  · have h1 : Tendsto (fun n => nodeU_chart (y n)) l (𝓝 (nodeU_chart z)) :=
      (nodeU_chart.continuousAt ((nodeSa_mem_chi_source_iff _).2 hz)).tendsto.comp hy
    have h2 := (hχs.tendsto _).comp (hc.mul h1)
    have e : ∀ (b : ℂ) {x : S2}, x ≠ -pt 2 →
        nodeU_chart.symm (nodeSa_c b * nodeU_chart x) = p1cgSc b x := fun b {x} hx => by
      rw [← p1cgSc_chi, nodeSa_chi_symm_chi hx]
    rw [← e a₀ hz]
    refine h2.congr' ?_
    filter_upwards [hy.eventually (isOpen_ne.mem_nhds hz)] with n hn
    exact e (a n) hn

/-- **`Θ_{a_n}(y_n) → Θ_a(y)`.** -/
lemma p1pq_Theta_tendsto (ha0 : ∀ n, a n ≠ 0) {y : ℕ → S2} {z : S2} (hy : Tendsto y l (𝓝 z)) :
    Tendsto (fun n => p1cgTheta (a n) (y n)) l (𝓝 (p1cgTheta a₀ z)) :=
  p1pq_Sc_tendsto ha₀ ha ha0 ((gwIso_R.continuous.tendsto _).comp hy)

include hβ in
/-- The cut-off is jointly continuous at `(a, w)`, `a ≠ 0`. -/
lemma p1pq_b_tendsto {w : ℕ → ℂ} {w₀ : ℂ} (hw : Tendsto w l (𝓝 w₀)) :
    Tendsto (fun n => nodeSec_b β (glLength (a n)) (w n)) l
      (𝓝 (nodeSec_b β (glLength a₀) w₀)) := by
  have hR := p1pq_glLength_tendsto ha₀ ha
  by_cases h0 : w₀ = 0
  · subst h0
    have e : nodeSec_b β (glLength a₀) 0 = 0 := by rw [nodeSec_b, if_pos rfl]
    rw [e]
    refine tendsto_const_nhds.congr' ?_
    have h1 : Tendsto (fun n => Real.exp (-2 * Real.pi * (glLength (a n) / 2 + 2)) - ‖w n‖) l
        (𝓝 (Real.exp (-2 * Real.pi * (glLength a₀ / 2 + 2)) - ‖(0 : ℂ)‖)) :=
      ((Real.continuous_exp.tendsto _).comp (((hR.div_const 2).add_const 2).const_mul _)).sub
        hw.norm
    rw [norm_zero, sub_zero] at h1
    filter_upwards [h1.eventually (lt_mem_nhds (Real.exp_pos _))] with n hn
    exact (nodeSec_b_eq_zero hβ (by linarith)).symm
  · have h1 : Tendsto (fun n => β (-Real.log ‖w n‖ / (2 * Real.pi) - 1 - glLength (a n) / 2)) l
        (𝓝 (β (-Real.log ‖w₀‖ / (2 * Real.pi) - 1 - glLength a₀ / 2))) := by
      refine (hβ.smooth.continuous.tendsto _).comp ?_
      have h2 := (Real.continuousAt_log (norm_ne_zero_iff.2 h0)).tendsto.comp hw.norm
      exact ((h2.neg.div_const _).sub_const 1).sub (hR.div_const 2)
    rw [nodeSec_b, if_neg h0]
    refine h1.congr' ?_
    filter_upwards [hw.eventually (isOpen_ne.mem_nhds h0)] with n hn
    rw [nodeSec_b, if_neg hn]; rfl

include hβ in
/-- **The glued maps at a convergent sequence `y_n → z`, for `a_n → a ≠ 0`**: if
`W_n(y_n) → W(z)` on the first sphere, `W_n(Θ_{a_n} y_n) → W(Θ_a z)` on the second, and `W` avoids
`-e₂` on the second sphere and on a disc `‖χ‖ < r` of the first sphere, `e^{-πR(a)} < r`, then
`⊕_{a_n} W_n(y_n) → ⊕_a W(z)`. -/
theorem p1pq_gl_fixed_pt {W : ℕ → twoSpheres.S → S2} {W₀ : twoSpheres.S → S2}
    {r : ℝ} (hr : Real.exp (-Real.pi * glLength a₀) < r)
    (hl : ∀ y, y ≠ -pt 2 → ‖nodeU_chart y‖ < r → W₀ (Sum.inl y) ≠ -pt 2)
    (hg : ∀ z, W₀ (Sum.inr z) ≠ -pt 2) {y : ℕ → S2} {z : S2} (hy : Tendsto y l (𝓝 z))
    (hinl : Tendsto (fun n => W n (Sum.inl (y n))) l (𝓝 (W₀ (Sum.inl z))))
    (hinr : z ≠ -pt 2 → Tendsto (fun n => W n (Sum.inr (p1cgTheta (a n) (y n)))) l
        (𝓝 (W₀ (Sum.inr (p1cgTheta a₀ z))))) :
    Tendsto (fun n => p1NGl β (a n) (W n) (y n)) l (𝓝 (p1NGl β a₀ W₀ z)) := by
  by_cases hz : z ≠ -pt 2 ∧ ‖nodeU_chart z‖ < r
  · have hν := hl z hz.1 hz.2
    replace hinr := hinr hz.1
    have g1 : Tendsto (fun n => φe (W n (Sum.inl (y n)))) l (𝓝 (φe (W₀ (Sum.inl z)))) :=
      (continuousAt_extChartAt' (p1ng_mem_source hν)).tendsto.comp hinl
    have g2 : Tendsto (fun n => φe (W n (Sum.inr (p1cgTheta (a n) (y n))))) l
        (𝓝 (φe (W₀ (Sum.inr (p1cgTheta a₀ z))))) :=
      (continuousAt_extChartAt' (p1ng_mem_source (hg _))).tendsto.comp hinr
    have hb := p1pq_b_tendsto hβ ha₀ ha ((nodeU_chart.continuousAt
      ((nodeSa_mem_chi_source_iff _).2 hz.1)).tendsto.comp hy)
    have g3 := (p1ng_continuous_symm.tendsto _).comp
      ((hb.smul g1).add ((hb.const_sub 1).smul g2))
    rw [p1cg_gl_eq_chart a₀ hz.1 hν, p1cg_G_eq β a₀ _ hz.1]
    refine g3.congr' ?_
    filter_upwards [hy.eventually (isOpen_ne.mem_nhds hz.1),
      hinl.eventually (isOpen_ne.mem_nhds hν)] with n hn hn'
    rw [p1cg_gl_eq_chart (a n) hn hn', p1cg_G_eq β (a n) _ hn]
    rfl
  · -- the region where the cut-off is `1`
    set K : Set S2 := {y | y ≠ -pt 2 ∧ ‖φe y‖ ≤
      Real.exp (-Real.pi * glLength a₀) + r} with hK
    have hKc : IsClosed K := p1ng_isClosed_disc _
    have hzK : z ∉ K := by
      rintro ⟨h1, h2⟩
      refine hz ⟨h1, ?_⟩
      rw [p1ng_norm_phi h1] at h2
      linarith
    have hlt : ∀ᶠ n in (l : Filter ℕ), Real.exp (-Real.pi * glLength (a n)) <
        (Real.exp (-Real.pi * glLength a₀) + r) / 2 :=
      ((Real.continuous_exp.tendsto _).comp ((p1pq_glLength_tendsto ha₀ ha).const_mul
        (-Real.pi))).eventually (gt_mem_nhds (by linarith))
    have hfar : ∀ {t : ℝ} {y' : S2}, y' ∉ K →
        t < (Real.exp (-Real.pi * glLength a₀) + r) / 2 →
        y' = -pt 2 ∨ t ≤ ‖nodeU_chart y'‖ := by
      intro t y' hy' ht
      by_cases h : y' = -pt 2
      · exact Or.inl h
      · right
        by_contra hcon
        push Not at hcon
        refine hy' ⟨h, ?_⟩
        rw [p1ng_norm_phi h]; linarith
    rw [p1cg_gl_far hβ a₀ W₀ (hfar hzK (by linarith))]
    refine hinl.congr' ?_
    filter_upwards [hlt, hy.eventually (hKc.isOpen_compl.mem_nhds hzK)] with n hn hn'
    exact (p1cg_gl_far hβ (a n) (W n) (hfar hn' hn)).symm

include hβ in
/-- **The glued maps converge continuously for `a_n → a ≠ 0`**, if `W` avoids `-e₂` on the second
sphere and on a disc `‖χ‖ < r` of the first sphere, `e^{-πR(a)} < r`. -/
theorem p1pq_gl_fixed (ha0 : ∀ n, a n ≠ 0) {W : ℕ → twoSpheres.S → S2} {W₀ : twoSpheres.S → S2}
    (hW : P1pqU l W W₀) {r : ℝ} (hr : Real.exp (-Real.pi * glLength a₀) < r)
    (hl : ∀ y, y ≠ -pt 2 → ‖nodeU_chart y‖ < r → W₀ (Sum.inl y) ≠ -pt 2)
    (hg : ∀ z, W₀ (Sum.inr z) ≠ -pt 2) :
    P1pqU l (fun n => p1NGl β (a n) (W n)) (p1NGl β a₀ W₀) := fun _ z hy =>
  p1pq_gl_fixed_pt hβ ha₀ ha hr hl hg hy (hW _ _ ((continuous_inl.tendsto z).comp hy))
    fun _ => hW _ _ ((continuous_inr.tendsto _).comp (p1pq_Theta_tendsto ha₀ ha ha0 hy))

end Fixed

end GWMemoir
