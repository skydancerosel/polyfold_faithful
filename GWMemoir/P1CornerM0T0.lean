import GWMemoir.P1CornerM04S

/-!
# The corner `τ₀` and the charts at `D₁₂₃` near `κ = ∞`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 2.12 and
Proposition 3.12 (p. 69), for `M̄₀,₃(ℙ¹, 1)`: the corner domains with the corner label
`τ₀ = (0 2)` (`p1cdTau 0`, the label `0` at `z_k`) are domains of the charts at `D₁₂₃`, near
the end `κ → ∞` of the `M̄₀,₄` coordinate.  This is the analogue of `GWMemoir.P1CornerM04`
and `GWMemoir.P1CornerM04S` (the corner `τ₁`, end `κ → 1`); no relabelled chart at `D₁₂₃` is
used.

**Labels.** With `τ₀` the labels `0, 1, 2` of `M̄₀,₃` sit at `z_k, z_j, z_i`, and at `D₁₂₃` at
`χ⁻¹(λ), -e₂, χ⁻¹(λκ)`.  So the points `(σ₁, σ₂, χ⁻¹(λ), -e₂, χ⁻¹(λκ))` of `D₁₂₃` are the
points `(σ₁, σ₂, z_k, z_j, z_i)` of the corner: the relabelling is `p1cmPerm0 = (3 4)`.

**Type `01`.** In the coordinate `w = χ` of the glued ghost the special points are `z_k = 1`,
the node `0`, `z_i = 1/c`, `z_j = i/c`.  The Möbius map `ψ(w) = μw/(1 + icw)`
(`p1cmPsiJ c μ`, `μ = λ(1 + ic)`) keeps the node and sends `z_j ↦ ∞`, `z_k ↦ λ`,
`z_i ↦ λ κ₀(c)` with

  `κ₀(c) = (1 + ic)/((1 + i)c) = 1/(1 - κ_s(c))`  (`p1cmKap0`, `p1cmKap0_eq`).

Its reciprocal `1/κ₀(c) = 1 - κ_s(c) = (1 + i)c/(1 + ic)` is the coordinate of `M̄₀,₄` at the
end `κ = ∞`: it is holomorphic at `c = 0` with derivative `1 + i`, and `c = κ_s(1 - 1/κ₀(c))`.

**Type `11`.** The corner sphere carries `(σ₁, σ₂, z_k, z_i, z_j) = χ⁻¹(1/c₁, i/c₁, 1, c₂, -ic₂)`.
The Möbius map `Ψ(z) = (c₁z + ic₁c₂)/(E(z))`, `E(z) = 1 + (1 + i)c₁c₂ - c₁²c₂z` (`p1cmPsiE`,
`p1cmE`), sends `1/c₁ ↦ 1`, `i/c₁ ↦ i`, `-ic₂ ↦ 0`, `1 ↦ V₁`, `c₂ ↦ V₂` (`p1cmUE`), and
`M_{c₁}` then gives the glued domain at `D₁₂₃` with `a = a₁` and

  `λ₀₁₁ = E(1)/(1 + ic₂)`,  `κ₀₁₁ = κ₀(c₂) E(c₂)/E(1)`  (`p1cmLam0_11`, `p1cmKap0_11`),

which are `λ₀(c₂) = 1/(1 + ic₂)` and `κ₀(c₂)` at `c₁ = 0`.  The map `Ψ` and the points
`V₁, V₂` serve the corner `τ₂` too (`GWMemoir.P1CornerM0T2`).

## Main results

* `p1cmKap0`, `p1cmKap0A a₂ = κ₀(c(a₂))`; **`p1cmKap0_cr`**: `κ₀(c)` is the cross-ratio
  `(z_k, z_j, node; z_i)`; **`p1cmKap0_inv`**: `1/κ₀ = 1 - κ_s`; the inverse
  **`p1cmKap_kap0`**, **`p1cmKap0_kap`**; `p1cmKap0_inv_hasDerivAt`, `p1cmKap0_inv_analyticAt`;
  **`p1cmKap0A_inv_tendsto`**, **`p1cmKap0A_norm_tendsto`**: `κ₀(c(a₂)) → ∞` as `a₂ → 0`.
* **`p1cmIso01c_τ0`**, `p1cmIso01_τ0`, **`p1cmIso01F_τ0`**: `p1CDom01 a₂` (relabelled by `(3 4)`)
  `≅ p1TripDom0 λ κ₀(c(a₂))` for every `λ` with `κ₀ ∈ Λ_λ`, and the forgetful form with the
  label `τ₀`; `p1cm0_lam_one`, `p1cm0_lam0`: the charts `λ = 1` and `λ = λ₀(c)` qualify.
* **`p1cm_iso01_near_τ0`**: for `0 < |a₂| < 1/2`, `5 < |κ₀(c(a₂))|` and the isomorphism in the
  chart `λ = 1`; **`p1cm_iso01_of_kap_τ0`**: conversely every `κ` with `5 < |κ|` is
  `κ₀(c)` for the admissible `c = κ_s(1 - 1/κ)`.
* **`p1cmIso11_τ0`**, **`p1cmIso11F_τ0`**: `p1CDom11 a₁ a₂` (relabelled by `(3 4)`)
  `≅ p1TripDomSa a₁ λ₀₁₁ κ₀₁₁`, with `κ₀₁₁ ∈ Λ_{λ₀₁₁}` (`p1cm0_lam11`);
  **`p1cmKap0_11_inv_tendsto`**, `p1cmKap0_11_norm_tendsto`, `p1cmLam0_11_tendsto`: as
  `(a₁, a₂) → 0`, `κ₀₁₁ → ∞` and `λ₀₁₁ → 1`.
* Witnesses at `a₂ = 1/4`, `a₂ = 1/8`, `κ = 10`, and `(a₁, a₂) = (1/4, 1/8)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

/-! ## 1. Elementary bounds -/

lemma p1cm0_norm_one_add_I_le : ‖(1 : ℂ) + Complex.I‖ ≤ 2 := by
  have := norm_add_le (1 : ℂ) Complex.I
  rw [norm_one, Complex.norm_I] at this
  linarith

lemma p1cm0_norm_one_add_I_mul_le' {c : ℂ} (hc : ‖c‖ < 1 / 4) : ‖1 + Complex.I * c‖ ≤ 5 / 4 := by
  have := p1cm_norm_one_add_I_mul_le c
  linarith

lemma p1cm0_norm_one_add_I_mul_ge' {c : ℂ} (hc : ‖c‖ < 1 / 4) : 3 / 4 ≤ ‖1 + Complex.I * c‖ := by
  have := p1cm_norm_one_add_I_mul_ge c
  linarith

/-- `‖(1 + i)c‖ ≤ 2‖c‖`. -/
lemma p1cm0_norm_one_add_I_mul_c (c : ℂ) : ‖(1 + Complex.I) * c‖ ≤ 2 * ‖c‖ := by
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right p1cm0_norm_one_add_I_le (norm_nonneg c)

/-- **A point of `Λ_λ`** from `κ ∉ {0, 1}`, `1/7 ≤ |λ|`, `1/7 ≤ |λκ|`. -/
lemma p1cm0_lam_of {l κ : ℂ} (h0 : κ ≠ 0) (h1 : κ ≠ 1) (hl : 1 / 7 ≤ ‖l‖)
    (hlk : 1 / 7 ≤ ‖l * κ‖) : P1TripLam l κ :=
  ⟨h0, h1, lt_of_lt_of_le p1cm_exp_lt hl, lt_of_lt_of_le p1cm_exp_lt hlk⟩

/-- A property of the gluing parameters `0 < |a| < 1/2` holds near `a = 0`, `a ≠ 0`. -/
lemma p1cm0_eventually {P : ℂ → Prop} (h : ∀ a, a ≠ 0 → ‖a‖ < 1 / 2 → P a) :
    ∀ᶠ a in 𝓝[≠] (0 : ℂ), P a := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))]
    with a ha hb
  exact h a ha (mem_ball_zero_iff.1 hb)

/-- `‖f‖ → ∞` once `f⁻¹ → 0` and `f ≠ 0` eventually. -/
lemma p1cm0_norm_tendsto_atTop {α : Type*} {L : Filter α} {f : α → ℂ}
    (h : Tendsto (fun x => (f x)⁻¹) L (𝓝 0)) (h0 : ∀ᶠ x in L, f x ≠ 0) :
    Tendsto (fun x => ‖f x‖) L atTop := by
  have h1 : Tendsto (fun x => ‖(f x)⁻¹‖) L (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa using h.norm, ?_⟩
    filter_upwards [h0] with x hx
    exact norm_pos_iff.2 (inv_ne_zero hx)
  have h2 := h1.inv_tendsto_nhdsGT_zero
  refine h2.congr fun x => ?_
  simp [norm_inv]

/-! ## 2. The ghost coordinate `κ₀` -/

/-- **The `M̄₀,₄` coordinate of the glued ghost of type `01` for the corner `τ₀`**:
`κ₀(c) = (1 + ic)/((1 + i)c)`. -/
def p1cmKap0 (c : ℂ) : ℂ := (1 + Complex.I * c) / ((1 + Complex.I) * c)

/-- `κ₀(c(a₂))`, the ghost coordinate as a function of the gluing parameter. -/
def p1cmKap0A (a₂ : ℂ) : ℂ := p1cmKap0 (nodeSa_c a₂)

/-- **The scaling `λ₀(c) = 1/(1 + ic)`**, for which the ghost map is `w ↦ w/(1 + icw)`. -/
def p1cmLam0 (c : ℂ) : ℂ := 1 / (1 + Complex.I * c)

lemma p1cm0_one_sub_kap {c : ℂ} (hc : 1 + Complex.I * c ≠ 0) :
    1 - p1cmKap c = (1 + Complex.I) * c / (1 + Complex.I * c) := by
  have hc' : 1 + c * Complex.I ≠ 0 := by rwa [mul_comm]
  unfold p1cmKap
  field_simp
  ring

/-- **`κ₀ = 1/(1 - κ_s)`.** -/
theorem p1cmKap0_eq {c : ℂ} (hc : 1 + Complex.I * c ≠ 0) :
    p1cmKap0 c = 1 / (1 - p1cmKap c) := by
  rw [p1cm0_one_sub_kap hc, one_div_div]
  rfl

/-- **`1/κ₀ = 1 - κ_s`**: the coordinate of `M̄₀,₄` at the end `κ = ∞`. -/
theorem p1cmKap0_inv {c : ℂ} (hc : 1 + Complex.I * c ≠ 0) :
    (p1cmKap0 c)⁻¹ = 1 - p1cmKap c := by
  rw [p1cmKap0_eq hc, one_div, inv_inv]

lemma p1cm0_one_add_I_mul_kap {x : ℂ} (hx : 1 + Complex.I * x ≠ 0) :
    1 + Complex.I * p1cmKap x = (1 + Complex.I) / (1 + Complex.I * x) := by
  have hx' : 1 + x * Complex.I ≠ 0 := by rwa [mul_comm]
  unfold p1cmKap
  field_simp
  ring

/-- **The inverse of `κ₀`**: `c = κ_s(1 - 1/κ₀(c))`. -/
theorem p1cmKap_kap0 {c : ℂ} (hc : 1 + Complex.I * c ≠ 0) :
    p1cmKap (1 - (p1cmKap0 c)⁻¹) = c := by
  rw [p1cmKap0_inv hc, sub_sub_cancel, p1cmKap_kap hc]

/-- **The inverse of `κ₀`**: `κ₀(κ_s(1 - 1/κ)) = κ`. -/
theorem p1cmKap0_kap {κ : ℂ} (hκ : 1 + Complex.I * (1 - κ⁻¹) ≠ 0) :
    p1cmKap0 (p1cmKap (1 - κ⁻¹)) = κ := by
  have h2 : 1 + Complex.I * p1cmKap (1 - κ⁻¹) ≠ 0 := by
    rw [p1cm0_one_add_I_mul_kap hκ]; exact div_ne_zero p1tco_one_add_I_ne hκ
  rw [p1cmKap0_eq h2, p1cmKap_kap hκ, sub_sub_cancel, one_div, inv_inv]

/-- **`κ₀(c)` is the cross-ratio `(z_k, z_j, node; z_i)` of the glued ghost of type `01`**, read
in `χ`: `(1, i/c, 0; 1/c)`. -/
theorem p1cmKap0_cr {c : ℂ} (hc0 : c ≠ 0) (hc : ‖c‖ < 1) :
    p1cco_cr (nodeU_chart (pt 0)) (nodeU_chart (p1cdQ c)) (nodeU_chart (pt 2))
      (nodeU_chart (p1cdP c)) = p1cmKap0 c := by
  rw [p1cdP, p1cdQ, nodeSa_chi_chi_symm, nodeSa_chi_chi_symm, p1cd_chi_pt0, p1cd_chi_pt2]
  have hI : c - Complex.I ≠ 0 := sub_ne_zero.2 (p1tco_ne_I hc)
  have hI' : Complex.I - c ≠ 0 := sub_ne_zero.2 (Ne.symm (p1tco_ne_I hc))
  have h1I : (1 : ℂ) - Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have h2 := p1tco_one_add_I_ne
  unfold p1cco_cr p1cmKap0
  rw [sub_zero, sub_zero, div_eq_div_iff]
  · field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  · rw [show 1 / c - Complex.I / c = (1 - Complex.I) / c by ring]
    exact mul_ne_zero (div_ne_zero h1I hc0) one_ne_zero
  · exact mul_ne_zero h2 hc0

/-- **`1/κ₀` has derivative `1 + i` at `c = 0`**: a local coordinate at `κ = ∞`. -/
theorem p1cmKap0_inv_hasDerivAt :
    HasDerivAt (fun c => (p1cmKap0 c)⁻¹) (1 + Complex.I) 0 := by
  have h : HasDerivAt (fun c => 1 - p1cmKap c) (1 + Complex.I) 0 := by
    simpa using p1cmKap_hasDerivAt.const_sub 1
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with c hc
  exact p1cmKap0_inv (p1cm_one_add_I_mul_ne (mem_ball_zero_iff.1 hc))

/-- **`1/κ₀` is analytic at `c = 0`**, with value `0`. -/
theorem p1cmKap0_inv_analyticAt : AnalyticAt ℂ (fun c => (p1cmKap0 c)⁻¹) 0 := by
  refine ((analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) 0).sub
    p1cmKap_analyticAt).congr ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with c hc
  rw [Pi.sub_apply]
  exact (p1cmKap0_inv (p1cm_one_add_I_mul_ne (mem_ball_zero_iff.1 hc))).symm

/-- `κ₀(c) ≠ 0` for admissible `c`. -/
lemma p1cmKap0_ne_zero {c : ℂ} (hc : P1cdPar c) : p1cmKap0 c ≠ 0 :=
  div_ne_zero (p1cm_one_add_I_mul_ne hc.lt1) (mul_ne_zero p1tco_one_add_I_ne hc.ne0)

/-- `κ₀(c) ≠ 1` for admissible `c`. -/
lemma p1cmKap0_ne_one {c : ℂ} (hc : P1cdPar c) : p1cmKap0 c ≠ 1 := by
  rw [p1cmKap0, Ne, div_eq_one_iff_eq (mul_ne_zero p1tco_one_add_I_ne hc.ne0)]
  intro h
  exact hc.ne1 (by linear_combination -h)

/-! ## 3. `κ₀` along the gluing parameter -/

lemma p1cm0_c_ne {a : ℂ} (h0 : a ≠ 0) (h : ‖a‖ < 1 / 2) : 1 + Complex.I * nodeSa_c a ≠ 0 :=
  p1cm_one_add_I_mul_ne (by linarith [p1cm_c_lt h0 h])

/-- **`1/κ₀(c(a₂)) → 0` as `a₂ → 0`.** -/
theorem p1cmKap0A_inv_tendsto : Tendsto (fun a => (p1cmKap0A a)⁻¹) (𝓝[≠] 0) (𝓝 0) := by
  have h := p1cmKapA_tendsto.const_sub (1 : ℂ)
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [p1cm0_eventually (fun _ h0 h => p1cm0_c_ne h0 h)] with a ha
  exact (p1cmKap0_inv ha).symm

/-- **`|κ₀(c(a₂))| → ∞` as `a₂ → 0`**: the corner charts of type `01` for `τ₀` approach the end
`κ = ∞` of the charts at `D₁₂₃`. -/
theorem p1cmKap0A_norm_tendsto : Tendsto (fun a => ‖p1cmKap0A a‖) (𝓝[≠] 0) atTop :=
  p1cm0_norm_tendsto_atTop p1cmKap0A_inv_tendsto
    (p1cm0_eventually fun _ h0 h => p1cmKap0_ne_zero (p1cdPar_c h0 h))

/-- **For `0 < |a₂| < 1/2`, `5 < |κ₀(c(a₂))|`.** -/
theorem p1cm_kap0A_near {a₂ : ℂ} (h0 : a₂ ≠ 0) (h : ‖a₂‖ < 1 / 2) : 5 < ‖p1cmKap0A a₂‖ := by
  have hinv : (p1cmKap0A a₂)⁻¹ = 1 - p1cmKapA a₂ := p1cmKap0_inv (p1cm0_c_ne h0 h)
  have hn := p1cm_kapA_near h0 h
  have h1 : ‖(p1cmKap0A a₂)⁻¹‖ < 1 / 5 := by rw [hinv, norm_sub_rev]; exact hn.2
  have hpos : 0 < ‖p1cmKap0A a₂‖ := norm_pos_iff.2 (p1cmKap0_ne_zero (p1cdPar_c h0 h))
  rw [norm_inv] at h1
  have := (inv_lt_comm₀ hpos (by norm_num)).1 h1
  linarith [show ((1 : ℝ) / 5)⁻¹ = 5 by norm_num]

/-! ## 4. The parameter region at `κ₀` -/

/-- `|κ₀(c)| ≥ 3/2` for `0 < |c| < 1/4`. -/
lemma p1cm0_norm_kap_ge {c : ℂ} (hc0 : c ≠ 0) (hc : ‖c‖ < 1 / 4) : 3 / 2 ≤ ‖p1cmKap0 c‖ := by
  have hd : 0 < ‖(1 + Complex.I) * c‖ := norm_pos_iff.2 (mul_ne_zero p1tco_one_add_I_ne hc0)
  rw [p1cmKap0, norm_div, le_div_iff₀ hd]
  have h1 := p1cm0_norm_one_add_I_mul_ge' hc
  have h2 := p1cm0_norm_one_add_I_mul_c c
  nlinarith

/-- **The chart `λ = 1`**: `κ₀(c) ∈ Λ₁` for `0 < |c| < 1/4`. -/
theorem p1cm0_lam_one {c : ℂ} (hc0 : c ≠ 0) (hc : ‖c‖ < 1 / 4) : P1TripLam 1 (p1cmKap0 c) := by
  have hc' : P1cdPar c := ⟨hc0, by linarith⟩
  refine p1cm0_lam_of (p1cmKap0_ne_zero hc') (p1cmKap0_ne_one hc') (by rw [norm_one]; norm_num) ?_
  rw [one_mul]; linarith [p1cm0_norm_kap_ge hc0 hc]

/-- `λ₀(c) κ₀(c) = 1/((1 + i)c)`. -/
lemma p1cmLam0_mul_kap0 {c : ℂ} (hc : 1 + Complex.I * c ≠ 0) :
    p1cmLam0 c * p1cmKap0 c = 1 / ((1 + Complex.I) * c) := by
  unfold p1cmLam0 p1cmKap0
  rw [one_div_mul_eq_div, div_div, mul_comm ((1 + Complex.I) * c), ← div_div, div_self hc]

/-- **The chart `λ = λ₀(c)`**: `κ₀(c) ∈ Λ_{λ₀(c)}` for `0 < |c| < 1/4`. -/
theorem p1cm0_lam0 {c : ℂ} (hc0 : c ≠ 0) (hc : ‖c‖ < 1 / 4) :
    P1TripLam (p1cmLam0 c) (p1cmKap0 c) := by
  have hc' : P1cdPar c := ⟨hc0, by linarith⟩
  have h1 := p1cm_one_add_I_mul_ne hc'.lt1
  refine p1cm0_lam_of (p1cmKap0_ne_zero hc') (p1cmKap0_ne_one hc') ?_ ?_
  · rw [p1cmLam0, norm_div, norm_one, le_div_iff₀ (norm_pos_iff.2 h1)]
    linarith [p1cm0_norm_one_add_I_mul_le' hc]
  · rw [p1cmLam0_mul_kap0 h1, norm_div, norm_one,
      le_div_iff₀ (norm_pos_iff.2 (mul_ne_zero p1tco_one_add_I_ne hc0))]
    linarith [p1cm0_norm_one_add_I_mul_c c]

/-! ## 5. The ghost map `ψ(w) = μw/(1 + icw)` -/

section PsiJ

variable {c μ : ℂ}

lemma p1cm0_hr (hc : c ≠ 0) : Complex.I * c ≠ 0 := mul_ne_zero Complex.I_ne_zero hc

lemma p1cm0_hd (hμ : μ ≠ 0) : μ * 1 - 0 * (Complex.I * c) ≠ 0 := by simpa using hμ

/-- **The ghost map** `ψ(w) = μw/(1 + icw)`: `i/c ↦ ∞`, `0 ↦ 0`. -/
def p1cmPsiJ (c μ : ℂ) (hc : c ≠ 0) (hμ : μ ≠ 0) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ :=
  nodeSaMfd_mobD (p1cm0_hr hc) (p1cm0_hd (c := c) hμ)

theorem p1cmPsiJ_holo (hc : c ≠ 0) (hμ : μ ≠ 0) (y : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1cmPsiJ c μ hc hμ) y).comp (jStdMap y) =
      (jStdMap (p1cmPsiJ c μ hc hμ y)).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1cmPsiJ c μ hc hμ) y) :=
  (nodeSaMfd_mob_smooth (p1cm0_hr hc) (p1cm0_hd (c := c) hμ) y).2

lemma p1cm0_pole (hc : c ≠ 0) : -1 / (Complex.I * c) = Complex.I / c := by
  rw [div_eq_div_iff (p1cm0_hr hc) hc]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- `ψ(χ⁻¹ w) = χ⁻¹(μw/(1 + icw))` for `w ≠ i/c`. -/
lemma p1cmPsiJ_chi (hc : c ≠ 0) (hμ : μ ≠ 0) {w : ℂ} (hw : w ≠ Complex.I / c) :
    p1cmPsiJ c μ hc hμ (nodeU_chart.symm w) =
      nodeU_chart.symm (μ * w / (1 + Complex.I * c * w)) := by
  change nodeSaMfd_mob μ 0 (Complex.I * c) 1 (nodeU_chart.symm w) = _
  rw [nodeSaMfd_mob_of (nodeSa_chi_symm_ne w)
    (by rw [nodeSa_chi_chi_symm, p1cm0_pole hc]; exact hw), nodeSa_chi_chi_symm]
  congr 1
  unfold nodeSaMfd_F
  congr 1 <;> ring

/-- `ψ(z_j) = -e₂`: the point `z_j = χ⁻¹(i/c)` goes to `∞`. -/
lemma p1cmPsiJ_Q (hc : c ≠ 0) (hμ : μ ≠ 0) : p1cmPsiJ c μ hc hμ (p1cdQ c) = -pt 2 := by
  change nodeSaMfd_mob μ 0 (Complex.I * c) 1 (p1cdQ c) = _
  exact nodeSaMfd_mob_pole (nodeSa_chi_symm_ne _)
    (by rw [p1cdQ, nodeSa_chi_chi_symm, p1cm0_pole hc])

/-- `ψ(e₂) = e₂`: the node stays. -/
lemma p1cmPsiJ_pt2 (hc : c ≠ 0) (hμ : μ ≠ 0) : p1cmPsiJ c μ hc hμ (pt 2) = pt 2 := by
  rw [p1cd_pt2_eq, p1cmPsiJ_chi hc hμ (Ne.symm (div_ne_zero Complex.I_ne_zero hc))]
  simp

/-- `ψ(z_k) = χ⁻¹(μ/(1 + ic))`. -/
lemma p1cmPsiJ_pt0 (hc : P1cdPar c) (hμ : μ ≠ 0) :
    p1cmPsiJ c μ hc.ne0 hμ (pt 0) = nodeU_chart.symm (μ / (1 + Complex.I * c)) := by
  rw [p1cd_pt0_eq, p1cmPsiJ_chi hc.ne0 hμ (Ne.symm hc.I_div_neI), mul_one, mul_one]

/-- `ψ(z_i) = χ⁻¹(μ/((1 + i)c))`. -/
lemma p1cmPsiJ_P (hc : P1cdPar c) (hμ : μ ≠ 0) :
    p1cmPsiJ c μ hc.ne0 hμ (p1cdP c) = nodeU_chart.symm (μ / ((1 + Complex.I) * c)) := by
  rw [p1cdP, p1cmPsiJ_chi hc.ne0 hμ hc.inv_ne_I_div]
  congr 1
  have h0 := hc.ne0
  have h2 := p1tco_one_add_I_ne
  field_simp

end PsiJ

/-! ## 6. The domain of type `01` is a domain at `D₁₂₃` near `κ = ∞` -/

/-- **The relabelling** `(3 4)`: the points `(σ₁, σ₂, χ⁻¹(λ), -e₂, χ⁻¹(λκ))` of `D₁₂₃` are the
points `(σ₁, σ₂, z_k, z_j, z_i)` of the corner. -/
def p1cmPerm0 : Equiv.Perm (Fin 5) := Equiv.swap 3 4

/-- **The labels match**: the forgetful labels of `D₁₂₃` are those of the corner label
`τ₀ = (0 2)` (`p1cdTau 0`). -/
theorem p1cmPerm0_lab (i : Fin 3) : p1cmPerm0 (p1TripLab i) = p1cdLab (p1cdTau 0) i := by
  fin_cases i <;> decide

section Iso01

variable {c l : ℂ} (hc : P1cdPar c)

include hc in
lemma p1cm0_mu_ne (hl : l ≠ 0) : l * (1 + Complex.I * c) ≠ 0 :=
  mul_ne_zero hl (p1cm_one_add_I_mul_ne hc.lt1)

include hc in
lemma p1cm0_psi_pt0 (hl : l ≠ 0) :
    p1cmPsiJ c (l * (1 + Complex.I * c)) hc.ne0 (p1cm0_mu_ne hc hl) (pt 0) =
      nodeU_chart.symm l := by
  rw [p1cmPsiJ_pt0 hc, mul_div_assoc, div_self (p1cm_one_add_I_mul_ne hc.lt1), mul_one]

include hc in
lemma p1cm0_psi_P (hl : l ≠ 0) :
    p1cmPsiJ c (l * (1 + Complex.I * c)) hc.ne0 (p1cm0_mu_ne hc hl) (p1cdP c) =
      nodeU_chart.symm (l * p1cmKap0 c) := by
  rw [p1cmPsiJ_P hc, p1cmKap0, mul_div_assoc]

/-- **The domain of type `01` is the domain at `D₁₂₃` with ghost coordinate `κ₀(c)`**: for every
`λ` with `κ₀(c) ∈ Λ_λ`, the identity on the main sphere and `ψ` with `μ = λ(1 + ic)` on the
ghost form an isomorphism `p1CDom01c c` (relabelled by `(3 4)`) `≅ p1TripDom0 λ κ₀(c)`. -/
def p1cmIso01c_τ0 (h : P1TripLam l (p1cmKap0 c)) :
    ((p1CDom01c c hc).relabelMarked p1cmPerm0).Iso (p1TripDom0 l (p1cmKap0 c) h) :=
  p1cmTwoIso (p1cdAdm01 hc) (p1TripMarked_adm_lam h) p1cmPerm0 (Diffeomorph.refl _ _ _)
    (p1cmPsiJ c (l * (1 + Complex.I * c)) hc.ne0 (p1cm0_mu_ne hc (p1tco_lam_ne_zero h)))
    p1cm_holo_refl (p1cmPsiJ_holo _ _) rfl (p1cmPsiJ_pt2 _ _) (by
      have hl := p1tco_lam_ne_zero h
      intro i
      fin_cases i
      · rfl
      · rfl
      · change Sum.inr (p1cmPsiJ c (l * (1 + Complex.I * c)) _ _ (pt 0)) =
          Sum.inr (nodeU_chart.symm l)
        rw [p1cm0_psi_pt0 hc hl]
      · change Sum.inr (p1cmPsiJ c (l * (1 + Complex.I * c)) _ _ (p1cdQ c)) = Sum.inr (-pt 2)
        rw [p1cmPsiJ_Q]
      · change Sum.inr (p1cmPsiJ c (l * (1 + Complex.I * c)) _ _ (p1cdP c)) =
          Sum.inr (nodeU_chart.symm (l * p1cmKap0 c))
        rw [p1cm0_psi_P hc hl])

lemma p1cmIso01c_τ0_inl (h : P1TripLam l (p1cmKap0 c)) (x : S2) :
    (p1cmIso01c_τ0 hc h).φ (Sum.inl x) = Sum.inl x := rfl

lemma p1cmIso01c_τ0_inr (h : P1TripLam l (p1cmKap0 c)) (x : S2) :
    (p1cmIso01c_τ0 hc h).φ (Sum.inr x) =
      Sum.inr (p1cmPsiJ c (l * (1 + Complex.I * c)) hc.ne0
        (p1cm0_mu_ne hc (p1tco_lam_ne_zero h)) x) := rfl

/-- **The forgetful domains over the constant `c`**, with the label `τ₀`. -/
def p1cmIso01cF_τ0 (h : P1TripLam l (p1cmKap0 c)) :
    ((p1CDom01c c hc).forgetMarked (p1cdLab (p1cdTau 0))).Iso (p1TripDom0F l (p1cmKap0 c) h) :=
  p1cmForgetIso (p1cmIso01c_τ0 hc h) _ _ p1cmPerm0_lab

end Iso01

/-- **The domain of type `01`**, `0 < |a₂| < 1/2`: `p1CDom01 a₂` (relabelled by `(3 4)`)
`≅ p1TripDom0 λ κ₀(c(a₂))`. -/
def p1cmIso01_τ0 {a₂ l : ℂ} (h0 : a₂ ≠ 0) (h : ‖a₂‖ < 1 / 2) (hl : P1TripLam l (p1cmKap0A a₂)) :
    ((p1CDom01 a₂ h0 h).relabelMarked p1cmPerm0).Iso (p1TripDom0 l (p1cmKap0A a₂) hl) :=
  p1cmIso01c_τ0 (p1cdPar_c h0 h) hl

/-- **The forgetful domains**: `p1CDom01F τ₀ a₂ ≅ p1TripDom0F λ κ₀(c(a₂))`, `τ₀ = (0 2)`. -/
def p1cmIso01F_τ0 {a₂ l : ℂ} (h0 : a₂ ≠ 0) (h : ‖a₂‖ < 1 / 2)
    (hl : P1TripLam l (p1cmKap0A a₂)) :
    (p1CDom01F (p1cdTau 0) a₂ h0 h).Iso (p1TripDom0F l (p1cmKap0A a₂) hl) :=
  p1cmForgetIso (p1cmIso01_τ0 h0 h hl) _ _ p1cmPerm0_lab

/-- **The domains of type `01` are domains at `D₁₂₃` near `κ = ∞`**: for `0 < |a₂| < 1/2` the
coordinate `κ = κ₀(c(a₂))` satisfies `5 < |κ|`, and `p1CDom01 a₂ ≅ p1TripDom0 1 κ`
(relabelled by `(3 4)`), and the same for the forgetful domains with the label `τ₀`. -/
theorem p1cm_iso01_near_τ0 {a₂ : ℂ} (h0 : a₂ ≠ 0) (h : ‖a₂‖ < 1 / 2) :
    5 < ‖p1cmKap0A a₂‖ ∧
      Nonempty (((p1CDom01 a₂ h0 h).relabelMarked p1cmPerm0).Iso
        (p1TripDom0 1 (p1cmKap0A a₂) (p1cm0_lam_one (nodeSa_c_ne_zero _) (p1cm_c_lt h0 h)))) ∧
      Nonempty ((p1CDom01F (p1cdTau 0) a₂ h0 h).Iso
        (p1TripDom0F 1 (p1cmKap0A a₂) (p1cm0_lam_one (nodeSa_c_ne_zero _) (p1cm_c_lt h0 h)))) :=
  ⟨p1cm_kap0A_near h0 h, ⟨p1cmIso01_τ0 h0 h _⟩, ⟨p1cmIso01F_τ0 h0 h _⟩⟩

/-! ## 7. Every ghost coordinate with `|κ| > 5` comes from a corner domain of type `01` -/

/-- **For `5 < |κ|`, `c = κ_s(1 - 1/κ)` is admissible**, `|c| < 1/4`, and `κ₀(c) = κ`. -/
theorem p1cm_kap0_inv {κ : ℂ} (hκ : 5 < ‖κ‖) :
    P1cdPar (p1cmKap (1 - κ⁻¹)) ∧ ‖p1cmKap (1 - κ⁻¹)‖ < 1 / 4 ∧
      p1cmKap0 (p1cmKap (1 - κ⁻¹)) = κ := by
  have hpos : 0 < ‖κ‖ := by linarith
  have hκ0 : κ ≠ 0 := norm_pos_iff.1 hpos
  have hn : ‖(1 - κ⁻¹) - 1‖ < 1 / 5 := by
    rw [sub_sub_cancel_left, norm_neg, norm_inv]
    rw [inv_lt_comm₀ hpos (by norm_num)]
    norm_num
    linarith
  have hne : 1 - κ⁻¹ ≠ 1 := by
    intro e; apply inv_ne_zero hκ0; linear_combination -e
  obtain ⟨hc, hc4, -⟩ := p1cm_kap_inv hn hne
  have hd := p1cm_norm_one_add_I_mul_ge' hn
  have hd0 : 1 + Complex.I * (1 - κ⁻¹) ≠ 0 := by
    intro h; rw [h, norm_zero] at hd; linarith
  exact ⟨hc, hc4, p1cmKap0_kap hd0⟩

/-- An isomorphism `p1CDom01c c ≅ p1TripDom0 λ κ` (relabelled by `(3 4)`) whenever `κ = κ₀(c)`,
and the same for the forgetful domains. -/
theorem p1cm_iso01_of_eq_τ0 {c l κ : ℂ} (hc : P1cdPar c) (e : p1cmKap0 c = κ)
    (h : P1TripLam l κ) :
    Nonempty (((p1CDom01c c hc).relabelMarked p1cmPerm0).Iso (p1TripDom0 l κ h)) ∧
      Nonempty (((p1CDom01c c hc).forgetMarked (p1cdLab (p1cdTau 0))).Iso
        (p1TripDom0F l κ h)) := by
  subst e
  exact ⟨⟨p1cmIso01c_τ0 hc h⟩, ⟨p1cmIso01cF_τ0 hc h⟩⟩

/-- **Every domain at `D₁₂₃` with `5 < |κ|` is a corner domain of type `01`**:
`p1TripDom0 λ κ ≅ p1CDom01c (κ_s(1 - 1/κ))` (relabelled by `(3 4)`), and the same for the
forgetful domains with the label `τ₀`. -/
theorem p1cm_iso01_of_kap_τ0 {l κ : ℂ} (hκ : 5 < ‖κ‖) (h : P1TripLam l κ) :
    ∃ hc : P1cdPar (p1cmKap (1 - κ⁻¹)),
      Nonempty (((p1CDom01c (p1cmKap (1 - κ⁻¹)) hc).relabelMarked p1cmPerm0).Iso
        (p1TripDom0 l κ h)) ∧
      Nonempty (((p1CDom01c (p1cmKap (1 - κ⁻¹)) hc).forgetMarked (p1cdLab (p1cdTau 0))).Iso
        (p1TripDom0F l κ h)) := by
  obtain ⟨hc, -, e⟩ := p1cm_kap0_inv hκ
  exact ⟨hc, p1cm_iso01_of_eq_τ0 hc e h⟩

/-! ## 8. The Möbius map `Ψ` of the corner sphere (types `11` of `τ₀` and `τ₂`) -/

/-- `E(z) = 1 + (1 + i)c₁c₂ - c₁²c₂z`, the denominator of `Ψ`. -/
def p1cmE (c₁ c₂ z : ℂ) : ℂ := 1 + (1 + Complex.I) * c₁ * c₂ - c₁ ^ 2 * c₂ * z

/-- `V₁ = c₁(1 + ic₂)/E(1)`, the image of `z_k = 1`. -/
def p1cmV1 (c₁ c₂ : ℂ) : ℂ := c₁ * (1 + Complex.I * c₂) / p1cmE c₁ c₂ 1

/-- `V₂ = (1 + i)c₁c₂/E(c₂)`, the image of `z_i = c₂`. -/
def p1cmV2 (c₁ c₂ : ℂ) : ℂ := (1 + Complex.I) * c₁ * c₂ / p1cmE c₁ c₂ c₂

/-- The images of the five corner points `1/c₁, i/c₁, 1, c₂, -ic₂` under `Ψ`. -/
def p1cmUE (c₁ c₂ : ℂ) : Fin 5 → ℂ := ![1, Complex.I, p1cmV1 c₁ c₂, p1cmV2 c₁ c₂, 0]

lemma p1cmE_zero (c₂ z : ℂ) : p1cmE 0 c₂ z = 1 := by simp [p1cmE]

/-- `|E(z)| > 3/4` for `|c₁|, |c₂| < 1/4`, `|z| ≤ 1`. -/
lemma p1cm_norm_E {c₁ c₂ z : ℂ} (h1 : ‖c₁‖ < 1 / 4) (h2 : ‖c₂‖ < 1 / 4) (hz : ‖z‖ ≤ 1) :
    3 / 4 < ‖p1cmE c₁ c₂ z‖ := by
  have n1 := norm_nonneg c₁
  have n2 := norm_nonneg c₂
  have n3 := norm_nonneg z
  have h12 : ‖c₁‖ * ‖c₂‖ ≤ 1 / 16 := by nlinarith
  have hA : ‖(1 + Complex.I) * c₁ * c₂‖ ≤ 1 / 8 := by
    rw [mul_assoc, norm_mul, norm_mul]
    have := p1cm0_norm_one_add_I_le
    nlinarith [norm_nonneg ((1 : ℂ) + Complex.I)]
  have hB : ‖c₁ ^ 2 * c₂ * z‖ ≤ 1 / 64 := by
    rw [norm_mul, norm_mul, norm_pow]
    have : ‖c₁‖ ^ 2 * ‖c₂‖ ≤ 1 / 64 := by nlinarith
    nlinarith
  set x := (1 + Complex.I) * c₁ * c₂ - c₁ ^ 2 * c₂ * z with hx
  have e : p1cmE c₁ c₂ z = 1 + x := by rw [hx]; unfold p1cmE; ring
  have h3 : ‖x‖ ≤ 1 / 8 + 1 / 64 := (norm_sub_le _ _).trans (add_le_add hA hB)
  have h4 := norm_sub_le (1 + x) x
  rw [add_sub_cancel_right, norm_one] at h4
  rw [e]
  linarith

lemma p1cmE_ne {c₁ c₂ z : ℂ} (h1 : ‖c₁‖ < 1 / 4) (h2 : ‖c₂‖ < 1 / 4) (hz : ‖z‖ ≤ 1) :
    p1cmE c₁ c₂ z ≠ 0 := by
  intro h; have := p1cm_norm_E h1 h2 hz; rw [h, norm_zero] at this; linarith

section PsiE

variable {c₁ c₂ : ℂ}

lemma p1cm_norm_c12 (h1 : ‖c₁‖ < 1 / 4) (h2 : ‖c₂‖ < 1 / 4) : ‖c₁ * c₂‖ < 1 := by
  rw [norm_mul]; nlinarith [norm_nonneg c₁, norm_nonneg c₂]

lemma p1cm_one_add_c12 (h1 : ‖c₁‖ < 1 / 4) (h2 : ‖c₂‖ < 1 / 4) : 1 + c₁ * c₂ ≠ 0 := by
  intro h
  exact p1tco_ne_of_norm_lt_one (p1cm_norm_c12 h1 h2) (u := -1) (by simp)
    (by linear_combination h)

lemma p1cm_one_add_I_c12 (h1 : ‖c₁‖ < 1 / 4) (h2 : ‖c₂‖ < 1 / 4) :
    1 + Complex.I * (c₁ * c₂) ≠ 0 :=
  p1cm_one_add_I_mul_ne (p1cm_norm_c12 h1 h2)

lemma p1cm_hrE (h10 : c₁ ≠ 0) (h20 : c₂ ≠ 0) : -(c₁ ^ 2 * c₂) ≠ 0 :=
  neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 h10) h20)

lemma p1cm_detE : c₁ * (1 + (1 + Complex.I) * c₁ * c₂) - Complex.I * c₁ * c₂ * -(c₁ ^ 2 * c₂) =
    c₁ * (1 + c₁ * c₂) * (1 + Complex.I * (c₁ * c₂)) := by
  ring_nf

lemma p1cm_hdE (h10 : c₁ ≠ 0) (h1 : ‖c₁‖ < 1 / 4) (h2 : ‖c₂‖ < 1 / 4) :
    c₁ * (1 + (1 + Complex.I) * c₁ * c₂) - Complex.I * c₁ * c₂ * -(c₁ ^ 2 * c₂) ≠ 0 := by
  rw [p1cm_detE]
  exact mul_ne_zero (mul_ne_zero h10 (p1cm_one_add_c12 h1 h2)) (p1cm_one_add_I_c12 h1 h2)

/-- **The Möbius map** `Ψ(z) = (c₁z + ic₁c₂)/E(z)` of the corner sphere: `1/c₁ ↦ 1`,
`i/c₁ ↦ i`, `-ic₂ ↦ 0`. -/
def p1cmPsiE (h10 : c₁ ≠ 0) (h1 : ‖c₁‖ < 1 / 4) (h20 : c₂ ≠ 0) (h2 : ‖c₂‖ < 1 / 4) :
    Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ :=
  nodeSaMfd_mobD (p1cm_hrE h10 h20) (p1cm_hdE h10 h1 h2)

theorem p1cmPsiE_holo (h10 : c₁ ≠ 0) (h1 : ‖c₁‖ < 1 / 4) (h20 : c₂ ≠ 0) (h2 : ‖c₂‖ < 1 / 4)
    (y : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1cmPsiE h10 h1 h20 h2) y).comp (jStdMap y) =
      (jStdMap (p1cmPsiE h10 h1 h20 h2 y)).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1cmPsiE h10 h1 h20 h2) y) :=
  (nodeSaMfd_mob_smooth (p1cm_hrE h10 h20) (p1cm_hdE h10 h1 h2) y).2

/-- `Ψ(χ⁻¹ z) = χ⁻¹((c₁z + ic₁c₂)/E(z))` for `E(z) ≠ 0`. -/
lemma p1cmPsiE_chi (h10 : c₁ ≠ 0) (h1 : ‖c₁‖ < 1 / 4) (h20 : c₂ ≠ 0) (h2 : ‖c₂‖ < 1 / 4)
    {z w : ℂ} (hz : p1cmE c₁ c₂ z ≠ 0)
    (hw : (c₁ * z + Complex.I * c₁ * c₂) / p1cmE c₁ c₂ z = w) :
    p1cmPsiE h10 h1 h20 h2 (nodeU_chart.symm z) = nodeU_chart.symm w := by
  change nodeSaMfd_mob c₁ (Complex.I * c₁ * c₂) (-(c₁ ^ 2 * c₂)) (1 + (1 + Complex.I) * c₁ * c₂)
    (nodeU_chart.symm z) = _
  have hr := p1cm_hrE h10 h20
  rw [nodeSaMfd_mob_of (nodeSa_chi_symm_ne z) ?_, nodeSa_chi_chi_symm]
  · rw [← hw]
    unfold nodeSaMfd_F p1cmE
    congr 1
    ring
  · rw [nodeSa_chi_chi_symm]
    intro e
    apply hz
    rw [e]
    unfold p1cmE
    field_simp
    ring

lemma p1cm_norm_V1 (h1 : ‖c₁‖ < 1 / 4) (h2 : ‖c₂‖ < 1 / 4) : ‖p1cmV1 c₁ c₂‖ < 1 := by
  have hE := p1cm_norm_E h1 h2 (z := 1) (by rw [norm_one])
  have h3 := p1cm0_norm_one_add_I_mul_le' h2
  rw [p1cmV1, norm_div, norm_mul, div_lt_one (by linarith)]
  nlinarith [norm_nonneg c₁, norm_nonneg (1 + Complex.I * c₂)]

lemma p1cm_norm_V2 (h1 : ‖c₁‖ < 1 / 4) (h2 : ‖c₂‖ < 1 / 4) : ‖p1cmV2 c₁ c₂‖ < 1 := by
  have hE := p1cm_norm_E h1 h2 (z := c₂) (by linarith)
  have h3 := p1cm0_norm_one_add_I_mul_c c₁
  rw [p1cmV2, norm_div, div_lt_one (by linarith), mul_assoc, ← mul_assoc (1 + Complex.I),
    norm_mul]
  nlinarith [norm_nonneg c₁, norm_nonneg c₂, norm_nonneg ((1 + Complex.I) * c₁)]

/-- **`V₁ - V₂ = c₁(1 + c₁c₂)(1 + ic₁c₂)(1 - c₂)/(E(1)E(c₂))`.** -/
lemma p1cm_V1_sub_V2 (h1 : ‖c₁‖ < 1 / 4) (h2 : ‖c₂‖ < 1 / 4) :
    p1cmV1 c₁ c₂ - p1cmV2 c₁ c₂ = c₁ * (1 + c₁ * c₂) * (1 + Complex.I * (c₁ * c₂)) * (1 - c₂) /
      (p1cmE c₁ c₂ 1 * p1cmE c₁ c₂ c₂) := by
  have hE1 := p1cmE_ne h1 h2 (z := 1) (by rw [norm_one])
  have hE2 := p1cmE_ne h1 h2 (z := c₂) (by linarith)
  unfold p1cmV1 p1cmV2
  rw [div_sub_div _ _ hE1 hE2]
  congr 1
  unfold p1cmE
  ring_nf

lemma p1cm_V1_ne_V2 (h10 : c₁ ≠ 0) (h1 : ‖c₁‖ < 1 / 4) (h2 : ‖c₂‖ < 1 / 4) :
    p1cmV1 c₁ c₂ ≠ p1cmV2 c₁ c₂ := by
  have hE1 := p1cmE_ne h1 h2 (z := 1) (by rw [norm_one])
  have hE2 := p1cmE_ne h1 h2 (z := c₂) (by linarith)
  have hc2 : (1 : ℂ) - c₂ ≠ 0 := sub_ne_zero.2 (Ne.symm (p1tco_ne_one (by linarith)))
  intro h
  rw [← sub_eq_zero, p1cm_V1_sub_V2 h1 h2] at h
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h10 (p1cm_one_add_c12 h1 h2))
    (p1cm_one_add_I_c12 h1 h2)) hc2) (mul_ne_zero hE1 hE2) h

/-- **The images of the corner points under `Ψ`**: `Ψ(χ⁻¹(p1cdV c₁ c₂ i)) = χ⁻¹(p1cmUE c₁ c₂ i)`,
i.e. `1/c₁ ↦ 1`, `i/c₁ ↦ i`, `1 ↦ V₁`, `c₂ ↦ V₂`, `-ic₂ ↦ 0`. -/
lemma p1cmPsiE_W (h10 : c₁ ≠ 0) (h1 : ‖c₁‖ < 1 / 4) (h20 : c₂ ≠ 0) (h2 : ‖c₂‖ < 1 / 4)
    (i : Fin 5) :
    p1cmPsiE h10 h1 h20 h2 (p1cdW c₁ c₂ i) = nodeU_chart.symm (p1cmUE c₁ c₂ i) := by
  have hs := p1cm_one_add_I_c12 h1 h2
  have ht := p1cm_one_add_c12 h1 h2
  fin_cases i
  · change p1cmPsiE h10 h1 h20 h2 (nodeU_chart.symm (1 / c₁)) = nodeU_chart.symm 1
    have e : p1cmE c₁ c₂ (1 / c₁) = 1 + Complex.I * (c₁ * c₂) := by
      unfold p1cmE; field_simp; ring
    refine p1cmPsiE_chi h10 h1 h20 h2 (by rw [e]; exact hs) ?_
    rw [e, div_eq_one_iff_eq hs]
    field_simp
  · change p1cmPsiE h10 h1 h20 h2 (nodeU_chart.symm (Complex.I / c₁)) =
      nodeU_chart.symm Complex.I
    have e : p1cmE c₁ c₂ (Complex.I / c₁) = 1 + c₁ * c₂ := by
      unfold p1cmE; field_simp; ring
    refine p1cmPsiE_chi h10 h1 h20 h2 (by rw [e]; exact ht) ?_
    rw [e, div_eq_iff ht]
    field_simp
  · change p1cmPsiE h10 h1 h20 h2 (nodeU_chart.symm 1) = nodeU_chart.symm (p1cmV1 c₁ c₂)
    refine p1cmPsiE_chi h10 h1 h20 h2 (p1cmE_ne h1 h2 (by rw [norm_one])) ?_
    rw [p1cmV1]
    congr 1
    ring
  · change p1cmPsiE h10 h1 h20 h2 (nodeU_chart.symm c₂) = nodeU_chart.symm (p1cmV2 c₁ c₂)
    refine p1cmPsiE_chi h10 h1 h20 h2 (p1cmE_ne h1 h2 (by linarith)) ?_
    rw [p1cmV2]
    congr 1
    ring
  · change p1cmPsiE h10 h1 h20 h2 (nodeU_chart.symm (-Complex.I * c₂)) = nodeU_chart.symm 0
    refine p1cmPsiE_chi h10 h1 h20 h2 (p1cmE_ne h1 h2 ?_) ?_
    · rw [norm_mul, norm_neg, Complex.norm_I, one_mul]; linarith
    · rw [show c₁ * (-Complex.I * c₂) + Complex.I * c₁ * c₂ = 0 by ring, zero_div]

end PsiE

/-- **The corner points read through `π` and moved by `Ψ`.** -/
def p1cmMidE (π : Equiv.Perm (Fin 5)) (a₁ a₂ : ℂ) (h01 : a₁ ≠ 0) (h1 : ‖a₁‖ < 1 / 2)
    (h02 : a₂ ≠ 0) (h2 : ‖a₂‖ < 1 / 2) : Fin 5 → S2 :=
  fun i => p1cmPsiE (nodeSa_c_ne_zero a₁) (p1cm_c_lt h01 h1) (nodeSa_c_ne_zero a₂)
    (p1cm_c_lt h02 h2) (p1cdW (nodeSa_c a₁) (nodeSa_c a₂) (π i))

lemma p1cmMidE_injective (π : Equiv.Perm (Fin 5)) {a₁ a₂ : ℂ} (h01 : a₁ ≠ 0)
    (h1 : ‖a₁‖ < 1 / 2) (h02 : a₂ ≠ 0) (h2 : ‖a₂‖ < 1 / 2) :
    Injective (p1cmMidE π a₁ a₂ h01 h1 h02 h2) :=
  (p1cmPsiE _ _ _ _).injective.comp
    ((p1cdW_injective (p1cdPar_c h01 h1) (p1cdPar_c h02 h2)).comp π.injective)

lemma p1cmMidE_apply (π : Equiv.Perm (Fin 5)) {a₁ a₂ : ℂ} (h01 : a₁ ≠ 0)
    (h1 : ‖a₁‖ < 1 / 2) (h02 : a₂ ≠ 0) (h2 : ‖a₂‖ < 1 / 2) (i : Fin 5) :
    p1cmMidE π a₁ a₂ h01 h1 h02 h2 i =
      nodeU_chart.symm (p1cmUE (nodeSa_c a₁) (nodeSa_c a₂) (π i)) :=
  p1cmPsiE_W _ _ _ _ (π i)

lemma p1cm_V1_ne_I {c₁ c₂ : ℂ} (h1 : ‖c₁‖ < 1 / 4) (h2 : ‖c₂‖ < 1 / 4) :
    p1cmV1 c₁ c₂ ≠ Complex.I := p1tco_ne_I (p1cm_norm_V1 h1 h2)

lemma p1cm_V2_ne_I {c₁ c₂ : ℂ} (h1 : ‖c₁‖ < 1 / 4) (h2 : ‖c₂‖ < 1 / 4) :
    p1cmV2 c₁ c₂ ≠ Complex.I := p1tco_ne_I (p1cm_norm_V2 h1 h2)

/-- **`M_{c₁}` on the images of the corner points.** -/
lemma p1cm_mob_UE {c₁ c₂ : ℂ} (hc : P1cdPar c₁) (h1 : ‖c₁‖ < 1 / 4) (h2 : ‖c₂‖ < 1 / 4) :
    nodeSa_mob c₁ (nodeU_chart.symm (p1cmUE c₁ c₂ 0)) = pt 0 ∧
      nodeSa_mob c₁ (nodeU_chart.symm (p1cmUE c₁ c₂ 1)) = -pt 2 ∧
      nodeSa_mob c₁ (nodeU_chart.symm (p1cmUE c₁ c₂ 2)) =
        nodeU_chart.symm (nodeSa_M c₁ (p1cmV1 c₁ c₂)) ∧
      nodeSa_mob c₁ (nodeU_chart.symm (p1cmUE c₁ c₂ 3)) =
        nodeU_chart.symm (nodeSa_M c₁ (p1cmV2 c₁ c₂)) ∧
      nodeSa_mob c₁ (nodeU_chart.symm (p1cmUE c₁ c₂ 4)) =
        nodeU_chart.symm (nodeSa_M c₁ 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change nodeSa_mob c₁ (nodeU_chart.symm 1) = pt 0
    rw [p1td_mob_chi p1cm_one_ne_I, nodeSa_M_one hc.ne1, nodeSa_chi_symm_one]
  · change nodeSa_mob c₁ (nodeU_chart.symm Complex.I) = -pt 2
    rw [nodeSa_chi_symm_I, nodeSa_mob_pt1]
  · exact p1td_mob_chi (p1cm_V1_ne_I h1 h2)
  · exact p1td_mob_chi (p1cm_V2_ne_I h1 h2)
  · exact p1td_mob_chi p1cm_zero_ne_I

/-! ## 9. The domain of type `11` is a glued domain at `D₁₂₃` near `κ = ∞` -/

/-- **The scaling of type `11` for `τ₀`**: `λ₀₁₁ = E(1)/(1 + ic₂)`. -/
def p1cmLam0_11 (c₁ c₂ : ℂ) : ℂ := p1cmE c₁ c₂ 1 / (1 + Complex.I * c₂)

/-- **The ghost coordinate of type `11` for `τ₀`**: `κ₀₁₁ = κ₀(c₂) E(c₂)/E(1)`. -/
def p1cmKap0_11 (c₁ c₂ : ℂ) : ℂ := p1cmKap0 c₂ * p1cmE c₁ c₂ c₂ / p1cmE c₁ c₂ 1

/-- **At `c₁ = 0`, `λ₀₁₁ = λ₀(c₂)`.** -/
theorem p1cmLam0_11_zero (c₂ : ℂ) : p1cmLam0_11 0 c₂ = p1cmLam0 c₂ := by
  rw [p1cmLam0_11, p1cmE_zero, p1cmLam0]

/-- **At `c₁ = 0`, `κ₀₁₁ = κ₀(c₂)`.** -/
theorem p1cmKap0_11_zero (c₂ : ℂ) : p1cmKap0_11 0 c₂ = p1cmKap0 c₂ := by
  rw [p1cmKap0_11, p1cmE_zero, p1cmE_zero, mul_one, div_one]

/-- **`1/κ₀₁₁ = (1 + i)c₂ E(1)/((1 + ic₂)E(c₂))`.** -/
theorem p1cmKap0_11_inv (c₁ c₂ : ℂ) :
    (p1cmKap0_11 c₁ c₂)⁻¹ =
      (1 + Complex.I) * c₂ * p1cmE c₁ c₂ 1 / ((1 + Complex.I * c₂) * p1cmE c₁ c₂ c₂) := by
  simp only [p1cmKap0_11, p1cmKap0, div_eq_mul_inv, mul_inv, inv_inv]
  ring

section Par11

variable {c₁ c₂ : ℂ} (h1 : ‖c₁‖ < 1 / 4) (h2 : ‖c₂‖ < 1 / 4)
include h1 h2

/-- `c₁/λ₀₁₁ = V₁`. -/
lemma p1cm0_div_lam11 : c₁ / p1cmLam0_11 c₁ c₂ = p1cmV1 c₁ c₂ := by
  have hE := p1cmE_ne h1 h2 (z := 1) (by rw [norm_one])
  have ha := p1cm_one_add_I_mul_ne (c := c₂) (by linarith)
  unfold p1cmLam0_11 p1cmV1
  field_simp

/-- `λ₀₁₁ κ₀₁₁ = E(c₂)/((1 + i)c₂)`. -/
lemma p1cm0_lam11_mul (h20 : c₂ ≠ 0) :
    p1cmLam0_11 c₁ c₂ * p1cmKap0_11 c₁ c₂ = p1cmE c₁ c₂ c₂ / ((1 + Complex.I) * c₂) := by
  have hE := p1cmE_ne h1 h2 (z := 1) (by rw [norm_one])
  have ha := p1cm_one_add_I_mul_ne (c := c₂) (by linarith)
  have hb := p1tco_one_add_I_ne
  unfold p1cmLam0_11 p1cmKap0_11 p1cmKap0
  field_simp

/-- `c₁/(λ₀₁₁ κ₀₁₁) = V₂`. -/
lemma p1cm0_div_lam11_kap (h20 : c₂ ≠ 0) :
    c₁ / (p1cmLam0_11 c₁ c₂ * p1cmKap0_11 c₁ c₂) = p1cmV2 c₁ c₂ := by
  have hE := p1cmE_ne h1 h2 (z := c₂) (by linarith)
  have hb := p1tco_one_add_I_ne
  rw [p1cm0_lam11_mul h1 h2 h20, p1cmV2]
  field_simp

/-- **`κ₀₁₁ ∈ Λ_{λ₀₁₁}`** for `0 < |c₁|, |c₂| < 1/4`. -/
theorem p1cm0_lam11 (h10 : c₁ ≠ 0) (h20 : c₂ ≠ 0) :
    P1TripLam (p1cmLam0_11 c₁ c₂) (p1cmKap0_11 c₁ c₂) := by
  have hE1 := p1cm_norm_E h1 h2 (z := 1) (by rw [norm_one])
  have hE2 := p1cm_norm_E h1 h2 (z := c₂) (by linarith)
  have ha := p1cm_one_add_I_mul_ne (c := c₂) (by linarith)
  have hl : 1 / 7 ≤ ‖p1cmLam0_11 c₁ c₂‖ := by
    rw [p1cmLam0_11, norm_div, le_div_iff₀ (norm_pos_iff.2 ha)]
    linarith [p1cm0_norm_one_add_I_mul_le' h2]
  have hlk : 1 / 7 ≤ ‖p1cmLam0_11 c₁ c₂ * p1cmKap0_11 c₁ c₂‖ := by
    rw [p1cm0_lam11_mul h1 h2 h20, norm_div,
      le_div_iff₀ (norm_pos_iff.2 (mul_ne_zero p1tco_one_add_I_ne h20))]
    linarith [p1cm0_norm_one_add_I_mul_c c₂]
  refine p1cm0_lam_of ?_ ?_ hl hlk
  · intro h; rw [h, mul_zero, norm_zero] at hlk; linarith
  · intro h
    apply p1cm_V1_ne_V2 h10 h1 h2
    rw [← p1cm0_div_lam11 h1 h2, ← p1cm0_div_lam11_kap h1 h2 h20, h, mul_one]

end Par11

section Iso11

variable {a₁ a₂ : ℂ} (h01 : a₁ ≠ 0) (h1 : ‖a₁‖ < 1 / 2) (h02 : a₂ ≠ 0) (h2 : ‖a₂‖ < 1 / 2)

/-- `λ₀₁₁` and `κ₀₁₁` at the gluing parameters `(a₁, a₂)`. -/
abbrev p1cmLam0_11A (a₁ a₂ : ℂ) : ℂ := p1cmLam0_11 (nodeSa_c a₁) (nodeSa_c a₂)

abbrev p1cmKap0_11A (a₁ a₂ : ℂ) : ℂ := p1cmKap0_11 (nodeSa_c a₁) (nodeSa_c a₂)

include h01 h1 h02 h2 in
theorem p1cm0_lam11A : P1TripLam (p1cmLam0_11A a₁ a₂) (p1cmKap0_11A a₁ a₂) :=
  p1cm0_lam11 (p1cm_c_lt h01 h1) (p1cm_c_lt h02 h2) (nodeSa_c_ne_zero _) (nodeSa_c_ne_zero _)

include h02 h2 in
/-- **`M_{c₁}` sends the points after `Ψ` (read through `(3 4)`) to the marked points of
`p1TripDomSa a₁ λ₀₁₁ κ₀₁₁`.** -/
lemma p1cm0_mob_mid (i : Fin 5) :
    @Eq S2 (nodeSaMfd_mobC (p1cdPar_c h01 h1).ne1 (p1cdPar_c h01 h1).neI
      (p1cmMidE p1cmPerm0 a₁ a₂ h01 h1 h02 h2 i))
      ((p1TripDomSa a₁ (p1cmLam0_11A a₁ a₂) (p1cmKap0_11A a₁ a₂) h01 h1
        (p1cm0_lam11A h01 h1 h02 h2)).marked i) := by
  have hc1 := p1cm_c_lt h01 h1
  have hc2 := p1cm_c_lt h02 h2
  have hL := p1cm0_lam11A h01 h1 h02 h2
  obtain ⟨m0, m1, m2, m3, m4⟩ := p1cm_mob_UE (c₂ := nodeSa_c a₂) (p1cdPar_c h01 h1) hc1 hc2
  rw [p1cmMidE_apply, nodeSaMfd_mobC_apply]
  fin_cases i
  · exact m0.trans (p1TripDomSa_marked_zero h01 h1 hL).symm
  · exact m1.trans (p1TripDomSa_marked_one h01 h1 hL).symm
  · refine m2.trans (Eq.trans ?_ (p1TripDomSa_marked_two h01 h1 hL).symm)
    rw [p1cm0_div_lam11 hc1 hc2]
  · exact m4.trans (p1TripDomSa_marked_three h01 h1 hL).symm
  · refine m3.trans (Eq.trans ?_ (p1TripDomSa_marked_four h01 h1 hL).symm)
    rw [p1cm0_div_lam11_kap hc1 hc2 (nodeSa_c_ne_zero a₂)]

/-- **The domain of type `11` is the glued domain at `D₁₂₃` with `a = a₁`, near `κ = ∞`**:
`M_{c₁} ∘ Ψ` is an isomorphism `p1CDom11 a₁ a₂` (relabelled by `(3 4)`)
`≅ p1TripDomSa a₁ λ₀₁₁ κ₀₁₁`. -/
def p1cmIso11_τ0 :
    ((p1CDom11 a₁ a₂ h01 h1 h02 h2).relabelMarked p1cmPerm0).Iso
      (p1TripDomSa a₁ (p1cmLam0_11A a₁ a₂) (p1cmKap0_11A a₁ a₂) h01 h1
        (p1cm0_lam11A h01 h1 h02 h2)) :=
  (p1cmSphIso p1cmPerm0 (hv := p1cmMidE_injective p1cmPerm0 h01 h1 h02 h2)
      (p1cmPsiE (nodeSa_c_ne_zero a₁) (p1cm_c_lt h01 h1) (nodeSa_c_ne_zero a₂)
        (p1cm_c_lt h02 h2)) (p1cmPsiE_holo _ _ _ _) (fun _ => rfl)).trans
    (p1tdSphIso (nodeSaMfd_mobC (p1cdPar_c h01 h1).ne1 (p1cdPar_c h01 h1).neI)
      (nodeSaMfd_mobC_holo _ _) (p1cm0_mob_mid h01 h1 h02 h2))

/-- **The forgetful domains**: `p1CDom11F τ₀ a₁ a₂ ≅ p1TripDomSaF a₁ λ₀₁₁ κ₀₁₁`. -/
def p1cmIso11F_τ0 :
    (p1CDom11F (p1cdTau 0) a₁ a₂ h01 h1 h02 h2).Iso
      (p1TripDomSaF a₁ (p1cmLam0_11A a₁ a₂) (p1cmKap0_11A a₁ a₂) h01 h1
        (p1cm0_lam11A h01 h1 h02 h2)) :=
  p1cmForgetIso (p1cmIso11_τ0 h01 h1 h02 h2) _ _ p1cmPerm0_lab

end Iso11

/-! ## 10. The limit `(a₁, a₂) → 0` -/

lemma p1cm0_kap11_inv_continuousAt :
    ContinuousAt (fun q : ℂ × ℂ =>
      (1 + Complex.I) * q.2 * p1cmE q.1 q.2 1 / ((1 + Complex.I * q.2) * p1cmE q.1 q.2 q.2))
      (0, 0) := by
  unfold p1cmE
  fun_prop (disch := simp)

lemma p1cm0_lam11_continuousAt :
    ContinuousAt (fun q : ℂ × ℂ => p1cmLam0_11 q.1 q.2) (0, 0) := by
  unfold p1cmLam0_11 p1cmE
  fun_prop (disch := simp)

/-- **`1/κ₀₁₁ → 0` as `(a₁, a₂) → 0`.** -/
theorem p1cmKap0_11_inv_tendsto :
    Tendsto (fun q : ℂ × ℂ => (p1cmKap0_11A q.1 q.2)⁻¹) ((𝓝[≠] 0) ×ˢ (𝓝[≠] 0)) (𝓝 0) := by
  have h := p1cm0_kap11_inv_continuousAt.tendsto.comp p1cm_tendsto_cc
  simp only [mul_zero, zero_mul, zero_div] at h
  refine h.congr fun q => ?_
  simp only [Function.comp_apply]
  rw [p1cmKap0_11_inv]

/-- **`|κ₀₁₁| → ∞` as `(a₁, a₂) → 0`**: the corner charts of type `11` for `τ₀` approach the
end `κ = ∞` of the glued charts at `D₁₂₃`. -/
theorem p1cmKap0_11_norm_tendsto :
    Tendsto (fun q : ℂ × ℂ => ‖p1cmKap0_11A q.1 q.2‖) ((𝓝[≠] 0) ×ˢ (𝓝[≠] 0)) atTop := by
  refine p1cm0_norm_tendsto_atTop p1cmKap0_11_inv_tendsto ?_
  filter_upwards [prod_mem_prod (p1cm0_eventually fun _ h0 h => And.intro h0 h)
    (p1cm0_eventually fun _ h0 h => And.intro h0 h)] with q hq
  have L := p1cm0_lam11A hq.1.1 hq.1.2 hq.2.1 hq.2.2
  exact L.1

/-- **`λ₀₁₁ → 1` as `(a₁, a₂) → 0`.** -/
theorem p1cmLam0_11_tendsto :
    Tendsto (fun q : ℂ × ℂ => p1cmLam0_11A q.1 q.2) ((𝓝[≠] 0) ×ˢ (𝓝[≠] 0)) (𝓝 1) := by
  have h := p1cm0_lam11_continuousAt.tendsto.comp p1cm_tendsto_cc
  rwa [show p1cmLam0_11 0 0 = 1 by rw [p1cmLam0_11_zero, p1cmLam0]; simp] at h

/-! ## 11. Witnesses -/

/-- **Witness `a₂ = 1/4`**, chart `λ = 1`. -/
def p1cmIso01_τ0_quarter :
    ((p1CDom01 (1 / 4) p1cm_quarter.1 p1cm_quarter.2).relabelMarked p1cmPerm0).Iso
      (p1TripDom0 1 (p1cmKap0A (1 / 4))
        (p1cm0_lam_one (nodeSa_c_ne_zero _) (p1cm_c_lt p1cm_quarter.1 p1cm_quarter.2))) :=
  p1cmIso01_τ0 _ _ _

/-- **Witness `a₂ = 1/8`**, chart `λ = λ₀(c)`, forgetful form with the label `τ₀`. -/
def p1cmIso01F_τ0_eighth :
    (p1CDom01F (p1cdTau 0) (1 / 8) p1cm_eighth.1 p1cm_eighth.2).Iso
      (p1TripDom0F (p1cmLam0 (nodeSa_c (1 / 8))) (p1cmKap0A (1 / 8))
        (p1cm0_lam0 (nodeSa_c_ne_zero _) (p1cm_c_lt p1cm_eighth.1 p1cm_eighth.2))) :=
  p1cmIso01F_τ0 _ _ _

/-- **Witness `κ = 10`** in the chart `λ = 1`: the domain at `D₁₂₃` is a corner domain. -/
theorem p1cm_witness_kap_τ0 :
    ∃ (h : P1TripLam 1 10) (hc : P1cdPar (p1cmKap (1 - 10⁻¹))),
      Nonempty (((p1CDom01c (p1cmKap (1 - 10⁻¹)) hc).relabelMarked p1cmPerm0).Iso
        (p1TripDom0 1 10 h)) := by
  have h : P1TripLam 1 10 := p1tco_lam_one (by norm_num) (by
    rw [Complex.norm_ofNat]
    linarith [p1tco_exp_neg_two_pi_lt_one])
  obtain ⟨hc, hi, -⟩ := p1cm_iso01_of_kap_τ0 (l := 1) (by rw [Complex.norm_ofNat]; norm_num) h
  exact ⟨h, hc, hi⟩

/-- **Witness `a₁ = 1/4`, `a₂ = 1/8`** for type `11`, forgetful form with the label `τ₀`. -/
def p1cmIso11F_τ0_witness :
    (p1CDom11F (p1cdTau 0) (1 / 4) (1 / 8) p1cm_quarter.1 p1cm_quarter.2 p1cm_eighth.1
        p1cm_eighth.2).Iso
      (p1TripDomSaF (1 / 4) (p1cmLam0_11A (1 / 4) (1 / 8)) (p1cmKap0_11A (1 / 4) (1 / 8))
        p1cm_quarter.1 p1cm_quarter.2
        (p1cm0_lam11A p1cm_quarter.1 p1cm_quarter.2 p1cm_eighth.1 p1cm_eighth.2)) :=
  p1cmIso11F_τ0 _ _ _ _

end GWMemoir
