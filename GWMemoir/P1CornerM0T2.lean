import GWMemoir.P1CornerM0T0

/-!
# The corner `τ₂` and the charts at `D₁₂₃` near `κ = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 2.12 and
Proposition 3.12 (p. 69), for `M̄₀,₃(ℙ¹, 1)`: the corner domains with the corner label
`τ₂ = id` (`p1cdTau 2`, the label `2` at `z_k`) are domains of the charts at `D₁₂₃`, near the
end `κ → 0` of the `M̄₀,₄` coordinate, with large scaling `λ`.  This is the analogue of
`GWMemoir.P1CornerM04`/`GWMemoir.P1CornerM04S` (corner `τ₁`) and of `GWMemoir.P1CornerM0T0`
(corner `τ₀`); no relabelled chart at `D₁₂₃` is used.

**Labels.** With `τ₂` the labels `0, 1, 2` sit at `z_i, z_j, z_k`, and at `D₁₂₃` at
`χ⁻¹(λ), -e₂, χ⁻¹(λκ)`.  So the points `(σ₁, σ₂, χ⁻¹(λ), -e₂, χ⁻¹(λκ))` of `D₁₂₃` are the
points `(σ₁, σ₂, z_i, z_j, z_k)` of the corner: the relabelling is the cycle
`p1cmPerm2 = (2 3)(3 4)`, `2 ↦ 3 ↦ 4 ↦ 2`.

**Type `01`.** The ghost map `ψ(w) = μw/(1 + icw)` of `GWMemoir.P1CornerM0T0`, now with
`μ = λ(1 + i)c`, sends `z_j ↦ ∞`, `z_i ↦ λ`, `z_k ↦ λ κ₂(c)` with

  `κ₂(c) = (1 + i)c/(1 + ic) = 1 - κ_s(c) = 1/κ₀(c)`  (`p1cmKap2`).

Compared with `τ₀` the two ghost points `χ⁻¹(λ)`, `χ⁻¹(λκ)` are exchanged, i.e.
`(λ, κ) ↦ (λκ, 1/κ)`.  The natural scaling is `λ₂(c) = 1/((1 + i)c)` (`μ = 1`), which is large.

**Type `11`.** With `Ψ`, `E`, `V₁`, `V₂` of `GWMemoir.P1CornerM0T0` and `M_{c₁}`, the glued
domain at `D₁₂₃` has `a = a₁` and

  `λ₂₁₁ = E(c₂)/((1 + i)c₂)`,  `κ₂₁₁ = κ₂(c₂) E(1)/E(c₂)`  (`p1cmLam2_11`, `p1cmKap2_11`),

`κ₂₁₁ = 1/κ₀₁₁`, `λ₂₁₁ κ₂₁₁ = λ₀₁₁`.

## Main results

* `p1cmKap2`, `p1cmKap2A a₂ = κ₂(c(a₂))`; **`p1cmKap2_cr`**: `κ₂(c)` is the cross-ratio
  `(z_i, z_j, node; z_k)`; `p1cmKap2_eq`, `p1cmKap2_eq_inv`; the inverse **`p1cmKap_kap2`**,
  **`p1cmKap2_kap`**; `p1cmKap2_hasDerivAt` (`κ₂'(0) = 1 + i`), `p1cmKap2_analyticAt`;
  **`p1cmKap2A_tendsto`**: `κ₂(c(a₂)) → 0` as `a₂ → 0`.
* **`p1cmIso01c_τ2`**, `p1cmIso01_τ2`, **`p1cmIso01F_τ2`**: `p1CDom01 a₂` (relabelled by the
  cycle) `≅ p1TripDom0 λ κ₂(c(a₂))` for every `λ` with `κ₂ ∈ Λ_λ`, and the forgetful form with
  the label `τ₂`; the charts `λ = λ₂(c)` and `λ = 1/κ₂(c)` qualify (`p1cm2_lam2`,
  `p1cm2_lam_inv`).
* **`p1cm_iso01_near_τ2`**: for `0 < |a₂| < 1/2`, `0 < |κ₂(c(a₂))| < 1/5` and the isomorphism;
  **`p1cm_iso01_of_kap_τ2`**: conversely every `κ` with `0 < |κ| < 1/5` is `κ₂(c)` for the
  admissible `c = κ_s(1 - κ)`.
* **`p1cmIso11_τ2`**, **`p1cmIso11F_τ2`**: `p1CDom11 a₁ a₂` (relabelled by the cycle)
  `≅ p1TripDomSa a₁ λ₂₁₁ κ₂₁₁`, with `κ₂₁₁ ∈ Λ_{λ₂₁₁}` (`p1cm2_lam11`); **`p1cmKap2_11_tendsto`**,
  `p1cmLam2_11_norm_tendsto`, `p1cmLamKap2_11_tendsto`: as `(a₁, a₂) → 0`, `κ₂₁₁ → 0`,
  `|λ₂₁₁| → ∞` and `λ₂₁₁ κ₂₁₁ → 1`.
* Witnesses at `a₂ = 1/4`, `a₂ = 1/8`, `κ = 1/10`, and `(a₁, a₂) = (1/4, 1/8)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

/-! ## 1. The ghost coordinate `κ₂` -/

/-- **The `M̄₀,₄` coordinate of the glued ghost of type `01` for the corner `τ₂`**:
`κ₂(c) = (1 + i)c/(1 + ic)`. -/
def p1cmKap2 (c : ℂ) : ℂ := (1 + Complex.I) * c / (1 + Complex.I * c)

/-- `κ₂(c(a₂))`, the ghost coordinate as a function of the gluing parameter. -/
def p1cmKap2A (a₂ : ℂ) : ℂ := p1cmKap2 (nodeSa_c a₂)

/-- **The scaling `λ₂(c) = 1/((1 + i)c)`**, for which the ghost map is `w ↦ w/(1 + icw)`. -/
def p1cmLam2 (c : ℂ) : ℂ := 1 / ((1 + Complex.I) * c)

/-- **`κ₂ = 1/κ₀`**: the corners `τ₂` and `τ₀` exchange the two ghost points. -/
theorem p1cmKap2_eq_inv (c : ℂ) : p1cmKap2 c = (p1cmKap0 c)⁻¹ := by
  rw [p1cmKap2, p1cmKap0, inv_div]

/-- **`κ₂ = 1 - κ_s`.** -/
theorem p1cmKap2_eq {c : ℂ} (hc : 1 + Complex.I * c ≠ 0) : p1cmKap2 c = 1 - p1cmKap c :=
  (p1cm0_one_sub_kap hc).symm

/-- **`κ₂(0) = 0`**: at `c = 0` the points `z_i`, `z_j` collide, the boundary point `κ = 0`. -/
theorem p1cmKap2_zero : p1cmKap2 0 = 0 := by simp [p1cmKap2]

/-- **The inverse of `κ₂`**: `c = κ_s(1 - κ₂(c))`. -/
theorem p1cmKap_kap2 {c : ℂ} (hc : 1 + Complex.I * c ≠ 0) : p1cmKap (1 - p1cmKap2 c) = c := by
  rw [p1cmKap2_eq hc, sub_sub_cancel, p1cmKap_kap hc]

/-- **The inverse of `κ₂`**: `κ₂(κ_s(1 - κ)) = κ`. -/
theorem p1cmKap2_kap {κ : ℂ} (hκ : 1 + Complex.I * (1 - κ) ≠ 0) :
    p1cmKap2 (p1cmKap (1 - κ)) = κ := by
  have h2 : 1 + Complex.I * p1cmKap (1 - κ) ≠ 0 := by
    rw [p1cm0_one_add_I_mul_kap hκ]; exact div_ne_zero p1tco_one_add_I_ne hκ
  rw [p1cmKap2_eq h2, p1cmKap_kap hκ, sub_sub_cancel]

/-- **`κ₂(c)` is the cross-ratio `(z_i, z_j, node; z_k)` of the glued ghost of type `01`**, read
in `χ`: `(1/c, i/c, 0; 1)`. -/
theorem p1cmKap2_cr {c : ℂ} (hc0 : c ≠ 0) (hc : ‖c‖ < 1) :
    p1cco_cr (nodeU_chart (p1cdP c)) (nodeU_chart (p1cdQ c)) (nodeU_chart (pt 2))
      (nodeU_chart (pt 0)) = p1cmKap2 c := by
  rw [p1cdP, p1cdQ, nodeSa_chi_chi_symm, nodeSa_chi_chi_symm, p1cd_chi_pt0, p1cd_chi_pt2]
  have hI : c - Complex.I ≠ 0 := sub_ne_zero.2 (p1tco_ne_I hc)
  have h1I : (1 : ℂ) - Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have h2 := p1cm_one_add_I_mul_ne hc
  have hQ : 1 - Complex.I / c ≠ 0 := by
    rw [one_sub_div hc0]; exact div_ne_zero (sub_ne_zero.2 (p1tco_ne_I hc)) hc0
  unfold p1cco_cr p1cmKap2
  rw [sub_zero, sub_zero, div_eq_div_iff (mul_ne_zero hQ (one_div_ne_zero hc0)) h2]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **`κ₂'(0) = 1 + i`**: `κ₂` is a local biholomorphism at `0`. -/
theorem p1cmKap2_hasDerivAt : HasDerivAt p1cmKap2 (1 + Complex.I) 0 := by
  refine p1cmKap0_inv_hasDerivAt.congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun c => p1cmKap2_eq_inv c

/-- **`κ₂` is analytic at `c = 0`.** -/
theorem p1cmKap2_analyticAt : AnalyticAt ℂ p1cmKap2 0 :=
  p1cmKap0_inv_analyticAt.congr (Eventually.of_forall fun c => (p1cmKap2_eq_inv c).symm)

/-- `κ₂(c) ≠ 0` for admissible `c`. -/
lemma p1cmKap2_ne_zero {c : ℂ} (hc : P1cdPar c) : p1cmKap2 c ≠ 0 := by
  rw [p1cmKap2_eq_inv]; exact inv_ne_zero (p1cmKap0_ne_zero hc)

/-- `κ₂(c) ≠ 1` for admissible `c`. -/
lemma p1cmKap2_ne_one {c : ℂ} (hc : P1cdPar c) : p1cmKap2 c ≠ 1 := by
  rw [p1cmKap2_eq_inv]
  intro h
  exact p1cmKap0_ne_one hc (inv_eq_one.1 h)

/-! ## 2. `κ₂` along the gluing parameter -/

/-- **`κ₂(c(a₂)) → 0` as `a₂ → 0`**: the corner charts of type `01` for `τ₂` approach the end
`κ = 0` of the charts at `D₁₂₃`. -/
theorem p1cmKap2A_tendsto : Tendsto p1cmKap2A (𝓝[≠] 0) (𝓝 0) :=
  p1cmKap0A_inv_tendsto.congr fun _ => (p1cmKap2_eq_inv _).symm

/-- **For `0 < |a₂| < 1/2`, `0 < |κ₂(c(a₂))| < 1/5`.** -/
theorem p1cm_kap2A_near {a₂ : ℂ} (h0 : a₂ ≠ 0) (h : ‖a₂‖ < 1 / 2) :
    p1cmKap2A a₂ ≠ 0 ∧ ‖p1cmKap2A a₂‖ < 1 / 5 := by
  have e : p1cmKap2A a₂ = 1 - p1cmKapA a₂ := p1cmKap2_eq (p1cm0_c_ne h0 h)
  have hn := p1cm_kapA_near h0 h
  refine ⟨p1cmKap2_ne_zero (p1cdPar_c h0 h), ?_⟩
  rw [e, norm_sub_rev]
  exact hn.2

/-! ## 3. The parameter region at `κ₂` -/

/-- `λ₂(c) κ₂(c) = 1/(1 + ic)`. -/
lemma p1cmLam2_mul_kap2 {c : ℂ} (hc0 : c ≠ 0) :
    p1cmLam2 c * p1cmKap2 c = 1 / (1 + Complex.I * c) := by
  have h := mul_ne_zero p1tco_one_add_I_ne hc0
  unfold p1cmLam2 p1cmKap2
  rw [one_div_mul_eq_div, div_div, mul_comm (1 + Complex.I * c), ← div_div, div_self h]

/-- **The chart `λ = λ₂(c)`**: `κ₂(c) ∈ Λ_{λ₂(c)}` for `0 < |c| < 1/4`. -/
theorem p1cm2_lam2 {c : ℂ} (hc0 : c ≠ 0) (hc : ‖c‖ < 1 / 4) :
    P1TripLam (p1cmLam2 c) (p1cmKap2 c) := by
  have hc' : P1cdPar c := ⟨hc0, by linarith⟩
  have h1 := p1cm_one_add_I_mul_ne hc'.lt1
  refine p1cm0_lam_of (p1cmKap2_ne_zero hc') (p1cmKap2_ne_one hc') ?_ ?_
  · rw [p1cmLam2, norm_div, norm_one,
      le_div_iff₀ (norm_pos_iff.2 (mul_ne_zero p1tco_one_add_I_ne hc0))]
    linarith [p1cm0_norm_one_add_I_mul_c c]
  · rw [p1cmLam2_mul_kap2 hc0, norm_div, norm_one, le_div_iff₀ (norm_pos_iff.2 h1)]
    linarith [p1cm0_norm_one_add_I_mul_le' hc]

/-- `|κ₂(c)| < 1` for `|c| < 1/4`. -/
lemma p1cm2_norm_kap_lt {c : ℂ} (hc : ‖c‖ < 1 / 4) : ‖p1cmKap2 c‖ < 1 := by
  have h1 := p1cm0_norm_one_add_I_mul_ge' hc
  rw [p1cmKap2, norm_div, div_lt_one (by linarith)]
  linarith [p1cm0_norm_one_add_I_mul_c c]

/-- **The chart `λ = 1/κ₂(c)`** of `p1tco_lam_inv`: `κ₂(c) ∈ Λ_{1/κ₂(c)}` for `0 < |c| < 1/4`. -/
theorem p1cm2_lam_inv {c : ℂ} (hc0 : c ≠ 0) (hc : ‖c‖ < 1 / 4) :
    P1TripLam (p1cmKap2 c)⁻¹ (p1cmKap2 c) :=
  p1tco_lam_inv (p1cmKap2_ne_zero ⟨hc0, by linarith⟩) (p1cm2_norm_kap_lt hc)

/-! ## 4. The domain of type `01` is a domain at `D₁₂₃` near `κ = 0` -/

/-- **The relabelling** `2 ↦ 3 ↦ 4 ↦ 2`: the points `(σ₁, σ₂, χ⁻¹(λ), -e₂, χ⁻¹(λκ))` of `D₁₂₃`
are the points `(σ₁, σ₂, z_i, z_j, z_k)` of the corner. -/
def p1cmPerm2 : Equiv.Perm (Fin 5) := Equiv.swap 2 3 * Equiv.swap 3 4

/-- **The labels match**: the forgetful labels of `D₁₂₃` are those of the corner label
`τ₂ = id` (`p1cdTau 2`). -/
theorem p1cmPerm2_lab (i : Fin 3) : p1cmPerm2 (p1TripLab i) = p1cdLab (p1cdTau 2) i := by
  fin_cases i <;> decide

section Iso01

variable {c l : ℂ} (hc : P1cdPar c)

include hc in
lemma p1cm2_mu_ne (hl : l ≠ 0) : l * ((1 + Complex.I) * c) ≠ 0 :=
  mul_ne_zero hl (mul_ne_zero p1tco_one_add_I_ne hc.ne0)

include hc in
lemma p1cm2_psi_P (hl : l ≠ 0) :
    p1cmPsiJ c (l * ((1 + Complex.I) * c)) hc.ne0 (p1cm2_mu_ne hc hl) (p1cdP c) =
      nodeU_chart.symm l := by
  rw [p1cmPsiJ_P hc, mul_div_assoc, div_self (mul_ne_zero p1tco_one_add_I_ne hc.ne0), mul_one]

include hc in
lemma p1cm2_psi_pt0 (hl : l ≠ 0) :
    p1cmPsiJ c (l * ((1 + Complex.I) * c)) hc.ne0 (p1cm2_mu_ne hc hl) (pt 0) =
      nodeU_chart.symm (l * p1cmKap2 c) := by
  rw [p1cmPsiJ_pt0 hc, p1cmKap2, mul_div_assoc]

/-- **The domain of type `01` is the domain at `D₁₂₃` with ghost coordinate `κ₂(c)`**: for every
`λ` with `κ₂(c) ∈ Λ_λ`, the identity on the main sphere and `ψ` with `μ = λ(1 + i)c` on the
ghost form an isomorphism `p1CDom01c c` (relabelled by `p1cmPerm2`)
`≅ p1TripDom0 λ κ₂(c)`. -/
def p1cmIso01c_τ2 (h : P1TripLam l (p1cmKap2 c)) :
    ((p1CDom01c c hc).relabelMarked p1cmPerm2).Iso (p1TripDom0 l (p1cmKap2 c) h) :=
  p1cmTwoIso (p1cdAdm01 hc) (p1TripMarked_adm_lam h) p1cmPerm2 (Diffeomorph.refl _ _ _)
    (p1cmPsiJ c (l * ((1 + Complex.I) * c)) hc.ne0 (p1cm2_mu_ne hc (p1tco_lam_ne_zero h)))
    p1cm_holo_refl (p1cmPsiJ_holo _ _) rfl (p1cmPsiJ_pt2 _ _) (by
      have hl := p1tco_lam_ne_zero h
      intro i
      fin_cases i
      · rfl
      · rfl
      · change Sum.inr (p1cmPsiJ c (l * ((1 + Complex.I) * c)) _ _ (p1cdP c)) =
          Sum.inr (nodeU_chart.symm l)
        rw [p1cm2_psi_P hc hl]
      · change Sum.inr (p1cmPsiJ c (l * ((1 + Complex.I) * c)) _ _ (p1cdQ c)) =
          Sum.inr (-pt 2)
        rw [p1cmPsiJ_Q]
      · change Sum.inr (p1cmPsiJ c (l * ((1 + Complex.I) * c)) _ _ (pt 0)) =
          Sum.inr (nodeU_chart.symm (l * p1cmKap2 c))
        rw [p1cm2_psi_pt0 hc hl])

lemma p1cmIso01c_τ2_inl (h : P1TripLam l (p1cmKap2 c)) (x : S2) :
    (p1cmIso01c_τ2 hc h).φ (Sum.inl x) = Sum.inl x := rfl

lemma p1cmIso01c_τ2_inr (h : P1TripLam l (p1cmKap2 c)) (x : S2) :
    (p1cmIso01c_τ2 hc h).φ (Sum.inr x) =
      Sum.inr (p1cmPsiJ c (l * ((1 + Complex.I) * c)) hc.ne0
        (p1cm2_mu_ne hc (p1tco_lam_ne_zero h)) x) := rfl

/-- **The forgetful domains over the constant `c`**, with the label `τ₂`. -/
def p1cmIso01cF_τ2 (h : P1TripLam l (p1cmKap2 c)) :
    ((p1CDom01c c hc).forgetMarked (p1cdLab (p1cdTau 2))).Iso (p1TripDom0F l (p1cmKap2 c) h) :=
  p1cmForgetIso (p1cmIso01c_τ2 hc h) _ _ p1cmPerm2_lab

end Iso01

/-- **The domain of type `01`**, `0 < |a₂| < 1/2`: `p1CDom01 a₂` (relabelled by `p1cmPerm2`)
`≅ p1TripDom0 λ κ₂(c(a₂))`. -/
def p1cmIso01_τ2 {a₂ l : ℂ} (h0 : a₂ ≠ 0) (h : ‖a₂‖ < 1 / 2) (hl : P1TripLam l (p1cmKap2A a₂)) :
    ((p1CDom01 a₂ h0 h).relabelMarked p1cmPerm2).Iso (p1TripDom0 l (p1cmKap2A a₂) hl) :=
  p1cmIso01c_τ2 (p1cdPar_c h0 h) hl

/-- **The forgetful domains**: `p1CDom01F τ₂ a₂ ≅ p1TripDom0F λ κ₂(c(a₂))`, `τ₂ = id`. -/
def p1cmIso01F_τ2 {a₂ l : ℂ} (h0 : a₂ ≠ 0) (h : ‖a₂‖ < 1 / 2)
    (hl : P1TripLam l (p1cmKap2A a₂)) :
    (p1CDom01F (p1cdTau 2) a₂ h0 h).Iso (p1TripDom0F l (p1cmKap2A a₂) hl) :=
  p1cmForgetIso (p1cmIso01_τ2 h0 h hl) _ _ p1cmPerm2_lab

/-- **The domains of type `01` are domains at `D₁₂₃` near `κ = 0`**: for `0 < |a₂| < 1/2` the
coordinate `κ = κ₂(c(a₂))` satisfies `0 < |κ| < 1/5`, and `p1CDom01 a₂ ≅ p1TripDom0 λ₂ κ`
(relabelled by `p1cmPerm2`), and the same for the forgetful domains with the label `τ₂`. -/
theorem p1cm_iso01_near_τ2 {a₂ : ℂ} (h0 : a₂ ≠ 0) (h : ‖a₂‖ < 1 / 2) :
    p1cmKap2A a₂ ≠ 0 ∧ ‖p1cmKap2A a₂‖ < 1 / 5 ∧
      Nonempty (((p1CDom01 a₂ h0 h).relabelMarked p1cmPerm2).Iso
        (p1TripDom0 (p1cmLam2 (nodeSa_c a₂)) (p1cmKap2A a₂)
          (p1cm2_lam2 (nodeSa_c_ne_zero _) (p1cm_c_lt h0 h)))) ∧
      Nonempty ((p1CDom01F (p1cdTau 2) a₂ h0 h).Iso
        (p1TripDom0F (p1cmLam2 (nodeSa_c a₂)) (p1cmKap2A a₂)
          (p1cm2_lam2 (nodeSa_c_ne_zero _) (p1cm_c_lt h0 h)))) :=
  ⟨(p1cm_kap2A_near h0 h).1, (p1cm_kap2A_near h0 h).2, ⟨p1cmIso01_τ2 h0 h _⟩,
    ⟨p1cmIso01F_τ2 h0 h _⟩⟩

/-! ## 5. Every ghost coordinate with `0 < |κ| < 1/5` comes from a corner domain of type `01` -/

/-- **For `0 < |κ| < 1/5`, `c = κ_s(1 - κ)` is admissible**, `|c| < 1/4`, and `κ₂(c) = κ`. -/
theorem p1cm_kap2_inv {κ : ℂ} (hκ0 : κ ≠ 0) (hκ : ‖κ‖ < 1 / 5) :
    P1cdPar (p1cmKap (1 - κ)) ∧ ‖p1cmKap (1 - κ)‖ < 1 / 4 ∧ p1cmKap2 (p1cmKap (1 - κ)) = κ := by
  have hn : ‖(1 - κ) - 1‖ < 1 / 5 := by rwa [sub_sub_cancel_left, norm_neg]
  have hne : 1 - κ ≠ 1 := by
    intro e; apply hκ0; linear_combination -e
  obtain ⟨hc, hc4, -⟩ := p1cm_kap_inv hn hne
  have hd := p1cm_norm_one_add_I_mul_ge' hn
  have hd0 : 1 + Complex.I * (1 - κ) ≠ 0 := by
    intro h; rw [h, norm_zero] at hd; linarith
  exact ⟨hc, hc4, p1cmKap2_kap hd0⟩

/-- An isomorphism `p1CDom01c c ≅ p1TripDom0 λ κ` (relabelled by `p1cmPerm2`) whenever
`κ = κ₂(c)`, and the same for the forgetful domains. -/
theorem p1cm_iso01_of_eq_τ2 {c l κ : ℂ} (hc : P1cdPar c) (e : p1cmKap2 c = κ)
    (h : P1TripLam l κ) :
    Nonempty (((p1CDom01c c hc).relabelMarked p1cmPerm2).Iso (p1TripDom0 l κ h)) ∧
      Nonempty (((p1CDom01c c hc).forgetMarked (p1cdLab (p1cdTau 2))).Iso
        (p1TripDom0F l κ h)) := by
  subst e
  exact ⟨⟨p1cmIso01c_τ2 hc h⟩, ⟨p1cmIso01cF_τ2 hc h⟩⟩

/-- **Every domain at `D₁₂₃` with `0 < |κ| < 1/5` is a corner domain of type `01`**:
`p1TripDom0 λ κ ≅ p1CDom01c (κ_s(1 - κ))` (relabelled by `p1cmPerm2`), and the same for the
forgetful domains with the label `τ₂`. -/
theorem p1cm_iso01_of_kap_τ2 {l κ : ℂ} (hκ0 : κ ≠ 0) (hκ : ‖κ‖ < 1 / 5) (h : P1TripLam l κ) :
    ∃ hc : P1cdPar (p1cmKap (1 - κ)),
      Nonempty (((p1CDom01c (p1cmKap (1 - κ)) hc).relabelMarked p1cmPerm2).Iso
        (p1TripDom0 l κ h)) ∧
      Nonempty (((p1CDom01c (p1cmKap (1 - κ)) hc).forgetMarked (p1cdLab (p1cdTau 2))).Iso
        (p1TripDom0F l κ h)) := by
  obtain ⟨hc, -, e⟩ := p1cm_kap2_inv hκ0 hκ
  exact ⟨hc, p1cm_iso01_of_eq_τ2 hc e h⟩

/-! ## 6. The domain of type `11` is a glued domain at `D₁₂₃` near `κ = 0` -/

/-- **The scaling of type `11` for `τ₂`**: `λ₂₁₁ = E(c₂)/((1 + i)c₂)`. -/
def p1cmLam2_11 (c₁ c₂ : ℂ) : ℂ := p1cmE c₁ c₂ c₂ / ((1 + Complex.I) * c₂)

/-- **The ghost coordinate of type `11` for `τ₂`**: `κ₂₁₁ = κ₂(c₂) E(1)/E(c₂)`. -/
def p1cmKap2_11 (c₁ c₂ : ℂ) : ℂ := p1cmKap2 c₂ * p1cmE c₁ c₂ 1 / p1cmE c₁ c₂ c₂

/-- **At `c₁ = 0`, `λ₂₁₁ = λ₂(c₂)`.** -/
theorem p1cmLam2_11_zero (c₂ : ℂ) : p1cmLam2_11 0 c₂ = p1cmLam2 c₂ := by
  rw [p1cmLam2_11, p1cmE_zero, p1cmLam2]

/-- **At `c₁ = 0`, `κ₂₁₁ = κ₂(c₂)`.** -/
theorem p1cmKap2_11_zero (c₂ : ℂ) : p1cmKap2_11 0 c₂ = p1cmKap2 c₂ := by
  rw [p1cmKap2_11, p1cmE_zero, p1cmE_zero, mul_one, div_one]

/-- **`κ₂₁₁ = 1/κ₀₁₁`.** -/
theorem p1cmKap2_11_eq_inv (c₁ c₂ : ℂ) : p1cmKap2_11 c₁ c₂ = (p1cmKap0_11 c₁ c₂)⁻¹ := by
  rw [p1cmKap0_11_inv]
  simp only [p1cmKap2_11, p1cmKap2, div_eq_mul_inv, mul_inv]
  ring

section Par11

variable {c₁ c₂ : ℂ} (h1 : ‖c₁‖ < 1 / 4) (h2 : ‖c₂‖ < 1 / 4) (h20 : c₂ ≠ 0)
include h1 h2 h20

/-- `c₁/λ₂₁₁ = V₂`. -/
lemma p1cm2_div_lam11 : c₁ / p1cmLam2_11 c₁ c₂ = p1cmV2 c₁ c₂ := by
  have hE := p1cmE_ne h1 h2 (z := c₂) (by linarith)
  have hb := p1tco_one_add_I_ne
  unfold p1cmLam2_11 p1cmV2
  field_simp

/-- `λ₂₁₁ κ₂₁₁ = E(1)/(1 + ic₂) = λ₀₁₁`. -/
lemma p1cm2_lam11_mul : p1cmLam2_11 c₁ c₂ * p1cmKap2_11 c₁ c₂ = p1cmLam0_11 c₁ c₂ := by
  have hE := p1cmE_ne h1 h2 (z := c₂) (by linarith)
  have ha := p1cm_one_add_I_mul_ne (c := c₂) (by linarith)
  have hb := p1tco_one_add_I_ne
  unfold p1cmLam2_11 p1cmKap2_11 p1cmKap2 p1cmLam0_11
  field_simp

/-- `c₁/(λ₂₁₁ κ₂₁₁) = V₁`. -/
lemma p1cm2_div_lam11_kap : c₁ / (p1cmLam2_11 c₁ c₂ * p1cmKap2_11 c₁ c₂) = p1cmV1 c₁ c₂ := by
  rw [p1cm2_lam11_mul h1 h2 h20, p1cm0_div_lam11 h1 h2]

/-- **`λ₂₁₁ = λ₀₁₁ κ₀₁₁`**: with `κ₂₁₁ = 1/κ₀₁₁`, the two corners exchange the ghost points. -/
lemma p1cm2_lam11_eq : p1cmLam2_11 c₁ c₂ = p1cmLam0_11 c₁ c₂ * p1cmKap0_11 c₁ c₂ := by
  rw [p1cm0_lam11_mul h1 h2 h20, p1cmLam2_11]

/-- **`κ₂₁₁ ∈ Λ_{λ₂₁₁}`** for `0 < |c₁|, |c₂| < 1/4`. -/
theorem p1cm2_lam11 (h10 : c₁ ≠ 0) : P1TripLam (p1cmLam2_11 c₁ c₂) (p1cmKap2_11 c₁ c₂) := by
  have hE1 := p1cm_norm_E h1 h2 (z := 1) (by rw [norm_one])
  have hE2 := p1cm_norm_E h1 h2 (z := c₂) (by linarith)
  have ha := p1cm_one_add_I_mul_ne (c := c₂) (by linarith)
  have hl : 1 / 7 ≤ ‖p1cmLam2_11 c₁ c₂‖ := by
    rw [p1cmLam2_11, norm_div, le_div_iff₀ (norm_pos_iff.2 (mul_ne_zero p1tco_one_add_I_ne h20))]
    linarith [p1cm0_norm_one_add_I_mul_c c₂]
  have hlk : 1 / 7 ≤ ‖p1cmLam2_11 c₁ c₂ * p1cmKap2_11 c₁ c₂‖ := by
    rw [p1cm2_lam11_mul h1 h2 h20, p1cmLam0_11, norm_div, le_div_iff₀ (norm_pos_iff.2 ha)]
    linarith [p1cm0_norm_one_add_I_mul_le' h2]
  refine p1cm0_lam_of ?_ ?_ hl hlk
  · intro h; rw [h, mul_zero, norm_zero] at hlk; linarith
  · intro h
    apply p1cm_V1_ne_V2 h10 h1 h2
    rw [← p1cm2_div_lam11 h1 h2 h20, ← p1cm2_div_lam11_kap h1 h2 h20, h, mul_one]

end Par11

section Iso11

variable {a₁ a₂ : ℂ} (h01 : a₁ ≠ 0) (h1 : ‖a₁‖ < 1 / 2) (h02 : a₂ ≠ 0) (h2 : ‖a₂‖ < 1 / 2)

/-- `λ₂₁₁` and `κ₂₁₁` at the gluing parameters `(a₁, a₂)`. -/
abbrev p1cmLam2_11A (a₁ a₂ : ℂ) : ℂ := p1cmLam2_11 (nodeSa_c a₁) (nodeSa_c a₂)

abbrev p1cmKap2_11A (a₁ a₂ : ℂ) : ℂ := p1cmKap2_11 (nodeSa_c a₁) (nodeSa_c a₂)

include h01 h1 h02 h2 in
theorem p1cm2_lam11A : P1TripLam (p1cmLam2_11A a₁ a₂) (p1cmKap2_11A a₁ a₂) :=
  p1cm2_lam11 (p1cm_c_lt h01 h1) (p1cm_c_lt h02 h2) (nodeSa_c_ne_zero _) (nodeSa_c_ne_zero _)

include h02 h2 in
/-- **`M_{c₁}` sends the points after `Ψ` (read through `p1cmPerm2`) to the marked points of
`p1TripDomSa a₁ λ₂₁₁ κ₂₁₁`.** -/
lemma p1cm2_mob_mid (i : Fin 5) :
    @Eq S2 (nodeSaMfd_mobC (p1cdPar_c h01 h1).ne1 (p1cdPar_c h01 h1).neI
      (p1cmMidE p1cmPerm2 a₁ a₂ h01 h1 h02 h2 i))
      ((p1TripDomSa a₁ (p1cmLam2_11A a₁ a₂) (p1cmKap2_11A a₁ a₂) h01 h1
        (p1cm2_lam11A h01 h1 h02 h2)).marked i) := by
  have hc1 := p1cm_c_lt h01 h1
  have hc2 := p1cm_c_lt h02 h2
  have h20 := nodeSa_c_ne_zero a₂
  have hL := p1cm2_lam11A h01 h1 h02 h2
  obtain ⟨m0, m1, m2, m3, m4⟩ := p1cm_mob_UE (c₂ := nodeSa_c a₂) (p1cdPar_c h01 h1) hc1 hc2
  rw [p1cmMidE_apply, nodeSaMfd_mobC_apply]
  fin_cases i
  · exact m0.trans (p1TripDomSa_marked_zero h01 h1 hL).symm
  · exact m1.trans (p1TripDomSa_marked_one h01 h1 hL).symm
  · refine m3.trans (Eq.trans ?_ (p1TripDomSa_marked_two h01 h1 hL).symm)
    rw [p1cm2_div_lam11 hc1 hc2 h20]
  · exact m4.trans (p1TripDomSa_marked_three h01 h1 hL).symm
  · refine m2.trans (Eq.trans ?_ (p1TripDomSa_marked_four h01 h1 hL).symm)
    rw [p1cm2_div_lam11_kap hc1 hc2 h20]

/-- **The domain of type `11` is the glued domain at `D₁₂₃` with `a = a₁`, near `κ = 0`**:
`M_{c₁} ∘ Ψ` is an isomorphism `p1CDom11 a₁ a₂` (relabelled by `p1cmPerm2`)
`≅ p1TripDomSa a₁ λ₂₁₁ κ₂₁₁`. -/
def p1cmIso11_τ2 :
    ((p1CDom11 a₁ a₂ h01 h1 h02 h2).relabelMarked p1cmPerm2).Iso
      (p1TripDomSa a₁ (p1cmLam2_11A a₁ a₂) (p1cmKap2_11A a₁ a₂) h01 h1
        (p1cm2_lam11A h01 h1 h02 h2)) :=
  (p1cmSphIso p1cmPerm2 (hv := p1cmMidE_injective p1cmPerm2 h01 h1 h02 h2)
      (p1cmPsiE (nodeSa_c_ne_zero a₁) (p1cm_c_lt h01 h1) (nodeSa_c_ne_zero a₂)
        (p1cm_c_lt h02 h2)) (p1cmPsiE_holo _ _ _ _) (fun _ => rfl)).trans
    (p1tdSphIso (nodeSaMfd_mobC (p1cdPar_c h01 h1).ne1 (p1cdPar_c h01 h1).neI)
      (nodeSaMfd_mobC_holo _ _) (p1cm2_mob_mid h01 h1 h02 h2))

/-- **The forgetful domains**: `p1CDom11F τ₂ a₁ a₂ ≅ p1TripDomSaF a₁ λ₂₁₁ κ₂₁₁`. -/
def p1cmIso11F_τ2 :
    (p1CDom11F (p1cdTau 2) a₁ a₂ h01 h1 h02 h2).Iso
      (p1TripDomSaF a₁ (p1cmLam2_11A a₁ a₂) (p1cmKap2_11A a₁ a₂) h01 h1
        (p1cm2_lam11A h01 h1 h02 h2)) :=
  p1cmForgetIso (p1cmIso11_τ2 h01 h1 h02 h2) _ _ p1cmPerm2_lab

end Iso11

/-! ## 7. The limit `(a₁, a₂) → 0` -/

lemma p1cm2_eventually :
    ∀ᶠ q : ℂ × ℂ in (𝓝[≠] 0) ×ˢ (𝓝[≠] 0), (q.1 ≠ 0 ∧ ‖q.1‖ < 1 / 2) ∧ (q.2 ≠ 0 ∧ ‖q.2‖ < 1 / 2) :=
  prod_mem_prod (p1cm0_eventually fun _ h0 h => And.intro h0 h)
    (p1cm0_eventually fun _ h0 h => And.intro h0 h)

/-- **`κ₂₁₁ → 0` as `(a₁, a₂) → 0`**: the corner charts of type `11` for `τ₂` approach the end
`κ = 0` of the glued charts at `D₁₂₃`. -/
theorem p1cmKap2_11_tendsto :
    Tendsto (fun q : ℂ × ℂ => p1cmKap2_11A q.1 q.2) ((𝓝[≠] 0) ×ˢ (𝓝[≠] 0)) (𝓝 0) :=
  p1cmKap0_11_inv_tendsto.congr fun _ => (p1cmKap2_11_eq_inv _ _).symm

/-- **`λ₂₁₁ κ₂₁₁ → 1` as `(a₁, a₂) → 0`.** -/
theorem p1cmLamKap2_11_tendsto :
    Tendsto (fun q : ℂ × ℂ => p1cmLam2_11A q.1 q.2 * p1cmKap2_11A q.1 q.2)
      ((𝓝[≠] 0) ×ˢ (𝓝[≠] 0)) (𝓝 1) := by
  refine p1cmLam0_11_tendsto.congr' ?_
  filter_upwards [p1cm2_eventually] with q hq
  exact (p1cm2_lam11_mul (p1cm_c_lt hq.1.1 hq.1.2) (p1cm_c_lt hq.2.1 hq.2.2)
    (nodeSa_c_ne_zero _)).symm

lemma p1cm2_lam11_inv_continuousAt :
    ContinuousAt (fun q : ℂ × ℂ => (1 + Complex.I) * q.2 / p1cmE q.1 q.2 q.2) (0, 0) := by
  unfold p1cmE
  fun_prop (disch := simp)

/-- **`|λ₂₁₁| → ∞` as `(a₁, a₂) → 0`**: the scaling of the glued charts near `κ = 0` is
large. -/
theorem p1cmLam2_11_norm_tendsto :
    Tendsto (fun q : ℂ × ℂ => ‖p1cmLam2_11A q.1 q.2‖) ((𝓝[≠] 0) ×ˢ (𝓝[≠] 0)) atTop := by
  refine p1cm0_norm_tendsto_atTop ?_ ?_
  · have h := p1cm2_lam11_inv_continuousAt.tendsto.comp p1cm_tendsto_cc
    simp only [mul_zero, zero_div] at h
    refine h.congr fun q => ?_
    simp only [Function.comp_apply, p1cmLam2_11A, p1cmLam2_11, inv_div]
  · filter_upwards [p1cm2_eventually] with q hq
    exact p1tco_lam_ne_zero (p1cm2_lam11A hq.1.1 hq.1.2 hq.2.1 hq.2.2)

/-! ## 8. Witnesses -/

/-- **Witness `a₂ = 1/4`**, chart `λ = λ₂(c)`. -/
def p1cmIso01_τ2_quarter :
    ((p1CDom01 (1 / 4) p1cm_quarter.1 p1cm_quarter.2).relabelMarked p1cmPerm2).Iso
      (p1TripDom0 (p1cmLam2 (nodeSa_c (1 / 4))) (p1cmKap2A (1 / 4))
        (p1cm2_lam2 (nodeSa_c_ne_zero _) (p1cm_c_lt p1cm_quarter.1 p1cm_quarter.2))) :=
  p1cmIso01_τ2 _ _ _

/-- **Witness `a₂ = 1/8`**, chart `λ = 1/κ₂(c)`, forgetful form with the label `τ₂`. -/
def p1cmIso01F_τ2_eighth :
    (p1CDom01F (p1cdTau 2) (1 / 8) p1cm_eighth.1 p1cm_eighth.2).Iso
      (p1TripDom0F (p1cmKap2A (1 / 8))⁻¹ (p1cmKap2A (1 / 8))
        (p1cm2_lam_inv (nodeSa_c_ne_zero _) (p1cm_c_lt p1cm_eighth.1 p1cm_eighth.2))) :=
  p1cmIso01F_τ2 _ _ _

/-- **Witness `κ = 1/10`** in the chart `λ = 10`: the domain at `D₁₂₃` is a corner domain. -/
theorem p1cm_witness_kap_τ2 :
    ∃ (h : P1TripLam (1 / 10)⁻¹ (1 / 10)) (hc : P1cdPar (p1cmKap (1 - 1 / 10))),
      Nonempty (((p1CDom01c (p1cmKap (1 - 1 / 10)) hc).relabelMarked p1cmPerm2).Iso
        (p1TripDom0 (1 / 10)⁻¹ (1 / 10) h)) := by
  have hn : ‖(1 / 10 : ℂ)‖ < 1 / 5 := by
    rw [Complex.norm_div, norm_one, Complex.norm_ofNat]; norm_num
  have h0 : (1 / 10 : ℂ) ≠ 0 := by norm_num
  have h : P1TripLam (1 / 10)⁻¹ (1 / 10) := p1tco_lam_inv h0 (by linarith)
  obtain ⟨hc, hi, -⟩ := p1cm_iso01_of_kap_τ2 h0 hn h
  exact ⟨h, hc, hi⟩

/-- **Witness `a₁ = 1/4`, `a₂ = 1/8`** for type `11`, forgetful form with the label `τ₂`. -/
def p1cmIso11F_τ2_witness :
    (p1CDom11F (p1cdTau 2) (1 / 4) (1 / 8) p1cm_quarter.1 p1cm_quarter.2 p1cm_eighth.1
        p1cm_eighth.2).Iso
      (p1TripDomSaF (1 / 4) (p1cmLam2_11A (1 / 4) (1 / 8)) (p1cmKap2_11A (1 / 4) (1 / 8))
        p1cm_quarter.1 p1cm_quarter.2
        (p1cm2_lam11A p1cm_quarter.1 p1cm_quarter.2 p1cm_eighth.1 p1cm_eighth.2)) :=
  p1cmIso11F_τ2 _ _ _ _

end GWMemoir
