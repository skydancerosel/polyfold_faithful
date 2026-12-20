import GWMemoir.P1NN49

/-!
# Two ghost-bubble charts of one stratum: the domain map of the transition in the neck

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17 (the
transitions between charts of the same type) and §2.6, Theorem 2.57 (data (2): the embeddings
`φ_(a,v)` of the necks), for the ghost-bubble charts `N_s(c)`, `N_s(c')` of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

Over `a ≠ 0` the objects are `M_c ∘ ⊕_a W ∘ Ψ_a⁻¹` on the sphere model, `Ψ_a = M_{c(a)}`
(`nodeSa_mob`) after the coordinates `Φ_a` of the glued surface, in which the glued map
`p1NGl` is written (`χ = ζ` on the main sphere and the neck, `ζ = c(a)/w` on the ghost core).  A
transition with `u_{x'} ∘ μ_p = u_x` and `a′ = a(τ q)` changes these coordinates by

  `T = M_{c'}⁻¹ ∘ m_λ ∘ M_c`,   `c = c(a)`, `c' = c(a′)`, `λ = λ(χ p)`,

(`m_λ` = `μ_p` in `χ`, `GWMemoir.p1nn_mu_eq`).  Here `T` is computed:

* **`p1nc_lf_T_eq`**: `M_{c'}(T(ζ)) = m_λ(M_c(ζ))` with
  `T(ζ) = (L + (1 − L)ζ)/((L + K) + (1 − L − K)ζ)`,
  `K = (c − i)(1 − c')/(λ(c' − i)(1 − c))`, `L = c'K/(1 − c') − c/(1 − c)` (`p1ncLfT`);
  in the coordinate `u = 1/ζ − 1` it is `u ↦ Ku/(1 + Lu)`, from `M_c : u ↦ k_c u/(1 − ĉ u)`,
  `m_λ : u ↦ u/λ`.
* **`p1nc_lf_T_sphere`**: on `S²`, `M_{c'}⁻¹(μ_p(M_c(χ⁻¹ ζ))) = χ⁻¹(T(ζ))` (`nodeSa_mobInv`,
  `nodeSa_mob`, `p1nnMu`), the domain map of the transition in the coordinates of `p1NGl`.
* **`p1nc_lf_T_ghost`**: in the ghost coordinate `w = c/ζ`, `w′ = c'/T(c/w)` is
  `Λ((K + L)w + (1 − L − K)c)/((1 − L) + ℓw)` with `Λ = c'/c`, `ℓ = L/c`.
* **`p1nc_lf_T_main`**: on the main side, `T(ζ) = ζ (1 − L + L/ζ)/((K + L) + (1 − L − K)ζ)`, the
  form `z ↦ z + d + r(z)` in the polar coordinates `ζ = e^{−2π(z + 1)}` of the neck.
* **`p1nc_lf_gl_rel`**: the isomorphism relation `u' ∘ μ_p = u` of the objects reads
  `⊕_{a′}W'(χ⁻¹ T(ζ)) = M_{C'}⁻¹ M_C(⊕_a W(χ⁻¹ ζ))` in the coordinates of `p1NGl`.
* **`p1nc_lf_T_zero`**: at `c = c' = 0`, `K = 1/λ`, `L = 0` and `T = m_λ` (the transition over
  `a = 0` on the main sphere, `GWMemoir.P1NN9`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

section T

/-- `K = (c − i)(1 − c')/(λ(c' − i)(1 − c))`. -/
def p1ncLfK (c c' l : ℂ) : ℂ := (c - Complex.I) * (1 - c') / (l * (c' - Complex.I) * (1 - c))

/-- `L = c'K/(1 − c') − c/(1 − c)`. -/
def p1ncLfL (c c' l : ℂ) : ℂ := c' / (1 - c') * p1ncLfK c c' l - c / (1 - c)

/-- The numerator `L + (1 − L)ζ` of `T`. -/
def p1ncLfTN (c c' l ζ : ℂ) : ℂ := p1ncLfL c c' l + (1 - p1ncLfL c c' l) * ζ

/-- The denominator `(L + K) + (1 − L − K)ζ` of `T`. -/
def p1ncLfTD (c c' l ζ : ℂ) : ℂ :=
  (p1ncLfL c c' l + p1ncLfK c c' l) + (1 - p1ncLfL c c' l - p1ncLfK c c' l) * ζ

/-- **The domain map `T = M_{c'}⁻¹ ∘ m_λ ∘ M_c`** in the chart `χ`. -/
def p1ncLfT (c c' l ζ : ℂ) : ℂ := p1ncLfTN c c' l ζ / p1ncLfTD c c' l ζ

/-- The denominator `(1 − c)(ζ − i) + (λ − 1)(1 − i)(ζ − c)` of `m_λ(M_c(ζ))`. -/
def p1ncLfDm (c l ζ : ℂ) : ℂ :=
  (1 - c) * (ζ - Complex.I) + (l - 1) * (1 - Complex.I) * (ζ - c)

variable {c c' l ζ : ℂ}

lemma p1nc_lf_TN_sub (hc : c ≠ 1) (hc' : c' ≠ 1) (hcI : c' ≠ Complex.I) (hl : l ≠ 0) :
    p1ncLfTN c c' l ζ - c' * p1ncLfTD c c' l ζ = (ζ - c) * (1 - c') / (1 - c) := by
  have h1 : (1 : ℂ) - c ≠ 0 := sub_ne_zero.2 (Ne.symm hc)
  have h2 : (1 : ℂ) - c' ≠ 0 := sub_ne_zero.2 (Ne.symm hc')
  have h3 : c' - Complex.I ≠ 0 := sub_ne_zero.2 hcI
  unfold p1ncLfTN p1ncLfTD p1ncLfL p1ncLfK
  field_simp
  ring

lemma p1nc_lf_TN_subI (hc : c ≠ 1) (hc' : c' ≠ 1) (hcI : c' ≠ Complex.I) (hl : l ≠ 0) :
    p1ncLfTN c c' l ζ - Complex.I * p1ncLfTD c c' l ζ = p1ncLfDm c l ζ / (l * (1 - c)) := by
  have h1 : (1 : ℂ) - c ≠ 0 := sub_ne_zero.2 (Ne.symm hc)
  have h2 : (1 : ℂ) - c' ≠ 0 := sub_ne_zero.2 (Ne.symm hc')
  have h3 : c' - Complex.I ≠ 0 := sub_ne_zero.2 hcI
  unfold p1ncLfTN p1ncLfTD p1ncLfL p1ncLfK p1ncLfDm
  field_simp
  ring_nf

lemma p1nc_lf_one_add_M (hc : c ≠ 1) (hζ : ζ ≠ Complex.I) :
    1 + (l - 1) * nodeSa_M c ζ = p1ncLfDm c l ζ / ((1 - c) * (ζ - Complex.I)) := by
  have h1 : (1 : ℂ) - c ≠ 0 := sub_ne_zero.2 (Ne.symm hc)
  have h2 : ζ - Complex.I ≠ 0 := sub_ne_zero.2 hζ
  unfold nodeSa_M p1ncLfDm
  field_simp

/-- **`m_λ(M_c(ζ)) = λ(1 − i)(ζ − c)/D_m`.** -/
lemma p1nc_lf_mM (hc : c ≠ 1) (hζ : ζ ≠ Complex.I) :
    p1nnM l (nodeSa_M c ζ) = l * (1 - Complex.I) * (ζ - c) / p1ncLfDm c l ζ := by
  have h1 : (1 : ℂ) - c ≠ 0 := sub_ne_zero.2 (Ne.symm hc)
  have h2 : ζ - Complex.I ≠ 0 := sub_ne_zero.2 hζ
  unfold p1nnM
  rw [p1nc_lf_one_add_M hc hζ, nodeSa_M, mul_div_assoc', div_div_div_cancel_right₀
    (mul_ne_zero h1 h2)]
  ring_nf

/-- **`M_{c'}(T(ζ)) = m_λ(M_c(ζ))`**: `T` is `M_{c'}⁻¹ ∘ m_λ ∘ M_c`, for `c, c' ≠ 1`, `c' ≠ i`,
`λ ≠ 0`, `ζ ≠ i` and the denominator of `T` at `ζ` non-zero. -/
theorem p1nc_lf_T_eq (hc : c ≠ 1) (hc' : c' ≠ 1) (hcI : c' ≠ Complex.I) (hl : l ≠ 0)
    (hζ : ζ ≠ Complex.I) (hD : p1ncLfTD c c' l ζ ≠ 0) :
    nodeSa_M c' (p1ncLfT c c' l ζ) = p1nnM l (nodeSa_M c ζ) := by
  have h1 : (1 : ℂ) - c ≠ 0 := sub_ne_zero.2 (Ne.symm hc)
  have h2 : (1 : ℂ) - c' ≠ 0 := sub_ne_zero.2 (Ne.symm hc')
  rw [p1nc_lf_mM hc hζ]
  have eA : p1ncLfT c c' l ζ - c' = (ζ - c) * (1 - c') / (1 - c) / p1ncLfTD c c' l ζ := by
    rw [← p1nc_lf_TN_sub hc hc' hcI hl, p1ncLfT, eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD]
  have eB : p1ncLfT c c' l ζ - Complex.I =
      p1ncLfDm c l ζ / (l * (1 - c)) / p1ncLfTD c c' l ζ := by
    rw [← p1nc_lf_TN_subI hc hc' hcI hl, p1ncLfT, eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD]
  unfold nodeSa_M
  rw [eA, eB]
  by_cases hDm : p1ncLfDm c l ζ = 0
  · simp [hDm]
  field_simp

/-- **The domain map on `S²`**: for `ζ ≠ i` in the neck coordinate, `p ≠ −e₂`,
`1 + (λ − 1)M_c(ζ) ≠ 0` (`λ = λ(χ p)`), `c, c' ≠ 1, i` and the denominator of `T` non-zero,
`M_{c'}⁻¹(μ_p(M_c(χ⁻¹ ζ))) = χ⁻¹(T(ζ))`. -/
theorem p1nc_lf_T_sphere {p : S2} {hp0 : p ≠ pt 0} {hp2 : p ≠ pt 2} (hpn : p ≠ -pt 2)
    (hc : c ≠ 1) (hc' : c' ≠ 1) (hcI' : c' ≠ Complex.I)
    (hl : p1nnLam (nodeU_chart p) ≠ 0) (hζ : ζ ≠ Complex.I)
    (hden : 1 + (p1nnLam (nodeU_chart p) - 1) * nodeSa_M c ζ ≠ 0)
    (hD : p1ncLfTD c c' (p1nnLam (nodeU_chart p)) ζ ≠ 0) :
    nodeSa_mobInv c' (p1nnMu p hp0 hp2 (nodeSa_mob c (nodeU_chart.symm ζ))) =
      nodeU_chart.symm (p1ncLfT c c' (p1nnLam (nodeU_chart p)) ζ) := by
  set l := p1nnLam (nodeU_chart p) with hl_def
  have hz1 : nodeU_chart.symm ζ ≠ pt 1 := by
    intro h; apply hζ; rw [← nodeSa_chi_chi_symm ζ, h, nodeU_chart_pt1]
  have hm : nodeSa_mob c (nodeU_chart.symm ζ) = nodeU_chart.symm (nodeSa_M c ζ) := by
    rw [nodeSa_mob_of (nodeSa_chi_symm_ne ζ) hz1, nodeSa_chi_chi_symm]
  have hμ : p1nnMu p hp0 hp2 (nodeSa_mob c (nodeU_chart.symm ζ)) =
      nodeU_chart.symm (p1nnM l (nodeSa_M c ζ)) := by
    rw [hm, p1nn_mu_of_den hpn (nodeSa_chi_symm_ne _) (by rwa [nodeSa_chi_chi_symm]),
      nodeSa_chi_chi_symm]
  have hTI : p1ncLfT c c' l ζ ≠ Complex.I := by
    intro hT
    have h1 : (1 : ℂ) - c ≠ 0 := sub_ne_zero.2 (Ne.symm hc)
    have h2 : ζ - Complex.I ≠ 0 := sub_ne_zero.2 hζ
    have hDm : p1ncLfDm c l ζ ≠ 0 := by
      rw [p1nc_lf_one_add_M hc hζ] at hden
      exact fun h => hden (by rw [h, zero_div])
    have e := p1nc_lf_TN_subI (ζ := ζ) hc hc' hcI' hl
    have e2 : p1ncLfTN c c' l ζ - Complex.I * p1ncLfTD c c' l ζ = 0 := by
      have : p1ncLfTN c c' l ζ = Complex.I * p1ncLfTD c c' l ζ := by
        rw [p1ncLfT, div_eq_iff hD] at hT; rw [hT]
      rw [this, sub_self]
    rw [e2] at e
    exact div_ne_zero hDm (mul_ne_zero hl h1) e.symm
  have hT1 : nodeU_chart.symm (p1ncLfT c c' l ζ) ≠ pt 1 := by
    intro h; apply hTI; rw [← nodeSa_chi_chi_symm (p1ncLfT c c' l ζ), h, nodeU_chart_pt1]
  have hm' : nodeSa_mob c' (nodeU_chart.symm (p1ncLfT c c' l ζ)) =
      nodeU_chart.symm (p1nnM l (nodeSa_M c ζ)) := by
    rw [nodeSa_mob_of (nodeSa_chi_symm_ne _) hT1, nodeSa_chi_chi_symm,
      p1nc_lf_T_eq hc hc' hcI' hl hζ hD]
  rw [hμ, ← hm']
  have hcI'' : c' ≠ Complex.I := hcI'
  exact nodeSa_mobInv_mob hc' hcI'' _

/-- **`T` on the ghost side**: `c'/T(c/w) = Λ((K + L)w + (1 − L − K)c)/((1 − L) + ℓw)`,
`Λ = c'/c`, `ℓ = L/c`, for `c, w ≠ 0`. -/
theorem p1nc_lf_T_ghost (hc0 : c ≠ 0) {w : ℂ} (hw : w ≠ 0) :
    c' / p1ncLfT c c' l (c / w) =
      c' / c * ((p1ncLfK c c' l + p1ncLfL c c' l) * w +
        (1 - p1ncLfL c c' l - p1ncLfK c c' l) * c) /
      ((1 - p1ncLfL c c' l) + p1ncLfL c c' l / c * w) := by
  unfold p1ncLfT p1ncLfTN p1ncLfTD
  set K := p1ncLfK c c' l
  set L := p1ncLfL c c' l
  have eN : L + (1 - L) * (c / w) = c * ((1 - L) + L / c * w) / w := by
    field_simp; ring
  have eD : (L + K) + (1 - L - K) * (c / w) = ((K + L) * w + (1 - L - K) * c) / w := by
    field_simp; ring
  rw [eN, eD, div_div_div_cancel_right₀ hw, div_div_eq_mul_div]
  by_cases hE : (1 - L) + L / c * w = 0
  · rw [hE]; simp
  field_simp

/-- **`T` on the main side**: `T(ζ) = ζ(1 − L + L/ζ)/((K + L) + (1 − L − K)ζ)` for `ζ ≠ 0`. -/
theorem p1nc_lf_T_main (hζ : ζ ≠ 0) :
    p1ncLfT c c' l ζ = ζ * (1 - p1ncLfL c c' l + p1ncLfL c c' l / ζ) / p1ncLfTD c c' l ζ := by
  unfold p1ncLfT p1ncLfTN
  congr 1
  field_simp
  ring

/-- **At `c = c' = 0`**: `K = 1/λ`, `L = 0` and `T = m_λ`. -/
theorem p1nc_lf_T_zero (hl : l ≠ 0) :
    p1ncLfK 0 0 l = l⁻¹ ∧ p1ncLfL 0 0 l = 0 ∧ ∀ ζ, p1ncLfT 0 0 l ζ = p1nnM l ζ := by
  have hK : p1ncLfK 0 0 l = l⁻¹ := by
    unfold p1ncLfK
    field_simp [Complex.I_ne_zero]
  have hL : p1ncLfL 0 0 l = 0 := by simp [p1ncLfL]
  refine ⟨hK, hL, fun ζ => ?_⟩
  unfold p1ncLfT p1ncLfTN p1ncLfTD p1nnM
  rw [hK, hL]
  simp only [zero_add, sub_zero, one_mul]
  by_cases hE : 1 + (l - 1) * ζ = 0
  · have : l⁻¹ + (1 - l⁻¹) * ζ = 0 := by
      rw [show l⁻¹ + (1 - l⁻¹) * ζ = l⁻¹ * (1 + (l - 1) * ζ) by field_simp, hE, mul_zero]
    rw [this, hE, div_zero, div_zero]
  rw [show l⁻¹ + (1 - l⁻¹) * ζ = l⁻¹ * (1 + (l - 1) * ζ) by field_simp]
  field_simp

end T

/-- **The hypotheses of `p1nc_lf_T_sphere` are satisfiable**: `c = c' = 0`, `p = e₁` (`λ = 1`),
`ζ = 0`. -/
theorem p1nc_lf_T_sphere_witness :
    (0 : ℂ) ≠ 1 ∧ (0 : ℂ) ≠ Complex.I ∧ p1nnLam (nodeU_chart (pt 1)) ≠ 0 ∧
      (0 : ℂ) ≠ Complex.I ∧
      1 + (p1nnLam (nodeU_chart (pt 1)) - 1) * nodeSa_M 0 0 ≠ 0 ∧
      p1ncLfTD 0 0 (p1nnLam (nodeU_chart (pt 1))) 0 ≠ 0 := by
  have hI : (0 : ℂ) ≠ Complex.I := fun h => Complex.I_ne_zero h.symm
  rw [nodeU_chart_pt1, p1nnLam_I]
  refine ⟨zero_ne_one, hI, one_ne_zero, hI, by simp, ?_⟩
  obtain ⟨hK, hL, -⟩ := p1nc_lf_T_zero (l := 1) one_ne_zero
  unfold p1ncLfTD
  rw [hK, hL]
  simp

/-! ## The glued maps under the domain map -/

/-- **The relation of the glued maps in the coordinates of `p1NGl`**: if
`u' ∘ μ_p = u` for `u = M_C ∘ ⊕_a W ∘ Ψ_a⁻¹`, `u' = M_{C'} ∘ ⊕_{a′} W' ∘ Ψ_{a′}⁻¹`
(`0 < |a|, |a′| < 1/2`), then `⊕_{a′}W'(χ⁻¹ T(ζ)) = M_{C'}⁻¹ M_C(⊕_a W(χ⁻¹ ζ))` for `ζ ≠ i`, under
the conditions of `p1nc_lf_T_sphere` with `c = c(a)`, `c' = c(a′)`. -/
theorem p1nc_lf_gl_rel (L : LocalAddition E2 S2) (β : ℝ → ℝ) {C C' : p1Conf3} {a a' : ℂ}
    (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (ha0' : a' ≠ 0) (ha' : ‖a'‖ < 1 / 2)
    {η η' : Section E2 twoSpheres} {p : S2} {hp0 : p ≠ pt 0} {hp2 : p ≠ pt 2}
    (hpn : p ≠ -pt 2)
    (hrel : ∀ y, p1NMapSa L C' β a' η' (p1nnMu p hp0 hp2 y) = p1NMapSa L C β a η y)
    (hl : p1nnLam (nodeU_chart p) ≠ 0) {ζ : ℂ} (hζ : ζ ≠ Complex.I)
    (hden : 1 + (p1nnLam (nodeU_chart p) - 1) * nodeSa_M (nodeSa_c a) ζ ≠ 0)
    (hD : p1ncLfTD (nodeSa_c a) (nodeSa_c a') (p1nnLam (nodeU_chart p)) ζ ≠ 0) :
    p1NGl β a' (p1NPre L η')
        (nodeU_chart.symm (p1ncLfT (nodeSa_c a) (nodeSa_c a') (p1nnLam (nodeU_chart p)) ζ)) =
      p1MobInv C' (p1Mob C (p1NGl β a (p1NPre L η) (nodeU_chart.symm ζ))) := by
  have e := hrel (nodeSa_mob (nodeSa_c a) (nodeU_chart.symm ζ))
  change p1Mob C' (p1NGl β a' (p1NPre L η') (nodeSa_mobInv (nodeSa_c a')
      (p1nnMu p hp0 hp2 (nodeSa_mob (nodeSa_c a) (nodeU_chart.symm ζ))))) =
    p1Mob C (p1NGl β a (p1NPre L η) (nodeSa_mobInv (nodeSa_c a)
      (nodeSa_mob (nodeSa_c a) (nodeU_chart.symm ζ)))) at e
  rw [nodeSa_mobInv_mob (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha),
    p1nc_lf_T_sphere hpn (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_one ha0' ha')
      (nodeSa_c_ne_I ha0' ha') hl hζ hden hD] at e
  rw [← e, p1MobInv_p1Mob]

end GWMemoir
