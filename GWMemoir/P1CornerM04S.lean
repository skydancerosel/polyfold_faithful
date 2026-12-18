import GWMemoir.P1CornerM04

/-!
# The corner charts of type `11` and the glued charts at `D₁₂₃`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 2.12 and
Proposition 3.12 (p. 69), for `M̄₀,₃(ℙ¹, 1)`: the domain of a corner chart with both nodes
glued (type `11`, `p1CDom11 a₁ a₂`) is a glued domain of a chart at `D₁₂₃`
(`p1TripDomSa a λ κ`) with the same gluing parameter `a = a₁` of the main–ghost node.

The corner sphere carries `(σ₁, σ₂, z_k, z_i, z_j) = χ⁻¹(1/c₁, i/c₁, 1, c₂, -i c₂)`.  The
Möbius map `Ψ(z) = (c₁ z - c₁)/(-i c₁² z + 1 - c₁ + i c₁)` (`p1cmPsi11`) sends
`1/c₁ ↦ 1`, `i/c₁ ↦ i`, `1 ↦ 0`, `c₂ ↦ W₂`, `-i c₂ ↦ W₄`, and `M_{c₁}` (the normalization of
`S_{a₁}`) then gives the marked points of `p1TripDomSa a₁ λ κ` with `c₁/λ = W₂`,
`c₁/(λκ) = W₄`.  With `D(u) = 1 - c₁ + i c₁ - c₁² u` (`p1cmD`):

  `λ₁₁ = D(i c₂)/(c₂ - 1)`,  `κ₁₁ = κ_s(c₂) · D(c₂)/D(i c₂)`  (`p1cmLam11`, `p1cmKap11`).

At `c₁ = 0` these are the values `λ_s(c₂)`, `κ_s(c₂)` of type `01` (`p1cmLam11_zero`,
`p1cmKap11_zero`); in general `κ₁₁ - κ_s(c₂) = κ_s(c₂) c₁² c₂ (i - 1)/D(i c₂)`
(`p1cmKap11_sub`).

## Main results

* **`p1cmIso11`**: for `0 < |a₁|, |a₂| < 1/2`, an isomorphism `p1CDom11 a₁ a₂` (relabelled by
  `(2 3)`) `≅ p1TripDomSa a₁ λ₁₁ κ₁₁`, with `κ₁₁ ∈ Λ_{λ₁₁}` (`p1cm_lam11`).
* **`p1cmIso11F`**: the forgetful domains `p1CDom11F τ₁ a₁ a₂ ≅ p1TripDomSaF a₁ λ₁₁ κ₁₁`.
* **`p1cmKap11_tendsto`**, `p1cmLam11_tendsto`: as `(a₁, a₂) → 0`, `κ₁₁ → 1` (the boundary
  point) and `λ₁₁ → -1`.
* Witness `a₁ = 1/4`, `a₂ = 1/8`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

/-! ## 1. The parameters `λ₁₁`, `κ₁₁` -/

/-- `D(u) = 1 - c₁ + i c₁ - c₁² u`. -/
def p1cmD (c₁ u : ℂ) : ℂ := 1 - c₁ + Complex.I * c₁ - c₁ ^ 2 * u

/-- `W₂ = c₁(c₂ - 1)/D(i c₂)`, the image of `z_i`. -/
def p1cmW2 (c₁ c₂ : ℂ) : ℂ := c₁ * (c₂ - 1) / p1cmD c₁ (Complex.I * c₂)

/-- `W₄ = -c₁(1 + i c₂)/D(c₂)`, the image of `z_j`. -/
def p1cmW4 (c₁ c₂ : ℂ) : ℂ := -c₁ * (1 + Complex.I * c₂) / p1cmD c₁ c₂

/-- **The scaling of type `11`**: `λ₁₁ = D(i c₂)/(c₂ - 1)`. -/
def p1cmLam11 (c₁ c₂ : ℂ) : ℂ := p1cmD c₁ (Complex.I * c₂) / (c₂ - 1)

/-- **The ghost coordinate of type `11`**: `κ₁₁ = κ_s(c₂) D(c₂)/D(i c₂)`. -/
def p1cmKap11 (c₁ c₂ : ℂ) : ℂ := p1cmKap c₂ * p1cmD c₁ c₂ / p1cmD c₁ (Complex.I * c₂)

lemma p1cmD_zero (u : ℂ) : p1cmD 0 u = 1 := by simp [p1cmD]

/-- **At `c₁ = 0`, `λ₁₁ = λ_s(c₂)`.** -/
theorem p1cmLam11_zero (c₂ : ℂ) : p1cmLam11 0 c₂ = p1cmLam c₂ := by
  rw [p1cmLam11, p1cmD_zero, p1cmLam]

/-- **At `c₁ = 0`, `κ₁₁ = κ_s(c₂)`.** -/
theorem p1cmKap11_zero (c₂ : ℂ) : p1cmKap11 0 c₂ = p1cmKap c₂ := by
  rw [p1cmKap11, p1cmD_zero, p1cmD_zero, mul_one, div_one]

/-- `|D(u)| > 7/16` for `|c₁| < 1/4`, `|u| ≤ 1`. -/
lemma p1cm_norm_D {c₁ u : ℂ} (h1 : ‖c₁‖ < 1 / 4) (hu : ‖u‖ ≤ 1) : 7 / 16 < ‖p1cmD c₁ u‖ := by
  have e : p1cmD c₁ u = 1 - (c₁ - Complex.I * c₁ + c₁ ^ 2 * u) := by unfold p1cmD; ring
  have h2 : ‖c₁ - Complex.I * c₁ + c₁ ^ 2 * u‖ ≤ ‖c₁‖ + ‖c₁‖ + ‖c₁‖ ^ 2 := by
    calc ‖c₁ - Complex.I * c₁ + c₁ ^ 2 * u‖ ≤ ‖c₁ - Complex.I * c₁‖ + ‖c₁ ^ 2 * u‖ :=
          norm_add_le _ _
      _ ≤ (‖c₁‖ + ‖Complex.I * c₁‖) + ‖c₁ ^ 2 * u‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ ‖c₁‖ + ‖c₁‖ + ‖c₁‖ ^ 2 := by
          rw [norm_mul, Complex.norm_I, one_mul, norm_mul, norm_pow]
          nlinarith [norm_nonneg c₁, norm_nonneg u, sq_nonneg ‖c₁‖]
  have h3 := norm_sub_norm_le (1 : ℂ) (c₁ - Complex.I * c₁ + c₁ ^ 2 * u)
  rw [norm_one, ← e] at h3
  nlinarith [norm_nonneg c₁]

lemma p1cmD_ne {c₁ u : ℂ} (h1 : ‖c₁‖ < 1 / 4) (hu : ‖u‖ ≤ 1) : p1cmD c₁ u ≠ 0 := by
  intro h; have := p1cm_norm_D h1 hu; rw [h, norm_zero] at this; linarith

lemma p1cm_norm_Ic {c : ℂ} (h : ‖c‖ < 1 / 4) : ‖Complex.I * c‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_I, one_mul]; linarith

lemma p1cm_norm_le_one {c : ℂ} (h : ‖c‖ < 1 / 4) : ‖c‖ ≤ 1 := by linarith

/-- **`κ₁₁ - κ_s(c₂) = κ_s(c₂) c₁² c₂ (i - 1)/D(i c₂)`.** -/
theorem p1cmKap11_sub {c₁ c₂ : ℂ} (hD : p1cmD c₁ (Complex.I * c₂) ≠ 0) :
    p1cmKap11 c₁ c₂ - p1cmKap c₂ =
      p1cmKap c₂ * (c₁ ^ 2 * c₂ * (Complex.I - 1)) / p1cmD c₁ (Complex.I * c₂) := by
  unfold p1cmKap11
  rw [eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD]
  unfold p1cmD
  ring

section Par

variable {c₁ c₂ : ℂ} (h1 : ‖c₁‖ < 1 / 4) (h2 : ‖c₂‖ < 1 / 4)
include h1 h2

lemma p1cm_D1_ne : p1cmD c₁ (Complex.I * c₂) ≠ 0 := p1cmD_ne h1 (p1cm_norm_Ic h2)

lemma p1cm_D2_ne : p1cmD c₁ c₂ ≠ 0 := p1cmD_ne h1 (p1cm_norm_le_one h2)

lemma p1cm_c2_sub_ne : c₂ - 1 ≠ 0 := sub_ne_zero.2 (p1tco_ne_one (by linarith))

lemma p1cm_c2_add_ne : 1 + Complex.I * c₂ ≠ 0 := p1cm_one_add_I_mul_ne (by linarith)

/-- `c₁/λ₁₁ = W₂`. -/
lemma p1cm_div_lam11 : c₁ / p1cmLam11 c₁ c₂ = p1cmW2 c₁ c₂ := by
  have hD := p1cm_D1_ne h1 h2
  have hs := p1cm_c2_sub_ne h1 h2
  unfold p1cmLam11 p1cmW2
  field_simp

/-- `λ₁₁ κ₁₁ = -D(c₂)/(1 + i c₂)`. -/
lemma p1cm_lam11_mul : p1cmLam11 c₁ c₂ * p1cmKap11 c₁ c₂ = -p1cmD c₁ c₂ / (1 + Complex.I * c₂) := by
  have hD := p1cm_D1_ne h1 h2
  have hs := p1cm_c2_sub_ne h1 h2
  have ha := p1cm_c2_add_ne h1 h2
  have ha' : 1 + c₂ * Complex.I ≠ 0 := by rwa [mul_comm]
  unfold p1cmLam11 p1cmKap11 p1cmKap
  field_simp
  ring

/-- `c₁/(λ₁₁ κ₁₁) = W₄`. -/
lemma p1cm_div_lam11_kap : c₁ / (p1cmLam11 c₁ c₂ * p1cmKap11 c₁ c₂) = p1cmW4 c₁ c₂ := by
  have hD := p1cm_D2_ne h1 h2
  have ha := p1cm_c2_add_ne h1 h2
  rw [p1cm_lam11_mul h1 h2, p1cmW4]
  field_simp

lemma p1cm_norm_lam11 : 1 / 7 ≤ ‖p1cmLam11 c₁ c₂‖ := by
  have hD := p1cm_norm_D h1 (p1cm_norm_Ic h2)
  have hs := p1cm_c2_sub_ne h1 h2
  rw [p1cmLam11, norm_div, le_div_iff₀ (norm_pos_iff.2 hs)]
  have := norm_sub_le c₂ 1
  rw [norm_one] at this
  nlinarith

lemma p1cm_norm_lam11_kap : 1 / 7 ≤ ‖p1cmLam11 c₁ c₂ * p1cmKap11 c₁ c₂‖ := by
  have hD := p1cm_norm_D h1 (p1cm_norm_le_one h2)
  have ha := p1cm_c2_add_ne h1 h2
  rw [p1cm_lam11_mul h1 h2, norm_div, norm_neg, le_div_iff₀ (norm_pos_iff.2 ha)]
  have := p1cm_norm_one_add_I_mul_le c₂
  nlinarith

lemma p1cm_W2_ne_W4 (h10 : c₁ ≠ 0) (h20 : c₂ ≠ 0) : p1cmW2 c₁ c₂ ≠ p1cmW4 c₁ c₂ := by
  have hD1 := p1cm_D1_ne h1 h2
  have hD2 := p1cm_D2_ne h1 h2
  have hDI := p1cmD_ne h1 (by rw [Complex.norm_I] : ‖Complex.I‖ ≤ 1)
  have e : p1cmW2 c₁ c₂ - p1cmW4 c₁ c₂ = c₁ * p1cmD c₁ Complex.I * (c₂ * (1 + Complex.I)) /
      (p1cmD c₁ (Complex.I * c₂) * p1cmD c₁ c₂) := by
    unfold p1cmW2 p1cmW4
    rw [div_sub_div _ _ hD1 hD2]
    congr 1
    unfold p1cmD
    ring_nf
    rw [Complex.I_sq]
    ring
  intro h
  rw [← sub_eq_zero, e] at h
  exact div_ne_zero (mul_ne_zero (mul_ne_zero h10 hDI) (mul_ne_zero h20 p1tco_one_add_I_ne))
    (mul_ne_zero hD1 hD2) h

/-- **`κ₁₁ ∈ Λ_{λ₁₁}`** for `0 < |c₁|, |c₂| < 1/4`. -/
theorem p1cm_lam11 (h10 : c₁ ≠ 0) (h20 : c₂ ≠ 0) :
    P1TripLam (p1cmLam11 c₁ c₂) (p1cmKap11 c₁ c₂) := by
  have hl := p1cm_norm_lam11 h1 h2
  have hlk := p1cm_norm_lam11_kap h1 h2
  have hl0 : p1cmLam11 c₁ c₂ ≠ 0 := by
    intro h; rw [h, norm_zero] at hl; linarith
  refine ⟨?_, ?_, lt_of_lt_of_le p1cm_exp_lt hl, lt_of_lt_of_le p1cm_exp_lt hlk⟩
  · intro h; rw [h, mul_zero, norm_zero] at hlk; linarith
  · intro h
    apply p1cm_W2_ne_W4 h1 h2 h10 h20
    rw [← p1cm_div_lam11 h1 h2, ← p1cm_div_lam11_kap h1 h2, h, mul_one]

lemma p1cm_norm_W_lt {w d : ℂ} (hw : ‖w‖ ≤ 5 / 4) (hd : 7 / 16 < ‖d‖) :
    ‖c₁ * w / d‖ < 1 := by
  have hd0 : 0 < ‖d‖ := by linarith
  rw [norm_div, norm_mul, div_lt_one hd0]
  nlinarith [norm_nonneg c₁, norm_nonneg w]

lemma p1cm_W2_ne_I : p1cmW2 c₁ c₂ ≠ Complex.I := by
  apply p1tco_ne_I
  apply p1cm_norm_W_lt h1 h2 _ (p1cm_norm_D h1 (p1cm_norm_Ic h2))
  have := norm_sub_le c₂ 1
  rw [norm_one] at this
  linarith

lemma p1cm_W4_ne_I : p1cmW4 c₁ c₂ ≠ Complex.I := by
  apply p1tco_ne_I
  rw [p1cmW4, neg_mul, neg_div, norm_neg]
  apply p1cm_norm_W_lt h1 h2 _ (p1cm_norm_D h1 (p1cm_norm_le_one h2))
  have := p1cm_norm_one_add_I_mul_le c₂
  linarith

end Par

/-! ## 2. The Möbius map `Ψ` -/

section Psi

variable {c₁ : ℂ}

lemma p1cm_hr11 (h10 : c₁ ≠ 0) : -Complex.I * c₁ ^ 2 ≠ 0 :=
  mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (pow_ne_zero 2 h10)

lemma p1cm_hd11 (h10 : c₁ ≠ 0) (h1 : ‖c₁‖ < 1 / 4) :
    c₁ * (1 - c₁ + Complex.I * c₁) - -c₁ * (-Complex.I * c₁ ^ 2) ≠ 0 := by
  have e : c₁ * (1 - c₁ + Complex.I * c₁) - -c₁ * (-Complex.I * c₁ ^ 2) =
      c₁ * p1cmD c₁ Complex.I := by unfold p1cmD; ring
  rw [e]
  exact mul_ne_zero h10 (p1cmD_ne h1 (by rw [Complex.norm_I]))

/-- **The Möbius map** `Ψ(z) = (c₁ z - c₁)/(-i c₁² z + 1 - c₁ + i c₁)`. -/
def p1cmPsi11 (h10 : c₁ ≠ 0) (h1 : ‖c₁‖ < 1 / 4) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ :=
  nodeSaMfd_mobD (p1cm_hr11 h10) (p1cm_hd11 h10 h1)

theorem p1cmPsi11_holo (h10 : c₁ ≠ 0) (h1 : ‖c₁‖ < 1 / 4) (y : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1cmPsi11 h10 h1) y).comp (jStdMap y) =
      (jStdMap (p1cmPsi11 h10 h1 y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1cmPsi11 h10 h1) y) :=
  (nodeSaMfd_mob_smooth (p1cm_hr11 h10) (p1cm_hd11 h10 h1) y).2

/-- `Ψ(χ⁻¹ z) = χ⁻¹((c₁ z - c₁)/d)` where `d = -i c₁² z + 1 - c₁ + i c₁ ≠ 0`. -/
lemma p1cmPsi11_chi (h10 : c₁ ≠ 0) (h1 : ‖c₁‖ < 1 / 4) {z w : ℂ}
    (hz : -Complex.I * c₁ ^ 2 * z + (1 - c₁ + Complex.I * c₁) ≠ 0)
    (hw : (c₁ * z + -c₁) / (-Complex.I * c₁ ^ 2 * z + (1 - c₁ + Complex.I * c₁)) = w) :
    p1cmPsi11 h10 h1 (nodeU_chart.symm z) = nodeU_chart.symm w := by
  change nodeSaMfd_mob c₁ (-c₁) (-Complex.I * c₁ ^ 2) (1 - c₁ + Complex.I * c₁)
    (nodeU_chart.symm z) = _
  have hr := p1cm_hr11 h10
  rw [nodeSaMfd_mob_of (nodeSa_chi_symm_ne z) ?_, nodeSa_chi_chi_symm]
  · rw [← hw]; rfl
  · rw [nodeSa_chi_chi_symm]
    intro e
    apply hz
    rw [e]
    field_simp
    ring

end Psi

/-! ## 3. Isomorphisms of marked spheres with relabelling -/

/-- **A `j`-preserving diffeomorphism `ψ` with `ψ ∘ u ∘ π = v`** is an isomorphism of the marked
sphere `(S², u)` relabelled by `π` with `(S², v)`. -/
def p1cmSphIso {n : ℕ} (π : Equiv.Perm (Fin n)) {u v : Fin n → S2} {hu : Injective u}
    {hv : Injective v} (ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞)
    (hψ : ∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ x).comp (jStdMap x) =
      (jStdMap (ψ x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ x))
    (h : ∀ i, ψ (u (π i)) = v i) : ((p1nmSph u hu).relabelMarked π).Iso (p1nmSph v hv) where
  φ := ψ
  holo := hψ
  marked := h
  nodes := Set.image_empty _

/-! ## 4. The domain of type `11` is a glued domain at `D₁₂₃` -/

section Iso11

variable {a₁ a₂ : ℂ} (h01 : a₁ ≠ 0) (h1 : ‖a₁‖ < 1 / 2) (h02 : a₂ ≠ 0) (h2 : ‖a₂‖ < 1 / 2)

/-- `λ₁₁` and `κ₁₁` at the gluing parameters `(a₁, a₂)`. -/
abbrev p1cmLam11A (a₁ a₂ : ℂ) : ℂ := p1cmLam11 (nodeSa_c a₁) (nodeSa_c a₂)

abbrev p1cmKap11A (a₁ a₂ : ℂ) : ℂ := p1cmKap11 (nodeSa_c a₁) (nodeSa_c a₂)

include h01 h1 h02 h2 in
theorem p1cm_lam11A : P1TripLam (p1cmLam11A a₁ a₂) (p1cmKap11A a₁ a₂) :=
  p1cm_lam11 (p1cm_c_lt h01 h1) (p1cm_c_lt h02 h2) (nodeSa_c_ne_zero _) (nodeSa_c_ne_zero _)

/-- The corner points read in the trip order, `w ∘ (2 3)`, moved by `Ψ`. -/
def p1cmMid (a₁ a₂ : ℂ) (h01 : a₁ ≠ 0) (h1 : ‖a₁‖ < 1 / 2) : Fin 5 → S2 :=
  fun i => p1cmPsi11 (nodeSa_c_ne_zero a₁) (p1cm_c_lt h01 h1)
    (p1cdW (nodeSa_c a₁) (nodeSa_c a₂) (p1cmPerm i))

include h02 h2 in
lemma p1cmMid_injective : Injective (p1cmMid a₁ a₂ h01 h1) :=
  (p1cmPsi11 _ _).injective.comp
    ((p1cdW_injective (p1cdPar_c h01 h1) (p1cdPar_c h02 h2)).comp p1cmPerm.injective)

include h02 h2 in
/-- **The points after `Ψ`**: `χ⁻¹(1, i, W₂, 0, W₄)`. -/
lemma p1cmMid_eq :
    p1cmMid a₁ a₂ h01 h1 = ![nodeU_chart.symm 1, nodeU_chart.symm Complex.I,
      nodeU_chart.symm (p1cmW2 (nodeSa_c a₁) (nodeSa_c a₂)), nodeU_chart.symm 0,
      nodeU_chart.symm (p1cmW4 (nodeSa_c a₁) (nodeSa_c a₂))] := by
  have hc1 := p1cm_c_lt h01 h1
  have hc2 := p1cm_c_lt h02 h2
  have h10 := nodeSa_c_ne_zero a₁
  set c₁ := nodeSa_c a₁ with hc₁
  set c₂ := nodeSa_c a₂ with hc₂
  have hs : (1 : ℂ) - c₁ ≠ 0 := sub_ne_zero.2 (Ne.symm (p1tco_ne_one (by linarith)))
  have ha : 1 + Complex.I * c₁ ≠ 0 := p1cm_one_add_I_mul_ne (by linarith)
  have hD1 := p1cm_D1_ne hc1 hc2
  have hD2 := p1cm_D2_ne hc1 hc2
  have hDI := p1cmD_ne hc1 (by rw [Complex.norm_I] : ‖Complex.I‖ ≤ 1)
  have e0 : -Complex.I * c₁ ^ 2 * (1 / c₁) + (1 - c₁ + Complex.I * c₁) = 1 - c₁ := by
    field_simp; ring
  have e1 : -Complex.I * c₁ ^ 2 * (Complex.I / c₁) + (1 - c₁ + Complex.I * c₁) =
      1 + Complex.I * c₁ := by
    field_simp; ring_nf; rw [Complex.I_sq]; ring
  have e2 : -Complex.I * c₁ ^ 2 * c₂ + (1 - c₁ + Complex.I * c₁) =
      p1cmD c₁ (Complex.I * c₂) := by unfold p1cmD; ring
  have e3 : -Complex.I * c₁ ^ 2 * 1 + (1 - c₁ + Complex.I * c₁) = p1cmD c₁ Complex.I := by
    unfold p1cmD; ring
  have e4 : -Complex.I * c₁ ^ 2 * (-Complex.I * c₂) + (1 - c₁ + Complex.I * c₁) =
      p1cmD c₁ c₂ := by unfold p1cmD; ring_nf; rw [Complex.I_sq]; ring
  funext i
  fin_cases i
  · change p1cmPsi11 h10 hc1 (nodeU_chart.symm (1 / c₁)) = nodeU_chart.symm 1
    refine p1cmPsi11_chi h10 hc1 (by rw [e0]; exact hs) ?_
    rw [e0, div_eq_one_iff_eq hs, mul_one_div_cancel h10, ← sub_eq_add_neg]
  · change p1cmPsi11 h10 hc1 (nodeU_chart.symm (Complex.I / c₁)) = nodeU_chart.symm Complex.I
    refine p1cmPsi11_chi h10 hc1 (by rw [e1]; exact ha) ?_
    rw [e1, div_eq_iff ha]
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  · change p1cmPsi11 h10 hc1 (nodeU_chart.symm c₂) = nodeU_chart.symm (p1cmW2 c₁ c₂)
    refine p1cmPsi11_chi h10 hc1 (by rw [e2]; exact hD1) ?_
    rw [e2, p1cmW2]
    ring
  · change p1cmPsi11 h10 hc1 (nodeU_chart.symm 1) = nodeU_chart.symm 0
    refine p1cmPsi11_chi h10 hc1 (by rw [e3]; exact hDI) ?_
    rw [e3]
    simp
  · change p1cmPsi11 h10 hc1 (nodeU_chart.symm (-Complex.I * c₂)) =
      nodeU_chart.symm (p1cmW4 c₁ c₂)
    refine p1cmPsi11_chi h10 hc1 (by rw [e4]; exact hD2) ?_
    rw [e4, p1cmW4]
    ring

lemma p1cm_one_ne_I : (1 : ℂ) ≠ Complex.I := fun h => by simpa using congrArg Complex.im h

lemma p1cm_zero_ne_I : (0 : ℂ) ≠ Complex.I := fun h => Complex.I_ne_zero h.symm

include h02 h2 in
/-- **`M_{c₁}` sends the points after `Ψ` to the marked points of `p1TripDomSa a₁ λ₁₁ κ₁₁`.** -/
lemma p1cm_mob_mid (i : Fin 5) :
    @Eq S2 (nodeSaMfd_mobC (p1cdPar_c h01 h1).ne1 (p1cdPar_c h01 h1).neI
      (p1cmMid a₁ a₂ h01 h1 i))
      ((p1TripDomSa a₁ (p1cmLam11A a₁ a₂) (p1cmKap11A a₁ a₂) h01 h1
        (p1cm_lam11A h01 h1 h02 h2)).marked i) := by
  have hc1 := p1cm_c_lt h01 h1
  have hc2 := p1cm_c_lt h02 h2
  have hc := p1cdPar_c h01 h1
  have hL := p1cm_lam11A h01 h1 h02 h2
  rw [p1cmMid_eq h01 h1 h02 h2, nodeSaMfd_mobC_apply]
  fin_cases i
  · change nodeSa_mob (nodeSa_c a₁) (nodeU_chart.symm 1) = _
    refine Eq.trans ?_ (p1TripDomSa_marked_zero h01 h1 hL).symm
    rw [p1td_mob_chi p1cm_one_ne_I, nodeSa_M_one hc.ne1, nodeSa_chi_symm_one]
  · change nodeSa_mob (nodeSa_c a₁) (nodeU_chart.symm Complex.I) = _
    refine Eq.trans ?_ (p1TripDomSa_marked_one h01 h1 hL).symm
    rw [nodeSa_chi_symm_I, nodeSa_mob_pt1]
  · change nodeSa_mob (nodeSa_c a₁) (nodeU_chart.symm (p1cmW2 (nodeSa_c a₁) (nodeSa_c a₂))) = _
    refine Eq.trans ?_ (p1TripDomSa_marked_two h01 h1 hL).symm
    rw [p1td_mob_chi (p1cm_W2_ne_I hc1 hc2), p1cm_div_lam11 hc1 hc2]
  · change nodeSa_mob (nodeSa_c a₁) (nodeU_chart.symm 0) = _
    refine Eq.trans ?_ (p1TripDomSa_marked_three h01 h1 hL).symm
    rw [p1td_mob_chi p1cm_zero_ne_I]
  · change nodeSa_mob (nodeSa_c a₁) (nodeU_chart.symm (p1cmW4 (nodeSa_c a₁) (nodeSa_c a₂))) = _
    refine Eq.trans ?_ (p1TripDomSa_marked_four h01 h1 hL).symm
    rw [p1td_mob_chi (p1cm_W4_ne_I hc1 hc2), p1cm_div_lam11_kap hc1 hc2]

/-- **The domain of type `11` is the glued domain at `D₁₂₃` with `a = a₁`**:
`M_{c₁} ∘ Ψ` is an isomorphism `p1CDom11 a₁ a₂` (relabelled by `(2 3)`)
`≅ p1TripDomSa a₁ λ₁₁ κ₁₁`. -/
def p1cmIso11 :
    ((p1CDom11 a₁ a₂ h01 h1 h02 h2).relabelMarked p1cmPerm).Iso
      (p1TripDomSa a₁ (p1cmLam11A a₁ a₂) (p1cmKap11A a₁ a₂) h01 h1
        (p1cm_lam11A h01 h1 h02 h2)) :=
  (p1cmSphIso p1cmPerm (hv := p1cmMid_injective h01 h1 h02 h2)
      (p1cmPsi11 (nodeSa_c_ne_zero a₁) (p1cm_c_lt h01 h1)) (p1cmPsi11_holo _ _)
      (fun _ => rfl)).trans
    (p1tdSphIso (nodeSaMfd_mobC (p1cdPar_c h01 h1).ne1 (p1cdPar_c h01 h1).neI)
      (nodeSaMfd_mobC_holo _ _) (p1cm_mob_mid h01 h1 h02 h2))

lemma p1cmIso11_φ (x : S2) :
    (p1cmIso11 h01 h1 h02 h2).φ x =
      nodeSa_mob (nodeSa_c a₁) (p1cmPsi11 (nodeSa_c_ne_zero a₁) (p1cm_c_lt h01 h1) x) :=
  nodeSaMfd_mobC_apply (p1cdPar_c h01 h1).ne1 (p1cdPar_c h01 h1).neI _

/-- **The forgetful domains**: `p1CDom11F τ₁ a₁ a₂ ≅ p1TripDomSaF a₁ λ₁₁ κ₁₁`. -/
def p1cmIso11F :
    (p1CDom11F (p1cdTau 1) a₁ a₂ h01 h1 h02 h2).Iso
      (p1TripDomSaF a₁ (p1cmLam11A a₁ a₂) (p1cmKap11A a₁ a₂) h01 h1
        (p1cm_lam11A h01 h1 h02 h2)) :=
  p1cmForgetIso (p1cmIso11 h01 h1 h02 h2) _ _ p1cmPerm_lab

end Iso11

/-! ## 5. The limit `(a₁, a₂) → 0` -/

lemma p1cm_kap11_continuousAt :
    ContinuousAt (fun q : ℂ × ℂ => p1cmKap11 q.1 q.2) (0, 0) := by
  unfold p1cmKap11 p1cmKap p1cmD
  fun_prop (disch := simp)

lemma p1cm_lam11_continuousAt :
    ContinuousAt (fun q : ℂ × ℂ => p1cmLam11 q.1 q.2) (0, 0) := by
  unfold p1cmLam11 p1cmD
  fun_prop (disch := simp)

lemma p1cm_tendsto_cc :
    Tendsto (fun q : ℂ × ℂ => (nodeSa_c q.1, nodeSa_c q.2)) ((𝓝[≠] 0) ×ˢ (𝓝[≠] 0))
      (𝓝 ((0 : ℂ), (0 : ℂ))) := by
  rw [nhds_prod_eq]
  exact p1cm_tendsto_c.prodMap p1cm_tendsto_c

/-- **`κ₁₁ → 1` as `(a₁, a₂) → 0`**: the corner charts of type `11` approach the boundary point
`κ = 1` of the glued charts at `D₁₂₃`. -/
theorem p1cmKap11_tendsto :
    Tendsto (fun q : ℂ × ℂ => p1cmKap11A q.1 q.2) ((𝓝[≠] 0) ×ˢ (𝓝[≠] 0)) (𝓝 1) := by
  have h := p1cm_kap11_continuousAt.tendsto.comp p1cm_tendsto_cc
  rwa [show p1cmKap11 0 0 = 1 by rw [p1cmKap11_zero, p1cmKap_zero]] at h

/-- **`λ₁₁ → -1` as `(a₁, a₂) → 0`.** -/
theorem p1cmLam11_tendsto :
    Tendsto (fun q : ℂ × ℂ => p1cmLam11A q.1 q.2) ((𝓝[≠] 0) ×ˢ (𝓝[≠] 0)) (𝓝 (-1)) := by
  have h := p1cm_lam11_continuousAt.tendsto.comp p1cm_tendsto_cc
  rwa [show p1cmLam11 0 0 = -1 by rw [p1cmLam11_zero, p1cmLam]; norm_num] at h

/-! ## 6. Witness -/

/-- **Witness `a₁ = 1/4`, `a₂ = 1/8`.** -/
def p1cmIso11_witness :
    ((p1CDom11 (1 / 4) (1 / 8) p1cm_quarter.1 p1cm_quarter.2 p1cm_eighth.1
        p1cm_eighth.2).relabelMarked p1cmPerm).Iso
      (p1TripDomSa (1 / 4) (p1cmLam11A (1 / 4) (1 / 8)) (p1cmKap11A (1 / 4) (1 / 8))
        p1cm_quarter.1 p1cm_quarter.2
        (p1cm_lam11A p1cm_quarter.1 p1cm_quarter.2 p1cm_eighth.1 p1cm_eighth.2)) :=
  p1cmIso11 _ _ _ _

def p1cmIso11F_witness :
    (p1CDom11F (p1cdTau 1) (1 / 4) (1 / 8) p1cm_quarter.1 p1cm_quarter.2 p1cm_eighth.1
        p1cm_eighth.2).Iso
      (p1TripDomSaF (1 / 4) (p1cmLam11A (1 / 4) (1 / 8)) (p1cmKap11A (1 / 4) (1 / 8))
        p1cm_quarter.1 p1cm_quarter.2
        (p1cm_lam11A p1cm_quarter.1 p1cm_quarter.2 p1cm_eighth.1 p1cm_eighth.2)) :=
  p1cmIso11F _ _ _ _


end GWMemoir
