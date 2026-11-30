import GWMemoir.SaQFredSNeck

/-!
# The neck operator with `J` varying along the glued map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.4 (4.17) (pp. 113–115)
and §4.5 (4.18), (4.19) (p. 116), at the constant map `u ≡ q` into a manifold `Q` with a smooth
almost complex structure `J`, read in the chart at `q`.

## Reading

At the constant map `v_a = 0`, and the first equation (4.19) on the neck reads
`⊕̂_a ξ = Γ(h_a, 0)⁻¹ · ½ (∂_s h_a + J(h_a) ∂_t h_a)` with `J` varying along the glued map
`h_a = ⊕_a η`.  The formalized section uses `J(q)` on the neck (`saQW_section_neck`).  Writing
`J(w) = J(q) + (J(w) - J(q))`, the two are related by the pointwise identities

* `(∂_s + J^q(G) ∂_t) G = (∂_s + J(q) ∂_t) G + (J^q(G) - J(q)) ∂_t G` (`saQJV_op_eq`);
* `Γ⁻¹ ½ (∂_s G + J^q(G) ∂_t G) = ½ (∂_s G + J(q) ∂_t G) + P(G)`, with
  `P(G) = ¼ Γ⁻¹ (J^q(G) - J(q)) (∂_t G + J(q) ∂_s G)` (`saQJV_inv_split`, `saQJV_corr`),

for `Γ = ½ (1 - J^q(G) J(q))` invertible.  Also `Γ - 1 = -½ (J^q(G) - J(q)) J(q)`
(`saQJV_gamma_sub_one`).  Since `J^q` is smooth, `P` is quadratic: `‖P(G)‖ ≤ C ‖G‖ ‖DG‖`
for `‖G‖ < r` (`saQJV_corr_bound`).

## Main results

* **`saQJV_dbar_chart`**: for `w = exp_q ∘ G` and any `J`,
  `Γ_{w→q} ∂̄_J(w)(∂_s) = ½ (∂_s G + J^q(G) ∂_t G)`, the form of `saQW_dbar_eq` without the
  hypothesis that `J` is constant near `q`.
* **`saQJV_dbar_memoir`**: `Γ(w, q)⁻¹ Γ_{w→q} ∂̄_J(w)(∂_s) = ½ (∂_s + J(q) ∂_t) G + P(G)`.
* **`saQJV_corr_bound`**: `‖P(G)(y)‖ ≤ C ‖G(y)‖ (‖∂_s G(y)‖ + ‖∂_t G(y)‖)` for `‖G(y)‖ < r`.

The readings on the neck of `Z_a` and through `Ψ_a` are in `GWMemoir.SaQFredJVNeck`.
-/

set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter

noncomputable section

namespace GWMemoir

/-! ## 1. The algebra -/

section Alg

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The neck operator with `J` varying along `G`: `∂_s G + J(G) ∂_t G`. -/
def saQJV_op (Jq : E → E →L[ℝ] E) (G : ℝ × ℝ → E) (y : ℝ × ℝ) : E :=
  fderiv ℝ G y (1, 0) + Jq (G y) (fderiv ℝ G y (0, 1))

/-- **The varying operator is the frozen one plus a perturbation**:
`∂_s G + J(G) ∂_t G = (∂_s G + J₀ ∂_t G) + (J(G) - J₀) ∂_t G`. -/
lemma saQJV_op_eq (Jq : E → E →L[ℝ] E) (J0 : E →L[ℝ] E) (G : ℝ × ℝ → E) (y : ℝ × ℝ) :
    saQJV_op Jq G y =
      saQSN_cr J0 (fderiv ℝ G y) + (Jq (G y) - J0) (fderiv ℝ G y (0, 1)) := by
  simp only [saQJV_op, saQSN_cr, sub_apply]
  abel

/-- `Γ = ½ (1 - J_w J₀)` differs from `1` by `-½ (J_w - J₀) J₀`. -/
lemma saQJV_gamma_sub_one (J0 Jw : E →L[ℝ] E)
    (hJ0 : J0.comp J0 = -ContinuousLinearMap.id ℝ E) :
    complexPart J0 Jw (ContinuousLinearMap.id ℝ E) - 1 = -(1 / 2 : ℝ) • ((Jw - J0).comp J0) := by
  ext x
  have hx : J0 (J0 x) = -x := by simpa using DFunLike.congr_fun hJ0 x
  simp only [complexPart, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, one_apply_eq_self, hx]
  module

/-- The identity behind `saQJV_inv_split`:
`½ (a + J_w b) = Γ ½ (a + J₀ b) + ¼ (J_w - J₀)(b + J₀ a)`. -/
lemma saQJV_split (J0 Jw : E →L[ℝ] E) (hJ0 : J0.comp J0 = -ContinuousLinearMap.id ℝ E)
    (a b : E) :
    (1 / 2 : ℝ) • (a + Jw b) =
      complexPart J0 Jw (ContinuousLinearMap.id ℝ E) ((1 / 2 : ℝ) • (a + J0 b)) +
        (1 / 4 : ℝ) • (Jw - J0) (b + J0 a) := by
  have ha : J0 (J0 a) = -a := by simpa using DFunLike.congr_fun hJ0 a
  have hb : J0 (J0 b) = -b := by simpa using DFunLike.congr_fun hJ0 b
  simp only [complexPart, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_add, map_smul, ha, hb,
    map_neg]
  module

/-- The perturbation `P = ¼ Γ⁻¹ (J(G) - J₀)(∂_t G + J₀ ∂_s G)`, `Γ = ½ (1 - J(G) J₀)`. -/
def saQJV_corr (J0 : E →L[ℝ] E) (Jq : E → E →L[ℝ] E) (G : ℝ × ℝ → E) (y : ℝ × ℝ) : E :=
  (1 / 4 : ℝ) • Ring.inverse (complexPart J0 (Jq (G y)) (ContinuousLinearMap.id ℝ E))
    ((Jq (G y) - J0) (fderiv ℝ G y (0, 1) + J0 (fderiv ℝ G y (1, 0))))

/-- **The `Γ⁻¹` form of the varying operator**: if `J₀² = -1` and `Γ = ½ (1 - J_w J₀)` is
invertible, then `Γ⁻¹ ½ (a + J_w b) = ½ (a + J₀ b) + ¼ Γ⁻¹ (J_w - J₀)(b + J₀ a)`. -/
theorem saQJV_inv_split (J0 Jw : E →L[ℝ] E) (hJ0 : J0.comp J0 = -ContinuousLinearMap.id ℝ E)
    (hu : IsUnit (complexPart J0 Jw (ContinuousLinearMap.id ℝ E))) (a b : E) :
    Ring.inverse (complexPart J0 Jw (ContinuousLinearMap.id ℝ E)) ((1 / 2 : ℝ) • (a + Jw b)) =
      (1 / 2 : ℝ) • (a + J0 b) + (1 / 4 : ℝ) •
        Ring.inverse (complexPart J0 Jw (ContinuousLinearMap.id ℝ E)) ((Jw - J0) (b + J0 a)) := by
  set Γ := complexPart J0 Jw (ContinuousLinearMap.id ℝ E)
  have hc : ∀ z, Ring.inverse Γ (Γ z) = z := fun z => by
    change (Ring.inverse Γ * Γ) z = z
    rw [Ring.inverse_mul_cancel Γ hu]
    rfl
  rw [saQJV_split J0 Jw hJ0 a b, map_add, hc, map_smul]

/-- If `‖Γ x - x‖ ≤ ½ ‖x‖` for all `x` and `Γ` is invertible, then `‖Γ⁻¹ z‖ ≤ 2 ‖z‖`. -/
lemma saQJV_inv_le (Γ : E →L[ℝ] E) (hu : IsUnit Γ) (h : ∀ x, ‖Γ x - x‖ ≤ (1 / 2) * ‖x‖)
    (z : E) : ‖Ring.inverse Γ z‖ ≤ 2 * ‖z‖ := by
  set x := Ring.inverse Γ z
  have hz : Γ x = z := by
    change (Γ * Ring.inverse Γ) z = z
    rw [Ring.mul_inverse_cancel Γ hu]
    rfl
  have h1 : ‖x‖ ≤ ‖Γ x‖ + ‖Γ x - x‖ := by
    have := norm_sub_le (Γ x) (Γ x - x)
    rwa [sub_sub_cancel] at this
  have h2 := h x
  rw [hz] at h1 h2
  linarith

/-- **The perturbation is quadratic, pointwise**: if `‖J_w - J₀‖ ≤ K ‖v‖`,
`‖J_w - J₀‖ ‖J₀‖ ≤ 1` and `Γ` is invertible, then
`‖¼ Γ⁻¹ (J_w - J₀)(b + J₀ a)‖ ≤ ½ K (1 + ‖J₀‖) ‖v‖ (‖a‖ + ‖b‖)`. -/
lemma saQJV_corr_le (J0 Jw : E →L[ℝ] E) (hJ0 : J0.comp J0 = -ContinuousLinearMap.id ℝ E)
    (hu : IsUnit (complexPart J0 Jw (ContinuousLinearMap.id ℝ E))) {K : ℝ} {v : E}
    (hK : ‖Jw - J0‖ ≤ K * ‖v‖) (hs : ‖Jw - J0‖ * ‖J0‖ ≤ 1) (a b : E) :
    ‖(1 / 4 : ℝ) • Ring.inverse (complexPart J0 Jw (ContinuousLinearMap.id ℝ E))
        ((Jw - J0) (b + J0 a))‖ ≤ (1 / 2) * K * (1 + ‖J0‖) * ‖v‖ * (‖a‖ + ‖b‖) := by
  set Γ := complexPart J0 Jw (ContinuousLinearMap.id ℝ E)
  have hΓ : ∀ x, ‖Γ x - x‖ ≤ (1 / 2) * ‖x‖ := fun x => by
    have e : Γ x - x = (Γ - 1) x := by
      rw [sub_apply, one_apply_eq_self]
    rw [e, saQJV_gamma_sub_one J0 Jw hJ0, smul_apply, norm_smul,
      ContinuousLinearMap.comp_apply]
    have h1 := (Jw - J0).le_opNorm (J0 x)
    have h2 := J0.le_opNorm x
    have h3 : ‖(Jw - J0) (J0 x)‖ ≤ ‖x‖ := by
      calc _ ≤ ‖Jw - J0‖ * (‖J0‖ * ‖x‖) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
        _ = (‖Jw - J0‖ * ‖J0‖) * ‖x‖ := by ring
        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
        _ = ‖x‖ := one_mul _
    rw [norm_neg, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left h3 (by norm_num)
  have hK0 : 0 ≤ K * ‖v‖ := (norm_nonneg _).trans hK
  have hab : ‖b + J0 a‖ ≤ (1 + ‖J0‖) * (‖a‖ + ‖b‖) := by
    have := norm_add_le b (J0 a)
    have := J0.le_opNorm a
    nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg J0]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  have h4 := saQJV_inv_le Γ hu hΓ ((Jw - J0) (b + J0 a))
  have h5 := (Jw - J0).le_opNorm (b + J0 a)
  have h6 : ‖(Jw - J0) (b + J0 a)‖ ≤ K * ‖v‖ * ((1 + ‖J0‖) * (‖a‖ + ‖b‖)) :=
    h5.trans (mul_le_mul hK hab (norm_nonneg _) hK0)
  nlinarith

end Alg

/-! ## 2. The chart at `q` -/

section Chart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-- **`∂̄_J(w)(∂_s)` in the chart at `q`, with `J` varying**: for `w = exp_q ∘ G`, at a point
where `G` is differentiable and `‖G‖ < r_q`,
`Γ_{w→q} ∂̄_J(w)(∂_s) = ½ (∂_s G + J^q(G) ∂_t G)`. -/
theorem saQJV_dbar_chart (J : AlmostComplexStructure E Q) {q : Q} {G : ℝ × ℝ → E}
    {y : ℝ × ℝ} (hd : DifferentiableAt ℝ G y) (hs : ‖G y‖ < nodeQ_r E q) :
    tangentCoordChange 𝓘(ℝ, E) (nodeQ_exp q (G y)) q (nodeQ_exp q (G y))
        (saQW_dbarS J (fun z => nodeQ_exp q (G z)) y) =
      (1 / 2 : ℝ) • saQJV_op (saQJq J q) G y := by
  set w := nodeQ_exp q (G y)
  have hexp : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (nodeQ_exp q) (G y) :=
    (nodeQ_contMDiffAt_exp hs).mdifferentiableAt (by simp)
  have hG : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) G y := hd.mdifferentiableAt
  have hM : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (fun z => nodeQ_exp q (G z)) y =
      (tangentCoordChange 𝓘(ℝ, E) q w w).comp (fderiv ℝ G y) := by
    have hc : (fun z => nodeQ_exp q (G z)) = nodeQ_exp q ∘ G := rfl
    rw [hc, mfderiv_comp y hexp hG, saQ_mfderiv_exp hs, mfderiv_eq_fderiv]
    rfl
  have hp : w ∈ (extChartAt 𝓘(ℝ, E) q).source := nodeQ_exp_mem_source hs
  have hpp : w ∈ (extChartAt 𝓘(ℝ, E) w).source := mem_extChartAt_source _
  have h2 : ∀ x : E, tangentCoordChange 𝓘(ℝ, E) w q w (tangentCoordChange 𝓘(ℝ, E) q w w x) = x :=
    fun x => by rw [tangentCoordChange_comp ⟨⟨hp, hpp⟩, hp⟩, tangentCoordChange_self hp]
  have h3 : ∀ x : E, tangentCoordChange 𝓘(ℝ, E) w q w (J.J w (tangentCoordChange 𝓘(ℝ, E) q w w x))
      = saQJq J q (G y) x := fun x => rfl
  rw [saQW_dbarS, hM]
  simp only [ContinuousLinearMap.comp_apply, map_smul, map_add]
  erw [h2, h3]
  rfl

/-- `J(q)` read in the chart at `q` squares to `-1`. -/
lemma saQJV_J0_sq (J : AlmostComplexStructure E Q) (q : Q) :
    (qJMat J q q).comp (qJMat J q q) = -ContinuousLinearMap.id ℝ E :=
  saQSN_qJMat_sq J q

/-- `Γ(w, q) = ½ (1 - J^q(v) J(q))` is invertible for `‖v‖ < ρ`. -/
lemma saQJV_isUnit (J : AlmostComplexStructure E Q) (q : Q) {v : E} (hv : ‖v‖ < saQExtRad J q) :
    IsUnit (complexPart (qJMat J q q) (saQJq J q v) (ContinuousLinearMap.id ℝ E)) := by
  have h := (saQExt J q).isUnit v 0
  rwa [saQ_gammaFlat_eq hv] at h

/-- **The memoir's neck expression with `J` varying, as the frozen one plus `P`**: for
`w = exp_q ∘ G`, at a point where `G` is differentiable and `‖G‖ < ρ`,
`Γ(w, q)⁻¹ Γ_{w→q} ∂̄_J(w)(∂_s) = ½ (∂_s G + J(q) ∂_t G) + P(G)`, read in the chart at `q`. -/
theorem saQJV_dbar_memoir (J : AlmostComplexStructure E Q) {q : Q} {G : ℝ × ℝ → E}
    {y : ℝ × ℝ} (hd : DifferentiableAt ℝ G y) (hs : ‖G y‖ < saQExtRad J q) :
    Ring.inverse (complexPart (qJMat J q q) (qJMat J q (nodeQ_exp q (G y)))
        (ContinuousLinearMap.id ℝ E))
      (tangentCoordChange 𝓘(ℝ, E) (nodeQ_exp q (G y)) q (nodeQ_exp q (G y))
        (saQW_dbarS J (fun z => nodeQ_exp q (G z)) y)) =
      (1 / 2 : ℝ) • (fderiv ℝ G y (1, 0) + qJMat J q q (fderiv ℝ G y (0, 1))) +
        saQJV_corr (qJMat J q q) (saQJq J q) G y := by
  rw [saQJV_dbar_chart J hd (hs.trans (saQExtRad_lt J q))]
  exact saQJV_inv_split (qJMat J q q) (saQJq J q (G y)) (saQJV_J0_sq J q)
    (saQJV_isUnit J q hs) _ _

/-- **`P` is quadratic near `q`**: there are `r > 0` and `C ≥ 0` with
`‖P(G)(y)‖ ≤ C ‖G(y)‖ (‖∂_s G(y)‖ + ‖∂_t G(y)‖)` whenever `‖G(y)‖ < r`. -/
theorem saQJV_corr_bound (J : AlmostComplexStructure E Q) (q : Q) :
    ∃ r > 0, ∃ C ≥ 0, ∀ (G : ℝ × ℝ → E) (y : ℝ × ℝ), ‖G y‖ < r →
      ‖saQJV_corr (qJMat J q q) (saQJq J q) G y‖ ≤
        C * ‖G y‖ * (‖fderiv ℝ G y (1, 0)‖ + ‖fderiv ℝ G y (0, 1)‖) := by
  have h0 : ‖(0 : E)‖ < nodeQ_r E q := by rw [norm_zero]; exact nodeQ_r_pos q
  obtain ⟨K, t, ht, hL⟩ :=
    ((contDiffAt_saQJq (J := J) (q := q) h0).of_le (by simp)).exists_lipschitzOnWith
  obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.1 ht
  have hJ00 : saQJq J q 0 = qJMat J q q := by rw [saQJq, nodeQ_exp_zero]
  set M := ‖qJMat J q q‖
  set r := min (min ε (saQExtRad J q)) (1 / ((K : ℝ) * M + 1))
  have hKM : 0 < (K : ℝ) * M + 1 := by positivity
  refine ⟨r, lt_min (lt_min hε (saQExtRad_pos J q)) (by positivity),
    (1 / 2) * K * (1 + M), by positivity, fun G y hy => ?_⟩
  have hyε : ‖G y‖ < ε := hy.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hyρ : ‖G y‖ < saQExtRad J q := hy.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hy1 : ‖G y‖ < 1 / ((K : ℝ) * M + 1) := hy.trans_le (min_le_right _ _)
  have hK : ‖saQJq J q (G y) - qJMat J q q‖ ≤ K * ‖G y‖ := by
    have hm : G y ∈ t := hεt (by simpa using hyε)
    have hm0 : (0 : E) ∈ t := hεt (Metric.mem_ball_self hε)
    have := hL.norm_sub_le hm hm0
    rwa [hJ00, sub_zero] at this
  have hs : ‖saQJq J q (G y) - qJMat J q q‖ * M ≤ 1 := by
    have h1 : (K : ℝ) * ‖G y‖ * M ≤ 1 := by
      have h2 : ‖G y‖ * ((K : ℝ) * M + 1) < 1 := by
        rwa [lt_div_iff₀ hKM] at hy1
      nlinarith [norm_nonneg (G y), K.2, norm_nonneg (qJMat J q q)]
    calc _ ≤ (K : ℝ) * ‖G y‖ * M := mul_le_mul_of_nonneg_right hK (norm_nonneg _)
      _ ≤ 1 := h1
  have := saQJV_corr_le (qJMat J q q) (saQJq J q (G y)) (saQJV_J0_sq J q)
    (saQJV_isUnit J q hyρ) hK hs (fderiv ℝ G y (1, 0)) (fderiv ℝ G y (0, 1))
  simpa [saQJV_corr, mul_comm, mul_assoc, mul_left_comm, add_comm] using this

end Chart

end GWMemoir
