import GWMemoir.P1Jc4

/-!
# Compatibility in dimension two, and an almost complex structure `J₁ ≠ jStd`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), concerns
an almost complex structure compatible with `ω`.

* **`p1jc_tame_iff`**: on `S²`, `J` is tamed by `ω = omS2` (`P1jcTame`) exactly when it is
  compatible with `ω` (`IsCompatible`);
* `p1jcA`: the endomorphisms `A_q` of `ℝ³`, `c(q) = √(1 + |X_q|⁴)`, `X_q = q × e₂`;
* **`p1jcJ1`**: the almost complex structure `J₁(q) = A_q` on `T_qS² = q^⊥`;
  **`p1jc_J1_compatible`**: it is compatible with `ω`; **`p1jc_J1_ne`**: it is not `jStd`.
-/

set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace GWMemoir

/-! ## 1. Tamed and compatible structures on `S²` -/

/-- A linear map `J` of the plane with `J² = -1` preserves every alternating bilinear form. -/
lemma p1jc_alt_J (B : E2 →L[ℝ] E2 →L[ℝ] ℝ) (hB : ∀ v w, B v w = -B w v) (J : E2 →L[ℝ] E2)
    (hJ : ∀ v, J (J v) = -v) (v w : E2) : B (J v) (J w) = B v w := by
  set e0 : E2 := EuclideanSpace.single 0 1
  set e1 : E2 := EuclideanSpace.single 1 1
  have hv : ∀ v : E2, v = v 0 • e0 + v 1 • e1 := fun v => by
    ext i; fin_cases i <;> simp [e0, e1]
  have h0 : B e0 e0 = 0 := by linarith [hB e0 e0]
  have h1 : B e1 e1 = 0 := by linarith [hB e1 e1]
  have hd : ∀ v w : E2, B v w = (v 0 * w 1 - v 1 * w 0) * B e0 e1 := fun v w => by
    conv_lhs => rw [hv v, hv w]
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, h0, h1, hB e1 e0]
    ring
  have hc : ∀ (v : E2) (i : Fin 2), J v i = v 0 * J e0 i + v 1 * J e1 i := fun v i => by
    conv_lhs => rw [hv v]
    simp
  have a := congrArg (fun u : E2 => u 0) (hJ e0)
  have b := congrArg (fun u : E2 => u 0) (hJ e1)
  have a00 : e0 0 = 1 := by simp [e0]
  have a01 : e0 1 = 0 := by simp [e0]
  have a10 : e1 0 = 0 := by simp [e1]
  simp only [PiLp.neg_apply, a00, a10] at a b
  rw [hc] at a b
  have hq : J e1 0 ≠ 0 := fun h => by
    rw [h] at a
    nlinarith [sq_nonneg (J e0 0)]
  have ht : J e0 0 + J e1 1 = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left hq
    linear_combination b
  have hdet : J e0 0 * J e1 1 - J e0 1 * J e1 0 = 1 := by
    linear_combination J e0 0 * ht - a
  rw [hd (J v), hd v, hc v 0, hc v 1, hc w 0, hc w 1]
  linear_combination (v 0 * w 1 - v 1 * w 0) * B e0 e1 * hdet

/-- **On `S²` the tamed structures are the compatible ones.** -/
theorem p1jc_tame_iff (J : AlmostComplexStructure E2 S2) :
    P1jcTame J ↔ IsCompatible omS2 J :=
  ⟨fun h => ⟨fun q => p1jc_alt_J _ (omS2.antisymm q) _ fun v =>
    congrArg (fun L : E2 →L[ℝ] E2 => L v) (J.sq q), h⟩, fun h => h.2⟩

/-! ## 2. The field of endomorphisms of `ℝ³` -/

/-- The coordinates of `q × w`. -/
lemma p1jc_crossL_coord (q w : E3) : crossL q w 0 = q 1 * w 2 - q 2 * w 1 ∧
    crossL q w 1 = q 2 * w 0 - q 0 * w 2 ∧ crossL q w 2 = q 0 * w 1 - q 1 * w 0 := by
  simp [crossL_apply, cross_apply]

/-- `X_q = q × e₂`. -/
def p1jcX (q : E3) : E3 := crossL q (EuclideanSpace.single 2 1)

/-- `c(q) = √(1 + |X_q|⁴)`. -/
def p1jcC (q : E3) : ℝ := √(1 + (q 0 ^ 2 + q 1 ^ 2) ^ 2)

/-- **`A_q w = c(q) q × w + ⟨X_q, w⟩ (q × X_q) − w₂ X_q`** on `ℝ³`; on `T_qS² = q^⊥` it is
`c j + j S` with `S` symmetric of trace `0`. -/
def p1jcA (q : E3) : E3 →L[ℝ] E3 :=
  p1jcC q • crossL q + (innerSL ℝ (p1jcX q)).smulRight (crossL q (p1jcX q)) -
    (innerSL ℝ (EuclideanSpace.single 2 1 : E3)).smulRight (p1jcX q)

lemma p1jc_X_coord (q : E3) : p1jcX q 0 = q 1 ∧ p1jcX q 1 = -q 0 ∧ p1jcX q 2 = 0 := by
  obtain ⟨h0, h1, h2⟩ := p1jc_crossL_coord q (EuclideanSpace.single 2 1)
  unfold p1jcX
  rw [h0, h1, h2]
  simp

lemma p1jc_A_coord (q w : E3) :
    p1jcA q w 0 = p1jcC q * (q 1 * w 2 - q 2 * w 1) + (q 1 * w 0 - q 0 * w 1) * (q 0 * q 2) -
        w 2 * q 1 ∧
      p1jcA q w 1 = p1jcC q * (q 2 * w 0 - q 0 * w 2) + (q 1 * w 0 - q 0 * w 1) * (q 1 * q 2) +
        w 2 * q 0 ∧
      p1jcA q w 2 = -(p1jcC q + (q 0 ^ 2 + q 1 ^ 2)) * (q 1 * w 0 - q 0 * w 1) := by
  obtain ⟨a0, a1, a2⟩ := p1jc_X_coord q
  obtain ⟨b0, b1, b2⟩ := p1jc_crossL_coord q (p1jcX q)
  obtain ⟨c0, c1, c2⟩ := p1jc_crossL_coord q w
  have h1 : inner ℝ (p1jcX q) w = q 1 * w 0 - q 0 * w 1 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, a0, a1, a2]
    simp
    ring
  have h2 : inner ℝ (EuclideanSpace.single 2 1 : E3) w = w 2 := by
    simp [PiLp.inner_apply]
  have e : ∀ i, p1jcA q w i = p1jcC q * crossL q w i +
      inner ℝ (p1jcX q) w * crossL q (p1jcX q) i -
        inner ℝ (EuclideanSpace.single 2 1 : E3) w * p1jcX q i := fun i => by
    simp [p1jcA]
  refine ⟨?_, ?_, ?_⟩
  · rw [e, h1, h2, c0, b0, a0, a1, a2]; ring
  · rw [e, h1, h2, c1, b1, a0, a1, a2]; ring
  · rw [e, h1, h2, c2, b2, a0, a1, a2]; ring

lemma p1jc_C_sq (q : E3) : p1jcC q ^ 2 = 1 + (q 0 ^ 2 + q 1 ^ 2) ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma p1jc_C_gt (q : E3) : q 0 ^ 2 + q 1 ^ 2 < p1jcC q :=
  Real.lt_sqrt_of_sq_lt (by linarith)

/-- `A_q w ⟂ q`. -/
lemma p1jc_A_perp (q w : E3) : inner ℝ q (p1jcA q w) = 0 := by
  obtain ⟨h0, h1, h2⟩ := p1jc_A_coord q w
  have e : inner ℝ q (p1jcA q w) = q 0 * p1jcA q w 0 + q 1 * p1jcA q w 1 + q 2 * p1jcA q w 2 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three]
    ring
  rw [e, h0, h1, h2]
  ring

/-- **`A_q² = −1` on `q^⊥`** for `|q| = 1`. -/
lemma p1jc_A_sq (q v : E3) (h1 : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1)
    (h2 : q 0 * v 0 + q 1 * v 1 + q 2 * v 2 = 0) : p1jcA q (p1jcA q v) = -v := by
  obtain ⟨w0, w1, w2⟩ := p1jc_A_coord q v
  obtain ⟨z0, z1, z2⟩ := p1jc_A_coord q (p1jcA q v)
  have h3 := p1jc_C_sq q
  set k := p1jcC q
  set a := q 0
  set b := q 1
  set c := q 2
  set x := v 0
  set y := v 1
  set z := v 2
  set s := b * x - a * y with hs
  have hi : b * p1jcA q v 0 - a * p1jcA q v 1 = k * z - (a ^ 2 + b ^ 2) * z := by
    rw [w0, w1, hs]
    linear_combination k * z * h1 - k * c * h2
  rw [hi] at z0 z1 z2
  ext i
  fin_cases i
  · change p1jcA q (p1jcA q v) 0 = -x
    rw [z0, w1, w2, hs]
    linear_combination k * (k * a * h2 - k * x * h1 - (b * x - a * y) * b * h1) -
      (a ^ 2 + b ^ 2) * a * h2 - x * h3
  · change p1jcA q (p1jcA q v) 1 = -y
    rw [z1, w0, w2, hs]
    linear_combination k * (k * b * h2 - k * y * h1 + (b * x - a * y) * a * h1) -
      (a ^ 2 + b ^ 2) * b * h2 - y * h3
  · change p1jcA q (p1jcA q v) 2 = -z
    rw [z2]
    linear_combination -z * h3

/-- **`⟨q × v, A_q v⟩ > 0`** for `v ⟂ q`, `v ≠ 0`, `|q| = 1`. -/
lemma p1jc_A_pos (q v : E3) (h1 : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1)
    (h2 : q 0 * v 0 + q 1 * v 1 + q 2 * v 2 = 0) (hv : v ≠ 0) :
    0 < inner ℝ (crossL q v) (p1jcA q v) := by
  obtain ⟨w0, w1, w2⟩ := p1jc_A_coord q v
  obtain ⟨c0, c1, c2⟩ := p1jc_crossL_coord q v
  have h3 := p1jc_C_gt q
  have e : inner ℝ (crossL q v) (p1jcA q v) = crossL q v 0 * p1jcA q v 0 +
      crossL q v 1 * p1jcA q v 1 + crossL q v 2 * p1jcA q v 2 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three]
    ring
  have hN : 0 < v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    have h := pow_pos (norm_pos_iff.2 hv) 2
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simpa only [Real.norm_eq_abs, sq_abs] using h
  rw [e, w0, w1, w2, c0, c1, c2]
  set k := p1jcC q
  set a := q 0
  set b := q 1
  set c := q 2
  set x := v 0
  set y := v 1
  set z := v 2
  have e2 : (b * x - a * y) ^ 2 + z ^ 2 = (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2 + z ^ 2) := by
    linear_combination (z * c - a * x - b * y) * h2 - z ^ 2 * h1
  have e3 : (b * z - c * y) * (k * (b * z - c * y) + (b * x - a * y) * (a * c) - z * b) +
      (c * x - a * z) * (k * (c * x - a * z) + (b * x - a * y) * (b * c) + z * a) +
      (a * y - b * x) * (-(k + (a ^ 2 + b ^ 2)) * (b * x - a * y)) =
      (k - (a ^ 2 + b ^ 2)) * (x ^ 2 + y ^ 2 + z ^ 2) + 2 * (b * x - a * y) ^ 2 := by
    linear_combination (k * (x ^ 2 + y ^ 2 + z ^ 2) + (b * x - a * y) ^ 2 - z ^ 2) * h1 +
      (-k * (a * x + b * y + c * z) + z * c) * h2 - e2
  rw [e3]
  have := mul_pos (sub_pos.2 h3) hN
  positivity

lemma p1jc_A_smooth : ContDiff ℝ ∞ p1jcA := by
  have hX : ContDiff ℝ ∞ p1jcX := (crossL.contDiff).clm_apply contDiff_const
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : E3 => q i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hC : ContDiff ℝ ∞ p1jcC := by
    refine ContDiff.sqrt ?_ fun q => (by positivity)
    exact contDiff_const.add ((((hc 0).pow 2).add ((hc 1).pow 2)).pow 2)
  unfold p1jcA
  exact ((hC.smul crossL.contDiff).add
    (((innerSL ℝ).contDiff.comp hX).smulRight (crossL.contDiff.clm_apply hX))).sub
      (contDiff_const.smulRight hX)

/-! ## 3. The almost complex structure `J₁` -/

/-- `J₁(q) = A_q` on `T_qS² = q^⊥`, read in the chart at `q`. -/
def p1jcMap (q : S2) : E2 →L[ℝ] E2 := (retrD q).comp ((p1jcA q).comp (incD q))

lemma p1jc_incD_map (q : S2) (v : E2) : incD q (p1jcMap q v) = p1jcA q (incD q v) :=
  incD_retrD_of_perp q (p1jc_A_perp _ _)

lemma p1jc_incD_perp (q : S2) (v : E2) :
    (q : E3) 0 * incD q v 0 + (q : E3) 1 * incD q v 1 + (q : E3) 2 * incD q v 2 = 0 := by
  have h := inner_incD q v
  simp only [PiLp.inner_apply, Fin.sum_univ_three] at h
  simp at h
  linarith

theorem p1jcMap_sq (q : S2) : (p1jcMap q).comp (p1jcMap q) = -ContinuousLinearMap.id ℝ _ := by
  refine ContinuousLinearMap.ext fun v => ?_
  change retrD q (p1jcA q (incD q (p1jcMap q v))) = -v
  rw [p1jc_incD_map, p1jc_A_sq _ _ (S2_sq q) (p1jc_incD_perp q v), map_neg, retrD_incD]

/-- `J₁` is smooth (as `jStdMap_smooth`). -/
theorem p1jcMap_smooth (x₀ : S2) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 →L[ℝ] E2) ∞
    (inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id p1jcMap x₀) x₀ := by
  have hA : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2 →L[ℝ] E3) ∞
      (inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E3) id (Subtype.val : S2 → E3) incD x₀) x₀ :=
    (contMDiff_coe_sphere (m := ∞) (n := 2) x₀).mfderiv_const top_add_one_le
  have hf : ContMDiffAt (𝓘(ℝ, E2).prod 𝓘(ℝ, E3)) 𝓘(ℝ, E2) ∞
      (Function.uncurry fun _ : S2 => retr) (x₀, (x₀ : E3)) :=
    (contMDiffAt_retr x₀).comp (x₀, (x₀ : E3)) contMDiffAt_snd
  have hB := ContMDiffAt.mfderiv (fun _ : S2 => retr) (Subtype.val : S2 → E3) hf
    (contMDiff_coe_sphere (m := ∞) (n := 2) x₀) top_add_one_le
  have hC : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E3 →L[ℝ] E3) ∞ (fun x : S2 => p1jcA x) x₀ :=
    (p1jc_A_smooth.contMDiff.comp (contMDiff_coe_sphere (m := ∞) (n := 2))) x₀
  have hBCA := hB.clm_comp (hC.clm_comp hA)
  have key : (inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id p1jcMap x₀) =ᶠ[nhds x₀]
      fun x => (inTangentCoordinates 𝓘(ℝ, E3) 𝓘(ℝ, E2) Subtype.val (fun x : S2 => retr x)
        (fun x : S2 => retrD x) x₀ x).comp ((p1jcA x).comp
          (inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E3) id Subtype.val incD x₀ x)) := by
    filter_upwards [(chartAt E2 x₀).open_source.mem_nhds (mem_chart_source E2 x₀)] with x hx
    have hy : (x : E3) ∈ (chartAt E3 (x₀ : E3)).source := by rw [chartAt_self_eq]; trivial
    have hx' : retr x ∈ (chartAt E2 (retr x₀)).source := by rw [retr_coe, retr_coe]; exact hx
    rw [inTangentCoordinates_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) id id p1jcMap hx hx,
      inTangentCoordinates_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E3)) id Subtype.val incD hx hy,
      inTangentCoordinates_eq (I := 𝓘(ℝ, E3)) (I' := 𝓘(ℝ, E2)) Subtype.val (fun x : S2 => retr x)
        (fun x : S2 => retrD x) hy hx']
    simp only [retr_coe, id, tangentBundleCore_coordChange_model_space,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id, ContinuousLinearMap.comp_assoc,
      p1jcMap]
  exact hBCA.congr_of_eventuallyEq key

/-- **An almost complex structure on `S²` different from `jStd`.** -/
def p1jcJ1 : AlmostComplexStructure E2 S2 := ⟨p1jcMap, p1jcMap_sq, p1jcMap_smooth⟩

/-- **`J₁` is tamed by `ω`.** -/
theorem p1jc_J1_tame : P1jcTame p1jcJ1 := fun q v hv => by
  rw [p1jc_omS2_apply]
  change 0 < inner ℝ (crossL (q : E3) (incD q v)) (incD q (p1jcMap q v))
  rw [p1jc_incD_map]
  exact p1jc_A_pos _ _ (S2_sq q) (p1jc_incD_perp q v) fun h =>
    hv (by rw [← retrD_incD q v, h, map_zero])

/-- **`J₁` is compatible with `ω`.** -/
theorem p1jc_J1_compatible : IsCompatible omS2 p1jcJ1 := (p1jc_tame_iff _).1 p1jc_J1_tame

/-- **`J₁ ≠ jStd`**: at `e₀` they differ on the vector `e₁`. -/
theorem p1jc_J1_ne : p1jcJ1 ≠ jStd := fun h => by
  have h1 : p1jcMap (pt 0) = jStdMap (pt 0) := congrFun (congrArg AlmostComplexStructure.J h) _
  set w : E3 := EuclideanSpace.single 1 1 with hw
  have hp : inner ℝ ((pt 0 : S2) : E3) w = 0 := by
    simp [PiLp.inner_apply, pt, hw]
  have h2 := congrArg (incD (pt 0)) (congrArg (fun L : E2 →L[ℝ] E2 => L (retrD (pt 0) w)) h1)
  have h3 : p1jcA (pt 0 : S2) w = crossL ((pt 0 : S2) : E3) w := by
    have a1 := p1jc_incD_map (pt 0) (retrD (pt 0) w)
    have a2 := p1jc_incD_j (pt 0) (retrD (pt 0) w)
    rw [incD_retrD_of_perp _ hp] at a1 a2
    exact a1.symm.trans (h2.trans a2)
  have h4 := congrArg (fun u : E3 => u 2) h3
  have h5 := (p1jc_A_coord ((pt 0 : S2) : E3) w).2.2
  have h6 := (p1jc_crossL_coord ((pt 0 : S2) : E3) w).2.2
  have h7 := p1jc_C_gt ((pt 0 : S2) : E3)
  have h8 : p1jcA (pt 0 : S2) w 2 = crossL ((pt 0 : S2) : E3) w 2 := h4
  rw [h5, h6] at h8
  have b0 : ((pt 0 : S2) : E3) 0 = 1 := by simp [pt]
  have b1 : ((pt 0 : S2) : E3) 1 = 0 := by simp [pt]
  have b2 : w 1 = 1 := by simp [hw]
  have b3 : w 0 = 0 := by simp [hw]
  rw [b0, b1, b2, b3] at h8
  rw [b0, b1] at h7
  norm_num at h7 h8
  linarith

end GWMemoir
