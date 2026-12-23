import GWMemoir.P1Hd6
import GWMemoir.P1NFamObj

/-!
# The local addition of the nodal charts is additive up to Möbius maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 3.6, 3.9
(pp. 65–68) and Proposition 3.10, for the target `S² = ℙ¹`.

The local addition `p1NLoc` of the charts at a nodal centre is `ex_q(v) = σ_c⁻¹(σ_c(q) + dσ_c(q)v)`
with the stereographic projection `σ_c` of centre `c = c(q)`.  The translation `w ↦ w + dσ_c(q)v` of
the coordinate `σ_c` is a Möbius map `A(q, v)` of `S²`, so that

  `A(q, v)(ex_q(w)) = ex_q(v + w)`  for all `v, w ∈ T_q S²`.

Let `u₀` be a map of a nodal surface to `S²` and `ξ` a section along `u₀` which is smooth off the
nodal points and constant, in the coordinate `σ_c`, near the two points of a node (`P1hiFlat`).  The
family `y ↦ A(u₀(y), ξ(y))` is a twist `A_ξ` in the sense of `GWMemoir.P1hdTw`, and for every
section `ζ` along `u₀`

  `A_ξ · ex_{u₀}(ζ) = ex_{u₀}(ξ + ζ)`.

So a map `A · ex_{u₀}(ξ)` lies in the chart at the twisted centre `(A A_{ξ'}) · u₀` with the section
`ξ - ξ'`, which is as small as `ξ'` is close to `ξ`; no estimate for a composition is needed.

* `p1hiT c w`: the translation of `σ_c` by `w ∈ c^⊥`, as a map of `S²`; `p1hiT_add`, `p1hiT_zero`,
  **`p1hiT_smoothAt`**: smooth in `(c, w, y)`; **`p1hi_mob_eq`**: it is a Möbius map;
* `p1hiA q v`: its triple for `w = dσ_{c(q)}(q)v`; **`p1hiA_ex`**: the additivity;
  **`p1hiA_smoothAt`**: smooth in `(q, v) ∈ TS²`;
* `P1hiFlat`, `P1hiFlat.tw`, **`p1hi_tw_act`**, **`p1hi_shift`**: the twist of a flat section.
-/

set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Topology
open Set Function Filter
noncomputable section

namespace GWMemoir

/-! ## 1. The translations of a stereographic coordinate, in `ℝ³` -/

/-- The denominator `8 + 4⟨w, y⟩ + (1 + ⟨c, y⟩)|w|²`. -/
def p1hiD (c w y : E3) : ℝ := 8 + 4 * inner ℝ w y + (1 + inner ℝ c y) * ‖w‖ ^ 2

/-- The numerator `8(y + c) + 4(1 + ⟨c, y⟩)w`. -/
def p1hiN (c w y : E3) : E3 := (8 : ℝ) • (y + c) + (4 * (1 + inner ℝ c y)) • w

/-- **The translation by `w ∈ c^⊥` in the coordinate `σ_c`**, as a map of `ℝ³`. -/
def p1hiF (c w y : E3) : E3 := (p1hiD c w y)⁻¹ • p1hiN c w y - c

section Alg

variable {c w y : E3}

lemma p1hi_norm_arg (hc : ‖c‖ = 1) (hw : inner ℝ c w = 0) (hy : ‖y‖ = 1)
    (h : 1 + inner ℝ c y ≠ 0) :
    ‖p1lS c y + w‖ ^ 2 + 4 = p1hiD c w y / (1 + inner ℝ c y) := by
  rw [norm_add_sq_real, norm_sq_p1lS hc hy h, p1lS, inner_smul_left, inner_sub_left,
    inner_smul_left, hw, real_inner_comm w y, p1hiD]
  simp only [conj_trivial]
  field_simp
  ring

/-- The map `p1hiF` is `σ_c⁻¹(σ_c + w)`. -/
theorem p1hiF_eq (hc : ‖c‖ = 1) (hw : inner ℝ c w = 0) (hy : ‖y‖ = 1)
    (h : 1 + inner ℝ c y ≠ 0) : p1hiF c w y = p1lSinv c (p1lS c y + w) := by
  have hD : p1hiD c w y ≠ 0 := by
    have h1 := p1hi_norm_arg hc hw hy h
    intro h0
    rw [h0, zero_div] at h1
    exact (p1l_den_pos _).ne' h1
  have h2 : 4 - ‖p1lS c y + w‖ ^ 2 = 8 - p1hiD c w y / (1 + inner ℝ c y) := by
    rw [← p1hi_norm_arg hc hw hy h]; ring
  rw [p1lSinv, h2, p1hi_norm_arg hc hw hy h, inv_div, p1hiF, p1hiN, p1lS]
  match_scalars <;> field_simp <;> ring

lemma p1hi_eq_neg (hc : ‖c‖ = 1) (hy : ‖y‖ = 1) (h : 1 + inner ℝ c y = 0) : y = -c := by
  have h1 : ‖y + c‖ ^ 2 = 0 := by
    rw [norm_add_sq_real, hc, hy, real_inner_comm]; linarith
  have h2 : y + c = 0 := by simpa using h1
  exact eq_neg_of_add_eq_zero_left h2

lemma p1hiD_pos (hc : ‖c‖ = 1) (hw : inner ℝ c w = 0) (hy : ‖y‖ = 1) : 0 < p1hiD c w y := by
  by_cases h : 1 + inner ℝ c y = 0
  · have hy' := p1hi_eq_neg hc hy h
    rw [p1hiD, h, hy', inner_neg_right, real_inner_comm, hw]; norm_num
  · have h1 := p1hi_norm_arg hc hw hy h
    have h2 : 0 < 1 + inner ℝ c y := by
      have := neg_le_of_abs_le (abs_real_inner_le_norm c y)
      rw [hc, hy] at this
      exact lt_of_le_of_ne (by linarith) (Ne.symm h)
    have h3 : 0 < p1hiD c w y / (1 + inner ℝ c y) := by rw [← h1]; positivity
    exact (div_pos_iff_of_pos_right h2).1 h3

lemma p1hiF_neg (hc : ‖c‖ = 1) (w : E3) : p1hiF c w (-c) = -c := by
  have h : 1 + inner ℝ c (-c) = 0 := by
    rw [inner_neg_right, real_inner_self_eq_norm_sq, hc]; norm_num
  rw [p1hiF, p1hiN, h]; simp

lemma norm_p1hiF (hc : ‖c‖ = 1) (hw : inner ℝ c w = 0) (hy : ‖y‖ = 1) : ‖p1hiF c w y‖ = 1 := by
  by_cases h : 1 + inner ℝ c y = 0
  · rw [p1hi_eq_neg hc hy h, p1hiF_neg hc, norm_neg, hc]
  · rw [p1hiF_eq hc hw hy h]
    exact norm_p1lSinv hc (by rw [inner_add_right, inner_p1lS hc, hw, add_zero])

/-- **Translations compose.** -/
theorem p1hiF_add {w' : E3} (hc : ‖c‖ = 1) (hw : inner ℝ c w = 0) (hw' : inner ℝ c w' = 0)
    (hy : ‖y‖ = 1) : p1hiF c w (p1hiF c w' y) = p1hiF c (w' + w) y := by
  have hs : inner ℝ c (w' + w) = 0 := by rw [inner_add_right, hw, hw', add_zero]
  by_cases h : 1 + inner ℝ c y = 0
  · rw [p1hi_eq_neg hc hy h, p1hiF_neg hc, p1hiF_neg hc, p1hiF_neg hc]
  · have h1 : inner ℝ c (p1lS c y + w') = 0 := by rw [inner_add_right, inner_p1lS hc, hw', add_zero]
    have h2 : 1 + inner ℝ c (p1hiF c w' y) ≠ 0 := by
      rw [p1hiF_eq hc hw' hy h]; exact p1lSinv_ne hc h1
    rw [p1hiF_eq hc hw (norm_p1hiF hc hw' hy) h2, p1hiF_eq hc hw' hy h, p1lS_p1lSinv hc h1,
      p1hiF_eq hc hs hy h, add_assoc]

lemma p1hiF_zero (hc : ‖c‖ = 1) (hy : ‖y‖ = 1) : p1hiF c 0 y = y := by
  by_cases h : 1 + inner ℝ c y = 0
  · rw [p1hi_eq_neg hc hy h, p1hiF_neg hc]
  · rw [p1hiF_eq hc (inner_zero_right _) hy h, add_zero, p1lSinv_p1lS hc hy h]

/-- Isometries carry translations to translations. -/
lemma p1hiF_iso (R : E3 ≃ₗᵢ[ℝ] E3) (c w y : E3) : p1hiF (R c) (R w) (R y) = R (p1hiF c w y) := by
  simp only [p1hiF, p1hiD, p1hiN, R.inner_map_map, R.norm_map, map_sub, map_smul, map_add]

end Alg

/-! ## 2. The translations of `S²` -/

/-- **The translation by `w` in the coordinate `σ_c`**, a map of `S²`. -/
def p1hiT (c w : E3) (y : S2) : S2 := retr (p1hiF c w y)

section T

variable {c w : E3}

lemma p1hiT_coe (hc : ‖c‖ = 1) (hw : inner ℝ c w = 0) (y : S2) :
    ((p1hiT c w y : S2) : E3) = p1hiF c w y := by
  have h := norm_p1hiF hc hw (norm_eq_of_mem_sphere y)
  have h0 : p1hiF c w y ≠ 0 := by intro h'; rw [h', norm_zero] at h; exact zero_ne_one h
  rw [p1hiT, ncM_retr_coe h0, h, inv_one, one_smul]

lemma p1hiT_add {w' : E3} (hc : ‖c‖ = 1) (hw : inner ℝ c w = 0) (hw' : inner ℝ c w' = 0) (y : S2) :
    p1hiT c w (p1hiT c w' y) = p1hiT c (w' + w) y := by
  apply Subtype.ext
  rw [p1hiT_coe hc hw, p1hiT_coe hc hw', p1hiT_coe hc (by rw [inner_add_right, hw, hw', add_zero]),
    p1hiF_add hc hw hw' (norm_eq_of_mem_sphere y)]

lemma p1hiT_zero (hc : ‖c‖ = 1) (y : S2) : p1hiT c 0 y = y :=
  Subtype.ext (by rw [p1hiT_coe hc (inner_zero_right _), p1hiF_zero hc (norm_eq_of_mem_sphere y)])

lemma p1hiT_injective (hc : ‖c‖ = 1) (hw : inner ℝ c w = 0) : Injective (p1hiT c w) :=
  LeftInverse.injective (g := p1hiT c (-w)) fun y => by
    rw [p1hiT_add hc (by rw [inner_neg_right, hw, neg_zero]) hw, add_neg_cancel, p1hiT_zero hc]

lemma contDiff_p1hiD : ContDiff ℝ ∞ fun q : E3 × E3 × E3 => p1hiD q.1 q.2.1 q.2.2 := by
  unfold p1hiD
  have h1 : ContDiff ℝ ∞ fun q : E3 × E3 × E3 => q.2.1 := contDiff_fst.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun q : E3 × E3 × E3 => q.2.2 := contDiff_snd.comp contDiff_snd
  exact (contDiff_const.add (contDiff_const.mul (h1.inner ℝ h2))).add
    ((contDiff_const.add (contDiff_fst.inner ℝ h2)).mul (h1.norm_sq ℝ))

lemma contDiff_p1hiN : ContDiff ℝ ∞ fun q : E3 × E3 × E3 => p1hiN q.1 q.2.1 q.2.2 := by
  unfold p1hiN
  have h1 : ContDiff ℝ ∞ fun q : E3 × E3 × E3 => q.2.1 := contDiff_fst.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun q : E3 × E3 × E3 => q.2.2 := contDiff_snd.comp contDiff_snd
  exact ((contDiff_const (c := (8 : ℝ))).smul (h2.add contDiff_fst)).add
    ((contDiff_const.mul (contDiff_const.add (contDiff_fst.inner ℝ h2))).smul h1)

lemma contDiffAt_p1hiF {q : E3 × E3 × E3} (h : p1hiD q.1 q.2.1 q.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : E3 × E3 × E3 => p1hiF q.1 q.2.1 q.2.2) q :=
  ((contDiff_p1hiD.contDiffAt.inv h).smul contDiff_p1hiN.contDiffAt).sub contDiffAt_fst

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- **The translations are smooth in all variables.** -/
theorem p1hiT_smoothAt {c w : M → E3} {u : M → S2} {x : M} (hc1 : ‖c x‖ = 1)
    (hw0 : inner ℝ (c x) (w x) = 0) (hc : ContMDiffAt IM 𝓘(ℝ, E3) ∞ c x)
    (hw : ContMDiffAt IM 𝓘(ℝ, E3) ∞ w x) (hu : ContMDiffAt IM 𝓘(ℝ, E2) ∞ u x) :
    ContMDiffAt IM 𝓘(ℝ, E2) ∞ (fun z => p1hiT (c z) (w z) (u z)) x := by
  have hn := norm_eq_of_mem_sphere (u x)
  have h0 : p1hiF (c x) (w x) (u x) ≠ 0 := by
    intro h'; have h := norm_p1hiF hc1 hw0 hn
    rw [h', norm_zero] at h; exact zero_ne_one h
  have hu' : ContMDiffAt IM 𝓘(ℝ, E3) ∞ (fun z => (u z : E3)) x :=
    (contMDiff_coe_sphere (m := ∞) (n := 2) (E := E3)).contMDiffAt.comp x hu
  have h1 : ContMDiffAt IM 𝓘(ℝ, E3 × E3 × E3) ∞ (fun z => (c z, w z, (u z : E3))) x :=
    hc.prodMk_space (hw.prodMk_space hu')
  have h2 : ContMDiffAt IM 𝓘(ℝ, E3) ∞ (fun z => p1hiF (c z) (w z) (u z)) x :=
    ContMDiffAt.comp (g := fun q : E3 × E3 × E3 => p1hiF q.1 q.2.1 q.2.2)
      (f := fun z => (c z, w z, (u z : E3))) x
      (contDiffAt_p1hiF (q := (c x, w x, (u x : E3))) (p1hiD_pos hc1 hw0 hn).ne').contMDiffAt h1
  exact (ncM_contMDiffAt_retr h0).comp x h2

end T

/-! ## 3. The translations are Möbius maps -/

section Holo

/-- A smooth self-map of `S²` which is the restriction of `F` is holomorphic if
`F(y) × dF_y(v) = dF_y(y × v)` for tangent vectors `v`. -/
lemma p1hi_holo_of {F : E3 → E3} {φ : S2 → S2} (hφ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ φ)
    (hF : ∀ y : S2, ((φ y : S2) : E3) = F y) (hd : ∀ y : S2, DifferentiableAt ℝ F y)
    (h : ∀ (y : S2) (v : E3), inner ℝ (y : E3) v = 0 →
      crossL (F y) (fderiv ℝ F y v) = fderiv ℝ F y (crossL y v)) (y : S2) (v : E2) :
    jStdMap (φ y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ y v) =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ y (jStdMap y v) := by
  have key : ∀ v : E2, incD (φ y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ y v) = fderiv ℝ F y (incD y v) := by
    intro v
    have e : (Subtype.val : S2 → E3) ∘ φ = F ∘ Subtype.val := funext hF
    have h1 := mfderiv_comp (I' := 𝓘(ℝ, E2)) y
      ((contMDiff_coe_sphere (n := 2) (m := ∞) _).mdifferentiableAt (by simp))
      ((hφ y).mdifferentiableAt (by simp))
    have h2 := mfderiv_comp (I' := 𝓘(ℝ, E3)) y (hd y).mdifferentiableAt
      ((contMDiff_coe_sphere (n := 2) (m := ∞) y).mdifferentiableAt (by simp))
    rw [e, h2, mfderiv_eq_fderiv] at h1
    exact (congrArg (fun L => L v) h1).symm
  rw [← retrD_incD (φ y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ y (jStdMap y v)), key]
  change retrD _ (crossL _ (incD _ (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ y v))) = _
  rw [key, hF, h y _ (inner_incD y v), jStdMap]
  change _ = retrD _ (fderiv ℝ F y (incD y (retrD y (crossL y (incD y v)))))
  rw [incD_retrD_of_perp y (inner_crossL_self _ _)]

/-- The linear part of `p1hiN - p1hiD c`. -/
def p1hiL (c w v : E3) : E3 :=
  (8 : ℝ) • v + (4 * inner ℝ c v) • w - (4 * inner ℝ w v + inner ℝ c v * ‖w‖ ^ 2) • c

lemma p1hiF_fderiv {c w y : E3} (h : p1hiD c w y ≠ 0) (v : E3) :
    DifferentiableAt ℝ (p1hiF c w) y ∧
      fderiv ℝ (p1hiF c w) y v = ((p1hiD c w y) ^ 2)⁻¹ • (p1hiD c w y • p1hiL c w v -
        (4 * inner ℝ w v + inner ℝ c v * ‖w‖ ^ 2) • (p1hiN c w y - p1hiD c w y • c)) := by
  have hD : HasFDerivAt (p1hiD c w) ((4 : ℝ) • innerSL ℝ w + (‖w‖ ^ 2) • innerSL ℝ c) y := by
    have h1 := (((innerSL ℝ w).hasFDerivAt (x := y)).const_mul (4 : ℝ)).const_add (8 : ℝ)
    have h2 := (((innerSL ℝ c).hasFDerivAt (x := y)).const_add (1 : ℝ)).mul_const (‖w‖ ^ 2)
    exact h1.add h2
  have hN : HasFDerivAt (p1hiN c w) ((8 : ℝ) • ContinuousLinearMap.id ℝ E3 +
      ((4 : ℝ) • innerSL ℝ c).smulRight w) y := by
    have h1 := ((hasFDerivAt_id (𝕜 := ℝ) y).add_const c).const_smul (8 : ℝ)
    have h2 := ((((innerSL ℝ c).hasFDerivAt (x := y)).const_add (1 : ℝ)).const_mul
      (4 : ℝ)).smul_const w
    exact h1.add h2
  have hF := (((hasDerivAt_inv h).comp_hasFDerivAt y hD).smul hN).sub_const c
  refine ⟨hF.differentiableAt, ?_⟩
  have e : fderiv ℝ (p1hiF c w) y = _ := hF.fderiv
  rw [e]
  simp only [_root_.add_apply, FunLike.coe_smul, Pi.smul_apply, comp_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul,
    ContinuousLinearMap.id_apply, p1hiL]
  match_scalars <;> field_simp
  ring

lemma p1hi_cross_e2 {w : E3} (hw : w 2 = 0) (y : S2) {v : E3} (hv : inner ℝ (y : E3) v = 0) :
    crossL (p1hiN (pt 2 : S2) w y - p1hiD (pt 2 : S2) w y • ((pt 2 : S2) : E3))
        (p1hiL (pt 2 : S2) w v) =
      p1hiD (pt 2 : S2) w y • p1hiL (pt 2 : S2) w (crossL y v) -
        (4 * inner ℝ w (crossL (y : E3) v) + inner ℝ ((pt 2 : S2) : E3) (crossL (y : E3) v) *
          ‖w‖ ^ 2) • (p1hiN (pt 2 : S2) w y - p1hiD (pt 2 : S2) w y • ((pt 2 : S2) : E3)) := by
  have hy := S2_sq y
  rw [inner_E3] at hv
  have p0 : ((pt 2 : S2) : E3) 0 = 0 := by simp [pt]
  have p1 : ((pt 2 : S2) : E3) 1 = 0 := by simp [pt]
  have p2 : ((pt 2 : S2) : E3) 2 = 1 := by simp [pt]
  have hn : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_E3, hw]; ring
  set y : E3 := (y : E3)
  have r1 : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 - 1 = 0 := by linarith
  ext i
  fin_cases i <;>
  simp only [p1hiN, p1hiD, p1hiL, hn, inner_E3, p1hd_c0, p1hd_c1, p1hd_c2, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, p0, p1, p2, hw, Fin.isValue, Fin.zero_eta,
    Fin.mk_one, Fin.reduceFinMk]
  · linear_combination (-8 * (w 0 ^ 2 * v 1 - w 1 ^ 2 * v 1 + 4 * w 1 * v 2) +
      16 * w 0 * w 1 * v 0) * r1 + (8 * (w 0 ^ 2 * y 1 - w 1 ^ 2 * y 1 + 4 * w 1 * y 2) -
      16 * w 0 * w 1 * y 0) * hv
  · linear_combination (-16 * w 0 * (w 1 * v 1 - 2 * v 2) +
      8 * (w 1 ^ 2 - w 0 ^ 2) * v 0) * r1 + (16 * w 0 * (w 1 * y 1 - 2 * y 2) -
      8 * (w 1 ^ 2 - w 0 ^ 2) * y 0) * hv
  · linear_combination (-32 * w 0 * v 1 + 32 * w 1 * v 0) * r1 +
      (32 * w 0 * y 1 - 32 * w 1 * y 0) * hv

lemma p1hiF_eq_div {c w y : E3} (h : p1hiD c w y ≠ 0) :
    p1hiF c w y = (p1hiD c w y)⁻¹ • (p1hiN c w y - p1hiD c w y • c) := by
  rw [p1hiF, smul_sub, smul_smul, inv_mul_cancel₀ h, one_smul]

/-- The translations of `σ_{e₂}` as holomorphic automorphisms. -/
def p1hiAut2 {w : E3} (hw : inner ℝ ((pt 2 : S2) : E3) w = 0) : HolAutS2 where
  φ := p1hiT (pt 2 : S2) w
  ψ := p1hiT (pt 2 : S2) (-w)
  smooth_φ _ := p1hiT_smoothAt (c := fun _ => ((pt 2 : S2) : E3)) (w := fun _ => w) (u := id)
    (norm_eq_of_mem_sphere _) hw contMDiffAt_const contMDiffAt_const contMDiffAt_id
  smooth_ψ _ := p1hiT_smoothAt (c := fun _ => ((pt 2 : S2) : E3)) (w := fun _ => -w) (u := id)
    (norm_eq_of_mem_sphere _) (by rw [inner_neg_right, hw, neg_zero]) contMDiffAt_const
      contMDiffAt_const contMDiffAt_id
  left y := by
    rw [p1hiT_add (norm_eq_of_mem_sphere _) (by rw [inner_neg_right, hw, neg_zero]) hw,
      add_neg_cancel, p1hiT_zero (norm_eq_of_mem_sphere _)]
  right y := by
    rw [p1hiT_add (norm_eq_of_mem_sphere _) hw (by rw [inner_neg_right, hw, neg_zero]),
      neg_add_cancel, p1hiT_zero (norm_eq_of_mem_sphere _)]
  holo := by
    have hD : ∀ y : S2, p1hiD (pt 2 : S2) w y ≠ 0 := fun y =>
      (p1hiD_pos (norm_eq_of_mem_sphere _) hw (norm_eq_of_mem_sphere y)).ne'
    refine p1hi_holo_of (F := p1hiF (pt 2 : S2) w) (fun _ => p1hiT_smoothAt
      (c := fun _ => ((pt 2 : S2) : E3)) (w := fun _ => w) (u := id) (norm_eq_of_mem_sphere _) hw
      contMDiffAt_const contMDiffAt_const contMDiffAt_id) (p1hiT_coe (norm_eq_of_mem_sphere _) hw)
      (fun y => (p1hiF_fderiv (hD y) 0).1) fun y v hv => ?_
    have hw2 : w 2 = 0 := by
      rw [inner_E3] at hw; simpa [pt] using hw
    rw [(p1hiF_fderiv (hD y) v).2, (p1hiF_fderiv (hD y) _).2, p1hiF_eq_div (hD y)]
    have h1 := p1hi_cross_e2 hw2 y hv
    have hy := hD y
    set D := p1hiD (pt 2 : S2) w y
    set N := p1hiN (pt 2 : S2) w y - D • ((pt 2 : S2) : E3)
    simp only [map_smul, map_sub, FunLike.coe_smul, Pi.smul_apply, h1, p1hd_cross_self, smul_zero,
      sub_zero]
    rw [smul_smul, smul_smul]
    congr 1
    field_simp

/-- **A Möbius map with the values of a translation at `e₀, e₁, e₂` is that translation.** -/
theorem p1hi_mob_eq {c w : E3} (hc : ‖c‖ = 1) (hw : inner ℝ c w = 0) {p : p1Conf3}
    (hp : ∀ i, p1Pt p i = p1hiT c w (pt i)) (y : S2) : p1Mob p y = p1hiT c w y := by
  obtain ⟨ρ, ⟨R, hR, hRρ⟩, hρ⟩ := p1hd_exists_rot (pt 2)
    ⟨c, by rw [mem_sphere_zero_iff_norm, hc]⟩
  have h2 : R ((pt 2 : S2) : E3) = c := by
    have := hRρ (pt 2)
    rw [hρ] at this
    exact (congrArg Subtype.val this).symm
  have hw' : inner ℝ ((pt 2 : S2) : E3) (R.symm w) = 0 := by
    rw [← R.inner_map_map, R.apply_symm_apply, h2, hw]
  let Φ : HolAutS2 := p1MAutComp (rotAut hR).symm (p1MAutComp (p1hiAut2 hw') (rotAut hR))
  have hΦ : ∀ y, Φ.φ y = p1hiT c w y := fun y => by
    apply Subtype.ext
    change R ((p1hiT (pt 2 : S2) (R.symm w) (rotS R.symm y) : S2) : E3) = _
    rw [p1hiT_coe (norm_eq_of_mem_sphere _) hw', p1hiT_coe hc hw, ← p1hiF_iso, h2,
      R.apply_symm_apply, rotS_coe, R.apply_symm_apply]
  have h := p1Mob_unique p Φ fun i => by rw [hΦ, hp]
  rw [← h, hΦ]

/-- The triple of a translation. -/
def p1hiC {c w : E3} (hc : ‖c‖ = 1) (hw : inner ℝ c w = 0) : p1Conf3 :=
  ⟨(p1hiT c w (pt 0), p1hiT c w (pt 1), p1hiT c w (pt 2)),
    fun h => p1hd_pt_ne (by decide) (p1hiT_injective hc hw h),
    fun h => p1hd_pt_ne (by decide) (p1hiT_injective hc hw h),
    fun h => p1hd_pt_ne (by decide) (p1hiT_injective hc hw h)⟩

theorem p1Mob_p1hiC {c w : E3} (hc : ‖c‖ = 1) (hw : inner ℝ c w = 0) (y : S2) :
    p1Mob (p1hiC hc hw) y = p1hiT c w y :=
  p1hi_mob_eq hc hw (fun i => by fin_cases i <;> rfl) y

end Holo

/-! ## 4. The local addition and the translations -/

section Ex

/-- The translation vector of `v ∈ T_q S²` in the coordinate `σ_{c(q)}`. -/
def p1hiW (q : S2) (v : E2) : E3 := p1lT (p1lCen q) q (incD q v)

lemma inner_p1hiW (q : S2) (v : E2) : inner ℝ (p1lCen q) (p1hiW q v) = 0 :=
  inner_p1lT (norm_p1lCen q) (p1lCen_ne q) _

lemma p1hiW_add (q : S2) (v w : E2) : p1hiW q (v + w) = p1hiW q v + p1hiW q w := by
  simp only [p1hiW, p1lT, map_add]

lemma p1hiW_zero (q : S2) : p1hiW q 0 = 0 := by simp only [p1hiW, p1lT, map_zero]

/-- **The triple of the Möbius map which moves `q` along `v`**: the translation by `dσ_c(q)v` in
the coordinate `σ_c`, `c = c(q)`. -/
def p1hiA (q : S2) (v : E2) : p1Conf3 := p1hiC (norm_p1lCen q) (inner_p1hiW q v)

lemma p1hiA_apply (q : S2) (v : E2) (y : S2) :
    p1Mob (p1hiA q v) y = p1hiT (p1lCen q) (p1hiW q v) y := p1Mob_p1hiC _ _ y

lemma p1hi_ex_eq (q : S2) (v : E2) : p1NLoc.ex ⟨q, v⟩ = p1hiT (p1lCen q) (p1hiW q v) q :=
  Subtype.ext (by
    rw [p1NLoc_ex_coe, p1hiT_coe (norm_p1lCen q) (inner_p1hiW q v),
      p1hiF_eq (norm_p1lCen q) (inner_p1hiW q v) (norm_eq_of_mem_sphere q) (p1lCen_ne q)]
    rfl)

/-- **The local addition is additive up to a Möbius map**: `A(q, v)(ex_q w) = ex_q(v + w)`. -/
theorem p1hiA_ex (q : S2) (v w : E2) :
    p1Mob (p1hiA q v) (p1NLoc.ex ⟨q, w⟩) = p1NLoc.ex ⟨q, v + w⟩ := by
  rw [p1hiA_apply, p1hi_ex_eq, p1hi_ex_eq, p1hiT_add (norm_p1lCen q) (inner_p1hiW q v)
    (inner_p1hiW q w), p1hiW_add, add_comm]

/-- `A(q, v)q = ex_q(v)`. -/
theorem p1hiA_self (q : S2) (v : E2) : p1Mob (p1hiA q v) q = p1NLoc.ex ⟨q, v⟩ := by
  rw [p1hiA_apply, p1hi_ex_eq]

lemma p1hiA_zero (q : S2) : p1hiA q 0 = p1Std :=
  p1Mob_inj fun y => by
    rw [p1hiA_apply, p1hiW_zero, p1hiT_zero (norm_p1lCen q), p1Mob_std]

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- The translation vector is smooth in `(q, v) ∈ TS²`. -/
lemma p1hiW_smoothAt {p : M → TangentBundle 𝓘(ℝ, E2) S2} {x : M}
    (hp : ContMDiffAt IM 𝓘(ℝ, E2).tangent ∞ p x) :
    ContMDiffAt IM 𝓘(ℝ, E3) ∞ (fun z => p1lCen ((p z).proj : S2)) x ∧
      ContMDiffAt IM 𝓘(ℝ, E3) ∞ (fun z => p1hiW (p z).proj (p z).2) x := by
  have hq := (contMDiff_p1l_proj (p x)).comp x hp
  have hv := (contMDiff_p1l_incD (p x)).comp x hp
  have hc : ContMDiffAt IM 𝓘(ℝ, E3) ∞ (fun z => p1lCen ((p z).proj : S2)) x :=
    ContMDiffAt.comp (g := p1lCen) (f := fun z => (((p z).proj : S2) : E3)) x
      (contDiffAt_p1lCen (p x).proj).contMDiffAt hq
  refine ⟨hc, ?_⟩
  exact ContMDiffAt.comp (g := fun q : E3 × E3 × E3 => p1lT q.1 q.2.1 q.2.2)
    (f := fun z => (p1lCen ((p z).proj : S2), (((p z).proj : S2) : E3), incD (p z).proj (p z).2)) x
    (contDiffAt_p1lT (q := (p1lCen ((p x).proj : S2), (((p x).proj : S2) : E3),
      incD (p x).proj (p x).2)) (p1lCen_ne (p x).proj)).contMDiffAt
    (hc.prodMk_space (hq.prodMk_space hv))

/-- **The family `A(q, v)` is smooth.** -/
theorem p1hiA_smoothAt {p : M → TangentBundle 𝓘(ℝ, E2) S2} {x : M}
    (hp : ContMDiffAt IM 𝓘(ℝ, E2).tangent ∞ p x) :
    ContMDiffAt IM p1I3 ∞ (fun z => p1hiA (p z).proj (p z).2) x := by
  obtain ⟨hc, hw⟩ := p1hiW_smoothAt hp
  have h : ∀ i : Fin 3, ContMDiffAt IM 𝓘(ℝ, E2) ∞ (fun z => p1hiT (p1lCen ((p z).proj : S2))
      (p1hiW (p z).proj (p z).2) (pt i)) x := fun i =>
    p1hiT_smoothAt (norm_p1lCen _) (inner_p1hiW _ _) hc hw contMDiffAt_const
  exact p1hd_conf_smoothAt (h 0) (h 1) (h 2)

end Ex

/-! ## 5. The twist of a flat section -/

section Flat

variable {m : ℕ} {X : NodalSurface m} {u₀ : X.S → S2}

/-- **Flat sections** along `u₀`: smooth off the nodal points; near the two points of a node the
centre `c(u₀(y))` and the translation vector of `ξ(y)` are constant, with the same constants. -/
structure P1hiFlat (X : NodalSurface m) (u₀ : X.S → S2) (ξ : Section E2 X) : Prop where
  smooth : ∀ y ∉ X.nodalPts, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2).tangent ∞
    (fun y => (⟨u₀ y, ξ y⟩ : TangentBundle 𝓘(ℝ, E2) S2)) y
  flat : ∀ p ∈ X.nodes, ∃ c w : E3, ∀ z ∈ p, ∀ᶠ y in 𝓝 z,
    p1lCen (u₀ y) = c ∧ p1hiW (u₀ y) (ξ y) = w

/-- The triple of the Möbius map depends only on the centre and the translation vector. -/
lemma p1hiA_congr {q q' : S2} {v v' : E2} (hc : p1lCen q = p1lCen q')
    (hw : p1hiW q v = p1hiW q' v') : p1hiA q v = p1hiA q' v' :=
  p1Mob_inj fun y => by rw [p1hiA_apply, p1hiA_apply, hc, hw]

/-- **The twist `A_ξ`** of a flat section. -/
def P1hiFlat.tw {ξ : Section E2 X} (h : P1hiFlat X u₀ ξ) : P1hdTw X where
  c y := p1hiA (u₀ y) (ξ y)
  const p hp := by
    obtain ⟨c, w, hcw⟩ := h.flat p hp
    have hne : ∃ z, z ∈ p := by
      induction p using Sym2.ind with
      | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
    obtain ⟨z, hz⟩ := hne
    refine ⟨p1hiA (u₀ z) (ξ z), fun z' hz' => ?_⟩
    obtain ⟨h1, h2⟩ := (hcw z hz).self_of_nhds
    filter_upwards [hcw z' hz'] with y hy
    exact p1hiA_congr (hy.1.trans h1.symm) (hy.2.trans h2.symm)
  smooth y := by
    by_cases hy : y ∈ X.nodalPts
    · obtain ⟨p, hp, hyp⟩ := hy
      obtain ⟨c, w, hcw⟩ := h.flat p hp
      obtain ⟨h1, h2⟩ := (hcw y hyp).self_of_nhds
      refine (contMDiffAt_const (c := p1hiA (u₀ y) (ξ y))).congr_of_eventuallyEq ?_
      filter_upwards [hcw y hyp] with z hz
      exact p1hiA_congr (hz.1.trans h1.symm) (hz.2.trans h2.symm)
    · exact p1hiA_smoothAt (p := fun y => (⟨u₀ y, ξ y⟩ : TangentBundle 𝓘(ℝ, E2) S2))
        (h.smooth y hy)

/-- **`A_ξ · ex_{u₀}(ζ) = ex_{u₀}(ξ + ζ)`.** -/
theorem p1hi_tw_act {ξ : Section E2 X} (h : P1hiFlat X u₀ ξ) (ζ : Section E2 X) :
    h.tw.act (fun y => p1NLoc.ex ⟨u₀ y, ζ y⟩) = fun y => p1NLoc.ex ⟨u₀ y, ξ y + ζ y⟩ :=
  funext fun y => p1hiA_ex (u₀ y) (ξ y) (ζ y)

/-- `A_ξ · u₀ = ex_{u₀}(ξ)`. -/
theorem p1hi_tw_centre {ξ : Section E2 X} (h : P1hiFlat X u₀ ξ) :
    h.tw.act u₀ = fun y => p1NLoc.ex ⟨u₀ y, ξ y⟩ :=
  funext fun y => p1hiA_self (u₀ y) (ξ y)

/-- **The change of the centre is a translation of the sections**:
`A · ex_{u₀}(ξ) = (A A_{ξ'}) · ex_{u₀}(ξ - ξ')`. -/
theorem p1hi_shift (A : P1hdTw X) {ξ' : Section E2 X} (h : P1hiFlat X u₀ ξ') (ξ : Section E2 X) :
    (A.mul h.tw).act (fun y => p1NLoc.ex ⟨u₀ y, ξ y - ξ' y⟩) =
      A.act fun y => p1NLoc.ex ⟨u₀ y, ξ y⟩ := by
  rw [P1hdTw.mul_act, p1hi_tw_act h fun y => ξ y - ξ' y]
  simp only [add_sub_cancel]

end Flat

end GWMemoir
