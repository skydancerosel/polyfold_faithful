import GWMemoir.P1NodeGlue
import GWMemoir.LocAddCmpPt

/-!
# The stereographic projections of `S²` with a moving centre, in `ℝ³`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.6 (3) (p. 65)
and p. 52 (the exponential map which in a chart `ψ` reads `ψ(exp_p V) = ψ(p) + Tψ(p) V`), for
`Q = S²`.

For a unit vector `c ∈ ℝ³` the stereographic projection of `S²` from `-c` onto the plane `c^⊥` and
its inverse are, as maps of `ℝ³`,

  `σ_c(y) = 2 (y - ⟪c, y⟫ c) / (1 + ⟪c, y⟫)`  (`p1lS c y`),
  `σ_c⁻¹(w) = (4 w + (4 - |w|²) c) / (|w|² + 4)`  (`p1lSinv c w`).

Both are smooth in `(c, y)`, resp. `(c, w)`; the chart of `S²` at a point `z` (Mathlib's
stereographic chart) is `σ_z` followed by an isometry `c^⊥ ≅ ℝ²` (`p1lSinv_chartV`,
`chartV_extChartAt`).

* `inner_p1lS`, `inner_p1lSinv`, `norm_p1lSinv`: `σ_c` takes values in `c^⊥`, `σ_c⁻¹` maps `c^⊥`
  into `S² ∖ {-c}`;
* `p1lS_p1lSinv`, `p1lSinv_p1lS`: the two maps are inverse to each other;
* `p1lT c x u = dσ_c(x) u`, with values in `c^⊥` (`inner_p1lT`), and
  `dσ_c⁻¹(σ_c x) (dσ_c(x) u) = u` for `u` tangent to `S²` at `x` (**`fderiv_p1lSinv_p1lT`**);
* **`p1lG c x u = σ_c⁻¹(σ_c(x) + dσ_c(x) u)`**, the addition of the chart `σ_c`, smooth in
  `(c, x, u)` where `⟪c, x⟫ ≠ -1` (`contDiffAt_p1lG`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

/-! ## 1. The two maps -/

/-- **`σ_c`**, the stereographic projection from `-c` onto `c^⊥`, as a map of `ℝ³`. -/
def p1lS (c y : E3) : E3 := (2 / (1 + inner ℝ c y)) • (y - inner ℝ c y • c)

/-- **`σ_c⁻¹`**, as a map of `ℝ³`. -/
def p1lSinv (c w : E3) : E3 := (‖w‖ ^ 2 + 4)⁻¹ • ((4 : ℝ) • w + (4 - ‖w‖ ^ 2) • c)

/-- `σ_c` takes values in `c^⊥`. -/
theorem inner_p1lS {c : E3} (hc : ‖c‖ = 1) (y : E3) : inner ℝ c (p1lS c y) = 0 := by
  rw [p1lS, inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hc]
  ring

lemma p1l_den_pos (w : E3) : 0 < ‖w‖ ^ 2 + 4 := by positivity

/-- `⟪c, σ_c⁻¹ w⟫ = (4 - |w|²)/(|w|² + 4)` for `w ∈ c^⊥`. -/
theorem inner_p1lSinv {c w : E3} (hc : ‖c‖ = 1) (hw : inner ℝ c w = 0) :
    inner ℝ c (p1lSinv c w) = (4 - ‖w‖ ^ 2) / (‖w‖ ^ 2 + 4) := by
  rw [p1lSinv, inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right, hw,
    real_inner_self_eq_norm_sq, hc]
  field_simp
  ring

/-- `σ_c⁻¹ w ≠ -c`. -/
theorem p1lSinv_ne {c w : E3} (hc : ‖c‖ = 1) (hw : inner ℝ c w = 0) :
    1 + inner ℝ c (p1lSinv c w) ≠ 0 := by
  rw [inner_p1lSinv hc hw]
  have h := p1l_den_pos w
  have : 1 + (4 - ‖w‖ ^ 2) / (‖w‖ ^ 2 + 4) = 8 / (‖w‖ ^ 2 + 4) := by field_simp; ring
  rw [this]
  positivity

/-- `σ_c⁻¹` maps `c^⊥` into the unit sphere. -/
theorem norm_p1lSinv {c w : E3} (hc : ‖c‖ = 1) (hw : inner ℝ c w = 0) : ‖p1lSinv c w‖ = 1 := by
  have h := p1l_den_pos w
  have hw' : inner ℝ w c = 0 := by rw [real_inner_comm]; exact hw
  have h2 : ‖(4 : ℝ) • w + (4 - ‖w‖ ^ 2) • c‖ ^ 2 = (‖w‖ ^ 2 + 4) ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, hw', hc]
    simp only [Real.norm_eq_abs, mul_pow, sq_abs]
    simp only [RCLike.conj_to_real]
    ring
  have h3 : ‖(4 : ℝ) • w + (4 - ‖w‖ ^ 2) • c‖ = ‖w‖ ^ 2 + 4 := by
    rw [← abs_of_nonneg (norm_nonneg _), ← abs_of_pos h]
    exact (sq_eq_sq_iff_abs_eq_abs _ _).1 h2
  rw [p1lSinv, norm_smul, h3, norm_inv, Real.norm_eq_abs, abs_of_pos h, inv_mul_cancel₀ h.ne']

/-- **`σ_c ∘ σ_c⁻¹ = id`** on `c^⊥`. -/
theorem p1lS_p1lSinv {c w : E3} (hc : ‖c‖ = 1) (hw : inner ℝ c w = 0) :
    p1lS c (p1lSinv c w) = w := by
  have h := p1l_den_pos w
  rw [p1lS, inner_p1lSinv hc hw, p1lSinv]
  have e : 1 + (4 - ‖w‖ ^ 2) / (‖w‖ ^ 2 + 4) = 8 / (‖w‖ ^ 2 + 4) := by field_simp; ring
  rw [e]
  match_scalars <;> field_simp <;> ring

/-- `|σ_c y|² = 4 (1 - ⟪c, y⟫)/(1 + ⟪c, y⟫)` on the sphere. -/
theorem norm_sq_p1lS {c y : E3} (hc : ‖c‖ = 1) (hy : ‖y‖ = 1) (h : 1 + inner ℝ c y ≠ 0) :
    ‖p1lS c y‖ ^ 2 = 4 * (1 - inner ℝ c y) / (1 + inner ℝ c y) := by
  have h1 : ‖y - inner ℝ c y • c‖ ^ 2 = 1 - inner ℝ c y ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, inner_smul_right, real_inner_comm, hc, hy]
    simp only [Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [p1lS, norm_smul, mul_pow, h1, Real.norm_eq_abs, sq_abs]
  field_simp
  ring

/-- **`σ_c⁻¹ ∘ σ_c = id`** on `S² ∖ {-c}`. -/
theorem p1lSinv_p1lS {c y : E3} (hc : ‖c‖ = 1) (hy : ‖y‖ = 1) (h : 1 + inner ℝ c y ≠ 0) :
    p1lSinv c (p1lS c y) = y := by
  rw [p1lSinv, norm_sq_p1lS hc hy h, p1lS]
  have e1 : 4 * (1 - inner ℝ c y) / (1 + inner ℝ c y) + 4 = 8 / (1 + inner ℝ c y) := by
    field_simp; ring
  rw [e1]
  match_scalars <;> field_simp <;> ring

/-! ## 2. Smoothness -/

theorem contDiffAt_p1lS {q : E3 × E3} (h : 1 + inner ℝ q.1 q.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : E3 × E3 => p1lS q.1 q.2) q := by
  have hi : ContDiffAt ℝ ∞ (fun q : E3 × E3 => inner ℝ q.1 q.2) q :=
    contDiffAt_fst.inner ℝ contDiffAt_snd
  unfold p1lS
  exact (contDiffAt_const.div (contDiffAt_const.add hi) h).smul
    (contDiffAt_snd.sub (hi.smul contDiffAt_fst))

theorem contDiff_p1lSinv : ContDiff ℝ ∞ (fun q : E3 × E3 => p1lSinv q.1 q.2) := by
  have hn : ContDiff ℝ ∞ (fun q : E3 × E3 => ‖q.2‖ ^ 2) := contDiff_snd.norm_sq ℝ
  unfold p1lSinv
  have h4 : ContDiff ℝ ∞ (fun q : E3 × E3 => (4 : ℝ) • q.2) :=
    contDiff_snd.const_smul (4 : ℝ)
  have h5 : ContDiff ℝ ∞ (fun q : E3 × E3 => (4 - ‖q.2‖ ^ 2) • q.1) :=
    (contDiff_const.sub hn).smul contDiff_fst
  exact ((hn.add contDiff_const).inv fun q => (p1l_den_pos q.2).ne').smul (h4.add h5)

theorem differentiableAt_p1lS {c x : E3} (h : 1 + inner ℝ c x ≠ 0) :
    DifferentiableAt ℝ (p1lS c) x := by
  have h1 : ContDiffAt ℝ ∞ (fun q : E3 × E3 => p1lS q.1 q.2) (c, x) := contDiffAt_p1lS h
  have h2 : ContDiffAt ℝ ∞ (fun y : E3 => (c, y)) x := contDiffAt_const.prodMk contDiffAt_id
  exact (h1.comp x h2).differentiableAt (by simp)

theorem differentiable_p1lSinv (c : E3) : Differentiable ℝ (p1lSinv c) := by
  have h2 : ContDiff ℝ ∞ (fun y : E3 => (c, y)) := contDiff_const.prodMk contDiff_id
  exact (contDiff_p1lSinv.comp h2).differentiable (by simp)

/-! ## 3. The derivative of `σ_c` -/

/-- **`dσ_c(x) u`.** -/
def p1lT (c x u : E3) : E3 := fderiv ℝ (p1lS c) x u

/-- `dσ_c(x)` takes values in `c^⊥`. -/
theorem inner_p1lT {c x : E3} (hc : ‖c‖ = 1) (h : 1 + inner ℝ c x ≠ 0) (u : E3) :
    inner ℝ c (p1lT c x u) = 0 := by
  have hd := (differentiableAt_p1lS h).hasFDerivAt
  have h1 : HasFDerivAt (fun y => innerSL ℝ c (p1lS c y))
      ((innerSL ℝ c).comp (fderiv ℝ (p1lS c) x)) x := (innerSL ℝ c).hasFDerivAt.comp x hd
  have h2 : (fun y => innerSL ℝ c (p1lS c y)) = fun _ => (0 : ℝ) :=
    funext fun y => inner_p1lS hc y
  rw [h2] at h1
  have h3 := h1.unique (hasFDerivAt_const (0 : ℝ) x)
  have h4 := congrArg (fun T : E3 →L[ℝ] ℝ => T u) h3
  exact h4

theorem contDiffAt_p1lT {q : E3 × E3 × E3} (h : 1 + inner ℝ q.1 q.2.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : E3 × E3 × E3 => p1lT q.1 q.2.1 q.2.2) q := by
  have h1 : ContDiffAt ℝ ∞ (Function.uncurry fun (q : E3 × E3 × E3) (y : E3) => p1lS q.1 y)
      (q, q.2.1) := by
    have ha : ContDiffAt ℝ ∞ (fun r : (E3 × E3 × E3) × E3 => (r.1.1, r.2)) (q, q.2.1) :=
      (contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd
    exact ContDiffAt.comp (g := fun q : E3 × E3 => p1lS q.1 q.2)
      (f := fun r : (E3 × E3 × E3) × E3 => (r.1.1, r.2)) (q, q.2.1)
      (contDiffAt_p1lS (q := (q.1, q.2.1)) h) ha
  have h2 : ContDiffAt ℝ ∞ (fun q : E3 × E3 × E3 => q.2.1) q :=
    contDiffAt_fst.comp _ contDiffAt_snd
  have h3 := ContDiffAt.fderiv (m := ∞) h1 h2 (by simp)
  exact h3.clm_apply (contDiffAt_snd.comp _ contDiffAt_snd)

/-- **`dσ_c⁻¹(σ_c x) (dσ_c(x) u) = u`** for `u = T ι(v)` tangent to `S²` at `x ≠ -c`. -/
theorem fderiv_p1lSinv_p1lT {c : E3} (hc : ‖c‖ = 1) (x : S2) (h : 1 + inner ℝ c (x : E3) ≠ 0)
    (v : E2) :
    fderiv ℝ (p1lSinv c) (p1lS c x) (p1lT c x (incD x v)) = incD x v := by
  have hk : DifferentiableAt ℝ (p1lSinv c ∘ p1lS c) (x : E3) :=
    (differentiable_p1lSinv c _).comp _ (differentiableAt_p1lS h)
  have hι : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) x :=
    (contMDiff_coe_sphere (m := ∞) (n := 2) x).mdifferentiableAt (by simp)
  have hopen : IsOpen {y : S2 | 1 + inner ℝ c (y : E3) ≠ 0} :=
    isOpen_ne_fun (continuous_const.add (continuous_const.inner continuous_subtype_val))
      continuous_const
  have heq : ((p1lSinv c ∘ p1lS c) ∘ (Subtype.val : S2 → E3)) =ᶠ[𝓝 x] (Subtype.val : S2 → E3) := by
    filter_upwards [hopen.mem_nhds h] with y hy
    exact p1lSinv_p1lS hc (norm_eq_of_mem_sphere y) hy
  have h1 := mfderiv_comp x hk.mdifferentiableAt hι
  rw [heq.mfderiv_eq, mfderiv_eq_fderiv,
    fderiv_comp _ (differentiable_p1lSinv c _) (differentiableAt_p1lS h)] at h1
  have h2 := congrArg (fun T : E2 →L[ℝ] E3 => T v) h1
  exact h2.symm

/-! ## 4. The addition of the chart `σ_c` -/

/-- **`σ_c⁻¹(σ_c(x) + dσ_c(x) u)`.** -/
def p1lG (c x u : E3) : E3 := p1lSinv c (p1lS c x + p1lT c x u)

theorem contDiffAt_p1lG {q : E3 × E3 × E3} (h : 1 + inner ℝ q.1 q.2.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : E3 × E3 × E3 => p1lG q.1 q.2.1 q.2.2) q := by
  have h1 : ContDiffAt ℝ ∞ (fun q : E3 × E3 × E3 => p1lS q.1 q.2.1) q := by
    have ha : ContDiffAt ℝ ∞ (fun q : E3 × E3 × E3 => (q.1, q.2.1)) q :=
      contDiffAt_fst.prodMk (contDiffAt_fst.comp _ contDiffAt_snd)
    exact ContDiffAt.comp (g := fun q : E3 × E3 => p1lS q.1 q.2)
      (f := fun q : E3 × E3 × E3 => (q.1, q.2.1)) q (contDiffAt_p1lS (q := (q.1, q.2.1)) h) ha
  have h2 := h1.add (contDiffAt_p1lT h)
  exact ContDiffAt.comp (g := fun q : E3 × E3 => p1lSinv q.1 q.2)
    (f := fun q : E3 × E3 × E3 => (q.1, p1lS q.1 q.2.1 + p1lT q.1 q.2.1 q.2.2)) q
    contDiff_p1lSinv.contDiffAt (contDiffAt_fst.prodMk h2)

@[simp] lemma p1lG_zero (c x : E3) : p1lG c x 0 = p1lSinv c (p1lS c x) := by
  rw [p1lG, p1lT, map_zero, add_zero]

/-- `σ_c(x) + dσ_c(x) u ∈ c^⊥`. -/
lemma inner_p1l_arg {c x : E3} (hc : ‖c‖ = 1) (h : 1 + inner ℝ c x ≠ 0) (u : E3) :
    inner ℝ c (p1lS c x + p1lT c x u) = 0 := by
  rw [inner_add_right, inner_p1lS hc, inner_p1lT hc h, add_zero]

theorem norm_p1lG {c x : E3} (hc : ‖c‖ = 1) (h : 1 + inner ℝ c x ≠ 0) (u : E3) :
    ‖p1lG c x u‖ = 1 := norm_p1lSinv hc (inner_p1l_arg hc h u)

theorem p1lS_p1lG {c x : E3} (hc : ‖c‖ = 1) (h : 1 + inner ℝ c x ≠ 0) (u : E3) :
    p1lS c (p1lG c x u) = p1lS c x + p1lT c x u := p1lS_p1lSinv hc (inner_p1l_arg hc h u)

theorem p1lG_ne {c x : E3} (hc : ‖c‖ = 1) (h : 1 + inner ℝ c x ≠ 0) (u : E3) :
    1 + inner ℝ c (p1lG c x u) ≠ 0 := p1lSinv_ne hc (inner_p1l_arg hc h u)

/-- The derivative of `v ↦ σ_c⁻¹(σ_c(x) + dσ_c(x) T ι(v))` at `0` is `T ι`. -/
theorem hasFDerivAt_p1lG {c : E3} (hc : ‖c‖ = 1) (x : S2) (h : 1 + inner ℝ c (x : E3) ≠ 0) :
    HasFDerivAt (fun v : E2 => p1lG c x (incD x v)) (incD x) 0 := by
  have hl : HasFDerivAt (fun v : E2 => p1lS c x + p1lT c x (incD x v))
      ((fderiv ℝ (p1lS c) x).comp (incD x)) 0 :=
    (((fderiv ℝ (p1lS c) x).comp (incD x)).hasFDerivAt).const_add _
  have h0 : p1lS c x + p1lT c x (incD x 0) = p1lS c x := by
    rw [map_zero, p1lT, map_zero, add_zero]
  have hs : HasFDerivAt (p1lSinv c) (fderiv ℝ (p1lSinv c) (p1lS c x))
      (p1lS c x + p1lT c x (incD x 0)) := by
    rw [h0]; exact (differentiable_p1lSinv c _).hasFDerivAt
  have hc' := hs.comp (0 : E2) hl
  have e : (fderiv ℝ (p1lSinv c) (p1lS c x)).comp ((fderiv ℝ (p1lS c) x).comp (incD x)) =
      incD x := ContinuousLinearMap.ext fun v => fderiv_p1lSinv_p1lT hc x h v
  rw [e] at hc'
  exact hc'

/-! ## 5. The charts of `S²` -/

/-- The inverse of the chart of `S²` at `z` is `σ_z⁻¹` after the inclusion `ℝ² → z^⊥`. -/
theorem p1lSinv_chartV (z : S2) (w : E2) :
    (((extChartAt 𝓘(ℝ, E2) z).symm w : S2) : E3) = p1lSinv z (chartV z w) := by
  have h := chartInv_eq z w
  rw [chartInv, stereoInvFunAux_apply] at h
  rw [h, p1lSinv]
  have e : ((-z : S2) : E3) = -(z : E3) := rfl
  rw [e]
  match_scalars <;> ring

lemma inner_chartV_centre (z : S2) (w : E2) : inner ℝ (z : E3) (chartV z w) = 0 := by
  have h := chartV_perp z w
  have e : ((-z : S2) : E3) = -(z : E3) := rfl
  rw [e, inner_neg_right, real_inner_comm] at h
  exact neg_eq_zero.1 h

/-- **The chart of `S²` at `z` is `σ_z`**, read through the inclusion `ℝ² → z^⊥`. -/
theorem chartV_extChartAt (z : S2) {y : S2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) z).source) :
    chartV z (extChartAt 𝓘(ℝ, E2) z y) = p1lS z y := by
  have h := p1lSinv_chartV z (extChartAt 𝓘(ℝ, E2) z y)
  rw [(extChartAt 𝓘(ℝ, E2) z).left_inv hy] at h
  rw [h, p1lS_p1lSinv (norm_eq_of_mem_sphere z) (inner_chartV_centre z _)]

end GWMemoir
