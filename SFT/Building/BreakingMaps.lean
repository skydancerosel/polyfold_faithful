import SFT.Building.EllipsoidPlane
import SFT.Building.RadialCompression
import SFT.Building.NeckSphere

/-!
# A sequence of holomorphic planes which breaks: the estimates

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory* (arXiv math/0308183), Sections 4.5 and 7.3; the target is `ℝ × S³` for the ellipsoid with weights `1` and `b`, `1 < b < 2`, identified with `ℂ² ∖ 0` as in
`SFT.Building.EllipsoidPlane`.

The maps are `F_ε(w) = (w, 1 + ε^{2(2-b)} w²)`, `ε → 0`.  There are two limits: `(w, 1)`, and after the shift by `-2 log ε` the map `(w, w²)`; the second one is seen in the coordinate `ε² w`.  With the compression `c_ε` of `SFT.Building.RadialCompression`
the convergence of the points of `S³` is uniform on the two planes, also near the punctures.

* `sph_smul`, `lev_smul`: the scaling `(m z₁, m^b z₂)`.
* `brkF`, `sph_brkF_upper`, `lev_brkF_upper`: the maps, and their form in the second coordinate.
* **`brk_lower`**, **`brk_upper`**: the uniform convergence of the points of `S³`.
* `brk_lower_lev`, `brk_upper_lev`: the convergence of the levels, locally uniformly.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

namespace Ellipsoid

variable {b : ℝ}

/-! ## 1. Scaling -/

theorem smul_eq_scale {m : ℝ} (hm : 0 < m) (z : ℂ × ℂ) : ((m : ℂ) * z.1, ((m ^ b : ℝ) : ℂ) * z.2) = ((Real.exp (Real.log m) : ℂ) * z.1, (Real.exp (b * Real.log m) : ℂ) * z.2) := by
  rw [Real.exp_log hm, Real.rpow_def_of_pos hm, mul_comm b]

theorem sph_smul (hb : 1 ≤ b) {m : ℝ} (hm : 0 < m) {z : ℂ × ℂ} (hz : z ≠ 0) : sph b ((m : ℂ) * z.1, ((m ^ b : ℝ) : ℂ) * z.2) = sph b z := by
  rw [smul_eq_scale hm]; exact sph_scale hb hz _

theorem lev_smul (hb : 1 ≤ b) {m : ℝ} (hm : 0 < m) {z : ℂ × ℂ} (hz : z ≠ 0) : lev b ((m : ℂ) * z.1, ((m ^ b : ℝ) : ℂ) * z.2) = lev b z + Real.log m := by
  rw [smul_eq_scale hm]; exact lev_scale hb hz _

/-- The points agree if the two pairs differ by a scaling. -/
theorem sph_eq_of_smul (hb : 1 ≤ b) {m : ℝ} (hm : 0 < m) {z z' : ℂ × ℂ} (hz : z ≠ 0) (h1 : z'.1 = (m : ℂ) * z.1) (h2 : z'.2 = ((m ^ b : ℝ) : ℂ) * z.2) : sph b z' = sph b z := by
  rw [← sph_smul hb hm hz, ← h1, ← h2]

/-! ## 2. Uniform convergence from continuity on a compact set -/

/-- **Uniform convergence** from the convergence at the points of a compact set. -/
theorem unif_of_compact {g : ℂ × ℂ → ℝ} {z : ℝ → Circle × ℝ → ℂ × ℂ} {z₀ : Circle × ℝ → ℂ × ℂ} (h0 : Continuous z₀) (hg : ∀ θ x, 0 ≤ x → x ≤ 1 → ContinuousAt g (z₀ (θ, x)))
    (hz : ∀ θ x, 0 ≤ x → x ≤ 1 → Tendsto (fun p : ℝ × (Circle × ℝ) => z p.1 p.2) (𝓝[>] 0 ×ˢ 𝓝 (θ, x)) (𝓝 (z₀ (θ, x)))) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (θ : Circle) (x : ℝ), 0 ≤ x → x ≤ 1 → |g (z ε (θ, x)) - g (z₀ (θ, x))| ≤ η := by
  have hK : IsCompact (univ ×ˢ Icc 0 1 : Set (Circle × ℝ)) := isCompact_univ.prod isCompact_Icc
  have h1 : ∀ k ∈ (univ ×ˢ Icc 0 1 : Set (Circle × ℝ)), {p : ℝ × (Circle × ℝ) | |g (z p.1 p.2) - g (z₀ p.2)| ≤ η} ∈ 𝓝[>] (0 : ℝ) ×ˢ 𝓝 k := by
    rintro ⟨θ, x⟩ ⟨-, hx0, hx1⟩
    have hc := (hg θ x hx0 hx1).tendsto
    have h2 : Tendsto (fun p : ℝ × (Circle × ℝ) => g (z p.1 p.2) - g (z₀ p.2)) (𝓝[>] 0 ×ˢ 𝓝 (θ, x)) (𝓝 (g (z₀ (θ, x)) - g (z₀ (θ, x)))) :=
      (hc.comp (hz θ x hx0 hx1)).sub ((hc.comp (h0.tendsto (θ, x))).comp tendsto_snd)
    rw [sub_self] at h2
    have h3 := h2.abs
    rw [abs_zero] at h3
    exact (h3.eventually (gt_mem_nhds hη)).mono fun p hp => le_of_lt hp
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.1 (hK.mem_prod_nhdsSet_of_forall h1)
  filter_upwards [hU] with ε hε θ x hx0 hx1
  exact hUV (mk_mem_prod hε (subset_of_mem_nhdsSet hV ⟨mem_univ θ, hx0, hx1⟩))

/-- The points of `S³` converge uniformly if `z_ε(θ, x) → z(θ, x) ≠ 0` for `ε → 0`, locally uniformly at the points with `0 ≤ x ≤ 1`. -/
theorem unif_sph (hb : 1 ≤ b) {z : ℝ → Circle × ℝ → ℂ × ℂ} {z₀ : Circle × ℝ → ℂ × ℂ} (h0 : Continuous z₀) (hne : ∀ θ x, 0 ≤ x → x ≤ 1 → z₀ (θ, x) ≠ 0)
    (hz : ∀ θ x, 0 ≤ x → x ≤ 1 → Tendsto (fun p : ℝ × (Circle × ℝ) => z p.1 p.2) (𝓝[>] 0 ×ˢ 𝓝 (θ, x)) (𝓝 (z₀ (θ, x)))) {f : S3 → ℝ} (hf : Continuous f) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (θ : Circle) (x : ℝ), 0 ≤ x → x ≤ 1 → |f (sph b (z ε (θ, x))) - f (sph b (z₀ (θ, x)))| ≤ η :=
  unif_of_compact (g := fun z => f (sph b z)) h0 (fun θ x hx0 hx1 => hf.continuousAt.comp (contMDiffAt_sph hb (hne θ x hx0 hx1)).continuousAt) hz hη

/-- `√(x² + ε²)`. -/
def rt (ε x : ℝ) : ℝ := √(x ^ 2 + ε ^ 2)

theorem rt_pos {ε : ℝ} (hε : 0 < ε) (x : ℝ) : 0 < rt ε x := Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg x) (pow_pos hε 2))

theorem le_rt (ε x : ℝ) : ε ≤ rt ε x := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg x])

theorem rt_zero {x : ℝ} (hx : 0 ≤ x) : rt 0 x = x := by rw [rt]; simp [Real.sqrt_sq hx]

theorem continuous_rt : Continuous fun p : ℝ × ℝ => rt p.1 p.2 := by unfold rt; fun_prop

/-- `ε^{2c} (x² + ε²)^{-c/2} → 0`. -/
theorem tendsto_small {c : ℝ} (hc : 0 < c) {ι : Type*} {l : Filter ι} {ε x : ι → ℝ} (hε : Tendsto ε l (𝓝[>] 0)) :
    Tendsto (fun i => ε i ^ (2 * c) * rt (ε i) (x i) ^ (-c)) l (𝓝 0) := by
  have h1 : Tendsto (fun i => ε i ^ c) l (𝓝 0) := by
    have h2 := ((Real.continuous_rpow_const hc.le).tendsto 0).comp (hε.mono_right nhdsWithin_le_nhds)
    rwa [Real.zero_rpow hc.ne'] at h2
  have hpos : ∀ᶠ i in l, 0 < ε i := hε.eventually self_mem_nhdsWithin
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [hpos] with i hi
    have := rt_pos hi (x i); positivity
  · filter_upwards [hpos] with i hi
    have h2 := rt_pos hi (x i)
    have h3 : rt (ε i) (x i) ^ (-c) ≤ ε i ^ (-c) := Real.rpow_le_rpow_of_nonpos hi (le_rt _ _) (by linarith)
    calc ε i ^ (2 * c) * rt (ε i) (x i) ^ (-c) ≤ ε i ^ (2 * c) * ε i ^ (-c) := by gcongr
      _ = ε i ^ c := by rw [← Real.rpow_add hi]; congr 1; ring

theorem exists_circle (w : ℂ) : ∃ θ : Circle, w = (‖w‖ : ℂ) * θ := by
  by_cases h : w = 0
  · exact ⟨1, by simp [h]⟩
  · exact ⟨RawSides.cdir w, (RawSides.cdir_mul h).symm⟩

/-! ## 3. The maps -/

/-- `F_ε(w) = (w, 1 + ε^{2(2-b)} w²)`. -/
def brkF (b ε : ℝ) (w : ℂ) : ℂ × ℂ := (w, 1 + ((ε ^ (2 * (2 - b)) : ℝ) : ℂ) * w ^ 2)

/-- The same map in the coordinate of the upper floor: `(w, w² + ε^{2b})`. -/
def brkF' (b ε : ℝ) (w : ℂ) : ℂ × ℂ := (w, w ^ 2 + ((ε ^ (2 * b) : ℝ) : ℂ))

theorem brkF_ne {ε : ℝ} (w : ℂ) : brkF b ε w ≠ 0 := fun h => by
  have h1 : w = 0 := congrArg Prod.fst h
  have h2 : 1 + ((ε ^ (2 * (2 - b)) : ℝ) : ℂ) * w ^ 2 = 0 := congrArg Prod.snd h
  rw [h1] at h2; simp at h2

theorem brkF'_ne {ε : ℝ} {w : ℂ} (hw : w ≠ 0) : brkF' b ε w ≠ 0 := fun h => hw (congrArg Prod.fst h)

theorem brkF_eq {ε : ℝ} (hε : 0 < ε) (w : ℂ) : brkF b ε (((ε ^ (-2 : ℝ) : ℝ) : ℂ) * w) =
    (((ε ^ (-2 : ℝ) : ℝ) : ℂ) * (brkF' b ε w).1, (((ε ^ (-2 : ℝ)) ^ b : ℝ) : ℂ) * (brkF' b ε w).2) := by
  refine Prod.ext rfl ?_
  change 1 + ((ε ^ (2 * (2 - b)) : ℝ) : ℂ) * (((ε ^ (-2 : ℝ) : ℝ) : ℂ) * w) ^ 2 = (((ε ^ (-2 : ℝ)) ^ b : ℝ) : ℂ) * (w ^ 2 + ((ε ^ (2 * b) : ℝ) : ℂ))
  have h1 : (ε ^ (-2 : ℝ)) ^ b * ε ^ (2 * b) = 1 := by rw [← Real.rpow_mul hε.le, ← Real.rpow_add hε]; simp
  have h2 : ε ^ (2 * (2 - b)) * (ε ^ (-2 : ℝ)) ^ 2 = (ε ^ (-2 : ℝ)) ^ b := by
    rw [← Real.rpow_mul hε.le, ← Real.rpow_natCast, ← Real.rpow_mul hε.le, ← Real.rpow_add hε]; congr 1; push_cast; ring
  have h1' : (((ε ^ (-2 : ℝ)) ^ b : ℝ) : ℂ) * ((ε ^ (2 * b) : ℝ) : ℂ) = 1 := by exact_mod_cast h1
  have h2' : ((ε ^ (2 * (2 - b)) : ℝ) : ℂ) * ((ε ^ (-2 : ℝ) : ℝ) : ℂ) ^ 2 = (((ε ^ (-2 : ℝ)) ^ b : ℝ) : ℂ) := by exact_mod_cast h2
  linear_combination w ^ 2 * h2' - h1'

theorem sph_brkF_upper (hb : 1 ≤ b) {ε : ℝ} (hε : 0 < ε) {w : ℂ} (hw : w ≠ 0) : sph b (brkF b ε (((ε ^ (-2 : ℝ) : ℝ) : ℂ) * w)) = sph b (brkF' b ε w) := by
  rw [brkF_eq hε]; exact sph_smul hb (Real.rpow_pos_of_pos hε _) (brkF'_ne hw)

theorem lev_brkF_upper (hb : 1 ≤ b) {ε : ℝ} (hε : 0 < ε) {w : ℂ} (hw : w ≠ 0) : lev b (brkF b ε (((ε ^ (-2 : ℝ) : ℝ) : ℂ) * w)) = lev b (brkF' b ε w) + -2 * Real.log ε := by
  rw [brkF_eq hε, ← Real.log_rpow hε]; exact lev_smul hb (Real.rpow_pos_of_pos hε _) (brkF'_ne hw)

/-! ## 4. Uniform convergence of the points of the sphere -/

theorem tendsto_ofReal {ι : Type*} {l : Filter ι} {f : ι → ℝ} {a : ℝ} (h : Tendsto f l (𝓝 a)) : Tendsto (fun i => (f i : ℂ)) l (𝓝 (a : ℂ)) := (Complex.continuous_ofReal.tendsto a).comp h

section Filt

variable {θ : Circle} {x : ℝ}

theorem tε : Tendsto (fun p : ℝ × (Circle × ℝ) => p.1) (𝓝[>] 0 ×ˢ 𝓝 (θ, x)) (𝓝 0) := tendsto_fst.mono_right nhdsWithin_le_nhds
theorem tθ : Tendsto (fun p : ℝ × (Circle × ℝ) => (p.2.1 : ℂ)) (𝓝[>] 0 ×ˢ 𝓝 (θ, x)) (𝓝 (θ : ℂ)) := ((continuous_subtype_val.comp continuous_fst).tendsto (θ, x)).comp tendsto_snd
theorem tx : Tendsto (fun p : ℝ × (Circle × ℝ) => p.2.2) (𝓝[>] 0 ×ˢ 𝓝 (θ, x)) (𝓝 x) := (continuous_snd.tendsto (θ, x)).comp tendsto_snd

theorem trt (hx : 0 ≤ x) : Tendsto (fun p : ℝ × (Circle × ℝ) => rt p.1 p.2.2) (𝓝[>] 0 ×ˢ 𝓝 (θ, x)) (𝓝 x) := by
  have h := (continuous_rt.tendsto (0, x)).comp (tε.prodMk_nhds (tx (θ := θ) (x := x)))
  rwa [rt_zero hx] at h

/-- `x / √(1 + ε² x²)`. -/
theorem tq : Tendsto (fun p : ℝ × (Circle × ℝ) => p.2.2 / √(1 + p.1 ^ 2 * p.2.2 ^ 2)) (𝓝[>] 0 ×ˢ 𝓝 (θ, x)) (𝓝 x) := by
  have h1 : Continuous fun p : ℝ × ℝ => p.2 / √(1 + p.1 ^ 2 * p.2 ^ 2) := by
    refine continuous_snd.div (by fun_prop) fun p => (Real.sqrt_pos.2 (by positivity)).ne'
  have h : Tendsto (fun p : ℝ × (Circle × ℝ) => p.2.2 / √(1 + p.1 ^ 2 * p.2.2 ^ 2)) (𝓝[>] 0 ×ˢ 𝓝 (θ, x)) (𝓝 (x / √(1 + 0 ^ 2 * x ^ 2))) :=
    (h1.tendsto (0, x)).comp (tε.prodMk_nhds (tx (θ := θ) (x := x)))
  rwa [show x / √(1 + 0 ^ 2 * x ^ 2) = x by simp] at h

end Filt

theorem circle_ne (θ : Circle) : (θ : ℂ) ≠ 0 := Circle.coe_ne_zero θ

/-- **The lower floor.** -/
theorem brk_lower (hb : 1 ≤ b) (hb2 : b < 2) {f : S3 → ℝ} (hf : Continuous f) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ w : ℂ, |f (sph b (brkF b ε (cmpr ε w))) - f (sph b (w, 1))| ≤ η := by
  have hc : 0 < 2 - b := by linarith
  -- `|w| ≤ 1`
  have h1 := unif_sph hb (z := fun ε p => brkF b ε (((p.2 / √(1 + ε ^ 2 * p.2 ^ 2) : ℝ) : ℂ) * p.1)) (z₀ := fun p => ((p.2 : ℂ) * p.1, 1)) (by fun_prop)
    (fun θ x _ _ h => one_ne_zero (congrArg Prod.snd h)) (fun θ x hx0 _ => by
      have a1 := (tendsto_ofReal (tq (θ := θ) (x := x))).mul (tθ (θ := θ) (x := x))
      have a2 : Tendsto (fun p : ℝ × (Circle × ℝ) => p.1 ^ (2 * (2 - b))) (𝓝[>] 0 ×ˢ 𝓝 (θ, x)) (𝓝 0) := by
        have h2 := ((Real.continuous_rpow_const (by linarith : 0 ≤ 2 * (2 - b))).tendsto 0).comp (tε (θ := θ) (x := x))
        rwa [Real.zero_rpow (by linarith)] at h2
      have a3 := tendsto_const_nhds (x := (1 : ℂ)).add ((tendsto_ofReal a2).mul (a1.pow 2))
      rw [Complex.ofReal_zero, zero_mul, add_zero] at a3
      exact a1.prodMk_nhds a3) hf hη
  -- `|w| ≥ 1`, `x = 1 / |w|`
  have h2 := unif_sph hb (z := fun ε p => ((p.1 : ℂ), ((rt ε p.2 ^ b : ℝ) : ℂ) + ((ε ^ (2 * (2 - b)) * rt ε p.2 ^ (-(2 - b)) : ℝ) : ℂ) * (p.1 : ℂ) ^ 2)) (z₀ := fun p => ((p.1 : ℂ), ((p.2 ^ b : ℝ) : ℂ)))
    ((continuous_subtype_val.comp continuous_fst).prodMk (Complex.continuous_ofReal.comp ((Real.continuous_rpow_const (by linarith)).comp continuous_snd)))
    (fun θ x _ _ h => circle_ne θ (congrArg Prod.fst h)) (fun θ x hx0 _ => by
      have a1 := tendsto_ofReal (((Real.continuous_rpow_const (by linarith : 0 ≤ b)).tendsto x).comp (trt (θ := θ) hx0))
      have a2 := (tendsto_ofReal (tendsto_small hc (x := fun p : ℝ × (Circle × ℝ) => p.2.2) (tendsto_fst (f := 𝓝[>] (0 : ℝ)) (g := 𝓝 (θ, x))))).mul ((tθ (θ := θ) (x := x)).pow 2)
      rw [Complex.ofReal_zero, zero_mul] at a2
      have a3 := a1.add a2
      rw [add_zero] at a3
      exact tθ.prodMk_nhds a3) hf hη
  filter_upwards [h1, h2, self_mem_nhdsWithin] with ε e1 e2 hε w
  have hε : 0 < ε := hε
  obtain ⟨θ, hθ⟩ := exists_circle w
  rcases le_total ‖w‖ 1 with hw | hw
  · have h3 := e1 θ ‖w‖ (norm_nonneg w) hw
    beta_reduce at h3
    rw [← cmpr_mul ε (norm_nonneg w), ← hθ] at h3
    exact h3
  · have hw0 : 0 < ‖w‖ := by linarith
    have h3 := e2 θ ‖w‖⁻¹ (by positivity) (inv_le_one_of_one_le₀ hw)
    have m0 := rt_pos hε ‖w‖⁻¹
    have a1 : cmpr ε w = ((rt ε ‖w‖⁻¹)⁻¹ : ℝ) * (θ : ℂ) := by
      rw [hθ, cmpr_mul ε (norm_nonneg w), ← hθ]
      congr 2
      have : √(1 + ε ^ 2 * ‖w‖ ^ 2) = ‖w‖ * rt ε ‖w‖⁻¹ := by
        rw [rt, ← Real.sqrt_sq hw0.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hw0.le]; congr 1; field_simp
      rw [this]; field_simp
    have a2 : sph b (brkF b ε (cmpr ε w)) = sph b ((θ : ℂ), ((rt ε ‖w‖⁻¹ ^ b : ℝ) : ℂ) + ((ε ^ (2 * (2 - b)) * rt ε ‖w‖⁻¹ ^ (-(2 - b)) : ℝ) : ℂ) * (θ : ℂ) ^ 2) := by
      refine (sph_eq_of_smul hb m0 (brkF_ne _) ?_ ?_).symm
      · rw [a1]; change (θ : ℂ) = _ * (_ * _)
        have : (rt ε ‖w‖⁻¹ : ℂ) ≠ 0 := by exact_mod_cast m0.ne'
        rw [Complex.ofReal_inv, mul_inv_cancel_left₀ this]
      · rw [a1]
        change _ = _ * (1 + _ * (_ * _) ^ 2)
        have h4 : rt ε ‖w‖⁻¹ ^ (-(2 - b)) = rt ε ‖w‖⁻¹ ^ b * ((rt ε ‖w‖⁻¹)⁻¹) ^ 2 := by
          rw [show -(2 - b) = b - 2 by ring, Real.rpow_sub m0, Real.rpow_two]; field_simp
        rw [h4]; push_cast; ring
    have a3 : sph b (w, 1) = sph b ((θ : ℂ), ((‖w‖⁻¹ ^ b : ℝ) : ℂ)) := by
      refine (sph_eq_of_smul hb (inv_pos.2 hw0) (fun h => one_ne_zero (congrArg Prod.snd h)) ?_ (mul_one _).symm).symm
      change (θ : ℂ) = _ * w
      have : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hw0.ne'
      have h5 : (‖w‖ : ℂ)⁻¹ * w = θ := by
        nth_rewrite 2 [hθ]; exact inv_mul_cancel_left₀ this _
      rw [Complex.ofReal_inv, h5]
    rw [a2, a3]; exact h3

/-- **The upper floor**, in the coordinate `v = 1 / w`. -/
theorem brk_upper (hb : 1 ≤ b) (hb2 : b < 2) {f : S3 → ℝ} (hf : Continuous f) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ v : ℂ, v ≠ 0 → |f (sph b (brkF' b ε (cmpr ε v)⁻¹)) - f (sph b (v⁻¹, v⁻¹ ^ 2))| ≤ η := by
  have hc : 0 < 2 - b := by linarith
  have hb0 : 0 < b := by linarith
  -- `|v| ≤ 1`, `v = x θ⁻¹`
  have hd : 0 < 2 / b - 1 := by rw [sub_pos, lt_div_iff₀ hb0]; linarith
  have h1 := unif_sph hb (z := fun ε p => ((((p.2 / √(1 + ε ^ 2 * p.2 ^ 2)) ^ (2 / b - 1) : ℝ) : ℂ) * p.1, (p.1 : ℂ) ^ 2 + ((ε ^ (2 * b) * (p.2 / √(1 + ε ^ 2 * p.2 ^ 2)) ^ 2 : ℝ) : ℂ)))
    (z₀ := fun p => (((p.2 ^ (2 / b - 1) : ℝ) : ℂ) * p.1, (p.1 : ℂ) ^ 2))
    (((Complex.continuous_ofReal.comp ((Real.continuous_rpow_const hd.le).comp continuous_snd)).mul (continuous_subtype_val.comp continuous_fst)).prodMk (Continuous.pow (f := fun p : Circle × ℝ => (p.1 : ℂ)) (continuous_subtype_val.comp continuous_fst) 2))
    (fun θ x _ _ h => pow_ne_zero 2 (circle_ne θ) (congrArg Prod.snd h)) (fun θ x hx0 _ => by
      have a1 := (tendsto_ofReal (((Real.continuous_rpow_const hd.le).tendsto x).comp (tq (θ := θ) (x := x)))).mul (tθ (θ := θ) (x := x))
      have a2 : Tendsto (fun p : ℝ × (Circle × ℝ) => p.1 ^ (2 * b)) (𝓝[>] 0 ×ˢ 𝓝 (θ, x)) (𝓝 0) := by
        have h2 := ((Real.continuous_rpow_const (by linarith : 0 ≤ 2 * b)).tendsto 0).comp (tε (θ := θ) (x := x))
        rwa [Real.zero_rpow (by linarith)] at h2
      have a3 := ((tθ (θ := θ) (x := x)).pow 2).add (tendsto_ofReal (a2.mul ((tq (θ := θ) (x := x)).pow 2)))
      rw [zero_mul, Complex.ofReal_zero, add_zero] at a3
      exact a1.prodMk_nhds a3) hf hη
  -- `|v| ≥ 1`, `x = 1 / |v|`
  have h2 := unif_sph hb (z := fun ε p => ((p.1 : ℂ), ((rt ε p.2 ^ (2 - b) : ℝ) : ℂ) * (p.1 : ℂ) ^ 2 + ((ε ^ (2 * b) * rt ε p.2 ^ (-b) : ℝ) : ℂ))) (z₀ := fun p => ((p.1 : ℂ), ((p.2 ^ (2 - b) : ℝ) : ℂ) * (p.1 : ℂ) ^ 2))
    ((continuous_subtype_val.comp continuous_fst).prodMk ((Complex.continuous_ofReal.comp ((Real.continuous_rpow_const hc.le).comp continuous_snd)).mul (Continuous.pow (f := fun p : Circle × ℝ => (p.1 : ℂ)) (continuous_subtype_val.comp continuous_fst) 2)))
    (fun θ x _ _ h => circle_ne θ (congrArg Prod.fst h)) (fun θ x hx0 _ => by
      have a1 := (tendsto_ofReal (((Real.continuous_rpow_const hc.le).tendsto x).comp (trt (θ := θ) hx0))).mul ((tθ (θ := θ) (x := x)).pow 2)
      have a2 := tendsto_ofReal (tendsto_small hb0 (x := fun p : ℝ × (Circle × ℝ) => p.2.2) (tendsto_fst (f := 𝓝[>] (0 : ℝ)) (g := 𝓝 (θ, x))))
      have a3 := a1.add a2
      rw [Complex.ofReal_zero, add_zero] at a3
      exact tθ.prodMk_nhds a3) hf hη
  filter_upwards [h1, h2, self_mem_nhdsWithin] with ε e1 e2 hε v hv
  have hε : 0 < ε := hε
  obtain ⟨θ', hθ'⟩ := exists_circle v
  obtain ⟨θ, rfl⟩ : ∃ θ : Circle, θ⁻¹ = θ' := ⟨θ'⁻¹, inv_inv _⟩
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hθc := circle_ne θ
  have hvi : v⁻¹ = ((‖v‖⁻¹ : ℝ) : ℂ) * θ := by
    conv_lhs => rw [hθ']
    rw [Circle.coe_inv, mul_inv, inv_inv]; push_cast; rfl
  have hlim : ((v⁻¹, v⁻¹ ^ 2) : ℂ × ℂ) ≠ 0 := fun h => inv_ne_zero hv (congrArg Prod.fst h)
  rcases le_total ‖v‖ 1 with hw | hw
  · have h3 := e1 θ ‖v‖ hv0.le hw
    beta_reduce at h3
    set m := ‖v‖ / √(1 + ε ^ 2 * ‖v‖ ^ 2) with hm
    have m0 : 0 < m := div_pos hv0 (Real.sqrt_pos.2 (by positivity))
    have a1 : (cmpr ε v)⁻¹ = ((m⁻¹ : ℝ) : ℂ) * θ := by
      conv_lhs => rw [hθ', cmpr_mul ε (norm_nonneg v), ← hm]
      rw [Circle.coe_inv, mul_inv, inv_inv]; push_cast; rfl
    have key : ∀ (m : ℝ), 0 < m → ∀ e : ℂ, sph b (((m⁻¹ : ℝ) : ℂ) * θ, (((m⁻¹ : ℝ) : ℂ) * θ) ^ 2 + e) = sph b (((m ^ (2 / b - 1) : ℝ) : ℂ) * θ, (θ : ℂ) ^ 2 + e * ((m ^ 2 : ℝ) : ℂ)) := fun m m0 e => by
      have mc : (m : ℂ) ≠ 0 := by exact_mod_cast m0.ne'
      refine (sph_eq_of_smul hb (Real.rpow_pos_of_pos m0 (2 / b)) (fun h => ?_) ?_ ?_).symm
      · exact mul_ne_zero (by exact_mod_cast (inv_pos.2 m0).ne') hθc (congrArg Prod.fst h)
      · change _ = _ * (_ * _)
        rw [Real.rpow_sub m0, Real.rpow_one]; push_cast; ring
      · change _ = _ * (_ ^ 2 + e)
        rw [← Real.rpow_mul m0.le, div_mul_cancel₀ _ hb0.ne', Real.rpow_two]
        push_cast; field_simp
    have a2 : sph b (brkF' b ε (cmpr ε v)⁻¹) = _ := (congrArg (fun w => sph b (brkF' b ε w)) a1).trans (key m m0 _)
    have a3 := key ‖v‖ hv0 0
    rw [add_zero, zero_mul, add_zero, ← hvi] at a3
    rw [a2, a3]
    push_cast at h3 ⊢; exact h3
  · have h3 := e2 θ ‖v‖⁻¹ (by positivity) (inv_le_one_of_one_le₀ hw)
    beta_reduce at h3
    have m0 := rt_pos hε ‖v‖⁻¹
    set m := rt ε ‖v‖⁻¹ with hm
    have a1 : (cmpr ε v)⁻¹ = (m : ℂ) * θ := by
      have : √(1 + ε ^ 2 * ‖v‖ ^ 2) = ‖v‖ * m := by
        rw [hm, rt, ← Real.sqrt_sq hv0.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hv0.le]; congr 1; field_simp
      conv_lhs => rw [hθ', cmpr_mul ε (norm_nonneg v), this]
      have h1 : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast hv0.ne'
      rw [Circle.coe_inv, mul_inv, inv_inv]; push_cast; field_simp
    have key : ∀ (m : ℝ), 0 < m → ∀ e : ℂ, sph b ((m : ℂ) * θ, ((m : ℂ) * θ) ^ 2 + e) = sph b ((θ : ℂ), ((m ^ (2 - b) : ℝ) : ℂ) * (θ : ℂ) ^ 2 + e * ((m ^ (-b) : ℝ) : ℂ)) := fun m m0 e => by
      have mc : (m : ℂ) ≠ 0 := by exact_mod_cast m0.ne'
      refine (sph_eq_of_smul hb (inv_pos.2 m0) (fun h => mul_ne_zero mc hθc (congrArg Prod.fst h)) ?_ ?_).symm
      · change _ = _ * (_ * _)
        push_cast; field_simp
      · change _ = _ * (_ ^ 2 + e)
        rw [Real.rpow_sub m0, Real.inv_rpow m0.le, Real.rpow_neg m0.le, Real.rpow_two]
        push_cast; ring
    have a2 : sph b (brkF' b ε (cmpr ε v)⁻¹) = _ := (congrArg (fun w => sph b (brkF' b ε w)) a1).trans (key m m0 _)
    have a3 := key ‖v‖⁻¹ (inv_pos.2 hv0) 0
    rw [add_zero, zero_mul, add_zero, ← hvi] at a3
    rw [a2, a3]
    push_cast at h3 ⊢; exact h3

/-! ## 5. The levels -/

theorem brk_lower_lev (hb : 1 ≤ b) (hb2 : b < 2) {ι : Type*} {l : Filter ι} {ε : ι → ℝ} (hε : Tendsto ε l (𝓝 0)) (w : ℂ) :
    Tendsto (fun p : ι × ℂ => lev b (brkF b (ε p.1) (cmpr (ε p.1) p.2))) (l ×ˢ 𝓝 w) (𝓝 (lev b (w, 1))) := by
  have a1 := tendsto_cmpr hε w
  have a2 : Tendsto (fun p : ι × ℂ => ε p.1 ^ (2 * (2 - b))) (l ×ˢ 𝓝 w) (𝓝 0) := by
    have h2 := ((Real.continuous_rpow_const (by linarith : 0 ≤ 2 * (2 - b))).tendsto 0).comp (hε.comp (tendsto_fst (g := 𝓝 w)))
    rwa [Real.zero_rpow (by linarith)] at h2
  have a3 := tendsto_const_nhds (x := (1 : ℂ)).add ((tendsto_ofReal a2).mul (a1.pow 2))
  rw [Complex.ofReal_zero, zero_mul, add_zero] at a3
  exact (contDiffAt_lev hb (z := (w, 1)) fun h => one_ne_zero (congrArg Prod.snd h)).continuousAt.tendsto.comp (a1.prodMk_nhds a3)

theorem brk_upper_lev (hb : 1 ≤ b) {ι : Type*} {l : Filter ι} {ε : ι → ℝ} (hε : Tendsto ε l (𝓝 0)) {v : ℂ} (hv : v ≠ 0) :
    Tendsto (fun p : ι × ℂ => lev b (brkF' b (ε p.1) (cmpr (ε p.1) p.2)⁻¹)) (l ×ˢ 𝓝 v) (𝓝 (lev b (v⁻¹, v⁻¹ ^ 2))) := by
  have a1 := (tendsto_cmpr hε v).inv₀ hv
  have a2 : Tendsto (fun p : ι × ℂ => ε p.1 ^ (2 * b)) (l ×ˢ 𝓝 v) (𝓝 0) := by
    have h2 := ((Real.continuous_rpow_const (by linarith : 0 ≤ 2 * b)).tendsto 0).comp (hε.comp (tendsto_fst (g := 𝓝 v)))
    rwa [Real.zero_rpow (by linarith)] at h2
  have a3 := (a1.pow 2).add (tendsto_ofReal a2)
  rw [Complex.ofReal_zero, add_zero] at a3
  exact (contDiffAt_lev hb (z := (v⁻¹, v⁻¹ ^ 2)) fun h => inv_ne_zero hv (congrArg Prod.fst h)).continuousAt.tendsto.comp (a1.prodMk_nhds a3)

end Ellipsoid

end SFT
