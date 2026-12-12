import GWMemoir.P1NGluReg
import GWMemoir.P1NAreaCol
import GWMemoir.P1SmArea
import GWMemoir.Torus4ZR1

/-!
# The area of the glued maps of a ghost-bubble chart of `Z_{0,3}(ℙ¹)`, over `a ≠ 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.4 (p. 4: the
condition `∫_C u*ω ≥ 0` on every domain component) and §3.1 (Definition 3.9, p. 70), for
Theorem 1.12 with genus `0`, three marked points and `Q = ℙ¹ = S²`.  This file proves the field
`P1NAreaSa` of the object `p1NObjSa`: the map

  `w = p1NMapSa L c β a η = M_c ∘ ⊕_a exp_{u₀}(η) ∘ Ψ_a⁻¹ : S_a → S²`

has area `≥ 0` on `S_a`, for sections `η` which are small in `C¹` on a disc around the point
`-e₂` of the main sphere (the antipode of the node) and miss `-e₂` outside a smaller disc.

## The comparison map

Let `ψ` be the chart of `S²` at `-e₂`, `W = exp_{u₀}(η)` on the main sphere, `V = ψ ∘ W ∘ ψ⁻¹`
its reading, and `θ` a cut-off with `θ = 0` on `‖x‖ ≤ r₁` and `θ = 1` on `‖x‖ ≥ r₂`
(`P1NGluCut`).  The comparison map is

  `Ĝ = ψ⁻¹ ∘ (V + θ (id - V)) ∘ ψ` on `S² ∖ {e₂}`, `Ĝ(e₂) = e₂`  (`p1ngHat`).

It is `W` on the disc `‖ψ‖ ≤ r₁` and the identity on `‖ψ‖ ≥ r₂` and at `e₂`; it is `C¹`
(`p1ngHat_contMDiff`); it does not depend on `a`.  If `‖V - id‖ ≤ ε` and `‖DV - 1‖ ≤ ε` on
`‖x‖ ≤ r₂` (`P1NGluFar`) and `ε (1 + ‖Dθ‖) ≤ ρ₀(r₂)`, then `ω(dĜ v, dĜ (j v)) ≥ 0` at every
point (`p1ngHat_pos`); `ρ₀(r₂) = p1ngRho r₂` is the radius of `p1na_col_exists_rho` for the
identity on the disc `‖ψ‖ ≤ r₂`.

## The area

`ŵ = M_c ∘ Ĝ ∘ Ψ_a⁻¹` is `C¹` on `S_a` with `ω(dŵ v, dŵ (j v)) ≥ 0`, because `M_c` and
`Ψ_a⁻¹ = M_{c(a)}⁻¹` are holomorphic, so `∫ ŵ*ω ≥ 0` (`p1na_area_nonneg_on`).  The maps `w` and
`ŵ` agree on `Ψ_a({‖ψ‖ < r₁})`, both are `C¹`, and on `Ψ_a({‖ψ‖ > r₀} ∪ {e₂})` both miss the
point `M_c(-e₂)`, so they lie there in the chart of `S²` at `-M_c(-e₂)`.  Hence
`∫ w*ω = ∫ ŵ*ω` by `p1na_area_eq_of_chart`.

* `p1ngA_norm_chart`, `p1ngA_norm_mul`: the norms of the charts of `S²` at `v` and at `±e₂`;
* `P1NGluCut`, `p1ngA_exists_cut`: the cut-offs;
* `p1ngRho`, `p1ngRho_pos`, `p1ngRho_spec`: the radius `ρ₀(r₂)`;
* `P1NGluFar W r₀ r₂ ε`: the hypothesis on `W`; it holds for `W = id` (`p1NGluFar_id`);
* `p1ngHat`, `p1ngHat_contMDiff`, **`p1ngHat_pos`**: the comparison map;
* **`p1NGlu_areaSa`**: `P1NAreaSa a (p1NMapSa L c β a η)`.

## The thresholds

`2 e^{-πR} < ρ` (`R = glLength a`, `ρ` the radius of `P1NAffine`), `0 ≤ ε < r₀ < r₁ ≤ r₂`,
`r₁ ≤ 2` and `ε (1 + L_θ) ≤ p1ngRho r₂`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-! ## 1. The charts of `S²` -/

/-- `1 + ⟨v, y⟩ > 0` for `y ≠ -v` on `S²`. -/
lemma p1ngA_inner_pos {v y : S2} (hy : y ≠ -v) : 0 < 1 + inner ℝ (v : E3) (y : E3) := by
  have h : ‖(y : E3) + (v : E3)‖ ^ 2 = 2 + 2 * inner ℝ (v : E3) (y : E3) := by
    rw [norm_add_sq_real, norm_eq_of_mem_sphere y, norm_eq_of_mem_sphere v, real_inner_comm]
    ring
  have hne : (y : E3) + (v : E3) ≠ 0 := fun h0 => hy (Subtype.ext (by
    rw [coe_neg_sphere]; exact eq_neg_of_add_eq_zero_left h0))
  have := pow_pos (norm_pos_iff.2 hne) 2
  linarith

/-- **The norm of the chart of `S²` at `v`**: `‖φ_v(y)‖ (1 + t) = 2 √(1 - t²)`,
`t = ⟨v, y⟩`. -/
lemma p1ngA_norm_chart (v : S2) {y : S2} (hy : y ≠ -v) :
    ‖extChartAt 𝓘(ℝ, E2) v y‖ * (1 + inner ℝ (v : E3) (y : E3)) =
      2 * Real.sqrt (1 - inner ℝ (v : E3) (y : E3) ^ 2) := by
  have hpos := p1ngA_inner_pos hy
  set t := inner ℝ (v : E3) (y : E3) with ht
  have hin : inner ℝ ((-v : S2) : E3) (y : E3) = -t := by
    rw [coe_neg_sphere, inner_neg_left]
  have hv : ‖((-v : S2) : E3)‖ = 1 := norm_eq_of_mem_sphere _
  rw [extChartAt_coe]
  change ‖(OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2
    (ne_zero_of_mem_unit_sphere (-v))).repr (stereographic hv y)‖ * _ = _
  rw [LinearIsometryEquiv.norm_map, stereographic_apply, hin, norm_smul]
  have hp := Submodule.norm_sq_eq_add_norm_sq_projection (y : E3)
    (Submodule.span ℝ {((-v : S2) : E3)})
  have hpr : ‖(Submodule.span ℝ {((-v : S2) : E3)}).orthogonalProjectionOnto (y : E3)‖ = |t| := by
    have h := Submodule.starProjection_unit_singleton ℝ hv (y : E3)
    rw [Submodule.starProjection_apply] at h
    rw [show ‖(Submodule.span ℝ {((-v : S2) : E3)}).orthogonalProjectionOnto (y : E3)‖ =
      ‖(((Submodule.span ℝ {((-v : S2) : E3)}).orthogonalProjectionOnto (y : E3) : _) : E3)‖
      from rfl, h, hin, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_neg]
  rw [hpr, norm_eq_of_mem_sphere y, sq_abs] at hp
  have hP : ‖(Submodule.span ℝ {((-v : S2) : E3)})ᗮ.orthogonalProjectionOnto (y : E3)‖ =
      Real.sqrt (1 - t ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    congr 1
    linarith
  rw [hP, sub_neg_eq_add, Real.norm_eq_abs, abs_of_pos (by positivity)]
  field_simp

/-- The source of the chart of `S²` at `v` is `S² ∖ {-v}`. -/
lemma p1ngA_source (v : S2) : (extChartAt 𝓘(ℝ, E2) v).source = {-v}ᶜ := by
  rw [extChartAt_source]
  change (stereographic' 2 (-v)).source = _
  rw [stereographic'_source]

lemma p1ngA_inner_pt2 (y : S2) : inner ℝ ((pt 2 : S2) : E3) (y : E3) = (y : E3) 2 := by
  simp [pt, inner_E3]

lemma p1ngA_inner_neg_pt2 (y : S2) :
    inner ℝ ((-(pt 2 : S2) : S2) : E3) (y : E3) = -(y : E3) 2 := by
  simp [pt, inner_E3]

/-- **`‖φ(y)‖ ‖ψ(y)‖ = 4`** for the charts `φ`, `ψ` of `S²` at `e₂`, `-e₂`. -/
lemma p1ngA_norm_mul {y : S2} (hy : y ≠ pt 2) (hy' : y ≠ -pt 2) :
    ‖extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y‖ * ‖extChartAt 𝓘(ℝ, E2) (-(pt 2 : S2)) y‖ = 4 := by
  have hyn : y ≠ -(-(pt 2 : S2)) := by rwa [neg_neg]
  have h1 := p1ngA_norm_chart (pt 2 : S2) hy'
  have h2 := p1ngA_norm_chart (-(pt 2 : S2)) hyn
  have p1 := p1ngA_inner_pos hy'
  have p2 := p1ngA_inner_pos hyn
  rw [p1ngA_inner_pt2] at h1 p1
  rw [p1ngA_inner_neg_pt2] at h2 p2
  rw [neg_sq] at h2
  have hs : 0 ≤ 1 - (y : E3) 2 ^ 2 := by nlinarith
  have hsq := Real.mul_self_sqrt hs
  have hpp : 0 < (1 + (y : E3) 2) * (1 + -(y : E3) 2) := mul_pos p1 p2
  have key : ‖extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y‖ * ‖extChartAt 𝓘(ℝ, E2) (-(pt 2 : S2)) y‖ *
      ((1 + (y : E3) 2) * (1 + -(y : E3) 2)) = 4 * ((1 + (y : E3) 2) * (1 + -(y : E3) 2)) := by
    calc _ = (‖extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y‖ * (1 + (y : E3) 2)) *
          (‖extChartAt 𝓘(ℝ, E2) (-(pt 2 : S2)) y‖ * (1 + -(y : E3) 2)) := by ring
      _ = 4 * (Real.sqrt (1 - (y : E3) 2 ^ 2) * Real.sqrt (1 - (y : E3) 2 ^ 2)) := by
          rw [h1, h2]; ring
      _ = _ := by rw [hsq]; ring
  exact mul_right_cancel₀ hpp.ne' key

/-- The chart of `S²` at `v` vanishes at `v`. -/
lemma p1ngA_chart_self (v : S2) : extChartAt 𝓘(ℝ, E2) v v = 0 := by
  have hv : v ≠ -v := fun h => by
    have h1 : (v : E3) = -(v : E3) := by
      conv_lhs => rw [h]
      exact coe_neg_sphere v
    have h2 : (v : E3) = 0 := by
      have : (2 : ℝ) • (v : E3) = 0 := by rw [two_smul]; nth_rewrite 2 [h1]; simp
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero
    exact ne_zero_of_mem_unit_sphere v h2
  have h := p1ngA_norm_chart v hv
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere v] at h
  norm_num at h
  exact h

section Psi

/-- The chart of `S²` at `-e₂`. -/
local notation "ψm" => extChartAt 𝓘(ℝ, E2) (-(pt 2 : S2))

lemma p1ngA_psi_source : (ψm).source = {(pt 2 : S2)}ᶜ := by
  rw [p1ngA_source, neg_neg]

lemma p1ngA_mem_target (x : E2) : x ∈ (ψm).target := by rw [S2_target]; trivial

lemma p1ngA_symm_ne (x : E2) : (ψm).symm x ≠ pt 2 := by
  have h := (ψm).map_target (p1ngA_mem_target x)
  rw [p1ngA_psi_source] at h
  exact h

lemma p1ngA_psi_symm (x : E2) : ψm ((ψm).symm x) = x := (ψm).right_inv (p1ngA_mem_target x)

lemma p1ngA_symm_psi {y : S2} (hy : y ≠ pt 2) : (ψm).symm (ψm y) = y :=
  (ψm).left_inv (by rw [p1ngA_psi_source]; exact hy)

lemma p1ngA_symm_zero : (ψm).symm 0 = -pt 2 := by
  rw [← p1ngA_chart_self (-(pt 2 : S2))]
  exact (ψm).left_inv (mem_extChartAt_source _)

lemma p1ngA_continuous_symm : Continuous (ψm).symm := by
  have := continuousOn_extChartAt_symm (I := 𝓘(ℝ, E2)) (-(pt 2 : S2))
  rw [S2_target] at this
  exact continuousOn_univ.1 this

lemma p1ngA_contMDiffAt_symm (x : E2) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (ψm).symm x :=
  (contMDiffOn_extChartAt_symm (n := ∞) (-(pt 2 : S2))).contMDiffAt
    ((isOpen_extChartAt_target (-(pt 2 : S2))).mem_nhds (p1ngA_mem_target x))

lemma p1ngA_contMDiffAt_psi {y : S2} (hy : y ≠ pt 2) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ ψm y :=
  contMDiffAt_extChartAt' (by
    rw [← extChartAt_source 𝓘(ℝ, E2), p1ngA_psi_source]; exact hy)

/-- The closed disc `{y ≠ e₂, ‖ψ(y)‖ ≤ r}` is compact. -/
lemma p1ngA_isCompact_disc (r : ℝ) : IsCompact {y : S2 | y ≠ pt 2 ∧ ‖ψm y‖ ≤ r} := by
  have h : {y : S2 | y ≠ pt 2 ∧ ‖ψm y‖ ≤ r} = (ψm).symm '' closedBall (0 : E2) r := by
    ext y
    constructor
    · rintro ⟨hy, hr⟩
      exact ⟨_, mem_closedBall_zero_iff.2 hr, p1ngA_symm_psi hy⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨p1ngA_symm_ne x, by rw [p1ngA_psi_symm]; exact mem_closedBall_zero_iff.1 hx⟩
  rw [h]
  exact (isCompact_closedBall _ _).image p1ngA_continuous_symm

/-- The disc `{y ≠ e₂, ‖ψ(y)‖ < r}` is open. -/
lemma p1ngA_isOpen_disc (r : ℝ) : IsOpen {y : S2 | y ≠ pt 2 ∧ ‖ψm y‖ < r} := by
  have h := (continuousOn_extChartAt (I := 𝓘(ℝ, E2)) (-(pt 2 : S2))).isOpen_inter_preimage
    (isOpen_extChartAt_source (-(pt 2 : S2))) (isOpen_ball (x := (0 : E2)) (ε := r))
  convert h using 1
  ext y
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_ball_zero_iff, p1ngA_psi_source,
    mem_compl_iff, mem_singleton_iff]

/-- `{y = e₂ or ‖ψ(y)‖ > r}` is open. -/
lemma p1ngA_isOpen_far (r : ℝ) : IsOpen {y : S2 | y = pt 2 ∨ r < ‖ψm y‖} := by
  have h : {y : S2 | y = pt 2 ∨ r < ‖ψm y‖} = {y : S2 | y ≠ pt 2 ∧ ‖ψm y‖ ≤ r}ᶜ := by
    ext y
    simp only [mem_ofPred_eq, mem_compl_iff, not_and, not_le]
    tauto
  rw [h]
  exact (p1ngA_isCompact_disc r).isClosed.isOpen_compl

/-- `{y = e₂ or ‖ψ(y)‖ ≥ r}` is closed. -/
lemma p1ngA_isClosed_far (r : ℝ) : IsClosed {y : S2 | y = pt 2 ∨ r ≤ ‖ψm y‖} := by
  have h : {y : S2 | y = pt 2 ∨ r ≤ ‖ψm y‖} = {y : S2 | y ≠ pt 2 ∧ ‖ψm y‖ < r}ᶜ := by
    ext y
    simp only [mem_ofPred_eq, mem_compl_iff, not_and, not_lt]
    tauto
  rw [h]
  exact (p1ngA_isOpen_disc r).isClosed_compl

/-! ## 2. The cut-offs -/

/-- **A cut-off on the chart at `-e₂`**: smooth, with values in `[0, 1]`, `0` on `‖x‖ ≤ r₁`,
`1` on `‖x‖ ≥ r₂`, and `‖Dθ‖ ≤ L_θ`. -/
structure P1NGluCut (r₁ r₂ Lθ : ℝ) (θ : E2 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ θ
  mem : ∀ x, θ x ∈ Icc (0 : ℝ) 1
  zero : ∀ x, ‖x‖ ≤ r₁ → θ x = 0
  one : ∀ x, r₂ ≤ ‖x‖ → θ x = 1
  bound : ∀ x, ‖fderiv ℝ θ x‖ ≤ Lθ

/-- Cut-offs exist for `0 < r₁ < r₂`. -/
theorem p1ngA_exists_cut {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h12 : r₁ < r₂) :
    ∃ (θ : E2 → ℝ) (Lθ : ℝ), 0 ≤ Lθ ∧ P1NGluCut r₁ r₂ Lθ θ := by
  let f : ContDiffBump (0 : E2) := ⟨r₁, r₂, h1, h12⟩
  have hfs : ContDiff ℝ ∞ (f : E2 → ℝ) := f.contDiff
  obtain ⟨C, hC⟩ := (hfs.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (f.hasCompactSupport.fderiv (𝕜 := ℝ))
  refine ⟨fun x => 1 - f x, C, le_trans (norm_nonneg _) (hC 0), contDiff_const.sub hfs,
    fun x => ⟨by linarith [f.le_one (x := x)], by linarith [f.nonneg (x := x)]⟩, fun x hx => ?_,
    fun x hx => ?_, fun x => ?_⟩
  · rw [f.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hx), sub_self]
  · rw [f.zero_of_le_dist (by rw [dist_zero_right]; exact hx), sub_zero]
  · have hd : DifferentiableAt ℝ (f : E2 → ℝ) x := hfs.differentiable (by simp) x
    have e : fderiv ℝ (fun x => 1 - f x) x = -fderiv ℝ f x := by
      rw [fderiv_const_sub]
    rw [e, norm_neg]
    exact hC x

/-! ## 3. The radius -/

/-- **The radius `ρ₀(r₂)`**: in the chart `ψ` at `-e₂`, on the disc `‖x‖ ≤ r₂`, every pair
`(V', A)` with `‖V' - x‖ ≤ ρ₀` and `‖A - 1‖ ≤ ρ₀` satisfies `ω_ψ(V')(A a, A (J(x) a)) ≥ 0`. -/
theorem p1ngA_exists_rho (r₂ : ℝ) : ∃ ρ₀ > 0, ∀ x : E2, ‖x‖ ≤ r₂ →
    ∀ (V' : E2) (A : E2 →L[ℝ] E2), ‖V' - x‖ ≤ ρ₀ → ‖A - ContinuousLinearMap.id ℝ E2‖ ≤ ρ₀ →
    ∀ a, 0 ≤ inChart omS2.form (-(pt 2 : S2)) V' (A a)
      (A (sphere3.areaJ (-(pt 2 : S2)) x a)) := by
  have hKi : {y : S2 | y ≠ pt 2 ∧ ‖ψm y‖ ≤ r₂} ⊆ (ψm).source := fun y hy => by
    rw [p1ngA_psi_source]; exact hy.1
  have e : ∀ z : S2, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => z) z =
      ContinuousLinearMap.id ℝ E2 := fun z => mfderiv_id
  have hh : ∀ (z : S2) (v : E2), mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => z) z (jStdMap z v) =
      jStdMap z (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => z) z v) := fun z v => by
    rw [e z]; rfl
  have hinj : ∀ (z : S2) (v : E2), v ≠ 0 →
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => z) z v ≠ 0 := fun z v hv => by
    rw [e z]; exact hv
  obtain ⟨ρ₀, hρ₀, h⟩ := p1na_col_exists_rho sphere3 (-(pt 2 : S2)) (-(pt 2 : S2))
    (p1ngA_isCompact_disc r₂) hKi (w₀ := fun z : S2 => z) (fun z _ => contMDiffAt_id)
    (fun z hz => hKi hz) (fun z _ v => hh z v) (fun z _ v hv => hinj z v hv)
  refine ⟨ρ₀, hρ₀, fun x hx V' A hV hA a => ?_⟩
  have hz : (ψm).symm x ∈ {y : S2 | y ≠ pt 2 ∧ ‖ψm y‖ ≤ r₂} :=
    ⟨p1ngA_symm_ne x, by rw [p1ngA_psi_symm]; exact hx⟩
  have e1 : ψm ((ψm).symm x) = x := p1ngA_psi_symm x
  have hid : ((fun z : S2 => ψm z) ∘ (ψm).symm) = fun x : E2 => x :=
    funext fun x' => p1ngA_psi_symm x'
  have e2 : fderiv ℝ ((fun z : S2 => ψm z) ∘ (ψm).symm) (ψm ((ψm).symm x)) =
      ContinuousLinearMap.id ℝ E2 := by
    rw [hid]; exact fderiv_id
  have key : 0 ≤ inChart omS2.form (-(pt 2 : S2)) V' (A a)
      (A (sphere3.areaJ (-(pt 2 : S2)) (ψm ((ψm).symm x)) a)) :=
    h _ hz V' A (by rw [e1]; exact hV) ((congrArg (fun B => ‖A - B‖) e2).trans_le hA) a
  rwa [e1] at key

/-- The radius `ρ₀(r₂)` of `p1ngA_exists_rho`. -/
def p1ngRho (r₂ : ℝ) : ℝ := (p1ngA_exists_rho r₂).choose

lemma p1ngRho_pos (r₂ : ℝ) : 0 < p1ngRho r₂ := (p1ngA_exists_rho r₂).choose_spec.1

lemma p1ngRho_spec (r₂ : ℝ) {x : E2} (hx : ‖x‖ ≤ r₂) {V' : E2} {A : E2 →L[ℝ] E2}
    (hV : ‖V' - x‖ ≤ p1ngRho r₂) (hA : ‖A - ContinuousLinearMap.id ℝ E2‖ ≤ p1ngRho r₂) (a : E2) :
    0 ≤ inChart omS2.form (-(pt 2 : S2)) V' (A a) (A (sphere3.areaJ (-(pt 2 : S2)) x a)) :=
  (p1ngA_exists_rho r₂).choose_spec.2 x hx V' A hV hA a

/-! ## 4. The comparison map -/

/-- The reading `V = ψ ∘ W ∘ ψ⁻¹` of a map `W : S² → S²` in the chart at `-e₂`. -/
def p1ngV (W : S2 → S2) (x : E2) : E2 := ψm (W ((ψm).symm x))

/-- **The hypothesis on the main part `W`**, with radii `r₀`, `r₂` and a bound `ε`, in the chart
`ψ` at `-e₂`: on `‖x‖ ≤ r₂` the map `W` has values in the chart, `‖V - id‖ ≤ ε` and
`‖DV - 1‖ ≤ ε`; on `‖x‖ ≥ r₀` the map `W` does not take the value `-e₂`. -/
structure P1NGluFar (W : S2 → S2) (r₀ r₂ ε : ℝ) : Prop where
  src : ∀ x : E2, ‖x‖ ≤ r₂ → W ((ψm).symm x) ≠ pt 2
  c0 : ∀ x : E2, ‖x‖ ≤ r₂ → ‖p1ngV W x - x‖ ≤ ε
  c1 : ∀ x : E2, ‖x‖ ≤ r₂ → ‖fderiv ℝ (p1ngV W) x - ContinuousLinearMap.id ℝ E2‖ ≤ ε
  far : ∀ x : E2, r₀ ≤ ‖x‖ → W ((ψm).symm x) ≠ -pt 2

/-- The hypothesis holds for `W = id`, for `r₀ > 0` and `ε ≥ 0`. -/
theorem p1NGluFar_id {r₀ r₂ ε : ℝ} (hr₀ : 0 < r₀) (hε : 0 ≤ ε) :
    P1NGluFar (fun y : S2 => y) r₀ r₂ ε := by
  have hV : p1ngV (fun y : S2 => y) = fun x : E2 => x := funext fun x => p1ngA_psi_symm x
  refine ⟨fun x _ => p1ngA_symm_ne x, fun x _ => ?_, fun x _ => ?_, fun x hx h => ?_⟩
  · rw [hV, sub_self, norm_zero]; exact hε
  · rw [hV, fderiv_fun_id, sub_self, norm_zero]; exact hε
  · have h0 : x = 0 := by
      have := congrArg (fun y => ψm y) h
      simp only [p1ngA_psi_symm, p1ngA_chart_self] at this
      exact this
    rw [h0, norm_zero] at hx
    linarith

/-- The reading `V̂ = V + θ (id - V)` of the comparison map. -/
def p1ngVh (θ : E2 → ℝ) (W : S2 → S2) (x : E2) : E2 := p1ngV W x + θ x • (x - p1ngV W x)

open Classical in
/-- **The comparison map** `Ĝ = ψ⁻¹ ∘ V̂ ∘ ψ` on `S² ∖ {e₂}`, `Ĝ(e₂) = e₂`. -/
def p1ngHat (θ : E2 → ℝ) (W : S2 → S2) (y : S2) : S2 :=
  if y = pt 2 then pt 2 else (ψm).symm (p1ngVh θ W (ψm y))

section Hat

variable {W : S2 → S2} {θ : E2 → ℝ} {r₀ r₁ r₂ Lθ ε : ℝ}

lemma p1ngHat_of_ne (θ : E2 → ℝ) (W : S2 → S2) {y : S2} (hy : y ≠ pt 2) :
    p1ngHat θ W y = (ψm).symm (p1ngVh θ W (ψm y)) := if_neg hy

lemma p1ngHat_symm (θ : E2 → ℝ) (W : S2 → S2) (x : E2) :
    p1ngHat θ W ((ψm).symm x) = (ψm).symm (p1ngVh θ W x) := by
  rw [p1ngHat_of_ne θ W (p1ngA_symm_ne x), p1ngA_psi_symm]

lemma p1ngA_psi_hat (θ : E2 → ℝ) (W : S2 → S2) (x : E2) :
    ψm (p1ngHat θ W ((ψm).symm x)) = p1ngVh θ W x := by
  rw [p1ngHat_symm, p1ngA_psi_symm]

/-- `Ĝ = id` at `e₂` and on `‖ψ‖ ≥ r₂`. -/
lemma p1ngHat_of_far (hC : P1NGluCut r₁ r₂ Lθ θ) (W : S2 → S2) {y : S2}
    (h : y = pt 2 ∨ r₂ ≤ ‖ψm y‖) : p1ngHat θ W y = y := by
  by_cases hy : y = pt 2
  · rw [hy]; exact if_pos rfl
  · rw [p1ngHat_of_ne θ W hy, p1ngVh, hC.one _ (h.resolve_left hy), one_smul,
      add_sub_cancel, p1ngA_symm_psi hy]

/-- `Ĝ = W` on `‖ψ‖ ≤ r₁`. -/
lemma p1ngHat_of_near (hC : P1NGluCut r₁ r₂ Lθ θ) (hF : P1NGluFar W r₀ r₂ ε) (h12 : r₁ ≤ r₂)
    {x : E2} (hx : ‖x‖ ≤ r₁) : p1ngHat θ W ((ψm).symm x) = W ((ψm).symm x) := by
  rw [p1ngHat_symm, p1ngVh, hC.zero x hx, zero_smul, add_zero, p1ngV]
  exact p1ngA_symm_psi (hF.src x (hx.trans h12))

/-- `V` is `C¹` on `‖x‖ ≤ r₂`. -/
lemma p1ngV_contDiffAt (hF : P1NGluFar W r₀ r₂ ε)
    (hW : ∀ y : S2, y ≠ pt 2 → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 W y) {x : E2} (hx : ‖x‖ ≤ r₂) :
    ContDiffAt ℝ 1 (p1ngV W) x := by
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 ψm (W ((ψm).symm x)) :=
    (p1ngA_contMDiffAt_psi (hF.src x hx)).of_le (by simp)
  have h2 := hW _ (p1ngA_symm_ne x)
  have h3 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (ψm).symm x :=
    (p1ngA_contMDiffAt_symm x).of_le (by simp)
  exact ((h1.comp _ h2).comp x h3).contDiffAt

lemma p1ngVh_contDiffAt (hC : P1NGluCut r₁ r₂ Lθ θ) (hF : P1NGluFar W r₀ r₂ ε)
    (hW : ∀ y : S2, y ≠ pt 2 → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 W y) {x : E2} (hx : ‖x‖ ≤ r₂) :
    ContDiffAt ℝ 1 (p1ngVh θ W) x := by
  have hV := p1ngV_contDiffAt hF hW hx
  have hθ : ContDiffAt ℝ 1 θ x := (hC.smooth.contDiffAt).of_le (by simp)
  exact hV.add (hθ.smul (contDiffAt_id.sub hV))

/-- The bounds for `V̂`: `‖V̂ - id‖` and `‖DV̂ - 1‖` are at most `ρ` for `ε + L_θ ε ≤ ρ`,
`ε ≤ ρ`. -/
lemma p1ngVh_bounds (hC : P1NGluCut r₁ r₂ Lθ θ) (hF : P1NGluFar W r₀ r₂ ε)
    (hW : ∀ y : S2, y ≠ pt 2 → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 W y) {ρ₀ : ℝ}
    (hs1 : ε + Lθ * ε ≤ ρ₀) (hs0 : ε ≤ ρ₀) {x : E2} (hx : ‖x‖ ≤ r₂) :
    ‖p1ngVh θ W x - x‖ ≤ ρ₀ ∧
      ‖fderiv ℝ (p1ngVh θ W) x - ContinuousLinearMap.id ℝ E2‖ ≤ ρ₀ := by
  have hV := (p1ngV_contDiffAt hF hW hx).differentiableAt (by simp)
  have d1 := hV.hasFDerivAt
  have d3 : HasFDerivAt θ (fderiv ℝ θ x) x :=
    ((hC.smooth.contDiffAt (x := x)).differentiableAt (by simp)).hasFDerivAt
  have hd := d1.add (d3.smul ((hasFDerivAt_id x).sub d1))
  have hfd : fderiv ℝ (p1ngVh θ W) x = fderiv ℝ (p1ngV W) x +
      (θ x • (ContinuousLinearMap.id ℝ E2 - fderiv ℝ (p1ngV W) x) +
        (fderiv ℝ θ x).smulRight (x - p1ngV W x)) := by
    have hd' : HasFDerivAt (p1ngVh θ W) (fderiv ℝ (p1ngV W) x +
        (θ x • (ContinuousLinearMap.id ℝ E2 - fderiv ℝ (p1ngV W) x) +
          (fderiv ℝ θ x).smulRight (x - p1ngV W x))) x := hd
    exact hd'.fderiv
  rw [hfd]
  exact p1na_col_core (hC.mem x) (hF.c0 x hx) (hF.c1 x hx) (hC.bound x) hs1 hs0

/-- **The comparison map is `C¹`.** -/
theorem p1ngHat_contMDiff (hC : P1NGluCut r₁ r₂ Lθ θ) (hF : P1NGluFar W r₀ r₂ ε)
    (hW : ∀ y : S2, y ≠ pt 2 → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 W y) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (p1ngHat θ W) := by
  intro y
  by_cases h : y = pt 2 ∨ r₂ < ‖ψm y‖
  · have hid : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (fun y : S2 => y) y := contMDiffAt_id
    refine hid.congr_of_eventuallyEq ?_
    filter_upwards [(p1ngA_isOpen_far r₂).mem_nhds h] with y' hy'
    exact p1ngHat_of_far hC W (hy'.imp id le_of_lt)
  · rw [not_or, not_lt] at h
    obtain ⟨hy, hr⟩ := h
    have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (ψm).symm (p1ngVh θ W (ψm y)) :=
      (p1ngA_contMDiffAt_symm _).of_le (by simp)
    have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (p1ngVh θ W) (ψm y) :=
      (p1ngVh_contDiffAt hC hF hW hr).contMDiffAt
    have h3 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 ψm y := (p1ngA_contMDiffAt_psi hy).of_le (by simp)
    refine ((h1.comp _ h2).comp y h3).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hy] with y' hy'
    exact p1ngHat_of_ne θ W hy'

/-- **The comparison map satisfies `ω(dĜ v, dĜ (j v)) ≥ 0` at every point**, for
`ε (1 + L_θ) ≤ ρ₀(r₂)`. -/
theorem p1ngHat_pos (hC : P1NGluCut r₁ r₂ Lθ θ) (hF : P1NGluFar W r₀ r₂ ε)
    (hW : ∀ y : S2, y ≠ pt 2 → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 W y) (hε : 0 ≤ ε) (hLθ : 0 ≤ Lθ)
    (hth : ε * (1 + Lθ) ≤ p1ngRho r₂) (y : S2) (v : E2) :
    0 ≤ omS2Map (p1ngHat θ W y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1ngHat θ W) y v)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1ngHat θ W) y (jStdMap y v)) := by
  have hC1 := p1ngHat_contMDiff hC hF hW
  by_cases h : y = pt 2 ∨ r₂ < ‖ψm y‖
  · have he : p1ngHat θ W =ᶠ[𝓝 y] fun y : S2 => y := by
      filter_upwards [(p1ngA_isOpen_far r₂).mem_nhds h] with y' hy'
      exact p1ngHat_of_far hC W (hy'.imp id le_of_lt)
    have e : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => z) y = ContinuousLinearMap.id ℝ E2 :=
      mfderiv_id
    rw [he.mfderiv_eq, he.eq_of_nhds, e]
    exact p1sm_omS2_tame y v
  · rw [not_or, not_lt] at h
    obtain ⟨hy, hr⟩ := h
    obtain ⟨x, hx, rfl⟩ : ∃ x : E2, ‖x‖ ≤ r₂ ∧ (ψm).symm x = y :=
      ⟨ψm y, hr, p1ngA_symm_psi hy⟩
    set y : S2 := (ψm).symm x with hydef
    have hyt : x ∈ (ψm).target := p1ngA_mem_target x
    have hc : ContinuousAt (p1ngHat θ W) y := (hC1 y).continuousAt
    have hs : p1ngHat θ W y ∈ (ψm).source := by
      rw [p1ngHat_of_ne θ W hy]; exact (ψm).map_target (p1ngA_mem_target _)
    set Vm : S2 → E2 := fun z => ψm (p1ngHat θ W z) with hVm
    have hpull : p1naPull sphere3 omS2 (p1ngHat θ W) y =
        (inChart omS2.form (-(pt 2 : S2)) (ψm (p1ngHat θ W y))).bilinearComp
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Vm y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Vm y) :=
      p1na_pull_chart sphere3 omS2 (-(pt 2 : S2)) hc hs
    change 0 ≤ p1naPull sphere3 omS2 (p1ngHat θ W) y v (jStdMap y v)
    rw [hpull]
    change 0 ≤ inChart omS2.form (-(pt 2 : S2)) (ψm (p1ngHat θ W y))
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Vm y v) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Vm y (jStdMap y v))
    have hVmd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) Vm y :=
      (((contMDiffAt_extChartAt' (n := 1) (by
        rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hs)).comp y (hC1 y))).mdifferentiableAt
          one_ne_zero
    have hfun : Vm ∘ (ψm).symm = p1ngVh θ W := funext fun x' => p1ngA_psi_hat θ W x'
    have hfd : fderiv ℝ (p1ngVh θ W) x =
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Vm y).comp (sphere3.areaT (-(pt 2 : S2)) x) := by
      have h' : fderiv ℝ (Vm ∘ (ψm).symm) x =
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Vm y).comp (sphere3.areaT (-(pt 2 : S2)) x) :=
        p1na_fderiv_chart sphere3 (i := -(pt 2 : S2)) (g := Vm) hyt hVmd
      exact (congrArg (fun f => fderiv ℝ f x) hfun).symm.trans h'
    have hs0 : ε ≤ p1ngRho r₂ := by nlinarith
    have hs1 : ε + Lθ * ε ≤ p1ngRho r₂ := by nlinarith
    obtain ⟨b0, b1⟩ := p1ngVh_bounds hC hF hW hs1 hs0 hx
    set a : E2 := tangentCoordChange 𝓘(ℝ, E2) y (-(pt 2 : S2)) y v with ha
    have hTa : sphere3.areaT (-(pt 2 : S2)) x a = v := (p1na_areaT_inv sphere3 hyt v).1
    have hJa : sphere3.areaT (-(pt 2 : S2)) x (sphere3.areaJ (-(pt 2 : S2)) x a) =
        jStdMap y (sphere3.areaT (-(pt 2 : S2)) x a) := p1na_areaT_areaJ sphere3 hyt a
    have hA1 : fderiv ℝ (p1ngVh θ W) x a = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Vm y v := by
      rw [hfd]
      exact congrArg (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Vm y) hTa
    have hA2 : fderiv ℝ (p1ngVh θ W) x (sphere3.areaJ (-(pt 2 : S2)) x a) =
        mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Vm y (jStdMap y v) := by
      rw [hfd]
      exact congrArg (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Vm y)
        (hJa.trans (congrArg (jStdMap y) hTa))
    have key := p1ngRho_spec r₂ hx b0 b1 a
    rw [hA1, hA2] at key
    have hval : ψm (p1ngHat θ W y) = p1ngVh θ W x := p1ngA_psi_hat θ W x
    rw [hval]
    exact key

/-- **The comparison map misses `-e₂`** at `e₂` and on `‖ψ‖ ≥ r₀`, for `0 ≤ ε < r₀`. -/
theorem p1ngHat_ne (hC : P1NGluCut r₁ r₂ Lθ θ) (hF : P1NGluFar W r₀ r₂ ε) (hε : 0 ≤ ε)
    (h0 : ε < r₀)
    {y : S2} (h : y = pt 2 ∨ r₀ ≤ ‖ψm y‖) : p1ngHat θ W y ≠ -pt 2 := by
  by_cases hfar : y = pt 2 ∨ r₂ ≤ ‖ψm y‖
  · rw [p1ngHat_of_far hC W hfar]
    intro hy
    rcases h with h | h
    · exact pt_ne_neg 2 (h ▸ hy)
    · rw [hy, p1ngA_chart_self, norm_zero] at h
      linarith
  · rw [not_or, not_le] at hfar
    obtain ⟨hy, hr⟩ := hfar
    have hr0 := h.resolve_left hy
    rw [p1ngHat_of_ne θ W hy]
    intro he
    have h1 : p1ngVh θ W (ψm y) = 0 := by
      have := congrArg (fun z => ψm z) he
      simp only [p1ngA_psi_symm, p1ngA_chart_self] at this
      exact this
    have hb : ‖p1ngVh θ W (ψm y) - ψm y‖ ≤ ε := by
      have e : p1ngVh θ W (ψm y) - ψm y = (1 - θ (ψm y)) • (p1ngV W (ψm y) - ψm y) := by
        simp only [p1ngVh]; module
      rw [e, norm_smul, Real.norm_eq_abs]
      have ht : |1 - θ (ψm y)| ≤ 1 := by
        rw [abs_of_nonneg (by linarith [(hC.mem (ψm y)).2])]; linarith [(hC.mem (ψm y)).1]
      calc |1 - θ (ψm y)| * ‖p1ngV W (ψm y) - ψm y‖ ≤ 1 * ε :=
            mul_le_mul ht (hF.c0 _ hr.le) (norm_nonneg _) zero_le_one
        _ = ε := one_mul ε
    rw [h1, zero_sub, norm_neg] at hb
    linarith

end Hat

/-! ## 5. The area of the glued maps -/

section Area

variable {L : LocalAddition E2 S2} {ρ d : ℝ} {η : Section E2 twoSpheres} {ζ : twoSpheres.S → E2}
  {β : ℝ → ℝ} {θ : E2 → ℝ} {r₀ r₁ r₂ Lθ ε : ℝ} {a : ℂ}

/-- `Ψ_a⁻¹ = M_{c(a)}⁻¹` is holomorphic. -/
lemma p1ngMobInv_holo (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (y : S2) (v : E2) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1ngMobInv ha0 ha) y (jStdMap y v) =
      jStdMap (p1ngMobInv ha0 ha y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1ngMobInv ha0 ha) y v) := by
  have h := zr_holo_symm (X := sphere3)
    (N := nodeSaMfd_mobC (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha))
    (fun x => nodeSaMfd_mobC_holo (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha) x) y
  exact congrArg (fun T : E2 →L[ℝ] E2 => T v) h

/-- **The glued map misses `-e₂`** at `e₂` and on `‖ψ‖ ≥ r₀`. -/
lemma p1NGl_ne (hβ : IsCutoff β) (hL : P1NAffine L ρ) (hN : P1NGluNeck ρ d η ζ)
    (hρ : 2 * Real.exp (-Real.pi * glLength a) < ρ)
    (hF : P1NGluFar (fun y : S2 => p1NPre L η (Sum.inl y)) r₀ r₂ ε) (hr₀ : 0 < r₀) {z : S2}
    (h : z = pt 2 ∨ r₀ ≤ ‖ψm z‖) : p1NGl β a (p1NPre L η) z ≠ -pt 2 := by
  have hz : z ≠ -pt 2 := fun hz => by
    rcases h with h | h
    · exact pt_ne_neg 2 (h ▸ hz)
    · rw [hz, p1ngA_chart_self, norm_zero] at h; linarith
  by_cases hn : ‖extChartAt 𝓘(ℝ, E2) (pt 2 : S2) z‖ < ρ
  · rw [p1NGl_eq_neck hL hN β a hz hn]
    exact p1ng_symm_ne _
  · rw [not_lt] at hn
    have hz2 : z ≠ pt 2 := fun hz2 => by
      rw [hz2, p1ng_phi_pt2, norm_zero] at hn
      linarith [hL.1]
    rw [p1NGl_of_far hβ a _ (Or.inr (lt_of_lt_of_le hρ hn))]
    have := hF.far (ψm z) (h.resolve_left hz2)
    rwa [p1ngA_symm_psi hz2] at this

/-- **The glued map is `exp_{u₀}(η)` on `‖ψ‖ < r₁`**, for `r₁ ≤ 2`. -/
lemma p1NGl_of_near (hβ : IsCutoff β) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (W : twoSpheres.S → S2)
    (hr₁ : r₁ ≤ 2) {z : S2} (hz : z ≠ pt 2) (h : ‖ψm z‖ < r₁) :
    p1NGl β a W z = W (Sum.inl z) := by
  refine p1NGl_of_far hβ a W ?_
  by_cases hz' : z = -pt 2
  · exact Or.inl hz'
  · right
    have hm := p1ngA_norm_mul hz hz'
    have hR := Neck.two_le_glLength ha0 ha
    have he : Real.exp (-Real.pi * glLength a) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
    have hpos : 0 < ‖extChartAt 𝓘(ℝ, E2) (pt 2 : S2) z‖ := by
      rcases (norm_nonneg (extChartAt 𝓘(ℝ, E2) (pt 2 : S2) z)).lt_or_eq with h0 | h0
      · exact h0
      · rw [← h0, zero_mul] at hm; norm_num at hm
    nlinarith [norm_nonneg (ψm z)]

variable (hβ : IsCutoff β) (hL : P1NAffine L ρ) (c : p1Conf3) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
  (hρ : 2 * Real.exp (-Real.pi * glLength a) < ρ) (hN : P1NGluNeck ρ d η ζ)
  (hM : P1NGluMain L η)

include hβ hL hρ hN hM in
/-- **The glued map over `a ≠ 0` has area `≥ 0`**: for `2 e^{-πR} < ρ`, a cut-off `θ` with radii
`r₁ ≤ r₂`, `r₁ ≤ 2`, and `exp_{u₀}(η)` on the main sphere `ε`-close to the identity in `C¹` on
`‖ψ‖ ≤ r₂` and missing `-e₂` on `‖ψ‖ ≥ r₀`, with `0 ≤ ε < r₀ < r₁` and
`ε (1 + L_θ) ≤ p1ngRho r₂`. -/
theorem p1NGlu_areaSa (hC : P1NGluCut r₁ r₂ Lθ θ)
    (hF : P1NGluFar (fun y : S2 => p1NPre L η (Sum.inl y)) r₀ r₂ ε) (hε : 0 ≤ ε) (hLθ : 0 ≤ Lθ)
    (h0 : ε < r₀) (h01 : r₀ < r₁) (h12 : r₁ ≤ r₂) (hr₁ : r₁ ≤ 2)
    (hth : ε * (1 + Lθ) ≤ p1ngRho r₂) : P1NAreaSa a ha0 ha (p1NMapSa L c β a η) := by
  intro x
  set Φ := p1ngMobInv ha0 ha with hΦdef
  set W : S2 → S2 := fun y => p1NPre L η (Sum.inl y) with hWdef
  set Gl : S2 → S2 := p1NGl β a (p1NPre L η) with hGl
  set w : S2 → S2 := p1NMapSa L c β a η with hw
  set w' : S2 → S2 := fun y => p1Mob c (p1ngHat θ W (Φ y)) with hw'
  have hr₀ : 0 < r₀ := lt_of_le_of_lt hε h0
  have hwe : ∀ y, w y = p1Mob c (Gl (Φ y)) := fun y => by
    change p1Mob c (Gl (nodeSa_mobInv (nodeSa_c a) y)) = _
    rw [← p1ngMobInv_apply ha0 ha y]
  have hWc : ∀ y : S2, y ≠ pt 2 → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 W y :=
    fun y hy => hM.contMDiffAt hy
  have hw1 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 w := p1NGlu_contMDiff hβ hL c ha0 ha hρ hN hM
  have hΦ1 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 Φ := Φ.contMDiff.of_le (by simp)
  have hH1 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (p1ngHat θ W) := p1ngHat_contMDiff hC hF hWc
  have hM1 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (p1Mob c) := (contMDiff_p1Mob_left c).of_le (by simp)
  have hw'1 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 w' := hM1.comp (hH1.comp hΦ1)
  -- the chart of `S²` at `q = -M_c(-e₂)`
  set q : S2 := -(p1Mob c (-pt 2)) with hq
  have hqs : ∀ z : S2, z ≠ -pt 2 → p1Mob c z ∈ (extChartAt 𝓘(ℝ, E2) q).source := fun z hz => by
    rw [p1ngA_source, hq, neg_neg]
    exact fun h => hz (p1Mob_injective c h)
  -- the sets
  set F : Set S2 := Φ ⁻¹' {z : S2 | z = pt 2 ∨ r₀ ≤ ‖ψm z‖} with hFdef
  set U : Set S2 := Φ ⁻¹' {z : S2 | z = pt 2 ∨ r₀ < ‖ψm z‖} with hU
  set K : Set S2 := Φ ⁻¹' {z : S2 | z = pt 2 ∨ r₁ ≤ ‖ψm z‖} with hK
  have hFc : IsCompact F := ((p1ngA_isClosed_far r₀).preimage Φ.continuous).isCompact
  have hUF : U ⊆ F := fun y hy => hy.imp id le_of_lt
  have hws : ∀ y ∈ F, w y ∈ (extChartAt 𝓘(ℝ, E2) q).source := fun y hy => by
    rw [hwe]; exact hqs _ (p1NGl_ne hβ hL hN hρ hF hr₀ hy)
  have hw's : ∀ y ∈ F, w' y ∈ (extChartAt 𝓘(ℝ, E2) q).source := fun y hy =>
    hqs _ (p1ngHat_ne hC hF hε h0 hy)
  have hc1 : ContinuousOn (fun y => extChartAt 𝓘(ℝ, E2) q (w y)) F :=
    (continuousOn_extChartAt (I := 𝓘(ℝ, E2)) q).comp hw1.continuous.continuousOn hws
  have hc2 : ContinuousOn (fun y => extChartAt 𝓘(ℝ, E2) q (w' y)) F :=
    (continuousOn_extChartAt (I := 𝓘(ℝ, E2)) q).comp hw'1.continuous.continuousOn hw's
  obtain ⟨C₁, hC₁⟩ := hFc.exists_bound_of_continuousOn hc1
  obtain ⟨C₂, hC₂⟩ := hFc.exists_bound_of_continuousOn hc2
  have hball : ball (0 : E2) (max C₁ C₂ + 1) ⊆ (extChartAt 𝓘(ℝ, E2) q).target := by
    rw [S2_target]; exact subset_univ _
  have heq : (nodeSa_surf a ha0 ha).area omS2 w x = (nodeSa_surf a ha0 ha).area omS2 w' x := by
    refine p1na_area_eq_of_chart (nodeSa_surf a ha0 ha) omS2 q hball x (K := K) (U := U) (P := ∅)
      ((p1ngA_isClosed_far r₁).preimage Φ.continuous)
      ((p1ngA_isOpen_far r₀).preimage Φ.continuous)
      (fun y hy => hy.imp id (fun h => lt_of_lt_of_le h01 h))
      (fun p hp => absurd hp (Finset.notMem_empty p)) hw1.continuous.continuousOn
      (fun y _ _ => hw1 y) (fun p hp => absurd hp (Finset.notMem_empty p))
      (fun y hy => hws y (hUF hy))
      (fun y hy => mem_ball_zero_iff.2 (lt_of_le_of_lt ((hC₁ y (hUF hy)).trans
        (le_max_left _ _)) (lt_add_one _)))
      (fun y _ => hw'1 y) (fun y hy => hw's y (hUF hy))
      (fun y hy => mem_ball_zero_iff.2 (lt_of_le_of_lt ((hC₂ y (hUF hy)).trans
        (le_max_right _ _)) (lt_add_one _)))
      (fun y _ hyK => ?_)
    have hyK' : ¬ (Φ y = pt 2 ∨ r₁ ≤ ‖ψm (Φ y)‖) := hyK
    rw [not_or, not_le] at hyK'
    obtain ⟨hy2, hyr⟩ := hyK'
    refine (hwe y).trans ?_
    change p1Mob c (Gl (Φ y)) = p1Mob c (p1ngHat θ W (Φ y))
    congr 1
    rw [hGl, p1NGl_of_near hβ ha0 ha _ hr₁ hy2 hyr]
    have := p1ngHat_of_near hC hF h12 (x := ψm (Φ y)) hyr.le
    rw [p1ngA_symm_psi hy2] at this
    exact this.symm
  refine le_of_le_of_eq ?_ heq.symm
  refine p1na_area_nonneg_on (nodeSa_surf a ha0 ha) omS2 w' x fun (y : S2) _ (v : E2) => ?_
  have hd1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ y := (hΦ1 y).mdifferentiableAt one_ne_zero
  have hd2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1ngHat θ W) (Φ y) :=
    (hH1 _).mdifferentiableAt one_ne_zero
  have hd3 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob c) (p1ngHat θ W (Φ y)) :=
    (hM1 _).mdifferentiableAt one_ne_zero
  have e1 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1ngHat θ W ∘ Φ) y =
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1ngHat θ W) (Φ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ y) :=
    mfderiv_comp y hd2 hd1
  have e2 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob c ∘ (p1ngHat θ W ∘ Φ)) y =
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob c) (p1ngHat θ W (Φ y))).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1ngHat θ W ∘ Φ) y) :=
    mfderiv_comp y hd3 (hd2.comp y hd1)
  change 0 ≤ omS2Map (p1Mob c (p1ngHat θ W (Φ y)))
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob c ∘ (p1ngHat θ W ∘ Φ)) y v)
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob c ∘ (p1ngHat θ W ∘ Φ)) y (jStdMap y v))
  set dM := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob c) (p1ngHat θ W (Φ y)) with hdM
  set dG := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1ngHat θ W) (Φ y) with hdG
  set dΦ := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ y with hdΦ
  have hA : ∀ b : E2, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob c ∘ (p1ngHat θ W ∘ Φ)) y b =
      dM (dG (dΦ b)) := fun b => by rw [e2, e1]; rfl
  have hJ : dΦ (jStdMap y v) = jStdMap (Φ y) (dΦ v) := p1ngMobInv_holo ha0 ha y v
  rw [hA v, hA (jStdMap y v), hJ]
  exact p1sa_holo_nonneg _ (fun b => (p1Mob_holo c _ b).symm)
    (p1ngHat_pos hC hF hWc hε hLθ hth (Φ y) _)

end Area

end Psi

end GWMemoir
