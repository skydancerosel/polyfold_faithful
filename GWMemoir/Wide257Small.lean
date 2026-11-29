import GWMemoir.Wide257Norm

/-!
# `C¹`-smallness near the boundary circle from the decay, for large `h`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57 (p. 58),
part (2) ("for sufficiently large `h`"), and the decay of the remainders in (5.5).

`GWMemoir.Neck.Trans257.memoir_theorem_2_57_wide_smallNormalForm` asks for remainders with
`‖r^±‖, ‖Dr^±‖ ≤ η` on `±Re z ≥ -1` (`lift257_C1Small`).  For data on `Z_a(-h)`, written in the
coordinates `σ = s - h` (`h257_shift`), the remainders are `r⁺(p)(z + h)` and `r⁻(p)(z - h)`, and
the decay `‖r⁺(p)(z)‖, ‖Dr⁺(p)(z)‖ ≤ C e^{-Re z}` on `Re z ≥ 0` gives the smallness on
`Re z ≥ -1` as soon as `C ≤ η (h - 1)` (`wide257_small_shift`).

**The constant.**  `em257_Decay` gives the bound with a constant that is uniform for `p` near any
given point (`wide257_unifDecay_local`), not over the whole parameter domain; the uniform bound is
the named hypothesis `wide257_UnifDecay`.

## Main results

* `wide257_UnifDecay`: the decay of `r` and `Dr` with one constant `C` on a set of parameters.
* `wide257_unifDecay_local`: `em257_Decay` gives it near each parameter.
* **`wide257_small_shift`**, `wide257_c1Small_shift`: the shifted remainders are `C¹`-small on
  `±Re z ≥ -1` once `1 ≤ h` and `C ≤ η (h - 1)`.
* **`memoir_theorem_2_57_h_wide_decay`**: Theorem 2.57 for `h > 0` for families whose shifted
  data are in the normal form with shifted remainders of this kind, for all large `h`.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck.Trans257

/-! ## 1. Uniform decay -/

section Decay

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Decay of `r` and `Dr` with one constant**: `‖r(p)(z)‖, ‖D_z r(p)(z)‖ ≤ C e^{-σ Re z}` for
`p ∈ B` and `σ Re z ≥ 0`. -/
structure wide257_UnifDecay (B : Set (ℂ × W)) (σ : ℝ) (r : ℂ × W → ℂ → ℂ) (C : ℝ) : Prop where
  val : ∀ p ∈ B, ∀ z : ℂ, 0 ≤ σ * z.re → ‖r p z‖ ≤ C * Real.exp (-(σ * z.re))
  der : ∀ p ∈ B, ∀ z : ℂ, 0 ≤ σ * z.re →
    ‖_root_.fderiv ℝ (r p) z‖ ≤ C * Real.exp (-(σ * z.re))

/-- The zero remainder decays with `C = 0`. -/
lemma wide257_unifDecay_zero (B : Set (ℂ × W)) (σ : ℝ) :
    wide257_UnifDecay B σ (fun _ _ => 0) 0 where
  val _ _ _ _ := by simp
  der _ _ _ _ := by simp

/-- The derivative in `z` is bounded by the derivative in `(p, z)`. -/
lemma wide257_norm_fderiv_slice_le {r : ℂ × W → ℂ → ℂ}
    (hr : ContDiff ℝ ∞ fun q : (ℂ × W) × ℂ => r q.1 q.2) (p : ℂ × W) (z : ℂ) :
    ‖_root_.fderiv ℝ (r p) z‖ ≤
      ‖_root_.fderiv ℝ (fun q : (ℂ × W) × ℂ => r q.1 q.2) (p, z)‖ := by
  have hd : DifferentiableAt ℝ (fun q : (ℂ × W) × ℂ => r q.1 q.2) (p, z) :=
    (hr.differentiable (by simp)).differentiableAt
  have hi : HasFDerivAt (fun w : ℂ => ((p, w) : (ℂ × W) × ℂ))
      (ContinuousLinearMap.inr ℝ (ℂ × W) ℂ) z :=
    (hasFDerivAt_const p z).prodMk (hasFDerivAt_id z)
  have hc := hd.hasFDerivAt.comp z hi
  rw [show r p = (fun q : (ℂ × W) × ℂ => r q.1 q.2) ∘ (fun w : ℂ => ((p, w) : (ℂ × W) × ℂ))
    from rfl, hc.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg v)]

/-- **The decay gives a uniform constant near each parameter**: from `em257_Decay` (with
`ε = 1`, orders `0` and `1`). -/
theorem wide257_unifDecay_local {B : Set (ℂ × W)} {S : Set ℂ} {σ : ℝ} {r : ℂ × W → ℂ → ℂ}
    (hr : ContDiff ℝ ∞ fun q : (ℂ × W) × ℂ => r q.1 q.2) (hD : em257_Decay B S σ r)
    (hS : ∀ z : ℂ, 0 ≤ σ * z.re → z ∈ S) {p₀ : ℂ × W} (hp₀ : p₀ ∈ B) :
    ∃ U ∈ 𝓝 p₀, ∃ C : ℝ, wide257_UnifDecay (U ∩ B) σ r C := by
  have h1 : (1 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  obtain ⟨U₀, hU₀, C₀, h0⟩ := hD 1 h1 0 p₀ hp₀
  obtain ⟨U₁, hU₁, C₁, h1'⟩ := hD 1 h1 1 p₀ hp₀
  refine ⟨U₀ ∩ U₁, inter_mem hU₀ hU₁, max C₀ C₁, ?_, ?_⟩
  · intro p hp z hz
    have := h0 p ⟨hp.1.1, hp.2⟩ z (hS z hz)
    rw [norm_iteratedFDeriv_zero, one_mul] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · intro p hp z hz
    have := h1' p ⟨hp.1.2, hp.2⟩ z (hS z hz)
    rw [norm_iteratedFDeriv_one, one_mul] at this
    exact (wide257_norm_fderiv_slice_le hr p z).trans
      (this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))

end Decay

/-! ## 2. Smallness of the shifted remainders -/

section Small

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

lemma wide257_exp_bound {C η x : ℝ} (hη : 0 < η) (hx : C ≤ η * x) :
    C * Real.exp (-x) ≤ η := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos x)]
  nlinarith [Real.add_one_le_exp x]

/-- **The shifted remainders are `C¹`-small near the boundary circle**: if `r⁺` decays with the
constant `C`, then `‖r⁺(p)(z + h)‖, ‖D(r⁺(p)(· + h))(z)‖ ≤ η` for `Re z ≥ -1`, once `1 ≤ h` and
`C ≤ η (h - 1)`; the same for `r⁻(p)(z - h)` on `Re z ≤ 1`. -/
theorem wide257_small_shift {B : Set (ℂ × W)} {rp rm : ℂ × W → ℂ → ℂ} {C η h : ℝ}
    (hp : wide257_UnifDecay B 1 rp C) (hm : wide257_UnifDecay B (-1) rm C) (hη : 0 < η)
    (h1 : 1 ≤ h) (hC : C ≤ η * (h - 1)) :
    (∀ p ∈ B, ∀ z : ℂ, -1 ≤ z.re →
      ‖rp p (z + h)‖ ≤ η ∧ ‖_root_.fderiv ℝ (fun w => rp p (w + h)) z‖ ≤ η) ∧
    (∀ p ∈ B, ∀ z : ℂ, z.re ≤ 1 →
      ‖rm p (z - h)‖ ≤ η ∧ ‖_root_.fderiv ℝ (fun w => rm p (w - h)) z‖ ≤ η) := by
  refine ⟨fun p hpB z hz => ?_, fun p hpB z hz => ?_⟩
  · have hre : (z + (h : ℂ)).re = z.re + h := by simp
    have h0 : 0 ≤ 1 * (z + (h : ℂ)).re := by rw [hre]; linarith
    have hb : C * Real.exp (-(1 * (z + (h : ℂ)).re)) ≤ η := by
      rw [hre, one_mul]
      exact wide257_exp_bound hη (by nlinarith)
    refine ⟨(hp.val p hpB _ h0).trans hb, ?_⟩
    rw [fderiv_comp_add_right]
    exact (hp.der p hpB _ h0).trans hb
  · have hre : (z - (h : ℂ)).re = z.re - h := by simp
    have h0 : 0 ≤ -1 * (z - (h : ℂ)).re := by rw [hre]; linarith
    have hb : C * Real.exp (-(-1 * (z - (h : ℂ)).re)) ≤ η := by
      rw [hre, show -1 * (z.re - h) = h - z.re by ring]
      exact wide257_exp_bound hη (by nlinarith)
    refine ⟨(hm.val p hpB _ h0).trans hb, ?_⟩
    have e : (fun w => rm p (w - h)) = fun w => rm p (w + (-(h : ℂ))) := by
      funext w; rw [sub_eq_add_neg]
    rw [e, fderiv_comp_add_right, ← sub_eq_add_neg]
    exact (hm.der p hpB _ h0).trans hb

lemma wide257_η_pos : 0 < lift257_η := by
  have hq : 0 < lift257_q := lt_min (by norm_num) pull257_ε₀_pos
  have := lift257_Kκ_nonneg
  unfold lift257_η; positivity

/-- **`lift257_C1Small` for the shifted remainders**, once `1 ≤ h` and `C ≤ η (h - 1)` with the
constant `η` of `lift257_C1Small`. -/
theorem wide257_c1Small_shift {D : tr257_Data W} {rp rm : ℂ × W → ℂ → ℂ} {C h : ℝ}
    (hp : wide257_UnifDecay D.dom 1 rp C) (hm : wide257_UnifDecay D.dom (-1) rm C)
    (h1 : 1 ≤ h) (hC : C ≤ lift257_η * (h - 1)) :
    lift257_C1Small D (fun p z => rp p (z + h)) (fun p z => rm p (z - h)) where
  rp_small := (wide257_small_shift hp hm wide257_η_pos h1 hC).1
  rm_small := (wide257_small_shift hp hm wide257_η_pos h1 hC).2

end Small

/-! ## 3. Theorem 2.57 for large `h` -/

section Thm

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {h : ℝ}

/-- **Theorem 2.57 for `h > 0` with decaying remainders, for large `h`**
(HWZ, *Applications of Polyfold Theory I*, Theorem 2.57 (2)): if the shifted data
`h257_shift D` are in the normal form with `d^±` smooth and remainders `r⁺(p)(z + h)`,
`r⁻(p)(z - h)`, where `r^±` decay with one constant `C` (`wide257_UnifDecay`), and
`|Re d⁺ + Re d⁻ + 2τ| ≤ 1/2` with `|τ| + 1 ≤ Δ`, then `Φ` is sc-smooth as soon as `1 ≤ h` and
`C ≤ η (h - 1)`. -/
theorem memoir_theorem_2_57_h_wide_decay (hδ : 0 < δ 0) {D : h257_Data W h} {Δ τ C : ℝ}
    {dp dm : ℂ × W → ℂ} {rp rm : ℂ × W → ℂ → ℂ}
    (hN : em257_NormalForm (h257_shift D) Δ dp dm (fun p z => rp p (z + h))
      (fun p z => rm p (z - h)))
    (hdp : ContDiff ℝ ∞ dp) (hdm : ContDiff ℝ ∞ dm)
    (hp : wide257_UnifDecay (h257_shift D).dom 1 rp C)
    (hm : wide257_UnifDecay (h257_shift D).dom (-1) rm C)
    (h1 : 1 ≤ h) (hC : C ≤ lift257_η * (h - 1)) (hΔ : |τ| + 1 ≤ Δ)
    (hd : ∀ p ∈ (h257_shift D).dom, |(dp p).re + (dm p).re + 2 * τ| ≤ 1 / 2) :
    MemoirTheorem257H δ h0 hmono hβ hβ' D :=
  memoir_theorem_2_57_h_wide_smallNormalForm δ h0 hmono hβ hβ' hδ hN hdp hdm
    (wide257_c1Small_shift hp hm h1 hC) hΔ hd

end Thm

end GWMemoir.Neck.Trans257
