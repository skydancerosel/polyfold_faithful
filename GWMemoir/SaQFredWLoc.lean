import GWMemoir.SaQFredM

/-!
# Weak derivatives on an open strip of the cylinder

A local form of the uniqueness of weak derivatives on `ℝ × S¹`: if `u ∈ L²` has the weak
derivatives `g_s, g_t ∈ L²` and agrees almost everywhere on the strip `(a, b) × S¹` with a
function `F`, smooth on the strip and `1`-periodic in `t`, then `g_s = ∂_s F` and `g_t = ∂_t F`
almost everywhere on the strip.

## Main results

* **`saQW_contDiff_mul`**: `χ(s) F(s, t)` is smooth on `ℝ²` when `F` is smooth on the strip
  `{s ∈ U}` and `tsupport χ ⊆ U`.
* **`saQW_weak_local`**: the local uniqueness above.

The proof cuts off with a bump `χ(s)` equal to `1` on a smaller strip, compares the Leibniz
rule for `χ u` with the weak derivative of the test function `χ F̃`, `F̃ = χ̃ F`, and uses the
global uniqueness `HasWeakDeriv.ae_eq`; the strips exhaust `(a, b)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-- `χ(s) F(s, t)` is smooth when `F` is smooth on `{s ∈ U}`, `U` open, and `tsupport χ ⊆ U`. -/
lemma saQW_contDiff_mul {F : ℝ × ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F {x | x.1 ∈ U}) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : tsupport χ ⊆ U) : ContDiff ℝ ∞ fun x : ℝ × ℝ => χ x.1 * F x := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x.1 ∈ U
  · have hFa : ContDiffAt ℝ ∞ F x :=
      hF.contDiffAt ((hU.preimage continuous_fst).mem_nhds hx)
    exact ((hχ.comp contDiff_fst).contDiffAt).mul hFa
  · have hx' : x.1 ∉ tsupport χ := fun h => hx (hs h)
    have hev : (fun y : ℝ × ℝ => χ y.1 * F y) =ᶠ[𝓝 x] fun _ => 0 := by
      have h1 : ∀ᶠ y in 𝓝 x, y.1 ∈ (tsupport χ)ᶜ :=
        continuous_fst.continuousAt.preimage_mem_nhds
          ((isClosed_tsupport χ).isOpen_compl.mem_nhds hx')
      filter_upwards [h1] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- `χ(s) u(s, t)` is in `L²` for `u ∈ L²` and a continuous `χ` with compact support. -/
lemma saQW_memLp_mul {u : ℝ × ℝ → ℝ} (hu : MemLp u 2 cyl) {χ : ℝ → ℝ} (hc : Continuous χ)
    (hk : HasCompactSupport χ) : MemLp (fun x => χ x.1 * u x) 2 cyl := by
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hk
  refine hu.of_le_mul (c := C) ((hc.comp continuous_fst).aestronglyMeasurable.mul hu.1)
    (Eventually.of_forall (p := fun x => ‖χ x.1 * u x‖ ≤ C * ‖u x‖) fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x.1) (norm_nonneg _)

/-- The local uniqueness on one strip `|s - c| < r`, for `0 < r < ρ`, `(c - ρ, c + ρ) = (a, b)`. -/
lemma saQW_weak_local_ball {u gs gt F : ℝ × ℝ → ℝ} (hs : HasWeakDeriv 1 0 u gs)
    (ht : HasWeakDeriv 0 1 u gt) (hu : MemLp u 2 cyl) (hgs : MemLp gs 2 cyl)
    (hgt : MemLp gt 2 cyl) {c ρ r : ℝ} (hr : 0 < r) (hrρ : r < ρ)
    (hF : ContDiffOn ℝ ∞ F {x | x.1 ∈ ball c ρ}) (hper : ∀ s t, F (s, t + 1) = F (s, t))
    (hae : ∀ᵐ x ∂cyl, x.1 ∈ ball c ρ → u x = F x) :
    ∀ᵐ x ∂cyl, x.1 ∈ ball c r → gs x = Ds F x ∧ gt x = Dt F x := by
  set r1 := r + (ρ - r) / 4
  set r2 := r + (ρ - r) / 2
  set r3 := r + 3 * (ρ - r) / 4
  have h1 : r < r1 := by simp only [r1]; linarith
  have h2 : r2 < r3 := by simp only [r2, r3]; linarith
  let χ : ContDiffBump c := ⟨r, r1, hr, h1⟩
  let χt : ContDiffBump c := ⟨r2, r3, by simp only [r2]; linarith, h2⟩
  have hχc : ContDiff ℝ ∞ (χ : ℝ → ℝ) := χ.contDiff
  have hχtc : ContDiff ℝ ∞ (χt : ℝ → ℝ) := χt.contDiff
  have hχ'c : ContDiff ℝ ∞ (deriv (χ : ℝ → ℝ)) := hχc.iterate_deriv 1
  -- the support of `χ` and of `χ'` lies where `χ̃ = 1`, inside the strip
  have hsupp : ∀ s, s ∈ tsupport (χ : ℝ → ℝ) → χt s = 1 ∧ s ∈ ball c ρ := by
    intro s hs'
    rw [χ.tsupport_eq] at hs'
    have hd : dist s c ≤ r1 := hs'
    refine ⟨χt.one_of_mem_closedBall ?_, ?_⟩
    · change dist s c ≤ r2
      simp only [r1, r2] at hd ⊢; linarith
    · change dist s c < ρ
      simp only [r1] at hd; linarith
  have hsuppχ : ∀ s, χ s ≠ 0 → χt s = 1 ∧ s ∈ ball c ρ := fun s h =>
    hsupp s (subset_tsupport _ h)
  have hsuppχ' : ∀ s, deriv (χ : ℝ → ℝ) s ≠ 0 → χt s = 1 ∧ s ∈ ball c ρ := fun s h =>
    hsupp s (support_deriv_subset h)
  -- the test function `F̃ = χ̃ F`
  set Ft : ℝ × ℝ → ℝ := fun x => χt x.1 * F x with hFt
  have hT : IsTest Ft := by
    refine ⟨saQW_contDiff_mul isOpen_ball hF hχtc ?_, fun s t => ?_, ⟨|c| + r3, fun s t hst => ?_⟩⟩
    · rw [χt.tsupport_eq]
      intro s hs'
      have hd : dist s c ≤ r3 := hs'
      change dist s c < ρ
      simp only [r3] at hd; linarith
    · simp only [hFt, hper]
    · have hn : s ∉ support (χt : ℝ → ℝ) := by
        rw [χt.support_eq]
        intro hb
        have hd : dist s c < r3 := hb
        rw [Real.dist_eq] at hd
        have := abs_sub_abs_le_abs_sub s c
        linarith
      simp only [hFt, notMem_support.1 hn, zero_mul]
  -- `χ u = χ F̃` almost everywhere
  have hE : (fun x : ℝ × ℝ => χ x.1 * u x) =ᵐ[cyl] fun x => χ x.1 * Ft x := by
    filter_upwards [hae] with x hx
    by_cases h : χ x.1 = 0
    · rw [h, zero_mul, zero_mul]
    · obtain ⟨h1', h2'⟩ := hsuppχ _ h
      simp only [hFt, h1', one_mul, hx h2']
  have hE' : (fun x : ℝ × ℝ => deriv (χ : ℝ → ℝ) x.1 * u x) =ᵐ[cyl]
      fun x => deriv (χ : ℝ → ℝ) x.1 * Ft x := by
    filter_upwards [hae] with x hx
    by_cases h : deriv (χ : ℝ → ℝ) x.1 = 0
    · rw [h, zero_mul, zero_mul]
    · obtain ⟨h1', h2'⟩ := hsuppχ' _ h
      simp only [hFt, h1', one_mul, hx h2']
  have hk : HasCompactSupport (χ : ℝ → ℝ) := χ.hasCompactSupport
  -- the `s` derivative
  have W1 := hs.mul_s hu hgs hχc
  have W2 := (hT.smPer.hasWeakDeriv_s).mul_s (hT.memLp 2) (hT.ds.memLp 2) hχc
  have W2' := W2.congr_ae hE.symm (ae_eq_refl _)
  have Us := W1.ae_eq W2'
    ((saQW_memLp_mul hu hχ'c.continuous hk.deriv).add (saQW_memLp_mul hgs hχc.continuous hk))
    (((hT.mul_s hχ'c).memLp 2).add ((hT.ds.mul_s hχc).memLp 2))
  -- the `t` derivative
  have V1 := ht.mul_s_t hχc
  have V2 := (hT.smPer.hasWeakDeriv_t).mul_s_t hχc
  have V2' := V2.congr_ae hE.symm (ae_eq_refl _)
  have Ut := V1.ae_eq V2' (saQW_memLp_mul hgt hχc.continuous hk) ((hT.dt.mul_s hχc).memLp 2)
  filter_upwards [Us, Ut] with x e1 e2 hx
  have hx1 : χ x.1 = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hx)
  have hev1 : (χ : ℝ → ℝ) =ᶠ[𝓝 x.1] fun _ => 1 := by
    filter_upwards [isOpen_ball.mem_nhds hx] with s hs'
    exact χ.one_of_mem_closedBall (ball_subset_closedBall hs')
  have hx2 : deriv (χ : ℝ → ℝ) x.1 = 0 := by rw [hev1.deriv_eq, deriv_const]
  have hev2 : Ft =ᶠ[𝓝 x] F := by
    have hb : ball c r ⊆ closedBall c r2 := by
      refine (ball_subset_closedBall).trans (closedBall_subset_closedBall ?_)
      simp only [r2]; linarith
    filter_upwards [(isOpen_ball.preimage continuous_fst).mem_nhds hx] with y hy
    simp only [hFt, χt.one_of_mem_closedBall (hb hy), one_mul]
  have hd : fderiv ℝ Ft x = fderiv ℝ F x := hev2.fderiv_eq
  simp only [hx1, hx2, zero_mul, one_mul, zero_add] at e1 e2
  refine ⟨e1.trans ?_, e2.trans ?_⟩
  · simp only [Ds, hd]
  · simp only [Dt, hd]

/-- **Local uniqueness of weak derivatives on a strip**: if `u ∈ L²` has the weak derivatives
`g_s, g_t ∈ L²` on `ℝ × S¹` and agrees almost everywhere on `(a, b) × S¹` with a function `F`,
smooth on the strip and `1`-periodic in `t`, then `g_s = ∂_s F` and `g_t = ∂_t F` almost
everywhere on the strip. -/
theorem saQW_weak_local {u gs gt F : ℝ × ℝ → ℝ} (hs : HasWeakDeriv 1 0 u gs)
    (ht : HasWeakDeriv 0 1 u gt) (hu : MemLp u 2 cyl) (hgs : MemLp gs 2 cyl)
    (hgt : MemLp gt 2 cyl) {a b : ℝ} (hab : a < b) (hF : ContDiffOn ℝ ∞ F {x | x.1 ∈ Ioo a b})
    (hper : ∀ s t, F (s, t + 1) = F (s, t)) (hae : ∀ᵐ x ∂cyl, x.1 ∈ Ioo a b → u x = F x) :
    ∀ᵐ x ∂cyl, x.1 ∈ Ioo a b → gs x = Ds F x ∧ gt x = Dt F x := by
  set c := (a + b) / 2
  set ρ := (b - a) / 2
  have hρ : 0 < ρ := by simp only [ρ]; linarith
  have hball : ball c ρ = Ioo a b := by
    rw [Real.ball_eq_Ioo]
    congr 1 <;> simp only [c, ρ] <;> ring
  rw [← hball] at hF hae ⊢
  have key : ∀ n : ℕ, ∀ᵐ x ∂cyl, x.1 ∈ ball c (ρ - ρ / (n + 2)) →
      gs x = Ds F x ∧ gt x = Dt F x := by
    intro n
    have hn : (0 : ℝ) < n + 2 := by positivity
    have h1 : ρ / (n + 2) < ρ := div_lt_self hρ (by linarith)
    exact saQW_weak_local_ball hs ht hu hgs hgt (by linarith) (by linarith [div_pos hρ hn]) hF
      hper hae
  filter_upwards [ae_all_iff.2 key] with x hx hxb
  have hd : dist x.1 c < ρ := hxb
  obtain ⟨n, hn⟩ := exists_nat_gt (ρ / (ρ - dist x.1 c))
  refine hx n ?_
  change dist x.1 c < ρ - ρ / (n + 2)
  have hpos : 0 < ρ - dist x.1 c := by linarith
  have hn2 : (0 : ℝ) < n + 2 := by positivity
  have : ρ / (n + 2) < ρ - dist x.1 c := by
    rw [div_lt_iff₀ hn2]
    rw [div_lt_iff₀ hpos] at hn
    nlinarith
  linarith

end GWMemoir
