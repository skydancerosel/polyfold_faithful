import GWMemoir.Reparam255
import GWMemoir.Trans257Shift
import GWMemoir.Comp51

/-!
# Theorem 2.57 near the boundary circles: composition on a collar

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.55 and
Theorem 2.57; Appendix 5.1, p. 135.

In the proof of Theorem 2.57 (Appendix 5.1, p. 135) the embeddings `φ_(a,v)` are replaced by
maps `ψ_(a,v)` which agree with `φ_(a,v)` on `Z_a(-h-h₀-1)`, and the memoir notes that "the
modification from `φ_(a,v)` to `ψ_(a,v)` does not change the sc-smoothness properties in view of
Theorem 2.55".  The part of `Φ` that sees the modification lives on a collar of the boundary
circles of `Z_a`, where the map is a composition with a smooth family of embeddings of a compact
annulus.  This file gives that composition as an sc-smooth family.

**The setting.**  `Ψ : P × ℝ² → ℝ²` is smooth, `ψ_p = Ψ(p, ·)` is the lift of a map of the cylinder
(`Ψ(p, (s, t + 1)) = Ψ(p, (s, t)) + (0, 1)`), and at one parameter `p₀` the derivative of `ψ_{p₀}`
is invertible on the collar `[a, b] × S¹`.  Nothing is assumed about `ψ_p` off the collar, and
`ψ_p` need not extend to a diffeomorphism of the cylinder.

**The ingredients here.**  Each point of the compact set `[a, b] × [0, 1]` has a square on which
`ψ_p` is injective with invertible derivative and moves the circle coordinate by less than `1/8`,
for all `p` near `p₀` (`glue257_local`).  Finitely many squares cover the collar, and smooth bumps
(`glue257_bump`, `glue257_cut`, `glue257_perBump`) give a partition of a cut-off `χ(s)`
subordinate to them.  On each square, after rotations of the circle in the source and in the
target, `u ↦ w_i · (u ∘ ψ_p)` is the operator `rp255_core` of the proof of Theorem 2.55, a change
of disc charts on a compact subset of the open strip; the sum over the squares is the
composition on the collar.

## Main results

* `glue257_local`: the square around a point of the collar, uniformly in `p` near `p₀`.
* `glue257_bump`, `glue257_cut`, `glue257_perBump`: smooth bumps with their supports;
  `glue257_perBump r` is `1`-periodic, positive for `|τ| < r ≤ 1/4`, and `0` outside the
  `r`-neighbourhood of `ℤ`.
* `glue257_cover`, `glue257_piece`: the finite cover of the collar and the operator on one square.
* **`glue257_collar`**: for every smooth `χ` vanishing off `[a - ε, b + ε]`,
  `u ↦ χ(s) · u ∘ ψ_p` is an sc-smooth family on an open `U ∋ p₀`, and composition with `ψ_p`
  respects equality almost everywhere on `{χ ≠ 0}`.
-/

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff ENNReal NNReal

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir.Neck.Trans257

/-! ## 1. A square around each point of the collar -/

section Local

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {Ψ : P × (ℝ × ℝ) → ℝ × ℝ}

/-- The derivative of a slice is the derivative of `Ψ` composed with the inclusion. -/
lemma glue257_fderiv_slice (hΨ : ContDiff ℝ ∞ Ψ) (p : P) (x : ℝ × ℝ) :
    fderiv ℝ (fun y => Ψ (p, y)) x =
      (fderiv ℝ Ψ (p, x)).comp (ContinuousLinearMap.inr ℝ P (ℝ × ℝ)) := by
  have h1 : HasFDerivAt Ψ (fderiv ℝ Ψ (p, x)) (p, x) :=
    ((hΨ.differentiable (by simp)) (p, x)).hasFDerivAt
  have h2 : HasFDerivAt (fun y : ℝ × ℝ => (p, y)) (ContinuousLinearMap.inr ℝ P (ℝ × ℝ)) x :=
    (hasFDerivAt_const p x).prodMk (hasFDerivAt_id x)
  exact (h1.comp x h2).fderiv

lemma glue257_continuous_dslice (hΨ : ContDiff ℝ ∞ Ψ) :
    Continuous fun z : P × (ℝ × ℝ) => fderiv ℝ (fun y => Ψ (z.1, y)) z.2 := by
  have : (fun z : P × (ℝ × ℝ) => fderiv ℝ (fun y => Ψ (z.1, y)) z.2) =
      fun z => (fderiv ℝ Ψ z).comp (ContinuousLinearMap.inr ℝ P (ℝ × ℝ)) := by
    funext z; exact glue257_fderiv_slice hΨ z.1 z.2
  rw [this]
  exact (hΨ.continuous_fderiv (by simp)).clm_comp continuous_const

lemma glue257_differentiable_slice (hΨ : ContDiff ℝ ∞ Ψ) (p : P) :
    Differentiable ℝ fun y => Ψ (p, y) :=
  (hΨ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)

/-- **The square around a point of the collar**: if the derivative of `ψ_{p₀}` is invertible at
`x₀`, there are `0 < r ≤ 1/32` and a neighbourhood `U` of `p₀` such that for `p ∈ U`, `ψ_p` is
injective with invertible derivative on the closed square of half-side `2r` around `x₀`, and
moves the second coordinate there by less than `1/8` from `ψ_{p₀}(x₀)`. -/
theorem glue257_local (hΨ : ContDiff ℝ ∞ Ψ) {p₀ : P} {x₀ : ℝ × ℝ}
    (hdet : (fderiv ℝ (fun y => Ψ (p₀, y)) x₀).det ≠ 0) :
    ∃ r > 0, r ≤ 1 / 32 ∧ ∃ U ∈ 𝓝 p₀, ∀ p ∈ U,
      InjOn (fun y => Ψ (p, y)) (closedBall x₀ (2 * r)) ∧
      (∀ y ∈ closedBall x₀ (2 * r), (fderiv ℝ (fun y => Ψ (p, y)) y).det ≠ 0) ∧
      (∀ y ∈ closedBall x₀ (2 * r), |(Ψ (p, y)).2 - (Ψ (p₀, x₀)).2| < 1 / 8) := by
  set A := fderiv ℝ (fun y => Ψ (p₀, y)) x₀ with hA
  set e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    (LinearMap.equivOfDetNeZero A.toLinearMap hdet).toContinuousLinearEquiv with he
  have heA : (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = A := by
    ext <;> rfl
  set N : ℝ≥0 := ‖(e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖₊⁻¹ with hN
  have hN0 : 0 < N := by
    have hne : (e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) ≠ 0 := by
      intro h0
      have := congrArg (fun f : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => f (e (1, 0))) h0
      simp at this
    rw [hN]
    exact inv_pos.2 (nnnorm_pos.2 hne)
  set c : ℝ≥0 := N / 2 with hc
  have hc0 : (0 : ℝ) < c := by
    rw [hc]; simp only [NNReal.coe_div, NNReal.coe_ofNat]; exact div_pos hN0 two_pos
  have hcN : c < N := by rw [hc]; exact NNReal.half_lt_self hN0.ne'
  -- the open set of good points `(p, y)`
  have hd := glue257_continuous_dslice hΨ
  have hGo : IsOpen {z : P × (ℝ × ℝ) | ‖fderiv ℝ (fun y => Ψ (z.1, y)) z.2 - A‖ < c ∧
      (fderiv ℝ (fun y => Ψ (z.1, y)) z.2).det ≠ 0 ∧
      |(Ψ z).2 - (Ψ (p₀, x₀)).2| < 1 / 8} := by
    have h1 : IsOpen {z : P × (ℝ × ℝ) | ‖fderiv ℝ (fun y => Ψ (z.1, y)) z.2 - A‖ < c} :=
      isOpen_lt (continuous_norm.comp (hd.sub continuous_const)) continuous_const
    have h2 : IsOpen {z : P × (ℝ × ℝ) | (fderiv ℝ (fun y => Ψ (z.1, y)) z.2).det ≠ 0} :=
      isOpen_ne_fun (ContinuousLinearMap.continuous_det.comp hd) continuous_const
    have h3 : IsOpen {z : P × (ℝ × ℝ) | |(Ψ z).2 - (Ψ (p₀, x₀)).2| < 1 / 8} :=
      isOpen_lt (continuous_abs.comp ((continuous_snd.comp hΨ.continuous).sub
        continuous_const)) continuous_const
    exact h1.inter (h2.inter h3)
  have hGm : ((p₀, x₀) : P × (ℝ × ℝ)) ∈ {z : P × (ℝ × ℝ) |
      ‖fderiv ℝ (fun y => Ψ (z.1, y)) z.2 - A‖ < c ∧
      (fderiv ℝ (fun y => Ψ (z.1, y)) z.2).det ≠ 0 ∧
      |(Ψ z).2 - (Ψ (p₀, x₀)).2| < 1 / 8} := by
    refine ⟨?_, hdet, ?_⟩
    · change ‖A - A‖ < c
      rw [sub_self, norm_zero]; exact hc0
    · simp
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 (hGo.mem_nhds hGm)
  obtain ⟨ρ, hρ, hρV⟩ := Metric.mem_nhds_iff.1 hV
  set r := min (ρ / 4) (1 / 32) with hr
  have hr0 : 0 < r := lt_min (by linarith) (by norm_num)
  have hsub : closedBall x₀ (2 * r) ⊆ V := fun y hy => hρV (by
    rw [mem_ball]; rw [mem_closedBall] at hy
    have : 2 * r ≤ ρ / 2 := by have := min_le_left (ρ / 4) (1 / 32); linarith
    linarith)
  refine ⟨r, hr0, min_le_right _ _, U, hU, fun p hp => ⟨?_, fun y hy => ?_, fun y hy => ?_⟩⟩
  · have hal : ApproximatesLinearOn (fun y => Ψ (p, y)) (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
        (closedBall x₀ (2 * r)) c := by
      intro y hy y' hy'
      rw [heA]
      exact (convex_closedBall x₀ (2 * r)).norm_image_sub_le_of_norm_fderiv_le'
        (f := fun y => Ψ (p, y)) (φ := A) (C := c)
        (fun z _ => glue257_differentiable_slice hΨ p z)
        (fun z hz => (hUV (mk_mem_prod hp (hsub hz))).1.le) hy' hy
    exact hal.injOn (Or.inr hcN)
  · exact (hUV (mk_mem_prod hp (hsub hy))).2.1
  · exact (hUV (mk_mem_prod hp (hsub hy))).2.2

end Local

/-! ## 2. Bumps and a partition of the cut-off -/

section Bump

/-- `u ↦ β(1 - u²)`, positive exactly for `|u| < 1`. -/
def glue257_bump (u : ℝ) : ℝ := Real.smoothTransition (1 - u ^ 2)

/-- `u ↦ β((4 - u²)/3)`: `1` for `|u| ≤ 1`, `0` for `|u| ≥ 2`. -/
def glue257_cut (u : ℝ) : ℝ := Real.smoothTransition ((4 - u ^ 2) / 3)

/-- The periodic bump `τ ↦ β(cos 2πτ - cos 2πr)`, positive for `|τ| < r`. -/
def glue257_perBump (r τ : ℝ) : ℝ :=
  Real.smoothTransition (Real.cos (2 * Real.pi * τ) - Real.cos (2 * Real.pi * r))

lemma glue257_contDiff_bump : ContDiff ℝ ∞ glue257_bump :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp (by fun_prop)

lemma glue257_contDiff_cut : ContDiff ℝ ∞ glue257_cut :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp (by fun_prop)

lemma glue257_contDiff_perBump (r : ℝ) : ContDiff ℝ ∞ (glue257_perBump r) :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp
    ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).sub contDiff_const)

lemma glue257_bump_nonneg (u : ℝ) : 0 ≤ glue257_bump u := Real.smoothTransition.nonneg _

lemma glue257_perBump_nonneg (r τ : ℝ) : 0 ≤ glue257_perBump r τ := Real.smoothTransition.nonneg _

lemma glue257_bump_pos {u : ℝ} (hu : |u| < 1) : 0 < glue257_bump u := by
  refine Real.smoothTransition.pos_of_pos ?_
  have : u ^ 2 < 1 := by
    have := sq_abs u ▸ (pow_lt_one₀ (abs_nonneg u) hu two_ne_zero)
    simpa using this
  linarith

lemma glue257_bump_eq_zero {u : ℝ} (hu : 1 ≤ |u|) : glue257_bump u = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : 1 ≤ u ^ 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg u]
  linarith

lemma glue257_cut_one {u : ℝ} (hu : |u| ≤ 1) : glue257_cut u = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : u ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
  rw [le_div_iff₀ (by norm_num)]; linarith

lemma glue257_cut_eq_zero {u : ℝ} (hu : 2 ≤ |u|) : glue257_cut u = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : 4 ≤ u ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
  rw [div_nonpos_iff]; right; constructor <;> linarith

lemma glue257_perBump_int (r τ : ℝ) (k : ℤ) : glue257_perBump r (τ + k) = glue257_perBump r τ := by
  simp only [glue257_perBump]
  congr 2
  rw [show 2 * Real.pi * (τ + k) = 2 * Real.pi * τ + k * (2 * Real.pi) by ring]
  exact Real.cos_periodic.int_mul k _

lemma glue257_perBump_pos {r τ : ℝ} (hr : r ≤ 1 / 4) (hτ : |τ| < r) : 0 < glue257_perBump r τ := by
  refine Real.smoothTransition.pos_of_pos (sub_pos.2 ?_)
  have hpi := Real.pi_pos
  have e : Real.cos (2 * Real.pi * τ) = Real.cos (2 * Real.pi * |τ|) := by
    rcases abs_cases τ with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]
    · rw [h, mul_neg, Real.cos_neg]
  rw [e]
  have h0 : 0 ≤ |τ| := abs_nonneg τ
  refine Real.strictAntiOn_cos ⟨by positivity, ?_⟩ ⟨by nlinarith, ?_⟩ ?_
  · nlinarith
  · nlinarith
  · nlinarith

lemma glue257_perBump_supp {r τ : ℝ} (hr0 : 0 < r) (hne : glue257_perBump r τ ≠ 0) :
    ∃ k : ℤ, |τ - k| < r := by
  refine ⟨round τ, ?_⟩
  by_contra hlt
  push Not at hlt
  apply hne
  refine Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ?_)
  set τ' := τ - round τ with hτ'
  have hpi := Real.pi_pos
  have h12 := abs_sub_round τ
  have e : Real.cos (2 * Real.pi * τ) = Real.cos (2 * Real.pi * |τ'|) := by
    have e1 : Real.cos (2 * Real.pi * τ) = Real.cos (2 * Real.pi * τ') := by
      rw [hτ', show 2 * Real.pi * (τ - (round τ : ℤ)) =
        2 * Real.pi * τ + (-(round τ) : ℤ) * (2 * Real.pi) by push_cast; ring]
      exact (Real.cos_periodic.int_mul _ _).symm
    rw [e1]
    rcases abs_cases τ' with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]
    · rw [h, mul_neg, Real.cos_neg]
  rw [e]
  have hr1 : r ≤ |τ'| := hlt
  exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by nlinarith⟩
    ⟨by positivity, by nlinarith⟩ (by nlinarith)

end Bump

/-! ## 3. A finite cover of the collar -/

section Cover

/-- The bump at `x₀` of radius `r`: `β(1 - ((s - s₀)/r)²) · β(cos 2π(t - t₀) - cos 2πr)`. -/
def glue257_ρ (r : ℝ) (x₀ x : ℝ × ℝ) : ℝ :=
  glue257_bump ((x.1 - x₀.1) / r) * glue257_perBump r (x.2 - x₀.2)

lemma glue257_contDiff_ρ (r : ℝ) (x₀ : ℝ × ℝ) : ContDiff ℝ ∞ (glue257_ρ r x₀) :=
  (glue257_contDiff_bump.comp ((contDiff_fst.sub contDiff_const).div_const r)).mul
    ((glue257_contDiff_perBump r).comp (contDiff_snd.sub contDiff_const))

lemma glue257_ρ_nonneg (r : ℝ) (x₀ x : ℝ × ℝ) : 0 ≤ glue257_ρ r x₀ x :=
  mul_nonneg (glue257_bump_nonneg _) (glue257_perBump_nonneg _ _)

lemma glue257_ρ_self {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 4) (x₀ : ℝ × ℝ) :
    0 < glue257_ρ r x₀ x₀ := by
  unfold glue257_ρ
  simp only [sub_self, zero_div]
  exact mul_pos (glue257_bump_pos (by simp)) (glue257_perBump_pos hr (by simpa using hr0))

lemma glue257_ρ_int (r : ℝ) (x₀ x : ℝ × ℝ) (k : ℤ) :
    glue257_ρ r x₀ (x.1, x.2 + k) = glue257_ρ r x₀ x := by
  unfold glue257_ρ
  rw [show x.2 + k - x₀.2 = x.2 - x₀.2 + k by ring, glue257_perBump_int]

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {Ψ : P × (ℝ × ℝ) → ℝ × ℝ}

/-- **A finite cover of the collar `[a, b] × S¹` by squares**, uniformly for `p` near `p₀`, and a
thickening `[a - ε, b + ε] × S¹` on which the bumps of the cover have positive sum. -/
theorem glue257_cover (hΨ : ContDiff ℝ ∞ Ψ) {p₀ : P} {a b : ℝ} (hab : a ≤ b)
    (hdet : ∀ x : ℝ × ℝ, x.1 ∈ Icc a b → (fderiv ℝ (fun y => Ψ (p₀, y)) x).det ≠ 0) :
    ∃ t : Finset (ℝ × ℝ), ∃ r : ℝ × ℝ → ℝ, ∃ U : Set P, ∃ ε > (0 : ℝ),
      IsOpen U ∧ p₀ ∈ U ∧ (∀ x₀ ∈ t, 0 < r x₀ ∧ r x₀ ≤ 1 / 32) ∧
      (∀ x₀ ∈ t, ∀ p ∈ U, InjOn (fun y => Ψ (p, y)) (closedBall x₀ (2 * r x₀)) ∧
        (∀ y ∈ closedBall x₀ (2 * r x₀), (fderiv ℝ (fun y => Ψ (p, y)) y).det ≠ 0) ∧
        (∀ y ∈ closedBall x₀ (2 * r x₀), |(Ψ (p, y)).2 - (Ψ (p₀, x₀)).2| < 1 / 8)) ∧
      ∀ x : ℝ × ℝ, x.1 ∈ Icc (a - ε) (b + ε) → 0 < ∑ x₀ ∈ t, glue257_ρ (r x₀) x₀ x := by
  set A : Set (ℝ × ℝ) := Icc a b ×ˢ Icc 0 1 with hA_def
  have hA : IsCompact A := isCompact_Icc.prod isCompact_Icc
  have hloc : ∀ x₀ ∈ A, ∃ r > 0, r ≤ 1 / 32 ∧ ∃ U ∈ 𝓝 p₀, ∀ p ∈ U,
      InjOn (fun y => Ψ (p, y)) (closedBall x₀ (2 * r)) ∧
      (∀ y ∈ closedBall x₀ (2 * r), (fderiv ℝ (fun y => Ψ (p, y)) y).det ≠ 0) ∧
      (∀ y ∈ closedBall x₀ (2 * r), |(Ψ (p, y)).2 - (Ψ (p₀, x₀)).2| < 1 / 8) :=
    fun x₀ hx₀ => glue257_local hΨ (hdet x₀ hx₀.1)
  choose! r hr0 hr1 U hU hprop using hloc
  have hO : ∀ x₀ ∈ A, {x | 0 < glue257_ρ (r x₀) x₀ x} ∈ 𝓝 x₀ := fun x₀ hx₀ =>
    (isOpen_lt continuous_const (glue257_contDiff_ρ _ x₀).continuous).mem_nhds
      (glue257_ρ_self (hr0 x₀ hx₀) (by linarith [hr1 x₀ hx₀]) x₀)
  obtain ⟨t, htA, hcov⟩ := hA.elim_nhds_subcover _ hO
  have hOo : IsOpen (⋃ x₀ ∈ t, {x | 0 < glue257_ρ (r x₀) x₀ x}) :=
    isOpen_biUnion fun x₀ _ => isOpen_lt continuous_const (glue257_contDiff_ρ _ x₀).continuous
  obtain ⟨ε, hε, hth⟩ := hA.exists_cthickening_subset_open hOo hcov
  have hUt : (⋂ x₀ ∈ t, U x₀) ∈ 𝓝 p₀ :=
    (Filter.biInter_finset_mem t).2 fun x₀ hx₀ => hU x₀ (htA x₀ hx₀)
  refine ⟨t, r, interior (⋂ x₀ ∈ t, U x₀), ε, hε, isOpen_interior,
    mem_of_mem_nhds (interior_mem_nhds.2 hUt),
    fun x₀ hx₀ => ⟨hr0 x₀ (htA x₀ hx₀), hr1 x₀ (htA x₀ hx₀)⟩,
    fun x₀ hx₀ p hp => hprop x₀ (htA x₀ hx₀) p (mem_iInter₂.1 (interior_subset hp) x₀ hx₀),
    fun x hx => ?_⟩
  set y : ℝ × ℝ := (x.1, x.2 - ⌊x.2⌋) with hy
  set z : ℝ × ℝ := (max a (min b x.1), x.2 - ⌊x.2⌋) with hz
  have hzA : z ∈ A :=
    ⟨⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩,
      ⟨Int.fract_nonneg x.2, (Int.fract_lt_one x.2).le⟩⟩
  have hdist : dist y z ≤ ε := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq]
    refine max_le ?_ hε.le
    change |x.1 - max a (min b x.1)| ≤ ε
    have h1 := hx.1; have h2 := hx.2
    rw [abs_le]
    rcases le_total x.1 b with h | h
    · rw [min_eq_right h]
      rcases le_total a x.1 with h' | h'
      · rw [max_eq_right h']; constructor <;> linarith
      · rw [max_eq_left h']; constructor <;> linarith
    · rw [min_eq_left h, max_eq_right hab]; constructor <;> linarith
  have hyO := hth (mem_cthickening_of_dist_le y z ε A hzA hdist)
  obtain ⟨x₀, hx₀t, hpos⟩ := mem_iUnion₂.1 hyO
  have e : ∀ x₀, glue257_ρ (r x₀) x₀ x = glue257_ρ (r x₀) x₀ y := fun x₀ => by
    rw [hy, ← glue257_ρ_int (r x₀) x₀ (x.1, x.2 - ⌊x.2⌋) ⌊x.2⌋]
    simp
  simp_rw [e]
  exact Finset.sum_pos' (fun x₀ _ => glue257_ρ_nonneg _ _ _) ⟨x₀, hx₀t, hpos⟩

end Cover

/-! ## 4. The pieces -/

section Pieces

open Polyfold Polyfold.CylinderSobolev GWMemoir.Reparam255

lemma glue257_rot_eq {θ t θ' t' : ℝ} (h : ∃ k : ℤ, t - θ = t' - θ' + k) : rot θ t = rot θ' t' := by
  obtain ⟨k, hk⟩ := h
  have hk0 : ((k : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨k, by simp⟩
  have e : (t : UnitAddCircle) - (θ : UnitAddCircle) =
      (t' : UnitAddCircle) - (θ' : UnitAddCircle) := by
    rw [← AddCircle.coe_sub, ← AddCircle.coe_sub, hk, AddCircle.coe_add, hk0, add_zero]
  simp only [rot, e]

/-- `t ↦ β((4 - 64 (t - 1/2)²)/3)`: `1` for `|t - 1/2| ≤ 1/8`, `0` for `|t - 1/2| ≥ 1/4`. -/
def glue257_loc (t : ℝ) : ℝ := glue257_cut (8 * (t - 1 / 2))

/-- The bump of a piece, in the coordinates in which its centre is `(s₀, 1/2)`. -/
def glue257_ρc (r s₀ : ℝ) (y : ℝ × ℝ) : ℝ :=
  glue257_bump ((y.1 - s₀) / r) * glue257_perBump r (y.2 - 1 / 2) * glue257_loc y.2

lemma glue257_contDiff_ρc (r s₀ : ℝ) : ContDiff ℝ ∞ (glue257_ρc r s₀) :=
  ((glue257_contDiff_bump.comp ((contDiff_fst.sub contDiff_const).div_const r)).mul
    ((glue257_contDiff_perBump r).comp (contDiff_snd.sub contDiff_const))).mul
    (glue257_contDiff_cut.comp (contDiff_const.mul (contDiff_snd.sub contDiff_const)))

lemma glue257_perBump_small {r τ : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 32)
    (hτ : |τ| < 1 / 2 + 1 / 4) (hne : glue257_perBump r τ ≠ 0) : |τ| < r := by
  obtain ⟨k, hk⟩ := glue257_perBump_supp hr0 hne
  have hk0 : k = 0 := by
    have h1 : |(k : ℝ)| < 1 := by
      calc |(k : ℝ)| = |τ - (τ - k)| := by ring_nf
        _ ≤ |τ| + |τ - k| := abs_sub _ _
        _ < 1 := by linarith
    have h2 : |k| < 1 := by rw [← Int.cast_abs] at h1; exact_mod_cast h1
    exact Int.abs_lt_one_iff.1 h2
  subst hk0
  simpa using hk

/-- The bump of a piece is the bump of the cover after the rotation `t ↦ t - (t₀ - 1/2)`. -/
lemma glue257_ρc_shT {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 32) (x₀ x : ℝ × ℝ) :
    glue257_ρc r x₀.1 (shT 0 (x₀.2 - 1 / 2) x) = glue257_ρ r x₀ x := by
  obtain ⟨k, hk⟩ := rot_int (x₀.2 - 1 / 2) x.2
  have hp : glue257_perBump r (rot (x₀.2 - 1 / 2) x.2 - 1 / 2) =
      glue257_perBump r (x.2 - x₀.2) := by
    rw [hk, show x.2 - (x₀.2 - 1 / 2) + k - 1 / 2 = x.2 - x₀.2 + k by ring, glue257_perBump_int]
  simp only [glue257_ρc, glue257_ρ, shT, sub_zero, hp]
  by_cases h0 : glue257_perBump r (x.2 - x₀.2) = 0
  · rw [h0]; ring
  · have hm := rot_mem (x₀.2 - 1 / 2) x.2
    have hs := glue257_perBump_small hr0 hr (τ := rot (x₀.2 - 1 / 2) x.2 - 1 / 2)
      (by rw [abs_lt]; constructor <;> linarith [hm.1, hm.2]) (by rw [hp]; exact h0)
    have hl : glue257_loc (rot (x₀.2 - 1 / 2) x.2) = 1 := by
      refine glue257_cut_one ?_
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      linarith
    rw [hl, mul_one]

/-- The square of a piece. -/
def glue257_K (r s₀ : ℝ) : Set (ℝ × ℝ) := closedBall (s₀, 1 / 2) r

lemma glue257_K_sub {r : ℝ} (hr : r ≤ 1 / 32) (s₀ : ℝ) : glue257_K r s₀ ⊆ openStrip := by
  intro y hy
  rw [glue257_K, mem_closedBall, Prod.dist_eq] at hy
  have h2 := (le_max_right _ _).trans hy
  rw [Real.dist_eq, abs_le] at h2
  exact ⟨mem_univ _, by constructor <;> linarith [h2.1, h2.2]⟩

lemma glue257_ρc_supp {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 32) (s₀ : ℝ) {y : ℝ × ℝ}
    (hy : glue257_ρc r s₀ y ≠ 0) : y ∈ glue257_K r s₀ := by
  simp only [glue257_ρc, ne_eq, mul_eq_zero, not_or] at hy
  obtain ⟨⟨h1, h2⟩, h3⟩ := hy
  have e1 : |(y.1 - s₀) / r| < 1 := by
    by_contra h; exact h1 (glue257_bump_eq_zero (not_lt.1 h))
  have e3 : |8 * (y.2 - 1 / 2)| < 2 := by
    by_contra h; exact h3 (glue257_cut_eq_zero (not_lt.1 h))
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at e3
  have e2 := glue257_perBump_small hr0 hr (by linarith) h2
  rw [abs_div, abs_of_pos hr0, div_lt_one hr0] at e1
  rw [glue257_K, mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le e1.le e2.le

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {Ψ : P × (ℝ × ℝ) → ℝ × ℝ}

/-- The cut-off divided by the sum of the bumps. -/
def glue257_g (χ : ℝ → ℝ) (t : Finset (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  χ x.1 / ∑ x₀ ∈ t, glue257_ρ (r x₀) x₀ x

lemma glue257_g_int (χ : ℝ → ℝ) (t : Finset (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) (x : ℝ × ℝ) (k : ℤ) :
    glue257_g χ t r (x.1, x.2 + k) = glue257_g χ t r x := by
  simp only [glue257_g, glue257_ρ_int]

/-- The weight of a piece, in its own coordinates. -/
def glue257_b (g : ℝ × ℝ → ℝ) (r : ℝ) (x₀ : ℝ × ℝ) (z : P × (ℝ × ℝ)) : ℝ :=
  glue257_ρc r x₀.1 z.2 * g (z.2 + (0, x₀.2 - 1 / 2))

/-- The map of a piece, in its own coordinates. -/
def glue257_Ψi (Ψ : P × (ℝ × ℝ) → ℝ × ℝ) (β : ℝ) (x₀ : ℝ × ℝ) (z : P × (ℝ × ℝ)) : ℝ × ℝ :=
  Ψ (z.1, z.2 + (0, x₀.2 - 1 / 2)) - (0, β)

lemma glue257_shT_add (α : ℝ) (x : ℝ × ℝ) : ∃ k : ℤ, shT 0 α x + (0, α) = (x.1, x.2 + k) := by
  obtain ⟨k, hk⟩ := rot_int α x.2
  exact ⟨k, by ext <;> simp [shT, hk]; ring⟩

lemma glue257_b_shT {g : ℝ × ℝ → ℝ} (hg : ∀ (x : ℝ × ℝ) (k : ℤ), g (x.1, x.2 + k) = g x)
    {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 32) (x₀ x : ℝ × ℝ) (p : P) :
    glue257_b g r x₀ (p, shT 0 (x₀.2 - 1 / 2) x) = glue257_ρ r x₀ x * g x := by
  obtain ⟨k, hk⟩ := glue257_shT_add (x₀.2 - 1 / 2) x
  simp only [glue257_b]
  rw [glue257_ρc_shT hr0 hr, hk, hg]

lemma glue257_Ψi_shT (hper : ∀ p s t, Ψ (p, (s, t + 1)) = Ψ (p, (s, t)) + (0, 1)) (β : ℝ)
    (x₀ x : ℝ × ℝ) (p : P) :
    shT 0 (-β) (glue257_Ψi Ψ β x₀ (p, shT 0 (x₀.2 - 1 / 2) x)) =
      GWMemoir.Comp51.c51_bar (fun y => Ψ (p, y)) x := by
  obtain ⟨k, hk⟩ := glue257_shT_add (x₀.2 - 1 / 2) x
  have hP : GWMemoir.Comp51.c51_Per fun y => Ψ (p, y) := fun s t => hper p s t
  have e := hP.int x.1 x.2 k
  simp only [glue257_Ψi]
  rw [hk, e]
  simp only [shT, GWMemoir.Comp51.c51_bar, GWMemoir.Comp51.c51_w, Prod.fst_sub, Prod.fst_add,
    Prod.snd_sub, Prod.snd_add, sub_zero, add_zero]
  congr 1
  exact glue257_rot_eq ⟨k, by ring⟩

/-- **The hypotheses of Theorem 2.55 for a piece.** -/
theorem glue257_pieceHyp (hΨ : ContDiff ℝ ∞ Ψ) {U : Set P} (hU : IsOpen U) {p₀ : P}
    {x₀ : ℝ × ℝ} {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 32)
    (hloc : ∀ p ∈ U, InjOn (fun y => Ψ (p, y)) (closedBall x₀ (2 * r)) ∧
      (∀ y ∈ closedBall x₀ (2 * r), (fderiv ℝ (fun y => Ψ (p, y)) y).det ≠ 0) ∧
      (∀ y ∈ closedBall x₀ (2 * r), |(Ψ (p, y)).2 - (Ψ (p₀, x₀)).2| < 1 / 8))
    {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    rp255_Hyp (glue257_K r x₀.1) U (glue257_b g r x₀)
      (glue257_Ψi Ψ ((Ψ (p₀, x₀)).2 - 1 / 2) x₀) := by
  set α := x₀.2 - 1 / 2
  have hmem : ∀ y ∈ glue257_K r x₀.1, y + (0, α) ∈ closedBall x₀ (2 * r) := fun y hy => by
    rw [glue257_K, mem_closedBall, dist_eq_norm] at hy
    rw [mem_closedBall, dist_eq_norm]
    have e : y + (0, α) - x₀ = y - (x₀.1, 1 / 2) := by
      ext <;> simp [α]; ring
    rw [e]; linarith
  refine ⟨hU, ?_, ?_, ?_, fun p hp => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact ((glue257_contDiff_ρc r x₀.1).comp contDiff_snd).mul
      (hg.comp (contDiff_snd.add contDiff_const))
  · intro z hz
    have : glue257_ρc r x₀.1 z.2 = 0 := by
      by_contra h; exact hz (glue257_ρc_supp hr0 hr x₀.1 h)
    simp [glue257_b, this]
  · exact (hΨ.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const))).sub contDiff_const
  · exact (hΨ.comp (contDiff_const.prodMk (contDiff_id.add contDiff_const))).sub contDiff_const
  · intro y hy y' hy' h
    have h' : Ψ (p, y + (0, α)) = Ψ (p, y' + (0, α)) := by
      have := h; simp only [glue257_Ψi] at this; exact sub_left_injective this
    have := (hloc p hp).1 (hmem y hy) (hmem y' hy') h'
    exact add_right_cancel this
  · intro y hy
    have e : fderiv ℝ (fun y => glue257_Ψi Ψ ((Ψ (p₀, x₀)).2 - 1 / 2) x₀ (p, y)) y =
        fderiv ℝ (fun y => Ψ (p, y)) (y + (0, α)) := by
      simp only [glue257_Ψi]
      rw [fderiv_sub_const]
      exact fderiv_comp_add_right (f := fun y => Ψ (p, y)) (0, α)
    rw [e]
    exact (hloc p hp).2.1 _ (hmem y hy)
  · intro y hy
    have h := (hloc p hp).2.2 _ (hmem y hy)
    rw [abs_lt] at h
    refine ⟨mem_univ _, ?_, ?_⟩ <;>
      simp only [glue257_Ψi, Prod.snd_sub] <;> linarith [h.1, h.2]

end Pieces

/-! ## 5. The composition on the collar -/

section Family

open Polyfold Polyfold.CylinderSobolev GWMemoir.Reparam255

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {Ψ : P × (ℝ × ℝ) → ℝ × ℝ}

/-- **A piece**: `u ↦ w · (u ∘ ψ̄_p)` near one square, as the operator of Theorem 2.55 between
two rotations of the circle (`0` for radii out of range). -/
def glue257_piece (Ψ : P × (ℝ × ℝ) → ℝ × ℝ) (β : ℝ) (g : ℝ × ℝ → ℝ) (r : ℝ) (x₀ : ℝ × ℝ)
    (p : P) : ScOperator (Zs δ h0 hmono ℓ) (Zs δ h0 hmono ℓ) :=
  if h : 0 < r ∧ r ≤ 1 / 32 then
    (tr257_shSc δ h0 hmono ℓ (0, x₀.2 - 1 / 2)).comp
      ((rp255_core (isCompact_closedBall _ _ : IsCompact (glue257_K r x₀.1))
        (glue257_K_sub h.2 x₀.1) ℓ δ h0 hmono (glue257_b g r x₀) (glue257_Ψi Ψ β x₀) p).comp
        (tr257_shSc δ h0 hmono ℓ (0, -β)))
  else ScOperator.zeroOp _ _

/-- A finite sum of families of sc-operators. -/
def glue257_lsum {ι : Type} {X : ScBanach} (T : ι → P → ScOperator X X) :
    List ι → P → ScOperator X X
  | [] => fun _ => ScOperator.zeroOp X X
  | i :: l => fun p => T i p + glue257_lsum T l p

lemma glue257_isScFam_lsum {ι : Type} {X : ScBanach} {n : ℕ} {B : Set P}
    (T : ι → P → ScOperator X X) (l : List ι) (h : ∀ i ∈ l, IsScFam n P X X B (T i)) :
    IsScFam n P X X B (glue257_lsum T l) := by
  induction l with
  | nil => exact isScFam_const n B _
  | cons i l ih =>
    exact (h i (List.mem_cons_self ..)).add (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

lemma glue257_val_lsum {ι : Type} (T : ι → P → ScOperator (Zs δ h0 hmono ℓ) (Zs δ h0 hmono ℓ))
    (l : List ι) (p : P) (m : ℕ) (u : (Zs δ h0 hmono ℓ) m) (w : ι → ℝ × ℝ → ℝ)
    (F : ℝ × ℝ → ℝ)
    (h : ∀ i ∈ l, (valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) (T i p m u) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => w i x * F x) :
    (valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) (glue257_lsum T l p m u) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => (l.map fun i => w i x).sum * F x := by
  induction l with
  | nil =>
    change (valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) 0 : ℝ × ℝ → ℝ) =ᵐ[cyl] _
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 cyl] with x hx
    rw [hx]; simp
  | cons i l ih =>
    change (valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) (T i p m u + glue257_lsum T l p m u) :
      ℝ × ℝ → ℝ) =ᵐ[cyl] _
    erw [map_add]
    filter_upwards [Lp.coeFn_add (valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) (T i p m u))
      (valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) (glue257_lsum T l p m u)),
      h i (List.mem_cons_self ..), ih fun j hj => h j (List.mem_cons_of_mem _ hj)]
      with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, List.map_cons, List.sum_cons]
    ring

variable {δ h0 hmono}

/-- **The value of a piece**: `w · (u ∘ ψ̄_p)` almost everywhere. -/
theorem glue257_val_piece (hΨ : ContDiff ℝ ∞ Ψ)
    (hper : ∀ p s t, Ψ (p, (s, t + 1)) = Ψ (p, (s, t)) + (0, 1)) {U : Set P} (hU : IsOpen U)
    {p₀ : P} {x₀ : ℝ × ℝ} {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 32)
    (hloc : ∀ p ∈ U, InjOn (fun y => Ψ (p, y)) (closedBall x₀ (2 * r)) ∧
      (∀ y ∈ closedBall x₀ (2 * r), (fderiv ℝ (fun y => Ψ (p, y)) y).det ≠ 0) ∧
      (∀ y ∈ closedBall x₀ (2 * r), |(Ψ (p, y)).2 - (Ψ (p₀, x₀)).2| < 1 / 8))
    {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgper : ∀ (x : ℝ × ℝ) (k : ℤ), g (x.1, x.2 + k) = g x) {p : P} (hp : p ∈ U) (m : ℕ)
    (u : (Zs δ h0 hmono ℓ) m) :
    (valCLM (ℓ + m) (δ_nonneg δ h0 hmono m)
        (glue257_piece ℓ δ h0 hmono Ψ ((Ψ (p₀, x₀)).2 - 1 / 2) g r x₀ p m u) : ℝ × ℝ → ℝ)
      =ᵐ[cyl] fun x => glue257_ρ r x₀ x * g x *
        valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) u
          (GWMemoir.Comp51.c51_bar (fun y => Ψ (p, y)) x) := by
  have hH := glue257_pieceHyp hΨ hU hr0 hr hloc hg
  have hK : IsCompact (glue257_K r x₀.1) := isCompact_closedBall _ _
  have hKs := glue257_K_sub hr x₀.1
  have hc := hH.cond p hp
  set α := x₀.2 - 1 / 2 with hα
  set β := (Ψ (p₀, x₀)).2 - 1 / 2 with hβ
  have hd := δ_nonneg δ h0 hmono m
  set v := rp255_opH hK hKs (fun y => glue257_b g r x₀ (p, y))
    (fun y => glue257_Ψi Ψ β x₀ (p, y)) (ℓ + m) hd hd (shH 0 (-β) u) with hv
  have e0 : glue257_piece ℓ δ h0 hmono Ψ β g r x₀ p m u = shH 0 α v := by
    simp only [glue257_piece, dif_pos (show 0 < r ∧ r ≤ 1 / 32 from ⟨hr0, hr⟩)]
    rfl
  rw [e0]
  have e1 := val_shH 0 α v
  have e2 := rp255_coeFn_opH hK hKs (hH.ok hK hp) hd hd (shH 0 (-β) u)
  have e3 := val_shH 0 (-β) u
  have e4 := GWMemoir.ChartChange.comp_ae (D := rp255_cc hK hKs hc) e3
  have hq := (measurePreserving_shT 0 α).quasiMeasurePreserving
  filter_upwards [e1, hq.ae e2, hq.ae e4] with x h1 h2 h4
  rw [h1, h2]
  by_cases hxK : shT 0 α x ∈ glue257_K r x₀.1
  · have h4' := h4 hxK
    simp only [rp255_cc_ψ] at h4'
    rw [h4', glue257_b_shT hgper hr0 hr, glue257_Ψi_shT hper]
  · have hρc : glue257_ρc r x₀.1 (shT 0 α x) = 0 := by
      by_contra h; exact hxK (glue257_ρc_supp hr0 hr _ h)
    have hρ0 : glue257_ρ r x₀ x = 0 := by rw [← glue257_ρc_shT hr0 hr]; exact hρc
    simp only [glue257_b, hρc, hρ0, zero_mul]

/-- **Null sets near a piece**: `ψ̄_p` carries `cyl`-null sets to null sets on the support of the
bump of the piece. -/
theorem glue257_tr_piece (hΨ : ContDiff ℝ ∞ Ψ)
    (hper : ∀ p s t, Ψ (p, (s, t + 1)) = Ψ (p, (s, t)) + (0, 1)) {U : Set P} (hU : IsOpen U)
    {p₀ : P} {x₀ : ℝ × ℝ} {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 32)
    (hloc : ∀ p ∈ U, InjOn (fun y => Ψ (p, y)) (closedBall x₀ (2 * r)) ∧
      (∀ y ∈ closedBall x₀ (2 * r), (fderiv ℝ (fun y => Ψ (p, y)) y).det ≠ 0) ∧
      (∀ y ∈ closedBall x₀ (2 * r), |(Ψ (p, y)).2 - (Ψ (p₀, x₀)).2| < 1 / 8))
    {p : P} (hp : p ∈ U) {f f' : ℝ × ℝ → ℝ} (hf : f =ᵐ[cyl] f') :
    ∀ᵐ x ∂cyl, glue257_ρ r x₀ x ≠ 0 →
      f (GWMemoir.Comp51.c51_bar (fun y => Ψ (p, y)) x) =
        f' (GWMemoir.Comp51.c51_bar (fun y => Ψ (p, y)) x) := by
  have hH := glue257_pieceHyp hΨ hU hr0 hr hloc (g := fun _ => 0) contDiff_const
  have hK : IsCompact (glue257_K r x₀.1) := isCompact_closedBall _ _
  have hKs := glue257_K_sub hr x₀.1
  have hc := hH.cond p hp
  set α := x₀.2 - 1 / 2 with hα
  set β := (Ψ (p₀, x₀)).2 - 1 / 2 with hβ
  have e3 := (measurePreserving_shT 0 (-β)).quasiMeasurePreserving.ae_eq_comp hf
  have e4 := GWMemoir.ChartChange.comp_ae (D := rp255_cc hK hKs hc) e3
  have hq := (measurePreserving_shT 0 α).quasiMeasurePreserving
  filter_upwards [hq.ae e4] with x h hx
  have hxK : shT 0 α x ∈ glue257_K r x₀.1 :=
    glue257_ρc_supp hr0 hr _ (by rw [glue257_ρc_shT hr0 hr]; exact hx)
  have h' := h hxK
  simp only [rp255_cc_ψ, Function.comp] at h'
  rwa [glue257_Ψi_shT hper] at h'

lemma glue257_contDiff_g {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {t : Finset (ℝ × ℝ)}
    {r : ℝ × ℝ → ℝ} {a b : ℝ}
    (hpos : ∀ x : ℝ × ℝ, x.1 ∈ Icc a b → 0 < ∑ x₀ ∈ t, glue257_ρ (r x₀) x₀ x)
    (hχ0 : ∀ s, s ∉ Icc a b → χ s = 0) : ContDiff ℝ ∞ (glue257_g χ t r) := by
  have hS : ContDiff ℝ ∞ fun x => ∑ x₀ ∈ t, glue257_ρ (r x₀) x₀ x :=
    ContDiff.sum fun x₀ _ => glue257_contDiff_ρ _ _
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x.1 ∈ Icc a b
  · exact ((hχ.comp contDiff_fst).contDiffAt).div hS.contDiffAt (hpos x hx).ne'
  · have hO : IsOpen {y : ℝ × ℝ | y.1 ∉ Icc a b} :=
      isClosed_Icc.isOpen_compl.preimage continuous_fst
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hO.mem_nhds hx] with y hy
    simp [glue257_g, hχ0 _ hy]

lemma glue257_sum_g {χ : ℝ → ℝ} {t : Finset (ℝ × ℝ)} {r : ℝ × ℝ → ℝ} {a b : ℝ}
    (hpos : ∀ x : ℝ × ℝ, x.1 ∈ Icc a b → 0 < ∑ x₀ ∈ t, glue257_ρ (r x₀) x₀ x)
    (hχ0 : ∀ s, s ∉ Icc a b → χ s = 0) (x : ℝ × ℝ) :
    ∑ x₀ ∈ t, glue257_ρ (r x₀) x₀ x * glue257_g χ t r x = χ x.1 := by
  rw [← Finset.sum_mul, glue257_g]
  by_cases hx : x.1 ∈ Icc a b
  · exact mul_div_cancel₀ _ (hpos x hx).ne'
  · rw [hχ0 _ hx]; simp

/-- **The composition on a collar** (HWZ, *Applications of Polyfold Theory I*, Appendix 5.1,
p. 135, with Theorem 2.55): let `Ψ` be smooth with `Ψ(p, (s, t + 1)) = Ψ(p, (s, t)) + (0, 1)`, and
let `ψ_{p₀}` have invertible derivative on `[a, b] × S¹`.  There are `ε > 0` and an open `U ∋ p₀`
such that for every smooth `χ(s)` vanishing outside `[a - ε, b + ε]` there is a family `T(p)` of
sc-operators on `H^{ℓ+m,δ_m}(ℝ × S¹)`, in the class `IsScFam n` for every `n` on `U`, with
`T(p) u = χ(s) · u ∘ ψ̄_p` almost everywhere, and `ψ̄_p` carries null sets to null sets on
`{χ ≠ 0}`. -/
theorem glue257_collar (hΨ : ContDiff ℝ ∞ Ψ)
    (hper : ∀ p s t, Ψ (p, (s, t + 1)) = Ψ (p, (s, t)) + (0, 1)) {p₀ : P} {a b : ℝ}
    (hab : a ≤ b)
    (hdet : ∀ x : ℝ × ℝ, x.1 ∈ Icc a b → (fderiv ℝ (fun y => Ψ (p₀, y)) x).det ≠ 0) :
    ∃ ε > (0 : ℝ), ∃ U : Set P, IsOpen U ∧ p₀ ∈ U ∧ ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
      (∀ s, s ∉ Icc (a - ε) (b + ε) → χ s = 0) →
      ∃ T : P → ScOperator (Zs δ h0 hmono ℓ) (Zs δ h0 hmono ℓ),
        (∀ n, IsScFam n P (Zs δ h0 hmono ℓ) (Zs δ h0 hmono ℓ) U T) ∧
        (∀ p ∈ U, ∀ m (u : (Zs δ h0 hmono ℓ) m),
          (valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) (T p m u) : ℝ × ℝ → ℝ) =ᵐ[cyl]
            fun x => χ x.1 * valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) u
              (GWMemoir.Comp51.c51_bar (fun y => Ψ (p, y)) x)) ∧
        (∀ p ∈ U, ∀ f f' : ℝ × ℝ → ℝ, f =ᵐ[cyl] f' → ∀ᵐ x ∂cyl, χ x.1 ≠ 0 →
          f (GWMemoir.Comp51.c51_bar (fun y => Ψ (p, y)) x) =
            f' (GWMemoir.Comp51.c51_bar (fun y => Ψ (p, y)) x)) := by
  obtain ⟨t, r, U, ε, hε, hU, hp₀, hr, hloc, hpos⟩ := glue257_cover hΨ hab hdet
  refine ⟨ε, hε, U, hU, hp₀, fun χ hχ hχ0 => ?_⟩
  set g := glue257_g χ t r with hg_def
  have hg : ContDiff ℝ ∞ g := glue257_contDiff_g hχ hpos hχ0
  have hgper : ∀ (x : ℝ × ℝ) (k : ℤ), g (x.1, x.2 + k) = g x := glue257_g_int χ t r
  set T := glue257_lsum (fun x₀ => glue257_piece ℓ δ h0 hmono Ψ ((Ψ (p₀, x₀)).2 - 1 / 2) g
    (r x₀) x₀) t.toList with hT
  refine ⟨T, fun n => ?_, fun p hp m u => ?_, fun p hp f f' hf => ?_⟩
  · refine glue257_isScFam_lsum _ _ fun x₀ hx₀ => ?_
    have hx₀' := Finset.mem_toList.1 hx₀
    have hH := glue257_pieceHyp hΨ hU (hr x₀ hx₀').1 (hr x₀ hx₀').2 (hloc x₀ hx₀') hg
    have e : glue257_piece ℓ δ h0 hmono Ψ ((Ψ (p₀, x₀)).2 - 1 / 2) g (r x₀) x₀ =
        fun p => (tr257_shSc δ h0 hmono ℓ (0, x₀.2 - 1 / 2)).comp
          ((rp255_core (isCompact_closedBall _ _ : IsCompact (glue257_K (r x₀) x₀.1))
            (glue257_K_sub (hr x₀ hx₀').2 x₀.1) ℓ δ h0 hmono (glue257_b g (r x₀) x₀)
            (glue257_Ψi Ψ ((Ψ (p₀, x₀)).2 - 1 / 2) x₀) p).comp
            (tr257_shSc δ h0 hmono ℓ (0, -((Ψ (p₀, x₀)).2 - 1 / 2)))) := by
      funext p
      simp only [glue257_piece, dif_pos (hr x₀ hx₀')]
    rw [e]
    exact (rp255_isScFam _ _ ℓ δ h0 hmono n hH).sandwich _ _
  · have h := glue257_val_lsum ℓ δ h0 hmono _ t.toList p m u
      (fun x₀ x => glue257_ρ (r x₀) x₀ x * g x)
      (fun x => valCLM (ℓ + m) (δ_nonneg δ h0 hmono m) u
        (GWMemoir.Comp51.c51_bar (fun y => Ψ (p, y)) x))
      fun x₀ hx₀ => by
        have hx₀' := Finset.mem_toList.1 hx₀
        exact glue257_val_piece ℓ hΨ hper hU (hr x₀ hx₀').1 (hr x₀ hx₀').2 (hloc x₀ hx₀') hg
          hgper hp m u
    filter_upwards [h] with x hx
    rw [hx, Finset.sum_map_toList, glue257_sum_g hpos hχ0]
  · have h : ∀ x₀ ∈ t, ∀ᵐ x ∂cyl, glue257_ρ (r x₀) x₀ x ≠ 0 →
        f (GWMemoir.Comp51.c51_bar (fun y => Ψ (p, y)) x) =
          f' (GWMemoir.Comp51.c51_bar (fun y => Ψ (p, y)) x) := fun x₀ hx₀ =>
      glue257_tr_piece hΨ hper hU (hr x₀ hx₀).1 (hr x₀ hx₀).2 (hloc x₀ hx₀) hp hf
    filter_upwards [(Filter.eventually_all_finset t).2 h] with x hx hχx
    have hx1 : x.1 ∈ Icc (a - ε) (b + ε) := by
      by_contra h'; exact hχx (hχ0 _ h')
    obtain ⟨x₀, hx₀, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hpos x hx1).ne'
    exact hx x₀ hx₀ hne

end Family

end GWMemoir.Neck.Trans257
