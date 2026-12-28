import SFT.Compactness.SurfaceDiscs

/-!
# Finitely many points which make the area on long cylinders small

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 10.2.3, C2.  There marked points are added on the long cylinders of the thin part until the energy on each cylinder of bounded length is small; the
number of steps is bounded, since each step uses a least amount of energy.  Here the points are chosen for a single curve, before any limit, and the same points serve for the discs of 10.2.1 and for the cylinders.  The statement and the proof are ours.

A holomorphic cylinder in the surface `X` is given by a holomorphic chart `φ` which contains the circles `{e^{-2π(s + it)}}` with `s` in an interval; its points are `X.polar φ (s, t)`.  A window `{|s - s₀| ≤ L}` is covered by the images of finitely many
discs `z ↦ φ⁻¹(e^{b + z})`, `|z| < 1/2`, and their number depends on `L` only.  Each of them is the smaller part of a holomorphic embedding of the unit disc, whose image lies in the window of half length `L + 1`.  So points which meet all discs with a large area meet all cylinders
with a window of large area.

* `HolChart.trans_plane`: a holomorphic chart, followed by a holomorphic chart of the plane.
* `expDisc`: the chart `φ⁻¹(e^{b + z}) ↦ z`.
* **`exists_points_meeting_large_cylinders`**: for `ħ₁, ħ₂ > 0`, `L` and `Λ` there is `K` such that for every measure without atoms on `X` with total mass at most `Λ` there are at most `K` points as follows. Each holomorphic disc which avoids them has area less than `ħ₁` on `D(1/2)`, and
  on each holomorphic cylinder which avoids them all windows of half length `L`, at distance at least `1` from the ends, have area less than `ħ₂`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

open Set Function Filter Topology Metric MeasureTheory GWMemoir GWMemoir.General
open scoped Real ENNReal Manifold ContDiff

noncomputable section

namespace SFT.Compactness

/-! ## 1. Discs in a cylinder -/

section Chart

variable {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] {j : AlmostComplexStructure E2 M} {φ : OpenPartialHomeomorph M ℂ}

/-- **A holomorphic chart followed by a holomorphic chart of the plane** is a holomorphic chart. -/
theorem HolChart.trans_plane (hφ : HolChart j φ) {Ψ : OpenPartialHomeomorph ℂ ℂ} (h1 : ∀ z ∈ Ψ.source, ContDiffAt ℂ ∞ Ψ z) (h2 : ∀ z ∈ Ψ.target, ContDiffAt ℂ ∞ Ψ.symm z) : HolChart j (φ.trans Ψ) := by
  have hs : ∀ y ∈ (φ.trans Ψ).source, y ∈ φ.source ∧ φ y ∈ Ψ.source := fun y hy => by rwa [OpenPartialHomeomorph.trans_source] at hy
  refine ⟨fun y hy => ?_, fun z hz => ?_, fun y hy v => ?_⟩
  · exact ContMDiffAt.comp y (g := Ψ) (f := φ) ((h1 _ (hs y hy).2).restrict_scalars ℝ).contMDiffAt (hφ.smooth y (hs y hy).1)
  · rw [OpenPartialHomeomorph.trans_target] at hz
    exact ContMDiffAt.comp z (g := φ.symm) (f := Ψ.symm) (hφ.smooth_symm _ hz.2) ((h2 _ hz.1).restrict_scalars ℝ).contMDiffAt
  · obtain ⟨hy1, hy2⟩ := hs y hy
    have d1 : HasDerivAt Ψ (deriv Ψ (φ y)) (φ y) := ((h1 _ hy2).differentiableAt (by simp)).hasDerivAt
    have d2 := (d1.complexToReal_fderiv.hasMFDerivAt).comp y ((hφ.smooth y hy1).mdifferentiableAt (by simp)).hasMFDerivAt
    have e : ∀ v : E2, dc (φ.trans Ψ) y v = deriv Ψ (φ y) * dc φ y v := fun v => by
      refine (congrArg (fun A : E2 →L[ℝ] ℂ => A v) (HasMFDerivAt.mfderiv (f := φ.trans Ψ) d2)).trans ?_
      rfl
    have e3 : dc φ y (j.J y v) = Complex.I * dc φ y v := hφ.holo y hy1 v
    refine (e _).trans ((congrArg (deriv Ψ (φ y) * ·) e3).trans ?_)
    refine Eq.trans ?_ (congrArg (Complex.I * ·) (e v)).symm
    ring

/-- The chart `e^{b + z} ↦ z` of the plane, for `|Im z| < π`. -/
def expDisc (b : ℂ) : OpenPartialHomeomorph ℂ ℂ := (Complex.expOpenPartialHomeomorph.trans (Homeomorph.mulLeft₀ (Complex.exp b) (Complex.exp_ne_zero b)).toOpenPartialHomeomorph).symm

theorem expDisc_symm (b z : ℂ) : (expDisc b).symm z = Complex.exp (b + z) := (Complex.exp_add b z).symm

theorem expDisc_target (b : ℂ) : (expDisc b).target = {z | z.im ∈ Ioo (-π) π} := by
  ext z; simp [expDisc, Complex.expOpenPartialHomeomorph]

theorem ball_subset_expDisc (b : ℂ) : ball 0 1 ⊆ (expDisc b).target := fun z hz => by
  rw [expDisc_target]
  have h1 := (Complex.abs_im_le_norm z).trans_lt (mem_ball_zero_iff.1 hz)
  have h2 := Real.pi_gt_three
  exact ⟨by linarith [(abs_lt.1 h1).1], by linarith [(abs_lt.1 h1).2]⟩

theorem HolChart.expDisc (hφ : HolChart j φ) (b : ℂ) : HolChart j (φ.trans (expDisc b)) := by
  refine HolChart.trans_plane hφ (fun z hz => ?_) fun z _ => ?_
  · have h1 : (Complex.exp b)⁻¹ * z ∈ Complex.slitPlane := by simpa [SFT.Compactness.expDisc, Complex.expOpenPartialHomeomorph] using hz
    exact ContDiffAt.comp (𝕜 := ℂ) z (g := Complex.log) (f := fun z => (Complex.exp b)⁻¹ * z) (Complex.contDiffAt_log h1) (contDiffAt_const.mul contDiffAt_id)
  · exact (Complex.contDiff_exp.comp (contDiff_const.add contDiff_id)).contDiffAt.congr_of_eventuallyEq (Eventually.of_forall (expDisc_symm b))

end Chart

/-! ## 2. The points -/

/-- The window `{|s - s₀| ≤ L}` is covered by the discs `e^{-2π s₀ + q + z}`, `|z| < 1/2`, for finitely many `q`, whose number depends on `L` only; the discs with `|z| < 1` lie in the window of half length `L + 1`. -/
theorem exists_cover_window (L : ℝ) : ∃ t : Finset ℂ, ∀ s₀ : ℝ, (∀ p : ℝ × ℝ, |p.1 - s₀| ≤ L → ∃ q ∈ t, ∃ z ∈ ball (0 : ℂ) (1 / 2), expPolar p = Complex.exp ((-2 * π * s₀ : ℝ) + q + z)) ∧
    ∀ q ∈ t, ∀ z ∈ ball (0 : ℂ) 1, ∃ p : ℝ × ℝ, |p.1 - s₀| < L + 1 ∧ expPolar p = Complex.exp ((-2 * π * s₀ : ℝ) + q + z) := by
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  have hZ : IsCompact (Icc (-(2 * π * L)) (2 * π * L) ×ℂ Icc (-π) π) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨t, htZ, htf, hcov⟩ := hZ.finite_cover_balls (e := 1 / 2) (by norm_num)
  lift t to Finset ℂ using htf
  refine ⟨t, fun s₀ => ⟨fun p hp => ?_, fun q hq z hz => ?_⟩⟩
  · set w : ℂ := Complex.exp (-2 * π * ((p.1 - s₀ : ℝ) + p.2 * Complex.I)) with hw
    have hw0 : w ≠ 0 := Complex.exp_ne_zero _
    have h1 : Complex.log w ∈ Icc (-(2 * π * L)) (2 * π * L) ×ℂ Icc (-π) π := by
      refine Complex.mem_reProdIm.2 ⟨?_, (Complex.neg_pi_lt_log_im w).le, Complex.log_im_le_pi w⟩
      have h2 : (Complex.log w).re = -2 * π * (p.1 - s₀) := by
        rw [Complex.log_re, hw, Complex.norm_exp, Real.log_exp]
        simp
      rw [h2]
      constructor <;> nlinarith [abs_le.1 hp]
    obtain ⟨q, hq, h2⟩ := mem_iUnion₂.1 (hcov h1)
    refine ⟨q, hq, Complex.log w - q, by rwa [mem_ball_zero_iff, ← mem_ball_iff_norm], ?_⟩
    rw [show ((-2 * π * s₀ : ℝ) : ℂ) + q + (Complex.log w - q) = (-2 * π * s₀ : ℝ) + Complex.log w by ring, Complex.exp_add, Complex.exp_log hw0, hw, ← Complex.exp_add, expPolar]
    congr 1; push_cast; ring
  · have hq' := (Complex.mem_reProdIm.1 (htZ hq)).1
    have hz' := abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz))
    refine ⟨(s₀ - (q + z).re / (2 * π), -(q + z).im / (2 * π)), ?_, ?_⟩
    · rw [sub_sub_cancel_left, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), div_lt_iff₀ (by positivity), Complex.add_re, abs_lt]
      constructor <;> nlinarith [hq'.1, hq'.2]
    · rw [expPolar, add_assoc]
      congr 1
      have hc : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hπ.ne'
      conv_rhs => rw [← Complex.re_add_im (q + z)]
      push_cast
      field_simp
      ring

/-- **Finitely many points which meet all discs and all cylinders of large area.**  There are at most `K(ħ₁, ħ₂, L, Λ)` points outside `P` such that:
(i) every holomorphic disc of `X` which avoids `P` and these points has `ν`-area less than `ħ₁` on `D(1/2)`;
(ii) for every holomorphic cylinder `(s, t) ↦ φ⁻¹(e^{-2π(s + it)})` on `{|s - s₀| < L + 1}` which avoids `P` and these points, the window `{|s - s₀| ≤ L}` has `ν`-area less than `ħ₂`. -/
theorem exists_points_meeting_large_cylinders {ħ₁ ħ₂ : ℝ} (h₁ : 0 < ħ₁) (h₂ : 0 < ħ₂) (L Λ : ℝ) : ∃ K : ℕ, ∀ (X : NodedSurface) [MeasurableSpace X.S] [BorelSpace X.S] (ν : Measure X.S) [NullSingletonClass ν], ν univ ≤ ENNReal.ofReal Λ → ∀ P : Set X.S,
    ∃ T : Finset X.S, T.card ≤ K ∧ (∀ x ∈ T, x ∉ P) ∧
      (∀ φ : OpenPartialHomeomorph X.S ℂ, HolChart X.j φ → ball 0 1 ⊆ φ.target → (∀ z ∈ ball (0 : ℂ) 1, φ.symm z ∉ P ∧ φ.symm z ∉ T) → ν (φ.symm '' ball 0 (1 / 2)) < ENNReal.ofReal ħ₁) ∧
      ∀ φ : OpenPartialHomeomorph X.S ℂ, HolChart X.j φ → ∀ s₀ : ℝ, (∀ p : ℝ × ℝ, |p.1 - s₀| < L + 1 → expPolar p ∈ φ.target ∧ X.polar φ p ∉ P ∧ X.polar φ p ∉ T) → ν (X.polar φ '' {p | |p.1 - s₀| ≤ L}) < ENNReal.ofReal ħ₂ := by
  obtain ⟨t, ht⟩ := exists_cover_window L
  set ħ : ℝ := min ħ₁ (ħ₂ / (t.card + 1)) with hħ
  have h0 : 0 < ħ := lt_min h₁ (by positivity)
  obtain ⟨K, hK⟩ := exists_points_meeting_large_holDiscs h0 Λ
  refine ⟨K, fun X _ _ ν _ hν P => ?_⟩
  obtain ⟨T, hT, hTP, H⟩ := hK X ν hν P
  have key : ∀ φ : OpenPartialHomeomorph X.S ℂ, HolChart X.j φ → ball 0 1 ⊆ φ.target → (∀ z ∈ ball (0 : ℂ) 1, φ.symm z ∉ P ∧ φ.symm z ∉ T) → ν (φ.symm '' ball 0 (1 / 2)) < ENNReal.ofReal ħ := fun φ h3 h4 h5 => by
    by_contra h6
    obtain ⟨x, hx, z, hz, rfl⟩ := H φ h3 h4 (by rintro _ hx ⟨z, hz, rfl⟩; exact (h5 z hz).1 hx) (not_lt.1 h6)
    exact (h5 z hz).2 hx
  refine ⟨T, hT, hTP, fun φ h3 h4 h5 => (key φ h3 h4 h5).trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _)), fun φ h3 s₀ h4 => ?_⟩
  obtain ⟨c1, c2⟩ := ht s₀
  let b : ℂ → ℂ := fun q => (-2 * π * s₀ : ℝ) + q
  have hb : ∀ q z, (φ.trans (expDisc (b q))).symm z = φ.symm (Complex.exp (b q + z)) := fun q z => congrArg φ.symm (expDisc_symm (b q) z)
  have hd : ∀ q ∈ t, ν ((φ.trans (expDisc (b q))).symm '' ball 0 (1 / 2)) ≤ ENNReal.ofReal ħ := fun q hq => by
    refine (key _ (HolChart.expDisc h3 (b q)) (fun z hz => ?_) fun z hz => ?_).le
    · obtain ⟨p, hp, e⟩ := c2 q hq z hz
      rw [OpenPartialHomeomorph.trans_target]
      refine ⟨ball_subset_expDisc _ hz, ?_⟩
      rw [mem_preimage, expDisc_symm, ← e]
      exact (h4 p hp).1
    · obtain ⟨p, hp, e⟩ := c2 q hq z hz
      rw [hb, ← e]
      exact (h4 p hp).2
  have hsub : X.polar φ '' {p | |p.1 - s₀| ≤ L} ⊆ ⋃ q ∈ t, (φ.trans (expDisc (b q))).symm '' ball 0 (1 / 2) := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, z, hz, e⟩ := c1 p hp
    exact mem_iUnion₂.2 ⟨q, hq, z, hz, by rw [hb]; exact congrArg φ.symm e.symm⟩
  calc _ ≤ ∑ q ∈ t, ν ((φ.trans (expDisc (b q))).symm '' ball 0 (1 / 2)) := (measure_mono hsub).trans (measure_biUnion_finset_le t _)
    _ ≤ ∑ _q ∈ t, ENNReal.ofReal ħ := Finset.sum_le_sum hd
    _ = ENNReal.ofReal (t.card * ħ) := by rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ < ENNReal.ofReal ħ₂ := by
      refine (ENNReal.ofReal_lt_ofReal_iff h₂).2 ?_
      have h5 : ħ * (t.card + 1) ≤ ħ₂ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
      linarith

end SFT.Compactness
