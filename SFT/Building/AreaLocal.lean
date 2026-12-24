import GWMemoir.General.SurfaceIntegral
import GWMemoir.P1Sol2
import SFT.StableHamiltonian
import SFT.Building.TargetReading

/-!
# The pull-back of a `2`-form near a puncture: a local criterion for integrability

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §3.1 and §3.3: the integrals `∫_C u*ω`. The map `u` has no
limit at a puncture; it is asymptotic to a parametrization of a periodic orbit, and `u*ω` is integrable since `|∂_s u|`
decays and `|∂_t u|` is bounded in polar coordinates `w = e^{-2π(s+it)}`.

* `PolBd f`: for `f : ℂ → F`, near `0` off `0`: `f` is `C¹`, `|Df(w) w| ≤ C |w|^γ` and `|Df(w) iw| ≤ C`, `γ > 0`. The vectors
  `w` and `iw` are `∂_s` and `∂_t` up to the factor `-2π`.
* `alt_le_of_polBd`: an alternating bilinear form of the derivative is then of order `|w|^{γ-2}`.
* `pullOm X ω u`: the field `u*ω` on a surface; `pullOm_chart`: its expression in a chart of `Q`.
* **`exists_density_le`**: if `u` is `C¹` near `x` off `x`, accumulates at `x` on a compact set `K` only, and `f ∘ u` satisfies
  `PolBd` for every smooth function `f` on `Q`, then the density of `u*ω` in the chart at `x` is of order `|y - y₀|^{2γ-2}`.
* **`surfIntegrable_of_density_le`**: a field of alternating forms with such bounds at every point is integrable.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

/-! ## 1. Bounds in the plane -/

section Plane

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `|∂_s f| = O(|w|^γ)` and `|∂_t f| = O(1)` for `f` in polar coordinates at `0`. -/
def PolBd (f : ℂ → F) : Prop :=
  ∃ γ C : ℝ, 0 < γ ∧ 0 ≤ C ∧ ∀ᶠ w in 𝓝[≠] (0 : ℂ), ContDiffAt ℝ 1 f w ∧ ‖fderiv ℝ f w w‖ ≤ C * ‖w‖ ^ γ ∧
    ‖fderiv ℝ f w (Complex.I * w)‖ ≤ C

theorem eventually_punct_nhds {p : ℂ → Prop} (h : ∀ᶠ w in 𝓝[≠] (0 : ℂ), p w) : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∀ᶠ z in 𝓝 w, p z := by
  filter_upwards [eventually_eventually_nhdsWithin.2 h, self_mem_nhdsWithin] with w hw hw0
  rwa [isOpen_compl_singleton.nhdsWithin_eq hw0] at hw

theorem PolBd.congr {f g : ℂ → F} (h : PolBd f) (e : f =ᶠ[𝓝[≠] 0] g) : PolBd g := by
  obtain ⟨γ, C, h1, h2, h3⟩ := h
  refine ⟨γ, C, h1, h2, ?_⟩
  filter_upwards [h3, eventually_punct_nhds e] with w hw he
  rw [← EventuallyEq.fderiv_eq he]
  exact ⟨hw.1.congr_of_eventuallyEq (EventuallyEq.symm he), hw.2⟩

/-- The exponent may be taken `≤ 1`. -/
theorem PolBd.le_one {f : ℂ → F} (h : PolBd f) :
    ∃ γ C : ℝ, 0 < γ ∧ γ ≤ 1 ∧ 0 ≤ C ∧ ∀ᶠ w in 𝓝[≠] (0 : ℂ), ContDiffAt ℝ 1 f w ∧ ‖fderiv ℝ f w w‖ ≤ C * ‖w‖ ^ γ ∧
      ‖fderiv ℝ f w (Complex.I * w)‖ ≤ C := by
  obtain ⟨γ, C, h1, h2, h3⟩ := h
  refine ⟨min γ 1, C, lt_min h1 one_pos, min_le_right _ _, h2, ?_⟩
  filter_upwards [h3, self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos)] with w hw hw0 hw1
  rw [mem_ball_zero_iff] at hw1
  refine ⟨hw.1, hw.2.1.trans (mul_le_mul_of_nonneg_left ?_ h2), hw.2.2⟩
  exact Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.2 hw0) hw1.le (min_le_left _ _)

/-- The bounds for the components with respect to linear functionals give the bounds. -/
theorem polBd_of_clm [FiniteDimensional ℝ F] {f : ℂ → F} (h : ∀ ℓ : F →L[ℝ] ℝ, PolBd fun w => ℓ (f w)) : PolBd f := by
  classical
  set n := Module.finrank ℝ F
  set e : F ≃L[ℝ] (Fin n → ℝ) := (Module.finBasis ℝ F).equivFunL
  choose γ C h1 h1' h2 h3 using fun i : Fin n =>
    (h ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp (e : F →L[ℝ] (Fin n → ℝ)))).le_one
  -- the bounds for `e ∘ f`
  have key : PolBd fun w => e (f w) := by
    obtain ⟨γ₀, hγ₀, hγ⟩ : ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ i, γ₀ ≤ γ i := by
      rcases isEmpty_or_nonempty (Fin n) with hn | hn
      · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
      · obtain ⟨i, hi⟩ := Finite.exists_min γ
        exact ⟨γ i, h1 i, hi⟩
    have hCi : ∀ i, C i ≤ ∑ j, C j := fun i => Finset.single_le_sum (fun j _ => h2 j) (Finset.mem_univ i)
    have hC0 : 0 ≤ ∑ j, C j := Finset.sum_nonneg fun j _ => h2 j
    refine ⟨γ₀, ∑ i, C i, hγ₀, hC0, ?_⟩
    filter_upwards [eventually_all.2 h3, self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos)]
      with w hw hw0 hw1
    rw [mem_ball_zero_iff] at hw1
    have hd : ContDiffAt ℝ 1 (fun w => e (f w)) w := contDiffAt_pi.2 fun i => (hw i).1
    have hf : ∀ i z, fderiv ℝ (fun w => e (f w)) w z i = fderiv ℝ (fun w => e (f w) i) w z := fun i z => by
      have h := (hasFDerivAt_pi'.1 (hd.differentiableAt one_ne_zero).hasFDerivAt i).fderiv
      exact (congrArg (fun L : ℂ →L[ℝ] ℝ => L z) h).symm
    refine ⟨hd, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_, (pi_norm_le_iff_of_nonneg hC0).2 fun i => ?_⟩
    · rw [hf]
      refine (hw i).2.1.trans (mul_le_mul (hCi i) ?_ (by positivity) hC0)
      exact Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.2 hw0) hw1.le (hγ i)
    · rw [hf]
      exact (hw i).2.2.trans (hCi i)
  obtain ⟨γ₀, C₀, h1, h2, h3⟩ := key
  set L : (Fin n → ℝ) →L[ℝ] F := (e.symm : (Fin n → ℝ) →L[ℝ] F)
  refine ⟨γ₀, ‖L‖ * C₀, h1, by positivity, ?_⟩
  filter_upwards [h3] with w hw
  have e1 : f = fun w => L (e (f w)) := funext fun w => (e.symm_apply_apply _).symm
  have e2 : fderiv ℝ f w = L.comp (fderiv ℝ (fun w => e (f w)) w) := by
    conv_lhs => rw [e1]
    exact (L.hasFDerivAt.comp w (hw.1.differentiableAt one_ne_zero).hasFDerivAt).fderiv
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; exact L.contDiff.contDiffAt.comp w hw.1
  · rw [e2, mul_assoc]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hw.2.1 (norm_nonneg _))
  · rw [e2]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hw.2.2 (norm_nonneg _))

/-- A map which is `C¹` at `0` satisfies the bounds. -/
theorem polBd_of_contDiffAt {f : ℂ → F} (h : ContDiffAt ℝ 1 f 0) : PolBd f := by
  have hc : ContinuousAt (fderiv ℝ f) 0 := (h.fderiv_right (m := 0) (by simp)).continuousAt
  have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), ‖fderiv ℝ f w‖ < ‖fderiv ℝ f 0‖ + 1 := hc.norm.eventually_lt_const (by linarith)
  refine ⟨1, ‖fderiv ℝ f 0‖ + 1, one_pos, by positivity, nhdsWithin_le_nhds ?_⟩
  filter_upwards [h1, h.eventually (by simp), ball_mem_nhds (0 : ℂ) one_pos] with w h2 h3 h4
  rw [mem_ball_zero_iff] at h4
  refine ⟨h3, ?_, ?_⟩
  · rw [Real.rpow_one]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h2.le (norm_nonneg _))
  · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) h4.le |>.trans h2.le

/-- **The bound for the area form.** -/
theorem alt_le {B : F →L[ℝ] F →L[ℝ] ℝ} (hB : ∀ a, B a a = 0) {M : ℝ} (hM : ‖B‖ ≤ M) (D : ℂ →L[ℝ] F) {w : ℂ} (hw : w ≠ 0)
    {c₁ c₂ : ℝ} (h1 : ‖D w‖ ≤ c₁) (h2 : ‖D (Complex.I * w)‖ ≤ c₂) :
    |B (D 1) (D Complex.I)| ≤ M * c₁ * c₂ / ‖w‖ ^ 2 := by
  have hanti : ∀ a b, B b a = -B a b := fun a b => by
    have := hB (a + b)
    simp only [map_add, add_apply, hB] at this
    linarith
  have hw1 : w = w.re • (1 : ℂ) + w.im • Complex.I := by apply Complex.ext <;> simp
  have hw2 : Complex.I * w = (-w.im) • (1 : ℂ) + w.re • Complex.I := by apply Complex.ext <;> simp
  have key : B (D w) (D (Complex.I * w)) = ‖w‖ ^ 2 * B (D 1) (D Complex.I) := by
    rw [hw2]
    conv_lhs => enter [1]; rw [hw1]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hB,
      hanti (D 1) (D Complex.I)]
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hw0 : 0 < ‖w‖ ^ 2 := by positivity
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  rw [le_div_iff₀ hw0]
  calc |B (D 1) (D Complex.I)| * ‖w‖ ^ 2 = |B (D w) (D (Complex.I * w))| := by
        rw [key, abs_mul, abs_of_pos hw0]; ring
    _ ≤ ‖B‖ * ‖D w‖ * ‖D (Complex.I * w)‖ := B.le_opNorm₂ _ _
    _ ≤ M * c₁ * c₂ := by
        have := (norm_nonneg _).trans h1
        gcongr

/-- An alternating form on `ℂ`, evaluated on two vectors. -/
theorem alt_plane {B : F →L[ℝ] F →L[ℝ] ℝ} (hB : ∀ a, B a a = 0) (D : ℂ →L[ℝ] F) (z z' : ℂ) :
    B (D z) (D z') = (z.re * z'.im - z.im * z'.re) * B (D 1) (D Complex.I) := by
  have hanti : ∀ a b, B b a = -B a b := fun a b => by
    have := hB (a + b)
    simp only [map_add, add_apply, hB] at this
    linarith
  have h1 : ∀ w : ℂ, w = w.re • (1 : ℂ) + w.im • Complex.I := fun w => by apply Complex.ext <;> simp
  conv_lhs => rw [h1 z, h1 z']
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hB,
    hanti (D 1) (D Complex.I)]
  ring

end Plane

/-! ## 2. Integrable fields from bounds of the densities -/

section Integrable

variable {m : ℕ} {X : NodalSurface m} {σ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ}

/-- The integrability of a density in two charts. -/
theorem integrableOn_change {i j : X.S} (halt : ∀ x a, σ x a a = 0) {K : Set X.S}
    (hK : K ⊆ (extChartAt 𝓘(ℝ, E2) i).source ∩ (extChartAt 𝓘(ℝ, E2) j).source) (h0 : ∀ x ∉ K, σ x = 0)
    (h : IntegrableOn (X.areaDens j σ) (extChartAt 𝓘(ℝ, E2) j).target) :
    IntegrableOn (X.areaDens i σ) (extChartAt 𝓘(ℝ, E2) i).target := by
  set ei := extChartAt 𝓘(ℝ, E2) i with hei
  set ej := extChartAt 𝓘(ℝ, E2) j with hej
  set s := ei.target ∩ ei.symm ⁻¹' ej.source with hs
  have hso : IsOpen s := (continuousOn_extChartAt_symm i).isOpen_inter_preimage
    (isOpen_extChartAt_target i) (isOpen_extChartAt_source j)
  set f : E2 → E2 := ej ∘ ei.symm with hf
  set f' : E2 → E2 →L[ℝ] E2 := fun y => tangentCoordChange 𝓘(ℝ, E2) i j (ei.symm y) with hf'
  have hderiv : ∀ y ∈ s, HasFDerivWithinAt f (f' y) s y := by
    intro y hy
    have h := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℝ, E2)) (x := i) (y := j)
      (z := ei.symm y) ⟨ei.map_target hy.1, hy.2⟩
    rw [ei.right_inv hy.1] at h
    simp only [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h
    exact h.hasFDerivWithinAt
  have hinj : InjOn f s := by
    intro y₁ h₁ y₂ h₂ he
    exact ei.symm.injOn h₁.1 h₂.1 (ej.injOn h₁.2 h₂.2 he)
  have himg : f '' s ⊆ ej.target := by
    rintro _ ⟨y, hy, rfl⟩
    exact ej.map_source hy.2
  have hzi : ∀ y ∈ ei.target \ s, X.areaDens i σ y = 0 := by
    intro y hy
    have hK' : X.areaPt i y ∉ K := fun hk => hy.2 ⟨hy.1, (hK hk).2⟩
    simp [NodalSurface.areaDens, h0 _ hK']
  have h1 := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hso.measurableSet hderiv hinj _).1
    (h.mono_set himg)
  refine IntegrableOn.of_forall_sdiff_eq_zero (h1.congr_fun (fun y hy => ?_) hso.measurableSet)
    (isOpen_extChartAt_target i).measurableSet hzi
  have hj : X.areaPt i y ∈ ej.source := hy.2
  simp only [smul_eq_mul, hf, hf', Function.comp_apply]
  change |(tangentCoordChange 𝓘(ℝ, E2) i j (X.areaPt i y)).det| * X.areaDens j σ (ej (X.areaPt i y)) = X.areaDens i σ y
  set A := tangentCoordChange 𝓘(ℝ, E2) i j (X.areaPt i y)
  have hB := area_bilin_comp ((σ (X.areaPt i y)).bilinearComp (X.areaT j (ej (X.areaPt i y)))
    (X.areaT j (ej (X.areaPt i y)))) (fun a => halt _ _) A
  simp only [ContinuousLinearMap.bilinearComp_apply] at hB
  unfold NodalSurface.areaDens
  rw [NodalSurface.areaPt_extChartAt hj, NodalSurface.areaT_change hy.1 hj, NodalSurface.areaT_change hy.1 hj, hB,
    NodalSurface.areaSgn_change hy.1 hj, ← sign_mul_self A.det]
  ring

/-- The bound of the density of `σ` at `x`: continuous off `x` and of order `|y - y₀|^{2γ - 2}`. -/
def DensBd (X : NodalSurface m) (σ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ) (x : X.S) : Prop :=
  ∃ γ C : ℝ, 0 < γ ∧ 0 ≤ C ∧ ∀ᶠ y in 𝓝[≠] (extChartAt 𝓘(ℝ, E2) x x), ContinuousAt (X.areaDens x σ) y ∧
    |X.areaDens x σ y| ≤ C * ‖y - extChartAt 𝓘(ℝ, E2) x x‖ ^ (2 * γ - 2)

/-- **A field of alternating forms with integrable bounds of the densities at every point is integrable.** -/
theorem surfIntegrable_of_density_le (halt : ∀ x a, σ x a a = 0) (h : ∀ x, DensBd X σ x) : SurfIntegrable X σ := by
  classical
  -- balls on which the bound holds
  have hb : ∀ x : X.S, ∃ r > 0, ball (extChartAt 𝓘(ℝ, E2) x x) r ⊆ (extChartAt 𝓘(ℝ, E2) x).target ∧
      IntegrableOn (X.areaDens x σ) (ball (extChartAt 𝓘(ℝ, E2) x x) r) := by
    intro x
    obtain ⟨γ, C, hγ, hC, h⟩ := h x
    set y₀ := extChartAt 𝓘(ℝ, E2) x x with hy₀
    rw [eventually_nhdsWithin_iff] at h
    obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff_ball.1 (h.and (extChartAt_target_mem_nhds (I := 𝓘(ℝ, E2)) x))
    refine ⟨r, hr, fun y hy => (hrb y hy).2, ?_⟩
    have hrestr : (volume.restrict (ball y₀ r \ {y₀}) : Measure E2) = volume.restrict (ball y₀ r) :=
      Measure.restrict_congr_set (sdiff_null_ae_eq_self (measure_singleton y₀))
    refine Integrable.mono' (areaP_integrableOn_rpow hγ C y₀ r) ?_ ?_
    · rw [← hrestr]
      refine ContinuousOn.aestronglyMeasurable (fun y hy => ?_) (measurableSet_ball.diff (measurableSet_singleton _))
      exact ((hrb y hy.1).1 hy.2).1.continuousWithinAt
    · have hnull : ∀ᵐ y ∂(volume.restrict (ball y₀ r)), y ≠ y₀ :=
        ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (measure_singleton y₀))
      filter_upwards [ae_restrict_mem measurableSet_ball, hnull] with y hy hne
      exact ((hrb y hy).1 hne).2
  choose r hr hrt hint using hb
  set O : X.S → Set X.S := fun x => (extChartAt 𝓘(ℝ, E2) x).source ∩
    extChartAt 𝓘(ℝ, E2) x ⁻¹' ball (extChartAt 𝓘(ℝ, E2) x x) (r x) with hO
  have hOo : ∀ x, IsOpen (O x) := fun x =>
    (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x) isOpen_ball
  obtain ⟨χ, s, h1, h2, h3⟩ := exists_partition X hOo fun x => ⟨mem_extChartAt_source x, mem_ball_self (hr x)⟩
  -- the pieces
  have key : ∀ k, SurfIntegrable X fun y => χ k y • σ y := by
    intro k i ρ hρ hρi
    have halt' : ∀ x a, (ρ x • χ k x • σ x) a a = 0 := fun x a => by simp [halt]
    refine integrableOn_change (j := k) halt' (K := tsupport ρ ∩ tsupport (χ k))
      (fun x hx => ⟨hρi hx.1, (h2 k hx.2).1⟩) (fun x hx => ?_) ?_
    · rcases not_and_or.1 hx with h | h
      · simp [image_eq_zero_of_notMem_tsupport h]
      · simp [image_eq_zero_of_notMem_tsupport h]
    · set g : X.S → ℝ := fun x => ρ x * χ k x with hg
      have hgc : Continuous g := hρ.continuous.mul (h1 k).continuous
      obtain ⟨M, hM⟩ := (isCompact_univ (X := X.S)).exists_bound_of_continuousOn hgc.continuousOn
      have he : X.areaDens k (fun x => ρ x • χ k x • σ x) = fun y => g (X.areaPt k y) * X.areaDens k σ y := by
        funext y
        simp only [NodalSurface.areaDens, smul_apply, smul_eq_mul, hg]; ring
      rw [he]
      have hb : IntegrableOn (fun y => g (X.areaPt k y) * X.areaDens k σ y)
          (ball (extChartAt 𝓘(ℝ, E2) k k) (r k)) := by
        refine Integrable.bdd_mul (c := M) (hint k) ?_ (ae_of_all _ fun y => hM _ (mem_univ _))
        exact (hgc.comp_continuousOn ((continuousOn_extChartAt_symm k).mono (hrt k))).aestronglyMeasurable
          measurableSet_ball
      refine hb.of_forall_sdiff_eq_zero (isOpen_extChartAt_target k).measurableSet fun y hy => ?_
      have : X.areaPt k y ∉ tsupport (χ k) := fun hk => hy.2 (by
        have := (h2 k hk).2
        rwa [mem_preimage, NodalSurface.extChartAt_areaPt hy.1] at this)
      simp [hg, image_eq_zero_of_notMem_tsupport this]
  have e : σ = fun y => ∑ k ∈ s, χ k y • σ y := by
    funext y; rw [← Finset.sum_smul, h3, one_smul]
  rw [e]
  exact SurfIntegrable.finsetSum s fun k _ => key k

/-- Fields which agree off a finite set. -/
theorem areaDens_ae_eq {τ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ} {N : Set X.S} (hN : N.Finite) (h : ∀ x ∉ N, σ x = τ x) (i : X.S)
    (ρ : X.S → ℝ) : (X.areaDens i fun x => ρ x • σ x) =ᵐ[volume.restrict (extChartAt 𝓘(ℝ, E2) i).target]
      X.areaDens i fun x => ρ x • τ x := by
  have h1 : ((extChartAt 𝓘(ℝ, E2) i) '' N).Finite := hN.image _
  have h2 : ∀ᵐ y ∂(volume.restrict (extChartAt 𝓘(ℝ, E2) i).target), y ∉ (extChartAt 𝓘(ℝ, E2) i) '' N :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (h1.measure_zero _))
  filter_upwards [h2, ae_restrict_mem (isOpen_extChartAt_target i).measurableSet] with y hy hyt
  have : X.areaPt i y ∉ N := fun hk => hy ⟨_, hk, NodalSurface.extChartAt_areaPt hyt⟩
  simp only [NodalSurface.areaDens, h _ this]

theorem _root_.GWMemoir.General.SurfIntegrable.congr_finite {τ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ} (hσ : SurfIntegrable X σ)
    {N : Set X.S} (hN : N.Finite) (h : ∀ x ∉ N, σ x = τ x) : SurfIntegrable X τ := fun i ρ hρ hs =>
  (hσ i ρ hρ hs).congr (areaDens_ae_eq hN h i ρ)

/-- **The integral does not depend on the values at finitely many points.** -/
theorem surfaceIntegral_congr_finite {τ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ} {N : Set X.S} (hN : N.Finite)
    (h : ∀ x ∉ N, σ x = τ x) : X.surfaceIntegral σ = X.surfaceIntegral τ := by
  obtain ⟨ρ, s, -, -, hsum⟩ := p1na_surfaceIntegral_eq_sum X
  rw [hsum, hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [NodalSurface.chartIntegral_eq_areaDens, NodalSurface.chartIntegral_eq_areaDens]
  exact integral_congr_ae (areaDens_ae_eq hN h i _)

end Integrable

/-! ## 3. The pull-back of a form on `Q` -/

section Pull

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q]

/-- The field `u*ω` on a surface. -/
def pullOm {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] (om : Form E Q 2) (u : S → Q) (y : S) :
    E2 →L[ℝ] E2 →L[ℝ] ℝ :=
  (twoL E (om (u y))).bilinearComp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y)

variable {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] {om : Form E Q 2} {u v : S → Q} {y : S}

theorem pullOm_apply (a b : E2) : pullOm om u y a b = twoL E (om (u y)) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y : E2 →L[ℝ] E) a)
    ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y : E2 →L[ℝ] E) b) := rfl

theorem pullOm_self (a : E2) : pullOm om u y a a = 0 := twoL_self _ _

theorem pullOm_congr (h : u =ᶠ[𝓝 y] v) : pullOm om u y = pullOm om v y := by
  simp only [pullOm, h.mfderiv_eq, h.eq_of_nhds]

/-- `u*ω` vanishes where the derivative of `u` does. -/
theorem pullOm_eq_zero (h : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y : E2 →L[ℝ] E) = 0) : pullOm om u y = 0 := by
  have h1 : ∀ (B : E →L[ℝ] E →L[ℝ] ℝ) (T : E2 →L[ℝ] E), T = 0 → B.bilinearComp T T = 0 := fun B T hT => by
    ext a b; simp [hT]
  exact h1 _ _ h

/-- `u*ω` in a chart of `Q`. -/
theorem pullOm_chart [IsManifold 𝓘(ℝ, E) ∞ Q] (q : Q) (hu : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) u y)
    (hs : u y ∈ (chartAt E q).source) {f : S → E} (hf : f =ᶠ[𝓝 y] fun z => extChartAt 𝓘(ℝ, E) q (u z)) (a b : E2) :
    pullOm om u y a b = twoL E (formChart om q (extChartAt 𝓘(ℝ, E) q (u y)))
      ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) f y : E2 →L[ℝ] E) a) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) f y : E2 →L[ℝ] E) b) := by
  have key : ∀ T T' : E2 →L[ℝ] E, T' = (coframeAt q (u y)).comp T →
      twoL E (om (u y)) (T a) (T b) = twoL E (formChart om q (extChartAt 𝓘(ℝ, E) q (u y))) (T' a) (T' b) := by
    rintro T _ rfl
    simp only [ContinuousLinearMap.comp_apply]
    rw [twoL_apply, twoL_apply, chartForm_two_at om hs, frameAt_coframeAt hs, frameAt_coframeAt hs]
  refine key _ _ ?_
  have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E q) (u y) :=
    mdifferentiableAt_atlas (I := 𝓘(ℝ, E)) (chart_mem_atlas E q) hs
  have h3 := mfderiv_comp y h2 hu
  rw [mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℝ, E)) hs] at h3
  have h4 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) f y = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (chartAt E q ∘ u) y := by
    refine Filter.EventuallyEq.mfderiv_eq (hf.trans (Eventually.of_forall fun z => ?_))
    simp only [extChartAt, OpenPartialHomeomorph.extend, PartialEquiv.coe_trans, comp_apply]
    rfl
  exact h4.trans h3

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]

/-- Near `q` the chart at `q` is the restriction of a smooth map on `Q`. -/
theorem exists_local_chart (hom : IsSmoothForm om) (q : Q) :
    ∃ (V : Set Q) (f : Q → E) (M : ℝ), IsOpen V ∧ q ∈ V ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f ∧ 0 ≤ M ∧ ∀ p ∈ V,
      p ∈ (chartAt E q).source ∧ f =ᶠ[𝓝 p] extChartAt 𝓘(ℝ, E) q ∧
        ‖twoL E (formChart om q (extChartAt 𝓘(ℝ, E) q p))‖ ≤ M := by
  let b : SmoothBumpFunction 𝓘(ℝ, E) q := Classical.arbitrary _
  have h1 : ContinuousAt (fun p => ‖twoL E (formChart om q (extChartAt 𝓘(ℝ, E) q p))‖) q :=
    ((twoL E).continuous.continuousAt.comp (ContinuousAt.comp (g := formChart om q)
      (hom.contDiffAt q (mem_extChartAt_target q)).continuousAt (continuousAt_extChartAt q))).norm
  have h2 : ∀ᶠ p in 𝓝 q, p ∈ (chartAt E q).source ∧ b p = 1 ∧
      ‖twoL E (formChart om q (extChartAt 𝓘(ℝ, E) q p))‖ < ‖twoL E (formChart om q (extChartAt 𝓘(ℝ, E) q q))‖ + 1 :=
    (Filter.Eventually.and ((chartAt E q).open_source.mem_nhds (mem_chart_source E q)))
      (b.eventuallyEq_one.and (h1.eventually_lt_const (lt_add_one _)))
  obtain ⟨V, hV, hVo, hqV⟩ := _root_.eventually_nhds_iff.1 h2
  refine ⟨V, fun p => b p • extChartAt 𝓘(ℝ, E) q p, _, hVo, hqV, ?_, by positivity, fun p hp =>
    ⟨(hV p hp).1, ?_, (hV p hp).2.2.le⟩⟩
  · exact b.contMDiff_smul ((contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (n := ∞) (x := q)))
  · filter_upwards [hVo.mem_nhds hp] with p' hp'
    rw [(hV p' hp').2.1, one_smul]

/-! ## 4. The density of `u*ω` at a point which `u` need not reach -/

variable {m : ℕ} {X : NodalSurface m}

omit [FiniteDimensional ℝ E] [T2Space Q] in
/-- The contribution of one chart of `Q`. -/
theorem density_le_chart {φ : OpenPartialHomeomorph X.S ℂ} (hφ : P1soHolChart X φ) {x : X.S} (hx : x ∈ φ.source)
    (h0 : φ x = 0) {om : Form E Q 2} (hom : IsSmoothForm om) {u : X.S → Q}
    (hu : ∀ᶠ y in 𝓝[≠] x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u y) (q : Q) {V : Set Q} {f : Q → E} {M : ℝ} (hV : IsOpen V)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) (hM : 0 ≤ M) (hVf : ∀ p ∈ V, p ∈ (chartAt E q).source ∧
      f =ᶠ[𝓝 p] extChartAt 𝓘(ℝ, E) q ∧ ‖twoL E (formChart om q (extChartAt 𝓘(ℝ, E) q p))‖ ≤ M)
    (hP : PolBd fun w => f (u (φ.symm w))) :
    ∃ γ C : ℝ, 0 < γ ∧ 0 ≤ C ∧ ∀ᶠ y in 𝓝[≠] (extChartAt 𝓘(ℝ, E2) x x), u (X.areaPt x y) ∈ V →
      ContinuousAt (X.areaDens x (pullOm om u)) y ∧
      |X.areaDens x (pullOm om u) y| ≤ C * ‖y - extChartAt 𝓘(ℝ, E2) x x‖ ^ (2 * γ - 2) := by
  set y₀ := extChartAt 𝓘(ℝ, E2) x x with hy₀
  obtain ⟨γ, C, hγ, hγ1, hC, hP⟩ := hP.le_one
  have h0t : (0 : ℂ) ∈ φ.target := by rw [← h0]; exact φ.map_source hx
  have hs0 : φ.symm 0 = x := by rw [← h0]; exact φ.left_inv hx
  have hy₀t : y₀ ∈ (extChartAt 𝓘(ℝ, E2) x).target := mem_extChartAt_target x
  have hpt : X.areaPt x y₀ = x := extChartAt_to_inv x
  -- the change of coordinates
  set τ : E2 → ℂ := φ ∘ X.areaPt x with hτ
  have hτ1 : ContDiffAt ℝ 1 τ y₀ := NodalSurface.contDiffAt_comp_areaPt hy₀t (by
    rw [hpt]; exact (hφ.smooth x hx).of_le (by simp))
  have hτ0 : τ y₀ = 0 := by simp only [hτ, comp_apply, hpt, h0]
  set L := ‖fderiv ℝ τ y₀‖ + 1 with hL
  have hL0 : 0 < L := by positivity
  have hLe : ∀ᶠ y in 𝓝 y₀, ‖fderiv ℝ τ y‖ ≤ L :=
    ((hτ1.fderiv_right (m := 0) (by simp)).continuousAt.norm.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le
  set s : ℂ → E2 := fun w => extChartAt 𝓘(ℝ, E2) x (φ.symm w) with hs
  have hs1 : ContDiffAt ℝ 1 s 0 := by
    refine contMDiffAt_iff_contDiffAt.1 ((ContMDiffAt.comp (0 : ℂ) ?_ (hφ.smooth_symm 0 h0t)).of_le (by simp))
    rw [hs0]; exact contMDiffAt_extChartAt
  obtain ⟨K, t, ht, hKt⟩ := hs1.exists_lipschitzOnWith
  have hsrc : ∀ᶠ y in 𝓝 y₀, X.areaPt x y ∈ φ.source :=
    (NodalSurface.continuousAt_areaPt hy₀t).preimage_mem_nhds (by rw [hpt]; exact φ.open_source.mem_nhds hx)
  have hτc : Tendsto τ (𝓝 y₀) (𝓝 0) := by have := hτ1.continuousAt.tendsto; rwa [hτ0] at this
  have hst : ∀ᶠ y in 𝓝 y₀, s (τ y) = y := by
    filter_upwards [hsrc, extChartAt_target_mem_nhds (I := 𝓘(ℝ, E2)) x] with y hy hyt
    simp only [hs, hτ, comp_apply, φ.left_inv hy]
    exact NodalSurface.extChartAt_areaPt hyt
  have hK0 : ∀ᶠ y in 𝓝 y₀, ‖y - y₀‖ ≤ ((K : ℝ) + 1) * ‖τ y‖ := by
    filter_upwards [hst, hτc.eventually ht] with y h1 h2
    have h3 := hKt.dist_le_mul _ h2 _ (mem_of_mem_nhds ht)
    rw [h1, show s 0 = y₀ by simp only [hs, hs0]; rfl, dist_eq_norm, dist_zero_right] at h3
    exact h3.trans (by gcongr; linarith)
  have hne : ∀ᶠ y in 𝓝[≠] y₀, τ y ≠ 0 := by
    filter_upwards [nhdsWithin_le_nhds hK0, self_mem_nhdsWithin] with y h1 h2 h3
    rw [h3, norm_zero, mul_zero] at h1
    exact h2 (sub_eq_zero.1 (norm_le_zero_iff.1 h1))
  have hτp : Tendsto τ (𝓝[≠] y₀) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hτc.mono_left nhdsWithin_le_nhds, hne⟩
  have hap : Tendsto (X.areaPt x) (𝓝[≠] y₀) (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hne.mono fun y hy h => hy ?_⟩
    · have := (NodalSurface.continuousAt_areaPt hy₀t).tendsto
      rw [hpt] at this
      exact this.mono_left nhdsWithin_le_nhds
    · have h' : X.areaPt x y = x := h
      simp only [hτ, comp_apply, h', h0]
  refine ⟨γ / 2, 2 * L ^ 2 * (M * C * C) * ((K : ℝ) + 1) ^ (2 - γ), by positivity, by positivity, ?_⟩
  filter_upwards [hap.eventually hu, hτp.eventually hP, hne, nhdsWithin_le_nhds hLe, nhdsWithin_le_nhds hK0,
    nhdsWithin_le_nhds (extChartAt_target_mem_nhds (I := 𝓘(ℝ, E2)) x), nhdsWithin_le_nhds hsrc,
    self_mem_nhdsWithin] with y h1 h2 h3 h4 h5 h6 h7 h8 hyV
  set v : X.S → E := fun z => f (u z) with hv
  have hf1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 1 f := hf.of_le (by simp)
  -- the density near `y`
  have hform : ∀ y', y' ∈ (extChartAt 𝓘(ℝ, E2) x).target → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u (X.areaPt x y') →
      u (X.areaPt x y') ∈ V → X.areaDens x (pullOm om u) y' = X.areaSgn x y' *
        twoL E (formChart om q (extChartAt 𝓘(ℝ, E) q (u (X.areaPt x y'))))
          (fderiv ℝ (v ∘ X.areaPt x) y' (areaE 0)) (fderiv ℝ (v ∘ X.areaPt x) y' (areaE 1)) := by
    intro y' h1' h2' h3'
    have hvd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) v (X.areaPt x y') :=
      ((hf1 _).comp _ h2').mdifferentiableAt one_ne_zero
    rw [NodalSurface.areaDens, pullOm_chart q (h2'.mdifferentiableAt one_ne_zero) (hVf _ h3').1
      (h2'.continuousAt.eventually (hVf _ h3').2.1)]
    rw [← NodalSurface.fderiv_comp_areaPt h1' hvd, ← NodalSurface.fderiv_comp_areaPt h1' hvd]
    rfl
  constructor
  · have hc1 : ContDiffAt ℝ 1 (v ∘ X.areaPt x) y := NodalSurface.contDiffAt_comp_areaPt h6 ((hf1 _).comp _ h1)
    have hc2 : ContinuousAt (fderiv ℝ (v ∘ X.areaPt x)) y := (hc1.fderiv_right (m := 0) (by simp)).continuousAt
    have hc0 : ContinuousAt (X.areaPt x) y := NodalSurface.continuousAt_areaPt h6
    have hc3 : ContinuousAt (fun y' => twoL E (formChart om q (extChartAt 𝓘(ℝ, E) q (u (X.areaPt x y'))))) y := by
      refine (twoL E).continuous.continuousAt.comp ?_
      have hq := (hVf _ hyV).1
      refine ContinuousAt.comp (g := formChart om q) (hom.contDiffAt q (extChartAt_mem_target hq)).continuousAt ?_
      exact ContinuousAt.comp (g := extChartAt 𝓘(ℝ, E) q) (continuousAt_extChartAt' (by rwa [extChartAt_source]))
        (ContinuousAt.comp (g := u) h1.continuousAt hc0)
    have hc4 : ContinuousAt (X.areaSgn x) y :=
      (NodalSurface.continuousOn_areaSgn x).continuousAt ((isOpen_extChartAt_target x).mem_nhds h6)
    refine (hc4.mul ((hc3.clm_apply (hc2.clm_apply (continuousAt_const (y := areaE 0)))).clm_apply
      (hc2.clm_apply (continuousAt_const (y := areaE 1))))).congr ?_
    filter_upwards [(isOpen_extChartAt_target x).mem_nhds h6,
      hc0.eventually ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 h1), (ContinuousAt.comp (g := u) h1.continuousAt hc0).eventually
        (hV.mem_nhds hyV)] with y' e1 e2 e3
    exact (hform y' e1 e2 e3).symm
  · rw [hform y h6 h1 hyV]
    set B := twoL E (formChart om q (extChartAt 𝓘(ℝ, E) q (u (X.areaPt x y)))) with hB
    have hBa : ∀ a, B a a = 0 := fun a => twoL_self _ _
    have hBM : ‖B‖ ≤ M := (hVf _ hyV).2.2
    set D := fderiv ℝ (fun w => f (u (φ.symm w))) (τ y) with hD
    set T := fderiv ℝ τ y with hT
    have hτd : DifferentiableAt ℝ τ y := (NodalSurface.contDiffAt_comp_areaPt h6
      ((hφ.smooth _ h7).of_le (by simp))).differentiableAt one_ne_zero
    have hchain : fderiv ℝ (v ∘ X.areaPt x) y = D.comp T := by
      have e : v ∘ X.areaPt x =ᶠ[𝓝 y] (fun w => f (u (φ.symm w))) ∘ τ := by
        filter_upwards [(NodalSurface.continuousAt_areaPt h6).preimage_mem_nhds (φ.open_source.mem_nhds h7)] with y' hy'
        simp only [hτ, hv, comp_apply, φ.left_inv hy']
      rw [e.fderiv_eq]
      exact fderiv_comp y (h2.1.differentiableAt one_ne_zero) hτd
    rw [hchain, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, alt_plane hBa]
    have hw : 0 < ‖τ y‖ := norm_pos_iff.2 h3
    have hyy : 0 < ‖y - y₀‖ := norm_pos_iff.2 (sub_ne_zero.2 h8)
    have b1 := alt_le hBa hBM D h3 h2.2.1 h2.2.2
    have hTe : ∀ i, ‖T (areaE i)‖ ≤ L := fun i => by
      have := T.le_opNorm (areaE i)
      rw [NodalSurface.norm_areaE, mul_one] at this
      exact this.trans h4
    have b2 : |(T (areaE 0)).re * (T (areaE 1)).im - (T (areaE 0)).im * (T (areaE 1)).re| ≤ 2 * L ^ 2 := by
      have r0 := (Complex.abs_re_le_norm (T (areaE 0))).trans (hTe 0)
      have r1 := (Complex.abs_re_le_norm (T (areaE 1))).trans (hTe 1)
      have i0 := (Complex.abs_im_le_norm (T (areaE 0))).trans (hTe 0)
      have i1 := (Complex.abs_im_le_norm (T (areaE 1))).trans (hTe 1)
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      have e1 := mul_le_mul r0 i1 (abs_nonneg _) hL0.le
      have e2 := mul_le_mul i0 r1 (abs_nonneg _) hL0.le
      nlinarith
    have b3 : M * (C * ‖τ y‖ ^ γ) * C / ‖τ y‖ ^ 2 ≤ M * C * C * (((K : ℝ) + 1) ^ (2 - γ) * ‖y - y₀‖ ^ (γ - 2)) := by
      have e1 : ‖τ y‖ ^ γ / ‖τ y‖ ^ 2 = ‖τ y‖ ^ (γ - 2) := by
        rw [Real.rpow_sub hw]; norm_num
      have e2 : ‖τ y‖ ^ (γ - 2) ≤ ((K : ℝ) + 1) ^ (2 - γ) * ‖y - y₀‖ ^ (γ - 2) := by
        have hK1 : (0 : ℝ) < K + 1 := by positivity
        have e3 : ‖y - y₀‖ / (K + 1) ≤ ‖τ y‖ := by rw [div_le_iff₀ hK1]; linarith
        refine (Real.rpow_le_rpow_of_nonpos (by positivity) e3 (by linarith)).trans (le_of_eq ?_)
        rw [Real.div_rpow hyy.le hK1.le, show (2 - γ) = -(γ - 2) by ring, Real.rpow_neg hK1.le]
        field_simp
      calc M * (C * ‖τ y‖ ^ γ) * C / ‖τ y‖ ^ 2 = M * C * C * (‖τ y‖ ^ γ / ‖τ y‖ ^ 2) := by ring
        _ ≤ _ := by rw [e1]; gcongr
    rw [abs_mul, abs_mul]
    calc |X.areaSgn x y| * (|(T (areaE 0)).re * (T (areaE 1)).im - (T (areaE 0)).im * (T (areaE 1)).re| *
          |B (D 1) (D Complex.I)|)
        ≤ 1 * (2 * L ^ 2 * (M * C * C * (((K : ℝ) + 1) ^ (2 - γ) * ‖y - y₀‖ ^ (γ - 2)))) := by
          refine mul_le_mul (NodalSurface.abs_areaSgn_le x y) (mul_le_mul b2 (b1.trans b3) (abs_nonneg _)
            (by positivity)) (by positivity) zero_le_one
      _ = _ := by rw [show 2 * (γ / 2) - 2 = γ - 2 by ring]; ring

/-- **The density of `u*ω` near a point `x`.** Off `x` the map `u` is `C¹`; it accumulates at `x` on a compact set `K` only;
and `∂_s (f ∘ u)` decays, `∂_t (f ∘ u)` is bounded at `x` for all smooth maps `f : Q → E`. -/
theorem exists_density_le {φ : OpenPartialHomeomorph X.S ℂ} (hφ : P1soHolChart X φ) {x : X.S} (hx : x ∈ φ.source)
    (h0 : φ x = 0) {om : Form E Q 2} (hom : IsSmoothForm om) {u : X.S → Q}
    (hu : ∀ᶠ y in 𝓝[≠] x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u y) {K : Set Q} (hK : IsCompact K)
    (hKu : ∀ U, IsOpen U → K ⊆ U → ∀ᶠ y in 𝓝[≠] x, u y ∈ U)
    (hP : ∀ f : Q → E, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f → PolBd fun w => f (u (φ.symm w))) : DensBd X (pullOm om u) x := by
  classical
  choose V f M hV hqV hf hM hVf using fun q : Q => exists_local_chart (E := E) hom q
  obtain ⟨t, htK⟩ := hK.elim_finite_subcover V hV fun q _ => mem_iUnion.2 ⟨q, hqV q⟩
  -- finitely many charts
  have key : ∀ t : Finset Q, ∃ γ C : ℝ, 0 < γ ∧ 0 ≤ C ∧ ∀ᶠ y in 𝓝[≠] (extChartAt 𝓘(ℝ, E2) x x),
      u (X.areaPt x y) ∈ ⋃ q ∈ t, V q → ContinuousAt (X.areaDens x (pullOm om u)) y ∧
      |X.areaDens x (pullOm om u) y| ≤ C * ‖y - extChartAt 𝓘(ℝ, E2) x x‖ ^ (2 * γ - 2) := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨1, 0, one_pos, le_rfl, Eventually.of_forall fun y hy => by simp at hy⟩
    | insert q t _ ih =>
      obtain ⟨γ, C, h1, h2, h3⟩ := ih
      obtain ⟨γ', C', h1', h2', h3'⟩ := density_le_chart hφ hx h0 hom hu q (hV q) (hf q) (hM q) (hVf q) (hP _ (hf q))
      refine ⟨min γ γ', max C C', lt_min h1 h1', le_max_of_le_left h2, ?_⟩
      filter_upwards [h3, h3', self_mem_nhdsWithin,
        nhdsWithin_le_nhds (ball_mem_nhds (extChartAt 𝓘(ℝ, E2) x x) one_pos)] with y e1 e2 e3 e4 hy
      have hy0 : 0 < ‖y - extChartAt 𝓘(ℝ, E2) x x‖ := norm_pos_iff.2 (sub_ne_zero.2 e3)
      rw [mem_ball, dist_eq_norm] at e4
      have hle : ∀ {a c : ℝ}, 0 ≤ c → c ≤ max C C' → min γ γ' ≤ a → c * ‖y - extChartAt 𝓘(ℝ, E2) x x‖ ^ (2 * a - 2) ≤
          max C C' * ‖y - extChartAt 𝓘(ℝ, E2) x x‖ ^ (2 * min γ γ' - 2) := fun hc hcC ha =>
        mul_le_mul hcC (Real.rpow_le_rpow_of_exponent_ge hy0 e4.le (by linarith)) (Real.rpow_nonneg hy0.le _)
          (le_max_of_le_left h2)
      rw [Finset.set_biUnion_insert] at hy
      rcases hy with hy | hy
      · exact ⟨(e2 hy).1, (e2 hy).2.trans (hle h2' (le_max_right _ _) (min_le_right _ _))⟩
      · exact ⟨(e1 hy).1, (e1 hy).2.trans (hle h2 (le_max_left _ _) (min_le_left _ _))⟩
  obtain ⟨γ, C, h1, h2, h3⟩ := key t
  refine ⟨γ, C, h1, h2, ?_⟩
  have hy₀t := mem_extChartAt_target (I := 𝓘(ℝ, E2)) x
  have hap : Tendsto (X.areaPt x) (𝓝[≠] (extChartAt 𝓘(ℝ, E2) x x)) (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (NodalSurface.continuousAt_areaPt hy₀t).tendsto
      rw [NodalSurface.areaPt_center] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (extChartAt_target_mem_nhds (I := 𝓘(ℝ, E2)) x)]
        with y hy hyt h
      exact hy (by rw [← NodalSurface.extChartAt_areaPt hyt, show X.areaPt x y = x from h]; rfl)
  filter_upwards [h3, hap.eventually (hKu _ (isOpen_biUnion fun q _ => hV q) htK)] with y e1 e2
  exact e1 e2

end Pull

end SFT
