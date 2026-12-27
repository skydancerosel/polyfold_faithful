import SFT.Building.EndStokes

/-!
# Stokes' theorem with ends, for primitives which vanish along the ends

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 3.1: the integral `∫_C u*ω` for `u` asymptotic to periodic orbits. The target is a vector space `V`.

`SFT.stokes_ends` assumes that the primitive `λ` vanishes at the points of the limit loops, as a linear form on `V`. Here only `λ(∂_θ g)` has to decay at the punctures, `θ` the angle of a holomorphic coordinate:

* `TanBd A f`: the bounds in a punctured disc, `TangentEnd X A g x`: the same at a point of a surface.
* **`stokes_tangentEnds`**: if `g` is `C¹` off a finite set and has ends of this kind, then `g*dλ` is integrable and `∫_S g*dλ = 0`.

It will be applied to `λ - ∑ c_p dθ_p`, with `c_p` the integral of `λ` over the limit loop at the puncture `p`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

variable {m : ℕ} {X : NodalSurface m} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ## 1. Ends along which the primitive vanishes -/

/-- The bounds near `0`: `λ`, `dλ` and `∂_θ f` are bounded, `r ∂_r f` and `λ(∂_θ f)` decay. -/
def TanBd (A : AreaPrim V) (f : ℂ → V) : Prop := ∃ γ C : ℝ, 0 < γ ∧ γ ≤ 1 ∧ 0 ≤ C ∧ ∀ᶠ w in 𝓝[≠] (0 : ℂ), ContDiffAt ℝ 1 f w ∧ ‖A.lam (f w)‖ ≤ C ∧
  |A.lam (f w) (fderiv ℝ f w (Complex.I * w))| ≤ C * ‖w‖ ^ γ ∧ ‖A.om (f w)‖ ≤ C ∧ ‖fderiv ℝ f w w‖ ≤ C * ‖w‖ ^ γ ∧ ‖fderiv ℝ f w (Complex.I * w)‖ ≤ C

variable (X) in
/-- Near `x`, off `x`, the map `g` is `C¹` and has the bounds `TanBd` in a holomorphic coordinate. -/
def TangentEnd (A : AreaPrim V) (g : X.S → V) (x : X.S) : Prop :=
  ∃ φ : OpenPartialHomeomorph X.S ℂ, P1soHolChart X φ ∧ x ∈ φ.source ∧ φ x = 0 ∧ (∀ᶠ y in 𝓝[≠] x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V) 1 g y) ∧ TanBd A fun w => g (φ.symm w)

variable {A : AreaPrim V} {g : X.S → V}

theorem TanBd.congr {f f' : ℂ → V} (h : TanBd A f) (he : ∀ᶠ w in 𝓝[≠] (0 : ℂ), f =ᶠ[𝓝 w] f') : TanBd A f' := by
  obtain ⟨γ, C, h1, h2, h3, h4⟩ := h
  refine ⟨γ, C, h1, h2, h3, ?_⟩
  filter_upwards [h4, he] with w hw e
  rw [← e.self_of_nhds, ← e.fderiv_eq]
  exact ⟨hw.1.congr_of_eventuallyEq e.symm, hw.2⟩

/-- The primitive `r λ` along `(1, f)`. -/
theorem TanBd.const_prod {f : ℂ → V} (h : TanBd A f) : TanBd (mulPrim A) fun w => ((1 : ℝ), f w) := by
  obtain ⟨γ, C, h1, h2, h3, h4⟩ := h
  refine ⟨γ, 3 * C, h1, h2, by positivity, ?_⟩
  filter_upwards [h4, self_mem_nhdsWithin] with w ⟨a1, a2, a3, a4, a5, a6⟩ hw0
  have hw : 0 ≤ ‖w‖ ^ γ := by positivity
  have hC : C ≤ 3 * C := by linarith
  have e : fderiv ℝ (fun w => ((1 : ℝ), f w)) w = (0 : ℂ →L[ℝ] ℝ).prod (fderiv ℝ f w) :=
    ((hasFDerivAt_const (1 : ℝ) w).prodMk (a1.differentiableAt one_ne_zero).hasFDerivAt).fderiv
  have e1 : ∀ v : ℝ × V, (mulPrim A).lam ((1 : ℝ), f w) v = A.lam (f w) v.2 := fun v => by simp [mulPrim]
  have hsn : ∀ v : ℝ × V, ‖v.2‖ ≤ ‖v‖ := fun v => le_max_right _ _
  have hfs : ∀ v : ℝ × V, |v.1| ≤ ‖v‖ := fun v => le_max_left _ _
  refine ⟨contDiffAt_const.prodMk a1, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_, ?_, ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun v v' => ?_, ?_, ?_⟩
  · rw [e1]
    exact ((A.lam (f w)).le_opNorm _).trans (mul_le_mul (a2.trans hC) (hsn v) (norm_nonneg _) (by positivity))
  · rw [e1, e]
    exact a3.trans (mul_le_mul_of_nonneg_right hC hw)
  · obtain ⟨r, a⟩ := v
    obtain ⟨s, b⟩ := v'
    rw [mulPrim_om, one_mul]
    have b1 : |r * A.lam (f w) b| ≤ C * ‖((r, a) : ℝ × V)‖ * ‖((s, b) : ℝ × V)‖ := by
      rw [abs_mul]
      refine (mul_le_mul (hfs (r, a)) (((A.lam (f w)).le_opNorm b).trans (mul_le_mul a2 (hsn (s, b)) (norm_nonneg _) h3)) (abs_nonneg _) (norm_nonneg _)).trans (le_of_eq (by ring))
    have b2 : |s * A.lam (f w) a| ≤ C * ‖((r, a) : ℝ × V)‖ * ‖((s, b) : ℝ × V)‖ := by
      rw [abs_mul]
      refine (mul_le_mul (hfs (s, b)) (((A.lam (f w)).le_opNorm a).trans (mul_le_mul a2 (hsn (r, a)) (norm_nonneg _) h3)) (abs_nonneg _) (norm_nonneg _)).trans (le_of_eq (by ring))
    have b3 : |A.om (f w) a b| ≤ C * ‖((r, a) : ℝ × V)‖ * ‖((s, b) : ℝ × V)‖ :=
      ((A.om (f w)).le_opNorm₂ a b).trans (mul_le_mul (mul_le_mul a4 (hsn (r, a)) (norm_nonneg _) h3) (hsn (s, b)) (norm_nonneg _) (by positivity))
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) b3).trans ?_)
    linarith
  · rw [e]
    simp only [ContinuousLinearMap.prod_apply, zero_apply, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
    exact a5.trans (mul_le_mul_of_nonneg_right hC hw)
  · rw [e]
    simp only [ContinuousLinearMap.prod_apply, zero_apply, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
    exact a6.trans hC

/-- The bound for `d(ζ λ(f))`, `ζ` a function with `|Dζ| ≤ N/|w|`. -/
theorem scaled_om_tan_le {f : ℂ → V} {ζ : ℂ → ℝ} {w : ℂ} (hw : w ≠ 0) (hw1 : ‖w‖ ≤ 1) {γ C N : ℝ} (hγ : 0 < γ) (hC : 0 ≤ C)
    (hN : 0 ≤ N) (hζ : ContDiffAt ℝ 1 ζ w) (hζ1 : |ζ w| ≤ 1) (hζN : ‖fderiv ℝ ζ w‖ ≤ N / ‖w‖) (hf : ContDiffAt ℝ 1 f w)
    (h1 : ‖A.lam (f w)‖ ≤ C) (h1' : |A.lam (f w) (fderiv ℝ f w (Complex.I * w))| ≤ C * ‖w‖ ^ γ) (h2 : ‖A.om (f w)‖ ≤ C) (h3 : ‖fderiv ℝ f w w‖ ≤ C * ‖w‖ ^ γ)
    (h4 : ‖fderiv ℝ f w (Complex.I * w)‖ ≤ C) :
    |(mulPrim A).om (ζ w, f w) (fderiv ℝ (fun w => (ζ w, f w)) w 1) (fderiv ℝ (fun w => (ζ w, f w)) w Complex.I)| ≤
      (N * C + N * C ^ 2 + C ^ 3) * ‖w‖ ^ (γ - 2) := by
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  set D := fderiv ℝ (fun w => (ζ w, f w)) w with hD
  have hDe : ∀ z, D z = (fderiv ℝ ζ w z, fderiv ℝ f w z) := fun z => by
    rw [hD, ((hζ.differentiableAt one_ne_zero).hasFDerivAt.prodMk (hf.differentiableAt one_ne_zero).hasFDerivAt).fderiv]
    rfl
  have hB : ∀ a, (mulPrim A).om (ζ w, f w) a a = 0 := fun a => (mulPrim A).om_self _ _
  have e1 := alt_plane hB D w (Complex.I * w)
  have e2 : w.re * (Complex.I * w).im - w.im * (Complex.I * w).re = ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp
  rw [e2, hDe, hDe, mulPrim_om] at e1
  have hpw : ‖w‖ ^ γ ≤ 1 := Real.rpow_le_one hwn.le hw1 hγ.le
  have hpw0 : 0 ≤ ‖w‖ ^ γ := by positivity
  have b1 : |fderiv ℝ ζ w w| ≤ N := by
    refine ((fderiv ℝ ζ w).le_opNorm w).trans ?_
    calc _ ≤ N / ‖w‖ * ‖w‖ := by gcongr
      _ = N := div_mul_cancel₀ _ hwn.ne'
  have b2 : |fderiv ℝ ζ w (Complex.I * w)| ≤ N := by
    refine ((fderiv ℝ ζ w).le_opNorm (Complex.I * w)).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul]
    calc _ ≤ N / ‖w‖ * ‖w‖ := by gcongr
      _ = N := div_mul_cancel₀ _ hwn.ne'
  have b3 : |A.lam (f w) (fderiv ℝ f w (Complex.I * w))| ≤ C * ‖w‖ ^ γ := h1'
  have b4 : |A.lam (f w) (fderiv ℝ f w w)| ≤ C ^ 2 * ‖w‖ ^ γ :=
    ((A.lam (f w)).le_opNorm _).trans ((mul_le_mul h1 h3 (norm_nonneg _) hC).trans
      (le_of_eq (by ring)))
  have b5 : |A.om (f w) (fderiv ℝ f w w) (fderiv ℝ f w (Complex.I * w))| ≤ C ^ 3 * ‖w‖ ^ γ :=
    ((A.om (f w)).le_opNorm₂ _ _).trans ((mul_le_mul (mul_le_mul h2 h3 (norm_nonneg _) hC) h4 (norm_nonneg _)
      (by positivity)).trans (le_of_eq (by ring)))
  have b6 : ‖w‖ ^ 2 * |(mulPrim A).om (ζ w, f w) (D 1) (D Complex.I)| ≤ (N * C + N * C ^ 2 + C ^ 3) * ‖w‖ ^ γ := by
    rw [← abs_of_pos (show (0 : ℝ) < ‖w‖ ^ 2 by positivity), ← abs_mul, ← e1]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_sub _ _) le_rfl).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    have c1 := mul_le_mul b1 b3 (abs_nonneg _) hN
    have c2 := mul_le_mul b2 b4 (abs_nonneg _) hN
    have c3 := mul_le_mul hζ1 b5 (abs_nonneg _) zero_le_one
    linarith
  rw [Real.rpow_sub hwn, Real.rpow_two, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith

/-- The density of `g*dλ` at an end. -/
theorem densBd_hpull_of_tangentEnd {x : X.S} (hg : TangentEnd X A g x) :
    DensBd X (X.areaHPull A g) x := by
  obtain ⟨φ, hφ, hx, hφ0, h1, h3⟩ := hg
  obtain ⟨γ, C, hγ, hγ1, hC, h4⟩ := h3
  obtain ⟨C₀, hC₀, hτ, h5⟩ := exists_chart_bounds hφ hx hφ0
  have hC₀' : 0 < C₀ := by linarith
  refine ⟨γ / 2, C₀ * (C ^ 3 * C₀ ^ (2 - γ)), by positivity, by positivity, ?_⟩
  filter_upwards [h5, hτ.eventually h4, hτ.eventually ((tendsto_symm_punct hx hφ0).eventually h1),
    hτ.eventually self_mem_nhdsWithin, self_mem_nhdsWithin] with y a1 a2 a3 a4 a5
  obtain ⟨b1, b2, b3, b4⟩ := a1
  rw [φ.left_inv b2] at a3
  refine ⟨continuousAt_areaDens_hpull b1 a3, ?_⟩
  rw [areaDens_hpull b1 (a3.mdifferentiableAt one_ne_zero), abs_mul]
  have hom : ∀ a, A.om (g (X.areaPt x y)) a a = 0 := fun a => A.om_self _ _
  have hw : φ (X.areaPt x y) ≠ 0 := a4
  have hy : 0 < ‖y - extChartAt 𝓘(ℝ, E2) x x‖ := norm_pos_iff.2 (sub_ne_zero.2 a5)
  have c1 := b4 V g (A.om (g (X.areaPt x y))) hom a2.1
  have c2 : |A.om (g (X.areaPt x y)) (fderiv ℝ (fun w => g (φ.symm w)) (φ (X.areaPt x y)) 1)
      (fderiv ℝ (fun w => g (φ.symm w)) (φ (X.areaPt x y)) Complex.I)| ≤ C ^ 3 * ‖φ (X.areaPt x y)‖ ^ (γ - 2) := by
    have h6 := a2.2.2.2.1
    rw [φ.left_inv b2] at h6
    refine (alt_le hom h6 _ hw a2.2.2.2.2.1 a2.2.2.2.2.2).trans (le_of_eq ?_)
    rw [Real.rpow_sub (norm_pos_iff.2 hw), Real.rpow_two]; ring
  calc _ ≤ 1 * (C₀ * (C ^ 3 * (C₀ ^ (2 - γ) * ‖y - extChartAt 𝓘(ℝ, E2) x x‖ ^ (2 * (γ / 2) - 2)))) := by
        refine mul_le_mul (NodalSurface.abs_areaSgn_le x y) (c1.trans ?_) (abs_nonneg _) zero_le_one
        refine mul_le_mul_of_nonneg_left (c2.trans ?_) hC₀'.le
        exact mul_le_mul_of_nonneg_left (rpow_transfer hC₀' hy b3 hγ1) (by positivity)
    _ = _ := by ring

/-! ## 2. Stokes' theorem -/

/-- **Stokes' theorem with ends along which `λ` vanishes**: `g` is `C¹` off the finite set `P`, and `λ(∂_θ g)` decays at the points of `P`. Then `g*dλ` is integrable and `∫_S g*dλ = 0`. -/
theorem stokes_tangentEnds (P : Finset X.S) : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (A : AreaPrim V) {g : X.S → V}, (∀ p ∈ P, TangentEnd X A g p) →
      (∀ x ∉ P, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V) 1 g x) →
      SurfIntegrable X (X.areaHPull A g) ∧ X.surfaceIntegral (X.areaHPull A g) = 0 := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    intro V _ _ _ A g _ hg
    have : CompleteSpace V := FiniteDimensional.complete ℝ V
    exact NodalSurface.areaPConcl_of_C1 A fun x => hg x (Finset.notMem_empty x)
  | insert p P' hp ih =>
    intro V _ _ _ A g hP hg
    have hself : ∀ x a, X.areaHPull A g x a a = 0 := fun x a => A.om_self _ _
    have hint : SurfIntegrable X (X.areaHPull A g) := surfIntegrable_of_density_le hself fun x => by
      by_cases hx : x ∈ insert p P'
      · exact densBd_hpull_of_tangentEnd (hP x hx)
      · exact densBd_hpull_of_contMDiffAt (hg x hx)
    refine ⟨hint, ?_⟩
    obtain ⟨φ, hφ, hpφ, hφ0, h1, h3⟩ := hP p (Finset.mem_insert_self _ _)
    have h0t : (0 : ℂ) ∈ φ.target := by rw [← hφ0]; exact φ.map_source hpφ
    have hs0 : φ.symm 0 = p := by rw [← hφ0]; exact φ.left_inv hpφ
    obtain ⟨M, hM, hcut⟩ := exists_punct_cutoff hφ
    obtain ⟨γ, C, hγ, hγ1, hC, h4⟩ := h3
    obtain ⟨C₀, hC₀, hτ, h5⟩ := exists_chart_bounds hφ hpφ hφ0
    have hC₀' : 0 < C₀ := by linarith
    set y₀ := extChartAt 𝓘(ℝ, E2) p p with hy₀
    set C₁ := C₀ * ((M * C + M * C ^ 2 + C ^ 3) * C₀ ^ (2 - γ)) with hC₁
    have hC₁0 : 0 ≤ C₁ := by positivity
    have hsmall : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ‖w‖ ≤ 1 := nhdsWithin_le_nhds (by
      filter_upwards [closedBall_mem_nhds (0 : ℂ) one_pos] with w hw using mem_closedBall_zero_iff.1 hw)
    -- the ball on which the bounds hold
    obtain ⟨ε₀, hε₀, hb⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 (h5.and
      ((hτ.eventually h4).and ((hτ.eventually self_mem_nhdsWithin).and (hτ.eventually hsmall)))))
    obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.mem_nhds_iff.1 (extChartAt_target_mem_nhds (I := 𝓘(ℝ, E2)) p)
    -- the estimate
    have key : ∀ ε ∈ Ioo (0 : ℝ) (min ε₀ ε₁), |X.surfaceIntegral (X.areaHPull A g)| ≤
        ∫ y in ball y₀ ε, C₁ * ‖y - y₀‖ ^ (2 * (γ / 2) - 2) := by
      intro ε hε
      have hεt : ball y₀ ε ⊆ (extChartAt 𝓘(ℝ, E2) p).target :=
        (ball_subset_ball (hε.2.le.trans (min_le_right _ _))).trans hb₁
      set N : Set X.S := ((extChartAt 𝓘(ℝ, E2) p).source ∩ extChartAt 𝓘(ℝ, E2) p ⁻¹' ball y₀ ε) ∩ (P' : Set X.S)ᶜ with hN
      have hNo : IsOpen N := ((continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p) isOpen_ball).inter
        P'.finite_toSet.isClosed.isOpen_compl
      have hpN : p ∈ N := ⟨⟨mem_extChartAt_source p, mem_ball_self hε.1⟩, hp⟩
      obtain ⟨R, hR, hRb⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (φ.open_target.mem_nhds h0t)
        ((φ.continuousAt_symm h0t).preimage_mem_nhds (by rw [hs0]; exact hNo.mem_nhds hpN)))
      set r := R / 4 with hr
      have hr0 : 0 < r := by positivity
      have hrb : closedBall (0 : ℂ) (2 * r) ⊆ φ.target ∩ φ.symm ⁻¹' N :=
        (closedBall_subset_ball (by rw [hr]; linarith)).trans hRb
      have hrb' : closedBall (0 : ℂ) (2 * (r / 4)) ⊆ closedBall 0 (2 * r) := closedBall_subset_closedBall (by linarith)
      obtain ⟨χ, c1, c2, c3, c4, c5⟩ := hcut r hr0 (hrb.trans inter_subset_left)
      obtain ⟨χ', d1, d2, d3, d4, -⟩ := hcut (r / 4) (by positivity) ((hrb'.trans hrb).trans inter_subset_left)
      set Kr := φ.symm '' closedBall (0 : ℂ) (2 * r) with hKr
      have hKc : IsClosed Kr := ((isCompact_closedBall _ _).image_of_continuousOn
        (φ.continuousOn_symm.mono (hrb.trans inter_subset_left))).isClosed
      have hKc' : IsClosed (φ.symm '' closedBall (0 : ℂ) (2 * (r / 4))) := ((isCompact_closedBall _ _).image_of_continuousOn
        (φ.continuousOn_symm.mono ((hrb'.trans hrb).trans inter_subset_left))).isClosed
      have hKN : Kr ⊆ N := by rintro _ ⟨w, hw, rfl⟩; exact (hrb hw).2
      -- the map `G = (1 - χ, (1 - χ') g)`
      set G : X.S → ℝ × V := fun z => (1 - χ z, (1 - χ' z) • g z) with hG
      have hG1 : ∀ z ∉ Kr, G =ᶠ[𝓝 z] fun y => ((1 : ℝ), g y) := fun z hz => by
        filter_upwards [hKc.isOpen_compl.mem_nhds hz] with y hy
        have : y ∉ φ.symm '' closedBall (0 : ℂ) (2 * (r / 4)) := fun h => hy (image_mono hrb' h)
        simp only [hG, c3 y hy, d3 y this, sub_zero, one_smul]
      have hPK : ∀ q ∈ P', q ∉ Kr := fun q hq h => (hKN h).2 hq
      have hGC : ∀ z ∉ P', ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × V) 1 G z := fun z hz => by
        refine ContMDiffAt.prodMk_space ((contMDiffAt_const.sub (c1 z)).of_le (by simp)) ?_
        by_cases hzp : z = p
        · refine (contMDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
          have h6 : ∀ᶠ y in 𝓝 z, y ∈ φ.source ∧ ‖φ y‖ < r / 4 := by
            rw [hzp]
            refine Filter.Eventually.and (φ.open_source.mem_nhds hpφ) ?_
            refine (φ.continuousAt hpφ).norm.eventually_lt_const ?_
            simp only [hφ0, norm_zero]; positivity
          filter_upwards [h6] with y hy
          rw [d4 y hy.1 hy.2.le, sub_self, zero_smul]
        · exact ((contMDiffAt_const.sub (d1 z)).of_le (by simp)).smul (hg z fun h => (Finset.mem_insert.1 h).elim hzp hz)
      have hGP : ∀ q ∈ P', TangentEnd X (mulPrim A) G q := fun q hq => by
        obtain ⟨φ', a1, a2, a3, a4, a6⟩ := hP q (Finset.mem_insert_of_mem hq)
        have h7 := hG1 q (hPK q hq)
        have h8 : ∀ᶠ y in 𝓝[≠] q, G =ᶠ[𝓝 y] fun y => ((1 : ℝ), g y) := nhdsWithin_le_nhds h7.eventuallyEq_nhds
        refine ⟨φ', a1, a2, a3, ?_, ?_⟩
        · filter_upwards [a4, h8] with y b1 b2
          exact (contMDiffAt_const.prodMk_space b1).congr_of_eventuallyEq b2
        · refine a6.const_prod.congr ?_
          filter_upwards [(tendsto_symm_punct a2 a3).eventually h8, nhdsWithin_le_nhds (φ'.open_target.mem_nhds (show (0 : ℂ) ∈ φ'.target by rw [← a3]; exact φ'.map_source a2))] with w hw hwt
          have h9 : Tendsto φ'.symm (𝓝 w) (𝓝 (φ'.symm w)) := φ'.continuousAt_symm hwt
          filter_upwards [h9.eventually hw] with w' hw' using hw'.symm
      obtain ⟨i1, i2⟩ := ih (mulPrim A) hGP hGC
      -- the difference
      set σ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ := fun z => X.areaHPull A g z + (-1 : ℝ) • X.areaHPull (mulPrim A) G z with hσ
      have hσi : SurfIntegrable X σ := hint.add (i1.const_smul (-1))
      have hσs : X.surfaceIntegral σ = X.surfaceIntegral (X.areaHPull A g) := by
        have := surfaceIntegral_add hint (i1.const_smul (-1))
        rw [surfaceIntegral_smul, i2, mul_zero, add_zero] at this
        exact this
      set σ' : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ := Kr.indicator σ with hσ'
      have hgd : ∀ z ∉ insert p P', MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, V) g z := fun z hz =>
        (hg z hz).mdifferentiableAt one_ne_zero
      have hσσ : ∀ z ∉ ((insert p P' : Finset X.S) : Set X.S), σ z = σ' z := fun z hz => by
        by_cases hzK : z ∈ Kr
        · rw [hσ', indicator_of_mem hzK]
        · rw [hσ', indicator_of_notMem hzK]
          ext a b
          simp only [hσ, add_apply, smul_apply, smul_eq_mul]
          rw [NodalSurface.areaHPull_congr (mulPrim A) (hG1 z hzK),
            hpull_mulPrim mdifferentiableAt_const (hgd z hz)]
          have : X.areaMD (fun _ => (1 : ℝ)) z = 0 := mfderiv_const
          simp [this]
      have hσ'i : SurfIntegrable X σ' := hσi.congr_finite (Finset.finite_toSet _) hσσ
      have hσalt : ∀ z a, σ z a a = 0 := fun z a => by
        have := (mulPrim A).om_self (G z) (X.areaMD G z a)
        simp only [hσ, add_apply, smul_apply, hself, zero_add, smul_eq_mul]
        exact mul_eq_zero_of_right _ this
      rw [← hσs, surfaceIntegral_congr_finite (Finset.finite_toSet _) hσσ]
      refine abs_surfaceIntegral_le (fun z a => indicator_self' hσalt _ _ _) hσ'i hKc (fun z hz => (hKN hz).1.1)
        (fun z hz => indicator_of_notMem hz _) (by positivity) hεt (fun z hz => (hKN hz).1.2) (fun y hy hyy hyK => ?_) hC₁0
      -- the bound of the density
      obtain ⟨⟨b1, b2, b3, b4⟩, a2, a4, a5⟩ := hb y (ball_subset_ball (hε.2.le.trans (min_le_left _ _)) hy) hyy
      set z := X.areaPt p y with hz
      have hw : φ z ≠ 0 := a4
      have hzp : z ≠ p := fun h => hw (by rw [h, hφ0])
      have hzP : z ∉ insert p P' := fun h => (Finset.mem_insert.1 h).elim hzp (hKN hyK).2
      have hχd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) χ z := (c1 z).mdifferentiableAt (by simp)
      have hpd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × V) (fun y => (χ y, g y)) z := hχd.prodMk_space (hgd z hzP)
      have e1 : σ z = X.areaHPull (mulPrim A) (fun y => (χ y, g y)) z := by
        ext a b
        simp only [hσ, add_apply, smul_apply, smul_eq_mul]
        rw [hpull_mulPrim hχd (hgd z hzP)]
        by_cases hzr : ‖φ z‖ < r
        · -- `χ = 1` near `z`
          have hz1 : χ =ᶠ[𝓝 z] fun _ => 1 := by
            filter_upwards [φ.open_source.mem_nhds b2, (φ.continuousAt b2).norm.eventually_lt_const hzr] with y' e1 e2
            exact c4 y' e1 e2.le
          have hG2 : G =ᶠ[𝓝 z] fun y => ((0 : ℝ), (1 - χ' y) • g y) := by
            filter_upwards [hz1] with y' e1
            simp only [hG, e1, sub_self]
          have hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, V) (fun y => (1 - χ' y) • g y) z :=
            (((contMDiffAt_const.sub (d1 z)).of_le (by simp)).smul (hg z hzP)).mdifferentiableAt one_ne_zero
          rw [NodalSurface.areaHPull_congr (mulPrim A) hG2, hpull_mulPrim mdifferentiableAt_const hd]
          have t1 : X.areaMD (fun _ => (0 : ℝ)) z = 0 := mfderiv_const
          have t2 : X.areaMD χ z = 0 := (Filter.EventuallyEq.mfderiv_eq hz1).trans mfderiv_const
          rw [t1, t2, hz1.self_of_nhds]
          simp
        · -- `χ' = 0` near `z`
          have hz1 : z ∉ φ.symm '' closedBall (0 : ℂ) (2 * (r / 4)) := by
            rintro ⟨w, hw', h⟩
            have h6 : φ z = w := by rw [← h, φ.right_inv (hrb (hrb' hw')).1]
            rw [h6] at hzr
            have := mem_closedBall_zero_iff.1 hw'
            exact hzr (by linarith)
          have hG2 : G =ᶠ[𝓝 z] fun y => (1 - χ y, g y) := by
            filter_upwards [hKc'.isOpen_compl.mem_nhds hz1] with y' e1
            simp only [hG, d3 y' e1, sub_zero, one_smul]
          have hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (fun y => 1 - χ y) z := mdifferentiableAt_const.sub hχd
          rw [NodalSurface.areaHPull_congr (mulPrim A) hG2, hpull_mulPrim hd (hgd z hzP)]
          have t1 : X.areaMD (fun y => 1 - χ y) z = -X.areaMD χ z := by
            have h7 := (hasMFDerivAt_const (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, ℝ)) (1 : ℝ) z).sub hχd.hasMFDerivAt
            have h8 : X.areaMD (fun y => 1 - χ y) z = 0 - X.areaMD χ z := h7.mfderiv
            rw [h8, zero_sub]
          rw [t1]
          simp only [_root_.neg_apply]
          ring
      have hwt : φ z ∈ φ.target := φ.map_source b2
      have e2 : X.areaDens p σ' y = X.areaDens p (X.areaHPull (mulPrim A) fun y => (χ y, g y)) y := by
        simp only [NodalSurface.areaDens]
        rw [hσ', indicator_of_mem hyK, e1]
      rw [e2, areaDens_hpull b1 hpd, abs_mul]
      have hom : ∀ a, (mulPrim A).om (χ z, g z) a a = 0 := fun a => (mulPrim A).om_self _ _
      obtain ⟨g1, g2, g2', g3, g4, g5⟩ := a2
      obtain ⟨k1, k2⟩ := c5 _ hwt hw
      have f1 := b4 (ℝ × V) (fun y => (χ y, g y)) ((mulPrim A).om (χ z, g z)) hom (k1.prodMk g1)
      have f2 := scaled_om_tan_le (A := A) (ζ := fun w => χ (φ.symm w)) (f := fun w => g (φ.symm w)) hw a5 hγ hC hM k1 (by
        rw [abs_of_nonneg (c2 _).1]; exact (c2 _).2) k2 g1 g2 g2' g3 g4 g5
      simp only [φ.left_inv b2] at f2
      have hy0 : 0 < ‖y - y₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hyy)
      calc _ ≤ 1 * (C₀ * ((M * C + M * C ^ 2 + C ^ 3) * (C₀ ^ (2 - γ) * ‖y - y₀‖ ^ (2 * (γ / 2) - 2)))) := by
            refine mul_le_mul (NodalSurface.abs_areaSgn_le p y) (f1.trans ?_) (abs_nonneg _) zero_le_one
            refine mul_le_mul_of_nonneg_left (f2.trans ?_) hC₀'.le
            exact mul_le_mul_of_nonneg_left (rpow_transfer hC₀' hy0 b3 hγ1) (by positivity)
        _ = _ := by rw [hC₁]; ring
    have hlim := tendsto_ball_integral C₁ (show 0 < γ / 2 by positivity) y₀
    have hle := ge_of_tendsto hlim (b := |X.surfaceIntegral (X.areaHPull A g)|) (by
      filter_upwards [Ioo_mem_nhdsGT (lt_min hε₀ hε₁)] with ε hε using key ε hε)
    exact abs_eq_zero.1 (le_antisymm hle (abs_nonneg _))

end SFT
