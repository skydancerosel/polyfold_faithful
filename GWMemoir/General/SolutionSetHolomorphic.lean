import GWMemoir.General.BubbleTreeLimit
import GWMemoir.General.FredholmCRSection
import GWMemoir.General.RegularityMaps

/-!
# The solutions of the Cauchy–Riemann equation are `J`-holomorphic maps

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §1.3 (p. 9) and Proposition 4.9.  Let `(Q, ω)` be a closed symplectic manifold, `J` compatible with
`ω`, and let `α = (S, j, M, D, u)` be a stable map of class `(3, δ₀)`.  A solution of `∂̄_J u = 0` off the
nodal points, is of every class `H^k_loc` there (Theorem 4.17), hence smooth, and `J`-holomorphic on all of `S`: near
a nodal point it has finite energy, because of the exponential decay in the class `(3, δ₀)`, and the
singularity is removable.

* `contDiffAt_of_sobInvAt`, `contMDiffAt_of_mapClass`: a map of class `H^k_loc` for all `k` is smooth.
* `isJHol_off_nodes`: a smooth solution of `∂̄_J u = 0`, read in holomorphic charts.
* `exists_energy_node`: the energy near a nodal point is finite.
* **`isJHolMap_of_stableCR_eq_zero`**, **`stableCR_eq_zero_iff_isJHolMap`**: the solutions are the
  `J`-holomorphic maps.
* `IsJHolMap.isHolomorphic`: then `∂̄_J u = 0` at the nodal points as well.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold Topology ContDiff ENNReal
open Set Filter MeasureTheory Metric Function
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q} {m k : ℕ} {δ : ℝ}

/-! ## 1. Smoothness -/

/-- A family of linear maps is of class `C^n` if its values at the fixed vectors are. -/
private lemma contDiffAt_clm {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {T : V → V →L[ℝ] E} {n : ℕ} {w : V} (h : ∀ v, ContDiffAt ℝ n (fun x => T x v) w) :
    ContDiffAt ℝ n T w := by
  set b := Module.finBasis ℝ V
  have e : T = fun x => ∑ i, (LinearMap.toContinuousLinearMap (b.coord i)).smulRight (T x (b i)) := by
    funext x
    refine ContinuousLinearMap.ext fun v => ?_
    conv_lhs => rw [← b.sum_repr v, map_sum]
    simp
  rw [e]
  refine ContDiffAt.sum fun i _ => ?_
  exact ((ContinuousLinearMap.smulRightL ℝ V E
    (LinearMap.toContinuousLinearMap (b.coord i))).contDiff.contDiffAt).comp w (h (b i))

/-- A map of class `H^{n + 2}` near a point is of class `C^n` there. -/
theorem contDiffAt_of_sobInvAt {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (L : (ℝ × ℝ) ≃L[ℝ] V) (n : ℕ) {g : V → E} {w : V} (hgc : ∀ᶠ x in 𝓝 w, ContinuousAt g x)
    (h : SobInvAt L (n + 2) g w) : ContDiffAt ℝ n g w := by
  have hon : ContinuousOn g {x | ContinuousAt g x} := fun x hx => ContinuousAt.continuousWithinAt hx
  induction n generalizing g with
  | zero => exact contDiffAt_zero.2 ⟨_, hgc, hon⟩
  | succ n ih =>
    have h1 : ContDiffAt ℝ 1 g w := areaH_contDiffAt_of_sobInvAt L (by omega) hgc hon h
    have h2 := h1.eventually (by simp)
    have h3 : ∀ v, ContDiffAt ℝ n (fun x => fderiv ℝ g x v) w := fun v => by
      have h4 : ∀ᶠ x in 𝓝 w, ContinuousAt (fun x => fderiv ℝ g x v) x := by
        filter_upwards [h2] with x hx
        exact ((hx.fderiv_right (m := 0) (by simp)).continuousAt).clm_apply continuousAt_const
      exact ih h4 (g2b_fd (L := L) (k := n + 2) (by omega) (O := {x | ContinuousAt g x}) hgc hon h v)
        fun x hx => ContinuousAt.continuousWithinAt hx
    refine contDiffAt_succ_iff_hasFDerivAt.2 ⟨fderiv ℝ g, ⟨_, h2, fun x hx =>
      (ContDiffAt.differentiableAt (n := 1) hx (by simp)).hasFDerivAt⟩, contDiffAt_clm h3⟩

/-- The same on a surface. -/
theorem contMDiffAt_of_sobInvHloc {M : Type} [TopologicalSpace M] [ChartedSpace E2 M]
    [IsManifold 𝓘(ℝ, E2) ∞ M] {f : M → E} {x : M} (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y)
    (h : ∀ k : ℕ, ∃ k' ≥ k, SobInvHloc k' f x) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ f x := by
  set κ := extChartAt 𝓘(ℝ, E2) x with hκ
  have h1 : ContDiffAt ℝ ∞ (f ∘ κ.symm) (κ x) := by
    refine contDiffAt_infty.2 fun n => ?_
    obtain ⟨k', hk, h2⟩ := h (n + 2)
    refine contDiffAt_of_sobInvAt sobInv_LE2 n ?_ (p1wi_mono hk h2)
    have ht : Tendsto κ.symm (𝓝 (κ x)) (𝓝 x) := by
      have := continuousAt_extChartAt_symm (I := 𝓘(ℝ, E2)) x
      rwa [ContinuousAt, extChartAt_to_inv] at this
    filter_upwards [ht.eventually hf, extChartAt_target_mem_nhds (I := 𝓘(ℝ, E2)) x] with y hy hy'
    exact hy.comp (continuousAt_extChartAt_symm'' hy')
  have h2 := h1.contMDiffAt.comp x (contMDiffAt_extChartAt (I := 𝓘(ℝ, E2)) (n := ∞))
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) x] with y hy
  exact congrArg f (κ.left_inv hy).symm

variable {X : NodalSurface m} {u : X.S → Q}

/-- **A map which is of the classes `H^k` for all `k` is smooth off the nodal points.** -/
theorem contMDiffAt_of_mapClass (h : ∀ n : ℕ, ∃ δ', MapClass (E := E) (3 + n) δ' u) {x : X.S}
    (hx : x ∉ nodalPts X) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u x := by
  obtain ⟨_, h0⟩ := h 0
  set ψ := chartAt E (u x) with hψ
  have hs := mem_chart_source E (u x)
  have hn : ∀ᶠ y in 𝓝 x, u y ∈ ψ.source := h0.continuous.continuousAt.preimage_mem_nhds
    (ψ.open_source.mem_nhds hs)
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (fun y => ψ (u y)) x := by
    refine contMDiffAt_of_sobInvHloc ?_ fun k => ?_
    · filter_upwards [hn] with y hy
      exact (ψ.continuousAt hy).comp h0.continuous.continuousAt
    · obtain ⟨δ', h2⟩ := h k
      exact ⟨3 + k, by omega, (h2.read (by omega) (chartAt_mem (u x)) hs).off hx⟩
  have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ.symm (ψ (u x)) :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (n := ∞)).contMDiffAt
      (ψ.open_target.mem_nhds (ψ.map_source hs))
  refine (h2.comp x h1).congr_of_eventuallyEq ?_
  filter_upwards [hn] with y hy
  exact (ψ.left_inv hy).symm

/-! ## 2. The equation in holomorphic charts -/

/-- **A solution of `∂̄_J u = 0` in a holomorphic chart**, off a finite set of points. -/
theorem isJHol_off_nodes {O : Set X.S} (hu : ∀ x ∈ O, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u x)
    (h : ∀ x ∈ O, X.dbar J u x = 0) {φ : OpenPartialHomeomorph X.S ℂ} (hφ : P1soHolChart X φ) :
    IsJHol J (fun z => u (φ.symm z)) (φ.target ∩ φ.symm ⁻¹' O) := by
  refine ⟨fun z hz => ((hu _ hz.2).comp z (hφ.smooth_symm z hz.1)).contMDiffWithinAt, fun z hz => ?_⟩
  set p := φ.symm z with hp
  have hps : p ∈ φ.source := φ.map_target hz.1
  have hpz : φ p = z := φ.right_inv hz.1
  set T : E2 →L[ℝ] E := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u p with hT
  -- `Tu ∘ j = J ∘ Tu`
  have h1 : ∀ v, T (X.j.J p v) = J.J (u p) (T v) := fun v => by
    have h2 : (1 / 2 : ℝ) • (T + (J.J (u p)).comp (T.comp (X.j.J p))) = 0 := h p hz.2
    have h3 := congrArg (fun A : E2 →L[ℝ] E => A (X.j.J p v)) ((smul_eq_zero.1 h2).resolve_left (by norm_num))
    have h4 : T (X.j.J p v) + J.J (u p) (T (X.j.J p (X.j.J p v))) = 0 := h3
    rw [show X.j.J p (X.j.J p v) = -v from congrArg (fun A : E2 →L[ℝ] E2 => A v) (X.j.sq p)] at h4
    have h5 : T (-v) = -(T v) := map_neg T v
    have h6 : J.J (u p) (-(T v)) = -(J.J (u p) (T v)) := map_neg (J.J (u p)) (T v)
    rw [h5, h6] at h4
    exact add_neg_eq_zero.1 h4
  set S : ℂ →L[ℝ] E2 := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ.symm z with hS
  have h2 : du E (fun z => u (φ.symm z)) z = T.comp S :=
    mfderiv_comp z ((hu _ hz.2).mdifferentiableAt (by simp)) ((hφ.smooth_symm z hz.1).mdifferentiableAt (by simp))
  -- `S` is complex linear
  have h3 : ∀ w, X.areaMD φ p (S w) = w := fun w => by
    have h4 := mfderiv_comp z ((hφ.smooth p hps).mdifferentiableAt (by simp))
      ((hφ.smooth_symm z hz.1).mdifferentiableAt (by simp))
    have h5 : (φ ∘ φ.symm) =ᶠ[𝓝 z] id := by
      filter_upwards [φ.open_target.mem_nhds hz.1] with y hy using φ.right_inv hy
    have h6 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φ ∘ φ.symm) z = ContinuousLinearMap.id ℝ ℂ :=
      h5.mfderiv_eq.trans mfderiv_id
    exact (congrArg (fun A : ℂ →L[ℝ] ℂ => A w) (h4.symm.trans h6))
  have h4 : S Complex.I = X.j.J p (S 1) := by
    refine areaMD_injective hφ hps ?_
    rw [h3, hφ.holo p hps, h3, mul_one]
  rw [h2]
  change T (S Complex.I) = J.J (u p) (T (S 1))
  rw [h4, h1]

/-! ## 3. The energy near a nodal point -/

/-- **The energy near a nodal point is finite.** -/
theorem exists_energy_node (hJ : IsTame om J) (hk : 3 ≤ k) (hδ : 0 < δ) (hδ' : δ ≤ 2 * Real.pi)
    (hu : MapClass (E := E) k δ u) {x : X.S} (hx : x ∈ nodalPts X) {φ : OpenPartialHomeomorph X.S ℂ}
    (hφ : P1soHolChart X φ) (hxs : x ∈ φ.source) (h0 : φ x = 0) {R : ℝ} (hR : 0 < R)
    (hol : IsJHol J (fun z => u (φ.symm z)) (ball 0 R \ {0})) :
    ∃ r, 0 < r ∧ r ≤ R ∧ energy om J (fun z => u (φ.symm z)) (ball 0 r \ {0}) ≠ ⊤ := by
  classical
  set κ := extChartAt 𝓘(ℝ, E2) x with hκ
  set v : ℂ → Q := fun z => u (φ.symm z) with hv
  have h0t : (0 : ℂ) ∈ φ.target := h0 ▸ φ.map_source hxs
  have h0x : φ.symm 0 = x := by rw [← h0, φ.left_inv hxs]
  have hxκ : x ∈ κ.source := mem_extChartAt_source x
  -- the decay in the holomorphic chart
  have hd : AreaPDecayAt (chartRead (E := E) (u x) v) 0 := by
    have h1 := (hu.punctAdm hk hδ hδ').decay x (mem_nodalFinset.2 hx)
    have hτ : ContDiffAt ℝ 1 (fun z => κ (φ.symm z)) 0 := by
      refine contMDiffAt_iff_contDiffAt.1 ?_
      refine ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) 0 ?_ ((hφ.smooth_symm 0 h0t).of_le (by simp))
      rw [h0x]; exact contMDiffAt_extChartAt
    have hσ : ContDiffAt ℝ 1 (fun y => φ (κ.symm y)) (κ x) := by
      refine contMDiffAt_iff_contDiffAt.1 ?_
      refine ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (κ x) (g := φ) ?_ ?_
      · rw [κ.left_inv hxκ]; exact (hφ.smooth x hxs).of_le (by simp)
      · exact (contMDiffOn_extChartAt_symm x).contMDiffAt (extChartAt_target_mem_nhds x)
    have hc : ContinuousAt φ.symm 0 := φ.continuousAt_symm h0t
    have hs : ∀ᶠ z in 𝓝 (0 : ℂ), φ.symm z ∈ κ.source := hc.preimage_mem_nhds (by
      rw [h0x]; exact extChartAt_source_mem_nhds x)
    have h2 := h1.comp (τ := fun z => κ (φ.symm z)) (σ := fun y => φ (κ.symm y)) (w₀ := 0) hτ hσ
      (by rw [h0x]) (by
        filter_upwards [hs, φ.open_target.mem_nhds h0t] with z hz hz'
        rw [κ.left_inv hz, φ.right_inv hz'])
    refine h2.congr ?_
    filter_upwards [hs] with z hz
    change extChartAt 𝓘(ℝ, E) (u x) (u (κ.symm (κ (φ.symm z)))) = _
    rw [κ.left_inv hz]; rfl
  obtain ⟨γ, hγ, hγ1, C, r₁, hC, hr₁, hdec⟩ := hd
  obtain ⟨R₀, hR₀⟩ := exists_chartDomain J (u x)
  obtain ⟨M, hM0, hM⟩ : ∃ M, 0 ≤ M ∧ NormCompare om J (u x) R₀ M :=
    let ⟨M, h⟩ := exists_normCompare hJ hR₀; ⟨max M 0, le_max_right _ _, h.mono (le_max_left _ _)⟩
  set e := chartAt E (u x) with he
  have hes : u x ∈ e.source := mem_chart_source E (u x)
  have hvc : ContinuousAt v 0 := hu.continuous.continuousAt.comp (φ.continuousAt_symm h0t)
  have hv0 : v 0 = u x := by rw [hv]; exact congrArg u h0x
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ), v z ∈ e.source ∧ e (v z) ∈ closedBall (e (u x)) (R₀ / 2) := by
    have h1 : ContinuousAt (fun z => e (v z)) 0 := ContinuousAt.comp (g := e)
      (by rw [hv0]; exact e.continuousAt hes) hvc
    have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), v z ∈ e.source :=
      hvc.preimage_mem_nhds (by rw [hv0]; exact e.open_source.mem_nhds hes)
    have h3 : ∀ᶠ z in 𝓝 (0 : ℂ), e (v z) ∈ closedBall (e (u x)) (R₀ / 2) :=
      h1.preimage_mem_nhds (by rw [hv0]; exact closedBall_mem_nhds _ (by linarith [hR₀.pos]))
    exact h2.and h3
  obtain ⟨r₂, hr₂, hnear⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  set r := min R (min r₁ r₂) with hr
  have hr0 : 0 < r := by positivity
  have hrR : r ≤ R := min_le_left _ _
  have l1 : r ≤ r₁ := (min_le_right _ _).trans (min_le_left _ _)
  have l2 : r ≤ r₂ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r, hr0, hrR, ?_⟩
  have hOR : IsOpen (ball (0 : ℂ) R \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hbound : ∀ z ∈ ball (0 : ℂ) r \ {0}, energyDensity om J v z ≤ (M * C) ^ 2 * ‖z‖ ^ (2 * γ - 2) := by
    intro z hz
    have hz0 : z ≠ 0 := hz.2
    have hzr : ‖z‖ < r := mem_ball_zero_iff.1 hz.1
    have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz0
    obtain ⟨h1, h2⟩ := hnear z (ball_subset_ball l2 hz.1)
    obtain ⟨-, -, h3⟩ := hdec z hz0 (by rw [sub_zero]; exact hzr.trans_le l1)
    rw [sub_zero] at h3
    have h4 := hM.sq_le _ h2 (fderiv ℝ (chartRead (E := E) (u x) v) z 1)
    have h5 := hol.energyDensity_eq_chartSq (om := om) (q := u x) hOR
      ⟨ball_subset_ball hrR hz.1, hz0⟩ h1
    change Real.sqrt (chartSq om J (u x) (chartRead (E := E) (u x) v z)
      (fderiv ℝ (chartRead (E := E) (u x) v) z 1)) ≤ _ at h4
    rw [← h5] at h4
    have h6 : ‖fderiv ℝ (chartRead (E := E) (u x) v) z 1‖ ≤ C * ‖z‖ ^ (γ - 1) :=
      ((fderiv ℝ (chartRead (E := E) (u x) v) z).le_opNorm 1).trans (by simpa using h3)
    have h7 : Real.sqrt (energyDensity om J v z) ≤ M * C * ‖z‖ ^ (γ - 1) :=
      h4.trans ((mul_le_mul_of_nonneg_left h6 hM0).trans_eq (mul_assoc _ _ _).symm)
    have h8 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h7 2
    rw [Real.sq_sqrt (hJ.energyDensity_nonneg v z), mul_pow, ← Real.rpow_natCast (‖z‖ ^ (γ - 1)),
      ← Real.rpow_mul hz'.le] at h8
    rwa [show (γ - 1) * ((2 : ℕ) : ℝ) = 2 * γ - 2 by push_cast; ring] at h8
  have hint : IntegrableOn (fun z : ℂ => (M * C) ^ 2 * ‖z‖ ^ (2 * γ - 2)) (ball 0 r) := by
    refine integrableOn_ball_of_norm_le_rpow (μ := volume) (C := (M * C) ^ 2) (α := 2 - 2 * γ)
      (by simp) (by simp; linarith) (ae_of_all _ fun z => ?_)
      ((continuous_norm.measurable.pow_const _).const_mul _).aestronglyMeasurable
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      abs_of_nonneg (sq_nonneg _)]
    exact le_of_eq (by congr 2; ring)
  have hms : MeasurableSet (ball (0 : ℂ) r \ {0}) := isOpen_ball.measurableSet.diff (measurableSet_singleton 0)
  refine ne_top_of_le_ne_top (hint.lintegral_lt_top).ne (?_ : energy om J v (ball 0 r \ {0}) ≤ _)
  refine (setLIntegral_mono_ae' hms (ae_of_all _ fun z hz =>
    ENNReal.ofReal_le_ofReal (hbound z hz))).trans (lintegral_mono_set sdiff_subset)

/-! ## 4. The solutions are `J`-holomorphic -/

/-- A solution of `∂̄_J u = 0` off the nodal points, smooth there and of class `(k, δ)`, is
`J`-holomorphic on all of `S`. -/
theorem isJHolMap_of_dbar_off [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J) (hk : 3 ≤ k) (hδ : 0 < δ)
    (hδ' : δ ≤ 2 * Real.pi) (hu : MapClass (E := E) k δ u)
    (hs : ∀ x ∉ nodalPts X, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u x)
    (h : ∀ x ∉ nodalPts X, X.dbar J u x = 0) : IsJHolMap J X u := by
  have hcl : IsClosed (nodalPts X) := X.finite_nodalPts.isClosed
  refine isJHolMap_of_local fun p => ?_
  obtain ⟨φ, hφ, hp, h0⟩ := p1so_exists_holChart X p
  have hol := isJHol_off_nodes (O := (nodalPts X)ᶜ) hs h hφ
  by_cases hpn : p ∈ nodalPts X
  · -- the nodal point is isolated
    have h0t : (0 : ℂ) ∈ φ.target := h0 ▸ φ.map_source hp
    have h0x : φ.symm 0 = p := by rw [← h0, φ.left_inv hp]
    have hN : IsOpen ((nodalPts X \ {p})ᶜ) := (X.finite_nodalPts.sdiff.isClosed).isOpen_compl
    obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 (φ.symm.isOpen_inter_preimage hN) 0
      ⟨h0t, by rw [mem_preimage, h0x]; exact fun h => h.2 rfl⟩
    have hsub : ball (0 : ℂ) R \ {0} ⊆ φ.target ∩ φ.symm ⁻¹' (nodalPts X)ᶜ := fun z hz => by
      obtain ⟨h1, h2⟩ := hball hz.1
      refine ⟨h1, fun h3 => h2 ⟨h3, fun h4 => hz.2 ?_⟩⟩
      have h5 : φ.symm z = p := h4
      rw [mem_singleton_iff, ← φ.right_inv h1, h5, h0]
    obtain ⟨r, hr, hrR, hE⟩ := exists_energy_node hJ.isTame hk hδ hδ' hu hpn hφ hp h0 hR (hol.mono hsub)
    have hsub' : ball (0 : ℂ) r \ {0} ⊆ ball 0 R \ {0} := sdiff_subset_sdiff_left (ball_subset_ball hrR)
    obtain ⟨q, hq⟩ := removable_singularity_at hJ hr ((hol.mono hsub).mono hsub') hE
    refine ⟨φ, hφ, hp, ball 0 r, isOpen_ball, by rw [h0]; exact mem_ball_self hr,
      fun z hz => (hball (ball_subset_ball hrR hz)).1, hq.congr isOpen_ball fun z _ => ?_⟩
    -- the value at the nodal point
    by_cases hz : z = 0
    · subst hz
      rw [update_self]
      have h1 : Tendsto (update (fun z => u (φ.symm z)) 0 q) (𝓝[≠] 0) (𝓝 q) := by
        have h2 := (hq.smooth.contMDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))).continuousAt
        rw [ContinuousAt, update_self] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (update (fun z => u (φ.symm z)) 0 q) (𝓝[≠] 0) (𝓝 (u (φ.symm 0))) := by
        have h3 : ContinuousAt (fun z => u (φ.symm z)) 0 :=
          hu.continuous.continuousAt.comp (φ.continuousAt_symm h0t)
        refine (h3.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        rw [update_of_ne hz]
      exact tendsto_nhds_unique h2 h1
    · rw [update_of_ne hz]
  · exact ⟨φ, hφ, hp, _, φ.symm.isOpen_inter_preimage hcl.isOpen_compl,
      ⟨φ.map_source hp, by rw [mem_preimage, φ.left_inv hp]; exact hpn⟩, inter_subset_left, hol⟩

/-- For a `J`-holomorphic map `∂̄_J u = 0` on all of `S`. -/
theorem IsJHolMap.dbar_eq_zero (h : IsJHolMap J X u) (x : X.S) : X.dbar J u x = 0 := by
  refine smul_eq_zero.2 (Or.inr (ContinuousLinearMap.ext fun v => ?_))
  have h1 := h.mfderiv_j x v
  set T : E2 →L[ℝ] E := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u x with hT
  change T (X.j.J x v) = J.J (u x) (T v) at h1
  change T v + J.J (u x) (T (X.j.J x v)) = 0
  rw [h1, show J.J (u x) (J.J (u x) (T v)) = -(T v) from _root_.GWMemoir.General.AlmostComplexStructure.sq_apply J (u x) _, add_neg_cancel]

variable {α : StableMap om m k δ}

/-- The map of a stable map is `J`-holomorphic, then `∂̄_J α = 0`. -/
theorem IsJHolMap.isHolomorphic (h : IsJHolMap J α.dom α.u) : α.IsHolomorphic J := h.dbar_eq_zero

theorem IsJHolMap.stableCR_eq_zero (h : IsJHolMap J α.dom α.u) : stableCR J α = 0 := by
  rw [stableCR_eq_off, show α.dbar J = 0 from funext h.dbar_eq_zero, g2dOff_zero]

/-- **A solution of `∂̄_J α = 0` off the nodal points is `J`-holomorphic.** -/
theorem isJHolMap_of_stableCR_eq_zero [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J) (hk : 3 ≤ k)
    (hδ : 0 < δ) (hδ' : δ < 2 * Real.pi) (h : stableCR J α = 0) : IsJHolMap J α.dom α.u := by
  have hreg : ∀ n : ℕ, ∃ δ', MapClass (E := E) (3 + n) δ' α.u := fun n =>
    ⟨0, StableMap.mapClass_of_stableCR_eq_zero α hk hδ hδ' h (3 + n) (by positivity) le_rfl⟩
  exact isJHolMap_of_dbar_off hJ hk hδ hδ'.le (StableMap.mapClass hk hδ.le α)
    (fun x hx => contMDiffAt_of_mapClass hreg hx)
    fun x hx => (stableCR_eq_dbar (J := J) α hx).symm.trans (congrFun h x)

/-- **The solutions of `∂̄_J α = 0` are the `J`-holomorphic stable maps.** -/
theorem stableCR_eq_zero_iff_isJHolMap [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J) (hk : 3 ≤ k)
    (hδ : 0 < δ) (hδ' : δ < 2 * Real.pi) : stableCR J α = 0 ↔ IsJHolMap J α.dom α.u :=
  ⟨isJHolMap_of_stableCR_eq_zero hJ hk hδ hδ', IsJHolMap.stableCR_eq_zero⟩

/-- The same for the condition `∂̄_J α = 0` at all points. -/
theorem isHolomorphic_iff_isJHolMap [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J) (hk : 3 ≤ k)
    (hδ : 0 < δ) (hδ' : δ < 2 * Real.pi) : α.IsHolomorphic J ↔ IsJHolMap J α.dom α.u :=
  ⟨fun h => isJHolMap_of_stableCR_eq_zero hJ hk hδ hδ' (by
    rw [stableCR_eq_off, show α.dbar J = 0 from funext h, g2dOff_zero]), IsJHolMap.isHolomorphic⟩

end GWMemoir.General
