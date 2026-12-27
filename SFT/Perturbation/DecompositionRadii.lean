import SFT.Perturbation.DecompositionTransport

/-!
# The discs of an exact decomposition have controlled size

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.7.

The discs of a decomposition are given by their germs at the free punctures. Here their size is estimated.

* **`symm_mem_disc`**: let `h`, `φ` be holomorphic coordinates at `x`, `φ = g ∘ h` near `x`, `g` holomorphic on `{|ζ| < ρ₀}` with `|g(ζ)| ≥ c |ζ|`. If `φ` maps a disc onto `{|w| < 1}` and `1/c ≤ ρ₁ < ρ₀`, then this disc lies in `{|h| < ρ₁}`, and `φ = g ∘ h` on it.
* **`mapsTo_disc_of_circle`**: an injective map of a disc into a surface, which maps a circle into an annulus of a coordinate disc and one point farther out to a point farther out, maps the disc of the circle into the coordinate disc.
* **`norm_deriv_mem`**: bounds for the derivative of a holomorphic map with only one zero, by its values on a circle.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation

/-! ## 1. The size of the discs -/

theorem holFun_chart {X : NodedSurface} {h : OpenPartialHomeomorph X.S ℂ} {x : X.S} (hh : X.IsHolChart h x) {y : X.S} (hy : y ∈ h.source) : HolFun X.j h y := ⟨_, (hh.2.2 y hy).1.hasMFDerivAt, (hh.2.2 y hy).2⟩

/-- The coordinate change is differentiable. -/
theorem differentiableAt_chart_symm {X : NodedSurface} {h φ : OpenPartialHomeomorph X.S ℂ} {x x' : X.S} (hh : X.IsHolChart h x) (hφ : X.IsHolChart φ x') {w : ℂ} (hw : w ∈ φ.target) (hs : φ.symm w ∈ h.source) : DifferentiableAt ℂ (fun w => h (φ.symm w)) w :=
  HolFun.differentiableAt hφ hw (holFun_chart hh hs)

/-- **The disc of `φ` lies in the disc of `h`**, if `φ = g ∘ h` near `x` with `g` holomorphic on a disc of fixed size. -/
theorem symm_mem_disc {X : NodedSurface} {h φ : OpenPartialHomeomorph X.S ℂ} {x : X.S} (hh : X.IsHolChart h x) (hφ : X.IsHolChart φ x) (ht : ball (0 : ℂ) 1 ⊆ φ.target) {ρ₀ ρ₁ c : ℝ} (hc : 0 < c) (h1 : ρ₁ < ρ₀) (h2 : 1 ≤ c * ρ₁)
    (hr : closedBall (0 : ℂ) ρ₁ ⊆ h.target) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 ρ₀)) (hb : ∀ ζ ∈ ball (0 : ℂ) ρ₀, c * ‖ζ‖ ≤ ‖g ζ‖) (hgerm : ∀ᶠ y in 𝓝 x, φ y = g (h y)) :
    ∀ w ∈ ball (0 : ℂ) 1, φ.symm w ∈ h.source ∧ ‖h (φ.symm w)‖ < ρ₁ ∧ g (h (φ.symm w)) = w := by
  have hρ : 0 < ρ₁ := by by_contra h3; nlinarith
  set u : Set ℂ := {w | w ∈ ball (0 : ℂ) 1 ∧ φ.symm w ∈ h.source ∧ ‖h (φ.symm w)‖ < ρ₁ ∧ ∀ᶠ w' in 𝓝 w, g (h (φ.symm w')) = w'} with hu
  suffices hs : ball (0 : ℂ) 1 ⊆ u from fun w hw => ⟨(hs hw).2.1, (hs hw).2.2.1, (hs hw).2.2.2.self_of_nhds⟩
  have hcs : ∀ w ∈ ball (0 : ℂ) 1, ContinuousAt φ.symm w := fun w hw => φ.continuousAt_symm (ht hw)
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hx0 : φ.symm 0 = x := by rw [← hφ.2.1]; exact φ.left_inv hφ.1
  have hop : ∀ w ∈ ball (0 : ℂ) 1, φ.symm w ∈ h.source → ‖h (φ.symm w)‖ < ρ₁ → ∀ᶠ w' in 𝓝 w, φ.symm w' ∈ h.source ∧ ‖h (φ.symm w')‖ < ρ₁ := fun w hw a b =>
    ((hcs w hw).eventually (h.open_source.mem_nhds a)).and (((h.continuousAt a).comp (hcs w hw)).norm.eventually_lt continuousAt_const b)
  have huo : IsOpen u := isOpen_iff_mem_nhds.2 fun w ⟨a, b, c, d⟩ => by
    filter_upwards [isOpen_ball.mem_nhds a, hop w a b c, eventually_eventually_nhds.2 d] with w' e1 e2 e3 using ⟨e1, e2.1, e2.2, e3⟩
  refine (convex_ball (0 : ℂ) 1).isPreconnected.subset_of_closure_inter_subset huo ⟨0, h0, h0, ?_, ?_, ?_⟩ ?_
  · rw [hx0]; exact hh.1
  · rw [hx0, hh.2.1, norm_zero]; exact hρ
  · have h3 : Tendsto φ.symm (𝓝 0) (𝓝 x) := by have := hcs 0 h0; rwa [ContinuousAt, hx0] at this
    filter_upwards [h3.eventually hgerm, isOpen_ball.mem_nhds h0] with w a b
    rw [← a, φ.right_inv (ht b)]
  · rintro w ⟨h3, h4⟩
    -- the closed disc of `h` is closed in the surface
    have hK : IsClosed (h.symm '' closedBall (0 : ℂ) ρ₁) := ((isCompact_closedBall _ _).image_of_continuousOn (h.continuousOn_symm.mono hr)).isClosed
    have h5 : φ.symm w ∈ h.symm '' closedBall (0 : ℂ) ρ₁ := by
      refine hK.mem_of_frequently_of_tendsto (f := φ.symm) (b := 𝓝[u] w) ?_ ((hcs w h4).tendsto.mono_left nhdsWithin_le_nhds)
      have : (𝓝[u] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h3
      refine Eventually.frequently ?_
      filter_upwards [self_mem_nhdsWithin] with w' hw'
      exact ⟨h (φ.symm w'), mem_closedBall_zero_iff.2 hw'.2.2.1.le, h.left_inv hw'.2.1⟩
    obtain ⟨ζ, hζ, h6⟩ := h5
    have h7 : φ.symm w ∈ h.source := h6 ▸ h.map_target (hr hζ)
    have h8 : ‖h (φ.symm w)‖ ≤ ρ₁ := by rw [← h6, h.right_inv (hr hζ)]; exact mem_closedBall_zero_iff.1 hζ
    -- `g ∘ h ∘ φ⁻¹` is holomorphic near `w`, and the identity at points near `w`
    have h9 : ∀ᶠ w' in 𝓝 w, w' ∈ ball (0 : ℂ) 1 ∧ φ.symm w' ∈ h.source ∧ h (φ.symm w') ∈ ball (0 : ℂ) ρ₀ :=
      Filter.Eventually.and (isOpen_ball.mem_nhds h4) (((hcs w h4).eventually (h.open_source.mem_nhds h7)).and
        ((ContinuousAt.comp (g := h) (f := φ.symm) (h.continuousAt h7) (hcs w h4)).eventually (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (h8.trans_lt h1)))))
    obtain ⟨ε, hε, h10⟩ := Metric.eventually_nhds_iff_ball.1 h9
    have h11 : DifferentiableOn ℂ (fun w => g (h (φ.symm w))) (ball w ε) := fun w' hw' => by
      obtain ⟨b1, b2, b3⟩ := h10 w' hw'
      exact (DifferentiableAt.comp (g := g) (f := fun w => h (φ.symm w)) w' (hg.differentiableAt (isOpen_ball.mem_nhds b3)) (differentiableAt_chart_symm hh hφ (ht b1) b2)).differentiableWithinAt
    obtain ⟨w₁, k1, k2⟩ := mem_closure_iff_nhds.1 h3 _ (ball_mem_nhds w hε)
    have h12 := (h11.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id (convex_ball w ε).isPreconnected k1 k2.2.2.2
    have h13 : g (h (φ.symm w)) = w := h12 (mem_ball_self hε)
    refine ⟨h4, h7, ?_, Filter.mem_of_superset (ball_mem_nhds w hε) h12⟩
    have h14 := hb _ (mem_ball_zero_iff.2 (h8.trans_lt h1))
    rw [h13] at h14
    have h15 := mem_ball_zero_iff.1 h4
    by_contra h16
    nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 h16) hc.le]

/-! ## 2. A disc which is mapped into a disc -/

/-- **An injective map of a disc into a surface** which maps a circle into the annulus `{a < |h| < m}` and one point outside the circle to a point with `|h| > m` maps the disc of the circle into `{|h| < m}`.
The complement of a closed coordinate disc in its component is connected; it contains a point which is not in the image of the inner disc. -/
theorem mapsTo_disc_of_circle {X : NodedSurface} {h : OpenPartialHomeomorph X.S ℂ} {ρ₁ ρ₂ m : ℝ} (hρ : 0 < ρ₁) (hm : 0 < m) (hm1 : m < 1) (hr : ball (0 : ℂ) 1 ⊆ h.target) {θ : ℂ → X.S} (hθ : ContinuousOn θ (closedBall 0 ρ₂)) (hρ2 : ρ₁ < ρ₂) (hinj : InjOn θ (closedBall 0 ρ₂))
    (hop : ∀ U ⊆ ball (0 : ℂ) ρ₁, IsOpen U → IsOpen (θ '' U)) (hci : ∀ z : ℂ, ‖z‖ = ρ₁ → θ z ∈ h.source ∧ ‖h (θ z)‖ < m) {t : ℂ} (h1 : ρ₁ < ‖t‖) (h2 : ‖t‖ ≤ ρ₂) (h3 : θ t ∈ h.source) (h4 : m < ‖h (θ t)‖) (h5 : ‖h (θ t)‖ < 1) :
    ∀ z ∈ ball (0 : ℂ) ρ₁, θ z ∈ h.source ∧ ‖h (θ z)‖ < m := by
  -- the closed set `D = {|h| ≤ m}`
  set D : Set X.S := h.symm '' closedBall (0 : ℂ) m with hD
  have hsub : closedBall (0 : ℂ) m ⊆ h.target := (closedBall_subset_ball hm1).trans hr
  have hDc : IsClosed D := ((isCompact_closedBall _ _).image_of_continuousOn (h.continuousOn_symm.mono hsub)).isClosed
  have hmem : ∀ x, x ∈ D ↔ x ∈ h.source ∧ ‖h x‖ ≤ m := fun x => by
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨h.map_target (hsub hw), by rw [h.right_inv (hsub hw)]; exact mem_closedBall_zero_iff.1 hw⟩
    · rintro ⟨a, b⟩
      exact ⟨h x, mem_closedBall_zero_iff.2 b, h.left_inv a⟩
  set D' : Set X.S := h.source ∩ h ⁻¹' ball (0 : ℂ) m with hD'
  have hD'o : IsOpen D' := h.isOpen_inter_preimage isOpen_ball
  set A : Set X.S := h.symm '' (ball (0 : ℂ) 1 \ closedBall 0 m) with hA
  have hAc : IsPreconnected A := by
    have h6 : IsPreconnected (ball (0 : ℂ) 1 \ closedBall 0 m) := by
      have h7 := SmallDiskStructure.isPreconnected_annulus hm
      rwa [show {z : ℂ | m < ‖z‖ ∧ ‖z‖ < 1} = ball (0 : ℂ) 1 \ closedBall 0 m from ?_] at h7
      ext z
      rw [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le]
      exact and_comm
    exact h6.image _ (h.continuousOn_symm.mono (sdiff_subset.trans hr))
  have hAo : IsOpen A := h.isOpen_image_symm_of_subset_target (isOpen_ball.sdiff isClosed_closedBall) (sdiff_subset.trans hr)
  set U : Set X.S := θ '' ball 0 ρ₁ with hU
  have hUo : IsOpen U := hop _ subset_rfl isOpen_ball
  have hcb : closedBall (0 : ℂ) ρ₁ ⊆ closedBall 0 ρ₂ := closedBall_subset_closedBall hρ2.le
  -- off `D`, the image of the disc is closed
  have hUc : closure U ⊆ U ∪ D' := by
    have h6 : IsClosed (θ '' closedBall 0 ρ₁) := ((isCompact_closedBall _ _).image_of_continuousOn (hθ.mono hcb)).isClosed
    refine (closure_minimal (image_mono ball_subset_closedBall) h6).trans ?_
    rintro _ ⟨z, hz, rfl⟩
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h7 | h7
    · exact Or.inl ⟨z, mem_ball_zero_iff.2 h7, rfl⟩
    · exact Or.inr ⟨(hci z h7).1, mem_ball_zero_iff.2 (hci z h7).2⟩
  have htA : θ t ∈ A := ⟨h (θ t), ⟨mem_ball_zero_iff.2 h5, fun h6 => absurd (mem_closedBall_zero_iff.1 h6) (not_le.2 h4)⟩, h.left_inv h3⟩
  have htU : θ t ∉ U := by
    rintro ⟨z, hz, h6⟩
    have h7 := hinj (hcb (ball_subset_closedBall hz)) (mem_closedBall_zero_iff.2 h2) h6
    rw [h7, mem_ball_zero_iff] at hz
    exact lt_asymm h1 hz
  have hAD : Disjoint A D := by
    rw [Set.disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ h6
    have h7 := ((hmem _).1 h6).2
    rw [h.right_inv (hr hw.1)] at h7
    exact hw.2 (mem_closedBall_zero_iff.2 h7)
  have hD'D : D' ⊆ D := fun x hx => (hmem x).2 ⟨hx.1, (mem_ball_zero_iff.1 hx.2).le⟩
  -- the annulus does not meet the image
  have hAU : Disjoint A U := by
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra h6
    have h7 := hAc.subset_of_closure_inter_subset hUo (nonempty_iff_ne_empty.2 h6) fun x hx => (hUc hx.1).resolve_right fun h8 => hAD.le_bot ⟨hx.2, hD'D h8⟩
    exact htU (h7 htA)
  -- `U ∖ D` is open and closed, and misses the component of `θ t`; the image of the disc and its circle are connected
  have h8 : IsClopen (U \ D) := by
    refine ⟨isClosed_of_closure_subset fun x hx => ?_, hUo.sdiff hDc⟩
    have h9 : x ∉ D' := fun h9 => by
      obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hx D' hD'o h9
      exact hy'.2 (hD'D hy)
    have h10 : x ∈ U := (hUc (closure_mono sdiff_subset hx)).resolve_right h9
    refine ⟨h10, fun h11 => ?_⟩
    -- `|h x| = m`: the points near `x` lie in the open disc, on the circle, or in the annulus
    obtain ⟨a, b⟩ := (hmem x).1 h11
    have h12 : ‖h x‖ < 1 := b.trans_lt hm1
    have h13 : x ∈ U ∩ (h.source ∩ h ⁻¹' ball (0 : ℂ) 1) := ⟨h10, a, mem_ball_zero_iff.2 h12⟩
    obtain ⟨y, ⟨hy1, hy2, hy3⟩, hy4⟩ := mem_closure_iff.1 hx _ (hUo.inter (h.isOpen_inter_preimage isOpen_ball)) h13
    refine hAU.le_bot ⟨⟨h y, ⟨hy3, fun h14 => hy4.2 ((hmem y).2 ⟨hy2, mem_closedBall_zero_iff.1 h14⟩)⟩, h.left_inv hy2⟩, hy1⟩
  have h9 : U \ D = ∅ := by
    by_contra h10
    obtain ⟨y, ⟨z, hz, rfl⟩, hy⟩ := nonempty_iff_ne_empty.2 h10
    have h11 : IsPreconnected (θ '' closedBall 0 ρ₁) := (convex_closedBall (0 : ℂ) ρ₁).isPreconnected.image _ (hθ.mono hcb)
    have h12 := h11.subset_isClopen h8 ⟨_, mem_image_of_mem _ (ball_subset_closedBall hz), ⟨mem_image_of_mem _ hz, hy⟩⟩
    have h13 : ‖(ρ₁ : ℂ)‖ = ρ₁ := by rw [Complex.norm_real, Real.norm_of_nonneg hρ.le]
    have h14 := h12 (mem_image_of_mem θ (mem_closedBall_zero_iff.2 h13.le))
    exact h14.2 ((hmem _).2 ⟨(hci _ h13).1, (hci _ h13).2.le⟩)
  intro z hz
  have h10 : θ z ∈ D := by
    by_contra h11
    have : θ z ∈ U \ D := ⟨mem_image_of_mem _ hz, h11⟩
    rw [h9] at this; exact this
  obtain ⟨a, b⟩ := (hmem _).1 h10
  refine ⟨a, b.lt_of_ne fun h11 => ?_⟩
  -- the circle `|h| = m` lies in the closure of the annulus
  have h12 : θ z ∈ closure A := by
    have h13 : h (θ z) ∈ closure (ball (0 : ℂ) 1 \ closedBall 0 m) := by
      refine mem_closure_iff_nhds_basis nhds_basis_ball |>.2 fun ε hε => ?_
      obtain ⟨s, hs1, hs2⟩ := exists_between (show (1 : ℝ) < min (1 / m) (1 + ε / m) from lt_min ((one_lt_div hm).2 hm1) (by have := div_pos hε hm; linarith))
      have hs3 : s * m < 1 := (lt_div_iff₀ hm).1 (hs2.trans_le (min_le_left _ _))
      have hs4 : (s - 1) * m < ε := (lt_div_iff₀ hm).1 (by linarith [hs2.trans_le (min_le_right _ _)])
      have hs0 : 0 < s := one_pos.trans hs1
      refine ⟨(s : ℂ) * h (θ z), ⟨?_, ?_⟩, ?_⟩
      · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le, h11]; exact hs3
      · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le, h11, not_le]; nlinarith
      · rw [mem_ball, dist_eq_norm, show (s : ℂ) * h (θ z) - h (θ z) = ((s - 1 : ℝ) : ℂ) * h (θ z) by push_cast; ring, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), h11]; exact hs4
    have h14 := mem_closure_image (f := h.symm) (h.continuousAt_symm (h.map_source a)) h13
    rwa [h.left_inv a] at h14
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 h12 U hUo (mem_image_of_mem _ hz)
  exact hAU.le_bot ⟨hy2, hy1⟩

/-! ## 3. The derivative -/

/-- **Bounds for the derivative at the only zero**, by the values on a circle. -/
theorem norm_deriv_mem {F : ℂ → ℂ} {ρ a m : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (hF : DifferentiableOn ℂ F (ball 0 ρ)) (hc : ContinuousOn F (closedBall 0 ρ)) (h0 : F 0 = 0) (hne : ∀ z ∈ closedBall (0 : ℂ) ρ, z ≠ 0 → F z ≠ 0) (hd : deriv F 0 ≠ 0) (h1 : ∀ z : ℂ, ‖z‖ = ρ → a ≤ ‖F z‖ ∧ ‖F z‖ ≤ m) :
    a / ρ ≤ ‖deriv F 0‖ ∧ ‖deriv F 0‖ ≤ m / ρ := by
  set u := dslope F 0 with hu
  have hb : ball (0 : ℂ) ρ ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ hρ
  have u1 : DifferentiableOn ℂ u (ball 0 ρ) := (Complex.differentiableOn_dslope hb).2 hF
  have u2 : ContinuousOn u (closedBall 0 ρ) := (continuousOn_dslope (closedBall_mem_nhds _ hρ)).2 ⟨hc, hF.differentiableAt hb⟩
  have u3 : u 0 = deriv F 0 := dslope_same _ _
  have u4 : ∀ z : ℂ, z ≠ 0 → u z = F z / z := fun z hz => by rw [hu, dslope_of_ne _ hz, slope_def_field, h0, sub_zero, sub_zero]
  have u5 : ∀ z ∈ closedBall (0 : ℂ) ρ, u z ≠ 0 := fun z hz => by
    by_cases h : z = 0
    · rw [h, u3]; exact hd
    · rw [u4 z h]; exact div_ne_zero (hne z hz h) h
  have u6 : DiffContOnCl ℂ u (ball 0 ρ) := ⟨u1, by rwa [closure_ball _ hρ.ne']⟩
  have u7 : DiffContOnCl ℂ (fun z => (u z)⁻¹) (ball 0 ρ) := ⟨fun z hz => (u1 z hz).inv (u5 z (ball_subset_closedBall hz)), by rw [closure_ball _ hρ.ne']; exact u2.inv₀ u5⟩
  have hz : ∀ z ∈ frontier (ball (0 : ℂ) ρ), ‖z‖ = ρ ∧ z ≠ 0 := fun z hz => by
    rw [frontier_ball _ hρ.ne', mem_sphere_zero_iff_norm] at hz
    exact ⟨hz, norm_pos_iff.1 (hz ▸ hρ)⟩
  have h2 := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball u6 (C := m / ρ) (fun z h => by
    rw [u4 z (hz z h).2, norm_div, (hz z h).1]; exact div_le_div_of_nonneg_right (h1 z (hz z h).1).2 hρ.le) (subset_closure (mem_ball_self hρ))
  have h3 := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball u7 (C := ρ / a) (fun z h => by
    rw [u4 z (hz z h).2, inv_div, norm_div, (hz z h).1]; exact div_le_div_of_nonneg_left hρ.le ha (h1 z (hz z h).1).1) (subset_closure (mem_ball_self hρ))
  rw [u3] at h2 h3
  refine ⟨?_, h2⟩
  rw [norm_inv] at h3
  have h4 := inv_anti₀ (inv_pos.2 (norm_pos_iff.2 hd)) h3
  rwa [inv_inv, inv_div] at h4

end SFT
