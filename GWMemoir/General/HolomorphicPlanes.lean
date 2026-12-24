import GWMemoir.General.FiniteAutEnergy

/-!
# Injective holomorphic maps from the punctured plane into a closed Riemann surface

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Appendix 5.2 (pp. 146–149):
the limits of the bubbling-off analysis are injective holomorphic maps defined on `ℂ` or on the
cylinder `ℝ × S¹ = ℂ \ {0}` with values in a component `C` of a noded surface; by the
removable singularity theorem they extend to `S²`, so that `C` is a sphere.

* `HolInto X h z`: the map `h : ℂ → S` is holomorphic near `z`.
* `isPreconnected_component_sdiff`: a component without finitely many points is connected.
* `exists_map_area_bound`: `∫ |h^*α|²` is bounded for a holomorphic `1`-form `α`, for `h` injective.
* `simplyConnected_of_punctured_plane`: a component which contains the image of an injective
  holomorphic map `h : ℂ \ {0} → S` is a sphere.
* **`exists_two_points`**: the image of `h` is the component without at most two points.
* **`isUnstable_of_punctured_plane`**: if `h` omits the special points, the component is not stable.
-/

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory Function
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace GWMemoir.General

open NodalSurface

variable {m : ℕ} {X : NodalSurface m} {p : X.S}

/-! ## 1. Holomorphic maps from open subsets of `ℂ` -/

/-- **`h : ℂ → S` is holomorphic near `z`**: read in some holomorphic chart at `h z` it is
analytic. -/
def HolInto (X : NodalSurface m) (h : ℂ → X.S) (z : ℂ) : Prop :=
  ContinuousAt h z ∧ ∃ ψ : OpenPartialHomeomorph X.S ℂ, P1soHolChart X ψ ∧ h z ∈ ψ.source ∧
    AnalyticAt ℂ (fun w => ψ (h w)) z

namespace HolInto

variable {h : ℂ → X.S} {z : ℂ}

/-- Holomorphic functions pull back to analytic functions. -/
theorem comp_hol (hh : HolInto X h z) {f : X.S → ℂ} (hf : P1uaHolAt X f (h z)) :
    AnalyticAt ℂ (fun w => f (h w)) z := by
  obtain ⟨hc, ψ, hψ, hz, ha⟩ := hh
  have h1 : AnalyticAt ℂ (fun w => f (ψ.symm w)) (ψ (h z)) := hf.read hψ hz
  have h2 := AnalyticAt.comp (g := fun w => f (ψ.symm w)) (f := fun w => ψ (h w)) (x := z) h1 ha
  refine h2.congr ?_
  filter_upwards [hc.eventually (ψ.open_source.mem_nhds hz)] with w hw
  simp only [comp_apply, ψ.left_inv hw]

theorem read (hh : HolInto X h z) {ψ : OpenPartialHomeomorph X.S ℂ} (hψ : P1soHolChart X ψ)
    (hz : h z ∈ ψ.source) : AnalyticAt ℂ (fun w => ψ (h w)) z :=
  hh.comp_hol (p1ua_hol_chart hψ hz)

theorem eventually (hh : HolInto X h z) : ∀ᶠ w in 𝓝 z, HolInto X h w := by
  obtain ⟨hc, ψ, hψ, hz, ha⟩ := hh
  have h1 : ∀ᶠ w in 𝓝 z, h w ∈ ψ.source := hc.eventually (ψ.open_source.mem_nhds hz)
  filter_upwards [h1.eventually_nhds, h1, ha.eventually_analyticAt] with w hw hws hwa
  refine ⟨?_, ψ, hψ, hws, hwa⟩
  have h2 : ContinuousAt (fun v => ψ.symm (ψ (h v))) w :=
    ContinuousAt.comp (g := ψ.symm) (f := fun v => ψ (h v)) (ψ.continuousAt_symm (ψ.map_source hws))
      hwa.continuousAt
  exact h2.congr (hw.mono fun v hv => ψ.left_inv hv)

theorem congr (hh : HolInto X h z) {h' : ℂ → X.S} (he : h =ᶠ[𝓝 z] h') : HolInto X h' z := by
  obtain ⟨hc, ψ, hψ, hz, ha⟩ := hh
  exact ⟨hc.congr he, ψ, hψ, he.self_of_nhds ▸ hz, ha.congr (he.mono fun w hw => by simp only [hw])⟩

/-- Composition with an analytic function. -/
theorem comp_analytic {τ : ℂ → ℂ} {w : ℂ} (hh : HolInto X h (τ w)) (hτ : AnalyticAt ℂ τ w) :
    HolInto X (fun v => h (τ v)) w := by
  obtain ⟨hc, ψ, hψ, hz, ha⟩ := hh
  exact ⟨ContinuousAt.comp (g := h) hc hτ.continuousAt, ψ, hψ, hz,
    AnalyticAt.comp (g := fun v => ψ (h v)) ha hτ⟩

/-- The inverse of a holomorphic chart composed with an analytic function. -/
theorem of_chart {ψ : OpenPartialHomeomorph X.S ℂ} (hψ : P1soHolChart X ψ) {w : ℂ → ℂ}
    (hw : AnalyticAt ℂ w z) (hz : w z ∈ ψ.target) : HolInto X (fun v => ψ.symm (w v)) z := by
  refine ⟨ContinuousAt.comp (g := ψ.symm) (ψ.continuousAt_symm hz) hw.continuousAt, ψ, hψ,
    ψ.map_target hz, hw.congr ?_⟩
  filter_upwards [hw.continuousAt.eventually (ψ.open_target.mem_nhds hz)] with v hv
  exact (ψ.right_inv hv).symm

end HolInto

/-! ## 2. Components without finitely many points -/

/-- A disc without its centre is connected. -/
lemma isPreconnected_punctured_ball (c : ℂ) (r : ℝ) : IsPreconnected (ball c r \ {c}) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.2 hr, empty_sdiff]; exact isPreconnected_empty
  have h1 : IsPreconnected {w : ℂ | w.re < Real.log r} :=
    (convex_halfSpace_re_lt (Real.log r)).isPreconnected
  have h2 : (fun w : ℂ => c + Complex.exp w) '' {w : ℂ | w.re < Real.log r} = ball c r \ {c} := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨?_, fun h => Complex.exp_ne_zero w (add_eq_left.1 (mem_singleton_iff.1 h))⟩
      rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_exp]
      exact (Real.lt_log_iff_exp_lt hr).1 hw
    · rintro ⟨h3, h4⟩
      have h5 : z - c ≠ 0 := sub_ne_zero.2 h4
      refine ⟨Complex.log (z - c), ?_, by simp only [Complex.exp_log h5]; ring⟩
      change (Complex.log (z - c)).re < _
      rw [Complex.log_re]
      exact Real.log_lt_log (norm_pos_iff.2 h5) (mem_ball_iff_norm.1 h3)
  rw [← h2]
  exact h1.image _ (by fun_prop)

/-- Every point of `S` has small neighbourhoods `V` such that `V \ {y}` is connected. -/
lemma exists_punctured_nhd {y : X.S} {W : Set X.S} (hW : W ∈ 𝓝 y) :
    ∃ V ∈ 𝓝 y, V ⊆ W ∧ IsOpen V ∧ IsPreconnected (V \ {y}) := by
  obtain ⟨φ, hφ, hy, h0⟩ := p1so_exists_holChart X y
  have ht : (0 : ℂ) ∈ φ.target := h0 ▸ φ.map_source hy
  have hs : φ.symm 0 = y := by rw [← h0, φ.left_inv hy]
  have h1 : φ.symm ⁻¹' W ∈ 𝓝 (0 : ℂ) := φ.continuousAt_symm ht (by rwa [hs])
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 (inter_mem (φ.open_target.mem_nhds ht) h1)
  have hrt : ball (0 : ℂ) r ⊆ φ.target := fun z hz => (hrs hz).1
  have hVo : IsOpen (φ.symm '' ball 0 r) := φ.symm.isOpen_image_of_subset_source isOpen_ball hrt
  refine ⟨φ.symm '' ball 0 r, hVo.mem_nhds ⟨0, mem_ball_self hr, hs⟩, ?_, hVo, ?_⟩
  · rintro - ⟨z, hz, rfl⟩; exact (hrs hz).2
  · have e : φ.symm '' ball 0 r \ {y} = φ.symm '' (ball 0 r \ {0}) := by
      ext q
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, hq⟩
        exact ⟨z, ⟨hz, fun h => hq (by rw [mem_singleton_iff.1 h]; exact hs)⟩, rfl⟩
      · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
        refine ⟨⟨z, hz, rfl⟩, fun h => hz0 ?_⟩
        exact φ.symm.injOn (hrt hz) ht ((mem_singleton_iff.1 h).trans hs.symm)
    rw [e]
    exact (isPreconnected_punctured_ball 0 r).image _
      (φ.continuousOn_symm.mono (sdiff_subset.trans hrt))

/-- **A component without finitely many points is connected.** -/
theorem isPreconnected_component_sdiff (p : X.S) {F : Set X.S} (hF : F.Finite) :
    IsPreconnected (connectedComponent p \ F) := by
  have hFc : IsClosed F := hF.isClosed
  have hC := p1ut_isOpen_comp X p
  have hD : IsOpen (connectedComponent p \ F) := hC.sdiff hFc
  rw [isPreconnected_iff_subset_of_disjoint]
  intro A B hA hB hAB hdis
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨b, hb, hbA⟩ := not_subset.1 hcon.1
  obtain ⟨a, ha, haB⟩ := not_subset.1 hcon.2
  have haA : a ∈ A := (hAB ha).resolve_right haB
  have hbB : b ∈ B := (hAB hb).resolve_left hbA
  -- `y` has a punctured neighbourhood in `A`
  have key : ∀ y ∈ connectedComponent p, ∀ᶠ z in 𝓝[≠] y, z ∈ A ∧ z ∈ connectedComponent p \ F := by
    refine component_induction (x₀ := a) ha.1 ?_ (fun y hy h => ?_) (fun y hy h => ?_)
    · exact Filter.Eventually.filter_mono nhdsWithin_le_nhds
        ((hA.eventually_mem haA).and (hD.eventually_mem ha))
    · rw [eventually_nhdsWithin_iff] at h
      filter_upwards [h.eventually_nhds] with z hz
      rcases eq_or_ne z y with rfl | hne
      · exact eventually_nhdsWithin_iff.2 hz
      · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
        filter_upwards [hz, isOpen_ne.mem_nhds hne] with w hw hw' using hw hw'
    · obtain ⟨V, hV, hVs, hVo, hVc⟩ := exists_punctured_nhd (y := y)
        (W := connectedComponent p ∩ (F \ {y})ᶜ) (inter_mem (hC.mem_nhds hy)
          ((hF.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl))
      have hVD : V \ {y} ⊆ connectedComponent p \ F := fun z hz =>
        ⟨(hVs hz.1).1, fun hzF => (hVs hz.1).2 ⟨hzF, hz.2⟩⟩
      obtain ⟨z, hz, hzV⟩ := (h.and_eventually (hVo.eventually_mem (mem_of_mem_nhds hV))).exists
      have h3 : ∀ᶠ w in 𝓝[≠] z, w ≠ y := by
        rcases eq_or_ne z y with rfl | hne
        · exact self_mem_nhdsWithin
        · exact Filter.Eventually.filter_mono nhdsWithin_le_nhds (isOpen_ne.eventually_mem hne)
      have h5 : ∀ᶠ w in 𝓝[≠] z, w ∈ V :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds (hVo.eventually_mem hzV)
      have := neBot_punctured z
      obtain ⟨w, ⟨hwA, -⟩, hwV, hwy⟩ := (hz.and (h5.and h3)).exists
      have h4 : V \ {y} ⊆ A :=
        fun v hv => by
          by_contra hvA
          have hvB : v ∈ B := (hAB (hVD hv)).resolve_left hvA
          obtain ⟨t, ht, ht'⟩ := hVc A B hA hB (hVD.trans hAB) ⟨w, ⟨hwV, hwy⟩, hwA⟩ ⟨v, hv, hvB⟩
          have : t ∈ (connectedComponent p \ F) ∩ (A ∩ B) := ⟨hVD ht, ht'⟩
          rw [hdis] at this; exact this
      rw [eventually_nhdsWithin_iff]
      filter_upwards [hV] with z hz hzy
      exact ⟨h4 ⟨hz, hzy⟩, hVD ⟨hz, hzy⟩⟩
  have := neBot_punctured b
  obtain ⟨w, ⟨h1, h2⟩, h3⟩ := ((key b hb.1).and
    (Filter.Eventually.filter_mono nhdsWithin_le_nhds (hB.eventually_mem hbB))).exists
  have : w ∈ (connectedComponent p \ F) ∩ (A ∩ B) := ⟨h2, h1, h3⟩
  rw [hdis] at this; exact this

/-! ## 3. The area bound -/

variable {P : X.S → X.S → ℂ}

/-- **The coefficient of `h^*α`.** -/
def mapCoeff (P : X.S → X.S → ℂ) (h : ℂ → X.S) (z : ℂ) : ℂ :=
  deriv (fun w => P (h z) (h w)) z

lemma mapCoeff_eq {h : ℂ → X.S} {z : ℂ} (hh : HolInto X h z) {q : X.S} (hq : IsPrimAt P q (h z)) :
    mapCoeff P h z = deriv (fun w => P q (h w)) z := by
  obtain ⟨c, hc⟩ := hq
  have h1 : ∀ᶠ w in 𝓝 z, P q (h w) = P (h z) (h w) + c := hh.1.eventually hc
  rw [Filter.EventuallyEq.deriv_eq h1, deriv_add_const]; rfl

lemma differentiableAt_mapCoeff (hP : LocalForm X p P) {h : ℂ → X.S} {z : ℂ} (hh : HolInto X h z)
    (hC : h z ∈ connectedComponent p) : DifferentiableAt ℂ (mapCoeff P h) z := by
  have hself : IsPrimAt P (h z) (h z) := ⟨0, Eventually.of_forall fun _ => (add_zero _).symm⟩
  refine (hh.comp_hol (hself.hol hP hC)).deriv.differentiableAt.congr_of_eventuallyEq ?_
  filter_upwards [hh.eventually, hh.1.eventually (hP.co _ hC)] with w hw hw'
  exact mapCoeff_eq hw hw'

/-- **The integral of `|h^*α|²` is bounded** by a constant which does not depend on the injective
holomorphic map `h : D → C`. -/
theorem exists_map_area_bound (hP : LocalForm X p P) : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧
    ∀ (h : ℂ → X.S) (D : Set ℂ), IsOpen D → (∀ z ∈ D, HolInto X h z) → InjOn h D →
      MapsTo h D (connectedComponent p) → ∫⁻ z in D, ‖mapCoeff P h z‖ₑ ^ 2 ≤ M := by
  classical
  have hd := fun q : connectedComponent p => exists_disc hP q.2 univ_mem
  choose ψ hψ hqs h0 R hR hRt hRp using hd
  set O : connectedComponent p → Set X.S := fun q => (ψ q).source ∩ ψ q ⁻¹' ball 0 (R q) with hO
  have hOo : ∀ q, IsOpen (O q) := fun q => (ψ q).isOpen_inter_preimage isOpen_ball
  obtain ⟨T, hT⟩ := (isClosed_connectedComponent (x := p)).isCompact.elim_finite_subcover O hOo
    fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hqs ⟨y, hy⟩, by
      rw [mem_preimage, h0 ⟨y, hy⟩]; exact mem_ball_self (hR _)⟩
  set E : connectedComponent p → ℝ≥0∞ := fun q =>
    ∫⁻ w in ball 0 (R q), ‖deriv (fun z => P q.1 ((ψ q).symm z)) w‖ₑ ^ 2 with hE
  have han : ∀ q, ∀ w ∈ closedBall (0 : ℂ) (R q),
      AnalyticAt ℂ (fun z => P q.1 ((ψ q).symm z)) w := fun q w hw =>
    analyticAt_prim hP (hψ q) (hRt q hw) (hRp q w hw).1 (hRp q w hw).2.1
  refine ⟨∑ q ∈ T, E q, ENNReal.sum_ne_top.2 fun q _ => ?_, fun h D hDo hhol hinj hmaps => ?_⟩
  · have hc : ContinuousOn (fun w => ‖deriv (fun z => P q.1 ((ψ q).symm z)) w‖)
        (closedBall 0 (R q)) := fun w hw => (han q w hw).deriv.continuousAt.norm.continuousWithinAt
    obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) (R q)).exists_bound_of_continuousOn hc
    refine ((setLIntegral_mono' measurableSet_ball (g := fun _ => ENNReal.ofReal K ^ 2)
      fun w hw => ?_).trans_lt ?_).ne
    · have := hK w (ball_subset_closedBall hw)
      rw [norm_norm] at this
      rw [← ofReal_norm]
      gcongr
    · rw [setLIntegral_const]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) measure_ball_lt_top
  · set A : connectedComponent p → Set ℂ := fun q => D ∩ h ⁻¹' O q with hAdef
    have hcont : ContinuousOn h D := fun z hz => (hhol z hz).1.continuousWithinAt
    have hAo : ∀ q, IsOpen (A q) := fun q => hcont.isOpen_inter_preimage hDo (hOo q)
    have hcov : D ⊆ ⋃ q : T, A q := fun z hz => by
      obtain ⟨q, hq⟩ := mem_iUnion.1 (hT (hmaps hz))
      obtain ⟨hqT, hq⟩ := mem_iUnion.1 hq
      exact mem_iUnion.2 ⟨⟨q, hqT⟩, hz, hq⟩
    calc _ ≤ ∫⁻ z in ⋃ q : T, A q, ‖mapCoeff P h z‖ₑ ^ 2 := lintegral_mono_set hcov
      _ ≤ ∑' q : T, ∫⁻ z in A q, ‖mapCoeff P h z‖ₑ ^ 2 := lintegral_iUnion_le _ _
      _ = ∑ q : T, ∫⁻ z in A q, ‖mapCoeff P h z‖ₑ ^ 2 := tsum_fintype _
      _ ≤ ∑ q : T, E q := Finset.sum_le_sum fun q _ => ?_
      _ = ∑ q ∈ T, E q := Finset.sum_coe_sort T E
    have hsy : ∀ z ∈ A q, (ψ q).symm (ψ q (h z)) = h z := fun z hz => (ψ q).left_inv hz.2.1
    have hball : MapsTo (fun z => ψ q (h z)) (A q) (ball 0 (R q)) := fun z hz => hz.2.2
    refine le_trans (le_of_eq ?_) (lintegral_comp_le (g := fun z => P q.1.1 ((ψ q).symm z)) (hAo q)
      (fun z hz => ((hhol z hz.1).read (hψ q) hz.2.1).differentiableAt)
      (fun a ha b hb hab => hinj ha.1 hb.1 ((ψ q).injOn ha.2.1 hb.2.1 hab)) hball
      fun z hz => (han q _ (ball_subset_closedBall (hball hz))).differentiableAt)
    refine setLIntegral_congr_fun (hAo q).measurableSet fun z hz => ?_
    have h1 : IsPrimAt P q.1.1 (h z) := by
      have := (hRp q (ψ q (h z)) (ball_subset_closedBall (hball hz))).2.1
      rwa [hsy z hz] at this
    rw [mapCoeff_eq (hhol z hz.1) h1]
    congr 2
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [(hAo q).mem_nhds hz] with w hw
    simp only [hsy w hw]

/-! ## 4. A component with a punctured plane is a sphere -/

/-- A holomorphic function on `ℂ \ {0}` with `∫ |f|² < ∞` vanishes. -/
theorem eq_zero_of_punctured {f : ℂ → ℂ} (hf : ∀ z ≠ 0, DifferentiableAt ℂ f z) {M : ℝ≥0∞}
    (hM : M ≠ ⊤) (h : ∫⁻ z in {0}ᶜ, ‖f z‖ₑ ^ 2 ≤ M) : ∀ z ≠ 0, f z = 0 := by
  set κ : ℝ≥0∞ := ENNReal.ofReal (1 / 4) * (ENNReal.ofReal (1 / 4) *
    ENNReal.ofReal (2 * Real.pi)) with hκ
  have hpi := Real.pi_pos
  have hκ0 : κ ≠ 0 := by
    simp only [hκ, ne_eq, mul_eq_zero, ENNReal.ofReal_eq_zero, not_or, not_le]
    exact ⟨by norm_num, by norm_num, by linarith⟩
  have hκt : κ ≠ ⊤ := by
    simp only [hκ]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  -- the mean value property on the disc of radius `|c| / 2`
  have hmean : ∀ c : ℂ, c ≠ 0 →
      κ * ‖c * f c‖ₑ ^ 2 ≤ ∫⁻ z in ball c (‖c‖ / 2), ‖f z‖ₑ ^ 2 := by
    intro c hc
    have hc' := norm_pos_iff.2 hc
    have h1 := enorm_sq_le_lintegral (h := f) (c := c) (r := ‖c‖ / 2) (by positivity)
      fun w hw => (hf w fun h0 => by
        rw [h0, mem_ball, dist_zero_left] at hw; linarith).differentiableWithinAt
    refine le_trans (le_of_eq ?_) h1
    rw [show ‖c‖ / 2 / 2 = ‖c‖ * (1 / 4) by ring, ENNReal.ofReal_mul (norm_nonneg _),
      ofReal_norm, enorm_mul, hκ]
    ring
  have hsub : ∀ c : ℂ, c ≠ 0 → ball c (‖c‖ / 2) ⊆ {0}ᶜ := fun c hc w hw h0 => by
    have hc' := norm_pos_iff.2 hc
    rw [mem_singleton_iff.1 h0, mem_ball, dist_zero_left] at hw; linarith
  -- so `z f(z)` is bounded, hence constant
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ z : ℂ, z ≠ 0 → ‖z * f z‖ ≤ B := by
    refine ⟨1 + (M / κ).toReal, fun z hz => ?_⟩
    have h1 : ‖z * f z‖ₑ ^ 2 ≤ M / κ := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl hκ0) (Or.inl hκt), mul_comm]
      exact (hmean z hz).trans ((lintegral_mono_set (hsub z hz)).trans h)
    have h2 := ENNReal.toReal_mono (ENNReal.div_ne_top hM hκ0) h1
    rw [ENNReal.toReal_pow, toReal_enorm] at h2
    nlinarith [norm_nonneg (z * f z), sq_nonneg (‖z * f z‖ - 1)]
  obtain ⟨a, ha⟩ : ∃ a : ℂ, ∀ z ≠ 0, z * f z = a := by
    set g : ℂ → ℂ := fun z => z * f z with hg
    have hgd : DifferentiableOn ℂ g ({0}ᶜ) := fun z hz =>
      (differentiableAt_id.mul (hf z hz)).differentiableWithinAt
    set g' : ℂ → ℂ := update g 0 (limUnder (𝓝[≠] 0) g) with hg'
    have hd : Differentiable ℂ g' := by
      have h1 : DifferentiableOn ℂ g' univ := by
        refine Complex.differentiableOn_update_limUnder_of_bddAbove univ_mem
          (hgd.mono fun z hz => hz.2) ⟨B, ?_⟩
        rintro - ⟨z, hz, rfl⟩
        exact hB z hz.2
      exact fun z => (h1 z trivial).differentiableAt univ_mem
    have hbd : Bornology.IsBounded (range g') := by
      refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨max B ‖g' 0‖, ?_⟩
      rintro - ⟨z, rfl⟩
      rw [mem_closedBall_zero_iff]
      rcases eq_or_ne z 0 with rfl | hz
      · exact le_max_right _ _
      · rw [hg', update_of_ne hz]; exact (hB z hz).trans (le_max_left _ _)
    refine ⟨g' 1, fun z hz => ?_⟩
    rw [← hd.apply_eq_apply_of_bounded hbd z 1, hg', update_of_ne hz]
  -- the constant is zero, since the integral over the disjoint discs around `4^n` is finite
  by_contra hcon
  push Not at hcon
  obtain ⟨z₀, hz₀, hfz⟩ := hcon
  have ha0 : a ≠ 0 := ha z₀ hz₀ ▸ mul_ne_zero hz₀ hfz
  set c : ℕ → ℂ := fun n => ((4 : ℝ) ^ n : ℝ) with hc
  have hcn : ∀ n, ‖c n‖ = 4 ^ n := fun n => by
    simp only [hc]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hc0 : ∀ n, c n ≠ 0 := fun n => norm_pos_iff.1 (by rw [hcn]; positivity)
  have hlt : ∀ n k : ℕ, n < k → Disjoint (ball (c n) (‖c n‖ / 2)) (ball (c k) (‖c k‖ / 2)) := by
    intro n k hnk
    rw [Set.disjoint_left]
    intro w h1 h2
    have h3 := norm_le_norm_add_norm_sub' w (c n)
    have h4 := norm_le_norm_add_norm_sub' (c k) w
    rw [mem_ball_iff_norm] at h1
    rw [mem_ball_iff_norm'] at h2
    have h5 : (4 : ℝ) ^ (n + 1) ≤ 4 ^ k := pow_le_pow_right₀ (by norm_num) hnk
    rw [pow_succ] at h5
    rw [hcn] at h1 h2 h3 h4
    have h6 : (0 : ℝ) < 4 ^ n := by positivity
    linarith
  have hdis : Pairwise (Disjoint on fun n => ball (c n) (‖c n‖ / 2)) := fun n k hnk => by
    rcases lt_or_gt_of_ne hnk with h | h
    exacts [hlt n k h, (hlt k n h).symm]
  have h1 : ∑' _ : ℕ, κ * ‖a‖ₑ ^ 2 ≤ M := by
    calc _ ≤ ∑' n, ∫⁻ z in ball (c n) (‖c n‖ / 2), ‖f z‖ₑ ^ 2 :=
          ENNReal.tsum_le_tsum fun n => by rw [← ha (c n) (hc0 n)]; exact hmean _ (hc0 n)
      _ = ∫⁻ z in ⋃ n, ball (c n) (‖c n‖ / 2), ‖f z‖ₑ ^ 2 :=
          (lintegral_iUnion (fun _ => measurableSet_ball) hdis _).symm
      _ ≤ _ := (lintegral_mono_set (iUnion_subset fun n => hsub _ (hc0 n))).trans h
  rw [ENNReal.tsum_const_eq_top_of_ne_zero (mul_ne_zero hκ0 (pow_ne_zero 2 (by simpa using ha0)))]
    at h1
  exact hM (top_le_iff.1 h1)

/-- A holomorphic function which is constant on the image of an injective map of a disc is constant
near the image of the centre. -/
lemma locConst_of_comp {f : X.S → ℂ} {h : ℂ → X.S} {z₀ : ℂ} (hf : P1uaHolAt X f (h z₀)) {r : ℝ}
    (hr : 0 < r) (hc : ∀ z ∈ ball z₀ r, ContinuousAt h z) (hi : InjOn h (ball z₀ r))
    (he : ∀ z ∈ ball z₀ r, f (h z) = f (h z₀)) : LocConst f (h z₀) := by
  rcases hol_const_or_locInj hf with h1 | h1
  · exact h1
  exfalso
  have hz₀ := mem_ball_self (x := z₀) hr
  have h2 : ∀ᶠ z in 𝓝[≠] z₀, z ∈ ball z₀ r ∧ (h z ≠ h z₀ → LocInj f (h z)) ∧ z ≠ z₀ := by
    refine (Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (isOpen_ball.eventually_mem hz₀)).and (Filter.Eventually.and ?_ self_mem_nhdsWithin)
    exact Filter.Eventually.filter_mono nhdsWithin_le_nhds
      ((hc z₀ hz₀).eventually (eventually_nhdsWithin_iff.1 h1))
  obtain ⟨z, hz, h3, hne⟩ := h2.exists
  obtain ⟨U, hU, hUi⟩ := h3 fun h => hne (hi hz hz₀ h)
  have h4 : ∀ᶠ w in 𝓝[≠] z, w ∈ ball z₀ r ∧ h w ∈ U ∧ w ≠ z :=
    (Filter.Eventually.filter_mono nhdsWithin_le_nhds (isOpen_ball.eventually_mem hz)).and
      ((Filter.Eventually.filter_mono nhdsWithin_le_nhds ((hc z hz).eventually hU)).and
        self_mem_nhdsWithin)
  obtain ⟨w, hw, hwU, hwz⟩ := h4.exists
  exact hwz (hi hw hz (hUi hwU (mem_of_mem_nhds hU) ((he w hw).trans (he z hz).symm)))

/-- **A component which contains an injective holomorphic image of `ℂ \ {0}` is a sphere.** -/
theorem simplyConnected_of_punctured_plane {h : ℂ → X.S} (hh : ∀ z ≠ 0, HolInto X h z)
    (hi : InjOn h {0}ᶜ) (hm : MapsTo h {0}ᶜ (connectedComponent p)) :
    SimplyConnectedSpace (connectedComponent p) := by
  rcases form_or_sphere X p with ⟨P, hP, hne⟩ | ⟨g, hg⟩
  · exfalso
    obtain ⟨M, hM, hb⟩ := exists_map_area_bound hP
    have h0 := eq_zero_of_punctured (f := mapCoeff P h)
      (fun z hz => differentiableAt_mapCoeff hP (hh z hz) (hm hz)) hM
      (hb h _ isOpen_compl_singleton (fun z hz => hh z hz) hi hm)
    -- so `P_q ∘ h` is constant near `1`, `q = h 1`
    have h1 : (1 : ℂ) ≠ 0 := one_ne_zero
    have hC := hm (show (1 : ℂ) ∈ ({0}ᶜ : Set ℂ) from h1)
    have h2 : ∀ᶠ w in 𝓝 (1 : ℂ), w ≠ 0 ∧ AnalyticAt ℂ (fun v => P (h 1) (h v)) w ∧
        deriv (fun v => P (h 1) (h v)) w = 0 := by
      have hself : IsPrimAt P (h 1) (h 1) := ⟨0, Eventually.of_forall fun _ => (add_zero _).symm⟩
      filter_upwards [isOpen_ne.mem_nhds h1, (hh 1 h1).1.eventually (hP.co _ hC),
        ((hh 1 h1).comp_hol (hself.hol hP hC)).eventually_analyticAt] with w a1 a2 a3
      exact ⟨a1, a3, by rw [← mapCoeff_eq (hh w a1) a2]; exact h0 w a1⟩
    obtain ⟨r, hr, hrs⟩ := Metric.eventually_nhds_iff_ball.1 h2
    have h3 : ∀ w ∈ ball (1 : ℂ) r, P (h 1) (h w) = P (h 1) (h 1) := fun w hw =>
      isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
        (fun v hv => (hrs v hv).2.1.differentiableAt.differentiableWithinAt)
        (fun v hv => (hrs v hv).2.2) hw (mem_ball_self hr)
    have hr' : ball (1 : ℂ) (min r 1) ⊆ {0}ᶜ := fun w hw h0 => by
      rw [mem_singleton_iff.1 h0, mem_ball, dist_comm, dist_zero_right] at hw
      simp at hw
    exact hne _ hC (locConst_of_comp (hP.hol _ hC) (lt_min hr one_pos)
      (fun w hw => (hh w (hr' hw)).1) (hi.mono hr')
      fun w hw => h3 w (ball_subset_ball (min_le_left _ _) hw))
  · exact simplyConnected_of_par hg

/-- Injective holomorphic maps are open. -/
lemma nhds_le_map_of_injOn {h : ℂ → X.S} {z₀ : ℂ} (hh : HolInto X h z₀) {r : ℝ} (hr : 0 < r)
    (hi : InjOn h (ball z₀ r)) : 𝓝 (h z₀) ≤ map h (𝓝 z₀) := by
  obtain ⟨hc, ψ, hψ, hz, ha⟩ := hh
  have h1 : 𝓝 (ψ (h z₀)) ≤ map (fun w => ψ (h w)) (𝓝 z₀) := by
    refine ha.eventually_constant_or_nhds_le_map_nhds.resolve_left fun h2 => ?_
    have h3 : ∀ᶠ w in 𝓝[≠] z₀, w ∈ ball z₀ r ∧ h w ∈ ψ.source ∧ ψ (h w) = ψ (h z₀) :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        ((isOpen_ball.eventually_mem (mem_ball_self hr)).and
          ((hc.eventually (ψ.open_source.mem_nhds hz)).and h2))
    obtain ⟨w, ⟨h4, h5, h6⟩, hne⟩ := (h3.and self_mem_nhdsWithin).exists
    exact hne (hi h4 (mem_ball_self hr) (ψ.injOn h5 hz h6))
  intro A hA
  have h2 : (fun w => ψ (h w)) '' (h ⁻¹' A ∩ h ⁻¹' ψ.source) ∈ 𝓝 (ψ (h z₀)) :=
    h1 (image_mem_map (inter_mem hA (hc (ψ.open_source.mem_nhds hz))))
  filter_upwards [ψ.open_source.mem_nhds hz, ψ.continuousAt hz h2] with q hq hq'
  obtain ⟨w, ⟨hwA, hws⟩, hwq⟩ := hq'
  rwa [← ψ.injOn hws hq hwq]

/-- **The image of an injective holomorphic map `ℂ \ {0} → C` is the component without at most two
points**: the two singularities are removable. -/
theorem exists_two_points {h : ℂ → X.S} (hh : ∀ z ≠ 0, HolInto X h z) (hi : InjOn h {0}ᶜ)
    (hm : MapsTo h {0}ᶜ (connectedComponent p)) :
    ∃ a b, connectedComponent p ⊆ h '' {0}ᶜ ∪ {a, b} := by
  have h10 : (1 : ℂ) ∈ ({0}ᶜ : Set ℂ) := one_ne_zero
  have hpe : connectedComponent p = connectedComponent (h 1) := connectedComponent_eq (hm h10)
  rw [hpe] at hm ⊢
  have hsc := simplyConnected_of_punctured_plane hh hi hm
  -- a meromorphic function `f` with a simple pole at `h 1`, as a map `u` to `S²`
  obtain ⟨φ, hφ, hq, hq0⟩ := p1so_exists_holChart X (h 1)
  obtain ⟨u₁, h₁⟩ := p1ua_main m X (h 1) φ hφ hq hq0 1
  obtain ⟨u₂, h₂⟩ := p1ua_main m X (h 1) φ hφ hq hq0 Complex.I
  obtain ⟨f, c, G, hc, hf, hG, hfp⟩ := p1ut_mero hφ hq hq0 (p1so_genus_sc _) h₁ h₂
  set u := p1utMap X (h 1) f with hu
  have hol : P1soHol X u := p1ut_map_hol hφ hq hq0 hc hf hG hfp
  have hinj : InjOn u (connectedComponent (h 1)) := p1ut_map_inj hφ hq hq0 hc hf hG hfp
  obtain ⟨g, hg, hug⟩ := p1so_par_of_injOn hol (h 1) (p1ut_map_NC hφ hq hq0 hc hf hG hfp) hinj
  have hgu : ∀ x ∈ connectedComponent (h 1), g (u x) = x := fun x hx =>
    hinj (hg.mem _) hx (hug _)
  have hguc : ∀ z ≠ 0, z ≠ 1 → h z = g ((holChart 1 (by norm_num)).symm (f (h z))) :=
    fun z hz hz1 => by
      have h1 : u (h z) = (holChart 1 (by norm_num)).symm (f (h z)) := by
        rw [hu, p1utMap, if_pos ⟨hm hz, fun h' => hz1 (hi hz h10 h')⟩]
      rw [← h1, hgu _ (hm hz)]
  -- `f` is bounded away from the pole
  have hsub : ball (1 : ℂ) (1 / 2) ⊆ {0}ᶜ := fun w hw h0 => by
    rw [mem_singleton_iff.1 h0, mem_ball, dist_zero_left] at hw
    norm_num at hw
  have hOn : h '' ball 1 (1 / 2) ∈ 𝓝 (h 1) :=
    nhds_le_map_of_injOn (r := 1 / 2) (hh 1 one_ne_zero) (by norm_num) (hi.mono hsub)
      (image_mem_map (ball_mem_nhds _ (by norm_num)))
  obtain ⟨B, hB⟩ : ∃ B, ∀ x ∈ connectedComponent (h 1) \ interior (h '' ball 1 (1 / 2)),
      ‖f x‖ ≤ B := by
    refine IsCompact.exists_bound_of_continuousOn (((isClosed_connectedComponent
      (x := h 1)).inter isOpen_interior.isClosed_compl).isCompact) fun x hx => ?_
    refine (hf x hx.1 fun h' => hx.2 ?_).continuousAt.continuousWithinAt
    rw [h']; exact mem_interior_iff_mem_nhds.2 hOn
  have hBz : ∀ z ≠ 0, z ∉ ball (1 : ℂ) (1 / 2) → ‖f (h z)‖ ≤ B := fun z hz hz' =>
    hB _ ⟨hm hz, fun h' => by
      obtain ⟨w, hw, hwz⟩ := interior_subset h'
      exact hz' (hi (hsub hw) hz hwz ▸ hw)⟩
  have han : ∀ z ≠ 0, z ≠ 1 → AnalyticAt ℂ (fun w => f (h w)) z := fun z hz hz1 =>
    (hh z hz).comp_hol (hf _ (hm hz) fun h' => hz1 (hi hz h10 h'))
  have hgcont : Continuous fun w : ℂ => g ((holChart 1 (by norm_num)).symm w) :=
    hg.smooth.continuous.comp (contMDiff_holChart_symm 1 (by norm_num)).continuous
  have h11 : (1 : ℂ) ∈ ball (1 : ℂ) (1 / 2) := mem_ball_self (by norm_num)
  have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0 ∧ z ∈ ball (0 : ℂ) (1 / 2) :=
    Filter.Eventually.and self_mem_nhdsWithin (Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (isOpen_ball.eventually_mem (mem_ball_self (by norm_num))))
  -- the two limits
  obtain ⟨a, ha⟩ : ∃ a, Tendsto h (𝓝[≠] 0) (𝓝 a) := by
    have h2 : ∀ z ∈ ball (0 : ℂ) (1 / 2), z ∉ ball (1 : ℂ) (1 / 2) := fun z hz hz' => by
      rw [mem_ball_iff_norm, sub_zero] at hz
      rw [mem_ball_iff_norm'] at hz'
      have := norm_le_norm_add_norm_sub' (1 : ℂ) z
      rw [norm_one] at this; linarith
    have h3 := Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under
      (f := fun z => f (h z)) (c := 0)
      (h1.mono fun z hz => (han z hz.1 fun h' => h2 z hz.2 (h' ▸ h11)).differentiableAt)
      ⟨B + ‖f (h 0)‖, eventually_map.2 (h1.mono fun z hz =>
        (norm_sub_le _ _).trans (add_le_add_left (hBz z hz.1 (h2 z hz.2)) _))⟩
    refine ⟨_, ((hgcont.tendsto _).comp h3).congr' (h1.mono fun z hz => ?_)⟩
    exact (hguc z hz.1 fun h' => h2 z hz.2 (h' ▸ h11)).symm
  obtain ⟨b, hb⟩ : ∃ b, Tendsto (fun z => h z⁻¹) (𝓝[≠] 0) (𝓝 b) := by
    have h2 : ∀ z ≠ 0, z ∈ ball (0 : ℂ) (1 / 2) → z⁻¹ ∉ ball (1 : ℂ) (1 / 2) := fun z hz0 hz hz' => by
      rw [mem_ball_iff_norm, sub_zero] at hz
      rw [mem_ball_iff_norm] at hz'
      have h4 := norm_le_norm_add_norm_sub' z⁻¹ 1
      rw [norm_one, norm_inv] at h4
      have h5 : 2 < ‖z‖⁻¹ := by
        rw [lt_inv_comm₀ (by norm_num) (norm_pos_iff.2 hz0)]; linarith
      linarith
    have h2' : ∀ z ≠ 0, z ∈ ball (0 : ℂ) (1 / 2) → z⁻¹ ≠ 1 := fun z hz0 hz h' =>
      h2 z hz0 hz (h' ▸ h11)
    have h3 := Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under
      (f := fun z => f (h z⁻¹)) (c := 0)
      (h1.mono fun z hz => (AnalyticAt.comp (g := fun w => f (h w)) (f := fun z => z⁻¹)
        (han _ (inv_ne_zero hz.1) (h2' z hz.1 hz.2)) (analyticAt_inv hz.1)).differentiableAt)
      ⟨B + ‖f (h 0⁻¹)‖, eventually_map.2 (h1.mono fun z hz =>
        (norm_sub_le _ _).trans (add_le_add_left (hBz _ (inv_ne_zero hz.1) (h2 z hz.1 hz.2)) _))⟩
    refine ⟨_, ((hgcont.tendsto _).comp h3).congr' (h1.mono fun z hz => ?_)⟩
    exact (hguc _ (inv_ne_zero hz.1) (h2' z hz.1 hz.2)).symm
  -- the image is open, and closed in the component without `a`, `b`
  refine ⟨a, b, ?_⟩
  have hIo : IsOpen (h '' {0}ᶜ) := by
    rw [isOpen_iff_mem_nhds]
    rintro - ⟨z, hz, rfl⟩
    have hz' := norm_pos_iff.2 hz
    have hs' : ball z ‖z‖ ⊆ {0}ᶜ := fun w hw h0 => by
      rw [mem_singleton_iff.1 h0, mem_ball, dist_zero_left] at hw
      exact lt_irrefl _ hw
    exact nhds_le_map_of_injOn (hh z hz) hz' (hi.mono hs')
      (image_mem_map (isOpen_compl_singleton.mem_nhds hz))
  have hcl : closure (h '' {0}ᶜ) ∩ (connectedComponent (h 1) \ {a, b}) ⊆ h '' {0}ᶜ := by
    rintro y ⟨hy, -, hyab⟩
    rw [mem_insert_iff, mem_singleton_iff, not_or] at hyab
    have hne : (comap h (𝓝 y) ⊓ 𝓟 {0}ᶜ).NeBot := by
      rw [← map_neBot_iff h, Filter.push_pull', map_principal]
      exact mem_closure_iff_clusterPt.1 hy
    have hU := Ultrafilter.of_le (comap h (𝓝 y) ⊓ 𝓟 ({0}ᶜ : Set ℂ))
    set U := Ultrafilter.of (comap h (𝓝 y) ⊓ 𝓟 ({0}ᶜ : Set ℂ))
    have hUh : Tendsto h U (𝓝 y) := tendsto_iff_comap.2 (hU.trans inf_le_left)
    have hU0 : ∀ᶠ z in (U : Filter ℂ), z ≠ 0 := hU (mem_inf_of_right (mem_principal_self _))
    by_cases hR : ∃ R : ℝ, ∀ᶠ z in (U : Filter ℂ), z ∈ closedBall (0 : ℂ) R
    · obtain ⟨R, hR⟩ := hR
      obtain ⟨z, -, hz⟩ := (isCompact_closedBall (0 : ℂ) R).ultrafilter_le_nhds' U hR
      rcases eq_or_ne z 0 with rfl | hz0
      · exact absurd (tendsto_nhds_unique hUh
          (ha.mono_left (tendsto_nhdsWithin_iff.2 ⟨hz, hU0⟩ : Tendsto id _ _))) hyab.1
      · exact ⟨z, hz0, tendsto_nhds_unique ((hh z hz0).1.tendsto.mono_left hz) hUh⟩
    · push Not at hR
      have h1 : Tendsto (fun z : ℂ => z⁻¹) U (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨tendsto_inv₀_cobounded.comp ?_,
          hU0.mono fun z hz => inv_ne_zero hz⟩
        rw [← tendsto_norm_atTop_iff_cobounded, Filter.tendsto_atTop]
        intro R
        filter_upwards [hR R] with z hz
        rw [mem_closedBall_zero_iff, not_le] at hz; exact hz.le
      have h2 : Tendsto h U (𝓝 b) := by
        have := hb.comp h1
        simpa [comp_def] using this
      exact absurd (tendsto_nhds_unique hUh h2) hyab.2
  have hD := isPreconnected_component_sdiff (h 1) (F := {a, b}) (toFinite _)
  have hne : ((connectedComponent (h 1) \ {a, b}) ∩ h '' {0}ᶜ).Nonempty := by
    by_contra hcon
    rw [not_nonempty_iff_eq_empty] at hcon
    have h1 : ∀ z ≠ 0, h z = a ∨ h z = b := fun z hz => by
      by_contra h2
      have : h z ∈ (connectedComponent (h 1) \ {a, b}) ∩ h '' {0}ᶜ :=
        ⟨⟨hm hz, by simpa using h2⟩, z, hz, rfl⟩
      rw [hcon] at this; exact this
    have e12 : h 1 ≠ h 2 := fun h' => by
      have := hi h10 (show (2 : ℂ) ∈ ({0}ᶜ : Set ℂ) from two_ne_zero) h'; norm_num at this
    have e13 : h 1 ≠ h 3 := fun h' => by
      have := hi h10 (show (3 : ℂ) ∈ ({0}ᶜ : Set ℂ) from three_ne_zero) h'; norm_num at this
    have e23 : h 2 ≠ h 3 := fun h' => by
      have := hi (show (2 : ℂ) ∈ ({0}ᶜ : Set ℂ) from two_ne_zero)
        (show (3 : ℂ) ∈ ({0}ᶜ : Set ℂ) from three_ne_zero) h'
      norm_num at this
    rcases h1 1 one_ne_zero with h3 | h3 <;> rcases h1 2 two_ne_zero with h4 | h4 <;>
      rcases h1 3 three_ne_zero with h5 | h5 <;> simp_all
  intro y hy
  by_cases hyab : y ∈ ({a, b} : Set X.S)
  · exact Or.inr hyab
  · exact Or.inl (hD.subset_of_closure_inter_subset hIo hne hcl ⟨hy, hyab⟩)

/-- **The component is not stable** if `h` omits the special points of the noded surface; and a
continuous map which is constant on the image of `h` is constant on the component. -/
theorem isUnstable_of_punctured_plane {h : ℂ → X.S} (hh : ∀ z ≠ 0, HolInto X h z)
    (hi : InjOn h {0}ᶜ) (hm : MapsTo h {0}ᶜ (connectedComponent p))
    (hs : ∀ z ≠ 0, h z ∉ X.special) :
    X.IsUnstableComponent p ∧ ∀ {Y : Type*} [TopologicalSpace Y] [T2Space Y] (u : X.S → Y),
      Continuous u → (∀ z ≠ 0, u (h z) = u (h 1)) → ∀ y ∈ connectedComponent p, u y = u p := by
  obtain ⟨a, b, hab⟩ := exists_two_points hh hi hm
  refine ⟨Or.inl ⟨simplyConnected_of_punctured_plane hh hi hm, ?_⟩, ?_⟩
  · refine (ncard_le_ncard (t := {a, b}) (fun y hy => ?_) (toFinite _)).trans
      ((ncard_insert_le a {b}).trans (by rw [ncard_singleton]))
    rcases hab hy.2 with ⟨z, hz, rfl⟩ | h1
    · exact absurd hy.1 (hs z hz)
    · exact h1
  · intro Y _ _ u hu hc
    have key : ∀ y ∈ connectedComponent p, u y = u (h 1) := by
      intro y hy
      by_contra hne
      have h1 : ∀ᶠ x in 𝓝[≠] y, x ∈ connectedComponent p ∧ u x ≠ u (h 1) ∧ x ∉ ({a, b} : Set X.S) := by
        refine (Filter.Eventually.filter_mono nhdsWithin_le_nhds
          ((p1ut_isOpen_comp X p).eventually_mem hy)).and ((Filter.Eventually.filter_mono
            nhdsWithin_le_nhds (hu.continuousAt.eventually_ne hne)).and ?_)
        have h2 : (({a, b} : Set X.S) \ {y})ᶜ ∈ 𝓝 y :=
          ((toFinite _).isClosed.isOpen_compl).mem_nhds fun h => h.2 rfl
        filter_upwards [mem_nhdsWithin_of_mem_nhds h2, self_mem_nhdsWithin] with x hx hxy h3
        exact hx ⟨h3, hxy⟩
      obtain ⟨x, hx, hxu, hxab⟩ := h1.exists
      rcases hab hx with ⟨z, hz, rfl⟩ | h3
      · exact hxu (hc z hz)
      · exact hxab h3
    intro y hy
    rw [key y hy, key p mem_connectedComponent]

end GWMemoir.General
