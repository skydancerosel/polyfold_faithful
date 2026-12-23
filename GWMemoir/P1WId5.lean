import GWMemoir.P1WId4
import GWMemoir.NTDom
import GWMemoir.Torus4ZW2

/-!
# The class `H²_loc` of forms on surfaces whose components are spheres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.1, 1.4 and §1.2
(pp. 3–8).

* `p1wi_of_memH`: one cut-off of class `H^k` and continuity near the point give the class
  `SobInvAt`;
* `P1WiCmp c`: `c : S² → S` is the inclusion of a component whose charts are those of `S²`;
* **`p1wi_reg_iff`**: for a map `u` of class `3` the form `ξ` is of class `2` near `z`, read in
  `ℝ³` (`P1WiF`), if and only if it is continuous near `z` and of class `H²_loc` near `z` in the
  sense of `NodalSurface.IsFormHlocNear`;
* `p1wi_U_of_isHlocNear`: the class of the map of a stable map;
* `P1WiF.pull`, `p1wi_L_aut`: the pull-back by diffeomorphisms of `S²` and the automorphisms of the
  target.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The class from one cut-off -/

/-- **A function of class `MemH k 0`, continuous on an open part `O` of the disc**, agrees there
with a function which represents an element of `H^{k,0}(ℝ × S¹)`. -/
lemma p1wi_good_of_memH {k : ℕ} {F : ℝ × ℝ → ℝ} (h : MemH k 0 F) {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hOD : O ⊆ areaHDisc) (hc : ContinuousOn F O) : ∃ G, SobInvGood k G ∧ EqOn G F O := by
  obtain ⟨g, hg, hgL⟩ := h 0 0 (Nat.zero_le _)
  have hL : MemLp g 2 cyl := memLp_of_weighted le_rfl hgL
  have hFg : ∀ φ, IsTest φ → ∫ x, F x * φ x ∂cyl = ∫ x, g x * φ x ∂cyl := fun φ hφ => by
    have := hg φ hφ
    simpa [pD] using this
  have hgood : SobInvGood k g := sobInvGood_of hL fun a b hab => by
    obtain ⟨gab, h1, h2⟩ := h a b hab
    exact ⟨gab, fun φ hφ => by rw [← hFg _ (hφ.pD a b)]; exact h1 φ hφ, h2⟩
  have hDm : MeasurableSet O := hO.measurableSet
  have hOs : O ⊆ (univ : Set ℝ) ×ˢ Ioc (0 : ℝ) 1 := hOD.trans p1so_disc_sub
  have hint : ∀ {f φ : ℝ × ℝ → ℝ}, LocallyIntegrableOn f O → Continuous φ → HasCompactSupport φ →
      tsupport φ ⊆ O → IntegrableOn (fun x => φ x • f x) O := by
    intro f φ hf hφ hφc hφs
    have h1 := (hf.integrableOn_compact_subset hφs hφc).continuousOn_mul hφ.continuousOn hφc
    refine IntegrableOn.of_forall_sdiff_eq_zero h1 hDm fun x hx => ?_
    rw [image_eq_zero_of_notMem_tsupport hx.2, zero_smul]
  have hae : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), x ∈ O → F x - g x = 0 := by
    have hgl : LocallyIntegrableOn g O volume := by
      have h1 : LocallyIntegrable g cyl := hL.locallyIntegrable (by norm_num)
      intro x hx
      obtain ⟨U, hU, hgU⟩ := h1 x
      refine ⟨U ∩ O, inter_mem (mem_nhdsWithin_of_mem_nhds hU) self_mem_nhdsWithin, ?_⟩
      rw [cyl_eq_restrict] at hgU
      have h2 : IntegrableOn g (U ∩ O) (volume.restrict (univ ×ˢ Ioc (0 : ℝ) 1)) :=
        hgU.mono_set inter_subset_left
      rw [IntegrableOn, Measure.restrict_restrict_of_subset (inter_subset_right.trans hOs)] at h2
      exact h2
    refine hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hc.locallyIntegrableOn hDm).sub hgl) fun φ hφ hφc hφs => ?_
    have hχ : ∀ x, sobInv_χ x * φ x = φ x := fun x => by
      by_cases hx : x ∈ O
      · have hx' : x.1 ^ 2 + (x.2 - 1 / 2) ^ 2 < 1 / 16 := hOD hx
        rw [sobInv_χ_eq_one (le_of_lt hx'), one_mul]
      · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hφs h), mul_zero]
    have hper : nodeSec_per φ =ᵐ[cyl] φ :=
      (nodeSec_per_ae_eq φ).trans (Eventually.of_forall fun x => hχ x)
    have key := hFg _ (nodeSec_isTest_per hφ)
    have e1 : ∀ f : ℝ × ℝ → ℝ, ∫ x, f x * nodeSec_per φ x ∂cyl = ∫ x in O, φ x • f x := by
      intro f
      have h1 : ∫ x, f x * nodeSec_per φ x ∂cyl = ∫ x, φ x • f x ∂cyl :=
        integral_congr_ae (hper.mono fun x hx => by dsimp only; rw [hx, mul_comm, smul_eq_mul])
      rw [h1, cyl_eq_restrict]
      exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (MeasurableSet.univ.prod
        measurableSet_Ioc) hOs fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport fun h => hx.2 (hφs h), zero_smul]
    rw [e1, e1] at key
    have h0 : ∫ x, φ x • (F x - g x) = ∫ x in O, φ x • (F x - g x) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hx (hφs h), zero_smul]).symm
    have hi1 := hint (hc.locallyIntegrableOn hDm) hφ.continuous hφc hφs
    have hi2 := hint hgl hφ.continuous hφc hφs
    simp only [smul_sub] at h0 ⊢
    rw [h0, integral_sub hi1 hi2, key, sub_self]
  classical
  refine ⟨O.piecewise F g, hgood.congr_ae ?_, fun x hx => piecewise_eq_of_mem _ _ _ hx⟩
  rw [cyl_eq_restrict]
  refine ae_restrict_of_ae ?_
  filter_upwards [hae] with x hx
  by_cases hxD : x ∈ O
  · rw [piecewise_eq_of_mem _ _ _ hxD]; linarith [hx hxD]
  · rw [piecewise_eq_of_notMem _ _ _ hxD]

/-- **The class from one cut-off** and continuity near the point. -/
theorem p1wi_of_memH' {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {L : (ℝ × ℝ) ≃L[ℝ] V} {k : ℕ} {w : V} {g : V → E}
    (hc : ∀ᶠ v in 𝓝 w, ContinuousAt g v) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ ℓ : E →L[ℝ] ℝ, MemH k 0 (sobInv_cut L g ℓ w ε)) : SobInvAt L k g w := by
  have hcen : sobInv_pl L w ε (0, 1 / 2) = w := by simp [sobInv_pl]
  have hplc : Continuous (sobInv_pl L w ε) := (sobInv_contDiff_pl L w ε).continuous
  obtain ⟨U, hU, hUo, hUw⟩ := _root_.eventually_nhds_iff.1 hc
  set O : Set (ℝ × ℝ) := areaHDisc ∩ sobInv_pl L w ε ⁻¹' U with hOdef
  have hO : IsOpen O := isOpen_areaHDisc.inter (hUo.preimage hplc)
  have hO0 : ((0 : ℝ), (1 / 2 : ℝ)) ∈ O :=
    ⟨areaHDisc_center, by rw [mem_preimage, hcen]; exact hUw⟩
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO _ hO0
  set ρ : ℝ := min (r / 2) (1 / 16) with hρdef
  have hρ : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρ1 : ρ ≤ r / 2 := min_le_left _ _
  have hρ2 : ρ ≤ 1 / 16 := min_le_right _ _
  have hΘO : ∀ p ∈ sobInv_K, saGTheta (0, 1 / 2) ρ p ∈ O := fun p hp => by
    refine hrO ?_
    obtain ⟨h1, h2⟩ := sobInv_K_bdd hp
    rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    refine max_lt ?_ ?_
    · simp only [saGTheta, zero_add, sub_zero, abs_mul, abs_of_pos hρ]
      nlinarith [abs_nonneg p.1]
    · simp only [saGTheta, add_sub_cancel_left, abs_mul, abs_of_pos hρ]
      nlinarith [abs_nonneg (p.2 - 1 / 2)]
  have hin : ∀ p ∈ sobInv_K, (saGTheta (0, 1 / 2) ρ p).1 ^ 2 +
      ((saGTheta (0, 1 / 2) ρ p).2 - 1 / 2) ^ 2 < 1 / 16 := fun p hp => (hΘO p hp).1
  refine saG_sobInvAt_of_cut hc.self_of_nhds (ε := ε * ρ) (by positivity) fun ℓ => ?_
  obtain ⟨G, hG, hGe⟩ := p1wi_good_of_memH (h ℓ) hO inter_subset_left
    (sobInv_contDiff_χ.continuous.continuousOn.mul fun p hp =>
      (ℓ.continuous.continuousAt.comp (ContinuousAt.comp (g := g) (f := sobInv_pl L w ε)
        (hU _ hp.2) hplc.continuousAt)).continuousWithinAt)
  refine saG_good_recut (k := k) hG (p₁ := (0, 1 / 2)) (ρ := ρ) hρ.ne'
    (b := sobInv_χ) sobInv_contDiff_χ (fun p hp => ?_)
    (fun p hp => ?_) (fun p hp => ?_)
  · rw [hGe (hΘO p hp)]
    simp only [sobInv_cut, saG_pl_theta, hcen]
  · rw [sobInv_χ_eq_one (hin p hp).le]; exact one_ne_zero
  · exact sobInv_K_sub (show _ ≤ (1 / 8 : ℝ) by linarith [hin p hp])

/-! ## 2. Continuity of forms on `S²` -/

section Cont

variable {u : S2 → S2} {ξ : S2 → E2 →L[ℝ] E2} {y : S2}

/-- The change from the reading in `ℝ³` to the reading in charts, at a point near `z`. -/
lemma p1wi_formAt_hat {z x : S2} (hx : x ∈ (extChartAt 𝓘(ℝ, E2) z).source)
    (hux : u x ∈ (extChartAt 𝓘(ℝ, E2) (u z)).source) :
    formAt (X := sphere3) u z ξ x = (p1wiT1 (u z) (u x)).comp
      ((p1wiHat x (u x) (ξ x)).comp (p1wiT2 z (extChartAt 𝓘(ℝ, E2) z x))) := by
  refine ContinuousLinearMap.ext fun w => ?_
  rw [p1wiT2_chart hx]
  change _ = p1wiT1 (u z) (u x) (incD (u x) (ξ x (retrD x (incD x
    (tangentCoordChange 𝓘(ℝ, E2) z x x w)))))
  rw [p1wiT1_incD hux, retrD_incD]
  rfl

lemma p1wi_hat_formAt {z x : S2} (hx : x ∈ (extChartAt 𝓘(ℝ, E2) z).source)
    (hux : u x ∈ (extChartAt 𝓘(ℝ, E2) (u z)).source) :
    p1wiHat x (u x) (ξ x) = (p1wiT2 (u z) (extChartAt 𝓘(ℝ, E2) (u z) (u x))).comp
      ((formAt (X := sphere3) u z ξ x).comp (p1wiT1 z x)) := by
  refine ContinuousLinearMap.ext fun w => ?_
  rw [p1wiT2_chart hux, p1wiT1_eq hx]
  change _ = incD (u x) (tangentCoordChange 𝓘(ℝ, E2) (u z) (u x) (u x)
    (tangentCoordChange 𝓘(ℝ, E2) (u x) (u z) (u x) (ξ x (tangentCoordChange 𝓘(ℝ, E2) z x x
      (tangentCoordChange 𝓘(ℝ, E2) x z x (retrD x w))))))
  rw [s2_tcc_inv _ _ hux, s2_tcc_inv _ _ hx]
  rfl

/-- **Continuity of a form at a point**, in `ℝ³` and in charts. -/
theorem p1wi_cont_iff (hu : ContinuousAt u y) :
    ContinuousAt (fun x => p1wiHat x (u x) (ξ x)) y ↔
      ContinuousAt (formAt (X := sphere3) u y ξ) y := by
  have h1 : ∀ᶠ x in 𝓝 y, x ∈ (extChartAt 𝓘(ℝ, E2) y).source := extChartAt_source_mem_nhds y
  have h2 : ∀ᶠ x in 𝓝 y, u x ∈ (extChartAt 𝓘(ℝ, E2) (u y)).source :=
    hu.preimage_mem_nhds (extChartAt_source_mem_nhds (u y))
  have hv : ∀ x : S2, ContinuousAt (Subtype.val : S2 → E3) x := fun x =>
    continuous_subtype_val.continuousAt
  have ht1 : ∀ x : S2, ContinuousAt (p1wiT1 x) (x : E3) := fun x =>
    (p1wiT1_smooth (mem_extChartAt_source x)).self_of_nhds.continuousAt
  have huv : ContinuousAt (fun x => (u x : E3)) y := (hv (u y)).comp hu
  constructor
  · intro h
    refine ContinuousAt.congr ?_ (h1.mp (h2.mono fun x hx hx' => (p1wi_formAt_hat hx' hx).symm))
    refine ContinuousAt.clm_comp ?_ (h.clm_comp ?_)
    · exact ContinuousAt.comp (g := p1wiT1 (u y)) (f := fun x => (u x : E3)) (ht1 (u y)) huv
    · exact (contDiff_p1wiT2 y).continuous.continuousAt.comp (continuousAt_extChartAt y)
  · intro h
    refine ContinuousAt.congr ?_ (h1.mp (h2.mono fun x hx hx' => (p1wi_hat_formAt hx' hx).symm))
    refine ContinuousAt.clm_comp ?_ (h.clm_comp ?_)
    · exact (contDiff_p1wiT2 (u y)).continuous.continuousAt.comp
        (ContinuousAt.comp (g := extChartAt 𝓘(ℝ, E2) (u y)) (continuousAt_extChartAt (u y)) hu)
    · exact ContinuousAt.comp (g := p1wiT1 y) (f := (Subtype.val : S2 → E3)) (ht1 y) (hv y)

/-- The reading in the charts at `z` and `u(z)`. -/
lemma p1wi_ch_formAt (z : S2) (x : E2) : p1wiCh u ξ z (u z) x =
    formAt (X := sphere3) u z ξ ((extChartAt 𝓘(ℝ, E2) z).symm x) := rfl

/-- **The class `2` read in `ℝ³` is continuity and the class `H²_loc`** of the library. -/
theorem p1wi_F_iff (hu : ∀ᶠ x in 𝓝 y, ContinuousAt u x) (hu3 : P1WiU u y) :
    (P1WiF u ξ y ∧ ∀ᶠ x in 𝓝 y, ContinuousAt (fun x => p1wiHat x (u x) (ξ x)) x) ↔
      (∀ᶠ x in 𝓝 y, ContinuousAt (formAt (X := sphere3) u x ξ) x) ∧
        sphere3.IsFormHlocNear 2 u ξ y := by
  set ψ := extChartAt 𝓘(ℝ, E2) y with hψ
  have hsy : ψ.symm (ψ y) = y := ψ.left_inv (mem_extChartAt_source y)
  have hcs : Tendsto ψ.symm (𝓝 (ψ y)) (𝓝 y) := by
    have := (contMDiff_s2_symm y).continuous.tendsto (ψ y)
    rwa [hsy] at this
  have hsrc : ∀ᶠ x in 𝓝 y, u x ∈ (extChartAt 𝓘(ℝ, E2) (u y)).source :=
    hu.self_of_nhds.preimage_mem_nhds (extChartAt_source_mem_nhds (u y))
  have hcont : (∀ᶠ x in 𝓝 y, ContinuousAt (formAt (X := sphere3) u x ξ) x) ↔
      ∀ᶠ x in 𝓝 y, ContinuousAt (fun x => p1wiHat x (u x) (ξ x)) x :=
    eventually_congr (hu.mono fun x hx => (p1wi_cont_iff hx).symm)
  rw [hcont, and_comm]
  refine and_congr_right fun hc => ?_
  rw [p1wi_form_chart hu3 (mem_extChartAt_source y) (mem_extChartAt_source (u y)) ξ]
  constructor
  · intro h
    have hpl : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p : ℝ × ℝ, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 8 →
        u (ψ.symm (sphere3.place y ε p)) ∈ (extChartAt 𝓘(ℝ, E2) (u y)).source := by
      obtain ⟨r, hr, hrs⟩ := Metric.eventually_nhds_iff.1 (hcs.eventually hsrc)
      have : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < r / 4 :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
      filter_upwards [this, self_mem_nhdsWithin] with ε hε hε0 p hp
      have hε0 : 0 < ε := hε0
      refine hrs ?_
      obtain ⟨h1, h2⟩ := sobInv_K_bdd (p := p) (show _ ≤ (1 / 8 : ℝ) from hp.le)
      rw [dist_eq_norm]
      change ‖ψ y + ε • (EuclideanSpace.single 0 p.1 + EuclideanSpace.single 1 (p.2 - 1/2)) -
        ψ y‖ < r
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
      have h3 : ‖(EuclideanSpace.single 0 p.1 + EuclideanSpace.single 1 (p.2 - 1/2) : E2)‖ ≤
          |p.1| + |p.2 - 1/2| := by
        refine (norm_add_le _ _).trans ?_
        simp
      nlinarith [norm_nonneg
        (EuclideanSpace.single 0 p.1 + EuclideanSpace.single 1 (p.2 - 1/2) : E2)]
    obtain ⟨ε, ⟨hg, hpl⟩, hε⟩ := ((h.2.and hpl).and self_mem_nhdsWithin).exists
    refine ⟨ε, hε, fun p hp => ⟨s2_mem_target y _, hpl p hp⟩, fun i ℓ => ?_⟩
    exact (hg (ℓ.comp (ContinuousLinearMap.apply ℝ E2 (EuclideanSpace.single i 1)))).memH
  · rintro ⟨ε, hε, -, hH⟩
    have hcc : ∀ᶠ x in 𝓝 (ψ y), ContinuousAt (p1wiCh u ξ y (u y)) x := by
      filter_upwards [hcs.eventually hc, hcs.eventually hu, hcs.eventually hsrc,
        hcs.eventually hsrc.eventually_nhds] with x h1 h2 h3 h3'
      have hxs := s2_symm_mem_source y x
      have hxx : ψ (ψ.symm x) = x := ψ.right_inv (s2_mem_target y x)
      have hsc : ContinuousAt ψ.symm x := (contMDiff_s2_symm y).continuous.continuousAt
      have h4 : ContinuousAt (fun q => formAt (X := sphere3) u y ξ q) (ψ.symm x) := by
        have h5 : ∀ᶠ q in 𝓝 (ψ.symm x), q ∈ (extChartAt 𝓘(ℝ, E2) y).source :=
          (isOpen_extChartAt_source y).mem_nhds hxs
        refine ContinuousAt.congr ?_
          (h5.mp (h3'.mono fun q hq hq' => (p1wi_formAt_hat hq' hq).symm))
        refine ContinuousAt.clm_comp ?_ (h1.clm_comp ?_)
        · refine ContinuousAt.comp (g := p1wiT1 (u y)) (f := fun x => (u x : E3)) ?_
            (continuous_subtype_val.continuousAt.comp h2)
          exact (p1wiT1_smooth h3).self_of_nhds.continuousAt
        · exact (contDiff_p1wiT2 y).continuous.continuousAt.comp (continuousAt_extChartAt' hxs)
      exact ContinuousAt.comp (g := formAt (X := sphere3) u y ξ) h4 hsc
    have h2 : ∀ i : Fin 2, SobInvAt sobInv_LE2 2
        (fun x => p1wiCh u ξ y (u y) x (EuclideanSpace.single i 1)) (ψ y) := fun i =>
      p1wi_of_memH' (hcc.mono fun x hx => hx.clm_apply continuousAt_const) hε fun ℓ => hH i ℓ
    have h3 := (gwIsoIR_sobInvAt_clm (h2 0)
      (ContinuousLinearMap.smulRightL ℝ E2 E2 (EuclideanSpace.proj 0))).add
      (gwIsoIR_sobInvAt_clm (h2 1) (ContinuousLinearMap.smulRightL ℝ E2 E2 (EuclideanSpace.proj 1)))
    refine h3.congr (Eventually.of_forall fun x => ContinuousLinearMap.ext fun v => ?_)
    conv_rhs => rw [← single_add_single_eq v, single_eq_smul 0 (v 0), single_eq_smul 1 (v 1),
      map_add, map_smul, map_smul]
    rfl

end Cont

/-! ## 3. Components -/

/-- **`c : S² → M` is the inclusion of a component** whose charts are the charts of `S²`. -/
structure P1WiCmp {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] (c : S2 → M) : Prop where
  oe : Topology.IsOpenEmbedding c
  symm : ∀ z, ⇑(extChartAt 𝓘(ℝ, E2) (c z)).symm = c ∘ (extChartAt 𝓘(ℝ, E2) z).symm
  val : ∀ z y, extChartAt 𝓘(ℝ, E2) (c z) (c y) = extChartAt 𝓘(ℝ, E2) z y
  tgt : ∀ z, (extChartAt 𝓘(ℝ, E2) (c z)).target = univ

theorem p1wiCmp_id : P1WiCmp (id : S2 → S2) := ⟨.id, fun _ => rfl, fun _ _ => rfl, S2_target⟩

section Sum

variable {M : Type} [TopologicalSpace M] [ChartedSpace E2 M]

theorem p1wiCmp_inl : P1WiCmp (Sum.inl : S2 → S2 ⊕ M) :=
  ⟨.inl, extChartAt_inl_symm, fun _ _ => extChartAt_inl_apply,
    fun z => (extChartAt_target_inl z).trans (S2_target z)⟩

theorem P1WiCmp.inr {c : S2 → M} (h : P1WiCmp c) : P1WiCmp (fun z => (Sum.inr (c z) : S2 ⊕ M)) :=
  ⟨Topology.IsOpenEmbedding.inr.comp h.oe, fun z => by
      rw [extChartAt_inr_symm, h.symm]; rfl,
    fun z y => extChartAt_inr_apply.trans (h.val z y),
    fun z => (extChartAt_target_inr (c z)).trans (h.tgt z)⟩

end Sum

theorem p1wiCmp_comp : ∀ k (v : Fin (k + 1)), P1WiCmp (NTSph.comp k v)
  | 0, _ => p1wiCmp_id
  | k + 1, v => by
    induction v using Fin.cases with
    | zero => exact p1wiCmp_inl (M := NTSph k)
    | succ v => exact (p1wiCmp_comp k v).inr

section Red

variable {m : ℕ} {X : NodalSurface m} {c : S2 → X.S} (hc : P1WiCmp c) {u : X.S → S2}
  {ξ : Form E2 X} {z y : S2}

include hc in
lemma P1WiCmp.tcc (a b d : S2) : tangentCoordChange 𝓘(ℝ, E2) (c a) (c b) (c d) =
    tangentCoordChange 𝓘(ℝ, E2) a b d := by
  rw [tangentCoordChange_def, tangentCoordChange_def, hc.symm, hc.val]
  congr 1
  funext x
  exact hc.val b _

include hc in
lemma P1WiCmp.formAt (z y : S2) : formAt u (c z) ξ (c y) =
    formAt (X := sphere3) (u ∘ c) z (fun y => ξ (c y)) y := by
  change (tangentCoordChange 𝓘(ℝ, E2) (u (c y)) (u (c z)) (u (c y))).comp ((ξ (c y)).comp
    (tangentCoordChange 𝓘(ℝ, E2) (c z) (c y) (c y))) = _
  rw [hc.tcc]; rfl

include hc in
lemma P1WiCmp.formAt_cont : ContinuousAt (GWMemoir.formAt u (c z) ξ) (c z) ↔
    ContinuousAt (GWMemoir.formAt (X := sphere3) (u ∘ c) z (fun y => ξ (c y))) z := by
  rw [← hc.oe.continuousAt_iff]
  exact iff_of_eq (congrArg (fun f => ContinuousAt f z) (funext fun y => hc.formAt z y))

include hc in
lemma P1WiCmp.place (ε : ℝ) (p : ℝ × ℝ) : X.place (c z) ε p = sphere3.place z ε p := by
  change extChartAt 𝓘(ℝ, E2) (c z) (c z) + _ = extChartAt 𝓘(ℝ, E2) z z + _
  rw [hc.val]

include hc in
/-- **The class `H²_loc` on a component.** -/
lemma P1WiCmp.formHloc (k : ℕ) : X.IsFormHlocNear k u ξ (c z) ↔
    sphere3.IsFormHlocNear k (u ∘ c) (fun y => ξ (c y)) z := by
  unfold NodalSurface.IsFormHlocNear
  simp only [hc.place, hc.symm, hc.tgt, Function.comp_apply, mem_univ, true_and]
  have h1 : (extChartAt 𝓘(ℝ, E2) z).target = univ := S2_target z
  have h2 : ∀ x : E2, tangentCoordChange 𝓘(ℝ, E2) (c z) (c ((extChartAt 𝓘(ℝ, E2) z).symm x))
      (c ((extChartAt 𝓘(ℝ, E2) z).symm x)) = tangentCoordChange 𝓘(ℝ, E2) z
        ((extChartAt 𝓘(ℝ, E2) z).symm x) ((extChartAt 𝓘(ℝ, E2) z).symm x) := fun x => hc.tcc _ _ _
  simp only [h2]
  have h3 : ∀ x : E2, x ∈ (extChartAt 𝓘(ℝ, E2) z).target := fun x => by rw [h1]; trivial
  constructor
  · rintro ⟨ε, h, h', h''⟩; exact ⟨ε, h, fun p hp => ⟨h3 _, h' p hp⟩, h''⟩
  · rintro ⟨ε, h, h', h''⟩; exact ⟨ε, h, fun p hp => (h' p hp).2, h''⟩

include hc in
/-- **The class `H^k_loc` of maps on a component.** -/
lemma P1WiCmp.hloc (k : ℕ) (h : X.IsHlocNear (E := E2) k u (c z)) :
    sphere3.IsHlocNear (E := E2) k (u ∘ c) z := by
  obtain ⟨ε, hε, h1, h2⟩ := h
  simp only [hc.place, hc.symm] at h1 h2
  exact ⟨ε, hε, fun p hp => ⟨s2_mem_target z _, (h1 p hp).2⟩, h2⟩

end Red

/-- **The map of a stable map is of class `3` in `ℝ³`** at the points off the nodes. -/
theorem p1wi_U_of_isHlocNear {u : S2 → S2} (hu : Continuous u) {z : S2}
    (h : sphere3.IsHlocNear (E := E2) 3 u z) : P1WiU u z := by
  obtain ⟨ε, hε, -, hH⟩ := h
  set ψ := extChartAt 𝓘(ℝ, E2) z
  set φ := extChartAt 𝓘(ℝ, E2) (u z)
  have hsy : ψ.symm (ψ z) = z := ψ.left_inv (mem_extChartAt_source z)
  have hsc : Continuous ψ.symm := (contMDiff_s2_symm z).continuous
  have hsrc : ∀ᶠ x in 𝓝 (ψ z), u (ψ.symm x) ∈ φ.source := by
    refine (hu.comp hsc).continuousAt.preimage_mem_nhds ?_
    change φ.source ∈ 𝓝 (u (ψ.symm (ψ z)))
    rw [hsy]
    exact extChartAt_source_mem_nhds _
  have h1 : SobInvAt sobInv_LE2 3 (fun x => φ (u (ψ.symm x))) (ψ z) := by
    refine p1wi_of_memH' (hsrc.mono fun x hx => ?_) hε fun ℓ => hH ℓ
    exact ContinuousAt.comp (g := φ) (f := fun x => u (ψ.symm x)) (continuousAt_extChartAt' hx)
      (hu.comp hsc).continuousAt
  have h2 := p1wi_comp h1 (T := s2Inc (u z))
    (Eventually.of_forall fun _ => (contDiff_s2Inc _).contDiffAt)
  refine SobInvAt.congr h2 (hsrc.mono fun x hx => ?_)
  exact congrArg Subtype.val (φ.left_inv hx)

/-! ## 4. Pull-back and automorphisms -/

section Pull

variable {u : S2 → S2} {ξ : S2 → E2 →L[ℝ] E2} {y : S2}

/-- The tangent map of a smooth map of `S²` in `ℝ³`, as a derivative. -/
lemma p1wi_hat_d {N : S2 → S2} (hN : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ N) (y : S2) :
    p1wiHat y (N y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N y) =
      fderiv ℝ (fun e : E3 => (N (retr e) : E3)) (y : E3) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E2) retr (y : E3) :=
    (contMDiffAt_retr y).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) N (retr (y : E3)) :=
    hN.mdifferentiable (by simp) _
  have h3 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (N (retr (y : E3))) :=
    (contMDiff_coe_sphere (m := ∞) (n := 2)).mdifferentiable (by simp) _
  have e1 := mfderiv_comp (y : E3) (g := (Subtype.val : S2 → E3)) (f := N ∘ retr) h3
    (h2.comp (y : E3) h1)
  have e2 := mfderiv_comp (y : E3) (g := N) (f := retr) h2 h1
  rw [← mfderiv_eq_fderiv]
  refine Eq.trans ?_ e1.symm
  rw [e2, Function.comp_apply, retr_coe]
  rfl

lemma p1wi_d_smooth {N : S2 → S2} (hN : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ N) (y : S2) :
    ∀ᶠ e in 𝓝 (y : E3), ContDiffAt ℝ ∞
      (fun e => fderiv ℝ (fun e : E3 => (N (retr e) : E3)) e) e := by
  have h0 : ∀ᶠ e in 𝓝 (y : E3), e ≠ 0 := isOpen_ne.mem_nhds (ne_zero_of_mem_unit_sphere y)
  refine h0.mono fun e he => ContDiffAt.fderiv_right (m := ∞) (n := ∞) ?_ (by simp)
  exact contMDiffAt_iff_contDiffAt.1
    (((contMDiff_coe_sphere (m := ∞) (n := 2)).comp hN).contMDiffAt.comp e
      (ncM_contMDiffAt_retr he))

/-- **`dN` along a map of class `3` is of class `3`.** -/
theorem p1wi_L_smooth {N : S2 → S2} (hN : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ N) (hu : P1WiU u y) :
    P1WiL u (N ∘ u) (fun y => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N (u y)) y := by
  refine SobInvAt.congr (p1wi_comp hu
    (T := fun e => fderiv ℝ (fun e : E3 => (N (retr e) : E3)) e) ?_)
    (Eventually.of_forall fun a => ?_)
  · change ∀ᶠ e in 𝓝 (u ((extChartAt 𝓘(ℝ, E2) y).symm (extChartAt 𝓘(ℝ, E2) y y)) : E3), _
    rw [extChartAt_to_inv]
    exact p1wi_d_smooth hN (u y)
  · exact (p1wi_hat_d hN _).symm

theorem p1wi_U_smooth {N : S2 → S2} (hN : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ N) (hu : P1WiU u y) :
    P1WiU (N ∘ u) y := by
  have h0 : ∀ᶠ e in 𝓝 (u y : E3), e ≠ 0 := isOpen_ne.mem_nhds (ne_zero_of_mem_unit_sphere _)
  refine SobInvAt.congr (p1wi_comp hu (T := fun e => (N (retr e) : E3)) ?_)
    (Eventually.of_forall fun a => ?_)
  · change ∀ᶠ e in 𝓝 (u ((extChartAt 𝓘(ℝ, E2) y).symm (extChartAt 𝓘(ℝ, E2) y y)) : E3), _
    rw [extChartAt_to_inv]
    exact h0.mono fun e he => contMDiffAt_iff_contDiffAt.1
      (((contMDiff_coe_sphere (m := ∞) (n := 2)).comp hN).contMDiffAt.comp e
        (ncM_contMDiffAt_retr he))
  · simp only [Function.comp_apply, retr_coe]

/-- A chart of `S²` as a parametrization. -/
lemma p1wi_par_chart (c : S2) (x : E2) : P1WiPar (extChartAt 𝓘(ℝ, E2) c).symm
    (extChartAt 𝓘(ℝ, E2) c) x where
  smooth := Eventually.of_forall fun _ => (contMDiff_s2_symm c).contMDiffAt
  smooth_inv := by
    filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) c).mem_nhds (s2_symm_mem_source c x)]
      with y hy
    exact contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hy)
  left := Eventually.of_forall fun v => (extChartAt 𝓘(ℝ, E2) c).right_inv (s2_mem_target c v)
  right := by
    filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) c).mem_nhds (s2_symm_mem_source c x)]
      with y hy
    exact (extChartAt 𝓘(ℝ, E2) c).left_inv hy

/-- The class of `f ∘ N`, `N` a diffeomorphism of `S²`. -/
theorem p1wi_hloc_diffeo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} {f : S2 → E}
    (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (hf : SobInvHloc k f (N y)) :
    SobInvHloc k (fun x => f (N x)) y := by
  have P := p1wi_par_chart (N y) (extChartAt 𝓘(ℝ, E2) (N y) (N y))
  have P' : P1WiPar (N ∘ (extChartAt 𝓘(ℝ, E2) y).symm) (extChartAt 𝓘(ℝ, E2) y ∘ N.symm)
      (extChartAt 𝓘(ℝ, E2) y y) := by
    have Q := p1wi_par_chart y (extChartAt 𝓘(ℝ, E2) y y)
    have hN : ContinuousAt N.symm (N ((extChartAt 𝓘(ℝ, E2) y).symm (extChartAt 𝓘(ℝ, E2) y y))) :=
      N.symm.continuous.continuousAt
    have hN' : Tendsto N.symm (𝓝 (N ((extChartAt 𝓘(ℝ, E2) y).symm (extChartAt 𝓘(ℝ, E2) y y))))
        (𝓝 ((extChartAt 𝓘(ℝ, E2) y).symm (extChartAt 𝓘(ℝ, E2) y y))) := by
      have := hN.tendsto; rwa [Diffeomorph.symm_apply_apply] at this
    exact ⟨Q.smooth.mono fun v hv => N.contMDiff.contMDiffAt.comp v hv,
      (hN'.eventually Q.smooth_inv).mono fun x hx => hx.comp x N.symm.contMDiff.contMDiffAt,
      Q.left.mono fun v hv => by
        simp only [Function.comp_apply, Diffeomorph.symm_apply_apply]; exact hv,
      (hN'.eventually Q.right).mono fun x hx => by
        simp only [Function.comp_apply]; rw [hx, Diffeomorph.apply_symm_apply]⟩
  exact p1wi_fun_change (L := sobInv_LE2) (L' := sobInv_LE2) P P'
    (by simp only [Function.comp_apply, extChartAt_to_inv]) hf

/-- **The pull-back `N^* ξ` is of class `2`.** -/
theorem P1WiF.pull (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (hξ : P1WiF u ξ (N y)) :
    P1WiF (u ∘ N) (zwPull N ξ) y := by
  have h1 := p1wi_hloc_diffeo N hξ
  have h2 : P1WiL id (N ∘ id) (fun y => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N y) y :=
    p1wi_L_smooth N.contMDiff (p1wi_hloc_id 3)
  refine SobInvAt.congr (p1wi_clm23 h1 h2) (Eventually.of_forall fun a => ?_)
  exact (p1wiHat_comp _ _ _ _ _).symm

theorem p1wi_U_pull (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (hu : P1WiU u (N y)) :
    P1WiU (u ∘ N) y := p1wi_hloc_diffeo N hu

end Pull

end GWMemoir
