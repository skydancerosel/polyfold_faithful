import SFT.Building.MultiSurface
import GWMemoir.General.MapRegularity

/-!
# The class `H^k_loc` and the class `(k, δ)` on noded surfaces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 2.4 and 3.1: the regularity of
the maps of a building off the punctures.

The maps of a building are continuous off a finite set only. The class `IsHlocNear` uses one disc around the point, which
may contain a puncture; so the statements of `GWMemoir/General/MapRegularity.lean`, made for continuous maps, are proved here
for maps which are continuous near the point.

* **`NodedSurface.isHlocNear_iff`**: for `u` continuous near `x`, `IsHlocNear k u x` is the chart independent class
  `SobInvHloc` of `u`, read in the chart of the target at `u(x)`.
* `sobInvHloc_diffeo`: the class `SobInvHloc` is invariant under diffeomorphisms of surfaces.
* **`IsHlocNear.comp_iso`, `IsClassNear.comp_iso`, `IsPolar.comp_iso`**: invariance under isomorphisms of surfaces.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology MeasureTheory
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

/-! ## 1. The class `H^k_loc`, for maps continuous near the point -/

/-- A function of class `MemH k 0`, continuous on an open subset `V` of the disc, agrees on `V` with a function which
represents an element of `H^{k,0}(ℝ × S¹)`. -/
theorem good_of_memH_open {k : ℕ} {F : ℝ × ℝ → ℝ} (h : MemH k 0 F) {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hVD : V ⊆ areaHDisc) (hc : ContinuousOn F V) : ∃ G, SobInvGood k G ∧ EqOn G F V := by
  obtain ⟨g, hg, hgL⟩ := h 0 0 (Nat.zero_le _)
  have hL : MemLp g 2 cyl := memLp_of_weighted le_rfl hgL
  have hFg : ∀ φ, IsTest φ → ∫ x, F x * φ x ∂cyl = ∫ x, g x * φ x ∂cyl := fun φ hφ => by
    have := hg φ hφ
    simpa [pD] using this
  have hgood : SobInvGood k g := sobInvGood_of hL fun a b hab => by
    obtain ⟨gab, h1, h2⟩ := h a b hab
    exact ⟨gab, fun φ hφ => by rw [← hFg _ (hφ.pD a b)]; exact h1 φ hφ, h2⟩
  have hVm : MeasurableSet V := hV.measurableSet
  have hVs : V ⊆ (univ : Set ℝ) ×ˢ Ioc (0 : ℝ) 1 := hVD.trans p1so_disc_sub
  have hint : ∀ {f φ : ℝ × ℝ → ℝ}, LocallyIntegrableOn f V → Continuous φ → HasCompactSupport φ → tsupport φ ⊆ V →
      IntegrableOn (fun x => φ x • f x) V := fun {f φ} hf hφ hφc hφs => by
    have h1 := (hf.integrableOn_compact_subset hφs hφc).continuousOn_mul hφ.continuousOn hφc
    refine IntegrableOn.of_forall_sdiff_eq_zero h1 hVm fun x hx => ?_
    rw [image_eq_zero_of_notMem_tsupport hx.2, zero_smul]
  have hae : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), x ∈ V → F x - g x = 0 := by
    have hgl : LocallyIntegrableOn g V volume := by
      have h1 : LocallyIntegrable g cyl := hL.locallyIntegrable (by norm_num)
      intro x hx
      obtain ⟨U, hU, hgU⟩ := h1 x
      refine ⟨U ∩ V, inter_mem (mem_nhdsWithin_of_mem_nhds hU) self_mem_nhdsWithin, ?_⟩
      rw [cyl_eq_restrict] at hgU
      have h2 : IntegrableOn g (U ∩ V) (volume.restrict (univ ×ˢ Ioc (0 : ℝ) 1)) := hgU.mono_set inter_subset_left
      rw [IntegrableOn, Measure.restrict_restrict_of_subset (inter_subset_right.trans hVs)] at h2
      exact h2
    refine hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero ((hc.locallyIntegrableOn hVm).sub hgl)
      fun φ hφ hφc hφs => ?_
    have hχ : ∀ x, sobInv_χ x * φ x = φ x := fun x => by
      by_cases hx : x ∈ areaHDisc
      · rw [sobInv_χ_eq_one (le_of_lt hx), one_mul]
      · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hVD (hφs h)), mul_zero]
    have hper : nodeSec_per φ =ᵐ[cyl] φ := (nodeSec_per_ae_eq φ).trans (Eventually.of_forall fun x => hχ x)
    have key := hFg _ (nodeSec_isTest_per hφ)
    have e1 : ∀ f : ℝ × ℝ → ℝ, ∫ x, f x * nodeSec_per φ x ∂cyl = ∫ x in V, φ x • f x := by
      intro f
      have h1 : ∫ x, f x * nodeSec_per φ x ∂cyl = ∫ x, φ x • f x ∂cyl :=
        integral_congr_ae (hper.mono fun x hx => by dsimp only; rw [hx, mul_comm, smul_eq_mul])
      rw [h1, cyl_eq_restrict]
      exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (MeasurableSet.univ.prod measurableSet_Ioc) hVs fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hx.2 (hφs h), zero_smul]
    rw [e1, e1] at key
    have h0 : ∫ x, φ x • (F x - g x) = ∫ x in V, φ x • (F x - g x) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hx (hφs h), zero_smul]).symm
    have hi1 := hint (hc.locallyIntegrableOn hVm) hφ.continuous hφc hφs
    have hi2 := hint hgl hφ.continuous hφc hφs
    simp only [smul_sub] at h0 ⊢
    rw [h0, integral_sub hi1 hi2, key, sub_self]
  classical
  refine ⟨V.piecewise F g, hgood.congr_ae ?_, fun x hx => piecewise_eq_of_mem _ _ _ hx⟩
  rw [cyl_eq_restrict]
  refine ae_restrict_of_ae ?_
  filter_upwards [hae] with x hx
  by_cases hxD : x ∈ V
  · rw [piecewise_eq_of_mem _ _ _ hxD]; linarith [hx hxD]
  · rw [piecewise_eq_of_notMem _ _ _ hxD]

/-- The dilation by `r` of the strip around `(0, 1/2)`. -/
def dil (r : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (r * p.1, 1 / 2 + r * (p.2 - 1 / 2))

lemma contDiff_dil (r : ℝ) : ContDiff ℝ ∞ (dil r) := by unfold dil; fun_prop

lemma dil_dil {r : ℝ} (hr : r ≠ 0) (p : ℝ × ℝ) : dil r⁻¹ (dil r p) = p := by
  ext
  · simp [dil, hr]
  · simp [dil, hr]

lemma pl_dil {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : (ℝ × ℝ) ≃L[ℝ] V) (z : V) (ε r : ℝ)
    (p : ℝ × ℝ) : sobInv_pl L z ε (dil r p) = sobInv_pl L z (ε * r) p := by
  have e : ((dil r p).1, (dil r p).2 - 1 / 2) = r • (p.1, p.2 - 1 / 2) := by ext <;> simp [dil]
  simp only [sobInv_pl, e, map_smul, smul_smul]

/-- **From one scale to all small scales**, for a function continuous near the point. -/
theorem sobInvAt_of_one_scale {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ} {L : (ℝ × ℝ) ≃L[ℝ] V} {f : V → F} {z : V} {ε : ℝ} (hε : 0 < ε)
    (hc : ∀ᶠ v in 𝓝 z, ContinuousAt f v) (hH : ∀ ℓ : F →L[ℝ] ℝ, MemH k 0 (sobInv_cut L f ℓ z ε)) : SobInvAt L k f z := by
  obtain ⟨U, hU, hUo, hzU⟩ := _root_.eventually_nhds_iff.1 hc
  have hplc : Continuous (sobInv_pl L z ε) := (sobInv_contDiff_pl L z ε).continuous
  set W : Set (ℝ × ℝ) := areaHDisc ∩ sobInv_pl L z ε ⁻¹' U with hW
  have hWo : IsOpen W := isOpen_areaHDisc.inter (hUo.preimage hplc)
  have h0 : ((0 : ℝ), (1 / 2 : ℝ)) ∈ W := by
    refine ⟨show (0 : ℝ) ^ 2 + (1 / 2 - 1 / 2) ^ 2 < 1 / 16 by norm_num, ?_⟩
    have : sobInv_pl L z ε ((0 : ℝ), (1 / 2 : ℝ)) = z := by simp [sobInv_pl]
    rw [mem_preimage, this]; exact hzU
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hWo _ h0
  set r : ℝ := min (ρ / 2) (1 / 4) with hr
  have hr0 : 0 < r := by positivity
  have hrW : ∀ p ∈ sobInv_K, dil r p ∈ W := fun p hp => by
    obtain ⟨h1, h2⟩ := sobInv_K_bdd hp
    refine hball ?_
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    have h3 : r < ρ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have h4 : ∀ x : ℝ, |x| ≤ 1 → |r * x| < ρ := fun x hx => by
      rw [abs_mul, abs_of_pos hr0]; nlinarith [abs_nonneg x]
    exact ⟨by simpa [dil] using h4 _ h1, by simpa [dil] using h4 _ h2⟩
  have hgood : ∀ ℓ : F →L[ℝ] ℝ, SobInvGood k (sobInv_cut L f ℓ z (ε * r)) := by
    intro ℓ
    have hcV : ContinuousOn (sobInv_cut L f ℓ z ε) W := fun p hp =>
      (sobInv_contDiff_χ.continuous.continuousAt.mul (ℓ.continuous.continuousAt.comp
        ((hU _ hp.2).comp hplc.continuousAt))).continuousWithinAt
    obtain ⟨G, hG, hGe⟩ := good_of_memH_open (hH ℓ) hWo inter_subset_left hcV
    have hinj : Injective (dil r) := fun p q h => by rw [← dil_dil hr0.ne' p, ← dil_dil hr0.ne' q, h]
    have hop := sobInv_good_op hG (a := fun _ => (1 : ℝ)) isOpen_univ (subset_univ _)
      (contDiff_dil r).contDiffOn contDiffOn_const hinj.injOn
      (fun p _ => sobInv_injective_fderiv ((contDiff_dil r).differentiable (by simp) p)
        ((contDiff_dil r⁻¹).differentiable (by simp) _) (Eventually.of_forall (dil_dil hr0.ne')))
      fun p hp => sobInv_K_sub (show _ ≤ (1 / 8 : ℝ) by linarith [show _ < (1 / 16 : ℝ) from (hrW p hp).1])
    refine hop.congr_ae (Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ sobInv_K
    · dsimp only
      rw [hGe (hrW p hp), sobInv_cut, sobInv_cut, sobInv_χ_eq_one (le_of_lt (hrW p hp).1), pl_dil]
      ring
    · dsimp only
      rw [sobInv_cut, sobInv_χ_eq_zero hp]; ring
  refine sobInv_comp_of_good (L₁ := L) (ψ := id) (φ := id) (h := fun _ => (1 : ℝ))
    hc.self_of_nhds (mul_pos hε hr0) hgood rfl (Eventually.of_forall fun y =>
      ⟨contDiffAt_id, contDiffAt_const, rfl, differentiableAt_id⟩) |>.congr ?_
  exact Eventually.of_forall fun y => one_smul ℝ (f y)

/-- **The class `SobInvHloc` is invariant under diffeomorphisms.** -/
theorem sobInvHloc_diffeo {M M' : Type*} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M]
    [TopologicalSpace M'] [ChartedSpace E2 M'] [IsManifold 𝓘(ℝ, E2) ∞ M'] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ} (f : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M M' ∞) {v : M' → F} {x : M}
    (h : SobInvHloc k v (f x)) : SobInvHloc k (fun y => v (f y)) x := by
  set φc := f.toHomeomorph.toOpenPartialHomeomorph.trans (chartAt E2 (f x)) with hφc
  have hsrc : ∀ y ∈ φc.source, f y ∈ (chartAt E2 (f x)).source := fun y hy => by
    rw [hφc, OpenPartialHomeomorph.trans_source] at hy
    exact hy.2
  have htgt : ∀ w ∈ φc.target, w ∈ (chartAt E2 (f x)).target := fun w hw => by
    rw [hφc, OpenPartialHomeomorph.trans_target] at hw
    exact hw.1
  refine (sobInvHloc_iff_chart (k := k) sobInv_LE2 φc (fun y hy => ?_) (fun w hw => ?_) (y := x) ?_ _).2 ?_
  · exact ContMDiffAt.comp (g := chartAt E2 (f x)) y
      ((contMDiffOn_chart.contMDiffAt ((chartAt E2 (f x)).open_source.mem_nhds (hsrc y hy)))) (f.contMDiff y)
  · exact ContMDiffAt.comp (g := f.symm) w (f.symm.contMDiff _)
      (contMDiffOn_chart_symm.contMDiffAt ((chartAt E2 (f x)).open_target.mem_nhds (htgt w hw)))
  · rw [hφc, OpenPartialHomeomorph.trans_source]
    exact ⟨mem_univ _, mem_chart_source E2 (f x)⟩
  · refine SobInvAt.congr h (Eventually.of_forall fun w => ?_)
    have e : f (φc.symm w) = (extChartAt 𝓘(ℝ, E2) (f x)).symm w := f.apply_symm_apply _
    simp only [Function.comp]
    rw [e]

namespace NodedSurface

variable {X : NodedSurface} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {R : Type} [TopologicalSpace R]
  [ChartedSpace F R] {k : ℕ} {δ : ℝ} {u : X.S → R} {x : X.S}

/-- `IsHlocNear` gives the class `SobInvHloc`, for maps which are continuous near the point. -/
theorem IsHlocNear.sobInvHloc (hu : ∀ᶠ y in 𝓝 x, ContinuousAt u y) (h : X.IsHlocNear (F := F) k u x) :
    SobInvHloc k (fun y => extChartAt 𝓘(ℝ, F) (u x) (u y)) x := by
  obtain ⟨ε, hε, hmaps, hH⟩ := h
  refine sobInvAt_of_one_scale hε ?_ hH
  have hcs : ContinuousAt (extChartAt 𝓘(ℝ, E2) x).symm (extChartAt 𝓘(ℝ, E2) x x) := continuousAt_extChartAt_symm x
  have h1 : ∀ᶠ y in 𝓝 x, ContinuousAt u y ∧ u y ∈ (extChartAt 𝓘(ℝ, F) (u x)).source :=
    hu.and (hu.self_of_nhds.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓘(ℝ, F)) (u x)))
  have h2 : ∀ᶠ v in 𝓝 (extChartAt 𝓘(ℝ, E2) x x), ContinuousAt u ((extChartAt 𝓘(ℝ, E2) x).symm v) ∧
      u ((extChartAt 𝓘(ℝ, E2) x).symm v) ∈ (extChartAt 𝓘(ℝ, F) (u x)).source := by
    refine Tendsto.eventually (p := fun y => ContinuousAt u y ∧ u y ∈ (extChartAt 𝓘(ℝ, F) (u x)).source) hcs ?_
    rw [extChartAt_to_inv]; exact h1
  filter_upwards [h2, extChartAt_target_mem_nhds (I := 𝓘(ℝ, E2)) x] with v hv hvt
  exact ContinuousAt.comp (g := extChartAt 𝓘(ℝ, F) (u x)) (continuousAt_extChartAt' hv.2)
    (hv.1.comp (continuousAt_extChartAt_symm'' hvt))

/-- `SobInvHloc` of the chart reading gives `IsHlocNear`. -/
theorem isHlocNear_of_sobInvHloc (hu : ContinuousAt u x)
    (h : SobInvHloc k (fun y => extChartAt 𝓘(ℝ, F) (u x) (u y)) x) : X.IsHlocNear (F := F) k u x := by
  set κ := extChartAt 𝓘(ℝ, E2) x with hκdef
  set ψ := extChartAt 𝓘(ℝ, F) (u x) with hψ
  have hκ : κ.symm (κ x) = x := κ.left_inv (mem_extChartAt_source x)
  have hsrc : ∀ᶠ y in 𝓝 (κ x), y ∈ κ.target ∧ u (κ.symm y) ∈ ψ.source := by
    have hcc : ContinuousAt (u ∘ κ.symm) (κ x) := by
      refine ContinuousAt.comp ?_ (continuousAt_extChartAt_symm x)
      rw [hκ]; exact hu
    refine Filter.Eventually.and (extChartAt_target_mem_nhds (I := 𝓘(ℝ, E2)) x)
      (hcc.preimage_mem_nhds ((isOpen_extChartAt_source (u x)).mem_nhds ?_))
    simp only [Function.comp, hκ]
    exact mem_extChartAt_source _
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.1 hsrc
  set N := ‖(sobInv_LE2 : (ℝ × ℝ) →L[ℝ] E2)‖
  have hρ : 0 < r₀ / (N + 1) := by positivity
  obtain ⟨ε, ⟨hgood, hε, hεr⟩⟩ :=
    (h.2.and ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)).and (nhdsWithin_le_nhds (gt_mem_nhds hρ)))).exists
  have hε : 0 < ε := hε
  refine ⟨ε, hε, fun p hp => hball ?_, fun ℓ => (hgood ℓ).memH⟩
  rw [dist_eq_norm]
  calc ‖X.place x ε p - κ x‖ ≤ ε * N := sobInv_norm_pl_sub sobInv_LE2 (κ x) (show p ∈ sobInv_K from hp.le) hε.le
    _ ≤ ε * (N + 1) := mul_le_mul_of_nonneg_left (by linarith) hε.le
    _ < r₀ / (N + 1) * (N + 1) := mul_lt_mul_of_pos_right hεr (by positivity)
    _ = r₀ := div_mul_cancel₀ _ (by positivity)

/-- **Local `H^k` of a map which is continuous near the point.** -/
theorem isHlocNear_iff (hu : ∀ᶠ y in 𝓝 x, ContinuousAt u y) :
    X.IsHlocNear (F := F) k u x ↔ SobInvHloc k (fun y => extChartAt 𝓘(ℝ, F) (u x) (u y)) x :=
  ⟨fun h => h.sobInvHloc hu, isHlocNear_of_sobInvHloc hu.self_of_nhds⟩

/-- The same for maps into a normed space. -/
theorem isHlocNear_iff_model {f : X.S → F} (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y) :
    X.IsHlocNear (F := F) k f x ↔ SobInvHloc k f x := by
  rw [isHlocNear_iff hf]
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]

/-! ## 2. Invariance under isomorphisms -/

variable {Y : NodedSurface} (e : X.Iso Y) {v : Y.S → R}

/-- **The class `H^k_loc` is invariant under isomorphisms.** -/
theorem IsHlocNear.comp_iso (hv : ∀ᶠ y in 𝓝 (e.φ x), ContinuousAt v y) (h : Y.IsHlocNear (F := F) k v (e.φ x)) :
    X.IsHlocNear (F := F) k (fun y => v (e.φ y)) x := by
  have hc : ∀ᶠ y in 𝓝 x, ContinuousAt (fun y => v (e.φ y)) y :=
    (e.φ.continuous.continuousAt.eventually hv).mono fun y hy => hy.comp e.φ.continuous.continuousAt
  exact (isHlocNear_iff hc).2 (sobInvHloc_diffeo e.φ ((isHlocNear_iff hv).1 h))

/-- The chart `φ ∘ e`. -/
def Iso.chart (φ : OpenPartialHomeomorph Y.S ℂ) : OpenPartialHomeomorph X.S ℂ :=
  e.φ.toHomeomorph.toOpenPartialHomeomorph.trans φ

lemma Iso.chart_apply (φ : OpenPartialHomeomorph Y.S ℂ) (y : X.S) : e.chart φ y = φ (e.φ y) := rfl

lemma Iso.chart_source (φ : OpenPartialHomeomorph Y.S ℂ) : (e.chart φ).source = e.φ ⁻¹' φ.source := by
  rw [chart, OpenPartialHomeomorph.trans_source]
  exact univ_inter _

lemma Iso.chart_target (φ : OpenPartialHomeomorph Y.S ℂ) : (e.chart φ).target = φ.target := by
  rw [chart, OpenPartialHomeomorph.trans_target]
  exact inter_eq_left.2 fun _ _ => mem_univ _

lemma Iso.φ_chart_symm (φ : OpenPartialHomeomorph Y.S ℂ) (z : ℂ) : e.φ ((e.chart φ).symm z) = φ.symm z :=
  e.φ.apply_symm_apply _

lemma Iso.φ_polar (φ : OpenPartialHomeomorph Y.S ℂ) (p : ℝ × ℝ) : e.φ (X.polar (e.chart φ) p) = Y.polar φ p :=
  e.φ_chart_symm φ _

theorem Iso.mfderiv_chart {φ : OpenPartialHomeomorph Y.S ℂ} {y : X.S} (h : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ (e.φ y)) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (e.chart φ) y =
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ (e.φ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) e.φ y) :=
  mfderiv_comp y h (e.φ.mdifferentiable (by simp) y)

theorem IsHolChart.comp_iso {φ : OpenPartialHomeomorph Y.S ℂ} (h : Y.IsHolChart φ (e.φ x)) :
    X.IsHolChart (e.chart φ) x := by
  refine ⟨by rw [e.chart_source]; exact h.1, h.2.1, fun y hy => ?_⟩
  rw [e.chart_source] at hy
  obtain ⟨h1, h2⟩ := h.2.2 (e.φ y) hy
  refine ⟨h1.comp y (e.φ.mdifferentiable (by simp) y), fun w => ?_⟩
  have h3 := e.mfderiv_chart h1
  have h4 : ∀ w : E2, (show ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (e.chart φ) y w) =
      (show ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ (e.φ y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) e.φ y w)) := fun w =>
    congrArg (fun T : E2 →L[ℝ] ℂ => T w) h3
  refine (h4 _).trans ?_
  have h5 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) e.φ y (X.j.J y w) = Y.j.J (e.φ y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) e.φ y w) :=
    congrArg (fun T : E2 →L[ℝ] E2 => T w) (e.holo y)
  refine (congrArg (fun z : E2 => (show ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ (e.φ y) z)) h5).trans ?_
  exact (h2 _).trans (congrArg (Complex.I * ·) (h4 w).symm)

theorem IsPolar.comp_iso {φ : OpenPartialHomeomorph Y.S ℂ} {s₀ : ℝ} (h : Y.IsPolar φ s₀ (e.φ x)) :
    X.IsPolar (e.chart φ) s₀ x :=
  ⟨h.1.comp_iso e, fun p hp => by rw [e.chart_target]; exact h.2 p hp⟩

/-- **The class `(k, δ)` is invariant under isomorphisms.** -/
theorem IsClassNear.comp_iso (h : Y.IsClassNear (F := F) k δ v (e.φ x)) :
    X.IsClassNear (F := F) k δ (fun y => v (e.φ y)) x := by
  obtain ⟨φ, s₀, h1, h2, h3⟩ := h
  refine ⟨e.chart φ, s₀, h1.comp_iso e, fun p hp => ?_, fun ℓ => ?_⟩
  · dsimp only
    rw [e.φ_polar]; exact h2 p hp
  · dsimp only
    simp only [e.φ_polar]
    exact h3 ℓ

end NodedSurface

end SFT
