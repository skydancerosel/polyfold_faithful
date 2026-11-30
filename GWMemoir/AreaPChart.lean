import GWMemoir.AreaPDecay

/-!
# Chart tools for Stokes with punctures

* **`integrableOn_areaDens_change`**: for an alternating field `σ` vanishing outside a set inside
  the sources of the charts at `i` and `j`, integrability of its chart density in one chart gives
  integrability in the other (the change of variables of `chartIntegral_change`).
* `contDiffAt_comp_areaPt`: a map of class `C¹` at `φ⁻¹(y)` is `C¹` at `y` in the chart.
* `areaPChi p ε`: the bump `ψ((φ_p(x) - φ_p(p))/ε)` on the surface, read in the chart at `p`; it
  is smooth, `1` near `p` and supported in `K_ε = φ_p⁻¹(B̄(φ_p(p), ε))` (`areaPK`).
* `areaPCutS p ε u = u + χ_ε (u(p) - u)`: equal to `u(p)` near `p` and to `u` off `K_ε`; in the
  chart at `p` it is the cut-off map `areaPCut` of `GWMemoir.AreaPDecay`.
-/

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory

noncomputable section

namespace GWMemoir

namespace NodalSurface

variable {m : ℕ} {X : NodalSurface m}

/-! ## Integrability under a change of charts -/

/-- **The change of charts for integrability**: for an alternating field `σ` vanishing outside a
set `K` inside the sources of the charts at `i` and `j`, if the chart density at `i` is
integrable, so is the chart density at `j`. -/
theorem integrableOn_areaDens_change {i j : X.S} {σ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ}
    (halt : ∀ x a, σ x a a = 0) {K : Set X.S}
    (hK : K ⊆ (extChartAt 𝓘(ℝ, E2) i).source ∩ (extChartAt 𝓘(ℝ, E2) j).source)
    (h0 : ∀ x ∉ K, σ x = 0)
    (hi : IntegrableOn (X.areaDens i σ) (extChartAt 𝓘(ℝ, E2) i).target) :
    IntegrableOn (X.areaDens j σ) (extChartAt 𝓘(ℝ, E2) j).target := by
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
    have : ei.symm y₁ = ei.symm y₂ := ej.injOn h₁.2 h₂.2 he
    exact ei.symm.injOn h₁.1 h₂.1 this
  have hzj : ∀ y ∈ ej.target \ f '' s, X.areaDens j σ y = 0 := by
    intro y hy
    have hK' : X.areaPt j y ∉ K := by
      intro hk
      apply hy.2
      refine ⟨ei (X.areaPt j y), ⟨ei.map_source (hK hk).1, ?_⟩, ?_⟩
      · change ei.symm (ei (X.areaPt j y)) ∈ ej.source
        rw [ei.left_inv (hK hk).1]; exact (hK hk).2
      · change ej (ei.symm (ei (X.areaPt j y))) = y
        rw [ei.left_inv (hK hk).1]; exact ej.right_inv hy.1
    simp [areaDens, h0 _ hK']
  have hid : ∀ y ∈ s, X.areaDens i σ y = |(f' y).det| • X.areaDens j σ (f y) := by
    intro y hy
    have hj : X.areaPt i y ∈ ej.source := hy.2
    simp only [smul_eq_mul, hf, hf', Function.comp_apply]
    change X.areaDens i σ y =
      |(tangentCoordChange 𝓘(ℝ, E2) i j (X.areaPt i y)).det| * X.areaDens j σ (ej (X.areaPt i y))
    set A := tangentCoordChange 𝓘(ℝ, E2) i j (X.areaPt i y)
    have hB := area_bilin_comp ((σ (X.areaPt i y)).bilinearComp (X.areaT j (ej (X.areaPt i y)))
      (X.areaT j (ej (X.areaPt i y)))) (fun a => halt _ _) A
    simp only [ContinuousLinearMap.bilinearComp_apply] at hB
    unfold areaDens
    rw [areaPt_extChartAt hj, areaT_change hy.1 hj, areaT_change hy.1 hj, hB,
      areaSgn_change hy.1 hj, ← sign_mul_self A.det]
    ring
  have h1 : IntegrableOn (fun y => |(f' y).det| • X.areaDens j σ (f y)) s :=
    (hi.mono_set inter_subset_left).congr_fun hid hso.measurableSet
  have h2 : IntegrableOn (X.areaDens j σ) (f '' s) :=
    (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hso.measurableSet hderiv
      hinj _).2 h1
  exact h2.of_forall_sdiff_eq_zero (isOpen_extChartAt_target j).measurableSet hzj

/-- The chart integral of a sum of two fields with integrable densities. -/
lemma chartIntegral_add (x₀ : X.S) {σ τ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ}
    (hσ : IntegrableOn (X.areaDens x₀ σ) (extChartAt 𝓘(ℝ, E2) x₀).target)
    (hτ : IntegrableOn (X.areaDens x₀ τ) (extChartAt 𝓘(ℝ, E2) x₀).target) :
    X.chartIntegral x₀ (fun x => σ x + τ x) = X.chartIntegral x₀ σ + X.chartIntegral x₀ τ := by
  have e : X.areaDens x₀ (fun x => σ x + τ x) = fun y => X.areaDens x₀ σ y + X.areaDens x₀ τ y := by
    funext y; simp [areaDens, mul_add]
  rw [chartIntegral_eq_areaDens, e, integral_add hσ hτ]
  rfl

/-! ## Local smoothness in a chart -/

lemma contDiffAt_comp_areaPt {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : X.S → F} {x₀ : X.S} {y : E2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) x₀).target)
    (hg : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) 1 g (X.areaPt x₀ y)) :
    ContDiffAt ℝ 1 (g ∘ X.areaPt x₀) y := by
  have hs : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (X.areaPt x₀) y :=
    ((contMDiffOn_extChartAt_symm (n := 1) x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hy))
  exact contMDiffAt_iff_contDiffAt.1 (hg.comp y hs)

lemma continuousAt_areaPt {x₀ : X.S} {y : E2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) x₀).target) :
    ContinuousAt (X.areaPt x₀) y :=
  (continuousOn_extChartAt_symm x₀).continuousAt ((isOpen_extChartAt_target x₀).mem_nhds hy)

lemma areaPt_center (p : X.S) : X.areaPt p (extChartAt 𝓘(ℝ, E2) p p) = p :=
  areaPt_extChartAt (mem_extChartAt_source p)

lemma center_mem_target (p : X.S) :
    extChartAt 𝓘(ℝ, E2) p p ∈ (extChartAt 𝓘(ℝ, E2) p).target :=
  (extChartAt 𝓘(ℝ, E2) p).map_source (mem_extChartAt_source p)

lemma areaPt_injOn {x₀ : X.S} {y y' : E2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) x₀).target)
    (hy' : y' ∈ (extChartAt 𝓘(ℝ, E2) x₀).target) (h : X.areaPt x₀ y = X.areaPt x₀ y') : y = y' :=
  (extChartAt 𝓘(ℝ, E2) x₀).symm.injOn hy hy' h

/-! ## The bump on the surface -/

/-- The set `K_ε = φ_p⁻¹(B̄(φ_p(p), ε))`. -/
def areaPK (X : NodalSurface m) (p : X.S) (ε : ℝ) : Set X.S :=
  X.areaPt p '' Metric.closedBall (extChartAt 𝓘(ℝ, E2) p p) ε

open Classical in
/-- The bump `χ_ε(x) = ψ((φ_p(x) - φ_p(p))/ε)` in the chart at `p`, `0` off the chart. -/
def areaPChi (X : NodalSurface m) (p : X.S) (ε : ℝ) (x : X.S) : ℝ :=
  if x ∈ (extChartAt 𝓘(ℝ, E2) p).source then
    areaPPsiS ε (extChartAt 𝓘(ℝ, E2) p p) (extChartAt 𝓘(ℝ, E2) p x) else 0

variable {p : X.S} {ε : ℝ}

lemma areaPChi_of_mem {x : X.S} (hx : x ∈ (extChartAt 𝓘(ℝ, E2) p).source) :
    X.areaPChi p ε x = areaPPsiS ε (extChartAt 𝓘(ℝ, E2) p p) (extChartAt 𝓘(ℝ, E2) p x) := by
  unfold areaPChi; rw [if_pos hx]

lemma areaPChi_areaPt {y : E2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) p).target) :
    X.areaPChi p ε (X.areaPt p y) = areaPPsiS ε (extChartAt 𝓘(ℝ, E2) p p) y := by
  rw [areaPChi_of_mem (areaPt_mem hy), extChartAt_areaPt hy]

lemma areaPChi_nonneg (x : X.S) : 0 ≤ X.areaPChi p ε x := by
  unfold areaPChi; split_ifs
  · exact areaPPsiS_nonneg _ _ _
  · exact le_rfl

lemma areaPChi_le_one (x : X.S) : X.areaPChi p ε x ≤ 1 := by
  unfold areaPChi; split_ifs
  · exact areaPPsiS_le_one _ _ _
  · exact zero_le_one

lemma isCompact_areaPK (hKt : Metric.closedBall (extChartAt 𝓘(ℝ, E2) p p) ε ⊆
    (extChartAt 𝓘(ℝ, E2) p).target) : IsCompact (X.areaPK p ε) :=
  (isCompact_closedBall _ _).image_of_continuousOn ((continuousOn_extChartAt_symm p).mono hKt)

lemma areaPK_subset_source (hKt : Metric.closedBall (extChartAt 𝓘(ℝ, E2) p p) ε ⊆
    (extChartAt 𝓘(ℝ, E2) p).target) : X.areaPK p ε ⊆ (extChartAt 𝓘(ℝ, E2) p).source := by
  rintro _ ⟨y, hy, rfl⟩; exact areaPt_mem (hKt hy)

lemma areaPChi_eq_zero (hε : 0 < ε) {x : X.S} (hx : x ∉ X.areaPK p ε) : X.areaPChi p ε x = 0 := by
  unfold areaPChi
  split_ifs with hs
  · apply areaPPsiS_eq_zero hε
    by_contra h
    push Not at h
    exact hx ⟨_, by rw [Metric.mem_closedBall, dist_eq_norm]; exact h.le,
      areaPt_extChartAt hs⟩
  · rfl

lemma tsupport_areaPChi_subset (hε : 0 < ε) (hKt : Metric.closedBall (extChartAt 𝓘(ℝ, E2) p p) ε ⊆
    (extChartAt 𝓘(ℝ, E2) p).target) : tsupport (X.areaPChi p ε) ⊆ X.areaPK p ε :=
  closure_minimal (fun x hx => by
    by_contra h; exact hx (areaPChi_eq_zero hε h)) (isCompact_areaPK hKt).isClosed

lemma areaPChi_contMDiff (hε : 0 < ε) (hKt : Metric.closedBall (extChartAt 𝓘(ℝ, E2) p p) ε ⊆
    (extChartAt 𝓘(ℝ, E2) p).target) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (X.areaPChi p ε) := by
  refine contMDiff_of_tsupport fun x hx => ?_
  have hxs : x ∈ (extChartAt 𝓘(ℝ, E2) p).source :=
    areaPK_subset_source hKt (tsupport_areaPChi_subset hε hKt hx)
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞
      (areaPPsiS ε (extChartAt 𝓘(ℝ, E2) p p) ∘ extChartAt 𝓘(ℝ, E2) p) x :=
    (areaPPsiS_contDiff ε _).contMDiff.contMDiffAt.comp x (contMDiffAt_extChartAt' (by
      rw [← extChartAt_source (I := 𝓘(ℝ, E2))]; exact hxs))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_extChartAt_source p).mem_nhds hxs] with x' hx'
  simp [areaPChi_of_mem hx']

lemma areaPChi_eventually_one (hε : 0 < ε) : ∀ᶠ x in 𝓝 p, X.areaPChi p ε x = 1 := by
  set y₀ := extChartAt 𝓘(ℝ, E2) p p
  have hc : ContinuousAt (extChartAt 𝓘(ℝ, E2) p) p := continuousAt_extChartAt p
  have hb : Metric.ball y₀ (ε / 2) ∈ 𝓝 (extChartAt 𝓘(ℝ, E2) p p) :=
    Metric.ball_mem_nhds _ (by positivity)
  filter_upwards [hc.preimage_mem_nhds hb, extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) p]
    with x hx hs
  rw [areaPChi_of_mem hs]
  exact areaPPsiS_eq_one hε (by
    have : dist (extChartAt 𝓘(ℝ, E2) p x) y₀ < ε / 2 := hx
    rw [dist_eq_norm] at this; exact this.le)

/-- `K_ε` lies in any given neighbourhood of `p` for small `ε`. -/
lemma areaPK_eventually_subset {W : Set X.S} (hW : W ∈ 𝓝 p) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), X.areaPK p ε ⊆ W := by
  have hc := continuousAt_areaPt (X := X) (center_mem_target p)
  rw [ContinuousAt, areaPt_center] at hc
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 (hc hW)
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  rintro _ ⟨y, hy, rfl⟩
  exact hb (Metric.closedBall_subset_ball hε.2 hy)

/-- Small balls lie in the chart target. -/
lemma areaP_closedBall_eventually_subset_target :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Metric.closedBall (extChartAt 𝓘(ℝ, E2) p p) ε ⊆
      (extChartAt 𝓘(ℝ, E2) p).target := by
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1
    ((isOpen_extChartAt_target p).mem_nhds (center_mem_target (X := X) p))
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  exact (Metric.closedBall_subset_ball hε.2).trans hb

/-! ## The cut-off map on the surface -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `u_ε = u + χ_ε (u(p) - u)`. -/
def areaPCutS (X : NodalSurface m) (p : X.S) (ε : ℝ) (u : X.S → E) (x : X.S) : E :=
  u x + X.areaPChi p ε x • (u p - u x)

lemma areaPCutS_areaPt (u : X.S → E) {y : E2} (hy : y ∈ (extChartAt 𝓘(ℝ, E2) p).target) :
    X.areaPCutS p ε u (X.areaPt p y) =
      areaPCut ε (extChartAt 𝓘(ℝ, E2) p p) (u ∘ X.areaPt p) y := by
  simp only [areaPCutS, areaPCut, Function.comp_apply, areaPChi_areaPt hy, areaPt_center]

lemma areaPCutS_comp_eventuallyEq (u : X.S → E) {y : E2}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E2) p).target) :
    X.areaPCutS p ε u ∘ X.areaPt p =ᶠ[𝓝 y]
      areaPCut ε (extChartAt 𝓘(ℝ, E2) p p) (u ∘ X.areaPt p) := by
  filter_upwards [(isOpen_extChartAt_target p).mem_nhds hy] with y' hy'
  exact areaPCutS_areaPt u hy'

lemma areaPCutS_eventuallyEq_of_notMem (hε : 0 < ε) (hKt : Metric.closedBall
    (extChartAt 𝓘(ℝ, E2) p p) ε ⊆ (extChartAt 𝓘(ℝ, E2) p).target) (u : X.S → E) {x : X.S}
    (hx : x ∉ X.areaPK p ε) : X.areaPCutS p ε u =ᶠ[𝓝 x] u := by
  filter_upwards [(isCompact_areaPK hKt).isClosed.isOpen_compl.mem_nhds hx] with x' hx'
  simp [areaPCutS, areaPChi_eq_zero hε hx']

lemma areaPCutS_eventually_const (hε : 0 < ε) (u : X.S → E) :
    X.areaPCutS p ε u =ᶠ[𝓝 p] fun _ => u p := by
  filter_upwards [areaPChi_eventually_one hε] with x hx
  simp [areaPCutS, hx]

lemma areaPCutS_continuous (hε : 0 < ε) (hKt : Metric.closedBall (extChartAt 𝓘(ℝ, E2) p p) ε ⊆
    (extChartAt 𝓘(ℝ, E2) p).target) {u : X.S → E} (hu : Continuous u) :
    Continuous (X.areaPCutS p ε u) :=
  hu.add ((areaPChi_contMDiff hε hKt).continuous.smul (continuous_const.sub hu))

lemma areaPCutS_contMDiffAt (hε : 0 < ε) (hKt : Metric.closedBall (extChartAt 𝓘(ℝ, E2) p p) ε ⊆
    (extChartAt 𝓘(ℝ, E2) p).target) {u : X.S → E} {x : X.S}
    (hu : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 u x) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 (X.areaPCutS p ε u) x :=
  hu.add (((areaPChi_contMDiff hε hKt).of_le (by simp)).contMDiffAt.smul
    (contMDiffAt_const.sub hu))

end NodalSurface

end GWMemoir
