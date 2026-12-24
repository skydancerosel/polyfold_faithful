import SFT.SpecialCoordinates

/-!
# Tubular maps along a loop

For the existence of special coordinates (Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*,
Lemma 18.13).

## Main results

* **`exists_periodic_map`**: a map `Θ(t, v)`, `0 < t < 3`, smooth near `v = 0`, whose value and derivative at `v = 0` are
  `1`-periodic in `t`, can be changed near `t = 2` to a map `Ψ` on `ℝ × F` which is `1`-periodic and has the same values and
  derivatives at `v = 0`.  In a chart, `Ψ = (1 - β(t)) Θ(t, v) + β(t) Θ(t - 1, v)`.
* **`exists_tubular`**: a `1`-periodic map `Ψ`, smooth near `v = 0` with invertible derivative there, and injective on
  `S¹ × {0}`, is the inverse of a diffeomorphism from an open set of `Q` to a neighbourhood of `S¹ × {0}`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module
open scoped Manifold

/-- Smoothness `C^∞`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (E) in
/-- The tangent map of a map `ℝ × F → Q`, with plain types. -/
def mapD (Θ : ℝ × F → Q) (y : ℝ × F) : ℝ × F →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) Θ y

variable (E) in
/-- `Θ` is smooth near `(t, 0)`. -/
def SmoothNear (Θ : ℝ × F → Q) (t : ℝ) : Prop :=
  ∀ᶠ y in 𝓝 (t, (0 : F)), ContMDiffAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) ∞ Θ y

omit [IsManifold 𝓘(ℝ, E) ∞ Q] in
theorem hasMFDerivAt_mapD {Θ : ℝ × F → Q} {y : ℝ × F} (h : ContMDiffAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) ∞ Θ y) :
    HasMFDerivAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) Θ y (mapD E Θ y) := (h.mdifferentiableAt (by simp)).hasMFDerivAt

theorem hasMFDerivAt_shift (y : ℝ × F) (k : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) (fun z : ℝ × F => z + (k, 0)) y (ContinuousLinearMap.id ℝ (ℝ × F)) :=
  ((hasFDerivAt_id y).add_const (k, (0 : F))).hasMFDerivAt

theorem contMDiff_shift (k : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) ∞ (fun z : ℝ × F => z + (k, 0)) :=
  (contDiff_id.add contDiff_const).contMDiff

theorem tendsto_shift (t k : ℝ) :
    Tendsto (fun z : ℝ × F => z + (k, 0)) (𝓝 (t, 0)) (𝓝 (t + k, 0)) := by
  have h1 : ContinuousAt (fun z : ℝ × F => z + (k, 0)) (t, 0) := by fun_prop
  have h2 : ((t, (0 : F)) + (k, 0)) = (t + k, 0) := by simp
  have h3 := h1.tendsto
  rwa [h2] at h3

omit [IsManifold 𝓘(ℝ, E) ∞ Q] in
/-- Translation in `t`. -/
theorem SmoothNear.shift {Θ : ℝ × F → Q} {t k : ℝ} (h : SmoothNear E Θ (t + k)) :
    SmoothNear E (fun z => Θ (z + (k, 0))) t := by
  filter_upwards [(tendsto_shift t k).eventually h] with y hy
  exact ContMDiffAt.comp y hy (contMDiff_shift k).contMDiffAt

omit [IsManifold 𝓘(ℝ, E) ∞ Q] in
theorem mapD_shift {Θ : ℝ × F → Q} {y : ℝ × F} {k : ℝ}
    (h : ContMDiffAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) ∞ Θ (y + (k, 0))) :
    mapD E (fun z => Θ (z + (k, 0))) y = mapD E Θ (y + (k, 0)) :=
  (HasMFDerivAt.comp y (hasMFDerivAt_mapD h) (hasMFDerivAt_shift y k)).mfderiv

omit [IsManifold 𝓘(ℝ, E) ∞ Q] in
theorem SmoothNear.congr {Θ Θ' : ℝ × F → Q} {t : ℝ} (h : SmoothNear E Θ t) (h' : Θ' =ᶠ[𝓝 (t, 0)] Θ) :
    SmoothNear E Θ' t := by
  filter_upwards [h, eventually_eventually_nhds.2 h'] with y a1 a2
  exact a1.congr_of_eventuallyEq a2

omit [IsManifold 𝓘(ℝ, E) ∞ Q] in
theorem mapD_congr {Θ Θ' : ℝ × F → Q} {y : ℝ × F} (h' : Θ' =ᶠ[𝓝 y] Θ) (h : ContMDiffAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) ∞ Θ y) :
    mapD E Θ' y = mapD E Θ y := ((hasMFDerivAt_mapD h).congr_of_eventuallyEq h').mfderiv

/-- **Interpolation in a chart**: two maps with the same values and derivatives at `v = 0`. -/
theorem interp {Θ₁ Θ₂ : ℝ × F → Q} {t : ℝ} (h1 : SmoothNear E Θ₁ t) (h2 : SmoothNear E Θ₂ t) {p : Q}
    (hp : Θ₁ (t, 0) ∈ (chartAt E p).source) (h0 : Θ₁ (t, 0) = Θ₂ (t, 0))
    (hD : mapD E Θ₁ (t, 0) = mapD E Θ₂ (t, 0)) {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) :
    let K : ℝ × F → Q := fun y => (extChartAt 𝓘(ℝ, E) p).symm
      ((1 - β y.1) • extChartAt 𝓘(ℝ, E) p (Θ₁ y) + β y.1 • extChartAt 𝓘(ℝ, E) p (Θ₂ y))
    SmoothNear E K t ∧ K (t, 0) = Θ₁ (t, 0) ∧ mapD E K (t, 0) = mapD E Θ₁ (t, 0) := by
  intro K
  set χ := extChartAt 𝓘(ℝ, E) p
  let g₁ : ℝ × F → E := fun y => χ (Θ₁ y)
  let g₂ : ℝ × F → E := fun y => χ (Θ₂ y)
  let g : ℝ × F → E := fun y => (1 - β y.1) • g₁ y + β y.1 • g₂ y
  have a1 := h1.self_of_nhds
  have a2 := h2.self_of_nhds
  have hs1 : ∀ᶠ y in 𝓝 (t, (0 : F)), Θ₁ y ∈ (chartAt E p).source :=
    a1.continuousAt.eventually ((chartAt E p).open_source.mem_nhds hp)
  have hs2 : ∀ᶠ y in 𝓝 (t, (0 : F)), Θ₂ y ∈ (chartAt E p).source :=
    a2.continuousAt.eventually ((chartAt E p).open_source.mem_nhds (h0 ▸ hp))
  have c1 : ∀ᶠ y in 𝓝 (t, (0 : F)), ContDiffAt ℝ ∞ g₁ y := by
    filter_upwards [h1, hs1] with y b1 b2
    exact ((contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞) b2).comp y b1).contDiffAt
  have c2 : ∀ᶠ y in 𝓝 (t, (0 : F)), ContDiffAt ℝ ∞ g₂ y := by
    filter_upwards [h2, hs2] with y b1 b2
    exact ((contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞) b2).comp y b1).contDiffAt
  have hβ' : ContDiff ℝ ∞ fun y : ℝ × F => β y.1 := hβ.comp contDiff_fst
  have c : ∀ᶠ y in 𝓝 (t, (0 : F)), ContDiffAt ℝ ∞ g y := by
    filter_upwards [c1, c2] with y b1 b2
    exact ((contDiffAt_const.sub hβ'.contDiffAt).smul b1).add (hβ'.contDiffAt.smul b2)
  have hg0 : g₁ (t, 0) = g₂ (t, 0) := congrArg χ h0
  have hgv : g (t, 0) = g₁ (t, 0) := by
    change (1 - β t) • g₁ (t, 0) + β t • g₂ (t, 0) = _
    rw [← hg0, ← add_smul, sub_add_cancel, one_smul]
  have ht : g₁ (t, 0) ∈ χ.target := extChartAt_mem_target hp
  have hgt : ∀ᶠ y in 𝓝 (t, (0 : F)), g y ∈ χ.target := by
    refine c.self_of_nhds.continuousAt.eventually ((isOpen_extChartAt_target p).mem_nhds ?_)
    rw [hgv]; exact ht
  -- the derivatives
  have e1 : HasFDerivAt g₁ ((coframeAt p (Θ₁ (t, 0))).comp (mapD E Θ₁ (t, 0)) : ℝ × F →L[ℝ] E) (t, 0) := by
    have h : HasMFDerivAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) g₁ (t, 0)
        ((coframeAt p (Θ₁ (t, 0))).comp (mapD E Θ₁ (t, 0)) : ℝ × F →L[ℝ] E) :=
      HasMFDerivAt.comp (t, (0 : F)) (hasMFDerivAt_chart (E := E) hp) (hasMFDerivAt_mapD a1)
    exact hasMFDerivAt_iff_hasFDerivAt.1 h
  have e2 : HasFDerivAt g₂ ((coframeAt p (Θ₁ (t, 0))).comp (mapD E Θ₁ (t, 0)) : ℝ × F →L[ℝ] E) (t, 0) := by
    have h : HasMFDerivAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) g₂ (t, 0)
        ((coframeAt p (Θ₂ (t, 0))).comp (mapD E Θ₂ (t, 0)) : ℝ × F →L[ℝ] E) :=
      HasMFDerivAt.comp (t, (0 : F)) (hasMFDerivAt_chart (E := E) (h0 ▸ hp)) (hasMFDerivAt_mapD a2)
    rw [← h0, ← hD] at h
    exact hasMFDerivAt_iff_hasFDerivAt.1 h
  have e : HasFDerivAt g ((coframeAt p (Θ₁ (t, 0))).comp (mapD E Θ₁ (t, 0)) : ℝ × F →L[ℝ] E) (t, 0) := by
    have b1 : HasFDerivAt (fun y : ℝ × F => β y.1) (fderiv ℝ (fun y : ℝ × F => β y.1) (t, 0)) (t, 0) :=
      (hβ'.differentiable (by simp) _).hasFDerivAt
    refine (((b1.const_sub 1).smul e1).add (b1.smul e2)).congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    set D := (coframeAt p (Θ₁ (t, 0))).comp (mapD E Θ₁ (t, 0)) w
    set b := fderiv ℝ (fun y : ℝ × F => β y.1) (t, 0) w
    change (1 - β t) • D + (-b) • g₁ (t, 0) + (β t • D + b • g₂ (t, 0)) = D
    rw [← hg0]; module
  have hK : ∀ {g' : ℝ × F → E}, HasFDerivAt g' ((coframeAt p (Θ₁ (t, 0))).comp (mapD E Θ₁ (t, 0)) : ℝ × F →L[ℝ] E)
      (t, 0) → g' (t, 0) = g₁ (t, 0) → HasMFDerivAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) (fun y => χ.symm (g' y)) (t, 0)
        ((frameAt p (Θ₁ (t, 0))).comp ((coframeAt p (Θ₁ (t, 0))).comp (mapD E Θ₁ (t, 0))) : ℝ × F →L[ℝ] E) :=
      fun {g'} hg' hv => by
    have b1 := hasMFDerivAt_chart_symm (E := E) hp
    rw [show extChartAt 𝓘(ℝ, E) p (Θ₁ (t, 0)) = g' (t, 0) from hv.symm] at b1
    exact HasMFDerivAt.comp (t, (0 : F)) b1 hg'.hasMFDerivAt
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [c, hgt] with y b1 b2
    exact ContMDiffAt.comp y ((contMDiffOn_extChartAt_symm p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds b2)) b1.contMDiffAt
  · change χ.symm (g (t, 0)) = _
    rw [hgv]; exact symm_extChartAt hp
  · have d1 := (hK e hgv).mfderiv
    have d2 := (hK e1 rfl).mfderiv
    refine d1.trans (d2.symm.trans ?_)
    refine mapD_congr ?_ a1
    filter_upwards [hs1] with y hy
    exact symm_extChartAt hy

/-- **A periodic map with prescribed values and derivatives along `v = 0`.** -/
theorem exists_periodic_map {Θ : ℝ × F → Q} (hs : ∀ t ∈ Ioo (0 : ℝ) 3, SmoothNear E Θ t)
    (h0 : ∀ t ∈ Ioo (0 : ℝ) 2, Θ (t + 1, 0) = Θ (t, 0))
    (hD : ∀ t ∈ Ioo (0 : ℝ) 2, mapD E Θ (t + 1, 0) = mapD E Θ (t, 0)) :
    ∃ Ψ : ℝ × F → Q, (∀ y, Ψ (y + (1, 0)) = Ψ y) ∧ ∀ t : ℝ, SmoothNear E Ψ t ∧
      ∃ s ∈ Ico (1 : ℝ) 2, ∃ k : ℤ, t = s + k ∧ Ψ (t, 0) = Θ (s, 0) ∧ mapD E Ψ (t, 0) = mapD E Θ (s, 0) := by
  set p := Θ (2, 0)
  have h2 := (hs 2 ⟨by norm_num, by norm_num⟩).self_of_nhds
  -- a neighbourhood of `t = 2`
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ t : ℝ, |t - 2| < 2 * δ → Θ (t, 0) ∈ (chartAt E p).source := by
    have h3 : ∀ᶠ t in 𝓝 (2 : ℝ), Θ (t, 0) ∈ (chartAt E p).source :=
      (h2.continuousAt.comp (f := fun t : ℝ => (t, (0 : F))) (by fun_prop)).eventually
        ((chartAt E p).open_source.mem_nhds (mem_chart_source E p))
    obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff.1 h3
    exact ⟨ε / 2, by positivity, fun t ht => h4 (by rw [Real.dist_eq]; linarith)⟩
  wlog hδ1 : δ ≤ 1 / 2 generalizing δ
  · exact this (1 / 2) (by norm_num) (fun t ht => hball t (by linarith [not_le.1 hδ1])) le_rfl
  let β : ℝ → ℝ := fun t => Real.smoothTransition ((t - (2 - 2 * δ / 3)) / (δ / 3))
  have hβ : ContDiff ℝ ∞ β :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hβ0 : ∀ t ≤ 2 - 2 * δ / 3, β t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hβ1 : ∀ t, 2 - δ / 3 ≤ t → β t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
  let Θ' : ℝ × F → Q := fun z => Θ (z + (-1, 0))
  let K : ℝ × F → Q := fun y => (extChartAt 𝓘(ℝ, E) p).symm
    ((1 - β y.1) • extChartAt 𝓘(ℝ, E) p (Θ y) + β y.1 • extChartAt 𝓘(ℝ, E) p (Θ' y))
  have hax : ∀ t : ℝ, ((t, (0 : F)) + (-1, 0)) = (t - 1, 0) := fun t => by simp [sub_eq_add_neg]
  have hΘ' : ∀ t ∈ Ioo (1 : ℝ) 3, SmoothNear E Θ' t ∧ Θ (t, 0) = Θ' (t, 0) ∧
      mapD E Θ (t, 0) = mapD E Θ' (t, 0) := fun t ht => by
    have ht' : t - 1 ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have b1 := hs (t - 1) ⟨ht'.1, by linarith [ht'.2]⟩
    have b2 := h0 _ ht'
    have b3 := hD _ ht'
    rw [sub_add_cancel] at b2 b3
    refine ⟨SmoothNear.shift (by rwa [← sub_eq_add_neg]), ?_, ?_⟩
    · change _ = Θ _; rw [hax, b2]
    · rw [mapD_shift (by rw [hax]; exact b1.self_of_nhds), hax, b3]
  have hK : ∀ t : ℝ, |t - 2| < 2 * δ → SmoothNear E K t ∧ K (t, 0) = Θ (t, 0) ∧
      mapD E K (t, 0) = mapD E Θ (t, 0) := fun t ht => by
    have ht1 := abs_lt.1 ht
    have hm : t ∈ Ioo (1 : ℝ) 3 := ⟨by linarith [ht1.1], by linarith [ht1.2]⟩
    obtain ⟨b1, b2, b3⟩ := hΘ' t hm
    exact interp (hs t ⟨by linarith [hm.1], hm.2⟩) b1 (hball t ht) b2 b3 hβ
  let f : ℝ × F → Q := fun y => if y.1 < 2 - δ then Θ y else K y
  -- the germs of `f`
  have hΘn : ∀ t : ℝ, |t - 2| < 2 * δ → ∀ᶠ y in 𝓝 (t, (0 : F)), Θ y ∈ (chartAt E p).source := fun t ht => by
    have ht1 := abs_lt.1 ht
    exact (hs t ⟨by linarith [ht1.1], by linarith [ht1.2]⟩).self_of_nhds.continuousAt.eventually
      ((chartAt E p).open_source.mem_nhds (hball t ht))
  have hlt : ∀ {t a : ℝ}, t < a → ∀ᶠ y : ℝ × F in 𝓝 (t, 0), y.1 < a := fun h =>
    continuousAt_fst.eventually (gt_mem_nhds h)
  have hgt : ∀ {t a : ℝ}, a < t → ∀ᶠ y : ℝ × F in 𝓝 (t, 0), a < y.1 := fun h =>
    continuousAt_fst.eventually (lt_mem_nhds h)
  have f1 : ∀ t < 2 - 2 * δ / 3, f =ᶠ[𝓝 (t, 0)] Θ := fun t ht => by
    by_cases h : t < 2 - δ
    · filter_upwards [hlt h] with y hy
      exact if_pos hy
    · filter_upwards [hlt ht, hΘn t (abs_lt.2 ⟨by linarith [not_lt.1 h], by linarith⟩)] with y b1 b2
      change (if _ then _ else _) = _
      split_ifs with h3
      · rfl
      · change (extChartAt 𝓘(ℝ, E) p).symm _ = _
        rw [hβ0 _ b1.le, sub_zero, one_smul, zero_smul, add_zero]; exact symm_extChartAt b2
  have f2 : ∀ t, 2 - δ < t → f =ᶠ[𝓝 (t, 0)] K := fun t ht => by
    filter_upwards [hgt ht] with y hy
    exact if_neg (not_lt.2 hy.le)
  have f3 : f =ᶠ[𝓝 (2, 0)] Θ' := by
    have b0 : ∀ᶠ y in 𝓝 ((2 : ℝ), (0 : F)), Θ' y ∈ (chartAt E p).source := by
      obtain ⟨b1, b2, -⟩ := hΘ' 2 ⟨by norm_num, by norm_num⟩
      refine b1.self_of_nhds.continuousAt.eventually ((chartAt E p).open_source.mem_nhds ?_)
      rw [← b2]; exact mem_chart_source E p
    filter_upwards [f2 2 (by linarith), hgt (show 2 - δ / 3 < 2 by linarith), b0] with y b1 b2 b3
    rw [b1]
    change (extChartAt 𝓘(ℝ, E) p).symm _ = _
    rw [hβ1 _ b2.le, sub_self, one_smul, zero_smul, zero_add]; exact symm_extChartAt b3
  -- the periodic extension
  let Ψ : ℝ × F → Q := fun y => f (Int.fract y.1 + 1, y.2)
  refine ⟨Ψ, fun y => ?_, fun t => ?_⟩
  · change f (Int.fract (y.1 + 1) + 1, y.2 + 0) = f (Int.fract y.1 + 1, y.2)
    rw [Int.fract_add_one, add_zero]
  have key : ∀ (s : ℝ) (k : ℤ), t = s + k → s ∈ Ico (1 : ℝ) 2 → ∃ Λ : ℝ × F → Q,
      Ψ =ᶠ[𝓝 (t, 0)] (fun z => Λ (z + (-(k : ℝ), 0))) ∧ SmoothNear E Λ s ∧ Λ (s, 0) = Θ (s, 0) ∧
        mapD E Λ (s, 0) = mapD E Θ (s, 0) := fun s k hk hs1 => by
    have hT : Tendsto (fun z : ℝ × F => z + (-(k : ℝ), 0)) (𝓝 (t, 0)) (𝓝 (s, 0)) := by
      have := tendsto_shift (F := F) t (-(k : ℝ))
      rwa [show t + -(k : ℝ) = s by rw [hk]; ring] at this
    have hΘs := hs s ⟨by linarith [hs1.1], by linarith [hs1.2]⟩
    -- on the interval `[k + 1, k + 2)`
    have g1 : ∀ y : ℝ × F, (k : ℝ) + 1 ≤ y.1 → y.1 < k + 2 → Ψ y = f (y + (-(k : ℝ), 0)) := fun y b1 b2 => by
      have : Int.fract y.1 = y.1 - (k + 1 : ℤ) :=
        Int.fract_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith, k + 1, by ring⟩
      change f (Int.fract y.1 + 1, y.2) = f (y.1 + -(k : ℝ), y.2 + 0)
      rw [this, add_zero]; congr 2; push_cast; ring
    rcases eq_or_lt_of_le hs1.1 with h1 | h1
    · refine ⟨Θ, ?_, hΘs, rfl, rfl⟩
      subst h1
      have hT2 : Tendsto (fun z : ℝ × F => z + (-(k : ℝ) + 1, 0)) (𝓝 (t, 0)) (𝓝 (2, 0)) := by
        have := tendsto_shift (F := F) t (-(k : ℝ) + 1)
        rwa [show t + (-(k : ℝ) + 1) = 2 by rw [hk]; ring] at this
      filter_upwards [hT.eventually (f1 1 (by linarith)), hT2.eventually f3,
        hlt (show t < k + 2 by linarith), hgt (show (k : ℝ) < t by linarith)] with y b1 b2 b3 b4
      by_cases h3 : (k : ℝ) + 1 ≤ y.1
      · rw [g1 y h3 b3]; exact b1
      · have : Int.fract y.1 = y.1 - k :=
          Int.fract_eq_iff.2 ⟨by linarith, by linarith [not_le.1 h3], k, by ring⟩
        have e1 : (Int.fract y.1 + 1, y.2) = y + (-(k : ℝ) + 1, (0 : F)) := by
          rw [this]; exact Prod.ext (by change y.1 - k + 1 = y.1 + (-(k : ℝ) + 1); ring) (add_zero _).symm
        change f (Int.fract y.1 + 1, y.2) = _
        rw [e1, b2]
        change Θ _ = Θ _
        rw [add_assoc]; congr 2; simp
    · have h4 : ∀ᶠ y in 𝓝 (t, (0 : F)), Ψ y = f (y + (-(k : ℝ), 0)) := by
        filter_upwards [hlt (show t < k + 2 by linarith [hs1.2]), hgt (show (k : ℝ) + 1 < t by linarith)]
          with y b1 b2
        exact g1 y b2.le b1
      by_cases h5 : s < 2 - 2 * δ / 3
      · refine ⟨Θ, ?_, hΘs, rfl, rfl⟩
        filter_upwards [h4, hT.eventually (f1 s h5)] with y b1 b2
        rw [b1]; exact b2
      · have h6 := not_lt.1 h5
        obtain ⟨b1, b2, b3⟩ := hK s (abs_lt.2 ⟨by linarith, by linarith [hs1.2]⟩)
        refine ⟨K, ?_, b1, b2, b3⟩
        filter_upwards [h4, hT.eventually (f2 s (by linarith))] with y b1 b2
        rw [b1]; exact b2
  -- conclusion
  let s : ℝ := Int.fract t + 1
  let k : ℤ := ⌊t⌋ - 1
  have hk : t = s + k := by
    have := Int.floor_add_fract t
    simp only [s, k]; push_cast; linarith
  have hs1 : s ∈ Ico (1 : ℝ) 2 :=
    ⟨by linarith [Int.fract_nonneg t], by linarith [Int.fract_lt_one t]⟩
  obtain ⟨Λ, b1, b2, b3, b4⟩ := key s k hk hs1
  have e : t + -(k : ℝ) = s := by rw [hk]; ring
  have e' : (t, (0 : F)) + (-(k : ℝ), 0) = (s, 0) := by rw [← e]; simp
  have b5 : SmoothNear E (fun z => Λ (z + (-(k : ℝ), 0))) t := SmoothNear.shift (by rwa [e])
  refine ⟨b5.congr b1, s, hs1, k, hk, ?_, ?_⟩
  · rw [b1.self_of_nhds]
    change Λ ((t, (0 : F)) + (-(k : ℝ), 0)) = _
    rw [e', b3]
  · rw [mapD_congr b1 b5.self_of_nhds, mapD_shift (by rw [e']; exact b2.self_of_nhds), e', b4]

/-! ### The inverse of a tubular map -/

section Tubular

variable [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Read in a chart, a smooth map with bijective derivative is a local diffeomorphism. -/
theorem exists_chart_equiv {Ψ : ℝ × F → Q} {y : ℝ × F} (h : ContMDiffAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) ∞ Ψ y)
    (hb : Bijective (mapD E Ψ y)) : ∃ e : (ℝ × F) ≃L[ℝ] E,
      HasStrictFDerivAt (fun z => extChartAt 𝓘(ℝ, E) (Ψ y) (Ψ z)) (e : ℝ × F →L[ℝ] E) y ∧
        ContDiffAt ℝ ∞ (fun z => extChartAt 𝓘(ℝ, E) (Ψ y) (Ψ z)) y := by
  have h1 : ContDiffAt ℝ ∞ (fun z => extChartAt 𝓘(ℝ, E) (Ψ y) (Ψ z)) y :=
    ((contMDiffAt_extChartAt (I := 𝓘(ℝ, E)) (n := ∞) (x := Ψ y)).comp y h).contDiffAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) (fun z => extChartAt 𝓘(ℝ, E) (Ψ y) (Ψ z)) y
      ((coframeAt (Ψ y) (Ψ y)).comp (mapD E Ψ y) : ℝ × F →L[ℝ] E) :=
    HasMFDerivAt.comp y (hasMFDerivAt_chart (E := E) (mem_chart_source E (Ψ y))) (hasMFDerivAt_mapD h)
  have h3 : HasFDerivAt (fun z => extChartAt 𝓘(ℝ, E) (Ψ y) (Ψ z)) (mapD E Ψ y) y := by
    have h4 : HasFDerivAt (fun z => extChartAt 𝓘(ℝ, E) (Ψ y) (Ψ z))
        ((coframeAt (Ψ y) (Ψ y)).comp (mapD E Ψ y) : ℝ × F →L[ℝ] E) y := hasMFDerivAt_iff_hasFDerivAt.1 h2
    refine h4.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    exact tangentCoordChange_self (mem_extChartAt_source (Ψ y))
  let e : (ℝ × F) ≃L[ℝ] E := (LinearEquiv.ofBijective (mapD E Ψ y).toLinearMap hb).toContinuousLinearEquiv
  have he : (e : ℝ × F →L[ℝ] E) = mapD E Ψ y := ContinuousLinearMap.ext fun _ => rfl
  exact ⟨e, by rw [he]; exact h1.hasStrictFDerivAt' h3 (by simp), h1⟩

/-- `Ψ` maps neighbourhoods of `y` to neighbourhoods of `Ψ(y)`. -/
theorem map_nhds_of_bijective {Ψ : ℝ × F → Q} {y : ℝ × F} (h : ContMDiffAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) ∞ Ψ y)
    (hb : Bijective (mapD E Ψ y)) : map Ψ (𝓝 y) = 𝓝 (Ψ y) := by
  obtain ⟨e, h1, -⟩ := exists_chart_equiv h hb
  have h2 := h1.map_nhds_eq_of_equiv
  have hs : ∀ᶠ z in 𝓝 y, Ψ z ∈ (chartAt E (Ψ y)).source :=
    h.continuousAt.eventually ((chartAt E (Ψ y)).open_source.mem_nhds (mem_chart_source E _))
  have h3 : Ψ =ᶠ[𝓝 y] fun z => (extChartAt 𝓘(ℝ, E) (Ψ y)).symm (extChartAt 𝓘(ℝ, E) (Ψ y) (Ψ z)) :=
    hs.mono fun z hz => (symm_extChartAt hz).symm
  rw [Filter.map_congr h3]
  change map ((extChartAt 𝓘(ℝ, E) (Ψ y)).symm ∘ fun z => extChartAt 𝓘(ℝ, E) (Ψ y) (Ψ z)) (𝓝 y) = _
  rw [← Filter.map_map, h2]
  have h4 := (chartAt E (Ψ y)).symm.map_nhds_eq (x := chartAt E (Ψ y) (Ψ y))
    ((chartAt E (Ψ y)).map_source (mem_chart_source E _))
  rw [(chartAt E (Ψ y)).left_inv (mem_chart_source E _)] at h4
  exact h4

/-- `Ψ` is injective near `y`. -/
theorem exists_injOn_of_bijective {Ψ : ℝ × F → Q} {y : ℝ × F}
    (h : ContMDiffAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) ∞ Ψ y) (hb : Bijective (mapD E Ψ y)) : ∃ V ∈ 𝓝 y, InjOn Ψ V := by
  obtain ⟨e, h1, -⟩ := exists_chart_equiv h hb
  have : CompleteSpace (ℝ × F) := FiniteDimensional.complete ℝ _
  let P := h1.toOpenPartialHomeomorph _
  refine ⟨P.source, P.open_source.mem_nhds h1.mem_toOpenPartialHomeomorph_source, fun z hz z' hz' hzz => ?_⟩
  exact P.injOn hz hz' (congrArg (extChartAt 𝓘(ℝ, E) (Ψ y)) hzz)

/-- The derivative stays bijective near `y`. -/
theorem eventually_bijective {Ψ : ℝ × F → Q} {t : ℝ} (h : SmoothNear E Ψ t)
    (hb : Bijective (mapD E Ψ (t, 0))) : ∀ᶠ z in 𝓝 (t, (0 : F)), Bijective (mapD E Ψ z) := by
  have h0 := h.self_of_nhds
  obtain ⟨e, h1, h2⟩ := exists_chart_equiv h0 hb
  set g : ℝ × F → E := fun z => extChartAt 𝓘(ℝ, E) (Ψ (t, 0)) (Ψ z)
  have h3 : ContinuousAt (fderiv ℝ g) (t, 0) := (h2.fderiv_right (m := 0) (by simp)).continuousAt
  have h4 : range ((↑) : ((ℝ × F) ≃L[ℝ] E) → ℝ × F →L[ℝ] E) ∈ 𝓝 (fderiv ℝ g (t, 0)) := by
    rw [h1.hasFDerivAt.fderiv]; exact ContinuousLinearEquiv.nhds e
  have hs : ∀ᶠ z in 𝓝 (t, (0 : F)), Ψ z ∈ (chartAt E (Ψ (t, 0))).source :=
    h0.continuousAt.eventually ((chartAt E _).open_source.mem_nhds (mem_chart_source E _))
  filter_upwards [h, h3 h4, hs] with z a1 a2 a3
  obtain ⟨e', he'⟩ := a2
  have b1 : HasMFDerivAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) g z
      ((coframeAt (Ψ (t, 0)) (Ψ z)).comp (mapD E Ψ z) : ℝ × F →L[ℝ] E) :=
    HasMFDerivAt.comp z (hasMFDerivAt_chart (E := E) a3) (hasMFDerivAt_mapD a1)
  have b2 : HasFDerivAt g ((coframeAt (Ψ (t, 0)) (Ψ z)).comp (mapD E Ψ z) : ℝ × F →L[ℝ] E) z :=
    hasMFDerivAt_iff_hasFDerivAt.1 b1
  rw [← b2.fderiv] at b2
  have b3 : ∀ v, mapD E Ψ z v = frameAt (Ψ (t, 0)) (Ψ z) (e' v) := fun v => by
    have b4 : (e' : ℝ × F →L[ℝ] E) v = coframeAt (Ψ (t, 0)) (Ψ z) (mapD E Ψ z v) := by
      have b5 := hasMFDerivAt_iff_hasFDerivAt.1 b1
      have b6 : fderiv ℝ g z = ((coframeAt (Ψ (t, 0)) (Ψ z)).comp (mapD E Ψ z) : ℝ × F →L[ℝ] E) :=
        HasFDerivAt.fderiv b5
      rw [he', b6]; rfl
    change _ = frameAt _ _ ((e' : ℝ × F →L[ℝ] E) v)
    rw [b4, frameAt_coframeAt a3]
  have b7 : (mapD E Ψ z : ℝ × F → E) = frameAt (Ψ (t, 0)) (Ψ z) ∘ e' := funext b3
  rw [b7]
  refine Bijective.comp ⟨LeftInverse.injective (g := coframeAt (Ψ (t, 0)) (Ψ z)) (coframeAt_frameAt a3),
    RightInverse.surjective (g := coframeAt (Ψ (t, 0)) (Ψ z)) (frameAt_coframeAt a3)⟩ e'.bijective

theorem map_covMap_nhds (y : ℝ × F) : map (covMap : ℝ × F → S¹ × F) (𝓝 y) = 𝓝 (covMap y) := by
  have h1 : IsOpenMap (covMap : ℝ × F → S¹ × F) :=
    (QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples (1 : ℝ))).prodMap IsOpenMap.id
  exact h1.map_nhds_eq continuous_covMap.continuousAt

/-- **The inverse of a tubular map.** -/
theorem exists_tubular [T2Space Q] {Ψ : ℝ × F → Q} (hper : ∀ y, Ψ (y + (1, 0)) = Ψ y)
    (hs : ∀ t, SmoothNear E Ψ t) (hb : ∀ t, Bijective (mapD E Ψ (t, 0)))
    (hinj : ∀ s t : ℝ, Ψ (s, 0) = Ψ (t, 0) → (s : S¹) = t) :
    ∃ φ : OpenPartialHomeomorph Q (S¹ × F), (∀ t : S¹, (t, (0 : F)) ∈ φ.target) ∧
      (∀ y, liftMap φ y = Ψ y) ∧ ∀ y, covMap y ∈ φ.target →
        ContMDiffAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) ∞ Ψ y ∧ Bijective (mapD E Ψ y) := by
  have hper' : ∀ (y : ℝ × F) (k : ℤ), Ψ (y + ((k : ℝ), 0)) = Ψ y := fun y k => by
    have h1 : Periodic (fun t : ℝ => Ψ (t, y.2)) 1 := fun t => by
      have := hper (t, y.2)
      rwa [show ((t, y.2) + ((1 : ℝ), (0 : F))) = (t + 1, y.2) from Prod.ext rfl (add_zero _)] at this
    have h2 := h1.int_mul k y.1
    rw [mul_one] at h2
    rw [show y + ((k : ℝ), (0 : F)) = (y.1 + k, y.2) from Prod.ext rfl (add_zero _)]
    exact h2
  have hcov : ∀ y y' : ℝ × F, covMap y = covMap y' → ∃ k : ℤ, y = y' + ((k : ℝ), 0) := fun y y' h => by
    have h1 : ((y.1 : ℝ) : S¹) = y'.1 := congrArg (fun x : S¹ × F => x.1) h
    have h2 : y.2 = y'.2 := congrArg (fun x : S¹ × F => x.2) h
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h1
    obtain ⟨k, hk⟩ := h1
    refine ⟨k, Prod.ext ?_ (by rw [h2]; exact (add_zero _).symm)⟩
    change y.1 = y'.1 + k
    rw [zsmul_eq_mul, mul_one] at hk; linarith
  -- the map on `S¹ × F`
  have hsurj : Surjective (covMap : ℝ × F → S¹ × F) := fun x => by
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective x.1
    exact ⟨(t, x.2), Prod.ext ht rfl⟩
  let Ψ' : S¹ × F → Q := fun x => Ψ (surjInv hsurj x)
  have hΨ' : ∀ y, Ψ' (covMap y) = Ψ y := fun y => by
    obtain ⟨k, hk⟩ := hcov _ _ (surjInv_eq hsurj (covMap y))
    change Ψ (surjInv hsurj (covMap y)) = _
    rw [hk, hper']
  -- the good points
  let G : Set (ℝ × F) := {y | ContMDiffAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) ∞ Ψ y ∧ Bijective (mapD E Ψ y)}
  have hG0 : ∀ t : ℝ, (t, (0 : F)) ∈ interior G := fun t =>
    mem_interior_iff_mem_nhds.2 ((hs t).and (eventually_bijective (hs t) (hb t)))
  have hGk : ∀ (y : ℝ × F) (k : ℤ), y ∈ G → y + ((k : ℝ), 0) ∈ G := fun y k hy => by
    have e : Ψ = fun z => Ψ (z + (((-k : ℤ) : ℝ), 0)) := funext fun z => (hper' z (-k)).symm
    have e1 : (y + ((k : ℝ), (0 : F))) + (((-k : ℤ) : ℝ), 0) = y := by
      rw [add_assoc]; push_cast; simp
    have e2 : ContMDiffAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) ∞ Ψ ((y + ((k : ℝ), (0 : F))) + (((-k : ℤ) : ℝ), 0)) := by
      rw [e1]; exact hy.1
    constructor
    · rw [e]
      exact ContMDiffAt.comp _ e2 (contMDiff_shift _).contMDiffAt
    · have e3 := mapD_shift e2
      rw [← e, e1] at e3
      rw [e3]; exact hy.2
  -- injectivity
  have hnhds : ∀ y ∈ G, map Ψ' (𝓝 (covMap y)) = 𝓝 (Ψ' (covMap y)) := fun y hy => by
    rw [← map_covMap_nhds, Filter.map_map, show Ψ' ∘ covMap = Ψ from funext hΨ', hΨ',
      map_nhds_of_bijective hy.1 hy.2]
  have hcont : ∀ y ∈ G, ContinuousAt Ψ' (covMap y) := fun y hy => (hnhds y hy).le
  let S : Set (S¹ × F) := range fun t : S¹ => (t, (0 : F))
  have hS : IsCompact S := isCompact_range (by fun_prop)
  have hrep : ∀ x ∈ S, ∃ t : ℝ, x = covMap (t, (0 : F)) := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
    exact ⟨t, rfl⟩
  obtain ⟨V, hV, hVi⟩ := Set.InjOn.exists_mem_nhdsSet (f := Ψ') (s := S) (by
      intro x hx x' hx' h
      obtain ⟨t, rfl⟩ := hrep x hx
      obtain ⟨t', rfl⟩ := hrep x' hx'
      rw [hΨ', hΨ'] at h
      exact Prod.ext (hinj _ _ h) rfl) hS (fun x hx => by
      obtain ⟨t, rfl⟩ := hrep x hx
      exact hcont _ (interior_subset (hG0 t))) (fun x hx => by
      obtain ⟨t, rfl⟩ := hrep x hx
      obtain ⟨N, hN, hNi⟩ := exists_injOn_of_bijective (interior_subset (hG0 t)).1 (interior_subset (hG0 t)).2
      refine ⟨covMap '' N, by rw [← map_covMap_nhds]; exact image_mem_map hN, ?_⟩
      rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩ h
      rw [hΨ', hΨ'] at h
      rw [hNi ha ha' h])
  -- the open set
  have hcovo : IsOpenMap (covMap : ℝ × F → S¹ × F) :=
    (QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples (1 : ℝ))).prodMap IsOpenMap.id
  let U : Set (S¹ × F) := interior V ∩ covMap '' interior G
  have hU : IsOpen U := isOpen_interior.inter (hcovo _ isOpen_interior)
  have hUG : ∀ x ∈ U, ∃ y ∈ G, x = covMap y := by
    rintro x ⟨-, y, hy, rfl⟩; exact ⟨y, interior_subset hy, rfl⟩
  have : Nonempty (S¹ × F) := ⟨(0, 0)⟩
  let e : PartialEquiv (S¹ × F) Q := (hVi.mono (inter_subset_left.trans interior_subset : U ⊆ V)).toPartialEquiv
  have hec : (e : S¹ × F → Q) = Ψ' := rfl
  have hes : e.source = U := rfl
  let φ : OpenPartialHomeomorph (S¹ × F) Q := OpenPartialHomeomorph.ofContinuousOpenRestrict e
    (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := hUG x hx
      exact (hcont y hy).continuousWithinAt)
    (isOpenMap_iff_nhds_le.2 fun x => by
      obtain ⟨y, hy, hxy⟩ := hUG x.1 x.2
      have h1 : map (e.source.domRestrict e) (𝓝 x) = map Ψ' (map Subtype.val (𝓝 x)) := by
        rw [Filter.map_map]; rfl
      rw [h1, map_nhds_subtype_coe_eq_nhds x.2 (hU.mem_nhds x.2), hxy, hnhds y hy, ← hxy]
      exact le_rfl) hU
  refine ⟨φ.symm, fun t => ?_, fun y => hΨ' y, fun y hy => ?_⟩
  · change (t, (0 : F)) ∈ U
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
    refine ⟨?_, (t, 0), hG0 t, rfl⟩
    exact subset_interior_iff_mem_nhdsSet.2 hV ⟨_, rfl⟩
  · obtain ⟨y', hy', h⟩ := hUG (covMap y) hy
    obtain ⟨k, rfl⟩ := hcov _ _ h
    exact hGk y' k hy'

end Tubular

end SFT
