import SFT.StableHamiltonian
import SFT.FlowDerivative
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.Geometry.Manifold.IntegralCurve.Transform

/-!
# The flow of the Reeb vector field and its tangent map

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §18.2: the source uses the flow `φ_t`
of the Reeb vector field `R` of `(λ, ω)` and its tangent map `Tφ_T(p) : ξ_p → ξ_p`.  On a manifold `Q`
which is not assumed compact the flow is only partially defined.

## Main definitions and results

* `IsTraj X t p q`: a trajectory of the vector field `X` leads from `p` to `q` in time `t ≥ 0`;
  uniqueness (`IsTraj.unique`) and composition (`IsTraj.trans`).
* `flowMap X t`: the flow for time `t`, with the value `p` at points `p` where it is not defined.
* `lie_one`, `lie_two`: `L_R λ = 0` and `L_R ω = 0` on a normed space.
* `FlowGerm H t p q A`: near `p` the Reeb flow for time `t` is defined, it maps `p` to `q`, it is
  differentiable at `p` with derivative `A`, and `A` preserves `λ` and `ω`.
* **`exists_flowGerm`**: this holds along every trajectory.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology Module
open scoped Manifold

/-- Smoothness `C^∞`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

noncomputable section

namespace SFT

/-! ### `L_R λ = 0` and `L_R ω = 0` on a normed space -/

section Lie

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {l : V → V [⋀^Fin 1]→L[ℝ] ℝ}
  {w : V → V [⋀^Fin 2]→L[ℝ] ℝ} {X : V → V} {y : V}

/-- **`L_R λ = 0`**: `Dλ(R) v + λ(DR v) = 0`, if `λ(R) = c` is constant and `dλ(R, ·) = 0`. -/
theorem lie_one (hl : DifferentiableAt ℝ l y) (hX : DifferentiableAt ℝ X y) {c : ℝ}
    (h1 : ∀ᶠ z in 𝓝 y, l z ![X z] = c) (hd : ∀ v, _root_.extDeriv l y ![X y, v] = 0) (v : V) :
    fderiv ℝ l y (X y) ![v] + l y ![fderiv ℝ X y v] = 0 := by
  have h2 := hasFDerivAt_one_field hl hX v
  have h3 : fderiv ℝ (fun z => l z ![X z]) y = 0 := by
    have : (fun z => l z ![X z]) =ᶠ[𝓝 y] fun _ => c := h1
    rw [this.fderiv_eq]; simp
  rw [h3] at h2
  have h4 := hd v
  rw [extDeriv_one_apply hl] at h4
  have h5 : (0 : V →L[ℝ] ℝ) v = 0 := rfl
  linarith

/-- The derivative of `y ↦ ω_y(X_y, v)`. -/
theorem hasFDerivAt_two_field (hw : DifferentiableAt ℝ w y) (hX : DifferentiableAt ℝ X y) (u v : V) :
    fderiv ℝ (fun z => w z ![X z, v]) y u = fderiv ℝ w y u ![X y, v] + w y ![fderiv ℝ X y u, v] := by
  have h1 : (fun z => w z ![X z, v]) = fun z => twoL V (w z) (X z) v := by
    funext z; rw [twoL_apply]
  have h2 := (((twoL V).hasFDerivAt.comp y hw.hasFDerivAt).clm_apply hX.hasFDerivAt).clm_apply
    (hasFDerivAt_const v y)
  rw [h1]
  refine (congrArg (fun L : V →L[ℝ] ℝ => L u) h2.fderiv).trans ?_
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    Function.comp_apply, twoL_apply, _root_.zero_apply, map_zero]
  ring

/-- **`L_R ω = 0`**: `Dω(R)(u, v) + ω(DR u, v) + ω(u, DR v) = 0`, if `ω(R, ·) = 0` and `dω = 0`. -/
theorem lie_two (hw : DifferentiableAt ℝ w y) (hX : DifferentiableAt ℝ X y)
    (h1 : ∀ᶠ z in 𝓝 y, ∀ v, w z ![X z, v] = 0) (hd : _root_.extDeriv w y = 0) (u v : V) :
    fderiv ℝ w y (X y) ![u, v] + w y ![fderiv ℝ X y u, v] + w y ![u, fderiv ℝ X y v] = 0 := by
  have h2 : ∀ u v, fderiv ℝ w y u ![X y, v] + w y ![fderiv ℝ X y u, v] = 0 := fun u v => by
    rw [← hasFDerivAt_two_field hw hX]
    have : (fun z => w z ![X z, v]) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := h1.mono fun z hz => hz v
    rw [this.fderiv_eq]; simp
  have h3 := extDeriv_two_apply hw (X y) u v
  rw [hd] at h3
  have h4 : (0 : V [⋀^Fin 3]→L[ℝ] ℝ) ![X y, u, v] = 0 := rfl
  have h5 := h2 u v
  have h6 := h2 v u
  rw [two_swap (w y) u (fderiv ℝ X y v)]
  linarith

/-- The solutions of the variational equation preserve `λ`. -/
theorem preserve_one {b : ℝ} {c : ℝ → V} {D : ℝ → V →L[ℝ] V}
    (hc : ∀ t ∈ Icc 0 b, HasDerivWithinAt c (X (c t)) (Icc 0 b) t)
    (hD : ∀ t ∈ Icc 0 b, HasDerivWithinAt D ((fderiv ℝ X (c t)).comp (D t)) (Icc 0 b) t)
    (hl : ∀ t ∈ Icc 0 b, DifferentiableAt ℝ l (c t))
    (h : ∀ t ∈ Icc 0 b, ∀ v, fderiv ℝ l (c t) (X (c t)) ![v] + l (c t) ![fderiv ℝ X (c t) v] = 0)
    {t : ℝ} (ht : t ∈ Icc 0 b) (v : V) : l (c t) ![D t v] = l (c 0) ![D 0 v] := by
  have hd : ∀ s ∈ Icc 0 b, HasDerivWithinAt (fun s => oneL V (l (c s)) (D s v)) 0 (Icc 0 b) s :=
      fun s hs => by
    have h1 := ((oneL V).hasFDerivAt.comp (c s) (hl s hs).hasFDerivAt).comp_hasDerivWithinAt s
      (hc s hs)
    have h2 := h1.clm_apply ((hD s hs).clm_apply (hasDerivWithinAt_const s _ v))
    refine h2.congr_deriv ?_
    have h3 := h s hs (D s v)
    rw [← oneL_apply, ← oneL_apply] at h3
    simpa using h3
  have := constant_of_has_deriv_right_zero (fun s hs => (hd s hs).continuousWithinAt)
    (fun s hs => (hd s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)) t ht
  simpa only [oneL_apply] using this

/-- The solutions of the variational equation preserve `ω`. -/
theorem preserve_two {b : ℝ} {c : ℝ → V} {D : ℝ → V →L[ℝ] V}
    (hc : ∀ t ∈ Icc 0 b, HasDerivWithinAt c (X (c t)) (Icc 0 b) t)
    (hD : ∀ t ∈ Icc 0 b, HasDerivWithinAt D ((fderiv ℝ X (c t)).comp (D t)) (Icc 0 b) t)
    (hw : ∀ t ∈ Icc 0 b, DifferentiableAt ℝ w (c t))
    (h : ∀ t ∈ Icc 0 b, ∀ u v, fderiv ℝ w (c t) (X (c t)) ![u, v] +
      w (c t) ![fderiv ℝ X (c t) u, v] + w (c t) ![u, fderiv ℝ X (c t) v] = 0)
    {t : ℝ} (ht : t ∈ Icc 0 b) (u v : V) : w (c t) ![D t u, D t v] = w (c 0) ![D 0 u, D 0 v] := by
  have hd : ∀ s ∈ Icc 0 b, HasDerivWithinAt (fun s => twoL V (w (c s)) (D s u) (D s v)) 0
      (Icc 0 b) s := fun s hs => by
    have h1 := ((twoL V).hasFDerivAt.comp (c s) (hw s hs).hasFDerivAt).comp_hasDerivWithinAt s
      (hc s hs)
    have h2 := (h1.clm_apply ((hD s hs).clm_apply (hasDerivWithinAt_const s _ u))).clm_apply
      ((hD s hs).clm_apply (hasDerivWithinAt_const s _ v))
    refine h2.congr_deriv ?_
    have h3 := h s hs (D s u) (D s v)
    rw [← twoL_apply, ← twoL_apply, ← twoL_apply] at h3
    simpa using h3
  have := constant_of_has_deriv_right_zero (fun s hs => (hd s hs).continuousWithinAt)
    (fun s hs => (hd s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)) t ht
  simpa only [twoL_apply] using this

end Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ### Charts and integral curves -/

section Curves

/-- The derivative of the chart at `q`. -/
theorem hasMFDerivAt_chart {q p : Q} (hp : p ∈ (chartAt E q).source) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q) p (coframeAt (E := E) q p) := by
  refine ⟨continuousAt_extChartAt' (by rwa [extChartAt_source]), ?_⟩
  have h := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℝ, E)) (x := p) (y := q) (z := p)
    ⟨mem_extChartAt_source p, by rwa [extChartAt_source]⟩
  exact h

/-- The derivative of the inverse of the chart at `q`. -/
theorem hasMFDerivAt_chart_symm {q p : Q} (hp : p ∈ (chartAt E q).source) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q).symm (extChartAt 𝓘(ℝ, E) q p)
      (frameAt (E := E) q p) := by
  have hp' : p ∈ (extChartAt 𝓘(ℝ, E) q).source := by rwa [extChartAt_source]
  refine ⟨continuousAt_extChartAt_symm' hp', ?_⟩
  have h := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℝ, E)) (x := q) (y := p) (z := p)
    ⟨hp', mem_extChartAt_source p⟩
  have e : writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q p)
      (extChartAt 𝓘(ℝ, E) q).symm = extChartAt 𝓘(ℝ, E) p ∘ (extChartAt 𝓘(ℝ, E) q).symm := by
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.comp_id, (extChartAt 𝓘(ℝ, E) q).left_inv hp']
  rw [e]
  exact h

/-- An integral curve of `X`, with plain types. -/
abbrev IsCurveOn (X : VField E Q) (c : ℝ → Q) (s : Set ℝ) : Prop :=
  IsMIntegralCurveOn (I := 𝓘(ℝ, E)) (M := Q) c X s

/-- An integral curve in the chart at `q`. -/
theorem IsCurveOn.hasDerivAt_chart {X : VField E Q} {c : ℝ → Q} {s : Set ℝ} (hc : IsCurveOn X c s)
    {t : ℝ} (hs : s ∈ 𝓝 t) {q : Q} (hq : c t ∈ (chartAt E q).source) :
    HasDerivAt (fun u => extChartAt 𝓘(ℝ, E) q (c u))
      (fieldChart X q (extChartAt 𝓘(ℝ, E) q (c t))) t := by
  have h1 := (hc t (mem_of_mem_nhds hs)).hasMFDerivAt hs
  have h2 := (hasMFDerivAt_chart hq).comp t h1
  have h3 : HasFDerivAt (fun u => extChartAt 𝓘(ℝ, E) q (c u))
      ((coframeAt q (c t)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (X (c t)))) t := h2.hasFDerivAt
  have h4 := h3.hasDerivAt
  rw [fieldChart_at X hq]
  refine h4.congr_deriv ?_
  change coframeAt q (c t) ((1 : ℝ) • X (c t)) = _
  rw [one_smul]

/-- A solution in the chart at `q` gives an integral curve on `Q`. -/
theorem isCurveOn_of_chart {X : VField E Q} {y : ℝ → E} {s : Set ℝ} {q : Q}
    (hy : ∀ t ∈ s, y t ∈ (extChartAt 𝓘(ℝ, E) q).target ∧ HasDerivAt y (fieldChart X q (y t)) t) :
    IsCurveOn X (fun t => (extChartAt 𝓘(ℝ, E) q).symm (y t)) s := fun t ht => by
  obtain ⟨h1, h2⟩ := hy t ht
  set p := (extChartAt 𝓘(ℝ, E) q).symm (y t) with hp
  have hps : p ∈ (chartAt E q).source := by
    rw [← extChartAt_source 𝓘(ℝ, E)]; exact (extChartAt 𝓘(ℝ, E) q).map_target h1
  have h3 := hasMFDerivAt_chart_symm (E := E) hps
  have hyt : extChartAt 𝓘(ℝ, E) q p = y t := (extChartAt 𝓘(ℝ, E) q).right_inv h1
  rw [← hyt] at h2
  rw [fieldChart_at X hps] at h2
  have h4 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) y t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (coframeAt (E := E) q p (X p) : E)) := h2.hasFDerivAt.hasMFDerivAt
  rw [hyt] at h3
  have h5 := HasMFDerivAt.comp t h3 h4
  refine (h5.congr_mfderiv ?_).hasMFDerivWithinAt
  ext
  change frameAt q p ((1 : ℝ) • coframeAt q p (X p)) = (1 : ℝ) • X p
  rw [one_smul, one_smul, frameAt_coframeAt hps]

end Curves

/-! ### Trajectories and the flow -/

section Traj

variable {X : VField E Q}

/-- **A trajectory of `X` leads from `p` to `q` in time `t`** (used for `t ≥ 0`): there is an integral
curve on an open interval containing `[0, t]`. -/
def IsTraj (X : VField E Q) (t : ℝ) (p q : Q) : Prop :=
  ∃ c : ℝ → Q, ∃ ε > 0, c 0 = p ∧ c t = q ∧ IsCurveOn X c (Ioo (-ε) (t + ε))

variable [CompleteSpace E] [T2Space Q]

omit [CompleteSpace E] in
theorem IsTraj.unique (hX : IsSmoothField X) {t : ℝ} (ht : 0 ≤ t) {p q q' : Q}
    (h : IsTraj X t p q) (h' : IsTraj X t p q') : q = q' := by
  obtain ⟨c, ε, hε, h0, h1, hc⟩ := h
  obtain ⟨c', ε', hε', h0', h1', hc'⟩ := h'
  have hm : 0 < min ε ε' := lt_min hε hε'
  have hsub : ∀ δ, min ε ε' ≤ δ → Ioo (-min ε ε') (t + min ε ε') ⊆ Ioo (-δ) (t + δ) := fun δ hδ =>
    Ioo_subset_Ioo (by linarith) (by linarith)
  have := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (I := 𝓘(ℝ, E)) (t₀ := 0)
    (a := -min ε ε') (b := t + min ε ε') ⟨by linarith, by linarith⟩
    (hX.section.of_le (by norm_cast)) (hc.mono (hsub ε (min_le_left _ _)))
    (hc'.mono (hsub ε' (min_le_right _ _))) (h0.trans h0'.symm) (x := t) ⟨by linarith, by linarith⟩
  rw [← h1, ← h1', this]

omit [CompleteSpace E] in
theorem IsTraj.trans (hX : IsSmoothField X) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {p q r : Q}
    (h : IsTraj X s p q) (h' : IsTraj X t q r) : IsTraj X (s + t) p r := by
  obtain ⟨c, ε, hε, h0, h1, hc⟩ := h
  obtain ⟨c', ε', hε', h0', h1', hc'⟩ := h'
  have h2 : IsCurveOn X (fun u => c' (u - s)) (Ioo (s - ε') (s + t + ε')) := by
    have := (isMIntegralCurveOn_comp_sub (I := 𝓘(ℝ, E)) (γ := c') (v := X) (dt := s)
      (s := Ioo (-ε') (t + ε'))).2 hc'
    exact this.mono fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hv := hX.section.of_le (m := 1) (by norm_cast)
  have hmem : s ∈ Ioo (-ε) (s + ε) ∩ Ioo (s - ε') (s + t + ε') :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have he : c s = (fun u => c' (u - s)) s := by simp [h1, h0']
  have h3 := isMIntegralCurveOn_piecewise (I := 𝓘(ℝ, E)) hv hc h2 hmem he
  have h4 := eqOn_piecewise_of_isMIntegralCurveOn_Ioo (I := 𝓘(ℝ, E)) hv hc h2 hmem he
  refine ⟨_, min ε ε', lt_min hε hε', ?_, ?_, h3.mono fun u hu => ?_⟩
  · rw [piecewise, if_pos ⟨by linarith, by linarith⟩, h0]
  · rw [h4 ⟨by linarith, by linarith⟩]
    change c' (s + t - s) = r
    rw [add_sub_cancel_left, h1']
  · have h5 := min_le_left ε ε'
    have h6 := min_le_right ε ε'
    by_cases hu' : u < s + ε
    · exact Or.inl ⟨by linarith [hu.1], hu'⟩
    · exact Or.inr ⟨by linarith, by linarith [hu.2]⟩

omit [CompleteSpace E] [T2Space Q] [IsManifold 𝓘(ℝ, E) ∞ Q] in
/-- A piece of an integral curve. -/
theorem IsCurveOn.isTraj {c : ℝ → Q} {s : Set ℝ} (hs : IsOpen s) (hc : IsCurveOn X c s) {a b : ℝ}
    (hab : a ≤ b) (h : Icc a b ⊆ s) : IsTraj X (b - a) (c a) (c b) := by
  obtain ⟨δ, hδ, hδs⟩ := (isCompact_Icc (a := a) (b := b)).exists_thickening_subset_open hs h
  have h2 := (isMIntegralCurveOn_comp_add (I := 𝓘(ℝ, E)) (γ := c) (v := X) (dt := a) (s := s)).2 hc
  refine ⟨fun u => c (u + a), δ, hδ, by simp, by simp, h2.mono fun u hu => ?_⟩
  refine hδs ?_
  rw [Metric.mem_thickening_iff]
  rcases le_total u 0 with h0 | h0
  · exact ⟨a, ⟨le_rfl, hab⟩, by rw [Real.dist_eq, abs_of_nonpos] <;> linarith [hu.1]⟩
  · rcases le_total u (b - a) with h1 | h1
    · exact ⟨u + a, ⟨by linarith, by linarith⟩, by simpa⟩
    · exact ⟨b, ⟨hab, le_rfl⟩, by rw [Real.dist_eq, abs_of_nonneg] <;> linarith [hu.2]⟩

open Classical in
/-- **The flow of `X` for time `t`**; at points where it is not defined the value is the point
itself. -/
def flowMap (X : VField E Q) (t : ℝ) (p : Q) : Q := if h : ∃ q, IsTraj X t p q then h.choose else p

omit [CompleteSpace E] in
theorem IsTraj.flowMap_eq (hX : IsSmoothField X) {t : ℝ} (ht : 0 ≤ t) {p q : Q}
    (h : IsTraj X t p q) : flowMap X t p = q := by
  have h' : ∃ q, IsTraj X t p q := ⟨q, h⟩
  rw [flowMap, dif_pos h']
  exact h'.choose_spec.unique hX ht h

end Traj

/-! ### The tangent map of the Reeb flow -/

section Germ

variable [FiniteDimensional ℝ E] {n : ℕ} (H : StableHamiltonian E Q n)

/-- `L_R λ = 0` in a chart. -/
theorem lie_one_chart (q : Q) {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) q).target) (v : E) :
    fderiv ℝ (formChart H.lam q) y (fieldChart H.reeb q y) ![v] +
      formChart H.lam q y ![fderiv ℝ (fieldChart H.reeb q) y v] = 0 := by
  have ho := (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) q).mem_nhds hy
  have key : ∀ z ∈ (extChartAt 𝓘(ℝ, E) q).target, ∃ p ∈ (chartAt E q).source,
      extChartAt 𝓘(ℝ, E) q p = z := fun z hz =>
    ⟨(extChartAt 𝓘(ℝ, E) q).symm z, by
      rw [← extChartAt_source 𝓘(ℝ, E)]; exact (extChartAt 𝓘(ℝ, E) q).map_target hz,
      (extChartAt 𝓘(ℝ, E) q).right_inv hz⟩
  refine lie_one (c := 1) ((H.smooth_lam.contDiffAt q hy).differentiableAt (by simp))
    (((H.isSmoothField_reeb q).contDiffAt ho).differentiableAt (by simp)) ?_ (fun v => ?_) v
  · filter_upwards [ho] with z hz
    obtain ⟨p, hp, rfl⟩ := key z hz
    exact (isReebVector_chart hp (H.reeb_spec p)).one
  · rw [← (formChart_dForm H.smooth_lam q hy).self_of_nhds]
    obtain ⟨p, hp, rfl⟩ := key y hy
    rw [chartForm_two_at _ hp, fieldChart_at _ hp, frameAt_coframeAt hp, H.dlam_reeb]

/-- `L_R ω = 0` in a chart. -/
theorem lie_two_chart (q : Q) {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) q).target) (u v : E) :
    fderiv ℝ (formChart H.om q) y (fieldChart H.reeb q y) ![u, v] +
      formChart H.om q y ![fderiv ℝ (fieldChart H.reeb q) y u, v] +
      formChart H.om q y ![u, fderiv ℝ (fieldChart H.reeb q) y v] = 0 := by
  have ho := (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) q).mem_nhds hy
  refine lie_two ((H.smooth_om.contDiffAt q hy).differentiableAt (by simp))
    (((H.isSmoothField_reeb q).contDiffAt ho).differentiableAt (by simp)) ?_ ?_ u v
  · filter_upwards [ho] with z hz v
    have hp : (extChartAt 𝓘(ℝ, E) q).symm z ∈ (chartAt E q).source := by
      rw [← extChartAt_source 𝓘(ℝ, E)]; exact (extChartAt 𝓘(ℝ, E) q).map_target hz
    have := (isReebVector_chart hp (H.reeb_spec _)).ker v
    rwa [(extChartAt 𝓘(ℝ, E) q).right_inv hz] at this
  · rw [← (formChart_dForm H.smooth_om q hy).self_of_nhds, H.closed]
    ext v; rfl

/-- `A : T_pQ → T_qQ` preserves `λ` and `ω`. -/
structure Preserves (p q : Q) (A : E →L[ℝ] E) : Prop where
  lam : ∀ v, H.lam q ![A v] = H.lam p ![v]
  om : ∀ u v, H.om q ![A u, A v] = H.om p ![u, v]

variable {H} in
theorem Preserves.injective {p q : Q} {A : E →L[ℝ] E} (h : Preserves H p q A) : Injective A := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h1 : H.lam p ![v] = 0 := by rw [← h.lam, hv, ← oneL_apply, map_zero]
  refine H.om_nondeg_xi p (H.mem_xi.2 h1) fun u _ => ?_
  rw [← h.om, hv, ← twoL_apply, map_zero]; rfl

/-- **The germ of the Reeb flow for time `t` at `p`**: near `p` the flow `φ_t` is defined, `φ_t(p) = q`,
`φ_t` is differentiable at `p` with derivative `A`, and `A` preserves `λ` and `ω`. -/
structure FlowGerm (t : ℝ) (p q : Q) (A : E →L[ℝ] E) : Prop where
  traj : ∀ᶠ p' in 𝓝 p, IsTraj H.reeb t p' (flowMap H.reeb t p')
  map : flowMap H.reeb t p = q
  deriv : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (flowMap H.reeb t) p A
  preserves : Preserves H p q A

variable [T2Space Q]

variable {H} in
theorem FlowGerm.trans {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {p q r : Q} {A B : E →L[ℝ] E}
    (h : FlowGerm H s p q A) (h' : FlowGerm H t q r B) : FlowGerm H (s + t) p r (B.comp A) := by
  have hX := H.isSmoothField_reeb
  have h1 : ∀ᶠ p' in 𝓝 p, IsTraj H.reeb (s + t) p' (flowMap H.reeb t (flowMap H.reeb s p')) := by
    have hc : Tendsto (flowMap H.reeb s) (𝓝 p) (𝓝 q) := by
      have := h.deriv.continuousAt.tendsto; rwa [h.map] at this
    filter_upwards [h.traj, hc.eventually h'.traj] with p' h1 h2
    exact h1.trans hX hs ht h2
  have h2 : ∀ᶠ p' in 𝓝 p, flowMap H.reeb (s + t) p' = flowMap H.reeb t (flowMap H.reeb s p') :=
    h1.mono fun p' h => h.flowMap_eq hX (add_nonneg hs ht)
  refine ⟨?_, ?_, ?_, ⟨fun v => ?_, fun u v => ?_⟩⟩
  · filter_upwards [h1, h2] with p' h1 h2
    rw [h2]; exact h1
  · rw [h2.self_of_nhds, h.map, h'.map]
  · have h3 := h'.deriv
    rw [← h.map] at h3
    exact (HasMFDerivAt.comp p h3 h.deriv).congr_of_eventuallyEq h2
  · exact (h'.preserves.lam _).trans (h.preserves.lam v)
  · exact (h'.preserves.om _ _).trans (h.preserves.om u v)

omit [T2Space Q] in
variable {H} in
/-- The derivative of the flow is unique. -/
theorem FlowGerm.unique {t : ℝ} {p q q' : Q} {A A' : E →L[ℝ] E} (h : FlowGerm H t p q A)
    (h' : FlowGerm H t p q' A') : A = A' :=
  hasMFDerivAt_unique h.deriv h'.deriv

/-- Along a short piece of a trajectory the flow is differentiable. -/
theorem exists_flowGerm_local {c : ℝ → Q} {s : Set ℝ} (hs : IsOpen s) (hc : IsCurveOn H.reeb c s)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) : ∃ δ > 0, ∀ a ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ b ∈ Ioo (t₀ - δ) (t₀ + δ),
      a ≤ b → ∃ A, FlowGerm H (b - a) (c a) (c b) A := by
  have hX := H.isSmoothField_reeb
  set q := c t₀
  have hcont : ContinuousAt c t₀ := (hc.continuousWithinAt ht₀).continuousAt (hs.mem_nhds ht₀)
  obtain ⟨δ', hδ', hball⟩ := Metric.eventually_nhds_iff.1 ((hs.eventually_mem ht₀).and
    (hcont.eventually ((chartAt E q).open_source.mem_nhds (mem_chart_source E q))))
  refine ⟨δ' / 2, half_pos hδ', fun a ha b hb hab => ?_⟩
  set δ := δ' / 2 with hδdef
  have hδ : 0 < δ := half_pos hδ'
  have hin : ∀ u ∈ Icc (-δ) (b - a + δ), a + u ∈ s ∧ c (a + u) ∈ (chartAt E q).source :=
      fun u hu => by
    refine hball ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.1, hu.2, ha.1, ha.2, hb.1, hb.2]
  let f : E → E := fieldChart H.reeb q
  let U : Set E := (extChartAt 𝓘(ℝ, E) q).target
  have hU : IsOpen U := isOpen_extChartAt_target q
  let y : ℝ → E := fun u => extChartAt 𝓘(ℝ, E) q (c (a + u))
  have hyU : ∀ u ∈ Icc (-δ) (b - a + δ), y u ∈ U := fun u hu => extChartAt_mem_target (hin u hu).2
  have hy : ∀ u ∈ Icc (-δ) (b - a + δ), HasDerivWithinAt y (f (y u)) (Icc (-δ) (b - a + δ)) u :=
    fun u hu => by
      have h1 := hc.hasDerivAt_chart (hs.mem_nhds (hin u hu).1) (hin u hu).2
      exact (h1.comp_const_add a u).hasDerivWithinAt
  have hba : 0 ≤ b - a := sub_nonneg.2 hab
  have hsub : Icc 0 (b - a + δ) ⊆ Icc (-δ) (b - a + δ) := Icc_subset_Icc_left (by linarith)
  have hmem : b - a ∈ Icc 0 (b - a + δ) := ⟨hba, by linarith⟩
  have h0mem : (0 : ℝ) ∈ Icc (-δ) (b - a + δ) := ⟨by linarith, by linarith⟩
  have hf : ContDiffOn ℝ ∞ f U := hX q
  obtain ⟨α, hα, hαc, hαD⟩ := exists_flow_along hU hf (a := -δ) (b := b - a + δ) (by linarith)
    (by linarith) hyU hy
  -- the variational equation
  have hcontA : ContinuousOn (fun u => ContinuousLinearMap.compL ℝ E E E (fderiv ℝ f (y u)))
      (Icc 0 (b - a + δ)) := by
    refine (ContinuousLinearMap.compL ℝ E E E).continuous.comp_continuousOn ?_
    exact (hf.continuousOn_fderiv_of_isOpen hU (by simp)).comp
      (fun u hu => (hy u (hsub hu)).continuousWithinAt.mono hsub) fun u hu => hyU u (hsub hu)
  obtain ⟨D, hD0, hD⟩ := exists_linear_solution (F := E →L[ℝ] E) (b := b - a + δ) (by linarith)
    hcontA (ContinuousLinearMap.id ℝ E)
  have hD' : ∀ u ∈ Icc 0 (b - a + δ),
      HasDerivWithinAt D ((fderiv ℝ f (y u)).comp (D u)) (Icc 0 (b - a + δ)) u := hD
  have hder := hαD D hD0 hD' (b - a) hmem
  have hya : y 0 = extChartAt 𝓘(ℝ, E) q (c a) := by simp only [y, add_zero]
  have hyb : y (b - a) = extChartAt 𝓘(ℝ, E) q (c b) := by simp only [y, add_sub_cancel]
  have has : c a ∈ (chartAt E q).source := by simpa using (hin 0 h0mem).2
  have hbs : c b ∈ (chartAt E q).source := by simpa using (hin _ (hsub hmem)).2
  -- the flow near `c a`
  let θ : Q → Q := fun p => (extChartAt 𝓘(ℝ, E) q).symm (α (extChartAt 𝓘(ℝ, E) q p) (b - a))
  have hθ : ∀ᶠ p in 𝓝 (c a), IsTraj H.reeb (b - a) p (θ p) := by
    have h1 : Tendsto (extChartAt 𝓘(ℝ, E) q) (𝓝 (c a)) (𝓝 (y 0)) := by
      rw [hya]; exact continuousAt_extChartAt' (by rwa [extChartAt_source])
    filter_upwards [h1.eventually hα, (chartAt E q).open_source.mem_nhds has] with p hp hps
    refine ⟨fun u => (extChartAt 𝓘(ℝ, E) q).symm (α (extChartAt 𝓘(ℝ, E) q p) u), δ, hδ, ?_, rfl,
      isCurveOn_of_chart fun u hu => ?_⟩
    · change (extChartAt 𝓘(ℝ, E) q).symm (α (extChartAt 𝓘(ℝ, E) q p) 0) = p
      rw [hp.1, symm_extChartAt hps]
    · have h2 := hp.2 u ⟨hu.1.le, hu.2.le⟩
      exact ⟨h2.1, h2.2.hasDerivAt (Icc_mem_nhds hu.1 hu.2)⟩
  have hfl : ∀ᶠ p in 𝓝 (c a), flowMap H.reeb (b - a) p = θ p :=
    hθ.mono fun p hp => hp.flowMap_eq hX hba
  have hθa : θ (c a) = c b := by
    change (extChartAt 𝓘(ℝ, E) q).symm (α (extChartAt 𝓘(ℝ, E) q (c a)) (b - a)) = c b
    rw [← hya, hαc _ (hsub hmem), hyb, symm_extChartAt hbs]
  refine ⟨(frameAt q (c b)).comp ((D (b - a)).comp (coframeAt q (c a))), ?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · filter_upwards [hθ, hfl] with p h1 h2
    rw [h2]; exact h1
  · rw [hfl.self_of_nhds, hθa]
  · refine HasMFDerivAt.congr_of_eventuallyEq ?_ hfl
    have h1 := hasMFDerivAt_chart (E := E) has
    have h2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x => α x (b - a)) (extChartAt 𝓘(ℝ, E) q (c a))
        (D (b - a)) := by rw [← hya]; exact hder.hasMFDerivAt
    have h3 := hasMFDerivAt_chart_symm (E := E) hbs
    have h4 : α (extChartAt 𝓘(ℝ, E) q (c a)) (b - a) = extChartAt 𝓘(ℝ, E) q (c b) := by
      rw [← hya, hαc _ (hsub hmem), hyb]
    rw [← h4] at h3
    exact HasMFDerivAt.comp (c a) h3 (HasMFDerivAt.comp (c a) h2 h1)
  · intro v
    have h1 := preserve_one (l := formChart H.lam q) (X := f)
      (fun u hu => (hy u (hsub hu)).mono hsub) hD'
      (fun u hu => (H.smooth_lam.contDiffAt q (hyU u (hsub hu))).differentiableAt (by simp))
      (fun u hu v => lie_one_chart H q (hyU u (hsub hu)) v) hmem (coframeAt q (c a) v)
    rw [hya, hyb, hD0, chartForm_one_at _ hbs, chartForm_one_at _ has] at h1
    refine h1.trans ?_
    change H.lam (c a) ![frameAt q (c a) (coframeAt q (c a) v)] = _
    rw [frameAt_coframeAt has]
  · intro u v
    have h1 := preserve_two (w := formChart H.om q) (X := f)
      (fun u hu => (hy u (hsub hu)).mono hsub) hD'
      (fun u hu => (H.smooth_om.contDiffAt q (hyU u (hsub hu))).differentiableAt (by simp))
      (fun s hs u v => lie_two_chart H q (hyU s (hsub hs)) u v) hmem (coframeAt q (c a) u)
      (coframeAt q (c a) v)
    rw [hya, hyb, hD0, chartForm_two_at _ hbs, chartForm_two_at _ has] at h1
    refine h1.trans ?_
    change H.om (c a) ![frameAt q (c a) (coframeAt q (c a) u),
      frameAt q (c a) (coframeAt q (c a) v)] = _
    rw [frameAt_coframeAt has, frameAt_coframeAt has]

/-- **The Reeb flow is differentiable along every trajectory, and its tangent map preserves `λ` and
`ω`.** -/
theorem exists_flowGerm {c : ℝ → Q} {s : Set ℝ} (hs : IsOpen s) (hc : IsCurveOn H.reeb c s) {a b : ℝ}
    (hab : a ≤ b) (h : Icc a b ⊆ s) : ∃ A, FlowGerm H (b - a) (c a) (c b) A := by
  have hloc := fun t : Icc a b => exists_flowGerm_local H hs hc (h t.2)
  choose δ hδ hloc using hloc
  obtain ⟨τ, hτ0, hτm, ⟨N, hN⟩, hτ⟩ := exists_monotone_Icc_subset_open_cover_Icc hab
    (c := fun i : Icc a b => Subtype.val ⁻¹' Ioo ((i : ℝ) - δ i) (i + δ i))
    (fun i => isOpen_Ioo.preimage continuous_subtype_val)
    (fun x _ => mem_iUnion.2 ⟨x, by constructor <;> simp [hδ x]⟩)
  have key : ∀ m, ∃ A, FlowGerm H ((τ m : ℝ) - a) (c a) (c (τ m)) A := by
    have hstep : ∀ m, ∃ A, FlowGerm H ((τ (m + 1) : ℝ) - τ m) (c (τ m)) (c (τ (m + 1))) A :=
        fun m => by
      obtain ⟨i, hi⟩ := hτ m
      have hle := hτm (Nat.le_succ m)
      exact hloc i _ (hi ⟨le_rfl, hle⟩) _ (hi ⟨hle, le_rfl⟩) hle
    intro m
    induction m with
    | zero =>
      obtain ⟨A, hA⟩ := hloc ⟨a, left_mem_Icc.2 hab⟩ a (by constructor <;> simp [hδ]) a
        (by constructor <;> simp [hδ]) le_rfl
      rw [hτ0]
      exact ⟨A, hA⟩
    | succ m ih =>
      obtain ⟨A, hA⟩ := ih
      obtain ⟨B, hB⟩ := hstep m
      have h1 := hA.trans (sub_nonneg.2 (τ m).2.1) (sub_nonneg.2 (hτm (Nat.le_succ m))) hB
      refine ⟨B.comp A, ?_⟩
      have e : ((τ m : ℝ) - a) + ((τ (m + 1) : ℝ) - τ m) = (τ (m + 1) : ℝ) - a := by ring
      rwa [e] at h1
  obtain ⟨A, hA⟩ := key N
  rw [hN N le_rfl] at hA
  exact ⟨A, hA⟩

end Germ

end SFT
