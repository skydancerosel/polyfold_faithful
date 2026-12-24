import SFT.SmoothFlow
import SFT.SpecialCoordinates

/-!
# The tube along a trajectory of the Reeb vector field

For the existence of special coordinates (Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*,
Lemma 18.13).  Let `c : ℝ → Q` be a trajectory of the Reeb field `R` and `A : F → ξ_{c(0)}` a linear map.  The tube is
`Ψ(t, v) = φ_{τ t}(σ(v))`, where `φ` is the flow of `R` and `σ : F → Q` a map with `σ(0) = c(0)`, `Tσ(0) = A`.

## Main results

* `tube_good`: `Ψ` is smooth near `ℝ × {0}`; `tube_axis`: `Ψ(t, 0) = c(τ t)`; `tubeD_time`: `TΨ(1, 0) = τ R`.
* `tubeL_mem_xi`, `om_tubeL`: `L(t) = TΨ(t, 0)|_F` maps to `ξ` and `ω(L(t) u, L(t) v) = ω(A u, A v)`.
* `exists_monodromy`: if `c(τ) = c(0)` then `L(t + 1) = L(t) M` for a linear map `M` of `F`.
* `contDiff_tubeJ`: the path `J_t = L(t)⁻¹ J L(t)` is smooth.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module
open scoped Manifold RealInnerProductSpace

/-- Smoothness `C^∞`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

noncomputable section

namespace SFT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {n : ℕ} (H : StableHamiltonian E Q n)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The slice `σ(v) = χ⁻¹(χ(p) + A v)`, `χ` the chart at `p`. -/
def slice (p : Q) (A : F →L[ℝ] E) (v : F) : Q :=
  (extChartAt 𝓘(ℝ, E) p).symm (extChartAt 𝓘(ℝ, E) p p + A v)

omit [FiniteDimensional ℝ E] [T2Space Q] [FiniteDimensional ℝ F] in
theorem slice_zero (p : Q) (A : F →L[ℝ] E) : slice p A 0 = p := by
  rw [slice, map_zero, add_zero]; exact symm_extChartAt (mem_chart_source E p)

omit [FiniteDimensional ℝ E] [T2Space Q] [FiniteDimensional ℝ F] in
theorem slice_smooth (p : Q) (A : F →L[ℝ] E) :
    ∀ᶠ v in 𝓝 (0 : F), ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ (slice p A) v := by
  have h1 : ContDiff ℝ ∞ fun v : F => extChartAt 𝓘(ℝ, E) p p + A v := contDiff_const.add A.contDiff
  have h2 : ∀ᶠ v in 𝓝 (0 : F), extChartAt 𝓘(ℝ, E) p p + A v ∈ (extChartAt 𝓘(ℝ, E) p).target := by
    refine h1.continuous.continuousAt.eventually ((isOpen_extChartAt_target p).mem_nhds ?_)
    change _ + A 0 ∈ _
    rw [map_zero, add_zero]; exact mem_extChartAt_target p
  filter_upwards [h2] with v hv
  exact ((contMDiffOn_extChartAt_symm p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds hv)).comp v
    h1.contMDiff.contMDiffAt

omit [FiniteDimensional ℝ E] [T2Space Q] [FiniteDimensional ℝ F] in
theorem hasMFDerivAt_slice (p : Q) (A : F →L[ℝ] E) :
    HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, E) (slice p A) 0 A := by
  have h1 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (extChartAt 𝓘(ℝ, E) p p)
      (frameAt (E := E) p p : E →L[ℝ] E) := hasMFDerivAt_chart_symm (E := E) (mem_chart_source E p)
  have h2 : HasFDerivAt (fun v : F => extChartAt 𝓘(ℝ, E) p p + A v) A 0 := A.hasFDerivAt.const_add _
  have e : extChartAt 𝓘(ℝ, E) p p = extChartAt 𝓘(ℝ, E) p p + A 0 := by rw [map_zero, add_zero]
  have h3 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (extChartAt 𝓘(ℝ, E) p p + A 0)
      (ContinuousLinearMap.id ℝ E : E →L[ℝ] E) := by
    rw [← e]
    exact h1.congr_mfderiv (ContinuousLinearMap.ext fun v => tangentCoordChange_self (mem_extChartAt_source p))
  exact HasMFDerivAt.comp (0 : F) h3 h2.hasMFDerivAt

/-- **The tube** `Ψ(t, v) = φ_{τ t}(σ(v))`. -/
def tube (τ : ℝ) (p : Q) (A : F →L[ℝ] E) (y : ℝ × F) : Q := fl H.reeb (τ * y.1, slice p A y.2)

/-- `TΨ`. -/
def tubeD (τ : ℝ) (p : Q) (A : F →L[ℝ] E) (y : ℝ × F) : ℝ × F →L[ℝ] E :=
  mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) (tube H τ p A) y

/-- `L(t) = TΨ(t, 0)|_F`. -/
def tubeL (τ : ℝ) (p : Q) (A : F →L[ℝ] E) (t : ℝ) : F →L[ℝ] E :=
  (tubeD H τ p A (t, 0)).comp (ContinuousLinearMap.inr ℝ ℝ F)

variable {H} {c : ℝ → Q} (hc : IsCurveOn H.reeb c univ) (τ : ℝ) (A : F →L[ℝ] E)

include hc

theorem tube_good (t : ℝ) : ∀ᶠ y in 𝓝 (t, (0 : F)),
    ContMDiffAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) ∞ (tube H τ (c 0) A) y ∧
      Joins H.reeb (τ * y.1) (slice (c 0) A y.2) (tube H τ (c 0) A y) := by
  let m : ℝ × F → ℝ × Q := fun y => (τ * y.1, slice (c 0) A y.2)
  have hsnd : ContMDiff 𝓘(ℝ, ℝ × F) 𝓘(ℝ, F) ∞ (Prod.snd : ℝ × F → F) := contDiff_snd.contMDiff
  have hfst : ContMDiff 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ) ∞ (fun y : ℝ × F => τ * y.1) :=
    (contDiff_const.mul contDiff_fst).contMDiff
  have h1 : ∀ y : ℝ × F, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ (slice (c 0) A) y.2 →
      ContMDiffAt 𝓘(ℝ, ℝ × F) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ m y := fun y hy =>
    hfst.contMDiffAt.prodMk (ContMDiffAt.comp (I' := 𝓘(ℝ, F)) (g := slice (c 0) A) (f := Prod.snd) y hy
      hsnd.contMDiffAt)
  have h2 : ∀ᶠ y in 𝓝 (t, (0 : F)), ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ (slice (c 0) A) y.2 :=
    continuousAt_snd.eventually (slice_smooth (c 0) A)
  have h3 : Tendsto m (𝓝 (t, 0)) (𝓝 (τ * t, c 0)) := by
    have := (h1 (t, 0) h2.self_of_nhds).continuousAt.tendsto
    rwa [show m (t, 0) = (τ * t, c 0) from Prod.ext rfl (slice_zero _ _)] at this
  filter_upwards [h2, h3.eventually (fl_good H.isSmoothField_reeb hc (τ * t))] with y a1 a2
  exact ⟨a2.2.comp y (h1 y a1), a2.1⟩

theorem tube_smooth (t : ℝ) : ContMDiffAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) ∞ (tube H τ (c 0) A) (t, 0) :=
  (tube_good hc τ A t).self_of_nhds.1

theorem tube_axis (t : ℝ) : tube H τ (c 0) A (t, 0) = c (τ * t) := by
  rw [tube, slice_zero, fl_curve H.isSmoothField_reeb hc, zero_add]

theorem tube_hasMFDerivAt {y : ℝ × F}
    (hy : ContMDiffAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) ∞ (tube H τ (c 0) A) y) :
    HasMFDerivAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) (tube H τ (c 0) A) y (tubeD H τ (c 0) A y) :=
  (hy.mdifferentiableAt (by simp)).hasMFDerivAt

/-- `TΨ(1, 0) = τ R`. -/
theorem tubeD_time (t : ℝ) : ∀ᶠ y in 𝓝 (t, (0 : F)),
    tubeD H τ (c 0) A y (1, 0) = τ • H.reeb (tube H τ (c 0) A y) := by
  filter_upwards [tube_good hc τ A t] with y hy
  have h1 := hy.2.hasMFDerivAt H.isSmoothField_reeb
  have h2 : HasFDerivAt (fun s : ℝ => τ * s) (τ • ContinuousLinearMap.id ℝ ℝ) y.1 :=
    (hasFDerivAt_id y.1).const_mul τ
  have h3 := HasMFDerivAt.comp y.1 h1 h2.hasMFDerivAt
  have h4 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × F) (fun s : ℝ => (s, y.2)) y.1
      ((ContinuousLinearMap.id ℝ ℝ).prod 0) :=
    ((hasFDerivAt_id y.1).prodMk (hasFDerivAt_const y.2 y.1)).hasMFDerivAt
  have h5 := HasMFDerivAt.comp y.1 (tube_hasMFDerivAt hc τ A hy.1) h4
  have h6 := congrArg (fun L : ℝ →L[ℝ] E => L 1) (hasMFDerivAt_unique h5 h3)
  refine h6.trans ?_
  change (τ • (1 : ℝ)) • H.reeb (tube H τ (c 0) A y) = _
  rw [smul_eq_mul, mul_one]

/-! ### The forms along the axis -/

omit [T2Space Q] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] hc in
theorem two_smul_reeb {w : Form E Q 2} {q : Q} (h : ∀ v, w q ![H.reeb q, v] = 0) (v : E) :
    w q ![τ • H.reeb q, v] = 0 := by
  rw [← twoL_apply, map_smul, _root_.smul_apply, twoL_apply, h, smul_zero]

/-- Along the axis the pulled-back forms are constant. -/
theorem tube_form_const {k : ℕ} {η : Form E Q (k + 1)} (hη : IsSmoothForm η) (v : Fin (k + 1) → ℝ × F)
    (h1 : ∀ s : ℝ, fderiv ℝ (pullV (tube H τ (c 0) A) η) (s, 0) (1, 0) v = 0) (t : ℝ) :
    pullV (tube H τ (c 0) A) η (t, 0) v = pullV (tube H τ (c 0) A) η (0, 0) v := by
  have h2 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => pullV (tube H τ (c 0) A) η (s, 0) v) 0 s := fun s => by
    have a1 := ((contDiffAt_pullV hη (tube_smooth hc τ A s)).differentiableAt (by simp)).hasFDerivAt
    have a2 : HasDerivAt (fun s : ℝ => (s, (0 : F))) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s 0)
    have a3 := a1.comp_hasDerivAt s a2
    have a4 := (ContinuousAlternatingMap.apply ℝ (ℝ × F) ℝ v).hasFDerivAt.comp_hasDerivAt s a3
    exact a4.congr_deriv (h1 s)
  exact is_const_of_deriv_eq_zero (fun s => (h2 s).differentiableAt) (fun s => (h2 s).deriv) t 0

theorem lam_tube_const (v : F) (t : ℝ) : H.lam (c (τ * t)) ![tubeL H τ (c 0) A t v] =
    H.lam (c 0) ![tubeL H τ (c 0) A 0 v] := by
  have h1 := tube_form_const hc τ A H.smooth_lam ![((0 : ℝ), v)] (fun s => ?_) t
  · rw [pullV_one, pullV_one, tube_axis hc, tube_axis hc, mul_zero] at h1; exact h1
  · have hs := tube_smooth hc τ A s
    have hd := (contDiffAt_pullV H.smooth_lam hs).differentiableAt (by simp)
    have a1 := extDeriv_one_apply hd ((1 : ℝ), (0 : F)) (0, v)
    rw [extDeriv_pullV H.smooth_lam hs, pullV_two] at a1
    have a2 : (mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) (tube H τ (c 0) A) (s, 0) ((1 : ℝ), (0 : F)) : E) =
        τ • H.reeb (tube H τ (c 0) A (s, 0)) := (tubeD_time hc τ A s).self_of_nhds
    have a0 : dForm H.lam (tube H τ (c 0) A (s, 0)) ![(mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) (tube H τ (c 0) A) (s, 0)
        ((1 : ℝ), (0 : F)) : E), (mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) (tube H τ (c 0) A) (s, 0) ((0 : ℝ), v) : E)] = 0 := by
      rw [a2]; exact two_smul_reeb τ (H.dlam_reeb _) _
    replace a1 := a0.symm.trans a1
    have a3 : fderiv ℝ (pullV (tube H τ (c 0) A) H.lam) (s, 0) (0, v) ![((1 : ℝ), (0 : F))] = 0 := by
      rw [← fderiv_form_apply hd]
      have : (fun y => pullV (tube H τ (c 0) A) H.lam y ![((1 : ℝ), (0 : F))]) =ᶠ[𝓝 (s, 0)] fun _ => τ := by
        filter_upwards [tubeD_time hc τ A s] with y hy
        rw [pullV_one]
        change H.lam _ ![tubeD H τ (c 0) A y (1, 0)] = τ
        rw [hy, H.lam_smul, H.lam_reeb, mul_one]
      rw [this.fderiv_eq]; simp
    rw [a3, sub_zero] at a1
    exact a1.symm

theorem om_tube_const (u v : F) (t : ℝ) :
    H.om (c (τ * t)) ![tubeL H τ (c 0) A t u, tubeL H τ (c 0) A t v] =
      H.om (c 0) ![tubeL H τ (c 0) A 0 u, tubeL H τ (c 0) A 0 v] := by
  have h1 := tube_form_const hc τ A H.smooth_om ![((0 : ℝ), u), (0, v)] (fun s => ?_) t
  · rw [pullV_two, pullV_two, tube_axis hc, tube_axis hc, mul_zero] at h1; exact h1
  · have hs := tube_smooth hc τ A s
    have hd := (contDiffAt_pullV H.smooth_om hs).differentiableAt (by simp)
    have a1 := extDeriv_two_apply hd ((1 : ℝ), (0 : F)) (0, u) (0, v)
    rw [extDeriv_pullV H.smooth_om hs, H.closed] at a1
    have a3 : ∀ x w : ℝ × F, fderiv ℝ (pullV (tube H τ (c 0) A) H.om) (s, 0) x ![((1 : ℝ), (0 : F)), w] = 0 :=
        fun x w => by
      rw [← fderiv_form_apply hd]
      have : (fun y => pullV (tube H τ (c 0) A) H.om y ![((1 : ℝ), (0 : F)), w]) =ᶠ[𝓝 (s, 0)] fun _ => 0 := by
        filter_upwards [tubeD_time hc τ A s] with y hy
        rw [pullV_two]
        change H.om _ ![tubeD H τ (c 0) A y (1, 0), tubeD H τ (c 0) A y w] = 0
        rw [hy]; exact two_smul_reeb τ (H.om_reeb _) _
      rw [this.fderiv_eq]; simp
    rw [a3, a3, sub_zero, add_zero] at a1
    exact a1.symm

/-! ### The frames `L(t)` and the monodromy -/

/-- `L(t) = Tφ_{τ t} ∘ A`. -/
theorem tubeL_eq (t : ℝ) (v : F) : tubeL H τ (c 0) A t v =
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun p => fl H.reeb (τ * t, p)) (c 0) (A v) : E) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun p => fl H.reeb (τ * t, p)) (c 0) := by
    have := (fl_good H.isSmoothField_reeb hc (τ * t)).self_of_nhds.2
    exact (this.comp (c 0) ((contMDiff_const.prodMk contMDiff_id).contMDiffAt (x := c 0))).mdifferentiableAt
      (by simp)
  have h2 := h1.hasMFDerivAt
  rw [← slice_zero (c 0) A] at h2
  have h3 := HasMFDerivAt.comp (0 : F) h2 (hasMFDerivAt_slice (c 0) A)
  have h4 : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ × F) (fun v : F => (t, v)) 0 (ContinuousLinearMap.inr ℝ ℝ F) :=
    ((hasFDerivAt_const t (0 : F)).prodMk (hasFDerivAt_id (0 : F))).hasMFDerivAt
  have h5 := HasMFDerivAt.comp (0 : F) (tube_hasMFDerivAt hc τ A (tube_smooth hc τ A t)) h4
  have h6 := congrArg (fun L : F →L[ℝ] E => L v) (hasMFDerivAt_unique h5 h3)
  refine h6.trans ?_
  rw [slice_zero]; rfl

theorem tubeL_zero (v : F) : tubeL H τ (c 0) A 0 v = A v := by
  have h1 : (tube H τ (c 0) A ∘ fun v : F => ((0 : ℝ), v)) =ᶠ[𝓝 0] slice (c 0) A := by
    have h2 : Tendsto (fun v : F => ((0 : ℝ), v)) (𝓝 0) (𝓝 (0, 0)) :=
      (Continuous.prodMk_right (0 : ℝ)).continuousAt
    filter_upwards [h2.eventually (tube_good hc τ A 0)] with v hv
    obtain ⟨-, e, a, b, h0, h1, -, -, h2, h3⟩ := hv
    simp only [mul_zero] at h3
    exact h3.symm.trans h2
  have h4 : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ × F) (fun v : F => ((0 : ℝ), v)) 0 (ContinuousLinearMap.inr ℝ ℝ F) :=
    ((hasFDerivAt_const (0 : ℝ) (0 : F)).prodMk (hasFDerivAt_id (0 : F))).hasMFDerivAt
  have h5 := HasMFDerivAt.comp (0 : F) (tube_hasMFDerivAt hc τ A (tube_smooth hc τ A 0)) h4
  have h6 := h5.congr_of_eventuallyEq h1.symm
  exact congrArg (fun L : F →L[ℝ] E => L v) (hasMFDerivAt_unique h6 (hasMFDerivAt_slice (c 0) A))

/-- `L(t)` maps to `ξ`. -/
theorem tubeL_mem_xi (hA : ∀ v, A v ∈ H.xi (c 0)) (t : ℝ) (v : F) :
    tubeL H τ (c 0) A t v ∈ H.xi (c (τ * t)) := by
  rw [H.mem_xi, lam_tube_const hc, tubeL_zero hc]; exact H.mem_xi.1 (hA v)

/-- `L(t)` is symplectic. -/
theorem om_tubeL (t : ℝ) (u v : F) :
    H.om (c (τ * t)) ![tubeL H τ (c 0) A t u, tubeL H τ (c 0) A t v] = H.om (c 0) ![A u, A v] := by
  rw [om_tube_const hc, tubeL_zero hc, tubeL_zero hc]

/-- **The monodromy**: `L(t + 1) = L(t) M` if `c(τ) = c(0)` and `A` is onto `ξ`. -/
theorem exists_monodromy (hτ : c τ = c 0) (hA : ∀ v, A v ∈ H.xi (c 0)) (hA' : ∀ w ∈ H.xi (c 0), ∃ v, A v = w)
    (hAi : Injective A) : ∃ M : F →L[ℝ] F, (∀ v, A (M v) = tubeL H τ (c 0) A 1 v) ∧
      ∀ t v, tubeL H τ (c 0) A (t + 1) v = tubeL H τ (c 0) A t (M v) := by
  have hX := H.isSmoothField_reeb
  have h1 : ∀ v, tubeL H τ (c 0) A 1 v ∈ H.xi (c 0) := fun v => by
    have := tubeL_mem_xi hc τ A hA 1 v
    rwa [mul_one, hτ] at this
  let e : F ≃ₗ[ℝ] H.xi (c 0) := LinearEquiv.ofBijective (LinearMap.codRestrict _ A.toLinearMap hA)
    ⟨fun u v h => hAi (congrArg Subtype.val h), fun w => by
      obtain ⟨v, hv⟩ := hA' w.1 w.2; exact ⟨v, Subtype.ext hv⟩⟩
  let M : F →ₗ[ℝ] F := e.symm.toLinearMap ∘ₗ LinearMap.codRestrict _ (tubeL H τ (c 0) A 1).toLinearMap h1
  have hM : ∀ v, A (M v) = tubeL H τ (c 0) A 1 v := fun v =>
    congrArg Subtype.val (e.apply_symm_apply ⟨tubeL H τ (c 0) A 1 v, h1 v⟩)
  refine ⟨LinearMap.toContinuousLinearMap M, hM, fun t v => ?_⟩
  change _ = tubeL H τ (c 0) A t (M v)
  rw [tubeL_eq hc, tubeL_eq hc τ A t, hM, tubeL_eq hc]
  have hsm : ∀ s : ℝ, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun p => fl H.reeb (s, p)) (c 0) := fun s => by
    have := (fl_good hX hc s).self_of_nhds.2
    exact (this.comp (c 0) ((contMDiff_const.prodMk contMDiff_id).contMDiffAt (x := c 0))).mdifferentiableAt
      (by simp)
  have hslice : ∀ s : ℝ, Tendsto (fun p : Q => (s, p)) (𝓝 (c 0)) (𝓝 (s, c 0)) := fun s =>
    (Continuous.prodMk_right s).continuousAt
  have hfix : fl H.reeb (τ * 1, c 0) = c 0 := by rw [fl_curve hX hc, zero_add, mul_one, hτ]
  have h2 : (fun p => fl H.reeb (τ * (t + 1), p)) =ᶠ[𝓝 (c 0)]
      (fun p => fl H.reeb (τ * t, p)) ∘ fun p => fl H.reeb (τ * 1, p) := by
    have h3 := (hsm (τ * 1)).continuousAt.tendsto
    rw [hfix] at h3
    filter_upwards [(hslice (τ * 1)).eventually (fl_good hX hc _),
      h3.eventually ((hslice (τ * t)).eventually (fl_good hX hc _))] with p a1 a2
    have a3 := (a1.1.trans hX a2.1).fl_eq hX
    rwa [show τ * 1 + τ * t = τ * (t + 1) by ring] at a3
  have h4 := (hsm (τ * t)).hasMFDerivAt
  rw [← hfix] at h4
  have h5 := (HasMFDerivAt.comp (c 0) h4 (hsm (τ * 1)).hasMFDerivAt).congr_of_eventuallyEq h2
  have h6 := congrArg (fun L : E →L[ℝ] E => L (A v)) (hasMFDerivAt_unique (hsm (τ * (t + 1))).hasMFDerivAt h5)
  refine h6.trans ?_
  rw [hfix]; rfl

omit hc in
variable (H) in
theorem finrank_xi (q : Q) : finrank ℝ (H.xi q) = 2 * (n - 1) := by
  have h1 := Submodule.finrank_add_eq_of_isCompl (H.isCompl_reeb_xi q)
  have h2 : H.reeb q ≠ 0 := fun h => by
    have := H.lam_reeb q
    rw [h, ← oneL_apply, map_zero] at this
    exact zero_ne_one this
  rw [finrank_span_singleton h2, H.dim'] at h1
  omega

section Frame

variable (hτ : τ ≠ 0) (hA : ∀ v, A v ∈ H.xi (c 0)) (hA' : ∀ w ∈ H.xi (c 0), ∃ v, A v = w) (hAi : Injective A)

include hA hA' hAi

theorem tubeL_injective (t : ℝ) : Injective (tubeL H τ (c 0) A t) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  refine (injective_iff_map_eq_zero A).1 hAi v (H.om_nondeg_xi _ (hA v) fun w hw => ?_)
  obtain ⟨u, rfl⟩ := hA' w hw
  rw [← om_tubeL hc τ A t, hv, ← twoL_apply, map_zero]; rfl

omit hc in
theorem finrank_frame : finrank ℝ F = 2 * (n - 1) := by
  let e : F ≃ₗ[ℝ] H.xi (c 0) := LinearEquiv.ofBijective (LinearMap.codRestrict _ A.toLinearMap hA)
    ⟨fun u v h => hAi (congrArg Subtype.val h), fun w => by
      obtain ⟨v, hv⟩ := hA' w.1 w.2; exact ⟨v, Subtype.ext hv⟩⟩
  rw [e.finrank_eq, finrank_xi]

theorem exists_tubeL (t : ℝ) {w : E} (hw : w ∈ H.xi (c (τ * t))) : ∃ v, tubeL H τ (c 0) A t v = w := by
  let f : F →ₗ[ℝ] H.xi (c (τ * t)) :=
    LinearMap.codRestrict _ (tubeL H τ (c 0) A t).toLinearMap (tubeL_mem_xi hc τ A hA t)
  have hf : Injective f := fun u v h => tubeL_injective hc τ A hA hA' hAi t (congrArg Subtype.val h)
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_xi, finrank_frame A hA hA' hAi])).1 hf
  obtain ⟨v, hv⟩ := hs ⟨w, hw⟩
  exact ⟨v, congrArg Subtype.val hv⟩

omit hA hA' hAi in
theorem tubeD_apply (t : ℝ) (y : ℝ × F) : tubeD H τ (c 0) A (t, 0) y =
    (y.1 * τ) • H.reeb (c (τ * t)) + tubeL H τ (c 0) A t y.2 := by
  have h1 : tubeD H τ (c 0) A (t, 0) (1, 0) = τ • H.reeb (tube H τ (c 0) A (t, 0)) :=
    (tubeD_time hc τ A t).self_of_nhds
  rw [tube_axis hc] at h1
  have e : y = y.1 • ((1 : ℝ), (0 : F)) + (0, y.2) := by simp
  conv_lhs => rw [e, map_add, map_smul, h1, smul_smul]
  rfl

include hτ

/-- `TΨ(t, 0)` is an isomorphism. -/
theorem tubeD_bijective (t : ℝ) : Bijective (tubeD H τ (c 0) A (t, 0)) := by
  have hinj : Injective (tubeD H τ (c 0) A (t, 0)) := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    rw [tubeD_apply hc] at hy
    have h1 : H.lam (c (τ * t)) ![(y.1 * τ) • H.reeb (c (τ * t)) + tubeL H τ (c 0) A t y.2] = 0 := by
      rw [hy, ← oneL_apply, map_zero]
    rw [H.lam_add, H.lam_smul, H.lam_reeb, H.mem_xi.1 (tubeL_mem_xi hc τ A hA t y.2), mul_one, add_zero] at h1
    have h2 := (mul_eq_zero.1 h1).resolve_right hτ
    rw [h2, zero_mul, zero_smul, zero_add] at hy
    exact Prod.ext h2 ((injective_iff_map_eq_zero _).1 (tubeL_injective hc τ A hA hA' hAi t) _ hy)
  refine ⟨hinj, ?_⟩
  have hd : finrank ℝ (ℝ × F) = finrank ℝ E := by
    rw [finrank_prod, finrank_self, finrank_frame A hA hA' hAi, H.dim', add_comm]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (tubeD H τ (c 0) A (t, 0)).toLinearMap)
    hd).1 hinj

end Frame

/-! ### The path of complex structures -/

omit [T2Space Q] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] hc
  [FiniteDimensional ℝ E] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem inverse_apply_self {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : V →L[ℝ] W} (hf : Bijective f) (v : V) :
    f.inverse (f v) = v := by
  have hW : FiniteDimensional ℝ W := Module.Finite.of_surjective f.toLinearMap hf.2
  let e : V ≃L[ℝ] W := (LinearEquiv.ofBijective f.toLinearMap hf).toContinuousLinearEquiv
  have he : (e : V →L[ℝ] W) = f := ContinuousLinearMap.ext fun _ => rfl
  rw [← he, ContinuousLinearMap.inverse_equiv]; exact e.symm_apply_apply v

/-- **The path `J_t = L(t)⁻¹ J L(t)`** of complex structures on `F`. -/
def tubeJ (J : H.CompatibleJ) (t : ℝ) : F →L[ℝ] F :=
  (ContinuousLinearMap.snd ℝ ℝ F).comp ((tubeD H τ (c 0) A (t, 0)).inverse.comp
    ((J.J (tube H τ (c 0) A (t, 0))).comp (tubeL H τ (c 0) A t)))

section Frame

variable (hτ : τ ≠ 0) (hA : ∀ v, A v ∈ H.xi (c 0)) (hA' : ∀ w ∈ H.xi (c 0), ∃ v, A v = w) (hAi : Injective A)

include hA hA' hAi hτ

theorem tubeL_tubeJ (J : H.CompatibleJ) (t : ℝ) (v : F) :
    tubeL H τ (c 0) A t (tubeJ (c := c) τ A J t v) = J.J (c (τ * t)) (tubeL H τ (c 0) A t v) := by
  obtain ⟨w, hw⟩ := exists_tubeL hc τ A hA hA' hAi t (J.mem_xi (c (τ * t)) (tubeL H τ (c 0) A t v))
  have h1 : tubeJ (c := c) τ A J t v = w := by
    change ((tubeD H τ (c 0) A (t, 0)).inverse (J.J (tube H τ (c 0) A (t, 0)) (tubeL H τ (c 0) A t v))).2 = w
    rw [tube_axis hc, ← hw]
    change ((tubeD H τ (c 0) A (t, 0)).inverse (tubeD H τ (c 0) A (t, 0) (0, w))).2 = w
    rw [inverse_apply_self (tubeD_bijective hc τ A hτ hA hA' hAi t)]
  rw [h1, hw]

theorem contDiff_tubeJ (J : H.CompatibleJ) : ContDiff ℝ ∞ (tubeJ (c := c) τ A J) := by
  rw [contDiff_iff_contDiffAt]
  intro t₀
  set Ψ := tube H τ (c 0) A
  set q₀ := Ψ (t₀, 0) with hq₀
  let G : ℝ × F → E := fun y => extChartAt 𝓘(ℝ, E) q₀ (Ψ y)
  have hΨ : ContMDiffAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) ∞ Ψ (t₀, 0) := tube_smooth hc τ A t₀
  have hG : ContDiffAt ℝ ∞ G (t₀, 0) :=
    ((contMDiffAt_extChartAt (I := 𝓘(ℝ, E)) (n := ∞) (x := q₀)).comp (t₀, (0 : F)) hΨ).contDiffAt
  have hi : ContDiff ℝ ∞ fun t : ℝ => (t, (0 : F)) := contDiff_id.prodMk contDiff_const
  have hsrc : ∀ᶠ t in 𝓝 t₀, Ψ (t, 0) ∈ (chartAt E q₀).source :=
    (hΨ.continuousAt.comp (f := fun t : ℝ => (t, (0 : F))) hi.continuous.continuousAt).eventually
      ((chartAt E q₀).open_source.mem_nhds (mem_chart_source E q₀))
  have hder : ∀ t, Ψ (t, 0) ∈ (chartAt E q₀).source →
      fderiv ℝ G (t, 0) = (coframeAt q₀ (Ψ (t, 0))).comp (tubeD H τ (c 0) A (t, 0)) := fun t ht => by
    have h : HasMFDerivAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) G (t, 0)
        ((coframeAt q₀ (Ψ (t, 0))).comp (tubeD H τ (c 0) A (t, 0)) : ℝ × F →L[ℝ] E) :=
      HasMFDerivAt.comp (t, (0 : F)) (hasMFDerivAt_chart (E := E) ht)
        (tube_hasMFDerivAt hc τ A (tube_smooth hc τ A t))
    have h' : HasFDerivAt G ((coframeAt q₀ (Ψ (t, 0))).comp (tubeD H τ (c 0) A (t, 0)) : ℝ × F →L[ℝ] E) (t, 0) :=
      hasMFDerivAt_iff_hasFDerivAt.1 h
    exact h'.fderiv
  have hbij : ∀ t, Ψ (t, 0) ∈ (chartAt E q₀).source → Bijective (fderiv ℝ G (t, 0)) := fun t ht => by
    rw [hder t ht]
    refine Bijective.comp (g := coframeAt (E := E) q₀ (Ψ (t, 0))) ?_ (tubeD_bijective hc τ A hτ hA hA' hAi t)
    exact ⟨LeftInverse.injective (g := frameAt q₀ (Ψ (t, 0))) (frameAt_coframeAt ht),
      RightInverse.surjective (g := frameAt q₀ (Ψ (t, 0))) (coframeAt_frameAt ht)⟩
  have ht₀ := hsrc.self_of_nhds
  -- the expression in the chart
  have key : ∀ᶠ t in 𝓝 t₀, tubeJ (c := c) τ A J t = (ContinuousLinearMap.snd ℝ ℝ F).comp
      ((fderiv ℝ G (t, 0)).inverse.comp ((endChart J.J q₀ (G (t, 0))).comp
        ((fderiv ℝ G (t, 0)).comp (ContinuousLinearMap.inr ℝ ℝ F)))) := by
    filter_upwards [hsrc] with t ht
    ext1 v
    change ((tubeD H τ (c 0) A (t, 0)).inverse (J.J (Ψ (t, 0)) (tubeL H τ (c 0) A t v))).2 =
      ((fderiv ℝ G (t, 0)).inverse (endChart J.J q₀ (G (t, 0)) (fderiv ℝ G (t, 0) (0, v)))).2
    have h1 : endChart J.J q₀ (G (t, 0)) (fderiv ℝ G (t, 0) (0, v)) =
        coframeAt q₀ (Ψ (t, 0)) (J.J (Ψ (t, 0)) (tubeL H τ (c 0) A t v)) := by
      rw [hder t ht, endChart, symm_extChartAt ht]
      change coframeAt q₀ _ (J.J _ (frameAt q₀ _ (coframeAt q₀ _ (tubeL H τ (c 0) A t v)))) = _
      rw [frameAt_coframeAt ht]
    rw [h1]
    obtain ⟨y, hy⟩ := (tubeD_bijective hc τ A hτ hA hA' hAi t).2 (J.J (Ψ (t, 0)) (tubeL H τ (c 0) A t v))
    have h2 : coframeAt q₀ (Ψ (t, 0)) (J.J (Ψ (t, 0)) (tubeL H τ (c 0) A t v)) = fderiv ℝ G (t, 0) y := by
      rw [hder t ht, ← hy]; rfl
    rw [h2, inverse_apply_self (hbij t ht), ← hy, inverse_apply_self (tubeD_bijective hc τ A hτ hA hA' hAi t)]
  refine ContDiffAt.congr_of_eventuallyEq ?_ key
  have hd : ContDiffAt ℝ ∞ (fun t : ℝ => fderiv ℝ G (t, 0)) t₀ :=
    ContDiffAt.comp t₀ (hG.fderiv_right (m := ∞) (by simp)) hi.contDiffAt
  have hinv : ContDiffAt ℝ ∞ (fun t : ℝ => (fderiv ℝ G (t, 0)).inverse) t₀ := by
    let e : (ℝ × F) ≃L[ℝ] E :=
      (LinearEquiv.ofBijective (fderiv ℝ G (t₀, 0)).toLinearMap (hbij t₀ ht₀)).toContinuousLinearEquiv
    have he : (e : ℝ × F →L[ℝ] E) = fderiv ℝ G (t₀, 0) := ContinuousLinearMap.ext fun _ => rfl
    have h1 := contDiffAt_map_inverse (𝕜 := ℝ) (n := ∞) e
    rw [he] at h1
    exact ContDiffAt.comp t₀ h1 hd
  have hJ : ContDiffAt ℝ ∞ (fun t : ℝ => endChart J.J q₀ (G (t, 0))) t₀ := by
    have h1 : ContDiffAt ℝ ∞ (endChart J.J q₀) (G (t₀, 0)) :=
      (J.smooth q₀).contDiffAt ((isOpen_extChartAt_target q₀).mem_nhds (mem_extChartAt_target q₀))
    exact ContDiffAt.comp t₀ h1 (ContDiffAt.comp t₀ hG hi.contDiffAt)
  exact contDiffAt_const.clm_comp (hinv.clm_comp (hJ.clm_comp (hd.clm_comp contDiffAt_const)))

end Frame

end SFT
