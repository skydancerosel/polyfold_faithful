import SFT.Building.RegularizingCharts
import GWMemoir.General.RegularityEquation

/-!
# Interior regularity of the Cauchy–Riemann equation for maps into `ℝ × Q`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.17; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Theorem 11.3.

* `chartRd q₀ q`: the vectors of `ℝ × T_qQ` in the chart at `q₀`; `cylChart_chartRd`: `J̃` in the chart.
* **`polar_equation`**: in a chart of `Q` and in polar coordinates `v = (a, u)` satisfies `v_s + J̃(v) v_t = 2 e(∂_s)`, `e = ½ (T ũ + J̃ T ũ j)`.
* `hloc_formRd`: a form of class `H^k_loc` along `u` has values of class `H^k_loc` in the chart.
* **`isHlocNear_succ`**: if `(a, u)` and `½ (T ũ + J̃ T ũ j)` are of class `H^k_loc` near `y`, `k ≥ 3`, then `(a, u)` is of class `H^{k+1}_loc` at `y`; `EndSystem.isHlocNear_succ`.
* `HasOrbitRegularity J`, `HasNodeRegularity J`: the statements at a puncture and at a nodal point.
* **`hasRegularity_of_ends`**, **`isRegularizingInCharts_of_ends`**: they give the regularity for buildings, and the Cauchy–Riemann section is regularizing in the charts.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {J : Q → ℝ × E →L[ℝ] ℝ × E} {a : X.S → ℝ} {u : X.S → Q} {Z : Set X.S} {k : ℕ} {y x : X.S} {φ : OpenPartialHomeomorph X.S ℂ}

/-- The vectors of `ℝ × T_qQ` in the chart at `q₀`. -/
def chartRd (q₀ q : Q) : ℝ × E →L[ℝ] ℝ × E := idProd (coframeAt q₀ q)

theorem cylChart_chartRd {q₀ q : Q} (hq : q ∈ (chartAt E q₀).source) (w : ℝ × E) :
    cylChart J q₀ (extChartAt 𝓘(ℝ, E) q₀ q) (chartRd q₀ q w) = chartRd q₀ q (J q w) := by
  have h1 : (extChartAt 𝓘(ℝ, E) q₀).symm (extChartAt 𝓘(ℝ, E) q₀ q) = q := (extChartAt 𝓘(ℝ, E) q₀).left_inv (by rwa [extChartAt_source])
  have h2 : idProd (frameAt q₀ q) (chartRd q₀ q w) = w := by
    rw [chartRd, idProd_apply, idProd_apply]
    exact Prod.ext rfl (frameAt_coframeAt hq _)
  rw [cylChart, h1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h2, chartRd]

theorem cylChart_sq (hJ2 : ∀ q x, J q (J q x) = -x) {q₀ : Q} {e : E} (he : e ∈ (extChartAt 𝓘(ℝ, E) q₀).target) (v : ℝ × E) :
    cylChart J q₀ e (cylChart J q₀ e v) = -v := by
  set q := (extChartAt 𝓘(ℝ, E) q₀).symm e with hq
  have hqs : q ∈ (chartAt E q₀).source := by rw [← extChartAt_source 𝓘(ℝ, E)]; exact (extChartAt 𝓘(ℝ, E) q₀).map_target he
  have he' : extChartAt 𝓘(ℝ, E) q₀ q = e := (extChartAt 𝓘(ℝ, E) q₀).right_inv he
  have hv : chartRd q₀ q (idProd (frameAt q₀ q) v) = v := by
    rw [chartRd, idProd_apply, idProd_apply]
    exact Prod.ext rfl (coframeAt_frameAt hqs _)
  rw [← he', ← hv, cylChart_chartRd hqs, cylChart_chartRd hqs, hJ2, map_neg]

/-- The differential of `(a, ψ ∘ u)`, `ψ` the chart at `q₀`. -/
theorem d_chart {q₀ : Q} (ha : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) a y) (hu : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) u y) (hq : u y ∈ (chartAt E q₀).source) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × E) (fun z => (a z, extChartAt 𝓘(ℝ, E) q₀ (u z))) y ∧
      ∀ v, X.d (fun z => (a z, extChartAt 𝓘(ℝ, E) q₀ (u z))) y v = chartRd q₀ (u y) (X.tmap a u y v) := by
  obtain ⟨D, hD⟩ : ∃ D : E2 →L[ℝ] E, D = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u y := ⟨_, rfl⟩
  have h1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E) u y D := hD ▸ hu.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q₀) (u y) (coframeAt (E := E) q₀ (u y)) := by
    rw [← mfderiv_extChartAt_eq hq]
    exact (mdifferentiableAt_extChartAt hq).hasMFDerivAt
  have h3 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun z => extChartAt 𝓘(ℝ, E) q₀ (u z)) y (coframeAt (E := E) q₀ (u y) ∘L D) := h2.comp y h1
  have h4 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) a y (X.d a y) := ha.hasMFDerivAt
  have h5 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × E) (fun z => (a z, extChartAt 𝓘(ℝ, E) q₀ (u z))) y ((X.d a y).prod (coframeAt (E := E) q₀ (u y) ∘L D)) :=
    ⟨h4.1.prodMk h3.1, h4.2.prodMk h3.2⟩
  refine ⟨h5.mdifferentiableAt, fun v => (congrArg (fun T : E2 →L[ℝ] ℝ × E => T v) h5.mfderiv).trans ?_⟩
  rw [NodedSurface.tmap, ← hD, chartRd, idProd_apply]
  rfl

/-- **The equation in a chart of `Q` and in polar coordinates**: `v_s + J̃(v) v_t = 2 e(∂_s)`. -/
theorem polar_equation {q₀ : Q} (hφ : X.IsHolChart φ x) {p : ℝ × ℝ} (hp : expPolar p ∈ φ.target) (hZ : X.polar φ p ∉ Z)
    (ha : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) a (X.polar φ p)) (hu : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) u (X.polar φ p)) (hq : u (X.polar φ p) ∈ (chartAt E q₀).source) :
    fderiv ℝ (fun p => (a (X.polar φ p), extChartAt 𝓘(ℝ, E) q₀ (u (X.polar φ p)))) p (1, 0) +
      cylChart J q₀ (extChartAt 𝓘(ℝ, E) q₀ (u (X.polar φ p))) (fderiv ℝ (fun p => (a (X.polar φ p), extChartAt 𝓘(ℝ, E) q₀ (u (X.polar φ p)))) p (0, 1)) =
      (2 : ℝ) • chartRd q₀ (u (X.polar φ p)) (crForm Z J a u (X.polar φ p) (X.ds φ (X.polar φ p))) := by
  obtain ⟨h1, h2⟩ := d_chart (q₀ := q₀) ha hu hq
  have h3 := (NodedSurface.d_polar hφ hp h1).fderiv
  have h4 : φ (X.polar φ p) = expPolar p := φ.right_inv hp
  have h5 : X.polar φ p ∈ φ.source := φ.map_target hp
  have e1 : ((expPolar p • areaPLin : ℝ × ℝ →L[ℝ] ℂ)) (1, 0) = -2 * Real.pi * φ (X.polar φ p) := by
    rw [h4]; simp only [_root_.smul_apply, areaPLin_apply]; simp; ring
  have e2 : ((expPolar p • areaPLin : ℝ × ℝ →L[ℝ] ℂ)) (0, 1) = Complex.I * (-2 * Real.pi * φ (X.polar φ p)) := by
    rw [h4]; simp only [_root_.smul_apply, areaPLin_apply]; simp; ring
  rw [h3, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, e1, e2, ← hφ.J_vec h5, h2, h2,
    cylChart_chartRd hq, crForm_of_notMem hZ, ← map_add, ← map_smul, smul_smul]
  norm_num [NodedSurface.ds]

theorem exists_bump_mem' [T2Space Q] {q : Q} {U : Set Q} (hU : U ∈ 𝓝 q) :
    ∃ f : Q → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ᶠ y in 𝓝 q, f y = 1) ∧ (∀ y, f y ∈ Icc (0 : ℝ) 1) ∧ tsupport f ⊆ U := by
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) q).mem_iff.1 hU
  exact ⟨f, f.contMDiff, f.eventuallyEq_one, fun y => f.mem_Icc, hf⟩

/-- **The values in the chart** of a form along `u` of class `H^k_loc`. -/
theorem hloc_formRd [T2Space Q] {q₀ : Q} (hq : u y ∈ (chartAt E q₀).source) (hu : ContinuousAt u y) {V : X.S → ℝ × E}
    (h : ∀ (c : ℝ) (f : Q → ℝ), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f → SobInvHloc k (fun z => dTest c f (u z) (V z)) y) :
    SobInvHloc k (fun z => chartRd q₀ (u z) (V z)) y := by
  refine hloc_of_coords fun L => ?_
  have hU : (chartAt E q₀).source ∈ 𝓝 (u y) := (chartAt E q₀).open_source.mem_nhds hq
  obtain ⟨b, hb, hb1, -, hb0⟩ := exists_bump_mem' (E := E) hU
  let g : Q → ℝ := fun q => L (0, extChartAt 𝓘(ℝ, E) q₀ q)
  have hg : ∀ q ∈ (chartAt E q₀).source, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g q := fun q hq' =>
    (L.comp (ContinuousLinearMap.inr ℝ ℝ E)).contDiff.contMDiff.contMDiffAt.comp q (contMDiffAt_extChartAt' hq')
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ fun q => b q * g q := fun q => by
    by_cases h1 : q ∈ tsupport b
    · exact hb.contMDiffAt.mul (hg q (hb0 h1))
    · refine contMDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds h1] with q' hq'
      rw [image_eq_zero_of_notMem_tsupport hq', zero_mul]
  refine NodedSurface.hloc_congr (h (L (1, 0)) _ hf) ?_
  filter_upwards [hu.eventually (hb1.eventually_nhds), hu.eventually hU] with z h1 h2
  have h3 : (fun q => b q * g q) =ᶠ[𝓝 (u z)] g := h1.mono fun q hq => by simp only [hq, one_mul]
  have h4 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g (u z) ((L.comp (ContinuousLinearMap.inr ℝ ℝ E)).comp (coframeAt (E := E) q₀ (u z))) := by
    have h5 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q₀) (u z) (coframeAt (E := E) q₀ (u z)) := by
      rw [← mfderiv_extChartAt_eq h2]
      exact (mdifferentiableAt_extChartAt h2).hasMFDerivAt
    exact ((L.comp (ContinuousLinearMap.inr ℝ ℝ E)).hasFDerivAt.hasMFDerivAt).comp (u z) h5
  have h6 : dEmb (V := ℝ) E (fun q => b q * g q) (u z) = (L.comp (ContinuousLinearMap.inr ℝ ℝ E)).comp (coframeAt (E := E) q₀ (u z)) :=
    (h4.congr_of_eventuallyEq h3).mfderiv
  rw [dTest, h6, chartRd, idProd_apply]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.inr_apply, smul_eq_mul]
  rw [show ((V z).1, coframeAt (E := E) q₀ (u z) (V z).2) = (V z).1 • ((1 : ℝ), (0 : E)) + (0, coframeAt (E := E) q₀ (u z) (V z).2) by ext <;> simp, map_add, map_smul, smul_eq_mul, mul_comm]

/-- The map `(a, ψ ∘ u)`, `ψ` a chart of `Q`, is of class `H^k_loc` if `a` and `u` are. -/
theorem hloc_chart [T2Space Q] (hk : 3 ≤ k) {q₀ : Q} (hc : ∀ᶠ z in 𝓝 y, ContinuousAt a z ∧ ContinuousAt u z) (ha : X.IsHlocNear (F := ℝ) k a y) (hu : X.IsHlocNear (F := E) k u y)
    (hq : u y ∈ (chartAt E q₀).source) : SobInvHloc k (fun z => (a z, extChartAt 𝓘(ℝ, E) q₀ (u z))) y := by
  have hU : (chartAt E q₀).source ∈ 𝓝 (u y) := (chartAt E q₀).open_source.mem_nhds hq
  obtain ⟨b, hb, hb1, -, hb0⟩ := exists_bump_mem' (E := E) hU
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun q => b q • extChartAt 𝓘(ℝ, E) q₀ q := fun q => by
    by_cases h1 : q ∈ tsupport b
    · exact hb.contMDiffAt.smul (contMDiffAt_extChartAt' (hb0 h1))
    · refine contMDiffAt_const (c := (0 : E)) |>.congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds h1] with q' hq'
      rw [image_eq_zero_of_notMem_tsupport hq', zero_smul]
  have h1 := hloc_comp hk (hc.mono fun _ h => h.2) hu hf
  have h2 := (NodedSurface.isHlocNear_iff_model (hc.mono fun _ h => h.1)).1 ha
  refine NodedSurface.hloc_congr (hloc_add (NodedSurface.hloc_clm h2 (ContinuousLinearMap.inl ℝ ℝ E)) (NodedSurface.hloc_clm h1 (ContinuousLinearMap.inr ℝ ℝ E))) ?_
  filter_upwards [hc.self_of_nhds.2.eventually hb1] with z hz
  rw [hz, one_smul]; simp

/-- **Interior regularity**: if near `y` the map `(a, u)` is of class `H^k_loc`, `k ≥ 3`, and `½ (T ũ + J̃ T ũ j)` is of class `H^k_loc`, then `(a, u)` is of class `H^{k+1}_loc` at `y`. -/
theorem isHlocNear_succ [T2Space Q] (hk : 3 ≤ k) (hJ : IsSmoothCyl J) (hJ2 : ∀ q x, J q (J q x) = -x) (hφ : X.IsHolChart φ x) (hy : y ∈ φ.source) (h0 : φ y ≠ 0)
    (hZ : ∀ᶠ z in 𝓝 y, z ∉ Z) (hc : ∀ᶠ z in 𝓝 y, ContinuousAt a z ∧ ContinuousAt u z) (hl : ∀ᶠ z in 𝓝 y, X.IsHlocNear (F := ℝ) k a z ∧ X.IsHlocNear (F := E) k u z)
    (hF : ∀ᶠ z in 𝓝 y, ∀ (c : ℝ) (f : Q → ℝ), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f → SobInvHloc k (fun w => dTest c f (u w) (crForm Z J a u w (X.ds φ w))) z) :
    X.IsHlocNear (F := ℝ) (k + 1) a y ∧ X.IsHlocNear (F := E) (k + 1) u y := by
  set q₀ := u y with hq₀
  obtain ⟨p₀, hp₀, -⟩ := exists_expPolar_eq h0
  have hψ : (extChartAt 𝓘(ℝ, E) q₀).target ∈ 𝓝 (extChartAt 𝓘(ℝ, E) q₀ q₀) := extChartAt_target_mem_nhds q₀
  have hsnd : ContinuousAt (Prod.snd : ℝ × E → E) (a y, extChartAt 𝓘(ℝ, E) q₀ q₀) := continuousAt_snd
  have hM : ∀ᶠ w in 𝓝 (a y, extChartAt 𝓘(ℝ, E) q₀ q₀), ContDiffAt ℝ ∞ (fun w : ℝ × E => cylChart J q₀ w.2) w := by
    filter_upwards [hsnd.eventually (eventually_eventually_nhds.2 hψ)] with w hw
    exact ((hJ q₀).contDiffAt hw).comp w contDiffAt_snd
  have hsq : ∀ᶠ w in 𝓝 (a y, extChartAt 𝓘(ℝ, E) q₀ q₀), ∀ v, cylChart J q₀ w.2 (cylChart J q₀ w.2 v) = -v := by
    filter_upwards [hsnd.eventually hψ] with w hw v using cylChart_sq hJ2 hw v
  have hsymm : Tendsto φ.symm (𝓝 (φ y)) (𝓝 y) := by
    have := φ.continuousAt_symm (φ.map_source hy)
    rwa [ContinuousAt, φ.left_inv hy] at this
  have hsrc : ∀ᶠ z in 𝓝 y, u z ∈ (chartAt E q₀).source := hc.self_of_nhds.2.eventually ((chartAt E q₀).open_source.mem_nhds (mem_chart_source E q₀))
  have hloc : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : X.S → G} {p : ℝ × ℝ}, expPolar p ∈ φ.target → SobInvHloc k f (X.polar φ p) →
      SobInvAt saGL k (fun p => f (X.polar φ p)) p := fun {G _ _ f p} hp hf => by
    have h2 := (NodedSurface.hloc_iff_chart hφ (φ.map_target hp) f).1 hf
    rw [φ.right_inv hp] at h2
    exact gwIsoIR_sobInvAt_expPolar (g := f ∘ φ.symm) h2
  have hreg := polar_regularity (M := fun w : ℝ × E => cylChart J q₀ w.2) (c := (a y, extChartAt 𝓘(ℝ, E) q₀ q₀)) (ζ₀ := φ y)
    (v := fun p => (a (X.polar φ p), extChartAt 𝓘(ℝ, E) q₀ (u (X.polar φ p))))
    (g := fun p => (2 : ℝ) • chartRd q₀ (u (X.polar φ p)) (crForm Z J a u (X.polar φ p) (X.ds φ (X.polar φ p))))
    hk hM hsq h0 (fun s t => by simp only [X.polar_add_one]) (fun s t => by simp only [X.polar_add_one]) ?_ ?_ hp₀
  · have h1 : SobInvHloc (k + 1) (fun z => (a z, extChartAt 𝓘(ℝ, E) q₀ (u z))) (X.polar φ p₀) :=
      NodedSurface.hloc_of_polar hφ (by rw [hp₀]; exact φ.map_source hy) hreg
    have h2 : X.polar φ p₀ = y := by rw [NodedSurface.polar, hp₀, φ.left_inv hy]
    rw [h2] at h1
    exact ⟨(NodedSurface.isHlocNear_iff_model (hc.mono fun _ h => h.1)).2 (NodedSurface.hloc_clm h1 (ContinuousLinearMap.fst ℝ ℝ E)),
      (NodedSurface.isHlocNear_iff (hc.mono fun _ h => h.2)).2 (NodedSurface.hloc_clm h1 (ContinuousLinearMap.snd ℝ ℝ E))⟩
  · filter_upwards [φ.open_target.mem_nhds (φ.map_source hy), hsymm.eventually ((((hZ.and hc.eventually_nhds).and (hl.and hF)).and hsrc))] with ζ hζ h1 p hp
    obtain ⟨⟨⟨e1, e2⟩, e3, e4⟩, e5⟩ := h1
    subst hp
    have e2' := e2.self_of_nhds
    refine ⟨hloc hζ (hloc_chart hk e2 e3.1 e3.2 e5), ?_, polar_equation hφ hζ e1 ?_ ?_ e5⟩
    · exact hloc hζ (f := fun z => (2 : ℝ) • chartRd q₀ (u z) (crForm Z J a u z (X.ds φ z)))
        (NodedSurface.hloc_smul (hloc_formRd e5 e2'.2 e4) (Eventually.of_forall fun _ => contMDiffAt_const))
    · exact (NodedSurface.contMDiffAt_of_isHlocNear hk (e2.mono fun _ h => h.1) e3.1).mdifferentiableAt one_ne_zero
    · exact (NodedSurface.contMDiffAt_of_isHlocNear hk (e2.mono fun _ h => h.2) e3.2).mdifferentiableAt one_ne_zero
  · intro U hU
    have h1 : ContinuousAt (fun z => (a z, extChartAt 𝓘(ℝ, E) q₀ (u z))) y :=
      hc.self_of_nhds.1.prodMk ((continuousAt_extChartAt q₀).comp hc.self_of_nhds.2)
    filter_upwards [hsymm.eventually (h1.preimage_mem_nhds hU)] with ζ hζ p hp
    subst hp; exact hζ

/-- A holomorphic coordinate `φ` with `φ(y) ≠ 0`. -/
theorem EndSystem.exists_isHolChart_ne (W : EndSystem X) (hy : y ∉ W.pts) : ∃ (φ : OpenPartialHomeomorph X.S ℂ) (c : X.S), X.IsHolChart φ c ∧ y ∈ φ.source ∧ φ y ≠ 0 := by
  rcases W.cov.cover y with ⟨j, h1, h2, -⟩ | ⟨x, h1, -⟩
  · exact ⟨_, _, W.cov.ann_hol j, h1, norm_pos_iff.1 ((Real.exp_pos _).trans_le h2)⟩
  · refine ⟨_, _, W.cov.neck_hol x, h1, fun h0 => hy ?_⟩
    have h2 := W.cov.neck_hol x
    have h3 := (W.cov.neck x).injOn h1 h2.1 (h0.trans h2.2.1.symm)
    exact h3 ▸ x.2

/-- **Interior regularity for a map with ends**: off the points with weights, with the form in the space of the forms along `u` of class `(ℓ + m, w_m)`. -/
theorem EndSystem.isHlocNear_succ [T2Space Q] {W : EndSystem X} {ℓ m : ℕ} (hk : 3 ≤ ℓ + m) (hJ : IsSmoothCyl J) (hJ2 : ∀ q x, J q (J q x) = -x)
    (hc : ∀ z ∉ W.pts, ContinuousAt a z ∧ ContinuousAt u z) (hl : ∀ z ∉ W.pts, X.IsHlocNear (F := ℝ) (ℓ + m) a z ∧ X.IsHlocNear (F := E) (ℓ + m) u z)
    (hF : SFT.crForm W.pts J a u ∈ W.along J u ℓ m) (hy : y ∉ W.pts) :
    X.IsHlocNear (F := ℝ) (ℓ + m + 1) a y ∧ X.IsHlocNear (F := E) (ℓ + m + 1) u y := by
  obtain ⟨φ, x, hφ, hys, h0⟩ := W.exists_isHolChart_ne hy
  have h1 : ∀ᶠ z in 𝓝 y, z ∉ W.pts := EndSystem.eventually_notMem hy
  refine SFT.isHlocNear_succ hk hJ hJ2 hφ hys h0 h1 (h1.mono hc) (h1.mono hl) ?_
  filter_upwards [h1, φ.open_source.mem_nhds hys] with z hz hzs c f hf
  exact hloc_vec (T := fun w => dTest c f (u w) ∘L SFT.crForm W.pts J a u w) (fun v => (hF.2 c f hf).2 z hz φ x hφ hzs v) (EndSystem.EndBundle.smooth_ds hφ hzs)

/-! ## The regularity of buildings, from the ends -/

variable {n : ℕ} {H : StableHamiltonian E Q n}

/-- **Regularity at a periodic orbit** (Fish–Hofer, Definition 18.21 for the weights): if `(a, u)` is of class `(k, d)` at the puncture `x`, asymptotic to `P`, and `½ (T ũ + J̃ T ũ j)` is of class `(k, d')`, `0 < d ≤ d'`, with
`d' < 2π` admissible for `P`, then `(a, u)` is of class `(k + 1, d')`. -/
def HasOrbitRegularity (J : H.CompatibleJ) : Prop :=
  ∀ (X : NodedSurface) (x : X.S) (Z : Set X.S) (a : X.S → ℝ) (u : X.S → Q) (k : ℕ) (d d' ε : ℝ) (P : PeriodicOrbit E Q), 3 ≤ k → 0 < d → d ≤ d' → d' < 2 * Real.pi →
    IsReebOrbit H P → IsAdmissibleWeight J P d' → IsEndSign ε → x ∈ Z → (∀ᶠ y in 𝓝[≠] x, y ∉ Z) → (∀ᶠ y in 𝓝[≠] x, ContinuousAt a y ∧ ContinuousAt u y) →
    (∀ᶠ y in 𝓝[≠] x, X.IsHlocNear (F := ℝ) k a y ∧ X.IsHlocNear (F := E) k u y) →
    (∀ φ, X.IsHolChart φ x → ∀ (c : ℝ) (f : Q → ℝ), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f → P1WiEnd k d' fun p => dTest c f (u (X.polar φ p)) (crForm Z J.Jtilde a u (X.polar φ p) (X.ds φ (X.polar φ p)))) →
    X.HasEnd k d ε P a u x → X.HasEnd (k + 1) d' ε P a u x

/-- **Regularity at a nodal point** (HWZ, Memoir, Proposition 4.18). -/
def HasNodeRegularity (J : H.CompatibleJ) : Prop :=
  ∀ (X : NodedSurface) (x : X.S) (Z : Set X.S) (a : X.S → ℝ) (u : X.S → Q) (k : ℕ) (d d' : ℝ), 3 ≤ k → 0 < d → d ≤ d' → d' < 2 * Real.pi →
    x ∈ Z → (∀ᶠ y in 𝓝[≠] x, y ∉ Z) → (∀ᶠ y in 𝓝 x, ContinuousAt a y ∧ ContinuousAt u y) →
    (∀ᶠ y in 𝓝[≠] x, X.IsHlocNear (F := ℝ) k a y ∧ X.IsHlocNear (F := E) k u y) →
    (∀ φ, X.IsHolChart φ x → ∀ (c : ℝ) (f : Q → ℝ), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f → P1WiEnd k d' fun p => dTest c f (u (X.polar φ p)) (crForm Z J.Jtilde a u (X.polar φ p) (X.ds φ (X.polar φ p)))) →
    X.IsClassNear (F := ℝ) k d a x ∧ X.IsClassNear (F := E) k d u x → X.IsClassNear (F := ℝ) (k + 1) d' a x ∧ X.IsClassNear (F := E) (k + 1) d' u x

/-- **The regularity of the Cauchy–Riemann equation for buildings**, from the two statements at the ends. -/
theorem hasRegularity_of_ends [T2Space Q] [HasProperEmbedding E Q] {J : H.CompatibleJ} {δ : WeightSequence J} (hO : HasOrbitRegularity J) (hN : HasNodeRegularity J) : HasRegularity δ := by
  intro α m hα hF
  have h : α.data.IsBuilding (2 + (m + 1)) (δ.δ m).δ := hα
  have hk : 3 ≤ 2 + (m + 1) := by omega
  have hc : ∀ z ∉ (α.ends δ).pts, ContinuousAt α.data.a z ∧ ContinuousAt α.data.u z := hα.isCylMap.cont
  have hl : ∀ z ∉ (α.ends δ).pts, α.dom.IsHlocNear (F := ℝ) (2 + (m + 1)) α.data.a z ∧ α.dom.IsHlocNear (F := E) (2 + (m + 1)) α.data.u z := hα.isCylMap.loc
  have hne : ∀ x : α.dom.S, ∀ᶠ y in 𝓝[≠] x, y ∉ (α.ends δ).pts := eventually_notMem (α.ends δ).finite_pts
  have hend : ∀ x ∈ α.data.punct, ∀ P, α.data.orbit x = some P → ∀ ε, IsEndSign ε → α.dom.HasEnd (2 + (m + 1)) ((δ.δ m).δ (some P)) ε P.1 α.data.a α.data.u x →
      α.dom.HasEnd (2 + (m + 1) + 1) ((δ.δ (m + 1)).δ (some P)) ε P.1 α.data.a α.data.u x := fun x hx P hP ε hε he => by
    refine hO _ x (α.ends δ).pts _ _ _ _ _ ε P.1 hk ((δ.δ m).pos _) ((δ.strictMono _).monotone (Nat.le_succ m)) ((δ.δ (m + 1)).lt _) P.2 ((δ.δ (m + 1)).admissible P) hε
      (Building.mem_pts_ends.2 (Or.inl hx)) (hne x) ((hne x).mono hc) ((hne x).mono hl) (fun φ hφ c f hf => ?_) he
    have h1 := (hF.2 c f hf).1 x (Building.mem_pts_ends.2 (Or.inl hx)) φ hφ
    rwa [Building.ends_w, hP] at h1
  refine BuildingData.IsBuilding.of_isRegular h ⟨h.continuousOn_a, h.continuousOn_u, fun x hx hx' => ?_, fun x y hxy => ?_, fun x hx P hP => ?_, fun x hx P hP => ?_⟩
  · exact EndSystem.isHlocNear_succ (W := α.ends δ) hk J.toCylJ.smooth J.toCylJ.sq hc hl hF fun h1 => (Building.mem_pts_ends.1 h1).elim hx hx'
  · obtain ⟨h1, h2, h3, h4⟩ := h.nodal x y hxy
    have hx := h.isShape.notMem_punct_of_isNode hxy
    have hxp : x ∈ (α.ends δ).pts := Building.mem_pts_ends.2 (Or.inr ⟨_, hxy.1, Sym2.mem_mk_left _ _⟩)
    obtain ⟨g1, g2⟩ := hN _ x (α.ends δ).pts _ _ _ _ ((δ.δ (m + 1)).δ none) hk ((δ.δ m).pos none) ((δ.strictMono _).monotone (Nat.le_succ m)) ((δ.δ (m + 1)).lt _) hxp (hne x)
      (by
        have ho := (h.isShape.finite_punct.isClosed).isOpen_compl
        filter_upwards [ho.mem_nhds hx] with z hz using ⟨h.continuousOn_a.continuousAt (ho.mem_nhds hz), h.continuousOn_u.continuousAt (ho.mem_nhds hz)⟩) ((hne x).mono hl) (fun φ hφ c f hf => by
        have h1 := (hF.2 c f hf).1 x hxp φ hφ
        rwa [Building.ends_w, (h.orbit_none x).2 hx] at h1) ⟨h1, h2⟩
    exact ⟨g1, g2, h3, h4⟩
  · exact hend x (Or.inl hx) P hP 1 (Or.inl rfl) (h.end_pos x hx P hP)
  · exact hend x (Or.inr hx) P hP (-1) (Or.inr rfl) (h.end_neg x hx P hP)

/-- **The Cauchy–Riemann section is regularizing in the charts**, from the regularity at the ends. -/
theorem isRegularizingInCharts_of_ends [CompactSpace Q] [T2Space Q] [HasProperEmbedding E Q] {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
    (𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)) (h𝒞 : HoldsForSmall 𝒞) (hO : HasOrbitRegularity J) (hN : HasNodeRegularity J) : IsRegularizingInCharts δ 𝒞 :=
  isRegularizingInCharts 𝒬 h𝒞 (hasRegularity_of_ends hO hN)

end SFT
