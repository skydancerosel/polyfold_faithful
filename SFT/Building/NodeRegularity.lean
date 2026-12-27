import SFT.Building.InteriorRegularity

/-!
# Regularity of the Cauchy–Riemann equation at the nodal points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.18; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Theorem 11.4.

* `exists_dTest_eq`: near a point of `Q` the coordinates of a vector of `ℝ × TQ` in a chart are values of differentials of smooth functions `c a + f(q)`.
* `end_formRd`: the values in the chart of a form of class `(k, δ)` at a point.
* **`hasNodeRegularity : HasNodeRegularity J`**: a map of class `(k, d)` at a nodal point, `k ≥ 3`, with `½ (T ũ + J̃ T ũ j)` of class `(k, d')`, `0 < d ≤ d' < 2π`, is of class `(k + 1, d')`.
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
  {X : NodedSurface} {u : X.S → Q} {k : ℕ} {x : X.S} {φ : OpenPartialHomeomorph X.S ℂ}

/-- Near `q₁` a linear function of the vector in the chart at `q₀` is the differential of a function `c a + f(q)` with `f` smooth on `Q`. -/
theorem exists_dTest_eq [T2Space Q] {q₀ q₁ : Q} (hq : q₁ ∈ (chartAt E q₀).source) (L : ℝ × E →L[ℝ] ℝ) :
    ∃ f : Q → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f ∧ ∀ᶠ q in 𝓝 q₁, ∀ V : ℝ × E, dTest (L (1, 0)) f q V = L (chartRd q₀ q V) := by
  have hU : (chartAt E q₀).source ∈ 𝓝 q₁ := (chartAt E q₀).open_source.mem_nhds hq
  obtain ⟨b, hb, hb1, -, hb0⟩ := exists_bump_mem' (E := E) hU
  let g : Q → ℝ := fun q => L (0, extChartAt 𝓘(ℝ, E) q₀ q)
  have hg : ∀ q ∈ (chartAt E q₀).source, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g q := fun q hq' =>
    (L.comp (ContinuousLinearMap.inr ℝ ℝ E)).contDiff.contMDiff.contMDiffAt.comp q (contMDiffAt_extChartAt' hq')
  refine ⟨fun q => b q * g q, fun q => ?_, ?_⟩
  · by_cases h1 : q ∈ tsupport b
    · exact hb.contMDiffAt.mul (hg q (hb0 h1))
    · refine contMDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds h1] with q' hq'
      rw [image_eq_zero_of_notMem_tsupport hq', zero_mul]
  filter_upwards [hb1.eventually_nhds, hU] with q h1 h2 V
  have h3 : (fun q => b q * g q) =ᶠ[𝓝 q] g := h1.mono fun q hq => by simp only [hq, one_mul]
  have h4 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g q ((L.comp (ContinuousLinearMap.inr ℝ ℝ E)).comp (coframeAt (E := E) q₀ q)) := by
    have h5 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q₀) q (coframeAt (E := E) q₀ q) := by
      rw [← mfderiv_extChartAt_eq h2]
      exact (mdifferentiableAt_extChartAt h2).hasMFDerivAt
    exact ((L.comp (ContinuousLinearMap.inr ℝ ℝ E)).hasFDerivAt.hasMFDerivAt).comp q h5
  have h6 : dEmb (V := ℝ) E (fun q => b q * g q) q = (L.comp (ContinuousLinearMap.inr ℝ ℝ E)).comp (coframeAt (E := E) q₀ q) :=
    (h4.congr_of_eventuallyEq h3).mfderiv
  rw [dTest, h6, chartRd, idProd_apply]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.inr_apply, smul_eq_mul]
  rw [show (V.1, coframeAt (E := E) q₀ q V.2) = V.1 • ((1 : ℝ), (0 : E)) + (0, coframeAt (E := E) q₀ q V.2) by ext <;> simp, map_add, map_smul, smul_eq_mul, mul_comm]

/-- **The values in the chart** of a form along `u` of class `(k, δ)` at `x`. -/
theorem end_formRd [T2Space Q] {δ : ℝ} (hδ : 0 ≤ δ) (hφ : X.IsHolChart φ x) (hu : ContinuousAt u x) {V : X.S → ℝ × E}
    (h : ∀ (c : ℝ) (f : Q → ℝ), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f → P1WiEnd k δ fun p => dTest c f (u (X.polar φ p)) (V (X.polar φ p))) :
    P1WiEnd k δ fun p => chartRd (u x) (u (X.polar φ p)) (V (X.polar φ p)) := by
  refine end_of_coords hδ fun L => ?_
  obtain ⟨f, hf, he⟩ := exists_dTest_eq (E := E) (mem_chart_source E (u x)) L
  obtain ⟨s, hs⟩ := hφ.exists_polar_nhds (hu.eventually he)
  exact (h (L (1, 0)) f hf).congr (s₁ := s) fun p hp => (hs p hp).2 _

/-- The reading of a map into a manifold in the chart at its value. -/
theorem endClass_read {δ : ℝ} (hδ : 0 ≤ δ) (hφ : X.IsHolChart φ x) (hu : ∀ᶠ y in 𝓝 x, ContinuousAt u y) (h : X.IsClassNear (F := E) k δ u x) :
    EndClass k δ (fun p => extChartAt 𝓘(ℝ, E) (u x) (u (X.polar φ p))) (extChartAt 𝓘(ℝ, E) (u x) (u x)) := by
  have hc : ∀ᶠ y in 𝓝 x, ContinuousAt (fun y => extChartAt 𝓘(ℝ, E) (u x) (u y)) y := by
    filter_upwards [hu, hu.self_of_nhds.eventually ((isOpen_extChartAt_source (I := 𝓘(ℝ, E)) (u x)).mem_nhds (mem_extChartAt_source (u x)))] with y hy hy'
    exact ContinuousAt.comp (g := extChartAt 𝓘(ℝ, E) (u x)) (continuousAt_extChartAt' hy') hy
  obtain ⟨φ', s₀, h1, -, h3⟩ := h
  have h4 : X.IsClassNear (F := E) k δ (fun y => extChartAt 𝓘(ℝ, E) (u x) (u y)) x :=
    ⟨φ', s₀, h1, fun p _ => by rw [extChartAt_model_space_eq_id]; exact mem_univ _, fun ℓ => by simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq] using h3 ℓ⟩
  exact h4.read hδ hc hφ

variable {n : ℕ} {H : StableHamiltonian E Q n}

/-- **Regularity at the nodal points** (HWZ, Memoir, Proposition 4.18). -/
theorem hasNodeRegularity [T2Space Q] (J : H.CompatibleJ) : HasNodeRegularity J := by
  intro X x Z a u k d d' hk h0 hdd h1 hxZ hZ hc hl hF ⟨ha, hu⟩
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
  have hd' : 0 ≤ d' := h0.le.trans hdd
  have hca := hc.mono fun _ h => h.1
  have hcu := hc.mono fun _ h => h.2
  set q₀ := u x with hq₀
  have hψ : (extChartAt 𝓘(ℝ, E) q₀).target ∈ 𝓝 (extChartAt 𝓘(ℝ, E) q₀ q₀) := extChartAt_target_mem_nhds q₀
  have hsnd : ContinuousAt (Prod.snd : ℝ × E → E) (a x, extChartAt 𝓘(ℝ, E) q₀ q₀) := continuousAt_snd
  have hM : ∀ᶠ w in 𝓝 (a x, extChartAt 𝓘(ℝ, E) q₀ q₀), ContDiffAt ℝ ∞ (fun w : ℝ × E => cylChart J.Jtilde q₀ w.2) w := by
    filter_upwards [hsnd.eventually (eventually_eventually_nhds.2 hψ)] with w hw
    exact ((J.toCylJ.smooth q₀).contDiffAt hw).comp w contDiffAt_snd
  have hsq : ∀ᶠ w in 𝓝 (a x, extChartAt 𝓘(ℝ, E) q₀ q₀), ∀ v, cylChart J.Jtilde q₀ w.2 (cylChart J.Jtilde q₀ w.2 v) = -v := by
    filter_upwards [hsnd.eventually hψ] with w hw v using cylChart_sq J.toCylJ.sq hw v
  have hv : EndClass k d (fun p => (a (X.polar φ p), extChartAt 𝓘(ℝ, E) q₀ (u (X.polar φ p)))) (a x, extChartAt 𝓘(ℝ, E) q₀ q₀) :=
    (ha.read h0.le hca hφ).pair (endClass_read h0.le hφ hcu hu)
  have hg := (end_formRd hd' hφ hcu.self_of_nhds (V := fun z => crForm Z J.Jtilde a u z (X.ds φ z)) (hF φ hφ)).clm ((2 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × E))
  have hsrc : ∀ᶠ z in 𝓝 x, u z ∈ (chartAt E q₀).source := hcu.self_of_nhds.eventually ((chartAt E q₀).open_source.mem_nhds (mem_chart_source E q₀))
  obtain ⟨s, hs⟩ := hφ.exists_polar_mem (hZ.and (hl.and ((hc.eventually_nhds.and hsrc).filter_mono nhdsWithin_le_nhds)))
  have key := EndClass.regularity hk h0 hdd h1 hM hsq hv hg ⟨s, fun p hp => by
    obtain ⟨e0, e1, e2, e3, e4⟩ := hs p hp
    exact polar_equation hφ e0 e1 ((NodedSurface.contMDiffAt_of_isHlocNear hk (e3.mono fun _ h => h.1) e2.1).mdifferentiableAt one_ne_zero)
      ((NodedSurface.contMDiffAt_of_isHlocNear hk (e3.mono fun _ h => h.2) e2.2).mdifferentiableAt one_ne_zero) e4⟩
  exact ⟨(NodedSurface.isClassNear_iff_exists hd' hca).2 ⟨φ, hφ, key.clm (ContinuousLinearMap.fst ℝ ℝ E)⟩,
    isClassNear_of_endClass hd' hφ hcu (key.clm (ContinuousLinearMap.snd ℝ ℝ E))⟩

end SFT
