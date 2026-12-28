import SFT.Invariance.FieldEnd
import SFT.Invariance.PuncturedHolomorphic
import SFT.Invariance.ConstSphereArea
import SFT.Orientation.PointConst

/-!
# Three tools for fields along punctured curves

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 9; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.7.

* **`eq_zero_of_surfaceIntegral_eq_zero_off`**: a form which is not negative on complex lines off a finite set, is continuous there and has the integral `0`, vanishes on complex lines off this set.
* **`ChartData.tendsto_fldPair`**: the limits of the functions of `(u, ξ_w)` at the punctures.
* **`NodedSurface.eq_zero_of_norm`**: a function on a connected closed surface with punctures, which tends to `0` at the punctures and is locally the absolute value of a holomorphic function, is `0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric MeasureTheory
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem EndSystem.EndBundle SFT.Filler Perturbation.Change SFT.Perturbation

/-- **A field of alternating forms which is not negative on complex lines and has the integral `0`**, off a finite set. -/
theorem eq_zero_of_surfaceIntegral_eq_zero_off {m : ℕ} {X : NodalSurface m} {σ : X.S → E2 →L[ℝ] E2 →L[ℝ] ℝ} (halt : ∀ x a, σ x a a = 0) (hint : SurfIntegrable X σ) {N : Set X.S} (hN : N.Finite)
    (hc : ∀ i, ∀ y ∈ (extChartAt 𝓘(ℝ, E2) i).target, X.areaPt i y ∉ N → ContinuousAt (X.areaDens i σ) y) (h : ∀ z ∉ N, ∀ v, 0 ≤ σ z v (X.j.J z v)) (h0 : X.surfaceIntegral σ = 0) {z : X.S} (hz : z ∉ N) (v : E2) : σ z v (X.j.J z v) = 0 := by
  classical
  by_contra hne
  refine h0.not_gt ?_
  obtain ⟨ρ, s, hsupp, h1, hsum⟩ := p1na_surfaceIntegral_eq_sum X
  have hd : ∀ i y, X.areaDens i (fun z => ρ i z • σ z) y = ρ i (X.areaPt i y) * X.areaDens i σ y := fun i y => by
    simp only [NodalSurface.areaDens, _root_.smul_apply, smul_eq_mul]; ring
  have hnn : ∀ i, 0 ≤ᵐ[volume.restrict (extChartAt 𝓘(ℝ, E2) i).target] X.areaDens i fun z => ρ i z • σ z := fun i => by
    have h2 : ∀ᵐ y ∂(volume.restrict (extChartAt 𝓘(ℝ, E2) i).target), y ∉ (extChartAt 𝓘(ℝ, E2) i) '' N :=
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 ((hN.image _).measure_zero _))
    filter_upwards [h2, ae_restrict_mem (isOpen_extChartAt_target i).measurableSet] with y hy hyt
    rw [hd]
    exact mul_nonneg (ρ.nonneg i _) (areaDens_nonneg halt hyt (h _ fun h3 => hy ⟨_, h3, (extChartAt 𝓘(ℝ, E2) i).right_inv hyt⟩))
  have h0' : ∀ i ∈ s, 0 ≤ X.chartIntegral i fun z => ρ i z • σ z := fun i _ => by
    rw [NodalSurface.chartIntegral_eq_areaDens]; exact integral_nonneg_of_ae (hnn i)
  obtain ⟨i, hi, hiz⟩ : ∃ i ∈ s, 0 < ρ i z := by
    by_contra hcon
    push Not at hcon
    have := h1 z ▸ Finset.sum_nonpos hcon
    linarith
  rw [hsum]
  refine Finset.sum_pos' h0' ⟨i, hi, ?_⟩
  rw [NodalSurface.chartIntegral_eq_areaDens, setIntegral_pos_iff_support_of_nonneg_ae (hnn i) (hint i _ (ρ i).contMDiff (hsupp i))]
  set κ := extChartAt 𝓘(ℝ, E2) i with hκ
  have hzs : z ∈ κ.source := hsupp i (subset_tsupport _ hiz.ne')
  have hyt : κ z ∈ κ.target := κ.map_source hzs
  have hpt : X.areaPt i (κ z) = z := κ.left_inv hzs
  have hpos : 0 < X.areaDens i σ (κ z) := by
    refine (areaDens_nonneg halt hyt (h _ (hpt.symm ▸ hz))).lt_of_ne' fun h2 => hne ?_
    have h3 : σ z (X.areaT i (κ z) (areaE 0)) (X.areaT i (κ z) (areaE 1)) = 0 := by
      have h4 : X.areaSgn i (κ z) * σ (X.areaPt i (κ z)) (X.areaT i (κ z) (areaE 0)) (X.areaT i (κ z) (areaE 1)) = 0 := h2
      rw [hpt] at h4
      refine (mul_eq_zero.1 h4).resolve_left fun h5 => ?_
      have h6 : (SignType.sign (X.areaJ i (κ z) (areaE 0) 1) : ℝ) = 0 := h5
      rcases lt_or_gt_of_ne (areaJ_one_ne_zero (X := X) hyt) with h7 | h7
      · rw [sign_neg h7] at h6; norm_num at h6
      · rw [sign_pos h7] at h6; norm_num at h6
    obtain ⟨v', hv'⟩ := p1hc_areaT_surj hyt v
    obtain ⟨w', hw'⟩ := p1hc_areaT_surj hyt (X.j.J z v)
    have h5 : σ z (X.areaT i (κ z) (areaE 1)) (X.areaT i (κ z) (areaE 0)) = 0 := by
      have h6 := halt z (X.areaT i (κ z) (areaE 0) + X.areaT i (κ z) (areaE 1))
      simp only [map_add, _root_.add_apply, halt, h3] at h6
      linarith
    rw [← hw', ← hv', area_decomp v', area_decomp w']
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, halt, h3, h5, smul_zero, add_zero]
  have hcont : ContinuousAt (X.areaDens i fun z => ρ i z • σ z) (κ z) := by
    have e1 : ContinuousAt (fun y => ρ i (X.areaPt i y)) (κ z) := ContinuousAt.comp (g := ρ i) (ρ i).contMDiff.continuous.continuousAt (NodalSurface.continuousAt_areaPt hyt)
    exact (e1.mul (hc i _ hyt (hpt.symm ▸ hz))).congr (Eventually.of_forall fun y => (hd i y).symm)
  have hpos' : 0 < X.areaDens i (fun z => ρ i z • σ z) (κ z) := by rw [hd, hpt]; exact mul_pos hiz hpos
  obtain ⟨O, hO1, hO2, hO3⟩ := _root_.mem_nhds_iff.1 (hcont.eventually (lt_mem_nhds hpos'))
  refine ((hO2.inter (isOpen_extChartAt_target i)).measure_pos volume ⟨κ z, hO3, hyt⟩).trans_le (measure_mono ?_)
  rintro y ⟨hy, hy'⟩
  exact ⟨(hO1 hy).ne', hy'⟩


/-- **The maximum principle.** -/
theorem NodedSurface.eq_zero_of_norm (Y : NodedSurface) [ConnectedSpace Y.S] {P : Set Y.S} (hP : P.Finite) (hne : P.Nonempty) {p : Y.S → ℝ} (hp : ∀ x ∈ P, Tendsto p (𝓝[≠] x) (𝓝 0))
    (h : ∀ y ∉ P, ∃ f : Y.S → CxE 1, (∀ᶠ z in 𝓝 y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, CxE 1) f z ∧ (∀ v, Y.d f z (Y.j.J z v) = Complex.I • Y.d f z v) ∧ |p z| = ‖f z‖)) : ∀ y ∉ P, p y = 0 := by
  classical
  let g : Y.S → ℝ := fun y => if y ∈ P then 0 else |p y|
  have g1 : ∀ y ∈ P, g y = 0 := fun y hy => if_pos hy
  have g2 : ∀ y ∉ P, g y = |p y| := fun y hy => if_neg hy
  have hev : ∀ y ∉ P, ∀ᶠ z in 𝓝 y, z ∉ P := fun y hy => hP.isClosed.isOpen_compl.mem_nhds hy
  have hg : Continuous g := continuous_iff_continuousAt.2 fun y => by
    by_cases hy : y ∈ P
    · rw [continuousAt_iff_punctured_nhds, g1 y hy]
      have h1 : Tendsto (fun z => |p z|) (𝓝[≠] y) (𝓝 0) := by simpa using (hp y hy).abs
      refine h1.congr' ?_
      have h2 : ∀ᶠ z in 𝓝 y, z ∉ P \ {y} := (hP.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
      filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with z hz hz'
      exact (g2 z fun h => hz ⟨h, hz'⟩).symm
    · obtain ⟨f, hf⟩ := h y hy
      refine (hf.self_of_nhds.1.continuousAt.norm).congr ?_
      filter_upwards [hf, hev y hy] with z hz hz'
      rw [g2 z hz', hz.2.2]
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨y₀, -, hy₀⟩ := isCompact_univ.exists_isMaxOn ⟨x₀, mem_univ x₀⟩ hg.continuousOn
  have hM : ∀ y, g y ≤ g y₀ := fun y => hy₀ (mem_univ y)
  suffices h0 : g y₀ = 0 by
    intro y hy
    have h1 := hM y
    rw [h0, g2 y hy] at h1
    exact abs_nonpos_iff.1 h1
  by_contra hne
  have hopen : IsOpen {y | g y = g y₀} := isOpen_iff_mem_nhds.2 fun y (hy : g y = g y₀) => by
    have hyP : y ∉ P := fun h1 => hne (hy.symm.trans (g1 y h1))
    obtain ⟨f, hf⟩ := h y hyP
    obtain ⟨φ, hφ⟩ := Y.exists_isHolChart y
    have hc : Tendsto φ.symm (𝓝 (φ y)) (𝓝 y) := by
      have := φ.continuousAt_symm (φ.map_source hφ.1)
      rwa [ContinuousAt, φ.left_inv hφ.1] at this
    have h1 : ∀ᶠ z in 𝓝 (φ y), DifferentiableAt ℂ (fun z => f (φ.symm z)) z := by
      filter_upwards [hc.eventually hf, φ.open_target.mem_nhds (φ.map_source hφ.1)] with z hz hzt
      exact Y.differentiableAt_chart hφ hzt hz.1 hz.2.1
    have h2 : IsLocalMax (norm ∘ fun z => f (φ.symm z)) (φ y) := by
      filter_upwards [hc.eventually hf, hc.eventually (hev y hyP)] with z hz hz'
      change ‖f (φ.symm z)‖ ≤ ‖f (φ.symm (φ y))‖
      rw [φ.left_inv hφ.1, ← hz.2.2, ← hf.self_of_nhds.2.2, ← g2 _ hz', ← g2 y hyP, hy]
      exact hM _
    have h3 := Complex.eventually_eq_of_isLocalMax_norm h1 h2
    filter_upwards [(φ.continuousAt hφ.1).eventually h3, φ.open_source.mem_nhds hφ.1, hf, hev y hyP] with z hz hzs hz2 hz3
    rw [φ.left_inv hzs, φ.left_inv hφ.1] at hz
    rw [← hy, g2 z hz3, g2 y hyP, hz2.2.2, hz, ← hf.self_of_nhds.2.2]
  have h1 : {y | g y = g y₀} = univ := IsClopen.eq_univ ⟨isClosed_eq hg continuous_const, hopen⟩ ⟨y₀, rfl⟩
  have h2 : x₀ ∈ {y | g y = g y₀} := h1 ▸ mem_univ x₀
  exact hne (h2.symm.trans (g1 x₀ hx₀))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

namespace ChartData

variable {X : ChartData δ}

/-- **The limits at the punctures** of the functions of `(u, ξ_w)`. -/
theorem tendsto_fldPair (𝒜 : Ambient J (emC X.L)) (w : (ZSp δ X.hB X.N) 0) (e : PEnd X.B) (D : PunctData (endSystem δ X.hB) J X.B.a X.B.u e.pt) (hD : D.φ = X.𝓕.𝔅.chart e.pt)
    {F : (Fin X.N → ℝ) × (ℝ × (Fin X.N → ℝ)) → ℝ} (hF : Continuous F) {c : ℝ} (hc : ∀ t, F (endLoop (X := X) (endConst (ZSp.par w) e) (fun t => emC X.L (D.q t)) t) = c) :
    Tendsto (fun y => F (X.fldPair w y)) (𝓝[≠] e.pt) (𝓝 c) := by
  set G := endLoop (X := X) (endConst (ZSp.par w) e) fun t => emC X.L (D.q t) with hG
  have hφ : X.Srf.IsHolChart D.φ e.pt := D.end_.hol
  refine hφ.tendsto_of_polar ?_
  have h1 : P1WiEnd 3 ((endSystem δ X.hB).w 0 e.pt) fun p => X.fldPair w (X.Srf.polar D.φ p) - G p.2 := by
    refine end_of_scalar ((endSystem δ X.hB).w_pos 0 e.pt).le fun ℓ => ?_
    have h1 := D.end_.u_cls (fun q => ℓ (emC X.L q, 0)) ((ℓ.comp (ContinuousLinearMap.inl ℝ _ _)).contDiff.contMDiff.comp 𝒜.emb.contMDiff) 3 0
    have h2 := (end_fldA 𝒜 w e D hD).clm (ℓ.comp (ContinuousLinearMap.inr ℝ (Fin X.N → ℝ) (ℝ × (Fin X.N → ℝ))))
    refine (h1.add h2).congr (s₁ := 0) fun p _ => ?_
    have h3 : ∀ (a a' : Fin X.N → ℝ) (b b' : ℝ × (Fin X.N → ℝ)), ℓ (a, 0) - ℓ (a', 0) + ℓ (0, b - b') = ℓ ((a, b) - (a', b')) := fun a a' b b' => by
      rw [← map_sub, ← map_add]; congr 1; simp
    exact h3 _ _ _ _
  have h2 : Tendsto (fun p => X.fldPair w (X.Srf.polar D.φ p) - G p.2) (comap Prod.fst atTop) (𝓝 0) := tendsto_of_end (by norm_num) ((endSystem δ X.hB).w_pos 0 e.pt) h1
  -- the loop is compact
  have hGc : Continuous G := (endLoop_smooth 𝒜 D _).continuous
  have hper : Function.Periodic G 1 := fun t => by
    have h1 : (fun t => emC X.L (D.q (t + 1))) = fun t => emC X.L (D.q t) := funext fun t => by rw [D.end_.per]
    have h2 : deriv (fun t => emC X.L (D.q t)) (t + 1) = deriv (fun t => emC X.L (D.q t)) t := by rw [← deriv_comp_add_const, h1]
    simp only [hG, endLoop, h2, D.end_.per]
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hGc.continuousOn
  have hM' : ∀ t, ‖G t‖ ≤ M := fun t => by
    obtain ⟨t', ht', he⟩ := hper.exists_mem_Ico₀ one_pos t
    rw [he]; exact hM t' ⟨ht'.1, ht'.2.le⟩
  have hU := (isCompact_closedBall (0 : (Fin X.N → ℝ) × (ℝ × (Fin X.N → ℝ))) (M + 1)).uniformContinuousOn_of_continuous hF.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hU
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨d, hd, h3⟩ := hU ε hε
  filter_upwards [(Metric.tendsto_nhds.1 h2) (min d 1) (lt_min hd one_pos)] with p hp
  rw [dist_zero_right] at hp
  have h4 : ‖X.fldPair w (X.Srf.polar D.φ p)‖ ≤ M + 1 := by
    have := norm_add_le (X.fldPair w (X.Srf.polar D.φ p) - G p.2) (G p.2)
    rw [sub_add_cancel] at this
    linarith [hM' p.2, hp.le.trans (min_le_right d 1)]
  rw [← hc p.2]
  exact h3 _ (mem_closedBall_zero_iff.2 h4) _ (mem_closedBall_zero_iff.2 ((hM' p.2).trans (by linarith))) (by rw [dist_eq_norm]; exact hp.trans_le (min_le_left _ _))

end ChartData

end SFT
