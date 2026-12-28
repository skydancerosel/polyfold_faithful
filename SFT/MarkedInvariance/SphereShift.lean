import SFT.MarkedInvariance.SphereBoxSolutions

/-!
# The change of the value of the marked sphere near a solution

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §§2.4, 9.1, 13.2 and 15.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13.2 and 14.

* `SphereBox.coordMap_center`: the value of the sphere at the centre.
* **`SphereBox.exists_shift`**: near the centre the value of the sphere may be replaced by a near value, and the new solution is near.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.SBLocalization Polyfold.MPolyfold
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15 EpGroupoid

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem Building ChartData StrongPolyfoldBundle SFT.Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {k : ℕ}
  {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {e : E ≃L[ℝ] Par k} {q₁ q₀ qs : Q} {R : CRRep δ}

namespace SphereBox

section Shift

variable {x : R.S.A.Obj} {T : ChartTriv R x} {j : Fin (T.i.X.B.top + 1)} {hX : T.i.X.IsSphereChart j} (B : SphereBox hX T.V' e q₁ q₀ qs) (hc : (T.pt x).1 = T.i.X.center)
  (hz : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → SphereZero γ.cr) (hfree : ∀ {β : Building H 3 (δ.δ 0).δ} (h : β.IsMarked), IsSolutionFor 𝒰 Λ β → ∀ q, IsSolutionFor 𝒰 Λ (β.setSphere h q))

include hc in
theorem coordMap_center : (hX.coordMap B.z B.g (T.pt x).1).1 = valueChart e q₁ qs := by
  change B.g (evCLM T.i.X B.z (T.pt x).1).2 = _
  rw [hc, B.const _ B.z_mem]
  exact B.g_emb qs B.mem_Uq

include hc hfree in
set_option maxHeartbeats 1000000 in
/-- **The value of the sphere may be changed a little**, and the new solution is near the old one. -/
theorem exists_shift {W' : Set R.S.A.Obj} (hW' : W' ∈ 𝓝 x) : ∃ W ∈ 𝓝 x, ∃ W₁ ∈ 𝓝 (hX.coordMap B.z B.g (T.pt x).1).1, ∀ y ∈ W, IsOneSol R 𝒰 Λ y → ∀ t ∈ W₁,
    ∃ y' ∈ W', y' ∈ T.V ∧ (T.pt y').1 ∈ B.O ∧ IsOneSol R 𝒰 Λ y' ∧ hX.coordMap B.z B.g (T.pt y').1 = (t, (hX.coordMap B.z B.g (T.pt y).1).2) := by
  have hxs : x ∈ T.chart.φ.source := by rw [T.chart_source]; exact T.mem
  have hqs : qs ∈ (chartAt E q₁).source := B.Uq_subset B.mem_Uq
  let f : Par k → Q := fun t => (extChartAt 𝓘(ℝ, E) q₁).symm (e.symm t)
  have hf0 : f (valueChart e q₁ qs) = qs := by
    change (extChartAt 𝓘(ℝ, E) q₁).symm (e.symm (e _)) = _
    rw [e.symm_apply_apply, (extChartAt 𝓘(ℝ, E) q₁).left_inv (by rw [extChartAt_source]; exact hqs)]
  have hes : e.symm (valueChart e q₁ qs) = extChartAt 𝓘(ℝ, E) q₁ qs := e.symm_apply_apply _
  have hf : ContinuousAt f (valueChart e q₁ qs) := by
    refine ContinuousAt.comp (g := (extChartAt 𝓘(ℝ, E) q₁).symm) ?_ e.symm.continuous.continuousAt
    rw [hes]
    exact continuousAt_extChartAt_symm' (by rw [extChartAt_source]; exact hqs)
  obtain ⟨M, hM, hMc, hMe⟩ := T.exists_open_model
  rw [hc] at hMc
  -- the points of the chart near `x`
  have hsymm : T.chart.φ.symm (T.chart.φ x) = x := T.chart.φ.symm_apply_apply hxs
  have h1 : Tendsto T.chart.φ.symm (𝓝[T.chart.φ.model.O] (T.chart.φ x)) (𝓝 x) := by
    have h2 := T.chart.φ.continuousOn_invFun _ (T.chart.φ.mapsTo_model x hxs)
    rw [ContinuousWithinAt] at h2
    exact (congrArg (fun a => Tendsto T.chart.φ.symm _ (𝓝 a)) hsymm).mp h2
  obtain ⟨A, hA, hAe⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (h1 hW')
  have hA' : A ∈ 𝓝 T.i.X.center := by
    have h3 : (show T.i.X.Sp 0 from T.chart.φ x) = T.i.X.center := hc
    exact h3 ▸ hA
  have hr := hX.rep_eq_self B.const
  obtain ⟨Bt, hBt, N, hN, hBN⟩ := hX.eventually_rep_val hr hf hf0 (inter_mem (inter_mem hA' (hM.mem_nhds hMc)) (B.isOpen_O.mem_nhds B.center_mem))
  have hUt : ∀ᶠ t in 𝓝 (valueChart e q₁ qs), f t ∈ B.Uq := hf.eventually (B.isOpen_Uq.mem_nhds (hf0.symm ▸ B.mem_Uq))
  have hTt : ∀ᶠ t in 𝓝 (valueChart e q₁ qs), e.symm t ∈ (extChartAt 𝓘(ℝ, E) q₁).target := e.symm.continuous.continuousAt.eventually (by
    rw [hes]
    exact extChartAt_target_mem_nhds' ((extChartAt 𝓘(ℝ, E) q₁).map_source (by rw [extChartAt_source]; exact hqs)))
  have hcont : ContinuousAt (fun y => (T.pt y).1) x := T.chart.φ.continuousOn_toFun.continuousAt (T.chart.φ.isOpen_source.mem_nhds hxs)
  have hW : {y | y ∈ T.V ∧ (T.pt y).1 ∈ N ∧ (T.pt y).1 ∈ B.O} ∈ 𝓝 x := by
    have g1 : T.V ∈ 𝓝 x := by rw [← T.chart_source]; exact T.chart.φ.isOpen_source.mem_nhds hxs
    have g2 : ∀ᶠ y in 𝓝 x, (T.pt y).1 ∈ N ∩ B.O := hcont.eventually (by
      change N ∩ B.O ∈ 𝓝 (T.pt x).1
      rw [hc]; exact inter_mem hN (B.isOpen_O.mem_nhds B.center_mem))
    exact inter_mem g1 g2
  refine ⟨_, hW, {t | t ∈ Bt ∧ f t ∈ B.Uq ∧ e.symm t ∈ (extChartAt 𝓘(ℝ, E) q₁).target}, ?_, ?_⟩
  · rw [B.coordMap_center hc]
    exact inter_mem hBt (inter_mem hUt hTt)
  rintro y ⟨y1, y2, y3⟩ hs t ⟨t1, t2, t3⟩
  obtain ⟨s1, s2⟩ := (isOneSol_iff y1).1 hs
  obtain ⟨⟨⟨r1, r2⟩, r3⟩, r4⟩ := hBN t t1 _ y2
  have hp' := r4 (T.pt y).2
  have hV := hMe _ hp' r2
  obtain ⟨v1, v2, -⟩ := B.solution_rep hfree y3 (T.pt y).2 s1 (f t) hp'
  have happ := apply_symm hp' hV
  have hval : B.g (T.i.X.L.emb (f t)) = t := by
    rw [B.g_emb _ t2]
    change e (extChartAt 𝓘(ℝ, E) q₁ ((extChartAt 𝓘(ℝ, E) q₁).symm (e.symm t))) = t
    rw [(extChartAt 𝓘(ℝ, E) q₁).right_inv t3, e.apply_symm_apply]
  refine ⟨T.chart.φ.symm (hX.rep (f t) (T.pt y).1), hAe ⟨r1, T.mem_chart_O.2 ⟨hp', hV⟩⟩, T.chart_symm_mem hp' hV, ?_, isOneSol_symm hp' hV v1 (v2.trans s2), ?_⟩
  · exact (congrArg (· ∈ B.O) happ).mpr r3
  · refine (congrArg (hX.coordMap B.z B.g) happ).trans ((hX.coordMap_rep B.z_mem B.g (f t) _).trans ?_)
    rw [hval]; rfl

include hc hfree in
/-- The same with the domain of the chart. -/
theorem exists_shift' {W' : Set R.S.A.Obj} (hW' : W' ∈ 𝓝 x) : ∃ W ∈ 𝓝 x, ∃ W₁ ∈ 𝓝 (hX.coordMap B.z B.g (T.pt x).1).1, ∀ y ∈ W, IsOneSol R 𝒰 Λ y → ∀ t ∈ W₁,
    ∃ y' ∈ W', y' ∈ T.chart.φ.source ∧ (T.pt y').1 ∈ B.O ∧ IsOneSol R 𝒰 Λ y' ∧ hX.coordMap B.z B.g (T.pt y').1 = (t, (hX.coordMap B.z B.g (T.pt y).1).2) := by
  rw [T.chart_source]; exact B.exists_shift hc hfree hW'

end Shift

end SphereBox

end SFT
