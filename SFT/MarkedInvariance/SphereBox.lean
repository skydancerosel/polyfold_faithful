import SFT.MarkedInvariance.SphereMap
import SFT.Invariance.SphereGeneralPos
import SFT.MarkedInvariance.UnionCoords

/-!
# A chart with a constant map on the marked sphere, near a solution

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §§2.4 and 13.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13.2 and 14.

* `SphereBox`: a chart of the representative at an object over a building with a marked sphere, which is adapted to the sphere, with functions for the value of the sphere, a domain on which the replacement of the value is controlled, and the class of the building with the value `q₀` as a function of the second part of the coordinates.
* **`exists_sphereBox`**: it exists at each building with a marked sphere on which the Cauchy–Riemann form vanishes.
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

set_option maxHeartbeats 1000000 in
/-- The class of the building with the value `q₀`, as a function of the second part of the coordinates of a chart adapted to the marked sphere. -/
theorem ChartData.IsSphereChart.exists_cls {X : ChartData δ} {j : Fin (X.B.top + 1)} (hX : X.IsSphereChart j) (hA : X.AreaNear) {q₀ : Q} (hq : ∀ z ∈ X.P, (X.K.type z).lev = none → X.B.u z ≠ q₀) :
    ∃ (D : Set (X.Sp 0 × ℝ)) (cls : X.Sp 0 × ℝ → BldSpace δ), @MeasurableSet _ (borel _) D ∧ ContinuousOn cls D ∧
      ∀ᶠ p in 𝓝 X.center, ∀ hp : p ∈ X.O, hX.rest p ∈ D ∧ ∀ h : (glued p hp).IsMarked, cls (hX.rest p) = buildingClass δ ((glued p hp).setSphere h q₀) := by
  classical
  obtain ⟨U, u1, u2, u3, u4, F, -⟩ := hX.exists_chartU hq
  obtain ⟨ρ, hρe⟩ : ∃ ρ : X.Sp 0 × ℝ → (hX.chartU hq u1 u2 u3 u4).Sp 0, ρ = hX.valMap q₀ := ⟨_, rfl⟩
  have hρ : Continuous ρ := hρe ▸ hX.continuous_valMap q₀
  obtain ⟨M, hM, hMe⟩ : ∃ M : Set ((hX.chartU hq u1 u2 u3 u4).Sp 0), @MeasurableSet _ (borel _) M ∧ M = (hX.chartU hq u1 u2 u3 u4).O := ⟨_, (hX.chartU hq u1 u2 u3 u4).measurableSet_O, rfl⟩
  refine ⟨ρ ⁻¹' (hX.chartU hq u1 u2 u3 u4).O, fun v => if hv : ρ v ∈ (hX.chartU hq u1 u2 u3 u4).O then buildingClass δ (glued (X := hX.chartU hq u1 u2 u3 u4) (ρ v) hv) else buildingClass δ (bld X.hB), ?_, fun v hv => ?_, ?_⟩
  · rw [← hMe]; exact hρ.borel_measurable hM
  · have h1 := ChartData.tendsto_buildingClass F (l := 𝓝[ρ ⁻¹' (hX.chartU hq u1 u2 u3 u4).O] v) (g := ρ) hv (hρ.continuousAt.mono_left nhdsWithin_le_nhds)
      (c := fun v => if hv : ρ v ∈ (hX.chartU hq u1 u2 u3 u4).O then buildingClass δ (glued (X := hX.chartU hq u1 u2 u3 u4) (ρ v) hv) else buildingClass δ (bld X.hB))
      (eventually_nhdsWithin_of_forall fun w hw => ⟨hw, dif_pos hw⟩)
    rw [ContinuousWithinAt]
    refine (congrArg (fun c => Tendsto _ _ (𝓝 c)) (dif_pos hv)).mpr h1
  · have h1 : ∀ᶠ p in 𝓝 X.center, hX.rep q₀ p ∈ U := (hX.continuous_rep q₀).continuousAt.eventually (u1.mem_nhds u2)
    filter_upwards [h1, hA] with p hpU ha hp
    have h2 : ρ (hX.rest p) = hX.rep q₀ p := (congrFun hρe _).trans (hX.rep_eq_valMap q₀ p).symm
    have h3 : hX.rep q₀ p ∈ (hX.chartU hq u1 u2 u3 u4).O := hX.rep_mem_chartU hq u1 u2 u3 u4 hp hpU
    have h4 : ρ (hX.rest p) ∈ (hX.chartU hq u1 u2 u3 u4).O := h2 ▸ h3
    refine ⟨h4, fun h => (dif_pos h4).trans ?_⟩
    obtain ⟨f, -⟩ := hX.exists_iso_glued_val hq q₀ hp (hX.rep_mem_of_mem hq hp (u4 hpU)) (hX.sphereSet_glued hp (ha hp)) h
    refine Eq.trans ?_ (buildingClass_eq.2 ⟨f⟩).symm
    have h5 : ∀ (p' : (hX.chartU hq u1 u2 u3 u4).Sp 0) (g1 : p' ∈ (hX.chartU hq u1 u2 u3 u4).O), p' = hX.rep q₀ p → buildingClass δ (glued (X := hX.chartU hq u1 u2 u3 u4) p' g1) = buildingClass δ (glued (X := hX.chart q₀ hq) (hX.rep q₀ p) (hX.rep_mem_of_mem hq hp (u4 hpU))) := by
      rintro _ g1 rfl; rfl
    exact h5 _ h4 h2

variable {X : ChartData δ} {j : Fin (X.B.top + 1)} (hX : X.IsSphereChart j) (V' : Set X.Space)

/-- **A chart which is adapted to the marked sphere**, at a building whose sphere has the value `qs`, with functions for the value and the rest. -/
structure SphereBox (e : E ≃L[ℝ] Par k) (q₁ q₀ qs : Q) where
  z : (NodedSurface.sigma X.Y).S
  hz : z ∈ X.B.sphereMark
  g : RN X.N → Par k
  G : Par k → RN X.N
  hg : ContDiff ℝ ∞ g
  Uq : Set Q
  isOpen_Uq : IsOpen Uq
  mem_Uq : qs ∈ Uq
  Uq_subset : Uq ⊆ (chartAt E q₁).source
  g_emb : ∀ q ∈ Uq, g (X.L.emb q) = valueChart e q₁ q
  G_value : ∀ q ∈ (chartAt E q₁).source, G (valueChart e q₁ q) = X.L.emb q ∧ DifferentiableAt ℝ G (valueChart e q₁ q)
  const : ∀ y ∈ X.sph, evCLM X y X.center = (hX.levCLM X.center, X.L.emb qs)
  D : Set (X.Sp 0 × ℝ)
  cls : X.Sp 0 × ℝ → BldSpace δ
  measurable_D : @MeasurableSet _ (borel _) D
  continuousOn_cls : ContinuousOn cls D
  O : Set (X.Sp 0)
  isOpen_O : IsOpen O
  center_mem : X.center ∈ O
  areas : ∀ p ∈ O, ∀ hp : p ∈ X.O, SameAreas (X.𝓕.agrees_parO p) H X.B.u (glued p hp).data.u
  value : ∀ p ∈ O, ∀ q, (evCLM X z p).2 = X.L.emb q → q ∈ Uq
  rep_mem : ∀ p ∈ O, p ∈ X.O → ∃ hp' : hX.rep qs p ∈ X.O, (ULift.up ⟨hX.rep qs p, hp'⟩ : X.Space) ∈ V'
  cls_eq : ∀ p ∈ O, ∀ hp : p ∈ X.O, hX.rest p ∈ D ∧ ∀ h : (glued p hp).IsMarked, cls (hX.rest p) = buildingClass δ ((glued p hp).setSphere h q₀)

omit hX in
set_option maxHeartbeats 1000000 in
/-- **Such a chart exists** at each building with a marked sphere on which the Cauchy–Riemann form vanishes. -/
theorem exists_sphereBox (e : E ≃L[ℝ] Par k) {q₁ qs : Q} (q₀ : Q) {R : CRRep δ} {x₀ : R.S.A.X.PObj.Level 1} {α : Building H 3 (δ.δ 0).δ} (hα : R.g (R.S.A.X.PObj.levelVal 1 x₀) = buildingClass δ α) (h : α.IsMarked) (hz : SphereZero α.cr)
    (hq : α.HasMarkValue qs) (hq₁ : qs ∈ (chartAt E q₁).source) : ∃ (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x₀)) (j : Fin (T.i.X.B.top + 1)) (hX : T.i.X.IsSphereChart j), (T.pt (R.S.A.X.PObj.levelVal 1 x₀)).1 = T.i.X.center ∧ Nonempty (SphereBox hX T.V' e q₁ q₀ qs) := by
  obtain ⟨T⟩ := ChartTriv.nonempty R (R.S.A.X.PObj.levelVal 1 x₀)
  obtain ⟨f₀⟩ := buildingClass_eq.1 (hα.symm.trans (buildingClass_bld T T.mem).symm)
  obtain ⟨i, j, hX, hA, ⟨e'⟩, hq₀, -⟩ := exists_sphereCRChart α h q₀
  obtain ⟨t⟩ := exists_trivAt (T.rep T.mem) (f₀.symm.trans e'.symm)
  clear f₀ T
  -- the centre
  obtain ⟨Φ, -⟩ := i.X.exists_isoCenter
  have hac := hA.self_of_nhds i.X.center_mem
  obtain ⟨f⟩ : Nonempty (Building.Iso α (glued i.X.center i.X.center_mem)) := by
    have h1 := (t.toTriv.g_eq t.toTriv.mem).symm.trans hα
    have h2 : t.toTriv.pt (R.S.A.X.PObj.levelVal 1 x₀) = ⟨i.X.center, i.X.center_mem⟩ := congrArg ULift.down t.center
    rw [h2] at h1
    exact buildingClass_eq.1 h1.symm
  have hz' : SphereZero (glued i.X.center i.X.center_mem).cr := by
    rw [← actCLE_cr f]; exact hz.iso f
  obtain ⟨q, hc, hqm⟩ := hX.exists_const_glued i.X.center_mem hac hz'
  obtain ⟨z, hzm⟩ := hX.marked.nonempty_mark
  have hqq : q = qs := by
    have h1 : ChartData.pr i.X.center z ∈ (glued i.X.center i.X.center_mem).data.sphereMark := by rw [sphereMark_glued _ hac]; exact ⟨z, hzm, rfl⟩
    exact (hqm _ h1).symm.trans (hq.iso f _ h1)
  subst hqq
  -- the functions for the value
  obtain ⟨g, G, Uq, hg, hUo, hqU, hUs, hgv, hG⟩ := exists_valueFn e (V := RN i.X.N) (.of_compactSpace i.X.L.smooth i.X.L.embedding.injective i.X.L.immersion) hq₁
  obtain ⟨W, hW, hWe⟩ := i.X.L.embedding.isInducing.isOpen_iff.1 hUo
  obtain ⟨D, cls, hD, hcls, hDe⟩ := hX.exists_cls hA hq₀
  obtain ⟨M, hM, hMc, hMe⟩ := t.toTriv.exists_open_model
  have hMc' : i.X.center ∈ M := by
    have h2 : (t.toTriv.pt (R.S.A.X.PObj.levelVal 1 x₀)).1 = i.X.center := congrArg (fun q : i.X.Space => q.down.1) t.center
    rwa [h2] at hMc
  have hr := hX.rep_eq_self hc
  obtain ⟨B, hB, N, hN, hBN⟩ := hX.eventually_rep_val hr (f := _root_.id) (t₀ := q) continuousAt_id rfl (hM.mem_nhds hMc')
  have hW' : ∀ᶠ p in 𝓝 i.X.center, (evCLM i.X z p).2 ∈ W := by
    refine (continuous_snd.comp (evCLM i.X z).continuous).continuousAt.eventually (hW.mem_nhds ?_)
    change (evCLM i.X z i.X.center).2 ∈ W
    rw [hc z (mark_subset_sphereSet (α := bld i.X.hB) hzm)]
    exact hWe.superset hqU
  obtain ⟨O, hO, hOo, hOc⟩ := _root_.mem_nhds_iff.1 (inter_mem (inter_mem hA hDe) (inter_mem hN hW'))
  refine ⟨t.toTriv, j, hX, congrArg (fun q : i.X.Space => q.down.1) t.center, ⟨z, hzm, g, G, hg, Uq, hUo, hqU, hUs, hgv, hG, hc, D, cls, hD, hcls, O, hOo, hOc, fun p hp => (hO hp).1.1, fun p hp q' hq' => ?_, fun p hp hpO => ?_, fun p hp => (hO hp).1.2⟩⟩
  · refine hWe.subset ?_
    change i.X.L.emb q' ∈ W
    rw [← hq']; exact (hO hp).2.2
  · have h1 := hBN q (mem_of_mem_nhds hB) p (hO hp).2.1
    exact ⟨h1.2 hpO, hMe _ _ h1.1⟩

end SFT
