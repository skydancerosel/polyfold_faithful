import GWMemoir.NodeSaMfd

/-!
# A set identified with the Riemann sphere, as a Riemann surface

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (the glued surfaces
`S_a`, pp. 13–20).

`GWMemoir.NodeSaMfd` gives the glued surface `S_a` of the standard small disk structure the
smooth structure and the complex structure `j(a)` for which the identification `Φ_a : S_a → S²`
is a holomorphic diffeomorphism.  Here the same construction is written for any type `X` with a
bijection `e : X ≃ S²`, on the type synonym `SdlJT e`, so that it applies to the glued surfaces
of other small disk structures (`GWMemoir.SaDiskLowJHolo`).

* `SdlJT e`: compact, Hausdorff, connected, a smooth surface (`ChartedSpace E2`,
  `IsManifold 𝓘(ℝ, E2) ∞`), with charts those of `S²` read through `e`.
* **`sdlJ_diffeo e`**: `e` as a diffeomorphism, with derivative the identity in the charts
  (`sdlJ_mfderiv`).
* **`sdlJ_j e`**: the complex structure `jStdMap ∘ e`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

/-- **A set identified with `S²` by `e`**, as a type of its own. -/
def SdlJT {X : Type} (_e : X ≃ S2) : Type := X

variable {X : Type} (e : X ≃ S2)

instance : TopologicalSpace (SdlJT e) := TopologicalSpace.induced (e : X → S2) inferInstance

/-- `e` as a homeomorphism. -/
def sdlJ_homeo : SdlJT e ≃ₜ S2 where
  toEquiv := e
  continuous_toFun := continuous_induced_dom
  continuous_invFun := by
    change @Continuous S2 (SdlJT e) _ _ e.symm
    refine continuous_induced_rng.2 ?_
    exact continuous_id.congr fun y => (e.apply_symm_apply y).symm

lemma sdlJ_homeo_apply (x : SdlJT e) : sdlJ_homeo e x = e x := rfl

instance : T2Space (SdlJT e) := (sdlJ_homeo e).isEmbedding.t2Space

instance : CompactSpace (SdlJT e) := (sdlJ_homeo e).symm.compactSpace

instance : ConnectedSpace (SdlJT e) :=
  (sdlJ_homeo e).symm.surjective.connectedSpace (sdlJ_homeo e).symm.continuous

local notation "hΦ" => sdlJ_homeo e

instance : ChartedSpace E2 (SdlJT e) where
  atlas := {f | ∃ c ∈ atlas E2 S2, f = (hΦ).toOpenPartialHomeomorph ≫ₕ c}
  chartAt x := (hΦ).toOpenPartialHomeomorph ≫ₕ chartAt E2 (hΦ x)
  mem_chart_source x := by simp [mem_chart_source]
  chart_mem_atlas x := ⟨_, chart_mem_atlas E2 _, rfl⟩

lemma sdlJ_chartAt (x : SdlJT e) :
    chartAt E2 x = (hΦ).toOpenPartialHomeomorph ≫ₕ chartAt E2 (hΦ x) := rfl

lemma sdlJ_trans_symm_trans (c c' : OpenPartialHomeomorph S2 E2) :
    ((hΦ).toOpenPartialHomeomorph ≫ₕ c).symm ≫ₕ ((hΦ).toOpenPartialHomeomorph ≫ₕ c') =
      c.symm ≫ₕ c' := by
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc,
    ← OpenPartialHomeomorph.trans_assoc (hΦ).toOpenPartialHomeomorph.symm,
    ← Homeomorph.symm_toOpenPartialHomeomorph, ← Homeomorph.trans_toOpenPartialHomeomorph,
    Homeomorph.symm_trans_self, Homeomorph.refl_toOpenPartialHomeomorph,
    OpenPartialHomeomorph.refl_trans]

/-- **`SdlJT e` is a smooth surface.** -/
instance : IsManifold 𝓘(ℝ, E2) ∞ (SdlJT e) where
  compatible := by
    rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
    rw [sdlJ_trans_symm_trans]
    exact HasGroupoid.compatible hc hc'

theorem sdlJ_contMDiff : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (hΦ : SdlJT e → S2) := by
  intro x
  set c := chartAt E2 (hΦ x)
  have hx : x ∈ (chartAt E2 x).source := mem_chart_source E2 x
  have hcx : (chartAt E2 x) x ∈ c.target := c.map_source (mem_chart_source E2 (hΦ x))
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt E2 x) x :=
    contMDiffOn_chart.contMDiffAt ((chartAt E2 x).open_source.mem_nhds hx)
  have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ c.symm ((chartAt E2 x) x) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hcx)
  refine (h2.comp x h1).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt E2 x).open_source.mem_nhds hx] with y hy
  have hy' : hΦ y ∈ c.source := by simpa [sdlJ_chartAt] using hy
  exact (c.left_inv hy').symm

theorem sdlJ_contMDiff_symm : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ ((hΦ).symm : S2 → SdlJT e) := by
  intro y
  set x := (hΦ).symm y
  have hxy : hΦ x = y := (hΦ).apply_symm_apply y
  set c := chartAt E2 (hΦ x) with hc
  have hy : y ∈ c.source := by
    have := mem_chart_source E2 (hΦ x)
    rw [← hc] at this
    rwa [hxy] at this
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ c y :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hy)
  have hcy : c y ∈ (chartAt E2 x).target := by
    rw [sdlJ_chartAt, ← hc, OpenPartialHomeomorph.trans_target]
    exact ⟨c.map_source hy, trivial⟩
  have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt E2 x).symm (c y) :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt E2 x).open_target.mem_nhds hcy)
  refine (h2.comp y h1).congr_of_eventuallyEq ?_
  filter_upwards [c.open_source.mem_nhds hy] with y' hy'
  change (hΦ).symm y' = (hΦ).symm (c.symm (c y'))
  rw [c.left_inv hy']

/-- **`e` as a diffeomorphism `SdlJT e → S²`.** -/
def sdlJ_diffeo : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) (SdlJT e) S2 ∞ where
  toEquiv := e
  contMDiff_toFun := sdlJ_contMDiff e
  contMDiff_invFun := sdlJ_contMDiff_symm e

lemma sdlJ_diffeo_apply (x : SdlJT e) : sdlJ_diffeo e x = e x := rfl

/-- **In the charts, `e` has derivative the identity.** -/
theorem sdlJ_mfderiv (x : SdlJT e) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (sdlJ_diffeo e : SdlJT e → S2) x = ContinuousLinearMap.id ℝ E2 := by
  have hmd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (sdlJ_diffeo e : SdlJT e → S2) x :=
    (sdlJ_contMDiff e x).mdifferentiableAt (by simp)
  have h : writtenInExtChartAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) x (sdlJ_diffeo e : SdlJT e → S2)
      =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E2) x x)] id := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, E2)) (hΦ x)] with z hz
    change extChartAt 𝓘(ℝ, E2) (hΦ x) (hΦ ((hΦ).symm ((extChartAt 𝓘(ℝ, E2) (hΦ x)).symm z)))
      = z
    rw [(hΦ).apply_symm_apply]
    exact (extChartAt 𝓘(ℝ, E2) (hΦ x)).right_inv hz
  rw [hmd.mfderiv]
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  rw [h.fderiv_eq, fderiv_id]

lemma sdlJ_tcc (x y z : SdlJT e) :
    (tangentBundleCore 𝓘(ℝ, E2) (SdlJT e)).coordChange (achart E2 x) (achart E2 y) z =
      (tangentBundleCore 𝓘(ℝ, E2) S2).coordChange (achart E2 (hΦ x)) (achart E2 (hΦ y))
        (hΦ z) := by
  change tangentCoordChange 𝓘(ℝ, E2) x y z = tangentCoordChange 𝓘(ℝ, E2) (hΦ x) (hΦ y) (hΦ z)
  rw [tangentCoordChange_def, tangentCoordChange_def]
  congr 1
  funext w
  change extChartAt 𝓘(ℝ, E2) (hΦ y) (hΦ ((hΦ).symm ((extChartAt 𝓘(ℝ, E2) (hΦ x)).symm w))) =
    extChartAt 𝓘(ℝ, E2) (hΦ y) ((extChartAt 𝓘(ℝ, E2) (hΦ x)).symm w)
  rw [(hΦ).apply_symm_apply]

/-- **The complex structure of `SdlJT e`**, that of `S²` read through `e`. -/
def sdlJ_j : AlmostComplexStructure E2 (SdlJT e) where
  J x := jStdMap (hΦ x)
  sq x := jStdMap_sq _
  smooth x₀ := by
    have hS := (jStdMap_smooth (hΦ x₀)).comp x₀ (sdlJ_contMDiff e x₀)
    refine hS.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt E2 x₀).open_source.mem_nhds (mem_chart_source E2 x₀)] with x hx
    have hx' : hΦ x ∈ (chartAt E2 (hΦ x₀)).source := by simpa [sdlJ_chartAt] using hx
    change inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id (fun x => jStdMap (hΦ x)) x₀ x =
      inTangentCoordinates 𝓘(ℝ, E2) 𝓘(ℝ, E2) id id jStdMap (hΦ x₀) (hΦ x)
    rw [inTangentCoordinates_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) id id _ hx hx,
      inTangentCoordinates_eq (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) id id jStdMap hx' hx']
    simp only [id_eq]
    rw [sdlJ_tcc, sdlJ_tcc]

lemma sdlJ_j_apply (x : SdlJT e) : (sdlJ_j e).J x = jStdMap (e x) := rfl

end GWMemoir
