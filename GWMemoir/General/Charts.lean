import GWMemoir.General.TransversalDisc
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth charts with values in a normed space, and differentials in coordinates

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §3.1 (pp. 62–66): the charts `ψ_w` of the target and the discs `D_z` of the domain are
read in smooth charts with values in `ℝ^{2n}` and `ℂ`.  This file collects what is needed about
such charts on a manifold `M` modelled on a normed space `V` (without boundary).

## Main results

* `dAt f x : V →L[ℝ] V'`: the differential of `f : M → N` in the tangent coordinates at `x` and
  `f x`; the chain rule `dAt_comp`.
* `IsSmoothChart e`: an open partial homeomorphism `e : M → F` which is smooth with smooth inverse;
  `dAt_symm_dAt`, `dAt_dAt_symm`: its differential is invertible; `isSmoothChart_chartAt`,
  `IsSmoothChart.trans`.
* **`exists_centred_chart`**: every neighbourhood of a point contains the source of a smooth
  chart centred at the point whose target is the whole space.
* `exists_disjoint_centred_charts`: such charts at the points of a finite set, with pairwise
  disjoint closures of the sources (Definition 3.6 (2)).
* `contDiffAt_reading`, `fderiv_reading`: a map read in two smooth charts and its derivative.
-/

set_option maxSynthPendingDepth 3

open Set Function Filter Metric
open scoped Topology ContDiff Manifold

noncomputable section

namespace GWMemoir.General

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {N : Type*} [TopologicalSpace N] [ChartedSpace V' N]
  {V'' : Type*} [NormedAddCommGroup V''] [NormedSpace ℝ V'']
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace V'' N']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-! ## 1. Differentials in tangent coordinates -/

/-- The differential `T_x f`, as a linear map between the model spaces. -/
def dAt (f : M → N) (x : M) : V →L[ℝ] V' := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V') f x

/-- The chain rule. -/
theorem dAt_comp {f : M → N} {g : N → N'} {x : M}
    (hg : MDifferentiableAt 𝓘(ℝ, V') 𝓘(ℝ, V'') g (f x))
    (hf : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V') f x) :
    (dAt (fun y => g (f y)) x : V →L[ℝ] V'') = (dAt g (f x) : V' →L[ℝ] V'').comp (dAt f x) :=
  mfderiv_comp x hg hf

theorem dAt_congr {f g : M → N} {x : M} (h : f =ᶠ[𝓝 x] g) :
    (dAt f x : V →L[ℝ] V') = dAt g x := h.mfderiv_eq

theorem dAt_id (x : M) : (dAt (fun y : M => y) x : V →L[ℝ] V) = ContinuousLinearMap.id ℝ V :=
  mfderiv_id

theorem dAt_eq_fderiv (f : F → F') (x : F) : (dAt f x : F →L[ℝ] F') = fderiv ℝ f x :=
  mfderiv_eq_fderiv

/-! ## 2. Smooth charts -/

variable (V) in
/-- A smooth chart of `M` with values in the normed space `F`. -/
structure IsSmoothChart (e : OpenPartialHomeomorph M F) : Prop where
  smooth : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, F) ∞ e e.source
  smooth_symm : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ e.symm e.target

namespace IsSmoothChart

variable {e : OpenPartialHomeomorph M F} (h : IsSmoothChart V e)
include h

theorem contMDiffAt {x : M} (hx : x ∈ e.source) : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, F) ∞ e x :=
  h.smooth.contMDiffAt (e.open_source.mem_nhds hx)

theorem contMDiffAt_symm {y : F} (hy : y ∈ e.target) :
    ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ e.symm y :=
  h.smooth_symm.contMDiffAt (e.open_target.mem_nhds hy)

theorem mdiff {x : M} (hx : x ∈ e.source) : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, F) e x :=
  (h.contMDiffAt hx).mdifferentiableAt (by simp)

theorem mdiff_symm {y : F} (hy : y ∈ e.target) : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, V) e.symm y :=
  (h.contMDiffAt_symm hy).mdifferentiableAt (by simp)

/-- `T(e⁻¹) ∘ Te = id`. -/
theorem dAt_symm_dAt {x : M} (hx : x ∈ e.source) (v : V) :
    (dAt e.symm (e x) : F →L[ℝ] V) ((dAt e x : V →L[ℝ] F) v) = v := by
  have h1 := dAt_comp (h.mdiff_symm (e.map_source hx)) (h.mdiff hx)
  have h2 : (dAt (fun y => e.symm (e y)) x : V →L[ℝ] V) = ContinuousLinearMap.id ℝ V := by
    rw [← dAt_id x]
    exact dAt_congr (by filter_upwards [e.open_source.mem_nhds hx] with y hy using e.left_inv hy)
  rw [h2] at h1
  exact (congrArg (fun T : V →L[ℝ] V => T v) h1).symm

/-- `Te ∘ T(e⁻¹) = id`. -/
theorem dAt_dAt_symm {x : M} (hx : x ∈ e.source) (w : F) :
    (dAt e x : V →L[ℝ] F) ((dAt e.symm (e x) : F →L[ℝ] V) w) = w := by
  have hx' : e.symm (e x) = x := e.left_inv hx
  have h1 := dAt_comp (x := e x) (f := e.symm) (g := e) (by rw [hx']; exact h.mdiff hx)
    (h.mdiff_symm (e.map_source hx))
  have h2 : (dAt (fun y => e (e.symm y)) (e x) : F →L[ℝ] F) = ContinuousLinearMap.id ℝ F := by
    rw [← dAt_id (e x)]
    exact dAt_congr (by
      filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with y hy using e.right_inv hy)
  rw [h2, hx'] at h1
  exact (congrArg (fun T : F →L[ℝ] F => T w) h1).symm

theorem dAt_injective {x : M} (hx : x ∈ e.source) : Injective (dAt e x : V →L[ℝ] F) :=
  LeftInverse.injective (h.dAt_symm_dAt hx)

theorem dAt_surjective {x : M} (hx : x ∈ e.source) : Surjective (dAt e x : V →L[ℝ] F) :=
  RightInverse.surjective (h.dAt_dAt_symm hx)

theorem dAt_symm_injective {x : M} (hx : x ∈ e.source) :
    Injective (dAt e.symm (e x) : F →L[ℝ] V) :=
  LeftInverse.injective (h.dAt_dAt_symm hx)

theorem dAt_symm_surjective {x : M} (hx : x ∈ e.source) :
    Surjective (dAt e.symm (e x) : F →L[ℝ] V) :=
  RightInverse.surjective (h.dAt_symm_dAt hx)

/-- Smooth charts composed with smooth changes of coordinates. -/
theorem trans {e' : OpenPartialHomeomorph F F'} (h' : ContDiffOn ℝ ∞ e' e'.source)
    (h'' : ContDiffOn ℝ ∞ e'.symm e'.target) : IsSmoothChart V (e.trans e') where
  smooth := by
    refine (h'.contMDiffOn.comp (h.smooth.mono ?_) ?_)
    · rw [OpenPartialHomeomorph.trans_source]; exact inter_subset_left
    · rw [OpenPartialHomeomorph.trans_source]; exact fun x hx => hx.2
  smooth_symm := by
    rw [OpenPartialHomeomorph.coe_trans_symm]
    refine h.smooth_symm.comp (h''.contMDiffOn.mono ?_) ?_
    · rw [OpenPartialHomeomorph.trans_target]; exact inter_subset_left
    · rw [OpenPartialHomeomorph.trans_target]; exact fun x hx => hx.2

end IsSmoothChart

theorem isSmoothChart_chartAt [IsManifold 𝓘(ℝ, V) ∞ M] (x : M) :
    IsSmoothChart V (chartAt V x) :=
  ⟨contMDiffOn_chart, contMDiffOn_chart_symm⟩

/-- **Centred charts onto the whole space**: every neighbourhood of `x` contains the source of a
smooth chart `ψ : R → V` with `ψ(x) = 0` and `ψ(R) = V` (`V` a Euclidean space). -/
theorem exists_centred_chart {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] (x : Q)
    {W : Set Q} (hW : W ∈ 𝓝 x) :
    ∃ ψ : OpenPartialHomeomorph Q E, IsSmoothChart E ψ ∧ x ∈ ψ.source ∧ ψ x = 0 ∧
      ψ.target = univ ∧ ψ.source ⊆ W := by
  set c := chartAt E x with hc
  have hx : x ∈ c.source := mem_chart_source E x
  have h1 : c.target ∩ c.symm ⁻¹' W ∈ 𝓝 (c x) :=
    inter_mem (c.open_target.mem_nhds (c.map_source hx))
      ((c.continuousAt_symm (c.map_source hx)).preimage_mem_nhds (by rwa [c.left_inv hx]))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 h1
  set b := OpenPartialHomeomorph.univBall (E := E) (c x) r with hb
  have hbt : b.target = ball (c x) r := OpenPartialHomeomorph.univBall_target _ hr
  have hbs : b.source = univ := OpenPartialHomeomorph.univBall_source _ _
  refine ⟨c.trans b.symm, (isSmoothChart_chartAt x).trans ?_ ?_, ?_, ?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.symm_source, hbt]
    exact OpenPartialHomeomorph.contDiffOn_univBall_symm
  · rw [OpenPartialHomeomorph.symm_symm]
    exact (OpenPartialHomeomorph.contDiff_univBall (n := ⊤) (c := c x) (r := r)).contDiffOn
  · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, hbt]
    exact ⟨hx, mem_ball_self hr⟩
  · rw [OpenPartialHomeomorph.coe_trans, comp_apply]
    exact OpenPartialHomeomorph.univBall_symm_apply_center (c x) r
  · rw [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target, hbs, univ_inter,
      OpenPartialHomeomorph.symm_symm, eq_univ_iff_forall]
    intro v
    have : b v ∈ ball (c x) r := hbt ▸ b.map_source (hbs ▸ mem_univ v)
    exact (hball this).1
  · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, hbt]
    rintro y ⟨hy, hy'⟩
    have := (hball hy').2
    rwa [mem_preimage, c.left_inv hy] at this

/-- **Memoir Definition 3.6 (2)**, the charts: at the points of a finite set `W` there are smooth
centred charts onto the whole space, with pairwise disjoint closures of the sources. -/
theorem exists_disjoint_centred_charts {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Q : Type*} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q]
    [IsManifold 𝓘(ℝ, E) ∞ Q] {W : Set Q} (hW : W.Finite) :
    ∃ ψ : Q → OpenPartialHomeomorph Q E, (∀ w, IsSmoothChart E (ψ w) ∧ w ∈ (ψ w).source ∧
      ψ w w = 0 ∧ (ψ w).target = univ) ∧ W.PairwiseDisjoint fun w => closure (ψ w).source := by
  have : LocallyCompactSpace Q := ChartedSpace.locallyCompactSpace E Q
  obtain ⟨U, hU, hdisj⟩ := hW.t2_separation
  choose C hC hCc hCU using fun w =>
    exists_mem_nhds_isClosed_subset ((hU w).2.mem_nhds (hU w).1)
  choose ψ h1 h2 h3 h4 h5 using fun w => exists_centred_chart (E := E) w (hC w)
  refine ⟨ψ, fun w => ⟨h1 w, h2 w, h3 w, h4 w⟩, hdisj.mono fun w => ?_⟩
  exact (closure_minimal (h5 w) (hCc w)).trans (hCU w)

/-- Every chart of the maximal atlas is a smooth chart. -/
theorem isSmoothChart_of_mem_maximalAtlas [IsManifold 𝓘(ℝ, V) ∞ M] {e : OpenPartialHomeomorph M V}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ M) : IsSmoothChart V e :=
  ⟨contMDiffOn_of_mem_maximalAtlas he, contMDiffOn_symm_of_mem_maximalAtlas he⟩

/-! ## 3. Maps read in charts -/

section Reading

variable {κ : OpenPartialHomeomorph M F} (hκ : IsSmoothChart V κ)
  {ψ : OpenPartialHomeomorph N F'} (hψ : IsSmoothChart V' ψ) {u : M → N} {y : F}
include hκ hψ

/-- The reading `ψ ∘ u ∘ κ⁻¹` of a `C¹` map is `C¹`. -/
theorem contDiffAt_reading (hy : y ∈ κ.target) (hu : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V') 1 u (κ.symm y))
    (huy : u (κ.symm y) ∈ ψ.source) : ContDiffAt ℝ 1 (fun z => ψ (u (κ.symm z))) y := by
  rw [← contMDiffAt_iff_contDiffAt]
  have h1 : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, V) 1 κ.symm y := (hκ.contMDiffAt_symm hy).of_le (by simp)
  have h2 : ContMDiffAt 𝓘(ℝ, V') 𝓘(ℝ, F') 1 ψ (u (κ.symm y)) :=
    (hψ.contMDiffAt huy).of_le (by simp)
  exact h2.comp y (hu.comp y h1)

/-- The reading of a map differentiable at a point is differentiable. -/
theorem differentiableAt_reading (hy : y ∈ κ.target)
    (hu : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V') u (κ.symm y)) (huy : u (κ.symm y) ∈ ψ.source) :
    DifferentiableAt ℝ (fun z => ψ (u (κ.symm z))) y := by
  rw [← mdifferentiableAt_iff_differentiableAt]
  exact (hψ.mdiff huy).comp y (hu.comp y (hκ.mdiff_symm hy))

/-- The derivative of the reading is `Tψ ∘ Tu ∘ T(κ⁻¹)`. -/
theorem fderiv_reading (hy : y ∈ κ.target)
    (hu : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V') u (κ.symm y)) (huy : u (κ.symm y) ∈ ψ.source) :
    fderiv ℝ (fun z => ψ (u (κ.symm z))) y =
      (dAt ψ (u (κ.symm y)) : V' →L[ℝ] F').comp
        ((dAt u (κ.symm y) : V →L[ℝ] V').comp (dAt κ.symm y : F →L[ℝ] V)) := by
  rw [← dAt_eq_fderiv,
    dAt_comp (f := fun z => u (κ.symm z)) (g := ψ) (hψ.mdiff huy) (hu.comp y (hκ.mdiff_symm hy)),
    dAt_comp (f := κ.symm) (g := u) hu (hκ.mdiff_symm hy)]

/-- The derivative of the reading is injective iff `Tu` is. -/
theorem injective_fderiv_reading (hy : y ∈ κ.target)
    (hu : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V') u (κ.symm y)) (huy : u (κ.symm y) ∈ ψ.source) :
    Injective (fderiv ℝ (fun z => ψ (u (κ.symm z))) y) ↔
      Injective (dAt u (κ.symm y) : V →L[ℝ] V') := by
  have hs := κ.map_target hy
  have hinj : Injective (dAt κ.symm y : F →L[ℝ] V) := by
    have := hκ.dAt_symm_injective hs
    rwa [κ.right_inv hy] at this
  have hsurj : Surjective (dAt κ.symm y : F →L[ℝ] V) := by
    have := hκ.dAt_symm_surjective hs
    rwa [κ.right_inv hy] at this
  rw [fderiv_reading hκ hψ hy hu huy]
  constructor
  · intro h a b hab
    obtain ⟨a', rfl⟩ := hsurj a
    obtain ⟨b', rfl⟩ := hsurj b
    exact congrArg _ (h (by simp only [ContinuousLinearMap.comp_apply, hab]))
  · intro h
    exact (hψ.dAt_injective huy).comp (h.comp hinj)

/-- The image of the derivative of the reading is the image of `Tu`, carried by `Tψ`. -/
theorem range_fderiv_reading (hy : y ∈ κ.target)
    (hu : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V') u (κ.symm y)) (huy : u (κ.symm y) ∈ ψ.source) :
    LinearMap.range (fderiv ℝ (fun z => ψ (u (κ.symm z))) y : F →ₗ[ℝ] F') =
      (LinearMap.range ((dAt u (κ.symm y) : V →L[ℝ] V') : V →ₗ[ℝ] V')).map
        ((dAt ψ (u (κ.symm y)) : V' →L[ℝ] F') : V' →ₗ[ℝ] F') := by
  have hs := κ.map_target hy
  have hsurj : Surjective (dAt κ.symm y : F →L[ℝ] V) := by
    have := hκ.dAt_symm_surjective hs
    rwa [κ.right_inv hy] at this
  rw [fderiv_reading hκ hψ hy hu huy]
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨_, ⟨_, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    obtain ⟨v', rfl⟩ := hsurj v
    exact ⟨v', rfl⟩

end Reading

end GWMemoir.General
