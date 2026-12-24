import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The circle `S¹ = ℝ/ℤ` as a smooth manifold

Fish–Hofer, *Notes on Polyfold Constructions II*, use `S¹ = ℝ/ℤ` for the phase of a periodic orbit and for the values of
the averaging coordinate (Section 3.3).  Here `ℝ/ℤ = UnitAddCircle` gets its smooth structure, for which `ℝ → ℝ/ℤ` is a
local diffeomorphism, and smooth maps into it are described by local lifts to `ℝ`.

## Main results

* `instance : ChartedSpace ℝ UnitAddCircle`, `instance : IsManifold 𝓘(ℝ, ℝ) ∞ UnitAddCircle`.
* `contMDiff_coeCircle`: the projection is smooth; `hasMFDerivAt_coeCircle`: its derivative is the identity.
* **`contMDiffAt_circle_iff`**: a map into `ℝ/ℤ` is smooth at a point if and only if it has a smooth real lift near it.
* `contMDiffAt_circle_add`, `contMDiffAt_circle_sub`, `contMDiffAt_circle_neg`, `contMDiffAt_circle_zsmul`.
* `contMDiff_of_comp_coeCircle`: a map from `ℝ/ℤ` is smooth if its pull-back to `ℝ` is; `mfderiv_comp_coeCircle`.
* `centeredLift`: the representative in `[-1/2, 1/2]`; `contMDiffAt_centeredLift`: it is smooth where `‖x‖ < 1/2`.
-/

set_option autoImplicit false

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SFT

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => UnitAddCircle

/-! ## 1. Real lifts -/

theorem coeCircle_eq_iff {x y : ℝ} : (x : S¹) = (y : S¹) ↔ ∃ n : ℤ, x = y + n := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, mul_one]
  exact exists_congr fun n => ⟨fun h => by linarith, fun h => by linarith⟩

@[simp] theorem coeCircle_intCast (n : ℤ) : ((n : ℝ) : S¹) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]; exact ⟨n, by simp⟩

@[simp] theorem coeCircle_add_intCast (x : ℝ) (n : ℤ) : ((x + n : ℝ) : S¹) = x := coeCircle_eq_iff.2 ⟨n, rfl⟩

@[simp] theorem coeCircle_add_one (x : ℝ) : ((x + 1 : ℝ) : S¹) = x := coeCircle_eq_iff.2 ⟨1, by simp⟩

/-- **Two lifts of the same map differ locally by an integer.** -/
theorem eventually_eq_add_int {X : Type*} [TopologicalSpace X] {f g : X → ℝ} {x : X} (hf : ContinuousAt f x)
    (hg : ContinuousAt g x) (h : ∀ᶠ y in 𝓝 x, (f y : S¹) = g y) : ∃ n : ℤ, ∀ᶠ y in 𝓝 x, f y = g y + n := by
  obtain ⟨n, hn⟩ := coeCircle_eq_iff.1 h.self_of_nhds
  refine ⟨n, ?_⟩
  have h1 : ∀ᶠ y in 𝓝 x, f y - g y ∈ Metric.ball (f x - g x) 1 :=
    (hf.sub hg).eventually_mem (Metric.ball_mem_nhds _ one_pos)
  filter_upwards [h, h1] with y hy h2
  obtain ⟨m, hm⟩ := coeCircle_eq_iff.1 hy
  rw [Metric.mem_ball, Real.dist_eq, hm, hn, add_sub_cancel_left, add_sub_cancel_left] at h2
  have h3 : |m - n| < 1 := by exact_mod_cast h2
  rw [Int.abs_lt_one_iff, sub_eq_zero] at h3
  rw [hm, h3]

/-! ## 2. The smooth structure -/

theorem continuous_coeCircle : Continuous ((↑) : ℝ → S¹) := (AddCircle.isCoveringMap_coe (1 : ℝ)).continuous

theorem isLocalHomeomorph_coeCircle : IsLocalHomeomorph ((↑) : ℝ → S¹) := AddCircle.isLocalHomeomorph_coe 1

/-- **The charts of `ℝ/ℤ`**: the local inverses of `ℝ → ℝ/ℤ`. -/
instance instChartedSpaceCircle : ChartedSpace ℝ S¹ :=
  isLocalHomeomorph_coeCircle.chartedSpace QuotientAddGroup.mk_surjective

theorem chart_symm_apply {e : OpenPartialHomeomorph S¹ ℝ} (he : e ∈ atlas ℝ S¹) (u : ℝ) : e.symm u = (u : S¹) := by
  obtain ⟨q, rfl⟩ := he
  rw [chartAt_self_eq]
  simp

theorem coe_chart_apply {e : OpenPartialHomeomorph S¹ ℝ} (he : e ∈ atlas ℝ S¹) {x : S¹} (hx : x ∈ e.source) :
    ((e x : ℝ) : S¹) = x := by rw [← chart_symm_apply he, e.left_inv hx]

/-- `ℝ/ℤ` is a smooth manifold: the changes of charts are locally translations by integers. -/
instance instIsManifoldCircle : IsManifold 𝓘(ℝ, ℝ) ∞ S¹ := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_comp, comp_id, preimage_id, range_id,
    inter_univ]
  intro u hu
  have hs := (e.symm ≫ₕ e').open_source.mem_nhds hu
  obtain ⟨n, hn⟩ := eventually_eq_add_int ((e.symm ≫ₕ e').continuousAt hu) (continuousAt_id (x := u)) (by
    filter_upwards [hs] with v hv
    rw [OpenPartialHomeomorph.trans_source] at hv
    rw [OpenPartialHomeomorph.coe_trans, comp_apply, coe_chart_apply he' hv.2, chart_symm_apply he]
    rfl)
  exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq hn).contDiffWithinAt

/-- The chart at `u` is a translation near `u`. -/
theorem chart_coe_eventuallyEq (u : ℝ) : ∃ n : ℤ, ∀ᶠ v : ℝ in 𝓝 u, chartAt ℝ (u : S¹) (v : S¹) = v + n := by
  have h1 : ContinuousAt (fun v : ℝ => chartAt ℝ (u : S¹) (v : S¹)) u :=
    ContinuousAt.comp (g := chartAt ℝ (u : S¹)) ((chartAt ℝ (u : S¹)).continuousAt (mem_chart_source ℝ _))
      continuous_coeCircle.continuousAt
  refine eventually_eq_add_int h1 (continuousAt_id (x := u)) ?_
  filter_upwards [continuous_coeCircle.continuousAt.eventually_mem
    ((chartAt ℝ (u : S¹)).open_source.mem_nhds (mem_chart_source ℝ _))] with v hv
  exact coe_chart_apply (chart_mem_atlas ℝ _) hv

/-- **The projection `ℝ → ℝ/ℤ` is smooth.** -/
theorem contMDiff_coeCircle : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ ((↑) : ℝ → S¹) := fun u => by
  obtain ⟨n, hn⟩ := chart_coe_eventuallyEq u
  refine contMDiffAt_iff_target.2 ⟨continuous_coeCircle.continuousAt, ?_⟩
  refine ContMDiffAt.congr_of_eventuallyEq (f := fun v : ℝ => v + n) ?_ ?_
  · exact (contDiffAt_id.add contDiffAt_const).contMDiffAt
  · filter_upwards [hn] with v hv
    simpa using hv

/-- The derivative of the projection is the identity. -/
theorem hasMFDerivAt_coeCircle (u : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((↑) : ℝ → S¹) u (ContinuousLinearMap.id ℝ ℝ) := by
  obtain ⟨n, hn⟩ := chart_coe_eventuallyEq u
  refine ⟨continuous_coeCircle.continuousAt, ?_⟩
  simp only [mfld_simps]
  have h1 : HasFDerivAt (fun v : ℝ => v + n) (ContinuousLinearMap.id ℝ ℝ) u :=
    (hasFDerivAt_id (𝕜 := ℝ) u).add_const (n : ℝ)
  exact (h1.congr_of_eventuallyEq hn).hasFDerivWithinAt

section Maps

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- **Smooth maps into `ℝ/ℤ`** are the maps which have smooth real lifts locally. -/
theorem contMDiffAt_circle_iff {Φ : M → S¹} {x : M} : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ Φ x ↔
    ∃ f : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x ∧ ∀ᶠ y in 𝓝 x, Φ y = (f y : S¹) := by
  constructor
  · intro h
    have hs := mem_chart_source ℝ (Φ x)
    refine ⟨fun y => chartAt ℝ (Φ x) (Φ y), ContMDiffAt.comp x (contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas _) hs) h, ?_⟩
    filter_upwards [h.continuousAt.eventually_mem ((chartAt ℝ (Φ x)).open_source.mem_nhds hs)] with y hy
    exact (coe_chart_apply (chart_mem_atlas ℝ _) hy).symm
  · rintro ⟨f, hf, h⟩
    exact ((contMDiff_coeCircle _).comp x hf).congr_of_eventuallyEq h

variable {Φ Ψ : M → S¹} {x : M}

theorem contMDiffAt_circle_add (h1 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ Φ x) (h2 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ Ψ x) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => Φ y + Ψ y) x := by
  obtain ⟨f, hf, h3⟩ := contMDiffAt_circle_iff.1 h1
  obtain ⟨g, hg, h4⟩ := contMDiffAt_circle_iff.1 h2
  refine contMDiffAt_circle_iff.2 ⟨fun y => f y + g y, hf.add hg, ?_⟩
  filter_upwards [h3, h4] with y h5 h6
  rw [h5, h6, AddCircle.coe_add]

theorem contMDiffAt_circle_zsmul (n : ℤ) (h1 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ Φ x) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => n • Φ y) x := by
  obtain ⟨f, hf, h3⟩ := contMDiffAt_circle_iff.1 h1
  refine contMDiffAt_circle_iff.2 ⟨fun y => (n : ℝ) * f y, contMDiffAt_const.mul hf, ?_⟩
  filter_upwards [h3] with y h5
  rw [h5, ← AddCircle.coe_zsmul, zsmul_eq_mul]

theorem contMDiffAt_circle_neg (h1 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ Φ x) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => -Φ y) x := by
  simpa using contMDiffAt_circle_zsmul (-1) h1

theorem contMDiffAt_circle_sub (h1 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ Φ x) (h2 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ Ψ x) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => Φ y - Ψ y) x := by
  simpa only [sub_eq_add_neg] using contMDiffAt_circle_add h1 (contMDiffAt_circle_neg h2)

/-- **A map from `ℝ/ℤ` is smooth if its pull-back to `ℝ` is smooth.** -/
theorem contMDiff_of_comp_coeCircle {γ : S¹ → M} (h : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ t) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := fun x => by
  have hs := mem_chart_source ℝ x
  refine ((h _).comp x (contMDiffAt_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas _) hs)).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt ℝ x).open_source.mem_nhds hs] with y hy
  exact congrArg γ (coe_chart_apply (chart_mem_atlas ℝ _) hy).symm

theorem hasMFDerivAt_comp_coeCircle {γ : S¹ → M} {u : ℝ} (h : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (u : S¹)) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun t : ℝ => γ t) u (mfderiv 𝓘(ℝ, ℝ) I γ (u : S¹)) := by
  have h1 := HasMFDerivAt.comp u h.hasMFDerivAt (hasMFDerivAt_coeCircle u)
  exact h1

/-- The derivative of a map from `ℝ/ℤ` is that of its pull-back to `ℝ`. -/
theorem mfderiv_comp_coeCircle {γ : S¹ → M} {u : ℝ} (h : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (u : S¹)) :
    mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ t) u = mfderiv 𝓘(ℝ, ℝ) I γ (u : S¹) :=
  (hasMFDerivAt_comp_coeCircle h).mfderiv

end Maps

/-! ## 3. The representative in `[-1/2, 1/2]` -/

theorem exists_centeredLift (x : S¹) : ∃ y : ℝ, (y : S¹) = x ∧ |y| = ‖x‖ := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨u - round u, coeCircle_eq_iff.2 ⟨-round u, by push_cast; ring⟩, (UnitAddCircle.norm_eq).symm⟩

/-- The representative of `x ∈ ℝ/ℤ` of smallest absolute value. -/
def centeredLift (x : S¹) : ℝ := (exists_centeredLift x).choose

@[simp] theorem coe_centeredLift (x : S¹) : (centeredLift x : S¹) = x := (exists_centeredLift x).choose_spec.1

theorem abs_centeredLift (x : S¹) : |centeredLift x| = ‖x‖ := (exists_centeredLift x).choose_spec.2

@[simp] theorem centeredLift_zero : centeredLift 0 = 0 := by
  rw [← abs_eq_zero, abs_centeredLift, norm_zero]

theorem norm_circle_le_half (x : S¹) : ‖x‖ ≤ 1 / 2 := by
  have h := AddCircle.norm_le_half_period (1 : ℝ) (x := x) one_ne_zero
  simpa using h

theorem norm_coeCircle_of_abs_le {y : ℝ} (hy : |y| ≤ 1 / 2) : ‖(y : S¹)‖ = |y| :=
  (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 (by simpa using hy)

theorem centeredLift_coe {y : ℝ} (hy : |y| < 1 / 2) : centeredLift (y : S¹) = y := by
  obtain ⟨n, hn⟩ := coeCircle_eq_iff.1 (coe_centeredLift (y : S¹))
  have h1 : |centeredLift (y : S¹)| < 1 / 2 := by rwa [abs_centeredLift, norm_coeCircle_of_abs_le hy.le]
  have h2 : |(n : ℝ)| < 1 := by
    rw [abs_lt] at *; constructor <;> linarith [hy.1, hy.2, h1.1, h1.2]
  have h3 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
  rw [hn, h3]; simp

/-- Near a point with `‖x‖ < 1/2` the centered representative of a map with a real lift is this lift, up to an integer. -/
theorem eventually_centeredLift_eq {X : Type*} [TopologicalSpace X] {f : X → ℝ} {x : X} (hf : ContinuousAt f x)
    (h : ‖(f x : S¹)‖ < 1 / 2) : ∃ n : ℤ, ∀ᶠ y in 𝓝 x, centeredLift (f y : S¹) = f y + n := by
  obtain ⟨n, hn⟩ := coeCircle_eq_iff.1 (coe_centeredLift (f x : S¹))
  refine ⟨n, ?_⟩
  have h1 : ContinuousAt (fun y => |f y + n|) x := (hf.add continuousAt_const).abs
  filter_upwards [h1.eventually_mem (Iio_mem_nhds (by rwa [← hn, abs_centeredLift] : |f x + n| < 1 / 2))] with y hy
  rw [← coeCircle_add_intCast (f y) n, centeredLift_coe hy]

/-- **The centered representative is smooth where `‖x‖ < 1/2`.** -/
theorem contMDiffAt_centeredLift {x : S¹} (hx : ‖x‖ < 1 / 2) : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ centeredLift x := by
  obtain ⟨f, hf, h⟩ := contMDiffAt_circle_iff.1 (contMDiffAt_id (I := 𝓘(ℝ, ℝ)) (n := ∞) (x := x))
  have h0 : x = (f x : S¹) := h.self_of_nhds
  obtain ⟨n, hn⟩ := eventually_centeredLift_eq hf.continuousAt (by rwa [← h0])
  refine (hf.add (contMDiffAt_const (c := (n : ℝ)))).congr_of_eventuallyEq ?_
  filter_upwards [h, hn] with y h1 h2
  exact (congrArg centeredLift h1).trans h2

theorem continuousAt_centeredLift {x : S¹} (hx : ‖x‖ < 1 / 2) : ContinuousAt centeredLift x :=
  (contMDiffAt_centeredLift hx).continuousAt

end SFT
