import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Superposition on continuous functions

Fish–Hofer, *Notes on Polyfold Constructions II*, Section 3.3: the averaging over the middle loop uses that `w ↦ g ∘ w` is a
smooth map on `C⁰(S¹, ·)` if `g` is smooth on an open set containing the values of `w`.

## Main results

* `superpose g w = g ∘ w` for `w ∈ C(K, W)`, `K` compact; `valuedIn K O`: the open set of functions with values in `O`.
* **`contDiffOn_superpose`**: if `g` is `C^n` on the open set `O`, then `w ↦ g ∘ w` is `C^n` on `valuedIn K O` for the
  sup-norm.  No finite dimension is assumed.
* `hasFDerivAt_superpose`: its derivative at `w` is `η ↦ Dg(w) η`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped ContDiff Uniformity

noncomputable section

namespace SFT

universe uK u v

variable {K : Type uK} [TopologicalSpace K] [CompactSpace K]
  {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The continuous functions with values in `O`. -/
def valuedIn (K : Type uK) [TopologicalSpace K] {W : Type u} [TopologicalSpace W] (O : Set W) : Set C(K, W) :=
  {w | ∀ x, w x ∈ O}

theorem isOpen_valuedIn {W : Type u} [TopologicalSpace W] {O : Set W} (hO : IsOpen O) : IsOpen (valuedIn K O) := by
  have h := ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_univ (X := K)) hO
  convert h using 1
  ext w
  exact ⟨fun h x _ => h x, fun h x => h (mem_univ x)⟩

open Classical in
/-- The function `g ∘ w` (it is `0` if `g ∘ w` is not continuous). -/
def superpose {W : Type u} [TopologicalSpace W] (g : W → F) (w : C(K, W)) : C(K, F) :=
  if h : Continuous fun x => g (w x) then ⟨fun x => g (w x), h⟩ else 0

theorem superpose_apply {W : Type u} [TopologicalSpace W] {g : W → F} {O : Set W} (hO : IsOpen O) (hg : ContinuousOn g O)
    {w : C(K, W)} (hw : w ∈ valuedIn K O) (x : K) : superpose g w x = g (w x) := by
  have h : Continuous fun x => g (w x) := continuous_iff_continuousAt.2 fun x =>
    ContinuousAt.comp (g := g) (hg.continuousAt (hO.mem_nhds (hw x))) w.continuous.continuousAt
  rw [superpose, dif_pos h]; rfl

/-- The product of a function with values in the linear maps and a function. -/
def applyMap : C(K, W →L[ℝ] F) →L[ℝ] C(K, W) →L[ℝ] C(K, F) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (A : C(K, W →L[ℝ] F)) (g : C(K, W)) => (⟨fun x => A x (g x), by fun_prop⟩ : C(K, F)))
      (fun A B g => by ext x; simp) (fun c A g => by ext x; simp) (fun A g h => by ext x; simp)
      (fun c A g => by ext x; simp)) 1 fun A g => by
    rw [one_mul]
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
    exact ((A x).le_opNorm _).trans (mul_le_mul (A.norm_coe_le_norm x) (g.norm_coe_le_norm x)
      (norm_nonneg _) (norm_nonneg A))

@[simp] theorem applyMap_apply (A : C(K, W →L[ℝ] F)) (g : C(K, W)) (x : K) : applyMap A g x = A x (g x) := rfl

theorem contDiff_applyMap {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun A : C(K, W →L[ℝ] F) => (applyMap A : C(K, W) →L[ℝ] C(K, F))) := by
  exact ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := C(K, W →L[ℝ] F)) (F := C(K, W) →L[ℝ] C(K, F)) applyMap

/-- Uniform continuity near the values of `w`. -/
private theorem exists_uniform {Y : Type*} [PseudoMetricSpace Y] {g : W → Y} {O : Set W} (hO : IsOpen O)
    (hg : ContinuousOn g O) {w : C(K, W)} (hw : w ∈ valuedIn K O) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x, ∀ y ∈ ball (w x) δ, y ∈ O ∧ dist (g y) (g (w x)) < ε := by
  have hc : IsCompact (range w) := isCompact_range w.continuous
  have hsub : range w ⊆ O := by rintro _ ⟨x, rfl⟩; exact hw x
  obtain ⟨δ₁, h1, h2⟩ := hc.exists_thickening_subset_open hO hsub
  obtain ⟨δ₂, h3, h4⟩ := Metric.mem_uniformity_dist.1 (hc.uniformContinuousAt_of_continuousAt g
    (fun a ha => hg.continuousAt (hO.mem_nhds (hsub ha))) (dist_mem_uniformity hε))
  refine ⟨min δ₁ δ₂, lt_min h1 h3, fun x y hy => ⟨h2 ?_, ?_⟩⟩
  · exact mem_thickening_iff.2 ⟨w x, mem_range_self x, (mem_ball.1 hy).trans_le (min_le_left _ _)⟩
  · have h5 := h4 (a := w x) (b := y) (by rw [dist_comm]; exact (mem_ball.1 hy).trans_le (min_le_right _ _))
      (mem_range_self x)
    rw [dist_comm]; exact h5

theorem continuousOn_superpose {g : W → F} {O : Set W} (hO : IsOpen O) (hg : ContinuousOn g O) :
    ContinuousOn (superpose (K := K) g) (valuedIn K O) := by
  intro w hw
  refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.2 fun ε hε => ?_)
  obtain ⟨δ, hδ, h⟩ := exists_uniform hO hg hw (half_pos hε)
  refine ⟨δ, hδ, fun {w'} hw' => ?_⟩
  have h1 : ∀ x, w' x ∈ ball (w x) δ := fun x => (ContinuousMap.dist_apply_le_dist x).trans_lt hw'
  refine lt_of_le_of_lt ((ContinuousMap.dist_le (half_pos hε).le).2 fun x => ?_) (half_lt_self hε)
  rw [superpose_apply hO hg hw, superpose_apply hO hg fun x => (h x _ (h1 x)).1]
  exact (h x _ (h1 x)).2.le

/-- **The derivative of `w ↦ g ∘ w`** is `η ↦ Dg(w) η`. -/
theorem hasFDerivAt_superpose {g : W → F} {O : Set W} (hO : IsOpen O) (hg : ContDiffOn ℝ 1 g O) {w : C(K, W)}
    (hw : w ∈ valuedIn K O) :
    HasFDerivAt (superpose (K := K) g) (applyMap (superpose (fderiv ℝ g) w)) w := by
  have hD : ContinuousOn (fderiv ℝ g) O := hg.continuousOn_fderiv_of_isOpen hO le_rfl
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := exists_uniform hO hD hw hε
  filter_upwards [ball_mem_nhds (0 : C(K, W)) hδ] with η hη
  rw [mem_ball_zero_iff] at hη
  have h1 : ∀ x, w x + η x ∈ ball (w x) δ := fun x => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact (η.norm_coe_le_norm x).trans_lt hη
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
  have h4 := (convex_ball (w x) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le' (𝕜 := ℝ)
    (f := g) (φ := fderiv ℝ g (w x)) (C := ε) (f' := fderiv ℝ g)
    (fun y hy => ((hg.contDiffAt (hO.mem_nhds (h x y hy).1)).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
    (fun y hy => by rw [← dist_eq_norm]; exact (h x y hy).2.le) (mem_ball_self hδ) (h1 x)
  rw [add_sub_cancel_left] at h4
  have h5 : superpose g (w + η) x = g (w x + η x) :=
    superpose_apply hO hg.continuousOn (w := w + η) (fun x => (h x _ (h1 x)).1) x
  simp only [ContinuousMap.sub_apply, applyMap_apply]
  rw [h5, superpose_apply hO hg.continuousOn hw, superpose_apply hO hD hw]
  exact h4.trans (mul_le_mul_of_nonneg_left (η.norm_coe_le_norm x) hε.le)

private theorem contDiffOn_superpose_nat {O : Set W} (hO : IsOpen O) (n : ℕ) :
    ∀ {F : Type (max u v)} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : W → F}, ContDiffOn ℝ n g O →
      ContDiffOn ℝ n (superpose (K := K) g) (valuedIn K O) := by
  induction n with
  | zero => exact fun hg => contDiffOn_zero.2 (continuousOn_superpose hO (contDiffOn_zero.1 hg))
  | succ n ih =>
    intro F _ _ g hg
    have h1 : ContDiffOn ℝ 1 g O := hg.of_le (by exact_mod_cast Nat.le_add_left 1 n)
    have h2 : ContDiffOn ℝ n (fderiv ℝ g) O := hg.fderiv_of_isOpen hO (by norm_cast)
    have h3 := fun w (hw : w ∈ valuedIn K O) => hasFDerivAt_superpose hO h1 hw
    have h4 : ContDiffOn ℝ (n + 1 : ℕ) (superpose (K := K) g) (valuedIn K O) := by
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_valuedIn hO)]
      refine ⟨fun w hw => (h3 w hw).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      have h5 : ContDiff ℝ n (fun A : C(K, W →L[ℝ] F) => (applyMap A : C(K, W) →L[ℝ] C(K, F))) :=
        contDiff_applyMap
      exact (h5.comp_contDiffOn (ih h2)).congr fun w hw => (h3 w hw).fderiv
    exact h4

/-- **Superposition is smooth**: if `g` is of class `C^n` on the open set `O`, then `w ↦ g ∘ w` is of class `C^n` on the
functions with values in `O`, for the sup-norm. -/
theorem contDiffOn_superpose {g : W → F} {O : Set W} (hO : IsOpen O) {n : ℕ∞} (hg : ContDiffOn ℝ n g O) :
    ContDiffOn ℝ n (superpose (K := K) g) (valuedIn K O) := by
  refine contDiffOn_iff_forall_nat_le.2 fun m hm => ?_
  let e : ULift.{u} F ≃L[ℝ] F := ContinuousLinearEquiv.ulift
  have h1 : ContDiffOn ℝ m (fun y => e.symm (g y)) O :=
    e.symm.contDiff.comp_contDiffOn (hg.of_le (by exact_mod_cast hm))
  have h2 := contDiffOn_superpose_nat.{uK, u, v} (K := K) hO m h1
  have h3 := (applyMap (ContinuousMap.const K (e : ULift.{u} F →L[ℝ] F))).contDiff (n := m) |>.comp_contDiffOn h2
  refine h3.congr fun w hw => ?_
  ext x
  rw [superpose_apply hO hg.continuousOn hw]
  simp only [comp_apply, applyMap_apply]
  rw [superpose_apply hO h1.continuousOn hw]
  exact (e.apply_symm_apply _).symm

end SFT
