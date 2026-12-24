import SFT.Orbit.CircleManifold
import SFT.Orbit.LoopSuperposition
import SFT.Orbit.ProperRetraction
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Loops of degree `k` and their average

Fish–Hofer, *Notes on Polyfold Constructions II*, Section 3.3: Definition 3.37 (good averaging coordinates), Lemma 3.39,
and the average `∮ Φ ∘ w` which enters Definition 3.40 and Lemma 3.42.

Let `U ⊂ V` be open and `Φ : U → S¹ = ℝ/ℤ` smooth.  On the set `𝒞` of the continuous loops `w : S¹ → U` for which `Φ ∘ w` has
degree `k`, the average

  `d(w) = ∮ (Φ(w(t)) - k t) dt ∈ S¹`

is defined: `t ↦ Φ(w(t)) - k t` has degree `0`, hence a continuous lift to `ℝ`, unique up to an integer, and `d(w)` is the class
of its integral.  The text integrates a lift of `Φ ∘ w` over `[0, 1]`; this gives `d(w) + k/2` (`circleMean_eq_integral_lift`).

## Main results

* `HasDegree f k`, `exists_hasDegree`, `HasDegree.unique`, `hasDegree_iff_circleDegree_eq`: the degree of a map `S¹ → S¹`.
* `hasDegree_iff_exists_lift`: degree `k` means that `f(t) - k t` has a continuous real lift on `S¹`.
* `HasDegree.of_norm_sub_lt`: maps at distance `< 1/2` have the same degree; `HasDegree.of_preconnected`: homotopy invariance.
* `circleMean k f`, `circleMean_rotate`, `circleMean_eq_add_integral`.
* `degreeLoops Φ U k = 𝒞`, `loopAverage Φ k = d`; **`isOpen_degreeLoops`**, **`contMDiffOn_loopAverage`** (smooth for the
  `C⁰`-norm); **`loopAverage_rotate`**: Lemma 3.39, `d(w(· - τ)) = d(w) - k τ`; `loopAverage_add`.
* `isOpen_windowLoops`: the same openness for maps on `K × S¹`, `K` compact (for Lemma 3.41).
* `IsCircleEmbedding γ`, `AveragingCoordinate γ`: Definition 3.37; **`exists_averagingCoordinate`**: it exists for every embedded
  loop; `IsCircleEmbedding.comp_isProperEmbedding`: loops in a properly embedded `Q`.  `coveredLoop γ k m (t) = γ(k t + m)`; `loopAverage_coveredLoop`: its average is `m`;
  `exists_coveredLoop_add_mem`: `C⁰`-small perturbations lie in `𝒞`, uniformly in `m`.
* `unitLoop`: an example.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace SFT

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => UnitAddCircle

/-! ## 1. The degree -/

theorem surjective_coeCircle : Surjective ((↑) : ℝ → S¹) := QuotientAddGroup.mk_surjective

theorem isQuotientMap_coeCircle : IsQuotientMap ((↑) : ℝ → S¹) := QuotientAddGroup.isQuotientMap_mk _

/-- A map on `S¹` is continuous if its pull-back to `ℝ` is. -/
theorem continuous_of_comp_coeCircle {X : Type*} [TopologicalSpace X] {f : S¹ → X} (h : Continuous fun t : ℝ => f t) :
    Continuous f := isQuotientMap_coeCircle.continuous_iff.2 h

/-- On a connected space two lifts of the same map differ by an integer. -/
theorem exists_int_of_coe_eq {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] [Nonempty X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ x, (f x : S¹) = g x) : ∃ n : ℤ, ∀ x, f x = g x + n := by
  have h1 : IsLocallyConstant fun x => f x - g x := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    obtain ⟨n, hn⟩ := eventually_eq_add_int hf.continuousAt hg.continuousAt (Eventually.of_forall (f := 𝓝 x) h)
    filter_upwards [hn] with y hy
    rw [hy, hn.self_of_nhds]; ring
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨n, hn⟩ := coeCircle_eq_iff.1 (h x₀)
  refine ⟨n, fun x => ?_⟩
  have h2 : f x - g x = f x₀ - g x₀ := h1.apply_eq_of_preconnectedSpace x x₀
  linarith

/-- **The map `f : S¹ → S¹` has degree `k`**: it is continuous, and a real lift `F` of `t ↦ f(t)` satisfies
`F(t + 1) = F(t) + k`. -/
def HasDegree (f : S¹ → S¹) (k : ℤ) : Prop :=
  ∃ F : ℝ → ℝ, Continuous F ∧ (∀ t : ℝ, (F t : S¹) = f t) ∧ ∀ t, F (t + 1) = F t + k

variable {f g : S¹ → S¹} {k l : ℤ}

theorem HasDegree.continuous (h : HasDegree f k) : Continuous f := by
  obtain ⟨F, hF, h1, -⟩ := h
  refine continuous_of_comp_coeCircle ?_
  simp_rw [← h1]
  exact continuous_coeCircle.comp hF

/-- Every continuous map has a degree. -/
theorem exists_hasDegree (hf : Continuous f) : ∃ k, HasDegree f k := by
  obtain ⟨u, hu⟩ := surjective_coeCircle (f ((0 : ℝ) : S¹))
  obtain ⟨F, ⟨-, h1⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    (⟨fun t : ℝ => f t, hf.comp continuous_coeCircle⟩ : C(ℝ, S¹)) 0 u hu
  have h2 : ∀ t : ℝ, (F t : S¹) = f t := fun t => congrFun h1 t
  obtain ⟨k, hk⟩ := exists_int_of_coe_eq (f := fun t => F (t + 1)) (g := F) (by fun_prop) F.continuous fun t => by
    rw [h2, h2, coeCircle_add_one]
  exact ⟨k, F, F.continuous, h2, hk⟩

/-- The degree is unique. -/
theorem HasDegree.unique (h1 : HasDegree f k) (h2 : HasDegree f l) : k = l := by
  obtain ⟨F, hF, a1, a2⟩ := h1
  obtain ⟨G, hG, b1, b2⟩ := h2
  obtain ⟨n, hn⟩ := exists_int_of_coe_eq hF hG fun t => (a1 t).trans (b1 t).symm
  have h3 := a2 0
  rw [hn, hn, b2] at h3
  have h4 : (l : ℝ) = k := by linarith
  exact_mod_cast h4.symm

open Classical in
/-- The degree of a continuous map `S¹ → S¹` (it is `0` for other maps). -/
def circleDegree (f : S¹ → S¹) : ℤ := if h : ∃ k, HasDegree f k then h.choose else 0

theorem HasDegree.circleDegree_eq (h : HasDegree f k) : circleDegree f = k := by
  have h1 : ∃ k, HasDegree f k := ⟨k, h⟩
  rw [circleDegree, dif_pos h1]
  exact h1.choose_spec.unique h

theorem hasDegree_iff_circleDegree_eq (hf : Continuous f) : HasDegree f k ↔ circleDegree f = k := by
  refine ⟨HasDegree.circleDegree_eq, ?_⟩
  rintro rfl
  obtain ⟨l, hl⟩ := exists_hasDegree hf
  rwa [hl.circleDegree_eq]

/-- The `k`-fold covering has degree `k`. -/
theorem hasDegree_zsmul_add (k : ℤ) (m : S¹) : HasDegree (fun t => k • t + m) k := by
  obtain ⟨m, rfl⟩ := surjective_coeCircle m
  refine ⟨fun t => k * t + m, by fun_prop, fun t => ?_, fun t => by ring⟩
  simp only [AddCircle.coe_add, ← AddCircle.coe_zsmul, zsmul_eq_mul]

theorem HasDegree.add (h1 : HasDegree f k) (h2 : HasDegree g l) : HasDegree (fun t => f t + g t) (k + l) := by
  obtain ⟨F, hF, a1, a2⟩ := h1
  obtain ⟨G, hG, b1, b2⟩ := h2
  refine ⟨fun t => F t + G t, hF.add hG, fun t => by rw [AddCircle.coe_add, a1, b1], fun t => ?_⟩
  simp only [a2, b2]; push_cast; ring

theorem HasDegree.neg (h1 : HasDegree f k) : HasDegree (fun t => -f t) (-k) := by
  obtain ⟨F, hF, a1, a2⟩ := h1
  refine ⟨fun t => -F t, hF.neg, fun t => by rw [AddCircle.coe_neg, a1], fun t => ?_⟩
  simp only [a2]; push_cast; ring

theorem HasDegree.sub (h1 : HasDegree f k) (h2 : HasDegree g l) : HasDegree (fun t => f t - g t) (k - l) := by
  simpa only [sub_eq_add_neg] using h1.add h2.neg

/-- The degree is invariant under rotations. -/
theorem HasDegree.rotate (h1 : HasDegree f k) (τ : S¹) : HasDegree (fun t => f (t - τ)) k := by
  obtain ⟨F, hF, a1, a2⟩ := h1
  obtain ⟨τ, rfl⟩ := surjective_coeCircle τ
  refine ⟨fun t => F (t - τ), by fun_prop, fun t => by rw [a1, AddCircle.coe_sub], fun t => ?_⟩
  simp only [← a2]; congr 1; ring

/-- Degree `0` means that there is a continuous real lift. -/
theorem hasDegree_zero_iff : HasDegree f 0 ↔ ∃ ℓ : C(S¹, ℝ), ∀ t, (ℓ t : S¹) = f t := by
  constructor
  · rintro ⟨F, hF, a1, a2⟩
    have hp : Periodic F 1 := fun t => by rw [a2]; simp
    refine ⟨⟨hp.lift, continuous_of_comp_coeCircle ?_⟩, fun t => ?_⟩
    · simpa only [hp.lift_coe] using hF
    · obtain ⟨t, rfl⟩ := surjective_coeCircle t
      rw [ContinuousMap.coe_mk, hp.lift_coe, a1]
  · rintro ⟨ℓ, h⟩
    exact ⟨fun t => ℓ t, ℓ.continuous.comp continuous_coeCircle, fun t => h t, fun t => by simp⟩

/-- **Degree `k` means that `f(t) - k t` has a continuous real lift on `S¹`.** -/
theorem hasDegree_iff_exists_lift : HasDegree f k ↔ ∃ ℓ : C(S¹, ℝ), ∀ t, (ℓ t : S¹) = f t - k • t := by
  rw [← hasDegree_zero_iff]
  constructor
  · intro h
    simpa using h.sub (hasDegree_zsmul_add k 0)
  · intro h
    simpa using h.add (hasDegree_zsmul_add k 0)

theorem hasDegree_zero_of_norm_lt (hf : Continuous f) (h : ∀ t, ‖f t‖ < 1 / 2) : HasDegree f 0 :=
  hasDegree_zero_iff.2 ⟨⟨fun t => centeredLift (f t), continuous_iff_continuousAt.2 fun t =>
    ContinuousAt.comp (g := centeredLift) (continuousAt_centeredLift (h t)) hf.continuousAt⟩, fun _ => coe_centeredLift _⟩

/-- **Maps at distance `< 1/2` have the same degree.** -/
theorem HasDegree.of_norm_sub_lt (h1 : HasDegree f k) (hg : Continuous g) (h : ∀ t, ‖g t - f t‖ < 1 / 2) :
    HasDegree g k := by
  simpa using h1.add (hasDegree_zero_of_norm_lt (hg.sub h1.continuous) h)

/-- **Homotopy invariance**, with an arbitrary connected parameter space. -/
theorem HasDegree.of_preconnected {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {f : X × S¹ → S¹}
    (hf : Continuous f) {x : X} (h : HasDegree (fun t => f (x, t)) k) (y : X) : HasDegree (fun t => f (y, t)) k := by
  have h1 : IsLocallyConstant fun x => circleDegree fun t => f (x, t) :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    let F : C(X, C(S¹, S¹)) := ContinuousMap.curry ⟨f, hf⟩
    filter_upwards [F.continuous.continuousAt.eventually_mem (ball_mem_nhds (F x) one_half_pos)] with y hy
    obtain ⟨l, hl⟩ := exists_hasDegree (f := fun t => f (x, t)) (by fun_prop)
    rw [hl.circleDegree_eq]
    refine (hl.of_norm_sub_lt (by fun_prop) fun t => ?_).circleDegree_eq
    rw [← dist_eq_norm]
    exact (ContinuousMap.dist_apply_le_dist (f := F y) (g := F x) t).trans_lt hy
  rw [hasDegree_iff_circleDegree_eq (by fun_prop)] at h ⊢
  rw [← h]
  exact h1.apply_eq_of_preconnectedSpace y x

/-! ## 2. The average -/

theorem intervalIntegrable_circle (ℓ : C(S¹, ℝ)) (a b : ℝ) : IntervalIntegrable (fun t : ℝ => ℓ t) volume a b :=
  (ℓ.continuous.comp continuous_coeCircle).intervalIntegrable a b

/-- The integral over `S¹`, as a continuous linear form on the continuous functions. -/
def meanCLM : C(S¹, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun ℓ => ∫ t : ℝ in (0 : ℝ)..1, ℓ t
      map_add' := fun ℓ ℓ' => intervalIntegral.integral_add (intervalIntegrable_circle ℓ 0 1)
        (intervalIntegrable_circle ℓ' 0 1)
      map_smul' := fun c ℓ => intervalIntegral.integral_const_mul c _ } 1 fun ℓ => by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := ‖ℓ‖)
      (f := fun t : ℝ => ℓ t) fun t _ => ℓ.norm_coe_le_norm t
    simpa using h

theorem meanCLM_apply (ℓ : C(S¹, ℝ)) : meanCLM ℓ = ∫ t : ℝ in (0 : ℝ)..1, ℓ t := rfl

open Classical in
/-- **The average** `∮ (f(t) - k t) dt ∈ S¹` of a map of degree `k`: the class of the integral of a real lift of `f(t) - k t`
(it is `0` if `f` does not have degree `k`). -/
def circleMean (k : ℤ) (f : S¹ → S¹) : S¹ :=
  if h : ∃ ℓ : C(S¹, ℝ), ∀ t, (ℓ t : S¹) = f t - k • t then ((meanCLM h.choose : ℝ) : S¹) else 0

/-- **The average does not depend on the lift.** -/
theorem circleMean_eq {ℓ : C(S¹, ℝ)} (h : ∀ t, (ℓ t : S¹) = f t - k • t) : circleMean k f = (meanCLM ℓ : S¹) := by
  have h1 : ∃ ℓ : C(S¹, ℝ), ∀ t, (ℓ t : S¹) = f t - k • t := ⟨ℓ, h⟩
  rw [circleMean, dif_pos h1]
  obtain ⟨n, hn⟩ := exists_int_of_coe_eq h1.choose.continuous ℓ.continuous fun t =>
    (h1.choose_spec t).trans (h t).symm
  refine coeCircle_eq_iff.2 ⟨n, ?_⟩
  rw [meanCLM_apply, meanCLM_apply]
  simp_rw [hn]
  rw [intervalIntegral.integral_add (intervalIntegrable_circle ℓ 0 1) intervalIntegrable_const]
  simp

/-- The relation with the integral of a lift `F` of `f` over `[0, 1]`: this integral is `circleMean k f + k/2`. -/
theorem circleMean_eq_integral_lift {F : ℝ → ℝ} (hF : Continuous F) (h1 : ∀ t : ℝ, (F t : S¹) = f t)
    (h2 : ∀ t, F (t + 1) = F t + k) :
    ((∫ t in (0 : ℝ)..1, F t : ℝ) : S¹) = circleMean k f + ((k / 2 : ℝ) : S¹) := by
  have hp : Periodic (fun t => F t - k * t) 1 := fun t => by simp only [h2]; ring
  let ℓ : C(S¹, ℝ) := ⟨hp.lift, continuous_of_comp_coeCircle (by
    simp only [hp.lift_coe]; fun_prop)⟩
  have hℓ : ∀ t : ℝ, ℓ t = F t - k * t := fun t => hp.lift_coe t
  rw [circleMean_eq (ℓ := ℓ) fun t => by
    obtain ⟨t, rfl⟩ := surjective_coeCircle t
    rw [hℓ, AddCircle.coe_sub, h1, ← AddCircle.coe_zsmul, zsmul_eq_mul], ← AddCircle.coe_add]
  congr 1
  rw [meanCLM_apply]
  simp_rw [hℓ]
  rw [intervalIntegral.integral_sub (hF.intervalIntegrable _ _) ((by fun_prop : Continuous fun t : ℝ => (k : ℝ) * t).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_id]
  ring

theorem circleMean_zsmul_add (k : ℤ) (m : S¹) : circleMean k (fun t => k • t + m) = m := by
  obtain ⟨m, rfl⟩ := surjective_coeCircle m
  rw [circleMean_eq (ℓ := ContinuousMap.const _ m) fun t => by simp, meanCLM_apply]
  simp

/-- **Behaviour under rotations** (Notes II, Lemma 3.39). -/
theorem circleMean_rotate (h : HasDegree f k) (τ : S¹) :
    circleMean k (fun t => f (t - τ)) = circleMean k f - k • τ := by
  obtain ⟨ℓ, hℓ⟩ := hasDegree_iff_exists_lift.1 h
  obtain ⟨τ, rfl⟩ := surjective_coeCircle τ
  rw [circleMean_eq hℓ, circleMean_eq (ℓ := ⟨fun t => ℓ (t - τ) - k * τ, by fun_prop⟩) fun t => by
    rw [ContinuousMap.coe_mk, AddCircle.coe_sub, hℓ, smul_sub, ← AddCircle.coe_zsmul, zsmul_eq_mul]
    abel, ← AddCircle.coe_zsmul, ← AddCircle.coe_sub, zsmul_eq_mul]
  congr 1
  rw [meanCLM_apply, meanCLM_apply]
  simp only [ContinuousMap.coe_mk, ← AddCircle.coe_sub]
  have hc : Continuous fun t : ℝ => ℓ ((t - τ : ℝ) : S¹) :=
    ℓ.continuous.comp (continuous_coeCircle.comp (by fun_prop))
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_comp_sub_right (fun t : ℝ => ℓ (t : S¹)) τ]
  have hp : Periodic (fun t : ℝ => ℓ (t : S¹)) 1 := fun t => by simp
  have h2 := hp.intervalIntegral_add_eq (0 - τ) 0
  rw [zero_add] at h2
  rw [show (1 : ℝ) - τ = 0 - τ + 1 by ring, h2]
  simp

/-- **Comparison of the averages of two maps at distance `< 1/2`.** -/
theorem circleMean_eq_add_integral (h1 : HasDegree f k) (hg : Continuous g) (h : ∀ t, ‖g t - f t‖ < 1 / 2) :
    circleMean k g = circleMean k f + ((∫ t : ℝ in (0 : ℝ)..1, centeredLift (g t - f t) : ℝ) : S¹) := by
  obtain ⟨ℓ, hℓ⟩ := hasDegree_iff_exists_lift.1 h1
  let ℓ' : C(S¹, ℝ) := ⟨fun t => centeredLift (g t - f t), continuous_iff_continuousAt.2 fun t =>
    ContinuousAt.comp (g := centeredLift) (continuousAt_centeredLift (h t)) (hg.sub h1.continuous).continuousAt⟩
  have h2 : ∀ t, (ℓ' t : S¹) = g t - f t := fun t => coe_centeredLift _
  rw [circleMean_eq hℓ, circleMean_eq (ℓ := ℓ + ℓ') fun t => by
    rw [ContinuousMap.add_apply, AddCircle.coe_add, hℓ, h2]; abel, map_add, AddCircle.coe_add]
  rfl

/-! ## 3. Loops in an open set -/

section Loops

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Φ : V → S¹} {U : Set V}

theorem contDiff_prodMk {K : Type*} [TopologicalSpace K] [CompactSpace K] (w : C(K, V)) :
    ContDiff ℝ ∞ fun w' : C(K, V) => w.prodMk w' := by
  have h := (contDiff_const (c := applyMap (ContinuousMap.const K (ContinuousLinearMap.inl ℝ V V)) w)).add
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) (E := C(K, V)) (F := C(K, V × V))
      (applyMap (ContinuousMap.const K (ContinuousLinearMap.inr ℝ V V))))
  convert h using 1
  ext w' t <;> simp

/-- **The set `𝒞`** of the loops `w` in `U` for which `Φ ∘ w` has degree `k`. -/
def degreeLoops (Φ : V → S¹) (U : Set V) (k : ℤ) : Set C(S¹, V) :=
  {w | (∀ t, w t ∈ U) ∧ HasDegree (fun t => Φ (w t)) k}

/-- **The average** `d(w) = ∮ (Φ(w(t)) - k t) dt`. -/
def loopAverage (Φ : V → S¹) (k : ℤ) (w : C(S¹, V)) : S¹ := circleMean k fun t => Φ (w t)

/-- The pairs of points of `U` with values of `Φ` at distance `< 1/2`. -/
def closePairs (Φ : V → S¹) (U : Set V) : Set (V × V) := {p | p ∈ U ×ˢ U ∧ ‖Φ p.2 - Φ p.1‖ < 1 / 2}

theorem isOpen_closePairs (hU : IsOpen U) (hΦ : ContinuousOn Φ U) : IsOpen (closePairs Φ U) := by
  have h : ContinuousOn (fun p : V × V => ‖Φ p.2 - Φ p.1‖) (U ×ˢ U) :=
    ((hΦ.comp continuousOn_snd fun p hp => hp.2).sub (hΦ.comp continuousOn_fst fun p hp => hp.1)).norm
  exact h.isOpen_inter_preimage (hU.prod hU) isOpen_Iio

theorem continuous_comp_of_forall_mem {X : Type*} [TopologicalSpace X] (hU : IsOpen U) (hΦ : ContinuousOn Φ U)
    {w : C(X, V)} (hw : ∀ t, w t ∈ U) : Continuous fun t => Φ (w t) :=
  continuous_iff_continuousAt.2 fun t => ContinuousAt.comp (g := Φ) (hΦ.continuousAt (hU.mem_nhds (hw t)))
    w.continuous.continuousAt

theorem mem_degreeLoops_of_close (hU : IsOpen U) (hΦ : ContinuousOn Φ U) {w w' : C(S¹, V)} (hw : w ∈ degreeLoops Φ U k)
    (h : ∀ t, (w t, w' t) ∈ closePairs Φ U) : w' ∈ degreeLoops Φ U k :=
  ⟨fun t => (h t).1.2, hw.2.of_norm_sub_lt (continuous_comp_of_forall_mem hU hΦ fun t => (h t).1.2) fun t => (h t).2⟩

theorem isOpen_setOf_close {K : Type*} [TopologicalSpace K] [CompactSpace K] (hU : IsOpen U) (hΦ : ContinuousOn Φ U)
    (w : C(K, V)) : IsOpen {w' : C(K, V) | ∀ t, (w t, w' t) ∈ closePairs Φ U} := by
  exact (isOpen_valuedIn (K := K) (isOpen_closePairs hU hΦ)).preimage (contDiff_prodMk w).continuous

/-- **`𝒞` is open** in the space of continuous loops (used for Notes II, Lemma 3.41). -/
theorem isOpen_degreeLoops (hU : IsOpen U) (hΦ : ContinuousOn Φ U) (k : ℤ) : IsOpen (degreeLoops Φ U k) :=
  isOpen_iff_mem_nhds.2 fun w hw => Filter.mem_of_superset
    ((isOpen_setOf_close hU hΦ w).mem_nhds fun t => ⟨⟨hw.1 t, hw.1 t⟩, by simp⟩)
    fun _ hw' => mem_degreeLoops_of_close hU hΦ hw hw'

/-- The maps `K × S¹ → U` for which all loops `Φ ∘ κ(s, ·)` have degree `k`. -/
def windowLoops (K : Type*) [TopologicalSpace K] (Φ : V → S¹) (U : Set V) (k : ℤ) : Set C(K × S¹, V) :=
  {κ | (∀ p, κ p ∈ U) ∧ ∀ s, HasDegree (fun t => Φ (κ (s, t))) k}

/-- **The same for maps on `K × S¹`**, `K` compact, for instance `K = [-3, 3]` (Notes II, Definition 3.40, Lemma 3.41). -/
theorem isOpen_windowLoops {K : Type*} [TopologicalSpace K] [CompactSpace K] (hU : IsOpen U) (hΦ : ContinuousOn Φ U)
    (k : ℤ) : IsOpen (windowLoops K Φ U k) :=
  isOpen_iff_mem_nhds.2 fun κ hκ => Filter.mem_of_superset
    ((isOpen_setOf_close hU hΦ κ).mem_nhds fun t => ⟨⟨hκ.1 t, hκ.1 t⟩, by simp⟩)
    fun _ h => ⟨fun p => (h p).1.2, fun s => (hκ.2 s).of_norm_sub_lt
      ((continuous_comp_of_forall_mem hU hΦ fun p => (h p).1.2).comp (by fun_prop : Continuous fun t : S¹ => (s, t)))
      fun t => (h (s, t)).2⟩

/-- For connected `K` it is enough that one loop has degree `k`. -/
theorem mem_windowLoops_iff {K : Type*} [TopologicalSpace K] [PreconnectedSpace K] (hU : IsOpen U)
    (hΦ : ContinuousOn Φ U) {κ : C(K × S¹, V)} (s : K) :
    κ ∈ windowLoops K Φ U k ↔ (∀ p, κ p ∈ U) ∧ HasDegree (fun t => Φ (κ (s, t))) k :=
  ⟨fun h => ⟨h.1, h.2 s⟩, fun h => ⟨h.1, fun s' =>
    HasDegree.of_preconnected (f := fun p => Φ (κ p)) (continuous_comp_of_forall_mem hU hΦ h.1) h.2 s'⟩⟩

/-- **The average of a nearby loop**: `d(w') = d(w) + ∮ [Φ(w'(t)) - Φ(w(t))] dt`, with the representative of the difference in
`(-1/2, 1/2)`. -/
theorem loopAverage_eq_add_integral (hU : IsOpen U) (hΦ : ContinuousOn Φ U) {w w' : C(S¹, V)}
    (hw : w ∈ degreeLoops Φ U k) (h : ∀ t, (w t, w' t) ∈ closePairs Φ U) :
    loopAverage Φ k w' = loopAverage Φ k w +
      ((∫ t : ℝ in (0 : ℝ)..1, centeredLift (Φ (w' t) - Φ (w t)) : ℝ) : S¹) :=
  circleMean_eq_add_integral hw.2 (continuous_comp_of_forall_mem hU hΦ fun t => (h t).1.2) fun t => (h t).2

/-- The real-valued difference `Φ(y) - Φ(x)` is smooth on the close pairs. -/
theorem contDiffOn_centeredLift_sub (hU : IsOpen U) (hΦ : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ Φ U) :
    ContDiffOn ℝ ∞ (fun p : V × V => centeredLift (Φ p.2 - Φ p.1)) (closePairs Φ U) := by
  intro p hp
  have h1 : ContMDiffAt 𝓘(ℝ, V × V) 𝓘(ℝ, ℝ) ∞ (fun p : V × V => Φ p.2) p :=
    (hΦ.contMDiffAt (hU.mem_nhds hp.1.2)).comp p contDiffAt_snd.contMDiffAt
  have h2 : ContMDiffAt 𝓘(ℝ, V × V) 𝓘(ℝ, ℝ) ∞ (fun p : V × V => Φ p.1) p :=
    (hΦ.contMDiffAt (hU.mem_nhds hp.1.1)).comp p contDiffAt_fst.contMDiffAt
  exact ((contMDiffAt_centeredLift hp.2).comp p (contMDiffAt_circle_sub h1 h2)).contDiffAt.contDiffWithinAt

/-- **The average `d : 𝒞 → S¹` is smooth for the `C⁰`-norm.** -/
theorem contMDiffOn_loopAverage (hU : IsOpen U) (hΦ : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ Φ U) (k : ℤ) :
    ContMDiffOn 𝓘(ℝ, C(S¹, V)) 𝓘(ℝ, ℝ) ∞ (loopAverage Φ k) (degreeLoops Φ U k) := by
  intro w hw
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hc := hΦ.continuousOn
  have hO := isOpen_closePairs hU hc
  have hs := contDiffOn_centeredLift_sub hU hΦ
  have hN := (isOpen_setOf_close hU hc w).mem_nhds
    (show w ∈ {w' : C(S¹, V) | ∀ t, (w t, w' t) ∈ closePairs Φ U} from fun t => ⟨⟨hw.1 t, hw.1 t⟩, by simp⟩)
  obtain ⟨c, hc0⟩ := surjective_coeCircle (loopAverage Φ k w)
  refine contMDiffAt_circle_iff.2 ⟨fun w' => c + meanCLM (superpose (fun p : V × V => centeredLift (Φ p.2 - Φ p.1))
    (w.prodMk w')), ContDiffAt.contMDiffAt (contDiffAt_const.add (meanCLM.contDiff.contDiffAt.comp w
      (ContDiffAt.comp w (((contDiffOn_superpose hO (n := ⊤) hs)).contDiffAt
        ((isOpen_valuedIn hO).mem_nhds fun t => ⟨⟨hw.1 t, hw.1 t⟩, by simp⟩)) (contDiff_prodMk w).contDiffAt))), ?_⟩
  filter_upwards [hN] with w' hw'
  rw [loopAverage_eq_add_integral hU hc hw hw', AddCircle.coe_add, hc0, meanCLM_apply]
  congr 3
  ext t
  exact (superpose_apply hO hs.continuousOn (w := w.prodMk w') hw' t).symm

/-- The rotated loop `w(· - τ)`. -/
def rotateLoop (τ : S¹) (w : C(S¹, V)) : C(S¹, V) := ⟨fun t => w (t - τ), by fun_prop⟩

@[simp] theorem rotateLoop_apply (τ : S¹) (w : C(S¹, V)) (t : S¹) : rotateLoop τ w t = w (t - τ) := rfl

theorem rotateLoop_mem {w : C(S¹, V)} (hw : w ∈ degreeLoops Φ U k) (τ : S¹) : rotateLoop τ w ∈ degreeLoops Φ U k :=
  ⟨fun t => hw.1 (t - τ), hw.2.rotate τ⟩

/-- **Notes II, Lemma 3.39**: `d(w(· - τ)) = d(w) - k τ`. -/
theorem loopAverage_rotate {w : C(S¹, V)} (hw : w ∈ degreeLoops Φ U k) (τ : S¹) :
    loopAverage Φ k (rotateLoop τ w) = loopAverage Φ k w - k • τ := circleMean_rotate hw.2 τ

end Loops

/-! ## 4. Averaging coordinates -/

/-- An embedded loop in a manifold: a smooth injective immersion of `S¹`. -/
structure IsCircleEmbedding {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M] (γ : S¹ → M) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ
  injective : Injective γ
  injective_mfderiv : ∀ t, Injective (mfderiv 𝓘(ℝ, ℝ) I γ t)

section Orbit

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {γ : S¹ → V}

/-- An embedded loop in a manifold, in terms of the periodic curve `t ↦ γ(t)`, `t ∈ ℝ`: it is smooth with nowhere vanishing
derivative.  These are the conditions of `SFT.IsEmbeddedLoop` in `SFT/PeriodicOrbit.lean`. -/
theorem isCircleEmbedding_of_mfderiv_ne_zero {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {γ : S¹ → M}
    (h1 : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ t) (h2 : Injective γ)
    (h3 : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ t) t ≠ 0) : IsCircleEmbedding I γ := by
  have h4 := contMDiff_of_comp_coeCircle h1
  refine ⟨h4, h2, fun x => ?_⟩
  obtain ⟨t, rfl⟩ := surjective_coeCircle x
  have h5 := h3 t
  rw [mfderiv_comp_coeCircle ((h4 _).mdifferentiableAt (by simp))] at h5
  obtain ⟨T, hT⟩ : ∃ T : ℝ →L[ℝ] E, T = mfderiv 𝓘(ℝ, ℝ) I γ (t : S¹) := ⟨_, rfl⟩
  have h6 : T ≠ 0 := fun h => h5 (hT.symm.trans h)
  have h7 : Injective T := (injective_iff_map_eq_zero T).2 fun c hc => by
    by_contra hc0
    refine h6 (ContinuousLinearMap.ext_ring ?_)
    have h8 : T c = c • T 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [h8] at hc
    simpa using (smul_eq_zero.1 hc).resolve_left hc0
  rw [hT] at h7
  exact h7

/-- The same for a loop in a vector space. -/
theorem isCircleEmbedding_of_deriv_ne_zero (h1 : ContDiff ℝ ∞ fun t : ℝ => γ t) (h2 : Injective γ)
    (h3 : ∀ t : ℝ, deriv (fun t : ℝ => γ t) t ≠ 0) : IsCircleEmbedding 𝓘(ℝ, V) γ := by
  refine isCircleEmbedding_of_mfderiv_ne_zero h1.contMDiff h2 fun t h => h3 t ?_
  rw [mfderiv_eq_fderiv] at h
  rw [← fderiv_apply_one_eq_deriv]
  exact congrArg (fun T : ℝ →L[ℝ] V => T 1) h

/-- **A good averaging coordinate** (Notes II, Definition 3.37): a smooth map `Φ : U → S¹` on an open neighbourhood `U` of
`γ(S¹)` with `Φ(γ(t)) = t`. -/
structure AveragingCoordinate (γ : S¹ → V) where
  /-- The open set `U`. -/
  domain : Set V
  isOpen_domain : IsOpen domain
  /-- The map `Φ`; only its values on `U` matter. -/
  toFun : V → S¹
  contMDiffOn : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ toFun domain
  mem_domain : ∀ t, γ t ∈ domain
  apply_loop : ∀ t, toFun (γ t) = t

/-- **Existence of good averaging coordinates** near every embedded loop. -/
theorem exists_averagingCoordinate [FiniteDimensional ℝ V] (h : IsCircleEmbedding 𝓘(ℝ, V) γ) :
    Nonempty (AveragingCoordinate γ) := by
  obtain ⟨O, π, hO, h1, h2, h3⟩ := exists_open_retraction
    (IsProperEmbedding.of_compactSpace h.contMDiff h.injective h.injective_mfderiv)
  exact ⟨⟨O, hO, π, h3, h1, h2⟩⟩

/-- An embedded loop in a properly embedded manifold `Q` is an embedded loop in the ambient space (Notes II, Definition 3.27). -/
theorem IsCircleEmbedding.comp_isProperEmbedding {E Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Q]
    [ChartedSpace E Q] {γ : S¹ → Q} (h : IsCircleEmbedding 𝓘(ℝ, E) γ) {φ : Q → V} (hφ : IsProperEmbedding E φ) :
    IsCircleEmbedding 𝓘(ℝ, V) fun t => φ (γ t) := by
  refine ⟨hφ.contMDiff.comp h.contMDiff, hφ.injective.comp h.injective, fun t => ?_⟩
  have h1 := (hφ.contMDiff.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp t
    (h.contMDiff.contMDiffAt.mdifferentiableAt (x := t) (by simp)).hasMFDerivAt
  change Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (φ ∘ γ) t)
  rw [h1.mfderiv]
  exact (hφ.injective_mfderiv (γ t)).comp (h.injective_mfderiv t)

/-- An averaging coordinate for `γ` gives one for the reparametrization `γ(· + θ)`, namely `Φ - θ`. -/
def AveragingCoordinate.rotate (A : AveragingCoordinate γ) (θ : S¹) : AveragingCoordinate fun t => γ (t + θ) where
  domain := A.domain
  isOpen_domain := A.isOpen_domain
  toFun y := A.toFun y - θ
  contMDiffOn y hy := (contMDiffAt_circle_sub (A.contMDiffOn.contMDiffAt (A.isOpen_domain.mem_nhds hy))
    contMDiffAt_const).contMDiffWithinAt
  mem_domain t := A.mem_domain (t + θ)
  apply_loop t := by rw [A.apply_loop, add_sub_cancel_right]

/-- The loop `t ↦ γ(k t + m)`, the middle loop of the `k`-fold covered orbit cylinder with phase `m`. -/
def coveredLoop (γ : C(S¹, V)) (k : ℤ) (m : S¹) : C(S¹, V) := ⟨fun t => γ (k • t + m), by fun_prop⟩

@[simp] theorem coveredLoop_apply (γ : C(S¹, V)) (k : ℤ) (m t : S¹) : coveredLoop γ k m t = γ (k • t + m) := rfl

theorem continuous_coveredLoop (γ : C(S¹, V)) (k : ℤ) : Continuous (coveredLoop γ k) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous fun p : S¹ × S¹ => γ (k • p.2 + p.1)
    fun_prop)

theorem rotateLoop_coveredLoop (γ : C(S¹, V)) (k : ℤ) (m τ : S¹) :
    rotateLoop τ (coveredLoop γ k m) = coveredLoop γ k (m - k • τ) := by
  ext t
  simp only [rotateLoop_apply, coveredLoop_apply, smul_sub]
  congr 1; abel

namespace AveragingCoordinate

variable {γ : C(S¹, V)} (A : AveragingCoordinate γ)

theorem continuousOn : ContinuousOn A.toFun A.domain := A.contMDiffOn.continuousOn

/-- The `k`-fold covered orbit lies in `𝒞`. -/
theorem coveredLoop_mem (k : ℤ) (m : S¹) : coveredLoop γ k m ∈ degreeLoops A.toFun A.domain k :=
  ⟨fun _ => A.mem_domain _, by simpa only [coveredLoop_apply, A.apply_loop] using hasDegree_zsmul_add k m⟩

/-- **The average of `t ↦ γ(k t + m)` is `m`** (used for Notes II, Exercise 9). -/
theorem loopAverage_coveredLoop (k : ℤ) (m : S¹) : loopAverage A.toFun k (coveredLoop γ k m) = m := by
  simp only [loopAverage, coveredLoop_apply, A.apply_loop, circleMean_zsmul_add]

/-- **Small perturbations of the covered orbit** lie in `𝒞`, uniformly in the phase, and are close to it. -/
theorem exists_coveredLoop_add_mem : ∃ ε > 0, ∀ (k : ℤ) (m : S¹) (e : C(S¹, V)), (∀ t, ‖e t‖ < ε) →
    (∀ t, (coveredLoop γ k m t, (coveredLoop γ k m + e) t) ∈ closePairs A.toFun A.domain) ∧
      coveredLoop γ k m + e ∈ degreeLoops A.toFun A.domain k := by
  have hO := isOpen_closePairs A.isOpen_domain A.continuousOn
  let Δ : S¹ → V × V := fun t => (γ t, γ t)
  have hK : IsCompact (range Δ) := isCompact_range (by fun_prop)
  obtain ⟨ε, hε, h⟩ := hK.exists_thickening_subset_open hO (by
    rintro _ ⟨t, rfl⟩
    exact ⟨⟨A.mem_domain t, A.mem_domain t⟩, by simp [Δ]⟩)
  refine ⟨ε, hε, fun k m e he => ?_⟩
  have h1 : ∀ t, (coveredLoop γ k m t, (coveredLoop γ k m + e) t) ∈ closePairs A.toFun A.domain := fun t =>
    h (mem_thickening_iff.2 ⟨Δ (k • t + m), mem_range_self _, by
      rw [Prod.dist_eq]
      simpa [Δ, dist_eq_norm, hε] using he t⟩)
  exact ⟨h1, mem_degreeLoops_of_close A.isOpen_domain A.continuousOn (A.coveredLoop_mem k m) h1⟩

/-- **The phase of a perturbed orbit** (Notes II, before Fact 3.47): `d(γ(k · + m) + e) = m + ∮ [Φ(γ(k t + m) + e(t)) - (k t + m)] dt`. -/
theorem loopAverage_coveredLoop_add {k : ℤ} {m : S¹} {e : C(S¹, V)}
    (h : ∀ t, (coveredLoop γ k m t, (coveredLoop γ k m + e) t) ∈ closePairs A.toFun A.domain) :
    loopAverage A.toFun k (coveredLoop γ k m + e) = m +
      ((∫ t : ℝ in (0 : ℝ)..1, centeredLift (A.toFun (γ (k • (t : S¹) + m) + e t) - (k • (t : S¹) + m)) : ℝ) : S¹) := by
  rw [loopAverage_eq_add_integral A.isOpen_domain A.continuousOn (A.coveredLoop_mem k m) h, A.loopAverage_coveredLoop]
  simp only [ContinuousMap.add_apply, coveredLoop_apply, A.apply_loop]

end AveragingCoordinate

end Orbit

/-! ## 5. An example -/

/-- The unit circle in `ℂ`, `t ↦ e^{2πit}`. -/
def unitLoop : C(S¹, ℂ) := ⟨fun t => (AddCircle.toCircle t : ℂ), by fun_prop⟩

theorem unitLoop_coe (t : ℝ) : unitLoop (t : S¹) = Complex.exp (2 * Real.pi * t * Complex.I) := by
  simp [unitLoop, AddCircle.toCircle_apply_mk, Circle.coe_exp]

theorem isCircleEmbedding_unitLoop : IsCircleEmbedding 𝓘(ℝ, ℂ) unitLoop := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => unitLoop (t : S¹))
      (Complex.exp (2 * Real.pi * t * Complex.I) * (2 * Real.pi * 1 * Complex.I)) t := fun t => by
    simp only [unitLoop_coe]
    exact (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (2 * Real.pi : ℂ)).mul_const Complex.I).cexp
  refine isCircleEmbedding_of_deriv_ne_zero ?_ ?_ fun t => ?_
  · simp only [unitLoop_coe]
    exact ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const).cexp
  · exact fun x y h => AddCircle.injective_toCircle one_ne_zero (Subtype.ext h)
  · rw [(hd t).deriv]
    exact mul_ne_zero (Complex.exp_ne_zero _) (by simp [Real.pi_ne_zero])

/-- The definitions are not empty: the unit circle has an averaging coordinate. -/
theorem nonempty_averagingCoordinate_unitLoop : Nonempty (AveragingCoordinate unitLoop) :=
  exists_averagingCoordinate isCircleEmbedding_unitLoop

end SFT
