import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Discs transversal to a linear subspace, and maps nearby in `C¹`

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Definition 3.6 (7), (8) (pp. 65–66), read in charts.

Let `f : F → E` be of class `C¹` near `0`, with `f(0) = 0` and `Df(0)` injective, and let `H ⊆ E` be
a linear complement of the image of `Df(0)`.  On small closed discs `f` is an embedding transversal
to `H` which meets `H` only at `0`; and every map `g` which is `C¹`-close to `f` on the disc is
again an embedding transversal to `H`, which meets `H` at exactly one point, and this point lies in
a prescribed smaller disc.  The proof composes with the projection `P : E → F` along `H`: then
`P ∘ g` is close to the identity in `C¹`, hence injective, and the zero of `P ∘ g` is found by the
contraction `y ↦ y - P(g(y))`.

## Main results

* `IsTransversalDisc g H r`: `g` is an injective immersion on the closed disc of radius `r`, and
  the image of `Dg(y)` is a complement of `H` at every point `y` of the disc.
* `isTransversalDisc_of_near_id`, `exists_zero_of_near_id`: the two halves for `P ∘ g` near the
  identity.
* **`exists_transversal_radius`**: Definition 3.6 (7) and (8) in charts, with uniform constants.
-/

open Set Function Filter Metric
open scoped Topology ContDiff

noncomputable section

namespace GWMemoir.General

variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- `g` restricted to the closed disc of radius `r` is an injective immersion transversal to the
linear subspace `H`, with `T_yF → E/H` an isomorphism at every point. -/
structure IsTransversalDisc (g : F → E) (H : Submodule ℝ E) (r : ℝ) : Prop where
  injOn : InjOn g (closedBall 0 r)
  immersion : ∀ y ∈ closedBall (0 : F) r, Injective (fderiv ℝ g y)
  transversal : ∀ y ∈ closedBall (0 : F) r, IsCompl (LinearMap.range (fderiv ℝ g y : F →ₗ[ℝ] E)) H

theorem IsTransversalDisc.mono {g : F → E} {H : Submodule ℝ E} {r r' : ℝ}
    (h : IsTransversalDisc g H r) (hr : r' ≤ r) : IsTransversalDisc g H r' :=
  ⟨h.injOn.mono (closedBall_subset_closedBall hr),
    fun y hy => h.immersion y (closedBall_subset_closedBall hr hy),
    fun y hy => h.transversal y (closedBall_subset_closedBall hr hy)⟩

/-- A linear map `F → F` at distance at most `1/2` from the identity is injective. -/
lemma injective_of_near_id {T : F →L[ℝ] F} (h : ‖T - ContinuousLinearMap.id ℝ F‖ ≤ 1 / 2) :
    Injective T := by
  refine (injective_iff_map_eq_zero T).2 fun v hv => ?_
  have h1 := (T - ContinuousLinearMap.id ℝ F).le_of_opNorm_le h v
  rw [_root_.sub_apply, hv, ContinuousLinearMap.id_apply, zero_sub, norm_neg] at h1
  have : ‖v‖ ≤ 0 := by linarith [norm_nonneg v]
  exact norm_le_zero_iff.1 this

/-- `y ↦ P(g(y)) - y` is `1/2`-Lipschitz where `P ∘ Dg` is close to the identity. -/
lemma norm_sub_sub_le_of_near_id {g : F → E} {P : E →L[ℝ] F} {r : ℝ}
    (hd : ∀ y ∈ closedBall (0 : F) r, DifferentiableAt ℝ g y)
    (hP : ∀ y ∈ closedBall (0 : F) r,
      ‖P.comp (fderiv ℝ g y) - ContinuousLinearMap.id ℝ F‖ ≤ 1 / 2)
    {x y : F} (hx : x ∈ closedBall (0 : F) r) (hy : y ∈ closedBall (0 : F) r) :
    ‖(P (g y) - y) - (P (g x) - x)‖ ≤ 1 / 2 * ‖y - x‖ := by
  refine (convex_closedBall (0 : F) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun z => P (g z) - z)
    (f' := fun z => P.comp (fderiv ℝ g z) - ContinuousLinearMap.id ℝ F) (fun z hz => ?_) hP hx hy
  exact ((P.hasFDerivAt.comp z (hd z hz).hasFDerivAt).sub (hasFDerivAt_id z)).hasFDerivWithinAt

/-- If `P ∘ Dg` is close to the identity on the disc, then `g` is an injective immersion of the
disc, transversal to `ker P`. -/
theorem isTransversalDisc_of_near_id [FiniteDimensional ℝ F] {g : F → E} {P : E →L[ℝ] F} {r : ℝ}
    (hd : ∀ y ∈ closedBall (0 : F) r, DifferentiableAt ℝ g y)
    (hP : ∀ y ∈ closedBall (0 : F) r,
      ‖P.comp (fderiv ℝ g y) - ContinuousLinearMap.id ℝ F‖ ≤ 1 / 2) :
    IsTransversalDisc g (LinearMap.ker (P : E →ₗ[ℝ] F)) r := by
  have hinj : ∀ y ∈ closedBall (0 : F) r, Injective (P.comp (fderiv ℝ g y)) := fun y hy =>
    injective_of_near_id (hP y hy)
  refine ⟨fun x hx y hy hxy => ?_, fun y hy a b hab => hinj y hy ?_, fun y hy => ?_⟩
  · have h := norm_sub_sub_le_of_near_id hd hP hx hy
    rw [hxy, sub_sub_sub_cancel_left, norm_sub_rev] at h
    have : ‖y - x‖ ≤ 0 := by linarith [norm_nonneg (y - x)]
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 this)).symm
  · simp only [ContinuousLinearMap.comp_apply, hab]
  · have hsurj : Surjective (P.comp (fderiv ℝ g y)) :=
      (LinearMap.injective_iff_surjective (f := (P.comp (fderiv ℝ g y) : F →ₗ[ℝ] F))).1 (hinj y hy)
    refine ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff.2 (eq_top_iff.2 fun e _ => ?_)⟩
    · rintro _ ⟨v, rfl⟩ hv
      have hv0 : v = 0 := hinj y hy (by
        rw [map_zero]; exact hv)
      rw [hv0, map_zero]
    · obtain ⟨v, hv⟩ := hsurj (P e)
      refine Submodule.mem_sup.2 ⟨fderiv ℝ g y v, ⟨v, rfl⟩, e - fderiv ℝ g y v, ?_, by abel⟩
      change P (e - fderiv ℝ g y v) = 0
      rw [map_sub, sub_eq_zero]
      exact hv.symm

/-- If `P ∘ Dg` is close to the identity on the disc of radius `r` and `P(g(0))` is small compared
with `ρ ≤ r`, then `P ∘ g` has a zero in the disc of radius `ρ`. -/
theorem exists_zero_of_near_id [CompleteSpace F] {g : F → E} {P : E →L[ℝ] F} {r ρ : ℝ} (hρ : 0 ≤ ρ)
    (hρr : ρ ≤ r) (hd : ∀ y ∈ closedBall (0 : F) r, DifferentiableAt ℝ g y)
    (hP : ∀ y ∈ closedBall (0 : F) r,
      ‖P.comp (fderiv ℝ g y) - ContinuousLinearMap.id ℝ F‖ ≤ 1 / 2)
    (h0 : ‖P (g 0)‖ ≤ ρ / 2) : ∃ y ∈ closedBall (0 : F) ρ, P (g y) = 0 := by
  have hsub : closedBall (0 : F) ρ ⊆ closedBall 0 r := closedBall_subset_closedBall hρr
  set T : F → F := fun y => y - P (g y) with hT
  have hlip : ∀ x ∈ closedBall (0 : F) ρ, ∀ y ∈ closedBall (0 : F) ρ,
      ‖T y - T x‖ ≤ 1 / 2 * ‖y - x‖ := fun x hx y hy => by
    have h := norm_sub_sub_le_of_near_id hd hP (hsub hx) (hsub hy)
    have e : T y - T x = -((P (g y) - y) - (P (g x) - x)) := by simp only [hT]; abel
    rw [e, norm_neg]; exact h
  have hmaps : MapsTo T (closedBall 0 ρ) (closedBall 0 ρ) := fun y hy => by
    rw [mem_closedBall_zero_iff] at hy ⊢
    have h1 := hlip 0 (mem_closedBall_self hρ) y (mem_closedBall_zero_iff.2 hy)
    have h2 : ‖T 0‖ ≤ ρ / 2 := by simp only [hT, zero_sub, norm_neg]; exact h0
    rw [sub_zero] at h1
    calc ‖T y‖ = ‖(T y - T 0) + T 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖T y - T 0‖ + ‖T 0‖ := norm_add_le _ _
      _ ≤ ρ := by linarith
  have hc : ContractingWith (1 / 2 : NNReal) (hmaps.restrict T _ _) := by
    refine ⟨by rw [div_lt_iff₀] <;> norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have := hlip y y.2 x x.2
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    simpa using this
  obtain ⟨y, hy, hfix, -⟩ := hc.exists_fixedPoint' isClosed_closedBall.isComplete hmaps
    (mem_closedBall_self hρ) (edist_ne_top _ _)
  refine ⟨y, hy, ?_⟩
  have h1 : y - P (g y) = y := hfix
  exact sub_eq_self.1 h1

/-- **Memoir Definition 3.6 (7), (8), in charts.**  Let `f` be of class `C¹` at `0`, `f(0) = 0`,
`Df(0)` injective and `H` a complement of its image.  There is `r₀ > 0` such that for every
`0 < r ≤ r₀`: `f` is `C¹` near the closed disc `D` of radius `r`, is an injective immersion of `D`
transversal to `H`, and meets `H` in `D` only at `0`.  Moreover, for every `0 < r' < r` there is
`ε > 0` such that every `g` which is `ε`-close to `f` in `C¹` on `D` is an injective immersion of
`D` transversal to `H`, and there is exactly one `y ∈ D` with `g(y) ∈ H`; it satisfies
`‖y‖ < r'`. -/
theorem exists_transversal_radius [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] {f : F → E}
    (hf : ContDiffAt ℝ 1 f 0) (h0 : f 0 = 0) (hinj : Injective (fderiv ℝ f 0)) {H : Submodule ℝ E}
    (hH : IsCompl (LinearMap.range (fderiv ℝ f 0 : F →ₗ[ℝ] E)) H) :
    ∃ r₀ > 0, (∀ y ∈ closedBall (0 : F) r₀, ContDiffAt ℝ 1 f y) ∧ ∀ r, 0 < r → r ≤ r₀ →
      IsTransversalDisc f H r ∧ (∀ y ∈ closedBall (0 : F) r, f y ∈ H → y = 0) ∧
      ∀ r', 0 < r' → r' < r → ∃ ε > 0, ∀ g : F → E,
        (∀ y ∈ closedBall (0 : F) r, DifferentiableAt ℝ g y ∧ ‖g y - f y‖ ≤ ε ∧
          ‖fderiv ℝ g y - fderiv ℝ f y‖ ≤ ε) →
        IsTransversalDisc g H r ∧ ∃ y ∈ ball (0 : F) r', g y ∈ H ∧
          ∀ y' ∈ closedBall (0 : F) r, g y' ∈ H → y' = y := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  -- the projection `P : E → F` along `H`, inverse to `Df(0)`
  obtain ⟨P, hPker, hPid⟩ : ∃ P : E →L[ℝ] F, LinearMap.ker (P : E →ₗ[ℝ] F) = H ∧
      P.comp (fderiv ℝ f 0) = ContinuousLinearMap.id ℝ F := by
    set A : F →ₗ[ℝ] E := (fderiv ℝ f 0 : F →ₗ[ℝ] E) with hA
    set e : F ≃ₗ[ℝ] LinearMap.range A := LinearEquiv.ofInjective A hinj with he
    set P₀ : E →ₗ[ℝ] F := e.symm.toLinearMap ∘ₗ (Submodule.projectionOnto _ _ hH) with hP₀
    refine ⟨LinearMap.toContinuousLinearMap P₀, ?_, ?_⟩
    · ext x
      simp [hP₀]
    · ext v
      change e.symm (Submodule.projectionOnto _ _ hH (A v)) = v
      have h1 : A v = ((e v : LinearMap.range A) : E) := rfl
      rw [h1, Submodule.projectionOnto_apply_left, LinearEquiv.symm_apply_apply]
  have hPH : ∀ w, P w = 0 ↔ w ∈ H := fun w => by rw [← hPker]; rfl
  -- the radius
  have hcont : ContinuousAt (fun y => P.comp (fderiv ℝ f y) - ContinuousLinearMap.id ℝ F) 0 := by
    have h1 : ContinuousAt (fderiv ℝ f) 0 :=
      hf.continuousAt_fderiv one_ne_zero
    exact ((continuousAt_const (y := P)).clm_comp h1).sub continuousAt_const
  have hev : ∀ᶠ y in 𝓝 (0 : F), ContDiffAt ℝ 1 f y ∧
      ‖P.comp (fderiv ℝ f y) - ContinuousLinearMap.id ℝ F‖ < 1 / 4 := by
    refine (hf.eventually (by simp)).and ?_
    have h2 := hcont.norm
    refine h2.eventually_lt continuousAt_const ?_
    simp only [hPid, sub_self, norm_zero]; norm_num
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨r₁ / 2, by positivity, fun y hy => (hball y (closedBall_subset_ball (by linarith) hy)).1,
    fun r hr hrr => ?_⟩
  have hsub : closedBall (0 : F) r ⊆ ball 0 r₁ := closedBall_subset_ball (by linarith)
  have hdf : ∀ y ∈ closedBall (0 : F) r, DifferentiableAt ℝ f y := fun y hy =>
    (hball y (hsub hy)).1.differentiableAt one_ne_zero
  have hnf : ∀ y ∈ closedBall (0 : F) r,
      ‖P.comp (fderiv ℝ f y) - ContinuousLinearMap.id ℝ F‖ ≤ 1 / 4 := fun y hy =>
    (hball y (hsub hy)).2.le
  have hTf : IsTransversalDisc f H r := hPker ▸ isTransversalDisc_of_near_id hdf fun y hy =>
    (hnf y hy).trans (by norm_num)
  -- uniqueness of the intersection point
  have huniq : ∀ g : F → E, (∀ y ∈ closedBall (0 : F) r, DifferentiableAt ℝ g y) →
      (∀ y ∈ closedBall (0 : F) r,
        ‖P.comp (fderiv ℝ g y) - ContinuousLinearMap.id ℝ F‖ ≤ 1 / 2) →
      ∀ x ∈ closedBall (0 : F) r, ∀ y ∈ closedBall (0 : F) r, g x ∈ H → g y ∈ H → y = x := by
    intro g hg hgP x hx y hy hxH hyH
    have h := norm_sub_sub_le_of_near_id hg hgP hx hy
    rw [(hPH _).2 hxH, (hPH _).2 hyH, sub_sub_sub_cancel_left, norm_sub_rev] at h
    have : ‖y - x‖ ≤ 0 := by linarith [norm_nonneg (y - x)]
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  refine ⟨hTf, fun y hy hyH => huniq f hdf (fun y hy => (hnf y hy).trans (by norm_num)) 0
    (mem_closedBall_self hr.le) y hy (h0 ▸ H.zero_mem) hyH, fun r' hr' hrr' => ?_⟩
  set c : ℝ := ‖P‖ + 1 with hc
  have hc0 : 0 < c := by positivity
  refine ⟨min (1 / 4) (r' / 4) / c, by positivity, fun g hg => ?_⟩
  set ε := min (1 / 4) (r' / 4) / c with hε
  have hPε : ‖P‖ * ε ≤ min (1 / 4) (r' / 4) := by
    calc ‖P‖ * ε ≤ c * ε := by gcongr; linarith
      _ = min (1 / 4) (r' / 4) := by rw [hε]; field_simp
  have hgd : ∀ y ∈ closedBall (0 : F) r, DifferentiableAt ℝ g y := fun y hy => (hg y hy).1
  have hgP : ∀ y ∈ closedBall (0 : F) r,
      ‖P.comp (fderiv ℝ g y) - ContinuousLinearMap.id ℝ F‖ ≤ 1 / 2 := fun y hy => by
    have e : P.comp (fderiv ℝ g y) - ContinuousLinearMap.id ℝ F =
        P.comp (fderiv ℝ g y - fderiv ℝ f y) +
          (P.comp (fderiv ℝ f y) - ContinuousLinearMap.id ℝ F) := by
      rw [ContinuousLinearMap.comp_sub]; abel
    rw [e]
    have h1 : ‖P.comp (fderiv ℝ g y - fderiv ℝ f y)‖ ≤ 1 / 4 :=
      (P.opNorm_comp_le _).trans ((mul_le_mul_of_nonneg_left (hg y hy).2.2
        (norm_nonneg P)).trans (hPε.trans (min_le_left _ _)))
    linarith [norm_add_le (P.comp (fderiv ℝ g y - fderiv ℝ f y))
      (P.comp (fderiv ℝ f y) - ContinuousLinearMap.id ℝ F), hnf y hy]
  refine ⟨hPker ▸ isTransversalDisc_of_near_id hgd hgP, ?_⟩
  have hg0 : ‖P (g 0)‖ ≤ r' / 2 / 2 := by
    have h1 := (hg 0 (mem_closedBall_self hr.le)).2.1
    rw [h0, sub_zero] at h1
    calc ‖P (g 0)‖ ≤ ‖P‖ * ‖g 0‖ := P.le_opNorm _
      _ ≤ ‖P‖ * ε := by gcongr
      _ ≤ r' / 4 := hPε.trans (min_le_right _ _)
      _ = r' / 2 / 2 := by ring
  obtain ⟨y, hy, hy0⟩ := exists_zero_of_near_id (ρ := r' / 2) (by positivity) (by linarith)
    hgd hgP hg0
  exact ⟨y, closedBall_subset_ball (by linarith) hy, (hPH _).1 hy0, fun y' hy' hy'H =>
    huniq g hgd hgP y (closedBall_subset_closedBall (by linarith) hy) y' hy' ((hPH _).1 hy0) hy'H⟩

end GWMemoir.General
