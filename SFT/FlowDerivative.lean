import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Differentiability of a flow in the initial value

Preparation for Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §18.2: the source uses
the tangent map `Tφ_T` of the flow of the Reeb vector field.  Mathlib has the existence and uniqueness
of integral curves, but not the differentiability of the flow in the initial value, which is proved
here on a finite-dimensional normed space, along a given trajectory on a compact time interval.

## Main results

* `exists_linear_solution`: a linear equation `D' = A(t) D` with continuous coefficients has a solution
  on `[0, b]` with any initial value.
* **`exists_flow_along`**: let `f` be a smooth vector field on an open set `U` and `c : [a, b] → U` a
  trajectory, `a ≤ 0 ≤ b`.  Then for `x` near `c(0)` there is a trajectory `α(x, ·) : [a, b] → U` with
  `α(x, 0) = x`, and `∂_x α(c(0), t) = D(t)` for the solution `D` of the variational equation
  `D' = Df(c(t)) D`, `D(0) = 1`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology Metric
open scoped NNReal Manifold

/-- Smoothness `C^∞`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

noncomputable section

namespace SFT

/-! ### Bounded Lipschitz equations -/

section Global

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- An equation `x' = v(t, x)` with `v` bounded and Lipschitz in `x` has solutions on every compact
interval, with any initial value. -/
theorem exists_solution_of_bounded [CompleteSpace G] {v : ℝ → G → G} {K L : ℝ≥0}
    (hv : ∀ t, LipschitzWith K (v t)) (hc : ∀ x, Continuous fun t => v t x)
    (hb : ∀ t x, ‖v t x‖ ≤ L) {a b : ℝ} (ha : a ≤ 0) (h0b : 0 ≤ b) (x₀ : G) :
    ∃ α : ℝ → G, α 0 = x₀ ∧ ∀ t ∈ Icc a b, HasDerivWithinAt α (v t (α t)) (Icc a b) t := by
  let t₀ : Icc a b := ⟨0, ha, h0b⟩
  let N : ℝ≥0 := ⟨max (b - 0) (0 - a), le_max_of_le_left (by linarith)⟩
  have hpl : IsPicardLindelof v t₀ x₀ (L * N) 0 L K :=
    { lipschitzOnWith := fun t _ => (hv t).lipschitzOnWith
      continuousOn := fun x _ => (hc x).continuousOn
      norm_le := fun t _ x _ => hb t x
      mul_max_le := (sub_zero ((L : ℝ) * N)).ge }
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- Two solutions of a Lipschitz equation on `[a, b]`, `a ≤ 0 ≤ b`:
`|f(t) - g(t)| ≤ |f(0) - g(0)| e^{K|t|}`. -/
theorem dist_le_of_solutions {v : ℝ → G → G} {K : ℝ≥0} (hv : ∀ t, LipschitzWith K (v t)) {a b : ℝ}
    {f g : ℝ → G}
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (v t (f t)) (Icc a b) t)
    (hg : ∀ t ∈ Icc a b, HasDerivWithinAt g (v t (g t)) (Icc a b) t) (ha : a ≤ 0) (hb : 0 ≤ b)
    {t : ℝ} (ht : t ∈ Icc a b) : dist (f t) (g t) ≤ dist (f 0) (g 0) * Real.exp (K * |t|) := by
  rcases le_total 0 t with h0 | h0
  · have key : ∀ {h : ℝ → G}, (∀ t ∈ Icc a b, HasDerivWithinAt h (v t (h t)) (Icc a b) t) →
        ∀ s ∈ Ico 0 b, HasDerivWithinAt h (v s (h s)) (Ici s) s := fun h' s hs =>
      (h' s ⟨ha.trans hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨ha.trans hs.1, hs.2⟩)
    have h1 := dist_le_of_trajectories_ODE (a := 0) (b := b) hv
      (fun s hs => (hf s ⟨ha.trans hs.1, hs.2⟩).continuousWithinAt.mono (Icc_subset_Icc_left ha))
      (key hf)
      (fun s hs => (hg s ⟨ha.trans hs.1, hs.2⟩).continuousWithinAt.mono (Icc_subset_Icc_left ha))
      (key hg) le_rfl t ⟨h0, ht.2⟩
    rw [sub_zero] at h1
    rwa [abs_of_nonneg h0]
  · -- the same after time reversal
    let v' : ℝ → G → G := fun s x => -v (-s) x
    have hv' : ∀ s, LipschitzWith K (v' s) := fun s => (hv (-s)).neg
    have hmaps : MapsTo (fun s : ℝ => -s) (Icc 0 (-a)) (Icc a b) := fun s hs =>
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have key : ∀ {h : ℝ → G}, (∀ t ∈ Icc a b, HasDerivWithinAt h (v t (h t)) (Icc a b) t) →
        ∀ s ∈ Icc 0 (-a), HasDerivWithinAt (fun s => h (-s)) (v' s (h (-s))) (Icc 0 (-a)) s := by
      intro h h' s hs
      have := (h' (-s) (hmaps hs)).scomp s (hasDerivAt_neg s).hasDerivWithinAt hmaps
      rw [neg_one_smul] at this
      exact this
    have key2 : ∀ {h : ℝ → G}, (∀ t ∈ Icc a b, HasDerivWithinAt h (v t (h t)) (Icc a b) t) →
        ∀ s ∈ Ico 0 (-a), HasDerivWithinAt (fun s => h (-s)) (v' s (h (-s))) (Ici s) s :=
      fun h' s hs => (key h' s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
    have h1 := dist_le_of_trajectories_ODE (a := 0) (b := -a) hv'
      (fun s hs => (key hf s hs).continuousWithinAt) (key2 hf)
      (fun s hs => (key hg s hs).continuousWithinAt) (key2 hg) le_rfl (-t)
      ⟨by linarith, by linarith [ht.1]⟩
    simpa [abs_of_nonpos h0] using h1

end Global

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Cut-off of a vector field**: a smooth `f` on an open set `U` agrees near a compact subset with a
smooth `g` with compact support on the whole space. -/
theorem exists_cutoff {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {U K : Set F}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {f : F → G} (hf : ContDiffOn ℝ ∞ f U) :
    ∃ g : F → G, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ (∀ᶠ y in 𝓝ˢ K, g y = f y) ∧
      ∀ y, ‖g y‖ ≤ ‖f y‖ := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨χ, h1, h0, h01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞)) 𝓘(ℝ, F)
    hK.isClosed hKL
  have hχ : ContDiff ℝ ∞ χ := χ.contMDiff.contDiff
  refine ⟨fun y => χ y • f y, ?_, ?_, ?_, fun y => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ L
    · exact hχ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds (hLU hy)))
    · refine contDiffAt_const (c := (0 : G)) |>.congr_of_eventuallyEq ?_
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hy] with z hz
      rw [h0 z hz, zero_smul]
  · exact HasCompactSupport.intro hL fun y hy => by rw [h0 y hy, zero_smul]
  · filter_upwards [h1] with y hy
    rw [hy, one_smul]
  · rw [norm_smul]
    have := h01 y
    rw [Real.norm_of_nonneg this.1]
    exact mul_le_of_le_one_left (norm_nonneg _) this.2

/-- **Linear equations have solutions on compact intervals**: `D' = A(t) D` on `[0, b]`. -/
theorem exists_linear_solution {A : ℝ → F →L[ℝ] F} {b : ℝ} (hb : 0 ≤ b)
    (hA : ContinuousOn A (Icc 0 b)) (x₀ : F) :
    ∃ D : ℝ → F, D 0 = x₀ ∧ ∀ t ∈ Icc 0 b, HasDerivWithinAt D (A t (D t)) (Icc 0 b) t := by
  -- a continuous extension of `A`, bounded
  let A' : ℝ → F →L[ℝ] F := fun t => A (projIcc 0 b hb t)
  have hA' : Continuous A' := (continuousOn_iff_continuous_domRestrict.1 hA).comp continuous_projIcc
  have hAA : ∀ t ∈ Icc 0 b, A' t = A t := fun t ht => by simp only [A', projIcc_of_mem hb ht]
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := b)).exists_bound_of_continuousOn hA
  set M : ℝ≥0 := M₀.toNNReal
  have hM : ∀ t, ‖A' t‖ ≤ M := fun t =>
    (hM₀ _ (projIcc 0 b hb t).2).trans (Real.le_coe_toNNReal _)
  -- the identity, cut off outside a large ball
  set R := ‖x₀‖ * Real.exp (M * b)
  obtain ⟨ρ, hρ, hρc, hρ1, hρn⟩ := exists_cutoff (F := F) isOpen_univ (isCompact_closedBall (0 : F) R)
    (subset_univ _) (f := id) contDiff_id.contDiffOn
  obtain ⟨C, hC⟩ := hρ.lipschitzWith_of_hasCompactSupport hρc (by simp)
  obtain ⟨B, hB⟩ := hρc.exists_bound_of_continuous hρ.continuous
  have hB' : ∀ y, ‖ρ y‖ ≤ B.toNNReal := fun y => (hB y).trans (Real.le_coe_toNNReal _)
  obtain ⟨D, hD0, hD⟩ := exists_solution_of_bounded (v := fun t x => A' t (ρ x)) (K := M * C)
    (L := M * B.toNNReal) (a := 0) (b := b)
    (fun t => ((A' t).lipschitz.weaken (hM t)).comp hC)
    (fun x => hA'.clm_apply continuous_const)
    (fun t x => ((A' t).le_opNorm _).trans (mul_le_mul (hM t) (hB' x) (norm_nonneg _) M.2))
    le_rfl hb x₀
  have hbound : ∀ t ∈ Icc 0 b, ‖D t‖ ≤ R := fun t ht => by
    have h1 := norm_le_gronwallBound_of_norm_deriv_right_le (f := D) (a := 0) (b := b)
      (δ := ‖x₀‖) (K := M) (ε := 0) (fun s hs => (hD s hs).continuousWithinAt)
      (fun s hs => (hD s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
      (by rw [hD0]) (fun s _ => by
        rw [add_zero]
        exact ((A' s).le_opNorm _).trans (mul_le_mul (hM s) (hρn _) (norm_nonneg _) M.2)) t ht
    rw [gronwallBound_ε0, sub_zero] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _))
    exact mul_le_mul_of_nonneg_left ht.2 M.2
  refine ⟨D, hD0, fun t ht => ?_⟩
  have h2 := hρ1.self_of_nhdsSet (D t) (by simpa using hbound t ht)
  have h3 := hD t ht
  rw [h2, hAA t ht] at h3
  exact h3

omit [FiniteDimensional ℝ F] in
/-- Taylor's formula to first order for a smooth map with compact support. -/
theorem exists_taylor_bound {g : F → F} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u y, ‖g y - g u - fderiv ℝ g u (y - u)‖ ≤ M * ‖y - u‖ ^ 2 := by
  have hg' : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  obtain ⟨M, hM⟩ := hg'.lipschitzWith_of_hasCompactSupport (hgc.fderiv ℝ) (by simp)
  refine ⟨M, M.2, fun u y => ?_⟩
  have hconv : Convex ℝ (closedBall u ‖y - u‖) := convex_closedBall _ _
  have h := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun z => g z - fderiv ℝ g u z) (f' := fun z => fderiv ℝ g z - fderiv ℝ g u)
    (C := M * ‖y - u‖) (x := u) (y := y)
    (fun z _ => (((hg.differentiable (by simp)) z).hasFDerivAt.sub
      (fderiv ℝ g u).hasFDerivAt).hasFDerivWithinAt)
    (fun z hz => by
      rw [← dist_eq_norm]
      refine (hM.dist_le_mul z u).trans (mul_le_mul_of_nonneg_left ?_ M.2)
      rwa [mem_closedBall] at hz)
    (mem_closedBall_self (norm_nonneg _)) (by rw [mem_closedBall, dist_eq_norm])
  have e : g y - fderiv ℝ g u y - (g u - fderiv ℝ g u u) = g y - g u - fderiv ℝ g u (y - u) := by
    rw [map_sub]; abel
  rw [e] at h
  exact h.trans (le_of_eq (by ring))

/-- **The flow along a trajectory, and its derivative in the initial value.** -/
theorem exists_flow_along {U : Set F} (hU : IsOpen U) {f : F → F} (hf : ContDiffOn ℝ ∞ f U)
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) {c : ℝ → F} (hcU : ∀ t ∈ Icc a b, c t ∈ U)
    (hc : ∀ t ∈ Icc a b, HasDerivWithinAt c (f (c t)) (Icc a b) t) :
    ∃ α : F → ℝ → F,
      (∀ᶠ x in 𝓝 (c 0), α x 0 = x ∧ ∀ t ∈ Icc a b, α x t ∈ U ∧
        HasDerivWithinAt (α x) (f (α x t)) (Icc a b) t) ∧ (∀ t ∈ Icc a b, α (c 0) t = c t) ∧
      ∀ D : ℝ → F →L[ℝ] F, D 0 = ContinuousLinearMap.id ℝ F →
        (∀ t ∈ Icc 0 b, HasDerivWithinAt D ((fderiv ℝ f (c t)).comp (D t)) (Icc 0 b) t) →
        ∀ t ∈ Icc 0 b, HasFDerivAt (fun x => α x t) (D t) (c 0) := by
  have h0ab : (0 : ℝ) ∈ Icc a b := ⟨ha, hb⟩
  have hcc : ContinuousOn c (Icc a b) := fun t ht => (hc t ht).continuousWithinAt
  have hK : IsCompact (c '' Icc a b) := isCompact_Icc.image_of_continuousOn hcc
  obtain ⟨g, hg, hgc, hgf, -⟩ := exists_cutoff hU hK (by rintro _ ⟨t, ht, rfl⟩; exact hcU t ht) hf
  -- a uniform neighbourhood of the trajectory on which `g = f`
  have hev : ∀ᶠ y in 𝓝ˢ (c '' Icc a b), g y = f y ∧ y ∈ U :=
    hgf.and (hU.mem_nhdsSet.2 (by rintro _ ⟨t, ht, rfl⟩; exact hcU t ht))
  obtain ⟨δ, hδ, hδs⟩ := hK.exists_thickening_subset_open isOpen_interior
    (subset_interior_iff_mem_nhdsSet.2 hev)
  have hgfδ : ∀ t ∈ Icc a b, ∀ y, dist y (c t) < δ → g y = f y ∧ y ∈ U := fun t ht y hy =>
    interior_subset (s := {y | g y = f y ∧ y ∈ U})
      (hδs (mem_thickening_iff.2 ⟨c t, mem_image_of_mem _ ht, hy⟩))
  obtain ⟨K, hKl⟩ := hg.lipschitzWith_of_hasCompactSupport hgc (by simp)
  obtain ⟨L, hL⟩ := hgc.exists_bound_of_continuous hg.continuous
  have hsol : ∀ x : F, ∃ α : ℝ → F, α 0 = x ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt α (g (α t)) (Icc a b) t := fun x =>
    exists_solution_of_bounded (v := fun _ => g) (K := K) (L := L.toNNReal) (fun _ => hKl)
      (fun _ => continuous_const) (fun _ y => (hL y).trans (Real.le_coe_toNNReal _)) ha hb x
  choose α hα0 hα using hsol
  have hc' : ∀ t ∈ Icc a b, HasDerivWithinAt c (g (c t)) (Icc a b) t := fun t ht => by
    rw [(hgfδ t ht (c t) (by rwa [dist_self])).1]; exact hc t ht
  set Λ := Real.exp (K * max |a| |b|)
  have hdist : ∀ x, ∀ t ∈ Icc a b, dist (α x t) (c t) ≤ dist x (c 0) * Λ := fun x t ht => by
    have h1 := dist_le_of_solutions (v := fun _ => g) (fun _ => hKl) (hα x) hc' ha hb ht
    rw [hα0] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) dist_nonneg)
    refine mul_le_mul_of_nonneg_left ?_ K.2
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]; exact le_max_of_le_right (ht.2.trans (le_abs_self b))
    · rw [abs_of_nonpos h]
      exact le_max_of_le_left ((neg_le_neg ht.1).trans (neg_le_abs a))
  have hnear : ∀ᶠ x in 𝓝 (c 0), dist x (c 0) * Λ < δ := by
    have : Tendsto (fun x => dist x (c 0) * Λ) (𝓝 (c 0)) (𝓝 0) := by
      have := ((continuous_id.dist continuous_const).mul (continuous_const (y := Λ))).tendsto
        (c 0) (f := fun x => dist x (c 0) * Λ)
      simpa using this
    exact this.eventually (gt_mem_nhds hδ)
  have hαc : ∀ t ∈ Icc a b, α (c 0) t = c t := fun t ht => by
    have := hdist (c 0) t ht
    rw [dist_self, zero_mul] at this
    exact dist_le_zero.1 this
  refine ⟨α, ?_, hαc, fun D hD0 hD t ht => ?_⟩
  · filter_upwards [hnear] with x hx
    refine ⟨hα0 x, fun t ht => ?_⟩
    have h1 := hgfδ t ht _ ((hdist x t ht).trans_lt hx)
    exact ⟨h1.2, h1.1 ▸ hα x t ht⟩
  · -- `β(t) = c(t) + D(t) k` is an approximate solution, up to `|k|²`
    have hsub : Icc 0 b ⊆ Icc a b := Icc_subset_Icc_left ha
    obtain ⟨M, hM0, hM⟩ := exists_taylor_bound hg hgc
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := b)).exists_bound_of_continuousOn
      (f := D) fun s hs => (hD s hs).continuousWithinAt
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, hb⟩)
    have hDg : ∀ s ∈ Icc 0 b, fderiv ℝ f (c s) = fderiv ℝ g (c s) := fun s hs => by
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [ball_mem_nhds (c s) hδ] with y hy
      exact (hgfδ s (hsub hs) y hy).1.symm
    have hbd : ∀ k : F, ‖α (c 0 + k) t - α (c 0) t - D t k‖ ≤
        (M * B ^ 2 * gronwallBound 0 K 1 t) * ‖k‖ ^ 2 := fun k => by
      have hG := dist_le_of_approx_trajectories_ODE (v := fun _ => g) (K := K) (a := 0) (b := b)
        (δ := 0) (εf := 0) (εg := M * (B * ‖k‖) ^ 2) (f := α (c 0 + k))
        (f' := fun s => g (α (c 0 + k) s)) (g := fun s => c s + D s k)
        (g' := fun s => g (c s) + (fderiv ℝ f (c s)) (D s k)) (fun _ => hKl)
        (fun s hs => (hα _ s (hsub hs)).continuousWithinAt.mono hsub)
        (fun s hs => (hα _ s (hsub ⟨hs.1, hs.2.le⟩)).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem ⟨ha.trans hs.1, hs.2⟩))
        (fun s _ => (dist_self _).le)
        (fun s hs => ((hcc s (hsub hs)).mono hsub).add
          ((hD s hs).continuousWithinAt.clm_apply continuousWithinAt_const))
        (fun s hs => ((hc' s (hsub ⟨hs.1, hs.2.le⟩)).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem ⟨ha.trans hs.1, hs.2⟩)).add (by
            have h1 := (hD s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
            simpa using h1.clm_apply (hasDerivWithinAt_const s _ k)))
        (fun s hs => by
          have hs' : s ∈ Icc 0 b := ⟨hs.1, hs.2.le⟩
          have h1 := hM (c s) (c s + D s k)
          rw [hDg s hs', dist_comm, dist_eq_norm, ← sub_sub]
          rw [add_sub_cancel_left] at h1
          refine h1.trans (mul_le_mul_of_nonneg_left ?_ hM0)
          exact pow_le_pow_left₀ (norm_nonneg _) (((D s).le_opNorm k).trans
            (mul_le_mul_of_nonneg_right (hB s hs') (norm_nonneg _))) 2)
        (by rw [hα0, hD0]; simp) t ht
      rw [hαc t (hsub ht), sub_sub, ← dist_eq_norm]
      refine hG.trans (le_of_eq ?_)
      have hlin : ∀ e : ℝ, gronwallBound 0 K e t = e * gronwallBound 0 K 1 t := fun e => by
        by_cases hK0 : (K : ℝ) = 0
        · rw [hK0, gronwallBound_K0, gronwallBound_K0]; ring
        · rw [gronwallBound_of_K_ne_0 hK0, gronwallBound_of_K_ne_0 hK0]; ring
      rw [zero_add, sub_zero, hlin]; ring
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine (Asymptotics.IsBigO.of_bound (M * B ^ 2 * gronwallBound 0 K 1 t)
      (Eventually.of_forall fun k => ?_)).trans_isLittleO
      (Asymptotics.isLittleO_norm_pow_id one_lt_two)
    refine (hbd k).trans (le_of_eq ?_)
    rw [Real.norm_of_nonneg (by positivity)]

end SFT
