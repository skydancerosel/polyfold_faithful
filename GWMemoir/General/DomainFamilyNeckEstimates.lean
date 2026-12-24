import GWMemoir.General.DomainFamilyNeckEquation

/-!
# Uniform estimates in the necks

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, Theorems 2.13 and 2.19: the change of the plumbing coordinates.

Let `f_u = z ∘ ψ_u ∘ w⁻¹` be the expression of `ψ_u` in the coordinates of a neck.

## Main results

* `Neck.fx`: the function `f_u`; `Neck.fx_zero`.
* **`Neck.exists_biLipschitz`**: `f_u` is bi-Lipschitz on `|w| ≤ 4 R`, uniformly for small `u`.
* **`Neck.exists_mu_bound`**: bounds for `μ(ξ) = Q(0) / Q(ξ) - 1`, uniformly for small `u`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open NodalSurface

variable {m : ℕ} {X : NodalSurface m} {Z : Set X.S} {k : AlmostComplexStructure E2 X.S}

namespace Neck

variable (n : Neck k) (𝒜 : DiscAtlas k Z) (L : LocalAddition E2 X.S)

/-- **The expression of `ψ_u`** in the coordinates `w` and `z`. -/
def fx (u : 𝒜.FieldSpace) (w : ℂ) : ℂ := n.φ₁ (𝒜.psi L u (n.φ.symm w))

/-- The transition `z ∘ w⁻¹`. -/
def trans (w : ℂ) : ℂ := n.φ₁ (n.φ.symm w)

lemma psi_zero (x : X.S) : 𝒜.psi L 0 x = x := by
  change L.ex ⟨x, 𝒜.vecAt x 0⟩ = x
  rw [map_zero]; exact L.ex_zero x

lemma hasDerivAt_trans {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) (4 * n.R)) :
    ∃ a : ℂ, a ≠ 0 ∧ HasDerivAt n.trans a w := by
  have h1 := n.hol.hasDerivAt_change n.hol₁ (n.φ.map_target (n.target hw)) (n.maps w hw)
  rwa [n.φ.right_inv (n.target hw)] at h1

lemma injOn_trans : InjOn n.trans (closedBall 0 (4 * n.R)) := fun w hw w' hw' h => by
  have h1 := n.φ₁.injOn (n.maps w hw) (n.maps w' hw') h
  have h2 := congrArg n.φ h1
  rwa [n.φ.right_inv (n.target hw), n.φ.right_inv (n.target hw')] at h2

variable {𝒜} in
/-- `(u, w) ↦ f_u(w)` is continuous at `(0, w₀)`. -/
lemma tendsto_fx {w₀ : ℂ} (hw : w₀ ∈ closedBall (0 : ℂ) (4 * n.R)) :
    Tendsto (fun a : 𝒜.FieldSpace × ℂ => n.fx 𝒜 L a.1 a.2) (𝓝 (0, w₀)) (𝓝 (n.trans w₀)) := by
  have h1 : Tendsto (fun a : 𝒜.FieldSpace × ℂ => (a.1, n.φ.symm a.2)) (𝓝 (0, w₀)) (𝓝 (0, n.φ.symm w₀)) := by
    have h2 : Tendsto (fun a : 𝒜.FieldSpace × ℂ => a.1) (𝓝 (0, w₀)) (𝓝 0) := continuous_fst.tendsto _
    have h3 : Tendsto (fun a : 𝒜.FieldSpace × ℂ => a.2) (𝓝 (0, w₀)) (𝓝 w₀) := continuous_snd.tendsto _
    exact h2.prodMk_nhds ((n.φ.continuousAt_symm (n.target hw)).tendsto.comp h3)
  have h4 := (𝒜.tendsto_psi L (n.φ.symm w₀)).comp h1
  have h5 : Tendsto n.φ₁ (𝓝 (n.φ.symm w₀)) (𝓝 (n.φ₁ (n.φ.symm w₀))) :=
    (n.φ₁.continuousAt (n.maps w₀ hw)).tendsto
  exact h5.comp h4

variable {𝒜} in
/-- **The derivative of `f_u(w)`** is near that of the transition for `(u, w)` near `(0, w₀)`. -/
theorem eventually_fderiv_fx {w₀ : ℂ} (hw : w₀ ∈ closedBall (0 : ℂ) (4 * n.R)) :
    ∃ A : ℂ →L[ℝ] ℂ, (∃ a : ℂ, a ≠ 0 ∧ ∀ v, A v = a * v) ∧ ∀ ε > 0,
      ∀ᶠ q : 𝒜.FieldSpace × ℂ in 𝓝 (0, w₀), ∃ D, HasFDerivAt (n.fx 𝒜 L q.1) D q.2 ∧ ‖D - A‖ < ε := by
  have ht := n.target hw
  set p₀ := n.φ.symm w₀ with hp₀
  have hp₀s := n.φ.map_target ht
  obtain ⟨i, hx, hd⟩ := 𝒜.cover p₀
  have hz₀ := (𝒜.ψ i).map_source hx
  -- the three factors
  let P : ℂ → ℂ := fun y => n.φ₁ ((𝒜.ψ i).symm y)
  let G : ℂ → ℂ := fun w => 𝒜.ψ i (n.φ.symm w)
  have hG : ContDiffAt ℝ ∞ G w₀ := by
    have := n.hol.smoothChart.contDiffAt_change (𝒜.smooth i) hp₀s hx
    rwa [n.φ.right_inv ht] at this
  have hP : ContDiffAt ℝ ∞ P (𝒜.ψ i p₀) := (𝒜.smooth i).contDiffAt_change n.hol₁.smoothChart hx (n.maps w₀ hw)
  let Df : 𝒜.FieldSpace × ℂ → ℂ →L[ℝ] ℂ := fun q =>
    (fderiv ℝ P (exR L (𝒜.ψ i) (G q.2, (q.1.1 i).1.fn (G q.2)))) *
      (𝒜.tanR L i (G q.2, (q.1.1 i).1.fn (G q.2), (q.1.1 i).2.fn (G q.2)) * fderiv ℝ G q.2)
  let A : ℂ →L[ℝ] ℂ := fderiv ℝ P (𝒜.ψ i p₀) * fderiv ℝ G w₀
  have hfst : Tendsto (fun q : 𝒜.FieldSpace × ℂ => q.1) (𝓝 (0, w₀)) (𝓝 0) := continuous_fst.tendsto _
  have hsnd : Tendsto (fun q : 𝒜.FieldSpace × ℂ => q.2) (𝓝 (0, w₀)) (𝓝 w₀) := continuous_snd.tendsto _
  have hGt : Tendsto (fun q : 𝒜.FieldSpace × ℂ => G q.2) (𝓝 (0, w₀)) (𝓝 (𝒜.ψ i p₀)) :=
    hG.continuousAt.tendsto.comp hsnd
  have hdat : Tendsto (fun q : 𝒜.FieldSpace × ℂ => (G q.2, (q.1.1 i).1.fn (G q.2), (q.1.1 i).2.fn (G q.2)))
      (𝓝 (0, w₀)) (𝓝 (𝒜.ψ i p₀, 0, 0)) := (𝒜.tendsto_data i _).comp (hfst.prodMk_nhds hGt)
  have hdom0 : (𝒜.ψ i p₀, (0 : ℂ)) ∈ addDom L (𝒜.ψ i) := zero_mem_addDom hz₀
  have hT : Tendsto (fun q : 𝒜.FieldSpace × ℂ => 𝒜.tanR L i (G q.2, (q.1.1 i).1.fn (G q.2),
      (q.1.1 i).2.fn (G q.2))) (𝓝 (0, w₀)) (𝓝 1) := by
    have h1 := (𝒜.contDiffAt_tanR L i (p := (𝒜.ψ i p₀, 0, 0)) hdom0).continuousAt.tendsto
    rw [show 𝒜.tanR L i (𝒜.ψ i p₀, 0, 0) = 1 by
      rw [DiscAtlas.tanR, crT_base (𝒜.smooth i) hz₀, add_zero]] at h1
    exact h1.comp hdat
  have hex : Tendsto (fun q : 𝒜.FieldSpace × ℂ => exR L (𝒜.ψ i) (G q.2, (q.1.1 i).1.fn (G q.2)))
      (𝓝 (0, w₀)) (𝓝 (𝒜.ψ i p₀)) := by
    have h1 := (contDiffAt_exR (L := L) (𝒜.smooth i) hdom0).continuousAt.tendsto
    rw [exR_zero hz₀] at h1
    have hpr : Continuous fun p : ℂ × ℂ × (ℂ →L[ℝ] ℂ) => (p.1, p.2.1) := by fun_prop
    exact h1.comp ((hpr.tendsto (𝒜.ψ i p₀, 0, 0)).comp hdat)
  have hDf : Tendsto Df (𝓝 (0, w₀)) (𝓝 A) := by
    have h1 := ((hP.fderiv_right (m := ∞) (by simp)).continuousAt.tendsto.comp hex)
    have h2 := ((hG.fderiv_right (m := ∞) (by simp)).continuousAt.tendsto.comp hsnd)
    have h3 := h1.mul (hT.mul h2)
    rw [one_mul] at h3
    exact h3
  refine ⟨A, ?_, fun ε hε => ?_⟩
  · -- the derivative of the transition
    obtain ⟨a, ha0, ha⟩ := n.hasDerivAt_trans hw
    refine ⟨a, ha0, fun v => ?_⟩
    have h1 : HasFDerivAt (fun w => P (G w)) A w₀ :=
      HasFDerivAt.comp w₀ (g := P) (hP.differentiableAt (by simp)).hasFDerivAt
        (hG.differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt n.trans ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ) w₀ :=
      ha.hasFDerivAt.restrictScalars ℝ
    have h3 : n.trans =ᶠ[𝓝 w₀] fun w => P (G w) := by
      filter_upwards [(n.φ.continuousAt_symm ht).preimage_mem_nhds ((𝒜.ψ i).open_source.mem_nhds hx)] with w hw'
      change n.φ₁ (n.φ.symm w) = n.φ₁ ((𝒜.ψ i).symm (𝒜.ψ i (n.φ.symm w)))
      rw [(𝒜.ψ i).left_inv hw']
    have h4 := (h1.congr_of_eventuallyEq h3).unique h2
    rw [h4]
    change v • a = a * v
    rw [smul_eq_mul, mul_comm]
  · have h1 : ∀ᶠ q in 𝓝 ((0, w₀) : 𝒜.FieldSpace × ℂ), ‖Df q - A‖ < ε := by
      have := (tendsto_iff_norm_sub_tendsto_zero.1 hDf).eventually (gt_mem_nhds hε)
      exact this
    have h2 : ∀ᶠ w in 𝓝 w₀, w ∈ n.φ.target ∧ n.φ.symm w ∈ (𝒜.ψ i).source ∧ ‖𝒜.ψ i (n.φ.symm w)‖ < 1 := by
      have k1 := (n.φ.continuousAt_symm ht).preimage_mem_nhds ((𝒜.ψ i).open_source.mem_nhds hx)
      filter_upwards [n.φ.open_target.mem_nhds ht, k1, hG.continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hd))] with w a b c using ⟨a, b, mem_ball_zero_iff.1 c⟩
    have h3 : ∀ᶠ q in 𝓝 ((0, w₀) : 𝒜.FieldSpace × ℂ), 𝒜.psi L q.1 (n.φ.symm q.2) ∈ n.φ₁.source := by
      have k1 : Tendsto (fun a : 𝒜.FieldSpace × ℂ => (a.1, n.φ.symm a.2)) (𝓝 (0, w₀)) (𝓝 (0, p₀)) :=
        hfst.prodMk_nhds ((n.φ.continuousAt_symm ht).tendsto.comp hsnd)
      exact ((𝒜.tendsto_psi L p₀).comp k1).eventually (n.φ₁.open_source.mem_nhds (n.maps w₀ hw))
    filter_upwards [h1, hsnd.eventually h2, h3, hfst.eventually (𝒜.eventually_goodData L),
      hsnd.eventually h2.eventually_nhds] with q q1 ⟨q2, q3, q4⟩ q5 q6 q7
    refine ⟨Df q, ?_, q1⟩
    obtain ⟨r1, r2⟩ := q6.read q3 (mem_closedBall_zero_iff.2 q4.le)
    have e1 : HasFDerivAt G (fderiv ℝ G q.2) q.2 := by
      have := n.hol.smoothChart.contDiffAt_change (𝒜.smooth i) (n.φ.map_target q2) q3
      rw [n.φ.right_inv q2] at this
      exact (this.differentiableAt (by simp)).hasFDerivAt
    have e2 := q6.hasFDerivAt_read (i := i) q4
    have e3 : HasFDerivAt P (fderiv ℝ P (exR L (𝒜.ψ i) (G q.2, (q.1.1 i).1.fn (G q.2))))
        (exR L (𝒜.ψ i) (G q.2, (q.1.1 i).1.fn (G q.2))) := by
      have := (𝒜.smooth i).contDiffAt_change n.hol₁.smoothChart r1 q5
      rw [r2] at this
      exact (this.differentiableAt (by simp)).hasFDerivAt
    have e4 := HasFDerivAt.comp q.2 (g := P)
      (f := fun w => exR L (𝒜.ψ i) (G w, (q.1.1 i).1.fn (G w))) e3
      (HasFDerivAt.comp q.2 (g := fun z => exR L (𝒜.ψ i) (z, (q.1.1 i).1.fn z)) (f := G) e2 e1)
    refine e4.congr_of_eventuallyEq ?_
    filter_upwards [q7] with w ⟨w1, w2, w3⟩
    obtain ⟨s1, s2⟩ := q6.read w2 (mem_closedBall_zero_iff.2 w3.le)
    change n.φ₁ (𝒜.psi L q.1 (n.φ.symm w)) = n.φ₁ ((𝒜.ψ i).symm (exR L (𝒜.ψ i) (𝒜.ψ i (n.φ.symm w), _)))
    rw [← s2, (𝒜.ψ i).left_inv s1]

/-- **`f_u` is bi-Lipschitz** on `|w| ≤ 4 R`, uniformly for small `u`. -/
theorem exists_biLipschitz : ∃ κ > 0, ∀ᶠ u : 𝒜.FieldSpace in 𝓝 0,
    ∀ w ∈ closedBall (0 : ℂ) (4 * n.R), ∀ w' ∈ closedBall (0 : ℂ) (4 * n.R),
      κ * ‖w - w'‖ ≤ ‖n.fx 𝒜 L u w - n.fx 𝒜 L u w'‖ ∧ κ * ‖n.fx 𝒜 L u w - n.fx 𝒜 L u w'‖ ≤ ‖w - w'‖ := by
  set B := closedBall (0 : ℂ) (4 * n.R) with hB
  have hBc : IsCompact (B ×ˢ B) := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have key := domainFamily_eventually_forall_compact (p₀ := ((0, 0) : 𝒜.FieldSpace × ℝ)) hBc
    (Q := fun a b => 0 ≤ a.2 → a.2 * ‖b.1 - b.2‖ ≤ ‖n.fx 𝒜 L a.1 b.1 - n.fx 𝒜 L a.1 b.2‖ ∧
      a.2 * ‖n.fx 𝒜 L a.1 b.1 - n.fx 𝒜 L a.1 b.2‖ ≤ ‖b.1 - b.2‖) ?_
  · have h1 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ u in 𝓝 (0 : 𝒜.FieldSpace), ∀ b ∈ B ×ˢ B,
        0 ≤ κ → κ * ‖b.1 - b.2‖ ≤ ‖n.fx 𝒜 L u b.1 - n.fx 𝒜 L u b.2‖ ∧
          κ * ‖n.fx 𝒜 L u b.1 - n.fx 𝒜 L u b.2‖ ≤ ‖b.1 - b.2‖ := by
      obtain ⟨O₁, hO₁, O₂, hO₂, hO⟩ := mem_nhds_prod_iff.1 key
      filter_upwards [mem_nhdsWithin_of_mem_nhds hO₂] with κ hκ
      filter_upwards [hO₁] with u hu
      exact hO (mk_mem_prod hu hκ)
    obtain ⟨κ, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨κ, h3, h2.mono fun u hu w hw w' hw' => hu (w, w') ⟨hw, hw'⟩ (le_of_lt h3)⟩
  rintro ⟨w₀, w₀'⟩ ⟨hw, hw'⟩
  have hκ : Tendsto (fun q : (𝒜.FieldSpace × ℝ) × (ℂ × ℂ) => q.1.2) (𝓝 ((0, 0), (w₀, w₀'))) (𝓝 0) :=
    (continuous_snd.comp continuous_fst).tendsto _
  have hu : Tendsto (fun q : (𝒜.FieldSpace × ℝ) × (ℂ × ℂ) => q.1.1) (𝓝 ((0, 0), (w₀, w₀'))) (𝓝 0) :=
    (continuous_fst.comp continuous_fst).tendsto _
  have h1 : Tendsto (fun q : (𝒜.FieldSpace × ℝ) × (ℂ × ℂ) => q.2.1) (𝓝 ((0, 0), (w₀, w₀'))) (𝓝 w₀) :=
    (continuous_fst.comp continuous_snd).tendsto _
  have h2 : Tendsto (fun q : (𝒜.FieldSpace × ℝ) × (ℂ × ℂ) => q.2.2) (𝓝 ((0, 0), (w₀, w₀'))) (𝓝 w₀') :=
    (continuous_snd.comp continuous_snd).tendsto _
  by_cases hne : w₀ = w₀'
  · subst hne
    obtain ⟨A, ⟨a, ha0, hA⟩, hD⟩ := n.eventually_fderiv_fx (𝒜 := 𝒜) L hw
    have ha := norm_pos_iff.2 ha0
    obtain ⟨O₁, hO₁, O₂, hO₂, hO⟩ := mem_nhds_prod_iff.1 (hD (‖a‖ / 2) (by positivity))
    obtain ⟨ρ, hρ, hρO⟩ := Metric.mem_nhds_iff.1 hO₂
    have hκ' : ∀ᶠ q : (𝒜.FieldSpace × ℝ) × (ℂ × ℂ) in 𝓝 ((0, 0), (w₀, w₀)),
        q.1.2 < ‖a‖ / 2 ∧ q.1.2 * (2 * ‖a‖) < 1 := by
      refine (hκ.eventually (gt_mem_nhds (by positivity))).and ?_
      have := hκ.mul_const (2 * ‖a‖)
      rw [zero_mul] at this
      exact this.eventually (gt_mem_nhds one_pos)
    filter_upwards [hu.eventually hO₁, h1.eventually (ball_mem_nhds w₀ hρ), h2.eventually (ball_mem_nhds w₀ hρ),
      hκ'] with q q1 q2 q3 ⟨q4, q5⟩ q6
    choose! D hDd hDn using fun (w : ℂ) (hw : w ∈ ball w₀ ρ) => hO (mk_mem_prod q1 (hρO hw))
    have h5 := (convex_ball w₀ ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le' (𝕜 := ℝ)
      (f := n.fx 𝒜 L q.1.1) (φ := A) (C := ‖a‖ / 2) (fun y hy => (hDd y hy).hasFDerivWithinAt)
      (fun y hy => (hDn y hy).le) q3 q2
    rw [hA] at h5
    have h6 : ‖a * (q.2.1 - q.2.2)‖ = ‖a‖ * ‖q.2.1 - q.2.2‖ := norm_mul _ _
    have h7 := norm_nonneg (q.2.1 - q.2.2)
    have h8 := norm_sub_norm_le (a * (q.2.1 - q.2.2)) (n.fx 𝒜 L q.1.1 q.2.1 - n.fx 𝒜 L q.1.1 q.2.2)
    have h9 := norm_sub_norm_le (n.fx 𝒜 L q.1.1 q.2.1 - n.fx 𝒜 L q.1.1 q.2.2) (a * (q.2.1 - q.2.2))
    rw [norm_sub_rev (a * (q.2.1 - q.2.2)) (n.fx 𝒜 L q.1.1 q.2.1 - n.fx 𝒜 L q.1.1 q.2.2)] at h8
    constructor
    · nlinarith
    · have h10 : ‖n.fx 𝒜 L q.1.1 q.2.1 - n.fx 𝒜 L q.1.1 q.2.2‖ ≤ 2 * ‖a‖ * ‖q.2.1 - q.2.2‖ := by nlinarith
      calc _ ≤ q.1.2 * (2 * ‖a‖ * ‖q.2.1 - q.2.2‖) := mul_le_mul_of_nonneg_left h10 q6
        _ = (q.1.2 * (2 * ‖a‖)) * ‖q.2.1 - q.2.2‖ := by ring
        _ ≤ 1 * ‖q.2.1 - q.2.2‖ := mul_le_mul_of_nonneg_right q5.le h7
        _ = _ := one_mul _
  · have h3 := ((n.tendsto_fx (𝒜 := 𝒜) L hw).comp (hu.prodMk_nhds h1)).sub
      ((n.tendsto_fx (𝒜 := 𝒜) L hw').comp (hu.prodMk_nhds h2))
    have h4 := h3.norm
    have hpos : 0 < ‖n.trans w₀ - n.trans w₀'‖ :=
      norm_pos_iff.2 (sub_ne_zero.2 fun h => hne (n.injOn_trans hw hw' h))
    have hpos' : 0 < ‖w₀ - w₀'‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have h5 := (h1.sub h2).norm
    have h6 := hκ.mul h5
    have h7 := hκ.mul h4
    rw [zero_mul] at h6 h7
    filter_upwards [h6.eventually_lt h4 hpos, h7.eventually_lt h5 hpos'] with q q1 q2 _
    exact ⟨q1.le, q2.le⟩

/-- At a special point `f_u(0) = 0`. -/
lemma fx_zero (u : 𝒜.FieldSpace) (hZ : n.φ.symm 0 ∈ Z) (h0 : n.φ₁ (n.φ.symm 0) = 0) : n.fx 𝒜 L u 0 = 0 := by
  rw [fx, 𝒜.psi_eq_self u hZ, h0]

/-- `μ(ξ) = Q(0) / Q(ξ) - 1`. -/
def muX (u : 𝒜.FieldSpace) (ξ : ℂ) : ℂ :=
  circQ n.R 0 (n.outer 𝒜 L u) / circQ n.R ξ (n.outer 𝒜 L u) - 1

lemma norm_mem_of_near {Q q : ℂ} (h : ‖Q - q‖ < ‖q‖ / 2) : ‖q‖ / 2 ≤ ‖Q‖ ∧ ‖Q‖ ≤ 2 * ‖q‖ := by
  have h2 := norm_sub_norm_le q Q
  have h3 := norm_sub_norm_le Q q
  rw [norm_sub_rev] at h2
  constructor <;> linarith

lemma quot_lipschitz {Q Q' Q₀ : ℂ} {a c d : ℝ} (ha : 0 < a)
    (h1 : a / 2 ≤ ‖Q‖ ∧ ‖Q‖ ≤ 2 * a) (h2 : a / 2 ≤ ‖Q'‖ ∧ ‖Q'‖ ≤ 2 * a)
    (h3 : a / 2 ≤ ‖Q₀‖ ∧ ‖Q₀‖ ≤ 2 * a) (h : ‖Q' - Q‖ ≤ c * d) :
    ‖(Q₀ / Q - 1) - (Q₀ / Q' - 1)‖ ≤ 8 * c / a * d := by
  have hcd := (norm_nonneg _).trans h
  have e1 : Q ≠ 0 := norm_pos_iff.1 (by linarith)
  have e2 : Q' ≠ 0 := norm_pos_iff.1 (by linarith)
  have h4 : (Q₀ / Q - 1) - (Q₀ / Q' - 1) = Q₀ * (Q' - Q) / (Q * Q') := by field_simp; ring
  rw [h4, norm_div, norm_mul, norm_mul, div_le_iff₀ (by positivity)]
  have h5 : a / 2 * (a / 2) ≤ ‖Q‖ * ‖Q'‖ := mul_le_mul h1.1 h2.1 (by positivity) (norm_nonneg _)
  have h6 : 8 * c / a * d = 8 * (c * d) / a := by ring
  rw [h6]
  calc ‖Q₀‖ * ‖Q' - Q‖ ≤ (2 * a) * (c * d) := mul_le_mul h3.2 h (norm_nonneg _) (by positivity)
    _ = 8 * (c * d) / a * (a / 2 * (a / 2)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)

/-- The bounds for `ξ ↦ Q(0) / Q(ξ) - 1`, uniformly for `g` near `g₀`, where `Q(ξ)` is the Cauchy integral. -/
theorem exists_quot_bound {R : ℝ} (hR : 0 < R) {g₀ : C(Ang, ℂ)} (hq0 : circQ R 0 g₀ ≠ 0) :
    ∃ C > 0, ∃ r > 0, r ≤ R / 2 ∧ ∀ᶠ g in 𝓝 g₀,
      (∀ ξ, ‖ξ‖ ≤ r → circQ R ξ g ≠ 0 ∧ C⁻¹ ≤ ‖circQ R ξ g‖ ∧ ‖circQ R ξ g‖ ≤ C ∧
        ‖circQ R 0 g / circQ R ξ g - 1‖ ≤ C * ‖ξ‖) ∧
      ∀ ξ ξ', ‖ξ‖ ≤ r → ‖ξ'‖ ≤ r →
        ‖(circQ R 0 g / circQ R ξ g - 1) - (circQ R 0 g / circQ R ξ' g - 1)‖ ≤ C * ‖ξ - ξ'‖ := by
  set q := circQ R 0 g₀ with hq
  have hqp := norm_pos_iff.2 hq0
  have h0R : ‖(0 : ℂ)‖ < R := by rw [norm_zero]; exact hR
  obtain ⟨Λ, t, ht, hΛ⟩ := ((contDiffAt_circK h0R).of_le (m := 1) (by simp)).exists_lipschitzOnWith
  have hK := (contDiffAt_circK h0R).continuousAt
  have hQ : ∀ᶠ a in 𝓝 ((0, g₀) : ℂ × C(Ang, ℂ)), ‖circQ R a.1 a.2 - q‖ < ‖q‖ / 2 := by
    have h1 : Tendsto (fun a : ℂ × C(Ang, ℂ) => circK R a.1) (𝓝 (0, g₀)) (𝓝 (circK R 0)) :=
      hK.tendsto.comp (continuous_fst.tendsto (0, g₀))
    have h2 : Tendsto (fun a : ℂ × C(Ang, ℂ) => a.2) (𝓝 (0, g₀)) (𝓝 g₀) := continuous_snd.tendsto (0, g₀)
    have h3 : Tendsto (fun a : ℂ × C(Ang, ℂ) => circQ R a.1 a.2) (𝓝 (0, g₀)) (𝓝 q) := by
      have h4 : Continuous fun p : C(Ang, ℂ) × C(Ang, ℂ) => circInt p.1 p.2 := by fun_prop
      have h5 := Tendsto.comp (h4.tendsto (circK R 0, g₀)) (h1.prodMk_nhds h2)
      exact h5
    exact (tendsto_iff_norm_sub_tendsto_zero.1 h3).eventually (gt_mem_nhds (half_pos hqp))
  obtain ⟨O₁, hO₁, O₂, hO₂, hO⟩ := mem_nhds_prod_iff.1 hQ
  obtain ⟨r', hr', hrO⟩ := Metric.mem_nhds_iff.1 (inter_mem hO₁ ht)
  obtain ⟨r, hr0, hrr, hrR⟩ : ∃ r > 0, r ≤ r' / 2 ∧ r ≤ R / 2 :=
    ⟨min (r' / 2) (R / 2), lt_min (by positivity) (by positivity), min_le_left _ _, min_le_right _ _⟩
  have hmem : ∀ ξ : ℂ, ‖ξ‖ ≤ r → ξ ∈ O₁ ∧ ξ ∈ t := fun ξ hξ => hrO (mem_ball_zero_iff.2
    (hξ.trans_lt (hrr.trans_lt (by linarith))))
  obtain ⟨c₁, hc₁0, hc₁⟩ : ∃ c₁ : ℝ, 0 ≤ c₁ ∧ c₁ = ‖circInt‖ * (Λ : ℝ) * (‖g₀‖ + 1) :=
    ⟨_, by positivity, rfl⟩
  have t1 : 0 < 2 / ‖q‖ := by positivity
  have t2 : 0 ≤ 8 * c₁ / ‖q‖ := by positivity
  obtain ⟨C, hC⟩ : ∃ C, C = 2 / ‖q‖ + 2 * ‖q‖ + 8 * c₁ / ‖q‖ + 1 := ⟨_, rfl⟩
  have hCp : 0 < C := by rw [hC]; positivity
  refine ⟨C, hCp, r, hr0, hrR, ?_⟩
  have hgn : ∀ᶠ g in 𝓝 g₀, ‖g‖ < ‖g₀‖ + 1 := by
    have h1 : Tendsto (fun g : C(Ang, ℂ) => ‖g‖) (𝓝 g₀) (𝓝 ‖g₀‖) := continuous_norm.tendsto _
    exact h1.eventually (gt_mem_nhds (lt_add_one _))
  have h0r : ‖(0 : ℂ)‖ ≤ r := by rw [norm_zero]; exact hr0.le
  filter_upwards [hO₂, hgn] with g hu hun
  have hlow : ∀ ξ : ℂ, ‖ξ‖ ≤ r → ‖q‖ / 2 ≤ ‖circQ R ξ g‖ ∧ ‖circQ R ξ g‖ ≤ 2 * ‖q‖ := by
    intro ξ hξ
    have h1 : (ξ, g) ∈ {a : ℂ × C(Ang, ℂ) | ‖circQ R a.1 a.2 - q‖ < ‖q‖ / 2} := hO (mk_mem_prod (hmem ξ hξ).1 hu)
    have h2 : ‖circQ R ξ g - q‖ < ‖q‖ / 2 := h1
    exact norm_mem_of_near h2
  have hlip : ∀ ξ ξ' : ℂ, ‖ξ‖ ≤ r → ‖ξ'‖ ≤ r →
      ‖(circQ R 0 g / circQ R ξ g - 1) - (circQ R 0 g / circQ R ξ' g - 1)‖ ≤ 8 * c₁ / ‖q‖ * ‖ξ - ξ'‖ := by
    intro ξ ξ' hξ hξ'
    refine quot_lipschitz hqp (hlow ξ hξ) (hlow ξ' hξ') (hlow 0 h0r) ?_
    have h2 : circQ R ξ' g - circQ R ξ g = circInt (circK R ξ' - circK R ξ) g := by
      rw [map_sub, sub_apply]; rfl
    rw [h2, hc₁]
    have h3 := hΛ.dist_le_mul ξ' (hmem ξ' hξ').2 ξ (hmem ξ hξ).2
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev ξ' ξ] at h3
    calc _ ≤ ‖circInt‖ * ‖circK R ξ' - circK R ξ‖ * ‖g‖ := circInt.le_opNorm₂ _ _
      _ ≤ ‖circInt‖ * (Λ * ‖ξ - ξ'‖) * (‖g₀‖ + 1) := by gcongr
      _ = _ := by ring
  have hCge : 8 * c₁ / ‖q‖ ≤ C := by rw [hC]; linarith
  refine ⟨fun ξ hξ => ?_, fun ξ ξ' hξ hξ' => (hlip ξ ξ' hξ hξ').trans
    (mul_le_mul_of_nonneg_right hCge (norm_nonneg _))⟩
  obtain ⟨a1, a2⟩ := hlow ξ hξ
  refine ⟨norm_pos_iff.1 (by linarith), ?_, a2.trans (by rw [hC]; linarith), ?_⟩
  · refine le_trans ?_ a1
    rw [inv_le_comm₀ hCp (by positivity), inv_div]; rw [hC]; linarith
  · have h1 := hlip ξ 0 hξ h0r
    have h2 : circQ R 0 g / circQ R 0 g - 1 = 0 := by
      obtain ⟨d1, -⟩ := hlow 0 h0r
      rw [div_self (norm_pos_iff.1 (by linarith)), sub_self]
    rw [h2, sub_zero, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hCge (norm_nonneg _))

/-- **Bounds for `μ`** near `ξ = 0`, uniformly for small `u`. -/
theorem exists_mu_bound : ∃ C > 0, ∃ r > 0, r ≤ n.R / 2 ∧ ∀ᶠ u : 𝒜.FieldSpace in 𝓝 0,
    (∀ ξ, ‖ξ‖ ≤ r → circQ n.R ξ (n.outer 𝒜 L u) ≠ 0 ∧ C⁻¹ ≤ ‖circQ n.R ξ (n.outer 𝒜 L u)‖ ∧
      ‖circQ n.R ξ (n.outer 𝒜 L u)‖ ≤ C ∧ ‖n.muX 𝒜 L u ξ‖ ≤ C * ‖ξ‖) ∧
    ∀ ξ ξ', ‖ξ‖ ≤ r → ‖ξ'‖ ≤ r → ‖n.muX 𝒜 L u ξ - n.muX 𝒜 L u ξ'‖ ≤ C * ‖ξ - ξ'‖ := by
  have hou : Tendsto (n.outer 𝒜 L) (𝓝 0) (𝓝 (n.outer 𝒜 L 0)) :=
    (n.contDiffAt_outer 𝒜 L (n.eventually_outer 𝒜 L).eventually_nhds.self_of_nhds).continuousAt.tendsto
  obtain ⟨C, hC, r, hr, hrR, h⟩ := exists_quot_bound n.pos (n.q0_zero_ne 𝒜 L)
  exact ⟨C, hC, r, hr, hrR, hou.eventually h⟩

end Neck

end GWMemoir.General
