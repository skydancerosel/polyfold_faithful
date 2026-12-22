import GWMemoir.P1NN111

/-!
# The moved stabilization point: existence at every position

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.15 (p. 73).

* **`p1ng1_moved`**: let `M_{c'}(exp(η_{x₀'})(y)) = M_c(exp(η_{x₀})(μ_Q y))` on the main sphere,
  `Q ≠ e₀, ±e₂`, and let `M_{c'} ∘ exp(η_{x₀'})` have an injective derivative at `e₁`.  Then
  `P1ng1Moved` holds at `Q`: the point `Q(x)` with `M_c(exp(η_x)(Q(x))) = c'₁` is sc-smooth in `x`
  near `x₀`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold
open GWMemoir.Neck (famDom)

noncomputable section

namespace GWMemoir

section Moved

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

include hG h1 in
/-- **The moved point near `x₀`.** -/
theorem p1ng1_moved {c c' : p1Conf3} {t : S2} {x₀ x₀' : EU 0} {Q : S2} (hQ0 : Q ≠ pt 0)
    (hQ2 : Q ≠ pt 2) (hQn : Q ≠ -pt 2)
    (hrel : ∀ y, p1nnU0 c' x₀' (Sum.inl y) = p1nnU0 c x₀ (Sum.inl (p1nnMu Q hQ0 hQ2 y)))
    (ht : p1nnU0 c x₀ (Sum.inl Q) = t) {z' : S2} {κ' : E2}
    (hκ' : (extChartAt 𝓘(ℝ, E2) z').symm κ' = pt 1)
    (hinj : Injective (fderiv ℝ (p1nnF z' c' t x₀') κ')) :
    P1ng1Moved hA δ h0 hmono hD c t x₀ Q := by
  obtain ⟨H, z, B, X₀, hH1, hBo, hX₀B, hX₀Q, hBH, hRd, hRr⟩ :=
    p1ng1_exists_reading hA δ h0 hmono hD hG h1 hQ2
  set R := p1ng1RAZ hA δ h0 hmono hD H z with hR
  set Φ : E2 × E3 × E2 → E2 := fun w => extChartAt 𝓘(ℝ, E2) t (p1ng1Pz c z w) with hΦ
  have hWo := isOpen_p1ng1Wz c z t
  have hval : ∀ x, ∀ X ∈ B, p1ng1Pz c z (X, R x X) =
      p1nnU0 c x (Sum.inl ((extChartAt 𝓘(ℝ, E2) z).symm X)) := fun x X hX =>
    (p1ng1_retr_RAZ hA δ h0 hmono hD hH1 c z x (hBH X hX)).2
  have hW₀ : (X₀, R x₀ X₀) ∈ p1ng1Wz c z t := by
    refine ⟨(p1ng1_retr_RAZ hA δ h0 hmono hD hH1 c z x₀ (hBH X₀ hX₀B)).1, ?_⟩
    rw [hval x₀ X₀ hX₀B, hX₀Q, ht]
    exact mem_extChartAt_source t
  -- the derivative
  have hev : (fun X => Φ (X, R x₀ X)) =ᶠ[𝓝 X₀] p1nnF z c t x₀ := by
    filter_upwards [hBo.mem_nhds hX₀B] with X hX
    change extChartAt 𝓘(ℝ, E2) t _ = extChartAt 𝓘(ℝ, E2) t _
    rw [hval x₀ X hX]
  have hd : DifferentiableAt ℝ (p1nnF z c t x₀) X₀ := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev.symm
    have h2 := ((contDiffOn_p1ng1Wz c z t).contDiffAt (hWo.mem_nhds hW₀)).differentiableAt
      (by simp)
    exact DifferentiableAt.comp (g := Φ) (f := fun X => (X, R x₀ X)) X₀ h2
      (differentiableAt_id.prodMk (hRr x₀ X₀ hX₀B).1)
  have hinj₀ := p1ng1_nondeg hA δ h0 hmono hD hd hQ0 hQ2 hX₀Q hrel hκ' hinj
  rw [← hev.fderiv_eq] at hinj₀
  -- the chart `χ` at the moved point
  have hcs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) z).symm := fun X =>
    (contMDiffOn_extChartAt_symm (n := ∞) z).contMDiffAt
      ((isOpen_extChartAt_target z).mem_nhds (s2_mem_target z X))
  have hop : IsOpen {X : E2 | (extChartAt 𝓘(ℝ, E2) z).symm X ≠ -pt 2} :=
    isOpen_compl_singleton.preimage hcs.continuous
  obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 hop X₀ (by rw [mem_setOf_eq, hX₀Q]; exact hQn)
  have hZ : ∀ X, ‖X - X₀‖ < r →
      ContDiffAt ℝ ∞ (fun X => nodeU_chart ((extChartAt 𝓘(ℝ, E2) z).symm X)) X := fun X hX => by
    have h1 : (extChartAt 𝓘(ℝ, E2) z).symm X ≠ -pt 2 := hrb (by rwa [mem_ball, dist_eq_norm])
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := nodeU_chart) X
      (contMDiffAt_holChart (s := -1) (hs := by norm_num)
        ((nodeSa_mem_chi_source_iff _).2 h1)) hcs.contMDiffAt)
  obtain ⟨O, e, v, hO, hx₀O, he, her, hv₀, hvs, -, hvc, hvsc⟩ :=
    p1ng1_sharp hBo hRd (fun x X hX => (hRr x X hX).1) (fun x X hX => (hRr x X hX).2.1)
      (fun x X hX => (hRr x X hX).2.2) hWo (contDiffOn_p1ng1Wz c z t) hX₀B hW₀ hinj₀
      (r := r / 2) (by positivity)
  have hsol : ∀ x ∈ O, p1nnU0 c x (Sum.inl ((extChartAt 𝓘(ℝ, E2) z).symm (v x))) = t := by
    intro x hx
    obtain ⟨-, k1, k2, k3⟩ := hvs x hx
    have k4 := k2.2
    rw [hval x _ k1] at k4
    refine (extChartAt 𝓘(ℝ, E2) t).injOn k4 (mem_extChartAt_source t) ?_
    change extChartAt 𝓘(ℝ, E2) t (p1ng1Pz c z (v x, R x (v x))) =
      extChartAt 𝓘(ℝ, E2) t (p1ng1Pz c z (X₀, R x₀ X₀)) at k3
    rwa [hval x _ k1, hval x₀ _ hX₀B, hX₀Q, ht] at k3
  have hZe : ∀ x ∈ O, nodeU_chart.symm (p1nexZe X₀ r
      (fun X => nodeU_chart ((extChartAt 𝓘(ℝ, E2) z).symm X)) (v x)) =
        (extChartAt 𝓘(ℝ, E2) z).symm (v x) := fun x hx => by
    have k1 : ‖v x - X₀‖ ≤ r / 2 := by
      have := mem_closedBall.1 (hvs x hx).1
      rw [dist_eq_norm] at this
      exact this.trans her.le
    rw [p1nexZe_eq hr _ k1]
    exact nodeSa_chi_symm_chi (hrb (by rw [mem_ball, dist_eq_norm]; linarith))
  exact ⟨O, v, _, hO, hx₀O, hvc, hvsc, p1nex_contDiff_Ze hr hZ, by rw [hZe x₀ hx₀O, hv₀, hX₀Q],
    fun x hx => by rw [hZe x hx]; exact hsol x hx⟩

end Moved

end GWMemoir
