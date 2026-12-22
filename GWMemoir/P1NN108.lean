import GWMemoir.P1NN107

/-!
# The moved point for a pair of base points over `a = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.15 (p. 73).

* `P1ng1Moved`: near `x₀` the point `Q(x) = χ⁻¹(Z(v x))` with `M_c(exp(η_x)(Q(x))) = t` is given by
  an sc-smooth `v` and a `C^∞` function `Z` on `ℝ²`;
* **`p1ng1_nondeg_pt1`**: for `x'` below a radius the map `M_{c'} ∘ exp(η_{x'})` has an injective
  derivative at `e₁`;
* **`p1ng1_nondeg`**: then `M_c ∘ exp(η_x)` has an injective derivative at `Q`, when
  `M_{c'} ∘ exp(η_{x'}) = M_c ∘ exp(η_x) ∘ μ_Q`;
* **`p1ng1_moved_of_disc`**: `P1ng1Moved` when `Q ≠ −e₂` lies in the open core of a disc.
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

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD

/-- **The moved point near `x₀`**: an open `U ∋ x₀`, `v` continuous and sc-smooth on `U`, and a
`C^∞` function `Z : ℝ² → ℂ` with `χ⁻¹(Z(v x₀)) = Q` and `M_c(exp(η_x)(χ⁻¹(Z(v x)))) = t` for
`x ∈ U`. -/
def P1ng1Moved (c : p1Conf3) (t : S2) (x₀ : EU 0) (Q : S2) : Prop :=
  ∃ (U : Set (EU 0)) (v : EU 0 → E2) (Z : E2 → ℂ), IsOpen U ∧ x₀ ∈ U ∧ ContinuousOn v U ∧
    IsScSmooth (F := ScBanach.const E2) U v ∧ ContDiff ℝ ∞ Z ∧
    nodeU_chart.symm (Z (v x₀)) = Q ∧
    ∀ x ∈ U, p1nnU0 c x (Sum.inl (nodeU_chart.symm (Z (v x)))) = t

/-! ## 1. The derivative at `e₁` -/

/-- **The derivative at `e₁` is injective below a radius.** -/
theorem p1ng1_nondeg_pt1 (hN : (pt 1 : S2) ∉ p1nzpN A) (c' : p1Conf3) :
    ∃ r > 0, ∃ (z : S2) (κ : E2), (extChartAt 𝓘(ℝ, E2) z).symm κ = pt 1 ∧
      ∀ x : EU 0, ‖x‖ < r →
        Injective (fderiv ℝ (p1nnF z c' (p1Pt c' 1) x) κ) := by
  obtain ⟨i, z, κ, -, -, hy⟩ := p1nn_disc_of hA hN
  have hT : p1nnT z c' κ = p1Pt c' 1 := by rw [p1nnT, hy, p1Mob_eval]
  have hinj := p1nn_V0_inj z c' κ
  rw [hT] at hinj
  obtain ⟨L, hLc⟩ : ∃ L : E2 ≃L[ℝ] E2,
      (L : E2 →L[ℝ] E2) = fderiv ℝ (p1nnV0 z c' (p1Pt c' 1)) κ :=
    ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℝ (p1nnV0 z c' (p1Pt c' 1)) κ).toLinearMap
      hinj).toContinuousLinearEquiv, by ext y; rfl⟩
  have e0 : ∀ X, ‖X - κ‖ ≤ 0 → X = κ := fun X hX =>
    sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hX (norm_nonneg _)))
  obtain ⟨r, hr, H⟩ := p1nn_close hA δ h0 hmono hD z c' (p1Pt c' 1) κ (ρ := 0)
    (fun X hX => by rw [e0 X hX, hy]; exact hN)
    (fun X hX => by rw [e0 X hX, hy, p1Mob_eval]; exact mem_extChartAt_source _)
    (p1g22K_pos L)
  refine ⟨r, hr, z, κ, hy, fun x hx => ?_⟩
  obtain ⟨-, -, -, h4⟩ := H x hx κ (by rw [sub_self, norm_zero])
  rw [← hLc] at h4
  exact p1g25_inj_of_near h4

/-! ## 2. The derivative at the moved point -/

/-- The reading of `M_c ∘ exp(η_x)` is differentiable on the open core of a disc. -/
lemma p1ng1_F_diff {i : Fin A.nd} {z : S2} (hz : A.center i = Sum.inl z) (c : p1Conf3) {t : S2}
    {x : EU 0} {X : E2} (hX : X ∈ p1ng1Oc i)
    (hs : p1nnU0 c x (Sum.inl ((extChartAt 𝓘(ℝ, E2) z).symm X)) ∈
      (extChartAt 𝓘(ℝ, E2) t).source) : DifferentiableAt ℝ (p1nnF z c t x) X := by
  have eU : ∀ X : E2, p1Mob c (retr (mmY1 z ((0 : E2) + X, p1ng1Rdd hA δ h0 hmono hD i x X))) =
      p1nnU0 c x (Sum.inl ((extChartAt 𝓘(ℝ, E2) z).symm X)) := fun X => by
    have h := p1nn_G_eq hA δ h0 hmono hD hz c 0 x X
    rw [p1ng1Rd_eq] at h
    rw [h, zero_add]
  have eF : (fun X : E2 => p1nnPhi z c t 0 ((0 : E2), X, p1ng1Rdd hA δ h0 hmono hD i x X)) =
      p1nnF z c t x := funext fun X => by
    change extChartAt 𝓘(ℝ, E2) t
      (p1Mob c (retr (mmY1 z ((0 : E2) + X, p1ng1Rdd hA δ h0 hmono hD i x X)))) - 0 = _
    rw [eU, sub_zero]; rfl
  rw [← eF]
  have hW : ((0 : E2), X, p1ng1Rdd hA δ h0 hmono hD i x X) ∈ p1nnW z c t 0 := by
    change p1Mob c (retr (mmY1 z ((0 : E2) + X, _))) ∈ (extChartAt 𝓘(ℝ, E2) t).source
    rw [eU]; exact hs
  have h1 := ((contDiffOn_p1nnPhi z c t 0).contDiffAt
    ((isOpen_p1nnW z c t 0).mem_nhds hW)).differentiableAt (by simp)
  exact DifferentiableAt.comp (g := p1nnPhi z c t 0)
    (f := fun X : E2 => ((0 : E2), X, p1ng1Rdd hA δ h0 hmono hD i x X)) X h1
    ((differentiableAt_const _).prodMk (differentiableAt_id.prodMk
      (p1ng1Rd_differentiableAt hA δ h0 hmono hD i x hX)))

/-- **The derivative at the moved point is injective**, when it exists. -/
theorem p1ng1_nondeg {z : S2} {c c' : p1Conf3} {t : S2} {x₀ x₀' : EU 0} {X₀ : E2}
    (hd : DifferentiableAt ℝ (p1nnF z c t x₀) X₀) {Q : S2} (hQ0 : Q ≠ pt 0)
    (hQ2 : Q ≠ pt 2) (hXQ : (extChartAt 𝓘(ℝ, E2) z).symm X₀ = Q)
    (hrel : ∀ y, p1nnU0 c' x₀' (Sum.inl y) = p1nnU0 c x₀ (Sum.inl (p1nnMu Q hQ0 hQ2 y)))
    {z' : S2} {κ' : E2} (hκ' : (extChartAt 𝓘(ℝ, E2) z').symm κ' = pt 1)
    (hinj : Injective (fderiv ℝ (p1nnF z' c' t x₀') κ')) :
    Injective (fderiv ℝ (p1nnF z c t x₀) X₀) := by
  set θ : E2 → E2 := p1nnV0 z' (p1nnConf Q hQ0 hQ2) z with hθ
  have hQ' : p1Mob (p1nnConf Q hQ0 hQ2) ((extChartAt 𝓘(ℝ, E2) z').symm κ') = Q := by
    rw [hκ']; exact p1nnMu_e1
  have hQs : p1Mob (p1nnConf Q hQ0 hQ2) ((extChartAt 𝓘(ℝ, E2) z').symm κ') ∈
      (extChartAt 𝓘(ℝ, E2) z).source := by
    rw [hQ', ← hXQ]; exact s2_symm_mem_source z X₀
  have hθ0 : θ κ' = X₀ := by
    change extChartAt 𝓘(ℝ, E2) z (p1Mob _ _) = X₀
    rw [hQ', ← hXQ]
    exact (extChartAt 𝓘(ℝ, E2) z).right_inv (s2_mem_target z X₀)
  have hθd : DifferentiableAt ℝ θ κ' :=
    (p1nn_V0_contDiffAt z' (p1nnConf Q hQ0 hQ2) z hQs).differentiableAt (by simp)
  have hFd : DifferentiableAt ℝ (p1nnF z c t x₀) (θ κ') := by
    rw [hθ0]; exact hd
  have hev : p1nnF z' c' t x₀' =ᶠ[𝓝 κ'] p1nnF z c t x₀ ∘ θ := by
    filter_upwards [(p1nn_continuous_M z' (p1nnConf Q hQ0 hQ2)).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source z).mem_nhds hQs)] with X hX
    have e : (extChartAt 𝓘(ℝ, E2) z).symm (θ X) =
        p1nnMu Q hQ0 hQ2 ((extChartAt 𝓘(ℝ, E2) z').symm X) :=
      (extChartAt 𝓘(ℝ, E2) z).left_inv hX
    change extChartAt 𝓘(ℝ, E2) t (p1nnU0 c' x₀' (Sum.inl ((extChartAt 𝓘(ℝ, E2) z').symm X))) =
      extChartAt 𝓘(ℝ, E2) t (p1nnU0 c x₀ (Sum.inl ((extChartAt 𝓘(ℝ, E2) z).symm (θ X))))
    rw [e, hrel]
  rw [hev.fderiv_eq, fderiv_comp κ' hFd hθd, hθ0] at hinj
  have hsurj : Surjective ((fderiv ℝ (p1nnF z c t x₀) X₀).comp (fderiv ℝ θ κ')) :=
    LinearMap.surjective_of_injective (f := ((fderiv ℝ (p1nnF z c t x₀) X₀).comp
      (fderiv ℝ θ κ')).toLinearMap) hinj
  have h2 : Surjective (fderiv ℝ (p1nnF z c t x₀) X₀) := fun w => by
    obtain ⟨u, hu⟩ := hsurj w
    exact ⟨_, hu⟩
  exact (LinearMap.injective_iff_surjective (f := (fderiv ℝ (p1nnF z c t x₀) X₀).toLinearMap)).2 h2

/-! ## 3. The moved point in a disc -/

/-- **The moved point near `x₀`, when it lies in the open core of a disc.** -/
theorem p1ng1_moved_of_disc {i : Fin A.nd} {z : S2} (hz : A.center i = Sum.inl z) (c : p1Conf3)
    {t : S2} {x₀ : EU 0} {X₀ : E2} (hX₀ : X₀ ∈ p1ng1Oc i) {Q : S2} (hQn : Q ≠ -pt 2)
    (hXQ : (extChartAt 𝓘(ℝ, E2) z).symm X₀ = Q) (ht : p1nnU0 c x₀ (Sum.inl Q) = t)
    (hinj : Injective (fderiv ℝ (p1nnF z c t x₀) X₀)) :
    P1ng1Moved hA δ h0 hmono hD c t x₀ Q := by
  have hcs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) z).symm := fun X =>
    (contMDiffOn_extChartAt_symm (n := ∞) z).contMDiffAt
      ((isOpen_extChartAt_target z).mem_nhds (s2_mem_target z X))
  have hop : IsOpen {X : E2 | (extChartAt 𝓘(ℝ, E2) z).symm X ≠ -pt 2} :=
    isOpen_compl_singleton.preimage hcs.continuous
  obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 hop X₀ (by rw [mem_setOf_eq, hXQ]; exact hQn)
  have hZ : ∀ X, ‖X - X₀‖ < r →
      ContDiffAt ℝ ∞ (fun X => nodeU_chart ((extChartAt 𝓘(ℝ, E2) z).symm X)) X := fun X hX => by
    have h1 : (extChartAt 𝓘(ℝ, E2) z).symm X ≠ -pt 2 := hrb (by rwa [mem_ball, dist_eq_norm])
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := nodeU_chart) X
      (contMDiffAt_holChart (s := -1) (hs := by norm_num)
        ((nodeSa_mem_chi_source_iff _).2 h1)) hcs.contMDiffAt)
  obtain ⟨O, e, v, h1, h2, h3, h4, h5, h6, -, h8, h9⟩ :=
    p1ng1_moved_disc hA δ h0 hmono hD hz c hX₀ (by rw [hXQ]; exact ht) hinj
      (r := r / 2) (by positivity)
  have hZe : ∀ x ∈ O, nodeU_chart.symm (p1nexZe X₀ r
      (fun X => nodeU_chart ((extChartAt 𝓘(ℝ, E2) z).symm X)) (v x)) =
        (extChartAt 𝓘(ℝ, E2) z).symm (v x) := fun x hx => by
    have k1 : ‖v x - X₀‖ ≤ r / 2 := by
      have := mem_closedBall.1 (h6 x hx).1
      rw [dist_eq_norm] at this
      exact this.trans h4.le
    rw [p1nexZe_eq hr _ k1]
    exact nodeSa_chi_symm_chi (hrb (by rw [mem_ball, dist_eq_norm]; linarith))
  exact ⟨O, v, _, h1, h2, h8, h9, p1nex_contDiff_Ze hr hZ, by rw [hZe x₀ h2, h5, hXQ],
    fun x hx => by rw [hZe x hx]; exact (h6 x hx).2⟩

end Moved

end GWMemoir
