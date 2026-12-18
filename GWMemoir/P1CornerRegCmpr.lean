import GWMemoir.P1CornerRegGhost

/-!
# The comparison argument for the area of the main parts of the corner charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.4 (p. 4: the
condition `∫_C u*ω ≥ 0` on every domain component) and §3.1, for the corner charts of
`M̄₀,₃(ℙ¹, 1)`.  This is the argument of `p1NGlu_areaSa`, with the holomorphic diffeomorphism
`Ψ_a⁻¹` replaced by any holomorphic diffeomorphism `Φ` of `S²` fixing `e₂`, on the sphere `S_a`
and on the first sphere of `S² ⊔ S²`.

Let `W` be `C¹` off `e₂` and `ε`-close to the identity in `C¹` on `‖ψ‖ ≤ r₂` (`P1NGluFar`, `ψ` the
chart of `S²` at `-e₂`), and `ŵ = M_κ ∘ Ĝ ∘ Φ` with the comparison map `Ĝ = p1ngHat θ W`.  If
a map `w` is `M_κ ∘ W ∘ Φ` on `Φ⁻¹{‖ψ‖ < r₁}` and misses `M_κ(-e₂)` on `Φ⁻¹({e₂} ∪ {‖ψ‖ ≥ r₀})`,
then `∫ w*ω = ∫ ŵ*ω` (`p1na_area_eq_of_chart`, in the chart of `S²` at `-M_κ(-e₂)`), and
`∫ ŵ*ω > 0`: `ŵ` is `C¹` with `ω(dŵ v, dŵ (j v)) ≥ 0` (`p1ngHat_pos`), and near `e₂` it is the
holomorphic diffeomorphism `M_κ ∘ Φ`.

## Main results

* `p1crHat`, `p1crHat_contMDiff`, `p1crHat_nonneg`, `p1crHat_pos`: the comparison map;
* **`p1cr_area_sph_pos`**: `∫ w*ω > 0` on `S_a`, for `w` of class `C¹`;
* **`p1cr_area_inl_pos`**: `∫ w*ω > 0` on the first sphere of `S² ⊔ S²`, for `w` continuous,
  `C¹` off `inl e₂` and decaying at `inl e₂`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir

local notation "ψm" => extChartAt 𝓘(ℝ, E2) (-(pt 2 : S2))

/-- A point of `S²` other than `M_κ(-e₂)` lies in the chart at `-M_κ(-e₂)`. -/
lemma p1cr_mem_of_ne (κ : p1Conf3) {z : S2} (hz : z ≠ p1Mob κ (-pt 2)) :
    z ∈ (extChartAt 𝓘(ℝ, E2) (-p1Mob κ (-pt 2))).source := by
  rw [p1nza_source, neg_neg]; exact hz

/-- The differential of a diffeomorphism of `S²` is injective. -/
lemma p1cr_diffeo_mfderiv_ne (Φ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (y : S2) {v : E2}
    (hv : v ≠ 0) : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ y v ≠ 0 := fun h => hv (by
  have hi := (Φ.mfderivToContinuousLinearEquiv (by simp) y).injective
  exact hi (h.trans (map_zero (Φ.mfderivToContinuousLinearEquiv (by simp) y)).symm))

section Hat

variable {W : S2 → S2} {θ : E2 → ℝ} {r₀ r₁ r₂ Lθ ε : ℝ} (κ : p1Conf3)
  (Φ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞)

/-- **The comparison map** `ŵ = M_κ ∘ Ĝ ∘ Φ`. -/
def p1crHat (θ : E2 → ℝ) (W : S2 → S2) (y : S2) : S2 := p1Mob κ (p1ngHat θ W (Φ y))

variable {κ Φ}
  (hΦh : ∀ y v, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ y (jStdMap y v) =
    jStdMap (Φ y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ y v))
  (hC : P1NGluCut r₁ r₂ Lθ θ) (hF : P1NGluFar W r₀ r₂ ε)
  (hWc : ∀ y : S2, y ≠ pt 2 → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 W y)

include hC hF hWc in
lemma p1crHat_contMDiff : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (p1crHat κ Φ θ W) :=
  ((contMDiff_p1Mob_left κ).of_le (by simp)).comp
    ((p1ngHat_contMDiff hC hF hWc).comp (Φ.contMDiff.of_le (by simp)))

include hΦh hC hF hWc in
/-- **`ω(dŵ v, dŵ (j v)) ≥ 0`** at every point. -/
lemma p1crHat_nonneg (hε : 0 ≤ ε) (hLθ : 0 ≤ Lθ) (hth : ε * (1 + Lθ) ≤ p1ngRho r₂) (y : S2)
    (v : E2) :
    0 ≤ omS2Map (p1crHat κ Φ θ W y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1crHat κ Φ θ W) y v)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1crHat κ Φ θ W) y (jStdMap y v)) := by
  have hΦ1 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 Φ := Φ.contMDiff.of_le (by simp)
  have hH1 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (p1ngHat θ W) := p1ngHat_contMDiff hC hF hWc
  have hM1 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (p1Mob κ) := (contMDiff_p1Mob_left κ).of_le (by simp)
  have hd1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ y := (hΦ1 y).mdifferentiableAt one_ne_zero
  have hd2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1ngHat θ W) (Φ y) :=
    (hH1 _).mdifferentiableAt one_ne_zero
  have hd3 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob κ) (p1ngHat θ W (Φ y)) :=
    (hM1 _).mdifferentiableAt one_ne_zero
  have e1 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1ngHat θ W ∘ Φ) y =
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1ngHat θ W) (Φ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ y) :=
    mfderiv_comp y hd2 hd1
  have e2 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob κ ∘ (p1ngHat θ W ∘ Φ)) y =
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob κ) (p1ngHat θ W (Φ y))).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1ngHat θ W ∘ Φ) y) :=
    mfderiv_comp y hd3 (hd2.comp y hd1)
  change 0 ≤ omS2Map (p1Mob κ (p1ngHat θ W (Φ y)))
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob κ ∘ (p1ngHat θ W ∘ Φ)) y v)
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob κ ∘ (p1ngHat θ W ∘ Φ)) y (jStdMap y v))
  have hA : ∀ b : E2, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob κ ∘ (p1ngHat θ W ∘ Φ)) y b =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob κ) (p1ngHat θ W (Φ y))
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1ngHat θ W) (Φ y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ y b)) :=
    fun b => by rw [e2, e1]; rfl
  rw [hA v, hA (jStdMap y v), hΦh y v]
  exact p1sa_holo_nonneg _ (fun b => (p1Mob_holo κ _ b).symm)
    (p1ngHat_pos hC hF hWc hε hLθ hth (Φ y) _)

include hΦh hC in
/-- **`ω(dŵ v, dŵ (j v)) > 0` at `e₂` for `v ≠ 0`**: near `e₂` the comparison map is the
holomorphic diffeomorphism `M_κ ∘ Φ`. -/
lemma p1crHat_pos (hΦe : Φ (pt 2) = pt 2) {v : E2} (hv : v ≠ 0) :
    0 < omS2Map (p1crHat κ Φ θ W (pt 2))
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1crHat κ Φ θ W) (pt 2) v)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1crHat κ Φ θ W) (pt 2) (jStdMap (pt 2) v)) := by
  have hev : p1crHat κ Φ θ W =ᶠ[𝓝 (pt 2)] fun y => p1Mob κ (Φ y) := by
    have hO : {z : S2 | z = pt 2 ∨ r₂ < ‖ψm z‖} ∈ 𝓝 (Φ (pt 2)) :=
      (p1ngA_isOpen_far r₂).mem_nhds (Or.inl hΦe)
    filter_upwards [Φ.continuous.continuousAt.preimage_mem_nhds hO] with y hy
    change p1Mob κ (p1ngHat θ W (Φ y)) = _
    rw [p1ngHat_of_far hC W (hy.imp id le_of_lt)]
  have hval : p1crHat κ Φ θ W (pt 2) = p1Mob κ (Φ (pt 2)) := hev.self_of_nhds
  have hd1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ (pt 2) :=
    (Φ.contMDiff (pt 2)).mdifferentiableAt (by simp)
  have hd3 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob κ) (Φ (pt 2)) :=
    ((contMDiff_p1Mob_left κ) _).mdifferentiableAt (by simp)
  have hA : ∀ b : E2, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1crHat κ Φ θ W) (pt 2) b =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob κ) (Φ (pt 2))
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ (pt 2) b) := fun b => by
    rw [hev.mfderiv_eq]
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob κ ∘ Φ) (pt 2) b = _
    rw [mfderiv_comp (pt 2) hd3 hd1]
    rfl
  have key : 0 < omS2Map (p1Mob κ (Φ (pt 2)))
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob κ) (Φ (pt 2)) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ (pt 2) v))
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob κ) (Φ (pt 2))
        (jStdMap (Φ (pt 2)) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ (pt 2) v))) :=
    (p1sa_omS2_pos _ (p1Mob_mfderiv_ne κ _ (p1cr_diffeo_mfderiv_ne Φ _ hv))).trans_eq
      (congrArg _ (p1Mob_holo κ _ _))
  change 0 < omS2Map (p1crHat κ Φ θ W (pt 2))
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1crHat κ Φ θ W) (pt 2) v)
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1crHat κ Φ θ W) (pt 2) (jStdMap (pt 2) v))
  rw [hA v, hA (jStdMap (pt 2) v), hΦh, hval]
  exact key

end Hat

/-! ## 2. The area on `S_a` -/

section Sph

variable {W : S2 → S2} {θ : E2 → ℝ} {r₀ r₁ r₂ Lθ ε : ℝ} {κ : p1Conf3}
  {Φ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞}
  (hΦh : ∀ y v, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ y (jStdMap y v) =
    jStdMap (Φ y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ y v)) (hΦe : Φ (pt 2) = pt 2)
  (hC : P1NGluCut r₁ r₂ Lθ θ) (hF : P1NGluFar W r₀ r₂ ε)
  (hWc : ∀ y : S2, y ≠ pt 2 → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 W y)
  (hε : 0 ≤ ε) (hLθ : 0 ≤ Lθ) (h0 : ε < r₀) (h01 : r₀ < r₁) (h12 : r₁ ≤ r₂)
  (hth : ε * (1 + Lθ) ≤ p1ngRho r₂)

include hΦh hΦe hC hF hWc hε hLθ h0 h01 h12 hth in
/-- **The area on `S_a` by comparison is `> 0`**: for `w` of class `C¹` which is `M_κ ∘ W ∘ Φ`
on `Φ⁻¹{‖ψ‖ < r₁}` and misses `M_κ(-e₂)` on `Φ⁻¹({e₂} ∪ {‖ψ‖ ≥ r₀})`. -/
theorem p1cr_area_sph_pos {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) {w : S2 → S2}
    (hw1 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 w)
    (hnear : ∀ y : S2, Φ y ≠ pt 2 → ‖ψm (Φ y)‖ < r₁ → w y = p1Mob κ (W (Φ y)))
    (hfar : ∀ y : S2, Φ y = pt 2 ∨ r₀ ≤ ‖ψm (Φ y)‖ → w y ≠ p1Mob κ (-pt 2)) (x : S2) :
    0 < (nodeSa_surf a ha0 ha).area omS2 w x := by
  set w' : S2 → S2 := p1crHat κ Φ θ W with hw'
  have hr₀ : 0 < r₀ := lt_of_le_of_lt hε h0
  have hw'1 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 w' := p1crHat_contMDiff hC hF hWc
  set q : S2 := -(p1Mob κ (-pt 2)) with hq
  set F : Set S2 := Φ ⁻¹' {z : S2 | z = pt 2 ∨ r₀ ≤ ‖ψm z‖} with hFdef
  set U : Set S2 := Φ ⁻¹' {z : S2 | z = pt 2 ∨ r₀ < ‖ψm z‖} with hU
  set K : Set S2 := Φ ⁻¹' {z : S2 | z = pt 2 ∨ r₁ ≤ ‖ψm z‖} with hK
  have hFc : IsCompact F := ((p1ngA_isClosed_far r₀).preimage Φ.continuous).isCompact
  have hUF : U ⊆ F := fun y hy => hy.imp id le_of_lt
  have hws : ∀ y ∈ F, w y ∈ (extChartAt 𝓘(ℝ, E2) q).source := fun y hy =>
    p1cr_mem_of_ne κ (hfar y hy)
  have hw's : ∀ y ∈ F, w' y ∈ (extChartAt 𝓘(ℝ, E2) q).source := fun y hy =>
    p1cr_mob_mem κ (p1ngHat_ne hC hF hε h0 hy)
  have hc1 : ContinuousOn (fun y => extChartAt 𝓘(ℝ, E2) q (w y)) F :=
    (continuousOn_extChartAt (I := 𝓘(ℝ, E2)) q).comp hw1.continuous.continuousOn hws
  have hc2 : ContinuousOn (fun y => extChartAt 𝓘(ℝ, E2) q (w' y)) F :=
    (continuousOn_extChartAt (I := 𝓘(ℝ, E2)) q).comp hw'1.continuous.continuousOn hw's
  obtain ⟨C₁, hC₁⟩ := hFc.exists_bound_of_continuousOn hc1
  obtain ⟨C₂, hC₂⟩ := hFc.exists_bound_of_continuousOn hc2
  have hball : ball (0 : E2) (max C₁ C₂ + 1) ⊆ (extChartAt 𝓘(ℝ, E2) q).target := by
    rw [S2_target]; exact subset_univ _
  have heq : (nodeSa_surf a ha0 ha).area omS2 w x = (nodeSa_surf a ha0 ha).area omS2 w' x := by
    refine p1na_area_eq_of_chart (nodeSa_surf a ha0 ha) omS2 q hball x (K := K) (U := U) (P := ∅)
      ((p1ngA_isClosed_far r₁).preimage Φ.continuous)
      ((p1ngA_isOpen_far r₀).preimage Φ.continuous)
      (fun y hy => hy.imp id (fun h => lt_of_lt_of_le h01 h))
      (fun p hp => absurd hp (Finset.notMem_empty p)) hw1.continuous.continuousOn
      (fun y _ _ => hw1 y) (fun p hp => absurd hp (Finset.notMem_empty p))
      (fun y hy => hws y (hUF hy))
      (fun y hy => mem_ball_zero_iff.2 (lt_of_le_of_lt ((hC₁ y (hUF hy)).trans
        (le_max_left _ _)) (lt_add_one _)))
      (fun y _ => hw'1 y) (fun y hy => hw's y (hUF hy))
      (fun y hy => mem_ball_zero_iff.2 (lt_of_le_of_lt ((hC₂ y (hUF hy)).trans
        (le_max_right _ _)) (lt_add_one _)))
      (fun y _ hyK => ?_)
    have hyK' : ¬ (Φ y = pt 2 ∨ r₁ ≤ ‖ψm (Φ y)‖) := hyK
    rw [not_or, not_le] at hyK'
    obtain ⟨hy2, hyr⟩ := hyK'
    rw [hnear y hy2 hyr]
    change p1Mob κ (W (Φ y)) = p1Mob κ (p1ngHat θ W (Φ y))
    have := p1ngHat_of_near hC hF h12 (x := ψm (Φ y)) hyr.le
    rw [p1ngA_symm_psi hy2] at this
    rw [this]
  rw [heq]
  have : ConnectedSpace (nodeSa_surf a ha0 ha).S := (inferInstance : ConnectedSpace S2)
  refine p1na_area_pos (nodeSa_surf a ha0 ha) omS2 w' x (fun y _ => hw'1 y)
    (fun (y : S2) _ (v : E2) => ?_)
    ⟨pt 2, isPreconnected_univ.subset_connectedComponent (mem_univ x) (mem_univ _),
      fun v hv => ?_⟩
  · exact p1crHat_nonneg hΦh hC hF hWc hε hLθ hth y v
  · exact p1crHat_pos hΦh hC hΦe hv

end Sph

/-! ## 3. The area on the first sphere of `S² ⊔ S²` -/

/-- Power decay at `inl e₂` in the chart of `S² ⊔ S²` is that of the first sphere at `e₂`. -/
lemma p1cr_decay_inl {V : twoSpheres.S → E2} {g : S2 → E2} (h : ∀ z, V (Sum.inl z) = g z)
    (hdec : AreaPDecayAt (g ∘ (extChartAt 𝓘(ℝ, E2) (pt 2)).symm)
      (extChartAt 𝓘(ℝ, E2) (pt 2) (pt 2))) :
    AreaPDecayAt (V ∘ twoSpheres.areaPt (Sum.inl (pt 2)))
      (extChartAt 𝓘(ℝ, E2) (Sum.inl (pt 2) : twoSpheres.S) (Sum.inl (pt 2))) := by
  have e1 : V ∘ twoSpheres.areaPt (Sum.inl (pt 2)) = g ∘ (extChartAt 𝓘(ℝ, E2) (pt 2)).symm := by
    funext y
    simp only [Function.comp, NodalSurface.areaPt]
    exact (congrArg V (congrFun (extChartAt_inl_symm (I := 𝓘(ℝ, E2)) (M' := S2) (pt 2)) y)).trans
      (h _)
  have hpt : extChartAt 𝓘(ℝ, E2) (Sum.inl (pt 2) : twoSpheres.S) (Sum.inl (pt 2)) =
      extChartAt 𝓘(ℝ, E2) (pt 2) (pt 2) := extChartAt_inl_apply
  rw [e1, hpt]
  exact hdec

/-- The component of `inl x` in `S² ⊔ S²` is the first sphere. -/
lemma p1cr_cc_inl {x : S2} {y : twoSpheres.S}
    (hy : y ∈ connectedComponent (Sum.inl x : twoSpheres.S)) : ∃ z : S2, y = Sum.inl z := by
  change y ∈ connectedComponent (Sum.inl x : S22) at hy
  rw [connectedComponent_inl x] at hy
  obtain ⟨z, rfl⟩ := hy
  exact ⟨z, rfl⟩

/-- The component of `inl x` in `S² ⊔ S²` contains every `inl z`. -/
lemma p1cr_mem_cc_inl (x z : S2) :
    (Sum.inl z : twoSpheres.S) ∈ connectedComponent (Sum.inl x : twoSpheres.S) := by
  rw [connectedComponent_inl x]
  exact ⟨z, rfl⟩

section Inl

variable {W : S2 → S2} {θ : E2 → ℝ} {r₀ r₁ r₂ Lθ ε : ℝ} {κ : p1Conf3}
  {Φ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞}
  (hΦh : ∀ y v, mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ y (jStdMap y v) =
    jStdMap (Φ y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ y v)) (hΦe : Φ (pt 2) = pt 2)
  (hC : P1NGluCut r₁ r₂ Lθ θ) (hF : P1NGluFar W r₀ r₂ ε)
  (hWc : ∀ y : S2, y ≠ pt 2 → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 W y)
  (hε : 0 ≤ ε) (hLθ : 0 ≤ Lθ) (h0 : ε < r₀) (h01 : r₀ < r₁) (h12 : r₁ ≤ r₂)
  (hth : ε * (1 + Lθ) ≤ p1ngRho r₂)

include hΦh hΦe hC hF hWc hε hLθ h0 h01 h12 hth in
/-- **The area on the first sphere of `S² ⊔ S²` by comparison is `> 0`**: for `w` continuous,
`C¹` off `inl e₂` and decaying at `inl e₂`, which is `M_κ ∘ W ∘ Φ` on `Φ⁻¹{‖ψ‖ < r₁}` and misses
`M_κ(-e₂)` on `Φ⁻¹({e₂} ∪ {‖ψ‖ ≥ r₀})`. -/
theorem p1cr_area_inl_pos {w : twoSpheres.S → S2} (hwc : Continuous w)
    (hw1 : ∀ y : S2, y ≠ pt 2 →
      ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (fun y => w (Sum.inl y)) y)
    (hdec : AreaPDecayAt ((fun y => extChartAt 𝓘(ℝ, E2) (-p1Mob κ (-pt 2)) (w (Sum.inl y))) ∘
      (extChartAt 𝓘(ℝ, E2) (pt 2)).symm) (extChartAt 𝓘(ℝ, E2) (pt 2) (pt 2)))
    (hnear : ∀ y : S2, Φ y ≠ pt 2 → ‖ψm (Φ y)‖ < r₁ → w (Sum.inl y) = p1Mob κ (W (Φ y)))
    (hfar : ∀ y : S2, Φ y = pt 2 ∨ r₀ ≤ ‖ψm (Φ y)‖ → w (Sum.inl y) ≠ p1Mob κ (-pt 2))
    (x : S2) : 0 < twoSpheres.area omS2 w (Sum.inl x) := by
  classical
  set h₀ : S2 → S2 := p1crHat κ Φ θ W with hh₀
  set w' : twoSpheres.S → S2 := Sum.elim h₀ fun _ => pt 2 with hw'
  have hh1 : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 h₀ := p1crHat_contMDiff hC hF hWc
  have hw'1 : ∀ y : S2, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 w' (Sum.inl y) := fun y =>
    contMDiffAt_inl_iff.2 (hh1 y)
  have hw'c : Continuous w' := hh1.continuous.sumElim continuous_const
  have hr₀ : 0 < r₀ := lt_of_le_of_lt hε h0
  set q : S2 := -(p1Mob κ (-pt 2)) with hq
  set Fo : Set S2 := Φ ⁻¹' {z : S2 | z = pt 2 ∨ r₀ ≤ ‖ψm z‖} with hFo
  set Uo : Set S2 := Φ ⁻¹' {z : S2 | z = pt 2 ∨ r₀ < ‖ψm z‖} with hUo
  set Ko : Set S2 := Φ ⁻¹' {z : S2 | z = pt 2 ∨ r₁ ≤ ‖ψm z‖} with hKo
  set F : Set twoSpheres.S := Sum.inl '' Fo with hFdef
  set U : Set twoSpheres.S := Sum.inl '' Uo with hU
  set K : Set twoSpheres.S := Sum.inl '' Ko with hK
  have hFc : IsCompact F :=
    ((p1ngA_isClosed_far r₀).preimage Φ.continuous).isCompact.image continuous_inl
  have hUopen : IsOpen U := isOpenMap_inl _ ((p1ngA_isOpen_far r₀).preimage Φ.continuous)
  have hKc : IsClosed K := isClosedMap_inl _ ((p1ngA_isClosed_far r₁).preimage Φ.continuous)
  have hKU : K ⊆ U := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hy.imp id (fun h => lt_of_lt_of_le h01 h), rfl⟩
  have hUF : U ⊆ F := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hy.imp id le_of_lt, rfl⟩
  have hws : ∀ z ∈ F, w z ∈ (extChartAt 𝓘(ℝ, E2) q).source := by
    rintro _ ⟨y, hy, rfl⟩
    exact p1cr_mem_of_ne κ (hfar y hy)
  have hw's : ∀ z ∈ F, w' z ∈ (extChartAt 𝓘(ℝ, E2) q).source := by
    rintro _ ⟨y, hy, rfl⟩
    exact p1cr_mob_mem κ (p1ngHat_ne hC hF hε h0 hy)
  have hc1 : ContinuousOn (fun y => extChartAt 𝓘(ℝ, E2) q (w y)) F :=
    (continuousOn_extChartAt (I := 𝓘(ℝ, E2)) q).comp hwc.continuousOn hws
  have hc2 : ContinuousOn (fun y => extChartAt 𝓘(ℝ, E2) q (w' y)) F :=
    (continuousOn_extChartAt (I := 𝓘(ℝ, E2)) q).comp hw'c.continuousOn hw's
  obtain ⟨C₁, hC₁⟩ := hFc.exists_bound_of_continuousOn hc1
  obtain ⟨C₂, hC₂⟩ := hFc.exists_bound_of_continuousOn hc2
  have hball : ball (0 : E2) (max C₁ C₂ + 1) ⊆ (extChartAt 𝓘(ℝ, E2) q).target := by
    rw [S2_target]; exact subset_univ _
  have heq : twoSpheres.area omS2 w (Sum.inl x) = twoSpheres.area omS2 w' (Sum.inl x) := by
    refine p1na_area_eq_of_chart twoSpheres omS2 q hball (Sum.inl x) (K := K) (U := U)
      (P := {Sum.inl (pt 2)}) hKc hUopen hKU
      (fun p hp => by
        rw [Finset.mem_singleton.1 hp]
        exact ⟨pt 2, Or.inl hΦe, rfl⟩)
      hwc.continuousOn
      (by
        rintro _ ⟨y, -, rfl⟩ hy
        have hy2 : y ≠ pt 2 := fun h => hy (by rw [h]; exact Finset.mem_singleton_self _)
        exact contMDiffAt_inl_iff.2 (hw1 y hy2))
      (fun p hp => by
        rw [Finset.mem_singleton.1 hp]
        exact p1cr_decay_inl (fun z => rfl) hdec)
      (fun y hy => hws y (hUF hy))
      (fun y hy => mem_ball_zero_iff.2 (lt_of_le_of_lt ((hC₁ y (hUF hy)).trans
        (le_max_left _ _)) (lt_add_one _)))
      (fun y hy => by
        obtain ⟨z, rfl⟩ := p1cr_cc_inl hy
        exact hw'1 z)
      (fun y hy => hw's y (hUF hy))
      (fun y hy => mem_ball_zero_iff.2 (lt_of_le_of_lt ((hC₂ y (hUF hy)).trans
        (le_max_right _ _)) (lt_add_one _)))
      (fun y hy hyK => ?_)
    obtain ⟨z, rfl⟩ := p1cr_cc_inl hy
    have hzK : ¬ (Φ z = pt 2 ∨ r₁ ≤ ‖ψm (Φ z)‖) := fun h => hyK ⟨z, h, rfl⟩
    rw [not_or, not_le] at hzK
    obtain ⟨hz2, hzr⟩ := hzK
    rw [hnear z hz2 hzr]
    change p1Mob κ (W (Φ z)) = p1Mob κ (p1ngHat θ W (Φ z))
    have := p1ngHat_of_near hC hF h12 (x := ψm (Φ z)) hzr.le
    rw [p1ngA_symm_psi hz2] at this
    rw [this]
  rw [heq]
  refine p1na_area_pos twoSpheres omS2 w' (Sum.inl x) (fun y hy => ?_) (fun y hy v => ?_)
    ⟨Sum.inl (pt 2), p1cr_mem_cc_inl x (pt 2), fun v hv => ?_⟩
  · obtain ⟨z, rfl⟩ := p1cr_cc_inl hy
    exact hw'1 z
  · obtain ⟨z, rfl⟩ := p1cr_cc_inl hy
    have e : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w' (Sum.inl z) = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) h₀ z :=
      mfderiv_inl w' z
    change 0 ≤ omS2Map (h₀ z) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w' (Sum.inl z) v)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w' (Sum.inl z) (jStdMap z v))
    rw [e]
    exact p1crHat_nonneg hΦh hC hF hWc hε hLθ hth z v
  · have e : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w' (Sum.inl (pt 2)) =
        mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) h₀ (pt 2) := mfderiv_inl w' (pt 2)
    change 0 < omS2Map (h₀ (pt 2)) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w' (Sum.inl (pt 2)) v)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w' (Sum.inl (pt 2)) (jStdMap (pt 2) v))
    rw [e]
    exact p1crHat_pos hΦh hC hΦe hv

end Inl

end GWMemoir
