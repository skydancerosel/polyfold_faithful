import GWMemoir.P1GlGl25

/-!
# The one-node chart into the model at a smooth centre: the base point of `y♯`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17,
Proposition 3.12 and Theorem 3.13 (pp. 69–75: transitions between gluing charts at glued
points), for genus `0`, three marked points and `Q = S²`; continued from `GWMemoir.P1GlGl25`.

At a point `x = (a, η)` of the ghost-bubble chart `N_s` with `a ≠ 0`, the glued point
`T_x(y) = u_x(M_{W(a)} y)` (`p1g14_Tx_eq`) takes the value `M_c(e₁)` at `y*(a) = Θ_a⁻¹(e₁)`
(`p1nsiYs`).  At a smooth centre `C` at which the object of `x` is represented by `v`, i.e.
`ex(u(y), ξ_v(y)) = T_x(y)`, the point `y*(a)` is therefore a solution of the equation
`W_v(λ) = τ` of `GWMemoir.P1GlGl25`, read in the chart at the centre `z` of a disc.

* **`p1g26_Tx_local`**: away from the neck, `T_x(y) = M_c(P_x(Θ_a y))` with the pre-glued map
  `P_x` of the main sphere (`p1g18P`); `p1g26_Tx_Ys`: `T_x(y*(a)) = M_c(e₁)`;
* **`p1g26_Tx_mfderiv_inj`**: under the radius condition `P1g18Rad`, `T_x` is differentiable
  at `y*(a)` with an injective derivative (`M_c`, `Θ_a` are diffeomorphisms);
* `p1g26_W_eq`: `W_v(ψ_z y) = ψ_{u z}(T_x y)` where `v` represents `ex_u⁻¹ ∘ T_x`;
* **`p1g26_base`**: if `y*(a)` lies in the open core of the disc and `u(y*(a))` is not
  opposite to `u(z)`, then `λ₀ = ψ_z(y*(a))` is a base point (`p1g24Ok`) with `W_v(λ₀) = τ`,
  `τ = ψ_{u z}(M_c(e₁))`, and `DW_v(λ₀)` is injective: the hypotheses of `p1g25_exists_sharp`.

## The atlas of the centre

**`p1g26_exists_atlas`**: for continuous `u` there is an atlas of `sphere3` at `u = id` with the
discs in the charts for `id` and for `u`, whose open cores `ball(ψ_z(z), ε/4)` cover `S²`, and
with `⟪u(y), u(z)⟫ > 0` on every disc.  At a glued point the centre of
`p1g14_exists_centre` can be taken with such an atlas (`p1g27_exists_centre`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. Charts of the sphere -/

lemma p1g26_mem_source_iff (w y : S2) : y ∈ (extChartAt 𝓘(ℝ, E2) w).source ↔ y ≠ -w := by
  rw [extChartAt_source]
  simp [chartAt, ChartedSpace.chartAt]

/-- A point of the open hemisphere of `q` is not opposite to a point `w` with `⟪q, w⟫ ≥ 0`. -/
lemma p1g26_ne_neg_of_hemi {q w t : S2} (ht : t ∈ ncM_hemi q)
    (hqw : 0 ≤ inner ℝ (q : E3) (w : E3)) : t ≠ -w := by
  rintro rfl
  change 0 < inner ℝ (q : E3) ((-w : S2) : E3) at ht
  rw [show ((-w : S2) : E3) = -(w : E3) from rfl, inner_neg_right] at ht
  linarith

/-! ## 2. The atlas -/

/-- The open cores of the discs of `A` cover `S²`, and `u` maps each disc into the open
hemisphere of the image of its centre. -/
def P1g26Atlas (u : sphere3.S → S2) (A : SectionAtlas (E := E2) sphere3 ncMU) : Prop :=
  (∀ y : S2, ∃ i, y ∈ (extChartAt 𝓘(ℝ, E2) (A.center i)).source ∧
    extChartAt 𝓘(ℝ, E2) (A.center i) y ∈
      ball (extChartAt 𝓘(ℝ, E2) (A.center i) (A.center i)) (A.ε i / 4)) ∧
  ∀ i, ∀ w ∈ ball (extChartAt 𝓘(ℝ, E2) (A.center i) (A.center i)) (A.ε i),
    0 < inner ℝ ((u ((extChartAt 𝓘(ℝ, E2) (A.center i)).symm w) : S2) : E3)
      ((u (A.center i) : S2) : E3)

/-- **An atlas of `sphere3` at `u = id` with the discs in the charts for `id` and for `u`, open
cores covering `S²`, and `u` of each disc in the hemisphere of `u` of its centre.** -/
theorem p1g26_exists_atlas {u : sphere3.S → S2} (hu : Continuous u) :
    ∃ A : SectionAtlas (E := E2) sphere3 ncMU, DiscsInCharts A ∧ DiscsInChartsAt u A ∧
      P1g26Atlas u A := by
  have hu₀ : Continuous ncMU := contMDiff_ncMU.continuous
  have hW : ∀ z : sphere3.S, ∃ ε > 0, ∀ w ∈ Metric.ball (extChartAt 𝓘(ℝ, E2) z z) ε,
      w ∈ (extChartAt 𝓘(ℝ, E2) z).target ∧
        ncMU ((extChartAt 𝓘(ℝ, E2) z).symm w) ∈ (extChartAt 𝓘(ℝ, E2) (ncMU z)).source ∧
        u ((extChartAt 𝓘(ℝ, E2) z).symm w) ∈ (extChartAt 𝓘(ℝ, E2) (u z)).source ∧
        0 < inner ℝ ((u ((extChartAt 𝓘(ℝ, E2) z).symm w) : S2) : E3) ((u z : S2) : E3) := by
    intro z
    have h1 : (extChartAt 𝓘(ℝ, E2) z).target ∈ 𝓝 (extChartAt 𝓘(ℝ, E2) z z) :=
      extChartAt_target_mem_nhds z
    have h2 : ∀ v : sphere3.S → S2, Continuous v →
        (fun w => v ((extChartAt 𝓘(ℝ, E2) z).symm w)) ⁻¹' (extChartAt 𝓘(ℝ, E2) (v z)).source
          ∈ 𝓝 (extChartAt 𝓘(ℝ, E2) z z) := fun v hv => by
      have hc : ContinuousAt (fun w => v ((extChartAt 𝓘(ℝ, E2) z).symm w))
          (extChartAt 𝓘(ℝ, E2) z z) :=
        hv.continuousAt.comp (continuousAt_extChartAt_symm z)
      refine hc.preimage_mem_nhds ?_
      rw [extChartAt_to_inv]
      exact extChartAt_source_mem_nhds (v z)
    have h3 : (fun w => inner ℝ ((u ((extChartAt 𝓘(ℝ, E2) z).symm w) : S2) : E3)
        ((u z : S2) : E3)) ⁻¹' Ioi 0 ∈ 𝓝 (extChartAt 𝓘(ℝ, E2) z z) := by
      have hc : ContinuousAt (fun w => inner ℝ ((u ((extChartAt 𝓘(ℝ, E2) z).symm w) : S2) : E3)
          ((u z : S2) : E3)) (extChartAt 𝓘(ℝ, E2) z z) :=
        ((continuous_subtype_val.comp hu).continuousAt.comp
          (continuousAt_extChartAt_symm z)).inner continuousAt_const
      refine hc.preimage_mem_nhds (Ioi_mem_nhds ?_)
      simp only [Function.comp_apply, extChartAt_to_inv]
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (u z)]
      norm_num
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      (Filter.inter_mem h1 (Filter.inter_mem (h2 ncMU hu₀) (Filter.inter_mem (h2 u hu) h3)))
    exact ⟨ε, hε, fun w hw => hball hw⟩
  choose ε hε hball using hW
  set U : sphere3.S → Set sphere3.S := fun z => (extChartAt 𝓘(ℝ, E2) z).source ∩
    (extChartAt 𝓘(ℝ, E2) z) ⁻¹' Metric.ball (extChartAt 𝓘(ℝ, E2) z z) (ε z / 4) with hU
  have hUo : ∀ z, IsOpen (U z) := fun z =>
    (continuousOn_extChartAt z).isOpen_inter_preimage (isOpen_extChartAt_source z)
      Metric.isOpen_ball
  have hUz : ∀ z, z ∈ U z := fun z =>
    ⟨mem_extChartAt_source z, Metric.mem_ball_self (by linarith [hε z])⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo
    (fun y _ => mem_iUnion.2 ⟨y, hUz y⟩)
  have hplace : ∀ z (p : ℝ × ℝ), p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 →
      sphere3.place z (ε z) p ∈ Metric.ball (extChartAt 𝓘(ℝ, E2) z z) (ε z) := by
    intro z p hp
    rw [Metric.mem_ball, NodalSurface.place, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (hε z).le]
    have hn :
        ‖EuclideanSpace.single (0 : Fin 2) p.1 + EuclideanSpace.single 1 (p.2 - 1 / 2)‖ < 1 := by
      have := norm_sq_single_add_single p.1 (p.2 - 1 / 2)
      nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin 2) p.1 +
        EuclideanSpace.single 1 (p.2 - 1 / 2))]
    have := hε z
    nlinarith
  have hKP : ∀ p ∈ KP, p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 := fun p hp => by
    simp only [KP, mem_ofPred_eq] at hp; linarith
  refine ⟨{
    nd := t.card
    center := fun i => (t.equivFin.symm i).1
    ε := fun i => ε (t.equivFin.symm i).1
    ε_pos := fun i => hε _
    disc_chart := fun i p hp => ⟨(hball _ _ (hplace _ p (by linarith))).1,
      (hball _ _ (hplace _ p (by linarith))).2.1⟩
    disc_avoid := fun i p _ q hq => absurd hq (notMem_empty q)
    nn := 0
    node := Fin.elim0
    hol := Fin.elim0
    s0 := Fin.elim0
    isHol := fun j => j.elim0
    neck_chart := fun j => j.elim0
    node_nodal := fun j => j.elim0
    nodal_node := fun q hq => absurd hq (notMem_empty q)
    cover := fun y => Or.inl ?_ }, fun i p hp => (hball _ _ (hplace _ p (hKP p hp))).2.1,
      fun i p hp => (hball _ _ (hplace _ p (hKP p hp))).2.2.1, fun y => ?_,
      fun i w hw => (hball _ w hw).2.2.2⟩
  · obtain ⟨z, hzt, hyz⟩ := mem_iUnion₂.1 (ht (mem_univ y))
    obtain ⟨hys, hyb⟩ := hyz
    refine ⟨t.equivFin ⟨z, hzt⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    set w : E2 := (ε z)⁻¹ • (extChartAt 𝓘(ℝ, E2) z y - extChartAt 𝓘(ℝ, E2) z z) with hw
    have hεz := hε z
    have hwn : ‖w‖ < 1 / 4 := by
      rw [hw, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hεz.le), ← dist_eq_norm]
      rw [mem_preimage, Metric.mem_ball] at hyb
      rw [inv_mul_lt_iff₀ hεz]; linarith
    refine ⟨(w 0, w 1 + 1 / 2), ?_, ?_⟩
    · have h := norm_sq_single_add_single (w 0) (w 1)
      rw [single_add_single_eq] at h
      simp only [add_sub_cancel_right]
      nlinarith [norm_nonneg w]
    · have hpl : sphere3.place z (ε z) (w 0, w 1 + 1 / 2) = extChartAt 𝓘(ℝ, E2) z y := by
        rw [NodalSurface.place]
        simp only [add_sub_cancel_right]
        rw [single_add_single_eq, hw, smul_smul, mul_inv_cancel₀ hεz.ne', one_smul,
          add_sub_cancel]
      rw [NodalSurface.discPt, hpl, (extChartAt 𝓘(ℝ, E2) z).left_inv hys]
  · obtain ⟨z, hzt, hyz⟩ := mem_iUnion₂.1 (ht (mem_univ y))
    obtain ⟨hys, hyb⟩ := hyz
    refine ⟨t.equivFin ⟨z, hzt⟩, ?_, ?_⟩
    · change y ∈ (extChartAt 𝓘(ℝ, E2) (t.equivFin.symm (t.equivFin ⟨z, hzt⟩)).1).source
      rw [Equiv.symm_apply_apply]
      exact hys
    · change extChartAt 𝓘(ℝ, E2) (t.equivFin.symm (t.equivFin ⟨z, hzt⟩)).1 y ∈
        ball (extChartAt 𝓘(ℝ, E2) (t.equivFin.symm (t.equivFin ⟨z, hzt⟩)).1
          (t.equivFin.symm (t.equivFin ⟨z, hzt⟩)).1)
          (ε (t.equivFin.symm (t.equivFin ⟨z, hzt⟩)).1 / 4)
      rw [Equiv.symm_apply_apply]
      exact hyb

/-! ## 3. The glued point near `y*(a)` -/

section Loc

variable {c : p1Conf3} {r : ℝ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {hβ : IsCutoff stdCutoff}

lemma p1g26_continuous_Ht : Continuous p1nsHt :=
  (continuous_subtype_val).inner continuous_const

/-- **The glued point away from the neck**: `T_x(y) = M_c(P_x(Θ_a y))` where `Θ_a y` has height
`≤ 4/5`. -/
theorem p1g26_Tx_local (s : Fin 3) (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (ha0 : x.1.1 ≠ 0)
    {y : S2} (hy : p1nsHt (p1nsTh s x.1.1 y) ≤ 4 / 5) :
    p1g14Tx c hA δ h0 hmono hD s x.1 y =
      p1Mob c (p1g18P hA δ h0 hmono hD x.1.2 (p1nsTh s x.1.1 y)) := by
  have ha : x.1.1 ∈ t4kΛ := p1ns_mem_t4kΛ x ha0
  rw [p1g14_Tx_eq s x ha0 y]
  have hW : p1nstWx s x ha0 = p1nsW s x.1.1 := (p1nsW_eq s ha).symm
  rw [hW]
  change p1Mob c (p1NGl stdCutoff x.1.1 (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x.1.2))
    (nodeSa_mobInv (nodeSa_c x.1.1) (p1Mob (p1nsW s x.1.1) y))) = _
  have e : nodeSa_mobInv (nodeSa_c x.1.1) (p1Mob (p1nsW s x.1.1) y) = p1nsTh s x.1.1 y := by
    rw [p1nsTh_eq s ha, p1nsW_eq s ha]
  rw [e, p1ns_gl_far hβ ha _ hy]
  rfl

/-- **`T_x(y*(a)) = M_c(e₁)`.** -/
theorem p1g26_Tx_Ys (s : Fin 3) (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (ha0 : x.1.1 ≠ 0) :
    p1g14Tx c hA δ h0 hmono hD s x.1 (p1nsiYs s x.1.1) = p1Mob c (pt 1) := by
  have ha : x.1.1 ∈ t4kΛ := p1ns_mem_t4kΛ x ha0
  rw [p1g26_Tx_local s x ha0 (by rw [p1nsTh_Ys s ha, p1nsHt_pt1]; norm_num), p1nsTh_Ys s ha,
    p1g18P_pt1]

/-- The derivative of a diffeomorphism of `S²` is injective. -/
lemma p1g26_mfderiv_diffeo_inj (Φ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (y : S2) :
    Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ y) := by
  rw [← Φ.mfderivToContinuousLinearEquiv_coe (by simp)]
  exact (Φ.mfderivToContinuousLinearEquiv (by simp) y).injective

/-- **`T_x` has an injective derivative at `y*(a)`** under the radius condition at the
stabilization point. -/
theorem p1g26_Tx_mfderiv_inj (s : Fin 3) (hR : P1g18Rad hA δ h0 hmono hD r)
    (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (ha0 : x.1.1 ≠ 0) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1g14Tx c hA δ h0 hmono hD s x.1)
        (p1nsiYs s x.1.1) ∧
      Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1g14Tx c hA δ h0 hmono hD s x.1)
        (p1nsiYs s x.1.1)) := by
  have ha : x.1.1 ∈ t4kΛ := p1ns_mem_t4kΛ x ha0
  set Θ := p1nsTh s x.1.1
  set P := p1g18P hA δ h0 hmono hD x.1.2
  set M := p1MAutDiffeo (p1MobAut c)
  set y₀ := p1nsiYs s x.1.1
  have hΘ : Θ y₀ = pt 1 := p1nsTh_Ys s ha
  have hxr : ‖x.1.2‖ < r := ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 x.2).2.2
  obtain ⟨hPd, hPi⟩ := hR x.1.2 hxr
  -- `T_x = M ∘ P ∘ Θ` near `y₀`
  have hev : p1g14Tx c hA δ h0 hmono hD s x.1 =ᶠ[𝓝 y₀] (M ∘ P ∘ Θ) := by
    have hc : ContinuousAt (fun y => p1nsHt (Θ y)) y₀ :=
      p1g26_continuous_Ht.continuousAt.comp Θ.continuous.continuousAt
    have hlt : p1nsHt (Θ y₀) < 4 / 5 := by rw [hΘ, p1nsHt_pt1]; norm_num
    filter_upwards [hc.preimage_mem_nhds (Iio_mem_nhds hlt)] with y hy
    exact p1g26_Tx_local s x ha0 (le_of_lt hy)
  have hΘd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) Θ y₀ :=
    Θ.contMDiff.mdifferentiableAt (by simp)
  have hPd' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) P (Θ y₀) := by rw [hΘ]; exact hPd
  have hMd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) M (P (Θ y₀)) :=
    M.contMDiff.mdifferentiableAt (by simp)
  have hPΘ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (P ∘ Θ) y₀ := hPd'.comp y₀ hΘd
  refine ⟨(hMd.comp y₀ hPΘ).congr_of_eventuallyEq hev, ?_⟩
  rw [hev.mfderiv_eq, mfderiv_comp y₀ hMd hPΘ, mfderiv_comp y₀ hPd' hΘd]
  have hPi' : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) P (Θ y₀)) := by rw [hΘ]; exact hPi
  exact (p1g26_mfderiv_diffeo_inj M _).comp (hPi'.comp (p1g26_mfderiv_diffeo_inj Θ y₀))

end Loc

/-! ## 4. The map `W_v` of a represented map -/

section W

variable {C : P1ggCentre} (i : Fin C.A.nd) {v : C.W 0} {w : S2 → S2}
  (hh : ∀ y, w y ∈ ncM_hemi (C.u y)) (hc : IsContSection (X := sphere3) C.u (p1g6Eta C.u w))
  (hr : IsRep (p1g6Eta C.u w) v.1)

include hc hr in
lemma p1g26_sec_eq : p1g20Sec C v = p1g6Eta C.u w := p1g20Sec_eq hc hr

include hh hc hr in
/-- `ex(u(q), ξ_v(q)) = w(q)`. -/
lemma p1g26_ex_eq (q : S2) : ncM_localAddition.ex ⟨C.u q, p1g20Sec C v q⟩ = w q := by
  rw [p1g26_sec_eq hc hr]
  exact p1g6_ex_eta hh q

include hh hc hr in
/-- **`W_v(x) = ψ_{u z}(w(ψ_z⁻¹ x))`** on the domain of `U`. -/
theorem p1g26_W_eq {x : E2} (hx : x ∈ S2DegLin.s2UDom C.u (C.A.center i)) :
    p1g24W i v x = extChartAt 𝓘(ℝ, E2) (C.u (C.A.center i))
      (w ((extChartAt 𝓘(ℝ, E2) (C.A.center i)).symm x)) := by
  change extChartAt 𝓘(ℝ, E2) (C.u (C.A.center i)) (s2Ex (C.u (C.A.center i))
    (S2DegLin.s2U C.u (C.A.center i) x, S2DegLin.s2C C.u (C.A.center i) (p1g20Sec C v) x)) = _
  rw [S2DegLin.s2Ex_s2C _ hx, p1g26_ex_eq hh hc hr]
  rfl

include hh hc hr in
/-- The pair `(U x, c̃_v x)` lies in the domain of `s2E` iff `w(ψ_z⁻¹ x)` lies in the chart at
`u z`. -/
theorem p1g26_P_mem_iff {x : E2} (hx : x ∈ S2DegLin.s2UDom C.u (C.A.center i)) :
    p1g24P i v x ∈ s2Dom (C.u (C.A.center i)) ↔
      w ((extChartAt 𝓘(ℝ, E2) (C.A.center i)).symm x : S2) ∈
        (extChartAt 𝓘(ℝ, E2) (C.u (C.A.center i) : S2)).source := by
  change s2Ex (C.u (C.A.center i))
    (S2DegLin.s2U C.u (C.A.center i) x, S2DegLin.s2C C.u (C.A.center i) (p1g20Sec C v) x) ∈
      (extChartAt 𝓘(ℝ, E2) (C.u (C.A.center i))).source ↔ _
  rw [S2DegLin.s2Ex_s2C _ hx, p1g26_ex_eq hh hc hr]
  exact Iff.rfl

include hh hc hr in
/-- **An injective derivative of `w` at `ψ_z⁻¹ x` gives an injective `DW_v(x)`.** -/
theorem p1g26_D_inj {x : E2} (hok : p1g24Ok i v x)
    (hinj : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) w
      ((extChartAt 𝓘(ℝ, E2) (C.A.center i)).symm x : S2))) :
    Injective (p1g24D i v x) := by
  set z := C.A.center i
  set ψ := extChartAt 𝓘(ℝ, E2) z
  set q : S2 := ψ.symm x
  have hd := p1g24_hasFDerivAt i hok
  have hcU : ContinuousAt (S2DegLin.s2U C.u z) x := (p1g24_contDiffAt_U i hok.2.1).continuousAt
  have hcC : ContinuousAt (S2DegLin.s2C C.u z (p1g20Sec C v)) x :=
    (p1g23_differentiableAt i v hok.1).continuousAt
  have hE : ∀ᶠ x' in 𝓝 x, w (ψ.symm x') =
      (extChartAt 𝓘(ℝ, E2) (C.u z)).symm (p1g24W i v x') := by
    filter_upwards [S2DegLin.s2W_eventually C.hu.continuous (p1g20Sec C v) hok.2.1 hok.2.2 hcU hcC]
      with x' hx'
    exact (p1g26_ex_eq hh hc hr _).symm.trans hx'
  obtain ⟨-, hD⟩ := S2DegLin.s2_mfderiv_of_chart2 z (C.u z) hd.differentiableAt hE
  rw [hd.fderiv] at hD
  rw [← hD]
  have hwq : w q ∈ (extChartAt 𝓘(ℝ, E2) (C.u z)).source := (p1g26_P_mem_iff i hh hc hr hok.2.1).1 hok.2.2
  have hq : q ∈ ψ.source := s2_symm_mem_source z x
  have hA : Injective (tangentCoordChange 𝓘(ℝ, E2) (w q) (C.u z) (w q)) :=
    Function.LeftInverse.injective (g := tangentCoordChange 𝓘(ℝ, E2) (C.u z) (w q) (w q))
      fun e => s2_tcc_inv (C.u z) (w q) hwq e
  have hB : Injective (tangentCoordChange 𝓘(ℝ, E2) z q q) :=
    Function.LeftInverse.injective (g := tangentCoordChange 𝓘(ℝ, E2) q z q)
      fun e => s2_tcc_inv' z q hq e
  exact hA.comp (hinj.comp hB)

end W

/-! ## 5. The base point -/

section Base

variable {c : p1Conf3} {r : ℝ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {hβ : IsCutoff stdCutoff}

/-- **The value of `W_v` at `y*(a)`**: where the object of `x` is represented at `v`,
`W_v(ψ_z(y*(a))) = ψ_{u z}(M_c(e₁))`. -/
theorem p1g26_W_Ys (s : Fin 3) (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (ha0 : x.1.1 ≠ 0)
    {C : P1ggCentre} (i : Fin C.A.nd) {v : C.W 0}
    (hh : ∀ y, p1g14Tx c hA δ h0 hmono hD s x.1 y ∈ ncM_hemi (C.u y))
    (hc : IsContSection (X := sphere3) C.u (p1g6Eta C.u (p1g14Tx c hA δ h0 hmono hD s x.1)))
    (hr : IsRep (p1g6Eta C.u (p1g14Tx c hA δ h0 hmono hD s x.1)) v.1)
    (hys : p1nsiYs s x.1.1 ∈ (extChartAt 𝓘(ℝ, E2) (C.A.center i)).source)
    (hUd : extChartAt 𝓘(ℝ, E2) (C.A.center i) (p1nsiYs s x.1.1) ∈
      S2DegLin.s2UDom C.u (C.A.center i)) :
    p1g24W i v (extChartAt 𝓘(ℝ, E2) (C.A.center i) (p1nsiYs s x.1.1)) =
      extChartAt 𝓘(ℝ, E2) (C.u (C.A.center i)) (p1Mob c (pt 1)) := by
  rw [p1g26_W_eq i hh hc hr hUd, (extChartAt 𝓘(ℝ, E2) (C.A.center i)).left_inv hys,
    p1g26_Tx_Ys s x ha0]

/-- **The base point of `y♯` at a glued point**: if `y*(a)` lies in the open core of the disc
`i` and `⟪u(y*(a)), u(z)⟫ ≥ 0`, then `λ₀ = ψ_z(y*(a))` is a base point for `W_v` with
`W_v(λ₀) = ψ_{u z}(M_c(e₁))` and `DW_v(λ₀)` injective. -/
theorem p1g26_base (s : Fin 3) (hR : P1g18Rad hA δ h0 hmono hD r)
    (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) (ha0 : x.1.1 ≠ 0)
    {C : P1ggCentre} (i : Fin C.A.nd) {v : C.W 0}
    (hh : ∀ y, p1g14Tx c hA δ h0 hmono hD s x.1 y ∈ ncM_hemi (C.u y))
    (hc : IsContSection (X := sphere3) C.u (p1g6Eta C.u (p1g14Tx c hA δ h0 hmono hD s x.1)))
    (hr : IsRep (p1g6Eta C.u (p1g14Tx c hA δ h0 hmono hD s x.1)) v.1)
    (hys : p1nsiYs s x.1.1 ∈ (extChartAt 𝓘(ℝ, E2) (C.A.center i)).source)
    (hcore : extChartAt 𝓘(ℝ, E2) (C.A.center i) (p1nsiYs s x.1.1) ∈ p1g23O C i)
    (hUd : extChartAt 𝓘(ℝ, E2) (C.A.center i) (p1nsiYs s x.1.1) ∈
      S2DegLin.s2UDom C.u (C.A.center i))
    (hpos : 0 ≤ inner ℝ ((C.u (p1nsiYs s x.1.1) : S2) : E3) ((C.u (C.A.center i) : S2) : E3)) :
    p1g24Ok i v (extChartAt 𝓘(ℝ, E2) (C.A.center i) (p1nsiYs s x.1.1)) ∧
      Injective (p1g24D i v (extChartAt 𝓘(ℝ, E2) (C.A.center i) (p1nsiYs s x.1.1))) ∧
      p1g24W i v (extChartAt 𝓘(ℝ, E2) (C.A.center i) (p1nsiYs s x.1.1)) =
        extChartAt 𝓘(ℝ, E2) (C.u (C.A.center i)) (p1Mob c (pt 1)) := by
  set ψ := extChartAt 𝓘(ℝ, E2) (C.A.center i)
  have hq : ψ.symm (ψ (p1nsiYs s x.1.1)) = p1nsiYs s x.1.1 := ψ.left_inv hys
  have hT := p1g26_Tx_Ys (c := c) s x ha0
  have hdom : p1g24P i v (ψ (p1nsiYs s x.1.1)) ∈ s2Dom (C.u (C.A.center i)) := by
    rw [p1g26_P_mem_iff i hh hc hr hUd, hq, p1g26_mem_source_iff]
    exact p1g26_ne_neg_of_hemi (hh _) hpos
  have hok : p1g24Ok i v (ψ (p1nsiYs s x.1.1)) := ⟨hcore, hUd, hdom⟩
  refine ⟨hok, p1g26_D_inj i hh hc hr hok ?_, p1g26_W_Ys s x ha0 i hh hc hr hys hUd⟩
  rw [hq]
  exact (p1g26_Tx_mfderiv_inj s hR x ha0).2

end Base

end GWMemoir
