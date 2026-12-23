import GWMemoir.P1Hk6

/-!
# The twist on the glued spheres as a smooth family in the gluing parameter

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17
(pp. 69–75), for genus `0`, three marked points and `Q = S²`; continued from `GWMemoir.P1Hk6`.

At `a ≠ 0` a twisted one-node chart has the maps `y ↦ M_{C_a(Θ_a y)}(T_x(y))`, read on the sphere
with the marked points `e₀, e₁, e₂`; here `T_x` is the glued map of the untwisted chart, `Θ_a` the
Möbius map from this sphere to the glued sphere and `C_a` the glued twist (`p1hfC`).

* `p1hk7K`: the triple of the partner map `p1cgTheta a`, smooth in `a ≠ 0`;
* `p1hk7B T s a y = C_a(Θ_a y)`, `p1hk7Bi` its inverse; **`p1hk7_tw`**, **`p1hk7_twInv`**: they are
  smooth families in `(a, y)` for `0 < |a| < s`, in the sense of `P1hkTw`;
* `p1hk7_exists_atlas`: an atlas of the sphere with the discs in the charts for `id`, `u` and `u'`,
  and `P1g26Atlas` for `u` and `u'`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The partner map as a family of Möbius maps -/

section K

lemma p1hk7_theta_injective (a : ℂ) : Injective (p1cgTheta a) := by
  have h : (p1cgTheta a) = (p1pqThAut a).φ := funext fun y => (p1pqThAut_φ a y).symm
  rw [h]
  exact fun x y e => by rw [← (p1pqThAut a).left x, e, (p1pqThAut a).left]

/-- The triple of the partner map. -/
def p1hk7K (a : ℂ) : p1Conf3 :=
  ⟨(p1cgTheta a (pt 0), p1cgTheta a (pt 1), p1cgTheta a (pt 2)),
    fun h => p1hd_pt_ne (by decide) (p1hk7_theta_injective a h),
    fun h => p1hd_pt_ne (by decide) (p1hk7_theta_injective a h),
    fun h => p1hd_pt_ne (by decide) (p1hk7_theta_injective a h)⟩

lemma p1hk7_mobK (a : ℂ) (y : S2) : p1Mob (p1hk7K a) y = p1cgTheta a y := by
  have h := p1Mob_unique (p1hk7K a) (p1pqThAut a) fun i => by fin_cases i <;> rfl
  exact (congrFun h y).symm

lemma p1hk7_chi_smooth {g : ℂ → ℂ} {a : ℂ} (hg : ContDiffAt ℝ ∞ g a) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (fun b => nodeU_chart.symm (g b)) a := by
  have hτ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (nodeU_chart.symm : ℂ → S2) :=
    contMDiff_holChart_symm (-1) (by norm_num)
  exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (g := (nodeU_chart.symm : ℂ → S2)) a (hτ _)
    (contMDiffAt_iff_contDiffAt.2 hg)

theorem p1hk7K_smooth {a : ℂ} (ha : a ≠ 0) : ContMDiffAt 𝓘(ℝ, ℂ) p1I3 ∞ p1hk7K a := by
  have hc := p1cs_contDiffAt_c ha
  refine p1hd_conf_smoothAt ?_ ?_ ?_
  · have e : (fun b => (p1hk7K b).1.1) = fun b => nodeU_chart.symm (nodeSa_c b / 1) :=
      funext fun b => by
        change p1cgTheta b (pt 0) = _
        rw [← nodeSa_chi_symm_one, p1cgTheta_chi b one_ne_zero]
    rw [e]
    exact p1hk7_chi_smooth (hc.mul contDiffAt_const)
  · have e : (fun b => (p1hk7K b).1.2.1) = fun b => nodeU_chart.symm (nodeSa_c b / Complex.I) :=
      funext fun b => by
        change p1cgTheta b (pt 1) = _
        rw [← nodeSa_chi_symm_I, p1cgTheta_chi b Complex.I_ne_zero]
    rw [e]
    exact p1hk7_chi_smooth (hc.mul contDiffAt_const)
  · have e : (fun b => (p1hk7K b).1.2.2) = fun _ => -pt 2 := funext fun b => p1cgTheta_pt2 b
    rw [e]
    exact contMDiffAt_const

end K

/-! ## 2. The twist -/

section Tw

/-- **The twist read on the sphere with the standard marked points.** -/
def p1hk7B (T : P1hdTw twoSpheres) (s : Fin 3) (a : ℂ) (y : S2) : p1Conf3 :=
  p1hfC T a (p1nsTh s a y)

/-- The inverse twist. -/
def p1hk7Bi (T : P1hdTw twoSpheres) (s : Fin 3) (a : ℂ) (y : S2) : p1Conf3 :=
  p1hdInv (p1hk7B T s a y)

/-- The parameters `0 < |a| < min(s, 1/2)`. -/
def p1hk7L (σ : ℝ) : Set ℂ := t4kΛ ∩ {a | ‖a‖ < σ}

lemma p1hk7_isOpen_L (σ : ℝ) : IsOpen (p1hk7L σ) :=
  isOpen_t4kΛ.inter (isOpen_lt continuous_norm continuous_const)

variable {T : P1hdTw twoSpheres} {ρ σ : ℝ}

/-- **The twist is a smooth family.** -/
theorem p1hk7_tw (hT : P1hfFlat T ρ)
    (hσ : ∀ a : ℂ, a ≠ 0 → ‖a‖ < σ → Real.exp (-Real.pi * glLength a) ≤ ρ) (s : Fin 3) :
    P1hkTw (p1hk7B T s) (p1hk7L σ) where
  isOpen := p1hk7_isOpen_L σ
  smooth a ha y := by
    have haΛ : a ∈ t4kΛ := ha.1
    have hΘ := contMDiffAt_p1nsThf s haΛ y
    have hΘc : ContinuousAt (p1nsThf s) (a, y) := hΘ.continuousAt
    have hfst : ContinuousAt (fun q : ℂ × S2 => q.1) (a, y) := continuousAt_fst
    have hL : ∀ᶠ q : ℂ × S2 in 𝓝 (a, y), q.1 ∈ p1hk7L σ :=
      hfst.eventually ((p1hk7_isOpen_L σ).mem_nhds ha)
    have hρa := hσ a haΛ.1 ha.2
    by_cases h : p1nsThf s (a, y) = -pt 2 ∨ ‖nodeSa_c a‖ / ρ < ‖nodeU_chart (p1nsThf s (a, y))‖
    · -- the main sphere
      obtain ⟨k, hk1, hk2⟩ : ∃ k, ‖nodeSa_c a‖ / ρ < k ∧
          (p1nsThf s (a, y) = -pt 2 ∨ k < ‖nodeU_chart (p1nsThf s (a, y))‖) := by
        rcases h with h | h
        · exact ⟨‖nodeSa_c a‖ / ρ + 1, by linarith, Or.inl h⟩
        · obtain ⟨k, h1, h2⟩ := exists_between h
          exact ⟨k, h1, Or.inr h2⟩
      have hcc : ContinuousAt (fun q : ℂ × S2 => ‖nodeSa_c q.1‖ / ρ) (a, y) :=
        (ContinuousAt.comp (g := fun b : ℂ => ‖nodeSa_c b‖ / ρ) (f := fun q : ℂ × S2 => q.1)
          ((p1cs_contDiffAt_c haΛ.1).continuousAt.norm.div_const ρ) hfst)
      have h1 : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) p1I3 ∞
          (fun q : ℂ × S2 => T.c (Sum.inl (p1nsThf s q) : S22)) (a, y) :=
        ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := fun z : S2 => T.c (Sum.inl z : S22))
          (f := p1nsThf s) (a, y) (p1hf_smooth_inl T _) hΘ
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hL, hcc.eventually_lt_const hk1,
        hΘc.preimage_mem_nhds ((p1hf_isOpen_far k).mem_nhds hk2)] with q hq hq1 hq2
      change p1hfC T q.1 (p1nsTh s q.1 q.2) = _
      rw [p1nsTh_eq_f s hq.1]
      exact p1hfC_main hT (hσ _ hq.1.1 hq.2) (hq2.imp id fun h => (hq1.trans h).le)
    · -- the ghost sphere
      have hy : p1nsThf s (a, y) ≠ -pt 2 := fun e => h (Or.inl e)
      have h' : ‖nodeU_chart (p1nsThf s (a, y))‖ < ρ :=
        (not_lt.1 fun e => h (Or.inr e)).trans_lt (p1hf_c_div_lt hρa)
      have hK : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) p1I3 ∞ (fun q : ℂ × S2 => p1hk7K q.1)
          (a, y) :=
        ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (g := p1hk7K) (f := fun q : ℂ × S2 => q.1) (a, y)
          (p1hk7K_smooth haΛ.1) contMDiffAt_fst
      have hM := p1hd_mob_smoothAt hK hΘ
      have h1 : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) p1I3 ∞
          (fun q : ℂ × S2 => T.c (Sum.inr (p1Mob (p1hk7K q.1) (p1nsThf s q)) : S22)) (a, y) :=
        ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := fun z : S2 => T.c (Sum.inr z : S22))
          (f := fun q : ℂ × S2 => p1Mob (p1hk7K q.1) (p1nsThf s q)) (a, y)
          (p1hf_smooth_inr T _) hM
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hL, hΘc.preimage_mem_nhds ((p1hf_isOpen_disc ρ).mem_nhds ⟨hy, h'⟩)]
        with q hq hq2
      change p1hfC T q.1 (p1nsTh s q.1 q.2) = _
      rw [p1nsTh_eq_f s hq.1, p1hk7_mobK]
      exact p1hfC_ghost hT hq2.1 (le_of_lt hq2.2)

/-- **The inverse twist is a smooth family.** -/
theorem p1hk7_twInv (hT : P1hfFlat T ρ)
    (hσ : ∀ a : ℂ, a ≠ 0 → ‖a‖ < σ → Real.exp (-Real.pi * glLength a) ≤ ρ) (s : Fin 3) :
    P1hkTw (p1hk7Bi T s) (p1hk7L σ) where
  isOpen := p1hk7_isOpen_L σ
  smooth a ha y := p1hdInv_smoothAt ((p1hk7_tw hT hσ s).smooth a ha y)

lemma p1hk7_Bi_B (T : P1hdTw twoSpheres) (s : Fin 3) (a : ℂ) (y w : S2) :
    p1Mob (p1hk7Bi T s a y) (p1Mob (p1hk7B T s a y) w) = w := by
  rw [p1hk7Bi, p1Mob_p1hdInv, p1MobInv_p1Mob]

lemma p1hk7_B_Bi (T : P1hdTw twoSpheres) (s : Fin 3) (a : ℂ) (y w : S2) :
    p1Mob (p1hk7B T s a y) (p1Mob (p1hk7Bi T s a y) w) = w := by
  rw [p1hk7Bi, p1Mob_p1hdInv, p1Mob_p1MobInv]

/-- For fixed `a` the twist is smooth in `y`. -/
lemma p1hk7_B_smooth {R : ℂ → S2 → p1Conf3} {Λ : Set ℂ} (h : P1hkTw R Λ) {a : ℂ} (ha : a ∈ Λ) :
    ContMDiff 𝓘(ℝ, E2) p1I3 ∞ (R a) := fun y =>
  ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) (g := fun q : ℂ × S2 => R q.1 q.2)
    (f := fun y : S2 => ((a, y) : ℂ × S2)) y (h.smooth a ha y)
    (contMDiffAt_const.prodMk contMDiffAt_id)

/-- **At the points of height `≤ 4/5` the twist is the one of the main sphere.** -/
lemma p1hk7_B_main (hT : P1hfFlat T ρ) {a : ℂ} (hρa : Real.exp (-Real.pi * glLength a) ≤ ρ)
    (s : Fin 3) {y : S2}
    (h : p1nsTh s a y = -pt 2 ∨ ‖nodeSa_c a‖ / ρ ≤ ‖nodeU_chart (p1nsTh s a y)‖) :
    p1hk7B T s a y = T.c (Sum.inl (p1nsTh s a y)) := p1hfC_main hT hρa h

/-- At the moved point `y*(a)` the twist is `T(e₁)`. -/
lemma p1hk7_B_Ys (s : Fin 3) {a : ℂ} (ha : a ∈ t4kΛ) :
    p1hk7B T s a (p1nsiYs s a) = T.c (Sum.inl (pt 1)) := by
  rw [p1hk7B, p1nsTh_Ys s ha, p1hfC_unit ha.1 ha.2 (by rw [nodeU_chart_pt1, Complex.norm_I])]

end Tw

/-! ## 3. A common atlas -/

/-- **An atlas of `sphere3` at `id` with the discs in the charts for `id`, `u` and `u'`**, open
cores covering `S²`, and each disc mapped by `u` and by `u'` into the hemisphere of the image of
its centre. -/
theorem p1hk7_exists_atlas {u u' : sphere3.S → S2} (hu : Continuous u) (hu' : Continuous u') :
    ∃ A : SectionAtlas (E := E2) sphere3 ncMU, DiscsInCharts A ∧ DiscsInChartsAt u A ∧
      DiscsInChartsAt u' A ∧ P1g26Atlas u A ∧ P1g26Atlas u' A := by
  have hu₀ : Continuous ncMU := contMDiff_ncMU.continuous
  have hW : ∀ z : sphere3.S, ∃ ε > 0, ∀ w ∈ Metric.ball (extChartAt 𝓘(ℝ, E2) z z) ε,
      w ∈ (extChartAt 𝓘(ℝ, E2) z).target ∧
        ncMU ((extChartAt 𝓘(ℝ, E2) z).symm w) ∈ (extChartAt 𝓘(ℝ, E2) (ncMU z)).source ∧
        u ((extChartAt 𝓘(ℝ, E2) z).symm w) ∈ (extChartAt 𝓘(ℝ, E2) (u z)).source ∧
        0 < inner ℝ ((u ((extChartAt 𝓘(ℝ, E2) z).symm w) : S2) : E3) ((u z : S2) : E3) ∧
        u' ((extChartAt 𝓘(ℝ, E2) z).symm w) ∈ (extChartAt 𝓘(ℝ, E2) (u' z)).source ∧
        0 < inner ℝ ((u' ((extChartAt 𝓘(ℝ, E2) z).symm w) : S2) : E3) ((u' z : S2) : E3) := by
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
    have h3 : ∀ v : sphere3.S → S2, Continuous v →
        (fun w => inner ℝ ((v ((extChartAt 𝓘(ℝ, E2) z).symm w) : S2) : E3)
        ((v z : S2) : E3)) ⁻¹' Ioi 0 ∈ 𝓝 (extChartAt 𝓘(ℝ, E2) z z) := fun v hv => by
      have hc : ContinuousAt (fun w => inner ℝ ((v ((extChartAt 𝓘(ℝ, E2) z).symm w) : S2) : E3)
          ((v z : S2) : E3)) (extChartAt 𝓘(ℝ, E2) z z) :=
        ((continuous_subtype_val.comp hv).continuousAt.comp
          (continuousAt_extChartAt_symm z)).inner continuousAt_const
      refine hc.preimage_mem_nhds (Ioi_mem_nhds ?_)
      simp only [extChartAt_to_inv]
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (v z)]
      norm_num
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      (Filter.inter_mem h1 (Filter.inter_mem (h2 ncMU hu₀) (Filter.inter_mem (h2 u hu)
        (Filter.inter_mem (h3 u hu) (Filter.inter_mem (h2 u' hu') (h3 u' hu'))))))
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
      fun i p hp => (hball _ _ (hplace _ p (hKP p hp))).2.2.1,
      fun i p hp => (hball _ _ (hplace _ p (hKP p hp))).2.2.2.2.1,
      ⟨fun y => ?_, fun i w hw => (hball _ w hw).2.2.2.1⟩,
      ⟨fun y => ?_, fun i w hw => (hball _ w hw).2.2.2.2.2⟩⟩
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

end GWMemoir
