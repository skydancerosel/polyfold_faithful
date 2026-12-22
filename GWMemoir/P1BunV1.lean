import GWMemoir.P1BunT58
import GWMemoir.P1BunY12
import GWMemoir.P1GlGl51

/-!
# The transport of the radial local addition of the round sphere is invertible

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, p. 93 (the transport `Γ`)
and §3.1 (p. 66: finite atlases of discs), for the local addition
`ex(y, v) = (y + v)/|y + v|` of `S²`.

* **`p1bvg_transport_inj`**, **`p1bvg_isUnit_transport`**: the transport `Γ(ex(y, v), y)` is
  invertible for every `v ∈ T_y S²`, by
  `2 |y + v| ⟪Γ w, w⟫ ≥ t (1 + t) |w|²`, `t = ⟪y, ex(y, v)⟫ > 0`;
* `p1bvg_exInv_ex`: `ex(y, ·)` is injective, with inverse `ncM_exInv` on the hemisphere of `y`;
* **`p1bvg_exists_atlas`**: for a continuous `w : S² → S²` with `w(y)` in the hemisphere of `y` an
  atlas at `u = id` whose discs `i` lie in the chart at `z_i` together with their images by `w`;
* **`p1bvg_good`**: over such an atlas the readings of the section `ex(y, ξ y) = w(y)` lie in
  `s2Good`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The transport -/

/-- `⟪e × (y × w), w⟫ = -⟪y, e⟫ |w|²` for `w ⊥ y`. -/
lemma p1bvg_cross (e y w : E3) (hw : inner ℝ y w = 0) :
    inner ℝ (crossL e (crossL y w)) w = -(inner ℝ y e * inner ℝ w w) := by
  have h1 : inner ℝ y w = y 0 * w 0 + y 1 * w 1 + y 2 * w 2 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
  rw [hw] at h1
  simp only [PiLp.inner_apply, Fin.sum_univ_three, cross_apply, crossL_apply,
    RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  linear_combination (-(e 0 * w 0 + e 1 * w 1 + e 2 * w 2)) * h1

section Tr

variable (y : S2) (v : E2)

local notation "qv" => ((y : E3) + incD y v)

/-- **The derivative of `ex(y, ·)`**: `|q| d(ex_y)(v) w = w - ⟪e, w⟫ e`, `q = y + v`, `e = q/|q|`. -/
lemma p1bvg_dex (w : E2) : ‖qv‖ • incD (ncM_ex ⟨y, v⟩) (ncM_localAddition.dex y v w) =
    incD y w - inner ℝ ((ncM_ex ⟨y, v⟩ : S2) : E3) (incD y w) • ((ncM_ex ⟨y, v⟩ : S2) : E3) := by
  have hq := ncM_lift_ne_zero y v
  have hld : HasFDerivAt (fun x : E2 => (y : E3) + incD y x) (incD y) v :=
    (incD y).hasFDerivAt.const_add _
  have hmd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun x : E2 => ncM_ex ⟨y, x⟩) v :=
    (ncM_contMDiffAt_retr hq).mdifferentiableAt (by simp) |>.comp v hld.differentiableAt.mdifferentiableAt
  have hcoe : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (ncM_ex ⟨y, v⟩) :=
    (contMDiff_coe_sphere (n := 2) (m := ∞) _).mdifferentiableAt (by simp)
  have hd : HasFDerivAt (fun x : E2 => ((ncM_ex ⟨y, x⟩ : S2) : E3))
      ((incD (ncM_ex ⟨y, v⟩)).comp (ncM_localAddition.dex y v)) v := by
    have h := (hcoe.comp v hmd).hasMFDerivAt
    rw [mfderiv_comp v hcoe hmd] at h
    exact h.hasFDerivAt
  have hn : DifferentiableAt ℝ (fun x : E2 => ‖(y : E3) + incD y x‖) v :=
    (hld.differentiableAt).norm ℝ hq
  have hp := hn.hasFDerivAt.smul hd
  have e : (fun x : E2 => ‖(y : E3) + incD y x‖ • ((ncM_ex ⟨y, x⟩ : S2) : E3)) =
      fun x : E2 => (y : E3) + incD y x := funext fun x => by
    rw [ncM_ex_coe, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (ncM_lift_ne_zero y x)), one_smul]
  have hp' := hp.congr_of_eventuallyEq (f₁ := fun x : E2 => (y : E3) + incD y x)
    (Eventually.of_forall fun x => (congrFun e x).symm)
  have h := congrArg (fun T : E2 →L[ℝ] E3 => T w) (hp'.unique hld)
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply] at h
  set c := fderiv ℝ (fun x : E2 => ‖(y : E3) + incD y x‖) v w
  set X := incD (ncM_ex ⟨y, v⟩) (ncM_localAddition.dex y v w)
  have hX : inner ℝ ((ncM_ex ⟨y, v⟩ : S2) : E3) X = 0 := inner_incD _ _
  have he : inner ℝ ((ncM_ex ⟨y, v⟩ : S2) : E3) ((ncM_ex ⟨y, v⟩ : S2) : E3) = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  have hc : inner ℝ ((ncM_ex ⟨y, v⟩ : S2) : E3) (incD y w) = c := by
    rw [← h, inner_add_right, inner_smul_right, inner_smul_right, hX, he]; ring
  rw [hc, ← h]; abel

/-- **`2 |q| ⟪Γ w, w⟫ = (1 + t) |w|² - ⟪e, w⟫²`.** -/
lemma p1bvg_transport_inner (w : E2) :
    2 * ‖qv‖ * inner ℝ (incD (ncM_ex ⟨y, v⟩) (ncM_localAddition.transport jStd y v w)) (incD y w) =
      (1 + inner ℝ (y : E3) ((ncM_ex ⟨y, v⟩ : S2) : E3)) * inner ℝ (incD y w) (incD y w) -
        inner ℝ ((ncM_ex ⟨y, v⟩ : S2) : E3) (incD y w) ^ 2 := by
  set e : S2 := ncM_ex ⟨y, v⟩
  set w' : E3 := incD y w with hw'
  have hj : ∀ (z : S2) (a : E2), incD z (jStdMap z a) = crossL z (incD z a) := fun z a =>
    incD_retrD_of_perp z (inner_crossL_self _ _)
  have h1 := p1bvg_dex y v w
  have h2 := p1bvg_dex y v (jStdMap y w)
  rw [hj] at h2
  have hG : ‖qv‖ • incD e (ncM_localAddition.transport jStd y v w) =
      (1 / 2 : ℝ) • ((w' - inner ℝ (e : E3) w' • (e : E3)) - crossL e (crossL y w')) := by
    have h3 : ncM_localAddition.transport jStd y v w = (1 / 2 : ℝ) •
        (ncM_localAddition.dex y v w - jStdMap e (ncM_localAddition.dex y v (jStdMap y w))) := rfl
    have h4 : ‖qv‖ • crossL (e : E3) (incD e (ncM_localAddition.dex y v (jStdMap y w))) =
        crossL e (crossL y w') := by
      rw [← map_smul, h2, map_sub, map_smul]
      have : crossL (e : E3) (e : E3) = 0 := by
        have h5 : crossL (e : E3) (e : E3) = WithLp.toLp 2
            (crossProduct (WithLp.ofLp (e : E3)) (WithLp.ofLp (e : E3))) := crossL_apply _ _
        rw [h5, cross_self]; rfl
      rw [this, smul_zero, sub_zero]
    rw [h3, map_smul, map_sub, hj, smul_comm, smul_sub, h1, h4]
  have hy : inner ℝ (y : E3) w' = 0 := inner_incD y w
  have h := congrArg (fun a : E3 => 2 * inner ℝ a w') hG
  simp only [inner_smul_left, inner_sub_left, p1bvg_cross _ _ _ hy, conj_trivial] at h
  linear_combination h

/-- **The transport of the radial local addition is injective.** -/
theorem p1bvg_transport_inj : Injective (ncM_localAddition.transport jStd y v) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have h := p1bvg_transport_inner y v w
  have h0 : inner ℝ (incD (ncM_ex ⟨y, v⟩) (ncM_localAddition.transport jStd y v w)) (incD y w) = 0 := by
    have : ncM_localAddition.transport jStd y v w = (0 : E2) := hw
    rw [this, map_zero, inner_zero_left]
  rw [h0, mul_zero] at h
  set t : ℝ := inner ℝ (y : E3) ((ncM_ex ⟨y, v⟩ : S2) : E3) with ht
  have ht0 : 0 < t := ncM_ex_mem_hemi y v
  set w' : E3 := incD y w
  have hy : inner ℝ (y : E3) w' = 0 := inner_incD y w
  have hn : ∀ z : S2, inner ℝ (z : E3) (z : E3) = 1 := fun z => by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  have hcs := real_inner_mul_inner_self_le (((ncM_ex ⟨y, v⟩ : S2) : E3) - t • (y : E3)) w'
  have e1 : inner ℝ (((ncM_ex ⟨y, v⟩ : S2) : E3) - t • (y : E3)) w' = inner ℝ ((ncM_ex ⟨y, v⟩ : S2) : E3) w' := by
    rw [inner_sub_left, inner_smul_left, hy]; simp
  have e2 : inner ℝ (((ncM_ex ⟨y, v⟩ : S2) : E3) - t • (y : E3)) (((ncM_ex ⟨y, v⟩ : S2) : E3) - t • (y : E3)) =
      1 - t ^ 2 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, hn, hn, real_inner_comm, ← ht]
    simp only [conj_trivial]; ring
  rw [e1, e2] at hcs
  have hw0 : inner ℝ w' w' = 0 := by
    have h1 : 0 ≤ inner ℝ w' w' := real_inner_self_nonneg
    have h2 : t * (1 + t) * inner ℝ w' w' ≤ 0 := by nlinarith
    have h3 : 0 < t * (1 + t) := by positivity
    nlinarith
  have hw1 : w' = 0 := inner_self_eq_zero.1 hw0
  have := congrArg (retrD y) hw1
  rwa [retrD_incD, map_zero] at this

/-- **The transport of the radial local addition is invertible**, for the standard `j`. -/
theorem p1bvg_isUnit_transport : IsUnit (ncM_localAddition.transport jStd y v) :=
  p1nsi_isUnit (p1bvg_transport_inj y v)

end Tr

/-- `ex(y, ξ) = w` determines `ξ`. -/
lemma p1bvg_ex_inj {y : S2} {v v' : E2} (h : ncM_localAddition.ex ⟨y, v⟩ =
    ncM_localAddition.ex ⟨y, v'⟩) : v = v' := by
  have e := congrArg (ncM_exInv y) h
  rwa [show ncM_exInv y (ncM_localAddition.ex ⟨y, v⟩) = v from ncM_exInv_ex y v,
    show ncM_exInv y (ncM_localAddition.ex ⟨y, v'⟩) = v' from ncM_exInv_ex y v'] at e

/-! ## 2. Atlases adapted to a map -/

/-- The hemisphere of `z` lies in the chart at `z`. -/
lemma p1bvg_hemi_source {z y : S2} (h : y ∈ ncM_hemi z) :
    y ∈ (extChartAt 𝓘(ℝ, E2) z).source := by
  rw [extChartAt_source]
  change y ∈ (stereographic' 2 (-z)).source
  rw [stereographic'_source, mem_compl_singleton_iff]
  rintro rfl
  have h' : 0 < inner ℝ (z : E3) ((-z : S2) : E3) := h
  rw [show ((-z : S2) : E3) = -(z : E3) from rfl, inner_neg_right,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere] at h'
  norm_num at h'

/-- **An atlas at `u = id` adapted to `w`**: for a continuous `w` with `w(y)` in the hemisphere of
`y`, the discs of centre `z_i` lie in the chart at `z_i`, and so do their images by `w`. -/
theorem p1bvg_exists_atlas {w : S2 → S2} (hw : Continuous w) (hh : ∀ y, w y ∈ ncM_hemi y) :
    ∃ A : SectionAtlas (E := E2) sphere3 ncMU, DiscsInCharts A ∧
      ∀ i, ∀ p ∈ KP, w ((extChartAt 𝓘(ℝ, E2) (A.center i)).symm
        (sphere3.place (A.center i) (A.ε i) p)) ∈ (extChartAt 𝓘(ℝ, E2) (A.center i)).source := by
  have hW : ∀ z : sphere3.S, ∃ ε > 0, ∀ x ∈ Metric.ball (extChartAt 𝓘(ℝ, E2) z z) ε,
      x ∈ (extChartAt 𝓘(ℝ, E2) z).target ∧
        ncMU ((extChartAt 𝓘(ℝ, E2) z).symm x) ∈ (extChartAt 𝓘(ℝ, E2) (ncMU z)).source ∧
        w ((extChartAt 𝓘(ℝ, E2) z).symm x) ∈ (extChartAt 𝓘(ℝ, E2) (ncMU z)).source := by
    intro z
    have h1 : (extChartAt 𝓘(ℝ, E2) z).target ∈ 𝓝 (extChartAt 𝓘(ℝ, E2) z z) :=
      extChartAt_target_mem_nhds z
    have h2 : ∀ v : sphere3.S → S2, Continuous v → v z ∈ (extChartAt 𝓘(ℝ, E2) (ncMU z)).source →
        (fun x => v ((extChartAt 𝓘(ℝ, E2) z).symm x)) ⁻¹' (extChartAt 𝓘(ℝ, E2) (ncMU z)).source
          ∈ 𝓝 (extChartAt 𝓘(ℝ, E2) z z) := fun v hv hvz => by
      have hc : ContinuousAt (fun x => v ((extChartAt 𝓘(ℝ, E2) z).symm x))
          (extChartAt 𝓘(ℝ, E2) z z) :=
        hv.continuousAt.comp (continuousAt_extChartAt_symm z)
      refine hc.preimage_mem_nhds ?_
      rw [extChartAt_to_inv]
      exact (isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) (ncMU z)).mem_nhds hvz
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      (Filter.inter_mem h1 (Filter.inter_mem (h2 ncMU contMDiff_ncMU.continuous
        (mem_extChartAt_source _)) (h2 w hw (p1bvg_hemi_source (hh z)))))
    exact ⟨ε, hε, fun x hx => hball hx⟩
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
      fun i p hp => (hball _ _ (hplace _ p (hKP p hp))).2.2⟩
  obtain ⟨z, hzt, hyz⟩ := mem_iUnion₂.1 (ht (mem_univ y))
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

/-- **The readings of the section lie in `s2Good`** over an atlas adapted to `y ↦ ex(y, ξ y)`. -/
theorem p1bvg_good {A : SectionAtlas (E := E2) sphere3 ncMU} {ξ : Section E2 sphere3} {w : S2 → S2}
    (hw : ∀ y : S2, ncM_localAddition.ex ⟨ncMU y, ξ y⟩ = w y)
    (h : ∀ i, ∀ p ∈ KP, w ((extChartAt 𝓘(ℝ, E2) (A.center i)).symm
        (sphere3.place (A.center i) (A.ε i) p)) ∈ (extChartAt 𝓘(ℝ, E2) (A.center i)).source)
    (i : Fin A.nd) (p : ℝ × ℝ) (hp : p ∈ closedDisc) :
    (p1bvPl (A.center i) (A.ε i) p, p1bvRd A ξ i p) ∈ s2Good jStd (A.center i) := by
  let z : S2 := A.center i
  let x : E2 := sphere3.place (A.center i) (A.ε i) p
  have key : s2Ex z (x, p1bvRd A ξ i p) = w ((extChartAt 𝓘(ℝ, E2) z).symm x) :=
    (s2Ex_eq z (x, p1bvRd A ξ i p)).trans ((congrArg (fun v : E2 =>
      ncM_ex ⟨(extChartAt 𝓘(ℝ, E2) z).symm x, v⟩) (s2C_tcc z ξ x)).trans (hw _))
  have hd : (p1bvPl (A.center i) (A.ε i) p, p1bvRd A ξ i p) ∈ s2Dom (A.center i) :=
    (congrArg (fun q : S2 => q ∈ (extChartAt 𝓘(ℝ, E2) z).source) key).mpr
      (h i p (closedDisc_sub_KP hp))
  refine ⟨hd, ?_⟩
  change IsUnit (s2Gam jStd (A.center i) _)
  refine p1nsi_isUnit ?_
  rw [s2Gam_eq jStd (A.center i) hd]
  have h1 : ∀ a b : S2, a ∈ (extChartAt 𝓘(ℝ, E2) b).source →
      Injective (tangentCoordChange 𝓘(ℝ, E2) a b a) := fun a b hab =>
    LeftInverse.injective (g := tangentCoordChange 𝓘(ℝ, E2) b a a) (s2_tcc_inv b a hab)
  have h2 : ∀ a b : S2, a ∈ (extChartAt 𝓘(ℝ, E2) b).source →
      Injective (tangentCoordChange 𝓘(ℝ, E2) b a a) := fun a b hab =>
    LeftInverse.injective (g := tangentCoordChange 𝓘(ℝ, E2) a b a) (s2_tcc_inv' b a hab)
  exact (h1 _ _ hd).comp ((p1bvg_transport_inj _ _).comp (h2 _ _ (s2_symm_mem_source _ _)))

end GWMemoir
